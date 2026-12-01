{-# OPTIONS --safe --without-K #-}
module Coding.BoundedDecoder where

open import Coding.Binary
open import Coding.Distance using (RowSpan)
open import Coding.Correction using (w; difference; module Checks)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Bool.Properties using (_≟_)
open import Data.Fin.Properties using (all?)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Nat.Base as N using (ℕ; _≤_)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_)
open import Data.Empty using (⊥)
import Relation.Binary.PropositionalEquality as E
import Data.Nat.Properties as NP
open import Data.Empty using (⊥-elim)
open import Coding.Distance using (module CSS)

-- Search all Pauli supports up to the physical weight budget. A Y costs one.
Bits : ∀ {n} → (Vec Bool n → Vec Bool n → Set) → ℕ → Set
Bits {n} P k = Σ (Vec Bool n) λ x → Σ (Vec Bool n) λ z → w x z ≤ k × P x z

choose : ∀ (P : Bool → Set) → (∀ b → Dec (P b)) → Dec (Σ Bool P)
choose P test with test false
... | yes p = yes (false , p)
... | no nf with test true
...   | yes p = yes (true , p)
...   | no nt = no λ { (false , p) → nf p ; (true , p) → nt p }

bounded? : ∀ n k (P : Vec Bool n → Vec Bool n → Set) → (∀ x z → Dec (P x z)) → Dec (Bits P k)
bounded? 0 k P test with test [] []
... | yes p = yes ([] , [] , N.z≤n , p)
... | no miss = no λ { ([] , [] , _ , p) → miss p }
bounded? (N.suc n) k P test = join (choose _ (λ a → choose _ (step a)))
  where
  Head : Bool → Bool → Set
  Head a b = Σ _ λ x → Σ _ λ z → w (a ∷ x) (b ∷ z) ≤ k × P (a ∷ x) (b ∷ z)
  paid : ∀ a b → (∀ x z → w (a ∷ x) (b ∷ z) E.≡ N.suc (w x z)) →
    ∀ budget → Dec (Σ _ λ x → Σ _ λ z → w (a ∷ x) (b ∷ z) ≤ budget × P (a ∷ x) (b ∷ z))
  paid a b cost N.zero = no λ { (x , z , small , _) → impossible x z small }
    where
    impossible : ∀ x z → w (a ∷ x) (b ∷ z) ≤ 0 → ⊥
    impossible x z rewrite cost x z = λ ()
  paid a b cost (N.suc budget) with bounded? n budget (λ x z → P (a ∷ x) (b ∷ z)) (λ x z → test (a ∷ x) (b ∷ z))
  ... | yes (x , z , small , ok) = yes (x , z , liftBound , ok)
    where
    liftBound : w (a ∷ x) (b ∷ z) ≤ N.suc budget
    liftBound rewrite cost x z = N.s≤s small
  ... | no miss = no λ { (x , z , size , ok) → miss (x , z , drop x z size , ok) }
    where
    drop : ∀ x z → w (a ∷ x) (b ∷ z) ≤ N.suc budget → w x z ≤ budget
    drop x z rewrite cost x z = λ { (N.s≤s p) → p }
  step : ∀ a b → Dec (Head a b)
  step false false = bounded? n k (λ x z → P (false ∷ x) (false ∷ z)) (λ x z → test (false ∷ x) (false ∷ z))
  step false true = paid false true (λ _ _ → E.refl) k
  step true b = paid true b (λ _ _ → E.refl) k
  join : Dec (Σ Bool (λ a → Σ Bool (Head a))) → Dec (Bits P k)
  join (yes (a , b , x , z , size , ok)) = yes (a ∷ x , b ∷ z , size , ok)
  join (no miss) = no λ { (a ∷ x , b ∷ z , size , ok) → miss (a , b , x , z , size , ok) }

module Decode {m k n} (X : Matrix m n) (Z : Matrix k n) where
  Matches : Word k → Word m → Vec Bool n → Vec Bool n → Set
  Matches sx sz x z = (apply Z (lookup x) ≐ sx) × (apply X (lookup z) ≐ sz)
  recover? : ∀ radius sx sz → Dec (Bits (Matches sx sz) radius)
  recover? radius sx sz = bounded? n radius (Matches sx sz) λ x z →
    all? (λ i → apply Z (lookup x) i ≟ sx i) ×? all? (λ i → apply X (lookup z) i ≟ sz i)

  -- Tie the correctness statement to the outcome of the executable search.
  Outcome : ∀ radius x z → Dec (Bits (Matches (apply Z (lookup x)) (apply X (lookup z))) radius) → Set
  Outcome radius x z (no _) = ⊥
  Outcome radius x z (yes (y , t , _)) =
    RowSpan X (lookup (difference x y)) × RowSpan Z (lookup (difference z t))

  correct : ∀ d → (∀ x z → CSS.Logical X Z x z → d ≤ w x z) →
    ∀ r → r N.+ r N.< d → ∀ x z → w x z ≤ r →
    Outcome r x z (recover? r (apply Z (lookup x)) (apply X (lookup z)))
  correct d lower r gap x z size with recover? r (apply Z (lookup x)) (apply X (lookup z))
  ... | no miss = miss (x , z , size , (λ _ → E.refl) , (λ _ → E.refl))
  ... | yes (y , t , bounded , eqX , eqZ) = Checks.correct-mod-stabilizers X Z d lower x z y t
    (λ i → E.sym (eqX i)) (λ i → E.sym (eqZ i)) (NP.≤-<-trans (NP.+-mono-≤ size bounded) gap)

  -- A named specification keeps specialization independent of normalizing the search.
  record Guarantee (r : ℕ) : Set where
    field
      corrects : ∀ x z → w x z ≤ r →
        Outcome r x z (recover? r (apply Z (lookup x)) (apply X (lookup z)))

  certified : ∀ d → (∀ x z → CSS.Logical X Z x z → d ≤ w x z) →
    ∀ r → r N.+ r N.< d → Guarantee r
  Guarantee.corrects (certified d lower r gap) = correct d lower r gap
