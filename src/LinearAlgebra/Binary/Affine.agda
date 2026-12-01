{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.Binary.Affine where

open import Coding.Binary
open import LinearAlgebra.Binary.Elimination
open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; trans; sym)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Data.Unit.Base using (tt)
open import Data.Bool.Properties using (xor-same)
import Data.Empty

open import Data.Vec.Functional.Properties using (insertAt-lookup)
open import Data.Vec.Functional using (last; insertAt) renaming (init to initial)

snoc : ∀ {n} → Word n → Bool → Word (N.suc n)
snoc {n} x = insertAt x (F.fromℕ n)

last-snoc : ∀ {n} (x : Word n) b → last (snoc x b) ≡ b
last-snoc {n} x b = insertAt-lookup x (F.fromℕ n) b
initial-snoc : ∀ {n} (x : Word n) b → initial (snoc x b) ≐ x
initial-snoc {N.suc n} x b F.zero = refl
initial-snoc {N.suc n} x b (F.suc i) = initial-snoc (tail x) b i

dot-snoc : ∀ {n} (r : Word n) b y →
  dot (snoc r b) y ≡ dot r (initial y) xor (b ∧ last y)
dot-snoc {N.zero} r b y = Law.+-identityʳ _
dot-snoc {N.suc n} r b y = trans (cong ((r F.zero ∧ y F.zero) xor_) (dot-snoc (tail r) b (tail y)))
  (sym (Law.+-assoc (r F.zero ∧ y F.zero) (dot (tail r) (initial (tail y))) (b ∧ last (tail y))))

-- Back-substitute, requiring the homogenizing coordinate to be one.
Witness : ∀ {n} → Echelon (N.suc n) → Set
Witness e = Σ _ (λ y → Fits e y × (last y ≡ true))

last-one? : ∀ {n} (e : Echelon (N.suc n)) → Dec (Witness e)
last-one? (free end) = yes ((λ _ → true) , tt , refl)
last-one? (pivot r end) = no λ { (y , (eq , _) , one) → false≠true (trans (sym eq) one) }
  where false≠true : false ≡ true → Data.Empty.⊥
        false≠true ()
last-one? {N.suc n} (free e) with last-one? e
... | yes (y , fit , eq) = yes (cons false y , fit , eq)
... | no none = no λ { (y , fit , eq) → none (tail y , fit , eq) }
last-one? {N.suc n} (pivot r e) with last-one? e
... | yes (y , fit , eq) = yes (cons (dot r y) y , (refl , fit) , eq)
... | no none = no λ { (y , (_ , fit) , eq) → none (tail y , fit , eq) }

module System {m n} (H : Matrix m n) (s : Word m) where
  aug : Matrix m (N.suc n)
  aug i = snoc (H i) (s i)
  red = eliminate aug

  equation : ∀ y → last y ≡ true → ∀ i →
    apply aug y i ≡ apply H (initial y) i xor s i
  equation y one i = trans (dot-snoc (H i) (s i) y)
    (cong (apply H (initial y) i xor_) (trans (cong (s i ∧_) one) (Law.*-identityʳ _)))

  Solutions = Σ _ (λ x → apply H x ≐ s)
  solve? : Dec Solutions
  solve? with last-one? (shape red)
  ... | yes (y , fit , one) = yes (initial y , λ i → xor-zero _ _
    (trans (sym (equation y one i)) (backward red y fit i)))
  ... | no none = no refute
    where
    refute : Solutions → Data.Empty.⊥
    refute (x , eq) = none (y , forward red y ker , one)
      where
      y = snoc x true
      one = last-snoc x true
      ker : Kernel aug y
      ker i = trans (equation y one i) (trans (cong (_xor s i)
        (trans (dot-cong (H i) (initial-snoc x true)) (eq i))) (xor-same (s i)))
