{-# OPTIONS --safe --without-K #-}
module Coding.BB18Distance where

open import Coding.Binary
open import Coding.BB18 using (X; Z; raw; x-entries; z-entries)
open import Coding.LowWeight using (all-small; sound; weight)
import Coding.Distance as D
open import Data.Bool.Base using (T)
open import Data.Bool.Properties using (_≟_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
import Data.Nat.Base as N
open import Data.Fin.Properties using (all?; any?)
import Data.Fin.Base as F
open import Data.Vec.Base as V using (Vec; _∷_; []; lookup)
open import Relation.Nullary.Decidable using (Dec; from-yes; isYes; toWitness; _⊎?_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

-- Each column is the syndrome of a single error. Short masks keep the
-- bounded calculation independent of the cost of expanding a convolution.
columns : Vec N.ℕ 18
columns = 69 ∷ 131 ∷ 262 ∷ 41 ∷ 26 ∷ 52 ∷ 328 ∷ 208 ∷ 416 ∷
          11 ∷ 22 ∷ 37 ∷ 88 ∷ 176 ∷ 296 ∷ 193 ∷ 386 ∷ 324 ∷ []
H : Matrix 9 18
H i j = bit (lookup columns j) (F.toℕ i)
packed : ∀ i j → H i j ≡ raw i j
packed = from-yes (all? (λ i → all? (λ j → H i j ≟ raw i j)))

Good : Vec Bool 18 → Set
Good v = (lookup v ≐ zero) ⊎ Σ _ (λ i → apply H (lookup v) i ≡ true)
test : ∀ v → Dec (Good v)
test v = all? (λ i → lookup v i ≟ false) ⊎? any? (λ i → apply H (lookup v) i ≟ true)
small : T (all-small 18 3 (λ v → isYes (test v)))
small = tt

low : ∀ (M : Matrix 9 18) → (∀ i j → M i j ≡ raw i j) →
  ∀ v → weight v N.≤ 3 → Kernel M (lookup v) → lookup v ≐ zero
low M agrees v bound ker with toWitness {a? = test v} (sound 18 3 (λ w → isYes (test w)) small v bound)
... | inj₁ empty = empty
... | inj₂ (i , hit) = ⊥-elim (bad (E.trans (E.sym hit) (E.trans
  (apply-congˡ H M (λ i j → E.trans (packed i j) (E.sym (agrees i j))) (lookup v) i) (ker i))))
  where bad : true ≡ false → Data.Empty.⊥
        bad ()

module Code = D.CSS X Z
lower-four : ∀ x z → Code.Logical x z → 4 N.≤ weight (D.support x z)
lower-four = Code.lower-nondegenerate 3 (low Z z-entries) (low X x-entries)

word : N.ℕ → Vec Bool 18
word mask = V.tabulate (λ i → bit mask (F.toℕ i))
u v zeros : Vec Bool 18
u = word 1155
v = word 581
zeros = V.replicate 18 false

cycle-u : Kernel Z (lookup u)
cycle-u = from-yes (all? (λ i → apply Z (lookup u) i ≟ false))
cycle-v : Kernel X (lookup v)
cycle-v = from-yes (all? (λ i → apply X (lookup v) i ≟ false))

logical-four : Code.Logical u zeros
Code.Logical.x-cycle logical-four = cycle-u
Code.Logical.z-cycle logical-four = from-yes (all? (λ i → apply X (lookup zeros) i ≟ false))
Code.Logical.nontrivial logical-four pair = D.outside X (lookup u) (lookup v) cycle-v E.refl (proj₁ pair)

attains-four : weight (D.support u zeros) ≡ 4
attains-four = E.refl
