{-# OPTIONS --safe --without-K #-}
module Coding.Vector.QuotientCover where

open import Data.Bool.Base using (Bool; true; false; _∨_; _xor_; not; if_then_else_)
open import Data.Vec.Base using (Vec; lookup)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS

kernelZ : ∀ {n rx rz} → Code n rx rz → Bits n → Bool
kernelZ c v = every (λ row → not (dot row v)) (hz c)

kernelZ-sound : ∀ {n rx rz} (c : Code n rx rz) (v : Bits n) → kernelZ c v ≡ true →
  (i : Fin.Fin rz) → dot (lookup (hz c) i) v ≡ false
kernelZ-sound c v h i = not-true (every-sound (λ row → not (dot row v)) (hz c) h i)

-- Tests whether the kernel is covered by the stabilizer row span and one
-- shifted copy. The shift is a proposed nontrivial logical X representative.
cover2 : ∀ {n rx rz} → Code n rx rz → Bits n → Bool
cover2 {n} c representative = allBits n (λ v →
  if kernelZ c v then inSpan (hx c) v ∨ inSpan (hx c) (add v representative) else true)

cover2-sound : ∀ {n rx rz} (c : Code n rx rz) (representative : Bits n) →
  cover2 c representative ≡ true → (v : Bits n) → kernelZ c v ≡ true →
  (Σ (Bits rx) (λ cs → lincomb (hx c) cs ≡ v)) ⊎
  (Σ (Bits rx) (λ cs → lincomb (hx c) cs ≡ add v representative))
cover2-sound c representative h v kernel with or-split
  (if-true kernel (allBits-sound (λ x → if kernelZ c x
    then inSpan (hx c) x ∨ inSpan (hx c) (add x representative) else true) h v))
... | inj₁ left = inj₁ (span-sound (hx c) v left)
... | inj₂ right = inj₂ (span-sound (hx c) (add v representative) right)

partition2 : ∀ {n rx rz} → Code n rx rz → Bits n → Bool
partition2 {n} c representative = allBits n (λ v →
  if kernelZ c v then inSpan (hx c) v xor inSpan (hx c) (add v representative) else true)

xor-split : ∀ {a b} → a xor b ≡ true → ((a ≡ true) × (b ≡ false)) ⊎ ((a ≡ false) × (b ≡ true))
xor-split {false} {false} ()
xor-split {false} {true} h = inj₂ (refl , refl)
xor-split {true} {false} h = inj₁ (refl , refl)
xor-split {true} {true} ()

NoSpan : ∀ {m n} → Matrix m n → Bits n → Set
NoSpan {m} rows v = Σ (Bits m) (λ cs → lincomb rows cs ≡ v) → ⊥

span-false : ∀ {m n} (rows : Matrix m n) (v : Bits n) → inSpan rows v ≡ false → NoSpan rows v
span-false rows v absent (cs , equal) with trans (sym absent) (span-complete rows v cs equal)
... | ()

-- For every kernel vector, exactly one of the two row-span predicates holds.
partition2-sound : ∀ {n rx rz} (c : Code n rx rz) (representative : Bits n) →
  partition2 c representative ≡ true → (v : Bits n) → kernelZ c v ≡ true →
  ((Σ (Bits rx) (λ cs → lincomb (hx c) cs ≡ v)) × NoSpan (hx c) (add v representative)) ⊎
  (NoSpan (hx c) v × (Σ (Bits rx) (λ cs → lincomb (hx c) cs ≡ add v representative)))
partition2-sound c representative h v kernel with xor-split
  (if-true kernel (allBits-sound (λ x → if kernelZ c x
    then inSpan (hx c) x xor inSpan (hx c) (add x representative) else true) h v))
... | inj₁ (left , absent) = inj₁ (span-sound (hx c) v left , span-false (hx c) (add v representative) absent)
... | inj₂ (absent , right) = inj₂ (span-false (hx c) v absent , span-sound (hx c) (add v representative) right)
