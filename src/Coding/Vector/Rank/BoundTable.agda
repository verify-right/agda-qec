{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.BoundTable where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (false≠true)
open import Coding.Vector.Rank.Base as Rank

-- Finite dependence table indexed by a row-selection mask.
data DepTable (m : ℕ) : ℕ → Set where
  leaf : Bits m → DepTable m zero
  branch : ∀ {depth} → DepTable m depth → DepTable m depth → DepTable m (suc depth)

choose : ∀ {m depth} → DepTable m depth → Bits depth → Bits m
choose (leaf cs) [] = cs
choose (branch l r) (false ∷ mask) = choose l mask
choose (branch l r) (true ∷ mask) = choose r mask

dependence : ∀ {m n} → Matrix m n → Bits m → Bits m → Bool
dependence {n = n} rows selected coeffs = subset selected coeffs ∧
  (nonzero coeffs ∧ vecEq (lincomb rows coeffs) (zeros n))

-- A table certifies an explicit dependence for each mask larger than r.
upperCheck : ∀ {m n} → Matrix m n → ℕ → DepTable m m → Bool
upperCheck {m} rows r table = allBits m (λ selected →
  if natLe (bitWeight selected) r then true else dependence rows selected (choose table selected))

if-false : ∀ {b p} → b ≡ false → (if b then true else p) ≡ true → p ≡ true
if-false refl h = h

-- Any independent selection must meet the certified bound.
selection-bound : ∀ {m n} (rows : Matrix m n) (r : ℕ) (table : DepTable m m) →
  upperCheck rows r table ≡ true → (selected : Bits m) → independent rows selected ≡ true → bitWeight selected ≤ r
selection-bound {m} {n} rows r table upper selected ind with natLe (bitWeight selected) r in le
... | true = natLe-sound le
... | false =
  let coeffs = choose table selected
      a = subset selected coeffs
      b = nonzero coeffs
      c = vecEq (lincomb rows coeffs) (zeros n)
      good = if-false le (allBits-sound
        (λ mask → if natLe (bitWeight mask) r then true else dependence rows mask (choose table mask)) upper selected)
      support = and-left {a = a} {b = b ∧ c} good
      tail = and-right {a = a} {b = b ∧ c} good
      nz = and-left {a = b} {b = c} tail
      zero-combination = and-right {a = b} {b = c} tail
      nonzero-combination = independent-sound rows selected ind coeffs support nz
  in ⊥-elim (false≠true (trans (sym nonzero-combination) zero-combination))

score-bound : ∀ {m n} (rows : Matrix m n) (r : ℕ) (table : DepTable m m) →
  upperCheck rows r table ≡ true → (selected : Bits m) →
  (if independent rows selected then bitWeight selected else zero) ≤ r
score-bound rows r table upper selected with independent rows selected in ind
... | false = z≤n
... | true = selection-bound rows r table upper selected ind

upperCheck-sound : ∀ {m n} (rows : Matrix m n) (r : ℕ) (table : DepTable m m) →
  upperCheck rows r table ≡ true → rank rows ≤ r
upperCheck-sound rows r table upper with maxBits-attains (λ s → if independent rows s then bitWeight s else zero)
... | s , eq = subst (_≤ r) eq (score-bound rows r table upper s)
