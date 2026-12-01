{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.CorankOne where

open import Data.Bool.Base using (true; false; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (false≠true)
open import Coding.Vector.Rank.Base as Rank
open import Coding.Vector.Rank.Full

-- If a mask selects as many rows as there are rows, it selects all of them.
full-weight : ∀ {m} (s : Bits m) → bitWeight s ≡ m → s ≡ ones m
full-weight [] h = refl
full-weight {suc m} (false ∷ s) h =
  ⊥-elim (Nat.1+n≰n (subst (_≤ m) h (weight≤length s)))
full-weight (true ∷ s) h = cong (true ∷_) (full-weight s (Nat.suc-injective h))

subset-ones : ∀ {m} (cs : Bits m) → subset (ones m) cs ≡ true
subset-ones [] = refl
subset-ones (false ∷ cs) = subset-ones cs
subset-ones (true ∷ cs) = subset-ones cs

-- One nonzero dependence certifies that the full row family is dependent.
dependence-refutes-full : ∀ {m n} (rows : Matrix m n) (coeffs : Bits m) →
  nonzero coeffs ≡ true → vecEq (lincomb rows coeffs) (zeros n) ≡ true →
  independent rows (ones m) ≡ false
dependence-refutes-full {m} rows coeffs nz zero-combination with independent rows (ones m) in indep
... | false = refl
... | true = ⊥-elim (false≠true (trans (sym (independent-sound rows (ones m) indep coeffs
  (subset-ones coeffs) nz)) zero-combination))

-- For m = r+1, a dependence rules out rank r+1, without enumerating
-- subsets or calculating the reference rank.
dependent-full-upper : ∀ {r n} (rows : Matrix (suc r) n) →
  independent rows (ones (suc r)) ≡ false → rank rows ≤ r
dependent-full-upper {r} rows full-dependent with rank rows Nat.≤? r
... | yes bound = bound
... | no too-large with rank-positive-attained rows r (Nat.≤-antisym (rank≤rows rows) (Nat.≰⇒> too-large))
... | selected , (ind , weight) = ⊥-elim (false≠true
  (trans (sym full-dependent) (subst (λ s → independent rows s ≡ true) (full-weight selected weight) ind)))

-- Compact dependence witness, together with a rank-r independent subset.
-- The subset check still exhaustively searches coefficient vectors.
checkCorankOne : ∀ {r n} → Matrix (suc r) n → Bits (suc r) → Bits (suc r) → Data.Bool.Base.Bool
checkCorankOne {r} {n} rows selected coeffs =
  natEq (bitWeight selected) r ∧ (independent rows selected ∧
    (nonzero coeffs ∧ vecEq (lincomb rows coeffs) (zeros n)))

checkCorankOne-sound : ∀ {r n} (rows : Matrix (suc r) n) (selected coeffs : Bits (suc r)) →
  checkCorankOne rows selected coeffs ≡ true → rank rows ≡ r
checkCorankOne-sound {r} {n} rows selected coeffs h =
  let a = natEq (bitWeight selected) r
      b = independent rows selected
      c = nonzero coeffs
      d = vecEq (lincomb rows coeffs) (zeros n)
      as = and-left {a = a} {b = b ∧ (c ∧ d)} h
      tail₁ = and-right {a = a} {b = b ∧ (c ∧ d)} h
      bs = and-left {a = b} {b = c ∧ d} tail₁
      tail₂ = and-right {a = b} {b = c ∧ d} tail₁
      cs = and-left {a = c} {b = d} tail₂
      ds = and-right {a = c} {b = d} tail₂
      upper = dependent-full-upper rows (dependence-refutes-full rows coeffs cs ds)
      lower = subst (_≤ rank rows) (natEq-sound as) (rank-upper rows selected bs)
  in Nat.≤-antisym upper lower
