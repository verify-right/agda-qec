{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Dual where

open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Nat.Base using (ℕ; suc; _≤_)
import Data.Nat.Properties as Nat
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Base as Rank
open import Coding.Vector.Rank.Full
open import Coding.Vector.Rank.CorankOne
open import Coding.Vector.Rank.DualIndependence
open import Coding.Vector.Rank.BoundTable
open import Coding.Vector.Rank.Factorization

-- Factored certificates are polynomially checked for arbitrary rank.
-- The previous bounded constructor remains as an exponential reference.
data RankCertificate (n : ℕ) : (m r : ℕ) → Set where
  full : ∀ {m} → Matrix m n → RankCertificate n m m
  one-dependence : ∀ {r} → Bits (suc r) → Matrix (suc r) n → Bits (suc r) →
    RankCertificate n (suc r) r
  bounded : ∀ {m r} → Bits m → Matrix m n → DepTable m m → RankCertificate n m r
  factored : ∀ {m r} → Bits m → Matrix m n → Matrix r n → Matrix m r → RankCertificate n m r

rankCheck : ∀ {m n r} → Matrix m n → RankCertificate n m r → Bool
rankCheck {m} rows (full duals) = dualCheck rows (ones m) duals
rankCheck {n = n} {r = r} rows (one-dependence selected duals coeffs) =
  natEq (bitWeight selected) r ∧ (dualCheck rows selected duals ∧
    (nonzero coeffs ∧ vecEq (lincomb rows coeffs) (zeros n)))
rankCheck {r = r} rows (bounded selected duals table) =
  natEq (bitWeight selected) r ∧ (dualCheck rows selected duals ∧ upperCheck rows r table)
rankCheck {r = r} rows (factored selected duals basis coefficients) =
  natEq (bitWeight selected) r ∧ (dualCheck rows selected duals ∧ factorCheck rows basis coefficients)

rankCheck-sound : ∀ {m n r} (rows : Matrix m n) (cert : RankCertificate n m r) →
  rankCheck rows cert ≡ true → rank rows ≡ r
rankCheck-sound {m} rows (full duals) h =
  full-rank rows (dual-independent rows (ones m) duals h)
rankCheck-sound {n = n} {r = r} rows (one-dependence selected duals coeffs) h =
  let a = natEq (bitWeight selected) r
      b = dualCheck rows selected duals
      c = nonzero coeffs
      d = vecEq (lincomb rows coeffs) (zeros n)
      as = and-left {a = a} {b = b ∧ (c ∧ d)} h
      tail₁ = and-right {a = a} {b = b ∧ (c ∧ d)} h
      bs = and-left {a = b} {b = c ∧ d} tail₁
      tail₂ = and-right {a = b} {b = c ∧ d} tail₁
      cs = and-left {a = c} {b = d} tail₂
      ds = and-right {a = c} {b = d} tail₂
      upper = dependent-full-upper rows (dependence-refutes-full rows coeffs cs ds)
      lower = subst (_≤ rank rows) (natEq-sound as)
        (rank-upper rows selected (dual-independent rows selected duals bs))
  in Nat.≤-antisym upper lower

rankCheck-sound {r = r} rows (bounded selected duals table) h =
  let a = natEq (bitWeight selected) r
      b = dualCheck rows selected duals
      c = upperCheck rows r table
      as = and-left {a = a} {b = b ∧ c} h
      tail = and-right {a = a} {b = b ∧ c} h
      bs = and-left {a = b} {b = c} tail
      cs = and-right {a = b} {b = c} tail
      upper = upperCheck-sound rows r table cs
      lower = subst (_≤ rank rows) (natEq-sound as)
        (rank-upper rows selected (dual-independent rows selected duals bs))
  in Nat.≤-antisym upper lower

rankCheck-sound {r = r} rows (factored selected duals basis coefficients) h =
  let a = natEq (bitWeight selected) r
      b = dualCheck rows selected duals
      c = factorCheck rows basis coefficients
      as = and-left {a = a} {b = b ∧ c} h
      tail = and-right {a = a} {b = b ∧ c} h
      bs = and-left {a = b} {b = c} tail
      cs = and-right {a = b} {b = c} tail
      upper = factorized-upper rows basis coefficients (factorCheck-sound rows basis coefficients cs)
      lower = subst (_≤ rank rows) (natEq-sound as)
        (rank-upper rows selected (dual-independent rows selected duals bs))
  in Nat.≤-antisym upper lower
