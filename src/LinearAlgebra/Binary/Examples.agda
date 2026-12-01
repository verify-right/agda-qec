{-# OPTIONS --safe --without-K #-}
-- Elimination evaluated during type checking.
module LinearAlgebra.Binary.Examples where

open import Coding.Binary
import Coding.Hamming as Hamming
open import LinearAlgebra.Binary.Kernel
open import LinearAlgebra.Binary.Affine
open import Data.Fin.Base using (Fin)
open import Relation.Nullary.Decidable using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The [7,4] Hamming check has three pivots and four free coordinates.
module Ham = Solve Hamming.H
hamming-rank : pivots Ham.e ≡ 3
hamming-rank = refl
hamming-nullity : Ham.nullity ≡ 4
hamming-nullity = refl

-- The two-bit repetition check x₀ + x₁ = 0 has one free coordinate.
repetition : Matrix 1 2
repetition _ _ = true
one-free : Solve.nullity repetition ≡ 1
one-free = refl

-- The zero matrix has no solution for a nonzero right-hand side.
impossible-syndrome : isYes (System.solve? (λ (_ : Fin 1) → zero {2}) (λ _ → true)) ≡ false
impossible-syndrome = refl
-- The repetition check reaches every syndrome.
reachable : isYes (System.solve? repetition (λ _ → true)) ≡ true
reachable = refl
