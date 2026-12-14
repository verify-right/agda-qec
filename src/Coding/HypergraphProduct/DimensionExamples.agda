{-# OPTIONS --safe --without-K #-}
-- Logical dimension of hypergraph products of small matrices.
module Coding.HypergraphProduct.DimensionExamples where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
import Coding.Binary as B
open import Data.Nat.Base using (_*_; _+_; _∸_)
import Coding.Vector.CSS as V
open import Coding.HypergraphProduct.Dimension

-- Rank 0: two 1 × 1 zero matrices, k = 1·1 + 1·1 = 2.
zero₁ : B.Matrix 1 1
zero₁ _ _ = false

zero-case : (1 * 1 + 1 * 1) ∸ (V.rank (hx zero₁ zero₁) + V.rank (hz zero₁ zero₁)) ≡ 2
zero-case = trans (logical-dimension zero₁ zero₁) refl

-- Full rank: 2 × 2 identities, k = 0.
id₂ : B.Matrix 2 2
id₂ i j = does (i ≟ j)

identity-case : (2 * 2 + 2 * 2) ∸ (V.rank (hx id₂ id₂) + V.rank (hz id₂ id₂)) ≡ 0
identity-case = trans (logical-dimension id₂ id₂) refl

-- Rank deficiency: 2 × 2 all-ones matrices have rank 1, k = 1·1 + 1·1 = 2.
ones₂ : B.Matrix 2 2
ones₂ _ _ = true

deficient-case : (2 * 2 + 2 * 2) ∸ (V.rank (hx ones₂ ones₂) + V.rank (hz ones₂ ones₂)) ≡ 2
deficient-case = trans (logical-dimension ones₂ ones₂) refl

-- Rectangular: the repetition-code check (1 1) twice, k = 1·1 + 0 = 1.
check₂ : B.Matrix 1 2
check₂ _ _ = true

rectangular-case : (1 * 1 + 2 * 2) ∸ (V.rank (hx check₂ check₂) + V.rank (hz check₂ check₂)) ≡ 1
rectangular-case = trans (logical-dimension check₂ check₂) refl

-- Toric code on the 3 × 3 torus: the cycle incidence matrices have rank 2,
-- so k = 1·1 + 1·1 = 2.
import Coding.BicycleGrid as Grid
open Grid.Torus 2 2 using (module L; module M)

toric-case : (3 * 3 + 3 * 3) ∸ (V.rank (hx L.incidence M.incidence) + V.rank (hz L.incidence M.incidence)) ≡ 2
toric-case = trans (logical-dimension L.incidence M.incidence) refl
