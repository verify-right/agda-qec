{-# OPTIONS --safe --without-K #-}
module Coding.BB18 where

open import Coding.Binary
open import Coding.Bicycle
import Fourier.CyclicGroup 2 as C
import Coding.ProductGroup C.cyclic C.cyclic as Grid
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import Data.Nat.Base as N
import Data.Vec.Base as V
open import Data.Bool.Properties using (_≟_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

-- Grid slot 3*x + y. A positive matrix shift reads input (x+k,y)
-- or (x,y+k); the convolution kernel is supported at the negative shift.
monomials : N.ℕ → Word 9
monomials k = delta Grid.e ⊞ (delta (F.combine {3} {3} (C.neg (C.wrap k)) F.zero) ⊞
                              delta (F.combine {3} {3} F.zero (C.neg (C.wrap k))))
module Code = GroupCode Grid.group (monomials 1) (monomials 2)
open Code.Checks using (X; Z) public

orthogonal : Orthogonal X Z
orthogonal = Code.css

-- Little-endian rows and columns, matching the Lean-QEC BitVec constants.
raw : Matrix 9 18
raw i j = bit 0x341446860a90c11a4a034b0149620c25418588a0b (F.toℕ i N.* 18 N.+ F.toℕ j)

x-entries : ∀ i j → X i j ≡ raw i j
x-entries = from-yes (FP.all? (λ i → FP.all? (λ j → X i j ≟ raw i j)))
z-entries : ∀ i j → Z i j ≡ raw i j
z-entries = from-yes (FP.all? (λ i → FP.all? (λ j → Z i j ≟ raw i j)))
