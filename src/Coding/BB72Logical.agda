{-# OPTIONS --safe --without-K #-}
module Coding.BB72Logical where

open import Coding.BicycleGrid using (module BB72)
open BB72.Code.Checks using (X; Z)
open import Coding.Binary
open import Coding.Distance
open import Coding.LowWeight using (weight)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Properties using (all?)
open import Data.Vec.Base as V using (Vec; lookup)
open import Data.Nat.Base as N using (ℕ)
open import Data.Bool.Properties using (_≟_)
open import Data.Product.Base using (proj₁)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; cong)

-- Both witnesses are supported in the left 36-qubit block.
open import Data.List.Base using (List; []; _∷_)
open import Data.Bool.ListAction using (any)
contains : List ℕ → ℕ → Bool
contains xs j = any (j N.≡ᵇ_) xs
sites = contains (0 ∷ 3 ∷ 6 ∷ 12 ∷ 27 ∷ 30 ∷ [])
probe = contains (0 ∷ 1 ∷ 4 ∷ 5 ∷ 18 ∷ 20 ∷ [])

u v zeros : Vec Bool 72
u = V.tabulate (λ i → sites (F.toℕ i))
v = V.tabulate (λ i → probe (F.toℕ i))
zeros = V.replicate 72 false

cycle : Kernel Z (lookup u)
cycle i = trans (dot-comm (Z i) (lookup u)) (tested i)
  where
  tested : ∀ i → dot (lookup u) (Z i) ≡ false
  tested = from-yes (all? λ i → dot (lookup u) (Z i) ≟ false)
dual : Kernel X (lookup v)
dual i = trans (dot-comm (X i) (lookup v)) (tested i)
  where
  tested : ∀ i → dot (lookup v) (X i) ≡ false
  tested = from-yes (all? λ i → dot (lookup v) (X i) ≟ false)

zero-cycle : Kernel X (lookup zeros)
zero-cycle = from-yes (all? λ i → apply X (lookup zeros) i ≟ false)

module Code = CSS X Z
logical : Code.Logical u zeros
Code.Logical.x-cycle logical = cycle
Code.Logical.z-cycle logical = zero-cycle
Code.Logical.nontrivial logical pair = outside X (lookup u) (lookup v) dual refl (proj₁ pair)
six : weight (support u zeros) ≡ 6
six = refl
