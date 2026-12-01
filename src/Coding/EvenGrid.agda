{-# OPTIONS --safe --without-K #-}
module Coding.EvenGrid where

open import Coding.Binary
open import Coding.Bicycle
import Coding.CommutingShifts R as Sh
import Fourier.CyclicGroup 1 as C
import Coding.ProductGroup C.cyclic C.cyclic as Grid
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import Data.Vec.Base as V
open import Data.Bool.Properties using (_≟_)
open import Relation.Nullary.Decidable using (from-yes)
import Relation.Binary.PropositionalEquality as E

-- Two checks of weight four, on a 2 by 2 periodic grid with two blocks.
a b : Word 4
a = delta Grid.e ⊞ delta (F.combine {2} {2} (C.wrap 1) F.zero)
b = delta Grid.e ⊞ delta (F.combine {2} {2} F.zero (C.wrap 1))
module Code = GroupCode Grid.group a b
module A = Sh.GroupAction Grid.group
commutation = Code.css

square-zero : A.F.act a a ≐ zero
square-zero = from-yes (FP.all? (λ i → A.F.act a a i ≟ false))
nonzero : a Grid.e E.≡ true
nonzero = E.refl

example : V.tabulate (apply Code.Checks.X (delta F.zero)) E.≡
  true V.∷ false V.∷ true V.∷ false V.∷ V.[]
example = E.refl
