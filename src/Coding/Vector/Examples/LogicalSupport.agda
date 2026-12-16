{-# OPTIONS --safe --without-K #-}

module Coding.Vector.Examples.LogicalSupport where

open import Data.Bool.Base using (false; true)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS using (Code; css)
open import Coding.Vector.Rank.Generic using (bit)
open import Coding.Vector.Rank.LogicalSupport using (module Sector)

private
  code : Code 3 1 1
  code = css ((true ∷ false ∷ false ∷ []) ∷ [])
             ((false ∷ false ∷ true ∷ []) ∷ [])

  module Prefix = Sector {e = 2} {o = 1} code refl
  module Stabilizer = Sector {e = 1} {o = 2} code refl

one-logical-direction : Prefix.logicalDimension ≡ 1
one-logical-direction = refl

no-logical-on-stabilizer : Stabilizer.logicalDimension ≡ 0
no-logical-on-stabilizer = refl

operator : Prefix.LogicalOperator
operator = Prefix.positive⇒logical (λ ())

operator-middle-coordinate : Prefix.LogicalOperator.vector operator (suc zero) ≡ bit true
operator-middle-coordinate = refl
