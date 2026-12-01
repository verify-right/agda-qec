{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Reject where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS
import Coding.Vector.Examples.Steane as S

bad-hz : Matrix 3 7
bad-hz = (false ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷
         (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷
         (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []

noncommuting : Code 7 3 3
noncommuting = css S.h bad-hz

reject-noncommuting : check noncommuting 1 3 S.logicalX ≡ false
reject-noncommuting = refl

reject-wrong-k : check S.steane 2 3 S.logicalX ≡ false
reject-wrong-k = refl

reject-wrong-distance : check S.steane 1 4 S.logicalX ≡ false
reject-wrong-distance = refl
