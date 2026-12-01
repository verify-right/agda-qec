{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.RL13Preprint where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; []; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Fin.Base as Fin
open import Coding.Vector.CSS

-- The earlier arXiv v2 Appendix E has different rows from the accepted paper.
hx13 : Matrix 6 13
hx13 = (true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷
    (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []

hz13 : Matrix 6 13
hz13 = (true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ true ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []

preprint : Code 13 6 6
preprint = css hx13 hz13

-- First X row and second Z row overlap on positions 4, 6 and 7.
noncommuting-pair : dot (lookup hx13 Fin.zero) (lookup hz13 (Fin.suc Fin.zero)) ≡ true
noncommuting-pair = refl

preprint-rejected : commutes preprint ≡ false
preprint-rejected = refl
