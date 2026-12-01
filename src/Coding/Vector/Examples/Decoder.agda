{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Decoder where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Decoder
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R

steaneX : Vec Pauli 7
steaneX = X ∷ I ∷ I ∷ I ∷ I ∷ I ∷ I ∷ []

steaneY : Vec Pauli 7
steaneY = Y ∷ I ∷ I ∷ I ∷ I ∷ I ∷ I ∷ []

steaneZ : Vec Pauli 7
steaneZ = Z ∷ I ∷ I ∷ I ∷ I ∷ I ∷ I ∷ []

steane-decodes-X : decode? S.steane 1 (synX S.steane steaneX) (synZ S.steane steaneX) ≡ just steaneX
steane-decodes-X = refl
steane-decodes-Y : decode? S.steane 1 (synX S.steane steaneY) (synZ S.steane steaneY) ≡ just steaneY
steane-decodes-Y = refl
steane-decodes-Z : decode? S.steane 1 (synX S.steane steaneZ) (synZ S.steane steaneZ) ≡ just steaneZ
steane-decodes-Z = refl
