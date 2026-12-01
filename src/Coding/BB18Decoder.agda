{-# OPTIONS --safe --without-K #-}
module Coding.BB18Decoder where

open import Coding.Binary
import Coding.BB18 as B
import Coding.BB18Distance as Distance
open import Coding.BoundedDecoder
open import Coding.Correction using (w)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Relation.Nullary.Decidable using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Nat.Base as N

module BB = Decode B.X B.Z
single-error : BB.Guarantee 1
single-error = BB.certified 4 Distance.lower-four 1 (N.s≤s (N.s≤s (N.s≤s N.z≤n)))

-- Two-qubit repetition check. Read one syndrome bit and reject an impossible one.
rep : Matrix 1 2
rep _ _ = true
no-rows : Matrix 0 2
no-rows ()
module D = Decode no-rows rep
hit : isYes (D.recover? 1 (λ _ → true) zero) ≡ true
hit = refl
miss : isYes (D.recover? 0 (λ _ → true) zero) ≡ false
miss = refl

-- A Y error on qubit 5 of BB18: the search finds a weight-one error
-- with the measured syndromes.
open import Data.Vec.Base as V using (Vec)
import Data.Fin.Base as F
y-at : Vec Bool 18
y-at = V.tabulate (λ i → F.toℕ i N.≡ᵇ 5)
found-y : isYes (BB.recover? 1 (apply B.Z (lookup y-at)) (apply B.X (lookup y-at))) ≡ true
found-y = refl
