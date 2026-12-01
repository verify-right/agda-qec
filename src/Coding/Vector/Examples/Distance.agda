{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Distance where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (_≤_; _<_; z≤n; s≤s)
open import Data.Vec.Base using (Vec)
open import Data.Product using (Σ; _×_)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.Decoder
open import Coding.Vector.DistanceCorrection
open import Coding.Vector.DistanceCertificate
open import Coding.Vector.DistanceDecoder
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R

steane-distance-check : checkDistance S.steane 1 3 S.logicalX ≡ true
steane-distance-check = refl
steane-distance-verified : Verified S.steane 1 3 S.logicalX
steane-distance-verified = checkDistance-sound S.steane 1 3 S.logicalX steane-distance-check

rl-distance-check : checkDistance R.rl13 1 4 R.logicalX ≡ true
rl-distance-check = refl
rl-distance-verified : Verified R.rl13 1 4 R.logicalX
rl-distance-verified = checkDistance-sound R.rl13 1 4 R.logicalX rl-distance-check

steane-lower : distanceLower S.steane 3 ≡ true
steane-lower = refl
rl-lower : distanceLower R.rl13 4 ≡ true
rl-lower = refl

steane-decode-from-distance : (e : Vec Pauli 7) → weight e ≤ 1 →
  Σ (Vec Pauli 7) (λ r → (decode? S.steane 1 (synX S.steane e) (synZ S.steane e) ≡ just r) ×
    StabilizerWitness S.steane (difference r e))
steane-decode-from-distance = decode?-from-distance S.steane 3 1
  (distanceLower-sound S.steane 3 steane-lower) (s≤s (s≤s (s≤s z≤n)))

rl-decode-from-distance : (e : Vec Pauli 13) → weight e ≤ 1 →
  Σ (Vec Pauli 13) (λ r → (decode? R.rl13 1 (synX R.rl13 e) (synZ R.rl13 e) ≡ just r) ×
    StabilizerWitness R.rl13 (difference r e))
rl-decode-from-distance = decode?-from-distance R.rl13 4 1
  (distanceLower-sound R.rl13 4 rl-lower) (s≤s (s≤s (s≤s z≤n)))

open import Coding.Vector.Rank.FullCertificate
open import Data.Vec.Base using (_∷_; []; _++_; lookup)
import Data.Fin.Base as Fin

steane-full-row-check : checkFullRows S.steane 1 3 S.logicalX ≡ true
steane-full-row-check = refl
steane-full-row-verified : Verified S.steane 1 3 S.logicalX
steane-full-row-verified = checkFullRows-sound S.steane 1 3 S.logicalX steane-full-row-check

rl-full-row-check : checkFullRows R.rl13 1 4 R.logicalX ≡ true
rl-full-row-check = refl
rl-full-row-verified : Verified R.rl13 1 4 R.logicalX
rl-full-row-verified = checkFullRows-sound R.rl13 1 4 R.logicalX rl-full-row-check

-- A repeated row is valid but not full-row-rank.
redundantSteane : Code 7 4 3
redundantSteane = css (S.h ++ (lookup S.h Fin.zero ∷ [])) S.h

redundant-general-check : checkDistance redundantSteane 1 3 S.logicalX ≡ true
redundant-general-check = refl
redundant-full-row-check : checkFullRows redundantSteane 1 3 S.logicalX ≡ Data.Bool.Base.false
redundant-full-row-check = refl
