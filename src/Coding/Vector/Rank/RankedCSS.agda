{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.RankedCSS where

open import Data.Bool.Base using (Bool; true; _∧_; not)
open import Data.Nat.Base using (ℕ; zero; _+_; _∸_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCertificate
open import Coding.Vector.Rank.Dual

-- This payload does not evaluate the reference rank definition.
checkClaimedRanks : ∀ {n rx rz} → Code n rx rz → ℕ → ℕ → ℕ → ℕ → Vec Pauli n → Bool
checkClaimedRanks {n} c rankX rankZ k d w = commutes c ∧
  (natLe (rankX + rankZ) n ∧
  (natEq (n ∸ (rankX + rankZ)) k ∧
  (not (natEq d zero) ∧
  (distanceLower c d ∧ (logical c w ∧ (natEq (weight w) d ∧ true))))))

checkRankedCSS : ∀ {n rx rz rankX rankZ} → (c : Code n rx rz) →
  RankCertificate n rx rankX → RankCertificate n rz rankZ → ℕ → ℕ → Vec Pauli n → Bool
checkRankedCSS {rankX = rankX} {rankZ} c certX certZ k d w = rankCheck (hx c) certX ∧
  (rankCheck (hz c) certZ ∧ checkClaimedRanks c rankX rankZ k d w)

claims-agree : ∀ {n rx rz} (c : Code n rx rz) (rankX rankZ k d : ℕ) (w : Vec Pauli n) →
  rank (hx c) ≡ rankX → rank (hz c) ≡ rankZ →
  checkClaimedRanks c rankX rankZ k d w ≡ checkDistance c k d w
claims-agree c rankX rankZ k d w xeq zeq rewrite xeq | zeq = refl

checkRankedCSS-sound : ∀ {n rx rz rankX rankZ} (c : Code n rx rz)
  (certX : RankCertificate n rx rankX) (certZ : RankCertificate n rz rankZ)
  (k d : ℕ) (w : Vec Pauli n) → checkRankedCSS c certX certZ k d w ≡ true → Verified c k d w
checkRankedCSS-sound {rankX = rankX} {rankZ} c certX certZ k d w h =
  let x = rankCheck (hx c) certX
      z = rankCheck (hz c) certZ
      payload = checkClaimedRanks c rankX rankZ k d w
      hx-ok = and-left {a = x} {b = z ∧ payload} h
      tail-ok = and-right {a = x} {b = z ∧ payload} h
      hz-ok = and-left {a = z} {b = payload} tail-ok
      payload-ok = and-right {a = z} {b = payload} tail-ok
  in checkDistance-sound c k d w (trans
    (sym (claims-agree c rankX rankZ k d w (rankCheck-sound (hx c) certX hx-ok)
      (rankCheck-sound (hz c) certZ hz-ok))) payload-ok)
