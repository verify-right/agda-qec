{-# OPTIONS --safe --without-K #-}
-- CSS parameters from ranks computed by generic elimination over 𝔽₂.
--
-- `checkRankedCSS` takes a rank certificate for each check matrix.
-- Here the ranks are the pivot counts of `LinearAlgebra.Elimination`;
-- `Coding.Vector.Rank.Generic.rank≡elimination` identifies them with the
-- reference rank, so no certificate has to be written by hand.
module Coding.Vector.Rank.GenericCSS where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCertificate
open import Coding.Vector.Rank.RankedCSS using (checkClaimedRanks; claims-agree)
open import Coding.Vector.Rank.Generic using (module G; enc; rank≡elimination)

checkEliminated-sound : ∀ {n rx rz} (c : Code n rx rz) (rankX rankZ k d : ℕ) (w : Vec Pauli n) →
  G.Solve.rank (enc (hx c)) ≡ rankX → G.Solve.rank (enc (hz c)) ≡ rankZ →
  checkClaimedRanks c rankX rankZ k d w ≡ true → Verified c k d w
checkEliminated-sound c rankX rankZ k d w xrank zrank payload =
  checkDistance-sound c k d w
    (trans (sym (claims-agree c rankX rankZ k d w
      (trans (rank≡elimination (hx c)) xrank) (trans (rank≡elimination (hz c)) zrank))) payload)
