{-# OPTIONS --safe --without-K #-}
module Sat.RankedCSS where

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; pred)
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCorrection
open import Coding.Vector.DistanceCertificate using (half-radius)
open import Coding.Vector.Rank.Dual
open import Sat.CircuitExpr using (Compiled)
open import Sat.CSSCNF using (expression)
import Sat.CSSCNF as CNF
import Sat.Resolution as Sat

-- Ranks come from rank certificates; the distance lower bound comes
-- separately from a checked refutation of the generated CNF.
checkClaims : ∀ {n rx rz} → Code n rx rz → ℕ → ℕ → ℕ → ℕ → Vec Pauli n → Bool
checkClaims {n} c rankX rankZ k d w = commutes c ∧
  (natLe (rankX + rankZ) n ∧ (natEq (n ∸ (rankX + rankZ)) k ∧
  (not (natEq d zero) ∧ (true ∧ (logical c w ∧ (natEq (weight w) d ∧ true))))))

checkWithRanks : ∀ {n rx rz rankX rankZ} → (c : Code n rx rz) →
  RankCertificate n rx rankX → RankCertificate n rz rankZ → ℕ → ℕ → Vec Pauli n → Bool
checkWithRanks {rankX = rankX} {rankZ} c cx cz k d w = rankCheck (hx c) cx ∧
  (rankCheck (hz c) cz ∧ checkClaims c rankX rankZ k d w)

claims-agree : ∀ {n rx rz} (c : Code n rx rz) (rankX rankZ k d : ℕ) (w : Vec Pauli n) →
  rank (hx c) ≡ rankX → rank (hz c) ≡ rankZ →
  checkClaims c rankX rankZ k d w ≡ checkClaims c (rank (hx c)) (rank (hz c)) k d w
claims-agree c rankX rankZ k d w xeq zeq rewrite xeq | zeq = refl

pred-bound : (d : ℕ) → (d ≡ zero → ⊥) → (w : ℕ) → w ≤ pred d → w < d
pred-bound zero nz w bound = ⊥-elim (nz refl)
pred-bound (suc d) nz w bound = s≤s bound

boolean-lower : ∀ {n rx rz} (c : Code n rx rz) (d : ℕ) → (d ≡ zero → ⊥) →
  DistanceAtLeast c d → (e : Vec Pauli n) → weight e ≤ pred d → logical c e ≡ false
boolean-lower {rx = rx} {rz} c d nz lower e bound with logical c e in logical-eq
... | false = refl
... | true = ⊥-elim (contradiction (lower e (pred-bound d nz (weight e) bound) sx sz))
  where
  undetected : undetectable c e ≡ true
  undetected = and-left {a = undetectable c e} {b = not (stabilizer c e)} logical-eq
  sx : synX c e ≡ zeros rx
  sx = vecEq-sound (synX c e) (zeros rx) (and-left undetected)
  sz : synZ c e ≡ zeros rz
  sz = vecEq-sound (synZ c e) (zeros rz) (and-right undetected)
  contradiction : StabilizerWitness c e → ⊥
  contradiction st = false≠true (trans (sym (not-true
    (and-right {a = undetectable c e} {b = not (stabilizer c e)} logical-eq)))
    (stabilizer-complete c e st))

checked⇒verified : ∀ {n rx rz rankX rankZ} (c : Code n rx rz)
  (cx : RankCertificate n rx rankX) (cz : RankCertificate n rz rankZ)
  (k d : ℕ) (w : Vec Pauli n) → DistanceAtLeast c d →
  checkWithRanks c cx cz k d w ≡ true → Verified c k d w
checked⇒verified {n} {rankX = rankX} {rankZ} c cx cz k d w lower h
  with unpack8 (commutes c) (natLe (rank (hx c) + rank (hz c)) n)
    (natEq (n ∸ (rank (hx c) + rank (hz c))) k) (not (natEq d zero)) true
    (logical c w) (natEq (weight w) d) true payload-ok
  where
  x-ok : rankCheck (hx c) cx ≡ true
  x-ok = and-left {a = rankCheck (hx c) cx}
    {b = rankCheck (hz c) cz ∧ checkClaims c rankX rankZ k d w} h
  tail-ok : rankCheck (hz c) cz ∧ checkClaims c rankX rankZ k d w ≡ true
  tail-ok = and-right {a = rankCheck (hx c) cx}
    {b = rankCheck (hz c) cz ∧ checkClaims c rankX rankZ k d w} h
  z-ok : rankCheck (hz c) cz ≡ true
  z-ok = and-left {a = rankCheck (hz c) cz} {b = checkClaims c rankX rankZ k d w} tail-ok
  claims-ok : checkClaims c rankX rankZ k d w ≡ true
  claims-ok = and-right {a = rankCheck (hz c) cz} {b = checkClaims c rankX rankZ k d w} tail-ok
  payload-ok : checkClaims c (rank (hx c)) (rank (hz c)) k d w ≡ true
  payload-ok = trans (sym (claims-agree c rankX rankZ k d w
    (rankCheck-sound (hx c) cx x-ok) (rankCheck-sound (hz c) cz z-ok))) claims-ok
... | all8 cm fit keq pos _ logw weq _ = record
  { commute = commutes-sound c cm
  ; ranks-fit = natLe-sound fit
  ; k-formula = natEq-sound keq
  ; d-positive = positive d pos
  ; lower-bound = boolean-lower c d (positive d pos) lower
  ; witness-undetectable = and-left logw
  ; witness-nontrivial = λ st → false≠true
      (trans (sym (not-true (and-right logw))) (stabilizer-complete c w st))
  ; witness-weight = natEq-sound weq
  ; correct = distance⇒correction c d (half (pred d)) lower (half-radius d (positive d pos))
  }

-- The compiled parameter is constructively supplied by `compile`; its
-- correctness proof is a field of Compiled, not an unverified assumption.
checked-refutation⇒verified : ∀ {n rx rz rankX rankZ} (c : Code n rx rz)
  (cx : RankCertificate n rx rankX) (cz : RankCertificate n rz rankZ)
  (k d : ℕ) (w : Vec Pauli n) (b : Compiled (expression c d) (λ i → i)) →
  (p : Sat.Proof (CNF.For.cssCNF c d b)) → Sat.check p ≡ true →
  checkWithRanks c cx cz k d w ≡ true → Verified c k d w
checked-refutation⇒verified c cx cz k d w b p p-ok claims =
  checked⇒verified c cx cz k d w (CNF.For.resolution⇒distance c d b p p-ok) claims
