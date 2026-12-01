{-# OPTIONS --safe --without-K #-}
module Sat.ResolutionCSS where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.List.Base using (List)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCorrection
import Sat.Resolution as Sat

-- Required direction of a CSS-to-CNF encoding: every forbidden small
-- logical error must map to a satisfying assignment. A particular encoder
-- must supply this proof; the formula and encoder are not assumed correct.
EncodingSound : ∀ {n rx rz vars} → Code n rx rz → ℕ → List (Sat.Clause vars) →
  (Vec Pauli n → Bits vars) → Set
EncodingSound {n} c d clauses encode =
  (e : Vec Pauli n) → weight e < d → logical c e ≡ true → Sat.formulaValue (encode e) clauses ≡ true

-- Once an encoding is proved sound, a checked resolution refutation yields
-- a semantic distance bound, and the existing distance theorem gives correction.
resolution⇒distance : ∀ {n rx rz vars} (c : Code n rx rz) (d : ℕ)
  (clauses : List (Sat.Clause vars)) (encode : Vec Pauli n → Bits vars) →
  EncodingSound c d clauses encode → (p : Sat.Proof clauses) → Sat.check p ≡ true →
  DistanceAtLeast c d
resolution⇒distance {rx = rx} {rz} c d clauses encode encoding p checked =
  noLogical⇒distance c d λ e bound sx sz nontrivial →
    Sat.unsat p checked (encode e) (encoding e bound
      (and-intro (and-intro (vecEq-complete (synX c e) (zeros rx) sx)
        (vecEq-complete (synZ c e) (zeros rz) sz))
        (not-false (not-stabilizer-boolean c e nontrivial))))
