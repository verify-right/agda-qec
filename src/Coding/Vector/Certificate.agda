{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Certificate where

open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; pred)
open import Data.Vec.Base using (Vec; map; lookup)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS as CSS

and-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
and-intro refl refl = refl

false≠true : false ≡ true → ⊥
false≠true ()

not-false : ∀ {b} → b ≡ false → not b ≡ true
not-false refl = refl

vecEq-complete : ∀ {n} (a b : Bits n) → a ≡ b → vecEq a b ≡ true
vecEq-complete a .a refl = vecEq-refl a

StabilizerWitness : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Set
StabilizerWitness {rx = rx} {rz} c e =
  (Σ (Bits rx) (λ xs → lincomb (hx c) xs ≡ map xBit e)) ×
  (Σ (Bits rz) (λ zs → lincomb (hz c) zs ≡ map zBit e))

stabilizer-sound : ∀ {n rx rz} (c : Code n rx rz) (e : Vec Pauli n) →
  stabilizer c e ≡ true → StabilizerWitness c e
stabilizer-sound c e h =
  span-sound (hx c) (map xBit e) (and-left h) , span-sound (hz c) (map zBit e) (and-right h)

stabilizer-complete : ∀ {n rx rz} (c : Code n rx rz) (e : Vec Pauli n) →
  StabilizerWitness c e → stabilizer c e ≡ true
stabilizer-complete c e ((xs , xp) , (zs , zp)) =
  and-intro (span-complete (hx c) (map xBit e) xs xp) (span-complete (hz c) (map zBit e) zs zp)

not-stabilizer-boolean : ∀ {n rx rz} (c : Code n rx rz) (e : Vec Pauli n) →
  (StabilizerWitness c e → ⊥) → stabilizer c e ≡ false
not-stabilizer-boolean c e notStab with stabilizer c e in st
... | false = refl
... | true = ⊥-elim (notStab (stabilizer-sound c e st))

syndromeEq-complete : ∀ {n rx rz} (c : Code n rx rz) (a b : Vec Pauli n) →
  synX c a ≡ synX c b → synZ c a ≡ synZ c b → syndromeEq c a b ≡ true
syndromeEq-complete c a b x z = and-intro
  (vecEq-complete (synX c a) (synX c b) x) (vecEq-complete (synZ c a) (synZ c b) z)

data All8 (a b c d e f g h : Bool) : Set where
  all8 : a ≡ true → b ≡ true → c ≡ true → d ≡ true → e ≡ true →
    f ≡ true → g ≡ true → h ≡ true → All8 a b c d e f g h

unpack8 : (a b c d e f g h : Bool) →
  a ∧ (b ∧ (c ∧ (d ∧ (e ∧ (f ∧ (g ∧ h)))))) ≡ true → All8 a b c d e f g h
unpack8 false b c d e f g h ()
unpack8 true false c d e f g h ()
unpack8 true true false d e f g h ()
unpack8 true true true false e f g h ()
unpack8 true true true true false f g h ()
unpack8 true true true true true false g h ()
unpack8 true true true true true true false h ()
unpack8 true true true true true true true false ()
unpack8 true true true true true true true true proof = all8 refl refl refl refl refl refl refl refl

positive : (d : ℕ) → not (natEq d zero) ≡ true → d ≡ zero → ⊥
positive zero () p
positive (suc d) h ()

record Verified {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) : Set where
  field
    commute : (i : Fin.Fin rx) (j : Fin.Fin rz) → dot (lookup (hx c) i) (lookup (hz c) j) ≡ false
    ranks-fit : rank (hx c) + rank (hz c) ≤ n
    k-formula : n ∸ (rank (hx c) + rank (hz c)) ≡ k
    d-positive : d ≡ zero → ⊥
    lower-bound : (e : Vec Pauli n) → weight e ≤ pred d → logical c e ≡ false
    witness-undetectable : undetectable c w ≡ true
    witness-nontrivial : StabilizerWitness c w → ⊥
    witness-weight : weight w ≡ d
    correct : (a b : Vec Pauli n) → weight a ≤ half (pred d) → weight b ≤ half (pred d) →
      synX c a ≡ synX c b → synZ c a ≡ synZ c b → StabilizerWitness c (difference a b)

-- Certificates differ only in how they establish the distance bound and the
-- correction property: `low` and `corr` are the conjuncts checked for them, and
-- `bounded` and `corrects` turn these into the two properties.
certify : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) (low corr : Bool) →
  ((d ≡ zero → ⊥) → low ≡ true →
    (e : Vec Pauli n) → weight e ≤ pred d → logical c e ≡ false) →
  ((d ≡ zero → ⊥) → low ≡ true → corr ≡ true →
    (a b : Vec Pauli n) → weight a ≤ half (pred d) → weight b ≤ half (pred d) →
    synX c a ≡ synX c b → synZ c a ≡ synZ c b → StabilizerWitness c (difference a b)) →
  commutes c ∧ (natLe (rank (hx c) + rank (hz c)) n ∧
    (natEq (n ∸ (rank (hx c) + rank (hz c))) k ∧ (not (natEq d zero) ∧
    (low ∧ (logical c w ∧ (natEq (weight w) d ∧ corr)))))) ≡ true →
  Verified c k d w
certify {n} c k d w low corr bounded corrects h with unpack8
  (commutes c) (natLe (rank (hx c) + rank (hz c)) n)
  (natEq (n ∸ (rank (hx c) + rank (hz c))) k) (not (natEq d zero))
  low (logical c w) (natEq (weight w) d) corr h
... | all8 cm fit keq pos lowt logw weq cort = record
  { commute = commutes-sound c cm
  ; ranks-fit = natLe-sound fit
  ; k-formula = natEq-sound keq
  ; d-positive = positive d pos
  ; lower-bound = bounded (positive d pos) lowt
  ; witness-undetectable = and-left logw
  ; witness-nontrivial = λ st → false≠true
      (trans (sym (not-true (and-right logw))) (stabilizer-complete c w st))
  ; witness-weight = natEq-sound weq
  ; correct = corrects (positive d pos) lowt cort
  }

check-sound : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) →
  check c k d w ≡ true → Verified c k d w
check-sound c k d w = certify c k d w (distanceLower c d) (correction c (half (pred d)))
  (λ _ → distance-lower-sound c d)
  (λ _ _ corr a b wa wb sx sz → stabilizer-sound c (difference a b)
    (correction-sound c (half (pred d)) corr a b wa wb (syndromeEq-complete c a b sx sz)))

-- The lower bound excludes all nontrivial zero-syndrome Pauli strings up to
-- d-1, stated using explicit row-span witnesses rather than checker booleans.
no-small-logical : ∀ {n rx rz} {c : Code n rx rz} {k d : ℕ} {w : Vec Pauli n} →
  Verified c k d w → (e : Vec Pauli n) → weight e ≤ pred d →
  synX c e ≡ CSS.zeros rx → synZ c e ≡ CSS.zeros rz → (StabilizerWitness c e → ⊥) → ⊥
no-small-logical {c = c} cert e bound sx sz nontrivial =
  false≠true (trans (sym (Verified.lower-bound cert e bound))
    (and-intro (and-intro (vecEq-complete (synX c e) (zeros _) sx)
      (vecEq-complete (synZ c e) (zeros _) sz))
      (not-false (not-stabilizer-boolean c e nontrivial))))
