{-# OPTIONS --safe --without-K #-}
module Sat.Examples.ResolutionCSS where

open import Data.Bool.Base using (true; false; _∧_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_)
import Data.Vec.Base as V
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (and-intro)
import Sat.Resolution as Sat

-- Three-bit repetition: two Z checks, no X stabilizers. This only addresses
-- X-only errors; the complete quantum code has a weight-one Z logical.
r0 : Bits 3
r0 = V._∷_ true (V._∷_ true (V._∷_ false V.[]))
r1 : Bits 3
r1 = V._∷_ false (V._∷_ true (V._∷_ true V.[]))
repetition : Code 3 0 2
repetition = css V.[] (V._∷_ r0 (V._∷_ r1 V.[]))

xOnlyBit : Data.Bool.Base.Bool → Pauli
xOnlyBit false = I
xOnlyBit true = X

xOnly : Bits 3 → V.Vec Pauli 3
xOnly = V.map xOnlyBit

-- p=q, q=r, p∨q∨r, and ¬(p∧q∧r).
formula : List (Sat.Clause 3)
formula = (Sat.neg zero ∷ Sat.pos (suc zero) ∷ []) ∷
          (Sat.pos zero ∷ Sat.neg (suc zero) ∷ []) ∷
          (Sat.neg (suc zero) ∷ Sat.pos (suc (suc zero)) ∷ []) ∷
          (Sat.pos (suc zero) ∷ Sat.neg (suc (suc zero)) ∷ []) ∷
          (Sat.pos zero ∷ Sat.pos (suc zero) ∷ Sat.pos (suc (suc zero)) ∷ []) ∷
          (Sat.neg zero ∷ Sat.neg (suc zero) ∷ Sat.neg (suc (suc zero)) ∷ []) ∷ []

-- From the at-least-one clause derive p; from the at-most-two clause derive ¬p.
positive-p : Sat.Proof formula
positive-p = Sat.resolve (suc zero)
  (Sat.resolve (suc (suc zero))
    (Sat.resolve (suc zero) (Sat.input (suc (suc (suc (suc zero))))) (Sat.input (suc zero)))
    (Sat.input (suc (suc (suc zero)))))
  (Sat.input (suc zero))

negative-p : Sat.Proof formula
negative-p = Sat.resolve (suc zero) (Sat.input zero)
  (Sat.resolve (suc (suc zero)) (Sat.input (suc (suc zero)))
    (Sat.resolve (suc zero) (Sat.input zero) (Sat.input (suc (suc (suc (suc (suc zero))))))))

refutation : Sat.Proof formula
refutation = Sat.resolve zero positive-p negative-p

checked-refutation : Sat.check refutation ≡ true
checked-refutation = refl

-- For this fixed three-variable example the translation is checked by eight
-- Boolean cases. This is a small correctness demonstration, not a scalable
-- generic translation or a proof of the complete CSS distance.
bad : Bits 3 → Data.Bool.Base.Bool
bad x = natLe (weight (xOnly x)) 2 ∧ logical repetition (xOnly x)

translation : (x : Bits 3) → Sat.formulaValue x formula ≡ bad x
translation (V._∷_ false (V._∷_ false (V._∷_ false V.[]))) = refl
translation (V._∷_ false (V._∷_ false (V._∷_ true V.[]))) = refl
translation (V._∷_ false (V._∷_ true (V._∷_ false V.[]))) = refl
translation (V._∷_ false (V._∷_ true (V._∷_ true V.[]))) = refl
translation (V._∷_ true (V._∷_ false (V._∷_ false V.[]))) = refl
translation (V._∷_ true (V._∷_ false (V._∷_ true V.[]))) = refl
translation (V._∷_ true (V._∷_ true (V._∷_ false V.[]))) = refl
translation (V._∷_ true (V._∷_ true (V._∷_ true V.[]))) = refl

natLe-complete : ∀ {a b} → a ≤ b → natLe a b ≡ true
natLe-complete z≤n = refl
natLe-complete (s≤s p) = natLe-complete p

-- For every X-only Pauli supported on at most two qubits, the SAT
-- refutation rules out being a nontrivial logical for this CSS matrix.
x-only-bound : (x : Bits 3) → weight (xOnly x) ≤ 2 → logical repetition (xOnly x) ≡ true → ⊥
x-only-bound x bound logical = Sat.unsat refutation checked-refutation x
  (trans (translation x) (and-intro (natLe-complete bound) logical))
