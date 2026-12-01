{-# OPTIONS --safe --without-K #-}
module Sat.CSSCNF where

open import Data.Bool.Base using (Bool; true)
open import Data.Nat.Base using (ℕ; _*_; _<_; _≤_; pred)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; concat; map)
import Data.Vec.Properties as Vec
import Data.Fin.Base as Fin
open import Data.List.Base using (List)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (and-intro; not-false; vecEq-complete; not-stabilizer-boolean)
open import Coding.Vector.DistanceCorrection using (DistanceAtLeast; noLogical⇒distance)
open import Coding.Vector.Separation
open import Sat.CircuitCNF
open import Sat.CircuitExpr
open import Sat.CSSExpression
import Sat.Resolution as Sat

-- Four n-bit input blocks: X/Z components and two dual separators.
xRow zRow wRow uRow : Fin.Fin 4
xRow = Fin.zero
zRow = Fin.suc Fin.zero
wRow = Fin.suc (Fin.suc Fin.zero)
uRow = Fin.suc (Fin.suc (Fin.suc Fin.zero))

input : ∀ {n} → Fin.Fin 4 → Vec (Expr (4 * n)) n
input i = tabulate (λ j → atom (Fin.combine i j))

vec-ext : ∀ {n} (xs ys : Bits n) → ((i : Fin.Fin n) → lookup xs i ≡ lookup ys i) → xs ≡ ys
vec-ext [] [] h = refl
vec-ext (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h Fin.zero)
  (vec-ext xs ys (λ i → h (Fin.suc i)))

input-value : ∀ {n} (blocks : Vec (Bits n) 4) (i : Fin.Fin 4) →
  valueBits (lookup (concat blocks)) (input i) ≡ lookup blocks i
input-value blocks i = vec-ext _ _ λ j → trans
  (Vec.lookup-map j (eval (lookup (concat blocks))) (input i))
  (trans (cong (eval (lookup (concat blocks)))
    (Vec.lookup∘tabulate (λ k → atom (Fin.combine i k)) j))
    (Vec.lookup-concat blocks i j))

expression : ∀ {n rx rz} → Code n rx rz → ℕ → Expr (4 * n)
expression c d = cssExpr c (pred d) (input xRow) (input zRow) (input wRow) (input uRow)

-- Keep the compiled circuit abstract while proving its general correctness.
-- The concrete instantiation below uses the checked compiler, with no extra
-- premise. This also avoids repeated symbolic unfolding by the type checker.
module For {n rx rz} (c : Code n rx rz) (d : ℕ)
  (built : Compiled (expression c d) (λ i → i)) where

  numVars : ℕ
  numVars = variables built

  cssCNF : List (Sat.Clause numVars)
  cssCNF = formula (program built) (output built)

  satisfying-input : (e : Vec Pauli n) (w u : Bits n) → weight e ≤ pred d → logical c e ≡ true →
    ((Orthogonal (hx c) w × (dot w (map xBit e) ≡ true)) ⊎
     (Orthogonal (hz c) u × (dot u (map zBit e) ≡ true))) →
    Σ (Bits numVars) (λ a → Sat.formulaValue a cssCNF ≡ true)
  satisfying-input e w u bound log sep =
    let blocks = map xBit e ∷ map zBit e ∷ w ∷ u ∷ []
        env = concat blocks
        p = program built
        out = output built
        ok = cssExpr-valid c (pred d) (lookup env) e (input xRow) (input zRow)
          (input wRow) (input uRow) w u (input-value blocks xRow) (input-value blocks zRow)
          (input-value blocks wRow) (input-value blocks uRow) bound log sep
    in run p env , formula-valid p out env (trans (correct built env) ok)

  separation⇒satisfiable : (e : Vec Pauli n) → weight e < d → logical c e ≡ true →
    Separator (hx c) (map xBit e) ⊎ Separator (hz c) (map zBit e) →
    Σ (Bits numVars) (λ a → Sat.formulaValue a cssCNF ≡ true)
  separation⇒satisfiable e bound log (inj₁ (w , (orth , hit))) =
    satisfying-input e w (zeros n) (Nat.<⇒≤pred bound) log (inj₁ (orth , hit))
  separation⇒satisfiable e bound log (inj₂ (u , (orth , hit))) =
    satisfying-input e (zeros n) u (Nat.<⇒≤pred bound) log (inj₂ (orth , hit))

  -- Every low-weight logical error yields a model of the generated formula.
  low-error⇒satisfiable : (e : Vec Pauli n) → weight e < d → logical c e ≡ true →
    Σ (Bits numVars) (λ a → Sat.formulaValue a cssCNF ≡ true)
  low-error⇒satisfiable e bound log =
    separation⇒satisfiable e bound log (nonstabilizer-separates c e log)

  unsat⇒distance :
    ((a : Bits numVars) → Sat.formulaValue a cssCNF ≡ true → ⊥) → DistanceAtLeast c d
  unsat⇒distance unsat = noLogical⇒distance c d λ e bound sx sz nontrivial →
    let log = and-intro (and-intro (vecEq-complete (synX c e) (zeros rx) sx)
          (vecEq-complete (synZ c e) (zeros rz) sz))
          (not-false (not-stabilizer-boolean c e nontrivial))
    in applyUnsat (low-error⇒satisfiable e bound log)
    where
    applyUnsat : Σ (Bits numVars) (λ a → Sat.formulaValue a cssCNF ≡ true) → ⊥
    applyUnsat (a , sat) = unsat a sat

  -- Uses the checked resolution kernel of Sat.Resolution; no SAT solver is trusted.
  resolution⇒distance : (p : Sat.Proof cssCNF) → Sat.check p ≡ true → DistanceAtLeast c d
  resolution⇒distance p checked = unsat⇒distance (Sat.unsat p checked)

-- This module is the actual executable generated CSS formula, with all
-- soundness theorems instantiated using the existing constructive compiler.
module Actual {n rx rz} (c : Code n rx rz) (d : ℕ) = For c d (compile (expression c d))
