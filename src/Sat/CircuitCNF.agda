{-# OPTIONS --safe --without-K #-}
module Sat.CircuitCNF where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; _xor_)
import Data.Bool.Properties as Bool
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.Finite using (both-true)
open import Coding.Vector.CSS using (Bits)
import Sat.Resolution as Sat

-- Each instruction adds one fresh variable at index zero.
data Gate (n : ℕ) : Set where
  constant : Bool → Gate n
  invert : Fin n → Gate n
  conj disj parity : Fin n → Fin n → Gate n

gateValue : ∀ {n} → Gate n → Bits n → Bool
gateValue (constant b) env = b
gateValue (invert i) env = not (lookup env i)
gateValue (conj i j) env = lookup env i ∧ lookup env j
gateValue (disj i j) env = lookup env i ∨ lookup env j
gateValue (parity i j) env = lookup env i xor lookup env j

unit : ∀ {n} → Sat.Lit n → List (Sat.Clause n)
unit p = (p ∷ []) ∷ []

gateCNF : ∀ {n} → Gate n → List (Sat.Clause (suc n))
gateCNF (constant true) = unit (Sat.pos zero)
gateCNF (constant false) = unit (Sat.neg zero)
gateCNF (invert i) =
  (Sat.neg zero ∷ Sat.neg (suc i) ∷ []) ∷
  (Sat.pos zero ∷ Sat.pos (suc i) ∷ []) ∷ []
gateCNF (conj i j) =
  (Sat.neg zero ∷ Sat.pos (suc i) ∷ []) ∷
  (Sat.neg zero ∷ Sat.pos (suc j) ∷ []) ∷
  (Sat.pos zero ∷ Sat.neg (suc i) ∷ Sat.neg (suc j) ∷ []) ∷ []
gateCNF (disj i j) =
  (Sat.pos zero ∷ Sat.neg (suc i) ∷ []) ∷
  (Sat.pos zero ∷ Sat.neg (suc j) ∷ []) ∷
  (Sat.neg zero ∷ Sat.pos (suc i) ∷ Sat.pos (suc j) ∷ []) ∷ []
gateCNF (parity i j) =
  (Sat.pos (suc i) ∷ Sat.pos (suc j) ∷ Sat.neg zero ∷ []) ∷
  (Sat.pos (suc i) ∷ Sat.neg (suc j) ∷ Sat.pos zero ∷ []) ∷
  (Sat.neg (suc i) ∷ Sat.pos (suc j) ∷ Sat.pos zero ∷ []) ∷
  (Sat.neg (suc i) ∷ Sat.neg (suc j) ∷ Sat.neg zero ∷ []) ∷ []

gate-valid : ∀ {n} (g : Gate n) (env : Bits n) →
  Sat.formulaValue (gateValue g env ∷ env) (gateCNF g) ≡ true
gate-valid (constant true) env = refl
gate-valid (constant false) env = refl
gate-valid (invert i) env with lookup env i
... | false = refl
... | true = refl
gate-valid (conj i j) env with lookup env i | lookup env j
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl
gate-valid (disj i j) env with lookup env i | lookup env j
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl
gate-valid (parity i j) env with lookup env i | lookup env j
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl

-- A straight-line Boolean circuit; input variables are shifted at each step.
data Steps : ℕ → ℕ → Set where
  done : ∀ {n} → Steps n n
  step : ∀ {n m} → Gate n → Steps (suc n) m → Steps n m

_then_ : ∀ {n m k} → Steps n m → Steps m k → Steps n k
done then q = q
(step g p) then q = step g (p then q)

shift : ∀ {n m} → Steps n m → Fin n → Fin m
shift done i = i
shift (step g p) i = shift p (suc i)

run : ∀ {n m} → Steps n m → Bits n → Bits m
run done env = env
run (step g p) env = run p (gateValue g env ∷ env)

run-then : ∀ {n m k} (p : Steps n m) (q : Steps m k) (env : Bits n) →
  run (p then q) env ≡ run q (run p env)
run-then done q env = refl
run-then (step g p) q env = run-then p q (gateValue g env ∷ env)

shift-preserves : ∀ {n m} (p : Steps n m) (env : Bits n) (i : Fin n) →
  lookup (run p env) (shift p i) ≡ lookup env i
shift-preserves done env i = refl
shift-preserves (step g p) env i = shift-preserves p (gateValue g env ∷ env) (suc i)

renameLit : ∀ {n m} → (Fin n → Fin m) → Sat.Lit n → Sat.Lit m
renameLit f (Sat.pos i) = Sat.pos (f i)
renameLit f (Sat.neg i) = Sat.neg (f i)

renameClause : ∀ {n m} → (Fin n → Fin m) → Sat.Clause n → Sat.Clause m
renameClause f [] = []
renameClause f (x ∷ xs) = renameLit f x ∷ renameClause f xs

renameFormula : ∀ {n m} → (Fin n → Fin m) → List (Sat.Clause n) → List (Sat.Clause m)
renameFormula f [] = []
renameFormula f (x ∷ xs) = renameClause f x ∷ renameFormula f xs

rename-value : ∀ {n m} (env : Bits n) (out : Bits m) (f : Fin n → Fin m) →
  ((i : Fin n) → lookup out (f i) ≡ lookup env i) → (x : Sat.Lit n) →
  Sat.value out (renameLit f x) ≡ Sat.value env x
rename-value env out f h (Sat.pos i) = h i
rename-value env out f h (Sat.neg i) = cong not (h i)

rename-clause : ∀ {n m} (env : Bits n) (out : Bits m) (f : Fin n → Fin m) →
  ((i : Fin n) → lookup out (f i) ≡ lookup env i) → (c : Sat.Clause n) →
  Sat.clauseValue out (renameClause f c) ≡ Sat.clauseValue env c
rename-clause env out f h [] = refl
rename-clause env out f h (x ∷ xs) =
  cong₂ _∨_ (rename-value env out f h x) (rename-clause env out f h xs)

rename-formula : ∀ {n m} (env : Bits n) (out : Bits m) (f : Fin n → Fin m) →
  ((i : Fin n) → lookup out (f i) ≡ lookup env i) → (cs : List (Sat.Clause n)) →
  Sat.formulaValue out (renameFormula f cs) ≡ Sat.formulaValue env cs
rename-formula env out f h [] = refl
rename-formula env out f h (c ∷ cs) =
  cong₂ _∧_ (rename-clause env out f h c) (rename-formula env out f h cs)

formula-append : ∀ {n} (env : Bits n) (p q : List (Sat.Clause n)) →
  Sat.formulaValue env (p ++ q) ≡ (Sat.formulaValue env p ∧ Sat.formulaValue env q)
formula-append env [] q = refl
formula-append env (c ∷ p) q = trans
  (cong (Sat.clauseValue env c ∧_) (formula-append env p q))
  (sym (Bool.∧-assoc (Sat.clauseValue env c) (Sat.formulaValue env p) (Sat.formulaValue env q)))

constraints : ∀ {n m} → Steps n m → List (Sat.Clause m)
constraints done = []
constraints (step g p) = renameFormula (shift p) (gateCNF g) ++ constraints p

constraints-valid : ∀ {n m} (p : Steps n m) (env : Bits n) →
  Sat.formulaValue (run p env) (constraints p) ≡ true
constraints-valid done env = refl
constraints-valid (step g p) env = trans
  (formula-append (run p next) (renameFormula (shift p) (gateCNF g)) (constraints p))
  (both-true
    (trans (rename-formula next (run p next) (shift p) (shift-preserves p next) (gateCNF g))
      (gate-valid g env))
    (constraints-valid p next))
  where
  next = gateValue g env ∷ env

formula : ∀ {n m} → Steps n m → Fin m → List (Sat.Clause m)
formula p output = constraints p ++ unit (Sat.pos output)

unit-pos-valid : ∀ {n} (env : Bits n) (i : Fin n) →
  lookup env i ≡ true → Sat.formulaValue env (unit (Sat.pos i)) ≡ true
unit-pos-valid env i h = trans (cong (λ x → (x ∨ false) ∧ true) h) refl

formula-valid : ∀ {n m} (p : Steps n m) (output : Fin m) (env : Bits n) →
  lookup (run p env) output ≡ true → Sat.formulaValue (run p env) (formula p output) ≡ true
formula-valid p output env h =
  trans (formula-append (run p env) (constraints p) (unit (Sat.pos output)))
    (both-true (constraints-valid p env) (unit-pos-valid (run p env) output h))
