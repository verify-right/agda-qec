{-# OPTIONS --safe --without-K #-}
module Sat.CircuitExpr where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; _xor_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.CSS using (Bits)
open import Sat.CircuitCNF

data Bop : Set where
  andᵇ orᵇ xorᵇ : Bop

apply : Bop → Bool → Bool → Bool
apply andᵇ a b = a ∧ b
apply orᵇ a b = a ∨ b
apply xorᵇ a b = a xor b

gateOf : ∀ {n} → Bop → Fin n → Fin n → Gate n
gateOf andᵇ = conj
gateOf orᵇ = disj
gateOf xorᵇ = parity

gate-law : ∀ {n} (op : Bop) (i j : Fin n) (env : Bits n) →
  gateValue (gateOf op i j) env ≡ apply op (lookup env i) (lookup env j)
gate-law andᵇ i j env = refl
gate-law orᵇ i j env = refl
gate-law xorᵇ i j env = refl

data Expr (n : ℕ) : Set where
  atom : Fin n → Expr n
  lit : Bool → Expr n
  inv : Expr n → Expr n
  bin : Bop → Expr n → Expr n → Expr n

eval : ∀ {n} → (Fin n → Bool) → Expr n → Bool
eval env (atom i) = env i
eval env (lit b) = b
eval env (inv e) = not (eval env e)
eval env (bin op a b) = apply op (eval env a) (eval env b)

eval-cong : ∀ {n} (e : Expr n) (f g : Fin n → Bool) →
  ((i : Fin n) → f i ≡ g i) → eval f e ≡ eval g e
eval-cong (atom i) f g eq = eq i
eval-cong (lit b) f g eq = refl
eval-cong (inv e) f g eq = cong not (eval-cong e f g eq)
eval-cong (bin op a b) f g eq =
  cong₂ (apply op) (eval-cong a f g eq) (eval-cong b f g eq)

-- The compiler constructs both a straight-line program and its correctness
-- proof. The input-variable renaming stays explicit during recursive calls.
record Compiled {base n : ℕ} (e : Expr base) (ρ : Fin base → Fin n) : Set where
  constructor compiled
  field
    variables : ℕ
    program : Steps n variables
    output : Fin variables
    correct : (env : Bits n) →
      lookup (run program env) output ≡ eval (λ i → lookup env (ρ i)) e
open Compiled public

compile-under : ∀ {base n} (e : Expr base) (ρ : Fin base → Fin n) → Compiled e ρ
compile-under {n = n} (atom i) ρ = compiled n done (ρ i) (λ env → refl)
compile-under {n = n} (lit b) ρ = compiled (suc n) (step (constant b) done) zero (λ env → refl)
compile-under (inv e) ρ with compile-under e ρ
... | compiled m p i hp = compiled (suc m) (p then step (invert i) done) zero λ env →
  trans (cong (λ a → lookup a zero) (run-then p (step (invert i) done) env))
    (cong not (hp env))
compile-under (bin op a b) ρ with compile-under a ρ
... | compiled m p i hp with compile-under b (λ x → shift p (ρ x))
... | compiled k q j hq = compiled (suc k)
  ((p then q) then step (gateOf op (shift q i) j) done) zero λ env →
    let pq = p then q
        g = gateOf op (shift q i) j
        before = run q (run p env)
        left = trans (shift-preserves q (run p env) i) (hp env)
        right = trans (hq (run p env))
          (eval-cong b (λ x → lookup (run p env) (shift p (ρ x)))
            (λ x → lookup env (ρ x)) (λ x → shift-preserves p env (ρ x)))
    in trans (cong (λ res → lookup res zero) (run-then pq (step g done) env))
      (trans (cong (gateValue g) (run-then p q env))
        (trans (gate-law op (shift q i) j before) (cong₂ (apply op) left right)))

compile : ∀ {n} (e : Expr n) → Compiled e (λ i → i)
compile e = compile-under e (λ i → i)
