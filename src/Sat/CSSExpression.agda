{-# OPTIONS --safe --without-K #-}
module Sat.CSSExpression where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s; _*_)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; concat)
import Data.Vec.Properties as Vec
import Data.Fin.Base as Fin
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (and-intro; not-false)
open import Sat.CircuitExpr
open import Coding.Vector.Separation

infixr 5 _andᴱ_ _orᴱ_ _xorᴱ_
_andᴱ_ _orᴱ_ _xorᴱ_ : ∀ {v} → Expr v → Expr v → Expr v
_andᴱ_ = bin andᵇ
_orᴱ_ = bin orᵇ
_xorᴱ_ = bin xorᵇ

-- The vectors of expressions are evaluated into the actual error and
-- separator coordinates. Matrices are those of Coding.Vector.CSS.
valueBits : ∀ {v n} → (Fin.Fin v → Bool) → Vec (Expr v) n → Bits n
valueBits env = map (eval env)

dotConst : ∀ {v n} → Bits n → Vec (Expr v) n → Expr v
dotConst [] [] = lit false
dotConst (false ∷ row) (x ∷ xs) = dotConst row xs
dotConst (true ∷ row) (x ∷ xs) = x xorᴱ dotConst row xs

dotConst-correct : ∀ {v n} (env : Fin.Fin v → Bool) (row : Bits n) (xs : Vec (Expr v) n) →
  eval env (dotConst row xs) ≡ dot row (valueBits env xs)
dotConst-correct env [] [] = refl
dotConst-correct env (false ∷ row) (x ∷ xs) = dotConst-correct env row xs
dotConst-correct env (true ∷ row) (x ∷ xs) = cong (eval env x xor_) (dotConst-correct env row xs)

dotExpr : ∀ {v n} → Vec (Expr v) n → Vec (Expr v) n → Expr v
dotExpr [] [] = lit false
dotExpr (x ∷ xs) (y ∷ ys) = (x andᴱ y) xorᴱ dotExpr xs ys

dotExpr-correct : ∀ {v n} (env : Fin.Fin v → Bool) (xs ys : Vec (Expr v) n) →
  eval env (dotExpr xs ys) ≡ dot (valueBits env xs) (valueBits env ys)
dotExpr-correct env [] [] = refl
dotExpr-correct env (x ∷ xs) (y ∷ ys) = cong ((eval env x ∧ eval env y) xor_)
  (dotExpr-correct env xs ys)

orthExpr : ∀ {v m n} → Matrix m n → Vec (Expr v) n → Expr v
orthExpr [] xs = lit true
orthExpr (row ∷ rows) xs = inv (dotConst row xs) andᴱ orthExpr rows xs

orthExpr-correct : ∀ {v m n} (env : Fin.Fin v → Bool) (rows : Matrix m n)
  (xs : Vec (Expr v) n) →
  eval env (orthExpr rows xs) ≡ every (λ row → not (dot row (valueBits env xs))) rows
orthExpr-correct env [] xs = refl
orthExpr-correct env (row ∷ rows) xs = cong₂ _∧_
  (cong not (dotConst-correct env row xs)) (orthExpr-correct env rows xs)

-- A direct recursive cardinality formula. Its size is polynomial for a
-- fixed weight bound but can be exponential when that bound grows with n.
weightExpr : ∀ {v n} → ℕ → Vec (Expr v) n → Vec (Expr v) n → Expr v
weightExpr t [] [] = lit true
weightExpr zero (x ∷ xs) (z ∷ zs) = inv (x orᴱ z) andᴱ weightExpr zero xs zs
weightExpr (suc t) (x ∷ xs) (z ∷ zs) =
  (inv (x orᴱ z) andᴱ weightExpr (suc t) xs zs) orᴱ
  ((x orᴱ z) andᴱ weightExpr t xs zs)

weight-valid : ∀ {v n} (env : Fin.Fin v → Bool) (t : ℕ) (e : Vec Pauli n)
  (xs zs : Vec (Expr v) n) → valueBits env xs ≡ map xBit e →
  valueBits env zs ≡ map zBit e → weight e ≤ t → eval env (weightExpr t xs zs) ≡ true
weight-valid env t [] [] [] hx hz bound = refl
weight-valid env zero (I ∷ es) (x ∷ xs) (z ∷ zs) hx hz bound
  rewrite Vec.∷-injectiveˡ hx | Vec.∷-injectiveˡ hz =
  weight-valid env zero es xs zs (Vec.∷-injectiveʳ hx) (Vec.∷-injectiveʳ hz) bound
weight-valid env zero (X ∷ es) (x ∷ xs) (z ∷ zs) hx hz ()
weight-valid env zero (Y ∷ es) (x ∷ xs) (z ∷ zs) hx hz ()
weight-valid env zero (Z ∷ es) (x ∷ xs) (z ∷ zs) hx hz ()
weight-valid env (suc t) (I ∷ es) (x ∷ xs) (z ∷ zs) hx hz bound
  rewrite Vec.∷-injectiveˡ hx | Vec.∷-injectiveˡ hz =
  or-left (weight-valid env (suc t) es xs zs (Vec.∷-injectiveʳ hx) (Vec.∷-injectiveʳ hz) bound)
weight-valid env (suc t) (X ∷ es) (x ∷ xs) (z ∷ zs) hx hz (s≤s bound)
  rewrite Vec.∷-injectiveˡ hx =
  weight-valid env t es xs zs (Vec.∷-injectiveʳ hx) (Vec.∷-injectiveʳ hz) bound
weight-valid env (suc t) (Y ∷ es) (x ∷ xs) (z ∷ zs) hx hz (s≤s bound)
  rewrite Vec.∷-injectiveˡ hx =
  weight-valid env t es xs zs (Vec.∷-injectiveʳ hx) (Vec.∷-injectiveʳ hz) bound
weight-valid env (suc t) (Z ∷ es) (x ∷ xs) (z ∷ zs) hx hz (s≤s bound)
  rewrite Vec.∷-injectiveˡ hx | Vec.∷-injectiveˡ hz =
  weight-valid env t es xs zs (Vec.∷-injectiveʳ hx) (Vec.∷-injectiveʳ hz) bound

syndrome-every : ∀ {m n} (rows : Matrix m n) (v : Bits n) →
  vecEq (map (λ row → dot row v) rows) (zeros m) ≡ true →
  every (λ row → not (dot row v)) rows ≡ true
syndrome-every [] v h = refl
syndrome-every (row ∷ rows) v h =
  both-true (not-false (bitEq-sound (and-left h))) (syndrome-every rows v (and-right h))

orth-every : ∀ {m n} (rows : Matrix m n) (w : Bits n) → Orthogonal rows w →
  every (λ row → not (dot row w)) rows ≡ true
orth-every [] w orth = refl
orth-every (row ∷ rows) w orth = both-true
  (not-false (trans (sym (dot-comm w row)) (orth Fin.zero)))
  (orth-every rows w (λ i → orth (Fin.suc i)))

orth-from-syndrome : ∀ {v m n} (env : Fin.Fin v → Bool) (rows : Matrix m n)
  (xs : Vec (Expr v) n) (bits : Bits n) → valueBits env xs ≡ bits →
  vecEq (map (λ row → dot row bits) rows) (zeros m) ≡ true →
  eval env (orthExpr rows xs) ≡ true
orth-from-syndrome env rows xs bits eq h = trans (orthExpr-correct env rows xs)
  (trans (cong (λ b → every (λ row → not (dot row b)) rows) eq) (syndrome-every rows bits h))

separator-expression : ∀ {v m n} (env : Fin.Fin v → Bool) (rows : Matrix m n)
  (xs ws : Vec (Expr v) n) (bits witness : Bits n) →
  valueBits env xs ≡ bits → valueBits env ws ≡ witness →
  Orthogonal rows witness → dot witness bits ≡ true →
  eval env (orthExpr rows ws andᴱ dotExpr ws xs) ≡ true
separator-expression env rows xs ws bits witness ex ew orth hit = both-true
  (trans (orthExpr-correct env rows ws)
    (trans (cong (λ b → every (λ row → not (dot row b)) rows) ew) (orth-every rows witness orth)))
  (trans (dotExpr-correct env ws xs) (trans (cong₂ dot ew ex) hit))

not-and-split : (a b : Bool) → not (a ∧ b) ≡ true → (a ≡ false) ⊎ (b ≡ false)
not-and-split false b h = inj₁ refl
not-and-split true false h = inj₂ refl
not-and-split true true ()

nonstabilizer-separates : ∀ {n rx rz} (c : Code n rx rz) (e : Vec Pauli n) →
  logical c e ≡ true →
  Separator (hx c) (map xBit e) ⊎ Separator (hz c) (map zBit e)
nonstabilizer-separates c e h with not-and-split
  (inSpan (hx c) (map xBit e)) (inSpan (hz c) (map zBit e)) (and-right h)
... | inj₁ x-out = inj₁ (separate (hx c) (map xBit e) x-out)
... | inj₂ z-out = inj₂ (separate (hz c) (map zBit e) z-out)

cssExpr : ∀ {v n rx rz} → Code n rx rz → ℕ →
  Vec (Expr v) n → Vec (Expr v) n → Vec (Expr v) n → Vec (Expr v) n → Expr v
cssExpr c t xs zs ws us = orthExpr (hz c) xs andᴱ
  (orthExpr (hx c) zs andᴱ
  (weightExpr t xs zs andᴱ
  ((orthExpr (hx c) ws andᴱ dotExpr ws xs) orᴱ (orthExpr (hz c) us andᴱ dotExpr us zs))))

cssExpr-valid : ∀ {v n rx rz} (c : Code n rx rz) (t : ℕ) (env : Fin.Fin v → Bool)
  (e : Vec Pauli n) (xs zs ws us : Vec (Expr v) n) (w u : Bits n) →
  valueBits env xs ≡ map xBit e → valueBits env zs ≡ map zBit e →
  valueBits env ws ≡ w → valueBits env us ≡ u →
  weight e ≤ t → logical c e ≡ true →
  ((Orthogonal (hx c) w × (dot w (map xBit e) ≡ true)) ⊎
   (Orthogonal (hz c) u × (dot u (map zBit e) ≡ true))) →
  eval env (cssExpr c t xs zs ws us) ≡ true
cssExpr-valid c t env e xs zs ws us w u ex ez ew eu bound logical-ok sep =
  both-true (orth-from-syndrome env (hz c) xs (map xBit e) ex hz-zero)
  (both-true (orth-from-syndrome env (hx c) zs (map zBit e) ez hx-zero)
  (both-true (weight-valid env t e xs zs ex ez bound) (one-side sep)))
  where
  detected : undetectable c e ≡ true
  detected = and-left {a = undetectable c e} {b = not (stabilizer c e)} logical-ok

  hx-zero : vecEq (synX c e) (zeros _) ≡ true
  hx-zero = and-left {a = vecEq (synX c e) (zeros _)} {b = vecEq (synZ c e) (zeros _)} detected

  hz-zero : vecEq (synZ c e) (zeros _) ≡ true
  hz-zero = and-right {a = vecEq (synX c e) (zeros _)} {b = vecEq (synZ c e) (zeros _)} detected

  one-side : ((Orthogonal (hx c) w × (dot w (map xBit e) ≡ true)) ⊎
    (Orthogonal (hz c) u × (dot u (map zBit e) ≡ true))) →
    eval env ((orthExpr (hx c) ws andᴱ dotExpr ws xs) orᴱ
    (orthExpr (hz c) us andᴱ dotExpr us zs)) ≡ true
  one-side (inj₁ (orth , hit)) = or-left (separator-expression env (hx c) xs ws (map xBit e) w ex ew orth hit)
  one-side (inj₂ (orth , hit)) = or-right (separator-expression env (hz c) zs us (map zBit e) u ez eu orth hit)
