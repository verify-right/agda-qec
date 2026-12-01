{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.Binary.Elimination where

open import Coding.Binary
open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Bool.Properties using (_≟_; xor-same)
open import Data.Fin.Properties using (any?)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; cong₂; trans; sym)
import Data.Empty

open import Data.Vec.Functional public using (tail) renaming (_∷_ to cons)

-- A pivot determines this coordinate from the remaining ones.
data Echelon : ℕ → Set where
  end : Echelon 0
  free : ∀ {n} → Echelon n → Echelon (N.suc n)
  pivot : ∀ {n} → Word n → Echelon n → Echelon (N.suc n)

open import Data.Unit.Base using (⊤; tt)
Fits : ∀ {n} → Echelon n → Word n → Set
Fits end x = ⊤
Fits (free e) x = Fits e (tail x)
Fits (pivot r e) x = (x F.zero ≡ dot r (tail x)) × Fits e (tail x)

record Reduction {m n} (H : Matrix m n) : Set where
  constructor reduced
  field
    shape : Echelon n
    forward : ∀ x → Kernel H x → Fits shape x
    backward : ∀ x → Fits shape x → Kernel H x
open Reduction public

-- Substitute the pivot expression in every remaining equation.
residual : ∀ {m n} (H : Matrix m (N.suc n)) → Fin m → Matrix m n
residual H p i with H i F.zero
... | false = tail (H i)
... | true = tail (H p) ⊞ tail (H i)

module Step {m n} (H : Matrix m (N.suc n)) (p : Fin m) (one : H p F.zero ≡ true) where
  value : Word (N.suc n) → Bool
  value x = dot (tail (H p)) (tail x)
  solve : ∀ x → Kernel H x → x F.zero ≡ value x
  solve x ker = xor-zero _ _ (trans
    (cong (λ b → (b ∧ x F.zero) xor value x) (sym one)) (ker p))

  substitute : ∀ x → x F.zero ≡ value x → ∀ i →
    apply (residual H p) (tail x) i ≡ apply H x i
  substitute x eq i with H i F.zero
  ... | false = refl
  ... | true = trans (dot-add-left (tail (H p)) (tail (H i)) (tail x))
                     (cong (_xor dot (tail (H i)) (tail x)) (sym eq))

eliminate : ∀ {m n} (H : Matrix m n) → Reduction H
eliminate {n = N.zero} H = reduced end (λ _ _ → tt) (λ _ _ _ → refl)
eliminate {n = N.suc n} H with any? (λ i → H i F.zero ≟ true)
... | no none = reduced (free (shape rec))
    (λ x k → forward rec (tail x) (λ i → trans (same x i) (k i)))
    (λ x fit i → trans (sym (same x i)) (backward rec (tail x) fit i))
  where
  rec = eliminate (λ i → tail (H i))
  same : ∀ x i → apply (λ t → tail (H t)) (tail x) i ≡ apply H x i
  same x i with H i F.zero in eq
  ... | false = refl
  ... | true = Data.Empty.⊥-elim (none (i , eq))
... | yes (p , one) = reduced (pivot (tail (H p)) (shape rec)) to from
  where
  open Step H p one
  rec = eliminate (residual H p)
  to : ∀ x → Kernel H x → Fits (pivot (tail (H p)) (shape rec)) x
  to x k = solve x k , forward rec (tail x) (λ i → trans (substitute x (solve x k) i) (k i))
  from : ∀ x → Fits (pivot (tail (H p)) (shape rec)) x → Kernel H x
  from x (eq , fit) i = trans (sym (substitute x eq i)) (backward rec (tail x) fit i)
