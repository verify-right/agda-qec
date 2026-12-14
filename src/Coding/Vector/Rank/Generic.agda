{-# OPTIONS --safe --without-K #-}
-- Rank of a Boolean matrix computed by generic elimination over 𝔽₂ = Fin 2.
module Coding.Vector.Rank.Generic where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (∃; Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

import LinearAlgebra.Elimination as Elimination
open import Coding.Vector.CSS
open import Coding.Vector.Separation using (dot-add-left)

𝔽₂ : CommutativeRing _ _
𝔽₂ = ring (modular 1) (from-yes (laws? (modular 1)))

inverse₂ : ∀ y → ¬ y ≡ 0F → ∃ λ z → CommutativeRing._*_ 𝔽₂ y z ≡ 1F
inverse₂ 0F ne = ⊥-elim (ne refl)
inverse₂ 1F _ = 1F , refl

nontrivial₂ : ¬ (_≡_ {A = Fin 2} 1F 0F)
nontrivial₂ ()

open CommutativeRing 𝔽₂ using (_+_; _*_)
module G = Elimination (CommutativeRing.isCommutativeRing 𝔽₂) _≟_ inverse₂

bit : Bool → Fin 2
bit false = 0F
bit true = 1F

unbit : Fin 2 → Bool
unbit 0F = false
unbit 1F = true

bit-unbit : ∀ x → bit (unbit x) ≡ x
bit-unbit 0F = refl
bit-unbit 1F = refl

unbit-bit : ∀ b → unbit (bit b) ≡ b
unbit-bit false = refl
unbit-bit true = refl

bit-injective : ∀ {a b} → bit a ≡ bit b → a ≡ b
bit-injective {a} {b} e = trans (sym (unbit-bit a)) (trans (cong unbit e) (unbit-bit b))

bit-xor : ∀ a b → bit (a xor b) ≡ bit a + bit b
bit-xor false false = refl
bit-xor false true = refl
bit-xor true false = refl
bit-xor true true = refl

bit-and : ∀ a b → bit (a ∧ b) ≡ bit a * bit b
bit-and false b = refl
bit-and true false = refl
bit-and true true = refl

------------------------------------------------------------------------
-- Pointwise laws

open CommutativeRing 𝔽₂ using (zeroˡ; *-identityˡ; +-identityˡ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid 𝔽₂) using (sum; sum-cong-≋)
open import Data.Vec.Properties using (lookup-replicate)

vec-ext : ∀ {n} {a b : Bits n} → (∀ j → lookup a j ≡ lookup b j) → a ≡ b
vec-ext {a = a} {b} e = trans (sym (tabulate∘lookup a)) (trans (tabulate-cong e) (tabulate∘lookup b))

lookup-add : ∀ {n} (a b : Bits n) j → lookup (add a b) j ≡ lookup a j xor lookup b j
lookup-add (x ∷ xs) (y ∷ ys) zero = refl
lookup-add (x ∷ xs) (y ∷ ys) (suc j) = lookup-add xs ys j

bit-dot : ∀ {n} (u v : Bits n) →
  bit (dot u v) ≡ G.dot (λ j → bit (lookup u j)) (λ j → bit (lookup v j))
bit-dot [] [] = refl
bit-dot (x ∷ xs) (y ∷ ys) = trans (bit-xor (x ∧ y) (dot xs ys)) (cong₂ _+_ (bit-and x y) (bit-dot xs ys))

zero-term : ∀ x s → (0F * x) + s ≡ s
zero-term x s = trans (cong (_+ s) (zeroˡ x)) (+-identityˡ s)

bit-lincomb : ∀ {m n} (B : Matrix m n) (c : Bits m) (j : Fin n) →
  bit (lookup (lincomb B c) j) ≡ sum {m} (λ i → bit (lookup c i) * bit (lookup (lookup B i) j))
bit-lincomb {n = n} [] [] j = cong bit (lookup-replicate j false)
bit-lincomb (row ∷ B) (false ∷ c) j =
  trans (bit-lincomb B c j) (sym (zero-term (bit (lookup row j)) (sum {_} (λ i → bit (lookup c i) * bit (lookup (lookup B i) j)))))
bit-lincomb (row ∷ B) (true ∷ c) j =
  trans (cong bit (lookup-add row (lincomb B c) j))
    (trans (bit-xor (lookup row j) (lookup (lincomb B c) j))
    (cong₂ _+_ (sym (*-identityˡ (bit (lookup row j)))) (bit-lincomb B c j)))

------------------------------------------------------------------------
-- Boolean matrices as 𝔽₂ matrices

enc : ∀ {m n} → Matrix m n → G.Matrix m n
enc H i j = bit (lookup (lookup H i) j)

dec : ∀ {m n} → G.Matrix m n → Matrix m n
dec A = tabulate (λ i → tabulate (λ j → unbit (A i j)))

enc-dec : ∀ {m n} (A : G.Matrix m n) i j → enc (dec A) i j ≡ A i j
enc-dec A i j = trans (cong bit (trans (cong (λ r → lookup r j) (lookup∘tabulate _ i)) (lookup∘tabulate _ j)))
  (bit-unbit (A i j))

open import LinearAlgebra.ImageCount (CommutativeRing.isCommutativeRing 𝔽₂) inverse₂ nontrivial₂ using (_∙_)
open import Coding.Vector.Rank.Factorization using (factorized-upper)

-- A factorization H = C·E through r dimensions bounds the rank by r.
factorization-upper : ∀ {m n r} (H : Matrix m n) (C : G.Matrix m r) (E : G.Matrix r n) →
  (∀ i j → enc H i j ≡ (C ∙ E) i j) → rank H ≤ r
factorization-upper {r = r} H C E factors = factorized-upper H (dec E) (dec C) row-combination
  where
  row-combination : ∀ i → lookup H i ≡ lincomb (dec E) (lookup (dec C) i)
  row-combination i = vec-ext λ j → bit-injective
    (trans (factors i j)
      (trans (sum-cong-≋ {r} (λ l → cong₂ _*_ (sym (enc-dec C i l)) (sym (enc-dec E l j))))
        (sym (bit-lincomb (dec E) (lookup (dec C) i) j))))

------------------------------------------------------------------------
-- Dual vectors from an inverse minor

-- The coordinate vector y·e_s.
unit : ∀ {n} → Fin n → Bool → Bits n
unit {suc n} zero y = y ∷ zeros n
unit (suc s) y = false ∷ unit s y

-- Σ_b y_b e_{S b}.
scatter : ∀ {n r} → Vec (Fin n) r → Bits r → Bits n
scatter {n} [] [] = zeros n
scatter (s ∷ S) (y ∷ ys) = add (unit s y) (scatter S ys)

dot-zeros : ∀ {n} (h : Bits n) → dot (zeros n) h ≡ false
dot-zeros [] = refl
dot-zeros (x ∷ h) = dot-zeros h

dot-unit : ∀ {n} (s : Fin n) y (h : Bits n) → dot (unit s y) h ≡ y ∧ lookup h s
dot-unit zero y (x ∷ h) = trans (cong ((y ∧ x) xor_) (dot-zeros h)) (xor-false (y ∧ x))
  where
  xor-false : ∀ b → b xor false ≡ b
  xor-false false = refl
  xor-false true = refl
dot-unit (suc s) y (x ∷ h) = dot-unit s y h

bit-dot-scatter : ∀ {n r} (S : Vec (Fin n) r) (ys : Bits r) (h : Bits n) →
  bit (dot (scatter S ys) h) ≡ sum {r} (λ b → bit (lookup ys b) * bit (lookup h (lookup S b)))
bit-dot-scatter [] [] h = cong bit (dot-zeros h)
bit-dot-scatter (s ∷ S) (y ∷ ys) h =
  trans (cong bit (dot-add-left (unit s y) (scatter S ys) h))
    (trans (bit-xor (dot (unit s y) h) (dot (scatter S ys) h))
      (cong₂ _+_ (trans (cong bit (dot-unit s y h)) (bit-and y (lookup h s)))
        (bit-dot-scatter S ys h)))

private
  iso₂ = CommutativeRing.isCommutativeRing 𝔽₂

open import LinearAlgebra.RankMinors iso₂ inverse₂ nontrivial₂ using (minor; right-inverse)
open import LinearAlgebra.RankTranspose iso₂ inverse₂ nontrivial₂ using (Id)
open import Coding.Vector.Rank.Selected using (Biorthogonal; biorthogonal-rank)

-- Rows T and columns S of H with right inverse N of the minor give dual vectors.
module InverseMinor {m n r} (H : Matrix m n) (T : Vec (Fin m) r) (S : Vec (Fin n) r)
  (N : G.Matrix r r)
  (inv : ∀ i l → ((λ a b → enc H (lookup T a) (lookup S b)) ∙ N) i l ≡ Id r i l) where

  duals : Matrix r n
  duals = tabulate (λ l → scatter S (tabulate (λ b → unbit (N b l))))

  pairing : ∀ i j → bit (dot (lookup duals i) (lookup H (lookup T j))) ≡ Id r j i
  pairing i j = trans (cong (λ u → bit (dot u (lookup H (lookup T j)))) (lookup∘tabulate _ i))
    (trans (bit-dot-scatter S (tabulate (λ b → unbit (N b i))) (lookup H (lookup T j)))
      (trans (sum-cong-≋ {r} (λ b → cong₂ _*_ (trans (cong bit (lookup∘tabulate _ b)) (bit-unbit (N b i))) refl))
        (trans (sum-cong-≋ {r} (λ b → *-comm (N b i) (enc H (lookup T j) (lookup S b)))) (inv j i))))
    where
    open CommutativeRing 𝔽₂ using (*-comm)

  biorthogonal : Biorthogonal H T duals
  biorthogonal = record { diag = diag ; off = off }
    where
    diag : ∀ i → dot (lookup duals i) (lookup H (lookup T i)) ≡ true
    diag i with i ≟ i | pairing i i
    ... | yes _ | p = bit-injective p
    ... | no ne | _ = ⊥-elim (ne refl)
    off : ∀ i j → i ≢ j → dot (lookup duals i) (lookup H (lookup T j)) ≡ false
    off i j ne with j ≟ i | pairing i j
    ... | yes e | _ = ⊥-elim (ne (sym e))
    ... | no _ | p = bit-injective p

------------------------------------------------------------------------
-- Rank correspondence

open import Data.Nat.Properties using (≤-antisym)
import LinearAlgebra.RankCertificate iso₂ inverse₂ nontrivial₂ as Cert
open Cert using (Certificate)

-- A right inverse of the r × r submatrix H[T, S] gives r independent rows.
from-right-inverse : ∀ {m n r} (H : Matrix m n) (T : Vec (Fin m) r) (S : Vec (Fin n) r) →
  Σ (G.Matrix r r) (λ N → ∀ i l → ((λ a b → enc H (lookup T a) (lookup S b)) ∙ N) i l ≡ Id r i l) →
  r ≤ rank H
from-right-inverse H T S (N , inv) = biorthogonal-rank (InverseMinor.biorthogonal H T S N inv)

-- A nonzero r × r minor of H gives r independent rows.
minor-lower : ∀ {m n r} (H : Matrix m n) (T : Vec (Fin m) r) (S : Vec (Fin n) r) →
  ¬ (minor (enc H) T S ≡ 0F) → r ≤ rank H
minor-lower H T S nz = from-right-inverse H T S (right-inverse (λ a b → enc H (lookup T a) (lookup S b)) nz)

-- A generic rank certificate for the encoding of H computes the rank of H.
rank-from-certificate : ∀ {m n r} (H : Matrix m n) → Certificate (enc H) r → rank H ≡ r
rank-from-certificate H c = ≤-antisym
  (factorization-upper H (Certificate.C c) (Certificate.E c) (Certificate.factors c))
  (minor-lower H (Certificate.rows c) (Certificate.columns c) (Certificate.nonzero c))

-- The rank by maximal independent row selection is the number of pivots of
-- Gaussian elimination.
rank≡elimination : ∀ {m n} (H : Matrix m n) → rank H ≡ G.Solve.rank (enc H)
rank≡elimination H = trans (rank-from-certificate H (Cert.certificate (enc H)))
  (sym (Cert.check (Cert.certificate (enc H))))
