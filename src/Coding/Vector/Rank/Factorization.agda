{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Factorization where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (zero; _≤_; z≤n)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.Product using (_,_)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Base as Rank
open import Coding.Vector.Rank.Pigeonhole
open import Coding.Vector.LinearAlgebra using (lincomb-add)
open import Coding.Vector.Rank.Independence
open import Coding.Vector.Rank.SelectedBits

-- This polynomial-size certificate says every input row is a supplied
-- linear combination of r basis candidates. No rank conclusion is assumed.
factorCheck : ∀ {m n r} → Matrix m n → Matrix r n → Matrix m r → Bool
factorCheck [] basis [] = true
factorCheck (row ∷ rows) basis (coeffs ∷ rest) =
  vecEq row (lincomb basis coeffs) ∧ factorCheck rows basis rest

factorCheck-sound : ∀ {m n r} (rows : Matrix m n) (basis : Matrix r n) (coefficients : Matrix m r) →
  factorCheck rows basis coefficients ≡ true → (i : Fin.Fin m) →
  lookup rows i ≡ lincomb basis (lookup coefficients i)
factorCheck-sound [] basis [] h ()
factorCheck-sound (row ∷ rows) basis (coeffs ∷ rest) h Fin.zero =
  vecEq-sound row (lincomb basis coeffs) (and-left h)
factorCheck-sound (row ∷ rows) basis (coeffs ∷ rest) h (Fin.suc i) =
  factorCheck-sound rows basis rest (and-right h) i

lincomb-zero : ∀ {m n} (rows : Matrix m n) → lincomb rows (zeros m) ≡ zeros n
lincomb-zero [] = refl
lincomb-zero (row ∷ rows) = lincomb-zero rows

-- Factoring individual rows also factors every binary row combination.
factorized-lincomb : ∀ {m n r} (rows : Matrix m n) (basis : Matrix r n)
  (coefficients : Matrix m r) →
  ((i : Fin.Fin m) → lookup rows i ≡ lincomb basis (lookup coefficients i)) →
  (selection : Bits m) →
  lincomb rows selection ≡ lincomb basis (lincomb coefficients selection)
factorized-lincomb [] basis [] factor [] = sym (lincomb-zero basis)
factorized-lincomb (row ∷ rows) basis (cs ∷ coefficients) factor (false ∷ selection) =
  factorized-lincomb rows basis coefficients (λ i → factor (Fin.suc i)) selection
factorized-lincomb (row ∷ rows) basis (cs ∷ coefficients) factor (true ∷ selection) =
  trans (cong (λ x → add x (lincomb rows selection)) (factor Fin.zero))
    (trans (cong (add (lincomb basis cs))
      (factorized-lincomb rows basis coefficients (λ i → factor (Fin.suc i)) selection))
      (sym (lincomb-add basis cs (lincomb coefficients selection))))

-- An independent selection encodes injectively into r basis coefficients.
factorized-selection-bound : ∀ {m n r} (rows : Matrix m n) (basis : Matrix r n)
  (coefficients : Matrix m r) →
  ((i : Fin.Fin m) → lookup rows i ≡ lincomb basis (lookup coefficients i)) →
  (mask : Bits m) → independent rows mask ≡ true → bitWeight mask ≤ r
factorized-selection-bound {r = r} rows basis coefficients factor mask independent-mask =
  bits-injection-bound (λ xs → lincomb coefficients (expand mask xs)) injective
  where
  injective : ∀ {xs ys} → lincomb coefficients (expand mask xs) ≡ lincomb coefficients (expand mask ys) → xs ≡ ys
  injective {xs} {ys} equal = expand-injective mask
    (independent-combinations-injective rows mask independent-mask (expand mask xs) (expand mask ys)
      (expand-supported mask xs) (expand-supported mask ys)
      (trans (factorized-lincomb rows basis coefficients factor (expand mask xs))
        (trans (cong (lincomb basis) equal)
          (sym (factorized-lincomb rows basis coefficients factor (expand mask ys))))))

-- Any family spanned by r binary vectors has at most r independent rows.
-- This is for the original maximal-independent-subset definition of rank.
factorized-upper : ∀ {m n r} (rows : Matrix m n) (basis : Matrix r n)
  (coefficients : Matrix m r) →
  ((i : Fin.Fin m) → lookup rows i ≡ lincomb basis (lookup coefficients i)) →
  rank rows ≤ r
factorized-upper {r = r} rows basis coefficients factor with
  maxBits-attains (λ s → if independent rows s then bitWeight s else zero)
... | selected , attained with independent rows selected in isIndependent
... | false = subst (_≤ r) attained z≤n
... | true = subst (_≤ r) attained
  (factorized-selection-bound rows basis coefficients factor selected isIndependent)
