{-# OPTIONS --safe --without-K #-}
module Coding.CyclicSpectrum where

open import Coding.Binary
open import Data.Bool.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Relation.Nullary.Decidable using (Dec; map′; _×?_; from-yes)
open import Data.Empty using (⊥-elim)
import Data.Fin.Base as F
import Fourier.CyclicGroup 1 as C2
import Fourier.CyclicGroup 2 as C3
import Fourier.GroupConvolution R as C
open import Fourier.Enumeration
open import Fourier.Characters R using (Character; value; reciprocal; order)

-- Every unit of F₂ is one. Even odd group order does not give enough
-- base-field characters for a nontrivial scalar character table.
only-unit : ∀ u b → u ∧ b ≡ true → b ≡ true
only-unit false b ()
only-unit true b h = h
trivial-character : ∀ {n} (G : Group n) (c : Character G) i → value c i ≡ true
trivial-character G c i = only-unit (value c (Group.neg G i)) (value c i) (reciprocal c i)

epsilon : Word 2
epsilon _ = true
nilpotent : C.On.difference C2.cyclic epsilon epsilon ≐ zero
nilpotent F.zero = E.refl
nilpotent (F.suc F.zero) = E.refl
nonzero : epsilon F.zero ≢ false
nonzero ()
no-half : ∀ u → u ∧ order 2 ≢ true
no-half false ()
no-half true ()

-- F₂[C₃] evaluated at 1 and at ω with ω²=1+ω. The third value at
-- ω² is the Frobenius conjugate of the second for binary inputs.
Pair = Bool × Bool
Triple = Bool × Pair
bits : Triple → Word 3
bits (a , b , c) F.zero = a
bits (a , b , c) (F.suc F.zero) = b
bits (a , b , c) (F.suc (F.suc F.zero)) = c
sample : Word 3 → Triple
sample f = f F.zero , f (F.suc F.zero) , f (F.suc (F.suc F.zero))
cyclic-product : Triple → Triple → Triple
cyclic-product a b = sample (C.On.difference C3.cyclic (bits a) (bits b))
encode decode : Triple → Triple
encode (a , b , c) = (a xor (b xor c)) , (a xor c) , (b xor c)
decode (s , u , v) = (s xor v) , (s xor u) , (s xor (u xor v))
times₄ : Pair → Pair → Pair
times₄ (u , v) (r , s) = ((u ∧ r) xor (v ∧ s)) , ((u ∧ s) xor ((v ∧ r) xor (v ∧ s)))
product : Triple → Triple → Triple
product (s , a) (t , b) = (s ∧ t) , times₄ a b
plus : Triple → Triple → Triple
plus (a , b , c) (x , y , z) = (a xor x) , (b xor y) , (c xor z)

-- Finite decisions return witnesses for every binary input.
forall-bit : ∀ {P : Bool → Set} → (∀ b → Dec (P b)) → Dec (∀ b → P b)
forall-bit dec = map′ (λ { (f , t) false → f ; (f , t) true → t }) (λ f → f false , f true)
  (dec false ×? dec true)
forall-triple : ∀ {P : Triple → Set} → (∀ t → Dec (P t)) → Dec (∀ t → P t)
forall-triple dec = map′ (λ f (a , b , c) → f a b c) (λ f a b c → f (a , b , c))
  (forall-bit (λ a → forall-bit (λ b → forall-bit (λ c → dec (a , b , c)))))
eq₃ : ∀ (a b : Triple) → Dec (a ≡ b)
eq₃ (a , b , c) (x , y , z) = map′ (λ { (E.refl , E.refl , E.refl) → E.refl })
  (λ { E.refl → E.refl , E.refl , E.refl }) ((a ≟ x) ×? ((b ≟ y) ×? (c ≟ z)))

left : ∀ a → decode (encode a) ≡ a
left = from-yes (forall-triple (λ a → eq₃ (decode (encode a)) a))
right : ∀ v → encode (decode v) ≡ v
right = from-yes (forall-triple (λ v → eq₃ (encode (decode v)) v))
multiplicative : ∀ a b → encode (cyclic-product a b) ≡ product (encode a) (encode b)
multiplicative = from-yes (forall-triple (λ a → forall-triple (λ b → eq₃ (encode (cyclic-product a b)) (product (encode a) (encode b)))))
additive : ∀ a b → encode (plus a b) ≡ plus (encode a) (encode b)
additive = from-yes (forall-triple (λ a → forall-triple (λ b → eq₃ (encode (plus a b)) (plus (encode a) (encode b)))))
unit : encode (true , false , false) ≡ (true , true , false)
unit = E.refl

-- Squaring gives the reciprocal on the three nonzero elements.
quadratic-unit : ∀ a → a ≢ (false , false) → times₄ a (times₄ a a) ≡ (true , false)
quadratic-unit (false , false) neq = ⊥-elim (neq E.refl)
quadratic-unit (false , true)  _ = E.refl
quadratic-unit (true , false)  _ = E.refl
quadratic-unit (true , true)   _ = E.refl
