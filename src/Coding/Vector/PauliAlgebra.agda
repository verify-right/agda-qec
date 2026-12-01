{-# OPTIONS --safe --without-K #-}
module Coding.Vector.PauliAlgebra where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS

fromBits-x : (x z : Bool) → xBit (fromBits x z) ≡ x
fromBits-x false false = refl
fromBits-x false true = refl
fromBits-x true false = refl
fromBits-x true true = refl

fromBits-z : (x z : Bool) → zBit (fromBits x z) ≡ z
fromBits-z false false = refl
fromBits-z false true = refl
fromBits-z true false = refl
fromBits-z true true = refl

x-add : (p q : Pauli) → xBit (pauliAdd p q) ≡ xBit p xor xBit q
x-add p q = fromBits-x (xBit p xor xBit q) (zBit p xor zBit q)

z-add : (p q : Pauli) → zBit (pauliAdd p q) ≡ zBit p xor zBit q
z-add p q = fromBits-z (xBit p xor xBit q) (zBit p xor zBit q)

map-difference : ∀ {n} (f : Pauli → Bool) →
  ((p q : Pauli) → f (pauliAdd p q) ≡ f p xor f q) →
  (a b : Vec Pauli n) → map f (difference a b) ≡ add (map f a) (map f b)
map-difference f f-add [] [] = refl
map-difference f f-add (p ∷ ps) (q ∷ qs) = cong₂ _∷_ (f-add p q) (map-difference f f-add ps qs)

xor-shuffle : (a b c d : Bool) → (a xor b) xor (c xor d) ≡ (a xor c) xor (b xor d)
xor-shuffle false false false false = refl
xor-shuffle false false false true = refl
xor-shuffle false false true false = refl
xor-shuffle false false true true = refl
xor-shuffle false true false false = refl
xor-shuffle false true false true = refl
xor-shuffle false true true false = refl
xor-shuffle false true true true = refl
xor-shuffle true false false false = refl
xor-shuffle true false false true = refl
xor-shuffle true false true false = refl
xor-shuffle true false true true = refl
xor-shuffle true true false false = refl
xor-shuffle true true false true = refl
xor-shuffle true true true false = refl
xor-shuffle true true true true = refl

dot-add : ∀ {n} (row a b : Bits n) → dot row (add a b) ≡ dot row a xor dot row b
dot-add [] [] [] = refl
dot-add (false ∷ row) (a ∷ as) (b ∷ bs) = dot-add row as bs
dot-add (true ∷ row) (a ∷ as) (b ∷ bs) rewrite dot-add row as bs =
  xor-shuffle a b (dot row as) (dot row bs)
