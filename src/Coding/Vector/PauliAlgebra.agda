{-# OPTIONS --safe --without-K #-}
module Coding.Vector.PauliAlgebra where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS

-- The Hamming-weight triangle inequality is generic in the word length.
size : Pauli → ℕ
size I = 0
size X = 1
size Y = 1
size Z = 1

weight-cons : ∀ {n} (p : Pauli) (xs : Vec Pauli n) → weight (p ∷ xs) ≡ size p + weight xs
weight-cons I xs = refl
weight-cons X xs = refl
weight-cons Y xs = refl
weight-cons Z xs = refl

size-add : (p q : Pauli) → size (pauliAdd p q) ≤ size p + size q
size-add I I = z≤n
size-add I X = s≤s z≤n
size-add I Y = s≤s z≤n
size-add I Z = s≤s z≤n
size-add X I = s≤s z≤n
size-add X X = z≤n
size-add X Y = s≤s z≤n
size-add X Z = s≤s z≤n
size-add Y I = s≤s z≤n
size-add Y X = s≤s z≤n
size-add Y Y = z≤n
size-add Y Z = s≤s z≤n
size-add Z I = s≤s z≤n
size-add Z X = s≤s z≤n
size-add Z Y = s≤s z≤n
size-add Z Z = z≤n

+-shuffle : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-shuffle a b c d = trans (Nat.+-assoc a b (c + d))
  (trans (cong (a +_) (sym (Nat.+-assoc b c d)))
  (trans (cong (λ x → a + (x + d)) (Nat.+-comm b c))
  (trans (cong (a +_) (Nat.+-assoc c b d))
    (sym (Nat.+-assoc a c (b + d))))))

weight-difference : ∀ {n} (a b : Vec Pauli n) → weight (difference a b) ≤ weight a + weight b
weight-difference [] [] = z≤n
weight-difference (p ∷ ps) (q ∷ qs)
  rewrite weight-cons (pauliAdd p q) (difference ps qs) | weight-cons p ps | weight-cons q qs =
  subst (size (pauliAdd p q) + weight (difference ps qs) ≤_)
    (+-shuffle (size p) (size q) (weight ps) (weight qs))
    (Nat.+-mono-≤ (size-add p q) (weight-difference ps qs))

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

syndrome-add : ∀ {n m} (rows : Matrix m n) (a b : Bits n) →
  map (λ row → dot row (add a b)) rows ≡
  add (map (λ row → dot row a) rows) (map (λ row → dot row b) rows)
syndrome-add [] a b = refl
syndrome-add (row ∷ rows) a b = cong₂ _∷_ (dot-add row a b) (syndrome-add rows a b)

synX-difference : ∀ {n rx rz} (c : Code n rx rz) (a b : Vec Pauli n) →
  synX c (difference a b) ≡ add (synX c a) (synX c b)
synX-difference c a b = trans
  (cong (λ v → map (λ row → dot row v) (hx c)) (map-difference zBit z-add a b))
  (syndrome-add (hx c) (map zBit a) (map zBit b))

synZ-difference : ∀ {n rx rz} (c : Code n rx rz) (a b : Vec Pauli n) →
  synZ c (difference a b) ≡ add (synZ c a) (synZ c b)
synZ-difference c a b = trans
  (cong (λ v → map (λ row → dot row v) (hz c)) (map-difference xBit x-add a b))
  (syndrome-add (hz c) (map xBit a) (map xBit b))

add-self : ∀ {n} (a : Bits n) → add a a ≡ zeros n
add-self [] = refl
add-self (false ∷ as) = cong (false ∷_) (add-self as)
add-self (true ∷ as) = cong (false ∷_) (add-self as)

same-synX-zero : ∀ {n rx rz} (c : Code n rx rz) (a b : Vec Pauli n) →
  synX c a ≡ synX c b → synX c (difference a b) ≡ zeros rx
same-synX-zero c a b same = trans (synX-difference c a b)
  (trans (cong (add (synX c a)) (sym same)) (add-self (synX c a)))

same-synZ-zero : ∀ {n rx rz} (c : Code n rx rz) (a b : Vec Pauli n) →
  synZ c a ≡ synZ c b → synZ c (difference a b) ≡ zeros rz
same-synZ-zero c a b same = trans (synZ-difference c a b)
  (trans (cong (add (synZ c a)) (sym same)) (add-self (synZ c a)))
