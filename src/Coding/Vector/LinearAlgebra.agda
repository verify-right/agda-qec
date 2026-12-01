{-# OPTIONS --safe --without-K #-}
module Coding.Vector.LinearAlgebra where

open import Data.Bool.Base using (true; false; _xor_)
import Data.Bool.Properties as Bool
open import Data.Vec.Base using ([]; _∷_)
import Data.Vec.Properties as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.CSS
open import Coding.Vector.PauliAlgebra using (xor-shuffle)

add-zero-left : ∀ {n} (a : Bits n) → add (zeros n) a ≡ a
add-zero-left [] = refl
add-zero-left (x ∷ xs) = cong (x ∷_) (add-zero-left xs)

add-zero-right : ∀ {n} (a : Bits n) → add a (zeros n) ≡ a
add-zero-right [] = refl
add-zero-right (x ∷ xs) = cong₂ _∷_ (Bool.xor-identityʳ x) (add-zero-right xs)

add-assoc : ∀ {n} (a b c : Bits n) → add (add a b) c ≡ add a (add b c)
add-assoc [] [] [] = refl
add-assoc (x ∷ xs) (y ∷ ys) (z ∷ zs) = cong₂ _∷_ (Bool.xor-assoc x y z) (add-assoc xs ys zs)

add-comm : ∀ {n} (a b : Bits n) → add a b ≡ add b a
add-comm [] [] = refl
add-comm (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (Bool.xor-comm x y) (add-comm xs ys)

add-self : ∀ {n} (a : Bits n) → add a a ≡ zeros n
add-self [] = refl
add-self (x ∷ xs) = cong₂ _∷_ (Bool.xor-same x) (add-self xs)

add-shuffle : ∀ {n} (a b c d : Bits n) → add (add a b) (add c d) ≡ add (add a c) (add b d)
add-shuffle [] [] [] [] = refl
add-shuffle (a ∷ as) (b ∷ bs) (c ∷ cs) (d ∷ ds) =
  cong₂ _∷_ (xor-shuffle a b c d) (add-shuffle as bs cs ds)

add-exchange : ∀ {n} (a b c : Bits n) → add a (add b c) ≡ add b (add a c)
add-exchange a b c = trans (sym (add-assoc a b c))
  (trans (cong (λ v → add v c) (add-comm a b)) (add-assoc b a c))

-- Row combinations are GF(2)-linear in the coefficient vector.
lincomb-add : ∀ {m n} (rows : Matrix m n) (x y : Bits m) →
  lincomb rows (add x y) ≡ add (lincomb rows x) (lincomb rows y)
lincomb-add {n = n} [] [] [] = sym (add-zero-left (zeros n))
lincomb-add (row ∷ rows) (false ∷ xs) (false ∷ ys) = lincomb-add rows xs ys
lincomb-add (row ∷ rows) (true ∷ xs) (false ∷ ys) =
  trans (cong (add row) (lincomb-add rows xs ys))
    (sym (add-assoc row (lincomb rows xs) (lincomb rows ys)))
lincomb-add (row ∷ rows) (false ∷ xs) (true ∷ ys) =
  trans (cong (add row) (lincomb-add rows xs ys))
    (add-exchange row (lincomb rows xs) (lincomb rows ys))
lincomb-add (row ∷ rows) (true ∷ xs) (true ∷ ys) =
  trans (lincomb-add rows xs ys) (sym
    (trans (add-shuffle row (lincomb rows xs) row (lincomb rows ys))
      (trans (cong (λ v → add v (add (lincomb rows xs) (lincomb rows ys))) (add-self row))
        (add-zero-left (add (lincomb rows xs) (lincomb rows ys))))))

-- Two bit vectors with zero xor are propositionally equal.
add-zero-equal : ∀ {n} (a b : Bits n) → add a b ≡ zeros n → a ≡ b
add-zero-equal [] [] h = refl
add-zero-equal (false ∷ as) (false ∷ bs) h = cong (false ∷_) (add-zero-equal as bs (Vec.∷-injectiveʳ h))
add-zero-equal (false ∷ as) (true ∷ bs) ()
add-zero-equal (true ∷ as) (false ∷ bs) ()
add-zero-equal (true ∷ as) (true ∷ bs) h = cong (true ∷_) (add-zero-equal as bs (Vec.∷-injectiveʳ h))
