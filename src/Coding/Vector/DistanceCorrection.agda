{-# OPTIONS --safe --without-K #-}
-- Correction below half the distance, transported from
-- Coding.Correction through Coding.Vector.Bridge.
module Coding.Vector.DistanceCorrection where

open import Data.Bool.Base using (_xor_)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec; []; _∷_; lookup; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.PauliAlgebra using (map-difference; x-add; z-add)
open import Coding.Vector.Distance public
import Coding.Vector.Bridge as B
import Coding.Correction as C
open import Coding.Distance using (RowSpan)

add-zipWith : ∀ {n} (a b : Bits n) → add a b ≡ zipWith _xor_ a b
add-zipWith [] [] = refl
add-zipWith (x ∷ a) (y ∷ b) = cong ((x xor y) ∷_) (add-zipWith a b)

twice-as-sum : ∀ {t d} → 2 * t < d → t + t < d
twice-as-sum {t} h rewrite Nat.+-identityʳ t = h

-- Valid for all d,t satisfying 2*t < d, not only the maximum radius.
distance⇒correction : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) →
  DistanceAtLeast c d → 2 * t < d →
  (a b : Vec Pauli n) → weight a ≤ t → weight b ≤ t →
  synX c a ≡ synX c b → synZ c a ≡ synZ c b →
  StabilizerWitness c (difference a b)
distance⇒correction c d t lower two-t<d a b wa wb sx sz =
  K.stabilizer-from (difference a b)
    (subst (λ v → RowSpan K.HX (lookup v)) (sym dx) (proj₁ residual) ,
     subst (λ v → RowSpan K.HZ (lookup v)) (sym dz) (proj₂ residual))
  where
  module K = B.Code c
  dx = trans (map-difference xBit x-add a b) (add-zipWith (B.xs a) (B.xs b))
  dz = trans (map-difference zBit z-add a b) (add-zipWith (B.zs a) (B.zs b))
  small : C.w (B.xs a) (B.zs a) + C.w (B.xs b) (B.zs b) < d
  small = subst (_< d) (cong₂ _+_ (B.weight a) (B.weight b))
    (Nat.≤-<-trans (Nat.+-mono-≤ wa wb) (twice-as-sum {t = t} {d = d} two-t<d))
  residual = C.Checks.correct-mod-stabilizers K.HX K.HZ d (K.distance-to d lower)
    (B.xs a) (B.zs a) (B.xs b) (B.zs b)
    (λ i → trans (sym (K.synZ a i)) (trans (cong (λ u → lookup u i) sz) (K.synZ b i)))
    (λ i → trans (sym (K.synX a i)) (trans (cong (λ u → lookup u i) sx) (K.synX b i)))
    small

-- An exact-distance specification supplies this lower-bound premise,
-- plus a witness at d (which is not needed for the correction theorem).
noLogical⇒correction : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) →
  NoLogicalBelow c d → 2 * t < d →
  (a b : Vec Pauli n) → weight a ≤ t → weight b ≤ t →
  synX c a ≡ synX c b → synZ c a ≡ synZ c b →
  StabilizerWitness c (difference a b)
noLogical⇒correction c d t noLogical = distance⇒correction c d t (noLogical⇒distance c d noLogical)
