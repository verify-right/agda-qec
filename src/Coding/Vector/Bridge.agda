{-# OPTIONS --safe --without-K #-}
-- Correspondence between the Vec-based definitions of Coding.Vector
-- and the Fin-indexed definitions of Coding.Binary and Coding.Distance.
module Coding.Vector.Bridge where

open import Coding.Binary
open import Coding.Distance using (RowSpan; module CSS)
open import Coding.Correction using (w)
import Coding.Vector.Finite as VF
import Coding.Vector.CSS as V
import Coding.Vector.Certificate as VC
import Coding.Vector.DistanceCorrection as VD
import Coding.Vector.PauliAlgebra as VP
open VF using (Pauli)
open import Data.Bool.Properties using (∧-zeroʳ; ∧-identityʳ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; map; zipWith)
open import Data.Vec.Properties using (lookup-map; lookup-replicate; lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Fin.Base as F using (Fin)
open import Data.Nat.Base as N using (ℕ; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Words: Vec Bool n ≅ Fin n → Bool

word : ∀ {n} → V.Bits n → Word n
word = lookup
bits : ∀ {n} → Word n → V.Bits n
bits = tabulate

word-bits : ∀ {n} (f : Word n) → word (bits f) ≐ f
word-bits = lookup∘tabulate
bits-word : ∀ {n} (v : V.Bits n) → bits (word v) ≡ v
bits-word = tabulate∘lookup

-- Pointwise equality of vectors is equality.
pointwise : ∀ {n} {u v : V.Bits n} → word u ≐ word v → u ≡ v
pointwise {u = u} {v} eq = trans (sym (bits-word u)) (trans (tabulate-cong eq) (bits-word v))

------------------------------------------------------------------------
-- Operations

zeros : ∀ {n} → word (V.zeros n) ≐ zero
zeros i = lookup-replicate i false

add : ∀ {n} (a b : V.Bits n) → word (V.add a b) ≐ (word a ⊞ word b)
add (x ∷ a) (y ∷ b) F.zero = refl
add (x ∷ a) (y ∷ b) (F.suc i) = add a b i

dot-word : ∀ {n} (a b : V.Bits n) → V.dot a b ≡ dot (word a) (word b)
dot-word [] [] = refl
dot-word (x ∷ a) (y ∷ b) = cong ((x ∧ y) xor_) (dot-word a b)

matrix : ∀ {m n} → V.Matrix m n → Matrix m n
matrix H i = word (lookup H i)

-- A linear combination of rows is multiplication by the transpose.
lincomb : ∀ {m n} (H : V.Matrix m n) cs → word (V.lincomb H cs) ≐ apply (tr (matrix H)) (word cs)
lincomb [] [] j = zeros j
lincomb (r ∷ H) (false ∷ cs) j = trans (lincomb H cs j)
  (cong (_xor apply (tr (matrix H)) (word cs) j) (sym (∧-zeroʳ (lookup r j))))
lincomb (r ∷ H) (true ∷ cs) j = trans (add r (V.lincomb H cs) j)
  (cong₂ _xor_ (sym (∧-identityʳ (lookup r j))) (lincomb H cs j))

-- Row-span witnesses correspond in both directions.
span-to : ∀ {m n} (H : V.Matrix m n) v → Σ (V.Bits m) (λ cs → V.lincomb H cs ≡ v) → RowSpan (matrix H) (word v)
span-to H v (cs , eq) = word cs , λ j → trans (sym (lincomb H cs j)) (cong (λ u → lookup u j) eq)
span-from : ∀ {m n} (H : V.Matrix m n) v → RowSpan (matrix H) (word v) → Σ (V.Bits m) (λ cs → V.lincomb H cs ≡ v)
span-from H v (s , eq) = bits s , pointwise λ j → trans (lincomb H (bits s) j)
  (trans (apply-cong (tr (matrix H)) _ _ (word-bits s) j) (eq j))

------------------------------------------------------------------------
-- Pauli strings: Vec Pauli n ≅ Vec Bool n × Vec Bool n

xs zs : ∀ {n} → Vec Pauli n → V.Bits n
xs = map V.xBit
zs = map V.zBit
pauli : ∀ {n} → V.Bits n → V.Bits n → Vec Pauli n
pauli = zipWith V.fromBits

xs-pauli : ∀ {n} (x z : V.Bits n) → xs (pauli x z) ≡ x
xs-pauli [] [] = refl
xs-pauli (a ∷ x) (b ∷ z) = cong₂ _∷_ (VP.fromBits-x a b) (xs-pauli x z)
zs-pauli : ∀ {n} (x z : V.Bits n) → zs (pauli x z) ≡ z
zs-pauli [] [] = refl
zs-pauli (a ∷ x) (b ∷ z) = cong₂ _∷_ (VP.fromBits-z a b) (zs-pauli x z)

-- Pauli weight is the weight of the union of the X and Z supports.
weight : ∀ {n} (e : Vec Pauli n) → VF.weight e ≡ w (xs e) (zs e)
weight [] = refl
weight (VF.I ∷ e) = weight e
weight (VF.X ∷ e) = cong N.suc (weight e)
weight (VF.Y ∷ e) = cong N.suc (weight e)
weight (VF.Z ∷ e) = cong N.suc (weight e)

weight-pauli : ∀ {n} (x z : V.Bits n) → VF.weight (pauli x z) ≡ w x z
weight-pauli x z = trans (weight (pauli x z)) (cong₂ w (xs-pauli x z) (zs-pauli x z))

------------------------------------------------------------------------
-- CSS codes, syndromes and stabilizers

module Code {n rx rz} (c : V.Code n rx rz) where
  HX = matrix (V.hx c)
  HZ = matrix (V.hz c)
  open CSS HX HZ public using (Logical)

  synX : ∀ e → word (V.synX c e) ≐ apply HX (word (zs e))
  synX e i = trans (lookup-map i (λ row → V.dot row (zs e)) (V.hx c)) (dot-word (lookup (V.hx c) i) (zs e))
  synZ : ∀ e → word (V.synZ c e) ≐ apply HZ (word (xs e))
  synZ e i = trans (lookup-map i (λ row → V.dot row (xs e)) (V.hz c)) (dot-word (lookup (V.hz c) i) (xs e))

  kernelX-to : ∀ e → V.synX c e ≡ V.zeros rx → Kernel HX (word (zs e))
  kernelX-to e eq i = trans (sym (synX e i)) (trans (cong (λ u → lookup u i) eq) (zeros i))
  kernelX-from : ∀ e → Kernel HX (word (zs e)) → V.synX c e ≡ V.zeros rx
  kernelX-from e k = pointwise λ i → trans (synX e i) (trans (k i) (sym (zeros i)))
  kernelZ-to : ∀ e → V.synZ c e ≡ V.zeros rz → Kernel HZ (word (xs e))
  kernelZ-to e eq i = trans (sym (synZ e i)) (trans (cong (λ u → lookup u i) eq) (zeros i))
  kernelZ-from : ∀ e → Kernel HZ (word (xs e)) → V.synZ c e ≡ V.zeros rz
  kernelZ-from e k = pointwise λ i → trans (synZ e i) (trans (k i) (sym (zeros i)))

  Stabilizer : Vec Pauli n → Set
  Stabilizer e = RowSpan HX (word (xs e)) × RowSpan HZ (word (zs e))
  stabilizer-to : ∀ e → VC.StabilizerWitness c e → Stabilizer e
  stabilizer-to e (sx , sz) = span-to (V.hx c) (xs e) sx , span-to (V.hz c) (zs e) sz
  stabilizer-from : ∀ e → Stabilizer e → VC.StabilizerWitness c e
  stabilizer-from e (sx , sz) = span-from (V.hx c) (xs e) sx , span-from (V.hz c) (zs e) sz

  -- The two distance predicates coincide.
  distance-to : ∀ d → VD.DistanceAtLeast c d → ∀ x z → Logical x z → d ≤ w x z
  distance-to d lower x z l = NP.≮⇒≥ refute
    where
    e = pauli x z
    refute : w x z < d → ⊥
    refute small = Logical.nontrivial l
      (subst (λ v → RowSpan HX (word v)) (xs-pauli x z) (proj₁ stab) ,
       subst (λ v → RowSpan HZ (word v)) (zs-pauli x z) (proj₂ stab))
      where
      stab = stabilizer-to e (lower e (subst (N._< d) (sym (weight-pauli x z)) small)
        (kernelX-from e (subst (λ v → Kernel HX (word v)) (sym (zs-pauli x z)) (Logical.z-cycle l)))
        (kernelZ-from e (subst (λ v → Kernel HZ (word v)) (sym (xs-pauli x z)) (Logical.x-cycle l))))

  distance-from : ∀ d → (∀ x z → Logical x z → d ≤ w x z) → VD.DistanceAtLeast c d
  distance-from d bound = VD.noLogical⇒distance c d λ e small sx sz outside →
    NP.<⇒≱ small (subst (d ≤_) (sym (weight e)) (bound (xs e) (zs e) record
      { x-cycle = kernelZ-to e sz
      ; z-cycle = kernelX-to e sx
      ; nontrivial = λ s → outside (stabilizer-from e s) }))
