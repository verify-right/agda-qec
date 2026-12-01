{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.Binary.InformationSet where

open import Coding.Binary
open import LinearAlgebra.Binary.Elimination
open import LinearAlgebra.Binary.Kernel
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; trans; sym)
import Algebra.FiniteSums R as S

position : ∀ {n} (e : Echelon n) → Fin (free-count e) → Fin n
position end ()
position (free e) F.zero = F.zero
position (free e) (F.suc j) = F.suc (position e j)
position (pivot r e) j = F.suc (position e j)

reads : ∀ {n} (e : Echelon n) x i → project e x i ≡ x (position e i)
reads end x ()
reads (free e) x F.zero = refl
reads (free e) x (F.suc i) = reads e (tail x) i
reads (pivot r e) x i = reads e (tail x) i

encode-cong : ∀ {n} (e : Echelon n) {u v} → u ≐ v → encode e u ≐ encode e v
encode-cong end eq ()
encode-cong (free e) eq F.zero = eq F.zero
encode-cong (free e) eq (F.suc j) = encode-cong e (λ i → eq (F.suc i)) j
encode-cong (pivot r e) eq F.zero = dot-cong r (encode-cong e eq)
encode-cong (pivot r e) eq (F.suc j) = encode-cong e eq j

module Basis {m n} (H : Matrix m n) where
  open Solve H
  module Check (K : Matrix nullity n) (orth : Orthogonal H K)
    (systematic : ∀ i j → K i (position e j) ≡ delta j i) where
    combine = apply (tr K)
    take-combination : ∀ u → coordinates (combine u) ≐ u
    take-combination u j = trans (reads e (combine u) j)
      (trans (S.sum-cong nullity _ _ (λ i → cong (_∧ u i) (systematic i j))) (S.select nullity j u))
    independent : ∀ u v → combine u ≐ combine v → u ≐ v
    independent u v eq j = trans (sym (take-combination u j))
      (trans (reads e (combine u) j) (trans (eq (position e j))
        (trans (sym (reads e (combine v) j)) (take-combination v j))))
    spans : ∀ x → Kernel H x → Σ _ (λ u → combine u ≐ x)
    spans x ker = coordinates x , λ i → trans (sym (reconstruct c (boundary-cycle H K orth (coordinates x)) i))
      (trans (encode-cong e (take-combination (coordinates x)) i) (reconstruct x ker i))
      where c = combine (coordinates x)
