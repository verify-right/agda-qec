{-# OPTIONS --safe --without-K #-}

-- Logical support in the sector with X stabilizers and Z checks.
module Coding.Vector.Rank.LogicalSupport where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (_+_)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Coding.Vector.CSS using (Code; hx; hz; commutes; commutes-sound; rank)
open import Coding.Vector.Rank.Generic using (𝔽₂; inverse₂; nontrivial₂; bit; bit-dot; enc; rank≡elimination; module G)

private
  ring-laws = CommutativeRing.isCommutativeRing 𝔽₂

open import LinearAlgebra.RankTranspose ring-laws inverse₂ nontrivial₂ using (_ᵀ)
open import LinearAlgebra.ImageCount ring-laws inverse₂ nontrivial₂ using (_∙_)
import LinearAlgebra.LogicalSupport ring-laws inverse₂ nontrivial₂ as LS

module Sector {e o rx rz} (c : Code (e + o) rx rz) (commuting : commutes c ≡ true) where
  private
    d = enc (hz c) ᵀ
    B = enc (hx c)

    chain : ∀ i j → (B ∙ d) i j ≡ CommutativeRing.0# 𝔽₂
    chain i j = trans (sym (bit-dot (lookup (hx c) i) (lookup (hz c) j)))
      (cong bit (commutes-sound c commuting i j))

  open LS.Certificate {e = e} {o = o} d B chain public
    using (logicalDimension; logical-dimension; restrictedBoundary; outsideBoundaries;
           LogicalOperator; positive⇒logical)

  support-rank-law :
    (logicalDimension + G.Solve.rank restrictedBoundary) + rank (hx c)
      ≡ e + G.Solve.rank outsideBoundaries
  support-rank-law = trans (cong ((logicalDimension + G.Solve.rank restrictedBoundary) +_)
    (rank≡elimination (hx c))) (LS.Certificate.support-rank-law {e = e} {o = o} d B chain)
