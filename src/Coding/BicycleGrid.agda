{-# OPTIONS --safe --without-K #-}
module Coding.BicycleGrid where

open import Coding.Binary
open import Coding.Bicycle using (module ShiftCode)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (lookup; _∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as E using (trans; sym; cong)
import Fourier.CyclicGroup
import Coding.ProductGroup
open import Coding.HypergraphProduct using (module Product)

module Grid (l m : ℕ) where
  module L = Fourier.CyclicGroup l
  module M = Fourier.CyclicGroup m
  module G = Coding.ProductGroup L.cyclic M.cyclic
  at : ℕ → ℕ → G.I
  at x y = G.pack (L.wrap x , M.wrap y)
  offsets : Fin 6 → G.I
  offsets = lookup (at 3 0 ∷ at 0 1 ∷ at 0 2 ∷ at 0 3 ∷ at 1 0 ∷ at 2 0 ∷ [])
  a b : Word 6
  a = lookup (true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ [])
  b = lookup (false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ [])
  shift = λ t → G.op (offsets t)
  swap : ∀ t u i → shift u (shift t i) E.≡ shift t (shift u i)
  swap t u i = trans (sym (G.assoc (offsets u) (offsets t) i))
    (trans (cong (λ j → G.op j i) (G.comm (offsets u) (offsets t))) (G.assoc (offsets t) (offsets u) i))
  module Code = ShiftCode shift swap a b

module BB72 = Grid 5 5
module BB144 = Grid 11 5

-- Product of two periodic incidence matrices (qubits on the two edge sets).
module Torus (l m : ℕ) where
  module Circle (k : ℕ) where
    module C = Fourier.CyclicGroup k
    incidence : Matrix C.p C.p
    incidence i = delta i ⊞ delta (C._⊕_ i (C.wrap 1))
  module L = Circle l
  module M = Circle m
  module Complex = Product L.incidence M.incidence
  boundary-squared = Complex.chain
