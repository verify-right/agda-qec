{-# OPTIONS --safe --without-K #-}
open import Fourier.Enumeration
module Coding.Parity {n} (G : Group n) where

open import Coding.Binary
open import Coding.SpectralCheck R using (module Augment)
open import Coding.Bicycle using (module GroupCode)
open import Fourier.Convolution R using (convolution)
import Algebra.FiniteSums R as S
import Relation.Binary.PropositionalEquality as E
module A = Augment G

module Check (a b : Word n) where
  module AB = GroupCode G a b
  module BA = GroupCode G b a
  -- Reading [A | B] on concatenated halves.
  block : ∀ p q i → apply AB.Checks.X (cat p q) i E.≡
    convolution (Group._∙_ G) a p i xor convolution (Group._∙_ G) b q i
  block p q i = E.trans (dot-cat (AB.F.entry a i) p (AB.F.entry b i) q)
    (E.cong₂ _xor_ (AB.matrix-is-convolution p i) (BA.matrix-is-convolution q i))
  even-cycle : A.aug a E.≡ true → A.aug b E.≡ true → ∀ p q →
    Kernel AB.Checks.X (cat p q) → A.aug p xor A.aug q E.≡ false
  even-cycle ha hb p q cycle = E.trans (E.sym (E.cong₂ _xor_ (part a p ha) (part b q hb)))
    (E.trans (E.sym (S.sum-add n _ _)) (E.trans (S.sum-cong n _ _ (λ i →
      E.trans (E.sym (block p q i)) (cycle i))) (S.sum-zero n)))
    where
    part : ∀ a p → A.aug a E.≡ true → A.aug (convolution (Group._∙_ G) a p) E.≡ A.aug p
    part a p h = E.trans (A.product a p) (E.cong (_∧ A.aug p) h)
