{-# OPTIONS --safe --without-K #-}
open import Fourier.Enumeration
module Coding.ProductGroup {m n} (G : Group m) (H : Group n) where

open import Data.Nat.Base as N using ()
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; cong₂; trans; sym)
module G = Group G
module H = Group H
I = Fin (m N.* n)
split : I → Fin m × Fin n
split = remQuot {m} n
pack : Fin m × Fin n → I
pack = uncurry combine
mul : Fin m × Fin n → Fin m × Fin n → Fin m × Fin n
mul (a , x) (b , y) = (a G.∙ b) , (x H.∙ y)
inv : Fin m × Fin n → Fin m × Fin n
inv (a , x) = G.neg a , H.neg x
op : I → I → I
op i j = pack (mul (split i) (split j))
neg : I → I
neg i = pack (inv (split i))
e = combine G.e H.e
unpack : ∀ p → split (pack p) ≡ p
unpack (a , b) = remQuot-combine a b
assoc : ∀ i j k → op (op i j) k ≡ op i (op j k)
assoc i j k = cong pack (trans (cong (λ t → mul t (split k)) (unpack (mul (split i) (split j))))
  (trans (cong₂ _,_ (G.assoc _ _ _) (H.assoc _ _ _))
    (cong (mul (split i)) (sym (unpack (mul (split j) (split k)))))))
idˡ : ∀ i → op e i ≡ i
idˡ i = trans (cong (λ t → pack (mul t (split i))) (unpack (G.e , H.e)))
  (trans (cong₂ combine (G.identityˡ _) (H.identityˡ _)) (combine-remQuot {m} n i))
invˡ : ∀ i → op (neg i) i ≡ e
invˡ i = trans (cong (λ t → pack (mul t (split i))) (unpack (inv (split i))))
  (cong₂ combine (G.inverseˡ _) (H.inverseˡ _))
comm : ∀ i j → op i j ≡ op j i
comm i j = cong₂ combine (G.comm _ _) (H.comm _ _)

group : Group (m N.* n)
group = record { _∙_ = op ; e = e ; neg = neg ; laws = record { comm = comm ; isGroup = record
  { ⁻¹-cong = cong neg ; inverse = invˡ , (λ i → trans (comm i (neg i)) (invˡ i))
  ; isMonoid = record { identity = idˡ , (λ i → trans (comm i e) (idˡ i))
    ; isSemigroup = record { assoc = assoc ; isMagma = record { ∙-cong = cong₂ op ; isEquivalence = E.isEquivalence } } } } } }
