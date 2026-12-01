{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Rank where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Dual
open import Coding.Vector.Rank.BoundTable
open import Coding.Vector.Rank.Factorization
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R
import Coding.Vector.Examples.Distance as D

twoDependencyRows : Matrix 5 7
twoDependencyRows = (true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ (false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ []

steaneXCert : RankCertificate 7 3 3
steaneXCert = full ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ [])

steaneXChecked : rankCheck (S.h) steaneXCert ≡ true
steaneXChecked = refl

steaneXRank : rank (S.h) ≡ 3
steaneXRank = rankCheck-sound (S.h) steaneXCert steaneXChecked

steaneZCert : RankCertificate 7 3 3
steaneZCert = full ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ [])

steaneZChecked : rankCheck (S.h) steaneZCert ≡ true
steaneZChecked = refl

steaneZRank : rank (S.h) ≡ 3
steaneZRank = rankCheck-sound (S.h) steaneZCert steaneZChecked

dm13XCert : RankCertificate 13 6 6
dm13XCert = full ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ [])

dm13XChecked : rankCheck (R.hx13) dm13XCert ≡ true
dm13XChecked = refl

dm13XRank : rank (R.hx13) ≡ 6
dm13XRank = rankCheck-sound (R.hx13) dm13XCert dm13XChecked

dm13ZCert : RankCertificate 13 6 6
dm13ZCert = full ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ [])

dm13ZChecked : rankCheck (R.hz13) dm13ZCert ≡ true
dm13ZChecked = refl

dm13ZRank : rank (R.hz13) ≡ 6
dm13ZRank = rankCheck-sound (R.hz13) dm13ZCert dm13ZChecked

duplicateCert : RankCertificate 7 4 3
duplicateCert = one-dependence (true ∷ true ∷ true ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) (true ∷ false ∷ false ∷ true ∷ [])

duplicateChecked : rankCheck (hx D.redundantSteane) duplicateCert ≡ true
duplicateChecked = refl

duplicateRank : rank (hx D.redundantSteane) ≡ 3
duplicateRank = rankCheck-sound (hx D.redundantSteane) duplicateCert duplicateChecked

twoDependenciesCert : RankCertificate 7 5 3
twoDependenciesCert = bounded (true ∷ true ∷ true ∷ false ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) (branch (branch (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))))) (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ true ∷ false ∷ false ∷ true ∷ [])))))) (branch (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (true ∷ false ∷ false ∷ true ∷ true ∷ []))))) (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (true ∷ true ∷ false ∷ true ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ true ∷ false ∷ false ∷ true ∷ []))) (branch (leaf (true ∷ true ∷ false ∷ true ∷ false ∷ [])) (leaf (true ∷ true ∷ false ∷ true ∷ false ∷ [])))))))

twoDependenciesChecked : rankCheck (twoDependencyRows) twoDependenciesCert ≡ true
twoDependenciesChecked = refl

twoDependenciesRank : rank (twoDependencyRows) ≡ 3
twoDependenciesRank = rankCheck-sound (twoDependencyRows) twoDependenciesCert twoDependenciesChecked

badTable : RankCertificate 7 5 3
badTable = bounded (true ∷ true ∷ true ∷ false ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) (branch (branch (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))))) (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ true ∷ false ∷ false ∷ true ∷ [])))))) (branch (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (true ∷ false ∷ false ∷ true ∷ true ∷ []))))) (branch (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ []))) (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (true ∷ true ∷ false ∷ true ∷ false ∷ [])))) (branch (branch (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])) (leaf (false ∷ true ∷ false ∷ false ∷ true ∷ []))) (branch (leaf (true ∷ true ∷ false ∷ true ∷ false ∷ [])) (leaf (false ∷ false ∷ false ∷ false ∷ false ∷ [])))))))

badTableRejected : rankCheck twoDependencyRows badTable ≡ false
badTableRejected = refl

-- The same five rows have a compact factorization through three basis rows.
coefficients : Matrix 5 3
coefficients = (true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ []

factorChecked : factorCheck twoDependencyRows S.h coefficients ≡ true
factorChecked = refl
