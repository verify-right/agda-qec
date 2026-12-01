{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.RankFactored where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (_≤_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Dual
open import Coding.Vector.Rank.Factorization
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R
import Coding.Vector.Examples.Distance as D
import Coding.Vector.Examples.Rank as E

-- A matrix with three zero rows exercises rank zero and nullity three.
zeroMatrix : Matrix 3 2
zeroMatrix = (false ∷ false ∷ []) ∷ (false ∷ false ∷ []) ∷ (false ∷ false ∷ []) ∷ []

steaneCert : RankCertificate 7 3 3
steaneCert = factored (true ∷ true ∷ true ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ [])
steaneChecked : rankCheck (S.h) steaneCert ≡ true
steaneChecked = refl
steaneRank : rank (S.h) ≡ 3
steaneRank = rankCheck-sound (S.h) steaneCert steaneChecked

dm13XCert : RankCertificate 13 6 6
dm13XCert = factored (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []) ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷ (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) ∷ [])
dm13XChecked : rankCheck (R.hx13) dm13XCert ≡ true
dm13XChecked = refl
dm13XRank : rank (R.hx13) ≡ 6
dm13XRank = rankCheck-sound (R.hx13) dm13XCert dm13XChecked

dm13ZCert : RankCertificate 13 6 6
dm13ZCert = factored (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []) ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []) ∷ [])
dm13ZChecked : rankCheck (R.hz13) dm13ZCert ≡ true
dm13ZChecked = refl
dm13ZRank : rank (R.hz13) ≡ 6
dm13ZRank = rankCheck-sound (R.hz13) dm13ZCert dm13ZChecked

duplicateCert : RankCertificate 7 4 3
duplicateCert = factored (true ∷ true ∷ true ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ (true ∷ false ∷ false ∷ []) ∷ [])
duplicateChecked : rankCheck (hx D.redundantSteane) duplicateCert ≡ true
duplicateChecked = refl
duplicateRank : rank (hx D.redundantSteane) ≡ 3
duplicateRank = rankCheck-sound (hx D.redundantSteane) duplicateCert duplicateChecked

twoDependenciesCert : RankCertificate 7 5 3
twoDependenciesCert = factored (true ∷ true ∷ true ∷ false ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ [])
twoDependenciesChecked : rankCheck (E.twoDependencyRows) twoDependenciesCert ≡ true
twoDependenciesChecked = refl
twoDependenciesRank : rank (E.twoDependencyRows) ≡ 3
twoDependenciesRank = rankCheck-sound (E.twoDependencyRows) twoDependenciesCert twoDependenciesChecked

zeroRowsCert : RankCertificate 2 3 0
zeroRowsCert = factored (false ∷ false ∷ false ∷ []) ((false ∷ false ∷ []) ∷ (false ∷ false ∷ []) ∷ (false ∷ false ∷ []) ∷ []) ([]) (([]) ∷ ([]) ∷ ([]) ∷ [])
zeroRowsChecked : rankCheck (zeroMatrix) zeroRowsCert ≡ true
zeroRowsChecked = refl
zeroRowsRank : rank (zeroMatrix) ≡ 0
zeroRowsRank = rankCheck-sound (zeroMatrix) zeroRowsCert zeroRowsChecked

badFactorCert : RankCertificate 7 5 3
badFactorCert = factored (true ∷ true ∷ true ∷ false ∷ false ∷ []) ((true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷ []) ((true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷ (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []) ((true ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ [])
badFactorRejected : rankCheck E.twoDependencyRows badFactorCert ≡ false
badFactorRejected = refl

-- A 2-by-0 matrix: the theorem and checker allow zero columns.
zeroColumns : Matrix 2 0
zeroColumns = [] ∷ [] ∷ []
zeroColumnsCert : RankCertificate 0 2 0
zeroColumnsCert = factored (false ∷ false ∷ []) ([] ∷ [] ∷ []) [] ([] ∷ [] ∷ [])
zeroColumnsChecked : rankCheck zeroColumns zeroColumnsCert ≡ true
zeroColumnsChecked = refl
zeroColumnsRank : rank zeroColumns ≡ 0
zeroColumnsRank = rankCheck-sound zeroColumns zeroColumnsCert zeroColumnsChecked

-- The checked factorization yields the upper bound.
twoDependencyUpper : rank E.twoDependencyRows ≤ 3
twoDependencyUpper = factorized-upper E.twoDependencyRows S.h E.coefficients
  (factorCheck-sound E.twoDependencyRows S.h E.coefficients E.factorChecked)
