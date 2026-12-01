{-# OPTIONS --safe --without-K #-}
module Sat.Examples.EmptyRefutation where

open import Data.Bool.Base using (true)
open import Data.Vec.Base using ([])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Fin.Base as Fin
open import Coding.Vector.CSS
open import Sat.CSSCNF
open import Coding.Vector.DistanceCorrection using (DistanceAtLeast)
import Sat.Resolution as Sat

emptyCode : Code 0 0 0
emptyCode = css [] []
module Empty1 = Actual emptyCode 1

p0 : Sat.Proof Empty1.cssCNF
p0 = Sat.input (Fin.zero)

p1 : Sat.Proof Empty1.cssCNF
p1 = Sat.input (Fin.suc (Fin.zero))

p2 : Sat.Proof Empty1.cssCNF
p2 = Sat.input (Fin.suc (Fin.suc (Fin.zero)))

p3 : Sat.Proof Empty1.cssCNF
p3 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))

p4 : Sat.Proof Empty1.cssCNF
p4 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))

p5 : Sat.Proof Empty1.cssCNF
p5 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))

p6 : Sat.Proof Empty1.cssCNF
p6 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))) p5 p4

p7 : Sat.Proof Empty1.cssCNF
p7 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))

p8 : Sat.Proof Empty1.cssCNF
p8 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))

p9 : Sat.Proof Empty1.cssCNF
p9 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))

p10 : Sat.Proof Empty1.cssCNF
p10 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))) p9 p8

p11 : Sat.Proof Empty1.cssCNF
p11 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))

p12 : Sat.Proof Empty1.cssCNF
p12 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))) p11 p6

p13 : Sat.Proof Empty1.cssCNF
p13 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))) p12 p10

p14 : Sat.Proof Empty1.cssCNF
p14 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))

p15 : Sat.Proof Empty1.cssCNF
p15 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))) p14 p13

p16 : Sat.Proof Empty1.cssCNF
p16 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))))))

p17 : Sat.Proof Empty1.cssCNF
p17 = Sat.resolve (Fin.suc (Fin.suc (Fin.zero))) p16 p15

p18 : Sat.Proof Empty1.cssCNF
p18 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))

p19 : Sat.Proof Empty1.cssCNF
p19 = Sat.resolve (Fin.suc (Fin.zero)) p18 p17

p20 : Sat.Proof Empty1.cssCNF
p20 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))

p21 : Sat.Proof Empty1.cssCNF
p21 = Sat.resolve (Fin.zero) p20 p19

refutation : Sat.Proof Empty1.cssCNF
refutation = p21
checked-refutation : Sat.check refutation ≡ true
checked-refutation = refl
distance-lower : DistanceAtLeast emptyCode 1
distance-lower = Empty1.resolution⇒distance refutation checked-refutation
