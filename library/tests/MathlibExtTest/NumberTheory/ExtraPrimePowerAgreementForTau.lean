/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExtraPrimePowerAgreementForTau
meta import MathlibExt.NumberTheory.ExtraPrimePowerAgreementForTau

namespace ExtraPrimePowerAgreementForTauTest
open MetaMathlibExt MetaMathlibExt.MurtyTau

-- With τ(3) = 252, the three differences at p = 3 are -2^8·691, -3^5·80 and -5^2·2352.
#guard error 3 252 0 == -176896 && error 3 252 1 == -19440 && error 3 252 2 == -58800

-- The valuation triple at p = 113 and the class of p = 7, which improves all three exponents.
#guard primeAt 28 == 113 && depth 28 0 == 14 && depth 28 1 == 3 && depth 28 2 == 2
#guard primeAt 2 == 7 && liftClass 2 == 7
#guard maximizers 0 == [113]

end ExtraPrimePowerAgreementForTauTest

/--
info: 'MetaMathlibExt.extra_prime_power_agreement_in_three_ramanujan_tau_congruences'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetaMathlibExt.extra_prime_power_agreement_in_three_ramanujan_tau_congruences
