/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CommunicationComplexity.OneWay

/-!
# Optimal one-way protocols

The one-way communication model (`IsBobOnly`, `IsOneWay`, `oneWayDepth`, `ComputesOn`,
`oneWayCommComplexity`, `IsOneWayRandomized`, `randOneWayCost`, `IsAccurateOn` and
`oneWayRandComplexity`) is defined in `CSLibExt.Computability.CommunicationComplexity.OneWay`.

Under the source conditions (finite nonempty inputs, nonempty `D`, `0 ≤ ε < 1/2`),
optimal one-way protocols exist for both costs (`exists_oneWay_optimal`), so the
`sInf` minima defining `oneWayCommComplexity` and `oneWayRandComplexity` are attained
rather than the `sInf ∅ = 0` fallback.
-/

@[expose] public section

namespace Cslib.OneWayCommunicationComplexityWanted

open MathlibExt.Computability.CommunicationComplexity

/-- **Optimal one-way protocols exist.** For finite nonempty input types, a nonempty
promise domain `D`, and $0 \le \varepsilon < 1/2$, some one-way deterministic protocol computing `f`
on `D` has one-way cost exactly $D^{\to}(f, D)$, and some one-way randomized protocol
`ε`-accurate on `D` has one-way cost exactly $R_\varepsilon^{\to}(f, D)$. In particular both
feasible sets are nonempty, so neither `sInf` above uses the $\operatorname{sInf} \emptyset = 0$
fallback. The total-function case is $D = X \times Y$.

Source: I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication
complexity", *Computational Complexity* 8(1):21–49, 1999, doi:10.1007/s000370050018.

Source: E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997, Section 4.2, doi:10.1017/CBO9780511574948. (not read; unverified) -/
theorem_wanted exists_oneWay_optimal {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (D : Set (X × Y))
    (hD : D.Nonempty) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (∃ p : Protocol X Y,
      ComputesOn p f D ∧ IsOneWay p ∧ oneWayDepth p = oneWayCommComplexity f D) ∧
    ∃ P : RandomizedProtocol X Y, IsOneWayRandomized P ∧
      randOneWayCost P = oneWayRandComplexity f D ε ∧ IsAccurateOn P f D ε

end Cslib.OneWayCommunicationComplexityWanted
