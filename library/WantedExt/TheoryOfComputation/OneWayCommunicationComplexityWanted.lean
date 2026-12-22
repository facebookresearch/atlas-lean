/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import MathlibExt.Computability.CommunicationComplexity.Randomized
public import MathlibExt.Computability.CommunicationComplexity.Minimax

/-!
# One-way communication complexity

A one-way protocol restricts interaction to a single message sent by Alice to Bob,
after which Bob outputs the answer. A deterministic `Protocol` is one-way (`IsOneWay`)
when Alice nodes never appear below a Bob node: Alice's phase sends her message, then
Bob's phase (`IsBobOnly`) computes the answer locally. Its cost is `oneWayDepth`, the
worst-case number of Alice bits (Bob's phase is free).

For a promise domain `D ⊆ X × Y` and `f : X → Y → Bool`, correctness is required only
on `D`: `ComputesOn` for deterministic protocols and `IsAccurateOn` (worst-case error
at most `ε` on `D`) for randomized ones. The worst-case deterministic cost `D^→(f, D)`
is `oneWayCommComplexity`; the worst-case `ε`-error randomized cost `R_ε^→(f, D)` is
`oneWayRandComplexity`, the one-way analogue of `randComplexity` over
`IsOneWayRandomized` protocols costed by `randOneWayCost`. The total-function case is
`D = Set.univ`. Public coins are the finitely supported distributions already modeled
by `RandomizedProtocol`, so no separate uniform-coin definitions are given.

Under the source conditions (finite nonempty inputs, nonempty `D`, `0 ≤ ε < 1/2`),
optimal one-way protocols exist for both costs (`exists_oneWay_optimal`), so the
`sInf` minima below are attained rather than the `sInf ∅ = 0` fallback.
-/

@[expose] public section

namespace Cslib.OneWayCommunicationComplexityWanted

open MathlibExt.Computability.CommunicationComplexity

/-- **Bob-only protocol.** A deterministic protocol that never asks Alice to speak:
a leaf, or a Bob node whose children are Bob-only. After Alice's single message,
Bob's local computation is such a protocol. -/
def IsBobOnly {X Y : Type*} : Protocol X Y → Prop
  | Protocol.output _ => True
  | Protocol.alice _ _ _ => False
  | Protocol.bob _ p₀ p₁ => IsBobOnly p₀ ∧ IsBobOnly p₁

/-- **One-way deterministic protocol.** Alice sends a single (possibly multi-bit)
message and Bob then outputs the answer: Alice nodes never appear below a Bob node.
Alice nodes continue one-way, while Bob nodes continue Bob-only (E. Kushilevitz and
N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2,
doi:10.1017/CBO9780511574948). -/
def IsOneWay {X Y : Type*} : Protocol X Y → Prop
  | Protocol.output _ => True
  | Protocol.alice _ p₀ p₁ => IsOneWay p₀ ∧ IsOneWay p₁
  | Protocol.bob _ p₀ p₁ => IsBobOnly p₀ ∧ IsBobOnly p₁

/-- **One-way cost of a deterministic protocol.** The worst-case number of Alice bits,
i.e. the length of her single message; Bob nodes cost nothing, since after the message
Bob only computes locally. For one-way protocols this is the depth of the Alice phase. -/
def oneWayDepth {X Y : Type*} : Protocol X Y → ℕ
  | Protocol.output _ => 0
  | Protocol.alice _ p₀ p₁ => max (oneWayDepth p₀) (oneWayDepth p₁) + 1
  | Protocol.bob _ p₀ p₁ => max (oneWayDepth p₀) (oneWayDepth p₁)

/-- **A protocol computes a promise function.** `ComputesOn p f D` holds when the output
of `p` on every promise pair `(x, y) ∈ D` is `f x y`; outside `D` anything may happen.
This is the promise analogue of `Protocol.Computes`. The total-function case is
`D = Set.univ`. -/
def ComputesOn {X Y : Type*} (p : Protocol X Y) (f : X → Y → Bool)
    (D : Set (X × Y)) : Prop :=
  ∀ x y, (x, y) ∈ D → p.eval x y = f x y

/-- **Deterministic one-way complexity `D^→(f, D)`.** The least one-way cost of a one-way
deterministic protocol computing `f` on the promise domain `D`. If no such protocol
exists, the value is `0` by the convention `sInf ∅ = 0`, as for `commComplexity`;
`exists_oneWay_optimal` states that under its hypotheses the infimum is attained. The
total-function case is `D = Set.univ`.

E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
1997, Section 4.2, doi:10.1017/CBO9780511574948. -/
noncomputable def oneWayCommComplexity {X Y : Type*} (f : X → Y → Bool)
    (D : Set (X × Y)) : ℕ :=
  sInf {d | ∃ p : Protocol X Y, ComputesOn p f D ∧ IsOneWay p ∧ oneWayDepth p = d}

/-- **One-way randomized protocol.** A `RandomizedProtocol` supported on one-way
deterministic protocols: whichever protocol is drawn, Alice sends a single message and
Bob computes the answer. -/
def IsOneWayRandomized {X Y : Type*} (P : RandomizedProtocol X Y) : Prop :=
  ∀ p ∈ P.weights.support, IsOneWay p

/-- **One-way cost of a randomized protocol.** The largest one-way cost of a deterministic
protocol in its support, i.e. the worst-case number of Alice bits. -/
def randOneWayCost {X Y : Type*} (P : RandomizedProtocol X Y) : ℕ :=
  P.weights.support.sup oneWayDepth

/-- **Randomized promise accuracy.** `IsAccurateOn P f D ε` holds when the worst-case
error (`RandomizedProtocol.error`) on every promise pair `(x, y) ∈ D` is at most `ε`;
outside `D` anything may happen. The total-function case is `D = Set.univ`. -/
def IsAccurateOn {X Y : Type*} (P : RandomizedProtocol X Y) (f : X → Y → Bool)
    (D : Set (X × Y)) (ε : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ D → P.error f x y ≤ ε

/-- **Randomized one-way complexity $R_\varepsilon^{\to}(f, D)$.** The least one-way cost of a
randomized protocol supported on one-way deterministic protocols (`IsOneWayRandomized`)
whose worst-case error on the promise domain `D` is at most `ε` (`IsAccurateOn`). It
models non-interactive two-party communication with shared randomness, and parallels
`randComplexity` with `randOneWayCost` in place of `RandomizedProtocol.cost`. If none
meets the bound, the value is $0$ by the convention $\operatorname{sInf} \emptyset = 0$;
`exists_oneWay_optimal` states that under its hypotheses the infimum is attained. The
total-function case is $D = X \times Y$.

Source: I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication
complexity", *Computational Complexity* 8(1):21–49, 1999, doi:10.1007/s000370050018.

Source: E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997, Section 4.2, doi:10.1017/CBO9780511574948. -/
noncomputable def oneWayRandComplexity {X Y : Type*} (f : X → Y → Bool)
    (D : Set (X × Y)) (ε : ℝ) : ℕ :=
  sInf {c | ∃ P : RandomizedProtocol X Y,
    IsOneWayRandomized P ∧ randOneWayCost P ≤ c ∧ IsAccurateOn P f D ε}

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
