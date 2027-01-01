/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Threshold and final size of SIR epidemics on random intersection graphs

Ball, Sirl and Trapman (2014) study the stochastic SIR epidemic on a random intersection graph.
Fix `α > 0` and laws `A`, `B` on `[0, ∞)` with `μ = E[A] = α E[B] ∈ (0, ∞)`. The `n` individuals
and `⌊α n⌋` groups get i.i.d. weights `A_i ∼ A` and `B_j ∼ B`; given the weights, individual `i`
and group `j` share a `Poisson(A_i B_j / (μ n))` number of edges, independently over the pairs;
and two distinct individuals are neighbours in the random intersection graph `G^{(n)}` iff they
share a group. One individual, chosen uniformly at random, is initially infectious and the others
are susceptible. Every individual contacts each of its neighbours at the points of independent
Poisson processes of rate `1`; an infectious individual infects the susceptibles it contacts and
stays infectious for a period with law `I` on `(0, ∞]` (infinite periods allowed), the periods
being i.i.d. and independent of the contacts.

The early epidemic is approximated by the forward branching process `𝒵^f`, whose individuals are
typed by their infectious periods, and the susceptibility set of an individual by the single-type
backward branching process `𝒵^b`. With `R_*` the threshold parameter, `ρ` and `ρ^b` the survival
probabilities of `𝒵^f` and `𝒵^b`, and `𝓡^{(n)}` the set of individuals ever infected (infinite
infectious periods included), the source shows: `ρ > 0` iff `R_* > 1`, and, when `R_* > 1`, the
type-dependent survival probability of `𝒵^f` is the unique nonzero solution of its fixed-point
equation (Eq. (4.1), Lemma 4.1 and Theorem 4.2); `P(|𝓡^{(n)}| = k) → P(|𝒵^f| = k)` (Theorem 3.3);
for `R_* > 1`, `P(||𝓡^{(n)}| / n - ρ^b| < ε) → ρ` for `0 < ε < ρ^b` (Theorem 3.4); `|𝓡^{(n)}| / n`
converges in distribution to `T_F` with law `ρ δ_{ρ^b} + (1 - ρ) δ_0` (Theorem 3.5); `R_*` may be
computed from local susceptibility sets (Remark 3.1); for `R_* > 1`, `ρ^b = 1 - f_{C^b}(ξ)` with `ξ`
the root of `f_{C̃^b}(s) = s` in `[0, 1)` (Eq. (3.5)); and for a constant infectious period the
local epidemic and local susceptibility set sizes agree in law and `ρ = ρ^b` (Remark 3.2).

The encoding:

* Outcomes are read from the epidemic generated digraph (Section 2.3 of the source): the arc
  `a → b` joins neighbours when `a`'s first contact with `b`, after a time with the exponential
  law of rate `1` from the start of `a`'s infectious period, comes before that period ends. Given
  the graph and all the periods, the potential arcs are independent and this one has probability
  `1 - e^{-x_a}`. As the source
  notes, the individuals reached from the initial infective are distributed as `𝓡^{(n)}`; within
  a clique, the members reached from member `0` form a litter and those reaching it a local
  susceptibility set.
* `G^{(n)}` depends on the bipartite multigraph only through which individual–group pairs share an
  edge (Remark 2.1 of the source). A pair shares one with probability `1 - e^{-A_i B_j / (μ n)}`;
  a membership clock `E_{ij}` with the exponential law of rate `1` decides it by
  `E_{ij} < A_i B_j / (μ n)`.
* The branching processes are built on Ulam–Harris labels (lists of child indices): every
  individual draws its children from its own independent family randomness (`Family`).

Sources: F. Ball, D. Sirl and P. Trapman, "Epidemics on random intersection graphs", The Annals of
Applied Probability 24(3) (2014) 1081–1128, Sections 2–4 (Eqs. (2.1), (2.2), (3.1), (3.4), (3.5),
(4.1), Remarks 2.1, 3.1 and 3.2, Theorems 3.3–3.5 and 4.2, Lemma 4.1), arXiv:1011.4242.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import MathlibExt.Probability.Distributions.PoissonKernel

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RandomIntersectionGraphSIRWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### Laws -/

/-- **Mixed Poisson law.** For a probability law `ν`, `MP(ν)` is the law on `ℕ` of a Poisson count
whose mean is drawn from `ν`, so that `P(Y = k) = E[e^{-W} W^k / k!]` for `W ∼ ν`
(`mixedPoisson_singleton`; Section 2.1 of the source). -/
noncomputable def mixedPoisson (ν : Measure ℝ≥0) : Measure ℕ :=
  poissonMeasureKernel ∘ₘ ν

instance instIsProbabilityMeasureMixedPoisson (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mixedPoisson ν) := by
  unfold mixedPoisson
  infer_instance

-- The masses of the mixed Poisson law: `MP(ν){k} = ∫ e^{-w} w^k / k! dν(w)`.
theorem mixedPoisson_singleton (ν : Measure ℝ≥0) (k : ℕ) :
    mixedPoisson ν {k} =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(w : ℝ)) * (w : ℝ) ^ k / k.factorial) ∂ν := by
  rw [mixedPoisson, Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _)]
  simp only [poissonMeasureKernel_apply, poissonMeasure_singleton]

/-- **Size-biased law.** `ν̃(dw) = w ν(dw) / E[W]` for `W ∼ ν` (Eq. (2.1) of the source); it is a
probability measure when `0 < E[W] < ∞` (`isProbabilityMeasure_sizeBiased`). -/
noncomputable def sizeBiased (ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  ν.withDensity fun w => (w : ℝ≥0∞) / ∫⁻ v, (v : ℝ≥0∞) ∂ν

-- A size-biased law is a probability measure when `0 < E[W] < ∞`.
theorem isProbabilityMeasure_sizeBiased {ν : Measure ℝ≥0} (h0 : ∫⁻ w, (w : ℝ≥0∞) ∂ν ≠ 0)
    (htop : ∫⁻ w, (w : ℝ≥0∞) ∂ν ≠ ∞) : IsProbabilityMeasure (sizeBiased ν) := by
  constructor
  rw [sizeBiased, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ measurable_coe_nnreal_ennreal, ENNReal.mul_inv_cancel h0 htop]

/-- **Contact clock law.** The exponential law with rate `1`: the law of the time from the start of
an infectious period to the first point of a Poisson process of contacts with rate `1`. -/
noncomputable def clockLaw : Measure ℝ :=
  expMeasure 1

instance instIsProbabilityMeasureClockLaw : IsProbabilityMeasure clockLaw :=
  isProbabilityMeasure_expMeasure one_pos

/-! ### The model -/

/-- **The model `𝓔^{(n)}(A, B, I)`** of the source (Sections 2.2 and 2.3): the number `α > 0` of
groups per individual; the laws `A` and `B` of the individual and group weights, with
`μ = E[A] = α E[B] ∈ (0, ∞)` (Eq. (2.2)); and the law `I` of an infectious period, on `[0, ∞]`
with `P(I = 0) = 0` (infinite periods are allowed). -/
structure Model where
  /-- The number of groups per individual. -/
  α : ℝ
  /-- The law of the weight of an individual. -/
  A : Measure ℝ≥0
  /-- The law of the weight of a group. -/
  B : Measure ℝ≥0
  /-- The law of an infectious period. -/
  I : Measure ℝ≥0∞
  /-- `A` is a probability measure. -/
  isProbabilityMeasure_A : IsProbabilityMeasure A
  /-- `B` is a probability measure. -/
  isProbabilityMeasure_B : IsProbabilityMeasure B
  /-- `I` is a probability measure. -/
  isProbabilityMeasure_I : IsProbabilityMeasure I
  /-- `α > 0`. -/
  α_pos : 0 < α
  /-- `E[A] > 0`. -/
  mean_A_pos : 0 < ∫⁻ a, (a : ℝ≥0∞) ∂A
  /-- `E[A] < ∞`. -/
  mean_A_lt_top : ∫⁻ a, (a : ℝ≥0∞) ∂A < ∞
  /-- `E[A] = α E[B]`. -/
  mean_A_eq : ∫⁻ a, (a : ℝ≥0∞) ∂A = ENNReal.ofReal α * ∫⁻ b, (b : ℝ≥0∞) ∂B
  /-- `P(I = 0) = 0`. -/
  I_zero : I {0} = 0

namespace Model

attribute [instance] isProbabilityMeasure_A isProbabilityMeasure_B isProbabilityMeasure_I

variable (M : Model)

/-- The mean weight `μ = E[A]` of an individual. -/
noncomputable def μ : ℝ :=
  (∫⁻ a, (a : ℝ≥0∞) ∂M.A).toReal

theorem mean_B_ne_zero : ∫⁻ b, (b : ℝ≥0∞) ∂M.B ≠ 0 := by
  intro h
  have := M.mean_A_eq
  rw [h, mul_zero] at this
  exact M.mean_A_pos.ne' this

theorem mean_B_ne_top : ∫⁻ b, (b : ℝ≥0∞) ∂M.B ≠ ∞ := by
  intro h
  have := M.mean_A_eq
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr M.α_pos).ne'] at this
  exact M.mean_A_lt_top.ne this

instance instIsProbabilityMeasureSizeBiasedA : IsProbabilityMeasure (sizeBiased M.A) :=
  isProbabilityMeasure_sizeBiased M.mean_A_pos.ne' M.mean_A_lt_top.ne

instance instIsProbabilityMeasureSizeBiasedB : IsProbabilityMeasure (sizeBiased M.B) :=
  isProbabilityMeasure_sizeBiased M.mean_B_ne_zero M.mean_B_ne_top

end Model

/-! ### Local epidemics in a clique -/

/-- **The randomness of a clique.** The infectious periods `x b` of its members `b = 0, 1, 2, …`
and, for each ordered pair of members `(a, b)`, the time `τ a b` from the start of `a`'s
infectious period to its first contact with `b`. -/
abbrev LocalSample :=
  (ℕ → ℝ≥0∞) × (ℕ → ℕ → ℝ)

/-- For a probability law `I`, the law of a `LocalSample`: i.i.d. infectious periods with law `I`
and i.i.d. contact times with the exponential law of rate `1` (`clockLaw`), all independent. -/
noncomputable def localLaw (I : Measure ℝ≥0∞) : Measure LocalSample :=
  (Measure.infinitePi fun _ : ℕ => I).prod
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => clockLaw)

instance instIsProbabilityMeasureLocalLaw (I : Measure ℝ≥0∞) [IsProbabilityMeasure I] :
    IsProbabilityMeasure (localLaw I) := by
  unfold localLaw
  infer_instance

/-- **The epidemic generated digraph of a clique.** In a clique with members `0, 1, …, m`, the arc
`a → b` is present when `a ≠ b` and `a` contacts `b` before its infectious period ends,
`τ a b < x a`; given all the periods, the potential arcs are independent and this one has
probability `1 - e^{-x a}` (Section 2.3 of the source). -/
def localArc (m : ℕ) (ω : LocalSample) (a b : ℕ) : Prop :=
  a ≠ b ∧ a ≤ m ∧ b ≤ m ∧ ENNReal.ofReal (ω.2 a b) < ω.1 a

open Classical in
/-- **Litter.** In a clique with members `0, 1, …, m`, the members `1, …, m` infected in the local
epidemic started by member `0`: those reached from `0` along arcs of the epidemic generated
digraph. Under `localLaw I` its size is the size `T(m)` of a local epidemic of the source. -/
noncomputable def litter (m : ℕ) (ω : LocalSample) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun b => Relation.ReflTransGen (localArc m ω) 0 b

open Classical in
/-- **Local susceptibility set.** In a clique with members `0, 1, …, m`, the members `1, …, m` from
which member `0` is reached along arcs of the epidemic generated digraph. Under `localLaw I` its
size is the size `S(m)` of a local susceptibility set of the source. -/
noncomputable def localSusceptibilitySet (m : ℕ) (ω : LocalSample) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun b => Relation.ReflTransGen (localArc m ω) b 0

/-- **Threshold parameter** `R_* = E_{Y̌}[E[T(Y̌) | Y̌]] E[Ã]` (Eq. (3.1) of the source), a value in
`[0, ∞]`: here `Y̌ ∼ MP(B̃)` and `T(m)` is the size of a local epidemic in a clique of `m + 1`
members whose infectious periods are i.i.d. with law `I`. -/
noncomputable def thresholdParameter (M : Model) : ℝ≥0∞ :=
  (∑' m, mixedPoisson (sizeBiased M.B) {m} * ∫⁻ ω, ((litter m ω).card : ℝ≥0∞) ∂localLaw M.I) *
    ∫⁻ a, (a : ℝ≥0∞) ∂sizeBiased M.A

/-! ### The forward and backward branching processes -/

/-- **The family randomness of an individual** of a branching process: its number of cliques if it
is the ancestor (law `MP(A)`) and if it is not (law `MP(Ã)`, the cliques besides the one it was
infected through), and for each clique `c = 0, 1, …` the number `Y̌_c` of its other members (law
`MP(B̃)`) and its `LocalSample`, in which the individual is member `0`. -/
abbrev Family :=
  ℕ × ℕ × (ℕ → ℕ) × (ℕ → LocalSample)

/-- The law of a `Family`: its components are independent, with laws `MP(A)`, `MP(Ã)`, i.i.d.
`MP(B̃)` and i.i.d. `localLaw I`. -/
noncomputable def familyLaw (M : Model) : Measure Family :=
  (mixedPoisson M.A).prod ((mixedPoisson (sizeBiased M.A)).prod
    ((Measure.infinitePi fun _ : ℕ => mixedPoisson (sizeBiased M.B)).prod
      (Measure.infinitePi fun _ : ℕ => localLaw M.I)))

instance instIsProbabilityMeasureFamilyLaw (M : Model) : IsProbabilityMeasure (familyLaw M) := by
  unfold familyLaw
  infer_instance

/-- The number of cliques of an individual with family `f`: `f.1` for the ancestor
(`root = true`) and `f.2.1` otherwise. -/
def Family.cliques (f : Family) (root : Bool) : ℕ :=
  if root then f.1 else f.2.1

/-- The number `Y̌_c` of members of clique `c` besides the individual. -/
def Family.others (f : Family) (c : ℕ) : ℕ :=
  f.2.2.1 c

/-- The `LocalSample` of clique `c`. -/
def Family.localSample (f : Family) (c : ℕ) : LocalSample :=
  f.2.2.2 c

/-- The `LocalSample` of clique `c` with the infectious period of member `0`, the individual
itself, set to its type `x`. -/
def Family.sampleAt (f : Family) (x : ℝ≥0∞) (c : ℕ) : LocalSample :=
  (Function.update (f.localSample c).1 0 x, (f.localSample c).2)

/-- **Children in the forward branching process.** The types of the children of an individual of
type `x` with family `f`, litter by litter over its cliques: the infectious periods of the members
that the local epidemics it starts infect (Section 3.2.2 of the source). -/
noncomputable def offspringTypes (root : Bool) (x : ℝ≥0∞) (f : Family) : List ℝ≥0∞ :=
  (List.range (f.cliques root)).flatMap fun c =>
    ((litter (f.others c) (f.sampleAt x c)).sort (· ≤ ·)).map (f.sampleAt x c).1

/-- **Types in a forward family tree.** For family randomness `ω` indexed by Ulam–Harris labels
(lists of child indices), `descendantType ω root x u v` is the type of the descendant at the
relative path `v` below the individual with label `u`, type `x` and ancestor flag `root`, or `none`
when there is no such descendant; the `i`-th child of the individual labelled `u` has label
`u ++ [i]`. -/
noncomputable def descendantType (ω : List ℕ → Family) :
    Bool → ℝ≥0∞ → List ℕ → List ℕ → Option ℝ≥0∞
  | _, x, _, [] => some x
  | root, x, u, i :: v =>
    (offspringTypes root x (ω u))[i]?.bind fun y => descendantType ω false y (u ++ [i]) v

/-- **Forward family tree.** The labels of the individuals of the forward branching process
`𝒵^f` (with `root = true`), or of `𝒵̃^f` (with `root = false`: every individual, the first one
included, draws its cliques as a non-ancestor of `𝒵^f` does), started from one individual of type
`x`, with family randomness `ω`. -/
def forwardTree (root : Bool) (x : ℝ≥0∞) (ω : List ℕ → Family) : Set (List ℕ) :=
  {v | (descendantType ω root x [] v).isSome}

/-- A family tree survives when each of its generations is nonempty. -/
def Survives (T : Set (List ℕ)) : Prop :=
  ∀ k, ∃ v ∈ T, v.length = k

/-- The law of the forward branching process `𝒵^f`: the type of the ancestor, with law `I`, and
i.i.d. family randomness with law `familyLaw`, all independent. -/
noncomputable def forwardLaw (M : Model) : Measure (ℝ≥0∞ × (List ℕ → Family)) :=
  M.I.prod (Measure.infinitePi fun _ : List ℕ => familyLaw M)

instance instIsProbabilityMeasureForwardLaw (M : Model) :
    IsProbabilityMeasure (forwardLaw M) := by
  unfold forwardLaw
  infer_instance

/-- `P(|𝒵^f| = k)`: the probability that the total progeny of `𝒵^f`, the ancestor included, is
`k`. -/
noncomputable def totalProgenyProb (M : Model) (k : ℕ) : ℝ :=
  (forwardLaw M).real {p | (forwardTree true p.1 p.2).encard = k}

/-- The survival probability `ρ` of the forward branching process `𝒵^f`. -/
noncomputable def survivalProb (M : Model) : ℝ :=
  (forwardLaw M).real {p | Survives (forwardTree true p.1 p.2)}

/-- The type-dependent survival probability `ρ̃(x)`: the probability that `𝒵̃^f`, started from one
individual of type `x`, survives, which is the probability that the line of descent of a
non-ancestor individual of type `x` in `𝒵^f` survives. -/
noncomputable def survivalProbTilde (M : Model) (x : ℝ≥0∞) : ℝ≥0∞ :=
  Measure.infinitePi (fun _ : List ℕ => familyLaw M) {ω | Survives (forwardTree false x ω)}

/-- **The functional `Φ̃`** (Section 4 of the source). For a measurable test function `h` with
values in `[0, 1]`, `Φ̃(h)(x)` is the probability that an individual of type `x` of `𝒵̃^f` has at
least one marked child when each child of type `y` is marked with probability `h y`, independently:
one minus the expectation of `∏ (1 - h y)` over its children. -/
noncomputable def nextGeneration (M : Model) (h : ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  1 - ∫⁻ f, ((offspringTypes false x f).map fun y => 1 - h y).prod ∂familyLaw M

/-- **Children in the backward branching process.** The number of children of an individual with
family `f`: the sum over its cliques of the sizes of its local susceptibility sets
(Section 3.3 of the source). -/
noncomputable def backwardOffspring (root : Bool) (f : Family) : ℕ :=
  ∑ c ∈ Finset.range (f.cliques root), (localSusceptibilitySet (f.others c) (f.localSample c)).card

/-- `InBackwardTree ω root u v`: the descendant at the relative path `v` below the individual with
label `u` and ancestor flag `root` exists in the backward family tree with family randomness `ω`. -/
def InBackwardTree (ω : List ℕ → Family) : Bool → List ℕ → List ℕ → Prop
  | _, _, [] => True
  | root, u, i :: v => i < backwardOffspring root (ω u) ∧ InBackwardTree ω false (u ++ [i]) v

/-- **Backward family tree.** The labels of the individuals of the backward branching process
`𝒵^b`, with family randomness `ω`. -/
def backwardTree (ω : List ℕ → Family) : Set (List ℕ) :=
  {v | InBackwardTree ω true [] v}

/-- The survival probability `ρ^b` of the backward branching process `𝒵^b`, whose ancestor has
`C^b = ∑_{i ≤ X} S(Y̌_i)` children and every other individual `C̃^b = ∑_{i ≤ X̌} S(Y̌_i)`, with
`X ∼ MP(A)`, `X̌ ∼ MP(Ã)` and `Y̌_i ∼ MP(B̃)`. -/
noncomputable def backwardSurvivalProb (M : Model) : ℝ :=
  (Measure.infinitePi fun _ : List ℕ => familyLaw M).real {ω | Survives (backwardTree ω)}

/-- For `0 ≤ s ≤ 1`, `E_{Y̌}[f_{S(Y̌) | Y̌}(s)] = ∑_m P(Y̌ = m) E[s^{S(m)}]`, with `Y̌ ∼ MP(B̃)`. -/
noncomputable def localSusceptibilityPGF (M : Model) (s : ℝ) : ℝ :=
  ∑' m, (mixedPoisson (sizeBiased M.B)).real {m} *
    ∫ ω, s ^ (localSusceptibilitySet m ω).card ∂localLaw M.I

/-- For `0 ≤ s ≤ 1`, `f_{C^b}(s) = φ_A(1 - E_{Y̌}[f_{S(Y̌) | Y̌}(s)])`, with `φ_A(θ) = E[e^{-θ A}]`.
-/
noncomputable def backwardPGF (M : Model) (s : ℝ) : ℝ :=
  ∫ a, Real.exp (-((1 - localSusceptibilityPGF M s) * a)) ∂M.A

/-- For `0 ≤ s ≤ 1`, `f_{C̃^b}(s) = φ_{Ã}(1 - E_{Y̌}[f_{S(Y̌) | Y̌}(s)])`, with
`φ_{Ã}(θ) = E[e^{-θ Ã}]`. -/
noncomputable def backwardPGFTilde (M : Model) (s : ℝ) : ℝ :=
  ∫ a, Real.exp (-((1 - localSusceptibilityPGF M s) * a)) ∂sizeBiased M.A

/-! ### The epidemic on the random intersection graph -/

/-- The number `⌊α n⌋` of groups. -/
noncomputable def groups (M : Model) (n : ℕ) : ℕ :=
  ⌊M.α * n⌋₊

/-- **A sample of the epidemic** among `n` individuals and `m` groups: the individual weights
`A_i`, the group weights `B_j`, the membership clocks `E_{ij}`, the infectious periods `x_i`, the
contact times `τ_{ik}` (from the start of `i`'s infectious period to its first contact with `k`)
and the initial infective. -/
abbrev EpidemicSample (n m : ℕ) :=
  (Fin n → ℝ≥0) × (Fin m → ℝ≥0) × (Fin n → Fin m → ℝ) × (Fin n → ℝ≥0∞) ×
    (Fin n → Fin n → ℝ) × Fin n

/-- For `n ≥ 1`, the law of the epidemic among `n` individuals and `⌊α n⌋` groups: i.i.d. individual
weights with law `A`, i.i.d. group weights with law `B`, i.i.d. membership clocks and contact times
with the exponential law of rate `1`, i.i.d. infectious periods with law `I`, and a uniform initial
infective, all independent. -/
noncomputable def epidemicLaw (M : Model) (n : ℕ) : Measure (EpidemicSample n (groups M n)) :=
  (Measure.pi fun _ => M.A).prod ((Measure.pi fun _ => M.B).prod
    ((Measure.pi fun _ => Measure.pi fun _ => clockLaw).prod ((Measure.pi fun _ => M.I).prod
      ((Measure.pi fun _ => Measure.pi fun _ => clockLaw).prod (uniformOn Set.univ)))))

-- The law of the epidemic is a probability measure when there is at least one individual.
instance instIsProbabilityMeasureEpidemicLaw (M : Model) (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (epidemicLaw M n) := by
  unfold epidemicLaw
  infer_instance

/-- **Group membership.** Individual `i` is in group `j` when its membership clock rings before
`A_i B_j / (μ n)`: given the weights, this has probability `1 - e^{-A_i B_j / (μ n)}`, the
probability that the two share at least one of their `Poisson(A_i B_j / (μ n))` edges. -/
def InGroup (M : Model) {n m : ℕ} (ω : EpidemicSample n m) (i : Fin n) (j : Fin m) : Prop :=
  ω.2.2.1 i j < (ω.1 i : ℝ) * ω.2.1 j / (M.μ * n)

/-- **The random intersection graph `G^{(n)}`**: two distinct individuals are adjacent when they
share a group. -/
def Adjacent (M : Model) {n m : ℕ} (ω : EpidemicSample n m) (i k : Fin n) : Prop :=
  i ≠ k ∧ ∃ j, InGroup M ω i j ∧ InGroup M ω k j

/-- **The epidemic generated digraph** on `G^{(n)}`: the arc `i → k` is present when `i` and `k` are
adjacent and `i` contacts `k` before its infectious period ends. -/
def EpidemicArc (M : Model) {n m : ℕ} (ω : EpidemicSample n m) (i k : Fin n) : Prop :=
  Adjacent M ω i k ∧ ENNReal.ofReal (ω.2.2.2.2.1 i k) < ω.2.2.2.1 i

open Classical in
/-- **The individuals ever infected** `𝓡^{(n)}`, including those with infinite infectious periods,
who never recover: those reached from the initial infective along arcs of the epidemic generated
digraph, the initial infective included. -/
noncomputable def recovered (M : Model) {n m : ℕ} (ω : EpidemicSample n m) : Finset (Fin n) :=
  Finset.univ.filter fun k => Relation.ReflTransGen (EpidemicArc M ω) ω.2.2.2.2.2 k

/-! ### The theorem -/

/-- **Threshold and final size of SIR epidemics on random intersection graphs** (Ball, Sirl and
Trapman 2014). For a model with `α > 0`, weight laws `A` and `B` with `μ = E[A] = α E[B] ∈ (0, ∞)`
and an infectious period law `I` with `P(I = 0) = 0`:

1. `ρ > 0` iff `R_* > 1`; the type-dependent survival probability `ρ̃` of `𝒵^f` solves
   `ρ̃ = Φ̃(ρ̃)`, and every measurable `h` with values in `[0, 1]`, not identically zero, that
   solves `h = Φ̃(h)` is `ρ̃` (Eq. (4.1), Lemma 4.1 and Theorem 4.2).
2. For every `k`, `P(|𝓡^{(n)}| = k) → P(|𝒵^f| = k)` as `n → ∞` (Theorem 3.3; both sides vanish for
   `k = 0`).
3. If `R_* > 1`, then for every `0 < ε < ρ^b`, `P(||𝓡^{(n)}| / n - ρ^b| < ε) → ρ` (Theorem 3.4).
4. `|𝓡^{(n)}| / n` converges in distribution to `T_F` with law `ρ δ_{ρ^b} + (1 - ρ) δ_0`:
   `E[g(|𝓡^{(n)}| / n)] → ρ g(ρ^b) + (1 - ρ) g(0)` for every bounded continuous `g`
   (Theorem 3.5).
5. `R_* = E_{Y̌}[E[S(Y̌) | Y̌]] E[Ã]` (Remark 3.1).
6. If `R_* > 1`, then `f_{C̃^b}(s) = s` has exactly one root `ξ` in `[0, 1)`, and
   `ρ^b = 1 - f_{C^b}(ξ)` (Eq. (3.5) with `R_*^b = R_*`).
7. If `I` is a point mass, then for every `m` the local epidemic size `T(m)` and the local
   susceptibility set size `S(m)` have the same law, and `ρ = ρ^b` (Remark 3.2).

The source proves item 1 for infectious periods with support `(0, ∞]` (Lemma 4.1 for absolutely
continuous ones), and states that the extension to other laws is straightforward.

Source: F. Ball, D. Sirl and P. Trapman, "Epidemics on random intersection graphs", The Annals of
Applied Probability 24(3) (2014) 1081–1128, Theorems 3.3–3.5 and 4.2, Lemma 4.1, Eqs. (3.5) and
(4.1), Remarks 3.1 and 3.2, arXiv:1011.4242. -/
theorem_wanted threshold_and_finalSize (M : Model) :
    (0 < survivalProb M ↔ 1 < thresholdParameter M) ∧
    (∀ x, survivalProbTilde M x = nextGeneration M (survivalProbTilde M) x) ∧
    (∀ h : ℝ≥0∞ → ℝ≥0∞, Measurable h → (∀ x, h x ≤ 1) → (∀ x, h x = nextGeneration M h x) →
      h ≠ 0 → h = survivalProbTilde M) ∧
    (∀ k : ℕ, Tendsto (fun n => (epidemicLaw M n).real {ω | (recovered M ω).card = k}) atTop
      (𝓝 (totalProgenyProb M k))) ∧
    (1 < thresholdParameter M → ∀ ε : ℝ, 0 < ε → ε < backwardSurvivalProb M →
      Tendsto (fun n : ℕ => (epidemicLaw M n).real
        {ω | |((recovered M ω).card : ℝ) / n - backwardSurvivalProb M| < ε}) atTop
        (𝓝 (survivalProb M))) ∧
    (∀ g : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => ∫ ω, g (((recovered M ω).card : ℝ) / n) ∂epidemicLaw M n)
      atTop (𝓝 (survivalProb M * g (backwardSurvivalProb M) + (1 - survivalProb M) * g 0))) ∧
    thresholdParameter M = (∑' m, mixedPoisson (sizeBiased M.B) {m} *
      ∫⁻ ω, ((localSusceptibilitySet m ω).card : ℝ≥0∞) ∂localLaw M.I) *
        ∫⁻ a, (a : ℝ≥0∞) ∂sizeBiased M.A ∧
    (1 < thresholdParameter M → ∃ ξ ∈ Set.Ico (0 : ℝ) 1, backwardPGFTilde M ξ = ξ ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, backwardPGFTilde M s = s → s = ξ) ∧
      backwardSurvivalProb M = 1 - backwardPGF M ξ) ∧
    (∀ ι : ℝ≥0∞, M.I = Measure.dirac ι →
      (∀ m k : ℕ, localLaw M.I {ω | (litter m ω).card = k} =
        localLaw M.I {ω | (localSusceptibilitySet m ω).card = k}) ∧
      survivalProb M = backwardSurvivalProb M)

end WantedExt.Biology.Epidemiology.RandomIntersectionGraphSIRWanted
