/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Mathlib.Logic.Equiv.Multiset
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The nested Kingman coalescent

The **nested Kingman coalescent** (Blancas, Duchamps, Lambert and Siri-Jégousse 2018; Lambert
and Schertzer 2020, §1.1) is the joint genealogy of species and of the gene lineages they carry:

* each pair of species merges at rate `1`, and the two species pool their gene lineages, which
  do not merge then;
* conditionally on the species tree, each pair of gene lineages lying in the same species merges
  at rate `c`.

So the species follow Kingman's coalescent, the Λ-coalescent with `Λ = δ₀`, in which each pair
of blocks merges at rate `λ_{s,2} = 1` (`LambdaCoalescent.mergerRate_dirac_zero`), and inside
each species the gene lineages follow Kingman's coalescent run at speed `c`.

Only the numbers of gene lineages carried by the species are recorded: a `State` is the
multiset of these numbers, one entry per species, so the species are not labelled. The
multiset evolves as a continuous-time Markov chain (Lambert and Schertzer record the same
numbers as a vector `Π_t`, indexed by the species ordered by their least element, and only use
functions of this multiset: its empirical distribution and its sum). From a state with `s`
species carrying `a₁, …, a_s` gene lineages:

* each pair of species `{i, j}` merges at rate `λ_{s,2}`, Pitman's merger rate of `δ₀`
  (`LambdaCoalescent.mergerRate`), giving one species with `a_i + a_j` gene lineages;
* in each species `i`, two of its `a_i` gene lineages merge at rate `c λ_{a_i}`, where
  `λ_a = a.choose 2` is the total merger rate of `a` blocks in Kingman's coalescent
  (`LambdaCoalescent.totalMergerRate`), leaving `a_i - 1` gene lineages in that species.

`transitions c x` lists these transitions of a state `x` with their rates. The chain is the
jump–hold chain of `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold`, driven
by i.i.d. steps of law `inputMeasure c`, with jump law `jumpPMF c` and holding rate
`holdRate c`. A state whose total rate is `0` (for `c > 0`, one with at most one species,
carrying at most one gene lineage) is absorbing: there the chain makes fictitious steps of rate
`1` that keep the state, as in `MathlibExt.Probability.Process.EventJumpHold`, which does not
change the law of its path. No transition leads back to its own state with a positive rate.

## Main definitions

* `NestedKingman.State`: a state, the multiset of the numbers of gene lineages per species,
  with its number of species `State.speciesCount` and of gene lineages `State.geneCount`.
* `NestedKingman.transitions c x`, `NestedKingman.totalRate c x`, `NestedKingman.jumpRate c x y`:
  the transitions out of `x` with their rates, their total rate, and the rate from `x` to `y`.
* `NestedKingman.jumpPMF c`, `NestedKingman.holdRate c`, `NestedKingman.inputMeasure c`,
  `NestedKingman.path c x ω t`: the jump law, the holding rate, the law of the driving steps and
  the path started at `x`.
* `NestedKingman.ofCounts s a`, `NestedKingman.iidInitialLaw σ ξ`: the state of `s` species
  carrying `a 0, …, a (s - 1)` gene lineages, and its law when `s ∼ σ` and, independently, the
  `a i` are i.i.d. of law `ξ`.
* `NestedKingman.lawFrom c κ`: the joint law of an initial state of law `κ` and of independent
  driving steps; the chain is then `ω ↦ path c ω.1 ω.2`.
* `NestedKingman.scaledEmpiricalMeasure n x`: the empirical distribution
  `(1 / s) ∑_{i ≤ s} δ_{a_i / n}` of the numbers of gene lineages per species divided by `n`.
* `NestedKingman.IsInfinitePopulation c P X`: `X` is a nested Kingman coalescent coming down
  from infinitely many species (Lambert and Schertzer 2020, Definition 5.2).

## Main results

* `NestedKingman.tsum_jumpRate`: the rates out of `x` add up to `totalRate c x`.
* `NestedKingman.totalRate_eq`: `totalRate c x = s.choose 2 + c ∑_i a_i.choose 2`.
* `NestedKingman.jumpPMF_apply`: away from absorbing states, the chain jumps from `x` to `y`
  with probability `jumpRate c x y / totalRate c x`.
* `NestedKingman.isProbabilityMeasure_scaledEmpiricalMeasure`: with at least one species, the
  empirical distribution is a probability measure.

## References

* A. Lambert and E. Schertzer, *Coagulation-transport equations and the nested coalescents*,
  Probab. Theory Related Fields 176 (2020), 77–147, doi:10.1007/s00440-019-00914-4; preprint
  arXiv:1807.09153, §1.1, §1.2 and §5 (Definition 5.2).
* A. Blancas, J.-J. Duchamps, A. Lambert and A. Siri-Jégousse, *Trees within trees: simple
  nested coalescents*, arXiv:1803.02133 (2018).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.NestedKingman

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

/-- A state of the nested Kingman coalescent: the multiset of the numbers of gene lineages
carried by the species, one entry per species. The species are not labelled. -/
@[ext]
structure State where
  /-- The numbers of gene lineages carried by the species, one entry per species. -/
  counts : Multiset ℕ
deriving DecidableEq

namespace State

/-- The number of species of a state, `s`. -/
def speciesCount (x : State) : ℕ :=
  Multiset.card x.counts

/-- The total number of gene lineages of a state, `ρ = a₁ + ⋯ + a_s`. -/
def geneCount (x : State) : ℕ :=
  x.counts.sum

/-- States carry the discrete σ-algebra. -/
instance : MeasurableSpace State := ⊤

instance : DiscreteMeasurableSpace State := ⟨fun _ => trivial⟩

instance : Countable State :=
  Function.Injective.countable (f := State.counts) fun _ _ h => State.ext h

end State

/-- The **transitions** out of a state `x` of the nested Kingman coalescent with gene
coalescence rate `c`, each with its rate, one entry per transition:

* for each pair of species (an entry `p` of `x.counts.powersetCard 2`), their merger into one
  species carrying the gene lineages of both, at rate `λ_{s,2}`, the rate at which a given pair
  of the `s` blocks of Kingman's coalescent (the Λ-coalescent with `Λ = δ₀`) merges, which
  is `1` (`LambdaCoalescent.mergerRate_dirac_zero`);
* for each species, carrying `a` gene lineages, the merger of two of them, which leaves `a - 1`,
  at rate `c λ_a`, where `λ_a` is the total merger rate of `a` blocks in Kingman's coalescent,
  `a.choose 2` (`LambdaCoalescent.totalMergerRate_dirac_zero`).

(Lambert and Schertzer 2020, §1.1.) -/
noncomputable def transitions (c : ℝ≥0) (x : State) : Multiset (State × ℝ≥0) :=
  (x.counts.powersetCard 2).map (fun p =>
      (⟨x.counts - p + {p.sum}⟩,
        (mergerRate (Measure.dirac (0 : unitInterval)) x.speciesCount 2).toNNReal)) +
    x.counts.map (fun a =>
      (⟨x.counts.erase a + {a - 1}⟩,
        c * (totalMergerRate (Measure.dirac (0 : unitInterval)) a).toNNReal))

/-- The **total rate** at which the chain leaves a state `x`: the sum of the rates of its
transitions. -/
noncomputable def totalRate (c : ℝ≥0) (x : State) : ℝ≥0 :=
  ((transitions c x).map Prod.snd).sum

/-- The **jump rate** from `x` to `y`: the sum of the rates of the transitions of `x` that lead
to `y`. -/
noncomputable def jumpRate (c : ℝ≥0) (x y : State) : ℝ≥0∞ :=
  ((transitions c x).map fun e => if e.1 = y then (e.2 : ℝ≥0∞) else 0).sum

/-- For each entry `e` of a multiset, the indicator `y ↦ if e.1 = y then e.2 else 0` sums to
`e.2` over `y`, so the sum over `y` of the multiset sums is the sum of the weights. -/
private theorem tsum_sum_map_ite {S : Type*} [DecidableEq S] (T : Multiset (S × ℝ≥0)) :
    ∑' y, (T.map fun e => if e.1 = y then (e.2 : ℝ≥0∞) else 0).sum =
      ((T.map Prod.snd).sum : ℝ≥0∞) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons e T ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ENNReal.coe_add]
    rw [tsum_add, ih, tsum_ite_eq' e.1 fun _ => (e.2 : ℝ≥0∞)]

/-- The jump rates out of `x` add up to the total rate: `∑_y jumpRate c x y = totalRate c x`. -/
theorem tsum_jumpRate (c : ℝ≥0) (x : State) :
    ∑' y, jumpRate c x y = totalRate c x :=
  tsum_sum_map_ite (transitions c x)

/-- The **holding rate** of the jump–hold chain at `x`: the total rate when it is positive, and
the rate `1` of fictitious steps that keep the state when `x` is absorbing. -/
noncomputable def holdRate (c : ℝ≥0) (x : State) : ℝ :=
  if totalRate c x = 0 then 1 else totalRate c x

/-- The holding rate is positive. -/
theorem holdRate_pos (c : ℝ≥0) (x : State) : 0 < holdRate c x := by
  unfold holdRate
  split_ifs with h
  · exact one_pos
  · exact lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast Ne.symm h)

/-- The **jump law** of the chain from `x`: it moves to `y` with probability
`jumpRate c x y / totalRate c x`, and an absorbing state (total rate `0`) is kept. -/
noncomputable def jumpPMF (c : ℝ≥0) (x : State) : PMF State :=
  if h : totalRate c x = 0 then PMF.pure x
  else PMF.normalize (jumpRate c x)
    (by rw [tsum_jumpRate]; exact_mod_cast h)
    (by rw [tsum_jumpRate]; exact ENNReal.coe_ne_top)

/-- If the total rate at `x` is not `0`, the chain jumps from `x` to `y` with probability
`jumpRate c x y / totalRate c x`. -/
theorem jumpPMF_apply (c : ℝ≥0) {x : State} (hx : totalRate c x ≠ 0) (y : State) :
    jumpPMF c x y = jumpRate c x y / totalRate c x := by
  simp only [jumpPMF, hx, ↓reduceDIte, PMF.normalize_apply, tsum_jumpRate, div_eq_mul_inv]

/-- If the total rate at `x` is `0` (an absorbing state), the jump law keeps the state. -/
theorem jumpPMF_of_totalRate_eq_zero (c : ℝ≥0) {x : State} (hx : totalRate c x = 0) :
    jumpPMF c x = PMF.pure x := by
  simp only [jumpPMF, hx, ↓reduceDIte]

/-- The law of the i.i.d. steps driving the nested Kingman coalescent with gene coalescence
rate `c`: each step is a random map sending each state `x` to a state of law `jumpPMF c x`,
independently over `x`, with an independent exponential clock of rate `1`. -/
noncomputable def inputMeasure (c : ℝ≥0) : Measure (ℕ → (State → State) × ℝ) :=
  JumpHold.inputMeasure (jumpPMF c)

instance (c : ℝ≥0) : IsProbabilityMeasure (inputMeasure c) := by
  unfold inputMeasure
  infer_instance

/-- The **path** `t ↦ path c x ω t` of the nested Kingman coalescent with gene coalescence rate
`c` started at `x`, driven by the steps `ω` (of law `inputMeasure c`): the jump–hold chain with
jump law `jumpPMF c` and holding rate `holdRate c`. Almost surely under `inputMeasure c`, each
jump that is not fictitious merges two species or two gene lineages, so a path makes at most
`speciesCount x + geneCount x` such jumps, and from then on only fictitious steps of rate `1`;
for other driving steps, which the jump law gives probability `0`, a jump may go anywhere. -/
noncomputable def path (c : ℝ≥0) (x : State) (ω : ℕ → (State → State) × ℝ) (t : ℝ) : State :=
  JumpHold.path (holdRate c) x ω t

/-- The state of `s` species carrying `a 0, …, a (s - 1)` gene lineages. -/
def ofCounts (s : ℕ) (a : ℕ → ℕ) : State :=
  ⟨(List.ofFn fun i : Fin s => a i : List ℕ)⟩

/-- `ofCounts` is measurable: for each `s` it depends on finitely many coordinates. -/
theorem measurable_ofCounts : Measurable fun p : ℕ × (ℕ → ℕ) => ofCounts p.1 p.2 := by
  refine measurable_from_prod_countable_right fun s => ?_
  have h : (fun a : ℕ → ℕ => ofCounts s a) =
      (fun v : Fin s → ℕ => (⟨(List.ofFn v : List ℕ)⟩ : State)) ∘ fun a i => a i := rfl
  rw [h]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

/-- The **initial law** of a nested coalescent started with `s` species, `s` of law `σ`, whose
numbers of gene lineages `a 0, a 1, …` are i.i.d. of law `ξ` and independent of `s`: the law
of `ofCounts s a`. -/
noncomputable def iidInitialLaw (σ ξ : ProbabilityMeasure ℕ) : Measure State :=
  ((σ : Measure ℕ).prod (Measure.infinitePi fun _ : ℕ => (ξ : Measure ℕ))).map
    fun p => ofCounts p.1 p.2

instance (σ ξ : ProbabilityMeasure ℕ) : IsProbabilityMeasure (iidInitialLaw σ ξ) := by
  unfold iidInitialLaw
  infer_instance

/-- The joint law of an initial state of law `κ` and of independent driving steps of law
`inputMeasure c`. Under it, `ω ↦ path c ω.1 ω.2` is the nested Kingman coalescent with gene
coalescence rate `c` and initial law `κ`. -/
noncomputable def lawFrom (c : ℝ≥0) (κ : Measure State) :
    Measure (State × (ℕ → (State → State) × ℝ)) :=
  κ.prod (inputMeasure c)

instance (c : ℝ≥0) (κ : Measure State) [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (lawFrom c κ) := by
  unfold lawFrom
  infer_instance

/-- The **rescaled empirical measure** of a state with `s` species carrying `a₁, …, a_s` gene
lineages: `(1 / s) ∑_{i ≤ s} δ_{a_i / n}`, the empirical distribution of the numbers of gene
lineages per species divided by `n` (Lambert and Schertzer 2020, §1.2 and §5.1). It is the zero
measure when there is no species. -/
noncomputable def scaledEmpiricalMeasure (n : ℕ) (x : State) : Measure ℝ≥0 :=
  (x.speciesCount : ℝ≥0∞)⁻¹ • (x.counts.map fun a : ℕ => Measure.dirac ((a : ℝ≥0) / n)).sum

/-- With at least one species, the rescaled empirical measure is a probability measure. -/
theorem isProbabilityMeasure_scaledEmpiricalMeasure (n : ℕ) {x : State}
    (hx : 0 < x.speciesCount) : IsProbabilityMeasure (scaledEmpiricalMeasure n x) := by
  constructor
  have hsum : ∀ T : Multiset ℕ,
      (T.map fun a : ℕ => Measure.dirac ((a : ℝ≥0) / n)).sum Set.univ = Multiset.card T := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, add_apply, ih, measure_univ, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, add_comm]
  rw [scaledEmpiricalMeasure, smul_apply, hsum, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hx.ne') (ENNReal.natCast_ne_top _)

/-- An **∞-population nested Kingman coalescent** with gene coalescence rate `c` (Lambert and
Schertzer 2020, Definition 5.2): a process `X t`, `t > 0`, on a measure space `(Ω, P)`, which
comes down from infinitely many species, each carrying at least one gene lineage. Definition 5.2
takes `P` to be a probability measure, and the statements that use this structure assume
`IsProbabilityMeasure P`: for `P = 0` every field below holds for any process with measurable
`X t`.

* (i) For every `t > 0`, conditionally on `X t`, the shifted process `(X (t + u))_{u ≥ 0}` is a
  nested Kingman coalescent started at `X t`: `X t` is a random variable (`measurable`), and for
  every state `x` and measurable set `B` of paths indexed by `u ≥ 0`, the probability that
  `X t = x` and the shifted path lies in `B` is `P(X t = x)` times the probability that the
  path of the chain started at `x` lies in `B` (`markov`; the states are countable, so this is
  the conditional law). Being a nested coalescent, the shifted process has càdlàg paths: almost
  surely the path is right-continuous with left limits at every `t > 0`, for the discrete
  topology of the states (`cadlag`), which the condition on the laws alone would not ensure.
* (ii) For every `t > 0`, almost surely every species of `X t` carries at least one gene
  lineage (`pos`).
* (iii) Almost surely the number of species tends to `∞` as `t ↓ 0` (`tendsto`).

The probability of the event about the chain started at `x` is read as the outer measure of
the set of steps whose path lies in `B`, so no measurability of the path map is needed. Values
of `X t` for `t ≤ 0` play no role. -/
structure IsInfinitePopulation (c : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → State) : Prop where
  /-- Each `X t`, `t > 0`, is a random variable. -/
  measurable : ∀ t, 0 < t → Measurable (X t)
  /-- Almost surely, the path is right-continuous with left limits at every `t > 0`. -/
  cadlag : ∀ᵐ ω ∂P, ∀ t, 0 < t →
    (∃ ε > 0, ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω) ∧
      ∃ ε > 0, ∃ y, ∀ u ∈ Set.Ioo (t - ε) t, X u ω = y
  /-- Given `X t = x`, the shifted process is the nested Kingman coalescent started at `x`. -/
  markov : ∀ t, 0 < t → ∀ (x : State) (B : Set (ℝ≥0 → State)), MeasurableSet B →
    P ({ω | X t ω = x} ∩ {ω | (fun u : ℝ≥0 => X (t + u) ω) ∈ B}) =
      P {ω | X t ω = x} * inputMeasure c {ω | (fun u : ℝ≥0 => path c x ω u) ∈ B}
  /-- For every `t > 0`, almost surely every species carries at least one gene lineage. -/
  pos : ∀ t, 0 < t → ∀ᵐ ω ∂P, ∀ a ∈ (X t ω).counts, 1 ≤ a
  /-- The number of species tends to `∞` as `t ↓ 0`. -/
  tendsto : ∀ᵐ ω ∂P, Tendsto (fun t => (X t ω).speciesCount) (𝓝[>] 0) atTop

/-! ### The rates -/

/-- **The total rate in closed form**: from a state with `s` species carrying `a₁, …, a_s` gene
lineages the chain jumps at rate `s.choose 2 + c ∑_i a_i.choose 2`: each of the `s.choose 2`
pairs of species merges at rate `1`, and in each species each of the `a_i.choose 2` pairs of
gene lineages merges at rate `c`. -/
theorem totalRate_eq (c : ℝ≥0) (x : State) :
    totalRate c x =
      (x.speciesCount.choose 2 : ℝ≥0) + c * (x.counts.map fun a => (a.choose 2 : ℝ≥0)).sum := by
  have hs : (Multiset.card (x.counts.powersetCard 2) : ℝ≥0) *
      (mergerRate (Measure.dirac (0 : unitInterval)) x.speciesCount 2).toNNReal =
        x.speciesCount.choose 2 := by
    rw [Multiset.card_powersetCard, mergerRate_dirac_zero]
    by_cases h : 2 ≤ Multiset.card x.counts
    · simp [State.speciesCount, h]
    · simp [State.speciesCount, Nat.choose_eq_zero_of_lt (not_le.mp h)]
  have hg : ∀ a : ℕ, (totalMergerRate (Measure.dirac (0 : unitInterval)) a).toNNReal =
      (a.choose 2 : ℝ≥0) := fun a => by
    rw [totalMergerRate_dirac_zero, Real.toNNReal_natCast]
  simp only [totalRate, transitions, Multiset.map_add, Multiset.map_map, Function.comp_def,
    Multiset.sum_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hs, hg,
    Multiset.sum_map_mul_left]

end Domains.Biology.PopulationGenetics.Coalescent.NestedKingman
