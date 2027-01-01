/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A branching model of telomere length with telomerase activity

Each cell carries `K` chromosomes with two telomeres each, of lengths `(m_j, n_j) ∈ ℕ²`, and is
either active or senescent. An active cell divides at the rate `b(c)`, is removed at the rate
`d_a(c)` and becomes senescent at the rate `s_a(c)`; a senescent cell is removed at the rate
`d_na(c)`. At division each daughter receives one strand of each chromosome, which loses the
overhang `ω` (the end-replication problem), and telomerase acts on each of the four new telomeres
of length `ℓ` with the probability `q(ℓ)`, adding a length of law `μ_f`. A daughter whose shortest
telomere is below `L_min` is senescent.

The mean semigroup `ψ_t g (c, x) = E_{(c,x)} ∑_{u alive at t} g(c_u, x_u)` of the population is
characterised by the evolution equation of the source's Proposition 3.2 (`IsMeanSemigroup`), which
is used here as its definition: the branching process itself is not defined.

## Main definitions

* `Params`: the parameters of the model with `K` chromosomes.
* `Params.E`: the set of cell states, `E = E_a ∪ E_na`.
* `Params.lengthening`, `Params.pairLaw`, `Params.daughterLaw`: the law of the lengths of the two
  daughters of a dividing cell.
* `Params.meanGenerator`, `IsMeanSemigroup`: the generator of the mean semigroup and its evolution
  equation.
* `IsMalthusian`: the Malthusian parameter `λ₀`.
* `Params.act`: the action of the mean semigroup on a function that need not be bounded.

## References

* A. Benetos, C. Fritsch, E. Horton, L. Lenotre, S. Toupance and D. Villemonais, *Stochastic
  branching models for the telomeres dynamics in a model including telomerase activity*, Journal
  of Mathematical Biology 91 (2025), 8, <https://doi.org/10.1007/s00285-025-02230-z>; preprint
  arXiv:2407.11453v2, whose numbering is used: Sections 2–4, Assumptions 3.1 and 4.1–4.4 and
  Proposition 3.2.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Domains.Biology.Ecology.TelomereBranching

/-- The phase of a cell: active (it can divide) or senescent (`na`, non-active). -/
inductive Phase
  /-- An active cell. -/
  | active
  /-- A senescent cell. -/
  | senescent
  deriving DecidableEq

instance : MeasurableSpace Phase := ⊤

instance : DiscreteMeasurableSpace Phase := ⟨fun _ => trivial⟩

/-- The telomere lengths `((m_j, n_j))_{j ≤ K}` of the `K` chromosomes of a cell. -/
abbrev Config (K : ℕ) := Fin K → ℕ × ℕ

/-- The **parameters** of the model with `K` chromosomes: the overhang `ω > 0`, the threshold
`L_min ≥ ω`, the probability `q i ∈ [0, 1]` that telomerase acts on a telomere of length `i`, the
law `μ_f` of the added length, and the rates `b` of division, `s_a` of senescence and `d_a` of
removal of an active cell and `d_na` of removal of a senescent cell, as functions of the telomere
lengths.

Source: Benetos et al. (2025), Section 2. -/
structure Params (K : ℕ) where
  /-- The length `ω` of the overhang lost at each division. -/
  ω : ℕ
  /-- The threshold `L_min` below which a cell is senescent. -/
  Lmin : ℕ
  /-- The probability that telomerase acts on a telomere of a given length. -/
  q : ℕ → ℝ
  /-- The law of the length added by telomerase. -/
  μf : Measure ℕ
  /-- The division rate of an active cell. -/
  b : Config K → ℝ
  /-- The senescence rate of an active cell. -/
  sa : Config K → ℝ
  /-- The removal rate of an active cell. -/
  da : Config K → ℝ
  /-- The removal rate of a senescent cell. -/
  dna : Config K → ℝ
  /-- The overhang is positive. -/
  ω_pos : 0 < ω
  /-- The threshold is at least the overhang. -/
  ω_le_Lmin : ω ≤ Lmin
  /-- `q` takes values in `[0, 1]`. -/
  q_mem : ∀ i, 0 ≤ q i ∧ q i ≤ 1
  /-- `μ_f` is a probability measure. -/
  μf_prob : IsProbabilityMeasure μf
  /-- The rates are nonnegative. -/
  rates_nonneg : ∀ c, 0 ≤ b c ∧ 0 ≤ sa c ∧ 0 ≤ da c ∧ 0 ≤ dna c

namespace Params

variable {K : ℕ} (p : Params K)

/-- The smallest telomere length of a cell. -/
def minLen [NeZero K] (c : Config K) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => min (c j).1 (c j).2

/-- The **set `E = E_a ∪ E_na` of cell states**: the active cells have all telomeres of length at
least `L_min`, the senescent cells are arbitrary.

Source: Benetos et al. (2025), Section 2.2. -/
def E [NeZero K] : Set (Config K × Phase) :=
  {s | s.2 = Phase.active → p.Lmin ≤ minLen s.1}

/-- The **law of the added length `Λ_ℓ`** of the telomere of length `ℓ`: `0` with the probability
`1 - q ℓ` and a length of law `μ_f` with the probability `q ℓ`.

Source: Benetos et al. (2025), Section 2.1. -/
noncomputable def lengthening (ℓ : ℕ) : Measure ℕ :=
  ENNReal.ofReal (1 - p.q ℓ) • Measure.dirac 0 + ENNReal.ofReal (p.q ℓ) • p.μf

/-- The law of the length `ℓ + Λ_ℓ` of a telomere of length `ℓ` after the action of telomerase. -/
noncomputable def lengthLaw (ℓ : ℕ) : Measure ℕ :=
  (p.lengthening ℓ).map (ℓ + ·)

instance lengthening_prob (ℓ : ℕ) : IsProbabilityMeasure (p.lengthening ℓ) := by
  constructor
  have h0 := (p.q_mem ℓ).1
  have h1 := (p.q_mem ℓ).2
  have := p.μf_prob
  simp only [lengthening, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

instance lengthLaw_prob (ℓ : ℕ) : IsProbabilityMeasure (p.lengthLaw ℓ) := by
  unfold lengthLaw
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_from_nat MeasurableSet.univ]
  simp

/-- The **law of the two daughter chromosomes** of the chromosome `(m, n)`: with the probability
`1/2` (`B = 1`) the first daughter receives the strand with the telomere lengths
`(m - ω + Λ_{m-ω}, n + Λ'_n)` and the second `(m + Λ''_m, n - ω + Λ'''_{n-ω})`, and with the
probability `1/2` (`B = 0`) the first receives `(m + Λ_m, n - ω + Λ'_{n-ω})` and the second
`(m - ω + Λ''_{m-ω}, n + Λ'''_n)`, the four `Λ` being independent.

Source: Benetos et al. (2025), Sections 2.1 and 2.2. -/
noncomputable def pairLaw (c : ℕ × ℕ) : Measure ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (2⁻¹ : ℝ≥0∞) • ((p.lengthLaw (c.1 - p.ω)).prod (p.lengthLaw c.2)).prod
      ((p.lengthLaw c.1).prod (p.lengthLaw (c.2 - p.ω))) +
    (2⁻¹ : ℝ≥0∞) • ((p.lengthLaw c.1).prod (p.lengthLaw (c.2 - p.ω))).prod
      ((p.lengthLaw (c.1 - p.ω)).prod (p.lengthLaw c.2))

instance pairLaw_prob (c : ℕ × ℕ) : IsProbabilityMeasure (p.pairLaw c) := by
  constructor
  simp only [pairLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- The **law of the pair of daughters** `((c¹_j, c²_j))_{j ≤ K}` of a dividing cell `c`: the
chromosomes are independent.

Source: Benetos et al. (2025), Section 2.2. -/
noncomputable def daughterLaw (c : Config K) : Measure (Fin K → (ℕ × ℕ) × (ℕ × ℕ)) :=
  Measure.pi fun j => p.pairLaw (c j)

instance daughterLaw_prob (c : Config K) : IsProbabilityMeasure (p.daughterLaw c) := by
  unfold daughterLaw
  infer_instance

/-- The **division operator** `𝓕`: `𝓕[h](c, a) = E[1_{min c¹ ≥ L_min} h(c¹, a) +
1_{min c¹ < L_min} h(c¹, na) + (the same for c²)]`, where `(c¹, c²)` has the law `daughterLaw c`.

Source: Benetos et al. (2025), Proposition 3.2, Eq. (3). -/
noncomputable def divide [NeZero K] (h : Config K × Phase → ℝ) (c : Config K) : ℝ :=
  ∫ d, ((if p.Lmin ≤ minLen (fun j => (d j).1) then h (fun j => (d j).1, Phase.active)
        else h (fun j => (d j).1, Phase.senescent)) +
      (if p.Lmin ≤ minLen (fun j => (d j).2) then h (fun j => (d j).2, Phase.active)
        else h (fun j => (d j).2, Phase.senescent))) ∂p.daughterLaw c

/-- The **generator of the mean semigroup** applied to `h` at the cell state `s`: for an active
cell, `b (𝓕 h - h) + s_a (h(·, na) - h) - d_a h`; for a senescent cell, `- d_na h`.

Source: Benetos et al. (2025), Proposition 3.2, Eq. (2). -/
noncomputable def meanGenerator [NeZero K] (h : Config K × Phase → ℝ) (s : Config K × Phase) : ℝ :=
  match s.2 with
  | Phase.active =>
    p.b s.1 * (p.divide h s.1 - h (s.1, Phase.active)) +
      p.sa s.1 * (h (s.1, Phase.senescent) - h (s.1, Phase.active)) -
      p.da s.1 * h (s.1, Phase.active)
  | Phase.senescent => - p.dna s.1 * h (s.1, Phase.senescent)

/-- The division operator applied to a constant function: `𝓕[a] = 2 a`, the two daughters.

Source: Benetos et al. (2025), Proposition 3.2, Eq. (3) (derived here). -/
theorem divide_const [NeZero K] (a : ℝ) (c : Config K) : p.divide (fun _ => a) c = 2 * a := by
  unfold divide
  simp only [ite_self]
  rw [integral_const]
  simp
  ring

/-- The generator of the mean semigroup applied to a constant function at an active cell:
`(b - d_a) a`.

Source: Benetos et al. (2025), Proposition 3.2, Eq. (2) (derived here). -/
theorem meanGenerator_const_active [NeZero K] (a : ℝ) (c : Config K) :
    p.meanGenerator (fun _ => a) (c, Phase.active) = (p.b c - p.da c) * a := by
  simp only [meanGenerator, divide_const]
  ring

/-- **Assumption 3.1**: the rates `b`, `s_a`, `d_a` and `d_na` are bounded.

Source: Benetos et al. (2025), Assumption 3.1. -/
def BoundedRates : Prop :=
  ∃ C : ℝ, ∀ c, p.b c ≤ C ∧ p.sa c ≤ C ∧ p.da c ≤ C ∧ p.dna c ≤ C

/-- **Assumption 4.1**: there is `b_tel > ω` with `μ_f{b_tel} > 0` and `μ_f{b_tel - 1} > 0`;
`b(c) > 0` for every active configuration; and `0 < q(i) < 1` for all `i ≥ L_min`.

Source: Benetos et al. (2025), Assumption 4.1. -/
def Reachability [NeZero K] : Prop :=
  (∃ btel : ℕ, p.ω < btel ∧ 0 < p.μf {btel} ∧ 0 < p.μf {btel - 1}) ∧
    (∀ c, p.Lmin ≤ minLen c → 0 < p.b c) ∧ ∀ i, p.Lmin ≤ i → 0 < p.q i ∧ p.q i < 1

/-- **Assumption 4.3**: for the Malthusian parameter `lam₀ > 0`, `μ_f` has an exponential moment of
an order `α₀ > 0` with `α₀ > (1 / ω) ln (‖b_a‖∞ / lam₀)`, where `‖b_a‖∞` is the supremum of the
division rate over the active configurations.

Source: Benetos et al. (2025), Assumption 4.3. -/
def ExponentialMoment [NeZero K] (lam₀ : ℝ) : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧
    1 / (p.ω : ℝ) * Real.log (sSup (p.b '' {c | p.Lmin ≤ minLen c}) / lam₀) < α₀ ∧
    ∫⁻ n, ENNReal.ofReal (Real.exp (α₀ * n)) ∂p.μf < ⊤

/-- **Assumption 4.4**: the probability `q(i)` of telomerase activity tends to `0`. The source
prints that it decreases to `0`; its proof of Proposition 4.7 uses only the limit.

Source: Benetos et al. (2025), Assumption 4.4. -/
def TelomeraseDecay : Prop :=
  Tendsto p.q atTop (𝓝 0)

/-- The **Lyapunov function** `V` of the source: `V(c, na) = 1` and
`V(c, a) = exp [α ∑_j ((m_j - k + ω)₊ + (n_j - k + ω)₊)]`.

Source: Benetos et al. (2025), Theorem 4.5. -/
noncomputable def lyapunov (k : ℕ) (α : ℝ) (s : Config K × Phase) : ℝ :=
  match s.2 with
  | Phase.active => Real.exp (α * ∑ j, (((s.1 j).1 + p.ω - k : ℕ) + ((s.1 j).2 + p.ω - k : ℕ) : ℝ))
  | Phase.senescent => 1

end Params

variable {K : ℕ} [NeZero K]

/-- A function of the cell states is **bounded on `E`**. -/
def BddOnE (p : Params K) (g : Config K × Phase → ℝ) : Prop :=
  ∃ C : ℝ, ∀ s ∈ p.E, |g s| ≤ C

/-- `ψ` is the **mean semigroup**: for every function `g` bounded on `E`, `ψ t g` is bounded on `E`
uniformly for `t` in compact intervals, and satisfies the evolution equation
`ψ_t g = g + ∫₀ᵗ 𝒜 ψ_v g dv` on `E` (the time-homogeneous form of Proposition 3.2).

Source: Benetos et al. (2025), Proposition 3.2 and Section 4 (the time-homogeneous dynamics). -/
structure IsMeanSemigroup (p : Params K)
    (ψ : ℝ≥0 → (Config K × Phase → ℝ) → (Config K × Phase → ℝ)) : Prop where
  /-- The map `v ↦ 𝒜 ψ_v g (s)` is locally integrable. -/
  integrable : ∀ g, BddOnE p g → ∀ s ∈ p.E, ∀ t : ℝ≥0,
    IntervalIntegrable (fun v : ℝ => p.meanGenerator (ψ v.toNNReal g) s) volume 0 t
  /-- The evolution equation. -/
  eq : ∀ g, BddOnE p g → ∀ (t : ℝ≥0), ∀ s ∈ p.E,
    ψ t g s = g s + ∫ v in (0 : ℝ)..t, p.meanGenerator (ψ v.toNNReal g) s
  /-- `ψ` is bounded in time. -/
  bdd : ∀ g, BddOnE p g → ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ s ∈ p.E, |ψ t g s| ≤ C

/-- The mean number of cells in the state `s'` at time `t` descending from one cell in the state
`s`: `ψ_t 1_{s'} (s)`. -/
noncomputable def meanKernel (ψ : ℝ≥0 → (Config K × Phase → ℝ) → (Config K × Phase → ℝ))
    (t : ℝ≥0) (s s' : Config K × Phase) : ℝ :=
  ψ t (Set.indicator {s'} fun _ => (1 : ℝ)) s

/-- The **action of the mean semigroup on a function that need not be bounded**:
`ψ_t g (s) = ∑_{s' ∈ E} ψ_t 1_{s'} (s) g(s')`, the series of the mean numbers of cells in each
state weighted by `g`.

Source: Benetos et al. (2025), Section 3.1 (the definition of `ψ`, extended from the bounded
functions by summation over the states). -/
noncomputable def act (p : Params K)
    (ψ : ℝ≥0 → (Config K × Phase → ℝ) → (Config K × Phase → ℝ)) (t : ℝ≥0)
    (g : Config K × Phase → ℝ) (s : Config K × Phase) : ℝ :=
  ∑' s' : p.E, meanKernel ψ t s s' * g s'

/-- `lam₀` (the source's `λ₀`) is the **Malthusian parameter** of the mean semigroup `ψ`: for every
active state `(c, a)` and every nonempty finite set `F` of active states, `lam₀` is the infimum of
the `l` such that `liminf_{t → ∞} e^{-l t} ψ_t 1_F (c, a) < ∞`.

Source: Benetos et al. (2025), Section 4, Eq. (8). -/
def IsMalthusian (p : Params K)
    (ψ : ℝ≥0 → (Config K × Phase → ℝ) → (Config K × Phase → ℝ)) (lam₀ : ℝ) : Prop :=
  ∀ c : Config K, p.Lmin ≤ Params.minLen c → ∀ F : Finset (Config K × Phase), F.Nonempty →
    (∀ s ∈ F, s ∈ p.E ∧ s.2 = Phase.active) →
    IsGLB {l : ℝ | liminf (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-(l * t)) *
      ψ t (Set.indicator (F : Set (Config K × Phase)) fun _ => (1 : ℝ)) (c, Phase.active)))
      atTop < ⊤} lam₀

end Domains.Biology.Ecology.TelomereBranching
