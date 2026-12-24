/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# Finite generations in the two-size Wright–Fisher model

The one-generation law records the population size and small-type frequency, both for
sampling through the first crossing and for retaining only the offspring that fit. The
pathwise bounds cover exact hits as well as strict overshoots. The coefficient formulas
are definitions, not a convergence result.

The model and coefficient conventions follow the ATLAS page *Diffusion limit of the
two-size Wright-Fisher model*, Theorems 2.1 and 2.2.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace Domains.Biology.PopulationGenetics.TwoSizeWrightFisher

variable (θ : Set.Ioo (0 : ℝ) 1) (R : ℝ) {N : ℕ}

/-- An offspring of type zero (`true`) costs $\theta\in(0,1)$, one of type one costs $1$. -/
def cost (small : Bool) : ℝ := if small then θ.val else 1

/-- In a finite independent sample with type-zero probability $p\in[0,1]$, the mean cost
at any position is $1-(1-\theta)p$ for $0<\theta<1$. -/
theorem integral_cost (p : I) (i : Fin N) :
    (∫ ω, cost θ (ω i) ∂randomSubsetLaw (fun _ : Fin N => p)) = 1 - (1 - θ.val) * p := by
  unfold randomSubsetLaw
  rw [integral_comp_eval (μ := fun _ : Fin N => bernoulliMeasure true false p)
    (i := i) (f := cost θ) Measurable.of_discrete.aestronglyMeasurable,
    integral_bernoulliMeasure]
  simp [cost]
  ring

/-- Total cost of the first $n$ offspring of a sample of length $N$, constant after $N$.
Type zero costs $\theta\in(0,1)$ and type one costs $1$. -/
def costWalk (n : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∑ i ∈ Finset.range n, if h : i < N then cost θ (ω ⟨i, h⟩) else 0

private lemma walk_step (ω : Fin N → Bool) {n : ℕ} (hn : n < N) :
    costWalk θ (n + 1) ω = costWalk θ n ω + cost θ (ω ⟨n, hn⟩) := by
  simp [costWalk, Finset.sum_range_succ, hn]

private lemma cost_bounds (b : Bool) : θ.val ≤ cost θ b ∧ cost θ b ≤ 1 := by
  cases b <;> simp [cost, θ.property.2.le]

private lemma walk_bounds (ω : Fin N → Bool) {n : ℕ} (hn : n ≤ N) :
    n * θ.val ≤ costWalk θ n ω ∧ costWalk θ n ω ≤ n := by
  induction n with
  | zero => simp [costWalk]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    obtain ⟨hc, hd⟩ := cost_bounds θ (ω ⟨n, hn⟩)
    rw [walk_step θ ω hn, Nat.cast_succ, add_mul, one_mul]
    exact ⟨add_le_add hl hc, add_le_add hu hd⟩

/-- First prefix costing at least the budget $R$, using $\lceil R/\theta\rceil$ draws
with small cost $0<\theta<1$ and large cost $1$. For $R\le0$ the empty prefix suffices. -/
def firstPassage (ω : Fin ⌈R / θ.val⌉₊ → Bool) : ℕ :=
  hittingBtwn (costWalk θ) (Set.Ici R) 0 ⌈R / θ.val⌉₊ ω

/-- For $R>0$ and $0<\theta<1$, the first passage index $k$ lies between $\lceil R\rceil$
and $\lceil R/\theta\rceil$. Earlier prefixes cost strictly less than $R$ and the cost
at passage lies in $[R,R+1)$. -/
theorem firstPassage_spec (hR : 0 < R) (ω : Fin ⌈R / θ.val⌉₊ → Bool) :
    let k := firstPassage θ R ω
    ⌈R⌉₊ ≤ k ∧ k ≤ ⌈R / θ.val⌉₊ ∧ (∀ j < k, costWalk θ j ω < R) ∧
      costWalk θ k ω ∈ Set.Ico R (R + 1) := by
  let k := firstPassage θ R ω
  have hk : k ≤ ⌈R / θ.val⌉₊ := hittingBtwn_le ω
  have hit : R ≤ costWalk θ k ω := by
    apply hittingBtwn_mem_set (s := Set.Ici R) (u := costWalk θ) (ω := ω)
    refine ⟨_, ⟨Nat.zero_le _, le_rfl⟩, ?_⟩
    exact ((div_le_iff₀ θ.property.1).mp (Nat.le_ceil (R / θ.val))).trans
      (walk_bounds θ ω le_rfl).1
  have before (j : ℕ) (hj : j < k) : costWalk θ j ω < R :=
    lt_of_not_ge (notMem_of_lt_hittingBtwn (s := Set.Ici R) (u := costWalk θ) hj (Nat.zero_le j))
  have lower := hit.trans (walk_bounds θ ω hk).2
  refine ⟨Nat.ceil_le.mpr lower, hk, before, hit, ?_⟩
  have pos : 0 < k := by exact_mod_cast hR.trans_le lower
  have pred : k - 1 < ⌈R / θ.val⌉₊ := by omega
  change costWalk θ k ω < R + 1
  rw [← Nat.sub_add_cancel pos, walk_step θ ω pred]
  exact add_lt_add_of_lt_of_le (before _ (by omega)) (cost_bounds θ _).2

/-- With costs $\theta\in(0,1)$ and $1$, keep the first draw reaching or exceeding $R$
when `keep` is true. Otherwise discard it only on a strict overshoot. The size is zero
for nonpositive budgets or if the first draw exceeds the budget and is discarded. -/
def populationSize (keep : Bool) (ω : Fin ⌈R / θ.val⌉₊ → Bool) : ℕ :=
  let k := firstPassage θ R ω
  if keep || decide (costWalk θ k ω ≤ R) then k else k - 1

/-- For $R>0$ and $0<\theta<1$, the last fitting prefix costs at most $R$. It is either
an exact hit or one step short of the first passage, which then strictly overshoots.
For $R\ge1$ the retained population is nonempty. -/
theorem lastFit_spec (hR : 0 < R) (ω : Fin ⌈R / θ.val⌉₊ → Bool) :
    let k := firstPassage θ R ω
    let n := populationSize θ R false ω
    costWalk θ n ω ≤ R ∧ ((n = k ∧ costWalk θ k ω = R) ∨
      (n + 1 = k ∧ R < costWalk θ k ω)) ∧ (1 ≤ R → 0 < n) := by
  obtain ⟨hl, hu, hb, hit, _⟩ := firstPassage_spec θ R hR ω
  have pos : 0 < firstPassage θ R ω := (Nat.ceil_pos.mpr hR).trans_le hl
  simp only [populationSize, Bool.false_or, decide_eq_true_eq]
  split
  · next h => exact ⟨h, Or.inl ⟨rfl, h.antisymm hit⟩, fun _ => pos⟩
  · next h =>
    refine ⟨(hb _ (by omega)).le, Or.inr ⟨Nat.sub_add_cancel pos, lt_of_not_ge h⟩, ?_⟩
    intro hR'
    have hlt := (lt_of_not_ge h).trans_le (walk_bounds θ ω hu).2
    have : 1 < firstPassage θ R ω := by exact_mod_cast hR'.trans_lt hlt
    omega

/-- Small-type frequency among the first $n$ of $N$ draws, with the number of small
individuals divided by $n$. For $n>N$ only the $N$ available draws count in the numerator;
for $n=0$ the value is zero by convention. -/
def frequency (n : ℕ) (ω : Fin N → Bool) : I :=
  let l := (List.ofFn ω).take n
  ⟨(l.count true : ℝ) / n, div_nonneg (by positivity) (by positivity), by
    by_cases hn : n = 0
    · simp [hn]
    apply (div_le_one (by positivity : (0 : ℝ) < n)).mpr
    exact_mod_cast (List.count_le_length (a := true) (l := l)).trans (List.length_take_le ..)⟩

/-- Joint law of size and small-type frequency at the next generation for budget $R$,
costs $0<\theta<1$ and $1$, and independent small-type probability $\rho_R(x)$ at
current frequency $x\in[0,1]$. Keep the first crossing if `keep` is true; otherwise
keep only the prefix fitting the budget, including an exact hit. An empty population
has frequency zero by convention (in particular for $R\le0$). -/
def generationLaw (keep : Bool) (ρR : I → I) (x : I) : ProbabilityMeasure (ℕ × I) :=
  let P := randomSubsetLaw (fun _ : Fin ⌈R / θ.val⌉₊ => ρR x)
  let f := fun ω => (populationSize θ R keep ω, frequency (populationSize θ R keep ω) ω)
  ⟨P.map f, (Measure.isProbabilityMeasure_map_iff
    (show Measurable f from Measurable.of_discrete).aemeasurable).mpr (by infer_instance)⟩

/-- Drift and Brownian coefficient at $x\in[0,1]$ for small cost $0<\theta<1$ and
selection and mutation drift $\rho:[0,1]\to\mathbb R$. The drift is
$\rho(x)-(1-\theta)x(1-x)$ for the first-crossing rule (`keep` true) and $\rho(x)$ for
the last-fit rule. Both Brownian coefficients are $\sqrt{x(1-x)(1-(1-\theta)x)}$. -/
def coefficients (keep : Bool) (ρ : I → ℝ) (x : I) : ℝ × ℝ :=
  (ρ x - (if keep then (1 - θ.val) * x * (1 - x) else 0),
    Real.sqrt (x * (1 - (x : ℝ)) * (1 - (1 - θ.val) * x)))

/-- For either rule and any drift function $\rho$, at $0\le x\le1$ and $0<\theta<1$
the Brownian coefficient is nonnegative and its square is $x(1-x)(1-(1-\theta)x)$. -/
theorem coefficients_snd (keep : Bool) (ρ : I → ℝ) (x : I) :
    0 ≤ (coefficients θ keep ρ x).2 ∧
      (coefficients θ keep ρ x).2 ^ 2 = x * (1 - (x : ℝ)) * (1 - (1 - θ.val) * x) := by
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt ?_⟩
  exact mul_nonneg (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2))
    (sub_nonneg.mpr ((mul_le_of_le_one_left x.property.1
      (sub_le_self 1 θ.property.1.le)).trans x.property.2))

end Domains.Biology.PopulationGenetics.TwoSizeWrightFisher
