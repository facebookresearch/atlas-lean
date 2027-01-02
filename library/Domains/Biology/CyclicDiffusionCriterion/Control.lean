/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Maximal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform estimates on sets of paths

Constants may depend on an allowed exceptional probability, but not on the starting state
in the indicated set. Summable allocations let countably many estimates hold on the same set.
The quartic time grid is also used for the lagged occupation tests.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- For every positive bound on the exceptional probability there is a set of paths whose
complement has at most this measure for every start in `A`. The property `Q` holds on every
subset of that set. No measurability of the exceptional set is required. -/
@[expose] public def Typical (P : Kernel State Trajectory) (A : Set State)
    (Q : Set Trajectory → Prop) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set Trajectory, (∀ x ∈ A, P x Gᶜ ≤ ε) ∧ ∀ H ⊆ G, Q H

/-- A family of real path functions is uniformly sublinear on `G` if every positive slope
admits a common nonnegative intercept bounding the absolute value at every time. -/
@[expose] public def Sublinear (G : Set Trajectory) (F : Trajectory → ℝ≥0 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ ω ∈ G, ∀ t : ℝ≥0, |F ω t| ≤ B + ε * t

variable {P : Kernel State Trajectory} {A : Set State} {Q R : Set Trajectory → Prop}
  {G : Set Trajectory} {F : Trajectory → ℝ≥0 → ℝ}

/-- A consequence on each set inherits uniform control of the exceptional probability. -/
public theorem Typical.mono (h : Typical P A Q) (hqr : ∀ G, Q G → R G) : Typical P A R := by
  intro ε he
  obtain ⟨G, hg, hq⟩ := h ε he
  exact ⟨G, hg, fun H hs => hqr _ (hq H hs)⟩

/-- Two properties with arbitrarily small exceptional probabilities can be imposed together. -/
public theorem Typical.and (h : Typical P A Q) (k : Typical P A R) :
    Typical P A (fun G => Q G ∧ R G) := by
  intro ε he
  have hs : 0 < ε / 2 := ENNReal.div_pos he.ne' (by norm_num)
  obtain ⟨G, hg, hq⟩ := h _ hs
  obtain ⟨H, hh, hr⟩ := k _ hs
  refine ⟨G ∩ H, ?_, fun _ hl => ⟨hq _ (hl.trans inter_subset_left), hr _
    (hl.trans inter_subset_right)⟩⟩
  intro x hx
  rw [compl_inter]
  exact (measure_union_le _ _).trans ((add_le_add (hg x hx) (hh x hx)).trans_eq
    (ENNReal.add_halves _))

/-- A countable family of properties with arbitrarily small uniform exceptional
probabilities can be imposed simultaneously, by `ENNReal.exists_pos_sum_of_countable'`. -/
public theorem Typical.all {ι : Type*} [Countable ι] {R : ι → Set Trajectory → Prop}
    (h : ∀ i, Typical P A (R i)) : Typical P A (fun G => ∀ i, R i G) := by
  intro ε he
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ι
  choose G hg hk using fun i => h i _ (hδ i)
  refine ⟨⋂ i, G i, ?_, fun H hH i => hk i _ (hH.trans (iInter_subset _ i))⟩
  intro x hx
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum (fun i => hg i x hx)).trans hs.le)

/-- If a property is typical uniformly over a set of starts, then for each such start
almost every path belongs to a set with that property. -/
public theorem Typical.ae (h : Typical P A Q) {x : State} (hx : x ∈ A) :
    ∀ᵐ ω ∂P x, ∃ G, Q G ∧ ω ∈ G := by
  rw [ae_iff, ← nonpos_iff_eq_zero]
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨G, hg, hq⟩ := h ε he
  exact (measure_mono (show {ω | ¬∃ G, Q G ∧ ω ∈ G} ⊆ Gᶜ from
    fun _ hω hmem => hω ⟨G, hq G Subset.rfl, hmem⟩)).trans (hg x hx)

/-- Uniform sublinearity gives convergence to zero after division by time along any
sequence of paths in the set and times tending to infinity. -/
public theorem Sublinear.limit (h : Sublinear G F) {ι : Type*} {l : Filter ι}
    {ω : ι → Trajectory} {t : ι → ℝ≥0} (hw : ∀ i, ω i ∈ G) (ht : Tendsto t l atTop) :
    Tendsto (fun i => F (ω i) (t i) / (t i : ℝ)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B, _, hb⟩ := h _ (half_pos he)
  have ht' := NNReal.tendsto_coe_atTop.mpr ht
  filter_upwards [ht'.eventually (eventually_gt_atTop 0),
    ht'.eventually (eventually_gt_atTop (B / (ε / 2)))] with i h₀ h₁
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos h₀, div_lt_iff₀ h₀]
  linarith [(div_lt_iff₀ (half_pos he)).mp h₁, hb _ (hw i) (t i)]

private theorem quartic {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ n : ℕ, 0 < n → ∀ ω ∈ G, ∀ t ≤ (n : ℝ≥0) ^ 4,
      ((n - 1 : ℕ) : ℝ≥0) ^ 4 ≤ t → |F ω t| ≤ K * (n : ℝ) ^ 3) :
    Sublinear G F := by
  intro ε he
  let M := 8 * K / ε
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨K * (M + 1) ^ 3, by positivity, ?_⟩
  intro ω hω t
  have ht : ∃ n : ℕ, t ≤ ((n + 1 : ℕ) : ℝ≥0) ^ 4 := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, hn.le.trans ?_⟩
    have h₁ : (1 : ℝ≥0) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact (show (n : ℝ≥0) ≤ ↑(n + 1 : ℕ) by exact_mod_cast Nat.le_succ n).trans
      (le_self_pow₀ h₁ (by decide))
  let n := Nat.find ht
  have hn : t ≤ ((n + 1 : ℕ) : ℝ≥0) ^ 4 := Nat.find_spec ht
  have hv : (n : ℝ≥0) ^ 4 ≤ t := by
    by_cases hp : n = 0
    · simp [hp]
    have hp' := Nat.pos_of_ne_zero hp
    have hn' := Nat.find_min ht (show n - 1 < n from Nat.sub_lt hp' one_pos)
    rw [Nat.sub_add_cancel hp', not_le] at hn'
    exact hn'.le
  refine (h _ (Nat.succ_pos n) ω hω t hn (by simpa using hv)).trans ?_
  rw [Nat.cast_succ]
  by_cases h' : (n : ℝ) ≤ M
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
  have hp : 0 < n := by exact_mod_cast (hm.trans_lt (lt_of_not_ge h'))
  have hr : (n : ℝ) ^ 4 ≤ (t : ℝ) := by exact_mod_cast hv
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hp
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ K * (2 * (n : ℝ)) ^ 3 := by gcongr; linarith
    _ = (8 * K) * (n : ℝ) ^ 3 := by ring
    _ ≤ (n * ε) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ he).mp (lt_of_not_ge h')).le (by positivity)
    _ = ε * (n : ℝ) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr he.le

/-- For a Markov path kernel let `E n r` have probability bounded by `D n⁴ / r²` for every
start in `A`, positive integer `n` and threshold `r > 0`, where `D ≥ 0`. Suppose that off
`E n r` the statistic on `[(n−1)⁴,n⁴]` has absolute value at most `r + L n³` for fixed `L ≥ 0`.
Then the statistic is uniformly sublinear outside sets of arbitrarily small probability. -/
public theorem typical_quartic [IsMarkovKernel P] {D L : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ L)
    (E : ℕ → ℝ → Set Trajectory)
    (hb : ∀ x ∈ A, ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r →
      r ^ 2 * (P x).real (E n r) ≤ D * (n : ℝ) ^ 4)
    (he : ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 < r → ∀ ω ∉ E n r, ∀ t ≤ (n : ℝ≥0) ^ 4,
      ((n - 1 : ℕ) : ℝ≥0) ^ 4 ≤ t → |F ω t| ≤ r + L * (n : ℝ) ^ 3) :
    Typical P A (fun G => Sublinear G F) := by
  intro ε heps
  obtain ⟨q, hq, hq'⟩ := ENNReal.exists_pos_sum_of_countable heps.ne' Unit
  have hq₀ : 0 < (q () : ℝ) := hq ()
  have hqe : ENNReal.ofReal (q () : ℝ) ≤ ε := by simpa using hq'.le
  let g := fun n : ℕ => 1 / (n : ℝ) ^ 2
  have hg : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have hgn (n) : 0 ≤ g n := by unfold g; positivity
  have hp : 0 ≤ ∑' n, g n := tsum_nonneg hgn
  let δ := (q () : ℝ) / ((∑' n, g n) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let K := Real.sqrt (D / δ + 1)
  have hK : 0 < K := by unfold K; positivity
  have hd' : D ≤ K ^ 2 * δ := by
    rw [← div_le_iff₀ hδ, show K ^ 2 = D / δ + 1 by
      exact Real.sq_sqrt (by positivity)]
    linarith
  let U (n : ℕ) := if n = 0 then ∅ else E n (K * (n : ℝ) ^ 3)
  refine ⟨(⋃ n, U n)ᶜ, ?_, ?_⟩
  · intro x hx
    rw [compl_compl]
    have h (n : ℕ) : P x (U n) ≤ ENNReal.ofReal (δ * g n) := by
      by_cases hn : n = 0
      · simp [U, hn]
      have hn' := Nat.pos_of_ne_zero hn
      have hnp : 0 < (n : ℝ) := by positivity
      have h' := hb x hx n hn' (K * (n : ℝ) ^ 3) (by positivity)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P x) (U n))]
      apply ENNReal.ofReal_le_ofReal
      simp only [U, hn, ite_false, measureReal_def] at h' ⊢
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (K * (n : ℝ) ^ 3) ^ 2)
      refine h'.trans ((mul_le_mul_of_nonneg_right hd'
        (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq ?_)
      unfold g
      field_simp
    refine (measure_iUnion_le _).trans ((tsum_le_tsum h).trans (le_trans ?_ hqe))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hδ.le (hgn n)) (hg.mul_left δ),
      tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    unfold δ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · intro H hH
    refine quartic (K := K + L) (by positivity) ?_
    intro n hn ω hω t ht ht'
    have hn' : ω ∉ E n (K * (n : ℝ) ^ 3) := by
      intro hi
      apply hH hω
      exact mem_iUnion.mpr ⟨n, by simpa [U, hn.ne'] using hi⟩
    rw [add_mul]
    exact he n hn _ (by positivity) ω hn' t ht ht'

/-- Under the diffusion and standing hypotheses, on any exact face and on any set of
starts there with power weight bounded by a constant, each `C²` test on an open neighborhood
of the face with variance rate at most a nonnegative multiple of the weighted growth control
has uniformly sublinear compensated increments outside arbitrarily small exceptional sets. -/
public theorem Lyapunov.typical {d : KolmogorovData} (l : Lyapunov d)
    (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P) {S : Finset (Fin 3)}
    (hs : A ⊆ Face.states S) {W : ℝ} (hw : 0 ≤ W) (hx : ∀ x ∈ A, weight l.c l.a x ≤ W)
    {U : Set Ambient} (hu : IsOpen U) (hU : coordinates '' Face.states S ⊆ U)
    {φ : Ambient → ℝ} (hf : ContDiffOn ℝ 2 φ U) {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ z ∈ Face.states S, varianceRate d φ z ≤ B * l.cost z) :
    Typical P A (fun G => Sublinear G (fun ω t => fluctuation d φ t ω)) := by
  have := hp.probability
  have hc := l.hC
  have hbp := l.hb
  refine typical_quartic (D := B / l.b * (W + l.C)) (by positivity) (L := 0) le_rfl
    (fun n r => {ω | ∃ t ≤ (n : ℝ≥0) ^ 4, r ≤ |fluctuation d φ t ω|}) ?_ ?_
  · intro x h n hn r hr
    refine (l.maximal hd hp hu hU hf hb hv (hs h) _ hr).trans ?_
    rw [mul_assoc, add_mul, NNReal.coe_pow, NNReal.coe_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn' : 1 ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hn)
    exact add_le_add ((hx x h).trans (le_mul_of_one_le_right hw hn')) le_rfl
  · intro n _ r _ ω h t ht _
    rw [zero_mul, add_zero]
    exact le_of_not_ge fun h' => h ⟨t, ht, h'⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted
