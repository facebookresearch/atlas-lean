/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Statistics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Growth bounds for the population statistics

For nonnegative weights and offset the fraction of biomass due to any one species lies in
`[0,1]`. In particular the logarithmic noise is controlled by the sum of squared amplitudes
without a factor depending on the distance to the boundary.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open Filter Topology Set Real Metric
open scoped NNReal

variable {d : KolmogorovData} {c : Ambient} {a : ℝ}

/-- The growth control is at least one everywhere. -/
public theorem growth_one (d : KolmogorovData) (x : State) : 1 ≤ growthControl d x := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _)
    (sq_nonneg _))

/-- The growth control is continuous under the standing assumptions. -/
public theorem growth_continuous (hd : StandingAssumptions d) : Continuous (growthControl d) := by
  have hf (i) := (hd.drift_lipschitz i).continuous
  have hg (i) := (hd.noise_lipschitz i).continuous
  unfold growthControl
  fun_prop

/-- Each corrected per-capita growth function is continuous under the standing assumptions. -/
public theorem corrected_continuous (hd : StandingAssumptions d) (i : Fin 3) :
    Continuous (correctedGrowth d i) := by
  exact (hd.drift_lipschitz i).continuous.sub
    (continuous_const.mul ((hd.noise_lipschitz i).continuous.pow 2))

/-- The total squared amplitude is bounded by the growth control. -/
public theorem noise_sum_le (d : KolmogorovData) (x : State) :
    ∑ i, d.g i x ^ 2 ≤ growthControl d x := by
  exact (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (abs_nonneg (d.f i x))).trans
    (le_add_of_nonneg_left one_pos.le)

/-- With positive weights the offset-one biomass is at least one on the orthant. -/
public theorem mass_one (hc : ∀ i, 0 < c i) (x : State) : 1 ≤ mass 1 c (coordinates x) := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc i).le (x i).coe_nonneg)

/-- For positive weights and a positive exponent the power weight is at least one. -/
public theorem weight_one (hc : ∀ i, 0 < c i) (ha : 0 < a) (x : State) : 1 ≤ weight c a x := by
  exact Real.one_le_rpow (mass_one hc x) ha.le

/-- For positive weights the power weight is continuous for any real exponent. -/
public theorem weight_continuous (hc : ∀ i, 0 < c i) (a : ℝ) : Continuous (weight c a) := by
  exact ((mass_smooth 1 c).continuous.comp closed_coordinates.continuous).rpow_const
    fun x => Or.inl (one_pos.trans_le (mass_one hc x)).ne'

/-- The offset-one mass with strictly positive weights tends to infinity in the orthant. -/
public theorem mass_limit (hc : ∀ i, 0 < c i) :
    Tendsto (fun x => mass 1 c (coordinates x)) atInfinity atTop := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have h (x : State) : c j * ‖coordinates x‖ ≤ mass 1 c (coordinates x) := by
    rw [mul_comm, ← le_div_iff₀ (hc j)]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (one_pos.trans_le (mass_one hc x)).le
      (hc j).le)).mpr
    intro i
    rw [le_div_iff₀ (hc j), Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ coordinates x i from (x i).coe_nonneg), mul_comm]
    have e := Finset.single_le_sum (f := fun k => c k * (x k : ℝ))
      (fun k _ => mul_nonneg (hc k).le (x k).coe_nonneg) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (x i).coe_nonneg).trans
      (e.trans (le_add_of_nonneg_left one_pos.le))
  have hn : Tendsto (fun x => ‖coordinates x‖) atInfinity atTop := tendsto_comap
  exact tendsto_atTop_mono h (hn.const_mul_atTop (hc j))

/-- Beyond a sufficiently large norm, a property holding eventually at infinity holds
outside a compact set of states. -/
public theorem compact_exception {p : State → Prop} (h : ∀ᶠ x in atInfinity, p x) :
    ∃ K : Set State, IsCompact K ∧ ∀ x ∉ K, p x := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨_, closed_coordinates.isCompact_preimage (isCompact_closedBall 0 R), ?_⟩
  intro x hx
  rw [mem_preimage, mem_closedBall, dist_zero_right] at hx
  exact hR _ (le_of_not_ge hx) x rfl

/-- Sublevel sets of a power weight with positive weights and exponent are compact. -/
public theorem weight_compact (hc : ∀ i, 0 < c i) (ha : 0 < a) (R : ℝ) :
    IsCompact {x | weight c a x ≤ R} := by
  have h : Tendsto (weight c a) atInfinity atTop := (tendsto_rpow_atTop ha).comp (mass_limit hc)
  obtain ⟨K, hk, hp⟩ := compact_exception (h.eventually (eventually_gt_atTop R))
  exact hk.of_isClosed_subset (isClosed_le (weight_continuous hc a) continuous_const)
    fun x hx => Classical.byContradiction fun hn => (hp x hn).not_ge hx

/-- A constant depending only on the environmental covariance bounds each entry. -/
private theorem covariance_bound (d : KolmogorovData) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i j, |covariance d i j| ≤ B := by
  refine ⟨max 1 (∑ i, ∑ j, |covariance d i j|), le_max_left _ _, ?_⟩
  intro i j
  refine le_max_of_le_right ?_
  exact (Finset.single_le_sum (f := fun j => |covariance d i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |covariance d i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- The absolute logarithmic noise for every positive mass with nonnegative weights and
offset is bounded by a common constant `B ≥ 1` times the sum of squared noise amplitudes. The
constant bounds the absolute corrected growth and diagonal variance rates in units of the
growth control. -/
public theorem noise_bound (d : KolmogorovData) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ x : State, ∀ r : ℝ, 0 ≤ r → ∀ c : Ambient, (∀ i, 0 ≤ c i) →
      0 < mass r c (coordinates x) → |logNoise d r c x| ≤ B * ∑ i, d.g i x ^ 2) ∧
      (∀ x i, |correctedGrowth d i x| ≤ B * growthControl d x) ∧
      (∀ x i, |covariance d i i * d.g i x ^ 2| ≤ B * growthControl d x) := by
  obtain ⟨C, hC, hc⟩ := covariance_bound d
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hG (x) : 0 ≤ growthControl d x := zero_le_one.trans (growth_one d x)
  have hg (x i) : d.g i x ^ 2 ≤ ∑ j, d.g j x ^ 2 :=
    Finset.single_le_sum (f := fun j => d.g j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hn (x i) : |covariance d i i * d.g i x ^ 2| ≤ C * growthControl d x := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (d.g i x))]
    exact mul_le_mul (hc i i) ((hg x i).trans (noise_sum_le _ _)) (sq_nonneg _) hC₀
  refine ⟨9 * C, by linarith, ?_, ?_, ?_⟩
  · intro x r hr c hcp hm
    let M := mass r c (coordinates x)
    let N := ∑ i, d.g i x ^ 2
    have hM (i : Fin 3) : c i * (x i : ℝ) ≤ M :=
      (Finset.single_le_sum (f := fun j => c j * (x j : ℝ))
        (fun j _ => mul_nonneg (hcp _) (x j).coe_nonneg) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left hr)
    have h₁ (i j) : |d.g i x| * |d.g j x| ≤ N := by
      have e := sq_nonneg (|d.g i x| - |d.g j x|)
      rw [sub_sq, sq_abs, sq_abs] at e
      unfold N
      linarith [hg x i, hg x j]
    have h₂ (i j) : |covariance d i j * c i * c j * (x i : ℝ) * (x j : ℝ) *
        d.g i x * d.g j x| ≤ C * M ^ 2 * N := by
      simp only [abs_mul, abs_of_nonneg (hcp _), abs_of_nonneg (NNReal.coe_nonneg _)]
      calc
        _ = |covariance d i j| * ((c i * (x i : ℝ)) * (c j * (x j : ℝ))) *
            (|d.g i x| * |d.g j x|) := by ring
        _ ≤ C * (M * M) * N := by
          have hmi := hcp i
          have hmj := hcp j
          have hmp : 0 < M := hm
          exact mul_le_mul (mul_le_mul (hc i j) (mul_le_mul (hM i) (hM j)
            (by positivity) hmp.le) (by positivity) hC₀) (h₁ i j) (by positivity) (by positivity)
        _ = _ := by ring
    rw [logNoise, abs_div, abs_of_nonneg (sq_nonneg (mass r c (coordinates x))),
      div_le_iff₀ (pow_pos hm 2)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h₂ i j)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, N, M]
    ring
  · intro x i
    have hfi : |d.f i x| ≤ growthControl d x := by
      refine (le_add_of_nonneg_right (sq_nonneg (d.g i x))).trans ?_
      exact (Finset.single_le_sum (f := fun j => |d.f j x| + d.g j x ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
    unfold correctedGrowth
    refine (abs_sub _ _).trans ?_
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hn x i, mul_le_mul_of_nonneg_right hC (hG x), hG x]
  · exact fun x i => (hn x i).trans (mul_le_mul_of_nonneg_right (by linarith) (hG x))

end WantedExt.Biology.StochasticRockPaperScissorsWanted
