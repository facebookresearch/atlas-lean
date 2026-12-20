/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
public import CSLibExt.MachineLearning.PACLearning.ReplicableRounding
import MathlibExt.Probability.Concentration.HoeffdingPi
import Mathlib.MeasureTheory.Function.Floor

/-!
# Replicable estimation of a bounded mean

The algorithm rSTAT estimates the mean of a function `φ : X → [0, 1]` from an i.i.d. sample.
For a tolerance `τ`, a failure probability `δ` and a replicability parameter `ρ`, it fixes the
width `α = 2τ / (ρ + 1 - 2δ)`, draws an offset uniformly from `[0, α]`, cuts `[0, 1]` at the
points `offset + iα`, and returns the midpoint of the region that contains the empirical mean of
`φ`. The offset is the shared randomness: two runs on independent samples with the same offset
return different values only when a cut point falls between their empirical means.

## Main definitions

* `regionMidpoint α u v`: the midpoint of the region of `v` when `[0, 1]` is cut at `u + iα`.
* `regionWidth τ ρ δ`: the width `2τ / (ρ + 1 - 2δ)`.
* `offsetLaw α`: the uniform law on `[0, α]`.
* `rstat φ hφ τ ρ δ m`: the algorithm, as a sample algorithm with a shared seed.

## Main results

* `isEstimator_rstat`: for every distribution, the output is within `τ` of the mean of `φ`
  except with probability at most `δ`.
* `isReplicable_rstat`: for every distribution, two runs with a shared offset disagree with
  probability at most `ρ`.
* `isReplicable_and_isEstimator_rstat`: both, from an explicit sample size.
* `isReplicable_and_isEstimator_rstat_coin`: the case of a coin.

## Implementation notes

The regions are `[0, u)`, the cells `[u + kα, u + (k + 1)α)` of the grid `u + αℤ` cut to
`[0, 1]`, and a last region that ends at `1` and contains `1`: an empirical mean can equal `1`.
The midpoint of the region of `v` is computed from the index `k = ⌊(v - u) / α⌋` of its cell.
The empirical mean of `φ` on a sample `S : Fin m → X` is Mathlib's average `𝔼 i, φ (S i)`
(`Finset.expect`), which is `0` for `m = 0`.
The uniform law on `[0, α]` is Mathlib's conditional measure `volume[|Icc 0 α]`; it equals the
law `volume[|Ico 0 α]` of `Cslib.MachineLearning.PACLearning.ReplicableRounding`, whose bound on
the probability that two reals fall in different cells gives replicability. Accuracy uses
Hoeffding's inequality for the coordinates of a product measure.

## References

* [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
  (Algorithm 1, Theorem 2.3 and its proof)][impagliazzo2022reproducibility]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Cslib.MachineLearning.PACLearning.ReplicableMeanEstimation

variable {X : Type*}

/-- **Region midpoint.** For a width $\alpha$, an offset $u$ and a real $v$, let
$k = \lfloor (v - u)/\alpha \rfloor$, with the convention $x/0 = 0$ (so $k = 0$ when
$\alpha = 0$), so that $u + k\alpha \le v < u + (k + 1)\alpha$ when
$\alpha > 0$. The region of $v$ is the interval from $\max(0, u + k\alpha)$ to
$\min(1, u + (k + 1)\alpha)$, and the returned number is its midpoint.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1, p. 6)][impagliazzo2022reproducibility], for the offset $\alpha_{\mathrm{off}} = u$
and $v \in [0, 1]$. The source's last region is open at $1$; here the region of $1$ ends at $1$ and
contains it. -/
noncomputable def regionMidpoint (α u v : ℝ) : ℝ :=
  (max 0 (u + ⌊(v - u) / α⌋ * α) + min 1 (u + (⌊(v - u) / α⌋ + 1) * α)) / 2

/-- **Region width.** For reals $\tau$, $\rho$ and $\delta$, the width is
$\alpha = 2\tau / (\rho + 1 - 2\delta)$, with the convention $x/0 = 0$: $\alpha = 0$ when
$\rho + 1 = 2\delta$.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1, p. 6)][impagliazzo2022reproducibility]. -/
noncomputable def regionWidth (τ ρ δ : ℝ) : ℝ :=
  2 * τ / (ρ + 1 - 2 * δ)

/-- **Offset law.** For $\alpha > 0$, the uniform probability measure on $[0, \alpha]$; for
$\alpha \le 0$, the point mass at $0$ (for $\alpha = 0$ the uniform law on $[0, 0]$).

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1, p. 6)][impagliazzo2022reproducibility], for $\alpha > 0$; the point mass
for $\alpha \le 0$ is introduced here. -/
noncomputable def offsetLaw (α : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < α then
    (⟨volume[|Icc 0 α], cond_isProbabilityMeasure_of_finite
      (by simp [Real.volume_Icc, h]) (by simp [Real.volume_Icc])⟩ : ProbabilityMeasure ℝ)
  else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)

-- The average of `m` values in `[0, 1]` lies in `[0, 1]`; it is `0` when `m = 0`.
theorem expect_mem_Icc {m : ℕ} {φ : X → ℝ} (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (S : Fin m → X) : (𝔼 i, φ (S i)) ∈ Icc (0 : ℝ) 1 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 ≤ ∑ i, φ (S i) := Finset.sum_nonneg fun i _ => (hφ01 (S i)).1
  have h1 : ∑ i, φ (S i) ≤ m := by
    calc ∑ i, φ (S i) ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hφ01 (S i)).2
      _ = m := by simp
  exact ⟨div_nonneg h0 hm'.le, (div_le_one hm').2 h1⟩

variable [MeasurableSpace X]

theorem measurable_expect {m : ℕ} {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable fun S : Fin m → X => 𝔼 i, φ (S i) := by
  simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  exact (Finset.measurable_sum _ fun i _ => hφ.comp (measurable_pi_apply i)).div_const _

theorem measurable_regionMidpoint (α : ℝ) :
    Measurable fun p : ℝ × ℝ => regionMidpoint α p.1 p.2 := by
  have hk : Measurable fun p : ℝ × ℝ => ((⌊(p.2 - p.1) / α⌋ : ℤ) : ℝ) :=
    measurable_from_top.comp (Measurable.floor ((measurable_snd.sub measurable_fst).div_const α))
  unfold regionMidpoint
  exact ((measurable_const.max (measurable_fst.add (hk.mul_const α))).add
    (measurable_const.min (measurable_fst.add ((hk.add_const 1).mul_const α)))).div_const 2

/-- **The algorithm rSTAT.** Let $\varphi : X \to \mathbb{R}$ be measurable and let $\tau$,
$\rho$, $\delta$ be reals and $m$ a sample size. With the width
$\alpha = 2\tau / (\rho + 1 - 2\delta)$, the algorithm draws a shared offset
$\alpha_{\mathrm{off}}$ uniformly from $[0, \alpha]$ (the point $0$ when $\alpha \le 0$). Given a
sample $S$ of $m$ points, it computes the empirical mean $v$ of $\varphi$ on $S$, cuts $[0, 1]$
into the regions $[0, \alpha_{\mathrm{off}})$,
$[\alpha_{\mathrm{off}} + i\alpha, \alpha_{\mathrm{off}} + (i + 1)\alpha)$ for $i \ge 0$, and a
last region that ends at $1$ and contains $1$, and returns the midpoint of the region that
contains $v$. For every $v$ the returned number is
$\frac{1}{2}\big(\max(0, \alpha_{\mathrm{off}} + k\alpha) +
\min(1, \alpha_{\mathrm{off}} + (k + 1)\alpha)\big)$ with
$k = \lfloor (v - \alpha_{\mathrm{off}})/\alpha \rfloor$ (where $x/0 = 0$), which for
$v \in [0, 1]$ is the midpoint of the region of $v$.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1, p. 6)][impagliazzo2022reproducibility], whose last region is open at $1$; here it
contains $1$, which an empirical mean can equal. The offset $0$ for $\alpha \le 0$ is introduced
here. -/
noncomputable def rstat (φ : X → ℝ) (hφ : Measurable φ) (τ ρ δ : ℝ) (m : ℕ) :
    SeededSampleAlgorithm X ℝ ℝ m where
  seedLaw := offsetLaw (regionWidth τ ρ δ)
  outputKernel := Kernel.deterministic
    (fun p : ℝ × (Fin m → X) => regionMidpoint (regionWidth τ ρ δ) p.1 (𝔼 i, φ (p.2 i)))
    ((measurable_regionMidpoint _).comp
      (measurable_fst.prodMk ((measurable_expect hφ).comp measurable_snd)))

/-! ### Rounding to the midpoint of a region -/

-- For `α > 0`, every offset `u` and every `v ∈ [0, 1]`, the midpoint of the region of `v` is
-- within `α / 2` of `v`.
theorem abs_regionMidpoint_sub_le {α : ℝ} (hα : 0 < α) (u : ℝ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : |regionMidpoint α u v - v| ≤ α / 2 := by
  set k : ℝ := ((⌊(v - u) / α⌋ : ℤ) : ℝ) with hk
  have hlo : u + k * α ≤ v := by
    have := Int.floor_le ((v - u) / α)
    rw [le_div_iff₀ hα] at this
    linarith
  have hhi : v < u + (k + 1) * α := by
    have := Int.lt_floor_add_one ((v - u) / α)
    rw [div_lt_iff₀ hα] at this
    linarith
  have hL : max 0 (u + k * α) ≤ v := max_le hv.1 hlo
  have hR : v ≤ min 1 (u + (k + 1) * α) := le_min hv.2 hhi.le
  have hRL : min 1 (u + (k + 1) * α) - max 0 (u + k * α) ≤ α := by
    have := min_le_right 1 (u + (k + 1) * α)
    have := le_max_right 0 (u + k * α)
    linarith
  unfold regionMidpoint
  rw [← hk, abs_le]
  constructor <;> linarith

-- Two reals in the same cell of the grid `u + αℤ` have the same region midpoint.
theorem regionMidpoint_eq_of_floor_eq {α u v₁ v₂ : ℝ}
    (h : ⌊(v₁ - u) / α⌋ = ⌊(v₂ - u) / α⌋) : regionMidpoint α u v₁ = regionMidpoint α u v₂ := by
  unfold regionMidpoint
  rw [h]

-- For `α > 0`, the uniform law on `[0, α]` is the uniform law on `[0, α)`.
theorem coe_offsetLaw {α : ℝ} (hα : 0 < α) :
    (offsetLaw α : Measure ℝ) = volume[|Ico 0 α] := by
  simp only [offsetLaw, hα, ↓reduceDIte]
  change volume[|Icc 0 α] = volume[|Ico 0 α]
  simp only [ProbabilityTheory.cond, Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume)),
    measure_congr (Ico_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := α))]

/-! ### The parameters -/

section Parameters

variable {τ ρ δ : ℝ}

-- For `τ > 0` and `2δ < ρ`, the width `2τ / (ρ + 1 - 2δ)` is positive.
theorem regionWidth_pos (hτ : 0 < τ) (hρδ : 2 * δ < ρ) : 0 < regionWidth τ ρ δ := by
  unfold regionWidth
  have : 0 < ρ + 1 - 2 * δ := by linarith
  positivity

-- For `2δ < ρ`, the accuracy `τ' = τ (ρ - 2δ) / (ρ + 1 - 2δ)` of the empirical mean and half the
-- width add up to `τ`.
theorem add_regionWidth_div_two (hρδ : 2 * δ < ρ) :
    τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ) + regionWidth τ ρ δ / 2 = τ := by
  unfold regionWidth
  have : ρ + 1 - 2 * δ ≠ 0 := by linarith
  field_simp
  ring

-- For `τ > 0` and `2δ < ρ`, twice the accuracy `τ'` over the width is `ρ - 2δ`.
theorem two_mul_div_regionWidth (hτ : 0 < τ) (hρδ : 2 * δ < ρ) :
    2 * (τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ)) / regionWidth τ ρ δ = ρ - 2 * δ := by
  unfold regionWidth
  have : ρ + 1 - 2 * δ ≠ 0 := by linarith
  have : τ ≠ 0 := hτ.ne'
  field_simp

end Parameters

/-! ### Accuracy -/

-- For measurable `φ : X → [0, 1]`, `0 < τ`, `0 < δ`, `2δ < ρ ≤ 1` and a sample of size
-- `m ≥ 2 log(2/δ) / (τ² (ρ - 2δ)²)` drawn i.i.d. from `D`, the empirical mean of `φ` is more than
-- `τ' = τ (ρ - 2δ) / (ρ + 1 - 2δ)` away from the mean of `φ` with probability at most `δ`.
theorem measure_pi_lt_abs_expect_sub_le {φ : X → ℝ} (hφ : Measurable φ)
    (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {τ ρ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hρ : ρ ≤ 1)
    (hρδ : 2 * δ < ρ) {m : ℕ} (hm : 2 * Real.log (2 / δ) / (τ ^ 2 * (ρ - 2 * δ) ^ 2) ≤ m)
    (D : ProbabilityMeasure X) :
    (Measure.pi fun _ : Fin m => (D : Measure X))
        {S | τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ) <
          |(𝔼 i, φ (S i)) - ∫ x, φ x ∂(D : Measure X)|} ≤ ENNReal.ofReal δ := by
  set τ' := τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ) with hτ'
  set μ := ∫ x, φ x ∂(D : Measure X) with hμ
  have hc : 0 < ρ + 1 - 2 * δ := by linarith
  have hc2 : ρ + 1 - 2 * δ ≤ 2 := by linarith
  have hgap : 0 < ρ - 2 * δ := by linarith
  have hτ'pos : 0 < τ' := by positivity
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hmpos : (0 : ℝ) < m :=
    lt_of_lt_of_le (by positivity) hm
  -- the sample size gives `m τ'² ≥ log(2/δ) / 2`
  have hτ'sq : τ ^ 2 * (ρ - 2 * δ) ^ 2 / 4 ≤ τ' ^ 2 := by
    rw [hτ', div_pow, mul_pow]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (ρ + 1 - 2 * δ) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_pos (pow_pos hτ 2) (pow_pos hgap 2)]
  have hmτ : Real.log (2 / δ) / 2 ≤ m * τ' ^ 2 := by
    have h1 : 2 * Real.log (2 / δ) ≤ m * (τ ^ 2 * (ρ - 2 * δ) ^ 2) := by
      rwa [div_le_iff₀ (by positivity)] at hm
    nlinarith
  -- the event lies in a Hoeffding event for the sum of the centred values
  have hsub : {S : Fin m → X | τ' < |(𝔼 i, φ (S i)) - μ|} ⊆
      {S | m * τ' ≤ |∑ c ∈ Finset.univ, (φ (S c) - ∫ y, φ y ∂(D : Measure X))|} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hsum : ∑ c ∈ Finset.univ, (φ (S c) - μ) = m * ((𝔼 i, φ (S i)) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hμ, hsum, abs_mul, abs_of_pos hmpos]
    exact mul_le_mul_of_nonneg_left hS.le hmpos.le
  refine (measure_mono hsub).trans ?_
  refine (measure_pi_le_abs_sum_sub_integral_le hφ hφ01 Finset.univ
    (mul_nonneg hmpos.le hτ'pos.le)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  have hexp : Real.exp (-2 * (m * τ') ^ 2 / (m * (1 - 0) ^ 2)) ≤ δ / 2 := by
    have : -2 * (m * τ') ^ 2 / (m * (1 - 0) ^ 2) = -(2 * (m * τ' ^ 2)) := by
      field_simp
      ring
    rw [this, ← Real.exp_log (by positivity : 0 < δ / 2)]
    refine Real.exp_le_exp.2 ?_
    have : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [← Real.log_inv, inv_div]
    rw [this]
    linarith
  calc 2 * ENNReal.ofReal (Real.exp (-2 * (m * τ') ^ 2 / (m * (1 - 0) ^ 2)))
      = ENNReal.ofReal (2 * Real.exp (-2 * (m * τ') ^ 2 / (m * (1 - 0) ^ 2))) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **rSTAT is accurate.** Let $\varphi : X \to [0, 1]$ be measurable and
$0 < \tau$, $0 < \delta$, $2\delta < \rho \le 1$. For every sample size
$m \ge 2 \log(2/\delta) / (\tau^2 (\rho - 2\delta)^2)$ and every probability measure $D$ on $X$,
rSTAT run on $m$ points drawn i.i.d. from $D$ returns a value outside
$[\mathbb{E}_D \varphi - \tau, \mathbb{E}_D \varphi + \tau]$ with probability at most $\delta$.
Here rSTAT draws an offset $\alpha_{\mathrm{off}}$ uniformly from $[0, \alpha]$, with
$\alpha = 2\tau/(\rho + 1 - 2\delta)$, cuts $[0, 1]$ at the points
$\alpha_{\mathrm{off}} + i\alpha$ for integers $i \ge 0$ into regions, the last of which contains
$1$, and returns the midpoint of the region that contains the empirical mean of $\varphi$ on its
sample.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Theorem 2.3 and its proof, pp. 6–7)][impagliazzo2022reproducibility]. -/
theorem isEstimator_rstat {φ : X → ℝ} (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {τ ρ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hρ : ρ ≤ 1) (hρδ : 2 * δ < ρ) {m : ℕ}
    (hm : 2 * Real.log (2 / δ) / (τ ^ 2 * (ρ - 2 * δ) ^ 2) ≤ m) :
    (rstat φ hφ τ ρ δ m).IsEstimator univ (fun D => ∫ x, φ x ∂(D : Measure X)) τ
      (ENNReal.ofReal δ) := by
  rw [SeededSampleAlgorithm.isEstimator_iff]
  intro D _
  set α := regionWidth τ ρ δ with hα
  have hαpos : 0 < α := regionWidth_pos hτ hρδ
  set μ := ∫ x, φ x ∂(D : Measure X) with hμ
  set g : ℝ × (Fin m → X) → ℝ := fun p => regionMidpoint α p.1 (𝔼 i, φ (p.2 i)) with hg
  have hgm : Measurable g := (measurable_regionMidpoint _).comp
    (measurable_fst.prodMk ((measurable_expect hφ).comp measurable_snd))
  have hlaw : ((rstat φ hφ τ ρ δ m).outputLaw D : Measure ℝ) =
      Measure.map g (((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ).prod
        (Measure.pi fun _ : Fin m => (D : Measure X))) := by
    rw [SeededSampleAlgorithm.coe_outputLaw]
    exact Measure.deterministic_comp_eq_map hgm
  rw [hlaw, Measure.map_apply hgm measurableSet_Icc.compl]
  have hsub : g ⁻¹' (Icc (μ - τ) (μ + τ))ᶜ ⊆ univ ×ˢ
      {S | τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ) < |(𝔼 i, φ (S i)) - μ|} := by
    rintro ⟨u, S⟩ hp
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hp
    refine ⟨mem_univ _, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hround := abs_regionMidpoint_sub_le hαpos u (expect_mem_Icc hφ01 S)
    have hsum := add_regionWidth_div_two (τ := τ) hρδ
    rw [← hα] at hsum
    change |regionMidpoint α u (𝔼 i, φ (S i)) - (𝔼 i, φ (S i))| ≤ α / 2 at hround
    rw [abs_le] at hround
    rw [lt_abs]
    change regionMidpoint α u (𝔼 i, φ (S i)) < μ - τ ∨
      μ + τ < regionMidpoint α u (𝔼 i, φ (S i)) at hp
    rcases hp with hp | hp
    · right; linarith
    · left; linarith
  refine (measure_mono hsub).trans ?_
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact measure_pi_lt_abs_expect_sub_le hφ hφ01 hτ hδ hρ hρδ hm D

/-! ### Replicability -/

-- At an offset `u` and a sample `S`, rSTAT returns the midpoint of the region of the empirical
-- mean of `φ` on `S`, with no further randomness.
theorem outputKernel_rstat_apply {φ : X → ℝ} (hφ : Measurable φ) (τ ρ δ : ℝ) (m : ℕ)
    (p : ℝ × (Fin m → X)) :
    (rstat φ hφ τ ρ δ m).outputKernel p =
      Measure.dirac (regionMidpoint (regionWidth τ ρ δ) p.1 (𝔼 i, φ (p.2 i))) :=
  rfl

-- For each offset `u`, the output law of rSTAT is the image of the law of the sample under
-- rounding its empirical mean to the midpoint of its region.
theorem outputLawGivenSeed_rstat {φ : X → ℝ} (hφ : Measurable φ) (τ ρ δ : ℝ) (m : ℕ)
    (D : ProbabilityMeasure X) (u : ℝ) :
    (rstat φ hφ τ ρ δ m).outputLawGivenSeed D u =
      Measure.map (fun S => regionMidpoint (regionWidth τ ρ δ) u (𝔼 i, φ (S i)))
        (Measure.pi fun _ : Fin m => (D : Measure X)) := by
  have hgu : Measurable fun S : Fin m → X =>
      regionMidpoint (regionWidth τ ρ δ) u (𝔼 i, φ (S i)) :=
    (measurable_regionMidpoint _).comp (measurable_const.prodMk (measurable_expect hφ))
  rw [SeededSampleAlgorithm.outputLawGivenSeed_apply]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, Measure.map_apply hgu hs]
  simp_rw [Kernel.sectR_apply, outputKernel_rstat_apply, Measure.dirac_apply' _ hs]
  rw [← lintegral_indicator_one (hgu hs)]
  rfl

/-- **rSTAT is replicable.** Let $\varphi : X \to [0, 1]$ be measurable and
$0 < \tau$, $0 < \delta$, $2\delta < \rho \le 1$. For every sample size
$m \ge 2 \log(2/\delta) / (\tau^2 (\rho - 2\delta)^2)$ and every probability measure $D$ on $X$,
two runs of rSTAT with the same offset, on two samples of $m$ points drawn i.i.d. from $D$
independently of each other and of the offset, return different values with probability at most
$\rho$. Here rSTAT draws an offset $\alpha_{\mathrm{off}}$ uniformly from $[0, \alpha]$, with
$\alpha = 2\tau/(\rho + 1 - 2\delta)$, cuts $[0, 1]$ at the points
$\alpha_{\mathrm{off}} + i\alpha$ for integers $i \ge 0$ into regions, the last of which contains
$1$, and returns the midpoint of the region that contains the empirical mean of $\varphi$ on its
sample.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Theorem 2.3 and its proof, pp. 6–7)][impagliazzo2022reproducibility]. -/
theorem isReplicable_rstat {φ : X → ℝ} (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {τ ρ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hρ : ρ ≤ 1) (hρδ : 2 * δ < ρ) {m : ℕ}
    (hm : 2 * Real.log (2 / δ) / (τ ^ 2 * (ρ - 2 * δ) ^ 2) ≤ m) :
    (rstat φ hφ τ ρ δ m).IsReplicable univ (ENNReal.ofReal ρ) := by
  rw [SeededSampleAlgorithm.isReplicable_iff]
  intro D _
  set α := regionWidth τ ρ δ with hα
  have hαpos : 0 < α := regionWidth_pos hτ hρδ
  set μ := ∫ x, φ x ∂(D : Measure X) with hμ
  set τ' := τ * (ρ - 2 * δ) / (ρ + 1 - 2 * δ) with hτ'
  set P := Measure.pi fun _ : Fin m => (D : Measure X) with hP
  have hvm : Measurable fun S : Fin m → X => 𝔼 i, φ (S i) := measurable_expect hφ
  have hdiag : MeasurableSet {y : ℝ × ℝ | y.1 ≠ y.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [SeededSampleAlgorithm.sharedSeedOutputLaw_apply _ _ hdiag]
  -- the offsets that put the two empirical means in different cells
  set E : Set (ℝ × ((Fin m → X) × (Fin m → X))) :=
    {p | ⌊((𝔼 i, φ (p.2.1 i)) - p.1) / α⌋ ≠ ⌊((𝔼 i, φ (p.2.2 i)) - p.1) / α⌋} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun p : ℝ × ((Fin m → X) × (Fin m → X)) =>
        ⌊((𝔼 i, φ (p.2.1 i)) - p.1) / α⌋ :=
      Measurable.floor (((hvm.comp (measurable_fst.comp measurable_snd)).sub
        measurable_fst).div_const α)
    have h2 : Measurable fun p : ℝ × ((Fin m → X) × (Fin m → X)) =>
        ⌊((𝔼 i, φ (p.2.2 i)) - p.1) / α⌋ :=
      Measurable.floor (((hvm.comp (measurable_snd.comp measurable_snd)).sub
        measurable_fst).div_const α)
    exact (measurableSet_eq_fun h1 h2).compl
  -- for a fixed offset, different outputs need different cells
  have hstep : ∀ u : ℝ,
      (((rstat φ hφ τ ρ δ m).outputLawGivenSeed D u).prod
        ((rstat φ hφ τ ρ δ m).outputLawGivenSeed D u)) {y | y.1 ≠ y.2} ≤
        (P.prod P) (Prod.mk u ⁻¹' E) := by
    intro u
    have hgu : Measurable fun S : Fin m → X => regionMidpoint α u (𝔼 i, φ (S i)) :=
      (measurable_regionMidpoint _).comp (measurable_const.prodMk hvm)
    rw [outputLawGivenSeed_rstat, Measure.map_prod_map _ _ hgu hgu,
      Measure.map_apply (hgu.prodMap hgu) hdiag]
    refine measure_mono fun S hS => ?_
    simp only [mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd] at hS ⊢
    exact fun hfl => hS (regionMidpoint_eq_of_floor_eq hfl)
  -- the sample pairs where both empirical means are accurate
  set G : Set ((Fin m → X) × (Fin m → X)) :=
    {y | |(𝔼 i, φ (y.1 i)) - μ| ≤ τ' ∧ |(𝔼 i, φ (y.2 i)) - μ| ≤ τ'} with hG
  have hGm : MeasurableSet G :=
    (measurableSet_le (continuous_abs.measurable.comp ((hvm.comp measurable_fst).sub_const μ))
      measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp ((hvm.comp measurable_snd).sub_const μ))
        measurable_const)
  set B : Set (Fin m → X) := {S | τ' < |(𝔼 i, φ (S i)) - μ|} with hB
  have hBle : P B ≤ ENNReal.ofReal δ :=
    measure_pi_lt_abs_expect_sub_le hφ hφ01 hτ hδ hρ hρδ hm D
  have hGc : (P.prod P) Gᶜ ≤ 2 * ENNReal.ofReal δ := by
    have hsub : Gᶜ ⊆ B ×ˢ univ ∪ univ ×ˢ B := by
      rintro ⟨S₁, S₂⟩ hy
      simp only [hG, mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · exact Or.inl ⟨hy, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hy⟩
    calc (P.prod P) Gᶜ ≤ (P.prod P) (B ×ˢ univ) + (P.prod P) (univ ×ˢ B) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = P B + P B := by rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hBle hBle
      _ = 2 * ENNReal.ofReal δ := (two_mul _).symm
  -- for fixed samples, the probability over the offset
  have hseed : ∀ y : (Fin m → X) × (Fin m → X),
      ((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ) ((fun u => (u, y)) ⁻¹' E) ≤
        ENNReal.ofReal (ρ - 2 * δ) + Gᶜ.indicator 1 y := by
    intro y
    by_cases hy : y ∈ G
    · rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
      have hpre : (fun u => (u, y)) ⁻¹' E =
          {u | ⌊((𝔼 i, φ (y.1 i)) - u) / α⌋ ≠ ⌊((𝔼 i, φ (y.2 i)) - u) / α⌋} := rfl
      have hlaw : ((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ) = volume[|Ico 0 α] :=
        coe_offsetLaw hαpos
      rw [hpre, hlaw, ← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((ReplicableRounding.measureReal_floor_sub_div_ne_le hαpos
        _ _).trans ?_)
      have hclose : |(𝔼 i, φ (y.1 i)) - (𝔼 i, φ (y.2 i))| ≤ 2 * τ' := by
        have h1 := hy.1
        have h2 := hy.2
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [← two_mul_div_regionWidth hτ hρδ, ← hα, ← hτ']
      exact div_le_div_of_nonneg_right hclose hαpos.le
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact prob_le_one.trans le_add_self
  calc ∫⁻ u, (((rstat φ hφ τ ρ δ m).outputLawGivenSeed D u).prod
          ((rstat φ hφ τ ρ δ m).outputLawGivenSeed D u)) {y | y.1 ≠ y.2}
          ∂((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ)
      ≤ ∫⁻ u, (P.prod P) (Prod.mk u ⁻¹' E) ∂((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ) :=
        lintegral_mono hstep
    _ = (((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ).prod (P.prod P)) E :=
        (Measure.prod_apply hEm).symm
    _ = ∫⁻ y, ((rstat φ hφ τ ρ δ m).seedLaw : Measure ℝ) ((fun u => (u, y)) ⁻¹' E) ∂(P.prod P) :=
        Measure.prod_apply_symm hEm
    _ ≤ ∫⁻ y, (ENNReal.ofReal (ρ - 2 * δ) + Gᶜ.indicator 1 y) ∂(P.prod P) :=
        lintegral_mono hseed
    _ = ENNReal.ofReal (ρ - 2 * δ) + (P.prod P) Gᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hGm.compl]
    _ ≤ ENNReal.ofReal (ρ - 2 * δ) + 2 * ENNReal.ofReal δ := add_le_add le_rfl hGc
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

/-! ### The theorem -/

/-- **Replicable estimation of a bounded mean.** Let $X$ be a measurable space,
$\varphi : X \to [0, 1]$ measurable, and $\tau, \delta, \rho$ reals with $0 < \tau$, $0 < \delta$
and $2\delta < \rho \le 1$. The algorithm rSTAT draws an offset $\alpha_{\mathrm{off}}$ uniformly
from $[0, \alpha]$, with $\alpha = 2\tau/(\rho + 1 - 2\delta)$, cuts $[0, 1]$ at the points
$\alpha_{\mathrm{off}} + i\alpha$ for integers $i \ge 0$ into regions, the last of which contains
$1$, and returns the midpoint of the region that contains the empirical mean of $\varphi$ on its
sample. Run it on a sample of size $m \ge 2 \log(2/\delta)/(\tau^2 (\rho - 2\delta)^2)$, which is
$\tilde O\big(1/(\tau^2 (\rho - 2\delta)^2)\big)$. Then, for every probability measure $D$ on
$X$:
* two runs with the same offset, on two independent samples drawn i.i.d. from $D$, return
  different values with probability at most $\rho$ (strong $\rho$-replicability);
* the returned value lies within $\tau$ of $\mathbb{E}_{x \sim D} \varphi(x)$ except with
  probability at most $\delta$.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1 and Theorem 2.3, pp. 6–7)][impagliazzo2022reproducibility]. The explicit sample size
is the one their proof gives. Their parameters lie in $[0, 1]$; here $\tau > 0$ and
$\delta > 0$, which that sample size needs. -/
theorem isReplicable_and_isEstimator_rstat {φ : X → ℝ} (hφ : Measurable φ)
    (hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {τ ρ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hρ : ρ ≤ 1)
    (hρδ : 2 * δ < ρ) {m : ℕ} (hm : 2 * Real.log (2 / δ) / (τ ^ 2 * (ρ - 2 * δ) ^ 2) ≤ m) :
    (rstat φ hφ τ ρ δ m).IsReplicable univ (ENNReal.ofReal ρ) ∧
      (rstat φ hφ τ ρ δ m).IsEstimator univ (fun D => ∫ x, φ x ∂(D : Measure X)) τ
        (ENNReal.ofReal δ) :=
  ⟨isReplicable_rstat hφ hφ01 hτ hδ hρ hρδ hm, isEstimator_rstat hφ hφ01 hτ hδ hρ hρδ hm⟩

/-- **Replicable estimation of the bias of a coin.** Let $\tau, \delta, \rho$ be reals with
$0 < \tau$, $0 < \delta$ and $2\delta < \rho \le 1$, and
$m \ge 2 \log(2/\delta)/(\tau^2 (\rho - 2\delta)^2)$. A coin is a probability measure $D$ on
$\{\mathrm{true}, \mathrm{false}\}$, and a sample is $m$ flips of it. The algorithm rSTAT draws an
offset $\alpha_{\mathrm{off}}$ uniformly from $[0, \alpha]$, with
$\alpha = 2\tau/(\rho + 1 - 2\delta)$, cuts $[0, 1]$ at the points
$\alpha_{\mathrm{off}} + i\alpha$ for integers $i \ge 0$ into regions, the last of which contains
$1$, and returns the midpoint of the region that contains the fraction of flips that come up
$\mathrm{true}$. For every coin, two runs with the same offset return different values with
probability at most $\rho$, and the returned value lies within $\tau$ of the bias
$D(\{\mathrm{true}\})$ except with probability at most $\delta$.

Source: [R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*
(Algorithm 1 and Theorem 2.3, pp. 6–7)][impagliazzo2022reproducibility], applied to the
indicator of $\mathrm{true}$. -/
theorem isReplicable_and_isEstimator_rstat_coin {τ ρ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hρ : ρ ≤ 1) (hρδ : 2 * δ < ρ) {m : ℕ}
    (hm : 2 * Real.log (2 / δ) / (τ ^ 2 * (ρ - 2 * δ) ^ 2) ≤ m) :
    (rstat (fun b : Bool => if b then (1 : ℝ) else 0) (measurable_of_finite _) τ ρ δ
        m).IsReplicable univ (ENNReal.ofReal ρ) ∧
      (rstat (fun b : Bool => if b then (1 : ℝ) else 0) (measurable_of_finite _) τ ρ δ
        m).IsEstimator univ (fun D : ProbabilityMeasure Bool => (D : Measure Bool).real {true})
        τ (ENNReal.ofReal δ) := by
  have h01 : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp
  have hmean : (fun D : ProbabilityMeasure Bool =>
      ∫ b, (if b then (1 : ℝ) else 0) ∂(D : Measure Bool)) =
      fun D : ProbabilityMeasure Bool => (D : Measure Bool).real {true} := by
    funext D
    rw [integral_fintype .of_finite]
    simp
  have h := isReplicable_and_isEstimator_rstat (measurable_of_finite _) h01 hτ hδ hρ hρδ hm
  rw [hmean] at h
  exact h

end Cslib.MachineLearning.PACLearning.ReplicableMeanEstimation
