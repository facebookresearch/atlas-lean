/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.StarHullSubRoot
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unique positive fixed point of a sub-root function

Let $\psi : [0, \infty) \to [0, \infty)$ be a sub-root function (`IsSubRoot`): nondecreasing,
with $r \mapsto \psi(r)/\sqrt{r}$ nonincreasing on $(0, \infty)$. For $0 < r \le s$ the two
conditions give

$$
\psi(r) \le \psi(s) \le \sqrt{s/r}\,\psi(r).
$$

* $\psi$ is continuous on $(0, \infty)$ (`IsSubRoot.continuousOn`). It need not be continuous at
  $0$: the function equal to $0$ at $0$ and to $1$ elsewhere is sub-root
  (`exists_isSubRoot_not_continuousAt_zero`).
* If $\psi(r_0) > 0$ for some $r_0 > 0$, there is a unique $r^* > 0$ with $\psi(r^*) = r^*$
  (`IsSubRoot.existsUnique_fixedPoint`).
* For a positive fixed point $r^*$ and every $r > 0$, $\psi(r) \le r$ if and only if $r^* \le r$
  (`IsSubRoot.le_iff`).

The fixed point comes from the intermediate value theorem for $\psi(r) - r$, which is
nonnegative for small $r$, since $\psi(r) \ge \psi(r_0)\sqrt{r/r_0}$ for $r \le r_0$, and
nonpositive for large $r$. Uniqueness and the third item follow from the ratio inequality.

## References

* P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, The Annals of
  Statistics 33(4) (2005).
-/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {ψ : ℝ≥0 → ℝ≥0}

-- The ratio inequality `ψ(s) √r ≤ ψ(r) √s` for `0 < r ≤ s`.
private theorem IsSubRoot.mul_sqrt_le (hψ : IsSubRoot ψ) {r s : ℝ≥0} (hr : 0 < r)
    (hrs : r ≤ s) : (ψ s : ℝ) * Real.sqrt r ≤ ψ r * Real.sqrt s := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have h := hψ.2 (mem_Ioi.2 hr) (mem_Ioi.2 hs) hrs
  simp only at h
  rwa [div_le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hs))
    (Real.sqrt_pos.2 (by exact_mod_cast hr))] at h

/-- **A sub-root function $\psi : [0, \infty) \to [0, \infty)$ is continuous on $(0, \infty)$.**
The source states continuity on $[0, \infty)$; this is false at $0$, where the
function equal to $0$ at $0$ and to $1$ on $(0, \infty)$ is a sub-root counterexample, so the
statement is restricted to $(0, \infty)$, which is where the fixed point is sought.

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem IsSubRoot.continuousOn (hψ : IsSubRoot ψ) : ContinuousOn ψ (Ioi 0) := by
  intro r hr
  rw [mem_Ioi] at hr
  refine (ContinuousAt.continuousWithinAt ?_)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hrR
  rw [ContinuousAt, ← NNReal.tendsto_coe]
  set L : ℝ≥0 → ℝ := fun s ↦ min 1 (Real.sqrt s / Real.sqrt r) * ψ r with hL
  set U : ℝ≥0 → ℝ := fun s ↦ max 1 (Real.sqrt s / Real.sqrt r) * ψ r with hU
  have hcL : Continuous L := by
    have : Continuous fun s : ℝ≥0 ↦ Real.sqrt s := Real.continuous_sqrt.comp NNReal.continuous_coe
    fun_prop
  have hcU : Continuous U := by
    have : Continuous fun s : ℝ≥0 ↦ Real.sqrt s := Real.continuous_sqrt.comp NNReal.continuous_coe
    fun_prop
  have hLr : L r = ψ r := by simp [hL, div_self hsr.ne']
  have hUr : U r = ψ r := by simp [hU, div_self hsr.ne']
  have hψr : (0 : ℝ) ≤ ψ r := (ψ r).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hLr ▸ hcL.tendsto r) (hUr ▸ hcU.tendsto r)
    ?_ ?_
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [mem_Ioi] at hs
    rcases le_total s r with hsr' | hrs
    · have h := hψ.mul_sqrt_le hs hsr'
      have : Real.sqrt s / Real.sqrt r * ψ r ≤ ψ s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hsr]
        linarith
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hψr).trans this
    · have h : (ψ r : ℝ) ≤ ψ s := by exact_mod_cast hψ.1 hrs
      exact (mul_le_of_le_one_left hψr (min_le_left _ _)).trans h
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [mem_Ioi] at hs
    rcases le_total s r with hsr' | hrs
    · have h : (ψ s : ℝ) ≤ ψ r := by exact_mod_cast hψ.1 hsr'
      exact h.trans (le_mul_of_one_le_left hψr (le_max_left _ _))
    · have h := hψ.mul_sqrt_le hr hrs
      have : (ψ s : ℝ) ≤ Real.sqrt s / Real.sqrt r * ψ r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsr]
        linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hψr)

/-- **A sub-root function can be discontinuous at $0$: the function equal to $0$ at $0$ and to
$1$ on $(0, \infty)$ is sub-root, positive at some positive point, and not continuous at $0$.**

Source: derived here. -/
theorem exists_isSubRoot_not_continuousAt_zero :
    ∃ ψ : ℝ≥0 → ℝ≥0, IsSubRoot ψ ∧ (∃ r₀, 0 < r₀ ∧ 0 < ψ r₀) ∧ ¬ ContinuousAt ψ 0 := by
  set ψ : ℝ≥0 → ℝ≥0 := fun r ↦ if r = 0 then 0 else 1 with hψ
  refine ⟨ψ, ⟨fun a b hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩, ⟨1, one_pos, by simp [hψ]⟩, fun h ↦ ?_⟩
  · by_cases ha : a = 0
    · simp [hψ, ha]
    · have hb : b ≠ 0 := fun hb ↦ ha (le_antisymm (hb ▸ hab) zero_le)
      simp [hψ, ha, hb]
  · rw [mem_Ioi] at ha hb
    simp only [hψ, ha.ne', hb.ne', ite_false, NNReal.coe_one]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast ha))
      (Real.sqrt_le_sqrt (by exact_mod_cast hab))
  · have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using h0
    have h1 := (h.tendsto.comp hseq)
    have hconst : (ψ ∘ fun k : ℕ ↦ ((k : ℝ≥0) + 1)⁻¹) = fun _ ↦ 1 := by
      funext k
      simp [hψ]
    rw [hconst] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    simp [hψ] at this

/-- **A sub-root function $\psi : [0, \infty) \to [0, \infty)$ with $\psi(r_0) > 0$ for some
$r_0 > 0$ has a unique positive fixed point: there is exactly one $r^* > 0$ with
$\psi(r^*) = r^*$.**

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem IsSubRoot.existsUnique_fixedPoint (hψ : IsSubRoot ψ)
    (h₀ : ∃ r₀, 0 < r₀ ∧ 0 < ψ r₀) : ∃! r, 0 < r ∧ ψ r = r := by
  obtain ⟨r₀, hr₀, hψ₀⟩ := h₀
  set c : ℝ≥0 := ψ r₀ with hc
  set q : ℝ≥0 := c ^ 2 / r₀ with hq
  have hq0 : 0 < q := by positivity
  have hr₀R : (0 : ℝ) < r₀ := by exact_mod_cast hr₀
  have hcR : (0 : ℝ) < c := by exact_mod_cast hψ₀
  have hqR : (q : ℝ) = (c : ℝ) ^ 2 / r₀ := by simp [hq]
  set a : ℝ≥0 := min r₀ q with ha
  set b : ℝ≥0 := max r₀ q with hb
  have ha0 : 0 < a := lt_min hr₀ hq0
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  -- `ψ(a) ≥ a` and `ψ(b) ≤ b`.
  have hfa : (a : ℝ) ≤ ψ a := by
    have h := hψ.mul_sqrt_le ha0 (min_le_left _ _)
    have haq : (a : ℝ) ≤ q := by exact_mod_cast min_le_right _ _
    have ha0R : (0 : ℝ) < a := by exact_mod_cast ha0
    have hs := Real.sq_sqrt ha0R.le
    have hs0 := Real.sq_sqrt hr₀R.le
    have hsa := Real.sqrt_pos.2 ha0R
    have hsr := Real.sqrt_pos.2 hr₀R
    -- `√a ≤ c / √r₀`
    have hkey : Real.sqrt a * Real.sqrt r₀ ≤ c := by
      have : Real.sqrt a * Real.sqrt r₀ = Real.sqrt (a * r₀) := (Real.sqrt_mul ha0R.le _).symm
      rw [this, Real.sqrt_le_left hcR.le]
      calc (a : ℝ) * r₀ ≤ q * r₀ := by gcongr
        _ = c ^ 2 := by rw [hqR]; field_simp
    nlinarith
  have hfb : (ψ b : ℝ) ≤ b := by
    have h := hψ.mul_sqrt_le (s := b) hr₀ (le_max_left r₀ q)
    have hbq : (q : ℝ) ≤ b := by exact_mod_cast le_max_right _ _
    have hb0R : (0 : ℝ) < b := by exact_mod_cast hb0
    have hs := Real.sq_sqrt hb0R.le
    have hsb := Real.sqrt_pos.2 hb0R
    have hsr := Real.sqrt_pos.2 hr₀R
    have hkey : (c : ℝ) ≤ Real.sqrt b * Real.sqrt r₀ := by
      have : Real.sqrt b * Real.sqrt r₀ = Real.sqrt (b * r₀) := (Real.sqrt_mul hb0R.le _).symm
      rw [this, Real.le_sqrt hcR.le (by positivity)]
      calc (c : ℝ) ^ 2 = q * r₀ := by rw [hqR]; field_simp
        _ ≤ b * r₀ := by gcongr
    have h' : (ψ b : ℝ) * Real.sqrt r₀ ≤ Real.sqrt b * Real.sqrt r₀ * Real.sqrt b := by
      nlinarith
    have h'' : (ψ b : ℝ) ≤ Real.sqrt b * Real.sqrt b :=
      le_of_mul_le_mul_right
        (show (ψ b : ℝ) * Real.sqrt r₀ ≤ Real.sqrt b * Real.sqrt b * Real.sqrt r₀ by linarith)
        hsr
    nlinarith [Real.mul_self_sqrt hb0R.le]
  -- The intermediate value theorem for `ψ(r) - r` on `[a, b]`.
  have hcont : ContinuousOn (fun r : ℝ≥0 ↦ (ψ r : ℝ) - r) (Icc a b) := by
    have h1 : ContinuousOn (fun r ↦ (ψ r : ℝ)) (Icc a b) :=
      NNReal.continuous_coe.comp_continuousOn (hψ.continuousOn.mono fun r hr ↦
        mem_Ioi.2 (lt_of_lt_of_le ha0 hr.1))
    exact h1.sub NNReal.continuous_coe.continuousOn
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hab hcont
    ⟨show (ψ b : ℝ) - b ≤ 0 by linarith, show (0 : ℝ) ≤ ψ a - a by linarith⟩
  have hr0' : (ψ r : ℝ) - r = 0 := hr0
  have hrpos : 0 < r := lt_of_lt_of_le ha0 hr.1
  refine ⟨r, ⟨hrpos, ?_⟩, fun s ⟨hs, hfs⟩ ↦ ?_⟩
  · exact_mod_cast (sub_eq_zero.1 hr0')
  · have hfr : ψ r = r := by exact_mod_cast (sub_eq_zero.1 hr0')
    -- Two positive fixed points `u ≤ v` satisfy `v √u ≤ u √v`, so `v ≤ u`.
    have key : ∀ u v : ℝ≥0, 0 < u → u ≤ v → ψ u = u → ψ v = v → v ≤ u := by
      intro u v hu huv hfu hfv
      have h := hψ.mul_sqrt_le hu huv
      rw [hfu, hfv] at h
      have huR : (0 : ℝ) < u := by exact_mod_cast hu
      have hvR : (0 : ℝ) < v := by exact_mod_cast lt_of_lt_of_le hu huv
      have hsu := Real.sqrt_pos.2 huR
      have hsv := Real.sqrt_pos.2 hvR
      have hu2 := Real.mul_self_sqrt huR.le
      have hv2 := Real.mul_self_sqrt hvR.le
      have hle : Real.sqrt v ≤ Real.sqrt u := by
        by_contra hlt
        rw [not_le] at hlt
        nlinarith [mul_pos hsu hsv]
      exact_mod_cast (Real.sqrt_le_sqrt_iff huR.le).1 hle
    rcases le_total s r with hsr | hrs
    · exact le_antisymm hsr (key s r hs hsr hfs hfr)
    · exact le_antisymm (key r s hrpos hrs hfr hfs) hrs

/-- **For a sub-root function $\psi : [0, \infty) \to [0, \infty)$ with a positive fixed point
$r^*$, every $r > 0$ satisfies $\psi(r) \le r$ if and only if $r^* \le r$.**

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, The Annals of Statistics 33(4) (2005). -/
theorem IsSubRoot.le_iff (hψ : IsSubRoot ψ) {r₀ : ℝ≥0} (hr₀ : 0 < r₀) (hfix : ψ r₀ = r₀)
    {r : ℝ≥0} (hr : 0 < r) : ψ r ≤ r ↔ r₀ ≤ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₀R : (0 : ℝ) < r₀ := by exact_mod_cast hr₀
  have hsr := Real.sqrt_pos.2 hrR
  have hs0 := Real.sqrt_pos.2 hr₀R
  have hr2 := Real.mul_self_sqrt hrR.le
  have h02 := Real.mul_self_sqrt hr₀R.le
  constructor
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have h := hψ.mul_sqrt_le hr hlt.le
    rw [hfix] at h
    have hleR : (ψ r : ℝ) ≤ r := by exact_mod_cast hle
    have hltR : (r : ℝ) < r₀ := by exact_mod_cast hlt
    have hsq : Real.sqrt r < Real.sqrt r₀ := Real.sqrt_lt_sqrt hrR.le hltR
    nlinarith [mul_pos hsr hs0, mul_le_mul_of_nonneg_right hleR hs0.le]
  · intro hle
    have h := hψ.mul_sqrt_le hr₀ hle
    rw [hfix] at h
    have hsq : Real.sqrt r₀ ≤ Real.sqrt r := Real.sqrt_le_sqrt (by exact_mod_cast hle)
    have h1 : (ψ r : ℝ) * Real.sqrt r₀ ≤ Real.sqrt r₀ * Real.sqrt r * Real.sqrt r₀ := by
      nlinarith
    have h2 : (ψ r : ℝ) ≤ Real.sqrt r₀ * Real.sqrt r :=
      le_of_mul_le_mul_right (by linarith) hs0
    have h3 : (ψ r : ℝ) ≤ r := by nlinarith
    exact_mod_cast h3

end CSLibExt.MachineLearning.GeneralizationBounds
