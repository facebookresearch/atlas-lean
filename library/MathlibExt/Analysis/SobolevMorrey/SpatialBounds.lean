/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.DyadicBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Uniform spatial bounds from inward box tests

For an input `u` one can use a different approximant `v` at each scale. The estimate
charges `‖u-v‖₂` and `h^k` times the mass of the pure derivatives of `v`. This also
covers the stationary estimate of order two by choosing `v = u`.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

noncomputable section

variable {n k : ℕ} {Ω : Set (E n)} {a b : Fin n → ℝ} {ρ : E n → ℝ} {x : E n}
  {K u : E n → ℝ} {H : Fin n → E n → ℝ} {h r R B : ℝ}

/-- At every scale `0 < h ≤ R` there is a square-integrable approximant `v` for which
`(eLpNorm (u - v) 2 (volume.restrict Ω)).toReal ≤ h² B` (infinity converts to zero).
Its square-integrable pure weak derivatives of order `k` have norm sum at most `h² B`
after multiplication by `h^k`. -/
@[expose] public def Approximable (Ω : Set (E n)) (k : ℕ) (R B : ℝ) (u : E n → ℝ) : Prop :=
  ∀ h ∈ Ioc 0 R, ∃ (v : E n → ℝ) (g : Fin n → E n → ℝ), MemLp v 2 (volume.restrict Ω) ∧
    (∀ i, MemLp (g i) 2 (volume.restrict Ω)) ∧ (∀ i, IsWeakDerivOn Ω (Pi.single i k) v (g i)) ∧
    (eLpNorm (u - v) 2 (volume.restrict Ω)).toReal ≤ h ^ 2 * B ∧ h ^ k * mass Ω g ≤ h ^ 2 * B

private lemma global_bound (hρ : ContDiff ℝ 1 ρ) (hΩ : Ω = {z | ρ z < 0})
    (hd : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0) (hb : Bornology.IsBounded Ω) (hr : 0 < R)
    (P : (E n → ℝ) → ℝ → Prop)
    (hloc : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) → ∃ (K : E n → ℝ) (M : ℝ),
      BoxTest a b K ∧ (∫ y, K y) = 1 ∧ 0 ≤ M ∧ ∀ u B, P u B →
      ∀ x r, Fits Ω x r (fun i => min (a i) (a i / 2)) (fun i => max (b i) (b i / 2)) →
        ∀ h ∈ Ioc 0 r, h ≤ R → h ≤ 1 →
          |avg Ω h K u x - avg Ω (h / 2) K u x| ≤ Real.sqrt h * (M * B)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u B, P u B → MemLp u 2 (volume.restrict Ω) →
      (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ B →
      ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C * B := by
  let Q (s : Set (E n)) := ∃ C : ℝ, 0 ≤ C ∧ ∀ u B, P u B → MemLp u 2 (volume.restrict Ω) →
    (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ B →
    ∀ᵐ x ∂(volume.restrict Ω), x ∈ s → |u x| ≤ C * B
  have hmeas : MeasurableSet Ω := by
    rw [hΩ]
    exact (isOpen_lt hρ.continuous continuous_const).measurableSet
  suffices hq : Q (closure Ω) by
    obtain ⟨C, hC, h⟩ := hq
    refine ⟨C, hC, fun u B hp hu hB => ?_⟩
    filter_upwards [ae_restrict_mem hmeas, h u B hp hu hB] with x hx hbound
    exact hbound (subset_closure hx)
  refine hb.isCompact_closure.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun _ _ _ _ _ => Eventually.of_forall fun x hx => hx.elim⟩
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, fun u B hp hu hB => (h u B hp hu hB).mono fun _ hx hmem => hx (hst hmem)⟩
  · rintro s t ⟨C, hC, hc⟩ ⟨D, hD, hd'⟩
    refine ⟨max C D, hC.trans (le_max_left ..), fun u B hp hu hB => ?_⟩
    have hb' : 0 ≤ B := ENNReal.toReal_nonneg.trans hB
    filter_upwards [hc u B hp hu hB, hd' u B hp hu hB] with y hy hz
    rintro (h | h)
    · exact (hy h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hb')
    · exact (hz h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hb')
  intro z hz
  obtain ⟨U, hU, r, hr', a, b, hab, hf⟩ := exists_inward_box hρ hΩ hd hz
  obtain ⟨K, M, hK, hm, hM, ht⟩ := hloc a b hab
  let t := min r (min R 1)
  have ht0 : 0 < t := lt_min hr' (lt_min hr one_pos)
  have ht1 : t ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  let L := (eLpNorm K 2 volume).toReal / Real.sqrt (t ^ n)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨U, nhdsWithin_le_nhds hU, L + 4 * M, by positivity, fun u B hp hu hB => ?_⟩
  have hB' : 0 ≤ B := ENNReal.toReal_nonneg.trans hB
  filter_upwards [ae_restrict_mem hmeas, ae_tendsto_avg hmeas hu hK.1.continuous hK.2.1 hm]
    with x hx hlim
  intro hxU
  have h0 : |avg Ω t K u x| ≤ L * B := by
    refine (abs_avg_le hK.1.continuous hK.2.1 ht0 hu x).trans ?_
    rw [mul_div_assoc, mul_comm L]
    exact mul_le_mul_of_nonneg_right hB hL
  have hstep (h : ℝ) (hh : h ∈ Ioc 0 t) := ht u B hp x r (hf x ⟨hxU, hx⟩) h
    ⟨hh.1, hh.2.trans (min_le_left ..)⟩ (hh.2.trans ((min_le_right ..).trans (min_le_left ..)))
    (hh.2.trans ht1)
  exact (limit_bound ⟨ht0, ht1⟩ (mul_nonneg hM hB') h0 hstep hlim).trans_eq (by ring)

private lemma approx_increment (hn : n ≤ 3) (hK : BoxTest a b K)
    (hH : ∀ i, BoxTest (fun l => min (a l) (a l / 2)) (fun l => max (b l) (b l / 2)) (H i))
    (he : ∀ w, delta K w = ∑ i, mixedDeriv (Pi.single i k) (H i) w)
    (hu : MemLp u 2 (volume.restrict Ω)) (hB : 0 ≤ B) (ha : Approximable Ω k R B u)
    (hf : Fits Ω x r (fun l => min (a l) (a l / 2)) (fun l => max (b l) (b l / 2)))
    (hh : h ∈ Ioc 0 r) (ht : h ≤ R) (h1 : h ≤ 1) :
    |avg Ω h K u x - avg Ω (h / 2) K u x| ≤
      Real.sqrt h * (((eLpNorm (delta K) 2 volume).toReal + mass Set.univ H) * B) := by
  obtain ⟨v, g, hv, hg, hd, he1, he2⟩ := ha h ⟨hh.1, ht⟩
  have hh' := hh.1
  have hscale := scale_le hn (show h ∈ Ioc 0 1 from ⟨hh', h1⟩)
  have hs : Continuous (delta K) := hK.1.continuous.sub
    (continuous_const.mul (hK.1.continuous.comp (show Continuous (fun y : E n => (2 : ℝ) • y)
      by fun_prop)))
  have hc : HasCompactSupport (delta K) :=
    hK.2.1.sub (hK.2.1.comp_smul (two_ne_zero : (2 : ℝ) ≠ 0)).mul_left
  let D := (eLpNorm (delta K) 2 volume).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hL := mass_nonneg Set.univ H
  have h0 : |avg Ω h (delta K) (u - v) x| ≤ Real.sqrt h * (D * B) := by
    calc
      _ ≤ _ := abs_avg_le hs hc hh' (hu.sub hv) x
      _ ≤ h ^ 2 * B * D / Real.sqrt (h ^ n) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hD) (Real.sqrt_nonneg _)
      _ = h ^ 2 / Real.sqrt (h ^ n) * (D * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (mul_nonneg hD hB)
  have h2 : |avg Ω h (delta K) v x| ≤ Real.sqrt h * (mass Set.univ H * B) := by
    rw [avg_delta hK.1.continuous hK.2.1 hh' hv]
    calc
      _ ≤ _ := increment hK hH hf hh hv hg hd he
      _ = h ^ k * mass Ω g * mass Set.univ H / Real.sqrt (h ^ n) := by ring
      _ ≤ h ^ 2 * B * mass Set.univ H / Real.sqrt (h ^ n) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he2 hL) (Real.sqrt_nonneg _)
      _ = h ^ 2 / Real.sqrt (h ^ n) * (mass Set.univ H * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (mul_nonneg hL hB)
  rw [avg_sub hs hc hh' hu hv] at h0
  rw [← avg_delta hK.1.continuous hK.2.1 hh' hu]
  refine le_trans (b := |avg Ω h (delta K) u x - avg Ω h (delta K) v x| +
    |avg Ω h (delta K) v x|) ?_ ((add_le_add h0 h2).trans_eq (by unfold D; ring))
  simpa only [sub_zero] using abs_sub_le (avg Ω h (delta K) u x) (avg Ω h (delta K) v x) 0

/-- In dimension at most three on a bounded negative sublevel set of a `C¹` function with
nonvanishing derivative on its zero set, fix `R > 0` and an order `k > 0`. Every `u` in
`L²(Ω)` of norm at most `B` satisfying `Approximable Ω k R B u` is bounded almost everywhere
by `C B` for a common nonnegative `C`. -/
public theorem approx_bound (hn : n ≤ 3) (hρ : ContDiff ℝ 1 ρ) (hΩ : Ω = {z | ρ z < 0})
    (hd : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0) (hb : Bornology.IsBounded Ω) (hr : 0 < R)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u B, MemLp u 2 (volume.restrict Ω) →
      (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ B → Approximable Ω k R B u →
      ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C * B := by
  let P (u : E n → ℝ) (B : ℝ) := MemLp u 2 (volume.restrict Ω) ∧ 0 ≤ B ∧ Approximable Ω k R B u
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u B, P u B → MemLp u 2 (volume.restrict Ω) →
      (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ B →
      ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ C * B by
    obtain ⟨C, hC, hh⟩ := h
    exact ⟨C, hC, fun u B hu hB ha => hh u B ⟨hu, ENNReal.toReal_nonneg.trans hB, ha⟩ hu hB⟩
  refine global_bound hρ hΩ hd hb hr P fun a b hab => ?_
  obtain ⟨K, H, hK, hm, hH, he, _⟩ := exists_kernel hab k hk
  exact ⟨K, _, hK, hm, add_nonneg ENNReal.toReal_nonneg (mass_nonneg Set.univ H),
    fun u B hp _ _ hf _ hh ht h1 => approx_increment hn hK hH he hp.1 hp.2.1 hp.2.2 hf hh ht h1⟩

/-- In dimension at most three on a bounded negative sublevel set of a `C¹` function with
nonvanishing derivative on its zero set, fix a coordinate `j`. If `u`, its weak partial `v`
in that direction and its pure weak fourth derivatives `g i` are square-integrable on `Ω`,
then `|v|` is bounded almost everywhere by a common nonnegative constant times the sum of
the `L²` norms of `v` and the `g i`. -/
public theorem partial_bound (hn : n ≤ 3) (hρ : ContDiff ℝ 1 ρ) (hΩ : Ω = {z | ρ z < 0})
    (hd : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0) (hb : Bornology.IsBounded Ω) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : E n → ℝ) (g : Fin n → E n → ℝ),
      MemLp u 2 (volume.restrict Ω) → MemLp v 2 (volume.restrict Ω) →
      IsWeakPartialDerivOn Ω j u v → (∀ i, MemLp (g i) 2 (volume.restrict Ω)) →
      (∀ i, IsWeakDerivOn Ω (Pi.single i 4) u (g i)) →
      ∀ᵐ x ∂(volume.restrict Ω),
        |v x| ≤ C * ((eLpNorm v 2 (volume.restrict Ω)).toReal + mass Ω g) := by
  let P (v : E n → ℝ) (B : ℝ) := ∃ (u : E n → ℝ) (g : Fin n → E n → ℝ),
    MemLp u 2 (volume.restrict Ω) ∧ MemLp v 2 (volume.restrict Ω) ∧
    IsWeakPartialDerivOn Ω j u v ∧ (∀ i, MemLp (g i) 2 (volume.restrict Ω)) ∧
    (∀ i, IsWeakDerivOn Ω (Pi.single i 4) u (g i)) ∧ mass Ω g ≤ B
  have hloc (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
      ∃ (K : E n → ℝ) (M : ℝ), BoxTest a b K ∧ (∫ y, K y) = 1 ∧ 0 ≤ M ∧ ∀ v B, P v B →
        ∀ x r, Fits Ω x r (fun i => min (a i) (a i / 2)) (fun i => max (b i) (b i / 2)) →
          ∀ h ∈ Ioc 0 r, h ≤ 1 → h ≤ 1 →
            |avg Ω h K v x - avg Ω (h / 2) K v x| ≤ Real.sqrt h * (M * B) := by
    obtain ⟨K, H, hK, hm, hH, _, he⟩ := exists_kernel hab 4 (by decide)
    let M := mass Set.univ (fun i => partialDeriv j (H i))
    have hM : 0 ≤ M := mass_nonneg ..
    refine ⟨K, M, hK, hm, hM, ?_⟩
    rintro v B ⟨u, g, hu, hv, hj, hg, hg', hB⟩ x r hf h hh _ h1
    have h0 := hh.1
    have hmg := mass_nonneg Ω g
    calc
      _ ≤ _ := gradient_increment (k := 3) hK hH hf hh hu hg hg' j hv hj (he j)
      _ = h ^ 2 / Real.sqrt (h ^ n) * (M * (h * mass Ω g)) := by unfold M; ring
      _ ≤ _ := mul_le_mul (scale_le hn ⟨h0, h1⟩)
        (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hmg h1).trans hB) hM)
        (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨C, hC, hc⟩ := global_bound hρ hΩ hd hb one_pos P hloc
  refine ⟨C, hC, fun u v g hu hv hj hg hg' => ?_⟩
  exact hc v _ ⟨u, g, hu, hv, hj, hg, hg', le_add_of_nonneg_left ENNReal.toReal_nonneg⟩ hv
    (le_add_of_nonneg_right (mass_nonneg Ω g))

end

end MathlibExt.Analysis.BoxKernel
