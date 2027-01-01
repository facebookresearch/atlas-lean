/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.FieldTheory.Hilbertian.SeparableModel
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.List.Sort
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Order.Compact

/-!
# Continuous branches of simple real roots

If all real roots of `H(c, ·)` are simple for `c > T`, then far enough out the number of real roots
is constant and the `i`-th real root, in increasing order, depends continuously on `c`: simple roots
persist by the intermediate value theorem, and no other root can appear once the count is constant.
-/

open Polynomial Filter Topology

namespace MathlibExt.Hilbertian.Internal

/- The real roots of the specialization `H(c, ·)`, in increasing order. -/
noncomputable def sortedRoots (H : Polynomial (Polynomial ℝ)) (c : ℝ) : List ℝ :=
  (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset.sort

/- Membership in the sorted real roots. -/
theorem mem_sortedRoots {H : Polynomial (Polynomial ℝ)} {c y : ℝ} :
    y ∈ sortedRoots H c ↔ y ∈ Polynomial.roots (H.map (Polynomial.evalRingHom c)) := by
  rw [sortedRoots, Finset.mem_sort, Multiset.mem_toFinset]

private lemma continuous_eval_param (H : Polynomial (Polynomial ℝ)) (y : ℝ) :
    Continuous fun c ↦ (H.map (Polynomial.evalRingHom c)).eval y := by
  simp_rw [eval_bivariate_sum]
  exact continuous_finsetSum _ fun i _ ↦ (H.coeff i).continuous.mul continuous_const

/- **Persistence of a simple root** (intermediate value theorem). Near a simple real root `y₀` of
`H(c₀, ·)`, every `H(c, ·)` with `c` close to `c₀` has a real root within `η` of `y₀`. -/
theorem eventually_exists_root_near (H : Polynomial (Polynomial ℝ)) {c₀ y₀ : ℝ}
    (hroot : (H.map (Polynomial.evalRingHom c₀)).IsRoot y₀)
    (hd : (H.derivative.map (Polynomial.evalRingHom c₀)).eval y₀ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝 c₀, ∃ y, |y - y₀| < η ∧ (H.map (Polynomial.evalRingHom c)).IsRoot y := by
  set p := H.map (Polynomial.evalRingHom c₀) with hp
  have hd' : p.derivative.eval y₀ ≠ 0 := by
    rw [hp, Polynomial.derivative_map]
    exact hd
  set d := p.derivative.eval y₀ with hd_def
  have hslope := (p.hasDerivAt y₀).tendsto_slope_zero
  have h0 : p.eval y₀ = 0 := hroot
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < d * (t⁻¹ * p.eval (y₀ + t)) := by
    have hlim := hslope.const_mul d
    have hpos : 0 < d * d := mul_self_pos.mpr hd'
    filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with t ht
    simpa [h0, smul_eq_mul] using ht
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set t₁ := min (δ / 2) (η / 2) with ht₁_def
  have ht1 : 0 < t₁ := lt_min (half_pos hδ) (half_pos hη)
  have ht1δ : t₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht1η : t₁ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
  have hR1 : 0 < d * (t₁⁻¹ * p.eval (y₀ + t₁)) :=
    hδP (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1]; exact ht1δ)
      (Set.mem_compl_singleton_iff.mpr (ne_of_gt ht1))
  have hL1 : 0 < d * ((-t₁)⁻¹ * p.eval (y₀ + -t₁)) :=
    hδP (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht1]; exact ht1δ)
      (Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (ne_of_gt ht1)))
  have hprod : p.eval (y₀ + t₁) * p.eval (y₀ - t₁) < 0 := by
    rw [show y₀ + -t₁ = y₀ - t₁ by ring, inv_neg] at hL1
    have hm := mul_pos hR1 hL1
    have hdu : 0 < (d * t₁⁻¹) ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have : 0 ≤ (d * t₁⁻¹) ^ 2 * (p.eval (y₀ + t₁) * p.eval (y₀ - t₁)) :=
      mul_nonneg hdu.le hge
    nlinarith
  have hcont := ((continuous_eval_param H (y₀ + t₁)).mul (continuous_eval_param H (y₀ - t₁)))
  have hev2 : ∀ᶠ c in 𝓝 c₀, (H.map (Polynomial.evalRingHom c)).eval (y₀ + t₁) *
      (H.map (Polynomial.evalRingHom c)).eval (y₀ - t₁) < 0 :=
    hcont.continuousAt.eventually (gt_mem_nhds hprod)
  filter_upwards [hev2] with c hc
  have hab : y₀ - t₁ ≤ y₀ + t₁ := by linarith
  have hcon : ContinuousOn (fun y ↦ (H.map (Polynomial.evalRingHom c)).eval y)
      (Set.Icc (y₀ - t₁) (y₀ + t₁)) := (Polynomial.continuous _).continuousOn
  rcases lt_or_gt_of_ne (show (H.map (Polynomial.evalRingHom c)).eval (y₀ - t₁) ≠ 0 by
      intro h; rw [h, mul_zero] at hc; exact lt_irrefl 0 hc) with hneg | hpos
  · have hposR : 0 < (H.map (Polynomial.evalRingHom c)).eval (y₀ + t₁) := by
      by_contra h; push Not at h; nlinarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hab hcon ⟨hneg.le, hposR.le⟩
    exact ⟨y, by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2], hy0⟩
  · have hnegR : (H.map (Polynomial.evalRingHom c)).eval (y₀ + t₁) < 0 := by
      by_contra h; push Not at h; nlinarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hab hcon ⟨hnegR.le, hpos.le⟩
    exact ⟨y, by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2], hy0⟩

/- A finset of `s` reals containing a strictly increasing family of `s` reals sorts to it. -/
private lemma sort_eq_ofFn_of_strictMono {F : Finset ℝ} {s : ℕ} (hF : F.card = s)
    (z : Fin s → ℝ) (hz : StrictMono z) (hmem : ∀ j, z j ∈ F) : F.sort = List.ofFn z := by
  classical
  have himg : Finset.image z Finset.univ = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact hmem j
    · rw [hF, Finset.card_image_of_injective _ hz.injective, Finset.card_univ, Fintype.card_fin]
  refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort F) (List.sortedLT_ofFn_iff.mpr hz)
    fun a ↦ ?_
  rw [Finset.mem_sort, List.mem_ofFn, ← himg]
  simp

/- **A uniform bound for the roots near a parameter** (Cauchy bound). If the leading coefficient
of `H` does not vanish at `c₀`, the real roots of `H(c, ·)` are uniformly bounded for `c` near
`c₀`. -/
theorem exists_eventually_roots_bounded (H : Polynomial (Polynomial ℝ)) {c₀ : ℝ}
    (hlead : H.leadingCoeff.eval c₀ ≠ 0) :
    ∃ B : ℝ, ∀ᶠ c in 𝓝 c₀, ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y → |y| ≤ B := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, H.natDegree = n := ⟨_, rfl⟩
  set a₀ := H.leadingCoeff.eval c₀ with ha₀
  set S := ∑ i ∈ Finset.range n, (|(H.coeff i).eval c₀| + 1) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by positivity
  have ha₀pos : 0 < |a₀| / 2 := half_pos (abs_pos.mpr hlead)
  refine ⟨S / (|a₀| / 2) + 1, ?_⟩
  have hlc : ∀ᶠ c in 𝓝 c₀, |a₀| / 2 < |H.leadingCoeff.eval c| :=
    (H.leadingCoeff.continuous.abs.continuousAt).eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr hlead)))
  have hco : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range n,
      |(H.coeff i).eval c| < |(H.coeff i).eval c₀| + 1 :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦
      ((H.coeff i).continuous.abs.continuousAt).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hlc, hco] with c hc1 hc2
  intro y hy
  have hlcne : H.leadingCoeff.eval c ≠ 0 := by
    intro h
    rw [h, abs_zero] at hc1
    linarith
  have hp_lead : (H.map (Polynomial.evalRingHom c)).leadingCoeff = H.leadingCoeff.eval c :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlcne
  have hp_deg : (H.map (Polynomial.evalRingHom c)).natDegree = n :=
    (Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlcne).trans hn
  have hp0 : H.map (Polynomial.evalRingHom c) ≠ 0 := fun h ↦
    hlcne (by rw [← hp_lead, h, Polynomial.leadingCoeff_zero])
  have hbound := Polynomial.IsRoot.norm_lt_cauchyBound hp0 hy
  have hb' : |y| < (Polynomial.cauchyBound (H.map (Polynomial.evalRingHom c)) : ℝ) := by
    have := NNReal.coe_lt_coe.mpr hbound
    rwa [coe_nnNorm, Real.norm_eq_abs] at this
  have hsup : (((Finset.range (H.map (Polynomial.evalRingHom c)).natDegree).sup
      fun i ↦ ‖(H.map (Polynomial.evalRingHom c)).coeff i‖₊ : NNReal) : ℝ) ≤ S := by
    rw [hp_deg]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simpa using hS0
    · obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup (Finset.range n)
        (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hpos))
        (fun i ↦ ‖(H.map (Polynomial.evalRingHom c)).coeff i‖₊)
      rw [hieq, coe_nnNorm, Real.norm_eq_abs, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      calc |(H.coeff i).eval c| ≤ |(H.coeff i).eval c₀| + 1 := (hc2 i hi).le
        _ ≤ S := Finset.single_le_sum (f := fun i ↦ |(H.coeff i).eval c₀| + 1)
            (fun j _ ↦ by positivity) hi
  have hcb : (Polynomial.cauchyBound (H.map (Polynomial.evalRingHom c)) : ℝ) ≤
      S / (|a₀| / 2) + 1 := by
    unfold Polynomial.cauchyBound
    rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm, hp_lead, Real.norm_eq_abs]
    gcongr ?_ + 1
    exact div_le_div₀ hS0 hsup ha₀pos hc1.le
  linarith

/- **Roots of nearby specializations are near roots** (Cauchy bound and compactness). If the
leading coefficient of `H` does not vanish at `c₀`, every real root of `H(c, ·)` for `c` near `c₀`
lies within `η` of a real root of `H(c₀, ·)`: the roots are uniformly bounded near `c₀`, and on the
compact part of the bounding interval away from the roots of `H(c₀, ·)` the specialization
`H(c₀, ·)` is bounded away from zero, uniformly approximated by `H(c, ·)`. -/
theorem eventually_roots_near_roots (H : Polynomial (Polynomial ℝ)) {c₀ : ℝ}
    (hlead : H.leadingCoeff.eval c₀ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝 c₀, ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      ∃ y₀ : ℝ, (H.map (Polynomial.evalRingHom c₀)).IsRoot y₀ ∧ |y - y₀| < η := by
  classical
  obtain ⟨B, hB⟩ := exists_eventually_roots_bounded H hlead
  let K : Set ℝ := Set.Icc (-B) B ∩ {y | ∀ y₀, (H.map (Polynomial.evalRingHom c₀)).IsRoot y₀ →
    η ≤ |y - y₀|}
  have hKc : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    have : {y : ℝ | ∀ y₀, (H.map (Polynomial.evalRingHom c₀)).IsRoot y₀ → η ≤ |y - y₀|} =
        ⋂ y₀ ∈ {y₀ | (H.map (Polynomial.evalRingHom c₀)).IsRoot y₀}, {y | η ≤ |y - y₀|} := by
      ext y
      simp
    rw [this]
    exact isClosed_biInter fun y₀ _ ↦ isClosed_le continuous_const
      ((continuous_id.sub continuous_const).abs)
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · filter_upwards [hB] with c hc
    intro y hy
    by_contra hno
    push Not at hno
    have hyK : y ∈ K := ⟨abs_le.mp (hc y hy), fun y₀ hy₀ ↦ hno y₀ hy₀⟩
    rw [hKe] at hyK
    exact hyK
  obtain ⟨ymin, hyminK, hmin⟩ := hKc.exists_isMinOn hKne
    ((Polynomial.continuous (H.map (Polynomial.evalRingHom c₀))).abs.continuousOn)
  set m := |(H.map (Polynomial.evalRingHom c₀)).eval ymin| with hm
  have hmpos : 0 < m := by
    rw [hm, abs_pos]
    intro h0
    have := hyminK.2 ymin h0
    rw [sub_self, abs_zero] at this
    linarith
  -- uniform approximation on [-B, B]
  set D := H.natDegree with hD
  have happrox : ∀ᶠ c in 𝓝 c₀, ∑ i ∈ Finset.range (D + 1),
      |(H.coeff i).eval c - (H.coeff i).eval c₀| * |B| ^ i < m := by
    have hcont : Continuous fun c ↦ ∑ i ∈ Finset.range (D + 1),
        |(H.coeff i).eval c - (H.coeff i).eval c₀| * |B| ^ i :=
      continuous_finsetSum _ fun i _ ↦
        (((H.coeff i).continuous.sub continuous_const).abs).mul continuous_const
    have h0 : (fun c ↦ ∑ i ∈ Finset.range (D + 1),
        |(H.coeff i).eval c - (H.coeff i).eval c₀| * |B| ^ i) c₀ = 0 := by
      simp
    exact hcont.continuousAt.eventually (gt_mem_nhds (by rw [h0]; exact hmpos))
  filter_upwards [hB, happrox] with c hc hca
  intro y hy
  by_contra hno
  push Not at hno
  have hyB := hc y hy
  have hyK : y ∈ K := ⟨abs_le.mp hyB, fun y₀ hy₀ ↦ hno y₀ hy₀⟩
  have h1 : m ≤ |(H.map (Polynomial.evalRingHom c₀)).eval y| := hmin hyK
  have h2 : |(H.map (Polynomial.evalRingHom c₀)).eval y| < m := by
    have hy0 : (H.map (Polynomial.evalRingHom c)).eval y = 0 := hy
    have hdiff : (H.map (Polynomial.evalRingHom c₀)).eval y =
        -((H.map (Polynomial.evalRingHom c)).eval y -
          (H.map (Polynomial.evalRingHom c₀)).eval y) := by
      rw [hy0]
      ring
    rw [hdiff, abs_neg, eval_bivariate_sum, eval_bivariate_sum, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) hca
    rw [← sub_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hyB.trans (le_abs_self B)) i)
      (abs_nonneg _)
  linarith

/- **Local uniqueness of a simple root** (Rolle). Near a simple real root `y₀` of `H(c₀, ·)`, the
specializations `H(c, ·)` with `c` close to `c₀` have at most one real root close to `y₀`, since
their derivative in the variable does not vanish there. -/
theorem exists_eventually_unique_root_near (H : Polynomial (Polynomial ℝ)) {c₀ y₀ : ℝ}
    (hd : (H.derivative.map (Polynomial.evalRingHom c₀)).eval y₀ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ c in 𝓝 c₀, ∀ y y' : ℝ, |y - y₀| < η → |y' - y₀| < η →
      (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.map (Polynomial.evalRingHom c)).IsRoot y' → y = y' := by
  classical
  let G : ℝ × ℝ → ℝ := fun p ↦ (H.derivative.map (Polynomial.evalRingHom p.1)).eval p.2
  have hG : Continuous G := by
    have hGe : G = fun p ↦ ∑ i ∈ Finset.range (H.derivative.natDegree + 1),
        (H.derivative.coeff i).eval p.1 * p.2 ^ i := by
      funext p
      exact eval_bivariate_sum H.derivative p.1 p.2
    rw [hGe]
    exact continuous_finsetSum _ fun i _ ↦
      ((H.derivative.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)
  have hev : ∀ᶠ p in 𝓝 (c₀, y₀), G p ≠ 0 := hG.continuousAt.eventually_ne hd
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, ?_⟩
  filter_upwards [Metric.ball_mem_nhds c₀ hε] with c hc
  intro y y' hy hy' hry hry'
  by_contra hne
  have key : ∀ a b : ℝ, a < b → |a - y₀| < ε → |b - y₀| < ε →
      (H.map (Polynomial.evalRingHom c)).IsRoot a →
      (H.map (Polynomial.evalRingHom c)).IsRoot b → False := by
    intro a b hab ha hb hra hrb
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero (f := fun x ↦
      (H.map (Polynomial.evalRingHom c)).eval x) hab (Polynomial.continuous _).continuousOn
      (by rw [hra.eq_zero, hrb.eq_zero])
    have hderiv : deriv (fun x ↦ (H.map (Polynomial.evalRingHom c)).eval x) ξ = G (c, ξ) := by
      rw [Polynomial.deriv]
      change ((H.map (Polynomial.evalRingHom c)).derivative).eval ξ =
        (H.derivative.map (Polynomial.evalRingHom c)).eval ξ
      rw [Polynomial.derivative_map]
    have hξy : |ξ - y₀| < ε := by
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith [hξ.1, hξ.2, ha.1, hb.2]
    apply hεP (show dist (c, ξ) (c₀, y₀) < ε by
      rw [Prod.dist_eq]
      exact max_lt hc (by rwa [Real.dist_eq]))
    rw [← hderiv]
    exact hξ0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key y y' hlt hy hy' hry hry'
  · exact key y' y hgt hy' hy hry' hry

/- **No new roots near a parameter** (Cauchy bound and uniform approximation). If the leading
coefficient of `H` does not vanish at `c₀ > T` and all real roots of `H(c, ·)` are simple for
`c > T`, nearby specializations have at most as many real roots as `H(c₀, ·)`: their roots are
uniformly bounded (Cauchy), `H(c, ·)` is uniformly close to `H(c₀, ·)` on the bounded interval,
so its roots lie in small windows around those of `H(c₀, ·)`, each containing at most one root
since the derivative in the variable does not vanish near a simple root (Rolle). -/
theorem eventually_length_sortedRoots_le (H : Polynomial (Polynomial ℝ)) {T c₀ : ℝ}
    (hc₀ : T < c₀)
    (hs : ∀ c : ℝ, T < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0)
    (hlead : H.leadingCoeff.eval c₀ ≠ 0) :
    ∀ᶠ c in 𝓝 c₀, (sortedRoots H c).length ≤ (sortedRoots H c₀).length := by
  classical
  obtain ⟨s, hrlen⟩ : ∃ s, (sortedRoots H c₀).length = s := ⟨_, rfl⟩
  let rv : Fin s → ℝ := fun j ↦ (sortedRoots H c₀)[(j : ℕ)]'(by rw [hrlen]; exact j.2)
  have hrroot : ∀ j : Fin s, (H.map (Polynomial.evalRingHom c₀)).IsRoot (rv j) := fun j ↦
    Polynomial.isRoot_of_mem_roots (mem_sortedRoots.mp (List.getElem_mem _))
  have huniq := fun j ↦ exists_eventually_unique_root_near H (hs c₀ hc₀ _ (hrroot j))
  choose ηj hηj hevj using huniq
  have hηex : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ j : Fin s, η ≤ ηj j) ∧ 0 < η :=
    Filter.Eventually.and (Filter.eventually_all.mpr fun j ↦
      nhdsWithin_le_nhds (Iic_mem_nhds (hηj j))) self_mem_nhdsWithin
  obtain ⟨η, hηle, hηpos⟩ := hηex.exists
  have hc₀ne : H.map (Polynomial.evalRingHom c₀) ≠ 0 := by
    intro h0
    have h1 : H.leadingCoeff.eval c₀ = (H.map (Polynomial.evalRingHom c₀)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlead]
      rfl
    rw [h0, Polynomial.leadingCoeff_zero] at h1
    exact hlead h1
  filter_upwards [eventually_roots_near_roots H hlead hηpos,
    Filter.eventually_all.mpr hevj] with c hnear huniqc
  have hidx : ∀ y ∈ (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset,
      ∃ j : Fin s, |y - rv j| < η := by
    intro y hy
    obtain ⟨y₀, hy₀, hyy₀⟩ := hnear y (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
    have hmem : y₀ ∈ sortedRoots H c₀ :=
      mem_sortedRoots.mpr ((Polynomial.mem_roots hc₀ne).mpr hy₀)
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hmem
    refine ⟨⟨j, by rw [← hrlen]; exact hj⟩, ?_⟩
    have : rv ⟨j, by rw [← hrlen]; exact hj⟩ = y₀ := hjy
    rw [this]
    exact hyy₀
  rcases (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset.eq_empty_or_nonempty
    with he | ⟨y₁, hy₁⟩
  · rw [hrlen, sortedRoots, Finset.length_sort, he, Finset.card_empty]
    exact Nat.zero_le _
  have : Nonempty (Fin s) := ⟨(hidx y₁ hy₁).choose⟩
  choose! φ hφ using hidx
  rw [hrlen, sortedRoots, Finset.length_sort]
  calc (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset.card
      ≤ (Finset.univ : Finset (Fin s)).card := by
        refine Finset.card_le_card_of_injOn φ (fun y _ ↦ Finset.mem_univ _) ?_
        intro y hy y' hy' hφy
        have h1 := hφ y hy
        have h2 := hφ y' hy'
        rw [hφy] at h1
        exact huniqc (φ y') y y' (lt_of_lt_of_le h1 (hηle _)) (lt_of_lt_of_le h2 (hηle _))
          (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
          (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy'))
    _ = s := by rw [Finset.card_univ, Fintype.card_fin]

/- **Simple roots persist.** If all real roots of `H(c, ·)` are simple for `c > T`, nearby
specializations have at least as many real roots as `H(c₀, ·)`, `c₀ > T`: each simple root has a
root nearby, and these are distinct for small margins. -/
theorem eventually_length_sortedRoots_ge (H : Polynomial (Polynomial ℝ)) {T c₀ : ℝ}
    (hc₀ : T < c₀)
    (hs : ∀ c : ℝ, T < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0) :
    ∀ᶠ c in 𝓝 c₀, (sortedRoots H c₀).length ≤ (sortedRoots H c).length := by
  classical
  obtain ⟨s, hrlen⟩ : ∃ s, (sortedRoots H c₀).length = s := ⟨_, rfl⟩
  have hrsort : (sortedRoots H c₀).SortedLT := Finset.sortedLT_sort _
  let rv : Fin s → ℝ := fun j ↦ (sortedRoots H c₀)[(j : ℕ)]'(by rw [hrlen]; exact j.2)
  have hrroot : ∀ j : Fin s, (H.map (Polynomial.evalRingHom c₀)).IsRoot (rv j) := fun j ↦
    Polynomial.isRoot_of_mem_roots (mem_sortedRoots.mp (List.getElem_mem _))
  have hrmono : ∀ j k : Fin s, j < k → rv j < rv k := fun j k hjk ↦
    hrsort.getElem_lt_getElem_iff.mpr hjk
  have hηex : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ j k : Fin s, j < k → rv j + 2 * η < rv k) ∧ 0 < η := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun k ↦ ?_
    by_cases hjk : j < k
    · have hg : 0 < (rv k - rv j) / 2 := half_pos (sub_pos.mpr (hrmono j k hjk))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hg)] with η hη _
      have : η < (rv k - rv j) / 2 := hη
      linarith
    · exact Filter.Eventually.of_forall fun η h ↦ absurd h hjk
  obtain ⟨η, hsep, hηpos⟩ := hηex.exists
  have hev : ∀ᶠ c in 𝓝 c₀, T < c ∧ ∀ j : Fin s, ∃ y, |y - rv j| < η ∧
      (H.map (Polynomial.evalRingHom c)).IsRoot y :=
    Filter.Eventually.and (show ∀ᶠ c in 𝓝 c₀, T < c from Ioi_mem_nhds hc₀)
      (Filter.eventually_all.mpr fun j ↦ eventually_exists_root_near H
        (hrroot j) (hs c₀ hc₀ _ (hrroot j)) hηpos)
  filter_upwards [hev] with c ⟨hc, hroots⟩
  choose z hz hzroot using hroots
  have hzmono : StrictMono z := fun j k hjk ↦ by
    have h0 := hsep j k hjk
    have h1 := (abs_lt.mp (hz j)).2
    have h2 := (abs_lt.mp (hz k)).1
    linarith
  have hmem : ∀ j, z j ∈ (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset := by
    intro j
    have hne : H.map (Polynomial.evalRingHom c) ≠ 0 := by
      intro h0
      apply hs c hc (z j) (hzroot j)
      rw [← Polynomial.derivative_map, h0, Polynomial.derivative_zero, Polynomial.eval_zero]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hzroot j))
  rw [hrlen, sortedRoots, Finset.length_sort]
  calc s = (Finset.image z Finset.univ).card := by
        rw [Finset.card_image_of_injective _ hzmono.injective, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact hmem j

/- **The number of real roots is eventually constant.** If all real roots of `H(c, ·)` are simple
for `c > T`, then beyond the real zeros of the leading coefficient the number of real roots is
locally constant (simple roots persist, the roots stay bounded, and a new root would be a limit of
roots, hence one of the old ones), so constant on the connected half-line. -/
theorem exists_constant_root_count (H : Polynomial (Polynomial ℝ)) {T : ℝ}
    (hs : ∀ c : ℝ, T < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0) :
    ∃ (T' : ℝ) (s : ℕ), T ≤ T' ∧ ∀ c : ℝ, T' < c → (sortedRoots H c).length = s := by
  classical
  have hH : H ≠ 0 := by
    intro h0
    apply hs (T + 1) (by linarith) 0 (by simp [h0])
    simp [h0]
  have hlc : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH
  obtain ⟨M, hM⟩ := (Polynomial.finite_setOfPred_isRoot hlc).bddAbove
  refine ⟨max T M, (sortedRoots H (max T M + 1)).length, le_max_left _ _, fun c hc ↦ ?_⟩
  let N : Set.Ioi (max T M) → ℕ := fun x ↦ (sortedRoots H x).length
  have hloc : IsLocallyConstant N := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx : max T M < (x : ℝ) := x.2
    have hxT : T < (x : ℝ) := lt_of_le_of_lt (le_max_left _ _) hx
    have hxM : H.leadingCoeff.eval (x : ℝ) ≠ 0 := by
      intro h0
      have h1 : (x : ℝ) ≤ M := hM (show (x : ℝ) ∈ {y | H.leadingCoeff.IsRoot y} from h0)
      have h2 := le_max_right T M
      linarith
    have h3 := (continuous_subtype_val.continuousAt (x := x)).eventually
      ((eventually_length_sortedRoots_le H hxT hs hxM).and
        (eventually_length_sortedRoots_ge H hxT hs))
    filter_upwards [h3] with y hy
    exact le_antisymm hy.1 hy.2
  have : PreconnectedSpace (Set.Ioi (max T M)) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact hloc.apply_eq_of_preconnectedSpace (⟨c, hc⟩ : Set.Ioi (max T M))
    ⟨max T M + 1, lt_add_one _⟩

/- **Continuity of the sorted roots.** If all real roots of `H(c, ·)` are simple and their number
is constant on `(T', ∞)`, the `i`-th real root depends continuously on `c` there: near a point,
each root has a root nearby (intermediate value theorem at a simple root), and these exhaust the
roots since their number is constant, in the same order. -/
theorem continuousOn_sortedRoots_getD (H : Polynomial (Polynomial ℝ)) {T T' : ℝ} (hT : T ≤ T')
    (hs : ∀ c : ℝ, T < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0) {s : ℕ}
    (hlen : ∀ c : ℝ, T' < c → (sortedRoots H c).length = s) (i : ℕ) (hi : i < s) :
    ContinuousOn (fun c ↦ (sortedRoots H c).getD i 0) (Set.Ioi T') := by
  classical
  intro c₀ hc₀
  have hc₀' : T' < c₀ := hc₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hrlen : (sortedRoots H c₀).length = s := hlen c₀ hc₀'
  have hrsort : (sortedRoots H c₀).SortedLT := Finset.sortedLT_sort _
  let rv : Fin s → ℝ := fun j ↦ (sortedRoots H c₀)[(j : ℕ)]'(by rw [hrlen]; exact j.2)
  have hrroot : ∀ j : Fin s, (H.map (Polynomial.evalRingHom c₀)).IsRoot (rv j) := fun j ↦
    Polynomial.isRoot_of_mem_roots (mem_sortedRoots.mp (List.getElem_mem _))
  have hrmono : ∀ j k : Fin s, j < k → rv j < rv k := fun j k hjk ↦
    hrsort.getElem_lt_getElem_iff.mpr hjk
  have hηex : ∀ᶠ η in 𝓝[>] (0 : ℝ), (η ≤ ε ∧ ∀ j k : Fin s, j < k → rv j + 2 * η < rv k) ∧
      0 < η := by
    refine (Filter.Eventually.and ?_ ?_).and self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (Iic_mem_nhds hε)
    · refine Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun k ↦ ?_
      by_cases hjk : j < k
      · have hg : 0 < (rv k - rv j) / 2 := half_pos (sub_pos.mpr (hrmono j k hjk))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hg)] with η hη _
        have : η < (rv k - rv j) / 2 := hη
        linarith
      · exact Filter.Eventually.of_forall fun η h ↦ absurd h hjk
  obtain ⟨η, ⟨hηε, hsep⟩, hηpos⟩ := hηex.exists
  have hev : ∀ᶠ c in 𝓝 c₀, T' < c ∧ ∀ j : Fin s, ∃ y, |y - rv j| < η ∧
      (H.map (Polynomial.evalRingHom c)).IsRoot y :=
    Filter.Eventually.and (show ∀ᶠ c in 𝓝 c₀, T' < c from Ioi_mem_nhds hc₀')
      (Filter.eventually_all.mpr fun j ↦ eventually_exists_root_near H
        (hrroot j) (hs c₀ (lt_of_le_of_lt hT hc₀') _ (hrroot j)) hηpos)
  filter_upwards [hev] with c ⟨hc, hroots⟩
  choose z hz hzroot using hroots
  have hzmono : StrictMono z := fun j k hjk ↦ by
    have h0 := hsep j k hjk
    have h1 := (abs_lt.mp (hz j)).2
    have h2 := (abs_lt.mp (hz k)).1
    linarith
  have hmem : ∀ j, z j ∈ (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset := by
    intro j
    have hne : H.map (Polynomial.evalRingHom c) ≠ 0 := by
      intro h0
      apply hs c (lt_of_le_of_lt hT hc) (z j) (hzroot j)
      rw [← Polynomial.derivative_map, h0, Polynomial.derivative_zero, Polynomial.eval_zero]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hzroot j))
  have hcard : (Polynomial.roots (H.map (Polynomial.evalRingHom c))).toFinset.card = s := by
    have h := hlen c hc
    rwa [sortedRoots, Finset.length_sort] at h
  have hsorted : sortedRoots H c = List.ofFn z :=
    sort_eq_ofFn_of_strictMono hcard z hzmono hmem
  have hlt : i < (List.ofFn z).length := by rw [List.length_ofFn]; exact hi
  have hlt₀ : i < (sortedRoots H c₀).length := by rw [hrlen]; exact hi
  have hfc : (sortedRoots H c).getD i 0 = z ⟨i, hi⟩ := by
    rw [hsorted, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_ofFn]
  have hfc₀ : (sortedRoots H c₀).getD i 0 = rv ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₀, Option.getD_some]
  change dist ((sortedRoots H c).getD i 0) ((sortedRoots H c₀).getD i 0) < ε
  rw [hfc, hfc₀, Real.dist_eq]
  exact lt_of_lt_of_le (hz ⟨i, hi⟩) hηε

/- **Continuous branches of simple roots.** If for `c > T` all real roots of `H(c, Y)` are simple,
then far enough out the real roots are the values of finitely many continuous functions whose
values are roots: the sorted real roots. -/
public theorem exists_continuous_branches_of_sorted (H : Polynomial (Polynomial ℝ)) {T : ℝ}
    (hs : ∀ c : ℝ, T < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
      (H.derivative.map (Polynomial.evalRingHom c)).eval y ≠ 0) :
    ∃ (T' : ℝ) (s : ℕ) (f : Fin s → ℝ → ℝ), T ≤ T' ∧ (∀ i, ContinuousOn (f i) (Set.Ioi T')) ∧
      (∀ i, ∀ t : ℝ, T' < t → (H.map (Polynomial.evalRingHom t)).IsRoot (f i t)) ∧
      ∀ c : ℝ, T' < c → ∀ y : ℝ, (H.map (Polynomial.evalRingHom c)).IsRoot y →
        ∃ i, f i c = y := by
  obtain ⟨T', s, hT', hlen⟩ := exists_constant_root_count H hs
  refine ⟨T', s, fun i c ↦ (sortedRoots H c).getD i 0, hT',
    fun i ↦ continuousOn_sortedRoots_getD H hT' hs hlen i i.2, fun i t ht ↦ ?_,
    fun c hc y hy ↦ ?_⟩
  · have hi : (i : ℕ) < (sortedRoots H t).length := by
      rw [hlen t ht]
      exact i.2
    have hmem : (sortedRoots H t)[(i : ℕ)] ∈ sortedRoots H t := List.getElem_mem hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact Polynomial.isRoot_of_mem_roots (mem_sortedRoots.mp hmem)
  · have hne : H.map (Polynomial.evalRingHom c) ≠ 0 := by
      intro h0
      apply hs c (lt_of_le_of_lt hT' hc) y hy
      rw [← Polynomial.derivative_map, h0, Polynomial.derivative_zero, Polynomial.eval_zero]
    have hmem : y ∈ sortedRoots H c := mem_sortedRoots.mpr ((Polynomial.mem_roots hne).mpr hy)
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hmem
    refine ⟨⟨j, by rw [← hlen c hc]; exact hj⟩, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hjy

end MathlibExt.Hilbertian.Internal
