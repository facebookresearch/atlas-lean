/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Sequences

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive adjoint eigenfunctionals of compact operators

A positive compact real operator on a Banach lattice whose positive cone has a norming
mass functional has a positive adjoint eigenfunctional at its positive Gelfand radius.

## References

- [N. Gao, *On commuting and semi-commuting positive operators*
  (arXiv v1, §1, Theorem 1.1(i), p. 1)][gao2012positiveOperators].
-/

public section

namespace ContinuousLinearMap

open Filter

private theorem summable_powers_of_gelfandRadius_lt_one {A : Type*} [SeminormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) (h : gelfandRadius a < 1) :
    Summable (fun j : ℕ => a ^ j) := by
  obtain ⟨q, haq, hq⟩ := exists_between h
  have hq0 : 0 ≤ q := (gelfandRadius_nonneg a).trans haq.le
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a haq
  exact ((summable_geometric_of_lt_one hq0 hq).mul_left C).of_norm_bounded_eventually_nat
    (Eventually.of_forall hC)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E]

private theorem neumann_nonneg (A : E →L[ℝ] E)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) (hs : Summable (fun j : ℕ => A ^ j))
    {x : E} (hx : 0 ≤ x) : 0 ≤ (∑' j : ℕ, A ^ j) x := by
  have hpow : ∀ j : ℕ, 0 ≤ (A ^ j) x := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ']
      exact hA _ ih
  let ev : (E →L[ℝ] E) →+ E :=
    { toFun := fun B => B x
      map_zero' := by simp
      map_add' := by intros; rfl }
  have hsum : HasSum (fun j : ℕ => (A ^ j) x) ((∑' j : ℕ, A ^ j) x) :=
    HasSum.map hs.hasSum ev (continuous_eval_const x)
  exact HasSum.nonneg hpow hsum

variable [CompleteSpace E] [PosSMulMono ℝ E]

/-- For a bounded operator `A` preserving the positive cone, if `r` exceeds its Gelfand
radius, then `r • 1 - A` has a two-sided inverse preserving the positive cone. -/
private theorem exists_nonneg_resolvent_of_gelfandRadius_lt (A : E →L[ℝ] E)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) {r : ℝ} (hr : gelfandRadius A < r) :
    ∃ R : E →L[ℝ] E, (∀ x, 0 ≤ x → 0 ≤ R x) ∧
      (r • 1 - A) * R = 1 ∧ R * (r • 1 - A) = 1 := by
  have hr0 : 0 < r := (gelfandRadius_nonneg A).trans_lt hr
  have hrne : r ≠ 0 := hr0.ne'
  let B : E →L[ℝ] E := r⁻¹ • A
  have hB : ∀ x, 0 ≤ x → 0 ≤ B x := fun x hx => smul_nonneg (inv_nonneg.mpr hr0.le) (hA x hx)
  have hBlt : gelfandRadius B < 1 := by
    change gelfandRadius (r⁻¹ • A) < 1
    rw [gelfandRadius_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    calc
      r⁻¹ * gelfandRadius A < r⁻¹ * r := mul_lt_mul_of_pos_left hr (inv_pos.mpr hr0)
      _ = 1 := inv_mul_cancel₀ hrne
  have hs := summable_powers_of_gelfandRadius_lt_one B hBlt
  let Q : E →L[ℝ] E := ∑' j : ℕ, B ^ j
  have hQ₁ : (1 - B) * Q = 1 := hs.one_sub_mul_tsum_pow
  have hQ₂ : Q * (1 - B) = 1 := hs.tsum_pow_mul_one_sub
  have hfac : r • (1 : E →L[ℝ] E) - A = r • (1 - B) := by
    change r • (1 : E →L[ℝ] E) - A = r • (1 - r⁻¹ • A)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hrne, one_smul]
  refine ⟨r⁻¹ • Q, fun x hx => smul_nonneg (inv_nonneg.mpr hr0.le) (neumann_nonneg B hB hs hx),
    ?_, ?_⟩
  · rw [hfac, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hrne,
      one_smul, hQ₁]
  · rw [hfac, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hrne,
      one_smul, hQ₂]

section Solid

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Lattice V] [IsOrderedAddMonoid V] [HasSolidNorm V] [PosSMulMono ℝ V]

omit [PosSMulMono ℝ V] in
private theorem opNorm_le_of_nonneg_apply_le (A B : V →L[ℝ] V)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) (hB : ∀ x, 0 ≤ x → 0 ≤ B x)
    (hAB : ∀ x, 0 ≤ x → A x ≤ B x) : ‖A‖ ≤ ‖B‖ := by
  have hmono : Monotone A := (monotone_iff_map_nonneg A).mpr hA
  refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) fun x => ?_
  have hAbs : |A x| ≤ A |x| := by
    refine abs_le'.mpr ⟨hmono (le_abs_self x), ?_⟩
    simpa only [map_neg] using hmono (abs_le'.mp (le_refl |x|)).2
  have hab : |A x| ≤ |B (|x|)| :=
    hAbs.trans ((hAB |x| (abs_nonneg x)).trans_eq (abs_of_nonneg (hB |x| (abs_nonneg x))).symm)
  calc
    ‖A x‖ ≤ ‖B |x|‖ := norm_le_norm_of_abs_le_abs hab
    _ ≤ ‖B‖ * ‖|x|‖ := ContinuousLinearMap.le_opNorm B |x|
    _ = ‖B‖ * ‖x‖ := by rw [norm_abs_eq_norm]

/-- For `A` positive and `r > 0`, if a left inverse `R` of `r • 1 - A` is positive, then the Gelfand
radius of `A` is at most `r`. -/
private theorem gelfandRadius_le_of_nonneg_resolvent (A R : V →L[ℝ] V)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) (hR : ∀ x, 0 ≤ x → 0 ≤ R x)
    {r : ℝ} (hr : 0 < r) (hRA : R * (r • 1 - A) = 1) : gelfandRadius A ≤ r := by
  have hinv (x : V) : r • R x - R (A x) = x := by
    have h := DFunLike.congr_fun hRA x
    change R (r • x - A x) = x at h
    simpa only [map_sub, map_smul] using h
  have hpowPos : ∀ j (x : V), 0 ≤ x → 0 ≤ (A ^ j) x := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ']
      exact hA _ (ih x hx)
  have hpow : ∀ j (x : V), 0 ≤ x → (A ^ j) x ≤ r ^ (j + 1) • R x := by
    intro j
    induction j with
    | zero =>
      intro x hx
      change x ≤ r ^ 1 • R x
      rw [pow_one]
      calc
        x = r • R x - R (A x) := (hinv x).symm
        _ ≤ r • R x := sub_le_self _ (hR _ (hA _ hx))
    | succ j ih =>
      intro x hx
      have hstep : R (A x) ≤ r • R x := by
        rw [← hinv x] at hx
        exact sub_nonneg.mp hx
      rw [pow_succ A j]
      change (A ^ j) (A x) ≤ r ^ (j + 1 + 1) • R x
      calc
        (A ^ j) (A x) ≤ r ^ (j + 1) • R (A x) := ih _ (hA _ hx)
        _ ≤ r ^ (j + 1) • (r • R x) := smul_le_smul_of_nonneg_left hstep (by positivity)
        _ = r ^ (j + 1 + 1) • R x := by rw [pow_succ r (j + 1), smul_smul]
  apply gelfandRadius_le_of_bound (C := r * ‖R‖) hr.le
  intro j
  have h₁ : ‖A ^ j‖ ≤ ‖r ^ (j + 1) • R‖ :=
    opNorm_le_of_nonneg_apply_le (A ^ j) _ (hpowPos j)
      (fun x hx => smul_nonneg (by positivity) (hR _ hx)) (hpow j)
  calc
    ‖A ^ j‖ ≤ ‖r ^ (j + 1) • R‖ := h₁
    _ = (r * ‖R‖) * r ^ j := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]
      ring

variable [CompleteSpace V]

/-- Near the positive Gelfand radius, the norm of a positive resolvent is at least half the
reciprocal distance to that radius. -/
private theorem one_le_twice_resolvent_gap_mul_norm (A R : V →L[ℝ] V)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) (hR : ∀ x, 0 ≤ x → 0 ≤ R x) {t : ℝ}
    (ht : gelfandRadius A < t) (ht' : t < 2 * gelfandRadius A)
    (hRA : R * (t • 1 - A) = 1) : 1 ≤ 2 * (t - gelfandRadius A) * ‖R‖ := by
  let s := 2 * gelfandRadius A - t
  have hs : 0 < s := sub_pos.mpr ht'
  have hsr : s < gelfandRadius A := by dsimp [s]; linarith
  have hgap : 0 ≤ t - s := sub_nonneg.mpr (hsr.trans ht).le
  by_contra! hn
  let B : V →L[ℝ] V := (t - s) • R
  have hB : ∀ x, 0 ≤ x → 0 ≤ B x :=
    fun x hx => smul_nonneg hgap (hR x hx)
  have hnorm : ‖B‖ < 1 := by
    change ‖(t - s) • R‖ < 1
    rw [norm_smul, Real.norm_of_nonneg hgap]
    have heq : t - s = 2 * (t - gelfandRadius A) := by dsimp [s]; ring
    rwa [heq]
  obtain ⟨Q, hQ, _, hQB⟩ := exists_nonneg_resolvent_of_gelfandRadius_lt B hB
    ((gelfandRadius_le_norm B).trans_lt hnorm)
  have hshift : s • (1 : V →L[ℝ] V) - A = (t • 1 - A) - (t - s) • 1 := by
    have he : t - (t - s) = s := sub_sub_cancel t s
    rw [sub_right_comm (t • (1 : V →L[ℝ] V)) A, ← sub_smul, he]
  have heq : R * (s • 1 - A) = 1 - B := by
    change R * (s • 1 - A) = 1 - (t - s) • R
    rw [hshift, mul_sub, hRA, Algebra.mul_smul_comm, mul_one]
  have hQR : (Q * R) * (s • 1 - A) = 1 := by
    rw [mul_assoc, heq]
    simpa only [one_smul] using hQB
  exact (not_le_of_gt hsr) (gelfandRadius_le_of_nonneg_resolvent A (Q * R) hA
    (fun x hx => hQ _ (hR _ hx)) hs hQR)

end Solid

section ApproximateDual

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]

/-- A bounded positive approximate dual eigenfamily has a nonzero positive weak-star cluster
point if its evaluations on some vectors in the compact operator's unit-ball image stay away
from zero. Compactness moves the moving evaluation points to one fixed limit point. -/
private theorem exists_nonneg_eigenfunctional_of_approx (A : V →L[ℝ] V)
    (hA : IsCompactOperator A) (r : ℝ) (F : ℕ → V →L[ℝ] ℝ)
    (hF : ∀ n, ‖F n‖ ≤ 1) (hpos : ∀ n x, 0 ≤ x → 0 ≤ F n x)
    (herr : ∀ x, Tendsto (fun n => F n (A x) - r * F n x) atTop (𝓝 0))
    (x : ℕ → V) (hx : ∀ n, ‖x n‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    (hman : ∀ᶠ n in atTop, c ≤ F n (A (x n))) :
    ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧ ∀ x, f (A x) = r * f x := by
  let s := closure (A '' Metric.closedBall 0 1)
  have hs : IsCompact s := hA.isCompact_closure_image_closedBall 1
  have hxmem (n : ℕ) : A (x n) ∈ s :=
    subset_closure ⟨x n, by simpa [Metric.mem_closedBall, dist_zero_right] using hx n, rfl⟩
  obtain ⟨y, _, k, hk, hky⟩ := hs.tendsto_subseq hxmem
  let g : ℕ → WeakDual ℝ V := fun n => StrongDual.toWeakDual (F (k n))
  have hg_mem : ∀ n, g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
    intro n
    change dist (g n).toStrongDual 0 ≤ 1
    simpa [g, dist_zero_right] using hF (k n)
  have hg_compact := WeakDual.isCompact_closedBall (0 : V →L[ℝ] ℝ) 1
  have hg_event : ∀ᶠ n in atTop, g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 :=
    Eventually.of_forall hg_mem
  obtain ⟨w, _, hw⟩ := hg_compact.exists_mapClusterPt (f := atTop)
    (u := g) (Filter.le_principal_iff.mpr hg_event)
  have hclose : Tendsto (fun n => ‖A (x (k n)) - y‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (hky.sub (tendsto_const_nhds (x := y))).norm
  have hy : ∀ᶠ n in atTop, c / 2 ≤ F (k n) y := by
    filter_upwards [hk.tendsto_atTop.eventually hman,
      hclose.eventually (gt_mem_nhds (half_pos hc))] with n hn hn'
    have hle := (F (k n)).le_opNorm (A (x (k n)) - y)
    have hnrm : ‖F (k n) (A (x (k n)) - y)‖ ≤ ‖A (x (k n)) - y‖ :=
      hle.trans (mul_le_of_le_one_left (norm_nonneg _) (hF (k n)))
    rw [map_sub, Real.norm_eq_abs] at hnrm
    linarith [(le_abs_self _).trans hnrm]
  have hwy : c / 2 ≤ w y := by
    have hcl := hw.continuousAt_comp (WeakDual.eval_continuous y).continuousAt
    exact isClosed_Ici.mem_of_mapClusterPt hcl hy
  refine ⟨w.toStrongDual, ?_, ?_, ?_⟩
  · intro h
    have hzero : w y = 0 := by
      change w.toStrongDual y = 0
      rw [h]
      rfl
    linarith
  · intro z hz
    have hcl := hw.continuousAt_comp (WeakDual.eval_continuous z).continuousAt
    exact isClosed_Ici.mem_of_mapClusterPt hcl (Eventually.of_forall fun n => hpos (k n) z hz)
  · intro z
    let f : WeakDual ℝ V → ℝ := fun v => v (A z) - r * v z
    have hfc : Continuous f := (WeakDual.eval_continuous (A z)).sub
      (continuous_const.mul (WeakDual.eval_continuous z))
    have hc := hw.continuousAt_comp hfc.continuousAt
    have hlim : Tendsto (f ∘ g) atTop (𝓝 0) := (herr z).comp hk.tendsto_atTop
    let l := 𝓝 (f w) ⊓ Filter.map (f ∘ g) atTop
    have : l.NeBot := hc.clusterPt.neBot
    have h₁ : Tendsto id l (𝓝 (f w)) := by
      change Filter.map id l ≤ 𝓝 (f w)
      rw [Filter.map_id]
      exact inf_le_left
    have h₂ : Tendsto id l (𝓝 (0 : ℝ)) := by
      change Filter.map id l ≤ 𝓝 (0 : ℝ)
      rw [Filter.map_id]
      exact inf_le_right.trans hlim
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₂)

end ApproximateDual

section Mass

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Lattice V] [IsOrderedAddMonoid V] [HasSolidNorm V] [PosSMulMono ℝ V]

omit [CompleteSpace V] [PosSMulMono ℝ V] in
private theorem norm_comp_norming_mass (R : V →L[ℝ] V) (mass : V →L[ℝ] ℝ)
    (hR : ∀ x, 0 ≤ x → 0 ≤ R x) (hmass : ∀ x, 0 ≤ x → mass x = ‖x‖) :
    ‖mass.comp R‖ = ‖R‖ := by
  have hmasspos : ∀ x, 0 ≤ x → 0 ≤ mass x := fun x hx =>
    (hmass x hx).symm ▸ norm_nonneg x
  have hmono : Monotone mass := (monotone_iff_map_nonneg mass).mpr hmasspos
  have hmassnorm : ‖mass‖ ≤ 1 := by
    refine opNorm_le_bound mass zero_le_one fun x => ?_
    rw [Real.norm_eq_abs, one_mul]
    have hAbs : |mass x| ≤ mass |x| := by
      refine abs_le'.mpr ⟨hmono (le_abs_self x), ?_⟩
      simpa only [map_neg] using hmono (abs_le'.mp (le_refl |x|)).2
    rwa [hmass |x| (abs_nonneg x), norm_abs_eq_norm] at hAbs
  apply le_antisymm
  · exact (opNorm_comp_le mass R).trans (mul_le_of_le_one_left (norm_nonneg _) hmassnorm)
  · have hm : Monotone R := (monotone_iff_map_nonneg R).mpr hR
    refine opNorm_le_bound R (norm_nonneg _) fun x => ?_
    have hAbs : |R x| ≤ R |x| := by
      refine abs_le'.mpr ⟨hm (le_abs_self x), ?_⟩
      simpa only [map_neg] using hm (abs_le'.mp (le_refl |x|)).2
    have hpos : 0 ≤ R |x| := hR _ (abs_nonneg x)
    calc
      ‖R x‖ ≤ ‖R |x|‖ := norm_le_norm_of_abs_le_abs (hAbs.trans_eq (abs_of_nonneg hpos).symm)
      _ = ‖(mass.comp R) |x|‖ := by
        change ‖R |x|‖ = ‖mass (R |x|)‖
        rw [hmass _ hpos, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖mass.comp R‖ * ‖|x|‖ := le_opNorm _ _
      _ = ‖mass.comp R‖ * ‖x‖ := by rw [norm_abs_eq_norm]

omit [CompleteSpace V] in
private theorem exists_pos_unit_with_apply_gt_half (F : V →L[ℝ] ℝ)
    (hF : ‖F‖ = 1) (hpos : ∀ x, 0 ≤ x → 0 ≤ F x) :
    ∃ x, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ 1 / 2 < F x := by
  have hm : Monotone F := (monotone_iff_map_nonneg F).mpr hpos
  have hex : ∃ x, (1 / 2 : ℝ) * ‖x‖ < ‖F x‖ := by
    by_contra! h
    have hbound := opNorm_le_bound F (by norm_num : 0 ≤ (1 / 2 : ℝ)) h
    linarith
  obtain ⟨v, hv⟩ := hex
  have hv0 : 0 < ‖v‖ := by
    by_contra! h0
    have hz : v = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    simp [hz] at hv
  have habs : ‖F v‖ ≤ F |v| := by
    rw [Real.norm_eq_abs]
    refine abs_le'.mpr ⟨hm (le_abs_self v), ?_⟩
    simpa only [map_neg] using hm (abs_le'.mp (le_refl |v|)).2
  refine ⟨‖v‖⁻¹ • |v|, smul_nonneg (inv_nonneg.mpr hv0.le) (abs_nonneg _), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), norm_abs_eq_norm,
      inv_mul_cancel₀ hv0.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div]
    exact (lt_div_iff₀ hv0).mpr (hv.trans_le habs)

/-- A positive compact operator on a real Banach lattice with a linear mass functional
norming its positive cone has a nonzero positive adjoint eigenfunctional at a positive
Gelfand radius. The cited source states the Banach-lattice result for ideal-irreducible
operators in dimension greater than one; this version, with a norming mass functional and
a positive radius in place of irreducibility, is derived here.

Source: [N. Gao, *On commuting and semi-commuting positive operators*
(arXiv v1, §1, Theorem 1.1(i), p. 1)][gao2012positiveOperators]. -/
theorem exists_nonneg_eigenfunctional_of_gelfandRadius_pos (A : V →L[ℝ] V)
    (hA : ∀ x, 0 ≤ x → 0 ≤ A x) (hcompact : IsCompactOperator A)
    (mass : V →L[ℝ] ℝ) (hmass : ∀ x, 0 ≤ x → mass x = ‖x‖)
    (hr : 0 < gelfandRadius A) :
    ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧
      ∀ x, f (A x) = gelfandRadius A * f x := by
  let r := gelfandRadius A
  have hr0 : 0 < r := hr
  let δ : ℕ → ℝ := fun n => r / ((n : ℝ) + 2)
  have hδpos (n : ℕ) : 0 < δ n := div_pos hr0 (by positivity)
  have hδlt (n : ℕ) : δ n < r :=
    div_lt_self hr0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using
      (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).const_mul r
  let t : ℕ → ℝ := fun n => r + δ n
  have ht (n) : r < t n := lt_add_of_pos_right _ (hδpos n)
  have ht' (n) : t n < 2 * r := by dsimp [t]; linarith [hδlt n]
  choose R hR _hleft hright using
    fun n => exists_nonneg_resolvent_of_gelfandRadius_lt A hA (ht n)
  let L : ℕ → V →L[ℝ] ℝ := fun n => mass.comp (R n)
  let d : ℕ → ℝ := fun n => ‖L n‖
  have hdn (n) : d n = ‖R n‖ := norm_comp_norming_mass _ mass (hR n) hmass
  have hlarge (n) : 1 ≤ 2 * δ n * d n := by
    have h := one_le_twice_resolvent_gap_mul_norm A (R n) hA (hR n) (ht n) (ht' n) (hright n)
    rw [hdn]
    simpa [t, r, add_sub_cancel_left] using h
  have hd0 (n : ℕ) : 0 < d n := by
    by_contra! he
    have hz : d n = 0 := le_antisymm he (norm_nonneg _)
    have h := hlarge n
    rw [hz, mul_zero] at h
    norm_num at h
  have hinvle (n : ℕ) : (d n)⁻¹ ≤ 2 * δ n :=
    (inv_le_iff_one_le_mul₀ (hd0 n)).2 (hlarge n)
  have hε : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n => inv_nonneg.mpr (hd0 n).le) hinvle (by simpa using hδ.const_mul 2)
  let F : ℕ → V →L[ℝ] ℝ := fun n => (d n)⁻¹ • L n
  have hF (n) : ‖F n‖ = 1 := by
    change ‖(d n)⁻¹ • L n‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd0 n).le)]
    exact inv_mul_cancel₀ (hd0 n).ne'
  have hFpos (n x) (hx : 0 ≤ x) : 0 ≤ F n x := by
    change 0 ≤ (d n)⁻¹ * mass (R n x)
    rw [hmass _ (hR n _ hx)]
    positivity
  have hFrel (n x) : F n (A x) = t n * F n x - (d n)⁻¹ * mass x := by
    have he := DFunLike.congr_fun (hright n) x
    change R n (t n • x - A x) = x at he
    have hL : L n (A x) = t n * L n x - mass x := by
      have H := congrArg mass he
      simp only [map_sub, map_smul, smul_eq_mul] at H
      change t n * L n x - L n (A x) = mass x at H
      linarith
    change (d n)⁻¹ * L n (A x) = t n * ((d n)⁻¹ * L n x) - (d n)⁻¹ * mass x
    rw [hL]
    ring
  have herr (x : V) : Tendsto (fun n => F n (A x) - r * F n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => δ n * ‖x‖ + (d n)⁻¹ * ‖mass x‖)
    · intro n
      rw [hFrel n x]
      have he : t n * F n x - (d n)⁻¹ * mass x - r * F n x =
          δ n * F n x - (d n)⁻¹ * mass x := by dsimp [t]; ring
      rw [he]
      calc
        _ ≤ ‖δ n * F n x‖ + ‖(d n)⁻¹ * mass x‖ := norm_sub_le _ _
        _ ≤ δ n * ‖x‖ + (d n)⁻¹ * ‖mass x‖ := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (hδpos n).le,
            Real.norm_of_nonneg (inv_nonneg.mpr (hd0 n).le)]
          have hn := (F n).le_opNorm x
          rw [hF n, one_mul] at hn
          gcongr
    · simpa using (hδ.mul_const ‖x‖).add (hε.mul_const ‖mass x‖)
  choose x hxpos hxn hxeval using fun n => exists_pos_unit_with_apply_gt_half (F n) (hF n) (hFpos n)
  have hsep : ∀ᶠ n in atTop, r / 4 ≤ F n (A (x n)) := by
    filter_upwards [hε.eventually (gt_mem_nhds (by linarith : 0 < r / 4))] with n hn
    rw [hFrel n (x n), hmass _ (hxpos n)]
    have hlow : r / 2 < t n * F n (x n) := by
      have hpos : 0 < t n := hr0.trans (ht n)
      calc
        r / 2 < t n / 2 := by linarith [ht n]
        _ = t n * (1 / 2) := by ring
        _ < t n * F n (x n) := mul_lt_mul_of_pos_left (hxeval n) hpos
    have hb : (d n)⁻¹ * ‖x n‖ ≤ (d n)⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.mpr (hd0 n).le) (hxn n)
    linarith
  exact exists_nonneg_eigenfunctional_of_approx A hcompact r F (fun n => (hF n).le)
    hFpos herr x hxn (by linarith) hsep

end Mass

end ContinuousLinearMap
