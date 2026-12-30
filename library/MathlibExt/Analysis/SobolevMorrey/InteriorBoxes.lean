/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.BoxKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inward averaging boxes at regular level sets

At a boundary point, take a small box about the negative gradient. Even when each
coordinate of that gradient is halved independently, the directional derivative remains
negative. The mean value theorem then gives room for dilating all the kernel tests.
-/

namespace MathlibExt.Analysis.BoxKernel

open Set Filter Topology Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {x : E n} {a b : Fin n → ℝ}

/-- At `x`, every step of length parameter in `(0,r]` and direction in the closed
coordinate box `[a,b]` ends in `Ω`. -/
@[expose] public def Fits (Ω : Set (E n)) (x : E n) (r : ℝ) (a b : Fin n → ℝ) : Prop :=
  ∀ h ∈ Ioc 0 r, ∀ v : E n, (∀ i, v i ∈ Icc (a i) (b i)) → x + h • v ∈ Ω

private lemma coord_sum (L : E n →L[ℝ] ℝ) (v : E n) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v)
  simpa [map_sum, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    smul_eq_mul] using h.symm

private lemma negative_box (L : E n →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ ∀ v : E n,
      (∀ i, v i ∈ Icc (min (a i) (a i / 2)) (max (b i) (b i / 2))) → L v < 0 := by
  let d (i : Fin n) := L (EuclideanSpace.single i 1)
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hz
    apply hL
    ext v
    rw [coord_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [show L _ = 0 from hz i, mul_zero]
  let lo (r : ℝ) (i : Fin n) := -d i - r
  let hi (r : ℝ) (i : Fin n) := -d i + r
  let cost (r : ℝ) (i : Fin n) :=
    max (min (lo r i) (lo r i / 2) * d i) (max (hi r i) (hi r i / 2) * d i)
  have hz (i : Fin n) : cost 0 i ≤ -(d i ^ 2) / 2 := by
    simp only [cost, lo, hi, sub_zero, add_zero]
    rcases le_total (-d i) (-d i / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, max_le_iff]
      constructor <;> nlinarith [sq_nonneg (d i)]
    · rw [min_eq_right h, max_eq_left h, max_le_iff]
      constructor <;> nlinarith [sq_nonneg (d i)]
  have hneg : (∑ i, cost 0 i) < 0 := by
    refine lt_of_lt_of_eq ?_ (Finset.sum_const_zero (M := ℝ) (s := (Finset.univ : Finset (Fin n))))
    refine Finset.sum_lt_sum (fun i _ => (hz i).trans (by nlinarith [sq_nonneg (d i)]))
      ⟨j, Finset.mem_univ _, (hz j).trans_lt ?_⟩
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hj)) (by norm_num)
  have hc : Continuous (fun r => ∑ i, cost r i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    unfold cost hi lo
    fun_prop
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually
    (gt_mem_nhds hneg) : ∀ᶠ r in 𝓝 (0 : ℝ), (∑ i, cost r i) < 0)
  let r := δ / 2
  have hr : 0 < r := by unfold r; positivity
  have hc' : (∑ i, cost r i) < 0 := hδ (show r ∈ ball (0 : ℝ) δ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; unfold r; linarith)
  refine ⟨lo r, hi r, fun i => by unfold lo hi; linarith, fun v hv => ?_⟩
  rw [coord_sum]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hc'
  rcases le_total (d i) 0 with h | h
  · exact (mul_le_mul_of_nonpos_right (hv i).1 h).trans (le_max_left ..)
  · exact (mul_le_mul_of_nonneg_right (hv i).2 h).trans (le_max_right ..)

private lemma box_tube (p : E n → E n → ℝ) (hp : Continuous (Function.uncurry p))
    (hx : ∀ v : E n, (∀ i, v i ∈ Icc (a i) (b i)) → p x v < 0) :
    ∃ U ∈ 𝓝 x, ∃ r > (0 : ℝ), ∀ y ∈ U, ∀ t ∈ Icc 0 r,
      ∀ v : E n, (∀ i, v i ∈ Icc (a i) (b i)) → p (y + t • v) v < 0 := by
  let B := {v : E n | ∀ i, v i ∈ Icc (a i) (b i)}
  have hb : IsCompact B := by
    let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
    have he : B = e ⁻¹' (Set.univ.pi fun i => Icc (a i) (b i)) := by
      ext v
      exact ⟨fun hv i _ => hv i, fun hv i => hv i (Set.mem_univ _)⟩
    rw [he]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  let P (z : (E n × ℝ) × E n) := (z.1.1 + z.1.2 • z.2, z.2)
  have hc : Continuous P := by unfold P; fun_prop
  have ho := isOpen_lt (hp.comp hc) (continuous_const (y := (0 : ℝ)))
  have hi : {(x, (0 : ℝ))} ×ˢ B ⊆ {z | Function.uncurry p (P z) < 0} := by
    rintro ⟨⟨y,t⟩, v⟩ ⟨h, hv⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (y,t) = (x,0) from h)
    simpa [P] using hx v hv
  obtain ⟨S, V, hS, _, hxS, hV, hSV⟩ := generalized_tube_lemma isCompact_singleton hb ho hi
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds (hxS (mem_singleton _)))
  refine ⟨ball x r, ball_mem_nhds _ hr, r / 2, by positivity, fun y hy t ht v hv => ?_⟩
  have hm : (y,t) ∈ ball (x, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ⟨hy, ht.2.trans_lt (by linarith)⟩
  exact hSV (a := ((y,t),v)) ⟨hsub hm, hV hv⟩

private lemma step {ρ : E n → ℝ} (hρ : Differentiable ℝ ρ) {y v : E n} (hy : ρ y < 0)
    {h : ℝ} (hh : 0 < h) (hd : ∀ t ∈ Ioo 0 h, fderiv ℝ ρ (y + t • v) v < 0) :
    ρ (y + h • v) < 0 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t => ρ (y + t • v))
    (fun t => fderiv ℝ ρ (y + t • v) v) hh
    (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun t _ => (hρ _).hasFDerivAt.comp_hasDerivAt t (hline t))
  have hneg := hd c hc
  rw [he, zero_smul, add_zero, sub_zero, div_lt_iff₀ hh, zero_mul] at hneg
  exact (sub_neg.mp hneg).trans hy

/-- Let `Ω = {ρ < 0}` for a `C¹` function with nonzero derivative wherever it vanishes.
At every point of the closure there is a neighborhood `U`, a positive scale `r`, and a
box with strictly ordered endpoints such that the rectangular hull of the box and its
half fits up to scale `r` at every point of `U ∩ Ω`. -/
public theorem exists_inward_box {ρ : E n → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hΩ : Ω = {z | ρ z < 0}) (hd : ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0)
    (hx : x ∈ closure Ω) :
    ∃ U ∈ 𝓝 x, ∃ r > (0 : ℝ), ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧
      ∀ y ∈ U ∩ Ω, Fits Ω y r (fun i => min (a i) (a i / 2))
        (fun i => max (b i) (b i / 2)) := by
  subst Ω
  have hx' : ρ x ≤ 0 := closure_minimal (fun _ h => le_of_lt h)
    (isClosed_le hρ.continuous continuous_const) hx
  rcases hx'.lt_or_eq with h | h
  · obtain ⟨U, hu, r, hr, hv⟩ := box_tube (a := fun _ => -1) (b := fun _ => 1) (x := x)
      (fun z _ => ρ z) (hρ.continuous.comp continuous_fst) (fun _ _ => h)
    refine ⟨U, hu, r, hr, fun _ => -1, fun _ => 1, fun _ => by norm_num, ?_⟩
    intro y hy t ht v hmem
    exact hv y hy.1 t ⟨ht.1.le, ht.2⟩ v (by norm_num at hmem; exact hmem)
  obtain ⟨a, b, hab, hv⟩ := negative_box _ (hd x h)
  obtain ⟨U, hu, r, hr, ht⟩ := box_tube (x := x) (fun z v => fderiv ℝ ρ z v)
    (((hρ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd) hv
  refine ⟨U, hu, r, hr, a, b, hab, ?_⟩
  intro y hy s hs v hmem
  exact step hρ.differentiable_one hy.2 hs.1 fun t ht' =>
    ht y hy.1 t ⟨ht'.1.le, ht'.2.le.trans hs.2⟩ v hmem

end

end MathlibExt.Analysis.BoxKernel
