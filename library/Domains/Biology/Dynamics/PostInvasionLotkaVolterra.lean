/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Post-invasion Lotka–Volterra approximation

Individual densities may change by order one. `postInvasionLotkaVolterra` needs only small
changes in cluster totals and small distances to the representative traits. The proof uses
two copies of the community to vary the arguments of the density Hessian independently.
-/

@[expose] public noncomputable section

open Set Filter Finset Metric
open scoped ContDiff Topology
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)

namespace Biology.TraitSubstitution

/-- A fitness rule on a trait set `S`, smooth at admissible traits for all real densities.
On nonnegative lists it depends only on the total density at each trait: equivalently, the
weighted sums of all functions of the trait determine fitness. Indeed one can test point
indicators, merge equal traits, delete zeros and permute the remaining list. -/
structure Fitness (S : Set ℝ) where
  /-- Per capita rate at a focal trait, given the resident traits and densities. -/
  eval : (ι : Type) → [Fintype ι] → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ
  /-- Smoothness on each finite component, including zero densities. -/
  smooth : ∀ {ι : Type} [Fintype ι] {z : ℝ} {s : ι → ℝ}, z ∈ S → (∀ i, s i ∈ S) →
    ∀ x, ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) × (ι → ℝ) ↦ eval ι q.1 q.2.1 q.2.2) (z, s, x)
  /-- Symmetry, deletion of zero slots and addition of weights at coinciding traits. -/
  congr : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {z : ℝ} {s x : ι → ℝ} {r y : κ → ℝ},
    z ∈ S → (∀ i, s i ∈ S) → (∀ j, r j ∈ S) → 0 ≤ x → 0 ≤ y →
    (∀ g : ℝ → ℝ, ∑ i, x i * g (s i) = ∑ j, y j * g (r j)) → eval ι z s x = eval κ z r y

variable {S : Set ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

-- A block records traits and the two endpoints of a density chord.
private abbrev Block (ι : Type) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

private def valid (S : Set ℝ) (a : Block ι) : Prop :=
  (∀ i, a.1 i ∈ S) ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2

private def balanced (a : Block ι) : Prop :=
  ∀ g : ℝ → ℝ, ∑ i, a.2.1 i * g (a.1 i) = ∑ i, a.2.2 i * g (a.1 i)

-- On two copies of the same block the two interpolations add to the full chord at `u + v`.
-- For a balanced block, changing its parameter has no effect on the pooled weights.
private def half (a : Block ι) (u : ℝ) : ι → ℝ :=
  fun i ↦ (1 / 2 - u) * a.2.1 i + u * a.2.2 i

private def pair (F : Fitness S) (z : ℝ) (a b : Block ι) (u v : ℝ) : ℝ :=
  F.eval (ι ⊕ ι) z (Sum.elim a.1 b.1) (Sum.elim (half a u) (half b v))

private def mixed (h : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun u ↦ deriv (h u) (t / 2)) (t / 2)

private abbrev Params (ι : Type) := ℝ × ℝ × Block ι × Block ι

private def curvature (F : Fitness S) (q : Params ι) : ℝ :=
  mixed (pair F q.1 q.2.2.1 q.2.2.2) q.2.1

private lemma smooth_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ → ℝ} {g : E → ℝ} {p : E}
    (hh : ContDiffAt ℝ ∞ (Function.uncurry h) (p, g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun q ↦ deriv (h q) (g q)) p := by
  exact (hh.fderiv hg (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma smooth_curvature (F : Fitness S) (q : Params ι) (hz : q.1 ∈ S)
    (ha : ∀ i, q.2.2.1.1 i ∈ S) (hb : ∀ i, q.2.2.2.1 i ∈ S) :
    ContDiffAt ℝ 2 (curvature F) q := by
  apply ContDiffAt.of_le (n := ∞) _ (by simp)
  refine smooth_partial (h := fun p : Params ι ↦ fun u ↦
    deriv (pair F p.1 p.2.2.1 p.2.2.2 u) (p.2.1 / 2)) (g := fun p ↦ p.2.1 / 2) ?_
    (by simp only [div_eq_mul_inv]; fun_prop)
  refine smooth_partial (h := fun p : Params ι × ℝ ↦
    pair F p.1.1 p.1.2.2.1 p.1.2.2.2 p.2) (g := fun p ↦ p.1.2.1 / 2) ?_
    (by simp only [div_eq_mul_inv]; fun_prop)
  have hs : ∀ i, Sum.elim q.2.2.1.1 q.2.2.2.1 i ∈ S := Sum.rec ha hb
  let f := fun p : (Params ι × ℝ) × ℝ ↦
    (p.1.1.1, Sum.elim p.1.1.2.2.1.1 p.1.1.2.2.2.1,
      Sum.elim (half p.1.1.2.2.1 p.1.2) (half p.1.1.2.2.2 p.2))
  have hf : ContDiff ℝ ∞ f := by
    refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_ ?_)
    · apply contDiff_pi.mpr
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    · apply contDiff_pi.mpr
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, half] <;> fun_prop
  exact (F.smooth hz hs _).comp (f := f) ((q, q.2.1 / 2), q.2.1 / 2) hf.contDiffAt

private lemma mixed_zero {h : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hh : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∀ v ∈ Ioo (0 : ℝ) (1 / 2), h u v = h (t / 2) v) :
    mixed h t = 0 := by
  have ht' : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 (t / 2) := Ioo_mem_nhds (by linarith [ht.1])
    (by linarith [ht.2])
  have he : (fun u ↦ deriv (h u) (t / 2)) =ᶠ[𝓝 (t / 2)] fun _ ↦ deriv (h (t / 2)) (t / 2) := by
    filter_upwards [ht'] with u hu
    exact (show h u =ᶠ[𝓝 (t / 2)] h (t / 2) from mem_of_superset ht' (hh u hu)).deriv_eq
  rw [mixed, he.deriv_eq, deriv_const]

private lemma mixed_diag {h : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ)
    (hh : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∀ v ∈ Ioo (0 : ℝ) (1 / 2), h u v = f (u + v)) :
    mixed h t = deriv (deriv f) t := by
  have ht' : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 (t / 2) := Ioo_mem_nhds (by linarith [ht.1])
    (by linarith [ht.2])
  have he : (fun u ↦ deriv (h u) (t / 2)) =ᶠ[𝓝 (t / 2)] fun u ↦ deriv f (u + t / 2) := by
    filter_upwards [ht'] with u hu
    have hv : h u =ᶠ[𝓝 (t / 2)] fun v ↦ f (u + v) := mem_of_superset ht' (hh u hu)
    rw [hv.deriv_eq, deriv_comp_const_add]
  rw [mixed, he.deriv_eq, deriv_comp_add_const, add_halves]

omit [Fintype ι] in
private lemma half_nonneg {a : Block ι} (ha : valid S a) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : 0 ≤ half a u := fun i ↦
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (ha.2.1 i)) (mul_nonneg hu.1.le (ha.2.2 i))

private lemma half_sum (a : Block ι) (h : balanced a) (g : ℝ → ℝ) (u : ℝ) :
    ∑ i, half a u i * g (a.1 i) = 1 / 2 * ∑ i, a.2.2 i * g (a.1 i) := by
  simp only [half, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, h g]
  ring

private lemma pair_eq (F : Fitness S) {z : ℝ} (hz : z ∈ S) {a b : Block ι}
    (ha : valid S a) (hb : valid S b) {u v u' v' : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) (hv : v ∈ Ioo (0 : ℝ) (1 / 2))
    (hu' : u' ∈ Ioo (0 : ℝ) (1 / 2)) (hv' : v' ∈ Ioo (0 : ℝ) (1 / 2))
    (ha' : u = u' ∨ balanced a) (hb' : v = v' ∨ balanced b) :
    pair F z a b u v = pair F z a b u' v' := by
  have hs : ∀ i, Sum.elim a.1 b.1 i ∈ S := Sum.rec ha.1 hb.1
  refine F.congr hz hs hs (Sum.rec (half_nonneg ha hu) (half_nonneg hb hv))
    (Sum.rec (half_nonneg ha hu') (half_nonneg hb hv')) ?_
  intro g
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rcases ha' with rfl | h
    · rfl
    · rw [half_sum a h, half_sum a h]
  · rcases hb' with rfl | h
    · rfl
    · rw [half_sum b h, half_sum b h]

private lemma curvature_zero (F : Fitness S) {z t : ℝ} (hz : z ∈ S) (ht : t ∈ Ioo (0 : ℝ) 1)
    {a b : Block ι} (ha : valid S a) (hb : valid S b) (h : balanced a ∨ balanced b) :
    curvature F (z, t, a, b) = 0 := by
  have ht' : t / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases h with h | h
  · exact mixed_zero ht fun _ hu _ hv ↦ pair_eq F hz ha hb hu hv ht' hv (.inr h) (.inl rfl)
  · have he : (fun u ↦ deriv (pair F z a b u) (t / 2)) =ᶠ[𝓝 (t / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      have hv : pair F z a b u =ᶠ[𝓝 (t / 2)] fun _ ↦ pair F z a b u (t / 2) := by
        filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with v hv
        exact pair_eq F hz ha hb hu hv hu ht' (.inl rfl) (.inr h)
      rw [hv.deriv_eq, deriv_const]
    simp only [curvature, mixed, he.deriv_eq, deriv_const]

private def pad (s x y : ι → ℝ) (r : κ → ℝ) : Block (ι ⊕ κ) :=
  (Sum.elim s r, Sum.elim x 0, Sum.elim y 0)

private lemma curvature_diag (F : Fitness S) {z t : ℝ} (hz : z ∈ S)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    {s x y : ι → ℝ} {r : κ → ℝ} (hs : ∀ i, s i ∈ S) (hr : ∀ j, r j ∈ S)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    curvature F (z, t, pad s x y r, pad s x y r) =
      deriv (deriv fun u : ℝ ↦ F.eval ι z s (x + u • (y - x))) t := by
  have ha : valid S (pad s x y r) := ⟨Sum.rec hs hr, Sum.rec hx (fun _ ↦ le_rfl),
    Sum.rec hy (fun _ ↦ le_rfl)⟩
  apply mixed_diag ht
  intro u hu v hv
  refine F.congr hz (Sum.rec ha.1 ha.1) hs
    (Sum.rec (half_nonneg ha hu) (half_nonneg ha hv)) ?_ ?_
  · intro i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [show x i + (u + v) * (y i - x i) = (1 - (u + v)) * x i + (u + v) * y i by ring]
    exact add_nonneg (mul_nonneg (by linarith [hu.2, hv.2]) (hx i))
      (mul_nonneg (add_nonneg hu.1.le hv.1.le) (hy i))
  · intro g
    simp only [pad, half, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, add_zero, zero_mul, sum_const_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring

-- Taylor expansion at the nonzero corner. Only that corner must belong to the compact set:
-- for small rectangles we use a compact neighborhood; for large ones boundedness suffices.
private lemma three_zeros {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ a b c : E, ∀ d : ℝ,
      a - x + (b - x) = c - x → ‖a - x‖ ≤ d → ‖b - x‖ ≤ d → ‖c - x‖ ≤ d →
      f a = 0 → f b = 0 → f c = 0 → |f x| ≤ d ^ 2 * C := by
  have ho : IsOpen {x | ContDiffAt ℝ 2 f x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦ ContDiffAt.eventually hx (by simp)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open ho (fun x hx ↦ hf x hx)
  have hd : ∀ x ∈ cthickening δ K, ContDiffAt ℝ 1 (fderiv ℝ f) x := fun x hx ↦
    (show ContDiffAt ℝ 2 f x from hsub hx).fderiv_right (by norm_num)
  obtain ⟨M, hM⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) fun x hx ↦
      ((hd x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := f) fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  let C := max 1 (max (3 * |M|) (N / δ ^ 2))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx a b c d e ha hb hc fa fb fc
  have hd₀ := (norm_nonneg _).trans ha
  by_cases h : d ≤ δ
  · have hball : closedBall x d ⊆ cthickening δ K :=
      (closedBall_subset_cthickening hx d).trans (cthickening_mono h _)
    have cv := convex_closedBall x d
    have hx' := mem_closedBall_self (x := x) hd₀
    have lin (y : E) (hy : ‖y - x‖ ≤ d) (fy : f y = 0) :
        |f x + fderiv ℝ f x (y - x)| ≤ |M| * d ^ 2 := by
      have hder (z) (hz : z ∈ closedBall x d) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ |M| * d := by
        have hm := cv.norm_image_sub_le_of_norm_fderiv_le
          (fun w hw ↦ (hd w (hball hw)).differentiableAt_one)
          (fun w hw ↦ (hM w (hball hw)).trans (le_abs_self M)) hx' hz
        exact hm.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz)
          (abs_nonneg _))
      have ht := cv.norm_image_sub_le_of_norm_fderiv_le'
        (fun w hw ↦ (show ContDiffAt ℝ 2 f w from hsub (hball hw)).differentiableAt (by simp))
        hder hx' (show y ∈ closedBall x d by simpa [mem_closedBall, dist_eq_norm] using hy)
      rw [fy, zero_sub, ← neg_add', norm_neg, Real.norm_eq_abs] at ht
      rw [sq, ← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    have he := congrArg (fderiv ℝ f x) e
    rw [map_add] at he
    have hle : |f x| ≤ d ^ 2 * (3 * |M|) := by
      have h₁ := abs_le.mp (lin a ha fa)
      have h₂ := abs_le.mp (lin b hb fb)
      have h₃ := abs_le.mp (lin c hc fc)
      rw [abs_le]
      constructor <;> linarith
    exact hle.trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  · have hN' : N / δ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    rw [← Real.norm_eq_abs]
    exact (hN x hx).trans (((div_le_iff₀' (by positivity)).mp hN').trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (le_of_not_ge h) 2) hC.le))

-- The parameter set is compact even when the trait space is disconnected.
private lemma curvature_bound (ι : Type) [Fintype ι] (F : Fitness S) (hS : IsCompact S)
    (η : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {z t : ℝ}, z ∈ S → t ∈ Ioo (0 : ℝ) 1 →
      ∀ a b : Block ι, valid S a → (∀ i, a.2.1 i ≤ η) → (∀ i, a.2.2 i ≤ η) →
        valid S b → balanced b → ∀ d, ‖b - a‖ ≤ d → |curvature F (z, t, a, a)| ≤ d ^ 2 * C := by
  let T := {s : ι → ℝ | ∀ i, s i ∈ S}
  let D := Icc (0 : ι → ℝ) (fun _ ↦ η)
  have hT : IsCompact T := isCompact_pi_infinite fun _ ↦ hS
  have hD : IsCompact D := isCompact_Icc
  have hA := hT.prod (hD.prod hD)
  obtain ⟨C, hC, H⟩ := three_zeros
    (hS.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hA.prod hA)))
    (f := curvature F) (fun q hq ↦ smooth_curvature F q hq.1 hq.2.2.1.1 hq.2.2.2.1)
  refine ⟨C, hC, ?_⟩
  intro z t hz ht a b ha h₁ h₂ hb hbal d hd
  have hmem : a ∈ T ×ˢ D ×ˢ D := ⟨ha.1, ⟨ha.2.1, h₁⟩, ha.2.2, h₂⟩
  refine H (z, t, a, a) ⟨hz, Ioo_subset_Icc_self ht, hmem, hmem⟩
    (z, t, a, b) (z, t, b, a) (z, t, b, b) d ?_ ?_ ?_ ?_
    (curvature_zero F hz ht ha hb (.inr hbal)) (curvature_zero F hz ht hb ha (.inl hbal))
    (curvature_zero F hz ht hb hb (.inl hbal))
  · simp [Prod.mk_sub_mk, Prod.mk_add_mk]
  all_goals simp [Prod.mk_sub_mk, hd]

variable [DecidableEq κ]

/-- The total densities of the fibers of `p`, with the Euclidean norm on the cluster space. -/
def totals (p : ι → κ) (x : ι → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ ∑ i with p i = j, x i

private lemma regroup (p : ι → κ) (x : ι → ℝ) (g : κ → ℝ) :
    ∑ i, x i * g (p i) = ∑ j, totals p x j * g j := by
  rw [← sum_fiberwise univ p (fun i ↦ x i * g (p i))]
  refine sum_congr rfl fun j _ ↦ ?_
  change _ = (∑ i with p i = j, x i) * g j
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

-- Keep all weights nonnegative, including in clusters of zero total density. An extra slot
-- at each representative makes up just the shortfall at whichever endpoint has less mass.
private lemma nearby_balanced (p : ι → κ) {s x y : ι → ℝ} {r : κ → ℝ} {d : ℝ}
    (hr : ∀ j, r j ∈ S) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hs : ∀ i, |s i - r (p i)| ≤ d) (hm : ‖totals p y - totals p x‖ ≤ d) :
    ∃ b : Block (ι ⊕ κ), valid S b ∧ balanced b ∧ ‖b - pad s x y r‖ ≤ d := by
  let Δ := fun j ↦ totals p y j - totals p x j
  let b : Block (ι ⊕ κ) := (Sum.elim (r ∘ p) r,
    Sum.elim x (fun j ↦ max (Δ j) 0), Sum.elim y (fun j ↦ max (-Δ j) 0))
  refine ⟨b, ⟨Sum.rec (fun i ↦ hr (p i)) hr, Sum.rec hx (fun _ ↦ le_max_right _ _),
    Sum.rec hy (fun _ ↦ le_max_right _ _)⟩, ?_, ?_⟩
  · intro g
    simp only [b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    rw [regroup p x (fun j ↦ g (r j)), regroup p y (fun j ↦ g (r j)),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← add_mul]
    congr 1
    unfold Δ
    rcases le_total (totals p x j) (totals p y j) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h))]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
      ring
  · have hm' (j : κ) : |Δ j| ≤ d := by
      simpa [Δ, Real.norm_eq_abs] using (PiLp.norm_apply_le (totals p y - totals p x) j).trans hm
    simp only [b, pad, norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, pi_norm_le_iff_of_nonneg hd]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | j)
      · simpa [abs_sub_comm, Real.norm_eq_abs] using hs i
      · simpa using hd
    · rintro (i | j)
      · simpa using hd
      · simpa [Real.norm_eq_abs, abs_of_nonneg (le_max_right (Δ j) 0)] using
          max_le (abs_le.mp (hm' j)).2 hd
    · rintro (i | j)
      · simpa using hd
      · simpa [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-Δ j) 0)] using
          max_le (neg_le.mp (abs_le.mp (hm' j)).1) hd

variable [DecidableEq ι]

/-- The interaction of phenotype `j` with `i` is the density derivative in coordinate `j`
of the fitness of `s i` at the reference state `x`. -/
def interaction (F : Fitness S) (s x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (F.eval ι (s i) s) x (Pi.single j 1)

/-- Fitness at `x` minus the interaction row applied to `x`. -/
def intrinsic (F : Fitness S) (s x : ι → ℝ) (i : ι) : ℝ :=
  F.eval ι (s i) s x - ∑ j, interaction F s x i j * x j

/-- Error in the affine approximation of per capita growth at `y` based at `x`. -/
def remainder (F : Fitness S) (s x y : ι → ℝ) (i : ι) : ℝ :=
  F.eval ι (s i) s y - F.eval ι (s i) s x - ∑ j, interaction F s x i j * (y j - x j)

private lemma remainder_eq (F : Fitness S) {s : ι → ℝ} (hs : ∀ i, s i ∈ S) (x y : ι → ℝ)
    (i : ι) : ∃ t ∈ Ioo (0 : ℝ) 1, remainder F s x y i =
      deriv (deriv fun u : ℝ ↦ F.eval ι (s i) s (x + u • (y - x))) t / 2 := by
  let g := F.eval ι (s i) s
  let f := fun u : ℝ ↦ g (x + u • (y - x))
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun w ↦
    (F.smooth (hs i) hs w).comp (f := fun w ↦ (s i, s, w)) w (by fun_prop)
  have hf : ContDiff ℝ ∞ f := hg.comp (f := fun u : ℝ ↦ x + u • (y - x)) (by fun_prop)
  have h₀ : deriv f 0 = ∑ j, interaction F s x i j * (y j - x j) := by
    have he : deriv f 0 = fderiv ℝ g x (y - x) := by
      have h := ((hg.differentiable (by simp)) (x + (0 : ℝ) • (y - x))).hasFDerivAt
      simpa [f, Function.comp_def] using
        (h.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x)).deriv
    rw [he]
    conv_lhs => rw [← univ_sum_single (y - x), map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    change fderiv ℝ g x (Pi.single j (y j - x j)) = fderiv ℝ g x (Pi.single j 1) * _
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 1)
    (x₀ := 0) (x := 1) zero_ne_one (hf.of_le (by simp)).contDiffOn
  rw [uIoo_of_lt zero_lt_one] at ht
  have hder := ((hf.differentiable (by simp)) 0).derivWithin
    ((uniqueDiffOn_uIcc (zero_ne_one : (0 : ℝ) ≠ 1)).uniqueDiffWithinAt left_mem_uIcc)
  rw [iteratedDeriv_succ, iteratedDeriv_one, show (1 : ℕ) = 0 + 1 from rfl,
    taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hder, h₀] at he
  refine ⟨t, ht, ?_⟩
  have h1 : f 1 = g y := by simp [f, add_sub_cancel]
  have h0 : f 0 = g x := by simp [f]
  rw [h1, h0] at he
  norm_num [Nat.factorial, smul_eq_mul, ← sub_sub] at he
  exact he

/-- **Post-invasion Lotka–Volterra approximation.** For a smooth fitness rule invariant
under permutation, zero padding and pooling equal traits on a compact real trait set,
fix a positive density bound `η`, a cluster map `p` and a positive `Cm`. Suppose each
trait is within `L ε` of its representative and the Euclidean displacement of cluster
totals is at most `Cm ε`. Uniformly in `ε ≥ 0`, the traits, and both density vectors in
`[0,η]`, the error in linearizing each fitness at `x` is bounded by `C ε²`. The vector
field at `y` is the Lotka–Volterra field with that interaction matrix and intrinsic rates,
plus the componentwise product of `y` and the fitness errors.

This pointwise form applies at every transient state with pre-invasion reference `x`
(including zero mutant density). It does not require stability or separation beyond the
stated bounds. One can take `L = 1` for direct threshold clustering or the number of
phenotypes for chains of threshold steps.

Source: H. C. Ito, U. Dieckmann and J. A. J. Metz, *Lotka–Volterra approximations for
evolutionary trait-substitution processes*, J. Math. Biol. 80 (2020), §2.1, axioms (i)–(v),
Eq. (2.3), and §3, Theorem 1, Eqs. (3.6a)–(3.6b) (not read; unverified). -/
theorem postInvasionLotkaVolterra (F : Fitness S) (hS : IsCompact S) (p : ι → κ)
    (η Cm L : ℝ) (hη : 0 < η) (hCm : 0 < Cm) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ (s : ι → ℝ) (r : κ → ℝ),
      (∀ i, s i ∈ S) → (∀ j, r j ∈ S) → (∀ i, |s i - r (p i)| ≤ ε * L) →
      ∀ x y : ι → ℝ, x ∈ Icc 0 (fun _ ↦ η) → y ∈ Icc 0 (fun _ ↦ η) →
      ‖totals p y - totals p x‖ ≤ ε * Cm → ∀ i,
        F.eval ι (s i) s y = F.eval ι (s i) s x +
          (∑ j, interaction F s x i j * (y j - x j)) + remainder F s x y i ∧
        |remainder F s x y i| ≤ ε ^ 2 * C ∧
        y i * F.eval ι (s i) s y = lvField (intrinsic F s x) (interaction F s x) y i +
          y i * remainder F s x y i := by
  obtain ⟨B, hB, H⟩ := curvature_bound (ι ⊕ κ) F hS η
  have hL : 0 < max L Cm := hCm.trans_le (le_max_right _ _)
  refine ⟨max L Cm ^ 2 * B, by positivity, ?_⟩
  intro ε hε s r hs hr hnear x y hx hy hm i
  refine ⟨by unfold remainder; ring, ?_, ?_⟩
  · let a := pad s x y r
    have ha : valid S a := ⟨Sum.rec hs hr, Sum.rec hx.1 (fun _ ↦ le_rfl),
      Sum.rec hy.1 (fun _ ↦ le_rfl)⟩
    obtain ⟨b, hb, hbal, hd⟩ := nearby_balanced p hr hx.1 hy.1 (mul_nonneg hε hL.le)
      (fun j ↦ (hnear j).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε))
      (hm.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε))
    obtain ⟨t, ht, he⟩ := remainder_eq F hs x y i
    have h := H (hs i) ht a b ha (Sum.rec hx.2 (fun _ ↦ hη.le))
      (Sum.rec hy.2 (fun _ ↦ hη.le)) hb hbal _ hd
    rw [he, ← curvature_diag F (hs i) ht hs hr hx.1 hy.1, abs_div, abs_of_pos (by norm_num :
      (0 : ℝ) < 2)]
    rw [mul_pow, mul_assoc] at h
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans h
  · simp only [lvField, intrinsic, remainder, mul_sub, sum_sub_distrib]
    ring

end Biology.TraitSubstitution
