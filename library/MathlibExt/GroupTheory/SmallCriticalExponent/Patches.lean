/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCriticalExponent.Concavity
public import MathlibExt.GroupTheory.SmallCriticalExponent.Descent
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-!
# Lifting across a level by finitely many invariant perturbations

Raise a function successively inside translates of small balls. At a given step the old
superlevel has convex slices inside the next ball, so its labels can be extended there.
Only finitely many bumps are needed to cover a compact set of representatives. The
perturbed function is used only for this step, not for the next level of descent.
-/

open Filter Set Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.LocalIncrement

variable {G E X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sum an ordinary bump over a locally finite family of translates of a coordinate ball.
The resulting function is positive exactly on the union of the translates. -/
public theorem orbit_bump (e : X → E ≃ₜ X)
    (hchange : ∀ x y (g : G), ContDiff ℝ 2 fun v => (e x).symm (g • e y v))
    (hfin : ∀ K : Set X, IsCompact K → ∀ y : X, ∃ s : Finset G,
      ∀ᶠ z in 𝓝 y, ∀ g ∉ s, g • z ∉ K) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ B : X → ℝ, Continuous B ∧ (∀ y, 0 ≤ B y) ∧ (∀ (g : G) y, B (g • y) = B y) ∧
      (∀ y, 0 < B y ↔ ∃ g : G, g • y ∈ e x '' ball 0 r) ∧
      ∀ y, ContDiff ℝ 2 (B ∘ e y) := by
  let b : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (g : G) (z : X) := b ((e x).symm (g • z))
  let B (z : X) := ∑' g, f g z
  have nn (g z) : 0 ≤ f g z := b.nonneg
  have supp (y) : ∃ s : Finset G, ∀ᶠ z in 𝓝 y, ∀ g ∉ s, f g z = 0 := by
    obtain ⟨s, hs⟩ := hfin _ ((isCompact_closedBall 0 r).image (e x).continuous) y
    refine ⟨s, ?_⟩
    filter_upwards [hs] with z hz g hg
    apply b.zero_of_le_dist
    exact le_of_not_gt fun h => hz g hg ⟨_, ball_subset_closedBall h, (e x).apply_symm_apply _⟩
  have smooth (y) : ContDiff ℝ 2 (B ∘ e y) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    obtain ⟨s, hs⟩ := supp (e y v)
    have h : ContDiff ℝ 2 fun u => ∑ g ∈ s, f g (e y u) :=
      ContDiff.sum fun g _ => b.contDiff.comp (hchange x y g)
    apply h.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(e y).continuous.continuousAt.eventually hs] with u hu
    exact tsum_eq_sum hu
  have cont : Continuous B := by
    simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using
      (smooth x).continuous.comp (e x).symm.continuous
  refine ⟨B, cont, fun y => tsum_nonneg fun g => nn g y, ?_, ?_, smooth⟩
  · intro g y
    simpa only [B, f, Equiv.coe_mulRight, mul_smul] using
      (Equiv.mulRight g).tsum_eq (fun k => f k y)
  · intro y
    constructor
    · intro h
      by_contra! hn
      have hz (g : G) : f g y = 0 := b.zero_of_le_dist (le_of_not_gt fun h =>
        hn g ⟨_, h, (e x).apply_symm_apply _⟩)
      simp [B, hz] at h
    · rintro ⟨g, v, hv, he⟩
      obtain ⟨s, hs⟩ := supp y
      refine (summable_of_ne_finset_zero hs.self_of_nhds).tsum_pos (fun k => nn k y) g ?_
      unfold f
      rw [← he, Homeomorph.symm_apply_apply]
      exact b.pos_of_mem_ball hv

variable [ContinuousConstSMul G X] {a : X → G} {F : X → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem lift_bumps (e : X → E ≃ₜ X) (r : X → ℝ) (l : X → E →L[ℝ] ℝ)
    (sep : ∀ i y (g k : G), g • y ∈ e i '' ball 0 (r i) →
      k • y ∈ e i '' ball 0 (r i) → g = k)
    (slices : ∀ i (f : E → ℝ), ContDiff ℝ 2 f → ∀ᶠ t : ℝ in 𝓝 0, ∀ c u : ℝ,
      Convex ℝ {v ∈ {v ∈ ball 0 (r i) | c < F (e i v) + t * f v} | l i v = u})
    (B : X → X → ℝ) (hB : ∀ i, Continuous (B i)) (hn : ∀ i y, 0 ≤ B i y)
    (hi : ∀ i (g : G) y, B i (g • y) = B i y)
    (hp : ∀ i y, 0 < B i y ↔ ∃ g : G, g • y ∈ e i '' ball 0 (r i))
    (hs : ∀ i j, ContDiff ℝ 2 (B i ∘ e j))
    (ha : ∀ (g : G) x, a (g • x) = g * a x) (hF : Continuous F)
    (hInv : ∀ (g : G) x, F (g • x) = F x)
    (c : ℝ) (d) (hd : LiftOn a d {x | c < F x}) (s : Finset X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ D, LiftOn a D {y | c < F y + t * ∑ i ∈ s, B i y} ∧
      ∀ y, c < F y → D y = d y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => ⟨d, by simpa using hd, fun _ _ => rfl⟩
  | @insert i s his ih =>
    let b (y) := ∑ j ∈ s, B j y
    have hsm : ContDiff ℝ 2 (b ∘ e i) := ContDiff.sum fun j _ => hs j i
    filter_upwards [ih, self_mem_nhdsWithin,
      (slices i _ hsm).filter_mono nhdsWithin_le_nhds] with t ht ht0 hsli
    obtain ⟨D, hD, eq⟩ := ht
    have ht' : 0 < t := ht0
    let S := {y | c < F y + t * b y}
    let U := ball (0 : E) (r i)
    have hS : IsOpen S := isOpen_lt continuous_const
      (hF.add (continuous_const.mul (continuous_finsetSum _ fun j _ => hB j)))
    have hI (g : G) (y) (hy : y ∈ S) : g • y ∈ S := by
      simpa only [S, mem_ofPred_eq, hInv, b, hi] using hy
    have overlap : e i '' (U ∩ (e i) ⁻¹' S) = S ∩ (e i '' U) := by
      rw [image_inter_preimage, inter_comm]
    have lab : ∃ b, ∀ y ∈ S ∩ (e i '' U), RealizesAt D b y := by
      rw [← overlap]
      apply exists_label _ (isOpen_ball.inter (hS.preimage (e i).continuous)) (l i) (hsli c)
      rw [overlap]
      exact fun y hy => hD.localOn y hy.1
    obtain ⟨D', hd', eq'⟩ := hD.extend ha hS hI ((e i).isOpenMap U isOpen_ball) (sep i) lab
    refine ⟨D', hd'.mono ?_, fun y hy => ?_⟩
    · intro y hy
      by_cases h : 0 < B i y
      · exact Or.inr ((hp i y).mp h)
      · have he := le_antisymm (le_of_not_gt h) (hn i y)
        left
        simpa only [mem_ofPred_eq, Finset.sum_insert his, he, zero_add] using hy
    · have hnn : 0 ≤ b y := Finset.sum_nonneg fun j _ => hn j y
      exact (eq' y (hy.trans_le (le_add_of_nonneg_right (mul_nonneg ht'.le hnn)))).trans (eq y hy)

/-- A free properly discontinuous action is free as a group if it preserves a bounded
positive function with compact superlevels modulo the action and negative two-plane traces
in centered smooth coordinates. The hypotheses on the action are stated as local separation
and finiteness of translates meeting a compact set near any given point. -/
public theorem free_of_negative_trace (e : X → E ≃ₜ X) (o : X)
    (he : ∀ x, e x 0 = x)
    (hchange : ∀ x y (g : G), ContDiff ℝ 2 fun v => (e x).symm (g • e y v))
    (hfin : ∀ K : Set X, IsCompact K → ∀ y : X, ∃ s : Finset G,
      ∀ᶠ z in 𝓝 y, ∀ g ∉ s, g • z ∉ K)
    (hsep : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y (g k : G), g • y ∈ U → k • y ∈ U → g = k)
    (hp : ∀ x, 0 < F x) (hInv : ∀ (g : G) x, F (g • x) = F x)
    (hb : ∃ M, 0 ≤ M ∧ ∀ x, F x ≤ M)
    (hrep : ∀ t : ℝ, 0 < t → ∃ K : Set X, IsCompact K ∧ K.Nonempty ∧
      ∀ y, t < F y → ∃ g : G, g • y ∈ K)
    (hsmooth : ∀ x, ContDiff ℝ 2 (F ∘ e x))
    (htr : ∀ x (v w : E), ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫ = 0 →
      fderiv ℝ (fderiv ℝ (F ∘ e x)) 0 v v + fderiv ℝ (fderiv ℝ (F ∘ e x)) 0 w w < 0) :
    IsFreeGroup G := by
  classical
  have hF : Continuous F := by
    simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using
      (hsmooth o).continuous.comp (e o).symm.continuous
  obtain ⟨a, ha⟩ := exists_orbit_label (G := G) (X := X) (by
    intro x g k hg
    obtain ⟨U, _, h, hs⟩ := hsep (g • x)
    exact hs x g k h (hg ▸ h))
  choose l R hR hslice using fun x => stable_slices (hsmooth x) (htr x)
  have radius (i) : ∃ r : ℝ, 0 < r ∧ r ≤ R i ∧ ∀ y (g k : G),
      g • y ∈ e i '' ball 0 r → k • y ∈ e i '' ball 0 r → g = k := by
    obtain ⟨U, ho, hu, hs⟩ := hsep i
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp ((ho.preimage (e i).continuous).mem_nhds
      (show (0 : E) ∈ e i ⁻¹' U by simpa [he] using hu))
    have sub : e i '' ball 0 (min r (R i)) ⊆ U := image_subset_iff.mpr
      ((ball_subset_ball (min_le_left _ _)).trans hr')
    exact ⟨_, lt_min hr (hR i), min_le_right _ _, fun y g k hg hk => hs y g k (sub hg) (sub hk)⟩
  choose r hr hr' sep using radius
  choose B hB hn hi hpos hs using fun i => orbit_bump e hchange hfin i (hr i)
  have slices (i) (f : E → ℝ) (h : ContDiff ℝ 2 f) :=
    (hslice i f h).mono fun _ ht => ht _ (hr' i)
  suffices ∃ d, LiftOn a d univ by
    obtain ⟨_, hd⟩ := this
    exact hd.isFreeGroup ha (e o)
  apply exists_lift_of_descent hF hp hInv hb
  intro c hc d hd
  obtain ⟨K, hK, hne, hk⟩ := hrep _ (half_pos hc)
  obtain ⟨s, hcov⟩ := hK.elim_finite_subcover (fun i => e i '' ball 0 (r i))
    (fun i => (e i).isOpenMap _ isOpen_ball) (fun x _ => mem_iUnion.mpr
      ⟨x, 0, mem_ball_self (hr x), he x⟩)
  let b (y) := ∑ i ∈ s, B i y
  have hcB : Continuous b := continuous_finsetSum _ fun i _ => hB i
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hcB.continuousOn
  obtain ⟨i, his⟩ := mem_iUnion.mp (hcov hz)
  obtain ⟨his, hz'⟩ := mem_iUnion.mp his
  have hzpos : 0 < b z := Finset.sum_pos' (fun j _ => hn j z)
    ⟨i, his, (hpos i z).mpr ⟨1, by rwa [one_smul]⟩⟩
  obtain ⟨t, ⟨D, hD, eq⟩, ht⟩ := ((lift_bumps e r l sep slices B hB hn hi hpos hs ha hF hInv
    c d hd s).and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  let δ := min (c / 2) (t * b z)
  have hdpos : 0 < δ := lt_min (half_pos hc) (mul_pos ht' hzpos)
  have hlow : c / 2 ≤ c - δ := by linarith [show δ ≤ c / 2 from min_le_left _ _]
  refine ⟨c - δ, (half_pos hc).le.trans hlow, sub_lt_self c hdpos, D, hD.mono ?_, eq⟩
  intro y hy
  change c - δ < F y at hy
  obtain ⟨g, hg⟩ := hk y (hlow.trans_lt hy)
  have hby : b z ≤ b y := by simpa only [b, hi] using (show b z ≤ b (g • y) from hmin hg)
  have hle : δ ≤ t * b y := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hby ht'.le)
  change c < F y + t * b y
  linarith

end MathlibExt.LocalIncrement
