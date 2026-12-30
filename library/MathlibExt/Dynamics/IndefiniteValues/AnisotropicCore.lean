/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.NullEscape
public import MathlibExt.Dynamics.IndefiniteValues.MinimalObstruction
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# The case of a uniform gap in absolute value

Suppose an invertible frame has a Gram matrix with an independent
rational-linear image and its integer values scaled by a nonzero `τ`
avoid `(0,1)`. Assume for contradiction that the nonzero values are
bounded away from zero in absolute value. Expand all nonzero integer
null columns at once and pass to compact representatives. The limiting
family retains the gap on every nonzero integer column. A minimal shear
family inside it then contradicts `no_minimal_family`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private def safe (δ R : ℝ) (y : M3) : Prop :=
  ∀ z : Z3, z ≠ 0 → δ ≤ |quadForm (gram y) (realCol z)| ∨ R ≤ ‖y.mulVec (realCol z)‖

private def core (g : M3) (δ : ℝ) : Set M3 :=
  {y | gram y ∈ hull (gram g) ∧ ∀ z : Z3, z ≠ 0 → δ ≤ |quadForm (gram y) (realCol z)|}

private theorem safe_closed (g : M3) (δ R : ℝ) :
    IsClosed {y | gram y ∈ hull (gram g) ∧ safe δ R y} := by
  have hc : Continuous gram := by unfold gram pull; fun_prop
  change IsClosed ((gram ⁻¹' hull (gram g)) ∩ {y | safe δ R y})
  apply IsClosed.inter (isClosed_closure.preimage hc)
  simp only [safe, Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  have h1 : Continuous fun y => |quadForm (gram y) (realCol z)| := by unfold quadForm; fun_prop
  have h2 : Continuous fun y : M3 => ‖y.mulVec (realCol z)‖ := by fun_prop
  exact (isClosed_le continuous_const h1).union (isClosed_le continuous_const h2)

private theorem core_eq (g : M3) (δ : ℝ) :
    core g δ = ⋂ R : ℝ, {y | gram y ∈ hull (gram g) ∧ safe δ R y} := by
  ext y
  rw [Set.mem_iInter]
  refine ⟨fun h R => ⟨h.1, fun z hz => Or.inl (h.2 z hz)⟩, fun h => ?_⟩
  refine ⟨(h 0).1, fun z hz => ?_⟩
  exact ((h (‖y.mulVec (realCol z)‖ + 1)).2 z hz).resolve_right
    (not_le.mpr (lt_add_one _))

private theorem core_stable (g : M3) (δ : ℝ) : Stable Flow (core g δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [core_eq]
    exact isClosed_iInter (safe_closed _ _)
  · rintro _ y ⟨t, rfl⟩ hy
    have he : gram (shear t * y) = gram y := by rw [gram, pull_mul, J, pencil_shear]; rfl
    simpa only [core, Set.mem_ofPred_eq, he] using hy
  · intro y γ hy hγ
    have he : gram (y * γ) = pull (gram y) γ := pull_mul _ _ _
    refine ⟨he.symm ▸ hull_change hy.1 hγ, fun z hz => ?_⟩
    obtain ⟨w, hw, he'⟩ := hγ.nonzero hz
    rw [he, quadForm_congr, he']
    exact hy.2 _ hw

private theorem core_det {g y : M3} (h : gram y ∈ hull (gram g)) : |y.det| = |g.det| := by
  have he := (hull_invariants (gram_symm g) h).2
  rwa [gram_det, gram_det, sq_eq_sq_iff_abs_eq_abs] at he

private theorem safe_separation {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y, safe δ η y → Separated η y := by
  have hc : Continuous (fun v => |quadForm J v|) := by unfold quadForm; fun_prop
  have h : {v | |quadForm J v| < δ} ∈ nhds (0 : V3) :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp [quadForm, hδ])
  obtain ⟨η, hη, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨η, hη, fun y hy z hz => ?_⟩
  by_contra! hne
  have hl := (hy z hz).resolve_right hne.not_ge
  rw [gram, quadForm_congr] at hl
  exact hl.not_gt (hs (by simpa [Metric.mem_ball] using hne))

private theorem core_exists {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z : Z3, quadForm (gram g) (realCol z) ≠ 0 → δ ≤ |quadForm (gram g) (realCol z)|) :
    (core g δ).Nonempty ∧ Represented (core g δ) := by
  obtain ⟨η, hη, hsep⟩ := safe_separation hδ
  obtain ⟨C, hc, hrep⟩ := compact_representatives hη |g.det|
  refine ⟨?_, C, hc, fun y hy => hrep y (core_det hy.1)
    (hsep y (fun z hz => Or.inl (hy.2 z hz)))⟩
  let F (R : ℝ) := {y | gram y ∈ hull (gram g) ∧ safe δ R y}
  have hh (R : ℝ) : (C ∩ F R).Nonempty := by
    obtain ⟨f, hf, hh⟩ := null_escape hg hi (hη.trans_le (le_max_left η R))
    have hs : safe δ η f := by
      intro z hz
      by_cases he : quadForm (gram f) (realCol z) = 0
      · exact Or.inr ((le_max_left _ _).trans (hh z hz he))
      · rw [hf] at he ⊢
        exact Or.inl (hgap z he)
    have hmem : gram f ∈ hull (gram g) := subset_closure ⟨1, change_one, by rw [pull_one, hf]⟩
    obtain ⟨γ, hγ, hγ'⟩ := hrep f (core_det hmem) (hsep f hs)
    have he : gram (f * γ) = pull (gram f) γ := pull_mul _ _ _
    refine ⟨_, hγ', he.symm ▸ hull_change hmem hγ, fun z hz => ?_⟩
    obtain ⟨w, hw, e⟩ := hγ.nonzero hz
    rw [he, quadForm_congr, ← Matrix.mulVec_mulVec, e]
    by_cases he' : quadForm (gram f) (realCol w) = 0
    · exact Or.inr ((le_max_right _ _).trans (hh w hw he'))
    · rw [hf] at he' ⊢
      exact Or.inl (hgap w he')
  have hd : Directed (· ⊇ ·) F := by
    have hf {R S : ℝ} (h : R ≤ S) : F S ⊆ F R :=
      fun _ hx => ⟨hx.1, fun z hz => (hx.2 z hz).imp_right (h.trans ·)⟩
    exact fun a b => ⟨max a b, hf (le_max_left _ _), hf (le_max_right _ _)⟩
  rw [core_eq]
  by_contra h
  have hdj : Disjoint C (⋂ R, F R) := Set.disjoint_left.mpr fun x _ hx => h ⟨x, hx⟩
  obtain ⟨R, hR⟩ := hc.elim_directed_family_closed F (safe_closed _ _) hdj hd
  exact Set.not_disjoint_iff_nonempty_inter.mpr (hh R) hR

/-- For an invertible frame with an independent image of its Gram matrix,
if a nonzero multiple of its integer values avoids the open unit interval,
then nonzero values have arbitrarily small absolute value. -/
theorem small_nonzero {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    {τ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : Z3, quadForm (gram g) (realCol z) ≠ 0 ∧ |quadForm (gram g) (realCol z)| < δ := by
  by_contra! hgap
  obtain ⟨hne, hr⟩ := core_exists hg hi hδ hgap
  obtain ⟨Y, hy, hm⟩ := minimal_frames (core_stable g δ) hne hr
  apply no_minimal_family (gram_symm g) hi hτ ho hm (hr.subset hy) (fun _ h => (hy h).1)
  · intro y h
    exact abs_pos.mp ((abs_pos.mpr hg).trans_eq (core_det (hy h).1).symm)
  · intro y h z he
    by_contra hz
    have hl := (hy h).2 _ hz
    rw [he, abs_zero] at hl
    exact hδ.not_ge hl

end MathlibExt.Dynamics.IndefiniteValues
