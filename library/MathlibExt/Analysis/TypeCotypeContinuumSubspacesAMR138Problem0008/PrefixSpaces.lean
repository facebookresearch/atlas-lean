/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.LowTypeBlocks
public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.HighCotypeBlocks
import MathlibExt.Analysis.Normed.Module.DualDistanceFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Denumerable
import Mathlib.Tactic

/-!
# Placing finite blocks in a common space

A slot has one coordinate for each binary word of the given length. The two outgoing
choices at each level will use different orthogonal columns in the same eight slots.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

noncomputable section

/-- Slot indices for an incoming column and four outgoing columns. -/
abbrev Slot := Fin 4 × Bool

/-- The coordinate set at level `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The indexing type of a slot, bundling the level with the slot number. -/
abbrev Site := ℕ × Slot

/-- Coordinate vectors and continuous forms with disjoint supports across slots. -/
structure Frame (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  vec : ∀ s : Site, Word s.1 → X
  coord : ∀ s : Site, Word s.1 → (X →L[ℝ] ℝ)
  same : ∀ s i j, coord s i (vec s j) = if i = j then 1 else 0
  other : ∀ s t, s ≠ t → ∀ i j, coord s i (vec t j) = 0

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- All finite block sums and their limits. -/
def Frame.carrier (F : Frame X) : Submodule ℝ X :=
  (Submodule.span ℝ {x | ∃ s i, x = F.vec s i}).topologicalClosure

/-- A frame whose individual blocks have projection bound four on the closed span. -/
def Frame.Bounded (F : Frame X) : Prop :=
  ∀ s x, x ∈ F.carrier → ‖∑ j, F.coord s j x • F.vec s j‖ ≤ 4 * ‖x‖

open NormedSpace Finset MathlibExt.Analysis.Normed.Module.DualDistanceFormula

private lemma null_iff {K : Finset (X →L[ℝ] ℝ)} {x : X} :
    x ∈ nullSpace K ↔ ∀ φ ∈ K, φ x = 0 := by
  simp [nullSpace, Submodule.mem_iInf, LinearMap.mem_ker]

private lemma finite_cut (E : Submodule ℝ X) (hE : E.FG) :
    ∃ K : Finset (X →L[ℝ] ℝ), ∀ x ∈ E, ∀ y ∈ nullSpace K, ‖x‖ ≤ 2 * ‖x + y‖ := by
  classical
  have : FiniteDimensional ℝ E := (Submodule.fg_iff_finiteDimensional _).mp hE
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨s, hs, hfin, hnet⟩ :=
    (isCompact_sphere (0 : E) 1).finite_cover_balls (show (0 : ℝ) < 1 / 2 by norm_num)
  choose φ hp hφ using fun z : E => exists_dual_vector'' ℝ (z : X)
  refine ⟨hfin.toFinset.image φ, ?_⟩
  intro x hx y hy
  by_cases hx₀ : x = 0
  · rw [hx₀, norm_zero]; positivity
  have hx' := norm_pos_iff.mpr hx₀
  let v : E := ‖x‖⁻¹ • (⟨x, hx⟩ : E)
  have hv : v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hx'.ne'
  obtain ⟨z, hz, hvz⟩ := Set.mem_iUnion₂.mp (hnet hv)
  have h₁ : φ z y = 0 := null_iff.mp hy _ (mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩)
  have h₂ : φ z (z : X) = 1 := by
    have hh : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hs hz
    exact (show φ z (z : X) = ‖z‖ from hφ z).trans hh
  have h₃ (u : X) : φ z u ≤ ‖u‖ := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ((φ z).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (hp z)))
  have h₄ : φ z ((z : X) - v) < 1 / 2 := by
    apply lt_of_le_of_lt (h₃ _)
    change ‖z - v‖ < 1 / 2
    rw [← dist_eq_norm, dist_comm]; exact hvz
  rw [map_sub, h₂] at h₄
  have h₅ : φ z (v : X) = ‖x‖⁻¹ * φ z x := by simp [v, map_smul]
  have h₆ : 1 / 2 < ‖x‖⁻¹ * φ z x := by linarith only [h₄, h₅]
  rw [lt_inv_mul_iff₀ hx'] at h₆
  have h₇ := h₃ (x + y)
  rw [map_add, h₁] at h₇
  linarith only [h₆, h₇]

private structure Prefix (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  E : Submodule ℝ X
  K : Finset (X →L[ℝ] ℝ)
  fg : E.FG
  cut : ∀ x ∈ E, ∀ y ∈ nullSpace K, ‖x‖ ≤ 2 * ‖x + y‖

private lemma coordinates (S : Prefix X) {J : Type} [Finite J] [DecidableEq J]
    (v : J → X) (hv : ∀ i, v i ∈ nullSpace S.K) (hi : LinearIndependent ℝ v) (i : J) :
    ∃ φ : X →L[ℝ] ℝ, (∀ x ∈ S.E, φ x = 0) ∧ ∀ j, φ (v j) = if i = j then 1 else 0 := by
  let M := Submodule.span ℝ (v '' {i}ᶜ)
  let N := S.E ⊔ M
  have hM : M ≤ nullSpace S.K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, -, rfl⟩
    exact hv k
  have hN : v i ∉ N := by
    intro h
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp h
    have h₁ : x ∈ nullSpace S.K := by
      rw [show x = v i - y by rw [← he, add_sub_cancel_right]]
      exact Submodule.sub_mem _ (hv i) (hM hy)
    have h₂ := S.cut x hx (-x) (Submodule.neg_mem _ h₁)
    have hx₀ : x = 0 := by simpa using h₂
    rw [hx₀, zero_add] at he
    exact hi.notMem_span_image (s := {i}ᶜ) (by simp) (he ▸ hy)
  have hn : N.FG := S.fg.sup (Submodule.fg_span ((Set.toFinite _).image v))
  have : FiniteDimensional ℝ N := (Submodule.fg_iff_finiteDimensional _).mp hn
  obtain ⟨g, h₀, hg, -⟩ :=
    exists_annihilating_apply_eq_one_norm_eq_inv_infDist N N.isClosed_of_finiteDimensional hN
  refine ⟨g, fun x hx => h₀ x (Submodule.mem_sup_left hx), ?_⟩
  intro j
  by_cases e : i = j
  · subst j; simpa using hg
  have hj : v j ∈ N := Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_image_of_mem v (show j ∈ ({i}ᶜ : Set J) by simp [Ne.symm e])))
  simp [e, h₀ _ hj]

private structure Pick (S : Prefix X) (s : Site) (P : (Word s.1 → X) → Prop) where
  v : Word s.1 → X
  φ : Word s.1 → X →L[ℝ] ℝ
  good : P v
  inside : ∀ j, v j ∈ nullSpace S.K
  past : ∀ i x, x ∈ S.E → φ i x = 0
  pair : ∀ i j, φ i (v j) = if i = j then 1 else 0

private def Pick.next {S : Prefix X} {s : Site} {P : (Word s.1 → X) → Prop}
    (p : Pick S s P) : Prefix X := by
  classical
  let E := S.E ⊔ Submodule.span ℝ (Set.range p.v)
  have h : E.FG := S.fg.sup (Submodule.fg_span (Set.finite_range _))
  let K := (finite_cut E h).choose
  refine ⟨E, S.K ∪ univ.image p.φ ∪ K, h, ?_⟩
  intro x hx y hy
  refine (finite_cut E h).choose_spec x hx y (null_iff.mpr fun g hg => ?_)
  exact null_iff.mp hy _ (mem_union_right _ hg)

variable {s : Site} {Q : (Word s.1 → X) → Prop}

private lemma Pick.earlier {S : Prefix X} (p : Pick S s Q) : S.E ≤ p.next.E := le_sup_left

private lemma Pick.mem_next {S : Prefix X} (p : Pick S s Q) (i) : p.v i ∈ p.next.E :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self _))

private lemma Pick.later {S : Prefix X} (p : Pick S s Q) : nullSpace p.next.K ≤ nullSpace S.K := by
  classical
  intro x hx
  exact null_iff.mpr fun g hg => null_iff.mp hx _ (mem_union_left _ (mem_union_left _ hg))

private lemma Pick.future {S : Prefix X} (p : Pick S s Q) (i) (x)
    (hx : x ∈ nullSpace p.next.K) : p.φ i x = 0 := by
  classical
  exact null_iff.mp hx _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))

private lemma Pick.boundAux {S : Prefix X} (p : Pick S s Q) (x : X) (B : Prefix X)
    (hE : B.E = S.E ⊔ Submodule.span ℝ (Set.range p.v))
    (hK : nullSpace B.K ≤ nullSpace S.K)
    (hf : ∀ i z, z ∈ nullSpace B.K → p.φ i z = 0)
    (hx : x ∈ B.E ⊔ nullSpace B.K) :
    ‖∑ i, p.φ i x • p.v i‖ ≤ 4 * ‖x‖ := by
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have h₁ := B.cut u hu z hz
  rw [hE] at hu
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
  have hm : Submodule.span ℝ (Set.range p.v) ≤ nullSpace S.K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact p.inside i
  have h₂ := S.cut w hw (y + z) (Submodule.add_mem _ (hm hy) (hK hz))
  rw [← add_assoc] at h₂
  have h₃ : (∑ i, p.φ i (w + y + z) • p.v i) = y := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    apply sum_congr rfl
    intro i _
    simp [map_add, map_sum, map_smul, p.past i w hw, hf i z hz, p.pair]
  rw [h₃]
  have h₄ := norm_sub_le (w + y) w
  rw [add_sub_cancel_left] at h₄
  linarith only [h₁, h₂, h₄]

private lemma Pick.bound {S : Prefix X} (p : Pick S s Q) (x : X)
    (hx : x ∈ p.next.E ⊔ nullSpace p.next.K) :
    ‖∑ i, p.φ i x • p.v i‖ ≤ 4 * ‖x‖ :=
  p.boundAux x p.next rfl p.later p.future hx

private lemma place_chain (P : ∀ s : Site, (Word s.1 → X) → Prop) (e : Site ≃ ℕ)
    (chain : ℕ → Prefix X) (a : ∀ s : Site, Pick (chain (e s)) s (P s))
    (he : ∀ s, chain (e s + 1) = (a s).next) :
    ∃ F : Frame X, F.Bounded ∧ ∀ s, P s (F.vec s) := by
  have hE : Monotone (fun n => (chain n).E) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨s, rfl⟩ := e.surjective n
    rw [he]
    exact (a s).earlier
  have hK : Antitone (fun n => nullSpace (chain n).K) := by
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨s, rfl⟩ := e.surjective n
    rw [he]
    exact (a s).later
  have hpast (t s : Site) (h : e t < e s) (i) : (a t).v i ∈ (chain (e s)).E := by
    apply hE (show e t + 1 ≤ e s from h)
    change (a t).v i ∈ (chain (e t + 1)).E
    rw [he]
    exact (a t).mem_next i
  have hfuture (s t : Site) (h : e s < e t) (i) : (a t).v i ∈ nullSpace (a s).next.K := by
    rw [← he]
    exact hK (show e s + 1 ≤ e t from h) ((a t).inside i)
  have hother (s t : Site) (hst : s ≠ t) (i j) : (a s).φ i ((a t).v j) = 0 := by
    rcases lt_or_gt_of_ne (e.injective.ne hst) with hst' | hst'
    · exact (a s).future _ _ (hfuture s t hst' j)
    · exact (a s).past _ _ (hpast t s hst' j)
  let F : Frame X := ⟨fun s => (a s).v, fun s => (a s).φ, fun s => (a s).pair, hother⟩
  refine ⟨F, ?_, fun s => (a s).good⟩
  intro s
  let B := Submodule.span ℝ {x | ∃ t i, x = F.vec t i}
  have hB : B ≤ (a s).next.E ⊔ nullSpace (a s).next.K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, i, rfl⟩
    rcases lt_trichotomy (e t) (e s) with h' | h' | h'
    · exact Submodule.mem_sup_left ((a s).earlier (hpast t s h' i))
    · obtain rfl := e.injective h'
      exact Submodule.mem_sup_left ((a _).mem_next i)
    · exact Submodule.mem_sup_right (hfuture s t h' i)
  have hc : IsClosed {x : X | ‖∑ i, F.coord s i x • F.vec s i‖ ≤ 4 * ‖x‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  intro x hx
  change x ∈ (B.topologicalClosure : Set X) at hx
  rw [Submodule.topologicalClosure_coe] at hx
  exact closure_minimal (fun u hu => (a s).bound u (hB hu)) hc hx

/-- Any prescribed local properties on independent finite blocks realizable after finitely
many continuous equations can be realized simultaneously with bounded block projections. -/
theorem place (P : ∀ s : Site, (Word s.1 → X) → Prop)
    (h : ∀ (s : Site) (K : Finset (X →L[ℝ] ℝ)), ∃ v : Word s.1 → X,
      (∀ j, v j ∈ nullSpace K) ∧ LinearIndependent ℝ v ∧ P s v) :
    ∃ F : Frame X, F.Bounded ∧ ∀ s, P s (F.vec s) := by
  classical
  let _ := (nonempty_denumerable Site).some
  let e := Denumerable.eqv Site
  have avail (S : Prefix X) (s : Site) : Nonempty (Pick S s (P s)) := by
    obtain ⟨v, hv, hi, hP⟩ := h s S.K
    choose φ hφ hφ' using coordinates S v hv hi
    exact ⟨⟨v, φ, hP, hv, hφ, hφ'⟩⟩
  let f (S : Prefix X) (s : Site) := (avail S s).some
  let base : Prefix X := ⟨⊥, ∅, Submodule.fg_bot, by
    intro x hx y _
    have h₀ : x = 0 := by simpa using hx
    rw [h₀, norm_zero]; positivity⟩
  let chain : ℕ → Prefix X := Nat.rec base (fun n S => (f S (e.symm n)).next)
  refine place_chain P e chain (fun s => f (chain (e s)) s) fun s => ?_
  change (f (chain (e s)) (e.symm (e s))).next = _
  rw [e.symm_apply_apply]

end
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
