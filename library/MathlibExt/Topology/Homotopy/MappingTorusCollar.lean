/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.MappingTorusSeam
public import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Tactic

/-! # The seam and the open cylinder in the mapping torus -/
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval
namespace MappingTorusPresentation
namespace Collar
universe u
variable {X : Type u} [TopologicalSpace X] (f : C(X, X))
local notation "half" => (⟨1 / 2, by constructor <;> norm_num⟩ : I)
private lemma half0 : half ≠ 0 := fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)
private lemma half1 : half ≠ 1 := fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 1) (congrArg Subtype.val h)
public def seamSet : Set (coequalizer bottom (top f) : TopCat.{u}) :=
  (range fun x ↦ cylinder f (half, x))ᶜ
public def middleSet : Set (coequalizer bottom (top f) : TopCat.{u}) := (range (fiber f))ᶜ
public theorem pre_seam (p : I × X) : cylinder f p ∈ seamSet f ↔ p.1 ≠ half := by
  constructor
  · intro h e; exact h ⟨p.2, congrArg (cylinder f) (Prod.ext e.symm rfl)⟩
  · rintro h ⟨x, e⟩; rw [cylinder_eq, ite_eq_right half0] at e; split_ifs at e with k
    · exact half1 (congrArg Prod.fst e)
    · exact h (congrArg Prod.fst e.symm)
public theorem pre_middle (p : I × X) : cylinder f p ∈ middleSet f ↔ p.1 ≠ 0 ∧ p.1 ≠ 1 := by
  constructor
  · intro h; constructor
    · intro e; exact h ⟨f p.2, (fiber_apply ..).trans ((ends ..).symm.trans (congrArg (cylinder f)
        (Prod.ext e.symm rfl)))⟩
    · intro e; exact h ⟨p.2, (fiber_apply ..).trans (congrArg (cylinder f) (Prod.ext e.symm rfl))⟩
  · rintro ⟨h0, h1⟩ ⟨x, e⟩
    rw [fiber_apply, cylinder_eq, ite_eq_right one_ne_zero, ite_eq_right h0] at e
    exact h1 (congrArg Prod.fst e.symm)
/-- **Two open sets cover the mapping torus of a continuous self-map.**
The complement of the time-one-half slice and the complement of the time-one fiber
are open, and together they cover the quotient.

Source: Derived for the presentations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 11, p. 53. -/
public theorem opens : IsOpen (seamSet f) ∧ IsOpen
    (middleSet f) ∧ seamSet f ∪ middleSet f = univ := by
  have hu : (cylinder f) ⁻¹' seamSet f = Prod.fst ⁻¹' {half}ᶜ := Set.ext (pre_seam f)
  have hv : (cylinder f) ⁻¹' middleSet f = Prod.fst ⁻¹' ({0}ᶜ ∩ {1}ᶜ : Set I) :=
    Set.ext (pre_middle f)
  refine ⟨(cylinder_quotient f).isOpen_preimage.mp
    (hu ▸ isClosed_singleton.isOpen_compl.preimage continuous_fst),
    (cylinder_quotient f).isOpen_preimage.mp (hv ▸
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl).preimage
        continuous_fst), ?_⟩
  apply eq_univ_of_forall; intro z; obtain ⟨p, rfl⟩ := (cylinder_quotient f).surjective z
  by_cases e : p.1 = half
  · exact Or.inr ((pre_middle f p).mpr ⟨e ▸ half0, e ▸ half1⟩)
  · exact Or.inl ((pre_seam f p).mpr e)

public def middleHomeo : ↥(cylinder f ⁻¹' middleSet f) ≃ₜ middleSet f := by
  let q := (cylinder f).restrictPreimage (middleSet f)
  have h : IsHomeomorph q := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(cylinder_quotient f).restrictPreimage_isOpen (opens f).2.1, by
      intro a b eq; have e := (cylinder_eq ..).mp (congrArg Subtype.val eq)
      rw [ite_eq_right ((pre_middle f _).mp a.2).1, ite_eq_right ((pre_middle f _).mp b.2).1] at e
      exact Subtype.ext e⟩
  exact h.isEmbedding.toHomeomorphOfSurjective h.surjective
public theorem middleHomeo_apply (p : ↥(cylinder f ⁻¹' middleSet f)) :
    (middleHomeo f p).val = cylinder f p.val := by unfold middleHomeo; rfl

@[expose]
public def low : Set ↥(cylinder f ⁻¹' seamSet f) := {p | p.val.1 < half}
public instance lowDecidable (p : ↥(cylinder f ⁻¹' seamSet f)) : Decidable (p ∈ low f) :=
  inferInstanceAs (Decidable (p.val.1 < half))
public theorem low_clopen : IsClopen (low f) := by
  have ht : Continuous (fun p : ↥(cylinder f ⁻¹' seamSet f) ↦ p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_lt ht continuous_const⟩
  have eq : (low f)ᶜ = {p | half < p.val.1} := by
    ext p; change ¬ p.val.1 < half ↔ half < p.val.1
    exact ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ((pre_seam ..).mp p.2)),
      fun h ↦ not_lt_of_ge h.le⟩
  rw [eq]; exact isOpen_lt continuous_const ht
private def pick (p : ↥(cylinder f ⁻¹' seamSet f)) : X := if p ∈ low f then f p.val.2 else p.val.2
private def pickMap : C(↥(cylinder f ⁻¹' seamSet f), X) := ⟨pick f, by
  apply Continuous.if _ (f.continuous.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_snd.comp continuous_subtype_val)
  intro x hx; change x ∈ frontier (low f) at hx
  exact False.elim ((low_clopen f).frontier_eq ▸ hx : x ∈ (∅ : Set _))⟩
public def nearEnd : C(↥(cylinder f ⁻¹' seamSet f), I × X) :=
  ⟨fun p ↦ (if p ∈ low f then 0 else 1, p.val.2), by
    apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
    apply Continuous.if _ continuous_const continuous_const
    intro x hx; change x ∈ frontier (low f) at hx
    exact False.elim ((low_clopen f).frontier_eq ▸ hx : x ∈ (∅ : Set _))⟩
public theorem nearEnd_apply (p : ↥(cylinder f ⁻¹' seamSet f)) : nearEnd f p = (if p ∈ low f then
    (0 : I) else 1, p.val.2) := by unfold nearEnd; rfl
private lemma low_zero (p : ↥(cylinder f ⁻¹' seamSet f)) (e : p.val.1 = 0) : p ∈ low f := by
  change p.val.1 < half; rw [e]; exact lt_of_le_of_ne bot_le (Ne.symm half0)
private lemma high_one (p : ↥(cylinder f ⁻¹' seamSet f)) (e : p.val.1 = 1) : p ∉ low f := by
  change ¬ p.val.1 < half; rw [e]; exact not_lt_of_ge le_top
private lemma pick_ok {a b : ↥(cylinder f ⁻¹' seamSet f)}
    (eq : cylinder f a.val = cylinder f b.val) : pick f a = pick f b := by
  have e := (cylinder_eq ..).mp eq
  split_ifs at e with h k k
  · rw [pick, pick, ite_eq_left (low_zero f a h), ite_eq_left (low_zero f b k)]
    exact congrArg Prod.snd e
  · have u : b.val.1 = 1 := (congrArg Prod.fst e).symm
    rw [pick, pick, ite_eq_left (low_zero f a h), ite_eq_right (high_one f b u)]
    exact congrArg Prod.snd e
  · have u : a.val.1 = 1 := congrArg Prod.fst e
    rw [pick, pick, ite_eq_left (low_zero f b k), ite_eq_right (high_one f a u)]
    exact congrArg Prod.snd e
  · exact congrArg (pick f) (Subtype.ext e)
private def q := (cylinder f).restrictPreimage (seamSet f)
private lemma quot : IsQuotientMap (q f) :=
  (cylinder_quotient f).restrictPreimage_isOpen (opens f).1
private lemma read_ok : FactorsThrough (pickMap f) (q f) :=
  fun _ _ e ↦ pick_ok f (congrArg Subtype.val e)
public def readSeam : C(seamSet f, X) := (quot f).lift (pickMap f) (read_ok f)
public theorem readSeam_at (p : ↥(cylinder f ⁻¹' seamSet f)) : readSeam f
    ⟨cylinder f p.val, p.2⟩ = if p ∈ low f then f p.val.2 else p.val.2 := by
  exact DFunLike.congr_fun ((quot f).lift_comp (pickMap f) (read_ok f)) p

private def rawSlide : (nearEnd f).Homotopy (ContinuousMap.subtypeVal
    (cylinder f ⁻¹' seamSet f)) where
  toFun p := (Icc.convexComb (nearEnd f p.2).1 p.2.val.1 p.1, p.2.val.2)
  continuous_toFun := by unfold Icc.convexComb; fun_prop
  map_zero_left p := by rw [Icc.convexComb_zero, nearEnd_apply]
  map_one_left p := by rw [Icc.convexComb_one]; rfl
public def spoke (p : ↥(cylinder f ⁻¹' seamSet f)) := (rawSlide f).evalAt p
public theorem spoke_apply (p : ↥(cylinder f ⁻¹' seamSet f)) (t : I) : spoke f p t =
    (Icc.convexComb (nearEnd f p).1 p.val.1 t, p.val.2) := by unfold spoke rawSlide; rfl
private lemma spoke_const (p : ↥(cylinder f ⁻¹' seamSet f)) (h : p.val.1 = 0 ∨ p.val.1 = 1)
    (t : I) :
    spoke f p t = p.val := by
  rw [spoke_apply, nearEnd_apply]; refine Prod.ext ?_ rfl
  change Icc.convexComb _ _ _ = _; rcases h with e | e
  · rw [ite_eq_left (low_zero f p e), e, Icc.convexComb_eq]
  · rw [ite_eq_right (high_one f p e), e, Icc.convexComb_eq]
private lemma collisions {p r : I × X} (eq : cylinder f p = cylinder f r) : p = r ∨
    (p.1 = 0 ∨ p.1 = 1) ∧ (r.1 = 0 ∨ r.1 = 1) := by
  have e := (cylinder_eq ..).mp eq; split_ifs at e with h k k
  · exact Or.inr ⟨Or.inl h, Or.inl k⟩
  · exact Or.inr ⟨Or.inl h, Or.inr (congrArg Prod.fst e).symm⟩
  · exact Or.inr ⟨Or.inr (congrArg Prod.fst e), Or.inl k⟩
  · exact Or.inl e
private def onTime : C(I × ↥(cylinder f ⁻¹' seamSet f), (coequalizer bottom
    (top f) : TopCat.{u})) :=
  (cylinder f).comp (rawSlide f).toContinuousMap
private def tick := (ContinuousMap.id I).prodMap (q f)
private lemma tickQ : IsQuotientMap (tick f) := (quot f).prodMap_right
private lemma time_ok : FactorsThrough (onTime f) (tick f) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ e; obtain rfl : s = t := congrArg Prod.fst e
  have eq : cylinder f a.val = cylinder f b.val := congrArg (fun z : I × seamSet f ↦ z.2.val) e
  rcases collisions f eq with h | ⟨ha, hb⟩
  · obtain rfl : a = b := Subtype.ext h; rfl
  · change cylinder f (spoke f a s) = cylinder f (spoke f b s)
    rw [spoke_const f a ha, spoke_const f b hb]; exact eq
private def motion := (tickQ f).lift (onTime f) (time_ok f)
private lemma motion_at (s : I) (p : ↥(cylinder f ⁻¹' seamSet f)) : motion f
    (s, q f p) = cylinder f (spoke f p s) :=
  DFunLike.congr_fun ((tickQ f).lift_comp _ (time_ok f)) (s, p)
public def seamMotion : ((fiber f).comp (readSeam f)).Homotopy (ContinuousMap.subtypeVal
    (seamSet f)) where
  toFun := motion f
  continuous_toFun := (motion f).continuous
  map_zero_left z := by
    obtain ⟨p, rfl⟩ := (quot f).surjective z; rw [motion_at, (spoke f p).source]
    change cylinder f (nearEnd f p) = fiber f (readSeam f ⟨cylinder f p.val, p.2⟩)
    rw [nearEnd_apply, readSeam_at, fiber_apply]; split_ifs; exacts [ends f p.val.2, rfl]
  map_one_left z := by
    obtain ⟨p, rfl⟩ := (quot f).surjective z; rw [motion_at, (spoke f p).target]; rfl
public theorem seamMotion_at (p : ↥(cylinder f ⁻¹' seamSet f)) (s : I) :
    seamMotion f (s, ⟨cylinder f p.val, p.2⟩) = cylinder f (spoke f p s) := motion_at ..
public theorem spoke_stationary {p r : ↥(cylinder f ⁻¹' seamSet f)}
    (h : cylinder f p.val = cylinder f r.val) (ne : p ≠ r) :
    (∀ s, spoke f p s = p.val) ∧ (∀ s, spoke f r s = r.val) := by
  rcases collisions f h with e | ⟨a, b⟩
  · exact (ne (Subtype.ext e)).elim
  · exact ⟨spoke_const f p a, spoke_const f r b⟩
public def spokeHomotopy : (nearEnd f).Homotopy (ContinuousMap.subtypeVal
    (cylinder f ⁻¹' seamSet f)) := rawSlide f
public theorem spokeHomotopy_at (p : ↥(cylinder f ⁻¹' seamSet f)) (s : I) : spokeHomotopy f
    (s, p) = spoke f p s := by unfold spokeHomotopy spoke; rfl

end Collar
end MappingTorusPresentation
end
