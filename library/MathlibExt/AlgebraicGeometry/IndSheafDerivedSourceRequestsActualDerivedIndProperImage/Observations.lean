/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Observations of sections in a graded presheaf

Consider presheaves of vector spaces indexed by the integers, with maps between degrees
and a separate observation in each degree. Intersect the kernels of observations after
all finite sequences of restrictions, degree maps and chosen linear partial inverses.
The resulting subspaces admit primitives locally whenever a primitive exists in the
ambient stalk. The observations need no compatibility with the degree maps.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafObservations

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Cardinal

variable {k : Type} [Field k] {X : TopCat.{0}}

private lemma exists_retraction_on_range {V W : ModuleCat.{0} k} (f : V ⟶ W) :
    ∃ h : W →ₗ[k] V, ∀ v : V, f (h (f v)) = f v := by
  obtain ⟨s, hs⟩ := f.hom.rangeRestrict.exists_rightInverse_of_surjective
    f.hom.range_rangeRestrict
  obtain ⟨h, hh⟩ := s.exists_extend
  refine ⟨h, fun v => ?_⟩
  have e := LinearMap.congr_fun hh (f.hom.rangeRestrict v)
  change h (f v) = s (f.hom.rangeRestrict v) at e
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.hom.rangeRestrict v))

variable {A B : ℤ → X.Presheaf (ModuleCat.{0} k)}
  (d : ∀ i j, A i ⟶ A j) (φ : ∀ i, A i ⟶ B i)

/-- A linear partial inverse to the map from degree `i` to `j` on `U`, chosen independently
on each open. Its composite with the forward map fixes the forward map's range. -/
public def back (i j : ℤ) (U : Opens X) :
    (A j).obj (op U) →ₗ[k] (A i).obj (op U) :=
  (exists_retraction_on_range ((d i j).app (op U))).choose

private abbrev Letter (X : TopCat.{0}) := Opens X ⊕ ℤ ⊕ ℤ

private abbrev sections (A : ℤ → X.Presheaf (ModuleCat.{0} k)) (p : ℤ × Opens X) :=
  (A p.1).obj (op p.2)

private def step (p : ℤ × Opens X) :
    Letter X → Σ q : ℤ × Opens X, sections A p →ₗ[k] sections A q
  | .inl V => by
    classical
    exact ⟨(p.1, V), if h : V ≤ p.2 then ((A p.1).map (homOfLE h).op).hom else 0⟩
  | .inr (.inl j) => ⟨(j, p.2), ((d p.1 j).app (op p.2)).hom⟩
  | .inr (.inr i) => ⟨(i, p.2), back d i p.1 p.2⟩

private def path (p : ℤ × Opens X) :
    List (Letter X) → Σ q : ℤ × Opens X, sections A p →ₗ[k] sections A q
  | [] => ⟨p, LinearMap.id⟩
  | a :: w => ⟨(path (step d p a).1 w).1, (path (step d p a).1 w).2.comp (step d p a).2⟩

private def observe (p : ℤ × Opens X) (w : List (Letter X)) :
    sections A p →ₗ[k] sections B (path d p w).1 :=
  ((φ (path d p w).1.1).app (op (path d p w).1.2)).hom.comp (path d p w).2

/-- Sections at `(i, U)` annihilated by every observation after any finite word in
restrictions, the maps `d`, and their sectionwise partial inverses `back d`. -/
public def invisible (i : ℤ) (U : Opens X) : Submodule k ((A i).obj (op U)) :=
  ⨅ w, LinearMap.ker (observe d φ (i, U) w)

set_option backward.isDefEq.respectTransparency false

private lemma stable {p : ℤ × Opens X} {s : sections A p}
    (hs : s ∈ invisible d φ p.1 p.2) (a : Letter X) :
    (step d p a).2 s ∈ invisible d φ (step d p a).1.1 (step d p a).1.2 := by
  unfold invisible at hs ⊢
  rw [Submodule.mem_iInf] at hs ⊢
  intro w
  exact hs (a :: w)

variable {i j : ℤ} {U V : Opens X}

/-- If a section `s` in degree `i` over `U` is invisible for the maps `d` and observations
`φ`, then its original observation `(φ i).app (op U) s` vanishes. -/
public lemma observed {s : (A i).obj (op U)} (hs : s ∈ invisible d φ i U) :
    (φ i).app (op U) s = 0 :=
  ((Submodule.mem_iInf _).mp hs) []

/-- Restriction along any inclusion preserves invisible sections. -/
public lemma restrict (f : V ⟶ U) {s : (A i).obj (op U)} (hs : s ∈ invisible d φ i U) :
    (A i).map f.op s ∈ invisible d φ i V := by
  have h := stable d φ (p := (i, U)) hs (.inl V)
  simp only [step, dite_eq_left (leOfHom f)] at h
  exact h

/-- The map from degree `i` to degree `j` preserves invisible sections on each open. -/
public lemma forward (j : ℤ) {s : (A i).obj (op U)} (hs : s ∈ invisible d φ i U) :
    (d i j).app (op U) s ∈ invisible d φ j U :=
  stable d φ (p := (i, U)) hs (.inr (.inl j))

/-- The chosen partial inverse from degree `j` to degree `i` preserves invisible sections. -/
public lemma backward (i : ℤ) {s : (A j).obj (op U)} (hs : s ∈ invisible d φ j U) :
    back d i j U s ∈ invisible d φ i U :=
  stable d φ (p := (j, U)) hs (.inr (.inr i))

/-- Every family of subspaces killed by the observations and stable under restrictions,
the degree maps, and the chosen partial inverses lies in the invisible subspaces. -/
public lemma le_invisible (K : ∀ i U, Submodule k ((A i).obj (op U)))
    (hφ : ∀ i U, K i U ≤ LinearMap.ker ((φ i).app (op U)).hom)
    (hr : ∀ i {U V : Opens X} (f : V ⟶ U), ∀ s ∈ K i U, (A i).map f.op s ∈ K i V)
    (hd : ∀ i j U, ∀ s ∈ K i U, (d i j).app (op U) s ∈ K j U)
    (hb : ∀ i j U, ∀ s ∈ K j U, back d i j U s ∈ K i U) (i : ℤ) (U : Opens X) :
    K i U ≤ invisible d φ i U := by
  have hstep (p : ℤ × Opens X) (a : Letter X) (s : sections A p) (hs : s ∈ K p.1 p.2) :
      (step d p a).2 s ∈ K (step d p a).1.1 (step d p a).1.2 := by
    rcases a with V | j | j
    · by_cases h : V ≤ p.2
      · simp only [step, dite_eq_left h]
        exact hr p.1 (homOfLE h) s hs
      · simp only [step, dite_eq_right h, LinearMap.zero_apply, Submodule.zero_mem]
    · exact hd _ j _ s hs
    · exact hb j _ _ s hs
  apply le_iInf
  intro w
  induction w generalizing i U with
  | nil => exact hφ i U
  | cons a w ih =>
    intro s hs
    exact ih _ _ (hstep (i, U) a s hs)

/-- If the germ of an invisible section in degree `j` comes from degree `i`, it comes
from an invisible section in degree `i` on some neighborhood of the point. -/
public lemma stalk_primitive (x : X) (hx : x ∈ U) {s : (A j).obj (op U)}
    (hs : s ∈ invisible d φ j U) (y : (A i).stalk x)
    (hy : (stalkFunctor (ModuleCat k) x).map (d i j) y = (A j).germ U x hx s) :
    ∃ (W : Opens X) (hw : x ∈ W) (b : (A i).obj (op W)), b ∈ invisible d φ i W ∧
      (stalkFunctor (ModuleCat k) x).map (d i j) ((A i).germ W x hw b) =
        (A j).germ U x hx s := by
  obtain ⟨V, hv, t, rfl⟩ := (A i).exists_germ_eq y
  rw [stalkFunctor_map_germ_apply] at hy
  obtain ⟨W, hw, f, g, e⟩ := (A j).germ_eq x hv hx _ _ hy
  have he : (d i j).app (op W) ((A i).map f.op t) = (A j).map g.op s :=
    (ConcreteCategory.congr_hom ((d i j).naturality f.op) t).trans e
  refine ⟨W, hw, _, backward d φ i (restrict d φ g hs), ?_⟩
  rw [stalkFunctor_map_germ_apply, ← he]
  have h := (exists_retraction_on_range ((d i j).app (op W))).choose_spec ((A i).map f.op t)
  unfold back
  rw [h, he, germ_res_apply]

/-- For infinite `μ`, a product of at most `μ` types of size at most `2 ^ μ` has size at
most `2 ^ μ`. -/
public lemma mk_pi_le_two_power {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    {I : Type} (hi : #I ≤ μ) {E : I → Type} (he : ∀ i, #(E i) ≤ 2 ^ μ) :
    #(∀ i, E i) ≤ 2 ^ μ := by
  rw [mk_pi]
  refine (prod_le_prod _ (fun _ => 2 ^ μ) he).trans ?_
  rw [prod_const']
  refine (power_le_power_left (power_ne_zero _ two_ne_zero) hi).trans ?_
  rw [← power_mul, mul_eq_self hμ]

/-- For infinite `μ` bounding the opens, if every observed section space has size at
most `2 ^ μ`, any function on sections constant modulo invisible sections has range
of size at most `2 ^ μ`. -/
public lemma mk_range_le_two_power {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (ho : #(Opens X) ≤ μ)
    (hb : ∀ j V, #((B j).obj (op V)) ≤ 2 ^ μ) {Z : Type} (f : (A i).obj (op U) → Z)
    (hf : ∀ s t, s - t ∈ invisible d φ i U → f s = f t) :
    #(Set.range f) ≤ 2 ^ μ := by
  have hw : #(List (Letter X)) ≤ μ := by
    rw [mk_list_eq_max]
    apply max_le hμ
    simp only [Letter, mk_sum, lift_id, mk_int, add_eq_self le_rfl]
    exact (add_le_add ho hμ).trans (add_eq_self hμ).le
  let E := fun w => ↥(sections B (path d (i, U) w).1)
  let g : Set.range f → ∀ w, E w := fun z w => observe d φ (i, U) w z.property.choose
  refine le_trans (mk_le_of_injective (f := g) ?_) (mk_pi_le_two_power hμ hw (fun _ => hb _ _))
  intro a b h
  apply Subtype.ext
  refine a.property.choose_spec.symm.trans (Eq.trans (hf _ _ ?_) b.property.choose_spec)
  rw [invisible, Submodule.mem_iInf]
  intro w
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrFun h w

end MathlibExt.AlgebraicGeometry.IndSheafObservations
