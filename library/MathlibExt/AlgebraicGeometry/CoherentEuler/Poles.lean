/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.FieldModules
public import MathlibExt.AlgebraicGeometry.CoherentEuler.TwoChartStep

/-!
# Rings with prescribed poles

For a subring `k` of a field, a family `F` of elements and a choice, for each index outside a finite
set `D`, of `F j`, of its inverse or of both, `polyRing` is the ring generated over `k` by the
chosen elements.

* `isNoetherianRing_polyRing`: this ring is Noetherian if `k` is and the family is finite.
* `RatSheaf.FG.scale`, `FGo.scale`: finite generation of the cohomology of a subsheaf of the
  function field, and of a subgroup of a field, is kept under multiplication by a nonzero element.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.TwoChart

/-! ### Rings with prescribed poles -/

section Pole

-- The pole conditions for a function.
inductive Pole
  | zero
  | infty
  | both

instance Pole.instFinite : Finite Pole := Finite.of_surjective
  (fun i : Fin 3 ↦ (![Pole.zero, Pole.infty, Pole.both] : Fin 3 → Pole) i) (by
    rintro (_ | _ | _)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

variable {L : Type*} [Field L]

-- The functions allowed by a pole condition.
def Pole.gens (g : L) : Pole → Set L
  | .zero => {g}
  | .infty => {g⁻¹}
  | .both => {g, g⁻¹}

variable {ι : Type*} [DecidableEq ι] (k : Subring L) (F : ι → L)

-- The ring generated over `k` by the functions `F j ^ ± 1`, `j ∉ D`, allowed by the pole
-- conditions `e`.
def polyRing (D : Finset ι) (e : ι → Pole) : Subring L :=
  Subring.closure (k ∪ {s | ∃ j ∉ D, s ∈ (e j).gens (F j)})

variable {k F} {D : Finset ι} {e : ι → Pole}

omit [DecidableEq ι] in
theorem le_polyRing : k ≤ polyRing k F D e := fun _ hs ↦ Subring.subset_closure (Or.inl hs)

omit [DecidableEq ι] in
theorem mem_polyRing {j : ι} (hj : j ∉ D) {s : L} (hs : s ∈ (e j).gens (F j)) :
    s ∈ polyRing k F D e := Subring.subset_closure (Or.inr ⟨j, hj, hs⟩)

omit [DecidableEq ι] in
theorem polyRing_mono {k' : Subring L} (h : k ≤ k') : polyRing k F D e ≤ polyRing k' F D e :=
  Subring.closure_mono (Set.union_subset_union_left _ h)

omit [DecidableEq ι] in
theorem polyRing_le {A : Subring L} (hk : k ≤ A)
    (h : ∀ j ∉ D, (e j).gens (F j) ⊆ A) : polyRing k F D e ≤ A :=
  Subring.closure_le.2 (Set.union_subset hk fun _ ⟨j, hj, hs⟩ ↦ h j hj hs)

theorem polyRing_insert_le (j : ι) (p : Pole) :
    polyRing k F (insert j D) e ≤ polyRing k F D (Function.update e j p) := by
  refine polyRing_le le_polyRing fun i hi s hs ↦ ?_
  rw [Finset.mem_insert, not_or] at hi
  exact mem_polyRing hi.2 (by rwa [Function.update_of_ne hi.1])

theorem polyRing_le_closure {j : ι} (p : Pole) : polyRing k F D (Function.update e j p) ≤
    Subring.closure (polyRing k F (insert j D) e ∪ p.gens (F j)) := by
  refine polyRing_le (fun s hs ↦ Subring.subset_closure (Or.inl (le_polyRing hs)))
    fun i hi s hs ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self] at hs
    exact Subring.subset_closure (Or.inr hs)
  · rw [Function.update_of_ne hij] at hs
    exact Subring.subset_closure (Or.inl (mem_polyRing (by simp [hij, hi]) hs))

private theorem isNoetherianRing_closure [IsNoetherianRing k] {S : Set L} (hS : S.Finite) :
    IsNoetherianRing (Subring.closure (k ∪ S)) := by
  have h : (Algebra.adjoin k S).toSubring = Subring.closure (k ∪ S) := by
    rw [Algebra.adjoin_eq_ring_closure]
    congr 2
    exact Subtype.range_coe
  rw [← h]
  exact isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨S, hS, rfl⟩)

omit [DecidableEq ι] in
theorem isNoetherianRing_polyRing [Finite ι] [IsNoetherianRing k] :
    IsNoetherianRing (polyRing k F D e) := by
  refine isNoetherianRing_closure ?_
  have h : {s | ∃ j ∉ D, s ∈ (e j).gens (F j)} ⊆ ⋃ j : ι, (e j).gens (F j) := by
    rintro s ⟨j, -, hs⟩
    exact Set.mem_iUnion.2 ⟨j, hs⟩
  refine (Set.finite_iUnion fun j ↦ ?_).subset h
  cases e j <;> simp [Pole.gens]

end Pole

section Scale

variable {L : Type*} [Field L] {A : Subring L} {M : AddSubgroup L}

theorem FGo.scale (c : L) (h : FGo A M) : FGo A (M.map (AddMonoidHom.mulLeft c)) := by
  classical
  obtain ⟨S, hS, hS'⟩ := h
  refine ⟨S.image (c * ·), fun s hs ↦ ?_, fun G hG hA ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    exact ⟨t, hS ht, rfl⟩
  · rw [AddSubgroup.map_le_iff_le_comap]
    refine hS' _ (fun s hs ↦ hG (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs)))
      fun a ha s hs ↦ ?_
    change c * (a * s) ∈ G
    rw [mul_left_comm]
    exact hA ha _ hs

end Scale

end MathlibExt.AlgebraicGeometry.TwoChart

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries TwoChart

universe u

variable {X : Scheme.{u}} [IsIntegral X]

namespace RatSheaf

variable {N N' : RatSheaf X}

theorem inf'_mono {N₀ N₁ N₀' N₁' : RatSheaf X} (h₀ : N₀ ≤ N₀') (h₁ : N₁ ≤ N₁') :
    N₀.inf' N₁ ≤ N₀'.inf' N₁' := fun x _ hs ↦ ⟨h₀ x hs.1, h₁ x hs.2⟩

theorem scale_mono {c : X.functionField} (hc : c ≠ 0) (h : N ≤ N') :
    N.scale c hc ≤ N'.scale c hc := fun x _ hs ↦ (mem_scale hc).2 (h x ((mem_scale hc).1 hs))

theorem mem_sec_scale {c : X.functionField} (hc : c ≠ 0) {U : X.Opens} {s : X.functionField} :
    s ∈ (N.scale c hc).sec U ↔ c⁻¹ * s ∈ N.sec U :=
  forall₂_congr fun _ _ ↦ mem_scale hc

theorem sec_scale {c : X.functionField} (hc : c ≠ 0) (U : X.Opens) :
    (N.scale c hc).sec U = (N.sec U).map (AddMonoidHom.mulLeft c) := by
  ext s
  rw [mem_sec_scale]
  constructor
  · intro h
    exact ⟨_, h, mul_inv_cancel_left₀ hc s⟩
  · rintro ⟨t, ht, rfl⟩
    change c⁻¹ * (c * t) ∈ _
    rwa [inv_mul_cancel_left₀ hc]

theorem stab_scale {c : X.functionField} (hc : c ≠ 0) : N.stab ≤ (N.scale c hc).stab := by
  intro a ha x s hs
  rw [mem_scale] at hs ⊢
  rw [mul_left_comm]
  exact ha x _ hs

theorem sec_inf' (U : X.Opens) : (N.inf' N').sec U = N.sec U ⊓ N'.sec U := by
  ext s
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
    fun h x hx ↦ ⟨h.1 x hx, h.2 x hx⟩⟩

theorem stab_le_mulStab (U : X.Opens) : N.stab ≤ mulStab (N.sec U) :=
  fun _ ha s hs x hx ↦ ha x s (hs x hx)

private theorem range_ev_le_mulStab {U : X.Opens} (hη : genericPoint X ∈ U) :
    (ev U hη).range ≤ mulStab (N.sec U) := by
  rintro _ ⟨a, rfl⟩ s hs x hx
  exact N.smul_mem hx a (hs x hx)

theorem polyRing_le_mulStab {ι : Type*} {k : Subring X.functionField} {F : ι → X.functionField}
    {D : Finset ι} {e : ι → Pole} (h : polyRing k F D e ≤ N.stab) {U : X.Opens}
    (hη : genericPoint X ∈ U) : polyRing (ev U hη).range F D e ≤ mulStab (N.sec U) :=
  polyRing_le (range_ev_le_mulStab hη) fun _ hj _ hs ↦
    stab_le_mulStab U (h (mem_polyRing hj hs))

-- Finite generation is preserved by scaling.
theorem FG.scale {P : Subring X.functionField} {h : P ≤ N.stab} {n : ℕ} (hfg : FG P N h n)
    {c : X.functionField} (hc : c ≠ 0) : FG P (N.scale c hc) (h.trans (stab_scale hc)) n := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let N' := N.scale c hc
  let α : N.sheaf ⟶ N'.sheaf := mulHom c fun x s hs ↦ ⟨s, hs, rfl⟩
  let β : N'.sheaf ⟶ N.sheaf := mulHom c⁻¹ fun x s hs ↦ (mem_scale hc).1 hs
  have hβα : β ≫ α = 𝟙 _ := by
    refine (mulHom_comp _ _ _ _ fun x s hs ↦ ?_).trans ?_
    · rwa [inv_mul_cancel₀ hc, one_mul]
    · refine hom_ext' fun U hU s ↦ ?_
      rw [val_mulHom, inv_mul_cancel₀ hc, one_mul]
      rfl
  refine ⟨S.image (post α ⊤ n), fun G hG hG' x ↦ ?_⟩
  have hx : x = post α ⊤ n (post β ⊤ n x) := by rw [← post_comp, hβα, post_id]
  rw [hx]
  refine hS (G.comap (post α ⊤ n)) (fun s hs ↦ hG (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ hs))) (fun a ha y hy ↦ ?_) _
  have h₂ : post α ⊤ n ((⟨a, h ha⟩ : N.stab) • y) =
      (⟨a, stab_scale hc (h ha)⟩ : N'.stab) • post α ⊤ n y := by
    rw [smul_def, smul_def, ← post_comp, ← post_comp]
    congr 1
    congr 1
    refine hom_ext' fun U hU s ↦ ?_
    exact mul_left_comm _ _ _
  change post α ⊤ n ((⟨a, h ha⟩ : N.stab) • y) ∈ G
  rw [h₂]
  exact hG' a ha _ hy

-- An element of a stalk becomes a section over an affine open neighbourhood after multiplication
-- by a function which does not vanish at the point.
theorem QC.exists_mul_mem (hN : N.QC) {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    {s : X.functionField} (hs : s ∈ N.st x) : ∃ u : Γ(X, U), x ∈ X.basicOpen u ∧
      ev U (genericPoint_mem hx) u * s ∈ N.sec U := by
  obtain ⟨V, hV, h⟩ := N.isOpen hs
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hV⟩ hx
  obtain ⟨n, hn⟩ := hN hU (genericPoint_mem hx) g s fun y hy ↦ h y (hgV hy)
  refine ⟨g ^ (n + 1), by rw [X.basicOpen_pow g n.succ_pos]; exact hxg, fun y hy ↦ ?_⟩
  have : ev U (genericPoint_mem hx) (g ^ (n + 1)) * s =
      ev U (genericPoint_mem hx) g * (ev U (genericPoint_mem hx) g ^ n * s) := by
    rw [map_pow]; ring
  rw [this]
  exact N.smul_mem hy g (hn y hy)

theorem mem_st_of_mul {U : X.Opens} {x : X} (hx : x ∈ U) {u : Γ(X, U)}
    (hu : x ∈ X.basicOpen u) {s : X.functionField}
    (h : ev U (genericPoint_mem hx) u * s ∈ N.st x) : s ∈ N.st x := by
  have hv : ∃ v : Γ(X, X.basicOpen u), v * ro (X.basicOpen_le u) u = 1 :=
    (X.toRingedSpace.isUnit_res_basicOpen u).exists_left_inv
  obtain ⟨v, hv⟩ := hv
  have h₁ := N.smul_mem hu v h
  have h₂ : ev _ (genericPoint_mem hu) v * ev U (genericPoint_mem hx) u = 1 := by
    have h₃ := congrArg (ev _ (genericPoint_mem hu)) hv
    rwa [map_mul, map_one, ev_ro] at h₃
  rwa [← mul_assoc, h₂, one_mul] at h₁

end RatSheaf

end MathlibExt.AlgebraicGeometry.ModulesCohomology
