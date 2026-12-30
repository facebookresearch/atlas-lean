/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import MathlibExt.CategoryTheory.DGModelContracts

/-!
# Exactness of a comparison cone in coordinates

For a cochain map `f : X ⟶ Y` over a commutative ring, the cone equations ask for
primitives `z,w` with `dz = x` and `f z - dw = y` whenever `dx = 0` and `f x = dy`.
In a commuting diagram of degreewise short exact sequences, solvability descends
to the last column from the middle column and the first column one degree higher.
Solvability for every triple of consecutive degrees implies that `f` is a quasi-isomorphism.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts

universe u
variable {k : Type u} [CommRing k] {X Y : Cochains k} {i j t : ℤ}

/-- `ConeExact f i j t` means that for the cochain map `f : X ⟶ Y` over a commutative ring, all
`x ∈ Xᵗ` and `y ∈ Yʲ` with `dx = 0` in degree `t+1` and `f x = dy` in degree `t` admit `z ∈ Xʲ`
and `w ∈ Yⁱ` with `dz = x` and `f z - dw = y`. -/
def ConeExact (f : X ⟶ Y) (i j t : ℤ) : Prop :=
  ∀ (x : X.X t) (y : Y.X j), X.d t (t + 1) x = 0 → f.f t x = Y.d j t y →
    ∃ (z : X.X j) (w : Y.X i), X.d j t z = x ∧ f.f j z - Y.d i j w = y

namespace ConeExact

variable {f : X ⟶ Y}

/-- For a cochain isomorphism over a commutative ring and any indices `i,j,t`, every cone cycle
admits a primitive satisfying `ConeExact`. -/
theorem of_isIso (f : X ⟶ Y) [IsIso f] (i j t : ℤ) : ConeExact f i j t := by
  intro x y _ h
  refine ⟨(inv f).f j y, 0, ?_, ?_⟩
  · rw [Hom.comm_apply, ← h]
    exact (Hom.isoApp (asIso f) t).hom_inv_id_apply x
  · rw [map_zero, sub_zero]
    exact (Hom.isoApp (asIso f) j).inv_hom_id_apply y

/-- For a cochain map over a commutative ring, if the source term in degree `t` and the target
term in degree `j` vanish, every cone cycle admits the zero primitive for any `i`. -/
theorem of_zero (hX : ∀ x : X.X t, x = 0) (hY : ∀ y : Y.X j, y = 0) :
    ConeExact f i j t := by
  intro x y _ _
  exact ⟨0, 0, (map_zero _).trans (hX x).symm, by rw [map_zero, map_zero, sub_zero, hY y]⟩

/-- For a cochain map over a commutative ring, if the cone primitives exist at `(i,j,t)` with
`i+1 = j` and `j+1 = t`, the homology map in degree `j` is surjective by
`moduleCat_homologyπ_eq_iff`. -/
theorem surjective (h : ConeExact f i j t) (hi : i + 1 = j) (ht : j + 1 = t) :
    Function.Surjective (homologyMap f j) := by
  intro v
  obtain ⟨y, rfl⟩ := Y.moduleCat_homologyπ_surjective j v
  obtain ⟨z, w, hz, hw⟩ := h 0 (Y.iCycles j y) (map_zero _)
    ((map_zero _).trans (Y.moduleCat_d_iCycles_apply j t y).symm)
  refine ⟨X.homologyπ j (X.moduleCatCyclesMk z t (by simp [ht]) hz), ?_⟩
  rw [moduleCat_homologyMap_homologyπ, Y.moduleCat_homologyπ_eq_iff
    (m := i) (by simp; omega)]
  refine ⟨w, ?_⟩
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk]
  rw [← hw, sub_sub_cancel]

/-- For a cochain map over a commutative ring, if the cone primitives exist at `(i,j,t)` with
`j+1 = t`, the homology map in degree `t` is injective by `moduleCat_homologyπ_eq_zero_iff`. -/
theorem injective (h : ConeExact f i j t) (ht : j + 1 = t) :
    Function.Injective (homologyMap f t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨x, rfl⟩ := X.moduleCat_homologyπ_surjective t v
  have he : (ComplexShape.up ℤ).prev t = j := by simp; omega
  rw [moduleCat_homologyMap_homologyπ, Y.moduleCat_homologyπ_eq_zero_iff he] at hv
  obtain ⟨y, hy⟩ := hv
  obtain ⟨z, _, hz, _⟩ := h (X.iCycles t x) y (X.moduleCat_d_iCycles_apply _ _ x) (by
    rw [← moduleCat_iCycles_cyclesMap_apply, ← hy, moduleCat_iCycles_toCycles_apply])
  rw [X.moduleCat_homologyπ_eq_zero_iff he]
  exact ⟨z, X.moduleCat_iCycles_injective t (by rw [moduleCat_iCycles_toCycles_apply, hz])⟩

/-- A cochain map over a commutative ring is a quasi-isomorphism if the cone primitives exist
at every triple of consecutive degrees. -/
theorem quasiIso (h : ∀ i j t, i + 1 = j → j + 1 = t → ConeExact f i j t) : QuasiIso f := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact ⟨(h (j-2) (j-1) j (by omega) (by omega)).injective (by omega),
    (h (j-1) j (j+1) (by omega) rfl).surjective (by omega) rfl⟩

variable {X₀ X₂ Y₀ Y₂ : Cochains k} {f₀ : X₀ ⟶ Y₀} {f₂ : X₂ ⟶ Y₂}

/-- In a commuting diagram of two degreewise short exact sequences of cochain complexes
over a commutative ring, existence of cone primitives for the middle map at `(i,j,t)` and
the first map at `(j,t,t+1)` implies existence for the last map at `(i,j,t)`, even for
nonconsecutive indices. -/
theorem descend (u : X₀ ⟶ X) (v : X ⟶ X₂) (a : Y₀ ⟶ Y) (b : Y ⟶ Y₂)
    (hu : u ≫ f = f₀ ≫ a) (hv : v ≫ f₂ = f ≫ b)
    (iu : ∀ n, Function.Injective (u.f n)) (ia : ∀ n, Function.Injective (a.f n))
    (ex : ∀ n, Function.Exact (u.f n).hom (v.f n).hom)
    (ey : ∀ n, Function.Exact (a.f n).hom (b.f n).hom)
    (sv : ∀ n, Function.Surjective (v.f n)) (sb : ∀ n, Function.Surjective (b.f n))
    (hj : ConeExact f i j t) (hk : ConeExact f₀ j t (t + 1)) :
    ConeExact f₂ i j t := by
  intro x₂ y₂ hx₂ hy₂
  obtain ⟨x, rfl⟩ := sv t x₂
  obtain ⟨y, rfl⟩ := sb j y₂
  have left (n : ℤ) (z : X₀.X n) : f.f n (u.f n z) = a.f n (f₀.f n z) :=
    ConcreteCategory.congr_hom (congr_hom hu n) z
  have right (n : ℤ) (z : X.X n) : f₂.f n (v.f n z) = b.f n (f.f n z) :=
    ConcreteCategory.congr_hom (congr_hom hv n) z
  have zu (n : ℤ) (z : X₀.X n) : v.f n (u.f n z) = 0 := (ex n _).mpr ⟨z, rfl⟩
  have za (n : ℤ) (z : Y₀.X n) : b.f n (a.f n z) = 0 := (ey n _).mpr ⟨z, rfl⟩
  rw [Hom.comm_apply] at hx₂
  rw [right, Hom.comm_apply] at hy₂
  obtain ⟨c, hc⟩ := (ex _ _).mp hx₂
  have hc' : u.f _ c = X.d t (t + 1) x := hc
  have hy : b.f t (f.f t x - Y.d j t y) = 0 := by rw [map_sub, hy₂, sub_self]
  obtain ⟨d, hd⟩ := (ey t _).mp hy
  have hd' : a.f _ d = f.f t x - Y.d j t y := hd
  obtain ⟨z, w, hz, hw⟩ := hk c d (by
    apply iu
    rw [← Hom.comm_apply, hc', d_comp_d_apply, map_zero]) (by
    apply ia
    rw [← left, ← Hom.comm_apply, hc', hd', map_sub, d_comp_d_apply, sub_zero,
      Hom.comm_apply])
  have hdz : X.d t (t + 1) (x - u.f t z) = 0 := by
    rw [map_sub, Hom.comm_apply, hz, hc', sub_self]
  have hdw : f.f t (x - u.f t z) = Y.d j t (y - a.f j w) := by
    rw [map_sub, left, map_sub, Hom.comm_apply]
    have he := congrArg (a.f t) hw
    rw [map_sub, hd'] at he
    rw [sub_eq_iff_eq_add.mp he]
    abel
  obtain ⟨r, s, hr, hs⟩ := hj _ _ hdz hdw
  refine ⟨v.f j r, b.f i s, ?_, ?_⟩
  · rw [Hom.comm_apply, hr, map_sub, zu, sub_zero]
  · rw [right, Hom.comm_apply, ← map_sub, hs, map_sub, za, sub_zero]

/-- Let two commuting squares of cochain complexes over a commutative ring map `f` to `f₀` and
back. For each source cycle in degree `t`, assume its difference from the round trip has a
primitive in degree `j`. For each target element in degree `j` killed by the differential to
degree `t`, assume the corresponding difference has a primitive in degree `i`. If cone
primitives exist for `f₀` at `(i,j,t)`, they exist for `f` there. -/
theorem transfer (u : X ⟶ X₀) (v : Y ⟶ Y₀) (s : X₀ ⟶ X) (r : Y₀ ⟶ Y)
    (hu : u ≫ f₀ = f ≫ v) (hs : s ≫ f = f₀ ≫ r)
    (hx : ∀ x : X.X t, X.d t (t + 1) x = 0 →
      ∃ z : X.X j, X.d j t z = x - s.f t (u.f t x))
    (hy : ∀ y : Y.X j, Y.d j t y = 0 →
      ∃ w : Y.X i, Y.d i j w = y - r.f j (v.f j y))
    (h : ConeExact f₀ i j t) : ConeExact f i j t := by
  intro x y hz he
  have hux : f₀.f t (u.f t x) = v.f t (f.f t x) :=
    ConcreteCategory.congr_hom (congr_hom hu t) x
  have hsx (z : X₀.X j) : f.f j (s.f j z) = r.f j (f₀.f j z) :=
    ConcreteCategory.congr_hom (congr_hom hs j) z
  obtain ⟨a, _, ha, _⟩ := h (u.f t x) (v.f j y) (by rw [Hom.comm_apply, hz, map_zero])
    (by rw [hux, he, Hom.comm_apply])
  obtain ⟨z, hdz⟩ := hx x hz
  let b := z + s.f j a
  have hb : X.d j t b = x := by
    unfold b
    rw [map_add, hdz, Hom.comm_apply, ha, sub_add_cancel]
  let c := f.f j b - y
  have hc : Y.d j t c = 0 := by
    unfold c
    rw [map_sub, Hom.comm_apply, hb, he, sub_self]
  obtain ⟨w, hw⟩ := hy c hc
  obtain ⟨d, e, hd, hde⟩ := h 0 (v.f j c) (map_zero _) (by
    rw [Hom.comm_apply, hc, map_zero, map_zero])
  refine ⟨b - s.f j d, w - r.f i e, ?_, ?_⟩
  · rw [map_sub, hb, Hom.comm_apply, hd, map_zero, sub_zero]
  · rw [map_sub, hsx, map_sub, hw, Hom.comm_apply, sub_eq_iff_eq_add.mp hde,
      map_add (ConcreteCategory.hom (r.f j))]
    unfold c
    abel

end ConeExact
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
