/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Filtration.Basic
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# Representatives of the filtered-complex spectral sequence

Let `F` be an increasing integer-indexed filtration by subcomplexes of an integer-indexed chain
complex of modules over a ring. In total degree `n`, an `r`-cycle at level `p` has boundary in
level `p - r`. A page relation is a sum of a lower-level element and a boundary with a primitive
at level `p + r - 1`.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

/-- The degreewise submodule specified by a filtration of a chain complex. -/
def filtrationPiece {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p n : ℤ) : Submodule R (C.X n) :=
  LinearMap.range ((F.ι.app p).f n).hom

/-- The associated graded complex in filtration degree `p`, using the existing
interval-quotient construction. -/
abbrev gradedComplex {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ :=
  (Abelian.SpectralObject.intervalQuotientFunctor F.diagram).obj
    (ComposableArrows.mk₁ (homOfLE (show p - 1 ≤ p by omega)))

/-- The canonical projection onto the consecutive quotient complex. -/
def gradedProjection {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (p : ℤ) : F.obj p ⟶ gradedComplex F p :=
  cokernel.π (F.diagram.map (homOfLE (show p - 1 ≤ p by omega)))

/-- The representatives in filtration degree `p` whose boundary lies `r` levels lower. -/
def pageCycles {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (r p n : ℤ) : Submodule R (C.X n) :=
  filtrationPiece F p n ⊓
    (filtrationPiece F (p - r) (n - 1)).comap (C.d n (n - 1)).hom

/-- The relations on page `r ≥ 1`: lower-filtration `(r - 1)`-cycles and boundaries
of elements at filtration level `p + r - 1`, restricted to the representative submodule. -/
def pageRelations {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (F : Filtration C ℤ) (r p n : ℤ) : Submodule R (pageCycles F r p n) :=
  (pageCycles F (r - 1) (p - 1) n ⊔
    (filtrationPiece F p n ⊓
      (filtrationPiece F (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom)).comap
    (pageCycles F r p n).subtype

namespace Construction

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ} (F : Filtration C ℤ)

/-- The submodules in each chain degree increase with the filtration index. -/
lemma piece_mono {p t : ℤ} (h : p ≤ t) (n : ℤ) : filtrationPiece F p n ≤ filtrationPiece F t n := by
  rintro _ ⟨a, rfl⟩
  refine ⟨(F.diagram.map (homOfLE h)).f n a, ?_⟩
  exact congrArg (fun f : F.obj p ⟶ C => f.f n a) (F.ι.naturality (homOfLE h))

/-- The ambient differential preserves every filtration piece. -/
lemma d_mem_piece {p n m : ℤ} {x : C.X n} (hx : x ∈ filtrationPiece F p n) :
    C.d n m x ∈ filtrationPiece F p m := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨(F.obj p).d n m a,
    congrArg (fun f => ModuleCat.Hom.hom f a) ((F.ι.app p).comm n m).symm⟩

variable {F} in
/-- A page relation differs from a lower-filtration element by the boundary of an element
at level `p + r - 1`. -/
lemma relation_iff {r p n : ℤ} {x : pageCycles F r p n} :
    x ∈ pageRelations F r p n ↔ ∃ b ∈ filtrationPiece F (p + r - 1) (n + 1),
      x.val - C.d (n + 1) n b ∈ filtrationPiece F (p - 1) n := by
  rw [pageRelations, Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, ⟨_, y, hy, rfl⟩, hab⟩
    change a + (C.d (n + 1) n).hom y = x.val at hab
    exact ⟨y, hy, by rw [← hab]; exact (add_sub_cancel_right a _).symm ▸ ha.1⟩
  · rintro ⟨y, hy, h⟩
    let b : C.X n := (C.d (n + 1) n).hom y
    refine ⟨x.val - b, ⟨h, ?_⟩, b, ⟨?_, y, hy, rfl⟩, sub_add_cancel _ _⟩
    · change (C.d n (n - 1)).hom (x.val - b) ∈ filtrationPiece F (p - 1 - (r - 1)) (n - 1)
      rw [map_sub, show (C.d n (n - 1)).hom b = 0 from C.d_comp_d_apply _ _ _ _, sub_zero,
        show p - 1 - (r - 1) = p - r by omega]
      exact x.property.2
    · change b ∈ filtrationPiece F p n
      rw [← sub_sub_cancel x.val b]
      exact (filtrationPiece F p n).sub_mem x.property.1 (piece_mono F (by omega) n h)

/-- The page module in total degree coordinates. -/
abbrev Q (r p n : ℤ) := (pageCycles F r p n) ⧸ pageRelations F r p n

/-- Forget the extra filtration drop of a successor-page cycle. -/
def weaken (r p n : ℤ) : pageCycles F (r + 1) p n →ₗ[R] pageCycles F r p n :=
  Submodule.inclusion fun _ hx => ⟨hx.1, piece_mono F (by omega) _ hx.2⟩

/-- Apply the ambient differential with specified target indices. -/
def boundary (r p n t m : ℤ) (ht : t = p - r) (hm : m = n - 1) :
    pageCycles F r p n →ₗ[R] pageCycles F r t m :=
  ((C.d n m).hom.comp (pageCycles F r p n).subtype).codRestrict _ fun x => by
    subst t m
    refine ⟨x.property.2, ?_⟩
    change (C.d (n - 1) (n - 1 - 1)).hom ((C.d n (n - 1)).hom x.val) ∈
      filtrationPiece F (p - r - r) (n - 1 - 1)
    rw [C.d_comp_d_apply]
    exact Submodule.zero_mem _

/-- The boundary of a page relation is a relation at the target bidegree. -/
lemma boundary_relation {r p n t m : ℤ} (ht : t = p - r) (hm : m = n - 1)
    {x : pageCycles F r p n} (hx : x ∈ pageRelations F r p n) :
    boundary F r p n t m ht hm x ∈ pageRelations F r t m := by
  obtain ⟨b, _, hb⟩ := (relation_iff (x := x)).1 hx
  apply (relation_iff (F := F)).2
  obtain rfl : n = m + 1 := by omega
  refine ⟨x.val - (C.d _ _).hom b, ?_, ?_⟩
  · rwa [show t + r - 1 = p - 1 by omega]
  · change (C.d _ m).hom x.val - (C.d _ m).hom (x.val - (C.d _ _).hom b) ∈ _
    rw [map_sub, C.d_comp_d_apply, sub_zero, sub_self]
    exact Submodule.zero_mem _

/-- The differential on quotient representatives. -/
def quotientD (r p n t m : ℤ) (ht : t = p - r) (hm : m = n - 1) :
    Q F r p n →ₗ[R] Q F r t m :=
  (pageRelations F r p n).mapQ _ (boundary F r p n t m ht hm) (fun _ => boundary_relation F ht hm)

end Construction

end MathlibExt.CategoryTheory.FilteredComplexesWanted
