/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# The first row of an exact flag

Maps between exact flags are determined by, and extend from, their first rows. The first row of an
exact flag is a chain of monomorphisms starting at a zero object, and every such chain is isomorphic
to the first row of the flag of its cokernels.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {P P' : ObjectProperty C} {n : ℕ}

/-- The functor from a finite ordinal to its category of intervals sending `b` to the interval from
`0` to `b`. -/
def rowInc (n : ℕ) : Fin (n + 1) ⥤ Arrow (Fin (n + 1)) where
  obj b := interval 0 b (Fin.zero_le b)
  map f := Arrow.homMk (𝟙 _) f

private abbrev quot (a : Arrow (Fin (n + 1))) : (rowInc n).obj a.right ⟶ a :=
  second (Fin.zero_le a.left) (leOfHom a.hom)

private lemma quot_naturality {a a' : Arrow (Fin (n + 1))} (f : a ⟶ a') :
    quot a ≫ f = (rowInc n).map f.right ≫ quot a' := by
  ext <;> exact Subsingleton.elim _ _

private lemma quot_row (b : Fin (n + 1)) : quot ((rowInc n).obj b) = 𝟙 _ := by
  ext <;> exact Subsingleton.elim _ _

variable {A B : Arrow (Fin (n + 1)) ⥤ C}

private lemma row_shortExact (hA : IsSFlag P n A) (a : Arrow (Fin (n + 1))) :
    ∃ w : A.map ((rowInc n).map a.hom) ≫ A.map (quot a) = 0,
      (ShortComplex.mk _ _ w).ShortExact :=
  hA.2.2 0 a.left a.right (Fin.zero_le _) (leOfHom a.hom)

private lemma epi_quot (hA : IsSFlag P n A) (a : Arrow (Fin (n + 1))) : Epi (A.map (quot a)) :=
  (row_shortExact hA a).choose_spec.epi_g

/-- The maps of the first row of an exact flag are monomorphisms. -/
lemma mono_row (hA : IsSFlag P n A) {b b' : Fin (n + 1)} (f : b ⟶ b') :
    Mono (A.map ((rowInc n).map f)) :=
  (hA.2.2 0 b b' (Fin.zero_le _) (leOfHom f)).choose_spec.mono_f

/-- The first object of the first row of an exact flag is zero. -/
lemma isZero_row_zero (hA : IsSFlag P n A) : IsZero (A.obj ((rowInc n).obj 0)) := hA.2.1 0

/-- Two maps from an exact flag to a diagram on intervals are equal if they agree on the first
row. -/
lemma flag_hom_ext (hA : IsSFlag P n A) {f g : A ⟶ B}
    (h : ∀ b, f.app ((rowInc n).obj b) = g.app ((rowInc n).obj b)) : f = g := by
  ext a
  have := epi_quot hA a
  rw [← cancel_epi (A.map (quot a)), f.naturality, g.naturality, h]

private lemma exists_desc (hA : IsSFlag P n A) (hB : IsSFlag P' n B)
    (τ : rowInc n ⋙ A ⟶ rowInc n ⋙ B) (a : Arrow (Fin (n + 1))) :
    ∃ φ : A.obj a ⟶ B.obj a, A.map (quot a) ≫ φ = τ.app a.right ≫ B.map (quot a) := by
  obtain ⟨w, hw⟩ := row_shortExact hA a
  obtain ⟨w', -⟩ := row_shortExact hB a
  have := hw.epi_g
  refine ⟨hw.exact.desc (τ.app a.right ≫ B.map (quot a)) ?_, hw.exact.g_desc _ _⟩
  have h := τ.naturality a.hom
  change A.map ((rowInc n).map a.hom) ≫ τ.app a.right = τ.app a.left ≫ B.map _ at h
  change A.map ((rowInc n).map a.hom) ≫ τ.app a.right ≫ B.map (quot a) = 0
  rw [← Category.assoc, h, Category.assoc, w', comp_zero]

/-- **Maps of rows extend to maps of flags.** The map between two exact flags given by a map between
their first rows. -/
@[no_expose] def extendRow (hA : IsSFlag P n A) (hB : IsSFlag P' n B)
    (τ : rowInc n ⋙ A ⟶ rowInc n ⋙ B) : A ⟶ B where
  app a := (exists_desc hA hB τ a).choose
  naturality a a' f := by
    have := epi_quot hA a
    rw [← cancel_epi (A.map (quot a)), ← Category.assoc, ← Category.assoc,
      (exists_desc hA hB τ a).choose_spec, ← A.map_comp, quot_naturality, A.map_comp,
      Category.assoc, (exists_desc hA hB τ a').choose_spec, Category.assoc, ← B.map_comp,
      quot_naturality, B.map_comp]
    exact τ.naturality_assoc f.right _

private lemma quot_extendRow (hA : IsSFlag P n A) (hB : IsSFlag P' n B)
    (τ : rowInc n ⋙ A ⟶ rowInc n ⋙ B) (a : Arrow (Fin (n + 1))) :
    A.map (quot a) ≫ (extendRow hA hB τ).app a = τ.app a.right ≫ B.map (quot a) :=
  (exists_desc hA hB τ a).choose_spec

/-- On the first rows, the map between two exact flags given by a map `τ` between their first rows
is `τ`. -/
@[simp] lemma extendRow_row (hA : IsSFlag P n A) (hB : IsSFlag P' n B)
    (τ : rowInc n ⋙ A ⟶ rowInc n ⋙ B) (b : Fin (n + 1)) :
    (extendRow hA hB τ).app ((rowInc n).obj b) = τ.app b := by
  have h := quot_extendRow hA hB τ ((rowInc n).obj b)
  have h₁ : A.map (quot ((rowInc n).obj b)) = 𝟙 _ :=
    (congrArg A.map (quot_row b)).trans (A.map_id _)
  have h₂ : B.map (quot ((rowInc n).obj b)) = 𝟙 _ :=
    (congrArg B.map (quot_row b)).trans (B.map_id _)
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₁).symm.trans (h.trans ?_))
  exact (congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)

/-- The isomorphism between two exact flags given by an isomorphism between their first rows. -/
def extendRowIso (hA : IsSFlag P n A) (hB : IsSFlag P' n B)
    (τ : rowInc n ⋙ A ≅ rowInc n ⋙ B) : A ≅ B where
  hom := extendRow hA hB τ.hom
  inv := extendRow hB hA τ.inv
  hom_inv_id := flag_hom_ext hA fun b => by
    rw [NatTrans.comp_app, extendRow_row, extendRow_row, ← NatTrans.comp_app, τ.hom_inv_id]
    rfl
  inv_hom_id := flag_hom_ext hB fun b => by
    rw [NatTrans.comp_app, extendRow_row, extendRow_row, ← NatTrans.comp_app, τ.inv_hom_id]
    rfl

/-- Let `P` be a property of objects which is stable under isomorphisms. A diagram on intervals
which is isomorphic to an exact flag with objects in `P` is an exact flag with objects in `P`. -/
lemma IsSFlag.of_iso (hP : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) (hA : IsSFlag P n A) (e : A ≅ B) :
    IsSFlag P n B := by
  refine ⟨fun a => hP (e.app a) (hA.1 a), fun i => (hA.2.1 i).of_iso (e.symm.app _), ?_⟩
  intro i j k h h'
  obtain ⟨w, hw⟩ := hA.2.2 i j k h h'
  have w' : B.map (first h h') ≫ B.map (second h h') = 0 := by
    rw [← cancel_epi (e.hom.app _), ← Category.assoc, ← e.hom.naturality, Category.assoc,
      ← e.hom.naturality, ← Category.assoc, w, zero_comp, comp_zero]
  refine ⟨w', ShortComplex.shortExact_of_iso ?_ hw⟩
  exact ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (e.hom.naturality _).symm
    (e.hom.naturality _).symm

/-- The diagram of cokernels of a chain `M`, sending the interval from `i` to `j` to the cokernel of
the map from the object of `M` at `i` to that at `j`. -/
def cokerFlag (M : Fin (n + 1) ⥤ C) : Arrow (Fin (n + 1)) ⥤ C := M.mapArrow ⋙ coker C

/-- The projections from the objects of a chain to the first row of its diagram of cokernels. -/
def cokerFlagπ (M : Fin (n + 1) ⥤ C) : M ⟶ rowInc n ⋙ cokerFlag M where
  app b := cokernel.π (M.map (homOfLE (Fin.zero_le b)))
  naturality b _ _ :=
    (cokernel.π_desc (M.map (homOfLE (Fin.zero_le b))) _ _).symm

/-- The cokernels of a composition with a monomorphism. -/
private lemma shortExact_coker {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ g = k)
    [Mono g]
    (a : cokernel f ⟶ cokernel k) (b : cokernel k ⟶ cokernel g)
    (ha : cokernel.π f ≫ a = g ≫ cokernel.π k) (hb : cokernel.π k ≫ b = cokernel.π g) :
    ∃ w : a ≫ b = 0, (ShortComplex.mk a b w).ShortExact := by
  subst hk
  obtain rfl : a = cokernel.map f (f ≫ g) (𝟙 _) g (by simp) := by
    rw [← cancel_epi (cokernel.π f), ha, cokernel.π_desc]
  obtain rfl : b = cokernel.map (f ≫ g) g f (𝟙 _) (by simp) := by
    rw [← cancel_epi (cokernel.π (f ≫ g)), hb, cokernel.π_desc, Category.id_comp]
  have h₃ := (kernelCokernelCompSequence_exact f g).exact 3
  have h₂ := (kernelCokernelCompSequence_exact f g).exact 2
  have hm : Mono (cokernel.map f (f ≫ g) (𝟙 _) g (by simp)) :=
    h₂.mono_g (IsZero.eq_zero_of_src (isZero_kernel_of_mono g) _)
  have he : Epi (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)) :=
    epi_of_epi_fac (f := cokernel.π (f ≫ g)) (h := cokernel.π g) hb
  refine ⟨?_, .mk' h₃ hm he⟩
  rw [← cancel_epi (cokernel.π f), ← Category.assoc, ha, Category.assoc, hb, comp_zero,
    cokernel.condition]

/-- **The flag of cokernels.** Let `M` be a chain of monomorphisms whose cokernels satisfy `P`. The
diagram of cokernels of `M` is an exact flag with objects in `P`. -/
lemma isSFlag_cokerFlag (M : Fin (n + 1) ⥤ C) (hM : ∀ {i j} (f : i ⟶ j), Mono (M.map f))
    (hP : ∀ {i j} (f : i ⟶ j), P (cokernel (M.map f))) : IsSFlag P n (cokerFlag M) := by
  refine ⟨fun a => hP a.hom, fun i => ?_, fun i j k h h' => ?_⟩
  · have h : M.map (homOfLE (le_refl i)) = 𝟙 _ := M.map_id i
    have : Epi (M.map (homOfLE (le_refl i))) := by rw [h]; infer_instance
    exact isZero_cokernel_of_epi (M.map (homOfLE (le_refl i)))
  · have := hM (homOfLE h')
    refine shortExact_coker (M.map (homOfLE h)) (M.map (homOfLE h')) (M.map (homOfLE (h.trans h')))
      (M.map_comp _ _).symm _ _ ?_ ?_
    · exact cokernel.π_desc _ _ _
    · refine (cokernel.π_desc _ _ _).trans ?_
      exact (congrArg (· ≫ cokernel.π (M.map (homOfLE h'))) (M.map_id k)).trans
        (Category.id_comp _)

/-- The isomorphism between a chain starting at a zero object and the first row of its diagram of
cokernels. -/
def cokerFlagRowIso (M : Fin (n + 1) ⥤ C) (h : IsZero (M.obj 0)) : M ≅ rowInc n ⋙ cokerFlag M :=
  have (b : Fin (n + 1)) : IsIso ((cokerFlagπ M).app b) := by
    have h0 : M.map (homOfLE (Fin.zero_le b)) = 0 := h.eq_zero_of_src _
    change IsIso (cokernel.π (M.map (homOfLE (Fin.zero_le b))))
    rw [h0]
    infer_instance
  have := NatIso.isIso_of_isIso_app (cokerFlagπ M)
  asIso (cokerFlagπ M)

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
