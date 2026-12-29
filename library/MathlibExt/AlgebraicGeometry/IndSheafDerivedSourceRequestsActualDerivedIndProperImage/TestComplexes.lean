/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Adapted
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Stages
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Acyclic tests ending at a represented object

Let `C` be abelian with homs in `Type 0` and assume `Ind C` is abelian.
A map from a represented object to a cycle object of an acyclic Ind complex extends
downwards to a map of complexes from an acyclic test. At each step a pullback and
an epimorphic refinement supply the preceding term. A nullhomotopy on this test lifts
the original cycle map through the differential to cycles.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category.{0} C] [Abelian C] [Abelian (Ind C)]
  {I : CochainComplex (Ind C) ℤ}

/-- One degree of the test with a proposed cycle subobject and a map into the target. -/
private structure Term (I : CochainComplex (Ind C) ℤ) (i : ℤ) where
  A : C
  K : C
  m : K ⟶ A
  mono : Mono m
  a : Ind.yoneda.obj A ⟶ I.X i
  cycle : Ind.yoneda.map m ≫ a ≫ I.d i (i + 1) = 0

attribute [local instance] Term.mono

/-- The differential factors through the next cycle object by an epi, has the specified
kernel, and commutes with the two maps to the target. -/
private def Linked {i j : ℤ} (s : Term I i) (t : Term I j) : Prop :=
  ∃ p : s.A ⟶ t.K, Epi p ∧ ∃ w : s.m ≫ p = 0, (ShortComplex.mk s.m p w).Exact ∧
    s.a ≫ I.d i j = Ind.yoneda.map (p ≫ t.m) ≫ t.a

private lemma previous (hI : I.Acyclic) (j : ℤ) (t : Term I j) :
    ∃ s : Term I (j - 1), Linked s t := by
  have h : (ComplexShape.up ℤ).prev j = j - 1 :=
    ComplexShape.prev_eq' _ (show j - 1 + 1 = j by omega)
  let d := I.toCycles (j - 1) j
  have : Epi d := by
    unfold d
    rw [← h]
    exact ShortComplex.Exact.epi_toCycles (hI j)
  let u := I.liftCycles (Ind.yoneda.map t.m ≫ t.a) (j + 1)
    ((ComplexShape.up ℤ).next_eq' (show j + 1 = j + 1 from rfl))
    (by rw [Category.assoc, t.cycle])
  obtain ⟨B, e, he, g, hg⟩ := refine_epi (pullback.snd d u)
  let a := g ≫ pullback.fst d u
  have ha : a ≫ I.d (j - 1) j = Ind.yoneda.map (e ≫ t.m) ≫ t.a := by
    have heq : a ≫ d = Ind.yoneda.map e ≫ u := by
      rw [← hg, Category.assoc, pullback.condition, Category.assoc]
    rw [← I.toCycles_i (j - 1) j, ← Category.assoc, heq, Category.assoc]
    unfold u
    rw [I.liftCycles_i, Functor.map_comp, Category.assoc]
  let s : Term I (j - 1) :=
    { A := B
      K := kernel e
      m := kernel.ι e
      mono := inferInstance
      a := a
      cycle := by
        rw [sub_add_cancel, ha, ← Category.assoc, ← Functor.map_comp,
          ← Category.assoc, kernel.condition, zero_comp, Functor.map_zero, zero_comp] }
  exact ⟨s, e, he, kernel.condition _, ShortComplex.exact_kernel _, ha⟩

private def last {B : C} {n : ℤ} (t : Ind.yoneda.obj B ⟶ I.cycles n) : Term I n where
  A := B
  K := B
  m := 𝟙 B
  mono := inferInstance
  a := t ≫ I.iCycles n
  cycle := by simp

private def emptyTerm (I : CochainComplex (Ind C) ℤ) (n : ℤ) : Term I n where
  A := 0
  K := 0
  m := 𝟙 _
  mono := inferInstance
  a := 0
  cycle := by simp

private lemma sequence (hI : I.Acyclic) {B : C} {n : ℤ} (t : Ind.yoneda.obj B ⟶ I.cycles n) :
    ∃ S : ∀ i, Term I i, S n = last t ∧ ∀ i, Linked (S i) (S (i + 1)) := by
  let S (i : ℤ) : Term I i :=
    Int.inductionOn' (motive := Term I) i n (last t) (fun j _ _ => emptyTerm I (j + 1))
      (fun j _ s => (previous hI j s).choose)
  have top : S n = last t := Int.inductionOn'_self
  have up (i : ℤ) (hi : n ≤ i) : S (i + 1) = emptyTerm I (i + 1) :=
    Int.inductionOn'_add_one hi
  have down (i : ℤ) (hi : i ≤ n) : Linked (S (i - 1)) (S i) := by
    have h : S (i - 1) = (previous hI i (S i)).choose := Int.inductionOn'_sub_one hi
    rw [h]
    exact (previous hI i (S i)).choose_spec
  refine ⟨S, top, fun i => ?_⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · have e := down (i + 1) (by omega)
    rw [show i + 1 - 1 = i by omega] at e
    exact e
  · rw [top, up i le_rfl]
    refine ⟨0, (isZero_zero C).epi _, comp_zero, ?_, ?_⟩
    · exact (ShortComplex.exact_iff_epi _ rfl).mpr (inferInstanceAs (Epi (𝟙 B)))
    · simp [last, emptyTerm]
  · have h : S i = emptyTerm I i := by
      have e := up (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at e
      exact e
    rw [up i hi.le, h]
    refine ⟨0, (isZero_zero C).epi _, comp_zero, ?_, ?_⟩
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
    · simp [emptyTerm]

omit [Abelian (Ind C)] in
private lemma exact_comp {U V W Y Z : C} (p : U ⟶ V) [Epi p] (m : V ⟶ W) (q : W ⟶ Y)
    (l : Y ⟶ Z) [Mono l] (h : m ≫ q = 0) (he : (ShortComplex.mk m q h).Exact)
    (hz : (p ≫ m) ≫ q ≫ l = 0) :
    (ShortComplex.mk (p ≫ m) (q ≫ l) hz).Exact := by
  let R := ShortComplex.mk m (q ≫ l) (by rw [← Category.assoc, h, zero_comp])
  let a : ShortComplex.mk m q h ⟶ R :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) l (by simp [R]) (by simp [R])
  let b : ShortComplex.mk (p ≫ m) (q ≫ l) hz ⟶ R :=
    ShortComplex.homMk p (𝟙 _) (𝟙 _) (by simp [R]) (by simp [R])
  have : Epi b.τ₁ := inferInstanceAs (Epi p)
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 W))
  have : Mono b.τ₃ := inferInstanceAs (Mono (𝟙 Z))
  have : Epi a.τ₁ := inferInstanceAs (Epi (𝟙 V))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 W))
  have : Mono a.τ₃ := inferInstanceAs (Mono l)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp he)

private lemma build_test (hI : I.Acyclic) {B : C} {n : ℤ} (t : Ind.yoneda.obj B ⟶ I.cycles n) :
    ∃ (A : CochainComplex (Ind C) ℤ) (f : A ⟶ I) (u : Ind.yoneda.obj B ⟶ A.X n),
      A.Acyclic ∧ (∀ i, (Ind.yoneda (C := C)).essImage (A.X i)) ∧
      u ≫ A.d n (n + 1) = 0 ∧ u ≫ f.f n = t ≫ I.iCycles n := by
  obtain ⟨S, hS, hs⟩ := sequence hI t
  choose p hp w hK hcomm using hs
  let d (i : ℤ) := p i ≫ (S (i + 1)).m
  have sq (i : ℤ) : d i ≫ d (i + 1) = 0 := by
    simp only [d, Category.assoc, ← Category.assoc (S (i + 1)).m, w, zero_comp, comp_zero]
  let L := CochainComplex.of (fun i => (S i).A) d sq
  have hd (i : ℤ) : L.d i (i + 1) = d i := CochainComplex.of_d (fun i => (S i).A) d i
  have hL : L.Acyclic := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
    apply (L.exactAt_iff' i (i + 1) (i + 1 + 1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).mpr
    change (ShortComplex.mk (L.d i (i + 1)) (L.d (i + 1) (i + 1 + 1)) _).Exact
    simpa only [hd] using exact_comp (p i) (S (i + 1)).m (p (i + 1)) (S (i + 1 + 1)).m
      (w (i + 1)) (hK (i + 1)) (sq i)
  let A := (Ind.yoneda.mapHomologicalComplex (.up ℤ)).obj L
  let f : A ⟶ I := CochainComplex.ofHom (fun i => (S i).a) (by
    intro i
    change _ = Ind.yoneda.map (L.d i (i + 1)) ≫ _
    rw [hd]
    exact hcomm i)
  have hu : ∃ u : Ind.yoneda.obj B ⟶ Ind.yoneda.obj (S n).A,
      u ≫ Ind.yoneda.map (p n) = 0 ∧ u ≫ (S n).a = t ≫ I.iCycles n := by
    generalize hp' : p n = v
    have hw : (S n).m ≫ v = 0 := hp' ▸ w n
    clear hp'
    revert v
    rw [hS]
    intro v hv
    refine ⟨𝟙 _, ?_, Category.id_comp _⟩
    change 𝟙 B ≫ v = 0 at hv
    rw [Category.id_comp] at hv
    rw [hv, Functor.map_zero, comp_zero]
  obtain ⟨u, hu, ht⟩ := hu
  refine ⟨A, f, u, fun i => ShortComplex.Exact.map (hL i) Ind.yoneda,
    fun i => ⟨L.X i, ⟨Iso.refl _⟩⟩, ?_, ht⟩
  change u ≫ Ind.yoneda.map (L.d n (n + 1)) = 0
  rw [hd]
  unfold d
  rw [Functor.map_comp, ← Category.assoc, hu, zero_comp]

/-- In the abelian Ind category of an abelian category, if `I` is acyclic and adapted to
represented objects, every map from a represented object to the cycles in any degree
lifts to the preceding term. -/
public theorem lift_cycle (hI : I.Acyclic)
    (ha : Adapted (Ind.yoneda (C := C)).essImage I) {n : ℤ} (B : C)
    (t : Ind.yoneda.obj B ⟶ I.cycles n) :
    ∃ s : Ind.yoneda.obj B ⟶ I.X (n - 1), s ≫ I.toCycles (n - 1) n = t := by
  obtain ⟨A, f, u, hA, h, hu, ht⟩ := build_test hI t
  obtain ⟨H⟩ := ha A hA h f
  have e := H.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from by change n - 1 + 1 = n; omega),
    zero_f, add_zero] at e
  refine ⟨u ≫ H.hom n (n - 1), (cancel_mono (I.iCycles n)).mp ?_⟩
  rw [Category.assoc, Category.assoc, toCycles_i, ← ht, e, Preadditive.comp_add,
    ← Category.assoc u (A.d _ _), hu, zero_comp, zero_add]

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
