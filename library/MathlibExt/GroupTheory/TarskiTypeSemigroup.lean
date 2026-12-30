/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Equidecomp
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Range

/-! # The Tarski type semigroup of a group action -/

public section

open Set

namespace TarskiType

variable {X G : Type*} [Group G] [MulAction G X]

-- Integer coordinates allow actual inverse shifts. Representatives lie in nonnegative layers.
scoped instance layerAction : MulAction (G × Multiplicative ℤ) (X × ℤ) where
  smul g z := (g.1 • z.1, z.2 + g.2.toAdd)
  one_smul z := by
    change ((1 : G) • z.1, z.2 + 0) = z
    simp
  mul_smul g h z := by
    apply Prod.ext
    · exact mul_smul g.1 h.1 z.1
    · change z.2 + (g.2.toAdd + h.2.toAdd) = (z.2 + h.2.toAdd) + g.2.toAdd
      ac_rfl

/-- A subset of `X × ℤ` supported on finitely many nonnegative layers. -/
@[expose] def BoundedSet (X : Type*) := {A : Set (X × ℤ) // ∃ n : ℕ, ∀ z ∈ A, 0 ≤ z.2 ∧ z.2 ≤ n}

/-- Two sets are equivalent if a partial bijection between them moves each point by one of a
finite set of pairs consisting of a group element and an integer layer shift. -/
@[expose] def Equidecomposable (G : Type*) [Group G] [MulAction G X] (A B : Set (X × ℤ)) : Prop :=
  ∃ e : Equidecomp (X × ℤ) (G × Multiplicative ℤ), e.source = A ∧ e.target = B

private theorem of_bijOn {A B : Set (X × ℤ)} {f : X × ℤ → X × ℤ}
    (hf : BijOn f A B) {S : Finset (G × Multiplicative ℤ)} (hS : Equidecomp.IsDecompOn f A S) :
    Equidecomposable G A B := by
  by_cases h : Nonempty (X × ℤ)
  · let := h
    exact ⟨⟨hf.toPartialEquiv f A B, ⟨S, hS⟩⟩, rfl, rfl⟩
  · let : IsEmpty (X × ℤ) := not_nonempty_iff.mp h
    exact ⟨Equidecomp.refl (X × ℤ) (G × Multiplicative ℤ),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem eqd_refl (A : Set (X × ℤ)) : Equidecomposable G A A := by
  refine ⟨⟨PartialEquiv.ofSet A, ?_⟩, rfl, rfl⟩
  exact ⟨{1}, fun z _ ↦ ⟨1, by simp, (one_smul (G × Multiplicative ℤ) z).symm⟩⟩

private theorem eqd_symm {A B : Set (X × ℤ)} (h : Equidecomposable G A B) :
    Equidecomposable G B A := by
  obtain ⟨e, hA, hB⟩ := h
  exact ⟨e.symm, hB, hA⟩

private theorem eqd_trans {A B C : Set (X × ℤ)} (h₁ : Equidecomposable G A B)
    (h₂ : Equidecomposable G B C) : Equidecomposable G A C := by
  obtain ⟨e, rfl, rfl⟩ := h₁
  obtain ⟨f, h, rfl⟩ := h₂
  refine ⟨e.trans f, ?_, ?_⟩
  · exact inter_eq_left.mpr fun z hz ↦ h ▸ e.toPartialEquiv.map_source hz
  · exact inter_eq_left.mpr fun z hz ↦ h.symm ▸ f.toPartialEquiv.map_target hz

private theorem eqd_union {A B C D : Set (X × ℤ)} (hAB : Disjoint A B) (hCD : Disjoint C D)
    (hAC : Equidecomposable G A C) (hBD : Equidecomposable G B D) :
    Equidecomposable G (A ∪ B) (C ∪ D) := by
  classical
  obtain ⟨e, rfl, rfl⟩ := hAC
  obtain ⟨f, rfl, rfl⟩ := hBD
  let F : X × ℤ → X × ℤ := e.source.piecewise e f
  have h₁ : EqOn e F e.source := fun z hz ↦ (piecewise_eq_of_mem _ _ _ hz).symm
  have h₂ : EqOn f F f.source := fun z hz ↦
    (piecewise_eq_of_notMem _ _ _ (fun h ↦ disjoint_left.mp hAB h hz)).symm
  have he := e.toPartialEquiv.bijOn.congr h₁
  have hf := f.toPartialEquiv.bijOn.congr h₂
  have hInj : InjOn F (e.source ∪ f.source) := by
    intro z hz w hw h
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact he.injOn hz hw h
    · exact (disjoint_left.mp hCD (h ▸ he.mapsTo hz) (hf.mapsTo hw)).elim
    · exact (disjoint_left.mp hCD (he.mapsTo hw) (h ▸ hf.mapsTo hz)).elim
    · exact hf.injOn hz hw h
  apply of_bijOn (he.union hf hInj) (S := e.witness ∪ f.witness)
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨g, hg, heq⟩ := e.isDecompOn z hz
    exact ⟨g, Finset.mem_union_left _ hg, (h₁ hz).symm.trans heq⟩
  · obtain ⟨g, hg, heq⟩ := f.isDecompOn z hz
    exact ⟨g, Finset.mem_union_right _ hg, (h₂ hz).symm.trans heq⟩

private def boundedSetoid : Setoid (BoundedSet X) where
  r A B := Equidecomposable G A.val B.val
  iseqv := ⟨fun A ↦ eqd_refl A.val, eqd_symm, eqd_trans⟩

/-- **Tarski type semigroup of a group action.** A class is represented by a subset of `X × ℤ`
whose layers lie in some interval `[0,n]`, representing a bounded subset of `X × ℕ`.
Two representatives are equivalent when a bijection between them uses only finitely many motions
`(x,k) ↦ (g • x,k+j)` with `g ∈ G` and `j ∈ ℤ`. This is the bounded-subsets construction.

Bernshteyn, Bowen and Weilacher use the name *type semigroup* and describe a preordered
commutative monoid with the algebraic preorder. Their definition is instead a presentation
by generators and relations. No comparison with that presentation is proved here.

Source: [A. Bernshteyn, M. Bowen and F. Weilacher, *Measurable Matchings in Unbalanced Graphs*
(arXiv:2606.11558v1, Definition 1.32 and following paragraph,
pp. 12–13; terminology and preorder)][bernsht2026matchings]. -/
def TypeSemigroup (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (boundedSetoid (G := G) (X := X))

-- Images under affine changes of the layer index.
private def layerMap (m r : ℤ) (z : X × ℤ) : X × ℤ := (z.1, m * z.2 + r)

private theorem layerMap_injective {m : ℤ} (hm : 0 < m) (r : ℤ) :
    Function.Injective (layerMap (X := X) m r) := by
  intro z w h
  have hfst : (layerMap m r z).1 = (layerMap m r w).1 := congrArg Prod.fst h
  have hsnd : m * z.2 + r = m * w.2 + r := congrArg Prod.snd h
  exact Prod.ext hfst (mul_left_cancel₀ hm.ne' (add_right_cancel hsnd))

private theorem eqd_layerMap (A : BoundedSet X) {m : ℤ} (hm : 0 < m) (r : ℤ) :
    Equidecomposable G A.val (layerMap m r '' A.val) := by
  classical
  obtain ⟨n, hn⟩ := A.property
  let t (i : ℕ) : G × Multiplicative ℤ := (1, Multiplicative.ofAdd (m * (i : ℤ) + r - i))
  apply of_bijOn (layerMap_injective hm r).injOn.bijOn_image (S := (Finset.range (n + 1)).image t)
  intro z hz
  have h := hn z hz
  let i := z.2.toNat
  have hi : (i : ℤ) = z.2 := Int.toNat_of_nonneg h.1
  refine ⟨t i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
  apply Prod.ext
  · exact (one_smul G z.1).symm
  · change m * z.2 + r = z.2 + (m * (i : ℤ) + r - (i : ℤ))
    rw [hi]
    omega

private def pack (A : BoundedSet X) (m r : ℤ) (hm : 0 < m) (hr : 0 ≤ r) : BoundedSet X :=
  ⟨layerMap m r '' A.val, by
    obtain ⟨n, hn⟩ := A.property
    refine ⟨(m * n + r).toNat, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h := hn z hz
    have hl : 0 ≤ m * z.2 + r := add_nonneg (mul_nonneg hm.le h.1) hr
    have hu : m * z.2 + r ≤ m * (n : ℤ) + r := by
      have h' := mul_le_mul_of_nonneg_left h.2 hm.le
      omega
    change 0 ≤ m * z.2 + r ∧ m * z.2 + r ≤ (Int.toNat (m * n + r) : ℤ)
    rw [Int.toNat_of_nonneg (hl.trans hu)]
    exact ⟨hl, hu⟩⟩

-- Union is used for addition only on disjoint representatives.
@[expose, nolint docBlame] def union (A B : BoundedSet X) : BoundedSet X :=
  ⟨A.val ∪ B.val, by
    obtain ⟨n, hn⟩ := A.property
    obtain ⟨m, hm⟩ := B.property
    refine ⟨max n m, ?_⟩
    rintro z (hz | hz)
    · exact ⟨(hn z hz).1, (hn z hz).2.trans (by omega)⟩
    · exact ⟨(hm z hz).1, (hm z hz).2.trans (by omega)⟩⟩

private def evenPack (A : BoundedSet X) := pack A 2 0 (by decide) (by decide)
private def oddPack (A : BoundedSet X) := pack A 2 1 (by decide) (by decide)
private def sumRep (A B : BoundedSet X) := union (evenPack A) (oddPack B)

private theorem even_odd_disjoint (A B : BoundedSet X) :
    Disjoint (evenPack A).val (oddPack B).val := by
  rw [Set.disjoint_left]
  rintro z ⟨u, _, rfl⟩ ⟨v, _, h⟩
  have h' : 2 * v.2 + 1 = 2 * u.2 + 0 := congrArg Prod.snd h
  omega

private theorem sumRep_congr {A B C D : BoundedSet X}
    (hAC : Equidecomposable G A.val C.val) (hBD : Equidecomposable G B.val D.val) :
    Equidecomposable G (sumRep A B).val (sumRep C D).val :=
  eqd_union (even_odd_disjoint A B) (even_odd_disjoint C D)
    (eqd_trans (eqd_symm (eqd_layerMap A (by decide : 0 < (2 : ℤ)) 0))
      (eqd_trans hAC (eqd_layerMap C (by decide) 0)))
    (eqd_trans (eqd_symm (eqd_layerMap B (by decide : 0 < (2 : ℤ)) 1))
      (eqd_trans hBD (eqd_layerMap D (by decide) 1)))

private theorem sumRep_disjoint {A B : BoundedSet X} (hAB : Disjoint A.val B.val) :
    Equidecomposable G (sumRep A B).val (A.val ∪ B.val) :=
  eqd_union (even_odd_disjoint A B) hAB (eqd_symm (eqd_layerMap A (by decide) 0))
    (eqd_symm (eqd_layerMap B (by decide) 1))

-- We will use the same packing/congruence argument for arbitrary two disjoint representatives.
private theorem sumRep_eqd {A B C D : BoundedSet X} (hCD : Disjoint C.val D.val)
    (hAC : Equidecomposable G A.val C.val) (hBD : Equidecomposable G B.val D.val) :
    Equidecomposable G (sumRep A B).val (C.val ∪ D.val) :=
  eqd_trans (sumRep_congr hAC hBD) (sumRep_disjoint hCD)

/-- The class of a bounded representative. -/
def ofSet (A : BoundedSet X) : TypeSemigroup G X := Quotient.mk _ A

theorem ofSet_eq_iff {A B : BoundedSet X} :
    ofSet (G := G) A = ofSet B ↔ Equidecomposable G A.val B.val := Quotient.eq

private def empty : BoundedSet X := ⟨∅, ⟨0, by simp⟩⟩

/-- The class of the empty representative. -/
def emptyClass : TypeSemigroup G X := ofSet empty

-- The helper is opaque outside this module; use the representative formula instead.
@[nolint docBlame] def addClasses : TypeSemigroup G X → TypeSemigroup G X → TypeSemigroup G X :=
  Quotient.map₂ sumRep (fun _ _ h _ _ k ↦ sumRep_congr h k)

instance : Zero (TypeSemigroup G X) := ⟨emptyClass⟩

instance : Add (TypeSemigroup G X) := ⟨addClasses⟩

private theorem mk_add (A B : BoundedSet X) :
    ofSet (G := G) A + ofSet B = ofSet (sumRep A B) := rfl

private theorem pack_union (A B : BoundedSet X) (m r : ℤ) (hm : 0 < m) (hr : 0 ≤ r) :
    (pack (union A B) m r hm hr).val = (pack A m r hm hr).val ∪ (pack B m r hm hr).val :=
  Set.image_union _ _ _

private theorem packed_disjoint (A B : BoundedSet X) (m r : ℤ) (hm : 0 < m) (hr : 0 ≤ r)
    (h : Disjoint A.val B.val) : Disjoint (pack A m r hm hr).val (pack B m r hm hr).val := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact h hx ((layerMap_injective hm r hxy) ▸ hy)

private theorem sumRep_assoc (A B C : BoundedSet X) :
    Equidecomposable G (sumRep (sumRep A B) C).val (sumRep A (sumRep B C)).val := by
  let A₁ := evenPack (evenPack A)
  let B₁ := evenPack (oddPack B)
  let C₁ := oddPack C
  let A₂ := evenPack A
  let B₂ := oddPack (evenPack B)
  let C₂ := oddPack (oddPack C)
  have hleft : (sumRep (sumRep A B) C).val = (A₁.val ∪ B₁.val) ∪ C₁.val := by
    change (evenPack (sumRep A B)).val ∪ C₁.val = _
    rw [show (evenPack (sumRep A B)).val = A₁.val ∪ B₁.val from pack_union _ _ _ _ _ _]
  have hright : (sumRep A (sumRep B C)).val = A₂.val ∪ (B₂.val ∪ C₂.val) := by
    change A₂.val ∪ (oddPack (sumRep B C)).val = _
    rw [show (oddPack (sumRep B C)).val = B₂.val ∪ C₂.val from pack_union _ _ _ _ _ _]
  have hA : Equidecomposable G A₁.val A₂.val :=
    eqd_symm (eqd_layerMap (evenPack A) (by decide) 0)
  have hB : Equidecomposable G B₁.val B₂.val :=
    eqd_trans (eqd_symm (eqd_layerMap (oddPack B) (by decide) 0))
      (eqd_trans (eqd_symm (eqd_layerMap B (by decide) 1))
        (eqd_trans (eqd_layerMap B (by decide) 0) (eqd_layerMap (evenPack B) (by decide) 1)))
  have hC : Equidecomposable G C₁.val C₂.val := eqd_layerMap (oddPack C) (by decide) 1
  have hAB : Disjoint A₁.val B₁.val := packed_disjoint _ _ _ _ _ _ (even_odd_disjoint A B)
  have hBC : Disjoint B₂.val C₂.val := packed_disjoint _ _ _ _ _ _ (even_odd_disjoint B C)
  have hLeft : Disjoint (A₁.val ∪ B₁.val) C₁.val := by
    change Disjoint ((pack (evenPack A) 2 0 (by decide) (by decide)).val ∪
      (pack (oddPack B) 2 0 (by decide) (by decide)).val) C₁.val
    rw [← pack_union (evenPack A) (oddPack B) 2 0 (by decide) (by decide)]
    exact even_odd_disjoint (sumRep A B) C
  have hRight : Disjoint A₂.val (B₂.val ∪ C₂.val) := by
    change Disjoint A₂.val ((pack (evenPack B) 2 1 (by decide) (by decide)).val ∪
      (pack (oddPack C) 2 1 (by decide) (by decide)).val)
    rw [← pack_union (evenPack B) (oddPack C) 2 1 (by decide) (by decide)]
    exact even_odd_disjoint A (sumRep B C)
  rw [hleft, hright, ← Set.union_assoc]
  exact eqd_union hLeft (Set.disjoint_union_left.mpr
    ⟨hRight.mono_right subset_union_right, hBC⟩)
    (eqd_union hAB (hRight.mono_right subset_union_left) hA hB) hC

noncomputable instance : AddCommMonoid (TypeSemigroup G X) where
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | h A =>
    induction b using Quotient.inductionOn with | h B =>
    induction c using Quotient.inductionOn with | h C =>
    change (ofSet (G := G) A + ofSet B) + ofSet C = ofSet A + (ofSet B + ofSet C)
    rw [mk_add, mk_add, mk_add, mk_add]
    exact ofSet_eq_iff.mpr (sumRep_assoc A B C)
  add_comm a b := by
    induction a using Quotient.inductionOn with | h A =>
    induction b using Quotient.inductionOn with | h B =>
    change ofSet (G := G) A + ofSet B = ofSet B + ofSet A
    rw [mk_add, mk_add, ofSet_eq_iff]
    have h := sumRep_eqd (G := G) (even_odd_disjoint B A).symm
      (eqd_layerMap A (by decide) 1) (eqd_layerMap B (by decide) 0)
    simpa only [sumRep, union, Set.union_comm (oddPack A).val (evenPack B).val] using h
  zero_add a := by
    induction a using Quotient.inductionOn with | h A =>
    change ofSet (G := G) empty + ofSet A = ofSet A
    rw [mk_add, ofSet_eq_iff]
    simpa only [empty, Set.empty_union] using
      sumRep_disjoint (G := G) (A := empty) (B := A) (by simp [empty])
  add_zero a := by
    induction a using Quotient.inductionOn with | h A =>
    change ofSet (G := G) A + ofSet empty = ofSet A
    rw [mk_add, ofSet_eq_iff]
    simpa only [empty, Set.union_empty] using
      sumRep_disjoint (G := G) (A := A) (B := empty) (by simp [empty])
  nsmul := nsmulRec

-- Shift all layers upward by `r`, leaving the underlying points fixed.
@[nolint docBlame] def shiftRep (B : BoundedSet X) (r : ℕ) : BoundedSet X :=
  pack B 1 r (by decide) (by omega)
theorem shiftRep_val (B : BoundedSet X) (r : ℕ) :
    (shiftRep B r).val = (fun z : X × ℤ ↦ (z.1, z.2 + (r : ℤ))) '' B.val := by
  change (fun z : X × ℤ ↦ (z.1, 1 * z.2 + (r : ℤ))) '' B.val = _
  simp only [one_mul]

theorem ofSet_shiftRep (B : BoundedSet X) (r : ℕ) :
    ofSet (G := G) (shiftRep B r) = ofSet B :=
  ofSet_eq_iff.mpr (eqd_symm (eqd_layerMap B (by decide) r))

-- Any nonnegative shift that separates the representatives computes the same sum.
theorem add_ofSet_eq_shifted_union (A B : BoundedSet X) (r : ℕ)
    (h : Disjoint A.val (shiftRep B r).val) :
    ofSet (G := G) A + ofSet B = ofSet (union A (shiftRep B r)) := by
  rw [mk_add, ofSet_eq_iff]
  exact sumRep_eqd h (eqd_refl _) (eqd_layerMap B (by decide) r)

/-- The distinguished class of `X` at layer zero. -/
@[expose] def distinguished : TypeSemigroup G X :=
  ofSet ⟨{z | z.2 = 0}, ⟨0, by intro z hz; change z.2 = 0 at hz; simp [hz]⟩⟩

noncomputable instance : Preorder (TypeSemigroup G X) where
  le a b := ∃ c, a + c = b
  le_refl a := ⟨0, add_zero a⟩
  le_trans a b c := by
    rintro ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, (add_assoc a u v).symm⟩

theorem le_iff_exists_add {a b : TypeSemigroup G X} : a ≤ b ↔ ∃ c, a + c = b := Iff.rfl

end TarskiType
