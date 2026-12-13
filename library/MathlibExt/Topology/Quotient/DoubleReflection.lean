/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
public import MathlibExt.Topology.Category.TopCat.Subspace
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.QuasiSeparated
import Mathlib.Tactic

/-! # Hausdorff reflection of the double of a space along a subspace -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set Filter Function

namespace DoubleReflection

variable {X : Type*} [TopologicalSpace X]

local notation "inc(" A ")" =>
  TopCat.subspaceIncl (X := TopCat.of _) A
local notation "Dbl(" A ")" => (pushout inc(A) inc(A) : TopCat)
local notation "L(" A ")" => pushout.inl inc(A) inc(A)
local notation "R(" A ")" => pushout.inr inc(A) inc(A)

private lemma glue {A : Set X} {x : X} (hx : x ∈ A) : L(A) x = R(A) x :=
  ConcreteCategory.congr_hom (pushout.condition (f := inc(A)) (g := inc(A))) ⟨x, hx⟩

private lemma cross_eq (A : Set X) (x y : X) : L(A) x = R(A) y ↔ x = y ∧ x ∈ A := by
  have h := (IsPushout.of_hasPushout inc(A) inc(A)).map (forget TopCat)
  have e := Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h.isColimit Subtype.val_injective x y
  change (L(A) x = R(A) y ↔ ∃ a : A, a.val = x ∧ a.val = y) at e
  rw [e]; constructor
  · rintro ⟨a, rfl, rfl⟩; exact ⟨rfl, a.prop⟩
  · rintro ⟨rfl, hx⟩; exact ⟨⟨x, hx⟩, rfl, rfl⟩

private lemma cases_double (A : Set X) (z : Dbl(A)) :
    (∃ x : X, L(A) x = z) ∨ ∃ x : X, R(A) x = z :=
  Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout inc(A) inc(A)).map (forget TopCat)) z

local notation "fold" => fun (A : Set X) ↦ pushout.codiagonal inc(A)

private lemma fold_l (A : Set X) (x : X) : fold A (L(A) x) = x :=
  ConcreteCategory.congr_hom (pushout.inl_codiagonal inc(A)) x

private lemma fold_r (A : Set X) (x : X) : fold A (R(A) x) = x :=
  ConcreteCategory.congr_hom (pushout.inr_codiagonal inc(A)) x

private lemma left_inj (A : Set X) : Injective (L(A) : X → Dbl(A)) :=
  (TopCat.mono_iff_injective _).mp inferInstance

private lemma right_inj (A : Set X) : Injective (R(A) : X → Dbl(A)) :=
  (TopCat.mono_iff_injective _).mp inferInstance

private lemma open_iff (A : Set X) (U : Set Dbl(A)) :
    IsOpen U ↔ IsOpen (L(A) ⁻¹' U) ∧ IsOpen (R(A) ⁻¹' U) := by
  have q := TopCat.isQuotientMap_sumElim_of_isPushout (IsPushout.of_hasPushout inc(A) inc(A))
  exact ((isCoinducing_iff.mp q.isCoinducing) U).symm.trans isOpen_sum_iff

private lemma preimages (A S : Set X) :
    R(A) ⁻¹' (L(A) '' S) = S ∩ A ∧ L(A) ⁻¹' (R(A) '' S) = S ∩ A := by
  constructor <;> ext x
  · constructor
    · rintro ⟨y, hy, he⟩; obtain ⟨rfl, h⟩ := (cross_eq A y x).mp he; exact ⟨hy, h⟩
    · rintro ⟨hs, ha⟩; exact ⟨x, hs, glue ha⟩
  · constructor
    · rintro ⟨y, hy, he⟩; obtain ⟨rfl, h⟩ := (cross_eq A x y).mp he.symm; exact ⟨hy, h⟩
    · rintro ⟨hs, ha⟩; exact ⟨x, hs, (glue ha).symm⟩

private lemma disjoint_off (A : Set X) {x : X} (hx : x ∉ closure A) :
    Disjoint (𝓝 (L(A) x)) (𝓝 (R(A) x)) := by
  let S := (closure A)ᶜ
  have empty : S ∩ A = ∅ :=
    (disjoint_left.mpr fun _ h ha ↦ h (subset_closure ha) : Disjoint S A).inter_eq
  have oL : IsOpen (L(A) '' S) := by
    rw [open_iff, (left_inj A).preimage_image, (preimages A S).1, empty]
    exact ⟨isClosed_closure.isOpen_compl, isOpen_empty⟩
  have oR : IsOpen (R(A) '' S) := by
    rw [open_iff, (right_inj A).preimage_image, (preimages A S).2, empty]
    exact ⟨isOpen_empty, isClosed_closure.isOpen_compl⟩
  refine Filter.disjoint_iff.mpr ⟨_, oL.mem_nhds (mem_image_of_mem _ hx), _,
    oR.mem_nhds (mem_image_of_mem _ hx), disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, _, e⟩
  exact ha (subset_closure ((cross_eq A a b).mp e.symm).2)

/-- **Separation of the two copies in a double.**

Glue two copies of a Hausdorff space $X$ by the identity on $A\subseteq X$, with the quotient
topology. The left copy of $x$ and the right copy of $y$ have disjoint neighborhoods exactly
when $x\ne y$ or $x\notin\overline A$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22′13, p. 123, for the definition of the attaching space only. -/
theorem disjoint_iff [T2Space X] (A : Set X) (x y : X) :
    Disjoint (𝓝 (L(A) x)) (𝓝 (R(A) y)) ↔ x ≠ y ∨ x ∉ closure A := by
  constructor
  · intro h; by_contra! bad
    obtain ⟨rfl, hx⟩ := bad
    obtain ⟨U, hu, V, hv, d⟩ := Filter.disjoint_iff.mp h
    have ls := (L(A)).hom.continuous.continuousAt.preimage_mem_nhds hu
    have rs := (R(A)).hom.continuous.continuousAt.preimage_mem_nhds hv
    obtain ⟨a, ⟨hl, hr⟩, ha⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem ls rs)
    exact disjoint_left.mp d hl ((glue ha).symm ▸ hr)
  · intro h
    by_cases he : x = y
    · subst y; exact disjoint_off A (h.resolve_left (not_not_intro rfl))
    · have ht (z : Dbl(A)) : map (fun u ↦ fold A u) (𝓝 z) ≤ 𝓝 (fold A z) :=
        (fold A).hom.continuous.tendsto z
      apply Filter.disjoint_of_map (f := fun u ↦ fold A u)
      apply (disjoint_nhds_nhds.mpr he).mono
      · exact (congrArg (fun v : X ↦ 𝓝 v) (fold_l A x)) ▸ ht (L(A) x)
      · exact (congrArg (fun v : X ↦ 𝓝 v) (fold_r A y)) ▸ ht (R(A) y)

private lemma t1_double [T1Space X] (A : Set X) : T1Space Dbl(A) := by
  refine ⟨fun z ↦ isOpen_compl_iff.mp ((open_iff A _).mpr ?_)⟩
  constructor
  · exact ((finite_singleton z).preimage (left_inj A).injOn).isClosed.isOpen_compl
  · exact ((finite_singleton z).preimage (right_inj A).injOn).isClosed.isOpen_compl

private lemma closed_t2 [T2Space X] {A : Set X} (ha : IsClosed A) : T2Space Dbl(A) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro u v h
  by_cases hd : fold A u = fold A v
  · rcases cases_double A u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases cases_double A v with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [fold_l A x, fold_l A y] at hd; exact (h (congrArg _ hd)).elim
    · rw [fold_l A x, fold_r A y] at hd; subst y
      exact (disjoint_iff A x x).mpr (.inr fun hx ↦ h (glue (ha.closure_subset hx)))
    · rw [fold_r A x, fold_l A y] at hd; subst y
      exact ((disjoint_iff A x x).mpr (.inr fun hx ↦ h (glue (ha.closure_subset hx)).symm)).symm
    · rw [fold_r A x, fold_r A y] at hd; exact (h (congrArg _ hd)).elim
  · exact Filter.disjoint_of_map (f := fun z ↦ fold A z) ((disjoint_nhds_nhds.mpr hd).mono
      ((fold A).hom.continuous.tendsto u) ((fold A).hom.continuous.tendsto v))

/-- **When is a double Hausdorff?**

Glue two copies of a Hausdorff space $X$ by identifying their corresponding points of $A$.
The quotient has closed singletons for every $A$, and is Hausdorff if and only if $A$ is closed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22′13, p. 123, which defines the attaching space. -/
theorem separation [T2Space X] (A : Set X) :
    T1Space Dbl(A) ∧ (T2Space Dbl(A) ↔ IsClosed A) := by
  refine ⟨t1_double A, fun ht ↦ ?_, closed_t2⟩
  apply closure_subset_iff_isClosed.mp
  exact fun x hx ↦ ((cross_eq A x x).mp
    ((show EqOn (fun z ↦ L(A) z) (fun z ↦ R(A) z) A from fun _ ha ↦ glue ha).closure
      (L(A)).hom.continuous (R(A)).hom.continuous hx)).2

/-- **Quasi-separated doubles along open subsets of compact Hausdorff spaces.**

Let $A$ be open in a compact Hausdorff space $X$. In the double formed by identifying two
copies of $X$ along $A$, every pair of compact open sets has compact intersection if and only
if $A$ is closed in $X$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22′13, p. 123, for the gluing construction. The doubled-origin interval instance is described
in the module documentation of Mathlib's `Topology.QuasiSeparated`. -/
theorem quasiSeparated_iff [CompactSpace X] [T2Space X] {A : Set X} (ha : IsOpen A) :
    QuasiSeparatedSpace Dbl(A) ↔ IsClosed A := by
  constructor
  · intro h
    let U := L(A) '' (univ : Set X)
    let V := R(A) '' (univ : Set X)
    have ou : IsOpen U := by
      rw [open_iff, (left_inj A).preimage_image, (preimages A univ).1, univ_inter]
      exact ⟨isOpen_univ, ha⟩
    have ov : IsOpen V := by
      rw [open_iff, (right_inj A).preimage_image, (preimages A univ).2, univ_inter]
      exact ⟨ha, isOpen_univ⟩
    have hc := QuasiSeparatedSpace.inter_isCompact U V ou
      (isCompact_univ.image (L(A)).hom.continuous) ov (isCompact_univ.image (R(A)).hom.continuous)
    have e : (fun z ↦ fold A z) '' (U ∩ V) = A := by
      ext x; constructor
      · rintro ⟨_, ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩, rfl⟩
        change fold A (L(A) a) ∈ A
        rw [fold_l A a]; exact ((cross_eq A a b).mp hb.symm).2
      · intro hx
        exact ⟨_, ⟨⟨x, trivial, rfl⟩, ⟨x, trivial, (glue hx).symm⟩⟩, fold_l A x⟩
    exact e ▸ (hc.image (fold A).hom.continuous).isClosed
  · intro hc; let := closed_t2 hc; infer_instance

private def descend (A : Set X) {Y : TopCat} (l r : TopCat.of X ⟶ Y)
    (h : EqOn (fun x ↦ l x) (fun x ↦ r x) A) : Dbl(A) ⟶ Y :=
  pushout.desc l r (by ext a; exact h a.prop)

private lemma desc_l (A : Set X) {Y : TopCat} (l r : TopCat.of X ⟶ Y) (h) (x : X) :
    descend A l r h (L(A) x) = l x := ConcreteCategory.congr_hom (pushout.inl_desc l r _) x

private lemma desc_r (A : Set X) {Y : TopCat} (l r : TopCat.of X ⟶ Y) (h) (x : X) :
    descend A l r h (R(A) x) = r x := ConcreteCategory.congr_hom (pushout.inr_desc l r _) x

/-- **The Hausdorff reflection of a double glues exactly the closure.**

For a Hausdorff space $X$ and any subset $A$, take the pushout of two copies of $X$ along the
inclusion of $A$. Its largest Hausdorff quotient is homeomorphic to the double along
$\overline A$. The homeomorphism takes the class of each point of either copy to the point
with the same coordinate in the same copy of the new double.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22′13, p. 123, which defines the attaching space, not its Hausdorff reflection. -/
theorem reflection [T2Space X] (A : Set X) :
    ∃ e : T2Quotient Dbl(A) ≃ₜ Dbl(closure A),
      (∀ x : X, e (T2Quotient.mk (L(A) x)) = L(closure A) x) ∧
      ∀ x : X, e (T2Quotient.mk (R(A) x)) = R(closure A) x := by
  let := closed_t2 (A := closure A) isClosed_closure
  let m := TopCat.ofHom
    (⟨T2Quotient.mk, T2Quotient.continuous_mk _⟩ : C(Dbl(A), T2Quotient Dbl(A)))
  let inclusion := TopCat.subspaceInclOfSubset (X := TopCat.of X) (subset_closure (s := A))
  have sq : inc(A) ≫ 𝟙 _ = inclusion ≫ inc(closure A) := by
    rw [Category.comp_id, TopCat.subspaceInclOfSubset_comp]
  let f := pushout.map inc(A) inc(A) inc(closure A) inc(closure A) (𝟙 _) (𝟙 _) inclusion sq sq
  have fl (x : X) : f (L(A) x) = L(closure A) x := by
    exact ConcreteCategory.congr_hom (show L(A) ≫ f = L(closure A) by simp [f]) x
  have fr (x : X) : f (R(A) x) = R(closure A) x := by
    exact ConcreteCategory.congr_hom (show R(A) ≫ f = R(closure A) by simp [f]) x
  have agree : EqOn (fun x ↦ (L(A) ≫ m) x) (fun x ↦ (R(A) ≫ m) x) A :=
    fun _ hx ↦ congrArg T2Quotient.mk (glue hx)
  let b := descend (closure A) (L(A) ≫ m) (R(A) ≫ m)
    (agree.closure (L(A) ≫ m).hom.continuous (R(A) ≫ m).hom.continuous)
  have bl (x : X) : b (L(closure A) x) = T2Quotient.mk (L(A) x) := desc_l ..
  have br (x : X) : b (R(closure A) x) = T2Quotient.mk (R(A) x) := desc_r ..
  refine ⟨⟨⟨T2Quotient.lift f.hom.continuous, b, ?_, ?_⟩,
    T2Quotient.continuous_lift f.hom.continuous, b.hom.continuous⟩, ?_, ?_⟩
  · intro z
    obtain ⟨z, rfl⟩ := T2Quotient.surjective_mk _ z
    change b (f z) = T2Quotient.mk z
    rcases cases_double A z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [fl, bl]
    · rw [fr, br]
  · intro z
    rcases cases_double (closure A) z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [bl]; exact fl x
    · rw [br]; exact fr x
  · exact fl
  · exact fr

/-- **Which points merge under Hausdorff reflection of a double?**

In the double of a Hausdorff space $X$ along $A$, the left point over $x$ equals the right point
over $y$ exactly when $x=y\in A$. Their classes in the largest Hausdorff quotient agree exactly
when $x=y\in\overline A$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22′13, p. 123, for the gluing construction only. -/
theorem identifications [T2Space X] (A : Set X) (x y : X) :
    (L(A) x = R(A) y ↔ x = y ∧ x ∈ A) ∧
    (T2Quotient.mk (L(A) x) = T2Quotient.mk (R(A) y) ↔ x = y ∧ x ∈ closure A) := by
  obtain ⟨e, hl, hr⟩ := reflection A
  refine ⟨cross_eq A x y, ?_⟩
  rw [← e.injective.eq_iff, hl, hr, cross_eq]

end DoubleReflection
