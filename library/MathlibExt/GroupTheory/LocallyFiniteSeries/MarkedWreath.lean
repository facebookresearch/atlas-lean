/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.PerfectNormalClosure

/-!
# A marked section in a double wreath product

For a finite perfect group `E`, the next group contains a copy of `E` in a subgroup
with two simple steps above it. Projection back onto `E` will let us pull a series up
along this section. A second coordinate forces every nonidentity element of the copy
to normally generate at least the whole copy.
-/

namespace LocallyFiniteSeries

open RegularWreathProduct

variable {E F S : Type} [Group E] [Group F] [Group S]

/-- A pair of nested subgroups with the smaller normal in the larger and simple quotient. -/
@[expose] public def SimpleStep (A B : Subgroup E) : Prop :=
  A ≤ B ∧ ∃ _ : (A.subgroupOf B).Normal, IsSimpleGroup (B ⧸ A.subgroupOf B)

/-- If `A ≤ B` and `A` inside `B` is the kernel of a surjection onto a simple group,
then these subgroups form a simple step. -/
public theorem SimpleStep.of_ker {A B : Subgroup E} (h : A ≤ B) [IsSimpleGroup S]
    (f : B →* S) (hf : Function.Surjective f) (hk : A.subgroupOf B = f.ker) :
    SimpleStep A B := by
  refine ⟨h, ?_⟩
  rw [hk]
  exact ⟨inferInstance, (QuotientGroup.quotientKerEquivOfSurjective f hf).isSimpleGroup⟩

private theorem alternating_embedding [Finite E] [Group.IsPerfect E] :
    ∃ (S : Type) (_ : Group S), Finite S ∧ IsSimpleGroup S ∧ Group.IsPerfect S ∧
      Subgroup.center S = ⊥ ∧ ∃ j : E →* S, Function.Injective j := by
  classical
  let _ := Fintype.ofFinite E
  have h : 5 ≤ Nat.card (E ⊕ Fin 5) := by rw [Nat.card_sum, Nat.card_fin]; omega
  let f := (Equiv.Perm.sumCongrHom E (Fin 5)).comp ((MulAction.toPermHom E E).prod 1)
  refine ⟨alternatingGroup (E ⊕ Fin 5), inferInstance, inferInstance,
    alternatingGroup.isSimpleGroup h, ⟨commutator_alternatingGroup_eq_top h⟩,
    alternatingGroup.center_eq_bot (by omega), f.codRestrict _
      (fun x ↦ alternatingGroup.commutator_perm_le
        (Subgroup.map_le_commutator_of_isPerfect ⊤ f ⟨x, trivial, rfl⟩)), ?_⟩
  intro x y hxy
  have he : f x = f y := congrArg Subtype.val hxy
  exact MulAction.toPerm_injective (α := E) (β := E)
    (congrArg Prod.fst (Equiv.Perm.sumCongrHom_injective he))

private def base : (S → E) →* E ≀ᵣ S where
  toFun x := ⟨x, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

variable [DecidableEq S]

private def atCoord (i : S) : E →* E ≀ᵣ S :=
  base.comp (MonoidHom.mulSingle (fun _ ↦ E) i)

private theorem separate {i j : S} (h : i ≠ j) (x y : E) :
    Commute (atCoord i x) (atCoord j y) :=
  (Pi.mulSingle_commute (f := fun _ ↦ E) h x y).map base

private theorem shift (t : S) (x : E) :
    inl t * atCoord 1 x = atCoord t x * inl t := by
  apply RegularWreathProduct.ext
  · funext i
    change (1 : S → E) i * (Pi.mulSingle (1 : S) x : S → E) (t⁻¹ * i) =
      (Pi.mulSingle t x : S → E) i * (1 : S → E) (1⁻¹ * i)
    simp [Pi.mulSingle_apply, inv_mul_eq_one, eq_comm]
  · exact (mul_one t).trans (one_mul t).symm

omit [DecidableEq S] in
private theorem perfect_wreath [Finite S] [Group.IsPerfect E] [Group.IsPerfect S] :
    Group.IsPerfect (E ≀ᵣ S) := by
  classical
  let _ := Fintype.ofFinite S
  refine ⟨(Subgroup.eq_top_iff' _).mpr ?_⟩
  rintro ⟨x, t⟩
  have hx : x ∈ (commutator (E ≀ᵣ S)).comap base := by
    rw [← Finset.noncommProd_mulSingle x]
    exact Subgroup.noncommProd_mem _ _ fun i _ ↦
      Subgroup.map_le_commutator_of_isPerfect ⊤ (atCoord i) ⟨x i, trivial, rfl⟩
  have he : (⟨x, t⟩ : E ≀ᵣ S) = base x * inl t := by ext <;> simp [base]
  rw [he]
  exact Subgroup.mul_mem _ hx
    (Subgroup.map_le_commutator_of_isPerfect ⊤ inl ⟨t, trivial, rfl⟩)

private def actionCopy : S →* (E ≀ᵣ S) ≀ᵣ S := (atCoord 1).comp inl

private def markedCopy (t : S) : E →* (E ≀ᵣ S) ≀ᵣ S := (atCoord t).comp (atCoord 1)

private def diagonal (j : E →* S) {t : S} (ht : t ≠ 1) : E →* (E ≀ᵣ S) ≀ᵣ S where
  toFun x := actionCopy (j x) * markedCopy t x
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    exact ((separate ht (atCoord 1 x) (inl (j y))).mul_mul_mul_comm _ _).symm

private theorem kill_mark [Group.IsPerfect E] {t : S} (ht : t ≠ 1)
    (f : (E ≀ᵣ S) ≀ᵣ S →* F) (hf : ∀ q : S, f (actionCopy q) = 1) (x : E) :
    f (markedCopy t x) = 1 := by
  let g := f.comp (atCoord t)
  have hg (q : S) : g (inl q) = 1 := by
    have h := congrArg f (shift t (inl q : E ≀ᵣ S))
    rw [map_mul, map_mul, show f (atCoord 1 (inl q)) = 1 from hf q, mul_one] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have he (y : E) : g (atCoord 1 y) = g (atCoord t y) := by
    have h := congrArg g (shift t y)
    rwa [map_mul, map_mul, hg, one_mul, mul_one] at h
  have hk : commutator E ≤ (g.comp (atCoord 1)).ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    change Commute (g (atCoord 1 a)) (g (atCoord 1 b))
    rw [he a]
    exact (separate ht a b).map g
  exact hk (Group.IsPerfect.mem_commutator (g := x))

private theorem kill_diagonal [Group.IsPerfect E] [IsSimpleGroup S]
    (hc : Subgroup.center S = ⊥) (j : E →* S) (hj : Function.Injective j) {t : S}
    (ht : t ≠ 1) (f : (E ≀ᵣ S) ≀ᵣ S →* F) (x : E) (hx : x ≠ 1)
    (h : f (diagonal j ht x) = 1) (y : E) : f (diagonal j ht y) = 1 := by
  let g : S →* F := f.comp actionCopy
  have hg : ∀ q : S, f (actionCopy q) = 1 := by
    rcases Subgroup.Normal.eq_bot_or_eq_top g.ker with hker | hker
    · apply False.elim
      have he : f (actionCopy (j x)) = (f (markedCopy t x))⁻¹ :=
        eq_inv_of_mul_eq_one_left ((map_mul f _ _).symm.trans h)
      have hz : j x ∈ Subgroup.center S := by
        apply Subgroup.mem_center_iff.mpr
        intro q
        apply (MonoidHom.ker_eq_bot_iff g).mp hker
        rw [map_mul, map_mul]
        change f (actionCopy q) * f (actionCopy (j x)) = f (actionCopy (j x)) * f (actionCopy q)
        rw [he]
        exact ((separate ht.symm (inl q) (atCoord 1 x)).map f).inv_right.eq
      rw [hc, Subgroup.mem_bot] at hz
      exact hx (hj (hz.trans (map_one j).symm))
    · exact (Subgroup.eq_top_iff' _).mp hker
  change f (actionCopy (j y) * markedCopy t y) = 1
  rw [map_mul, hg, kill_mark ht f hg, one_mul]

omit [DecidableEq S] in
private theorem left_mul {x y : E ≀ᵣ S} (hx : x.right = 1) (t : S) :
    (x * y).left t = x.left t * y.left t := by simp [hx]

private theorem diagonal_left (j : E →* S) {t : S} (ht : t ≠ 1) (x : E) :
    (diagonal j ht x).left t = atCoord 1 x := by
  change ((atCoord 1 (inl (j x))) * atCoord t (atCoord 1 x)).left t = _
  simp [atCoord, base, ht]

/-- Every finite perfect group `E` occurs as a split quotient of a subgroup `P` two
simple steps below a finite perfect group `F`. Any homomorphism out of `F` killing a
nonidentity element of the section kills its whole image. -/
public theorem exists_marked_extension (E : Type) [Group E] [Finite E] [Group.IsPerfect E] :
    ∃ (F : Type) (_ : Group F), Finite F ∧ Group.IsPerfect F ∧
      ∃ (P B : Subgroup F) (π : P →* E) (s : E →* P),
        SimpleStep P B ∧ SimpleStep B ⊤ ∧ (∀ x, π (s x) = x) ∧
        ∀ (D : Type) [Group D] (f : F →* D) (x : E), x ≠ 1 → f (s x) = 1 →
          ∀ y, f (s y) = 1 := by
  classical
  obtain ⟨S, gS, fS, sS, pS, hc, j, hj⟩ := alternating_embedding (E := E)
  obtain ⟨t, ht⟩ := exists_ne (1 : S)
  let W := E ≀ᵣ S
  let F := W ≀ᵣ S
  have : Group.IsPerfect W := perfect_wreath
  let B : Subgroup F := rightHom.ker
  have hB (x : B) : x.val.right = 1 := x.property
  let p : B →* S := {
    toFun x := (x.val.left t).right
    map_one' := rfl
    map_mul' x y := by
      exact congrArg RegularWreathProduct.right (left_mul (y := y.val) (hB x) t) }
  have hp : Function.Surjective p := by
    intro q
    refine ⟨⟨atCoord t (inl q), rfl⟩, ?_⟩
    change ((atCoord t (inl q : W)).left t).right = q
    simp [atCoord, base]
  let P := p.ker.map B.subtype
  have hP (x : P) : x.val.right = 1 ∧ (x.val.left t).right = 1 := by
    obtain ⟨y, hy, hxy⟩ := x.property
    rw [← hxy]
    exact ⟨hB y, hy⟩
  let π : P →* E := {
    toFun x := (x.val.left t).left 1
    map_one' := rfl
    map_mul' x y := by
      exact (congrArg (fun z : W ↦ z.left 1) (left_mul (y := y.val) (hP x).1 t)).trans
        (left_mul (hP x).2 1) }
  have hs (x : E) : diagonal j ht x ∈ P := by
    refine ⟨⟨diagonal j ht x, ?_⟩, ?_, rfl⟩
    · change (diagonal j ht x).right = 1
      exact one_mul (1 : S)
    · change ((diagonal j ht x).left t).right = 1
      rw [diagonal_left]
      rfl
  let s := (diagonal j ht).codRestrict P hs
  refine ⟨F, inferInstance, inferInstance, perfect_wreath, P, B, π, s, ?_, ?_, ?_, ?_⟩
  · exact SimpleStep.of_ker (Subgroup.map_subtype_le _) p hp
      (Subgroup.comap_map_eq_self_of_injective B.subtype_injective _)
  · refine SimpleStep.of_ker le_top (rightHom.comp (⊤ : Subgroup F).subtype)
      (fun q ↦ ⟨⟨inl q, Subgroup.mem_top _⟩, rfl⟩) rfl
  · intro x
    change ((diagonal j ht x).left t).left 1 = x
    rw [diagonal_left]
    exact Pi.mulSingle_eq_same _ _
  · intro D _ f x hx h y
    exact kill_diagonal hc j hj ht f x hx h y

end LocallyFiniteSeries
