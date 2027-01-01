/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FittingClass.Lockett
public import MathlibExt.GroupTheory.RegularWreathProduct.Map
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Fintype.Option

/-!
# Radicals and regular wreath products

Let `A` and `T` be finite groups and `X` a Fitting class with a finite member. If `upperRad X A`
is proper in `A`, an element of `A ≀ᵣ T` lies in the upper radical exactly when its acting
component is trivial and all its base coordinates belong to `upperRad X A`.

## References

* [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
  (Lemmas 1.2.24 and 3.1.13)][reifferscheid2002fitting].
-/

@[expose] public section

open Subgroup Function RegularWreathProduct
open scoped IsMulCommutative
open MathlibExt.GroupTheory.FittingClassWithoutInjectorKourovka12Problem96Wanted

namespace MathlibExt.GroupTheory.FittingClass

variable {X : GroupClass}

/-- The projected radical of a finite direct power is computed coordinatewise. -/
theorem upper_pi (fit : IsFitting X) (ne : NonemptyFinite X) {I G : Type} [Finite I] [Group G]
    [Finite G] {a : I → G} : a ∈ upperRad X (I → G) ↔ ∀ i, a i ∈ upperRad X G := by
  classical
  have hind (J : Type) [Finite J] :
      ∀ f : J → G, f ∈ upperRad X (J → G) ↔ ∀ j, f j ∈ upperRad X G := by
    refine Finite.induction_empty_option (P := fun V : Type ↦ Finite V →
      ∀ f : V → G, f ∈ upperRad X (V → G) ↔ ∀ j, f j ∈ upperRad X G) ?_ ?_ ?_ J inferInstance
    · intro A B e ih hB f
      have hA : Finite A := Finite.of_equiv B e.symm
      let k : (B → G) ≃* (A → G) :=
        { toFun v := v ∘ e, invFun v := v ∘ e.symm,
          left_inv v := funext fun i ↦ congrArg v (e.apply_symm_apply i),
          right_inv v := funext fun i ↦ congrArg v (e.symm_apply_apply i), map_mul' _ _ := rfl }
      rw [← mem_upper_equiv fit ne k (a := f), ih hA]
      exact (e.surjective.forall (p := fun j ↦ f j ∈ upperRad X G)).symm
    · intro _ f
      have he : f = 1 := Subsingleton.elim _ _
      simp [he]
    · intro A _ ih _ f
      let k : (Option A → G) ≃* G × (A → G) :=
        { toEquiv := Equiv.piOptionEquivProd, map_mul' _ _ := rfl }
      rw [← mem_upper_equiv fit ne k (a := f), upper_prod fit ne]
      change (f none ∈ upperRad X G ∧ (fun i ↦ f (some i)) ∈ upperRad X (A → G)) ↔ _
      rw [ih inferInstance]
      exact ⟨fun h ↦ fun | none => h.1 | some i => h.2 i, fun h ↦ ⟨h none, fun i ↦ h (some i)⟩⟩
  exact hind I a

variable (A T : Type) [Group A] [Group T]

/-- The base-group inclusion in a regular wreath product. -/
def base : (T → A) →* A ≀ᵣ T where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- The base-group inclusion is injective. -/
theorem base_inj : Injective (base A T) := fun _ _ h ↦ congrArg RegularWreathProduct.left h

/-- The base group is the kernel of the projection to the acting group. -/
theorem range_base : (base A T).range = (rightHom : A ≀ᵣ T →* T).ker := by
  ext ⟨f, t⟩
  constructor
  · rintro ⟨a, e⟩
    exact (congrArg RegularWreathProduct.right e).symm
  · change t = 1 → _
    rintro rfl
    exact ⟨f, rfl⟩

/-- The base group is normal in the wreath product. -/
theorem base_normal : (base A T).range.Normal := by
  rw [range_base]
  infer_instance

/-- The wreath product of soluble groups is soluble. -/
instance soluble_wreath [Group.IsSolvable A] [Group.IsSolvable T] : Group.IsSolvable (A ≀ᵣ T) := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable A).solvable
  have hb : Group.IsSolvable (T → A) := by
    refine ⟨n, eq_bot_iff.mpr fun f hf ↦ ?_⟩
    exact funext fun i ↦ hn.le (Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom _ i) n
      ⟨_, hf, rfl⟩)
  apply Group.isSolvable_of_ker_le_range (base A T) rightHom
  rintro ⟨f, t⟩ ht
  change t = 1 at ht
  exact ⟨f, by subst t; rfl⟩

variable {A T} in
/-- For a non-full base group, the projected wreath radical consists of radical base coordinates. -/
theorem upper_wreath (fit : IsFitting X) (ne : NonemptyFinite X) [Finite A] [Finite T]
    (hA : upperRad X A ≠ ⊤) {w : A ≀ᵣ T} :
    w ∈ upperRad X (A ≀ᵣ T) ↔ w.right = 1 ∧ ∀ i, w.left i ∈ upperRad X A := by
  classical
  have hb (f : T → A) : base A T f ∈ upperRad X (A ≀ᵣ T) ↔ ∀ i, f i ∈ upperRad X A :=
    (mem_upper_embed fit ne _ (base_inj A T) (base_normal A T)).trans (upper_pi fit ne)
  rcases w with ⟨f, t⟩
  change _ ↔ t = 1 ∧ ∀ i, f i ∈ upperRad X A
  constructor
  · intro h
    suffices ht : t = 1 by subst t; exact ⟨rfl, (hb f).mp h⟩
    by_contra ht
    apply hA (top_unique ?_)
    intro a _
    let v : A ≀ᵣ T := base A T (fun i ↦ if i = 1 then a else 1)
    let w : A ≀ᵣ T := ⟨f, t⟩
    let u := v * w * v⁻¹ * w⁻¹
    have hu : u ∈ upperRad X (A ≀ᵣ T) := (upperRad X _).mul_mem
      ((inferInstance : (upperRad X _).Normal).conj_mem w h v) ((upperRad X _).inv_mem h)
    have heu : base A T u.left = u := by
      apply RegularWreathProduct.ext
      · rfl
      · change 1 = (1 * t * 1⁻¹ * t⁻¹)
        simp
    have hc := (hb u.left).mp (heu ▸ hu) 1
    simpa [u, v, w, base, ht] using hc
  · rintro ⟨rfl, h⟩
    exact (hb f).mpr h

/-- Applying an injective homomorphism coordinatewise is injective on wreath products. -/
theorem wreathMap_inj {D E : Type} [Group D] [Group E] (f : D →* E) (hf : Injective f) :
    Injective (wreathMap T f) := by
  intro a b h
  apply RegularWreathProduct.ext
  · exact funext fun i ↦ hf (congrArg (fun w : E ≀ᵣ T ↦ w.left i) h)
  · exact congrArg (RegularWreathProduct.right : E ≀ᵣ T → T) h

private theorem mem_subnormal_upper {G : Type} [Group G] [Finite G] (fit : IsFitting X)
    (ne : NonemptyFinite X) {H : Subgroup G} (h : H.IsSubnormal) {a : H} :
    a.1 ∈ upperRad X G ↔ a ∈ upperRad X H := by
  induction h with
  | top => exact mem_upper_equiv fit ne topEquiv
  | step H K hle _ hn ih =>
    have hr : (inclusion hle).range.Normal := by rwa [inclusion_range]
    exact (ih (a := inclusion hle a)).trans (mem_upper_embed fit ne _ (inclusion_injective hle) hr)

private theorem subnormal_nil {D : Type} [Group D] [Finite D] [Group.IsNilpotent D]
    (H : Subgroup D) : H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind K ih =>
    rcases eq_or_ne K ⊤ with rfl | hk
    · exact .top
    · have hlt := Group.normalizerCondition_of_isNilpotent K hk.lt_top
      exact .step _ _ hlt.le (ih _ hlt) inferInstance

private theorem subnormal_wreath_prime {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hp : N.index.Prime) :
    (wreathMap (G ⧸ N) N.subtype).range.IsSubnormal := by
  let Q := G ⧸ N
  let q := QuotientGroup.mk' N
  let k := wreathMap Q q
  let H := (inl : Q →* Q ≀ᵣ Q).range
  have he : (wreathMap Q N.subtype).range = H.comap k := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v.right, RegularWreathProduct.ext ?_ rfl⟩
      exact funext fun i ↦ ((QuotientGroup.eq_one_iff _).mpr (v.left i).property).symm
    · rintro ⟨t, ht⟩
      have hl (i : Q) : w.left i ∈ N := (QuotientGroup.eq_one_iff _).mp
        (congrArg (fun v : Q ≀ᵣ Q ↦ v.left i) ht).symm
      exact ⟨⟨fun i ↦ ⟨w.left i, hl i⟩, w.right⟩, rfl⟩
  have hf : Fact N.index.Prime := ⟨hp⟩
  have hcard : Nat.card (Q ≀ᵣ Q) = N.index ^ (N.index + 1) := by
    rw [RegularWreathProduct.card, pow_succ]; rfl
  have hnil : Group.IsNilpotent (Q ≀ᵣ Q) := (IsPGroup.of_card hcard).isNilpotent
  rw [he]
  exact (subnormal_nil H).comap k

/-- A full base and a full prime-index normal subgroup wreath force the whole wreath to be full. -/
theorem extend_base {G : Type} [Group G] [Finite G] (fit : IsFitting X)
    (ne : NonemptyFinite X) (N : Subgroup G)
    [N.Normal] (hp : N.index.Prime) (hg : upperRad X G = ⊤)
    (hn : upperRad X (N ≀ᵣ (G ⧸ N)) = ⊤) : upperRad X (G ≀ᵣ (G ⧸ N)) = ⊤ := by
  let Q := G ⧸ N
  let W := G ≀ᵣ Q
  let f := wreathMap Q N.subtype
  let R := upperRad X W
  have he := (upper_full_equiv fit ne
    (MonoidHom.ofInjective (wreathMap_inj Q _ N.subtype_injective))).mp hn
  apply top_unique
  rintro ⟨v, t⟩ _
  have ht : (inl t : W) ∈ f.range := ⟨inl t, rfl⟩
  have hb : base G Q v ∈ R := (mem_upper_embed fit ne _ (base_inj G Q) (base_normal G Q)).mpr
    ((upper_pi fit ne (a := v)).mpr fun i ↦ hg ▸ trivial)
  have hi : (inl t : W) ∈ R :=
    (mem_subnormal_upper fit ne (subnormal_wreath_prime N hp) (a := ⟨_, ht⟩)).mpr (he ▸ trivial)
  have hw : base G Q v * inl t = (⟨v, t⟩ : G ≀ᵣ Q) := by
    ext <;> simp [base]
  exact hw ▸ R.mul_mem hb hi

private def bundle (I G P : Type) [Group G] [Group P] : (I → G) ≀ᵣ P →* (I → G ≀ᵣ P) where
  toFun w i := ⟨fun j ↦ w.left j i, w.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- With abelian acting group, full projection of a wreath persists on finite powers of its base. -/
theorem bundle_full (fit : IsFitting X) (ne : NonemptyFinite X) (I G P : Type)
    [Finite I] [Nonempty I] [Group G] [Finite G] [Group P] [Finite P] [IsMulCommutative P]
    (h : upperRad X (G ≀ᵣ P) = ⊤) : upperRad X ((I → G) ≀ᵣ P) = ⊤ := by
  classical
  let f := bundle I G P
  let i₀ := Classical.arbitrary I
  have hf : Injective f := fun _ _ he ↦ RegularWreathProduct.ext
    (funext fun j ↦ funext fun i ↦ congrArg (fun y : I → G ≀ᵣ P ↦ (y i).left j) he)
    (congrArg (fun y : I → G ≀ᵣ P ↦ (y i₀).right) he)
  have hr (w : I → G ≀ᵣ P) : w ∈ f.range ↔ ∀ i, (w i).right = (w i₀).right := by
    constructor
    · rintro ⟨a, rfl⟩ i
      rfl
    · intro hw
      exact ⟨⟨fun j i ↦ (w i).left j, (w i₀).right⟩,
        funext fun i ↦ RegularWreathProduct.ext rfl (hw i).symm⟩
  have hn : f.range.Normal := by
    constructor
    intro w hw a
    apply (hr _).mpr
    intro i
    change (a i).right * (w i).right * (a i).right⁻¹ =
      (a i₀).right * (w i₀).right * (a i₀).right⁻¹
    rw [mul_comm (a i).right, mul_comm (a i₀).right]
    simpa [mul_assoc] using (hr w).mp hw i
  apply (upper_full_embed fit ne f hf hn).mpr
  exact fun w _ ↦ (upper_pi fit ne (a := w)).mpr fun i ↦ h ▸ trivial

end MathlibExt.GroupTheory.FittingClass
