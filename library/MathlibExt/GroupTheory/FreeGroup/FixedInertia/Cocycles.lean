/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Complement
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Pi

/-!
# Crossed maps and finite traces

The values of real crossed maps on a family of group elements form a linear subspace.
On a free basis the values can be prescribed independently by lifting affine transformations.
Finite paths in the Cayley graph give linear evaluation formulas from edge increments.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {G V I J : Type} [Group G] [AddCommGroup V] [Module ℝ V]

/-- The tuples of values on `w` of maps `d` with `d (x * y) = d x + ρ x (d y)`, for a real
representation `ρ` of a group. -/
@[expose] public def values (ρ : Representation ℝ G V) (w : I → G) : Submodule ℝ (I → V) where
  carrier := {v | ∃ d : G → V, (∀ x y, d (x * y) = d x + ρ x (d y)) ∧ ∀ i, d (w i) = v i}
  zero_mem' := ⟨0, by simp, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, hc'⟩ ⟨d, hd, hd'⟩
    exact ⟨c + d, fun x y => by simp [hc, hd, add_add_add_comm], fun i => by simp [hc', hd']⟩
  smul_mem' := by
    rintro r _ ⟨d, hd, hd'⟩
    exact ⟨r • d, fun x y => by simp [hd, smul_add], fun i => by simp [hd']⟩

/-- For a finite family in a group and a finite-dimensional real representation, the
codimension of the space of crossed-map values on the family. The finiteness assumptions
ensure that the difference of finranks computes codimension, even though Lean defines
`Module.finrank` for arbitrary modules. -/
@[expose] public def defect [_hI : Finite I] [_hV : FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) (w : I → G) : ℕ :=
  Module.finrank ℝ (I → V) - Module.finrank ℝ (values ρ w)

/-- For two finite families in groups with finite-dimensional real representations,
suppose a surjective linear map between the tuple spaces sends crossed-map values
on the first family to crossed-map values on the second. Then the defect of the
second family is at most that of the first. This applies
`LinearMap.finrank_le_finrank_of_surjective` to the induced map on quotients. -/
public theorem defect_le_of_surjective {H W : Type} [Group H] [AddCommGroup W] [Module ℝ W]
    [Finite I] [Finite J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ρ : Representation ℝ G V} {σ : Representation ℝ H W} {w : I → G} {v : J → H}
    (B : (I → V) →ₗ[ℝ] (J → W)) (hB : Function.Surjective B)
    (h : values ρ w ≤ (values σ v).comap B) : defect σ v ≤ defect ρ w := by
  have hs : Function.Surjective ((values ρ w).mapQ (values σ v) B h) := by
    intro y
    obtain ⟨y, rfl⟩ := (values σ v).mkQ_surjective y
    obtain ⟨z, rfl⟩ := hB y
    exact ⟨(values ρ w).mkQ z, rfl⟩
  unfold defect
  rw [← (values ρ w).finrank_quotient_add_finrank, ← (values σ v).finrank_quotient_add_finrank,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- For every natural number `k` there is a real representation on a finite coordinate
space of dimension strictly greater than `k` times the defect on the finite family `w`. -/
@[expose] public def SmallDefect [Finite I] (w : I → G) : Prop :=
  ∀ k : ℕ, ∃ (X : Type) (_ : Fintype X) (ρ : Representation ℝ G (X → ℝ)),
    defect ρ w * k < Fintype.card X

omit [Module ℝ V] in
/-- Given a free basis and a representation over a field, arbitrary values on that
basis extend to a crossed map on the group. -/
public theorem exists_crossed {k : Type} [Field k] [Module k V] (a : FreeGroupBasis J G)
    (ρ : Representation k G V) (z : J → V) :
    ∃ d : G → V, (∀ x y, d (x * y) = d x + ρ x (d y)) ∧ ∀ j, d (a j) = z j := by
  let R := (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp ρ.asGroupHom
  let f (j : J) := AffineEquiv.ofLinearEquiv (R (a j)) 0 (z j)
  let F := a.lift f
  have hF (j : J) : F (a j) = f j := by simp [F]
  have hl : AffineEquiv.linearHom.comp F = R := by
    apply a.ext_hom
    intro i
    rw [MonoidHom.comp_apply, hF]
    exact AffineEquiv.linear_ofLinearEquiv _ _ _
  refine ⟨fun g => F g 0, ?_, fun i => by simp [hF, f]⟩
  intro x y
  change F (x * y) 0 = F x 0 + ρ x (F y 0)
  rw [_root_.map_mul, add_comm]
  have he : (F x).linear = R x := DFunLike.congr_fun hl x
  have hv := (F x).map_vadd 0 (F y 0)
  rw [he, vadd_eq_add, add_zero, vadd_eq_add] at hv
  exact hv

/-- If `w` is an injectively indexed subfamily of a free basis, every tuple of values
on `w` is realized by a crossed map for any real representation. -/
public theorem values_basis (a : FreeGroupBasis J G) (ρ : Representation ℝ G V) (i : I ↪ J) :
    values ρ (fun t => a (i t)) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨d, hd, hz⟩ := exists_crossed a ρ (Function.extend i v 0)
  exact ⟨d, hd, fun t => (hz _).trans (i.injective.extend_apply v 0 t)⟩

private theorem path_trace (a : FreeGroupBasis J G) (x : FreeGroup J) (g : G) :
    ∃ S : Finset G, ∀ (U V : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      (A : G → J → U →ₗ[ℝ] V), ∃ E : U →ₗ[ℝ] V, ∀ (z : U) (d : G → V),
      (∀ h ∈ S, ∀ j, h * a j ∈ S → d (h * a j) = d h + A h j z) →
      d (g * a.repr.symm x) = d g + E z := by
  classical
  induction x generalizing g with
  | one =>
    refine ⟨∅, fun U V _ _ _ _ _ => ⟨0, ?_⟩⟩
    intros
    simp
  | of j =>
    refine ⟨{g, g * a j}, fun U V _ _ _ _ A => ⟨A g j, ?_⟩⟩
    intro z d hd
    exact hd g (by simp) j (by simp)
  | inv_of j _ =>
    let h := g * (a j)⁻¹
    have hh : h * a j = g := inv_mul_cancel_right g (a j)
    refine ⟨{h, g}, fun U V _ _ _ _ A => ⟨-A h j, ?_⟩⟩
    intro z d hd
    have he := hd h (by simp) j (by simp [hh])
    rw [hh] at he
    rw [_root_.map_inv, LinearMap.neg_apply, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq he.symm
  | mul x y hx hy =>
    obtain ⟨S, hS⟩ := hx g
    obtain ⟨T, hT⟩ := hy (g * a.repr.symm x)
    refine ⟨S ∪ T, ?_⟩
    intro U V _ _ _ _ A
    obtain ⟨B, hB⟩ := hS U V A
    obtain ⟨C, hC⟩ := hT U V A
    refine ⟨B + C, ?_⟩
    intro z d hd
    rw [_root_.map_mul, ← mul_assoc, hC z d, hB z d, add_assoc, LinearMap.add_apply]
    · intro h hh j hj
      exact hd h (Finset.mem_union_left _ hh) j (Finset.mem_union_left _ hj)
    · intro h hh j hj
      exact hd h (Finset.mem_union_right _ hh) j (Finset.mem_union_right _ hj)

/-- For a free basis `a` and a finite family `w`, there is a finite set of vertices such
that any assignment of real linear increments to the positive edges admits a linear evaluation
on `w`. For each input it recovers the values of any function vanishing at the identity
whose differences agree with those increments on the edges inside the set. -/
public theorem finite_trace [Finite I] (a : FreeGroupBasis J G) (w : I → G) :
    ∃ S : Finset G, ∀ (U V : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      (A : G → J → U →ₗ[ℝ] V), ∃ B : U →ₗ[ℝ] (I → V), ∀ (z : U) (d : G → V), d 1 = 0 →
      (∀ h ∈ S, ∀ j, h * a j ∈ S → d (h * a j) = d h + A h j z) →
      ∀ i, d (w i) = B z i := by
  classical
  let := Fintype.ofFinite I
  choose S hS using fun i => path_trace a (a.repr (w i)) 1
  refine ⟨Finset.univ.biUnion S, ?_⟩
  intro U V _ _ _ _ A
  choose B hB using fun i => hS i U V A
  refine ⟨LinearMap.pi B, ?_⟩
  intro z d h1 hd i
  have hs : S i ⊆ Finset.univ.biUnion S :=
    Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  simpa [h1] using hB i z d (fun g hg j hj => hd g (hs hg) j (hs hj))

/-- A subgroup has right-coset representatives constant on each coset, with the
identity representing the subgroup itself, by `Subgroup.exists_isComplement_right`. -/
public theorem right_representatives (H : Subgroup G) :
    ∃ r : G → G, r 1 = 1 ∧ (∀ g, g * (r g)⁻¹ ∈ H) ∧
      ∀ g h, g * h⁻¹ ∈ H → r g = r h := by
  obtain ⟨T, hT, ht⟩ := H.exists_isComplement_right 1
  refine ⟨fun g => hT.toRightFun g, ?_, hT.mul_inv_toRightFun_mem, fun g h e => ?_⟩
  · exact congrArg Subtype.val (hT.rightQuotientEquiv.apply_symm_apply (⟨1, ht⟩ : T))
  · exact congrArg (fun q => (hT.rightQuotientEquiv q).val)
      (Quotient.sound' (QuotientGroup.rightRel_apply.mpr e)).symm

/-- For a subgroup `H`, a real representation `ρ`, and right-coset representatives `r`
constant on cosets with `r 1 = 1`, any crossed map on `H` extends to a function `d` on
the group, vanishing at the identity. Its increment from `g` to `g * a` is
`ρ g (ρ (r g)⁻¹ (d (r g * a)))`. -/
public theorem extend_crossed (H : Subgroup G) (ρ : Representation ℝ G V)
    (r : G → G) (h1 : r 1 = 1) (hr : ∀ g, g * (r g)⁻¹ ∈ H)
    (hc : ∀ g h, g * h⁻¹ ∈ H → r g = r h) (c : H → V)
    (h : ∀ x y, c (x * y) = c x + ρ x.val (c y)) :
    ∃ d : G → V, d 1 = 0 ∧ (∀ x : H, d x = c x) ∧
      ∀ g a, d (g * a) = d g + ρ g (ρ (r g)⁻¹ (d (r g * a))) := by
  let p (g : G) : H := ⟨g * (r g)⁻¹, hr g⟩
  have hp (x : H) : p x = x := by
    have hx : r x = 1 := (hc x 1 (by simp)).trans h1
    exact Subtype.ext (by simp [p, hx])
  have hz : c 1 = 0 := by simpa using h 1 1
  refine ⟨c ∘ p, (congrArg c (hp 1)).trans hz, fun x => congrArg c (hp x), ?_⟩
  intro g a
  have he : r (g * a) = r (r g * a) := hc _ _ (by simpa [mul_assoc] using hr g)
  have hm : p (g * a) = p g * p (r g * a) := by
    apply Subtype.ext
    simp [p, he, mul_assoc]
  simp only [Function.comp_apply, hm, h, p, _root_.map_mul, mul_apply_eq_comp]

end FreeGroup.FixedInertia
