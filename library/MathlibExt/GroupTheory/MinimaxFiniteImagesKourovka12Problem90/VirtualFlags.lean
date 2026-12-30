/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SelbergFiniteIndexTorsionFree
public import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Vanishing of products of differences for soluble linear groups -/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.Minimax

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Every product of `n` differences from the action of `D` kills `x`. -/
@[expose] public def Vanishes (ρ : G →* V ≃ₗ[K] V) (D : Subgroup G) : ℕ → V → Prop
  | 0, x => x = 0
  | n + 1, x => ∀ g ∈ D, Vanishes ρ D n (ρ g x - x)

variable [FiniteDimensional K V]

private theorem torsionFreeRestriction [CharZero K] [Group.FG G] (ρ : G →* V ≃ₗ[K] V) :
    ∃ J : Subgroup G, J.FiniteIndex ∧ ∀ g ∈ J, IsOfFinOrder (ρ g) → ρ g = 1 := by
  let e := ((Matrix.GeneralLinearGroup.toLin' (Module.finBasis K V)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V)).symm
  let f := e.toMonoidHom.comp ρ
  obtain ⟨L, hL, ht⟩ := LinearGroupFinitenessWanted.selberg_finiteIndex_torsionFree f.range
    (Group.fg_of_surjective f.rangeRestrict_surjective)
  refine ⟨L.comap f.rangeRestrict, inferInstance, ?_⟩
  intro g hg hg'
  let x : L := ⟨f.rangeRestrict g, hg⟩
  have hx : IsOfFinOrder x := by
    apply (Function.Injective.isOfFinOrder_iff L.subtype_injective).mp
    apply (Function.Injective.isOfFinOrder_iff f.range.subtype_injective).mp
    exact (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mpr hg'
  have hx1 : x = 1 := by_contra fun hn ↦ not_isOfFinOrder_of_isMulTorsionFree hn hx
  apply e.injective
  rw [map_one]
  exact congrArg (fun y : L ↦ y.val.val) hx1

private theorem finiteOrbit (ρ : G →* V ≃ₗ[K] V) (D : Subgroup G) [D.Normal]
    (hc : ∀ i j : D, Commute (ρ i).toLinearMap (ρ j).toLinearMap)
    (χ : D → K) (W : Submodule K V) (hW : W ≠ ⊥)
    (hχ : ∀ x, x ∈ W ↔ ∀ g : D, ρ g x = χ g • x) :
    ∃ J : Subgroup G, J.FiniteIndex ∧ ∀ g ∈ J, ∀ x ∈ W, ρ g x ∈ W := by
  let T : D → Module.End K V := fun d ↦ (ρ d).toLinearMap
  let C : G →* MulAut D := MulAut.conjNormal
  let ψ : G → D → K := fun g d ↦ χ (C g⁻¹ d)
  have move (g : G) (d : D) {x : V} (hx : x ∈ W) :
      ρ d (ρ g x) = ψ g d • ρ g x := by
    have he : g * (C g⁻¹ d : G) = d * g := by
      rw [MulAut.conjNormal_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_apply_eq_comp, ← map_mul, ← he, map_mul, mul_apply_eq_comp,
      (hχ x).mp hx (C g⁻¹ d), map_smul]
  have hfin : (Set.range ψ).Finite := by
    have hi := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
      (fun i j ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))
    refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hi).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    intro he
    have hm : ρ g x ∈ ⨅ d, (T d).maxGenEigenspace (ψ g d) :=
      (Submodule.mem_iInf _).mpr fun d ↦ Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (move g d hx))
    rw [he, Submodule.mem_bot] at hm
    exact hx0 ((ρ g).map_eq_zero_iff.mp hm)
  let J : Subgroup G := {
    carrier := {g | ∀ d, χ (C g d) = χ d}
    one_mem' := by intro d; simp
    mul_mem' := by
      intro g h hg hh d
      rw [map_mul, MulAut.mul_apply, hg, hh]
    inv_mem' := by
      intro g hg d
      rw [← hg (C g⁻¹ d), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl }
  refine ⟨J, Subgroup.finiteIndex_iff_finite_quotient.mpr ?_, ?_⟩
  · choose rep hrep using (QuotientGroup.mk_surjective (s := J))
    have : Finite (Set.range ψ) := hfin.to_subtype
    apply Finite.of_injective (fun x : G ⧸ J ↦ (⟨ψ (rep x), rep x, rfl⟩ : Set.range ψ))
    intro x y hxy
    have he : ψ (rep x) = ψ (rep y) := congrArg Subtype.val hxy
    rw [← hrep x, ← hrep y, QuotientGroup.eq]
    intro d
    rw [map_mul, MulAut.mul_apply]
    change ψ (rep x) (C (rep y) d) = χ d
    rw [he]
    unfold ψ
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · intro g hg x hx
    apply (hχ _).mpr
    intro d
    rw [move g d hx, show ψ g d = χ d from J.inv_mem hg d]

private def UnipotentDerived (ρ : G →* V ≃ₗ[K] V) : Prop :=
  ∃ (J : Subgroup G) (n : ℕ), J.FiniteIndex ∧ ∀ x, Vanishes ρ ⁅J, J⁆ n x

omit [FiniteDimensional K V] in
private theorem ascend {ρ : G →* V ≃ₗ[K] V} {J : Subgroup G} [J.FiniteIndex]
    (h : UnipotentDerived (ρ.comp J.subtype)) : UnipotentDerived ρ := by
  obtain ⟨L, n, hL, h⟩ := h
  refine ⟨L.map J.subtype, n, ?_, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero
  rw [← Subgroup.map_commutator]
  intro x
  specialize h x
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    intro g hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact ih _ (h a ha)

private def invertible (f : G →* Module.End K V) : G →* V ≃ₗ[K] V :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).toMonoidHom.comp f.toHomUnits

private def restrict (ρ : G →* V ≃ₗ[K] V) (W : Submodule K V)
    (hw : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W) : G →* W ≃ₗ[K] W :=
  invertible {
    toFun g := (ρ g).toLinearMap.restrict (hw g)
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ρ 1 x = x
      rw [map_one]; rfl
    map_mul' g h := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ρ (g * h) x = ρ g (ρ h x)
      rw [map_mul, mul_apply_eq_comp] }

private def quotient (ρ : G →* V ≃ₗ[K] V) (W : Submodule K V)
    (hw : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W) : G →* (V ⧸ W) ≃ₗ[K] (V ⧸ W) :=
  invertible {
    toFun g := W.mapQ W (ρ g).toLinearMap (fun x hx ↦ hw g x hx)
    map_one' := by
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := W.mkQ_surjective x
      change W.mkQ (ρ 1 x) = W.mkQ x
      rw [map_one]; rfl
    map_mul' g h := by
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := W.mkQ_surjective x
      change W.mkQ (ρ (g * h) x) = W.mkQ (ρ g (ρ h x))
      rw [map_mul, mul_apply_eq_comp] }

omit [FiniteDimensional K V] in
private theorem combine (ρ : G →* V ≃ₗ[K] V) (W : Submodule K V)
    (hw : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W)
    (ha : UnipotentDerived (restrict ρ W hw)) (hb : UnipotentDerived (quotient ρ W hw)) :
    UnipotentDerived ρ := by
  obtain ⟨A, a, hA, ha⟩ := ha
  obtain ⟨B, b, hB, hb⟩ := hb
  let D := (⁅A ⊓ B, A ⊓ B⁆ : Subgroup G)
  have h₁ (x : W) : Vanishes ρ D a x := by
    specialize ha x
    induction a generalizing x with
    | zero => exact congrArg Subtype.val (show x = 0 from ha)
    | succ a ih =>
      intro g hg
      exact ih _ (ha g (Subgroup.commutator_mono inf_le_left inf_le_left hg))
  refine ⟨A ⊓ B, a + b, inferInstance, ?_⟩
  intro x
  specialize hb (W.mkQ x)
  induction b generalizing x with
  | zero => exact h₁ ⟨x, (Submodule.Quotient.mk_eq_zero W).mp hb⟩
  | succ b ih =>
    intro g hg
    apply ih
    rw [map_sub]
    exact hb g (Subgroup.commutator_mono inf_le_right inf_le_right hg)

private theorem scalarTorsion [Nontrivial V] (ρ : G →* V ≃ₗ[K] V) {g : G}
    (hg : g ∈ commutator G) (a : K) (ha : ∀ x, ρ g x = a • x) : IsOfFinOrder (ρ g) := by
  have hdet : LinearEquiv.det (ρ g) = 1 :=
    Group.Abelianization.commutator_le_ker (LinearEquiv.det.comp ρ) hg
  have he : (ρ g).toLinearMap = a • LinearMap.id := LinearMap.ext ha
  have hp : a ^ Module.finrank K V = 1 := by
    have hd := congrArg Units.val hdet
    rw [LinearEquiv.coe_det, he, LinearMap.det_smul, LinearMap.det_id, mul_one] at hd
    exact hd
  have hpow (n : ℕ) (x : V) : (ρ g ^ n) x = a ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ha, ih, smul_smul, pow_succ']
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Module.finrank_pos (R := K) (M := V), ?_⟩
  apply LinearEquiv.ext
  intro x
  rw [hpow, hp, one_smul]
  rfl

variable [IsAlgClosed K] [CharZero K] [Group.FG G]

private theorem virtualAux [Group.IsSolvable G] (ρ : G →* V ≃ₗ[K] V)
    (d : ℕ) (hd : Module.finrank K V = d) : UnipotentDerived ρ := by
  induction d using Nat.strong_induction_on generalizing G V with
  | ind d dimStep =>
    cases subsingleton_or_nontrivial V with
    | inl h => exact ⟨⊤, 0, inferInstance, fun x ↦ Subsingleton.elim x 0⟩
    | inr h =>
      obtain ⟨l, hl⟩ := Group.IsSolvable.solvable (G := G)
      have hk : Subgroup.derivedSeries G l ≤ ρ.ker := hl.le.trans bot_le
      clear hl
      induction l generalizing G with
      | zero =>
        refine ⟨⊤, 1, inferInstance, fun x g _ ↦ ?_⟩
        have hg : ρ g = 1 := hk (Subgroup.mem_top _)
        change ρ g x - x = 0
        simp [hg]
      | succ l lengthStep =>
        let D := Subgroup.derivedSeries G l
        let T : D → Module.End K V := fun g ↦ (ρ g).toLinearMap
        have hc (i j : D) : Commute (T i) (T j) := by
          have he : ⁅ρ i, ρ j⁆ = 1 := by
            rw [← map_commutatorElement]
            exact hk (Subgroup.commutator_mem_commutator i.property j.property)
          exact congrArg LinearEquiv.toLinearMap
            (commutatorElement_eq_one_iff_commute.mp he).eq
        obtain ⟨χ, v, hv, hχ⟩ := Module.End.exists_common_eigenvector_of_commute T hc
        let W := ⨅ i : D, (T i).eigenspace (χ i)
        have hw (x : V) : x ∈ W ↔ ∀ i : D, ρ i x = χ i • x := by
          simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
          rfl
        have hW : W ≠ ⊥ := by
          intro he
          have hm := (hw v).mpr hχ
          rw [he, Submodule.mem_bot] at hm
          exact hv hm
        by_cases htop : W = ⊤
        · have hscalar (g : D) (x : V) : ρ g x = χ g • x :=
            (hw x).mp (htop.symm ▸ Submodule.mem_top) g
          by_cases hl : l = 0
          · subst l
            refine ⟨⊤, 1, inferInstance, fun x g hg ↦ ?_⟩
            have h1 : ρ g = 1 := hk hg
            change ρ g x - x = 0
            simp [h1]
          obtain ⟨J, hJ, ht⟩ := torsionFreeRestriction ρ
          apply ascend (J := J)
          apply lengthStep
          intro g hg
          have hgD : (g : G) ∈ D :=
            Subgroup.map_derivedSeries_le_derivedSeries J.subtype l
              (Subgroup.mem_map_of_mem _ hg)
          have hgc : (g : G) ∈ commutator G :=
            Subgroup.derivedSeries_antitone G (Nat.one_le_iff_ne_zero.mpr hl) hgD
          exact ht g g.property (scalarTorsion ρ hgc _ (hscalar ⟨g, hgD⟩))
        obtain ⟨J, hJ, hstab⟩ := finiteOrbit ρ D hc χ W hW hw
        have hlt : Module.finrank K W < d := (Submodule.finrank_lt htop).trans_eq hd
        have hq : Module.finrank K (V ⧸ W) < d := by
          have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
          exact (Nat.lt_add_of_pos_right (Module.finrank_pos (R := K) (M := W))).trans_eq
            (W.finrank_quotient_add_finrank.trans hd)
        apply ascend (J := J)
        apply combine (ρ.comp J.subtype) W (fun g : J ↦ hstab g g.property)
        · exact dimStep _ hlt _ rfl
        · exact dimStep _ hq _ rfl

/-- In a finite-dimensional representation of a finitely generated soluble group over an
algebraically closed field of characteristic zero, products of sufficiently many differences
from the derived group of a suitable finite-index subgroup vanish. -/
public theorem virtualFlags [Group.IsSolvable G] (ρ : G →* V ≃ₗ[K] V) :
    ∃ (J : Subgroup G) (n : ℕ), J.FiniteIndex ∧ ∀ x, Vanishes ρ ⁅J, J⁆ n x :=
  virtualAux ρ _ rfl

end MathlibExt.GroupTheory.Minimax
