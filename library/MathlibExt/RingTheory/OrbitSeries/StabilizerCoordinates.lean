/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.GridBasis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Coordinates on a stabilizer grid

Use the hyperplane equation and extensions of the dual basis of the translation space
which vanish on the chosen axis. The increments of all the original variables are linear
combinations of the increments of these coordinates.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries.Plane

open MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))} {W : Plane p n}

/-- The pointwise stabilizer viewed as a matrix subgroup of the ambient general linear group. -/
def matrixStab (W : Plane p n) (G : Subgroup (GL (Fin n) (ZMod p))) :=
  (W.stab G).map G.subtype

/-- Reindex the pointwise stabilizer by its ambient matrices, using
`Subgroup.equivMapOfInjective` for the inclusion of `G`. -/
def matrixEquiv (W : Plane p n) (G : Subgroup (GL (Fin n) (ZMod p))) :
    W.stab G ≃ W.matrixStab G :=
  ((W.stab G).equivMapOfInjective G.subtype Subtype.val_injective).toEquiv

namespace Grid
local notation "K" => ZMod p
local notation "V" => Fin n → ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)

/-- One index per translation coordinate, numbered using a basis of the translation space. -/
abbrev Directions (D : W.Grid G) := Fin (Module.finrank K D.space)

/-- Exponent bounds for the normal coordinate (`none`) and each translation coordinate. -/
def width (D : W.Grid G) : Option D.Directions → ℕ
  | none => Nat.card D.scales
  | some _ => p

/-- All grid bounds are positive, including for a trivial scalar subgroup. -/
theorem width_pos (D : W.Grid G) (i : Option D.Directions) : 0 < D.width i := by
  cases i
  · exact Nat.card_pos
  · exact (Fact.out : p.Prime).pos

/-- Extend one dual coordinate of the translation space to the ambient space and make
it vanish on the chosen axis, using `LinearMap.exists_extend`. -/
def tangentForm (D : W.Grid G) (j : D.Directions) : V →ₗ[K] K :=
  let l := ((Module.finBasis K D.space).coord j).exists_extend.choose
  l - (l D.axis) • W.normal

private theorem tangent_axis (D : W.Grid G) (j : D.Directions) : D.tangentForm j D.axis = 0 := by
  simp [tangentForm, D.level]

private theorem tangent_space (D : W.Grid G) (j : D.Directions) (u : D.space) :
    D.tangentForm j u.val = (Module.finBasis K D.space).repr u j := by
  have he := DFunLike.congr_fun ((Module.finBasis K D.space).coord j).exists_extend.choose_spec u
  simpa only [tangentForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    W.mem_iff.mp (D.tangent u.property), mul_zero, sub_zero, LinearMap.comp_apply,
    Submodule.subtype_apply, Module.Basis.coord_apply] using he

/-- The normal equation or one of the linear polynomials dual to a translation direction. -/
def coord (D : W.Grid G) : Option D.Directions → S
  | none => W.equation
  | some i => form (D.tangentForm i)

/-- Every grid coordinate is homogeneous of degree one. -/
theorem coord_hom (D : W.Grid G) (i : Option D.Directions) : (D.coord i).IsHomogeneous 1 := by
  cases i
  · exact W.homogeneous
  · exact form_homogeneous _

private theorem subst_normal (D : W.Grid G) (z : D.scales × D.space) :
    substBy (D.rows z).val W.equation = C z.1.val.val * W.equation := by
  apply linear_ext (substBy_homogeneous _ W.homogeneous) (W.homogeneous.C_mul _)
  intro v
  rw [eval_substBy, D.action, equation, eval_form, map_mul, eval_C, eval_form,
    map_add, map_smul, map_add, map_smul, D.level, W.mem_iff.mp (D.tangent z.2.property),
    smul_eq_mul, smul_eq_mul]
  ring

private theorem subst_tangent (D : W.Grid G) (z : D.scales × D.space) (j : D.Directions) :
    substBy (D.rows z).val (D.coord (some j)) = D.coord (some j) +
      C ((Module.finBasis K D.space).repr z.2 j) * W.equation := by
  apply linear_ext (substBy_homogeneous _ (D.coord_hom _))
    ((D.coord_hom _).add (W.homogeneous.C_mul _))
  intro v
  rw [eval_substBy, D.action, coord, eval_form, map_add, map_smul, map_add, map_smul,
    D.tangent_axis, D.tangent_space, smul_zero, zero_add, smul_eq_mul]
  rw [map_add, map_mul, eval_C, equation, eval_form, eval_form, mul_comm]

private theorem subst_variable (D : W.Grid G) (z : D.scales × D.space) (r : Fin n) :
    substBy (D.rows z).val (X r) = X r +
      C ((z.1.val.val - 1) * D.axis r + z.2.val r) * W.equation := by
  apply linear_ext (substBy_homogeneous _ (isHomogeneous_X _ _))
    ((isHomogeneous_X _ _).add (W.homogeneous.C_mul _))
  intro v
  rw [eval_substBy, D.action, eval_X, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, map_add, eval_X, map_mul, eval_C, equation, eval_form, mul_comm]

private theorem decompose (D : W.Grid G) (u : D.space) (r : Fin n) :
    u.val r = ∑ i, ((Module.finBasis K D.space).repr u i) *
      (Module.finBasis K D.space i).val r := by
  have e := congrArg D.space.subtype ((Module.finBasis K D.space).sum_repr u)
  rw [map_sum] at e
  simpa only [Finset.sum_apply, map_smul, Submodule.subtype_apply, Pi.smul_apply,
    smul_eq_mul] using (congrFun e r).symm

/-- The change in a coordinate variable across stabilizer rows is a linear combination of
the changes in the normal and tangential grid coordinates. -/
theorem increment (D : W.Grid G) (r : Fin n) :
    column (W.matrixStab G) (X r) - (X r : S) • (1 : W.matrixStab G → S) =
      (C (D.axis r) : S) • (column (W.matrixStab G) (D.coord none) -
        D.coord none • (1 : W.matrixStab G → S)) +
      ∑ i : D.Directions, (C ((Module.finBasis K D.space i).val r) : S) •
        (column (W.matrixStab G) (D.coord (some i)) -
          D.coord (some i) • (1 : W.matrixStab G → S)) := by
  funext g
  obtain ⟨h, rfl⟩ := (W.matrixEquiv G).surjective g
  obtain ⟨z, rfl⟩ := D.rows.surjective h
  have e (a : S) : column (W.matrixStab G) a (W.matrixEquiv G (D.rows z)) =
      substBy (D.rows z).val a := rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Finset.sum_apply, e, D.subst_variable, D.subst_tangent, add_sub_cancel_left]
  rw [coord, D.subst_normal, D.decompose z.2, map_add, map_mul, map_sub, map_one, map_sum,
    add_mul, Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

/-- For a grid of a hyperplane `W` and matrix subgroup `G` over the prime field, let `v` be
any grid column of the pointwise stabilizer, of width `m`. There exist polynomials `a, b`
with `v ^ m = a • 1 + b • v` and `b = 0` if `m = 1`. -/
theorem reduce (D : W.Grid G) (i : Option D.Directions) :
    ∃ a b : S, (D.width i = 1 → b = 0) ∧
      column (W.matrixStab G) (D.coord i) ^ D.width i =
        a • (1 : W.matrixStab G → S) + b • column (W.matrixStab G) (D.coord i) := by
  cases i with
  | none =>
    refine ⟨W.equation ^ Nat.card D.scales, 0, fun _ => rfl, ?_⟩
    rw [zero_smul, add_zero]
    funext g
    obtain ⟨h, rfl⟩ := (W.matrixEquiv G).surjective g
    obtain ⟨z, rfl⟩ := D.rows.surjective h
    change (substBy (D.rows z).val W.equation) ^ Nat.card D.scales =
      W.equation ^ Nat.card D.scales * 1
    have he : z.1.val.val ^ Nat.card D.scales = 1 := by
      let f : D.scales →* K := (Units.coeHom K).comp D.scales.subtype
      change (f z.1) ^ Nat.card D.scales = 1
      rw [← map_pow, pow_card_eq_one', map_one]
    rw [D.subst_normal, mul_pow, ← map_pow, he, map_one, one_mul, mul_one]
  | some j =>
    let y := D.coord (some j)
    let x := W.equation
    refine ⟨y ^ p - x ^ (p - 1) * y, x ^ (p - 1), ?_, ?_⟩
    · exact fun e => ((Fact.out : p.Prime).ne_one e).elim
    funext g
    obtain ⟨h, rfl⟩ := (W.matrixEquiv G).surjective g
    obtain ⟨z, rfl⟩ := D.rows.surjective h
    change (substBy (D.rows z).val (D.coord (some j))) ^ p =
      (y ^ p - x ^ (p - 1) * y) * 1 + x ^ (p - 1) * substBy (D.rows z).val (D.coord (some j))
    rw [D.subst_tangent, add_pow_char, mul_pow, ← map_pow, ZMod.pow_card]
    have e : W.equation ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [e]
    unfold y x
    ring

/-- Grid monomials with exponents strictly below the indicated bounds span the column of
every polynomial on the stabilizer. -/
theorem column_in_box (D : W.Grid G) (f : S) :
    column (W.matrixStab G) f ∈
      boxSpan S D.width (fun i => column (W.matrixStab G) (D.coord i)) := by
  let U := boxSpan S D.width (fun i => column (W.matrixStab G) (D.coord i))
  induction f using MvPolynomial.induction_on with
  | C a =>
    have eq : column (W.matrixStab G) (C a) = (C a : S) • (1 : W.matrixStab G → S) := by
      funext g
      change substBy g (C a) = C a * 1
      rw [mul_one]; exact (substBy g).commutes a
    rw [eq]
    exact U.smul_mem _ (one_mem_box _ D.width_pos _)
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  | mul_X f r hf =>
    let v := column (W.matrixStab G) f
    have hi (i : Option D.Directions) :
        v * (column (W.matrixStab G) (D.coord i) - D.coord i • (1 : W.matrixStab G → S)) ∈ U := by
      rw [mul_sub, mul_smul_comm, mul_one]
      exact U.sub_mem (box_mul D.width_pos D.reduce hf i) (U.smul_mem _ hf)
    rw [map_mul, sub_eq_iff_eq_add.mp (D.increment r), mul_add, mul_add, Finset.mul_sum,
      mul_smul_comm, mul_smul_comm, mul_one]
    refine U.add_mem (U.add_mem (U.smul_mem _ (hi none)) ?_) (U.smul_mem _ hf)
    apply Submodule.sum_mem
    intro i _
    rw [mul_smul_comm]
    exact U.smul_mem _ (hi (some i))

end Grid

end MathlibExt.OrbitSeries.Plane
