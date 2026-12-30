/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicMovingEulerModels
import Mathlib.Algebra.Ring.GeomSum

/-!
# The finite moving Euler inverse

For a finite list of moving dual summands on a finite type scheme over ℂ and a
natural upper bound on its Krull dimension, the finite inverse at that bound is
a two-sided inverse to the moving Euler operator on Laurent Chow coefficients.
-/

set_option autoImplicit false

noncomputable section
namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open IntegralChowChernModels AlgebraicEquivariantCoefficientModels
open AlgebraicFixedChowModels AlgebraicMovingEulerModels
open scoped TensorProduct

variable {F : SchemeData}

private lemma ordinary_eq_zero {d : ℕ} (hd : topologicalKrullDim F.scheme.left ≤ (d : ℕ))
    {i : ℤ} (hi : i < 0 ∨ (d : ℤ) < i) (x : OrdinaryChow F i) : x = 0 := by
  have hc (z : Chow F i) : z = 0 := by
    induction z using QuotientAddGroup.induction_on with
    | _ z =>
      have hz : z = 0 := by
        apply Subtype.ext
        apply Function.locallyFinsuppWithin.ext
        intro p
        change z.val p = 0
        by_contra hp
        obtain ⟨n, hn, he⟩ := z.property p hp
        have h := Order.height_le_krullDim ((irreducibleSetEquivPoints (α := F.scheme.left)).symm p)
        rw [Order.height_orderIso, he] at h
        have : n ≤ d := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp (h.trans hd))
        omega
      rw [hz]
      rfl
  induction x using TensorProduct.inductionOn with
  | tmul q z => rw [hc z, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, zero_add]

private def piece (i : ℤ) (c : Coefficients) (x : OrdinaryChow F i) : FormalChow F :=
  c ⊗ₜ[ℚ] DirectSum.lof ℚ ℤ (OrdinaryChow F) i x

private lemma scalar_piece (a : Coefficients) (i : ℤ) (c : Coefficients)
    (x : OrdinaryChow F i) : scalarOperator F a (piece i c x) = piece i (a * c) x := by
  rfl

private lemma scalar_pow_piece (a : Coefficients) (n : ℕ) (i : ℤ) (c : Coefficients)
    (x : OrdinaryChow F i) : (scalarOperator F a ^ n) (piece i c x) = piece i (a ^ n * c) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, scalar_piece, pow_succ', mul_assoc]

private lemma cap_piece {M : F.scheme.left.Modules} {r : ℕ} (C : ChernConstruction F M r)
    (n : ℕ) (i : ℤ) (c : Coefficients) (x : OrdinaryChow F i) :
    laurentCap F C n (piece i c x) =
      piece (i - n) c (StackChowGroups.rationalMap (chernCap C n i) x) := by
  simp only [piece, laurentCap, TensorProduct.map_tmul, LinearMap.id_apply, ordinaryCap,
    DirectSum.toModule_lof, LinearMap.comp_apply]

private lemma cap_zero_piece {M : F.scheme.left.Modules} {r : ℕ} (C : ChernConstruction F M r)
    (i : ℤ) (c : Coefficients) (x : OrdinaryChow F i) :
    laurentCap F C 0 (piece i c x) = piece i c x := by
  have cast (j : ℤ) (h : i = j) :
      piece j c (StackChowGroups.rationalMap (chowCast F h) x) = piece i c x := by
    subst j
    congr 1
    induction x using TensorProduct.inductionOn with
    | tmul q z => rfl
    | add a b ha hb => rw [map_add, ha, hb]
  rw [cap_piece, chernCap, dite_eq_left rfl]
  exact cast _ _

private lemma leading_mul_inverse (E : List (DualMovingSummand F)) :
    leadingCoefficient F E * leadingInverse F E = 1 := by
  have h : (E.map (fun e => (-e.integer.weight : ℚ) ^ e.rank)).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hz
    obtain ⟨e, _, he⟩ := List.mem_map.mp hz
    exact pow_ne_zero _ (neg_ne_zero.mpr (Int.cast_ne_zero.mpr e.moving)) he
  unfold leadingCoefficient leadingInverse
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ h, map_one, ← LaurentPolynomial.T_add,
    add_neg_cancel, LaurentPolynomial.T_zero, one_mul]

-- Test against a map killing all lower degrees. Only the degree-zero cap survives.
private lemma dual_leading (e : DualMovingSummand F) (A : Module.End ℚ (FormalChow F))
    (i : ℤ) (hA : ∀ j < i, ∀ c (x : OrdinaryChow F j), A (piece j c x) = 0)
    (c : Coefficients) (x : OrdinaryChow F i) :
    A (dualEuler F e (piece i c x)) =
      A (piece i (((algebraMap ℚ Coefficients (-e.integer.weight : ℚ)) * LaurentPolynomial.T 1) ^
        e.rank * c) x) := by
  rw [dualEuler, weightedEuler, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [mul_apply_eq_comp, cap_zero_piece, scalar_pow_piece, Nat.sub_zero, Int.cast_neg]
  · intro n _ hn
    rw [mul_apply_eq_comp, cap_piece, scalar_pow_piece]
    exact hA _ (by omega) _ _

private lemma moving_leading (E : List (DualMovingSummand F)) (A : Module.End ℚ (FormalChow F))
    (i : ℤ) (hA : ∀ j < i, ∀ c (x : OrdinaryChow F j), A (piece j c x) = 0)
    (c : Coefficients) (x : OrdinaryChow F i) :
    A (movingEuler F E (piece i c x)) = A (piece i (leadingCoefficient F E * c) x) := by
  induction E using List.reverseRecOn generalizing i c with
  | nil => simp [movingEuler, leadingCoefficient, movingRank]
  | append_singleton E e ih =>
    have hmul : movingEuler F (E ++ [e]) = movingEuler F E * dualEuler F e := by
      simp [movingEuler, List.foldl_append]
    have hlead : leadingCoefficient F (E ++ [e]) = leadingCoefficient F E *
        (algebraMap ℚ Coefficients (-e.integer.weight : ℚ) * LaurentPolynomial.T 1) ^ e.rank := by
      simp only [leadingCoefficient, movingRank, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, List.sum_append, List.sum_singleton, Nat.cast_add,
        map_mul, LaurentPolynomial.T_add, mul_pow, LaurentPolynomial.T_pow, mul_one, map_pow]
      rw [mul_mul_mul_comm]
    have hlow : ∀ j < i, ∀ b (y : OrdinaryChow F j), (A * movingEuler F E) (piece j b y) = 0 := by
      intro j hj b y
      rw [mul_apply_eq_comp, ih j (fun k hk => hA k (hk.trans hj))]
      exact hA j hj _ _
    rw [hmul, mul_apply_eq_comp, ← mul_apply_eq_comp A, dual_leading e _ i hlow,
      mul_apply_eq_comp, ih i hA, hlead, mul_assoc]

private lemma perturbation_pow_zero (E : List (DualMovingSummand F)) (d : ℕ)
    (hd : topologicalKrullDim F.scheme.left ≤ (d : ℕ)) :
    (-eulerPerturbation F E) ^ (d + 1) = 0 := by
  have vanish (n : ℕ) (i : ℤ) (hi : i < n) (c : Coefficients) (x : OrdinaryChow F i) :
      ((-eulerPerturbation F E) ^ n) (piece i c x) = 0 := by
    induction n generalizing i c with
    | zero =>
      rw [ordinary_eq_zero hd (.inl (by simpa using hi)) x]
      simp [piece]
    | succ n ih =>
      let A := (-eulerPerturbation F E) ^ n
      have hlow : ∀ j < i, ∀ b (y : OrdinaryChow F j),
          (A * scalarOperator F (leadingInverse F E)) (piece j b y) = 0 := by
        intro j hj b y
        rw [mul_apply_eq_comp, scalar_piece]
        exact ih j (by omega) _ _
      have h := moving_leading E _ i hlow c x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, scalar_piece, ← mul_assoc,
        mul_comm (leadingInverse F E), leading_mul_inverse, one_mul] at h
      rw [pow_succ, mul_apply_eq_comp, LinearMap.neg_apply, map_neg]
      change -A (eulerPerturbation F E (piece i c x)) = 0
      rw [eulerPerturbation, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
      exact neg_eq_zero.mpr (sub_eq_zero.mpr h)
  apply LinearMap.ext
  intro z
  change ((-eulerPerturbation F E) ^ (d + 1)) z = 0
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul c v =>
    induction v using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, add_zero]
    | of i x =>
      by_cases hi : i ≤ d
      · exact vanish (d + 1) i (by omega) c x
      · rw [ordinary_eq_zero hd (.inr (by omega)) x, map_zero, TensorProduct.tmul_zero, map_zero]

private lemma geometric_inverse {R : Type*} [Ring R] (a b u : R) (n : ℕ)
    (hu : u * b = 1) (hn : (-(b * a - 1)) ^ n = 0) :
    a * ((∑ k ∈ Finset.range n, (-(b * a - 1)) ^ k) * b) = 1 ∧
      (∑ k ∈ Finset.range n, (-(b * a - 1)) ^ k) * b * a = 1 := by
  have h : 1 - -(b * a - 1) = b * a := by rw [sub_neg_eq_add, add_comm, sub_add_cancel]
  have hl := mul_neg_geom_sum (-(b * a - 1)) n
  have hr := geom_sum_mul_neg (-(b * a - 1)) n
  rw [h, hn, sub_zero] at hl hr
  constructor
  · have hb : Function.LeftInverse (u * ·) (b * ·) := by
      intro x
      change u * (b * x) = x
      rw [← mul_assoc, hu, one_mul]
    apply hb.injective
    dsimp only
    rw [← mul_assoc, ← mul_assoc, hl, one_mul, mul_one]
  · rw [mul_assoc, hr]

/-- The finite formula inverts the Euler cap of the original actual moving dual bundles. -/
public theorem finite_moving_euler_inverse (F : SchemeData)
    (E : List (DualMovingSummand F)) (d : ℕ)
    (_dimension : topologicalKrullDim F.scheme.left ≤ (d : ℕ)) :
    movingEuler F E * inverseMovingEuler F E d = 1 ∧
      inverseMovingEuler F E d * movingEuler F E = 1 := by
  refine geometric_inverse (movingEuler F E) (scalarOperator F (leadingInverse F E))
    (scalarOperator F (leadingCoefficient F E)) (d + 1) ?_ (perturbation_pow_zero E d _dimension)
  apply LinearMap.ext
  intro x
  change leadingCoefficient F E • leadingInverse F E • x = x
  rw [← mul_smul, leading_mul_inverse, one_smul]

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
