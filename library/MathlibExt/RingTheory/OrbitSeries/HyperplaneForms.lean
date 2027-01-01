/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.LatticeComparison
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Hyperplanes and linear forms

Identify the dual with the homogeneous component of degree one. Here we use evaluation
to detect equality in that component, not to identify arbitrary polynomials with functions.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "K" => ZMod p
local notation "V" => Fin n → ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)

/-- A maximal proper submodule of the coordinate module over `ZMod p`. -/
abbrev Plane (p n : ℕ) := {W : Submodule (ZMod p) (Fin n → ZMod p) // IsCoatom W}

/-- The homogeneous linear polynomial with the coefficients of a linear functional. -/
def form (l : V →ₗ[K] K) : S := ∑ i, C (l (Pi.single i 1)) * X i

/-- The coordinate polynomial is homogeneous of degree one by `MvPolynomial.IsHomogeneous.sum`
and `MvPolynomial.isHomogeneous_C_mul_X`. -/
theorem form_homogeneous (l : V →ₗ[K] K) : (form l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

/-- Evaluation of the degree-one polynomial gives the linear functional. -/
@[simp] theorem eval_form (l : V →ₗ[K] K) (v : V) : eval v (form l) = l v := by
  have h : (∑ i, v i • Pi.single i (1 : K)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← h]
  simp only [form, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- For every homogeneous polynomial `a` of degree one over the prime field, there exists
a linear functional `l` on the coordinate space with `a = form l`. -/
theorem exists_form {a : S} (ha : a.IsHomogeneous 1) : ∃ l : V →ₗ[K] K, a = form l := by
  change a ∈ homogeneousSubmodule (Fin n) K 1 at ha
  rw [homogeneousSubmodule_one_eq_span_X] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨LinearMap.proj i, by simp [form, Pi.single_apply, ite_mul]⟩
  | zero => exact ⟨0, by simp [form]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l + m, by simp [form, add_mul, Finset.sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨r • l, ?_⟩
    rw [Algebra.smul_def, algebraMap_eq]
    simp [form, Finset.mul_sum, mul_assoc]

/-- For two homogeneous linear polynomials over the prime field, equality at every vector
implies formal equality, by `MvPolynomial.IsHomogeneous.funext_of_le_card`. -/
theorem linear_ext {a b : S} (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1)
    (h : ∀ v, eval v a = eval v b) : a = b :=
  ha.funext_of_le_card hb h (by simpa using Nat.succ_le_of_lt (Fact.out : p.Prime).pos)

/-- Evaluation after substitution at a vector is evaluation at its image under the matrix. -/
theorem eval_substBy (g : G) (v : V) (a : S) :
    eval v (substBy g a) = eval (g.val.val.mulVec v) a := by
  have e : (aeval v).comp (substBy g) = aeval (g.val.val.mulVec v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substBy_X, Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun e a

namespace Plane

/-- A chosen nonzero linear functional with kernel `W` over the prime field, using
`Submodule.exists_le_ker_of_lt_top`. -/
def normal (W : Plane p n) : V →ₗ[K] K :=
  (W.val.exists_le_ker_of_lt_top W.property.lt_top).choose

/-- The chosen normal functional is nonzero. -/
theorem normal_ne (W : Plane p n) : W.normal ≠ 0 :=
  (W.val.exists_le_ker_of_lt_top W.property.lt_top).choose_spec.1

/-- Membership in a hyperplane is the vanishing of its chosen normal. -/
theorem mem_iff (W : Plane p n) {v : V} : v ∈ W.val ↔ W.normal v = 0 := by
  have le : W.val ≤ LinearMap.ker W.normal :=
    (W.val.exists_le_ker_of_lt_top W.property.lt_top).choose_spec.2
  have eq := le.eq_or_lt.resolve_right fun h => W.normal_ne
    (LinearMap.ker_eq_top.mp (W.property.2 _ h))
  rw [eq, LinearMap.mem_ker]

/-- A polynomial equation of `W` obtained from its chosen normal. -/
def equation (W : Plane p n) := form W.normal

/-- The hyperplane equation is homogeneous of degree one. -/
theorem homogeneous (W : Plane p n) : W.equation.IsHomogeneous 1 := form_homogeneous _

/-- The hyperplane equation is nonzero. -/
theorem ne_zero (W : Plane p n) : W.equation ≠ 0 := by
  intro he
  apply W.normal_ne
  apply LinearMap.ext
  intro v
  rw [← eval_form, ← equation, he, map_zero]; rfl

/-- A hyperplane equation is prime in the polynomial ring over the prime field, by
`MvPolynomial.irreducible_of_totalDegree_eq_one` and unique factorization. -/
theorem prime (W : Plane p n) : Prime W.equation := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one (W.homogeneous.totalDegree W.ne_zero)
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  apply W.ne_zero
  ext d
  simpa using hx d

/-- Over the prime field, if a homogeneous polynomial `a` of degree one vanishes on a
hyperplane `W`, there is a scalar `c` with `a = C c * W.equation`. -/
theorem proportional (W : Plane p n) {a : S} (ha : a.IsHomogeneous 1)
    (h : ∀ v ∈ W.val, eval v a = 0) : ∃ c : K, a = C c * W.equation := by
  obtain ⟨v, hv⟩ := LinearMap.surjective_iff_ne_zero.mpr W.normal_ne 1
  obtain ⟨l, rfl⟩ := exists_form ha
  refine ⟨l v, linear_ext ha (W.homogeneous.C_mul _) fun x => ?_⟩
  have he := h (x - W.normal x • v) (W.mem_iff.mpr (by simp [hv]))
  rw [eval_form, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  rw [eval_form, he, map_mul, eval_C, equation, eval_form, mul_comm]

/-- Over the prime field, the equation of a hyperplane `W` divides a homogeneous polynomial
of degree one exactly when the polynomial vanishes on `W`. -/
theorem dvd_iff (W : Plane p n) {a : S} (ha : a.IsHomogeneous 1) :
    W.equation ∣ a ↔ ∀ v ∈ W.val, eval v a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ v hv
    rw [map_mul, equation, eval_form, W.mem_iff.mp hv, zero_mul]
  · intro h
    obtain ⟨c, he⟩ := W.proportional ha h
    exact ⟨C c, he.trans (mul_comm _ _)⟩

/-- For any nonzero homogeneous polynomial `a` of degree one over the prime field, there
exist a hyperplane `W` and a nonzero scalar `c` such that `a = C c * W.equation`. -/
theorem of_linear {a : S} (ha : a.IsHomogeneous 1) (hne : a ≠ 0) :
    ∃ (W : Plane p n) (c : K), c ≠ 0 ∧ a = C c * W.equation := by
  obtain ⟨l, rfl⟩ := exists_form ha
  have hn : l ≠ 0 := by rintro rfl; simp [form] at hne
  let W : Plane p n := ⟨LinearMap.ker l, LinearMap.isCoatom_ker_of_surjective
    (LinearMap.surjective_iff_ne_zero.mpr hn)⟩
  obtain ⟨c, hc⟩ := W.proportional ha fun v hv => (eval_form l v).trans hv
  refine ⟨W, c, ?_, hc⟩
  rintro rfl
  exact hne (by simpa using hc)

/-- Over the prime field, distinct hyperplanes have relatively prime polynomial equations. -/
theorem relPrime {W U : Plane p n} (h : W ≠ U) : IsRelPrime W.equation U.equation := by
  apply W.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  have le : W.val ≤ U.val := by
    intro v hv
    apply U.mem_iff.mpr
    simpa only [equation, eval_form] using (W.dvd_iff U.homogeneous).mp hd v hv
  exact h (Subtype.ext (le.eq_or_lt.resolve_right fun e => U.property.1 (W.property.2 _ e)))

end Plane

end MathlibExt.OrbitSeries
