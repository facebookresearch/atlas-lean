/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.Integral
public import MathlibExt.AlgebraicGeometry.HuberPairPointCriteria
public import MathlibExt.LinearAlgebra.Matrix.IntegralTrace
public import MathlibExt.RingTheory.Perfectoid.WittValuationBound

/-!
# Traces of integral elements over a complete uniform Tate Huber pair

Let `S` be an algebra over the ring of a complete uniform Tate Huber pair which is finite and
projective as a module, given by a dual basis. At every point of the adic spectrum, the trace of an
element of `S` integral over the plus subring has value at most `1` and, for every prime `p`, the
trace of its `p`-th power differs from the `p`-th power of its trace by an element of value at most
that of `p`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HuberPairProjectiveTrace.Internal

open MathlibExt.LinearAlgebra.Matrix
open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.RingTheory.Perfectoid
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal

/-- A finite dual basis of `S` over `R`: elements `vec i` and linear functionals `coord i`. -/
structure DualBasis (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] where
  /-- The elements of the dual basis. -/
  vec : ι → S
  /-- The coordinate functionals of the dual basis. -/
  coord : ι → S →ₗ[R] R
  /-- Every `s` is the sum of the `coord i s • vec i`. -/
  sum_coord_smul : ∀ s, ∑ i, coord i s • vec i = s

namespace DualBasis

section Algebraic

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
  (B : DualBasis R S ι)

/-- The trace of multiplication by an element of `S`, computed in a dual basis. -/
def trace : S →ₗ[R] R := ∑ i, (B.coord i).comp (LinearMap.mulRight R (B.vec i))

/-- The trace of `y` is the sum of the `coord i (y * vec i)`. -/
theorem trace_apply (y : S) : B.trace y = ∑ i, B.coord i (y * B.vec i) := by
  simp [trace]

/-- The matrix of multiplication by an element of `S` in a dual basis. -/
def matrix (y : S) : Matrix ι ι R := Matrix.of fun i j ↦ B.coord i (y * B.vec j)

private theorem trace_matrix (y : S) : (B.matrix y).trace = B.trace y := by
  rw [B.trace_apply]
  rfl

private theorem matrix_mul (y z : S) : B.matrix y * B.matrix z = B.matrix (y * z) := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k, B.coord i (y * B.vec k) * B.coord k (z * B.vec j) = B.coord i (y * z * B.vec j)
  have h : y * z * B.vec j = ∑ k, B.coord k (z * B.vec j) • (y * B.vec k) := by
    conv_lhs => rw [mul_assoc, ← B.sum_coord_smul (z * B.vec j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_smul_comm _ _ _
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem matrix_add (y z : S) : B.matrix (y + z) = B.matrix y + B.matrix z := by
  ext i j
  change B.coord i ((y + z) * B.vec j) = B.coord i (y * B.vec j) + B.coord i (z * B.vec j)
  rw [add_mul, map_add]

private theorem matrix_smul (a : R) (y : S) : B.matrix (a • y) = a • B.matrix y := by
  ext i j
  change B.coord i ((a • y) * B.vec j) = a • B.coord i (y * B.vec j)
  rw [smul_mul_assoc, map_smul]

private theorem matrix_zero : B.matrix 0 = 0 := by
  ext i j
  change B.coord i (0 * B.vec j) = 0
  rw [zero_mul, map_zero]

variable [DecidableEq ι]

private theorem matrix_pow_succ (y : S) (k : ℕ) :
    B.matrix y ^ (k + 1) = B.matrix (y ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, B.matrix_mul, ← pow_succ]

/-- A polynomial equation of an element gives, after multiplication by the variable, a polynomial
equation of its matrix. -/
private theorem aeval_X_mul (y : S) (f : Polynomial R) :
    Polynomial.aeval (B.matrix y) (Polynomial.X * f) = B.matrix (y * Polynomial.aeval y f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add, B.matrix_add]
  | monomial n a =>
    rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
      Polynomial.aeval_monomial, Polynomial.aeval_monomial, add_comm 1 n, B.matrix_pow_succ,
      ← Algebra.smul_def, ← Algebra.smul_def, ← B.matrix_smul, mul_smul_comm, ← pow_succ']

end Algebraic

variable {C : HuberPair} {S ι : Type*} [CommRing S] [Algebra C.ring S] [Fintype ι]
  (B : DualBasis C.ring S ι)

/-- At every point of the adic spectrum, the trace of an element integral over the plus subring has
value at most `1` and, for every prime `p`, the trace of its `p`-th power differs from the `p`-th
power of its trace by an element of value at most that of `p`. -/
private theorem value_trace {y : S} (hy : IsIntegral C.plus y) (p : ℕ) [Fact p.Prime]
    (v : C.Space) : v.1.relation.vle (B.trace y) 1 ∧
      v.1.relation.vle (B.trace (y ^ p) - B.trace y ^ p) p := by
  classical
  let ν := @ValuativeRel.valuation C.ring _ v.1.relation
  have hν : ∀ a b, v.1.relation.vle a b ↔ ν a ≤ ν b := fun a b ↦
    @Valuation.Compatible.vle_iff_le C.ring _ _ _ ν v.1.relation _ a b
  obtain ⟨K, _, φ, μ, hμ⟩ := WittValuationBound.Internal.exists_field_map ν
  have hint : IsIntegrallyClosedIn μ.integer K := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {x} hx ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    exact Valuation.Integers.mem_of_integral (Valuation.integer.integers μ) hx
  obtain ⟨f, hf, hf0⟩ := hy
  -- the plus subring maps to the valuation ring
  let i : C.plus →+* μ.integer := (φ.comp C.plus.subtype).codRestrict μ.integer fun a ↦ by
    change μ (φ a) ≤ 1
    rw [hμ, ← map_one ν, ← hν]
    exact v.2.2 a a.2
  let q : Polynomial μ.integer := Polynomial.X * f.map i
  have hq : q.Monic := Polynomial.monic_X.mul (hf.map i)
  let M : Matrix ι ι K := φ.mapMatrix (B.matrix y)
  have hM : Polynomial.aeval M q = 0 := by
    have h1 := B.aeval_X_mul y (f.map C.plus.subtype)
    have h2 : Polynomial.aeval y (f.map C.plus.subtype) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hf0
    rw [h2, mul_zero, B.matrix_zero] at h1
    have h3 := congrArg φ.mapMatrix h1
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h3
    rw [Polynomial.aeval_def]
    have h4 : q.map (algebraMap μ.integer K) =
        (Polynomial.X * f.map C.plus.subtype : Polynomial C.ring).map φ := by
      simp only [q, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_map]
      rfl
    have h5 : Polynomial.eval₂ (algebraMap K (Matrix ι ι K)) M (q.map (algebraMap μ.integer K)) =
        0 := by
      rw [h4, Polynomial.eval₂_map]
      convert h3 using 2
      ext a j k
      simp [Matrix.algebraMap_matrix_apply, apply_ite φ]
    rwa [Polynomial.eval₂_map] at h5
  obtain ⟨h1, g, hg, h2⟩ := IntegralTrace.Internal.trace_mem_and_exists μ.integer p M hq hM
  have htr : ∀ k : ℕ, (M ^ (k + 1)).trace = φ (B.trace (y ^ (k + 1))) := by
    intro k
    rw [← map_pow, B.matrix_pow_succ, ← B.trace_matrix]
    exact (AddMonoidHom.map_trace φ.toAddMonoidHom _).symm
  have htr1 : M.trace = φ (B.trace y) := by simpa using htr 0
  constructor
  · rw [hν, ← hμ, ← hμ, map_one φ, map_one μ, ← htr1]
    exact h1
  · obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have h3 : (M ^ p).trace = φ (B.trace (y ^ p)) := by rw [hk]; exact htr k
    rw [h3, htr1, ← map_pow, ← map_sub] at h2
    rw [hν, ← hμ, ← hμ, h2, map_natCast φ, map_mul]
    exact mul_le_of_le_one_right' hg

variable (p : ℕ) [hp : Fact p.Prime] {t : ℕ → C.ring} {u : C.ring} (hu : IsUnit u)
  (ht : ∀ n, t n ^ p ^ n = u) (htn : ∀ n, IsTopologicallyNilpotent (t n))

include hu ht htn in
/-- Under these hypotheses on the products `t n • y`, the trace of `y` is power-bounded. -/
theorem trace_mem_powerbounded {y : S} (hy : ∀ n, IsIntegral C.plus (t n • y)) :
    B.trace y ∈ C.powerbounded := by
  refine HuberPair.mem_powerbounded_of_forall_root hp.out.one_lt hu ht
    (fun n ↦ HuberPair.mem_powerbounded_of_isTopologicallyNilpotent (htn n)) fun n ↦ ?_
  refine C.plus_bound (HuberPair.mem_plus_iff_forall_vle_one.mpr fun v ↦ ?_)
  have := (B.value_trace (hy n) p v).1
  rwa [map_smul, smul_eq_mul] at this

include hu ht htn in
/-- Under these hypotheses, `tr (y ^ p) - (tr y) ^ p` is `d` times a power-bounded element. -/
theorem exists_trace_pow_sub {y : S} (hy : ∀ n, IsIntegral C.plus (t n • y))
    {d : C.ringˣ} {c : C.ring} (hc : c ∈ C.powerbounded) (hd : (p : C.ring) = d * c) :
    ∃ g ∈ C.powerbounded, B.trace (y ^ p) - B.trace y ^ p = d * g := by
  set a := B.trace (y ^ p) - B.trace y ^ p with ha
  refine ⟨((d⁻¹ : C.ringˣ) : C.ring) * a, ?_, (Units.mul_inv_cancel_left _ _).symm⟩
  have key : ∀ n, t n ^ (p + 1) * (((d⁻¹ : C.ringˣ) : C.ring) * a) ∈ C.powerbounded := by
    intro n
    refine C.plus_bound (HuberPair.mem_plus_iff_forall_vle_one.mpr fun v ↦ ?_)
    have h1 := (B.value_trace (hy n) p v).2
    have h2 : B.trace ((t n • y) ^ p) - B.trace (t n • y) ^ p = t n ^ p * a := by
      rw [smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_pow, ha]
      ring
    rw [h2] at h1
    have h3 := v.1.relation.mul_vle_mul_left h1 (t n * ((d⁻¹ : C.ringˣ) : C.ring))
    have h4 : t n ^ p * a * (t n * ((d⁻¹ : C.ringˣ) : C.ring)) =
        t n ^ (p + 1) * (((d⁻¹ : C.ringˣ) : C.ring) * a) := by ring
    have h5 : (p : C.ring) * (t n * ((d⁻¹ : C.ringˣ) : C.ring)) = t n * c := by
      rw [hd, mul_comm (d : C.ring) c, mul_left_comm, mul_assoc, Units.mul_inv, mul_one]
    rw [h4, h5] at h3
    exact v.1.relation.vle_trans h3 (v.2.2 _ (HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul (htn n) hc)))
  -- replace the roots by their `p + 1`-st powers
  refine HuberPair.mem_powerbounded_of_forall_mul_pow hu fun k ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, (p + 1) * k ≤ p ^ n := ⟨_, (Nat.lt_pow_self hp.out.one_lt).le⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  have h1 : u * (((d⁻¹ : C.ringˣ) : C.ring) * a) ^ k =
      t n ^ j * (t n ^ (p + 1) * (((d⁻¹ : C.ringˣ) : C.ring) * a)) ^ k := by
    rw [← ht n, hj, pow_add, mul_pow (t n ^ (p + 1)), ← pow_mul]
    ring
  rw [h1]
  exact mul_mem (pow_mem (HuberPair.mem_powerbounded_of_isTopologicallyNilpotent (htn n)) j)
    (pow_mem (key n) k)

end DualBasis

end MathlibExt.AlgebraicGeometry.HuberPairProjectiveTrace.Internal
