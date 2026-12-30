/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Nonnegative coefficients from binary words

The tensor power of a 2 × 2 complex matrix preserves the functions of the number
of ones in a word. When the determinant is one, the trace on that subspace is a
Chebyshev polynomial of the matrix trace. Applying this identity to the commutator
of a real rotation and `diag(1,z)` with `z ≠ 0` gives nonnegative Laurent coefficients.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

private abbrev Word (m : ℕ) := Fin m → Fin 2

variable {m : ℕ}

private def weight (u : Word m) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun k => u k = 1).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (fun k => u k = 1))⟩

private lemma exists_word (i : Fin (m + 1)) : ∃ u : Word m, weight u = i := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show i.val ≤ (Finset.univ : Finset (Fin m)).card by simpa using Nat.le_of_lt_succ i.isLt)
  refine ⟨fun k => if k ∈ s then 1 else 0, Fin.ext ?_⟩
  simpa [weight] using hs

/-- A permutation of positions preserves the number of ones by `Equiv.sum_comp`. -/
private lemma weight_perm (u : Word m) (e : Equiv.Perm (Fin m)) :
    weight (u ∘ e) = weight u := by
  apply Fin.ext
  simp only [weight, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp e (fun k => if u k = 1 then 1 else 0)

private lemma perm_of_weight {u v : Word m} (h : weight u = weight v) :
    ∃ e : Equiv.Perm (Fin m), u ∘ e = v := by
  obtain ⟨e⟩ := Fintype.card_eq.mp
    (show Fintype.card {k // v k = 1} = Fintype.card {k // u k = 1} by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrArg Fin.val h.symm)
  refine ⟨e.extendSubtype, ?_⟩
  funext k
  by_cases hk : v k = 1
  · exact (e.extendSubtype_mem k hk).trans hk.symm
  · have hu : u (e.extendSubtype k) ≠ 1 := e.extendSubtype_not_mem k hk
    change u (e.extendSubtype k) = v k
    omega

private def level (i : Fin (m + 1)) : Finset (Word m) :=
  Finset.univ.filter fun u => weight u = i

private lemma mem_level (u : Word m) (i : Fin (m + 1)) : u ∈ level i ↔ weight u = i := by
  simp [level]

variable {R : Type} [CommSemiring R]

private def tensor (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Word m) (Word m) R :=
  Matrix.of fun u v => ∏ k, A (u k) (v k)

private lemma tensor_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    tensor m (A * B) = tensor m A * tensor m B := by
  ext u v
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k a => A (u k) a * B a (v k))

private def compress (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => ∑ v ∈ level j, tensor m A (exists_word i).choose v

private lemma compress_apply (A : Matrix (Fin 2) (Fin 2) R) {i : Fin (m + 1)}
    (j : Fin (m + 1)) {u : Word m} (hu : weight u = i) :
    compress m A i j = ∑ v ∈ level j, tensor m A u v := by
  obtain ⟨e, he⟩ := perm_of_weight ((exists_word i).choose_spec.trans hu.symm)
  refine Finset.sum_equiv (e.symm.arrowCongr (Equiv.refl (Fin 2))) ?_ ?_
  · intro v
    change v ∈ level j ↔ v ∘ e ∈ level j
    rw [mem_level, mem_level, weight_perm]
  · intro v _
    rw [← he]
    exact (Equiv.prod_comp e (fun k => A ((exists_word i).choose k) (v k))).symm

private lemma compress_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    compress m (A * B) = compress m A * compress m B := by
  ext i j
  rw [compress_apply _ _ (exists_word i).choose_spec, tensor_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise Finset.univ weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [compress_apply _ _ (exists_word i).choose_spec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [compress_apply _ _ ((mem_level w k).mp hw), Finset.mul_sum]

private lemma compress_transpose (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin (m + 1)) :
    (level i).card * compress m A i j =
      (level j).card * compress m A.transpose j i := by
  have rectangle (B : Matrix (Fin 2) (Fin 2) R) (p q : Fin (m + 1)) :
      (level p).card * compress m B p q =
        ∑ u ∈ level p, ∑ v ∈ level q, tensor m B u v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu => compress_apply B q ((mem_level u p).mp hu)
  rw [rectangle, rectangle]
  exact Finset.sum_comm (f := fun u v => tensor m A u v)

private lemma compress_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (m + 1)) :
    0 ≤ compress m A i j * compress m A.transpose j i := by
  have pos (k : Fin (m + 1)) : (0 : ℝ) < (level k).card := by
    obtain ⟨u, hu⟩ := exists_word k
    exact_mod_cast Finset.card_pos.mpr ⟨u, (mem_level u k).mpr hu⟩
  apply nonneg_of_mul_nonneg_right _ (pos j)
  rw [mul_left_comm, ← compress_transpose, mul_left_comm, ← sq]
  exact mul_nonneg (pos i).le (sq_nonneg _)

private lemma tensor_self (A : Matrix (Fin 2) (Fin 2) R) (u : Word m) :
    tensor m A u u = A 0 0 ^ (m - (weight u).val) * A 1 1 ^ (weight u).val := by
  have entry (k : Fin m) : A (u k) (u k) = if u k = 1 then A 1 1 else A 0 0 := by
    generalize u k = a
    fin_cases a <;> simp
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => u k = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  simp only [tensor, Matrix.of_apply, entry, Finset.prod_ite, Finset.prod_const, weight]
  rw [mul_comm, show m - (Finset.univ.filter fun k => u k = 1).card =
    (Finset.univ.filter fun k => ¬u k = 1).card by omega]

private lemma tensor_zero (A : Matrix (Fin 2) (Fin 2) R) (h : A 1 0 = 0)
    {u v : Word m} (huv : u ≠ v) (hle : (weight v).val ≤ (weight u).val) :
    tensor m A u v = 0 := by
  by_contra hn
  have hs : (Finset.univ.filter fun k => u k = 1) ⊆
      (Finset.univ.filter fun k => v k = 1) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hv
    apply hn
    exact Finset.prod_eq_zero (Finset.mem_univ k)
      (by rw [(Finset.mem_filter.mp hk).2, show v k = 0 by omega, h])
  have he := Finset.eq_of_subset_of_card_le hs hle
  apply huv
  funext k
  have hk := Finset.ext_iff.mp he k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  omega

private lemma compress_diag_apply (A : Matrix (Fin 2) (Fin 2) R) (h : A 1 0 = 0)
    (i : Fin (m + 1)) :
    compress m A i i = A 0 0 ^ (m - i.val) * A 1 1 ^ i.val := by
  obtain ⟨u, hu⟩ := exists_word i
  rw [compress_apply _ _ hu, Finset.sum_eq_single_of_mem u ((mem_level u i).mpr hu),
    tensor_self, hu]
  intro v hv hne
  exact tensor_zero A h (Ne.symm hne) (by rw [hu, (mem_level v i).mp hv])

private def dilation (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, z]

private lemma compress_dilation (m : ℕ) (z : ℂ) :
    compress m (dilation z) = Matrix.diagonal fun i : Fin (m + 1) => z ^ i.val := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [compress_diag_apply _ (by rfl), Matrix.diagonal_apply_eq]
    simp [dilation]
  rw [Matrix.diagonal_apply_ne _ he]
  obtain ⟨u, hu⟩ := exists_word i
  rw [compress_apply _ _ hu]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv' := (mem_level _ _).mp hv
  have hne : u ≠ v := fun h => he (hu.symm.trans (h ▸ hv'))
  rcases le_total (weight v).val (weight u).val with hl | hl
  · exact tensor_zero _ (by rfl) hne hl
  · exact tensor_zero (dilation z).transpose (by rfl) hne.symm hl

private lemma compress_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (m + 1)) :
    compress m (A.map Complex.ofReal) i j = ((compress m A i j : ℝ) : ℂ) := by
  simp [compress, tensor]

private lemma commutator_expansion (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    let B := A.map Complex.ofReal
    (compress m (B * dilation z * B.transpose * dilation z⁻¹)).trace =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((compress m A i j * compress m A.transpose j i : ℝ) : ℂ) * z ^ j.val * (z⁻¹) ^ i.val := by
  dsimp only
  simp only [compress_mul, compress_dilation, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.mul_diagonal, ← Matrix.transpose_map, compress_ofReal, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma chebyshev_step {K : Type} [CommRing K] (a b : K) (h : a * b = 1) (m : ℕ) :
    (Polynomial.Chebyshev.S K (m + 1)).eval (a + b) =
      b ^ (m + 1) + a * (Polynomial.Chebyshev.S K m).eval (a + b) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℤ) + 1 + 1 = m + 2 by omega,
      Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, ih, pow_succ b (m + 1)]
    linear_combination (Polynomial.Chebyshev.S K m).eval (a + b) * h

/-- If `a * b = 1` in a commutative ring, the rescaled Chebyshev polynomial of the
second kind of natural index `m` at `a + b` equals the sum of `bⁱ a^(m-i)` for `0 ≤ i ≤ m`. -/
public theorem chebyshev_sum {K : Type} [CommRing K] (a b : K) (h : a * b = 1) (m : ℕ) :
    (Polynomial.Chebyshev.S K m).eval (a + b) =
      ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, chebyshev_step a b h, ih, geom_sum₂_succ_eq b a (n := m + 1)]
    simp only [Nat.add_sub_cancel]

private lemma trace_upper (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.det = 1) (hu : A 1 0 = 0) :
    (compress m A).trace = (Polynomial.Chebyshev.S ℂ m).eval A.trace := by
  rw [Matrix.det_fin_two, hu, mul_zero, sub_zero] at h
  rw [Matrix.trace_fin_two A, chebyshev_sum _ _ h,
    ← Fin.sum_univ_eq_sum_range (fun i => A 1 1 ^ i * A 0 0 ^ (m - i))]
  exact Finset.sum_congr rfl fun i _ => (compress_diag_apply A hu i).trans (mul_comm _ _)

-- Change basis using a column (t, 1) on an eigenline. Cyclically permuting
-- the factors implements the change of basis on both spaces.
private lemma trace_compress (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det = 1) :
    (compress m A).trace = (Polynomial.Chebyshev.S ℂ m).eval A.trace := by
  by_cases hc : A 1 0 = 0
  · exact trace_upper m A h hc
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) zero_lt_two
  let t := (a - d + r) / (2 * c)
  have ht : (a - t * c) * t + (b - t * d) = 0 := by
    have hcn : c ≠ 0 := hc
    dsimp only [t]
    field_simp
    linear_combination -hr
  let P := !![t, 1; (1 : ℂ), 0]
  let Q := !![c, d; a - t * c, b - t * d]
  have hp : P * Q = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d]
  have hq : (Q * P) 1 0 = 0 := by
    simpa [Q, P, Matrix.mul_apply, Fin.sum_univ_two] using ht
  have hd : (Q * P).det = 1 := by rw [Matrix.det_mul_comm, hp, h]
  rw [← hp, compress_mul, Matrix.trace_mul_comm, ← compress_mul, trace_upper _ _ hd hq,
    Matrix.trace_mul_comm Q P]

private def rotation (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a]

private lemma rotation_trace (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (z : ℂ) (hz : z ≠ 0) :
    let A := (rotation a b).map Complex.ofReal
    (A * dilation z * A.transpose * dilation z⁻¹).trace = 2 + (b : ℂ) ^ 2 * (z + z⁻¹ - 2) := by
  have h' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp [rotation, dilation, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  linear_combination 2 * z * h'

private lemma rotation_det (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (z : ℂ) (hz : z ≠ 0) :
    let A := (rotation a b).map Complex.ofReal
    (A * dilation z * A.transpose * dilation z⁻¹).det = 1 := by
  have hd : ((rotation a b).map Complex.ofReal).det = 1 := by
    simpa [rotation, Matrix.det_fin_two, sq] using congrArg Complex.ofReal h
  simp [Matrix.det_mul, Matrix.det_transpose, hd, dilation, Matrix.det_fin_two, hz]

/-- For natural index `m` and `0 ≤ x ≤ 1`, the rescaled Chebyshev polynomial of the
second kind at `2 + x (z + z⁻¹ - 2)` is a sum of Laurent monomials `zʲ z⁻ⁱ` with
nonnegative real weights independent of the nonzero complex number `z`. Both indices
range from zero to `m`. -/
public theorem exists_nonneg_chebyshev_expansion (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ c : Fin (m + 1) → Fin (m + 1) → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ z : ℂ, z ≠ 0 →
        (Polynomial.Chebyshev.S ℂ m).eval (2 + x * (z + z⁻¹ - 2)) =
          ∑ i, ∑ j, (c i j : ℂ) * z ^ j.val * (z⁻¹) ^ i.val := by
  let A := rotation (Real.sqrt (1 - x)) (Real.sqrt x)
  have h : Real.sqrt (1 - x) ^ 2 + Real.sqrt x ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hx'), Real.sq_sqrt hx, sub_add_cancel]
  refine ⟨fun i j => compress m A i j * compress m A.transpose j i, compress_nonneg A, ?_⟩
  intro z hz
  rw [← commutator_expansion m A z, trace_compress _ _ (rotation_det _ _ h z hz),
    rotation_trace _ _ h z hz, ← Complex.ofReal_pow, Real.sq_sqrt hx]

end MathlibExt.Analysis.Complex.HadamardProduct
