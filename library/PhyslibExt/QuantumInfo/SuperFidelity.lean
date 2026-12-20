/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.Fidelity
import QuantumInfo.ForMathlib.HermitianMat.CompoundMatrix

/-!
# Super-fidelity bounds squared quantum fidelity

## i. The second compound

The trace of the second exterior power is the sum of the products of eigenvalues over
unordered pairs of distinct indices, counting eigenvalues with multiplicity. For a density
matrix it is half of one minus the purity.

## ii. The fidelity bound

The second compound preserves positive square roots. Apply the trace Hölder inequality on
the second exterior power without normalizing its two positive inputs: their traces may
vanish. For a qubit the second exterior power is one-dimensional, so the bound is exact.
-/

noncomputable section

open Matrix Finset HermitianMat
open scoped RealInnerProductSpace Matrix MatrixOrder ComplexOrder AllOrdered

namespace PhyslibExt.QuantumInfo.SuperFidelity

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma sum_pairs {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    2 * (∑ t ∈ s.powersetCard 2, ∏ i ∈ t, a i) = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < 2)]
  | @insert j s hj ih =>
    have nd (t : Finset ι) (ht : t ∈ s.powersetCard 1) : j ∉ t :=
      fun h ↦ hj ((Finset.mem_powersetCard.mp ht).1 h)
    have disj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert j)) := by
      rw [Finset.disjoint_left]
      rintro t ht h; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
      exact hj ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self ..))
    rw [Finset.powersetCard_succ_insert hj 1, Finset.sum_union disj, Finset.sum_image]
    · have extra : (∑ t ∈ s.powersetCard 1, ∏ i ∈ insert j t, a i) = a j * ∑ i ∈ s, a i := by
        rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi
        have ne : j ≠ i := fun eq ↦ hj (eq ▸ hi)
        simp [Finset.prod_insert, ne]
      rw [extra, Finset.sum_insert hj, Finset.sum_insert hj]; linarith only [ih]
    · intro u hu v hv eq
      simpa [Finset.erase_insert (nd u hu), Finset.erase_insert (nd v hv)] using
        congrArg (fun t : Finset ι ↦ t.erase j) eq

/-- Newton's degree-two identity, using the compound spectrum without fixing its order. -/
private lemma trace_two (A : HermitianMat d ℂ) :
    2 * (compoundHermitian A 2).trace = A.trace ^ 2 - inner ℝ A A := by
  classical
  let a := A.H.eigenvalues
  obtain ⟨e, he⟩ := compoundHermitian_eigenvalues A 2
  have onePair (s : {s : Finset d // s.card = 2}) :
      (compoundHermitian A 2).H.eigenvalues (e s) = ∏ i ∈ s.val, a i := by
    rw [show (compoundHermitian A 2).H.eigenvalues (e s) = _ from congrFun he s]
    exact ((s.val.orderIsoOfFin s.property).toEquiv.prod_comp (fun j : s.val ↦ a j)).trans
      (Finset.prod_coe_sort ..)
  have expansion : (compoundHermitian A 2).trace = ∑ s ∈ (univ : Finset d).powersetCard 2,
      ∏ j ∈ s, a j := by
    rw [← sum_eigenvalues_eq_trace, ← Equiv.sum_comp e]; simp_rw [onePair]
    have mem (s : Finset d) : s ∈ (univ : Finset d).powersetCard 2 ↔ s.card = 2 := by simp
    exact (Finset.sum_subtype _ mem (fun s ↦ ∏ j ∈ s, a j)).symm
  have square : inner ℝ A A = ∑ i, a i ^ 2 := by
    rw [real_inner_self_eq_norm_sq, A.norm_eq_sum_eigenvalues_sq]
  rw [expansion, square, ← A.sum_eigenvalues_eq_trace]; exact sum_pairs a univ

/-- The positive square root, taken before or after the second exterior power. -/
private lemma compound_sqrt (A : HermitianMat d ℂ) (hA : 0 ≤ A) :
    compoundHermitian A.sqrt 2 = (compoundHermitian A 2).sqrt := by
  let B := compoundHermitian A.sqrt 2
  let C := compoundHermitian A 2
  have hB := compoundHermitian_nonneg A.sqrt (sqrt_nonneg A) 2
  have hC := compoundHermitian_nonneg A hA 2
  have bb : B.mat * B.mat = C.mat := by
    change compoundMatrix A.sqrt.mat 2 * compoundMatrix A.sqrt.mat 2 = compoundMatrix A.mat 2
    rw [← compoundMatrix_mul, sqrt_sq hA]
  have p : 0 ≤ B.mat := Matrix.nonneg_iff_posSemidef.mpr (zero_le_iff.mp hB)
  have r : 0 ≤ C.sqrt.mat := Matrix.nonneg_iff_posSemidef.mpr (zero_le_iff.mp (sqrt_nonneg C))
  apply Subtype.ext
  exact (CFC.sqrt_unique bb p).symm.trans (CFC.sqrt_unique (sqrt_sq hC) r)

/-- The trace Hölder bound on root fidelity without dividing by either trace. -/
private lemma trace_root_bound (A B : HermitianMat d ℂ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (B.conj A.sqrt.mat).sqrt.trace ≤ Real.sqrt A.trace * Real.sqrt B.trace := by
  have half (X : HermitianMat d ℂ) : X.sqrt = X ^ (1 / 2 : ℝ) := by
    rw [sqrt_eq_cfc_rpow_half, rpow_eq_cfc]
  have h := trace_rpow_conj_le hb (sqrt_nonneg A) (α := 1 / 2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [half A, ← rpow_mul ha] at h
  rw [half, half A, mul_comm (Real.sqrt A.trace), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num at h
  exact h

/-- **Super-fidelity.** The overlap $\operatorname{tr}(\rho\sigma)$, augmented by the geometric
mean of the two linear entropies $1-\operatorname{tr}(\rho^2)$ and
$1-\operatorname{tr}(\sigma^2)$.

Source: J. A. Miszczak, Z. Puchała, P. Horodecki, A. Uhlmann and K. Życzkowski,
*Sub– and super–fidelity as bounds for quantum fidelity*, Quantum Inf. Comput. 9 (2009),
103–130, [(13), p. 106](https://arxiv.org/pdf/0805.2037v2#page=4),
[(21), p. 108](https://arxiv.org/pdf/0805.2037v2#page=6), and the
[“Note added”, p. 123](https://arxiv.org/pdf/0805.2037v2#page=21). Miszczak et al. report that
Mendonça et al. [43] independently introduced the same quantity as an alternative fidelity
measure (as attributed, not read). -/
@[expose] public def superFidelity (ρ σ : MState d) : ℝ :=
  inner ℝ ρ.M σ.M + Real.sqrt ((1 - (ρ.purity : ℝ)) * (1 - (σ.purity : ℝ)))

/-- Twice the trace of the compound is the deficit of the purity from one. -/
private lemma twice_compound (ρ : MState d) : 2 * (compoundHermitian ρ.M 2).trace =
    1 - (ρ.purity : ℝ) := by
  change _ = 1 - inner ℝ ρ.M ρ.M
  rw [trace_two, ρ.tr]; norm_num

/-- The positive square root whose trace is root fidelity. -/
private abbrev sandwichRoot (ρ σ : MState d) := (σ.M.conj ρ.M.sqrt.mat).sqrt

private lemma correction (ρ σ : MState d) :
    ρ.fidelity σ ^ 2 = inner ℝ ρ.M σ.M + 2 * (compoundHermitian (sandwichRoot ρ σ) 2).trace := by
  let H := sandwichRoot ρ σ
  have tr := trace_two H
  have h : inner ℝ H H = inner ℝ ρ.M σ.M := by
    rw [inner_eq_re_trace, inner_eq_re_trace, show H.mat * H.mat = _ from
      sqrt_sq (σ.M.conj_nonneg ρ.M.sqrt.mat σ.nonneg)]
    change RCLike.re (ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.matᴴ).trace = _
    rw [ρ.M.sqrt.H, Matrix.trace_mul_cycle, sqrt_sq ρ.nonneg]; rfl
  change H.trace ^ 2 = _
  linarith only [tr, h]

/-- **Super-fidelity upper bound.** For finite-dimensional density matrices, let
$f=\operatorname{tr}\sqrt{\sqrt{\rho}\,\sigma\sqrt{\rho}}$. Then $f^2\le G(\rho,\sigma)$, where
$G(\rho,\sigma)=\mathrm{tr}(\rho\sigma)+\sqrt{(1-\mathrm{tr}\,\rho^2)(1-\mathrm{tr}\,\sigma^2)}$
is the super-fidelity; the source denotes $f^2$ by $F$.

Source: J. A. Miszczak, Z. Puchała, P. Horodecki, A. Uhlmann and K. Życzkowski,
*Sub– and super–fidelity as bounds for quantum fidelity*, Quantum Inf. Comput. 9 (2009),
103–130, [Theorem 1, (13), pp. 106–107](https://arxiv.org/pdf/0805.2037v2#page=4).
The paper proves the spectral comparison using log-majorization. The proof here applies
the trace Hölder inequality on the second exterior power. -/
public theorem fidelity_sq_le (ρ σ : MState d) : ρ.fidelity σ ^ 2 ≤ superFidelity ρ σ := by
  let X := compoundHermitian ρ.M 2
  let Y := compoundHermitian σ.M 2
  have hx := compoundHermitian_nonneg ρ.M ρ.nonneg 2
  have hy := compoundHermitian_nonneg σ.M σ.nonneg 2
  have bridge : compoundHermitian (sandwichRoot ρ σ) 2 = (Y.conj X.sqrt.mat).sqrt := by
    rw [sandwichRoot, compound_sqrt _ (σ.M.conj_nonneg _ σ.nonneg), compoundHermitian_conj]
    change (Y.conj (compoundHermitian ρ.M.sqrt 2).mat).sqrt = _
    rw [compound_sqrt ρ.M ρ.nonneg]
  rw [correction, bridge, superFidelity, ← twice_compound ρ, ← twice_compound σ]
  apply add_le_add_right
  have scaled : Real.sqrt ((2 * X.trace) * (2 * Y.trace)) =
      2 * (Real.sqrt X.trace * Real.sqrt Y.trace) := by
    rw [show (2 * X.trace) * (2 * Y.trace) = 2 ^ 2 * (X.trace * Y.trace) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), Real.sqrt_mul (trace_nonneg hx)]
  rw [scaled]; exact mul_le_mul_of_nonneg_left (trace_root_bound X Y hx hy) (by norm_num)

/-- For a qubit there is just one principal minor of order two: the determinant. -/
private lemma qubit_compound (A : HermitianMat (Fin 2) ℂ) :
    (compoundHermitian A 2).trace = A.mat.det.re := by
  classical
  let s : {s : Finset (Fin 2) // s.card = 2} := ⟨univ, by simp⟩
  have unique (t : {t : Finset (Fin 2) // t.card = 2}) : t = s :=
    Subtype.ext (t.val.eq_univ_of_card (by simpa using t.property))
  rw [trace_eq_re_trace]; apply congrArg Complex.re
  change (∑ i, compoundMatrix A.mat 2 i i) = A.mat.det
  rw [Finset.sum_eq_single s (fun t _ h ↦ (h (unique t)).elim) (by simp)]
  have minor (f : Fin 2 → Fin 2) (hf : Function.Injective f) :
      (A.mat.submatrix f f).det = A.mat.det :=
    Matrix.det_submatrix_equiv_self (Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩) _
  unfold compoundMatrix
  apply minor
  exact (@Finset.orderEmbOfFin (Fin 2) (AllOrdered.fintypeLinearOrderClassical _) s.val 2
    s.property).injective

private lemma det_real (A : HermitianMat d ℂ) (ha : 0 ≤ A) : (A.mat.det.re : ℂ) = A.mat.det := by
  have h := (Complex.nonneg_iff.mp (zero_le_iff.mp ha).det_nonneg).2
  apply Complex.ext <;> simp [h]

/-- **Qubit equality.** For any two states of a single qubit, the super-fidelity is the squared
root fidelity, not just an upper bound.

Source: J. A. Miszczak, Z. Puchała, P. Horodecki, A. Uhlmann and K. Życzkowski,
*Sub– and super–fidelity as bounds for quantum fidelity*, Quantum Inf. Comput. 9 (2009),
103–130, [the paragraph following (13), p. 107](https://arxiv.org/pdf/0805.2037v2#page=5),
who credit M. Hübner [14] (not read; unverified). -/
public theorem fidelity_sq_qubit (ρ σ : MState (Fin 2)) : ρ.fidelity σ ^ 2 = superFidelity ρ σ := by
  let H := sandwichRoot ρ σ
  have sq : H.mat.det ^ 2 = ρ.M.mat.det * σ.M.mat.det := by
    have h := congrArg Matrix.det (sqrt_sq (σ.M.conj_nonneg ρ.M.sqrt.mat σ.nonneg))
    have k := congrArg Matrix.det (sqrt_sq ρ.nonneg)
    change (H.mat * H.mat).det = (ρ.M.sqrt.mat * σ.M.mat * ρ.M.sqrt.matᴴ).det at h
    rw [ρ.M.sqrt.H] at h
    simp only [Matrix.det_mul] at h k
    rw [pow_two, h, ← k]; ring
  have realSq : H.mat.det.re ^ 2 = ρ.M.mat.det.re * σ.M.mat.det.re := by
    apply Complex.ofReal_injective; push_cast
    rw [det_real H (sqrt_nonneg _), det_real _ ρ.nonneg, det_real _ σ.nonneg, sq]
  have pos : 0 ≤ H.mat.det.re :=
    (Complex.nonneg_iff.mp (zero_le_iff.mp (sqrt_nonneg _)).det_nonneg).1
  rw [correction, superFidelity, ← twice_compound ρ, ← twice_compound σ, qubit_compound,
    qubit_compound, qubit_compound]
  change _ + 2 * H.mat.det.re = _ + Real.sqrt _
  congr 1; rw [show 2 * ρ.M.mat.det.re * (2 * σ.M.mat.det.re) = (2 * H.mat.det.re) ^ 2 by
    nlinarith only [realSq], Real.sqrt_sq (by positivity)]

/-- **Equality with a pure input.** If either density is a rank-one pure state, then the
squared root fidelity and the super-fidelity both equal the overlap $\operatorname{tr}(\rho\sigma)$.

Source: J. A. Miszczak, Z. Puchała, P. Horodecki, A. Uhlmann and K. Życzkowski,
*Sub– and super–fidelity as bounds for quantum fidelity*, Quantum Inf. Comput. 9 (2009),
103–130, [p. 105](https://arxiv.org/pdf/0805.2037v2#page=3) and the
[pure-input case of Theorem 1, p. 107](https://arxiv.org/pdf/0805.2037v2#page=5). -/
public theorem fidelity_sq_of_pure (ρ σ : MState d)
    (h : (∃ ψ : Ket d, ρ = MState.pure ψ) ∨ (∃ ψ : Ket d, σ = MState.pure ψ)) :
    ρ.fidelity σ ^ 2 = inner ℝ ρ.M σ.M ∧ superFidelity ρ σ = inner ℝ ρ.M σ.M := by
  have hit : superFidelity ρ σ = inner ℝ ρ.M σ.M := by
    rcases h with h | h
    · simp [superFidelity, ρ.pure_iff_purity_one.mp h]
    · simp [superFidelity, σ.pure_iff_purity_one.mp h]
  refine ⟨le_antisymm ((fidelity_sq_le ρ σ).trans_eq hit) ?_, hit⟩
  rw [correction]; exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (trace_nonneg (compoundHermitian_nonneg _ (sqrt_nonneg _) _)))

end PhyslibExt.QuantumInfo.SuperFidelity
