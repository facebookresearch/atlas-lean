/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Optimal universal one-to-two qubit cloning

## i. Overview

A channel from one qubit to two qubits cannot guarantee both copies local fidelity greater
than $5/6$ on every pure input. Fidelity here is the probability that the clone passes the
projective test for the input ket, not a joint two-copy overlap or a root fidelity.

## ii. Key results

* `CPTPMap.symmetricQubitCloner_spec` computes both output marginals and their fidelities.
* `CPTPMap.optimal_universal_qubit_cloning` gives the sharp uniform guarantee over all channels
  and, for any channel, an input whose two fidelities have sum at most $5/3$.

## iii. Table of contents

* A. The symmetric channel and its two marginals
* B. A bound for six pure inputs
* C. The optimum over all channels

## iv. References

D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello and J. A. Smolin, *Optimal
universal and state-dependent quantum cloning*, Physical Review A 57 (1998), no. 4, 2368–2378,
[DOI](https://doi.org/10.1103/PhysRevA.57.2368), read in arXiv:quant-ph/9705038v3, §II.A,
(12)–(18), pp. 7–8, and the attribution on p. 9 to V. Bužek and M. Hillery [6], not read here.
-/

@[expose] public section

noncomputable section

open Matrix Complex HermitianMat
open scoped Matrix ComplexOrder

namespace CPTPMap

/-! ## A. The symmetric channel and its two marginals -/

private abbrev Q := Fin 2
private abbrev O := Q × Q
private abbrev M := Matrix Q Q ℂ
private abbrev B := Matrix O O ℂ
private abbrev K := Matrix O Q ℂ

-- This maps |i⟩ to |ij⟩ + |ji⟩. The common Kraus normalization is applied to the sum.
private def symmetricColumn (j : Q) : K := Matrix.of fun (p : O) (i : Q) ↦
  (if p.1 = i ∧ p.2 = j then 1 else 0) + (if p.2 = i ∧ p.1 = j then 1 else 0)

private def symmetrize : MatrixMap Q O ℂ := (1/6 : ℂ) • ∑ j, MatrixMap.conj (symmetricColumn j)

private def shrink (A : M) := (2/3 : ℂ) • A + (A.trace / 6) • (1 : M)

private lemma partial_traces (A : M) :
    (symmetrize A).traceLeft = shrink A ∧ (symmetrize A).traceRight = shrink A := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [symmetrize, symmetricColumn, shrink, MatrixMap.conj, Matrix.traceRight,
      Matrix.traceLeft, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul] <;> ring

/-- **Symmetric universal one-to-two qubit cloner.** For $j=0,1$ let
$V_j|i\rangle=|ij\rangle+|ji\rangle$. The channel sends $A$ to $\sum_j V_j A V_j^*/6$.
Its output is a joint density state of two qubits; neither copy is required to be pure.

Source: D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello and J. A. Smolin,
*Optimal universal and state-dependent quantum cloning*, Physical Review A 57 (1998), no. 4,
2368–2378, [DOI](https://doi.org/10.1103/PhysRevA.57.2368), read in
[arXiv:quant-ph/9705038v3, (17)–(18), p. 8](https://arxiv.org/pdf/quant-ph/9705038v3#page=8).
Taking the two ancilla components gives the displayed Kraus form. On p. 9 the authors identify
this choice of phases and ancilla basis with the Bužek–Hillery cloner [6], not consulted here. -/
def symmetricQubitCloner : CPTPMap (Fin 2) (Fin 2 × Fin 2) where
  toLinearMap := (1/6 : ℂ) • ∑ j : Fin 2, MatrixMap.conj (Matrix.of fun (p : Fin 2 × Fin 2) i ↦
    (if p.1 = i ∧ p.2 = j then 1 else 0) + (if p.2 = i ∧ p.1 = j then 1 else 0))
  cp := by
    change symmetrize.IsCompletelyPositive
    apply MatrixMap.IsCompletelyPositive.smul _ (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1/6)
    apply MatrixMap.IsCompletelyPositive.finset_sum
    intro j; exact MatrixMap.conj_isCompletelyPositive _
  TP := by
    intro A
    change (symmetrize A).trace = A.trace
    rw [← Matrix.traceLeft_trace (symmetrize A), (partial_traces A).1]
    simp [shrink, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring

private def overlap (ψ : Ket Q) (S : MState Q) := S.exp_val (MState.pure ψ).M

private lemma overlap_eq (ψ : Ket Q) (S : MState Q) :
    overlap ψ S = (S.m * (MState.pure ψ).m).trace.re := HermitianMat.inner_eq_re_trace _ _

private lemma exact_fidelities (ψ : Ket Q) :
    overlap ψ (symmetricQubitCloner (MState.pure ψ)).traceLeft = 5/6 ∧
    overlap ψ (symmetricQubitCloner (MState.pure ψ)).traceRight = 5/6 := by
  let P := MState.pure ψ
  have h : (shrink P.m * P.m).trace.re = 5/6 := by
    rw [shrink, P.tr', add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, MState.pure_mul_self,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, P.tr']; norm_num [smul_eq_mul]
  constructor
  · rw [overlap_eq]; change ((symmetrize P.m).traceLeft * P.m).trace.re = _
    rw [(partial_traces P.m).1]; exact h
  · rw [overlap_eq]; change ((symmetrize P.m).traceRight * P.m).trace.re = _
    rw [(partial_traces P.m).2]; exact h

/-- **Marginals of the symmetric universal qubit cloner.** On any density input $\rho$, both
copies have density matrix $2\rho/3+I/6$. Consequently for every pure input each clone passes
the projective test for that input with probability exactly $5/6$.

Source: D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello and J. A. Smolin,
*Optimal universal and state-dependent quantum cloning*, Physical Review A 57 (1998), no. 4,
2368–2378, [DOI](https://doi.org/10.1103/PhysRevA.57.2368), read in
[arXiv:quant-ph/9705038v3, (12)–(16), pp. 7–8](https://arxiv.org/pdf/quant-ph/9705038v3#page=7).
The authors give the pure-input shrinking factor $2/3$ and local fidelity $5/6$. The mixed-input
matrix identity is computed here from their cloner, attributed on p. 9 to Bužek and Hillery [6],
not read here. -/
theorem symmetricQubitCloner_spec :
    (∀ ρ : MState (Fin 2), let R := symmetricQubitCloner ρ
      R.traceLeft.m = (2/3 : ℂ) • ρ.m + (1/6 : ℂ) • 1 ∧ R.traceLeft = R.traceRight) ∧
    (∀ ψ : Ket (Fin 2), let P := MState.pure ψ; let R := symmetricQubitCloner P
      R.traceLeft.exp_val P.M = 5/6 ∧ R.traceRight.exp_val P.M = 5/6) := by
  refine ⟨fun ρ ↦ ?_, exact_fidelities⟩
  constructor
  · change (symmetrize ρ.m).traceLeft = _
    rw [(partial_traces ρ.m).1, shrink, ρ.tr']
  · apply MState.ext_m
    change (symmetrize ρ.m).traceLeft = (symmetrize ρ.m).traceRight
    rw [(partial_traces ρ.m).1, (partial_traces ρ.m).2]

/-! ## B. A bound for six pure inputs -/

-- The six Pauli eigenstates. The equatorial states have a harmless common phase so their
-- components are Gaussian rationals; no square roots enter the quadratic certificate.
private def probeVector (j : Fin 3) (s : Bool) : Q → ℂ :=
  let t : ℂ := if s then 1 else -1
  let u : ℂ := (1 + I) / 2
  if j = 0 then ![u, t*u] else if j = 1 then ![u, t*I*u] else if s then ![1, 0] else ![0, 1]

private def probe (j : Fin 3) (s : Bool) : Ket Q := ⟨probeVector j s, by
  fin_cases j <;> cases s <;> norm_num [probeVector, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.ext_iff]⟩

private def proj (j : Fin 3) (s : Bool) : M :=
  Matrix.of fun a b ↦ probeVector j s a * star (probeVector j s b)

private lemma pure_probe (j : Fin 3) (s : Bool) : (MState.pure (probe j s)).m = proj j s := rfl

private def score (A : M) (J : B) := (J.traceLeft * A).trace.re + (J.traceRight * A).trace.re

private def mass (k : K) := (k * kᴴ).trace.re

-- The deficit between five times the squared Frobenius norm of one Kraus matrix and its
-- contribution to the sum of the twelve local fidelities is a sum of squares.
private def deficit (k : K) :=
  normSq (k (0,0) 0 - k (1,0) 1 - k (0,1) 1) + normSq (k (1,0) 1 - k (0,1) 1) +
  normSq (k (1,1) 1 - k (0,1) 0 - k (1,0) 0) + normSq (k (0,1) 0 - k (1,0) 0) +
  3 * (normSq (k (0,0) 1) + normSq (k (1,1) 0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in -- Expand the two marginals of all six pure input states.
private lemma kraus_identity (k : K) :
    (∑ j, ∑ s, score (proj j s) (k * proj j s * kᴴ)) + deficit k = 5 * mass k := by
  simp [score, proj, probeVector, mass, deficit, Matrix.trace, Matrix.traceLeft, Matrix.traceRight,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma deficit_nonneg (k : K) : 0 ≤ deficit k := by
  unfold deficit
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    (normSq_nonneg _)) (normSq_nonneg _)) (mul_nonneg (by norm_num)
      (add_nonneg (normSq_nonneg _) (normSq_nonneg _)))

private lemma kraus_bound (k : K) :
    (∑ j, ∑ s, score (proj j s) (k * proj j s * kᴴ)) ≤ 5 * mass k :=
  (le_add_of_nonneg_right (deficit_nonneg k)).trans_eq (kraus_identity k)

private lemma score_add (A : M) (X Y : B) : score A (X+Y) = score A X + score A Y := by
  simp [score, Matrix.traceLeft_add, Matrix.traceRight_add, Matrix.add_mul, Matrix.trace_add]; ring

private lemma score_sum {ι : Type*} [Fintype ι] (A : M) (v : ι → B) :
    score A (∑ i, v i) = ∑ i, score A (v i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; unfold score
    have hl : (0 : B).traceLeft = 0 := by ext; simp [Matrix.traceLeft]
    have hr : (0 : B).traceRight = 0 := by ext; simp [Matrix.traceRight]
    rw [hl, hr]; simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, score_add, ih]

private lemma six_input_bound (F : CPTPMap Q O) :
    (∑ j, ∑ s, score (proj j s) (F.map (proj j s))) ≤ 10 := by
  obtain ⟨L, hL⟩ := F.cp.exists_kraus F.map
  have repr (A : M) : F.map A = ∑ k, L k * A * (L k)ᴴ := by rw [hL]; rfl
  have total : ∑ k, mass (L k) = 2 := by
    have h := F.TP (1 : M); rw [repr] at h; simp only [Matrix.mul_one, Matrix.trace_sum] at h
    have he := congrArg Complex.re h; simpa [mass, Complex.re_sum] using he
  simp_rw [repr, score_sum]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k, 5 * mass (L k) := Finset.sum_le_sum fun i _ ↦ kraus_bound (L i)
    _ = 10 := by rw [← Finset.mul_sum, total]; norm_num

private lemma probe_bound (F : CPTPMap Q O) : ∃ (j : Fin 3) (s : Bool),
    score (proj j s) (F.map (proj j s)) ≤ 5/3 := by
  by_contra! h
  have hs (j : Fin 3) : (∑ s : Bool, (5/3 : ℝ)) < ∑ s, score (proj j s) (F.map (proj j s)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ h j i)
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hs i)
  have he : (∑ _j : Fin 3, ∑ _s : Bool, (5/3 : ℝ)) = 10 := by norm_num
  rw [he] at hh; exact (six_input_bound F).not_gt hh

/-! ## C. The optimum over all channels -/

/-- **Sharp universal local fidelity for one-to-two qubit cloning.** For every qubit-to-two-qubit
channel there is a pure input for which the two local fidelities sum to at most $5/3$. In
particular the channel cannot give both copies fidelity greater than $5/6$ for every pure input.
The largest simultaneous fidelity guarantee, over all channels and all pure inputs, is $5/6$;
the symmetric cloner attains it. The competitor need not be symmetric or isotropic. Local
fidelity means the Born probability for the projector onto the input ket on the given marginal.

Source: D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello and J. A. Smolin,
*Optimal universal and state-dependent quantum cloning*, Physical Review A 57 (1998), no. 4,
2368–2378, [DOI](https://doi.org/10.1103/PhysRevA.57.2368), read in
[arXiv:quant-ph/9705038v3, (12)–(18), pp. 7–8](https://arxiv.org/pdf/quant-ph/9705038v3#page=7).
The authors optimize symmetric isotropic cloners and identify the zero-phase realization on p. 9
with Bužek and Hillery [6], not consulted here. The upper bound against arbitrary channels is
proved here using the six Pauli eigenstates. -/
theorem optimal_universal_qubit_cloning :
    (∀ F : CPTPMap (Fin 2) (Fin 2 × Fin 2), ∃ ψ : Ket (Fin 2), let P := MState.pure ψ
      (F P).traceLeft.exp_val P.M + (F P).traceRight.exp_val P.M ≤ 5/3) ∧
    IsGreatest {t : ℝ | ∃ F : CPTPMap (Fin 2) (Fin 2 × Fin 2), ∀ ψ : Ket (Fin 2),
      let P := MState.pure ψ
      t ≤ (F P).traceLeft.exp_val P.M ∧ t ≤ (F P).traceRight.exp_val P.M} (5/6) := by
  have witness (F : CPTPMap Q O) : ∃ ψ : Ket Q,
      overlap ψ (F (MState.pure ψ)).traceLeft + overlap ψ (F (MState.pure ψ)).traceRight ≤ 5/3 := by
    obtain ⟨j, s, h⟩ := probe_bound F; refine ⟨probe j s, ?_⟩; rw [overlap_eq, overlap_eq]
    change score (MState.pure (probe j s)).m (F.map (MState.pure (probe j s)).m) ≤ 5/3
    rw [pure_probe]; exact h
  refine ⟨witness, ⟨⟨symmetricQubitCloner, fun ψ ↦ ⟨(exact_fidelities ψ).1.ge,
    (exact_fidelities ψ).2.ge⟩⟩, ?_⟩⟩
  rintro t ⟨F, h⟩; obtain ⟨ψ, hh⟩ := witness F; obtain ⟨hL, hR⟩ := h ψ
  change t ≤ overlap ψ _ at hL hR
  linarith

end CPTPMap
