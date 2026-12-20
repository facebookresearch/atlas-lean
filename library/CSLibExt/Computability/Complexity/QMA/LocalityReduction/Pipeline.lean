/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.ThreeBodyStep

/-!
# The locality reduction: Pauli Hamiltonians of weight at most 5 to valid 2-local terms

The composed map sends a valid Pauli Hamiltonian $H = \sum_k c_k P_k$ on $n$ qubits with strings
of weight at most $5$ and a rational accuracy $\varepsilon > 0$ to a number $n'$ of qubits, a list
of encoded 2-local terms, a rational scale $\sigma > 0$ and a rational shift $\tau$. With
$\delta = \min(\varepsilon, 1)/4$ it

1. adds two idle qubits, so that the final instance has at least two qubits;
2. applies a subdivision round at accuracy $\delta$ (weights at most $4$);
3. applies a second subdivision round at accuracy $\delta$ (weights at most $3$);
4. applies the three-body reduction at accuracy $\delta$ (weights at most $2$);
5. emits the 2-local Pauli Hamiltonian as valid 2-local terms.

The main result: every emitted term is valid on $n'$ qubits, $\sigma > 0$, and
$$\Bigl|\lambda(H') - \frac{\lambda(H) + \tau}{\sigma}\Bigr| \le
  \frac{\varepsilon}{\sigma}$$
for the Hamiltonian $H'$ of the emitted terms and $\lambda$ the ground energy, together with the
size bounds $n' \le n + 2 + 53 m$ and at most $400 m$ terms for $m$ input terms. All data are
computed by rational arithmetic.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180.
* R. Oliveira and B. M. Terhal, *The complexity of quantum spin systems on a two-dimensional
  square lattice*, Quantum Inf. Comput. 8 (2008), arXiv:quant-ph/0504050, Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open scoped Matrix Kronecker

/-! ## The composed map -/

/-- **Accuracy of each stage.** $\delta = \min(\varepsilon, 1)/4$. -/
def reduceAcc (ε : ℚ) : ℚ := min ε 1 / 4

/-- **First subdivision round**, after adding two idle qubits. -/
def reduceStage1 (n : ℕ) (δ : ℚ) (H : PauliHam) : ℕ × PauliHam := subdivisionStep (n + 2) δ H

/-- **Second subdivision round.** -/
def reduceStage2 (n : ℕ) (δ : ℚ) (H : PauliHam) : ℕ × PauliHam :=
  subdivisionStep (reduceStage1 n δ H).1 δ (reduceStage1 n δ H).2

/-- **Three-body reduction.** -/
def reduceStage3 (n : ℕ) (δ : ℚ) (H : PauliHam) : ℕ × PauliHam :=
  threeBodyStep (reduceStage2 n δ H).1 δ (reduceStage2 n δ H).2

/-- **The locality reduction.** For $n$ qubits, accuracy $\varepsilon$ and a Pauli Hamiltonian
$H$: the number $n'$ of qubits, the list of 2-local terms, the scale $\sigma$ and the shift
$\tau$. -/
def reduce (n : ℕ) (ε : ℚ) (H : PauliHam) : ℕ × List LocalTerm × ℚ × ℚ :=
  ((reduceStage3 n (reduceAcc ε) H).1, emit (reduceStage3 n (reduceAcc ε) H).2,
    emitScale (reduceStage3 n (reduceAcc ε) H).2,
    emitShift (reduceStage3 n (reduceAcc ε) H).2 + subdivisionShift H +
      subdivisionShift (reduceStage1 n (reduceAcc ε) H).2)

theorem reduceAcc_pos {ε : ℚ} (hε : 0 < ε) : 0 < reduceAcc ε := by
  unfold reduceAcc
  have : 0 < min ε 1 := lt_min hε one_pos
  positivity

theorem reduceAcc_le {ε : ℚ} : 4 * reduceAcc ε ≤ ε := by
  unfold reduceAcc
  have := min_le_left ε 1
  linarith

/-! ## Correctness -/

/-- **Idle qubits keep the minimum energy.** -/
theorem lamMin_toOp_add {n : ℕ} (m : ℕ) {H : PauliHam} (hV : Valid n H) :
    lamMin (toOp (n + m) H) = lamMin (toOp n H) := by
  apply lamMin_eq_of_isLeast
  rw [toOp_add_eq_kronecker_one m (fun t ht e he => (hV t ht).2 e he), energySet_submatrix]
  exact isLeast_energySet_kronecker_one (isLeast_lamMin _)

theorem valid_mono {n n' : ℕ} {H : PauliHam} (hV : Valid n H) (h : n ≤ n') : Valid n' H :=
  fun t ht => stringValid_mono (hV t ht) h

/-- **Invariants along the stages.** -/
theorem reduceStages_spec {n : ℕ} {H : PauliHam} (hV : Valid n H) (hw : WeightLE 5 H) {δ : ℚ}
    (hδ : 0 < δ) :
    Valid (reduceStage3 n δ H).1 (reduceStage3 n δ H).2 ∧
      WeightLE 2 (reduceStage3 n δ H).2 ∧ n + 2 ≤ (reduceStage3 n δ H).1 ∧
      |lamMin (toOp (reduceStage3 n δ H).1 (reduceStage3 n δ H).2) -
        (lamMin (toOp n H) + (subdivisionShift H : ℝ) +
          (subdivisionShift (reduceStage1 n δ H).2 : ℝ))| ≤ 3 * δ := by
  have hV0 : Valid (n + 2) H := valid_mono hV (Nat.le_add_right _ _)
  -- first round
  have hV1 : Valid (reduceStage1 n δ H).1 (reduceStage1 n δ H).2 := valid_subdivide _ hV0
  have hw1 : WeightLE 4 (reduceStage1 n δ H).2 :=
    weightLE_mono (weightLE_subdivide (n + 2) _ hw) (by norm_num)
  have he1 := abs_lamMin_subdivide_sub_le hV0 hδ
  rw [lamMin_toOp_add 2 hV] at he1
  -- second round
  have hV2 : Valid (reduceStage2 n δ H).1 (reduceStage2 n δ H).2 := valid_subdivide _ hV1
  have hw2 : WeightLE 3 (reduceStage2 n δ H).2 :=
    weightLE_mono (weightLE_subdivide _ _ hw1) (by norm_num)
  have he2 := abs_lamMin_subdivide_sub_le hV1 hδ
  -- three-body reduction
  have hV3 : Valid (reduceStage3 n δ H).1 (reduceStage3 n δ H).2 := valid_threeBodyOut _ hV2
  have hw3 : WeightLE 2 (reduceStage3 n δ H).2 := weightLE_threeBodyOut _ _ hw2
  have he3 := abs_lamMin_threeBody_sub_le hV2 hδ
  refine ⟨hV3, hw3, ?_, ?_⟩
  · change n + 2 ≤ n + 2 + (heavyPart H).length + (heavyPart (reduceStage1 n δ H).2).length +
      (cubicPart (reduceStage2 n δ H).2).length * 3
    omega
  · change |lamMin (toOp (reduceStage1 n δ H).1 (reduceStage1 n δ H).2) -
      (lamMin (toOp n H) + (subdivisionShift H : ℝ))| ≤ δ at he1
    change |lamMin (toOp (reduceStage2 n δ H).1 (reduceStage2 n δ H).2) -
      (lamMin (toOp (reduceStage1 n δ H).1 (reduceStage1 n δ H).2) +
        (subdivisionShift (reduceStage1 n δ H).2 : ℝ))| ≤ δ at he2
    change |lamMin (toOp (reduceStage3 n δ H).1 (reduceStage3 n δ H).2) -
      lamMin (toOp (reduceStage2 n δ H).1 (reduceStage2 n δ H).2)| ≤ δ at he3
    rw [abs_le] at he1 he2 he3 ⊢
    constructor <;> linarith [he1.1, he1.2, he2.1, he2.2, he3.1, he3.2]

/-- **The locality reduction.** Let $H$ be a valid Pauli Hamiltonian on $n$ qubits whose strings
have weight at most $5$, and let $\varepsilon > 0$ be rational. The reduction outputs
$(n', (h_1, \dots, h_{m'}), \sigma, \tau)$ such that every $h_l$ is a valid 2-local term on $n'$
qubits, $\sigma > 0$, and the Hamiltonian $H'$ of the terms satisfies
$$\Bigl|\lambda(H') - \frac{\lambda(H) + \tau}{\sigma}\Bigr| \le \frac{\varepsilon}{\sigma},$$
where $\lambda(H')$ is the ground energy of the 2-local Hamiltonian and $\lambda(H)$ the smallest
eigenvalue of $\sum_k c_k P_k$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*
(arXiv:quant-ph/0406180, Sections 5 and 6), SIAM J. Comput. 35 (2006); R. Oliveira and
B. M. Terhal, arXiv:quant-ph/0504050, Section 3. -/
theorem reduce_spec {n : ℕ} {H : PauliHam} (hV : Valid n H) (hw : WeightLE 5 H) {ε : ℚ}
    (hε : 0 < ε) :
    (∀ term ∈ (reduce n ε H).2.1, localTermValid (reduce n ε H).1 term) ∧
      0 < (reduce n ε H).2.2.1 ∧
      ∃ hH : (hamiltonian (reduce n ε H).1 (reduce n ε H).2.1).IsHermitian,
        |groundEnergy (hamiltonian (reduce n ε H).1 (reduce n ε H).2.1) hH -
            (groundEnergy (toMatrix n H) (toMatrix_isHermitian n H) +
              ((reduce n ε H).2.2.2 : ℝ)) / ((reduce n ε H).2.2.1 : ℝ)| ≤
          (ε : ℝ) / ((reduce n ε H).2.2.1 : ℝ) := by
  set δ := reduceAcc ε with hδdef
  have hδ : 0 < δ := reduceAcc_pos hε
  obtain ⟨hV3, hw3, hN, he⟩ := reduceStages_spec hV hw hδ
  have hN2 : 2 ≤ (reduceStage3 n δ H).1 := by omega
  have hσ := emitScale_pos (reduceStage3 n δ H).2
  refine ⟨localTermValid_emit hN2 hV3 hw3, hσ, hamiltonian_emit_isHermitian hN2 hV3 hw3, ?_⟩
  change |groundEnergy (hamiltonian (reduceStage3 n δ H).1 (emit (reduceStage3 n δ H).2)) _ -
      (groundEnergy (toMatrix n H) (toMatrix_isHermitian n H) +
        (((emitShift (reduceStage3 n δ H).2 + subdivisionShift H +
          subdivisionShift (reduceStage1 n δ H).2 : ℚ)) : ℝ)) /
        ((emitScale (reduceStage3 n δ H).2 : ℚ) : ℝ)| ≤
      (ε : ℝ) / ((emitScale (reduceStage3 n δ H).2 : ℚ) : ℝ)
  rw [groundEnergy_emit hN2 hV3 hw3, groundEnergy_toMatrix]
  have hσR : (0 : ℝ) < ((emitScale (reduceStage3 n δ H).2 : ℚ) : ℝ) := by exact_mod_cast hσ
  rw [← sub_div, abs_div, abs_of_pos hσR]
  refine div_le_div_of_nonneg_right ?_ hσR.le
  have h4 : (4 : ℝ) * (δ : ℝ) ≤ (ε : ℝ) := by exact_mod_cast reduceAcc_le
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  push_cast
  have e : lamMin (toOp (reduceStage3 n δ H).1 (reduceStage3 n δ H).2) +
      (emitShift (reduceStage3 n δ H).2 : ℝ) -
      (lamMin (toOp n H) + ((emitShift (reduceStage3 n δ H).2 : ℝ) +
        (subdivisionShift H : ℝ) + (subdivisionShift (reduceStage1 n δ H).2 : ℝ))) =
      lamMin (toOp (reduceStage3 n δ H).1 (reduceStage3 n δ H).2) -
        (lamMin (toOp n H) + (subdivisionShift H : ℝ) +
          (subdivisionShift (reduceStage1 n δ H).2 : ℝ)) := by ring
  rw [e]
  linarith

/-! ## Size -/

theorem length_heavyPart_le (H : PauliHam) : (heavyPart H).length ≤ H.length :=
  List.length_filter_le _ _

theorem length_cubicPart_le (H : PauliHam) : (cubicPart H).length ≤ H.length :=
  List.length_filter_le _ _

/-- **Size of the reduction.** For $m$ input terms, the output has at most $n + 2 + 53 m$ qubits
and at most $400 m$ terms. -/
theorem reduce_size (n : ℕ) (ε : ℚ) (H : PauliHam) :
    (reduce n ε H).1 ≤ n + 2 + 53 * H.length ∧ (reduce n ε H).2.1.length ≤ 400 * H.length := by
  set δ := reduceAcc ε
  have l1 : (reduceStage1 n δ H).2.length ≤ 4 * H.length := length_subdivide_le _ _ _
  have l2 : (reduceStage2 n δ H).2.length ≤ 4 * (reduceStage1 n δ H).2.length :=
    length_subdivide_le _ _ _
  have l3 : (reduceStage3 n δ H).2.length ≤ 25 * (reduceStage2 n δ H).2.length :=
    length_threeBodyOut_le _ _ _
  have k1 := length_heavyPart_le H
  have k2 := length_heavyPart_le (reduceStage1 n δ H).2
  have k3 := length_cubicPart_le (reduceStage2 n δ H).2
  have l4 := length_emitList_le (emitScale (reduceStage3 n δ H).2) (reduceStage3 n δ H).2
  refine ⟨?_, ?_⟩
  · change n + 2 + (heavyPart H).length + (heavyPart (reduceStage1 n δ H).2).length +
      (cubicPart (reduceStage2 n δ H).2).length * 3 ≤ n + 2 + 53 * H.length
    omega
  · change (emitList (emitScale (reduceStage3 n δ H).2) (reduceStage3 n δ H).2).length ≤ _
    omega

end Cslib.Complexity.Classes.QMA.LocalityReduction
