/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement

/-!
# Pauli expansion of 2-local Hamiltonian terms

A 2-local term $(i, j, e)$ lists the entries of a $4 \times 4$ complex matrix $M$ whose rows and
columns are indexed by the bit pairs $(s_i, s_j)$ of qubits $i$ and $j$. This file expands its
embedding into $n$ qubits in the two-qubit Pauli basis addressed at $(i, j)$: a label is a pair
$(a, b)$ of maps $\{0, 1\} \to \mathbb{Z}/2$, coordinate $0$ referring to qubit $i$ and coordinate
$1$ to qubit $j$, and the Pauli string of the label is $i^{a \cdot b} X^a Z^b$.

* `termPauliCoeff e a b` is a computable rational number, given by plain rational arithmetic on the
  encoded entries: it is the real part of $\operatorname{tr}(\sigma_{a,b} M) / 4$.
* `embedTerm_eq_sum_pauliEmb`: for Hermitian $M$, the embedded term is
  $\sum_{a,b} c_{a,b} P_{a,b}$, where $P_{a,b}$ is the embedded Pauli string; no condition on
  $i$, $j$ or $n$ is needed.
* `sum_sq_termPauliCoeff_le`, `abs_termPauliCoeff_le`, `sum_abs_termPauliCoeff_le`: if $M$ has
  Frobenius norm at most $1$, then $\sum c_{a,b}^2 \le 1/4$, each $|c_{a,b}| \le 1/2$ and
  $\sum |c_{a,b}| \le 2$.
* `ratCast_termPauliCoeff_zero_zero`, `termPauliCoeff_zero_zero_nonneg`: the identity coefficient
  is $\operatorname{Re} \operatorname{tr} M / 4$, nonnegative for positive semidefinite $M$.
* `re_star_dotProduct_embedTerm_mulVec`: the quadratic form of the embedded term is
  $\sum_{a,b} c_{a,b} \langle \psi | P_{a,b} | \psi \rangle$.

The `_of_valid` corollaries specialize these to valid local-Hamiltonian terms.

## References

* A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Chapter 14.
* T. Morimae, D. Nagaj and N. Schuch, *Quantum proofs can be verified using only single-qubit
  measurements*, Physical Review A 93 (2016), 022326 (arXiv:1510.06789), Section IV.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open Cslib.Complexity.Classes
open MathlibExt.Quantum.PauliExpansion

/-! ## The coefficient function -/

/-- **Bits of $\mathbb{Z}/2$ as elements of $\{0, 1\}$.** The bijection sending $z \in \mathbb{Z}/2$
to its representative in $\{0, 1\}$. -/
def zmodTwoEquivFin : ZMod 2 ≃ Fin 2 where
  toFun := zmodToFinTwo
  invFun f := (f.val : ZMod 2)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv f := Fin.ext (ZMod.val_cast_of_lt f.isLt)

/-- **Two-bit labels as bit pairs.** The bijection sending $x : \{0, 1\} \to \mathbb{Z}/2$ to the
pair $(x_0, x_1)$ of bits; coordinate $0$ becomes the first bit of the pair. -/
def bitPairEquiv : (Fin 2 → ZMod 2) ≃ Fin 2 × Fin 2 :=
  (finTwoArrowEquiv (ZMod 2)).trans (zmodTwoEquivFin.prodCongr zmodTwoEquivFin)

/-- **Real part of an encoded entry.** For a list $e$ of pairs of encoded rationals and bit pairs
$p$, $q$, the rational number encoded by the first component of the entry of $e$ at position
$4 p + q$ (pairs numbered $2 b_1 + b_2$), with the same default as the matrix of the list. -/
def termEntryRe (e : List (RatEnc × RatEnc)) (p q : Fin 2 × Fin 2) : ℚ :=
  toRat (e.getD (qIdx2 p * 4 + qIdx2 q) ((false, 0, 1), (false, 0, 1))).1

/-- **Imaginary part of an encoded entry.** As the real part, for the second component. -/
def termEntryIm (e : List (RatEnc × RatEnc)) (p q : Fin 2 × Fin 2) : ℚ :=
  toRat (e.getD (qIdx2 p * 4 + qIdx2 q) ((false, 0, 1), (false, 0, 1))).2

/-- **Real part of $i^w (x + i y)$.** For a natural number $w$ and $x$, $y$ in a type with
negation, this is $x$, $-y$, $-x$ or $y$ according as $w \bmod 4$ is $0$, $1$, $2$ or $3$. -/
def iPowRe {R : Type*} [Neg R] (w : ℕ) (x y : R) : R :=
  if w % 4 = 0 then x else if w % 4 = 1 then -y else if w % 4 = 2 then -x else y

/-- **Pauli coefficient of an encoded 2-local term.** For a list $e$ of encoded entries of a
$4 \times 4$ matrix $M$ and a label $(a, b)$ with $a, b : \{0, 1\} \to \mathbb{Z}/2$, this is the
rational number
$$\frac14 \sum_{y} (-1)^{b \cdot y} \operatorname{Re}\bigl(i^{w} M_{y, y + a}\bigr),
\qquad w = a_0 b_0 + a_1 b_1,$$
where $y$ ranges over $\{0, 1\} \to \mathbb{Z}/2$, read as the bit pair $(y_0, y_1)$. It is the
real part of $\operatorname{tr}(\sigma_{a,b} M) / 4$ for the Pauli string
$\sigma_{a,b} = i^{w} X^a Z^b$, and is computed by rational arithmetic on the encoded entries.

In the embedding of a term on qubits $(i, j)$, coordinate $0$ of a label refers to qubit $i$
and coordinate $1$ to qubit $j$. -/
def termPauliCoeff (e : List (RatEnc × RatEnc)) (a b : Fin 2 → ZMod 2) : ℚ :=
  (∑ y : Fin 2 → ZMod 2, (-1 : ℚ) ^ (b ⬝ᵥ y).val *
    iPowRe (∑ k, (a k).val * (b k).val)
      (termEntryRe e (bitPairEquiv y) (bitPairEquiv (y + a)))
      (termEntryIm e (bitPairEquiv y) (bitPairEquiv (y + a)))) / 4

/-- **Matrix of a term on two-bit labels.** The matrix of an entry list $e$, with rows and
columns reindexed from bit pairs to maps $\{0, 1\} \to \mathbb{Z}/2$. -/
noncomputable def termMatrix (e : List (RatEnc × RatEnc)) :
    Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  (matrixOfEntries e).submatrix bitPairEquiv bitPairEquiv

/-! ## Coefficients as traces -/

/-- **Real part of a power of $i$ times a complex number.** For every $w \in \mathbb{N}$ and
$z \in \mathbb{C}$, the real part of $i^w z$ is $x$, $-y$, $-x$ or $y$ according as $w \bmod 4$ is
$0$, $1$, $2$ or $3$, where $z = x + iy$.

Source: derived here. -/
theorem re_I_pow_mul (w : ℕ) (z : ℂ) :
    (Complex.I ^ w * z).re = iPowRe w z.re z.im := by
  have hw : Complex.I ^ w = Complex.I ^ (w % 4) := by
    conv_lhs => rw [← Nat.mod_add_div w 4, pow_add, pow_mul, Complex.I_pow_four, one_pow,
      mul_one]
  rw [hw]
  unfold iPowRe
  have hlt : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize w % 4 = r at hlt ⊢
  interval_cases r <;> simp [pow_succ]

/-- **The phase real part commutes with the cast to the reals.** For rationals $x, y$, casting
the real part of $i^w (x + iy)$ to $\mathbb{R}$ gives the same expression in the casts of $x$
and $y$.

Source: derived here. -/
theorem ratCast_iPowRe (w : ℕ) (x y : ℚ) :
    ((iPowRe w x y : ℚ) : ℝ) = iPowRe w (x : ℝ) (y : ℝ) := by
  unfold iPowRe
  split_ifs <;> push_cast <;> rfl

private theorem matrixOfEntries_re (e : List (RatEnc × RatEnc)) (p q : Fin 2 × Fin 2) :
    (matrixOfEntries e p q).re = (termEntryRe e p q : ℝ) := rfl

private theorem matrixOfEntries_im (e : List (RatEnc × RatEnc)) (p q : Fin 2 × Fin 2) :
    (matrixOfEntries e p q).im = (termEntryIm e p q : ℝ) := rfl

/-- **Trace against a Pauli string.** For a $k$-qubit operator $A$ and a label $(a, b)$,
$$\operatorname{tr}(\sigma_{a,b} A) = \sum_y i^{w} (-1)^{b \cdot y} A_{y, y + a},
\qquad w = \textstyle\sum_i a_i b_i.$$

Source: derived here. -/
theorem trace_hermPauli_mul {k : ℕ} (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (a b : Fin k → ZMod 2) :
    Matrix.trace (hermPauli a b * A) =
      ∑ y, Complex.I ^ (∑ i, (a i).val * (b i).val) *
        ((-1 : ℂ) ^ (b ⬝ᵥ y).val * A y (y + a)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hermPauli, Matrix.smul_apply,
    MathlibExt.Quantum.PauliXZ.pauliXZ, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_ite, ite_mul, mul_assoc]

/-- **The coefficient is the real part of the trace coefficient.** For every entry list $e$ and
label $(a, b)$, the real part of $\operatorname{tr}(\sigma_{a,b} M)/4$, for $M$ the matrix of $e$
on two-bit labels, is the rational coefficient of $(a, b)$. -/
theorem re_pauliCoeff_termMatrix (e : List (RatEnc × RatEnc)) (a b : Fin 2 → ZMod 2) :
    (pauliCoeff (termMatrix e) a b).re = (termPauliCoeff e a b : ℝ) := by
  unfold pauliCoeff
  rw [trace_hermPauli_mul]
  have h4 : ((2 : ℂ) ^ 2) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h4, Complex.div_ofReal_re, Complex.re_sum]
  unfold termPauliCoeff
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [re_I_pow_mul, ratCast_iPowRe]
  have hs : ∀ m : ℕ, ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := fun m => by push_cast; rfl
  rw [hs, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [termMatrix, Matrix.submatrix_apply, matrixOfEntries_re, matrixOfEntries_im]
  unfold iPowRe
  split_ifs <;> ring

/-- **Trace coefficients of a Hermitian term are the rational coefficients.** If the matrix $M$
of an entry list $e$ is Hermitian, then $\operatorname{tr}(\sigma_{a,b} M)/4$, computed on
two-bit labels, equals the rational coefficient of $(a, b)$ for every label. -/
theorem pauliCoeff_termMatrix {e : List (RatEnc × RatEnc)}
    (hH : (matrixOfEntries e).IsHermitian) (a b : Fin 2 → ZMod 2) :
    pauliCoeff (termMatrix e) a b = ((termPauliCoeff e a b : ℚ) : ℂ) := by
  have hT : (termMatrix e).IsHermitian := hH.submatrix _
  apply Complex.ext
  · rw [re_pauliCoeff_termMatrix]
    simp
  · rw [im_pauliCoeff_eq_zero hT]
    simp

/-! ## The embedded term as a sum of Pauli strings -/

private theorem bitPairEquiv_localBits (i j s : ℕ) :
    bitPairEquiv (localBits ![i, j] s) = (qBit i s, qBit j s) :=
  Prod.ext (Fin.ext (ZMod.val_cast_of_lt (qBit i s).isLt))
    (Fin.ext (ZMod.val_cast_of_lt (qBit j s).isLt))

/-- **A term embedding is a local embedding.** For all $n$, $i$, $j$ and every entry list $e$,
the embedding of the term $(i, j, e)$ into $n$ qubits equals the embedding of the matrix of $e$
on two-bit labels at the addresses $(i, j)$, coordinate $0$ at qubit $i$. -/
theorem embedTerm_eq_embedLocal (n i j : ℕ) (e : List (RatEnc × RatEnc)) :
    embedTerm n (i, j, e) = embedLocal n ![i, j] (termMatrix e) := by
  ext s t
  simp only [embedTerm, embedLocal, termMatrix, Matrix.submatrix_apply, bitPairEquiv_localBits]
  have hiff : (∀ k, k ≠ i → k ≠ j → qBit k s.val = qBit k t.val) ↔
      (∀ q : ℕ, (∀ idx : Fin 2, (![i, j] : Fin 2 → ℕ) idx ≠ q) →
        qBit q s.val = qBit q t.val) := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h q hq => h q (Ne.symm hq.1) (Ne.symm hq.2),
      fun h k hi hj => h k ⟨Ne.symm hi, Ne.symm hj⟩⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → qBit k s.val = qBit k t.val
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- **Embedding a Pauli expansion.** The embedding at an address map of a linear combination
$\sum_{a,b} c_{a,b} \sigma_{a,b}$ of local Pauli strings is the same combination of the embedded
Pauli strings.

Source: derived here. -/
theorem embedLocal_sum_smul_hermPauli (n : ℕ) {k : ℕ} (addr : Fin k → ℕ)
    (c : (Fin k → ZMod 2) → (Fin k → ZMod 2) → ℂ) :
    embedLocal n addr (∑ a, ∑ b, c a b • hermPauli a b) =
      ∑ a, ∑ b, c a b • pauliEmb n addr a b := by
  change embedLocalLinearMap n addr _ = _
  simp only [map_sum, map_smul]
  rfl

/-- **Pauli expansion of an embedded 2-local term.** Let $(i, j, e)$ be a 2-local term whose
matrix $M$ is Hermitian. For every $n$, its embedding into $n$ qubits is
$$\sum_{a, b} c_{a,b} \, P_{a,b},$$
where $c_{a,b}$ is the rational coefficient of the label $(a, b)$ and $P_{a,b}$ is the Pauli
string $\sigma_{a,b}$ embedded at qubits $(i, j)$, coordinate $0$ at qubit $i$.

Source: A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Chapter 14; T. Morimae, D. Nagaj and N. Schuch, arXiv:1510.06789,
Section IV. -/
theorem embedTerm_eq_sum_pauliEmb (n i j : ℕ) {e : List (RatEnc × RatEnc)}
    (hH : (matrixOfEntries e).IsHermitian) :
    embedTerm n (i, j, e) =
      ∑ a, ∑ b, ((termPauliCoeff e a b : ℚ) : ℂ) • pauliEmb n ![i, j] a b := by
  rw [embedTerm_eq_embedLocal, ← sum_pauliCoeff_smul_hermPauli (termMatrix e),
    embedLocal_sum_smul_hermPauli]
  simp only [pauliCoeff_termMatrix hH]

/-! ## Coefficient bounds -/

private theorem sum_norm_sq_termMatrix (e : List (RatEnc × RatEnc)) :
    ∑ x, ∑ y, ‖termMatrix e x y‖ ^ 2 =
      ∑ p, ∑ q, ((matrixOfEntries e p q).re ^ 2 + (matrixOfEntries e p q).im ^ 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [termMatrix, Matrix.submatrix_apply, hn]
  refine Fintype.sum_equiv bitPairEquiv _ _ fun x => ?_
  exact Fintype.sum_equiv bitPairEquiv _ _ fun y => rfl

/-- **Parseval bound on the coefficients.** If the matrix $M$ of an entry list $e$ satisfies
$\sum_{p,q} |M_{pq}|^2 \le 1$, then $\sum_{a,b} c_{a,b}^2 \le 1/4$ for its rational Pauli
coefficients $c_{a,b}$, since $\sum_{p,q} |M_{pq}|^2 = 4 \sum_{a,b} |\operatorname{tr}(\sigma_{a,b}
M)/4|^2$. -/
theorem sum_sq_termPauliCoeff_le {e : List (RatEnc × RatEnc)}
    (hF : ∑ p, ∑ q, ((matrixOfEntries e p q).re ^ 2 + (matrixOfEntries e p q).im ^ 2) ≤ 1) :
    ∑ a, ∑ b, (termPauliCoeff e a b) ^ 2 ≤ 1 / 4 := by
  have hR : (((∑ a, ∑ b, (termPauliCoeff e a b) ^ 2 : ℚ)) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
    push_cast
    have hP := sum_norm_sq_pauliCoeff (termMatrix e)
    rw [sum_norm_sq_termMatrix] at hP
    have hle : ∀ a b,
        ((termPauliCoeff e a b : ℝ)) ^ 2 ≤ ‖pauliCoeff (termMatrix e) a b‖ ^ 2 := by
      intro a b
      rw [← re_pauliCoeff_termMatrix, ← Complex.normSq_eq_norm_sq, sq]
      exact Complex.re_sq_le_normSq _
    calc ∑ a, ∑ b, ((termPauliCoeff e a b : ℝ)) ^ 2
        ≤ ∑ a, ∑ b, ‖pauliCoeff (termMatrix e) a b‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b
      _ ≤ 1 / 4 := by
          rw [hP]
          norm_num
          linarith
  exact_mod_cast hR

/-- **Each squared coefficient is at most $1/4$.** Under the Frobenius bound
$\sum_{p,q} |M_{pq}|^2 \le 1$, every rational Pauli coefficient satisfies $c_{a,b}^2 \le 1/4$. -/
theorem sq_termPauliCoeff_le {e : List (RatEnc × RatEnc)}
    (hF : ∑ p, ∑ q, ((matrixOfEntries e p q).re ^ 2 + (matrixOfEntries e p q).im ^ 2) ≤ 1)
    (a b : Fin 2 → ZMod 2) : (termPauliCoeff e a b) ^ 2 ≤ 1 / 4 := by
  refine le_trans ?_ (sum_sq_termPauliCoeff_le hF)
  calc (termPauliCoeff e a b) ^ 2 ≤ ∑ b', (termPauliCoeff e a b') ^ 2 :=
        Finset.single_le_sum (f := fun b' => (termPauliCoeff e a b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', (termPauliCoeff e a' b') ^ 2 :=
        Finset.single_le_sum (f := fun a' => ∑ b', (termPauliCoeff e a' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- **Each coefficient is at most $1/2$ in absolute value.** Under the Frobenius bound
$\sum_{p,q} |M_{pq}|^2 \le 1$, every rational Pauli coefficient satisfies $|c_{a,b}| \le 1/2$. -/
theorem abs_termPauliCoeff_le {e : List (RatEnc × RatEnc)}
    (hF : ∑ p, ∑ q, ((matrixOfEntries e p q).re ^ 2 + (matrixOfEntries e p q).im ^ 2) ≤ 1)
    (a b : Fin 2 → ZMod 2) : |termPauliCoeff e a b| ≤ 1 / 2 := by
  have h := sq_termPauliCoeff_le hF a b
  have h' : (1 / 4 : ℚ) = (1 / 2) ^ 2 := by norm_num
  rw [h'] at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (by norm_num))

/-- **The coefficients have $\ell^1$ norm at most $2$.** Under the Frobenius bound
$\sum_{p,q} |M_{pq}|^2 \le 1$, the rational Pauli coefficients satisfy
$\sum_{a,b} |c_{a,b}| \le 2$, by the Cauchy-Schwarz inequality over the $16$ labels. -/
theorem sum_abs_termPauliCoeff_le {e : List (RatEnc × RatEnc)}
    (hF : ∑ p, ∑ q, ((matrixOfEntries e p q).re ^ 2 + (matrixOfEntries e p q).im ^ 2) ≤ 1) :
    ∑ a, ∑ b, |termPauliCoeff e a b| ≤ 2 := by
  have hR : (((∑ a, ∑ b, |termPauliCoeff e a b| : ℚ)) : ℝ) ≤ ((2 : ℚ) : ℝ) := by
    push_cast
    have hCS := sq_sum_norm_pauliCoeff_le (termMatrix e)
    rw [sum_norm_sq_termMatrix] at hCS
    have hle : ∀ a b, |(termPauliCoeff e a b : ℝ)| ≤ ‖pauliCoeff (termMatrix e) a b‖ := by
      intro a b
      rw [← re_pauliCoeff_termMatrix]
      exact Complex.abs_re_le_norm _
    have hS : ∑ a, ∑ b, |(termPauliCoeff e a b : ℝ)| ≤
        ∑ a, ∑ b, ‖pauliCoeff (termMatrix e) a b‖ :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b
    have h0 : 0 ≤ ∑ a, ∑ b, ‖pauliCoeff (termMatrix e) a b‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h4 : (∑ a, ∑ b, ‖pauliCoeff (termMatrix e) a b‖) ^ 2 ≤ 4 := by
      refine hCS.trans ?_
      norm_num
      linarith
    nlinarith
  exact_mod_cast hR

/-! ## The identity coefficient -/

/-- **The identity coefficient is a quarter of the real trace, in rationals.** For every entry
list $e$, the coefficient of the identity label $(0, 0)$ is $\frac14 \sum_p \operatorname{Re}
M_{pp}$, computed from the encoded real parts of the diagonal entries. -/
theorem termPauliCoeff_zero_zero (e : List (RatEnc × RatEnc)) :
    termPauliCoeff e 0 0 = (∑ p, termEntryRe e p p) / 4 := by
  unfold termPauliCoeff
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_mul, add_zero, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero]
  rw [div_left_inj₀ (by norm_num : (4 : ℚ) ≠ 0)]
  exact Fintype.sum_equiv bitPairEquiv _ _ fun y => by simp [iPowRe]

/-- **The identity coefficient is a quarter of the real trace.** For every entry list $e$ with
matrix $M$, the coefficient of the identity label is $\operatorname{Re} \operatorname{tr} M / 4$.
-/
theorem ratCast_termPauliCoeff_zero_zero (e : List (RatEnc × RatEnc)) :
    ((termPauliCoeff e 0 0 : ℚ) : ℝ) = (matrixOfEntries e).trace.re / 4 := by
  rw [termPauliCoeff_zero_zero]
  push_cast
  simp [Matrix.trace, Complex.re_sum, matrixOfEntries_re]

/-- **The identity coefficient of a positive semidefinite term is nonnegative.** If the matrix
$M$ of an entry list $e$ is positive semidefinite, its identity coefficient
$\operatorname{tr} M / 4$ is nonnegative. -/
theorem termPauliCoeff_zero_zero_nonneg {e : List (RatEnc × RatEnc)}
    (hP : (matrixOfEntries e).PosSemidef) : 0 ≤ termPauliCoeff e 0 0 := by
  have hre : 0 ≤ (matrixOfEntries e).trace.re := (Complex.le_def.mp hP.trace_nonneg).1
  have h : (0 : ℝ) ≤ ((termPauliCoeff e 0 0 : ℚ) : ℝ) := by
    rw [ratCast_termPauliCoeff_zero_zero]
    positivity
  exact_mod_cast h

/-! ## Expectation form -/

/-- **Energy of a term as a combination of Pauli expectations.** Let $(i, j, e)$ be a 2-local
term whose matrix is Hermitian. For every $n$ and every $\psi \in \mathbb{C}^{2^n}$,
$$\operatorname{Re} \langle \psi | \tilde h | \psi \rangle
  = \sum_{a, b} c_{a,b} \, \operatorname{Re} \langle \psi | P_{a,b} | \psi \rangle,$$
where $\tilde h$ is the embedding of the term into $n$ qubits, $c_{a,b}$ its rational Pauli
coefficients and $P_{a,b}$ the Pauli strings embedded at qubits $(i, j)$. -/
theorem re_star_dotProduct_embedTerm_mulVec (n i j : ℕ) {e : List (RatEnc × RatEnc)}
    (hH : (matrixOfEntries e).IsHermitian) (ψ : Fin (2 ^ n) → ℂ) :
    (star ψ ⬝ᵥ (embedTerm n (i, j, e) *ᵥ ψ)).re =
      ∑ a, ∑ b, (termPauliCoeff e a b : ℝ) * pauliExpect ![i, j] a b ψ := by
  rw [embedTerm_eq_sum_pauliEmb n i j hH]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, pauliExpect]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Complex.ofReal_ratCast, smul_eq_mul,
    Complex.re_ofReal_mul]

/-! ## Valid terms -/

/-- **Pauli expansion of a valid term.** For a valid 2-local term $(i, j, e)$ on $n$ qubits, the
embedded term is $\sum_{a,b} c_{a,b} P_{a,b}$. -/
theorem embedTerm_eq_sum_pauliEmb_of_valid {n i j : ℕ} {e : List (RatEnc × RatEnc)}
    (hv : localTermValid n (i, j, e)) :
    embedTerm n (i, j, e) =
      ∑ a, ∑ b, ((termPauliCoeff e a b : ℚ) : ℂ) • pauliEmb n ![i, j] a b :=
  embedTerm_eq_sum_pauliEmb n i j hv.2.2.2.2.1.isHermitian

/-- **Coefficient bounds for a valid term.** For a valid 2-local term $(i, j, e)$, the rational
Pauli coefficients satisfy $\sum_{a,b} c_{a,b}^2 \le 1/4$, $|c_{a,b}| \le 1/2$ for every label,
$\sum_{a,b} |c_{a,b}| \le 2$, and $c_{0,0} \ge 0$. -/
theorem termPauliCoeff_bounds_of_valid {n i j : ℕ} {e : List (RatEnc × RatEnc)}
    (hv : localTermValid n (i, j, e)) :
    ∑ a, ∑ b, (termPauliCoeff e a b) ^ 2 ≤ 1 / 4 ∧
      (∀ a b, |termPauliCoeff e a b| ≤ 1 / 2) ∧
      ∑ a, ∑ b, |termPauliCoeff e a b| ≤ 2 ∧
      0 ≤ termPauliCoeff e 0 0 :=
  ⟨sum_sq_termPauliCoeff_le hv.2.2.2.2.2, abs_termPauliCoeff_le hv.2.2.2.2.2,
    sum_abs_termPauliCoeff_le hv.2.2.2.2.2, termPauliCoeff_zero_zero_nonneg hv.2.2.2.2.1⟩

/-- **Energy of a valid term as a combination of Pauli expectations.** For a valid 2-local term
$(i, j, e)$ on $n$ qubits and every $\psi \in \mathbb{C}^{2^n}$, the real part of
$\langle \psi | \tilde h | \psi \rangle$ is $\sum_{a,b} c_{a,b} \operatorname{Re} \langle \psi |
P_{a,b} | \psi \rangle$. -/
theorem re_star_dotProduct_embedTerm_mulVec_of_valid {n i j : ℕ} {e : List (RatEnc × RatEnc)}
    (hv : localTermValid n (i, j, e)) (ψ : Fin (2 ^ n) → ℂ) :
    (star ψ ⬝ᵥ (embedTerm n (i, j, e) *ᵥ ψ)).re =
      ∑ a, ∑ b, (termPauliCoeff e a b : ℝ) * pauliExpect ![i, j] a b ψ :=
  re_star_dotProduct_embedTerm_mulVec n i j hv.2.2.2.2.1.isHermitian ψ

end Cslib.Complexity.Classes.QMA
