/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Four-qubit recovery from amplitude damping

A fixed decoder suppresses the first-order fidelity loss of an encoded qubit, even when that
qubit is entangled with an untouched finite reference.

## i. Overview

The logical basis states are $(|0000\rangle+|1111\rangle)/\sqrt2$ and
$(|0011\rangle+|1100\rangle)/\sqrt2$. After independent amplitude damping on all four qubits,
we decode with eleven Kraus operators. Five act on the code and the four distinct single-loss
syndrome planes; six reset the orthogonal complement to logical zero. The resulting recovery
is trace-preserving and independent of the damping probability $\gamma$.

With $q=1-\gamma$, the matched no-loss branch and four matched one-loss branches contribute
at least $q^2+2\gamma q^3$ to the squared overlap with any pure reference–logical input. The
effective operators need not be scalar. The other branches contribute nonnegative terms;
they need not vanish. No postselection or optimality of this decoder is asserted.

## ii. Key results

* `FourQubitDamping.recover` is the trace-preserving decoder; `FourQubitDamping.recoveredChannel`
  composes the encoding, four independent amplitude-damping channels, and this recovery.
* `FourQubitDamping.matched_no_loss` and `FourQubitDamping.matched_single_loss` give the
  surviving logical operators on the matched branches.
* `FourQubitDamping.fidelity_bound` gives the finite-$\gamma$ bound and its quadratic corollary.

## iii. Table of contents

* A. Codewords, syndrome bras and trace preservation
* B. Matched no-loss and single-loss branches
* C. The logical channel and an arbitrary reference
* D. Fidelity guarantee

## iv. References

D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error correction
can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1](https://arxiv.org/pdf/quant-ph/9704002v1), (5)–(9), p. 2, and
(14)–(20), p. 3. The authors give the code and report the finite expression (19) for their
circuit's worst logical-input overlap. The fixed decoder here is not that circuit. Its guarantee
for all pure inputs on a reference and the logical qubit is proved here. The separate recovery
and expansion (46), p. 6, are not used.
-/

@[expose] public section

noncomputable section

namespace FourQubitDamping

open PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping Matrix Finset Complex
open scoped Matrix ComplexConjugate Kronecker

/-! ## A. Codewords, syndrome bras and trace preservation -/

/-- Physical computational basis indexed by four qubit values. -/
private abbrev W :=
  Basis 4

/-- Binary logical labels. -/
private abbrev L :=
  Fin 2

/-- Five code or loss syndromes, followed by six reset syndromes. -/
private abbrev Key :=
  Fin 11

/-- Ordering of physical words: code representatives, eight loss words, code partners, leftovers. -/
private def word : Fin 16 → W :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1],
    ![1, 0, 0, 0], ![1, 1, 0, 1], ![0, 0, 0, 1], ![1, 1, 1, 0], ![0, 0, 1, 0],
    ![1, 1, 1, 1], ![1, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1],
    ![1, 0, 1, 0]]

/-- First computational bra in each logical row of a recovery operator. -/
private def first : Key → L → Fin 16 :=
  ![![0, 1], ![2, 3], ![4, 5], ![6, 7], ![8, 9], ![0, 0], ![1, 0], ![12, 0], ![13, 0],
    ![14, 0], ![15, 0]]

/-- Second computational bra in each logical row; its coefficient can be zero. -/
private def second : Key → L → Fin 16 :=
  ![![10, 11], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![10, 0], ![11, 0], ![0, 0], ![0, 0],
    ![0, 0], ![0, 0]]

/-- Integer sign of the first bra, zero for an unused logical row. -/
private def a (k : Key) (l : L) : ℤ :=
  if k.val < 5 ∨ l = 0 then 1 else 0

/-- Integer sign of the second bra in a recovery row. -/
private def b (k : Key) (l : L) : ℤ :=
  if k = 0 then 1 else if (k = 5 ∨ k = 6) ∧ l = 0 then -1 else 0

/-- Whether the row involves a normalized sum or difference of two words. -/
private def scaled (k : Key) : Bool :=
  decide (k = 0 ∨ k = 5 ∨ k = 6)

/-- Normalization of an equal superposition of two distinct basis kets. -/
private def c : ℝ :=
  (Real.sqrt 2)⁻¹

/-- Common normalization of the rows of one recovery operator. -/
private def normK (k : Key) : ℝ :=
  if scaled k then c else 1

/-- Signed coefficient of a physical word in a recovery row, before normalization. -/
private def raw (k : Key) (l : L) (x : W) : ℤ :=
  (if word (first k l) = x then a k l else 0) +
    (if word (second k l) = x then b k l else 0)

/-- **Eleven Kraus operators of a fixed decoder.** Outcome zero maps the two codewords back to
the logical basis. For each site $j$, outcome $j+1$ maps the weight-three word with bit $j$
missing to logical zero and the singleton on its partner in the pair $(0,1)$ or $(2,3)$ to one.
Six final bras reset the unused subspace to zero: the two normalized differences of the codeword
pairs and the four remaining weight-two words. The coefficients do not depend on the damping.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (14)–(18), p. 3](https://arxiv.org/pdf/quant-ph/9704002v1#page=3).
The paper's circuit treats the single-loss amplitudes in (16)–(18); this fixed Kraus decoder
with an orthogonal-complement reset is defined here. -/
@[no_expose] def recoveryKraus (k : Fin 11) : Matrix (Fin 2) (Basis 4) ℂ :=
  .of fun l x ↦ (normK k : ℂ) * (raw k l x : ℂ)

/-- **The two logical codewords as encoding columns.** The logical zero is
$(|0000\rangle+|1111\rangle)/\sqrt2$ and the logical one is
$(|0011\rangle+|1100\rangle)/\sqrt2$. Both have unit norm and their supports are disjoint.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (5)–(9), p. 2](https://arxiv.org/pdf/quant-ph/9704002v1#page=2). -/
def encodingMatrix : Matrix (Basis 4) (Fin 2) ℂ :=
  (recoveryKraus 0)ᴴ

private lemma c2 : c * c = 1 / 2 := by
  unfold c
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- The signed coefficient written in integer word labels. -/
private def rawI (k : Key) (l : L) (i : Fin 16) : ℤ :=
  (if first k l = i then a k l else 0) + (if second k l = i then b k l else 0)

private lemma word_bij : Function.Bijective word := by decide

private lemma rawIdx (k : Key) (l : L) (i : Fin 16) : raw k l (word i) = rawI k l i := by
  simp [raw, rawI, word_bij.injective.eq_iff]

-- Twice the row Gram matrix has integer entries: paired bras have weight one,
-- unscaled computational bras weight two. The following finite identity is exact.
private lemma gramTable :
    ∀ i j : Fin 16,
      (∑ k : Key, ∑ l : L, (if scaled k then (1 : ℤ) else 2) * rawI k l i * rawI k l j) =
        if i = j then 2 else 0 :=
  by decide +kernel

private lemma decoder_tp : ∑ k, (recoveryKraus k)ᴴ * recoveryKraus k = 1 := by
  ext x y; obtain ⟨i, rfl⟩ := word_bij.surjective x
  obtain ⟨j, rfl⟩ := word_bij.surjective y
  have cC : (c : ℂ) * (c : ℂ) = (1 / 2 : ℂ) := by rw [← Complex.ofReal_mul, c2]; norm_num
  have eq (k : Key) (l : L) :
    2 * (star ((recoveryKraus k) l (word i)) * (recoveryKraus k) l (word j)) =
      ((if scaled k then (1 : ℤ) else 2) : ℂ) * (rawI k l i : ℂ) * (rawI k l j : ℂ) := by
    by_cases hs : scaled k <;> simp [recoveryKraus, rawIdx, normK, hs]
    · linear_combination (2 * (rawI k l i : ℂ) * (rawI k l j : ℂ)) * cC
    · ring
  have hh :
    2 * (∑ k, (recoveryKraus k)ᴴ * recoveryKraus k) (word i) (word j) =
      (if i = j then (2 : ℤ) else 0 : ℤ) := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum,
      Matrix.conjTranspose_apply, eq]
    exact_mod_cast gramTable i j
  by_cases h : i = j <;> simpa [h, word_bij.injective.eq_iff, Matrix.one_apply] using hh

private lemma row_mul {T : Type*} (k : Key) (B : Matrix W T ℂ) (l : L) (y : T) :
    (recoveryKraus k * B) l y =
      (normK k : ℂ) *
        ((a k l : ℂ) * B (word (first k l)) y + (b k l : ℂ) * B (word (second k l)) y) := by
  simp only [Matrix.mul_apply, recoveryKraus, Matrix.of_apply, raw, Int.cast_add, Int.cast_ite,
    Int.cast_zero, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma mul_enc {T : Type*} (B : Matrix T W ℂ) (x : T) (l : L) :
    (B * encodingMatrix) x l = (c : ℂ) * (B x (word (first 0 l)) + B x (word (second 0 l))) := by
  have h := congrArg (fun z : ℂ ↦ star z) (row_mul 0 Bᴴ l x)
  simpa [encodingMatrix, ← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, normK, scaled,
    a, b] using h

private lemma encode_tp : encodingMatrixᴴ * encodingMatrix = 1 := by
  have cC : (c : ℂ) * (c : ℂ) = (1 / 2 : ℂ) := by rw [← Complex.ofReal_mul, c2]; norm_num
  change (recoveryKraus 0)ᴴᴴ * encodingMatrix = 1; rw [Matrix.conjTranspose_conjTranspose]; ext i j
  rw [mul_enc]
  fin_cases i <;> fin_cases j <;>
      norm_num [recoveryKraus, raw, first, second, normK, scaled, a, b, word, Matrix.one_apply,
        ← Complex.ofReal_mul, c2] <;>
    linear_combination 2 * cC


/-- **Computational coefficients of the codewords.** The zero column is supported on $0000$
and $1111$, the one column on $0011$ and $1100$. Each nonzero amplitude is $1/\sqrt2$.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (5)–(6), p. 2](https://arxiv.org/pdf/quant-ph/9704002v1#page=2). -/
theorem encoding_columns (x : Basis 4) :
    encodingMatrix x 0 = (if x = ![0, 0, 0, 0] ∨ x = ![1, 1, 1, 1]
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) ∧
    encodingMatrix x 1 = (if x = ![0, 0, 1, 1] ∨ x = ![1, 1, 0, 0]
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) := by
  obtain ⟨i, rfl⟩ := word_bij.surjective x
  fin_cases i <;> norm_num [encodingMatrix, recoveryKraus, raw, Matrix.conjTranspose_apply,
    word, first, second, a, b, normK, scaled, c, Complex.star_def]

/-! ## B. Matched no-loss and single-loss branches -/

/-- Site-by-site Kraus labels of the four-use damping channel. -/
private abbrev Mask :=
  Fin 4 → Fin 4

/-- Ordinary zero-temperature amplitude damping inside the generalized channel family. -/
private def model (γ : ℝ) (hg : γ ∈ Set.Icc 0 1) : Parameters :=
  ⟨γ, 0, hg, by simp⟩

/-- Kraus label for a loss at one specified site and no loss elsewhere. -/
private def singleMask (j : Fin 4) : Mask := fun i ↦ if i = j then 1 else 0

/-- Decoder outcome matched to the loss of one excitation at a specified site. -/
private def key (j : Fin 4) : Key :=
  ⟨j.val + 1, by omega⟩

/-- One logical Kraus operator of the entire encode, damp and recover composition. -/
private def eff (P : Parameters) (k : Key) (r : Mask) :=
  recoveryKraus k * P.tensorKraus r * encodingMatrix

/-- Logical diagonal of the no-loss branch caught by the code syndrome. -/
private def noDiag (q : ℝ) : Matrix L L ℂ :=
  Matrix.diagonal fun i ↦ ((![((1 + q ^ 2) / 2 : ℝ), q] i : ℝ) : ℂ)

/-- Logical diagonal of a single loss followed by its matching recovery. -/
private def oneDiag (γ q : ℝ) : Matrix L L ℂ :=
  Matrix.diagonal fun i ↦
    ((![c * Real.sqrt γ * Real.sqrt q * q, c * Real.sqrt γ * Real.sqrt q] i : ℝ) : ℂ)

private lemma noEff (γ : ℝ) (hg : γ ∈ Set.Icc 0 1) :
    eff (model γ hg) 0 0 = noDiag (1 - γ) := by
  have cC : (c : ℂ) * (c : ℂ) = (1 / 2 : ℂ) := by rw [← Complex.ofReal_mul, c2]; norm_num
  have sq : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hg.2)]
  have h4 : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 4 = ((1 - γ : ℝ) : ℂ) ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, sq]
  ext i j; unfold eff; rw [mul_enc, row_mul, row_mul]
  fin_cases i <;> fin_cases j <;>
          norm_num [noDiag, first, second, normK, scaled, a, b, word, model,
            Parameters.tensorKraus, Parameters.kraus, Fin.prod_univ_four,
            Matrix.diagonal_apply, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_pow] <;>
        ring_nf <;>
      simp only [h4, sq, Complex.ofReal_sub, Complex.ofReal_one, pow_two (c : ℂ), cC] <;>
    ring

private lemma oneEff (γ : ℝ) (hg : γ ∈ Set.Icc 0 1) (u : Fin 4) :
    eff (model γ hg) (key u) (singleMask u) = oneDiag γ (1 - γ) := by
  have sq : ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hg.2)]
  have h3 :
    ((Real.sqrt (1 - γ) : ℝ) : ℂ) ^ 3 = ((1 - γ : ℝ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) := by
    rw [pow_succ, sq]
  ext i j; unfold eff; rw [mul_enc, row_mul, row_mul]
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
          norm_num [key, oneDiag, singleMask, first, second, normK, scaled, a, b, word,
            model, Parameters.tensorKraus, Parameters.kraus, Fin.prod_univ_four,
            Matrix.diagonal_apply, Complex.ofReal_mul, Complex.ofReal_sub] <;>
        ring_nf <;>
      rw [h3, Complex.ofReal_sub, Complex.ofReal_one] <;>
    ring

/-! ## C. The logical channel and an arbitrary reference -/

/-- **Isometric four-qubit encoding.** Send a logical density matrix $\rho$ to $V\rho V^*$,
where the columns of $V$ are the two orthonormal four-qubit codewords.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (5)–(9), p. 2](https://arxiv.org/pdf/quant-ph/9704002v1#page=2). -/
def encode : CPTPMap (Fin 2) (Basis 4) :=
  PhyslibExt.QuantumInfo.Channels.ofKraus (fun _ : Unit ↦ encodingMatrix) (by simpa using encode_tp)

/-- **Trace-preserving decoding to one logical qubit.** Sum the outputs over all eleven
recovery operators, including the six outcomes that reset the unused states to zero. There is
no heralded success condition. Their adjoint products sum to the identity on four qubits.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (14)–(18), p. 3](https://arxiv.org/pdf/quant-ph/9704002v1#page=3).
The code and syndrome discussion are from the paper; this fixed trace-preserving decoder
is defined here. -/
def recover : CPTPMap (Basis 4) (Fin 2) :=
  PhyslibExt.QuantumInfo.Channels.ofKraus recoveryKraus (by exact decoder_tp)

/-- The completed logical channel at specified noise parameters. -/
private def logical (P : Parameters) : CPTPMap L L :=
  recover ∘ₘ (P.channel 4 ∘ₘ encode)

private lemma kform {A B K : Type*} [Fintype A] [Fintype K]
    (F : K → Matrix B A ℂ) (X : Matrix A A ℂ) :
    MatrixMap.of_kraus F F X = ∑ k, F k * X * (F k)ᴴ := by simp [MatrixMap.of_kraus]

/-- Logical Kraus family indexed by a recovery outcome and a four-site noise pattern. -/
private def family (P : Parameters) (p : Key × Mask) :=
  eff P p.1 p.2

private lemma composition {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] (G : CPTPMap B C) (F : CPTPMap A B)
    (X : Matrix A A ℂ) : (G ∘ₘ F).map X = G.map (F.map X) :=
  rfl

private lemma logical_map (P : Parameters) :
    (logical P).map = MatrixMap.of_kraus (family P) (family P) := by
  apply LinearMap.ext
  intro X
  simp only [logical, composition, encode, recover,
    PhyslibExt.QuantumInfo.Channels.ofKraus_map, Parameters.channel_map, kform,
    Fintype.sum_unique, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, family, eff,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Extension of a logical Kraus operator by the identity on the reference. -/
private def lifted (P : Parameters) (p : Key × Mask) : Matrix (R × L) (R × L) ℂ :=
  (1 : Matrix R R ℂ) ⊗ₖ family P p

private lemma reference_map (P : Parameters) :
    ((CPTPMap.id (dIn := R)) ⊗ᶜᵖ logical P).map =
      MatrixMap.of_kraus (lifted (R := R) P) (lifted P) := by
  change (CPTPMap.id.map.kron (logical P).map) = _
  have hi :
    (CPTPMap.id (dIn := R)).map =
      MatrixMap.of_kraus (fun _ : Unit ↦ (1 : Matrix R R ℂ))
        (fun _ : Unit ↦ (1 : Matrix R R ℂ)) :=
    by apply LinearMap.ext; intro X; rw [kform, CPTPMap.id_map]; simp
  rw [hi, logical_map, MatrixMap.kron_of_kraus]; apply LinearMap.ext; intro X
  rw [kform, kform]; simp [Fintype.sum_prod_type, lifted]

/-- **Fidelity with a purified logical input.** For any normalized joint ket $|\Psi\rangle$
on a finite reference and a logical qubit, apply a logical channel $\Lambda$ only on
the qubit. Return the squared fidelity with the original pure state, namely the Born overlap
$\langle\Psi|(I\otimes\Lambda)(|\Psi\rangle\langle\Psi|)|\Psi\rangle$. For a logical
density matrix purified by this ket it is the entanglement fidelity.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (19)–(20), p. 3](https://arxiv.org/pdf/quant-ph/9704002v1#page=3).
The authors use worst logical-input overlap; this reference-entangled fidelity is defined here. -/
def referenceFidelity (Λ : CPTPMap (Fin 2) (Fin 2)) (v : Ket (R × Fin 2)) : ℝ :=
  (star v.vec ⬝ᵥ (((CPTPMap.id (dIn := R) ⊗ᶜᵖ Λ).map (MState.pure v).m)
    *ᵥ v.vec)).re

/-- Joint overlap for the completed encoding, damping and recovery chain. -/
private def overlap (v : Ket (R × L)) (P : Parameters) : ℝ := referenceFidelity (logical P) v

/-- Expectation of an extended logical operator in a normalized joint ket. -/
private def expectation (v : Ket (R × L)) (A : Matrix L L ℂ) : ℂ :=
  star v.vec ⬝ᵥ (((1 : Matrix R R ℂ) ⊗ₖ A) *ᵥ v.vec)

private lemma conj_pure {D : Type*} [Fintype D] [DecidableEq D] (v : Ket D)
    (A : Matrix D D ℂ) :
    (star v.vec ⬝ᵥ ((A * (MState.pure v).m * Aᴴ) *ᵥ v.vec)).re =
      ‖star v.vec ⬝ᵥ (A *ᵥ v.vec)‖ ^ 2 := by
  change (star v.vec ⬝ᵥ ((A * Matrix.vecMulVec v.vec (star v.vec) * Aᴴ) *ᵥ v.vec)).re = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star,
    Matrix.vecMulVec_mulVec, dotProduct_smul]
  have h : star (star v.vec ⬝ᵥ (A *ᵥ v.vec)) = star (A *ᵥ v.vec) ⬝ᵥ v.vec := by
    rw [star_dotProduct, star_star]
  rw [← h]
  change ((star v.vec ⬝ᵥ (A *ᵥ v.vec)) * conj (star v.vec ⬝ᵥ (A *ᵥ v.vec))).re = _
  rw [Complex.mul_conj', ← Complex.ofReal_pow]; rfl

private lemma score (v : Ket (R × L)) (P : Parameters) :
    overlap v P = ∑ p : Key × Mask, ‖expectation v (family P p)‖ ^ 2 := by
  unfold overlap referenceFidelity
  rw [reference_map, kform, Matrix.sum_mulVec, dotProduct_sum]; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ ↦ conj_pure v (lifted P p)

private lemma positive_diag (v : Ket (R × L)) (d : L → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hd : ∀ l, m ≤ d l) :
    m ^ 2 ≤ ‖expectation v (Matrix.diagonal fun i ↦ (d i : ℂ))‖ ^ 2 := by
  have form :
    expectation v (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      ∑ k : R × L, (d k.2 : ℂ) * ((‖v k‖ ^ 2 : ℝ) : ℂ) :=
    by
    unfold expectation; rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, one_mul]
    apply Finset.sum_congr rfl; intro i _; change conj (v i) * (↑(d i.2) * v i) = _
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hl : m ≤ ∑ k : R × L, d k.2 * ‖v k‖ ^ 2 := by
    calc
      m = ∑ k : R × L, m * ‖v k‖ ^ 2 := by
        rw [← Finset.mul_sum, show ∑ k, ‖v k‖ ^ 2 = 1 from v.normalized', mul_one]
      _ ≤ _ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hd k.2) (sq_nonneg _)
  rw [form,
    show
      (∑ k : R × L, (d k.2 : ℂ) * ((‖v k‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ k : R × L, d k.2 * ‖v k‖ ^ 2 : ℝ) : ℂ)
      by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm.trans hl)]
  gcongr

/-- Injection of the five retained matched branches into the complete Kraus family. -/
private def selected : Fin 5 → Key × Mask :=
  Fin.cases (0, 0) fun j ↦ (key j, singleMask j)

private lemma selected_inj : Function.Injective selected := by
  have hv (i : Fin 5) : (selected i).1.val = i.val := by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  intro i j h; apply Fin.ext; rw [← hv i, ← hv j, h]

private lemma select_le (f : Key × Mask → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ i : Fin 5, f (selected i) ≤ ∑ p, f p := by
  let e : Fin 5 ↪ Key × Mask := ⟨selected, selected_inj⟩
  calc
    ∑ i : Fin 5, f (selected i) = ∑ p ∈ univ.map e, f p := (Finset.sum_map univ e f).symm
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ ↦ hf p)

private lemma bound (v : Ket (R × L)) (γ : ℝ) (hg : γ ∈ Set.Icc 0 1) :
    (1 - γ) ^ 2 + 2 * γ * (1 - γ) ^ 3 ≤ overlap v (model γ hg) := by
  let q := 1 - γ; let A := c * Real.sqrt γ * Real.sqrt q
  let f := fun p : Key × Mask ↦ ‖expectation v (family (model γ hg) p)‖ ^ 2
  have hq : 0 ≤ q := sub_nonneg.mpr hg.2; have cq : 0 ≤ A := by dsimp [A, c]; positivity
  have h0 : q ^ 2 ≤ f (0, 0) := by
    change _ ≤ ‖expectation v (eff (model γ hg) 0 0)‖ ^ 2
    rw [noEff]; apply positive_diag v (![((1 + q ^ 2) / 2 : ℝ), q]) q hq; intro i
    fin_cases i <;> simp; nlinarith [sq_nonneg (1 - q)]
  have h1 (u : Fin 4) : (A * q) ^ 2 ≤ f (key u, singleMask u) := by
    change _ ≤ ‖expectation v (eff (model γ hg) (key u) (singleMask u))‖ ^ 2; rw [oneEff]
    apply positive_diag v (![A * q, A]) _ (mul_nonneg cq hq); intro i
    fin_cases i <;> simp; nlinarith [mul_nonneg cq hg.1]
  have hs := select_le f fun p ↦ sq_nonneg _; rw [Fin.sum_univ_succ] at hs
  have hsum := Finset.sum_le_sum (s := univ) fun (u : Fin 4) _ ↦ h1 u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have h5 : q ^ 2 + 4 * (A * q) ^ 2 ≤ ∑ p, f p := (add_le_add h0 hsum).trans hs
  have eq : 4 * (A * q) ^ 2 = 2 * γ * q ^ 3 := by
    have cSq : c ^ 2 = 1 / 2 := by simpa [pow_two] using c2
    simp only [A, mul_pow, cSq, Real.sq_sqrt hq, Real.sq_sqrt hg.1]; ring
  rw [score]; change q ^ 2 + 2 * γ * q ^ 3 ≤ _; rw [← eq]; exact h5

/-! ## D. Fidelity guarantee -/

/-- **Independent four-site damping followed by decoding.** Encode one logical qubit, apply
ordinary amplitude damping with probability $\gamma$ at each physical site, and decode without
postselecting a syndrome. This takes the excitation parameter of the generalized damping channel
to be zero. The resulting channel acts on logical qubits, not on four-qubit blocks.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (5)–(9), p. 2](https://arxiv.org/pdf/quant-ph/9704002v1#page=2).
The code and noise model are from the paper; the fixed decoder used in this composition is
defined here. -/
def recoveredChannel (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) : CPTPMap (Fin 2) (Fin 2) :=
  recover ∘ₘ ((Parameters.mk γ 0 hγ (by simp)).channel 4 ∘ₘ encode)

/-- **Matched no-loss logical operator.** Let $q=1-\gamma$. Following the physical no-jump
Kraus operator by the code syndrome of the fixed decoder gives the logical diagonal
$\operatorname{diag}((1+q^2)/2,q)$. For nonzero damping this is not a scalar multiple of the
identity. Its smaller diagonal entry is $q$.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (5)–(9), p. 2](https://arxiv.org/pdf/quant-ph/9704002v1#page=2).
The encoded no-loss image is in (9); this compressed operator for the fixed decoder is proved here.
-/
theorem matched_no_loss (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) :
    recoveryKraus 0 * (Parameters.mk γ 0 hγ (by simp)).tensorKraus (0 : Fin 4 → Fin 4) *
      encodingMatrix = Matrix.diagonal fun i : Fin 2 ↦
      ((![((1 + (1 - γ) ^ 2) / 2 : ℝ), 1 - γ] i : ℝ) : ℂ) := by
  exact noEff γ hγ

/-- **Matched single-loss logical operator.** If the only jump is at site $j$, pair it with
syndrome $j+1$ of the fixed decoder. The resulting logical matrix is
$\sqrt{\gamma q/2}\operatorname{diag}(q,1)$, where $q=1-\gamma$. For $0<\gamma<1$ the
amplitudes on the two logical states differ, so its fidelity contribution need not be its
branch probability.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (14)–(18), p. 3](https://arxiv.org/pdf/quant-ph/9704002v1#page=3).
Equation (16) exhibits the distorted logical components. The matched matrix for each of the four
sites with the fixed decoder is proved here. -/
theorem matched_single_loss (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) (j : Fin 4) :
    let q := 1 - γ
    let A := (Real.sqrt 2)⁻¹ * Real.sqrt γ * Real.sqrt q
    recoveryKraus ⟨j.val + 1, by omega⟩ * (Parameters.mk γ 0 hγ (by simp)).tensorKraus
      (fun i : Fin 4 ↦ if i = j then (1 : Fin 4) else 0) * encodingMatrix =
      Matrix.diagonal fun i : Fin 2 ↦ ((![A * q, A] i : ℝ) : ℂ) := by
  exact oneEff γ hγ j

/-- **Four-qubit fidelity bound under independent amplitude damping.** For every
$0\le\gamma\le1$ and every purified input, write $q=1-\gamma$. Encoding, independent damping
and the fixed trace-preserving recovery give squared fidelity at least
$q^2+2\gamma q^3\ge1-5\gamma^2$ with the original reference–logical ket. Neither a product
input nor conditioning on the outcome of the decoder is required. This is a lower bound, not
the exact fidelity of this recovery or a claim that it optimizes recovery.

Source: D. W. Leung, M. A. Nielsen, I. L. Chuang and Y. Yamamoto, *Approximate quantum error
correction can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573,
[DOI](https://doi.org/10.1103/PhysRevA.56.2567), read in
[arXiv:quant-ph/9704002v1, (19)–(20), p. 3](https://arxiv.org/pdf/quant-ph/9704002v1#page=3).
The paper gives the finite expression in (19) and its expansion (20) for its circuit and worst
logical-input overlap. The bound for this fixed decoder and arbitrary reference entanglement
is proved here. -/
theorem fidelity_bound (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) (v : Ket (R × Fin 2)) :
    (1 - γ) ^ 2 + 2 * γ * (1 - γ) ^ 3 ≤ referenceFidelity (recoveredChannel γ hγ) v ∧
      1 - 5 * γ ^ 2 ≤ (1 - γ) ^ 2 + 2 * γ * (1 - γ) ^ 3 := by
  have eqn : recoveredChannel γ hγ = logical (model γ hγ) := rfl
  constructor
  · rw [eqn]
    exact bound v γ hγ
  · nlinarith [mul_nonneg (pow_nonneg hγ.1 3) (show 0 ≤ 3 - γ by linarith [hγ.2])]

end FourQubitDamping
