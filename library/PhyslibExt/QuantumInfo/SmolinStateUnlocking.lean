/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Pairwise cuts and unlocking of Smolin's four-qubit state

The equal mixture of matched Bell projectors is separable across every two-versus-two cut.
When two parties perform a joint Bell measurement, the others can recover a singlet with certainty.

## i. Overview

Number the Bell states $0,1,2,3$ in the order $\Phi^+,\Phi^-,\Psi^+,\Psi^-$. With the
four parties ordered as $AB:CD$, write $P_i$ for a Bell projector. The mixed state is
$\rho=\tfrac14\sum_i P_i\otimes P_i$. Its Pauli expansion is
$(I+X^{\otimes4}+Y^{\otimes4}+Z^{\otimes4})/16$. Permuting the parties therefore leaves it
unchanged. Separability across all three balanced bipartitions does not mean separability
across every cut: transposing any single qubit gives a matrix with eigenvalue $-1/8$.

For any ordered choice of a pair of parties and its complement, measure the first pair in the
Bell basis. Each outcome occurs with probability $1 / 4$. After tracing out that pair and dividing
by its outcome probability, the remaining two qubits are in the Bell state with the observed
label. A Pauli on just one remaining qubit converts it to $\Psi^-$, regardless of the global
phase of the post-correction ket. These are single-copy statements about this state and these
operations, not a formalization of asymptotic distillation or the general LOCC no-go theorem.

## ii. Key results

* `SmolinUnlocking.density_formula` gives the Bell mixture and the Pauli expansion.
* `SmolinUnlocking.balanced_cuts` proves permutation invariance and separability for any
  ordered pairing of the four parties.
* `SmolinUnlocking.negative_single_cut` gives a negative eigenpair on every single-party cut.
* `SmolinUnlocking.unlock_pair` gives the outcome probability, normalized conditional
  Bell state and deterministic local correction for every joined pair.

## iii. Table of contents

* A. Bell states and the matched mixture
* B. Permutation symmetry and the two kinds of bipartition
* C. Conditional Bell readout and recovery

## iv. References

J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001), 032306,
[DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6](https://arxiv.org/pdf/quant-ph/0001001v6), (2)–(4), pp. 1–2,
(5)–(7) and the cut argument, p. 2, and the any-pair measurement discussion, p. 3. The
Pauli expansion and the explicit $-1/8$ partial-transpose eigenpair are proved here.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex Ensemble
open scoped Matrix Kronecker ComplexOrder PauliMatrix

namespace SmolinUnlocking

/-! ## A. Bell states and the matched mixture -/

/-- One-qubit computational labels. -/
private abbrev Q :=
  Fin 2

/-- Four Bell labels, also used for the four site positions. -/
private abbrev L :=
  Fin 4

/-- The two-qubit computational basis. -/
private abbrev P :=
  Q × Q

/-- Four-qubit labels in source-pair order. -/
private abbrev K :=
  P × P

/-- Square complex matrices on a finite basis. -/
private abbrev M (d : Type*) :=
  Matrix d d ℂ

/-- Unnormalized Bell coefficients in the computational basis. -/
private def raw (i : L) (p : P) : ℂ :=
  ![!![1, 0; 0, 1], !![1, 0; 0, -1], !![0, 1; 1, 0], !![0, 1; -1, 0]] i p.1 p.2

/-- **The four Bell kets in Smolin's mixture.** Labels $0,1,2,3$ stand for $\Phi^+,\Phi^-$,
$\Psi^+,\Psi^-$, respectively. In each case the two nonzero basis amplitudes have magnitude
$1/\sqrt2$. The antisymmetric last ket is the singlet used as the corrected output.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
with the computational Bell expansions in (6), p. 2. -/
def bellKet (i : Fin 4) : Ket (Fin 2 × Fin 2) where
  vec p := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    ![!![1, 0; 0, 1], !![1, 0; 0, -1], !![0, 1; 1, 0], !![0, 1; -1, 0]] i p.1 p.2
  normalized' := by
    change ∑ p : P, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * raw i p‖ ^ 2 = 1
    fin_cases i <;> norm_num [raw, Fintype.sum_prod_type, Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

/-- Density state of one Bell label. -/
private def B (i : L) :=
  MState.pure (bellKet i)

/-- Underlying rank-one Bell projector. -/
private def proj (i : L) : M P :=
  (B i).m

private lemma entry (i : L) (x y : P) :
    proj i x y = (1 / 2 : ℂ) * raw i x * star (raw i y) := by
  unfold proj B; rw [MState.pure_apply]; change (_ * raw i x) * star (_ * raw i y) = _
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast
  have h : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linear_combination raw i x * ((starRingEnd ℂ) (raw i y)) * h

private lemma orth (i j : L) : proj i * proj j = if i = j then proj i else 0 := by
  have eq (v : L) : proj v = (1 / 2 : ℂ) • Matrix.vecMulVec (raw v) (star (raw v)) := by
    ext x y; rw [entry]; simp [Matrix.vecMulVec_apply, mul_assoc]
  have dot : star (raw i) ⬝ᵥ raw j = if i = j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [raw, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def]
  rw [eq i, eq j, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, dot]
  by_cases h : i = j
  · subst j; simp [smul_smul]
  · simp only [ite_eq_right h, zero_smul]; ext a b; simp

private lemma complete : ∑ i : L, proj i = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.sum_apply, Fin.sum_univ_succ, entry, raw, Matrix.one_apply,
      Complex.star_def]

/-- Uniform distribution on the four labels. -/
private def weight : ProbDistribution L :=
  ProbDistribution.mk' (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num) (by norm_num [L])

/-- Ensemble preparing the same label on both pairs. -/
private def en : MEnsemble K L :=
  ⟨fun i ↦ (B i) ⊗ᴹ (B i), weight⟩

/-- **The four-party Smolin state.** Group the four qubits as two ordered pairs. Sample a Bell
label uniformly and prepare that same Bell projector on each pair. Each single pair by itself
has an unknown label; the correlations are between the two labels.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
with the computational Bell expansions in (6), p. 2. -/
def fourPartyState : MState ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  Ensemble.mix (⟨fun i : Fin 4 ↦ MState.pure (bellKet i) ⊗ᴹ MState.pure (bellKet i),
    ProbDistribution.mk' (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num) (by norm_num)⟩ :
    MEnsemble ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 4))

private lemma mixture : fourPartyState.m = ∑ i : L, (1 / 4 : ℝ) • (proj i ⊗ₖ proj i) := by
  exact mix_of en

-- The four matched state pairs really give four distinct elements of the finite
-- set indexing the separability decomposition.
private lemma pairInj : Function.Injective (fun i : L ↦ (B i, B i)) := by
  intro i j he
  by_contra hij; have eq : proj i = proj j := congrArg MState.m (congrArg Prod.fst he)
  have h := orth i j; rw [ite_eq_right hij, eq, orth, ite_eq_left rfl] at h
  have tr := congrArg Matrix.trace h; change (B j).m.trace = (0 : M P).trace at tr
  simp at tr

private lemma sep : fourPartyState.IsSeparable := by
  classical
  let f := fun i : L ↦ (B i, B i); let E := Equiv.ofInjective f pairInj
  let s := univ.image f
  have eqset : (s : Set (MState P × MState P)) = Set.range f := by simp [s]
  let e : L ≃ s := E.trans (Equiv.subtypeEquivRight (fun x ↦ Set.ext_iff.mp eqset.symm x))
  let w : ProbDistribution s :=
    ProbDistribution.mk' (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num)
      (by rw [← Equiv.sum_comp e (fun _ ↦ (1 / 4 : ℝ))]; norm_num [L])
  refine ⟨s, w, ?_⟩; rw [← Equiv.sum_comp e]
  change fourPartyState.M = ∑ i : L, (1 / 4 : ℝ) • ((B i).M.kronecker (B i).M)
  rfl

/-! ## B. Permutation symmetry and the two kinds of bipartition -/

/-- Read the four bits from a pair-of-pairs label. -/
private def letters (x : K) (k : L) : Q :=
  ![x.1.1, x.1.2, x.2.1, x.2.2] k

/-- Group four ordered bits as two pairs. -/
private def block (f : L → Q) : K :=
  ((f 0, f 1), (f 2, f 3))

private lemma lookup (f : L → Q) (i : L) : letters (block f) i = f i := by
  fin_cases i <;> rfl

private lemma pack (x : K) : block (letters x) = x :=
  rfl

/-- **Ordering the four sites into two pairs.** For an ordered four-bit basis word $x$ and a
permutation $\pi$ of the positions $0,1,2,3$, return the paired word whose successive entries
are $x_{\pi(0)},x_{\pi(1)},x_{\pi(2)},x_{\pi(3)}$. Using this equivalence with state relabeling
ranges over all ordered choices of the joined pair and the remote pair.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (5)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0001001v6#page=2),
and the party-interchange discussion on p. 3.
This computational-basis regrouping is defined here. -/
def partyOrder (π : Equiv.Perm (Fin 4)) : Equiv.Perm ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  let f := fun (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (k : Fin 4) ↦
    ![p.1.1, p.1.2, p.2.1, p.2.2] k
  { toFun := fun x ↦ ((f x (π 0), f x (π 1)), (f x (π 2), f x (π 3)))
    invFun := fun x ↦ ((f x (π.symm 0), f x (π.symm 1)), (f x (π.symm 2), f x (π.symm 3)))
    left_inv x := by
      change block (letters (block (letters x ∘ π)) ∘ π.symm) = x
      rw [show letters (block (letters x ∘ π)) = letters x ∘ π from funext (lookup _)]
      simp [Function.comp_assoc, pack]
    right_inv x := by
      change block (letters (block (letters x ∘ π.symm)) ∘ π) = x
      rw [show letters (block (letters x ∘ π.symm)) = letters x ∘ π.symm from funext (lookup _)]
      simp [Function.comp_assoc, pack] }

/-- Entrywise product giving the fourth tensor power of a qubit operator. -/
private def four (A : M Q) : M K :=
  .of fun i j ↦ ∏ k : L, A (letters i k) (letters j k)

private lemma four_kron (A : M Q) : four A = (A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A) := by
  ext i j
  simp [four, letters, Fin.prod_univ_succ, mul_assoc]

/-- Two-qubit bit-flip parity. -/
private def X2 :=
  σ1 ⊗ₖ σ1

/-- Two-qubit Pauli $YY$ observable. -/
private def Y2 :=
  σ2 ⊗ₖ σ2

/-- Two-qubit computational sign parity. -/
private def Z2 :=
  σ3 ⊗ₖ σ3

/-- Eigenvalue of $X \otimes X$ for each Bell label. -/
private def xSign (i : L) : ℂ :=
  ![1, -1, 1, -1] i

/-- Eigenvalue of $Z \otimes Z$ for each Bell label. -/
private def zSign (i : L) : ℂ :=
  ![1, 1, -1, -1] i

private lemma bellExpand (i : L) :
    proj i =
      (1 / 4 : ℂ) •
        ((1 : M P) + xSign i • X2 + (-xSign i * zSign i) • Y2 + zSign i • Z2) :=
  by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [entry, raw, xSign, zSign, X2, Y2, Z2, PauliMatrix.pauliMatrix,
      Matrix.one_apply, Complex.star_def]

private lemma expansion : fourPartyState.m = (1 / 16 : ℂ) • (1 + four σ1 + four σ2 + four σ3) := by
  rw [mixture]; ext a b
  have hid : (1 : M K) a b = (1 : M P) a.1 b.1 * (1 : M P) a.2 b.2 := by
    rw [← Matrix.kroneckerMap_apply (f := fun x y : ℂ ↦ x * y)]
    rw [Matrix.one_kronecker_one]
  simp [Matrix.sum_apply, Fin.sum_univ_succ, bellExpand, xSign, zSign, four_kron,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, X2, Y2, Z2,
    Matrix.kroneckerMap_apply, hid]
  ring

private lemma four1 : four (1 : M Q) = 1 := by
  rw [four_kron, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private lemma sym4 (A : M Q) (π : Equiv.Perm L) (x y : K) :
    four A (partyOrder π x) (partyOrder π y) = four A x y := by
  unfold four
  change
    (∏ k : L, A (letters (block (letters x ∘ π)) k) (letters (block (letters y ∘ π)) k)) =
      _
  simp_rw [lookup]; exact Equiv.prod_comp π (fun k ↦ A (letters x k) (letters y k))

private lemma permstate (π : Equiv.Perm L) :
    fourPartyState.relabel (partyOrder π) = fourPartyState := by
  apply MState.ext_m; rw [MState.relabel_m, expansion, ← four1]; ext x y
  simp [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, sym4]; ring

/-- **Smolin density matrix in two forms.** Let $P_i$ be the projectors on the four Bell states
of a pair of qubits, in order $\Phi^+,\Phi^-,\Psi^+,\Psi^-$. Alice and Bob share a uniformly
random $P_i$ and Charlie and Dana share the same $P_i$. The resulting state equals
$(I+X^{\otimes4}+Y^{\otimes4}+Z^{\otimes4})/16$, with the usual Pauli matrices.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), p. 1](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
with the computational Bell expansions in (6), p. 2.
The matched Bell mixture is (2); its fourfold Pauli expansion is proved here. -/
theorem density_formula :
    fourPartyState.m = ∑ i : Fin 4, (1 / 4 : ℝ) •
      ((MState.pure (bellKet i)).m ⊗ₖ (MState.pure (bellKet i)).m) ∧
    fourPartyState.m = (1 / 16 : ℂ) • (1 + ((σ1 ⊗ₖ σ1) ⊗ₖ (σ1 ⊗ₖ σ1)) +
      ((σ2 ⊗ₖ σ2) ⊗ₖ (σ2 ⊗ₖ σ2)) + ((σ3 ⊗ₖ σ3) ⊗ₖ (σ3 ⊗ₖ σ3))) :=
  ⟨mixture, by rw [expansion]; simp only [four_kron]⟩

/-- **Separability for every two-pair regrouping.** Order the four sites by any permutation
and group the first two and the last two. In that coordinate order the state is unchanged and
is bipartite separable, a convex mixture of two-register product states. All three unordered
cuts $AB:CD$, $AC:BD$, $AD:BC$ are included; this separability is relative to each cut.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (5)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0001001v6#page=2),
and the party-interchange discussion on p. 3. -/
theorem balanced_cuts (π : Equiv.Perm (Fin 4)) :
    fourPartyState.relabel (partyOrder π) = fourPartyState ∧
      (fourPartyState.relabel (partyOrder π)).IsSeparable := by
  have he : fourPartyState.relabel (partyOrder π) = fourPartyState := permstate π
  exact ⟨he, he.symm ▸ sep⟩

/-- Replace the chosen site of the row word by the corresponding column bit. -/
private def swapBit (a : L) (x y : K) : K :=
  block (Function.update (letters x) a (letters y a))

/-- Single-site partial transpose in the computational basis. -/
private def pt (a : L) (A : M K) : M K :=
  .of fun x y ↦ A (swapBit a x y) (swapBit a y x)

private lemma signed4 (A : M Q) (t : ℂ) (ht : Aᵀ = t • A) (a : L) (x y : K) :
    four A (swapBit a x y) (swapBit a y x) = t * four A x y := by
  unfold four swapBit; change (∏ k : L, A (letters (block _) k) (letters (block _) k)) = _
  simp only [lookup]
  have e (k : L) :
    A (Function.update (letters x) a (letters y a) k)
        (Function.update (letters y) a (letters x a) k) =
      (if k = a then t else 1) * A (letters x k) (letters y k) := by
    by_cases h : k = a
    · subst k; simp only [Function.update_self, ite_true]; exact congrFun₂ ht _ _
    · simp [h]
  simp_rw [e]; rw [Finset.prod_mul_distrib]; simp

/-- Pauli expansion with the sign of the fourfold $Y$ term reversed. -/
private def negM : M K :=
  (1 / 16 : ℂ) • (1 + four σ1 - four σ2 + four σ3)

private lemma ptEq (a : L) : pt a fourPartyState.m = negM := by
  have h (k : Fin 3) :
    (PauliMatrix.pauliMatrix (Sum.inr k))ᵀ =
      (if k = 1 then (-1 : ℂ) else 1) • PauliMatrix.pauliMatrix (Sum.inr k) :=
    by
    ext i j
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [PauliMatrix.pauliMatrix, Matrix.transpose_apply]
  rw [expansion]; unfold negM; rw [← four1]; ext x y; unfold pt; rw [Matrix.of_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  rw [signed4 _ 1 (by simp) a, signed4 _ _ (h 0), signed4 _ _ (h 1), signed4 _ _ (h 2)]
  norm_num; ring

/-- The computational word $0001$. -/
private def lo : K :=
  ((0, 0), (0, 1))

/-- The computational word $1110$. -/
private def hi : K :=
  ((1, 1), (1, 0))

/-- Difference of the two complementary odd-weight words. -/
private def v : K → ℂ :=
  Pi.single lo 1 - Pi.single hi 1

private lemma vn : v ≠ 0 := by
  intro h; have h0 := congrFun h lo
  norm_num [v, lo, hi, Pi.single_apply] at h0

-- The odd-weight complementary words have Z-parity −1; the difference of the words
-- also has X-parity −1. The fourfold Y observable therefore has eigenvalue +1.
private lemma witness_signs : four σ1 *ᵥ v = -v ∧ four σ2 *ᵥ v = v ∧ four σ3 *ᵥ v = -v := by
  refine ⟨?_, ?_, ?_⟩ <;> funext ⟨⟨i, j⟩, k, l⟩ <;> unfold v <;>
    rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single] <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [lo, hi, four_kron, PauliMatrix.pauliMatrix, Pi.single_apply]

private lemma eigen : negM *ᵥ v = (-1 / 8 : ℂ) • v := by
  rw [negM, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, witness_signs.1, witness_signs.2.1, witness_signs.2.2]
  module

private lemma npos (a : L) : ¬(pt a fourPartyState.m).PosSemidef := by
  rw [ptEq]; intro h
  have hh := h.dotProduct_mulVec_nonneg v; rw [eigen] at hh
  norm_num [dotProduct, v, lo, hi, Pi.single_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.star_def, Complex.nonneg_iff] at hh
  linarith

/-- **Partial transpose of the Smolin density on a specified qubit.** In each computational
matrix entry interchange the row and column bits only at the chosen site. In particular this
operation is not complex conjugation of the whole density matrix.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (5)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0001001v6#page=2),
and the party-interchange discussion on p. 3.
This single-site matrix is defined here. -/
def singleCutMatrix (a : Fin 4) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  let swap := fun (x y : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ↦
    let f := Function.update ![x.1.1, x.1.2, x.2.1, x.2.2] a (![y.1.1, y.1.2, y.2.1, y.2.2] a)
    ((f 0, f 1), (f 2, f 3))
  Matrix.of fun x y ↦ fourPartyState.m (swap x y) (swap y x)

/-- **Negative partial transpose on each one-versus-three cut.** Transpose just the qubit at
site $a$ in the computational basis. The resulting matrix is
$(I+X^{\otimes4}-Y^{\otimes4}+Z^{\otimes4})/16$. The nonzero vector
$|0001\rangle-|1110\rangle$ is an eigenvector with eigenvalue $-1/8$ for every site $a$;
in particular none of the four single-party partial transposes is positive semidefinite.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (5)–(7), p. 2](https://arxiv.org/pdf/quant-ph/0001001v6#page=2),
and the party-interchange discussion on p. 3.
Smolin establishes entanglement across the single-party cut. The negative eigenpair and
single-site partial-transpose formula are proved here. -/
theorem negative_single_cut (a : Fin 4) :
    let T := singleCutMatrix a
    let w : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) → ℂ :=
      Pi.single ((0, 0), (0, 1)) 1 - Pi.single ((1, 1), (1, 0)) 1
    T = (1 / 16 : ℂ) • (1 + ((σ1 ⊗ₖ σ1) ⊗ₖ (σ1 ⊗ₖ σ1)) -
      ((σ2 ⊗ₖ σ2) ⊗ₖ (σ2 ⊗ₖ σ2)) + ((σ3 ⊗ₖ σ3) ⊗ₖ (σ3 ⊗ₖ σ3))) ∧
      w ≠ 0 ∧ T *ᵥ w = (-1 / 8 : ℂ) • w ∧ ¬T.PosSemidef := by
  refine ⟨?_, vn, ?_, npos a⟩
  · change pt a fourPartyState.m = _; rw [ptEq]; simp only [negM, four_kron]
  · change pt a fourPartyState.m *ᵥ v = _; rw [ptEq]; exact eigen

/-! ## C. Conditional Bell readout and recovery -/

/-- Apply the joined pair’s Bell projector to both sides of a joint matrix. -/
private def post (A : M K) (i : L) : M K :=
  (proj i ⊗ₖ (1 : M P)) * A * (proj i ⊗ₖ (1 : M P))ᴴ

/-- **Unnormalized branch of a joint Bell measurement.** Reorder the parties, put the first
two in the same laboratory, and apply their outcome projector $P_i$ on both sides of the
four-party density matrix. Its trace is the outcome probability. Tracing out the first pair
and dividing by this probability gives the conditional state of the other pair.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), pp. 1–2](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
and the any-pair unlocking statement on p. 3.
This branch matrix is defined here. -/
def bellBranch (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  let T := (MState.pure (bellKet i)).m ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  T * (fourPartyState.relabel (partyOrder π)).m * Tᴴ

private lemma branch (i : L) : post fourPartyState.m i = (1 / 4 : ℝ) • (proj i ⊗ₖ proj i) := by
  rw [post, mixture, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_kronecker,
    show (proj i)ᴴ = proj i from (B i).Hermitian.eq, Matrix.conjTranspose_one]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  have e (j : L) :
    (proj i * proj j * proj i) ⊗ₖ proj j = if j = i then proj i ⊗ₖ proj i else 0 := by
    by_cases he : j = i
    · subst j; simp [orth]
    · simp [he, Ne.symm he, orth]
  simp_rw [e]; simp [Finset.sum_ite_eq']

/-- Born probability as the trace of the selected joint branch. -/
private def prob (A : M K) (i : L) :=
  (post A i).trace.re

/-- Trace out the measured pair and divide by the branch probability. -/
private def cond (A : M K) (i : L) :=
  (prob A i)⁻¹ • (post A i).traceLeft

private lemma pr (i : L) : prob fourPartyState.m i = 1 / 4 := by
  rw [prob, branch, Matrix.trace_smul, Matrix.trace_kronecker]
  change (((1 / 4 : ℝ) : ℂ) * ((B i).m.trace * (B i).m.trace)).re = _; simp

private lemma co (i : L) : cond fourPartyState.m i = proj i := by
  rw [cond, pr, branch]; ext x y
  simp only [one_div, inv_inv, Matrix.traceLeft_smul, Matrix.smul_apply, real_smul,
    ofReal_inv, ofReal_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel_left₀]
  suffices (∑ k, proj i k k) * proj i x y = proj i x y by
    simpa only [Matrix.traceLeft, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Finset.sum_mul] using this
  change (B i).m.trace * _ = _; rw [MState.tr', one_mul]

/-- Pauli correction on one remote qubit, targeting the singlet. -/
private def correction (i : L) : M Q :=
  ![σ2, σ1, σ3, 1] i

private lemma correct (i : L) :
    let W := (1 : M Q) ⊗ₖ correction i
    Wᴴ * W = 1 ∧ W * proj i * Wᴴ = proj 3 := by
  dsimp only; constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    fin_cases i <;> simp [correction, PauliMatrix.pauliMatrix_selfAdjoint]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          norm_num [correction, Matrix.mul_apply, Matrix.conjTranspose_apply, entry, raw,
            PauliMatrix.pauliMatrix, Matrix.one_apply, Fintype.sum_prod_type,
            Fin.sum_univ_two, Complex.star_def] <;>
        ring_nf <;>
      norm_num

/-- **Unlocking by any joined pair.** Permute the parties and measure the first two in the Bell
basis. For each label $i$ the branch has probability $1 / 4$. Tracing out the measured pair and
dividing by this positive probability leaves the remote pair in $P_i$. Acting on the second
remote qubit with $Y,X,Z,I$ for $i=0,1,2,3$, respectively, converts this normalized density
state into the fixed singlet $\Psi^-$. Here $P_i$ is the projector for $\Phi^+,\Phi^-,\Psi^+,\Psi^-$
in that order. Every outcome succeeds after its label is reported.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), pp. 1–2](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
and the any-pair unlocking statement on p. 3.
The branch probability and normalized conditional matrix are proved here. -/
theorem unlock_pair (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    let S := bellBranch π i
    let p := S.trace.re
    let C := p⁻¹ • S.traceLeft
    let W := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ![σ2, σ1, σ3, 1] i
    p = 1 / 4 ∧ 0 < p ∧ C = (MState.pure (bellKet i)).m ∧
      Wᴴ * W = 1 ∧ W * C * Wᴴ = (MState.pure (bellKet 3)).m := by
  have h : bellBranch π i = post fourPartyState.m i := by
    unfold bellBranch; rw [balanced_cuts π |>.1]; rfl
  dsimp only; rw [h]
  change prob fourPartyState.m i = 1 / 4 ∧ 0 < prob fourPartyState.m i ∧
    cond fourPartyState.m i = proj i ∧ _
  exact ⟨pr i, (pr i).symm ▸ (by norm_num : (0 : ℝ) < 1 / 4), co i,
    (correct i).1, by change _ * cond fourPartyState.m i * _ = _; rw [co]; exact (correct i).2⟩

/-- **Complete Bell readout with deterministic recovery.** The four outcome projectors in the
joined laboratory sum to the identity and are orthogonal idempotents. For any ordering of the
parties the four branch probabilities sum to one. The normalized remote output in every
branch is locally corrected to the same singlet, so averaging the corrected states also gives
the singlet projector.

Source: J. A. Smolin, *Four-party unlockable bound entangled state*, Phys. Rev. A 63 (2001),
032306, [DOI](https://doi.org/10.1103/PhysRevA.63.032306), read in
[arXiv:quant-ph/0001001v6, (2)–(4), pp. 1–2](https://arxiv.org/pdf/quant-ph/0001001v6#page=1),
and the any-pair discussion on p. 3. The averaged corrected-state equality is proved here. -/
lemma deterministic_recovery (π : Equiv.Perm (Fin 4)) :
    let P := fun i ↦ (MState.pure (bellKet i)).m
    let S := bellBranch π
    let p := fun i ↦ (S i).trace.re
    let W := fun i : Fin 4 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ![σ2, σ1, σ3, 1] i
    (∑ i, P i) = 1 ∧ (∀ i j, P i * P j = if i = j then P i else 0) ∧
      (∑ i, p i) = 1 ∧
      (∑ i, p i • (W i * ((p i)⁻¹ • (S i).traceLeft) * (W i)ᴴ)) = P 3 := by
  dsimp only
  refine ⟨complete, orth, ?_, ?_⟩
  · simp_rw [fun i ↦ (unlock_pair π i).1]; norm_num
  · simp_rw [fun i ↦ (unlock_pair π i).2.2.2.2, fun i ↦ (unlock_pair π i).1]
    rw [← Finset.sum_smul]; norm_num

end SmolinUnlocking
