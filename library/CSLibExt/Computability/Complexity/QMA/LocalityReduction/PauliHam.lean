/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.GroundEnergy
public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement
public import CSLibExt.Computability.Complexity.QMA.Gadgets.Subdivision

import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis
import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Weighted Pauli strings as computable data

A Hamiltonian on $n$ qubits given as a finite sum $H = \sum_k c_k P_k$ of rational multiples of
Pauli strings. A Pauli string is a list of pairs $(q, \ell)$ of a qubit $q$ and a letter
$\ell \in \{X, Y, Z\}$, with the identity on the qubits it does not list. Such a list of
coefficients and strings is finite data, which the locality reduction transforms step by step.

The main definitions and results are:

* the operator of a string and of a Hamiltonian on the register indexed by maps
  $\{0, \dots, n - 1\} \to \mathbb{Z}/2$, and the matrix on $\{0, \dots, 2^n - 1\}$ given by the
  embedded Pauli strings of the repository; the two agree through the bit decomposition of basis
  indices;
* Hermiticity and the norm bound $\|H\| \le \sum_k |c_k|$;
* the minimum $\lambda(A)$ of $\operatorname{Re}\langle x, A x\rangle$ over unit vectors, its
  existence, invariance under relabeling of the basis, behavior under shifts, positive scaling
  and tensoring with an identity, and its agreement with the ground energy of the 2-local
  Hamiltonian problem;
* products of strings on disjoint qubits, and the splitting of a string on $n + m$ qubits into a
  tensor product of a string on the first $n$ and a string on the last $m$ qubits.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097, arXiv:quant-ph/0406180, Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open Cslib.Complexity.Classes.QuantumGates (qBit_eq_zero_of_le)

/-! ## Data -/

/-- **Pauli letter.** One of the three Pauli matrices $X$, $Y$, $Z$. -/
inductive PauliLetter
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

namespace PauliLetter

/-- **Bit-flip part of a letter.** $1$ for $X$ and $Y$, $0$ for $Z$, so that the letter is
$i^{xz} X^x Z^z$. -/
def xBit : PauliLetter → ZMod 2
  | X => 1
  | Y => 1
  | Z => 0

/-- **Phase-flip part of a letter.** $1$ for $Y$ and $Z$, $0$ for $X$. -/
def zBit : PauliLetter → ZMod 2
  | X => 0
  | Y => 1
  | Z => 1

end PauliLetter

/-- **Pauli string.** A list of pairs $(q, \ell)$ of a qubit $q$ and a letter $\ell$; the string
is the tensor product of the listed letters and the identity on the other qubits. -/
abbrev PauliString := List (ℕ × PauliLetter)

/-- **Pauli Hamiltonian.** A list of pairs $(c, s)$ of a rational coefficient and a Pauli string,
read as $\sum c\, s$. -/
abbrev PauliHam := List (ℚ × PauliString)

/-- **Valid string.** A string is valid on $n$ qubits when its qubits are distinct and below
$n$. -/
def StringValid (n : ℕ) (s : PauliString) : Prop :=
  (s.map Prod.fst).Nodup ∧ ∀ e ∈ s, e.1 < n

/-- **Valid Hamiltonian.** Every string is valid on $n$ qubits. -/
def Valid (n : ℕ) (H : PauliHam) : Prop :=
  ∀ t ∈ H, StringValid n t.2

/-- **Locality bound.** Every string of the Hamiltonian lists at most $k$ qubits. -/
def WeightLE (k : ℕ) (H : PauliHam) : Prop :=
  ∀ t ∈ H, t.2.length ≤ k

/-- **Coefficient norm.** $\sum_k |c_k|$ for $H = \sum_k c_k P_k$. -/
def normBound (H : PauliHam) : ℚ :=
  (H.map fun t => |t.1|).sum

/-- **Bit vector of a string.** For a map $f$ from letters to bits, the vector whose entry at
qubit $i < n$ is the sum of $f(\ell)$ over the entries $(i, \ell)$ of the string. -/
def letterVec (f : PauliLetter → ZMod 2) (n : ℕ) (s : PauliString) : Fin n → ZMod 2 :=
  fun i => (s.map fun e => if e.1 = i.val then f e.2 else 0).sum

/-- **Bit-flip vector of a string.** -/
abbrev xVec (n : ℕ) (s : PauliString) : Fin n → ZMod 2 := letterVec PauliLetter.xBit n s

/-- **Phase-flip vector of a string.** -/
abbrev zVec (n : ℕ) (s : PauliString) : Fin n → ZMod 2 := letterVec PauliLetter.zBit n s

/-- **Operator of a string.** The Pauli operator $i^{x \cdot z} X^x Z^z$ on the register of $n$
qubits, for the bit-flip vector $x$ and phase-flip vector $z$ of the string. For a valid string
it is the tensor product of its letters. -/
noncomputable def stringOp (n : ℕ) (s : PauliString) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  hermPauli (xVec n s) (zVec n s)

/-- **Operator of a Pauli Hamiltonian.** $\sum_k c_k P_k$ on the register of $n$ qubits. -/
noncomputable def toOp (n : ℕ) (H : PauliHam) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (H.map fun t => (((t.1 : ℝ)) : ℂ) • stringOp n t.2).sum

/-- **Matrix of a Pauli Hamiltonian.** $\sum_k c_k P_k$ as a $2^n \times 2^n$ matrix, each string
embedded at all $n$ qubits. -/
noncomputable def toMatrix (n : ℕ) (H : PauliHam) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (H.map fun t => (((t.1 : ℝ)) : ℂ) •
    pauliEmb n (fun i : Fin n => i.val) (xVec n t.2) (zVec n t.2)).sum

/-! ## Basic facts -/

theorem toOp_nil (n : ℕ) : toOp n [] = 0 := rfl

theorem toOp_cons (n : ℕ) (t : ℚ × PauliString) (H : PauliHam) :
    toOp n (t :: H) = (((t.1 : ℝ)) : ℂ) • stringOp n t.2 + toOp n H := by
  simp [toOp]

theorem toOp_append (n : ℕ) (H H' : PauliHam) : toOp n (H ++ H') = toOp n H + toOp n H' := by
  simp [toOp]

theorem normBound_cons (t : ℚ × PauliString) (H : PauliHam) :
    normBound (t :: H) = |t.1| + normBound H := by
  simp [normBound]

theorem normBound_append (H H' : PauliHam) :
    normBound (H ++ H') = normBound H + normBound H' := by
  simp [normBound]

theorem normBound_nonneg (H : PauliHam) : 0 ≤ normBound H := by
  induction H with
  | nil => simp [normBound]
  | cons t H ih => rw [normBound_cons]; positivity

theorem normBound_flatMap {α : Type*} (L : List α) (g : α → PauliHam) :
    normBound (L.flatMap g) = (L.map fun a => normBound (g a)).sum := by
  induction L with
  | nil => simp [normBound]
  | cons a L ih => rw [List.flatMap_cons, normBound_append, ih, List.map_cons, List.sum_cons]

theorem abs_le_normBound {H : PauliHam} {t : ℚ × PauliString} (ht : t ∈ H) :
    |t.1| ≤ normBound H := by
  induction H with
  | nil => simp at ht
  | cons t' H ih =>
    rw [normBound_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · linarith [normBound_nonneg H]
    · linarith [ih h, abs_nonneg t'.1]

theorem toMatrix_append (n : ℕ) (H H' : PauliHam) :
    toMatrix n (H ++ H') = toMatrix n H + toMatrix n H' := by
  simp [toMatrix]

theorem toMatrix_flatMap {α : Type*} (n : ℕ) (L : List α) (g : α → PauliHam) :
    toMatrix n (L.flatMap g) = (L.map fun a => toMatrix n (g a)).sum := by
  induction L with
  | nil => simp [toMatrix]
  | cons a L ih => rw [List.flatMap_cons, toMatrix_append, ih, List.map_cons, List.sum_cons]

/-- **The identity Pauli string.** -/
theorem hermPauli_zero_zero' {k : ℕ} : hermPauli (0 : Fin k → ZMod 2) 0 = 1 := by
  unfold hermPauli
  ext x y
  simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, Finset.sum_const_zero, pow_zero, one_smul,
    pauliXZ_apply, add_zero, zero_dotProduct]
  by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

theorem stringOp_nil (n : ℕ) : stringOp n [] = 1 := by
  have h0 : ∀ f : PauliLetter → ZMod 2, letterVec f n [] = 0 := fun f => by
    funext i; simp [letterVec]
  rw [stringOp, xVec, zVec, h0, h0, hermPauli_zero_zero']

theorem stringOp_isHermitian (n : ℕ) (s : PauliString) : (stringOp n s).IsHermitian :=
  hermPauli_isHermitian _ _

theorem stringOp_mul_self (n : ℕ) (s : PauliString) : stringOp n s * stringOp n s = 1 :=
  hermPauli_mul_self _ _

theorem norm_stringOp_le (n : ℕ) (s : PauliString) : ‖stringOp n s‖ ≤ 1 :=
  SubdivisionGadget.norm_le_one_of_isHermitian_of_mul_self_eq_one (stringOp_isHermitian n s)
    (stringOp_mul_self n s)

-- A real multiple of a Hermitian matrix is Hermitian.
theorem isHermitian_real_smul {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem toOp_isHermitian (n : ℕ) (H : PauliHam) : (toOp n H).IsHermitian := by
  induction H with
  | nil => exact isHermitian_zero
  | cons t H ih =>
    rw [toOp_cons]
    exact (isHermitian_real_smul (stringOp_isHermitian n t.2) _).add ih

/-- **Norm bound.** $\|\sum_k c_k P_k\| \le \sum_k |c_k|$. -/
theorem norm_toOp_le (n : ℕ) (H : PauliHam) : ‖toOp n H‖ ≤ (normBound H : ℝ) := by
  induction H with
  | nil => simp [toOp_nil, normBound]
  | cons t H ih =>
    rw [toOp_cons, normBound_cons, Rat.cast_add, Rat.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |(t.1 : ℝ)| * ‖stringOp n t.2‖ ≤ |(t.1 : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left (norm_stringOp_le n t.2) (abs_nonneg _)
      _ = |(t.1 : ℝ)| := mul_one _

/-! ## The register of basis indices -/

/-- **Bits of a basis index.** The bits $s_0, \dots, s_{n-1}$ of $s < 2^n$. -/
def regBits (n : ℕ) (s : Fin (2 ^ n)) : Fin n → ZMod 2 :=
  localBits (fun i : Fin n => i.val) s.val

theorem regBits_injective (n : ℕ) : Function.Injective (regBits n) := by
  intro s t h
  apply QuantumGates.fin_eq_of_qBit_eq
  intro k hk
  have h1 := congrArg ZMod.val (congrFun h ⟨k, hk⟩)
  simp only [regBits, localBits] at h1
  rw [ZMod.val_cast_of_lt (qBit k s.val).isLt, ZMod.val_cast_of_lt (qBit k t.val).isLt] at h1
  exact Fin.ext h1

/-- **Basis indices as bit strings.** The bijection between $\{0, \dots, 2^n - 1\}$ and maps
$\{0, \dots, n - 1\} \to \mathbb{Z}/2$ given by the binary digits. -/
noncomputable def regEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  Equiv.ofBijective (regBits n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨regBits_injective n, by simp [ZMod.card]⟩)

theorem regEquiv_apply (n : ℕ) (s : Fin (2 ^ n)) : regEquiv n s = regBits n s := rfl

/-- **Embedding at all qubits is relabeling.** An operator on the register of $n$ qubits embedded
at the qubits $0, \dots, n - 1$ is the same operator with basis indices read as bit strings. -/
theorem embedLocal_val_eq_submatrix (n : ℕ) (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    embedLocal n (fun i : Fin n => i.val) A = A.submatrix (regEquiv n) (regEquiv n) := by
  ext s t
  simp only [embedLocal, submatrix_apply]
  rw [ite_eq_left]
  · rfl
  · intro q hq
    have hqn : n ≤ q := by
      by_contra h
      exact hq ⟨q, by omega⟩ rfl
    rw [qBit_eq_zero_of_le s hqn, qBit_eq_zero_of_le t hqn]

/-- **The matrix is the relabeled operator.** -/
theorem toMatrix_eq_submatrix (n : ℕ) (H : PauliHam) :
    toMatrix n H = (toOp n H).submatrix (regEquiv n) (regEquiv n) := by
  induction H with
  | nil => simp [toMatrix, toOp]
  | cons t H ih =>
    have e : toMatrix n (t :: H) = (((t.1 : ℝ)) : ℂ) •
        pauliEmb n (fun i : Fin n => i.val) (xVec n t.2) (zVec n t.2) + toMatrix n H := by
      simp [toMatrix]
    rw [e, ih, toOp_cons, submatrix_add, submatrix_smul, pauliEmb,
      embedLocal_val_eq_submatrix]
    rfl

theorem toMatrix_isHermitian (n : ℕ) (H : PauliHam) : (toMatrix n H).IsHermitian := by
  rw [toMatrix_eq_submatrix]
  exact (toOp_isHermitian n H).submatrix _

/-! ## Minimum energy -/

section Energy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Energies of an operator.** The set of values $\operatorname{Re}\langle x, A x\rangle$ over
unit vectors $x$. -/
def energySet (A : Matrix ι ι ℂ) : Set ℝ :=
  {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ (A *ᵥ x)).re = r}

/-- **Minimum energy.** $\lambda(A) = \inf_{\|x\| = 1} \operatorname{Re}\langle x, A x\rangle$;
for Hermitian $A$ it is the smallest eigenvalue. -/
noncomputable def lamMin (A : Matrix ι ι ℂ) : ℝ := sInf (energySet A)

-- The squared norm as a sum of squared moduli.
theorem re_star_dotProduct_self (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **The minimum energy is attained.** On a nonempty finite index type some unit vector
minimizes $\operatorname{Re}\langle x, A x\rangle$; the unit sphere is compact. -/
theorem exists_isLeast_energySet [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ l, IsLeast (energySet A) l := by
  classical
  set S : Set (ι → ℂ) := {x | (star x ⬝ᵥ x).re = 1} with hSdef
  have hcont1 : Continuous fun x : ι → ℂ => (star x ⬝ᵥ x).re := by
    simp only [dotProduct, Pi.star_apply]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).star).mul (continuous_apply i))
  have hcont2 : Continuous fun x : ι → ℂ => (star x ⬝ᵥ (A *ᵥ x)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).star).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)))
  have hclosed : IsClosed S := isClosed_eq hcont1 continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hx' : ∑ j, ‖x j‖ ^ 2 = 1 := by rw [← re_star_dotProduct_self]; exact hx
    have hle : ‖x i‖ ^ 2 ≤ 1 := by
      rw [← hx']
      exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : S.Nonempty := by
    refine ⟨Pi.single (Classical.arbitrary ι) 1, ?_⟩
    simp only [hSdef, Set.mem_ofPred_eq, re_star_dotProduct_self]
    rw [Finset.sum_eq_single (Classical.arbitrary ι)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨x, hx, hmin⟩ := hcpt.exists_isMinOn hne hcont2.continuousOn
  exact ⟨_, ⟨x, hx, rfl⟩, by rintro r ⟨y, hy, rfl⟩; exact hmin hy⟩

theorem isLeast_lamMin [Nonempty ι] (A : Matrix ι ι ℂ) : IsLeast (energySet A) (lamMin A) := by
  obtain ⟨l, hl⟩ := exists_isLeast_energySet A
  rw [lamMin, hl.csInf_eq]
  exact hl

theorem lamMin_eq_of_isLeast {A : Matrix ι ι ℂ} {l : ℝ} (h : IsLeast (energySet A) l) :
    lamMin A = l :=
  h.csInf_eq

-- The quadratic form after relabeling the basis.
private theorem star_dotProduct_submatrix_mulVec (A : Matrix ι ι ℂ) (e : κ ≃ ι) (x : κ → ℂ) :
    star x ⬝ᵥ (A.submatrix e e *ᵥ x) = star (x ∘ e.symm) ⬝ᵥ (A *ᵥ (x ∘ e.symm)) := by
  simp only [dotProduct, mulVec, submatrix_apply, Pi.star_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun k => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun k' => by simp

private theorem star_dotProduct_comp (e : κ ≃ ι) (x : κ → ℂ) :
    star x ⬝ᵥ x = star (x ∘ e.symm) ⬝ᵥ (x ∘ e.symm) := by
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun k => by simp

/-- **Relabeling the basis keeps the energies.** -/
theorem energySet_submatrix (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    energySet (A.submatrix e e) = energySet A := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x ∘ e.symm, by rw [← star_dotProduct_comp]; exact hx,
      by rw [star_dotProduct_submatrix_mulVec]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [star_dotProduct_comp e]
      simpa [Function.comp_def] using hy
    · rw [star_dotProduct_submatrix_mulVec]
      simp [Function.comp_def]

/-- **Shifting by a multiple of the identity.** -/
theorem isLeast_energySet_add_smul_one [DecidableEq ι] {A : Matrix ι ι ℂ} {l : ℝ}
    (h : IsLeast (energySet A) l) (c : ℝ) :
    IsLeast (energySet (A + (c : ℂ) • (1 : Matrix ι ι ℂ))) (l + c) := by
  have key : ∀ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 →
      (star x ⬝ᵥ ((A + (c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x)).re =
        (star x ⬝ᵥ (A *ᵥ x)).re + c := by
    intro x hx
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      smul_eq_mul, Complex.re_ofReal_mul, hx, mul_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxl⟩ := h.1
    exact ⟨x, hx, by rw [key x hx, hxl]⟩
  · rintro r ⟨x, hx, rfl⟩
    rw [key x hx]
    linarith [h.2 ⟨x, hx, rfl⟩]

/-- **Positive scaling.** -/
theorem isLeast_energySet_smul {A : Matrix ι ι ℂ} {l : ℝ} (h : IsLeast (energySet A) l) {s : ℝ}
    (hs : 0 < s) : IsLeast (energySet ((s : ℂ) • A)) (s * l) := by
  have key : ∀ x : ι → ℂ,
      (star x ⬝ᵥ (((s : ℂ) • A) *ᵥ x)).re = s * (star x ⬝ᵥ (A *ᵥ x)).re := by
    intro x
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxl⟩ := h.1
    exact ⟨x, hx, by rw [key x, hxl]⟩
  · rintro r ⟨x, hx, rfl⟩
    rw [key x]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨x, hx, rfl⟩) hs.le

/-- **The minimum bounds the quadratic form of every vector.** -/
theorem mul_re_le_of_isLeast {A : Matrix ι ι ℂ} {l : ℝ} (h : IsLeast (energySet A) l)
    (x : ι → ℂ) : l * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  classical
  set ν := (star x ⬝ᵥ x).re with hν
  have hν0 : 0 ≤ ν := by rw [hν, re_star_dotProduct_self]; positivity
  rcases hν0.lt_or_eq with hpos | hzero
  · set u : ℝ := (Real.sqrt ν)⁻¹ with hu
    have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν0
    have hsqrt : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hpos
    have hu2 : u ^ 2 * ν = 1 := by
      rw [hu, inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
    have hscale : ∀ B : Matrix ι ι ℂ, (star ((u : ℂ) • x) ⬝ᵥ (B *ᵥ ((u : ℂ) • x))).re =
        u ^ 2 * (star x ⬝ᵥ (B *ᵥ x)).re := by
      intro B
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      ring
    have hunit : (star ((u : ℂ) • x) ⬝ᵥ ((u : ℂ) • x)).re = 1 := by
      have := hscale 1
      simp only [one_mulVec] at this
      rw [this, ← hν, hu2]
    have hle := h.2 ⟨(u : ℂ) • x, hunit, rfl⟩
    rw [hscale] at hle
    have hu2pos : 0 < u ^ 2 := by positivity
    have : l * (u ^ 2 * ν) ≤ u ^ 2 * (star x ⬝ᵥ (A *ᵥ x)).re := by
      rw [hu2]; linarith
    nlinarith
  · have hx0 : x = 0 := by
      funext i
      have h0 : ∑ j, ‖x j‖ ^ 2 = 0 := by rw [← re_star_dotProduct_self]; exact hzero.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp h0 i
        (Finset.mem_univ i)
      simpa using this
    subst hx0
    rw [← hzero]
    simp

/-- **Tensoring with an identity keeps the minimum energy.** -/
theorem isLeast_energySet_kronecker_one {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    {A : Matrix ι ι ℂ} {l : ℝ} (h : IsLeast (energySet A) l) :
    IsLeast (energySet (A ⊗ₖ (1 : Matrix R R ℂ))) l := by
  classical
  have hsplit : ∀ x : ι × R → ℂ, star x ⬝ᵥ ((A ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ x) =
      ∑ r, star (fun i => x (i, r)) ⬝ᵥ (A *ᵥ fun i => x (i, r)) := by
    intro x
    simp only [dotProduct, mulVec, kroneckerMap_apply, Pi.star_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  have hnorm : ∀ x : ι × R → ℂ,
      star x ⬝ᵥ x = ∑ r, star (fun i => x (i, r)) ⬝ᵥ fun i => x (i, r) := by
    intro x
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, hvl⟩ := h.1
    set r0 := Classical.arbitrary R
    refine ⟨fun p => if p.2 = r0 then v p.1 else 0, ?_, ?_⟩
    · rw [hnorm, Finset.sum_eq_single r0]
      · simpa using hv
      · intro r _ hr; simp [hr, dotProduct]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [hsplit, Finset.sum_eq_single r0]
      · simpa using hvl
      · intro r _ hr; simp [hr, dotProduct, mulVec]
      · intro hh; exact absurd (Finset.mem_univ _) hh
  · rintro r ⟨x, hx, rfl⟩
    rw [hsplit, Complex.re_sum]
    rw [hnorm, Complex.re_sum] at hx
    calc l = l * ∑ r, (star (fun i => x (i, r)) ⬝ᵥ fun i => x (i, r)).re := by rw [hx, mul_one]
      _ = ∑ r, l * (star (fun i => x (i, r)) ⬝ᵥ fun i => x (i, r)).re := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun r _ => mul_re_le_of_isLeast h _

end Energy

/-- **The minimum energy is the ground energy.** For a Hermitian $2^n \times 2^n$ matrix, the
minimum of $\operatorname{Re}\langle x, H x\rangle$ over unit vectors is its smallest
eigenvalue. -/
theorem isLeast_groundEnergy {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) : IsLeast (energySet H) (groundEnergy H hH) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, h1, h2⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hH
    exact ⟨ψ, by rw [← sqNorm_eq_re_star_dotProduct]; exact h1, h2⟩
  · rintro r ⟨x, hx, rfl⟩
    exact groundEnergy_le_re_star_dotProduct hH (by rw [sqNorm_eq_re_star_dotProduct]; exact hx)

/-- **Ground energy of the matrix of a Pauli Hamiltonian.** -/
theorem groundEnergy_toMatrix (n : ℕ) (H : PauliHam) :
    groundEnergy (toMatrix n H) (toMatrix_isHermitian n H) = lamMin (toOp n H) := by
  have h := isLeast_groundEnergy (toMatrix_isHermitian n H)
  have e : energySet (toMatrix n H) = energySet (toOp n H) := by
    rw [toMatrix_eq_submatrix, energySet_submatrix]
  rw [e] at h
  exact (lamMin_eq_of_isLeast h).symm

/-! ## Products of strings -/

/-- **Product of Pauli strings on disjoint qubits.** If at every qubit one of the two labels is
trivial, the product of the two Pauli strings is the Pauli string of the sum of the labels. -/
theorem hermPauli_mul_of_disjoint {k : ℕ} {a b a' b' : Fin k → ZMod 2}
    (h : ∀ i, (a i = 0 ∧ b i = 0) ∨ (a' i = 0 ∧ b' i = 0)) :
    hermPauli a b * hermPauli a' b' = hermPauli (a + a') (b + b') := by
  have hdot : b ⬝ᵥ a' = 0 := Finset.sum_eq_zero fun i _ => by
    rcases h i with ⟨_, hb⟩ | ⟨ha, _⟩ <;> simp [*]
  have hsum : ∑ i, ((a + a') i).val * ((b + b') i).val =
      ∑ i, (a i).val * (b i).val + ∑ i, (a' i).val * (b' i).val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  unfold hermPauli
  rw [hsum, pow_add, Matrix.smul_mul, Matrix.mul_smul, pauliXZ_mul, hdot, ZMod.val_zero, pow_zero,
    one_smul, smul_smul]

theorem letterVec_append (f : PauliLetter → ZMod 2) (n : ℕ) (s s' : PauliString) :
    letterVec f n (s ++ s') = letterVec f n s + letterVec f n s' := by
  funext i
  simp [letterVec]

theorem letterVec_eq_zero_of {f : PauliLetter → ZMod 2} {n : ℕ} {s : PauliString} {i : Fin n}
    (h : ∀ e ∈ s, e.1 ≠ i.val) : letterVec f n s i = 0 := by
  simp only [letterVec]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  simp [h e he]

/-- **Strings on disjoint qubits multiply by concatenation.** -/
theorem stringOp_append_of_disjoint {n : ℕ} {s s' : PauliString}
    (h : ∀ e ∈ s, ∀ e' ∈ s', e.1 ≠ e'.1) :
    stringOp n (s ++ s') = stringOp n s * stringOp n s' := by
  rw [stringOp, stringOp, stringOp, hermPauli_mul_of_disjoint, xVec, xVec, xVec, zVec, zVec, zVec,
    letterVec_append, letterVec_append]
  intro i
  by_cases hi : ∃ e ∈ s, e.1 = i.val
  · obtain ⟨e, he, hei⟩ := hi
    right
    have h' : ∀ e' ∈ s', e'.1 ≠ i.val := fun e' he' => by rw [← hei]; exact (h e he e' he').symm
    exact ⟨letterVec_eq_zero_of h', letterVec_eq_zero_of h'⟩
  · push Not at hi
    left
    exact ⟨letterVec_eq_zero_of hi, letterVec_eq_zero_of hi⟩

/-- **Strings on disjoint qubits commute.** -/
theorem stringOp_commute_of_disjoint {n : ℕ} {s s' : PauliString}
    (h : ∀ e ∈ s, ∀ e' ∈ s', e.1 ≠ e'.1) :
    stringOp n s * stringOp n s' = stringOp n s' * stringOp n s := by
  rw [← stringOp_append_of_disjoint h,
    ← stringOp_append_of_disjoint fun e' he' e he => (h e he e' he').symm]
  simp only [stringOp, xVec, zVec, letterVec_append, add_comm]

/-! ## Splitting a register -/

/-- **Splitting $n + m$ qubits.** A bit string on $n + m$ qubits as the pair of its first $n$ and
its last $m$ bits. -/
def splitEquiv (n m : ℕ) : (Fin (n + m) → ZMod 2) ≃ (Fin n → ZMod 2) × (Fin m → ZMod 2) where
  toFun x := (fun i => x (Fin.castAdd m i), fun k => x (Fin.natAdd n k))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i <;> simp
  right_inv p := by
    ext i <;> simp

/-- **Tensor product of Pauli strings.** The Pauli string on $n + m$ qubits with labels
concatenated is the tensor product of the two strings. -/
theorem hermPauli_append {n m : ℕ} (a b : Fin n → ZMod 2) (a' b' : Fin m → ZMod 2) :
    hermPauli (Fin.append a a') (Fin.append b b') =
      (hermPauli a b ⊗ₖ hermPauli a' b').submatrix (splitEquiv n m) (splitEquiv n m) := by
  ext y x
  have hcond : (y = x + Fin.append a a') ↔
      ((fun i => y (Fin.castAdd m i)) = (fun i => x (Fin.castAdd m i)) + a ∧
        (fun k => y (Fin.natAdd n k)) = (fun k => x (Fin.natAdd n k)) + a') := by
    constructor
    · rintro rfl
      constructor <;> funext i <;> simp
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · simpa using congrFun h1 i
      · simpa using congrFun h2 k
  have hsum : ∑ i, (Fin.append a a' i).val * (Fin.append b b' i).val =
      ∑ i, (a i).val * (b i).val + ∑ k, (a' k).val * (b' k).val := by
    rw [Fin.sum_univ_add]
    simp
  have hdot : Fin.append b b' ⬝ᵥ x =
      b ⬝ᵥ (fun i => x (Fin.castAdd m i)) + b' ⬝ᵥ (fun k => x (Fin.natAdd n k)) := by
    simp only [dotProduct]
    rw [Fin.sum_univ_add]
    simp
  simp only [hermPauli, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, pauliXZ_apply,
    smul_eq_mul, splitEquiv, Equiv.coe_fn_mk]
  rw [hsum, hdot, neg_one_pow_val_add, pow_add]
  by_cases h1 : (fun i => y (Fin.castAdd m i)) = (fun i => x (Fin.castAdd m i)) + a <;>
    by_cases h2 : (fun k => y (Fin.natAdd n k)) = (fun k => x (Fin.natAdd n k)) + a' <;>
    simp only [hcond, h1, h2, and_self, and_true, and_false, ite_true, ite_false,
      mul_zero, zero_mul]
  ring

/-- **Shifting the qubits of a string.** The string with every qubit $q$ replaced by $n + q$. -/
def shiftString (n : ℕ) (s : PauliString) : PauliString :=
  s.map fun e => (n + e.1, e.2)

theorem letterVec_append_shift (f : PauliLetter → ZMod 2) {n : ℕ} (m : ℕ) {s : PauliString}
    (s' : PauliString) (hs : ∀ e ∈ s, e.1 < n) :
    letterVec f (n + m) (s ++ shiftString n s') =
      Fin.append (letterVec f n s) (letterVec f m s') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
    simp only [letterVec, List.map_append, List.sum_append, shiftString, List.map_map,
      Fin.val_castAdd]
    have h0 : (s'.map ((fun e : ℕ × PauliLetter => if e.1 = i.val then f e.2 else 0) ∘
        fun e => (n + e.1, e.2))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp_apply]
      rw [ite_eq_right]
      omega
    rw [h0, add_zero]
  · rw [Fin.append_right]
    simp only [letterVec, List.map_append, List.sum_append, shiftString, List.map_map,
      Fin.val_natAdd]
    have h0 :
        (s.map fun e : ℕ × PauliLetter => if e.1 = n + k.val then f e.2 else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rw [ite_eq_right]
      have := hs e he
      omega
    rw [h0, zero_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp

/-- **A string on $n + m$ qubits as a tensor product.** If every qubit of $s$ is below $n$, the
operator of $s$ followed by $s'$ shifted by $n$ is the tensor product of the operators of $s$ on
$n$ qubits and of $s'$ on $m$ qubits. -/
theorem stringOp_append_shift {n : ℕ} (m : ℕ) {s : PauliString} (s' : PauliString)
    (hs : ∀ e ∈ s, e.1 < n) :
    stringOp (n + m) (s ++ shiftString n s') =
      (stringOp n s ⊗ₖ stringOp m s').submatrix (splitEquiv n m) (splitEquiv n m) := by
  rw [stringOp, xVec, zVec, letterVec_append_shift _ m s' hs, letterVec_append_shift _ m s' hs,
    hermPauli_append]
  rfl

/-- **A Hamiltonian on more qubits.** If every qubit of $H$ is below $n$, its operator on
$n + m$ qubits is its operator on $n$ qubits tensored with the identity. -/
theorem toOp_add_eq_kronecker_one {n : ℕ} (m : ℕ) {H : PauliHam}
    (hH : ∀ t ∈ H, ∀ e ∈ t.2, e.1 < n) :
    toOp (n + m) H =
      (toOp n H ⊗ₖ (1 : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ)).submatrix
        (splitEquiv n m) (splitEquiv n m) := by
  induction H with
  | nil => simp [toOp_nil]
  | cons t H ih =>
    rw [toOp_cons, toOp_cons, ih fun t' ht' => hH t' (List.mem_cons_of_mem _ ht'), add_kronecker,
      submatrix_add, smul_kronecker, submatrix_smul]
    congr 2
    have h := stringOp_append_shift m [] (hH t List.mem_cons_self)
    simp only [shiftString, List.map_nil, List.append_nil, stringOp_nil] at h
    exact h

end Cslib.Complexity.Classes.QMA.LocalityReduction
