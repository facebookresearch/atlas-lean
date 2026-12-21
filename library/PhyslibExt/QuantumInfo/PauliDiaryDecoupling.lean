/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Quantum.PauliExpansion
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Pure.Qubit
import QuantumInfo.States.Entanglement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Pauli mixing and the old-black-hole diary

The correlations that remain after emission can be counted by surviving Pauli strings.

## i. Overview

A diary of dimension $k$ is maximally entangled with an external reference. An old hole of
dimension $b$ is maximally entangled with early radiation. Trace the early radiation out,
scramble the diary and hole together, retain a register of dimension $c$, and trace the
emitted register of dimension $r$, where $N=kb=cr>1$. The operator $\Delta$ on the $kc$
reference–retained dimensions is the resulting state minus $I/(kc)$.

Suppose each unitary conjugates tensor Pauli strings to signed tensor Pauli strings. In one
realization, $\|\Delta\|_2^2=m/(kc)$, where $m$ is the number of nonidentity diary strings
with identity on the emitted register after scrambling. The reference factors are mutually
orthogonal even without averaging. If each nonidentity input label has every nonidentity
output label with probability $1/(N^2-1)$, the expected survivor count is
$T=(k^2-1)(c^2-1)/(N^2-1)$. Thus $\mathbb E\|\Delta\|_2^2=T/(kc)$ and
$\mathbb E\|\Delta\|_1^2\le T\le(k/r)^2$. The trace norm is the sum of singular values,
not the trace distance with a factor of one half. No Haar measure, decoder or physical
evaporation timescale is assumed or constructed.

## ii. Key results

* `PauliDiary.bell_expansion` includes the transpose on the reference Pauli string.
* `PauliDiary.survival_identity` equates the squared Hilbert–Schmidt error to a survivor count.
* `PauliDiary.finite_decoupling` gives the exact mean squared error and both trace-norm bounds.

## iii. Table of contents

* A. Tensor registers and the maximally entangled projector
* B. Reduced state and surviving Pauli strings
* C. Finite averages and the trace norm

## iv. References

P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2), §3, (2)–(6), pp. 4–7; §5, (8), p. 11.
The authors give a Haar-average bound in (4), using estimates from their references [15,16]
as attributed (not read). For the approximate two-design construction in (8), §5, p. 11 credits
Dankert, Cleve, Emerson and Livine [6], as attributed (not read). The finite identity,
refined rational bound and explicit two-qubit mixing example are derived here.
-/

@[expose] public section

noncomputable section

open MathlibExt.Quantum.PauliExpansion MathlibExt.Quantum.PauliXZ
open Matrix Complex Finset
open scoped Matrix Kronecker ComplexOrder

namespace PauliDiary

/-! ## A. Tensor registers and the maximally entangled projector -/

/-- **Finite qubit register.** Build a register from the empty tensor product, one qubit,
or the ordered product of two registers. This specifies how to read a matrix index as a list of
computational labels or as a tensor Pauli label.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
This register notation is defined here. -/
inductive Reg
  /-- A one-dimensional register, with no qubits. -/
  | empty
  /-- A single qubit. -/
  | bit
  /-- The ordered tensor product of two registers. -/
  | pair (left right : Reg)

/-- **Labels on a register.** Use one element of the alphabet per qubit, a unique label for
the empty register and pairs of labels for composite registers.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
The common indexing convention is defined here. -/
def Index (α : Type) : Reg → Type
  | .empty => Unit
  | .bit => α
  | .pair k h => Index α k × Index α h

/-- A finite register over a finite alphabet has finitely many labels. -/
instance indexFintype (α : Type) [Fintype α] : (k : Reg) → Fintype (Index α k)
  | .empty => inferInstanceAs (Fintype Unit)
  | .bit => inferInstanceAs (Fintype α)
  | .pair k h =>
    letI := indexFintype α k
    letI := indexFintype α h
    inferInstanceAs (Fintype (Index α k × Index α h))

/-- Decide label equality component by component. -/
instance indexDecidableEq (α : Type) [DecidableEq α] : (k : Reg) → DecidableEq (Index α k)
  | .empty => inferInstanceAs (DecidableEq Unit)
  | .bit => inferInstanceAs (DecidableEq α)
  | .pair k h =>
    letI := indexDecidableEq α k
    letI := indexDecidableEq α h
    inferInstanceAs (DecidableEq (Index α k × Index α h))

/-- Use the distinguished alphabet element on every qubit. -/
instance indexInhabited (α : Type) [Inhabited α] : (k : Reg) → Inhabited (Index α k)
  | .empty => ⟨()⟩
  | .bit => inferInstanceAs (Inhabited α)
  | .pair k h => ⟨((indexInhabited α k).default, (indexInhabited α h).default)⟩

/-- **Computational tensor basis.** Each qubit is labelled by zero or one, with one joint
label per computational basis vector of the register.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
This indexing is defined here. -/
abbrev Basis :=
  Index (Fin 2)

/-- **Tensor Pauli labels.** Independently label each qubit by one of four possibilities,
corresponding to $I,X,Y,Z$ in that order.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
The Pauli-label model is defined here. -/
abbrev Label :=
  Index (Fin 4)

/-- Complex square matrices on a finite basis. -/
private abbrev M (d : Type) :=
  Matrix d d ℂ

/-- **Register dimension.** The dimension of a finite qubit register is its number of
computational basis labels, not its number of qubits.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
The dimension convention is defined here. -/
def size (k : Reg) :=
  Fintype.card (Basis k)

/-- **Identity label.** Assign the identity at every qubit in a Pauli string. The empty
register has only this label.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
This label is defined here. -/
def identityLabel (k : Reg) : Label k :=
  default

/-- Single-qubit Pauli matrix in label order $I,X,Y,Z$. -/
private def singleP : Fin 4 → M (Fin 2) :=
  ![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val]

/-- **Hermitian Pauli string.** Replace local labels by the one-qubit matrices $I,X,Y,Z$
and take their ordered tensor product, without an overall sign or phase. On the empty register
the result is the one-dimensional identity.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, p. 4, tensor-qubit model.
The tensor operators for the finite scrambler model are defined here. -/
def pauli : (k : Reg) → Label k → Matrix (Basis k) (Basis k) ℂ
  | .empty, _ => 1
  | .bit, a => ![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val] a
  | .pair k h, p => pauli k p.1 ⊗ₖ pauli h p.2

private lemma dimPos (k : Reg) : 0 < size k :=
  Fintype.card_pos

private lemma count (k : Reg) : Fintype.card (Label k) = (size k) ^ 2 := by
  induction k with
  | empty => rfl
  | bit => rfl
  | pair a b ha hb =>
    change Fintype.card (Label a × Label b) = (Fintype.card (Basis a × Basis b)) ^ 2
    rw [Fintype.card_prod, Fintype.card_prod, ha, hb]; unfold size; ring

private lemma wz (k : Reg) : pauli k (identityLabel k) = 1 := by
  induction k with
  | empty => rfl
  | bit => rfl
  | pair a b ha hb =>
    change pauli a (identityLabel a) ⊗ₖ pauli b (identityLabel b) = 1
    rw [ha, hb, Matrix.one_kronecker_one]

/-- Unnormalized Hilbert–Schmidt pairing. -/
private def hs {d : Type} [Fintype d] (X Y : M d) : ℂ :=
  (Xᴴ * Y).trace

private lemma hk {a b : Type} [Fintype a] [Fintype b] (X Y : M a) (U V : M b) :
    hs (X ⊗ₖ U) (Y ⊗ₖ V) = hs X Y * hs U V := by
  simp only [hs, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

private lemma he {d : Type} [Fintype d] (X Y : M d) :
    hs X Y = ∑ i, ∑ j, star (X i j) * Y i j := by
  unfold hs; rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma hT {d : Type} [Fintype d] (X Y : M d) : hs Xᵀ Yᵀ = hs X Y := by
  rw [he, he, Finset.sum_comm]; rfl

/-- **Number of qubits.** The empty register has zero qubits, a single qubit has one,
and a tensor product has the sum of the two counts. -/
def qubits : Reg → ℕ
  | .empty => 0
  | .bit => 1
  | .pair k h => qubits k + qubits h

/-- **Labels in tensor order.** Read the qubit labels from left to right, with all labels
of the left register before those of the right. This identifies a nested register label with
a sequence indexed by its qubits. -/
def flatten (α : Type) : (k : Reg) → Index α k ≃ (Fin (qubits k) → α)
  | .empty =>
    { toFun := fun _ ↦ Fin.elim0, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | .bit =>
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f (0 : Fin 1), left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦
        funext fun i ↦ congrArg f (Subsingleton.elim (α := Fin 1) 0 i) }
  | .pair k h => ((flatten α k).prodCongr (flatten α h)).trans (Fin.appendEquiv _ _)

/-- **Single-qubit Pauli bits.** Encode $I,X,Y,Z$ by $(0,0),(1,0),(1,1),(0,1)$,
respectively. The first bit records the $X$ factor and the second the $Z$ factor. -/
def localXZ : Fin 4 → ZMod 2 × ZMod 2 :=
  ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- **Pauli masks in tensor order.** Reading the qubits from left to right, encode
$I,X,Y,Z$ by $(0,0),(1,0),(1,1),(0,1)$, respectively; the first bits form the $X$-mask and
the second bits the $Z$-mask. -/
def xzMasks (k : Reg) (p : Label k) :
    (Fin (qubits k) → ZMod 2) × (Fin (qubits k) → ZMod 2) :=
  (fun i ↦ (localXZ (flatten _ k p i)).1, fun i ↦ (localXZ (flatten _ k p i)).2)

private lemma injM (k : Reg) : Function.Injective (xzMasks k) := by
  intro p q e; apply (flatten (Fin 4) k).injective; funext i
  have hb : Function.Injective localXZ := by decide
  apply hb
  exact Prod.ext (congrFun (congrArg Prod.fst e) i) (congrFun (congrArg Prod.snd e) i)

private lemma negpow (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

private lemma appendHP {n m : ℕ} (a b y x : Fin n → ZMod 2) (c d v u : Fin m → ZMod 2) :
    hermPauli (Fin.append a c) (Fin.append b d) (Fin.append y v) (Fin.append x u) =
      hermPauli a b y x * hermPauli c d v u := by
  have add : Fin.append x u + Fin.append a c = Fin.append (x + a) (u + c) := by
    funext i; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
  have eqf : Fin.append y v = Fin.append (x + a) (u + c) ↔ y = x + a ∧ v = u + c := by
    change Fin.appendEquiv n m (y, v) = Fin.appendEquiv n m (x + a, u + c) ↔ _
    rw [Equiv.apply_eq_iff_eq]
    exact Prod.ext_iff
  simp only [hermPauli, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply, dotProduct]
  simp only [add, eqf, Fin.sum_univ_add, Fin.append_left, Fin.append_right, negpow,
    pow_add]
  split_ifs <;> simp_all; ring

private lemma hpentry {n : ℕ} (a b y x : Fin n → ZMod 2) :
    hermPauli a b y x =
      I ^ (∑ i, (a i).val * (b i).val) *
        (if y = x + a then (-1 : ℂ) ^ (∑ i, b i * x i).val else 0) :=
  rfl

private lemma hp0 (a b y x : Fin 0 → ZMod 2) : 1 = hermPauli a b y x := by
  rw [hpentry]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, ZMod.val_zero, one_mul]
  rw [ite_eq_left (Subsingleton.elim _ _)]

private lemma hp1 (p : Fin 4) (i j : ZMod 2) :
    (![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val] p : Matrix (Fin 2) (Fin 2) ℂ) i j =
      hermPauli (k := 1) (fun _ ↦ (localXZ p).1) (fun _ ↦ (localXZ p).2) (fun _ ↦ i)
        (fun _ ↦ j) := by
  rw [hpentry]
  simp only [Fin.sum_univ_one, funext_iff, Pi.add_apply, Fin.forall_fin_one]
  let i' : Fin 2 := i; let j' : Fin 2 := j
  let f : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]
  change
    _ =
      I ^ ((f p).1.val * (f p).2.val) *
        (if i' = j' + (f p).1 then (-1 : ℂ) ^ ((f p).2 * j').val else 0)
  change
    (![1, Qubit.X.val, Qubit.Y.val, Qubit.Z.val] p : Matrix (Fin 2) (Fin 2) ℂ) i' j' = _
  generalize i' = u, j' = v
  fin_cases p <;> fin_cases u <;> fin_cases v <;>
    norm_num [f, Qubit.X, Qubit.Y, Qubit.Z, Matrix.one_apply, Fin.ext_iff, Fin.val_add,
      Fin.val_mul]

private lemma expandHP (k : Reg) (p : Label k) (i j : Basis k) :
    pauli k p i j =
      hermPauli (xzMasks k p).1 (xzMasks k p).2 (flatten (Fin 2) k i) (flatten (Fin 2) k j) := by
  induction k with
  | empty => cases p; cases i; cases j; exact hp0 _ _ _ _
  | bit => exact hp1 p i j
  | pair k h ih jh =>
    have cm {α β : Type} {n m : ℕ} (f : α → β) (a : Fin n → α) (b : Fin m → α) :
      (fun i ↦ f (Fin.append a b i)) = Fin.append (fun i ↦ f (a i)) (fun i ↦ f (b i)) :=
      by funext i; exact Fin.addCases (by intro j; simp) (by intro j; simp) i
    change pauli k p.1 i.1 j.1 * pauli h p.2 i.2 j.2 = _; rw [ih, jh]; symm
    rw [←
      appendHP (xzMasks k p.1).1 (xzMasks k p.1).2 (flatten (Fin 2) k i.1) (flatten (Fin 2) k j.1)
        (xzMasks h p.2).1 (xzMasks h p.2).2 (flatten (Fin 2) h i.2) (flatten (Fin 2) h j.2)]
    congr 2
    · exact cm (fun q ↦ (localXZ q).1) _ _
    · exact cm (fun q ↦ (localXZ q).2) _ _

/-- **Identification with the flat Pauli basis.** Flattening the row and column basis
indices preserves every entry of the tensor Pauli matrix. In particular, each $Y$ factor has
both mask bits set and retains the phase in $Y=iXZ$. -/
lemma pauli_eq_hermPauli (k : Reg) (p : Label k) :
    pauli k p =
      (hermPauli (xzMasks k p).1 (xzMasks k p).2).submatrix (flatten (Fin 2) k)
        (flatten (Fin 2) k) := by
  ext i j; exact expandHP k p i j

private lemma transport {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix β β ℂ) (h : A.IsHermitian) :
    ((A.submatrix e e)ᴴ * B.submatrix e e).trace = (A * B).trace := by
  rw [Matrix.conjTranspose_submatrix, h.eq, Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i ↦ (A * B) i i)

private lemma orth (k : Reg) (p q : Label k) :
    hs (pauli k p) (pauli k q) = if p = q then (size k : ℂ) else 0 := by
  unfold hs
  let e : Basis k ≃ (Fin (qubits k) → ZMod 2) := flatten (Fin 2) k
  rw [pauli_eq_hermPauli k p, pauli_eq_hermPauli k q]
  erw [transport e _ _ (hermPauli_isHermitian ..), trace_hermPauli_mul_hermPauli]
  have c : size k = 2 ^ qubits k := by
    unfold size
    rw [Fintype.card_congr e, Fintype.card_fun]; simp
  have id : (xzMasks k p).1 = (xzMasks k q).1 ∧ (xzMasks k p).2 = (xzMasks k q).2 ↔ p = q := by
    rw [← Prod.ext_iff, (injM k).eq_iff]
  simp only [id, c, Nat.cast_pow, Nat.cast_ofNat]

private lemma trword (k : Reg) (p : Label k) :
    (pauli k p).trace = if p = identityLabel k then (size k : ℂ) else 0 := by
  simpa [hs, wz, eq_comm] using orth k (identityLabel k) p

private lemma completeness (k : Reg) (i j u v : Basis k) :
    (∑ p, pauli k p i j * pauli k p u v) = if i = v ∧ j = u then (size k : ℂ) else 0 := by
  induction k with
  | empty =>
    cases i; cases j; cases u; cases v
    have one : (size .empty : ℂ) = 1 := by change ((1 : ℕ) : ℂ) = 1; norm_num
    rw [one, sum_eq_single (identityLabel .empty)]
    · change (1 : ℂ) * 1 = if () = () ∧ () = () then 1 else 0
      simp
    · intro p _ h; cases p; exact (h rfl).elim
    · simp
  | bit =>
    change Fin 2 at i j u v
    change
      (∑ p : Fin 4, singleP p i j * singleP p u v) =
        if i = v ∧ j = u then (2 : ℂ) else 0
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      norm_num [Fin.sum_univ_four, singleP, Qubit.X, Qubit.Y, Qubit.Z, Matrix.one_apply]
  | pair a b ha hb =>
    rcases i with ⟨i, i'⟩; rcases j with ⟨j, j'⟩; rcases u with ⟨u, u'⟩
    rcases v with ⟨v, v'⟩
    change
      (∑ p : Label a × Label b,
          (pauli a p.1 i j * pauli b p.2 i' j') * (pauli a p.1 u v * pauli b p.2 u' v')) =
        _
    rw [Fintype.sum_prod_type]
    simp_rw [show
        ∀ p q,
          (pauli a p i j * pauli b q i' j') * (pauli a p u v * pauli b q u' v') =
            (pauli a p i j * pauli a p u v) * (pauli b q i' j' * pauli b q u' v')
        from fun _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, ha, hb]
    change
      _ =
        if (i, i') = (v, v') ∧ (j, j') = (u, u') then ((Fintype.card (Basis a × Basis b)) : ℂ)
        else 0
    simp [size]; split_ifs <;> simp_all

private lemma uniformM {d : Type} [Fintype d] [Nonempty d] [DecidableEq d] :
    (MState.uniform (d := d)).m = (Fintype.card d : ℂ)⁻¹ • 1 := by
  ext i j
  by_cases e : i = j <;>
    simp [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
      ProbDistribution.uniform_def, e]

/-- **Pauli expansion of the diary and reference.** For two copies of a qubit register of
dimension $k$, the projector onto the maximally entangled state $k^{-1/2}\sum_x|x\rangle|x\rangle$
is $k^{-2}\sum_P P^{\mathsf T}\otimes P$, over the unsigned Hermitian tensor Paulis. The
transpose is on the reference.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=4),
§3, (2), p. 4.
The tensor-Pauli expansion of (2) is derived here. -/
lemma bell_expansion (k : Reg) :
    (MState.pure (Ket.MES (Basis k))).m =
      (size k : ℂ)⁻¹ ^ 2 • ∑ p, (pauli k p)ᵀ ⊗ₖ pauli k p := by
  ext ⟨a, b⟩ ⟨u, v⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, smul_eq_mul, completeness, MState.pure_apply]
  by_cases e : a = b <;> by_cases f : u = v <;>
    simp [Ket.MES, Ket.apply, size, one_div, e, f]
  field_simp; norm_num [← Complex.ofReal_pow, Real.sq_sqrt]

/-! ## B. Reduced state and surviving Pauli strings -/

/-- **Old-hole input.** Prepare the maximally entangled state $k^{-1/2}\sum_x|x\rangle|x\rangle$
(real positive amplitudes in the computational basis) on the reference and diary and a
uniform state on the old hole, of dimensions $k,k,b$. Relabel the diary–hole product by the
output factorization into retained and emitted bases, so $kb=cr$. The early radiation is
absent from this reduced input.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (2)–(3), pp. 4–6 and Fig. 1, p. 6.
The finite-register preparation is defined here. -/
def prepared (k h c d : Reg) (e : Basis c × Basis d ≃ Basis k × Basis h) :
    MState (Basis k × (Basis c × Basis d)) :=
  (((MState.pure (Ket.MES (Basis k))).prod (MState.uniform (d := Basis h))).assoc).relabel
    ((Equiv.refl _).prodCongr e)

/-- **Tracing out the early radiation.** Start with two independent maximally entangled states:
$k^{-1/2}\sum_x|x\rangle|x\rangle$ on reference and diary, and $b^{-1/2}\sum_y|y\rangle|y\rangle$ on
old hole and early radiation, in the computational bases. Tracing out the early
radiation yields precisely the stated old-hole input after regrouping and basis relabeling.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (2)–(3), pp. 4–6 and Fig. 1, p. 6.
This reduced-input identity is proved here. -/
lemma early_radiation_trace (k h c d : Reg) (e : Basis c × Basis d ≃ Basis k × Basis h) :
    let F := MState.pure (Ket.MES (Basis k))
    let H := MState.pure (Ket.MES (Basis h))
    prepared k h c d e =
      ((F.prod H).assoc'.traceRight.assoc).relabel ((Equiv.refl _).prodCongr e) := by
  let F := MState.pure (Ket.MES (Basis k)); let H := MState.pure (Ket.MES (Basis h))
  have a : (F.prod H).assoc'.traceRight = F.prod H.traceRight := by
    apply MState.ext_m; ext ⟨i,j⟩ ⟨u,v⟩
    change (∑l : Basis h, F.m i u * H.m (j,l) (v,l)) = _; rw [← mul_sum]; rfl
  dsimp only; change prepared k h c d e = ((F.prod H).assoc'.traceRight.assoc).relabel _
  rw [a]
  change prepared k h c d e =
    ((F.prod (MState.pure (Ket.MES (Basis h))).traceRight).assoc).relabel _
  rw [traceRight_pure_MES]; rfl

/-- **Reference and retained state.** Scramble only the diary and old hole by the specified
unitary in the retained–emitted factorization, leave the reference unchanged and trace out
the emitted register. The output is a normalized state on the reference and the retained hole.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (2)–(3), pp. 4–6 and Fig. 1, p. 6.
The finite circuit and partial trace are defined here. -/
def retainedState {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) : MState (Basis k × Basis c) :=
  (((prepared k h c d e).uConj ((1 : Matrix.unitaryGroup (Basis k) ℂ) ⊗ᵤ U)).assoc').traceRight

/-- **Decoupling error operator.** Subtract the product of the uniform reference and
retained states from their actual joint state. This Hermitian difference is on dimension $kc$,
where $k$ is the diary dimension and $c$ is the retained dimension.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
This is the ideal old-hole specialization of the comparison in (4). -/
def residual {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) :
    Matrix (Basis k × Basis c) (Basis k × Basis c) ℂ :=
  (retainedState e U).m - ((MState.uniform (d := Basis k)).prod (MState.uniform (d := Basis c))).m

/-- Input Pauli string expressed in the retained–emitted basis. -/
private def emb {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (p : Label k × Label h) :
    M (Basis c × Basis d) :=
  (pauli k p.1 ⊗ₖ pauli h p.2).submatrix e e

/-- Common coefficient in the entangled-diary and mixed-hole expansion. -/
private def wgt (k h : Reg) : ℂ :=
  (size k : ℂ)⁻¹ ^ 2 * (size h : ℂ)⁻¹

private lemma preExp (k h c d : Reg) (e : Basis c × Basis d ≃ Basis k × Basis h) :
    (prepared k h c d e).m = wgt k h • ∑ p, (pauli k p)ᵀ ⊗ₖ emb e (p, identityLabel h) := by
  ext ⟨a, b⟩ ⟨u, v⟩
  change
    (MState.pure (Ket.MES (Basis k))).m (a, (e b).1) (u, (e v).1) *
        (MState.uniform (d := Basis h)).m (e b).2 (e v).2 =
      _
  rw [bell_expansion, uniformM]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, emb, Matrix.submatrix_apply, wz,
    wgt]
  simp_rw [← mul_assoc (pauli k _ _ _)]; rw [← sum_mul]; unfold size; ring

/-- Trace the emitted index while retaining the reference and the first output register. -/
private def keep {f c d : Type} [Fintype d] (X : M (f × (c × d))) : M (f × c) :=
  .of fun u v ↦ ∑ j : d, X (u.1, u.2, j) (v.1, v.2, j)

private lemma reduced {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) :
    (retainedState e U).m =
      wgt k h • ∑ p, (pauli k p)ᵀ ⊗ₖ (U.val * emb e (p, identityLabel h) * U.valᴴ).traceRight := by
  change
    keep (((1 : M (Basis k)) ⊗ₖ U.val) * (prepared k h c d e).m * ((1 : M (Basis k)) ⊗ₖ U.val)ᴴ) = _
  rw [preExp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨a, b⟩ ⟨x, y⟩; unfold keep
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Matrix.traceRight, Matrix.of_apply]
  rw [← mul_sum, sum_comm]; simp_rw [← mul_sum]

private lemma trR {a b : Type} [Fintype b] (X : M a) (Y : M b) :
    (X ⊗ₖ Y).traceRight = Y.trace • X := by
  ext i j
  change (∑ k : b, X i j * Y k k) = _; rw [← mul_sum, mul_comm]; rfl

private lemma traceS {a b : Type} [Fintype b] (s : ℂ) (X : M (a × b)) :
    (s • X).traceRight = s • X.traceRight := by
  ext i j
  change ∑ k : b, s * X (i, k) (j, k) = _; rw [← mul_sum]; rfl

/-- Real sign encoded by a Boolean, regarded as a complex scalar. -/
private def sgn (b : Bool) : ℂ :=
  if b then -1 else 1

/-- **Signed Pauli action.** For every diary–hole Pauli input, conjugation by the specified
unitary must equal the retained–emitted Pauli at its proposed output label, times its proposed
sign. A negative sign is allowed; neither a complex phase nor a change of normalization is used.
The input basis relabeling is the one used by the circuit.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
This exact finite-ensemble condition is defined here. -/
def SignedAction {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) (image : Label k × Label h → Label c × Label d)
    (neg : Label k × Label h → Bool) : Prop :=
  ∀ p,
    U.val * ((pauli k p.1 ⊗ₖ pauli h p.2).submatrix e e) * U.valᴴ =
      (if neg p then (-1 : ℂ) else 1) • (pauli c (image p).1 ⊗ₖ pauli d (image p).2)

/-- The diary string is nonidentity and the output has no emitted Pauli factor. -/
private def surv {k h c d : Reg} (im : Label k × Label h → Label c × Label d)
    (p : Label k) : Prop :=
  p ≠ identityLabel k ∧ (im (p, identityLabel h)).2 = identityLabel d

/-- Decidability of the finite survival condition. -/
private instance sd {k h c d : Reg} (im : Label k × Label h → Label c × Label d) (p : Label k) :
    Decidable (surv im p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Signed surviving Pauli term, or zero for a nonsurvivor. -/
private def atom {k h c d : Reg} (im : Label k × Label h → Label c × Label d)
    (neg : Label k × Label h → Bool)
    (p : Label k) : M (Basis k × Basis c) :=
  if surv im p then
    sgn (neg (p, identityLabel h)) • ((pauli k p)ᵀ ⊗ₖ pauli c (im (p, identityLabel h)).1)
  else 0

private lemma dims {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h) :
    size c * size d = size k * size h := by
  simpa only [size, Fintype.card_prod] using Fintype.card_congr e

private lemma expanded {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) (im : Label k × Label h → Label c × Label d)
    (neg : Label k × Label h → Bool) (ac : SignedAction e U im neg) :
    residual e U = ((size k : ℂ) * (size c : ℂ))⁻¹ • ∑ p, atom im neg p := by
  have nd (q : Reg) : (size q : ℂ) ≠ 0 := by exact_mod_cast (dimPos q).ne'
  have book : wgt k h * (size d : ℂ) = ((size k : ℂ) * (size c : ℂ))⁻¹ := by
    have eq : (size c : ℂ) * size d = size k * size h := by exact_mod_cast dims e
    unfold wgt; field_simp [nd]; linear_combination eq
  have idterm : emb e (identityLabel k, identityLabel h) = 1 := by
    unfold emb
    rw [wz, wz, Matrix.one_kronecker_one]; ext i j; simp [Matrix.one_apply]
  let f := fun p : Label k ↦
    (pauli k p)ᵀ ⊗ₖ (U.val * emb e (p, identityLabel h) * U.valᴴ).traceRight
  have z : f (identityLabel k) = (size d : ℂ) • 1 := by
    dsimp only [f]
    rw [wz, Matrix.transpose_one, idterm, Matrix.mul_one,
      show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property]
    rw [← Matrix.one_kronecker_one (m := Basis c) (n := Basis d), trR]
    simp [Matrix.kronecker_smul, size]
  have nz (p : Label k) (ne : p ≠ identityLabel k) : f p = (size d : ℂ) • atom im neg p := by
    have a : U.val * emb e (p, identityLabel h) * U.valᴴ = sgn (neg (p, identityLabel h)) •
        (pauli c (im (p, identityLabel h)).1 ⊗ₖ pauli d (im (p, identityLabel h)).2) :=
      ac (p, identityLabel h)
    dsimp only [f]; rw [a, traceS, trR, trword]
    by_cases hh : (im (p, identityLabel h)).2 = identityLabel d <;>
      simp [atom, surv, ne, hh, Matrix.kronecker_smul, smul_smul, mul_comm]
  have zz : atom im neg (identityLabel k) = 0 := by simp [atom, surv]
  have sumf : (∑ p, f p) = (size d : ℂ) • (1 + ∑ p, atom im neg p) := by
    rw [← sum_erase_add univ f (mem_univ (identityLabel k)), z, ←
      sum_erase_add univ (atom im neg) (mem_univ (identityLabel k)), zz, add_zero, smul_add,
      add_comm]
    congr 1; rw [Finset.smul_sum]
    exact sum_congr rfl fun p hp ↦ nz p (mem_erase.mp hp).1
  unfold residual; rw [reduced]
  change
    wgt k h • (∑ p, f p) -
        (MState.uniform (d := Basis k)).m ⊗ₖ (MState.uniform (d := Basis c)).m =
      _
  rw [sumf, smul_smul, book, smul_add, uniformM, uniformM, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one, mul_inv]
  unfold size; abel

/-- **Squared Hilbert–Schmidt error.** For a square complex matrix $X$, this is
$\operatorname{Re}\operatorname{tr}(X^*X)$.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
This quadratic quantity is used for the finite Pauli model derived here. -/
def hsSquared {a : Type} [Fintype a] (X : Matrix a a ℂ) : ℝ :=
  (Xᴴ * X).trace.re

/-- **Surviving diary strings.** Count the nonidentity diary Pauli labels which, tensored
with the identity on the old hole, are mapped to an output label that is identity on the
emitted register.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
This count is defined here. -/
def survivalCount {k h c d : Reg} (im : Label k × Label h → Label c × Label d) : ℕ :=
  (univ.filter (fun p ↦ p ≠ identityLabel k ∧ (im (p, identityLabel h)).2 = identityLabel d)).card

private lemma atoms {k h c d : Reg} (im : Label k × Label h → Label c × Label d)
    (neg : Label k × Label h → Bool) (p q : Label k) :
    hs (atom im neg p) (atom im neg q) =
      if p = q ∧ surv im p then ((size k * size c : ℕ) : ℂ) else 0 := by
  by_cases hp : surv im p
  · by_cases hq : surv im q
    · simp only [atom, hp, hq, ite_true, hs, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [← hs, hk, hT, orth, orth]; by_cases e : p = q
      · subst q; cases en : neg (p, identityLabel h) <;> simp [sgn]
      · simp [e]
    · have e : p ≠ q := fun h ↦ hq (h ▸ hp); simp [atom, hq, hs, e]
  · simp [atom, hp, hs]

/-- **Exact error for one scrambler.** In the old-hole preparation, let $k$ and $c$ be the
dimensions of the diary and retained registers. For any unitary with the specified signed
Pauli action, if $m$ nonidentity diary strings survive tracing out the emitted register,
the squared Hilbert–Schmidt deviation from $I/(kc)$ is exactly $m/(kc)$. No random choice is
needed for this identity.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
The pointwise survivor identity is derived here. -/
lemma survival_identity {k h c d : Reg} (e : Basis c × Basis d ≃ Basis k × Basis h)
    (U : Matrix.unitaryGroup (Basis c × Basis d) ℂ) (im : Label k × Label h → Label c × Label d)
    (neg : Label k × Label h → Bool) (ac : SignedAction e U im neg) :
    hsSquared (residual e U) = survivalCount im / ((size k : ℝ) * size c) := by
  let S := ∑ p, atom im neg p
  have ee : hs S S = ∑ p : Label k, ∑ q : Label k, hs (atom im neg p) (atom im neg q) := by
    simp only [hs, S, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum]
    rw [sum_comm]
  have onep (p : Label k) :
    (∑ q : Label k, hs (atom im neg p) (atom im neg q)) =
      if surv im p then ((size k * size c : ℕ) : ℂ) else 0 :=
    by simp_rw [atoms]; by_cases h : surv im p <;> simp [h]
  simp_rw [onep] at ee
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at ee
  have nd (a : Reg) : (size a : ℂ) ≠ 0 := by exact_mod_cast (dimPos a).ne'
  have ex :
    hs (residual e U) (residual e U) =
      ((survivalCount im : ℕ) : ℂ) / ((size k : ℂ) * (size c : ℂ)) :=
    by
    rw [expanded e U im neg ac]; change hs (_ • S) (_ • S) = _
    simp only [hs, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    change _ * (_ * hs S S) = _; rw [ee]
    change _ * (_ * ((survivalCount im : ℂ) * _)) = _
    simp; field_simp
  change (hs (residual e U) (residual e U)).re = _
  rw [ex]; simp [Complex.div_re]; field_simp [Nat.ne_of_gt (dimPos _)]

/-! ## C. Finite averages and the trace norm -/

/-- **Uniform images of nonidentity strings.** In a finite weighted scrambler ensemble,
nonidentity input labels never become identity and each nonidentity output label has total
probability $1/(N^2-1)$ for each fixed nonidentity input, where $N=cr$. This asks for uniform
single-label images, not independent images or Haar-distributed matrices.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
The exact finite mixing hypothesis is defined here. -/
def UniformImages {k h c d : Reg} {s : Type} [Fintype s] (w : ProbDistribution s)
    (im : s → Label k × Label h → Label c × Label d) : Prop :=
  (∀ t p, p ≠ (identityLabel k, identityLabel h) → im t p ≠ (identityLabel c, identityLabel d)) ∧
    ∀ p,
      p ≠ (identityLabel k, identityLabel h) →
        ∀ q,
          q ≠ (identityLabel c, identityLabel d) →
            ∑ t, (w t : ℝ) * (if im t p = q then 1 else 0) =
              1 / ((size c * size d : ℕ) ^ 2 - 1 : ℝ)

private lemma sumExc (k : Reg) (z : ℝ) :
    (∑ p : Label k, if p = identityLabel k then 0 else z) = ((size k : ℝ) ^ 2 - 1) * z := by
  rw [← sum_erase_add _ _ (mem_univ (identityLabel k)), ite_eq_left rfl, add_zero]
  calc
    _ = ∑ _p ∈ univ.erase (identityLabel k), z :=
      sum_congr rfl fun p hp ↦ ite_eq_right (mem_erase.mp hp).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        Nat.cast_sub (show 1 ≤ Fintype.card (Label k) from Fintype.card_pos), count]
      push_cast; ring

private lemma countsurv {k h c d : Reg} {s : Type} [Fintype s] (w : ProbDistribution s)
    (im : s → Label k × Label h → Label c × Label d) (hm : UniformImages w im) :
    (∑ t, (w t : ℝ) * survivalCount (im t)) =
      ((size k : ℝ) ^ 2 - 1) * ((size c : ℝ) ^ 2 - 1) / (((size c : ℝ) * size d) ^ 2 - 1) := by
  let prob : ℝ := 1 / (((size c : ℝ) * size d) ^ 2 - 1)
  have pprob (p : Label k) (hp : p ≠ identityLabel k) :
    ∑ t, (w t : ℝ) * (if (im t (p, identityLabel h)).2 = identityLabel d then 1 else 0) =
      ((size c : ℝ) ^ 2 - 1) * prob := by
    have e (t : s) :
      (if (im t (p, identityLabel h)).2 = identityLabel d then (1 : ℝ) else 0) =
        ∑ q : Label c,
          if q ≠ identityLabel c then
            (if im t (p, identityLabel h) = (q, identityLabel d) then 1 else 0) else 0 := by
      generalize hh : im t (p, identityLabel h) = y; obtain ⟨a, b⟩ := y
      have neq : (a, b) ≠ (identityLabel c, identityLabel d) :=
        hh ▸ hm.1 t (p, identityLabel h) (by simp [hp])
      by_cases hb : b = identityLabel d
      · subst b; have ha : a ≠ identityLabel c := by simpa using neq
        rw [sum_eq_single a]
        · simp [ha]
        · intro q _ hq; by_cases hq0 : q = identityLabel c <;> simp [hq0, Ne.symm hq]
        · simp
      · simp [hb]
    simp_rw [e, Finset.mul_sum]; rw [sum_comm]
    calc
      _ = ∑ q : Label c, if q = identityLabel c then 0 else prob := by
        apply sum_congr rfl; intro q _; by_cases hq : q = identityLabel c
        · simp [hq]
        · simpa [hq, prob] using
            hm.2 (p, identityLabel h) (by simp [hp]) (q, identityLabel d) (by simp [hq])
      _ = ((size c : ℝ) ^ 2 - 1) * prob := sumExc c prob
  have sc (t : s) :
    (survivalCount (im t) : ℝ) = ∑ p : Label k, if surv (im t) p then 1 else 0 := by
    change (↑(univ.filter (surv (im t))).card : ℝ) = _
    rw [Finset.sum_boole]
  simp_rw [sc, Finset.mul_sum]; rw [sum_comm]
  calc
    _ = ∑ p : Label k, if p = identityLabel k then 0 else ((size c : ℝ) ^ 2 - 1) * prob := by
      apply sum_congr rfl; intro p _; by_cases hp : p = identityLabel k
      · simp [hp, surv]
      · simpa [hp, surv] using pprob p hp
    _ = _ := by rw [sumExc]; unfold prob; ring

private lemma traceSq {d : Type} [Fintype d] (X : M d) :
    X.traceNorm ^ 2 ≤ Fintype.card d * hsSquared X := by
  classical
  have H : (Xᴴ * X).IsHermitian := X.posSemidef_conjTranspose_mul_self.isHermitian
  have se (i : d) : singularValues X i ^ 2 = H.eigenvalues i := by
    unfold singularValues; simp only [Matrix.conjTranspose_conjTranspose]
    exact Real.sq_sqrt (X.posSemidef_conjTranspose_mul_self.eigenvalues_nonneg i)
  have e : hsSquared X = ∑ i, H.eigenvalues i := by
    have he := congrArg Complex.re H.trace_eq_sum_eigenvalues
    rw [Complex.re_sum] at he; exact he
  have h :=
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ : d ↦ 1) (singularValues X)
  rw [Matrix.traceNorm_eq_sum_singularValues, e]
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, se] using h

private lemma scalar (k c r : ℝ) (hc : 1 ≤ c) (hr : 1 ≤ r) (hn : 1 < c * r) :
    ((k ^ 2 - 1) * (c ^ 2 - 1)) / ((c * r) ^ 2 - 1) ≤ (k / r) ^ 2 := by
  have hN : 0 < (c * r) ^ 2 - 1 := by nlinarith
  have hp : 0 < r ^ 2 := by positivity
  rw [div_pow]; apply (div_le_div_iff₀ hN hp).mpr
  have u : 0 ≤ k ^ 2 * (r ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
  have v : 0 ≤ r ^ 2 * (c ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith only [u, v]

/-- **Finite Pauli diary decoupling.** Prepare the maximally entangled state
$k^{-1/2}\sum_x|x\rangle|x\rangle$ on reference and diary, and a uniform old hole. Scramble with a
finite distribution of unitaries that conjugate each input Pauli string to a signed output Pauli
string, with uniform nonidentity images. Write $k,c,r$ for the diary, retained and emitted
dimensions, $N=cr>1$, and $T=(k^2-1)(c^2-1)/(N^2-1)$. For the reference–retained state minus
$I/(kc)$, the mean squared Hilbert–Schmidt norm is $T/(kc)$. The mean squared trace norm is at most
$T\le(k/r)^2$, and the mean trace norm is at most $k/r$. This is the full trace norm, not half the
trace norm; the statement gives no decoder or evaporation timescale.

Source: P. Hayden and J. Preskill, *Black holes as mirrors: quantum information in random
subsystems*, JHEP 09 (2007), 120,
[DOI](https://doi.org/10.1088/1126-6708/2007/09/120), read in
[arXiv:0708.4025v2](https://arxiv.org/pdf/0708.4025v2#page=6),
§3, (3)–(6), pp. 6–7; §5, (8), p. 11.
Hayden and Preskill cite [15,16] for the Haar estimates in (4) and credit the approximate
two-design construction in (8) to Dankert, Cleve, Emerson and Livine [6], as attributed (not read).
The exact finite Pauli identity and refined rational bound are derived here. -/
theorem finite_decoupling {k h c d : Reg} {s : Type} [Fintype s]
    (e : Basis c × Basis d ≃ Basis k × Basis h)
    (w : ProbDistribution s) (U : s → Matrix.unitaryGroup (Basis c × Basis d) ℂ)
    (im : s → Label k × Label h → Label c × Label d) (neg : s → Label k × Label h → Bool)
    (ac : ∀ t, SignedAction e (U t) (im t) (neg t)) (hm : UniformImages w im)
    (hn : 1 < size c * size d) :
    let T :=
      ((size k : ℝ) ^ 2 - 1) * ((size c : ℝ) ^ 2 - 1) / (((size c : ℝ) * size d) ^ 2 - 1)
    (∑ t, (w t : ℝ) * hsSquared (residual e (U t))) = T / ((size k : ℝ) * size c) ∧
      (∑ t, (w t : ℝ) * (residual e (U t)).traceNorm ^ 2) ≤ T ∧
        T ≤ ((size k : ℝ) / size d) ^ 2 ∧
          (∑ t, (w t : ℝ) * (residual e (U t)).traceNorm) ≤ (size k : ℝ) / size d := by
  dsimp only
  let T :=
    ((size k : ℝ) ^ 2 - 1) * ((size c : ℝ) ^ 2 - 1) / (((size c : ℝ) * size d) ^ 2 - 1)
  have pos (a : Reg) : 0 < (size a : ℝ) := by exact_mod_cast dimPos a
  have ehs : (∑ t, (w t : ℝ) * hsSquared (residual e (U t))) = T / ((size k : ℝ) * size c) := by
    simp_rw [fun t ↦ survival_identity e (U t) (im t) (neg t) (ac t), mul_div_assoc']
    rw [← sum_div, countsurv w im hm]
  have etr : (∑ t, (w t : ℝ) * (residual e (U t)).traceNorm ^ 2) ≤ T := by
    calc
      _ ≤ ∑ t, ((size k : ℝ) * size c) * ((w t : ℝ) * hsSquared (residual e (U t))) := by
        apply sum_le_sum; intro t _
        have a := mul_le_mul_of_nonneg_left (traceSq (residual e (U t))) (w t).property.1
        simpa only [Fintype.card_prod, Nat.cast_mul, size, mul_left_comm] using a
      _ = T := by rw [← Finset.mul_sum, ehs]; field_simp [(pos k).ne', (pos c).ne']
  have hT : T ≤ ((size k : ℝ) / size d) ^ 2 :=
    scalar _ _ _ (by exact_mod_cast dimPos c) (by exact_mod_cast dimPos d)
      (by exact_mod_cast hn)
  refine ⟨ehs, etr, hT, ?_⟩
  apply
    (sq_le_sq₀
        (sum_nonneg fun t _ ↦ mul_nonneg (w t).property.1 (Matrix.traceNorm_nonneg _))
        (by positivity)).mp
  have cs :=
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun t ↦ Real.sqrt (w t : ℝ))
      (fun t ↦ Real.sqrt (w t : ℝ) * (residual e (U t)).traceNorm)
  simp_rw [← mul_assoc, ← sq, Real.sq_sqrt (w _).property.1, mul_pow,
    Real.sq_sqrt (w _).property.1] at cs
  rw [w.normalized, one_mul] at cs; exact cs.trans (etr.trans hT)

end PauliDiary
