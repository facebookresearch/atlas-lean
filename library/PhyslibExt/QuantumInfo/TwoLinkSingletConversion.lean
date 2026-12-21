/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Conjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Singlet conversion with one repeater and two qubit links

## i. Overview

Alice and Charlie each share a pure qubit pair with Bob, who holds the two middle qubits.
In Schmidt bases the links have smaller squared Schmidt coefficients $p,q\in[0,1/2]$.
Bob makes a finite rank-one measurement and announces the result. Conditioned on it,
either endpoint applies one local contraction and keeps the successful branch. The target
is $\Phi^+=(|00\rangle+|11\rangle)/\sqrt2$, equivalent to the antisymmetric singlet by a
fixed local unitary. No extra copy of either link is used.

For a branch with (unnormalized) coefficient matrix $B$, its total Born weight is
$\operatorname{tr}(B^*B)$. Its best contribution to the singlet probability is twice the
smallest eigenvalue of $B^*B$. For a complete measurement the two endpoint marginal
matrices sum separately to the original link marginals. Concavity of the smallest eigenvalue
bounds the sum of branch optima by $2\min(p,q)$. A Bell measurement attains this bound:
the two even outcomes contribute $pq$ each, and the two odd outcomes contribute
$\min(p(1-q),(1-p)q)$ each. Zero-weight branches never require normalization.

## ii. Key results

* `TwoLinkSwapping.single_link_optimum` characterizes all attainable successful Bell amplitudes.
* `TwoLinkSwapping.two_link_upper_bound` bounds every measurement and filter in the stated class.
* `TwoLinkSwapping.bell_attainment` gives a measurement and left-endpoint filters attaining it.

## iii. Table of contents

* A. Filtering a single pure two-qubit branch
* B. Measurement of the middle qubits and bounds from both marginals
* C. Bell measurement and comparison with the computational basis

## iv. References

A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1), (1), p. 1;
“Classical entanglement percolation” and “1D Chains”, p. 2; Fig. 2 and caption, p. 5.
The authors credit Vidal [22] for single-copy conversion and Żukowski et al. [25] for
entanglement swapping, as attributed (not read). Their one-repeater example uses equal links.
The unequal-link result in the finite rank-one measurement and one-sided filter model, and
the two-marginal proof, are derived here. No long-chain or lattice percolation result is claimed.
-/

public section

noncomputable section

open Matrix Complex Finset
open scoped Matrix MatrixOrder ComplexOrder Fin.CommRing

namespace TwoLinkSwapping

local notation "Q" => Fin 2
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## A. Filtering a single pure two-qubit branch -/

/-- Scalar threshold times the two-dimensional identity. -/
private def sc (a : ℝ) : M :=
  (a : ℂ) • (1 : M)

/-- Smaller of the two eigenvalues of a Hermitian matrix. -/
private def least (A : M) (h : A.IsHermitian) : ℝ :=
  min (h.eigenvalues 0) (h.eigenvalues 1)

/-- **Smaller Schmidt weight.** For every complex $2\times 2$ matrix $B$, the smaller
eigenvalue of its column Gram matrix $B^*B$. When $B$ is the coefficient matrix of a normalized
pure two-qubit state, this is the smaller squared Schmidt coefficient.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“Classical entanglement percolation”, single-copy conversion formula, p. 2.
This formulation is defined here. -/
def smallerWeight (B : M) : ℝ :=
  least (Bᴴ * B) (Matrix.isHermitian_conjTranspose_mul_self B)

private lemma ucong (U : Matrix.unitaryGroup Q ℂ) (X Y : M) :
    U.val * X * U.valᴴ ≤ U.val * Y * U.valᴴ ↔ X ≤ Y := by
  have h : IsUnit U.val := ⟨Unitary.toUnits U, rfl⟩
  exact h.star_right_conjugate_le_conjugate

private lemma scalarU (U : Matrix.unitaryGroup Q ℂ) (a : ℝ) :
    U.val * sc a * U.valᴴ = sc a := by
  rw [sc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property]

private lemma scdiag (a : ℝ) : sc a = diagonal (fun _ : Q ↦ (a : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [sc, h]

private lemma diagOrd (f g : Q → ℝ) :
    diagonal (fun i ↦ (f i : ℂ)) ≤ diagonal (fun i ↦ (g i : ℂ)) ↔ ∀ i, f i ≤ g i := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]; simp

private lemma vari (a : ℝ) {A : M} (h : A.IsHermitian) : sc a ≤ A ↔ a ≤ least A h := by
  let U := h.eigenvectorUnitary
  have e : A = U.val * Matrix.diagonal (fun i ↦ (h.eigenvalues i : ℂ)) * U.valᴴ :=
    h.spectral_theorem
  calc
    sc a ≤ A ↔
        U.val * sc a * U.valᴴ ≤
          U.val * Matrix.diagonal (fun i ↦ (h.eigenvalues i : ℂ)) * U.valᴴ :=
      by rw [scalarU, ← e]
    _ ↔ _ := by
      rw [ucong, scdiag, diagOrd]
      simp [least, le_min_iff, Fin.forall_fin_two]

private lemma lower (B : M) : sc (smallerWeight B) ≤ Bᴴ * B :=
  (vari _ (Matrix.isHermitian_conjTranspose_mul_self B)).mpr le_rfl

private lemma smallnn (B : M) : 0 ≤ smallerWeight B :=
  le_min (B.posSemidef_conjTranspose_mul_self.eigenvalues_nonneg _)
    (B.posSemidef_conjTranspose_mul_self.eigenvalues_nonneg _)

private lemma leSame {A B : M} (h : A.IsHermitian) (k : B.IsHermitian)
    (e : A.charpoly = B.charpoly) : least A h = least B k := by
  unfold least
  rw [(h.eigenvalues_eq_eigenvalues_iff k).mpr e]

private lemma lowerL (B : M) : sc (smallerWeight B) ≤ B * Bᴴ := by
  apply (vari _ (Matrix.isHermitian_mul_conjTranspose_self B)).mpr
  exact le_of_eq (leSame _ _ (Matrix.charpoly_mul_comm Bᴴ B))

private lemma smallT (B : M) : smallerWeight Bᵀ = smallerWeight B := by
  apply leSame
  calc
    ((Bᵀ)ᴴ * Bᵀ).charpoly = ((B * Bᴴ)ᵀ).charpoly := by
      rw [Matrix.transpose_mul]
      rfl
    _ = (B * Bᴴ).charpoly := (Matrix.charpoly_transpose _)
    _ = _ := Matrix.charpoly_mul_comm _ _

/-- **One-sided filter.** A single successful Kraus operator $K$ on one qubit must
satisfy $K^*K\le I$ in the positive-semidefinite order.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“Classical entanglement percolation”, single-copy conversion formula, p. 2.
This formulation is defined here. -/
@[expose] def IsFilter (K : M) : Prop :=
  Kᴴ * K ≤ 1

/-- **Success at the left endpoint.** A contraction on the first qubit sends the branch
with coefficient matrix $B$ to $zI$. Its unnormalized ket is $z(|00\rangle+|11\rangle)$,
so the unconditional success weight is $2|z|^2$. Zero weight is permitted.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“Classical entanglement percolation”, single-copy conversion formula, p. 2.
This formulation is defined here. -/
@[expose] def LeftSuccess (B : M) (z : ℂ) : Prop :=
  ∃ K : M, IsFilter K ∧ K * B = z • (1 : M)

/-- **Success at either endpoint.** Conditioned on a known branch, a contraction acts on
one qubit only. Left action changes $B$ to $KB$, right action to $BK^{\mathsf T}$. Success
means that the resulting coefficient matrix equals $zI$ for a designated complex amplitude.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“Classical entanglement percolation”, single-copy conversion formula, p. 2.
This formulation is defined here. -/
@[expose] def FilterSuccess (B : M) (z : ℂ) : Prop :=
  LeftSuccess B z ∨ ∃ K : M, IsFilter K ∧ B * Kᵀ = z • (1 : M)

private lemma normGram (z : ℂ) (T : M) :
    (z • T)ᴴ * (z • T) = (Complex.normSq z : ℂ) • (Tᴴ * T) := by
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; exact Complex.mul_conj z

private lemma Lbound {B : M} {z : ℂ} (h : LeftSuccess B z) :
    Complex.normSq z ≤ smallerWeight B := by
  obtain ⟨K, hK, e⟩ := h
  apply (vari _ (Matrix.isHermitian_conjTranspose_mul_self B)).mp
  have hh := star_left_conjugate_le_conjugate hK B
  calc
    sc (normSq z) = (K * B)ᴴ * (K * B) := by rw [e, normGram]; simp [sc]
    _ ≤ _ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.conjTranspose_mul] using hh

private lemma possible {B : M} {z : ℂ} (hz : normSq z ≤ smallerWeight B) : LeftSuccess B z := by
  by_cases e : z = 0
  · subst z; exact ⟨0, by simp [IsFilter], by simp⟩
  have h := Matrix.isHermitian_conjTranspose_mul_self B
  have hp : 0 < smallerWeight B := lt_of_lt_of_le (Complex.normSq_pos.mpr e) hz
  have he (i : Q) : 0 < h.eigenvalues i := by
    fin_cases i
    · exact hp.trans_le (min_le_left ..)
    · exact hp.trans_le (min_le_right ..)
  have detG : (Bᴴ * B).det ≠ 0 := by
    rw [h.det_eq_prod_eigenvalues]
    exact
      Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Complex.ofReal_ne_zero.mpr (he i).ne')
  have dB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]; intro hb; apply detG
    rw [Matrix.det_mul, hb, mul_zero]
  refine ⟨z • B⁻¹, ?_, by rw [Matrix.smul_mul, Matrix.nonsing_inv_mul B dB]⟩
  have hle := (vari (normSq z) h).mpr hz
  have c := star_left_conjugate_le_conjugate hle B⁻¹
  have eq : (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv B dB,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_nonsing_inv B dB]
  change (z • B⁻¹)ᴴ * (z • B⁻¹) ≤ 1; rw [normGram]
  change (B⁻¹)ᴴ * sc (normSq z) * B⁻¹ ≤ (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ at c
  rw [eq, sc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at c; exact c

private lemma criterion (B : M) (z : ℂ) : FilterSuccess B z ↔ normSq z ≤ smallerWeight B := by
  constructor
  · rintro (l | ⟨K, hK, e⟩)
    · exact Lbound l
    · rw [← smallT]; apply Lbound (B := Bᵀ); refine ⟨K, hK, ?_⟩
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_smul, Matrix.transpose_one] using congrArg Matrix.transpose e
  · exact fun h ↦ Or.inl (possible h)

private lemma attained (B : M) : ∃ z : ℂ, LeftSuccess B z ∧ normSq z = smallerWeight B := by
  have h : normSq ((Real.sqrt (smallerWeight B)) : ℂ) = smallerWeight B := by
    simp [Complex.normSq_apply, Real.mul_self_sqrt (smallnn B)]
  exact ⟨_, possible h.le, h⟩

/-- **Born weight of a coefficient matrix.** The squared norm of a pure two-qubit
branch is the sum of the squared moduli of its four computational amplitudes.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=1),
(1), p. 1; “1D Chains”, one-repeater example, p. 2.
This formulation is defined here. -/
@[expose] def branchWeight (B : M) : ℝ :=
  ∑ i, ∑ j, normSq (B i j)

private lemma probId (z : ℂ) : branchWeight (z • (1 : M)) = 2 * normSq z := by
  simp [branchWeight, Fin.sum_univ_two, Matrix.one_apply, two_mul]

/-- **Optimal single-link filtering.** For every two-qubit coefficient matrix $B$,
a one-sided contraction can produce the successful matrix $zI$ exactly when $2|z|^2$ is at
most twice the smaller eigenvalue of $B^*B$. A left filter alone attains equality, also
when the smaller eigenvalue is zero. For nonzero $B$ the conditional probability is this
weight divided by the squared norm of $B$.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“Classical entanglement percolation”, single-copy conversion formula, p. 2.
Acín, Cirac and Lewenstein credit the single-copy optimum to Vidal [22], as attributed
(not read). The subnormalized contraction criterion is proved here. -/
theorem single_link_optimum (B : M) :
    (∀ z, FilterSuccess B z ↔ branchWeight (z • (1 : M)) ≤ 2 * smallerWeight B) ∧
      ∃ z : ℂ, LeftSuccess B z ∧ branchWeight (z • (1 : M)) = 2 * smallerWeight B := by
  constructor
  · intro z; rw [criterion, probId]; simp
  · obtain ⟨z, h, e⟩ := attained B; exact ⟨z, h, by rw [probId, e]⟩

/-! ## B. Measurement of the middle qubits and bounds from both marginals -/

/-- **Link Schmidt probabilities.** For every real $p$, the pair of weights $1-p,p$, in that
order. For $0\le p\le 1/2$ these are the squared coefficients of a normalized pure link in
Schmidt bases.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=1),
(1), p. 1; “1D Chains”, one-repeater example, p. 2. -/
@[expose] def linkWeight (p : ℝ) (i : Q) : ℝ :=
  if i = 0 then 1 - p else p

/-- Nonnegative square root of a link weight, as a complex amplitude. -/
private def amp (p : ℝ) (i : Q) : ℂ :=
  (Real.sqrt (linkWeight p i) : ℝ)

/-- **Pure link in Schmidt bases.** For every real $p$, the amplitude at labels $(i,j)$ of
$\sqrt{1-p}|00\rangle+\sqrt p|11\rangle$, where the real square root is $0$ at negative
arguments. For $0\le p\le 1/2$ this is the normalized link in Schmidt bases with smaller
squared Schmidt coefficient $p$.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=1),
(1), p. 1; “1D Chains”, one-repeater example, p. 2. -/
def linkAmplitude (p : ℝ) (i j : Q) : ℂ :=
  if i = j then amp p i else 0

/-- **Finite rank-one middle measurement.** Each outcome is a nonzero vector $v_k$
on the two middle qubits, with effect $|v_k\rangle\langle v_k|$. These effects must sum to
the identity. Vectors may be nonorthogonal and need not have unit norm.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“1D Chains”, one-repeater cut bound, p. 2; Fig. 2 and caption, p. 5.
This formulation is defined here. -/
@[expose] def RankOnePOVM {ι : Type} [Fintype ι] (f : ι → Q × Q → ℂ) : Prop :=
  (∀ k, f k ≠ 0) ∧ ∀ u v, ∑ k, f k u * star (f k v) = if u = v then 1 else 0

/-- **Conditional endpoint amplitude matrix.** Contract the two input link kets with
the bra of one middle-measurement outcome. The output is an unnormalized pure branch: its
squared norm is the Born probability of that outcome. The row belongs to the left endpoint
and the column to the right.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“1D Chains”, one-repeater cut bound, p. 2; Fig. 2 and caption, p. 5.
This formulation is defined here. -/
def endpointBranch (p q : ℝ) (v : Q × Q → ℂ) : M :=
  Matrix.of fun i j ↦ ∑ m : Q × Q, linkAmplitude p i m.1 * star (v m) * linkAmplitude q m.2 j

private lemma pointE (p q : ℝ) (v : Q × Q → ℂ) (i j : Q) :
    endpointBranch p q v i j = amp p i * star (v (i, j)) * amp q j := by
  simp [endpointBranch, linkAmplitude, Fintype.sum_prod_type, ite_mul, mul_ite]

private lemma mass0 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Q) :
    0 ≤ linkWeight p i := by unfold linkWeight; split <;> linarith [hp.1, hp.2]

private lemma sqAmp {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Q) :
    amp p i * star (amp p i) = (linkWeight p i : ℂ) := by
  simp [amp, ← Complex.ofReal_mul, Real.mul_self_sqrt (mass0 hp i)]

/-- **Unit weight of each pure link.** For every $0\le p\le 1/2$, the two-qubit link
amplitudes have total squared norm one.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=1), (1), p. 1. -/
lemma link_normalization {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    branchWeight (Matrix.of (linkAmplitude p)) = 1 := by
  have a (i : Q) : normSq (amp p i) = linkWeight p i := by
    simp [amp, Complex.normSq_apply, Real.mul_self_sqrt (mass0 hp i)]
  simp [branchWeight, linkAmplitude, apply_ite, a, Fin.sum_univ_two, linkWeight]

private lemma total (p : ℝ) : (∑ i : Q, (linkWeight p i : ℂ)) = 1 := by
  simp [linkWeight, Fin.sum_univ_two]

/-- **Both marginal sums.** Take two pure qubit links in Schmidt bases with smaller squared
Schmidt coefficients $p$ and $q$, $0\le p,q\le 1/2$. Summing over a complete rank-one middle
measurement leaves the original endpoint marginals unchanged: the two sums of branch Grams are
diagonal with entries $1-p,p$ and $1-q,q$. For coefficient matrices written with right-endpoint
columns, the right density matrix is the transpose of its column Gram; the sum is real
diagonal. -/
lemma endpoint_marginals {ι : Type} [Fintype ι] {f : ι → Q × Q → ℂ} (hf : RankOnePOVM f)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∑ k, endpointBranch p q (f k) * (endpointBranch p q (f k))ᴴ) =
        diagonal (fun i ↦ (linkWeight p i : ℂ)) ∧
      (∑ k, (endpointBranch p q (f k))ᴴ * endpointBranch p q (f k)) =
        diagonal (fun i ↦ (linkWeight q i : ℂ)) := by
  have row (i u j : Q) (k : ι) :
    endpointBranch p q (f k) i j * star (endpointBranch p q (f k) u j) =
      (amp p i * star (amp p u) * (linkWeight q j : ℂ)) * (f k (u, j) * star (f k (i, j))) :=
    by simp only [pointE, star_mul', star_star]; rw [← sqAmp hq]; ring
  have col (j u i : Q) (k : ι) :
    star (endpointBranch p q (f k) i j) * endpointBranch p q (f k) i u =
      (star (amp q j) * amp q u * (linkWeight p i : ℂ)) * (f k (i, j) * star (f k (i, u))) :=
    by simp only [pointE, star_mul', star_star]; rw [← sqAmp hp]; ring
  constructor <;> ext a b <;>
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]
  · simp_rw [row]; rw [Finset.sum_comm]; simp_rw [← mul_sum, hf.2]
    by_cases h : a = b
    · subst b; simp only [ite_true, mul_one, sqAmp hp, ← mul_sum, total, mul_one]
    · simp [h, Ne.symm h]
  · simp_rw [col]; rw [Finset.sum_comm]; simp_rw [← mul_sum, hf.2]
    by_cases h : a = b
    · subst b
      simp only [ite_true, mul_one, ← mul_sum, total, mul_one,
        mul_comm (star (amp q a)), sqAmp hq]
    · simp [h]

private lemma probTrace (B : M) : branchWeight B = (Bᴴ * B).trace.re := by
  unfold branchWeight
  rw [Matrix.trace, Finset.sum_comm, Complex.re_sum]; apply sum_congr rfl
  intro j _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply sum_congr rfl; intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **Normalization of middle outcomes.** For two pure qubit links in Schmidt bases with
smaller squared Schmidt coefficients $p$ and $q$, $0\le p,q\le 1/2$, the Born weights of all
endpoint branches of any complete finite rank-one middle POVM sum to one. -/
lemma total_branch_weight {ι : Type} [Fintype ι] {f : ι → Q × Q → ℂ} (hf : RankOnePOVM f)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) : (∑ k, branchWeight (endpointBranch p q (f k))) = 1 := by
  have h := congrArg (fun X : M ↦ X.trace.re) (endpoint_marginals hf hp hq).2
  simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_diagonal, total,
    Complex.one_re] at h
  simpa only [probTrace] using h

/-- **Total singlet success probability.** For branch amplitudes $z_k I$, add the
unconditional Born weights $2|z_k|^2$. A zero-probability middle outcome contributes zero.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“1D Chains”, one-repeater cut bound, p. 2; Fig. 2 and caption, p. 5.
This formulation is defined here. -/
@[expose] def successProbability {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ :=
  ∑ k, 2 * normSq (z k)

/-- **Two-link conversion bound.** For pure qubit links in Schmidt bases with smaller squared
Schmidt coefficients $p$ and $q$, $0\le p,q\le 1/2$, let the middle node make any finite
rank-one POVM. In each resulting pure branch choose a contraction at either endpoint that yields
a multiple of $\Phi^+$. The total probability of success is at most $2\min(p,q)$.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=2),
“1D Chains”, one-repeater cut bound, p. 2; Fig. 2 and caption, p. 5.
For equal links the paper bounds every protocol by $2p$ by grouping the repeater with
one endpoint; the unequal-link bound in this model is derived here. -/
theorem two_link_upper_bound {ι : Type} [Fintype ι] {f : ι → Q × Q → ℂ} (hf : RankOnePOVM f)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (z : ι → ℂ) (hz : ∀ k, FilterSuccess (endpointBranch p q (f k)) (z k)) :
    successProbability z ≤ 2 * min p q := by
  let B := fun k ↦ endpointBranch p q (f k); have av := endpoint_marginals hf hp hq
  have l (k : ι) : sc (smallerWeight (B k)) ≤ B k * (B k)ᴴ := lowerL _
  have r (k : ι) : sc (smallerWeight (B k)) ≤ (B k)ᴴ * B k := lower _
  have take (A : ι → M) (t : ℝ) (sum : ∑ k, A k = diagonal (fun i ↦ (linkWeight t i : ℂ)))
    (low : ∀ k, sc (smallerWeight (B k)) ≤ A k) : (∑ k, smallerWeight (B k)) ≤ t := by
    have le (k : ι) : smallerWeight (B k) ≤ (A k 1 1).re := by
      have g : 0 ≤ (A k - sc (smallerWeight (B k))) 1 1 := (low k).diag_nonneg
      simpa [sc, Complex.nonneg_iff] using (Complex.nonneg_iff.mp g).1
    have e := congrArg (fun X : M ↦ (X 1 1).re) sum
    apply (Finset.sum_le_sum (fun k _ ↦ le k)).trans_eq
    simpa [Matrix.sum_apply, Complex.re_sum, linkWeight] using e
  unfold successProbability; rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact
    (Finset.sum_le_sum (fun k _ ↦ (criterion _ _).mp (hz k))).trans
      (le_min (take _ p av.1 l) (take _ q av.2 r))

/-! ## C. Bell measurement and comparison with the computational basis -/

/-- Positive Bell-ket normalization. -/
private def g : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹

/-- Bell relative phase selected by the sign bit and the right label. -/
private def sign (i j : Q) : ℂ :=
  if i = 1 ∧ j = 1 then -1 else 1

/-- **Four Bell measurement vectors.** The first outcome bit chooses even or odd
parity; the second chooses the relative sign. Nonzero amplitudes have magnitude $1/\sqrt2$.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=5),
“1D Chains”, p. 2; Fig. 2 and its Bell-branch calculation, p. 5. -/
def bellVector (k : Q × Q) (v : Q × Q) : ℂ :=
  if v.1 = v.2 + k.1 then g * sign k.2 v.2 else 0

private lemma bframe : RankOnePOVM bellVector := by
  constructor
  · rintro ⟨s, t⟩ e; have eq := congrFun e (s, 0); simp [bellVector, g, sign] at eq
  · have gg : g ^ 2 = (2 : ℂ)⁻¹ := by
      unfold g
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have sg : star g = g := by simp [g]
    rintro ⟨i, j⟩ ⟨u, v⟩; simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
            norm_num [bellVector, sign, sg] <;>
          ring_nf <;>
        rw [gg] <;>
      norm_num

/-- **Bell-branch Schmidt weights.** For parity bit $s$ and right label $j$, the
unnormalized squared coefficient is half the product of the left weight at $j+s$ modulo two
and the right weight at $j$. The sign bit does not affect it.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=5),
“1D Chains”, p. 2; Fig. 2 and its Bell-branch calculation, p. 5.
This formulation is defined here. -/
@[expose] def bellWeight (p q : ℝ) (k : Q × Q) (j : Q) : ℝ :=
  linkWeight p (j + k.1) * linkWeight q j / 2

private lemma bellEntry (p q : ℝ) (k : Q × Q) (i j : Q) :
    endpointBranch p q (bellVector k) i j =
      if i = j + k.1 then (amp p i * star (g * sign k.2 j)) * amp q j else 0 := by
  rw [pointE, bellVector]; split <;> simp

private lemma bellNorm {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : Q × Q) (j : Q) :
    normSq (amp p (j + k.1) * star (g * sign k.2 j) * amp q j) = bellWeight p q k j := by
  have h (r : ℝ) (hh : r ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Q) :
    normSq (amp r i) = linkWeight r i := by
    simp [amp, Complex.normSq_apply, Real.mul_self_sqrt (mass0 hh i)]
  have n : normSq g = 1 / 2 := by
    norm_num [g, Complex.normSq_inv, Complex.normSq_apply, Real.mul_self_sqrt]
  have ss : normSq (sign k.2 j) = 1 := by unfold sign; split <;> simp
  simp [bellWeight, Complex.normSq_mul, h p hp, h q hq, n, ss]; ring

private lemma bGram {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : Q × Q) :
    (endpointBranch p q (bellVector k))ᴴ * endpointBranch p q (bellVector k) =
      diagonal (fun j ↦ (bellWeight p q k j : ℂ)) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.conjTranspose_apply, bellEntry, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true, add_left_inj]
  by_cases e : i = j
  · subst j; simp only [ite_true]
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
    exact congrArg Complex.ofReal (bellNorm hp hq k i)
  · simp [e, Ne.symm e]

/-- **Smaller weight in a Bell branch.** Take two pure qubit links in Schmidt bases with
smaller squared Schmidt coefficients $p$ and $q$, $0\le p,q\le 1/2$. After the middle node
measures in the Bell basis, the unnormalized smaller Schmidt weight is the minimum of the two
explicit products of link weights divided by two. Twice this number is the optimal branch
contribution.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=5),
“1D Chains”, p. 2; Fig. 2 and its Bell-branch calculation, p. 5.
The paper credits entanglement swapping to [25], as attributed (not read); the unequal-link
formula is derived here. -/
lemma bell_smaller_weight {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : Q × Q) :
    smallerWeight (endpointBranch p q (bellVector k)) =
      min (bellWeight p q k 0) (bellWeight p q k 1) := by
  have eq (a : ℝ) :
    a ≤ smallerWeight (endpointBranch p q (bellVector k)) ↔
      a ≤ min (bellWeight p q k 0) (bellWeight p q k 1) := by
    change a ≤ least _ _ ↔ _
    rw [← vari, bGram hp hq, scdiag, diagOrd, le_min_iff, Fin.forall_fin_two]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

private lemma arithmetic {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∑ k : Q × Q, 2 * min (bellWeight p q k 0) (bellWeight p q k 1)) = 2 * min p q := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num [bellWeight, linkWeight]
  by_cases h : p ≤ q
  · rw [min_eq_left h]
    have e : p * (1 - q) / 2 ≤ (1 - p) * q / 2 := by nlinarith
    have f : p * q / 2 ≤ (1 - p) * (1 - q) / 2 := by nlinarith [hp.2, hq.2]
    rw [min_eq_left e, min_eq_right f]; ring
  · have h' : q ≤ p := le_of_not_ge h
    rw [min_eq_right h']
    have e : (1 - p) * q / 2 ≤ p * (1 - q) / 2 := by nlinarith
    have f : p * q / 2 ≤ (1 - p) * (1 - q) / 2 := by nlinarith [hp.2, hq.2]
    rw [min_eq_right e, min_eq_right f]; ring

/-- **Optimal singlet conversion with one repeater.** For any two pure qubit links
in Schmidt bases with $0\le p,q\le 1/2$, the four Bell vectors form a complete rank-one POVM.
There are outcome-dependent left-endpoint filters whose total singlet probability is exactly
$2\min(p,q)$. Their four contributions sum to
$2pq+2\min(p(1-q),(1-p)q)$. This includes product links and maximally entangled links.

Source: A. Acín, J. I. Cirac and M. Lewenstein, *Entanglement percolation in quantum networks*,
Nature Phys. 3 (2007), no. 4, 256–259, DOI 10.1038/nphys549, read in
[arXiv:quant-ph/0612167v1](https://arxiv.org/pdf/quant-ph/0612167v1#page=5),
“1D Chains”, p. 2; Fig. 2 and its Bell-branch calculation, p. 5.
The paper credits entanglement swapping to [25], as attributed (not read); the unequal-link
formula is derived here. -/
theorem bell_attainment {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    RankOnePOVM bellVector ∧
      ∃ z : Q × Q → ℂ,
        (∀ k, LeftSuccess (endpointBranch p q (bellVector k)) (z k)) ∧
          successProbability z = 2 * min p q := by
  choose z h e using fun k : Q × Q ↦ attained (endpointBranch p q (bellVector k))
  refine ⟨bframe, z, h, ?_⟩; unfold successProbability; simp_rw [e, bell_smaller_weight hp hq]
  exact arithmetic hp hq

/-- **Product measurement at the repeater.** Each effect projects onto a pair of
computational labels, one from each middle qubit, rather than onto a Bell ket. -/
@[expose] def coordinateVector (k v : Q × Q) : ℂ :=
  if v = k then 1 else 0

/-- **Computational-basis measurement gives no singlet.** Measuring the two middle
qubits in their product Schmidt basis is a complete rank-one measurement, but every one-sided
successful filter has zero total singlet weight. Each outcome leaves at most one nonzero
endpoint amplitude, so none of its nonzero branches is entangled. -/
lemma coordinate_measurement_zero (p q : ℝ) :
    RankOnePOVM coordinateVector ∧
      ∀ z : Q × Q → ℂ, (∀ k, FilterSuccess (endpointBranch p q (coordinateVector k)) (z k)) →
        successProbability z = 0 := by
  constructor
  · constructor
    · intro k h; have hk := congrFun h k; simp [coordinateVector] at hk
    · intro i j; simp [coordinateVector, apply_ite]
  · intro z hz
    have e (k : Q × Q) : (endpointBranch p q (coordinateVector k)).det = 0 := by
      rcases k with ⟨u, v⟩
      rw [Matrix.det_fin_two]; simp only [pointE]
      fin_cases u <;> fin_cases v <;> norm_num [coordinateVector]
    have zero (k : Q × Q) : smallerWeight (endpointBranch p q (coordinateVector k)) = 0 := by
      obtain ⟨a, ⟨K, _, ha⟩, he⟩ := attained (endpointBranch p q (coordinateVector k))
      have det := congrArg Matrix.det ha
      rw [Matrix.det_mul, e, mul_zero, Matrix.det_smul] at det
      simp [Fintype.card_fin] at det
      have ha0 : a = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp det.symm
      rw [← he, ha0, map_zero]
    have zz (k : Q × Q) : normSq (z k) = 0 :=
      le_antisymm (zero k ▸ (criterion _ _).mp (hz k)) (Complex.normSq_nonneg _)
    simp [successProbability, zz]

end TwoLinkSwapping
