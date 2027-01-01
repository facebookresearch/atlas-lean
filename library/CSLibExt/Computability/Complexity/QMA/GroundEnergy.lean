/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis
import CSLibExt.Computability.Complexity.QMA.IdealPOVM
import CSLibExt.Computability.Complexity.QuantumGates.GateAction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Hermitian
import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Variational facts about the ground energy

The ground energy of a Hermitian matrix $H$ on $n$ qubits (its smallest eigenvalue) is the minimum
of the quadratic form $\operatorname{Re} \langle \psi, H \psi \rangle$ over unit vectors $\psi$:

* `groundEnergy_mul_sqNorm_le` and `groundEnergy_le_re_star_dotProduct`: the ground energy is a
  lower bound, in homogeneous form $E_0 \|\psi\|^2 \le \operatorname{Re} \langle \psi, H \psi
  \rangle$ for every vector and in normalized form for unit vectors;
* `exists_sqNorm_eq_one_re_star_dotProduct_eq`: some unit vector attains it;
* `groundEnergy_eq_of_forall_le`: these two properties characterize it.

Tensoring with an identity and permuting the computational basis does not change the ground
energy (`groundEnergy_submatrix_kronecker_one`). Every 2-local term whose qubits lie in a chosen
set of $k$ qubits is, up to such a permutation, the same term on $k$ qubits tensored with the
identity on the other qubits (`embedTerm_eq_submatrix_kronecker_one`); hence so is a Hamiltonian
all of whose terms act inside that set, and its ground energy is that of the Hamiltonian on the
$k$ qubits (`groundEnergy_hamiltonian_eq_of_support`).

For valid terms (positive semidefinite $4 \times 4$ matrices of Frobenius norm at most $1$), each
embedded term $\tilde h$ satisfies $0 \le \tilde h \le 1$ in the Loewner order
(`embedTerm_posSemidef`, `one_sub_embedTerm_posSemidef`). So the Hamiltonian of $m$ valid terms
is positive semidefinite (`hamiltonian_posSemidef`), its quadratic form is at most
$m \|\psi\|^2$ and its ground energy lies in $[0, m]$ (`groundEnergy_nonneg`,
`groundEnergy_hamiltonian_le_length`).

Sources: R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd edition, Cambridge University Press,
2013, Theorem 4.2.2 (Rayleigh quotient); J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1;
A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix

namespace Cslib.Complexity.Classes.QMA

open Cslib.Complexity.Classes.QuantumGates (qBit_eq_zero_of_le)

set_option autoImplicit false

/-! ### The variational characterization -/

/-- **The ground energy depends only on the matrix.** Equal Hermitian matrices have equal ground
energies, whatever proofs of Hermiticity are supplied. -/
theorem groundEnergy_congr {n : ℕ} {H H' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : H = H')
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) : groundEnergy H hH = groundEnergy H' hH' := by
  subst h
  rfl

/-- **The ground energy is at most every eigenvalue.** -/
theorem groundEnergy_le_eigenvalues {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) (i : Fin (2 ^ n)) : groundEnergy H hH ≤ hH.eigenvalues i := by
  classical
  unfold groundEnergy
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- **The ground energy is an eigenvalue.** -/
theorem exists_eigenvalues_eq_groundEnergy {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) : ∃ i, hH.eigenvalues i = groundEnergy H hH := by
  classical
  unfold groundEnergy
  let s := Finset.univ.image hH.eigenvalues
  have hs : s.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  exact ⟨i, hi⟩

-- Moving a matrix across the sesquilinear pairing.
private theorem star_dotProduct_mulVec_eq {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ w : ι → ℂ) :
    star ψ ⬝ᵥ (U *ᵥ w) = star (star U *ᵥ ψ) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]
  simp [star_eq_conjTranspose]

/-- **The ground energy bounds the quadratic form.** For a Hermitian $2^n \times 2^n$ complex
matrix $H$ with ground energy $E_0$ and every vector $\psi \in \mathbb{C}^{2^n}$, normalized or
not, $E_0 \|\psi\|^2 \le \operatorname{Re} \langle \psi, H \psi \rangle$. -/
theorem groundEnergy_mul_sqNorm_le {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) (ψ : Fin (2 ^ n) → ℂ) :
    groundEnergy H hH * sqNorm ψ ≤ (star ψ ⬝ᵥ (H *ᵥ ψ)).re := by
  set U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := ↑hH.eigenvectorUnitary with hU
  set φ := star U *ᵥ ψ with hφ
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hψ : ψ = U *ᵥ φ := by rw [hφ, mulVec_mulVec, hUU, one_mulVec]
  have hHψ : H *ᵥ ψ = U *ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ φ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  have hnorm : sqNorm ψ = ∑ i, Complex.normSq (φ i) := by
    rw [sqNorm_eq_re_star_dotProduct]
    conv_lhs => rw [show star ψ ⬝ᵥ ψ = star ψ ⬝ᵥ (U *ᵥ φ) by rw [← hψ]]
    rw [star_dotProduct_mulVec_eq, ← hφ]
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply]
  have hq : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ i, hH.eigenvalues i * Complex.normSq (φ i) := by
    rw [hHψ, star_dotProduct_mulVec_eq, ← hφ]
    simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply]
    ring
  rw [hnorm, hq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (groundEnergy_le_eigenvalues hH i) (Complex.normSq_nonneg _)

/-- **Variational lower bound.** For a Hermitian $2^n \times 2^n$ complex matrix $H$ with ground
energy $E_0$ and every unit vector $\psi$, $E_0 \le \operatorname{Re} \langle \psi, H \psi
\rangle$. -/
theorem groundEnergy_le_re_star_dotProduct {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {ψ : Fin (2 ^ n) → ℂ} (hψ : sqNorm ψ = 1) :
    groundEnergy H hH ≤ (star ψ ⬝ᵥ (H *ᵥ ψ)).re := by
  simpa [hψ] using groundEnergy_mul_sqNorm_le hH ψ

/-- **The ground energy is attained.** For a Hermitian $2^n \times 2^n$ complex matrix $H$ with
ground energy $E_0$, some unit vector $\psi$ (an eigenvector for $E_0$) has
$\operatorname{Re} \langle \psi, H \psi \rangle = E_0$. -/
theorem exists_sqNorm_eq_one_re_star_dotProduct_eq {n : ℕ}
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    ∃ ψ : Fin (2 ^ n) → ℂ, sqNorm ψ = 1 ∧ (star ψ ⬝ᵥ (H *ᵥ ψ)).re = groundEnergy H hH := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_groundEnergy hH
  refine ⟨⇑(hH.eigenvectorBasis i), ?_, ?_⟩
  · rw [sqNorm_eq_re_star_dotProduct, ← hH.eigenvectorUnitary_mulVec, star_dotProduct_mulVec_eq,
      mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]
    simp
  · rw [← hi, hH.eigenvalues_eq i]
    rfl

/-- **Variational characterization of the ground energy.** Let $H$ be a Hermitian
$2^n \times 2^n$ complex matrix and $e$ a real number such that
$e \|\psi\|^2 \le \operatorname{Re} \langle \psi, H \psi \rangle$ for every vector $\psi$ and
equality $\operatorname{Re} \langle \psi, H \psi \rangle = e$ holds for some unit vector $\psi$.
Then $e$ is the ground energy of $H$. -/
theorem groundEnergy_eq_of_forall_le {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {e : ℝ}
    (hle : ∀ ψ : Fin (2 ^ n) → ℂ, e * sqNorm ψ ≤ (star ψ ⬝ᵥ (H *ᵥ ψ)).re)
    (hatt : ∃ ψ : Fin (2 ^ n) → ℂ, sqNorm ψ = 1 ∧ (star ψ ⬝ᵥ (H *ᵥ ψ)).re = e) :
    groundEnergy H hH = e := by
  obtain ⟨ψ, hψ, he⟩ := hatt
  obtain ⟨φ, hφ, hg⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hH
  refine le_antisymm (he ▸ groundEnergy_le_re_star_dotProduct hH hψ) ?_
  simpa [hφ, hg] using hle φ

/-- **The ground energy of the zero matrix is zero.** -/
theorem groundEnergy_zero {n : ℕ} (h : (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).IsHermitian) :
    groundEnergy (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) h = 0 := by
  refine groundEnergy_eq_of_forall_le h (fun ψ => by simp) ?_
  obtain ⟨ψ, hψ, -⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq h
  exact ⟨ψ, hψ, by simp⟩

/-- **Positive semidefinite matrices have nonnegative ground energy.** -/
theorem groundEnergy_nonneg {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.PosSemidef) : 0 ≤ groundEnergy H hH.isHermitian := by
  obtain ⟨ψ, -, hq⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hH.isHermitian
  rw [← hq]
  exact (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg ψ)).1

/-! ### Tensoring with an identity -/

/-- **Quadratic form of a block-diagonal operator.** Let $A$ be a square complex matrix indexed by
$\iota$, let $e$ identify an index set $\kappa$ with $\iota \times R$, and let $B$ be
$A \otimes 1_R$ read through $e$. For a vector $\psi$ on $\kappa$, write $\psi_r$ for its slice
$i \mapsto \psi(e^{-1}(i, r))$. Then $\langle \psi, B \psi \rangle =
\sum_r \langle \psi_r, A \psi_r \rangle$. -/
theorem star_dotProduct_submatrix_kronecker_one_mulVec {κ ι R : Type*} [Fintype κ] [Fintype ι]
    [Fintype R] [DecidableEq R] (A : Matrix ι ι ℂ) (e : κ ≃ ι × R) (ψ : κ → ℂ) :
    star ψ ⬝ᵥ (((A ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e) *ᵥ ψ) =
      ∑ r, star (fun i => ψ (e.symm (i, r))) ⬝ᵥ (A *ᵥ fun i => ψ (e.symm (i, r))) := by
  simp only [dotProduct, mulVec, submatrix_apply, kroneckerMap_apply, Pi.star_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

-- The squared norm is the sum of the squared norms of the slices.
private theorem sqNorm_eq_sum_sqNorm_slice {m n : ℕ} {R : Type*} [Fintype R]
    (e : Fin (2 ^ n) ≃ Fin (2 ^ m) × R) (ψ : Fin (2 ^ n) → ℂ) :
    sqNorm ψ = ∑ r, sqNorm (fun i => ψ (e.symm (i, r))) := by
  simp only [sqNorm]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

/-- **Tensoring with an identity preserves the ground energy.** Let $A$ be a Hermitian
$2^m \times 2^m$ complex matrix, $R$ a nonempty finite set and $e$ a bijection between
$\{0, \dots, 2^n - 1\}$ and $\{0, \dots, 2^m - 1\} \times R$. The $2^n \times 2^n$ matrix
$A \otimes 1_R$, read through $e$, has the same ground energy as $A$. -/
theorem groundEnergy_submatrix_kronecker_one {m n : ℕ} {R : Type*} [Finite R] [DecidableEq R]
    [Nonempty R] {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : A.IsHermitian)
    (e : Fin (2 ^ n) ≃ Fin (2 ^ m) × R)
    (hH : ((A ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e).IsHermitian) :
    groundEnergy ((A ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e) hH = groundEnergy A hA := by
  have := Fintype.ofFinite R
  apply groundEnergy_eq_of_forall_le
  · intro ψ
    rw [sqNorm_eq_sum_sqNorm_slice e, Finset.mul_sum,
      star_dotProduct_submatrix_kronecker_one_mulVec, Complex.re_sum]
    exact Finset.sum_le_sum fun r _ => groundEnergy_mul_sqNorm_le hA _
  · classical
    obtain ⟨φ, hφ, hq⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hA
    obtain ⟨r₀⟩ := ‹Nonempty R›
    let ψ : Fin (2 ^ n) → ℂ := fun u => if (e u).2 = r₀ then φ (e u).1 else 0
    have hslice : ∀ r, (fun i => ψ (e.symm (i, r))) = if r = r₀ then φ else 0 := by
      intro r
      funext i
      by_cases h : r = r₀ <;> simp [ψ, h]
    refine ⟨ψ, ?_, ?_⟩
    · rw [sqNorm_eq_sum_sqNorm_slice e, Finset.sum_eq_single r₀]
      · rw [hslice r₀]
        simpa using hφ
      · intro r _ hr
        rw [hslice r]
        simp [hr, sqNorm]
      · simp
    · rw [star_dotProduct_submatrix_kronecker_one_mulVec, Complex.re_sum,
        Finset.sum_eq_single r₀]
      · rw [hslice r₀]
        simpa using hq
      · intro r _ hr
        rw [hslice r]
        simp [hr]
      · simp

/-! ### Terms supported on a set of qubits -/

-- Bit `q` of a basis index is the `q`-th coordinate of its binary expansion.
private theorem qBit_eq_finFunctionFinEquiv_symm {N : ℕ} (u : Fin (2 ^ N)) (q : Fin N) :
    qBit q.val u.val = finFunctionFinEquiv.symm u q := by
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

/-- **Splitting a register along a set of qubits.** For an injective map $\sigma$ from
$\{0, \dots, k - 1\}$ to the qubits $\{0, \dots, n - 1\}$, a basis index $u$ on $n$ qubits is
sent to the pair of the $k$-qubit index whose bit $q$ is bit $\sigma(q)$ of $u$, and of the bits
of $u$ at the qubits outside the image of $\sigma$. -/
def supportFun {k n : ℕ} (σ : Fin k → Fin n) (u : Fin (2 ^ n)) :
    Fin (2 ^ k) × ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) :=
  (finFunctionFinEquiv fun q => qBit (σ q).val u.val, fun p => qBit p.val.val u.val)

/-- **Bits of the first component of the split.** Bit $q$ of the $k$-qubit index is bit
$\sigma(q)$ of the original index. -/
theorem qBit_supportFun_fst {k n : ℕ} (σ : Fin k → Fin n) (u : Fin (2 ^ n)) (q : Fin k) :
    qBit q.val (supportFun σ u).1.val = qBit (σ q).val u.val := by
  rw [qBit_eq_finFunctionFinEquiv_symm]
  simp [supportFun]

/-- **The split of a register is a bijection.** For injective $\sigma$, the split of basis
indices along the image of $\sigma$ is a bijection; the second factor has $2^{n-k}$ elements. -/
theorem bijective_supportFun {k n : ℕ} {σ : Fin k → Fin n} (hσ : Function.Injective σ) :
    Function.Bijective (supportFun σ) := by
  have hinj : Function.Injective (supportFun σ) := by
    intro u v h
    apply QuantumGates.fin_eq_of_qBit_eq
    intro m hm
    by_cases hS : (⟨m, hm⟩ : Fin n) ∈ Finset.univ.image σ
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hS
      have h' := congrArg (fun w => qBit q.val w.1.val) h
      simp only [qBit_supportFun_fst, hq] at h'
      exact h'
    · exact congrFun (congrArg Prod.snd h) ⟨⟨m, hm⟩, hS⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective σ hσ
  have hc : Fintype.card {p : Fin n // p ∉ Finset.univ.image σ} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ hσ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_fin,
    Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' hk]

/-- **The split of a register as an equivalence.** -/
noncomputable def supportEquiv {k n : ℕ} (σ : Fin k → Fin n) (hσ : Function.Injective σ) :
    Fin (2 ^ n) ≃ Fin (2 ^ k) × ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) :=
  Equiv.ofBijective _ (bijective_supportFun hσ)

/-- **Applying the split equivalence.** -/
theorem supportEquiv_apply {k n : ℕ} (σ : Fin k → Fin n) (hσ : Function.Injective σ)
    (u : Fin (2 ^ n)) : supportEquiv σ hσ u = supportFun σ u := rfl

-- Two indices agree off the term's qubits iff their splits agree off the relabeled qubits and on
-- every spectator qubit.
private theorem embedTerm_cond_iff {k n : ℕ} {σ : Fin k → Fin n} (hσ : Function.Injective σ)
    (a b : Fin k) (u v : Fin (2 ^ n)) :
    (∀ m, m ≠ (σ a).val → m ≠ (σ b).val → qBit m u.val = qBit m v.val) ↔
      (∀ m, m ≠ a.val → m ≠ b.val →
        qBit m (supportFun σ u).1.val = qBit m (supportFun σ v).1.val) ∧
      (supportFun σ u).2 = (supportFun σ v).2 := by
  constructor
  · intro hP
    refine ⟨fun m ha hb => ?_, funext fun p => ?_⟩
    · rcases lt_or_ge m k with hm | hm
      · have hq := qBit_supportFun_fst σ u ⟨m, hm⟩
        have hq' := qBit_supportFun_fst σ v ⟨m, hm⟩
        simp only at hq hq'
        rw [hq, hq']
        refine hP _ (fun h => ha ?_) (fun h => hb ?_)
        · exact congrArg Fin.val (hσ (Fin.ext h))
        · exact congrArg Fin.val (hσ (Fin.ext h))
      · rw [qBit_eq_zero_of_le _ hm, qBit_eq_zero_of_le _ hm]
    · have hpa : p.val ≠ σ a := fun h => p.property (h ▸ Finset.mem_image_of_mem σ
        (Finset.mem_univ a))
      have hpb : p.val ≠ σ b := fun h => p.property (h ▸ Finset.mem_image_of_mem σ
        (Finset.mem_univ b))
      exact hP p.val.val (fun h => hpa (Fin.ext h)) (fun h => hpb (Fin.ext h))
  · rintro ⟨hQ, hS⟩ m ha hb
    rcases lt_or_ge m n with hm | hm
    · by_cases hmS : (⟨m, hm⟩ : Fin n) ∈ Finset.univ.image σ
      · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmS
        have h := hQ q.val (fun h => ha (by rw [← Fin.ext h, hq])) (fun h => hb (by
          rw [← Fin.ext h, hq]))
        rw [qBit_supportFun_fst, qBit_supportFun_fst, hq] at h
        exact h
      · exact congrFun hS ⟨⟨m, hm⟩, hmS⟩
    · rw [qBit_eq_zero_of_le _ hm, qBit_eq_zero_of_le _ hm]

/-- **A term on a set of qubits is a relabeled term tensored with the identity.** Let $\sigma$
be an injective map from $\{0, \dots, k - 1\}$ to the qubits $\{0, \dots, n - 1\}$, and let a
2-local term act on qubits $\sigma(a)$ and $\sigma(b)$. Its embedding into $n$ qubits equals,
through the split of the register along the image of $\sigma$, the embedding into $k$ qubits of
the same entries acting on qubits $a$ and $b$, tensored with the identity on the other $n - k$
qubits. -/
theorem embedTerm_eq_submatrix_kronecker_one {k n : ℕ} (σ : Fin k → Fin n)
    (hσ : Function.Injective σ) (t : LocalTerm) (a b : Fin k) (ha : t.1 = (σ a).val)
    (hb : t.2.1 = (σ b).val) :
    embedTerm n t = (embedTerm k (a.val, b.val, t.2.2) ⊗ₖ
      (1 : Matrix ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) _ ℂ)).submatrix
        (supportEquiv σ hσ) (supportEquiv σ hσ) := by
  obtain ⟨i, j, es⟩ := t
  simp only at ha hb
  subst ha hb
  ext u v
  simp only [submatrix_apply, kroneckerMap_apply, supportEquiv_apply, embedTerm,
    qBit_supportFun_fst]
  have hiff := embedTerm_cond_iff hσ a b u v
  split_ifs with hP hQ hQ
  · rw [(hiff.mp hP).2, one_apply_eq, mul_one]
  · exact absurd (hiff.mp hP).1 hQ
  · have hS : (supportFun σ u).2 ≠ (supportFun σ v).2 := fun hS => hP (hiff.mpr ⟨hQ, hS⟩)
    rw [one_apply_ne hS, mul_zero]
  · rw [zero_mul]

/-- **Hamiltonian of no terms.** -/
theorem hamiltonian_nil (n : ℕ) : hamiltonian n [] = 0 := rfl

/-- **Hamiltonian of a nonempty list of terms.** -/
theorem hamiltonian_cons (n : ℕ) (t : LocalTerm) (ts : List LocalTerm) :
    hamiltonian n (t :: ts) = embedTerm n t + hamiltonian n ts := by
  simp only [hamiltonian, ← List.sum_eq_foldl, List.map_cons, List.sum_cons]

/-- **A Hamiltonian on a set of qubits is a relabeled Hamiltonian tensored with the identity.**
Let $\sigma$ be an injective map from $\{0, \dots, k - 1\}$ to the qubits $\{0, \dots, n - 1\}$
and $f$ a map on terms that sends each term of the list, acting on qubits $\sigma(a)$ and
$\sigma(b)$, to the term with the same entries acting on qubits $a$ and $b$. Through the split of
the register along the image of $\sigma$, the Hamiltonian of the list on $n$ qubits equals the
Hamiltonian of the image list on $k$ qubits tensored with the identity on the other qubits. -/
theorem hamiltonian_eq_submatrix_kronecker_one {k n : ℕ} (σ : Fin k → Fin n)
    (hσ : Function.Injective σ) (terms : List LocalTerm) (f : LocalTerm → LocalTerm)
    (hf : ∀ t ∈ terms, ∃ a b : Fin k, t.1 = (σ a).val ∧ t.2.1 = (σ b).val ∧
      f t = (a.val, b.val, t.2.2)) :
    hamiltonian n terms = (hamiltonian k (terms.map f) ⊗ₖ
      (1 : Matrix ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) _ ℂ)).submatrix
        (supportEquiv σ hσ) (supportEquiv σ hσ) := by
  induction terms with
  | nil => simp [hamiltonian_nil]
  | cons t ts ih =>
    obtain ⟨a, b, ha, hb, hft⟩ := hf t List.mem_cons_self
    rw [hamiltonian_cons, List.map_cons, hamiltonian_cons, add_kronecker, submatrix_add,
      ih fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'), hft,
      embedTerm_eq_submatrix_kronecker_one σ hσ t a b ha hb]
    rfl

/-- **Ground energy of a Hamiltonian on a set of qubits.** Let $\sigma$ be an injective map from
$k$ qubits to $n$ qubits, and let the relabeling $f$ send every term of the list, acting on
qubits $\sigma(a)$ and $\sigma(b)$, to the same matrix on qubits $a$ and $b$. Then the
Hamiltonian of the list on $n$ qubits and the Hamiltonian of the relabeled list on $k$ qubits
have the same ground energy. -/
theorem groundEnergy_hamiltonian_eq_of_support {k n : ℕ} (σ : Fin k → Fin n)
    (hσ : Function.Injective σ) (terms : List LocalTerm) (f : LocalTerm → LocalTerm)
    (hf : ∀ t ∈ terms, ∃ a b : Fin k, t.1 = (σ a).val ∧ t.2.1 = (σ b).val ∧
      f t = (a.val, b.val, t.2.2))
    (h₁ : (hamiltonian n terms).IsHermitian) (h₂ : (hamiltonian k (terms.map f)).IsHermitian) :
    groundEnergy (hamiltonian n terms) h₁ = groundEnergy (hamiltonian k (terms.map f)) h₂ := by
  have h := hamiltonian_eq_submatrix_kronecker_one σ hσ terms f hf
  rw [groundEnergy_congr h h₁ (h ▸ h₁)]
  exact groundEnergy_submatrix_kronecker_one h₂ _ _

/-! ### Valid terms -/

-- A complex matrix of Frobenius norm at most `1` has quadratic form at most the squared norm.
private theorem re_star_dotProduct_mulVec_le_of_frobenius {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : ∑ p, ∑ q, ((M p q).re ^ 2 + (M p q).im ^ 2) ≤ 1) (x : ι → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  have h1 : (star x ⬝ᵥ (M *ᵥ x)).re ≤ ∑ p, ∑ q, ‖M p q‖ * (‖x p‖ * ‖x q‖) := by
    calc (star x ⬝ᵥ (M *ᵥ x)).re ≤ ‖star x ⬝ᵥ (M *ᵥ x)‖ := Complex.re_le_norm _
      _ ≤ ∑ p, ‖star (x p) * ∑ q, M p q * x q‖ := by
          simp only [dotProduct, mulVec, Pi.star_apply]
          exact norm_sum_le _ _
      _ ≤ ∑ p, ‖x p‖ * ∑ q, ‖M p q‖ * ‖x q‖ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_star]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ = ∑ p, ∑ q, ‖M p q‖ * (‖x p‖ * ‖x q‖) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  have h2 : (star x ⬝ᵥ x).re = ∑ p, ‖x p‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  set S := ∑ p, ∑ q, ‖M p q‖ * (‖x p‖ * ‖x q‖)
  set T := ∑ p, ‖x p‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
  have hT : 0 ≤ T := Finset.sum_nonneg fun p _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun pq => ‖M pq.1 pq.2‖) (fun pq => ‖x pq.1‖ * ‖x pq.2‖)
  simp only [Fintype.sum_prod_type] at hcs
  have hM' : ∑ p, ∑ q, ‖M p q‖ ^ 2 ≤ 1 := by
    have hsq : ∀ p q, ‖M p q‖ ^ 2 = (M p q).re ^ 2 + (M p q).im ^ 2 := fun p q => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [hsq]
    exact hM
  have hx' : ∑ p, ∑ q, (‖x p‖ * ‖x q‖) ^ 2 = T ^ 2 := by
    simp only [mul_pow, T, sq (∑ p, ‖x p‖ ^ 2), Finset.sum_mul_sum]
  rw [hx'] at hcs
  have hST : S ^ 2 ≤ T ^ 2 := by
    calc S ^ 2 ≤ (∑ p, ∑ q, ‖M p q‖ ^ 2) * T ^ 2 := hcs
      _ ≤ 1 * T ^ 2 := mul_le_mul_of_nonneg_right hM' (by positivity)
      _ = T ^ 2 := one_mul _
  rw [h2]
  exact h1.trans ((pow_le_pow_iff_left₀ hS hT two_ne_zero).mp hST)

-- A Hermitian matrix of Frobenius norm at most `1` lies below the identity.
private theorem one_sub_posSemidef_of_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hMh : M.IsHermitian)
    (hM : ∑ p, ∑ q, ((M p q).re ^ 2 + (M p q).im ^ 2) ≤ 1) : (1 - M).PosSemidef := by
  have hH : (1 - M).IsHermitian := isHermitian_one.sub hMh
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  refine Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
  exact re_star_dotProduct_mulVec_le_of_frobenius M hM x

-- The pair of the two low bits of a 2-qubit index.
private def pairIndex (s : Fin (2 ^ 2)) : Fin 2 × Fin 2 := (qBit 0 s.val, qBit 1 s.val)

private theorem pairIndex_injective : Function.Injective pairIndex := by
  intro s t h
  simp only [pairIndex, Prod.mk.injEq] at h
  apply QuantumGates.fin_eq_of_qBit_eq
  intro m hm
  interval_cases m
  · exact h.1
  · exact h.2

-- On two qubits, a term on qubits `0` and `1` is its matrix read through the bit pairs.
private theorem embedTerm_two (es : List (RatEnc × RatEnc)) :
    embedTerm 2 (0, 1, es) = (matrixOfEntries es).submatrix pairIndex pairIndex := by
  ext s t
  have hP : ∀ m, m ≠ 0 → m ≠ 1 → qBit m s.val = qBit m t.val := fun m h0 h1 => by
    rw [qBit_eq_zero_of_le _ (by omega), qBit_eq_zero_of_le _ (by omega)]
  simp only [embedTerm, submatrix_apply, pairIndex]
  exact ite_eq_left hP

-- A valid term is its matrix, read through bit pairs and tensored with the identity.
private theorem embedTerm_eq_of_valid {n : ℕ} {t : LocalTerm} (h : localTermValid n t) :
    ∃ (σ : Fin 2 → Fin n) (hσ : Function.Injective σ),
      embedTerm n t = ((matrixOfEntries t.2.2).submatrix pairIndex pairIndex ⊗ₖ
        (1 : Matrix ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) _ ℂ)).submatrix
          (supportEquiv σ hσ) (supportEquiv σ hσ) := by
  obtain ⟨hij, hjn, -⟩ := h
  let σ : Fin 2 → Fin n := ![⟨t.1, hij.trans hjn⟩, ⟨t.2.1, hjn⟩]
  have hσ : Function.Injective σ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [σ, Fin.ext_iff] <;> omega
  refine ⟨σ, hσ, ?_⟩
  rw [embedTerm_eq_submatrix_kronecker_one σ hσ t 0 1 rfl rfl]
  exact congrArg (fun A => (A ⊗ₖ _).submatrix _ _) (embedTerm_two t.2.2)

/-- **Valid terms embed as positive semidefinite matrices.** For a 2-local term valid on $n$
qubits, its embedding $\tilde h$ into $n$ qubits is positive semidefinite. -/
theorem embedTerm_posSemidef {n : ℕ} {t : LocalTerm} (h : localTermValid n t) :
    (embedTerm n t).PosSemidef := by
  obtain ⟨σ, hσ, he⟩ := embedTerm_eq_of_valid h
  rw [he]
  exact ((h.2.2.2.2.1.submatrix pairIndex).kronecker PosSemidef.one).submatrix _

/-- **Valid terms embed below the identity.** For a 2-local term valid on $n$ qubits, with
embedding $\tilde h$ into $n$ qubits, the matrix $1 - \tilde h$ is positive semidefinite: the
term matrix has Frobenius norm, hence operator norm, at most $1$. -/
theorem one_sub_embedTerm_posSemidef {n : ℕ} {t : LocalTerm} (h : localTermValid n t) :
    (1 - embedTerm n t).PosSemidef := by
  classical
  obtain ⟨σ, hσ, he⟩ := embedTerm_eq_of_valid h
  have hM := one_sub_posSemidef_of_frobenius h.2.2.2.2.1.isHermitian
    (by simpa [Fintype.sum_prod_type] using h.2.2.2.2.2)
  have h1 : 1 - (matrixOfEntries t.2.2).submatrix pairIndex pairIndex =
      (1 - matrixOfEntries t.2.2).submatrix pairIndex pairIndex := by
    rw [← submatrix_one pairIndex pairIndex_injective]
    rfl
  have h2 : 1 - embedTerm n t = ((1 - matrixOfEntries t.2.2).submatrix pairIndex pairIndex ⊗ₖ
      (1 : Matrix ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) _ ℂ)).submatrix
        (supportEquiv σ hσ) (supportEquiv σ hσ) := by
    rw [he, ← h1, ← submatrix_one_equiv (supportEquiv σ hσ), ← one_kronecker_one]
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.sub_apply, submatrix_apply, kroneckerMap_apply, sub_mul]
  rw [h2]
  exact ((hM.submatrix pairIndex).kronecker PosSemidef.one).submatrix _

/-- **Hamiltonians of valid terms are positive semidefinite.** If every term of a list is valid
on $n$ qubits, the Hamiltonian of the list on $n$ qubits is positive semidefinite, in particular
Hermitian. -/
theorem hamiltonian_posSemidef {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) : (hamiltonian n terms).PosSemidef := by
  rw [hamiltonian_eq_sum_embedTerm]
  exact posSemidef_sum _ fun j _ => embedTerm_posSemidef (h _ (List.getElem_mem _))

/-- **Upper bound on the energy.** If every term of a list of $m$ terms is valid on $n$ qubits,
the Hamiltonian $H$ of the list satisfies $\operatorname{Re} \langle \psi, H \psi \rangle \le
m \|\psi\|^2$ for every vector $\psi$. -/
theorem re_star_dotProduct_hamiltonian_mulVec_le {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) (ψ : Fin (2 ^ n) → ℂ) :
    (star ψ ⬝ᵥ (hamiltonian n terms *ᵥ ψ)).re ≤ terms.length * sqNorm ψ := by
  rw [hamiltonian_eq_sum_embedTerm, sum_mulVec, dotProduct_sum, Complex.re_sum]
  calc ∑ j : Fin terms.length, (star ψ ⬝ᵥ (embedTerm n terms[j] *ᵥ ψ)).re
      ≤ ∑ _j : Fin terms.length, sqNorm ψ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := (one_sub_embedTerm_posSemidef
          (h _ (List.getElem_mem j.isLt))).dotProduct_mulVec_nonneg ψ
        have h2 := (Complex.nonneg_iff.mp h1).1
        rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re,
          ← sqNorm_eq_re_star_dotProduct] at h2
        exact sub_nonneg.mp h2
    _ = terms.length * sqNorm ψ := by simp

/-- **The ground energy is at most the number of terms.** If every term of a list of $m$ terms
is valid on $n$ qubits, the Hamiltonian of the list has ground energy at most $m$. -/
theorem groundEnergy_hamiltonian_le_length {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) (hH : (hamiltonian n terms).IsHermitian) :
    groundEnergy (hamiltonian n terms) hH ≤ terms.length := by
  obtain ⟨ψ, hψ, hq⟩ := exists_sqNorm_eq_one_re_star_dotProduct_eq hH
  rw [← hq]
  simpa [hψ] using re_star_dotProduct_hamiltonian_mulVec_le h ψ

end Cslib.Complexity.Classes.QMA
