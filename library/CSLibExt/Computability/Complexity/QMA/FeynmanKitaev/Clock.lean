/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PerLabelMeasurement
public import CSLibExt.Computability.Complexity.QuantumGates.CircuitMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Local operators and the unary clock of the Feynman–Kitaev construction

The Feynman–Kitaev Hamiltonian lives on $N$ system qubits followed by $T$ clock qubits, and every
term is a local operator on at most five of them, embedded with `embedLocal`. This file collects
the algebra of such embeddings and the clock register.

* Embedding is linear, multiplicative for injective addresses below the register size, and
  commutes with the conjugate transpose (`embedLocal_mul`, `embedLocal_conjTranspose`); hence
  embedded Gram operators $B^\dagger B$ are positive semidefinite.
* A *product term* acts on system addresses $a$ and clock addresses $b$ with a Kronecker product
  $A \otimes B$ (`localKron`) at the addresses $a, N + b$ (`prodAddr`). Its entries and its action
  on product states factor (`embedLocal_prodAddr_qubitSplit`,
  `embedLocal_prodAddr_mulVec_tensorProd`).
* The unary clock state at time $t \le T$ is the basis state $1^t 0^{T - t}$ of $T$ qubits
  (`clockState`), with index $2^t - 1$. A clock basis state avoids the forbidden pattern $0, 1$ on
  every adjacent pair exactly when it is unary (`forall_not_forbidden_iff_exists_unary`).
* The transition at time $t$ inspects the clock window $t - 2, t - 1, t$ (the existing ones,
  `clockWindow`); outer products of window patterns act on unary states as the operators
  $|t\rangle\langle t|$, $|t-1\rangle\langle t-1|$, $|t\rangle\langle t-1|$ and
  $|t-1\rangle\langle t|$ (`windowProj_mulVec_clockState` and its companions).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180),
Section 2.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-! ## Algebra of embedded local operators -/

section EmbedLocal

variable {k : ℕ}

/-- **Embedding of the identity.** The identity on the addressed qubits embeds as the identity
matrix, for every address map. -/
theorem embedLocal_one (N : ℕ) (addr : Fin k → ℕ) : embedLocal N addr 1 = 1 := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [embedLocal]
  · simp only [embedLocal, Matrix.one_apply, hst, ite_false]
    split_ifs with h h2
    · exact absurd (eq_of_agree h h2) hst
    · rfl
    · rfl

/-- **Embedding of a diagonal operator.** A diagonal operator on the addressed qubits embeds as
the diagonal matrix whose entry at a basis index $s$ is the diagonal entry at the addressed bits
of $s$. -/
theorem embedLocal_diagonal (N : ℕ) (addr : Fin k → ℕ) (d : (Fin k → ZMod 2) → ℂ) :
    embedLocal N addr (Matrix.diagonal d) =
      Matrix.diagonal fun s : Fin (2 ^ N) => d (localBits addr s.val) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [embedLocal]
  · simp only [embedLocal, Matrix.diagonal_apply, hst, ite_false]
    split_ifs with h h2
    · exact absurd (eq_of_agree h h2) hst
    · rfl
    · rfl

/-- **Embedding commutes with the conjugate transpose.** -/
theorem embedLocal_conjTranspose (N : ℕ) (addr : Fin k → ℕ)
    (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    (embedLocal N addr A)ᴴ = embedLocal N addr Aᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, embedLocal]
  by_cases h : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q t.val = qBit q s.val
  · have h' : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val :=
      fun q hq => (h q hq).symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val :=
      fun h' => h fun q hq => (h' q hq).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- **Embedding preserves subtraction.** -/
theorem embedLocal_sub (N : ℕ) (addr : Fin k → ℕ)
    (A B : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    embedLocal N addr (A - B) = embedLocal N addr A - embedLocal N addr B := by
  ext s t
  by_cases h : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val
  · simp only [embedLocal, Matrix.sub_apply, ite_eq_left h]
  · simp only [embedLocal, Matrix.sub_apply, ite_eq_right h, sub_zero]

/-! ### Fibers of the addressed bits -/

-- A sum over basis indices of a function vanishing off the fiber of `s` is a sum over the
-- values of the addressed bits.
private theorem fk_sum_fiber {N : ℕ} {addr : Fin k → ℕ}
    (haddr : Function.Injective addr) (hlt : ∀ i, addr i < N) (s : Fin (2 ^ N))
    (F : Fin (2 ^ N) → ℂ)
    (hF : ∀ u, ¬ (∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q u.val) → F u = 0) :
    ∑ u, F u = ∑ x, F (fiberIndex addr s x) := by
  classical
  have hvan : ∀ u ∈ (Finset.univ : Finset (Fin (2 ^ N))),
      u ∉ Finset.image (fiberIndex addr s) Finset.univ → F u = 0 := by
    intro u _ hu
    by_cases h1 : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q u.val
    · exact absurd (Finset.mem_image.mpr ⟨localBits addr u.val, Finset.mem_univ _,
        (fiberIndex_cover haddr hlt s u h1).symm⟩) hu
    · exact hF u h1
  rw [← Finset.sum_subset (Finset.subset_univ _) hvan,
    Finset.sum_image fun x _ y _ hxy => fiberIndex_injective haddr hlt s hxy]

/-- **Embedding is multiplicative.** For an injective address map with values below $N$, the
embedding of a product of local operators is the product of their embeddings. -/
theorem embedLocal_mul {N : ℕ} {addr : Fin k → ℕ}
    (haddr : Function.Injective addr) (hlt : ∀ i, addr i < N)
    (A B : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    embedLocal N addr (A * B) = embedLocal N addr A * embedLocal N addr B := by
  ext s t
  rw [Matrix.mul_apply, fk_sum_fiber haddr hlt s _ fun u hu => by
    simp only [embedLocal, ite_eq_right hu, zero_mul]]
  have hag : ∀ x, ((∀ q : ℕ, (∀ i, addr i ≠ q) →
      qBit q (fiberIndex addr s x).val = qBit q t.val) ↔
      ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val) := by
    intro x
    constructor
    · intro h q hq
      exact (fiberIndex_agree addr s x q hq).trans (h q hq)
    · intro h q hq
      exact (fiberIndex_agree addr s x q hq).symm.trans (h q hq)
  simp only [embedLocal, ite_eq_left (fiberIndex_agree addr s _), fiberIndex_localBits haddr hlt,
    Matrix.mul_apply]
  by_cases hst : ∀ q : ℕ, (∀ i, addr i ≠ q) → qBit q s.val = qBit q t.val
  · rw [ite_eq_left hst]
    exact Finset.sum_congr rfl fun x _ => by rw [ite_eq_left ((hag x).mpr hst)]
  · rw [ite_eq_right hst]
    exact (Finset.sum_eq_zero fun x _ => by
      rw [ite_eq_right fun h => hst ((hag x).mp h), mul_zero]).symm

/-- **Embedded Gram operators are positive semidefinite.** For an injective address map with
values below $N$, the embedding of a local operator of the form $B^\dagger B$ is positive
semidefinite. -/
theorem embedLocal_posSemidef_of_eq_conjTranspose_mul_self {N : ℕ} {addr : Fin k → ℕ}
    (haddr : Function.Injective addr) (hlt : ∀ i, addr i < N)
    {A B : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ} (hA : A = Bᴴ * B) :
    (embedLocal N addr A).PosSemidef := by
  rw [hA, embedLocal_mul haddr hlt, ← embedLocal_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end EmbedLocal

/-! ## Product terms: a system operator tensored with a clock operator -/

section ProdTerm

variable {k l : ℕ}

/-- **Kronecker product of local operators.** For a $2^k \times 2^k$ operator $A$ and a
$2^l \times 2^l$ operator $B$, both indexed by bit vectors, the $2^{k+l} \times 2^{k+l}$ operator
$A \otimes B$ indexed by the concatenated bit vectors: its entry at $(y, z)$ is
$A_{y', z'} B_{y'', z''}$, where $y'$ and $y''$ are the first $k$ and the last $l$ bits of $y$. -/
noncomputable def localKron (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) :
    Matrix (Fin (k + l) → ZMod 2) (Fin (k + l) → ZMod 2) ℂ :=
  (A ⊗ₖ B).submatrix (Fin.appendEquiv k l).symm (Fin.appendEquiv k l).symm

theorem localKron_apply (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) (y z : Fin (k + l) → ZMod 2) :
    localKron A B y z =
      A (fun i => y (Fin.castAdd l i)) (fun i => z (Fin.castAdd l i)) *
        B (fun j => y (Fin.natAdd k j)) (fun j => z (Fin.natAdd k j)) := by
  simp [localKron, Fin.appendEquiv_symm_apply, Matrix.kroneckerMap_apply]

theorem localKron_mul (A C : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B D : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) :
    localKron A B * localKron C D = localKron (A * C) (B * D) := by
  rw [localKron, localKron, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

theorem localKron_conjTranspose (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) :
    (localKron A B)ᴴ = localKron Aᴴ Bᴴ := by
  rw [localKron, localKron, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

theorem localKron_add_right (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B C : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) :
    localKron A (B + C) = localKron A B + localKron A C := by
  ext y z
  simp only [localKron_apply, Matrix.add_apply, mul_add]

theorem localKron_posSemidef {A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ}
    {B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (localKron A B).PosSemidef :=
  (hA.kronecker hB).submatrix _

/-- **Addresses of a product term.** For $N$ system qubits, system addresses
$a_0, \dots, a_{k-1}$ and clock addresses $b_0, \dots, b_{l-1}$, the addresses
$a_0, \dots, a_{k-1}, N + b_0, \dots, N + b_{l-1}$ in the register of $N$ system qubits followed by
the clock qubits. -/
def prodAddr (N : ℕ) (a : Fin k → ℕ) (b : Fin l → ℕ) : Fin (k + l) → ℕ :=
  Fin.append a fun j => N + b j

theorem prodAddr_injective {N : ℕ} {a : Fin k → ℕ} {b : Fin l → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) (haN : ∀ i, a i < N) :
    Function.Injective (prodAddr N a b) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [prodAddr, Fin.append_left] at hij
      rw [ha hij]
    | right j =>
      simp only [prodAddr, Fin.append_left, Fin.append_right] at hij
      have := haN i
      omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [prodAddr, Fin.append_left, Fin.append_right] at hij
      have := haN j
      omega
    | right j =>
      simp only [prodAddr, Fin.append_right] at hij
      rw [hb (show b i = b j by omega)]

theorem prodAddr_lt {N T : ℕ} {a : Fin k → ℕ} {b : Fin l → ℕ}
    (haN : ∀ i, a i < N) (hbT : ∀ j, b j < T) (i : Fin (k + l)) :
    prodAddr N a b i < N + T := by
  induction i using Fin.addCases with
  | left i =>
    simp only [prodAddr, Fin.append_left]
    have := haN i
    omega
  | right j =>
    simp only [prodAddr, Fin.append_right]
    have := hbT j
    omega

/-- **Low bits of a split index.** For $r < N$, bit $r$ of $p + 2^N q$ is bit $r$ of $p$. -/
theorem qBit_add_two_pow_mul_low {N r : ℕ} (p q : ℕ) (hr : r < N) :
    qBit r (p + 2 ^ N * q) = qBit r p := by
  apply Fin.ext
  simp only [qBit]
  have h2N : (2 : ℕ) ^ N = 2 ^ r * 2 ^ (N - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr.le]
  have hev : 2 ∣ 2 ^ (N - r) * q :=
    Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) q
  rw [h2N, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  obtain ⟨c, hc⟩ := hev
  rw [hc]
  omega

/-- **High bits of a split index.** For $p < 2^N$, bit $N + r$ of $p + 2^N q$ is bit $r$ of
$q$. -/
theorem qBit_add_two_pow_mul_high {N : ℕ} (p q r : ℕ) (hp : p < 2 ^ N) :
    qBit (N + r) (p + 2 ^ N * q) = qBit r q := by
  apply Fin.ext
  simp only [qBit]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hp, zero_add]

/-- **Bits above the width vanish.** For $p < 2^N$ and $r \ge N$, bit $r$ of $p$ is $0$. -/
theorem qBit_eq_zero_of_lt_two_pow {N r : ℕ} (p : ℕ) (hp : p < 2 ^ N) (hr : N ≤ r) :
    qBit r p = 0 := by
  apply Fin.ext
  simp only [qBit]
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hr))]
  rfl

/-- **Product terms factor.** Let every system address $a_i$ be below $N$. At basis indices
$p + 2^N q$ and $p' + 2^N q'$ of $N + T$ qubits, with $p, p'$ the system parts and $q, q'$ the
clock parts, the embedding of $A \otimes B$ at the addresses $a$ and $N + b$ is the product of the
embedding of $A$ at $a$ on $N$ qubits at $(p, p')$ and of the embedding of $B$ at $b$ on $T$ qubits
at $(q, q')$. -/
theorem embedLocal_prodAddr_qubitSplit {N T : ℕ} {a : Fin k → ℕ} {b : Fin l → ℕ}
    (haN : ∀ i, a i < N) (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) (p p' : Fin (2 ^ N))
    (q q' : Fin (2 ^ T)) :
    embedLocal (N + T) (prodAddr N a b) (localKron A B) (qubitSplit N T (p, q))
        (qubitSplit N T (p', q')) =
      embedLocal N a A p p' * embedLocal T b B q q' := by
  have hlow : ∀ (u : Fin (2 ^ N)) (v : Fin (2 ^ T)),
      (fun i => localBits (prodAddr N a b) (qubitSplit N T (u, v)).val (Fin.castAdd l i)) =
        localBits a u.val := by
    intro u v
    funext i
    simp only [localBits, prodAddr, Fin.append_left, qubitSplit_apply_val,
      qBit_add_two_pow_mul_low _ _ (haN i)]
  have hhigh : ∀ (u : Fin (2 ^ N)) (v : Fin (2 ^ T)),
      (fun j => localBits (prodAddr N a b) (qubitSplit N T (u, v)).val (Fin.natAdd k j)) =
        localBits b v.val := by
    intro u v
    funext j
    simp only [localBits, prodAddr, Fin.append_right, qubitSplit_apply_val,
      qBit_add_two_pow_mul_high _ _ _ u.isLt]
  have hag : (∀ r : ℕ, (∀ i, prodAddr N a b i ≠ r) →
        qBit r (qubitSplit N T (p, q)).val = qBit r (qubitSplit N T (p', q')).val) ↔
      (∀ r : ℕ, (∀ i, a i ≠ r) → qBit r p.val = qBit r p'.val) ∧
        (∀ r : ℕ, (∀ j, b j ≠ r) → qBit r q.val = qBit r q'.val) := by
    simp only [qubitSplit_apply_val]
    constructor
    · intro h
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · by_cases hrN : r < N
        · have := h r fun i => by
            induction i using Fin.addCases with
            | left i => simpa [prodAddr] using hr i
            | right j => simp only [prodAddr, Fin.append_right]; omega
          rwa [qBit_add_two_pow_mul_low _ _ hrN, qBit_add_two_pow_mul_low _ _ hrN] at this
        · rw [qBit_eq_zero_of_lt_two_pow _ p.isLt (not_lt.mp hrN),
            qBit_eq_zero_of_lt_two_pow _ p'.isLt (not_lt.mp hrN)]
      · have := h (N + r) fun i => by
          induction i using Fin.addCases with
          | left i => simp only [prodAddr, Fin.append_left]; have := haN i; omega
          | right j => simp only [prodAddr, Fin.append_right]; have := hr j; omega
        rwa [qBit_add_two_pow_mul_high _ _ _ p.isLt,
          qBit_add_two_pow_mul_high _ _ _ p'.isLt] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrN : r < N
      · rw [qBit_add_two_pow_mul_low _ _ hrN, qBit_add_two_pow_mul_low _ _ hrN]
        exact h1 r fun i => by simpa [prodAddr] using hr (Fin.castAdd l i)
      · obtain ⟨r', rfl⟩ : ∃ r', r = N + r' := ⟨r - N, by omega⟩
        rw [qBit_add_two_pow_mul_high _ _ _ p.isLt, qBit_add_two_pow_mul_high _ _ _ p'.isLt]
        exact h2 r' fun j hj => hr (Fin.natAdd k j) (by simp [prodAddr, hj])
  simp only [embedLocal, localKron_apply, hlow, hhigh]
  by_cases h1 : ∀ r : ℕ, (∀ i, a i ≠ r) → qBit r p.val = qBit r p'.val
  · by_cases h2 : ∀ r : ℕ, (∀ j, b j ≠ r) → qBit r q.val = qBit r q'.val
    · rw [ite_eq_left (hag.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right fun h => h2 (hag.mp h).2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h => h1 (hag.mp h).1, ite_eq_right h1, zero_mul]

/-- **Product terms act factorwise on product states.** If every system address is below $N$,
the embedding of $A \otimes B$ at the addresses $a$ and $N + b$ maps $\varphi \otimes \chi$ to
$(A_a \varphi) \otimes (B_b \chi)$, where $A_a$ and $B_b$ are the embeddings of $A$ on $N$ qubits
and of $B$ on $T$ qubits. -/
theorem embedLocal_prodAddr_mulVec_tensorProd {N T : ℕ} {a : Fin k → ℕ} {b : Fin l → ℕ}
    (haN : ∀ i, a i < N) (A : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (B : Matrix (Fin l → ZMod 2) (Fin l → ZMod 2) ℂ) (φ : Fin (2 ^ N) → ℂ)
    (χ : Fin (2 ^ T) → ℂ) :
    embedLocal (N + T) (prodAddr N a b) (localKron A B) *ᵥ tensorProd φ χ =
      tensorProd (embedLocal N a A *ᵥ φ) (embedLocal T b B *ᵥ χ) := by
  funext s
  obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit N T).surjective s
  rw [tensorProd_qubitSplit]
  simp only [Matrix.mulVec, dotProduct]
  rw [← (qubitSplit N T).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [embedLocal_prodAddr_qubitSplit haN, tensorProd_qubitSplit]
  ring

end ProdTerm

/-! ## Outer products of bit patterns -/

section LocalOuter

variable {k : ℕ}

/-- **Outer product of two bit patterns.** For bit vectors $p, q \in \{0, 1\}^k$, the
$2^k \times 2^k$ matrix $|p\rangle\langle q|$, with entry $1$ at $(p, q)$ and $0$ elsewhere. -/
def localOuter (p q : Fin k → ZMod 2) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  fun y z => if y = p ∧ z = q then 1 else 0

theorem localOuter_mul (p q r s : Fin k → ZMod 2) :
    localOuter p q * localOuter r s = if q = r then localOuter p s else 0 := by
  ext y z
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hqr : q = r
    · subst hqr
      rw [ite_eq_left rfl]
      simp only [localOuter, true_and, and_true]
      by_cases h1 : y = p <;> by_cases h2 : z = s <;> simp [h1, h2]
    · simp [localOuter, hqr]
  · intro x _ hx
    simp [localOuter, hx]
  · simp

theorem localOuter_conjTranspose (p q : Fin k → ZMod 2) :
    (localOuter p q)ᴴ = localOuter q p := by
  ext y z
  simp only [Matrix.conjTranspose_apply, localOuter]
  by_cases h : z = p ∧ y = q
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, star_zero]

/-- **Pattern projectors are Gram operators.** $|p\rangle\langle p| =
(|p\rangle\langle p|)^\dagger |p\rangle\langle p|$. -/
theorem localOuter_self_eq_conjTranspose_mul_self (p : Fin k → ZMod 2) :
    localOuter p p = (localOuter p p)ᴴ * localOuter p p := by
  rw [localOuter_conjTranspose, localOuter_mul, ite_eq_left rfl]

theorem localOuter_self_posSemidef (p : Fin k → ZMod 2) : (localOuter p p).PosSemidef := by
  rw [localOuter_self_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem localOuter_self_eq_diagonal (p : Fin k → ZMod 2) :
    localOuter p p = Matrix.diagonal fun y => if y = p then 1 else 0 := by
  ext y z
  by_cases hyz : y = z
  · subst hyz
    simp [localOuter]
  · simp only [localOuter, Matrix.diagonal_apply_ne _ hyz]
    exact ite_eq_right fun h => hyz (h.1.trans h.2.symm)

end LocalOuter

namespace FeynmanKitaev

/-! ## The unary clock -/

section Clock

/-- **Unary clock state.** For a number $T$ of clock qubits and a time $t$, the basis state of $T$
qubits whose qubit $k$ is $1$ exactly when $k < t$, that is, the basis state with index
$2^t - 1$; for $t > T$ it is the zero vector. -/
def clockState (T t : ℕ) : Fin (2 ^ T) → ℂ :=
  fun s => if s.val = 2 ^ t - 1 then 1 else 0

/-- **Bits of a unary clock index.** Bit $r$ of $2^t - 1$ is $1$ exactly when $r < t$. -/
theorem qBit_two_pow_sub_one (t r : ℕ) : qBit r (2 ^ t - 1) = if r < t then 1 else 0 := by
  have h := Nat.testBit_two_pow_sub_one t r
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  apply Fin.ext
  have hlt : (2 ^ t - 1) / 2 ^ r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hr : r < t
  · simp only [hr, decide_true, decide_eq_true_eq] at h
    simp [qBit, hr, h]
  · simp only [hr, decide_false, decide_eq_false_iff_not] at h
    simp only [qBit, hr, ite_false]
    change (2 ^ t - 1) / 2 ^ r % 2 = 0
    omega

theorem two_pow_sub_one_lt_two_pow {T t : ℕ} (ht : t ≤ T) : 2 ^ t - 1 < 2 ^ T := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) ht
  have := Nat.one_le_two_pow (n := t)
  omega

-- The basis index of the unary clock state at time `t ≤ T`.
private def fkClockIdx (T t : ℕ) (ht : t ≤ T) : Fin (2 ^ T) :=
  ⟨2 ^ t - 1, two_pow_sub_one_lt_two_pow ht⟩

private theorem fk_mulVec_clockState {T t : ℕ} (ht : t ≤ T)
    (M : Matrix (Fin (2 ^ T)) (Fin (2 ^ T)) ℂ) :
    M *ᵥ clockState T t = fun v => M v (fkClockIdx T t ht) := by
  funext v
  simp only [Matrix.mulVec, dotProduct, clockState]
  rw [Finset.sum_eq_single (fkClockIdx T t ht)]
  · simp [fkClockIdx]
  · intro u _ hu
    rw [ite_eq_right fun (h : u.val = 2 ^ t - 1) => hu (Fin.ext h), mul_zero]
  · simp

/-- **Applying a matrix to a unary clock state.** For $t \le T$, the image of the unary state at
time $t$ is the column of index $2^t - 1$. -/
theorem mulVec_clockState_apply {T t : ℕ} (ht : t ≤ T) (M : Matrix (Fin (2 ^ T)) (Fin (2 ^ T)) ℂ)
    (v : Fin (2 ^ T)) :
    (M *ᵥ clockState T t) v = M v ⟨2 ^ t - 1, two_pow_sub_one_lt_two_pow ht⟩ :=
  congrFun (fk_mulVec_clockState ht M) v

/-- **Legal clock states are unary.** A basis index of $T$ clock qubits has no qubit pair
$(r, r + 1)$ with values $0$ and $1$ exactly when it is the index $2^t - 1$ of a unary clock state
for some $t \le T$. -/
theorem forall_not_forbidden_iff_exists_unary (T : ℕ) (u : Fin (2 ^ T)) :
    (∀ r, r + 1 < T → ¬ (qBit r u.val = 0 ∧ qBit (r + 1) u.val = 1)) ↔
      ∃ t ≤ T, u.val = 2 ^ t - 1 := by
  constructor
  · intro h
    classical
    have hex : ∃ t, t = T ∨ (t < T ∧ qBit t u.val = 0) := ⟨T, Or.inl rfl⟩
    let t := Nat.find hex
    have htT : t ≤ T := Nat.find_min' hex (Or.inl rfl)
    have hlow : ∀ r < t, qBit r u.val = 1 := by
      intro r hr
      have hmin := Nat.find_min hex hr
      have hrT : r < T := lt_of_lt_of_le hr htT
      rcases Fin.exists_fin_two.mp ⟨qBit r u.val, rfl⟩ with h0 | h1
      · exact absurd (Or.inr ⟨hrT, h0⟩) hmin
      · exact h1
    have hhigh : ∀ d, t + d < T → qBit (t + d) u.val = 0 := by
      intro d
      induction d with
      | zero =>
        intro hd
        rcases Nat.find_spec hex with h1 | ⟨_, h2⟩
        · exact absurd h1 (by simp only [add_zero] at hd; exact Nat.ne_of_lt hd)
        · simpa using h2
      | succ d ih =>
        intro hd
        have h0 := ih (by omega)
        have hn := h (t + d) (by omega)
        rcases Fin.exists_fin_two.mp ⟨qBit (t + (d + 1)) u.val, rfl⟩ with h0' | h1'
        · exact h0'
        · exact absurd ⟨h0, by rw [← add_assoc] at h1'; exact h1'⟩ hn
    refine ⟨t, htT, ?_⟩
    have := fin_eq_of_qBit_eq (s := u) (t := fkClockIdx T t htT) fun r hr => by
      simp only [fkClockIdx, qBit_two_pow_sub_one]
      by_cases hrt : r < t
      · rw [ite_eq_left hrt, hlow r hrt]
      · rw [ite_eq_right hrt]
        obtain ⟨d, rfl⟩ : ∃ d, r = t + d := ⟨r - t, by omega⟩
        exact hhigh d hr
    exact congrArg Fin.val this
  · rintro ⟨t, -, hu⟩ r _ ⟨h0, h1⟩
    rw [hu, qBit_two_pow_sub_one] at h0 h1
    by_cases hrt : r < t
    · rw [ite_eq_left hrt] at h0
      exact absurd h0 (by decide)
    · rw [ite_eq_right (by omega)] at h1
      exact absurd h1 (by decide)

/-- **Clock window of a transition.** For $T$ clock qubits and a time $t$, the clock qubits
$t - 2$ (if $t \ge 2$), $t - 1$ and $t$ (if $t < T$), in increasing order: the clock qubits that
the transition from time $t - 1$ to time $t$ inspects. -/
def clockWindow (T t : ℕ) : List ℕ :=
  (if 2 ≤ t then [t - 2] else []) ++ [t - 1] ++ (if t < T then [t] else [])

/-- **Clock window addresses.** The clock window of the transition at time $t$ as an address map. -/
def windowAddr (T t : ℕ) : Fin (clockWindow T t).length → ℕ :=
  (clockWindow T t).get

/-- **Clock pattern.** The bits of the unary clock state at time $s$ on the clock window of the
transition at time $t$: the bit at window qubit $w$ is $1$ exactly when $w < s$. -/
def clockPattern (T t s : ℕ) : Fin (clockWindow T t).length → ZMod 2 :=
  fun i => if windowAddr T t i < s then 1 else 0

theorem mem_clockWindow {T t w : ℕ} :
    w ∈ clockWindow T t ↔ (2 ≤ t ∧ w = t - 2) ∨ w = t - 1 ∨ (t < T ∧ w = t) := by
  simp only [clockWindow, List.mem_append]
  split_ifs <;> simp_all <;> omega

theorem clockWindow_length_le (T t : ℕ) : (clockWindow T t).length ≤ 3 := by
  simp only [clockWindow, List.length_append]
  split_ifs <;> simp

theorem clockWindow_nodup {T t : ℕ} (ht : 1 ≤ t) : (clockWindow T t).Nodup := by
  simp only [clockWindow]
  split_ifs <;> simp <;> omega

theorem windowAddr_injective {T t : ℕ} (ht : 1 ≤ t) : Function.Injective (windowAddr T t) :=
  List.nodup_iff_injective_get.mp (clockWindow_nodup ht)

theorem windowAddr_lt {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (i : Fin (clockWindow T t).length) :
    windowAddr T t i < T := by
  have := mem_clockWindow.mp (List.get_mem _ i)
  simp only [windowAddr]
  omega

theorem localBits_windowAddr_clock (T t s : ℕ) :
    localBits (windowAddr T t) (2 ^ s - 1) = clockPattern T t s := by
  funext i
  simp only [localBits, clockPattern, qBit_two_pow_sub_one]
  split_ifs <;> simp

private theorem fk_clockPattern_eq_iff {T t s s' : ℕ} :
    clockPattern T t s = clockPattern T t s' ↔ ∀ w ∈ clockWindow T t, (w < s ↔ w < s') := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · intro h w hw
    obtain ⟨i, rfl⟩ := List.get_of_mem hw
    have hi : (if windowAddr T t i < s then (1 : ZMod 2) else 0) =
        if windowAddr T t i < s' then 1 else 0 := congrFun h i
    change windowAddr T t i < s ↔ windowAddr T t i < s'
    by_cases h1 : windowAddr T t i < s <;> by_cases h2 : windowAddr T t i < s'
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [ite_eq_left h1, ite_eq_right h2] at hi
      exact absurd hi h10
    · rw [ite_eq_right h1, ite_eq_left h2] at hi
      exact absurd hi.symm h10
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · intro h
    funext i
    have hi := h _ (List.get_mem _ i)
    change windowAddr T t i < s ↔ windowAddr T t i < s' at hi
    simp only [clockPattern]
    by_cases h1 : windowAddr T t i < s
    · rw [ite_eq_left h1, ite_eq_left (hi.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hi.mpr h)]

theorem clockPattern_eq_self_iff {T t s : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T) :
    clockPattern T t s = clockPattern T t t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 := (fk_clockPattern_eq_iff.mp h) (t - 1) (mem_clockWindow.mpr (Or.inr (Or.inl rfl)))
  by_cases htT' : t < T
  · have h2 := (fk_clockPattern_eq_iff.mp h) t (mem_clockWindow.mpr (Or.inr (Or.inr ⟨htT', rfl⟩)))
    omega
  · omega

theorem clockPattern_eq_prev_iff {T t s : ℕ} (ht : 1 ≤ t) :
    clockPattern T t s = clockPattern T t (t - 1) ↔ s = t - 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 := (fk_clockPattern_eq_iff.mp h) (t - 1) (mem_clockWindow.mpr (Or.inr (Or.inl rfl)))
  by_cases h2t : 2 ≤ t
  · have h2 := (fk_clockPattern_eq_iff.mp h) (t - 2) (mem_clockWindow.mpr (Or.inl ⟨h2t, rfl⟩))
    omega
  · omega

theorem clockPattern_self_ne_prev {T t : ℕ} (ht : 1 ≤ t) :
    clockPattern T t t ≠ clockPattern T t (t - 1) := fun h =>
  absurd ((clockPattern_eq_prev_iff ht).mp h) (by omega)

-- The unary indices at times `t` and `t - 1` agree off the clock window of time `t`.
private theorem fk_unary_agree_off_window {T t : ℕ} (ht : 1 ≤ t) :
    ∀ r : ℕ, (∀ i, windowAddr T t i ≠ r) → qBit r (2 ^ t - 1) = qBit r (2 ^ (t - 1) - 1) := by
  intro r hr
  obtain ⟨i, hi⟩ := List.get_of_mem (mem_clockWindow (T := T) (t := t) (w := t - 1) |>.mpr
    (Or.inr (Or.inl rfl)))
  have hne : r ≠ t - 1 := fun h => hr i (by simp only [windowAddr, hi, h])
  rw [qBit_two_pow_sub_one, qBit_two_pow_sub_one]
  split_ifs <;> first | rfl | omega

/-- **Action of an embedded clock outer product on a unary state.** Let $s, r \le T$, let the
window bits of the unary index $2^r - 1$ at the addresses $b$ be $p$, and suppose that whenever the
window bits of $2^s - 1$ are $q$, the indices $2^r - 1$ and $2^s - 1$ agree off the window. Then
the embedding of $|p\rangle\langle q|$ maps the unary state at time $s$ to the unary state at time
$r$ if the window bits of $2^s - 1$ are $q$, and to $0$ otherwise. -/
theorem embedLocal_localOuter_mulVec_clockState {T k : ℕ} {b : Fin k → ℕ}
    (p q : Fin k → ZMod 2) {s r : ℕ} (hs : s ≤ T) (hr : r ≤ T)
    (hp : localBits b (2 ^ r - 1) = p)
    (hag : localBits b (2 ^ s - 1) = q →
      ∀ x : ℕ, (∀ i, b i ≠ x) → qBit x (2 ^ r - 1) = qBit x (2 ^ s - 1)) :
    embedLocal T b (localOuter p q) *ᵥ clockState T s =
      if localBits b (2 ^ s - 1) = q then clockState T r else 0 := by
  rw [fk_mulVec_clockState hs]
  funext v
  simp only [embedLocal, localOuter]
  by_cases hq : localBits b (2 ^ s - 1) = q
  · rw [ite_eq_left hq]
    simp only [clockState]
    have hu : localBits b (fkClockIdx T s hs).val = q := hq
    have hagu : ∀ x : ℕ, (∀ i, b i ≠ x) →
        qBit x (2 ^ r - 1) = qBit x (fkClockIdx T s hs).val := hag hq
    by_cases hv : v.val = 2 ^ r - 1
    · have h1 : ∀ x : ℕ, (∀ i, b i ≠ x) → qBit x v.val = qBit x (fkClockIdx T s hs).val := by
        rw [hv]; exact hagu
      have h2 : localBits b v.val = p := by rw [hv]; exact hp
      rw [ite_eq_left hv, ite_eq_left h1, ite_eq_left ⟨h2, hu⟩]
    · rw [ite_eq_right hv]
      split_ifs with h1 h2
      · exfalso
        apply hv
        have := eq_of_agree (addr := b) (s := v) (t := fkClockIdx T r hr)
          (fun x hx => (h1 x hx).trans (hagu x hx).symm) (by rw [h2.1]; exact hp.symm)
        exact congrArg Fin.val this
      · rfl
      · rfl
  · rw [ite_eq_right hq]
    have hu : ¬ localBits b (fkClockIdx T s hs).val = q := hq
    simp [hu]


/-- **An embedded clock outer product annihilates a unary state with the wrong window bits.** -/
theorem embedLocal_localOuter_mulVec_clockState_of_ne {T k : ℕ} {b : Fin k → ℕ}
    (p q : Fin k → ZMod 2) {s : ℕ} (hs : s ≤ T) (hq : localBits b (2 ^ s - 1) ≠ q) :
    embedLocal T b (localOuter p q) *ᵥ clockState T s = 0 := by
  rw [fk_mulVec_clockState hs]
  funext v
  have hu : ¬ localBits b (fkClockIdx T s hs).val = q := hq
  simp [embedLocal, localOuter, hu]

/-- **Clock projector onto time $t$.** On the window of the transition at time $t$, with
$1 \le t \le T$, the projector onto the window bits of time $t$ keeps the unary state at time $t$
and annihilates the unary states at the other times $s \le T$. -/
theorem windowProj_mulVec_clockState {T t s : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T) :
    embedLocal T (windowAddr T t) (localOuter (clockPattern T t t) (clockPattern T t t)) *ᵥ
        clockState T s = if s = t then clockState T t else 0 := by
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs htT (localBits_windowAddr_clock T t t)
      fun h x _ => by
        rw [localBits_windowAddr_clock, clockPattern_eq_self_iff ht htT hs] at h
        rw [h],
    localBits_windowAddr_clock]
  simp only [clockPattern_eq_self_iff ht htT hs]

/-- **Clock projector onto time $t - 1$.** On the window of the transition at time $t$, with
$1 \le t \le T$, the projector onto the window bits of time $t - 1$ keeps the unary state at time
$t - 1$ and annihilates the unary states at the other times $s \le T$. -/
theorem windowProjPrev_mulVec_clockState {T t s : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T) :
    embedLocal T (windowAddr T t)
        (localOuter (clockPattern T t (t - 1)) (clockPattern T t (t - 1))) *ᵥ clockState T s =
      if s = t - 1 then clockState T (t - 1) else 0 := by
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs (by omega)
      (localBits_windowAddr_clock T t (t - 1))
      fun h x _ => by
        rw [localBits_windowAddr_clock, clockPattern_eq_prev_iff ht] at h
        rw [h],
    localBits_windowAddr_clock]
  simp only [clockPattern_eq_prev_iff ht]

/-- **Forward clock transition.** On the window of the transition at time $t$, with
$1 \le t \le T$, the operator $|t\rangle\langle t - 1|$ on the window bits maps the unary state at
time $t - 1$ to the unary state at time $t$ and annihilates the unary states at the other times
$s \le T$. -/
theorem windowTrans_mulVec_clockState {T t s : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T) :
    embedLocal T (windowAddr T t)
        (localOuter (clockPattern T t t) (clockPattern T t (t - 1))) *ᵥ clockState T s =
      if s = t - 1 then clockState T t else 0 := by
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs htT (localBits_windowAddr_clock T t t)
      fun h => by
        rw [localBits_windowAddr_clock, clockPattern_eq_prev_iff ht] at h
        rw [h]
        exact fk_unary_agree_off_window ht,
    localBits_windowAddr_clock]
  simp only [clockPattern_eq_prev_iff ht]

/-- **Backward clock transition.** On the window of the transition at time $t$, with
$1 \le t \le T$, the operator $|t - 1\rangle\langle t|$ on the window bits maps the unary state at
time $t$ to the unary state at time $t - 1$ and annihilates the unary states at the other times
$s \le T$. -/
theorem windowTransAdj_mulVec_clockState {T t s : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hs : s ≤ T) :
    embedLocal T (windowAddr T t)
        (localOuter (clockPattern T t (t - 1)) (clockPattern T t t)) *ᵥ clockState T s =
      if s = t then clockState T (t - 1) else 0 := by
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs (by omega)
      (localBits_windowAddr_clock T t (t - 1))
      fun h x hx => by
        rw [localBits_windowAddr_clock, clockPattern_eq_self_iff ht htT hs] at h
        rw [h]
        exact (fk_unary_agree_off_window ht x hx).symm,
    localBits_windowAddr_clock]
  simp only [clockPattern_eq_self_iff ht htT hs]

private theorem fk_localBits_one (x n : ℕ) :
    localBits ![x] (2 ^ n - 1) = ![if x < n then 1 else 0] := by
  funext i
  fin_cases i
  simp only [localBits, qBit_two_pow_sub_one, Fin.zero_eta, Matrix.cons_val_zero]
  split_ifs <;> simp

private theorem fk_localBits_two (x y n : ℕ) :
    localBits ![x, y] (2 ^ n - 1) = ![if x < n then 1 else 0, if y < n then 1 else 0] := by
  funext i
  fin_cases i <;>
  · simp only [localBits, qBit_two_pow_sub_one, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs <;> simp

/-- **Clock qubit $0$ reads $0$ only at time $0$.** For $s \le T$, the projector onto
$0$ at clock qubit $0$ keeps the unary state at time $0$ and annihilates the unary states at the
times $s \ge 1$. -/
theorem firstClockZero_mulVec_clockState {T s : ℕ} (hs : s ≤ T) :
    embedLocal T ![0] (localOuter ![0] ![0]) *ᵥ clockState T s =
      if s = 0 then clockState T 0 else 0 := by
  have hiff : localBits ![0] (2 ^ s - 1) = ![0] ↔ s = 0 := by
    rw [fk_localBits_one]
    constructor
    · intro h
      have := congrFun h 0
      by_contra hs0
      simp only [Matrix.cons_val_zero, ite_eq_left (Nat.pos_of_ne_zero hs0)] at this
      exact absurd this (by decide)
    · rintro rfl
      simp
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs (Nat.zero_le T)
    (by rw [fk_localBits_one]; simp) fun h x _ => by rw [hiff.mp h]]
  simp only [hiff]

/-- **The last clock qubit reads $1$ only at time $T$.** For $T \ge 1$ and $s \le T$, the
projector onto $1$ at clock qubit $T - 1$ keeps the unary state at time $T$ and annihilates the
unary states at the times $s < T$. -/
theorem lastClockOne_mulVec_clockState {T s : ℕ} (hT : 1 ≤ T) (hs : s ≤ T) :
    embedLocal T ![T - 1] (localOuter ![1] ![1]) *ᵥ clockState T s =
      if s = T then clockState T T else 0 := by
  have hiff : localBits ![T - 1] (2 ^ s - 1) = ![1] ↔ s = T := by
    rw [fk_localBits_one]
    constructor
    · intro h
      have := congrFun h 0
      by_contra hsT
      simp only [Matrix.cons_val_zero, ite_eq_right (show ¬ T - 1 < s by omega)] at this
      exact absurd this (by decide)
    · intro h
      rw [h]
      simp [show T - 1 < T by omega]
  rw [embedLocal_localOuter_mulVec_clockState _ _ hs le_rfl
    (by rw [fk_localBits_one]; simp [show T - 1 < T by omega]) fun h x _ => by rw [hiff.mp h]]
  simp only [hiff]

/-- **Unary states have no forbidden pair.** For $r + 1 < T$ and $s \le T$, the projector onto the
pattern $0, 1$ at clock qubits $r, r + 1$ annihilates the unary state at time $s$. -/
theorem clockPairForbidden_mulVec_clockState {T r s : ℕ} (hs : s ≤ T) :
    embedLocal T ![r, r + 1] (localOuter ![0, 1] ![0, 1]) *ᵥ clockState T s = 0 := by
  refine embedLocal_localOuter_mulVec_clockState_of_ne _ _ hs fun h => ?_
  rw [fk_localBits_two] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  by_cases hr : r < s
  · rw [ite_eq_left hr] at h0
    exact absurd h0 (by decide)
  · rw [ite_eq_right (show ¬ r + 1 < s by omega)] at h1
    exact absurd h1 (by decide)

end Clock

end FeynmanKitaev

end Cslib.Complexity.Classes.QMA
