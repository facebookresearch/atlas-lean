/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QuantumGates.ExactGates

/-!
# Padding a 2-local Hamiltonian instance with zero terms

An instance of the 2-local Hamiltonian problem with $m$ terms and thresholds $a < b$ must satisfy
$b - a \ge 1/(m + 1)$. Appending zero terms raises $m$ without changing the Hamiltonian, so any
positive gap can be accommodated.

* `zeroTerm` is the term acting on qubits $0$ and $1$ whose $16$ entries all encode $0$.
* `hamiltonian_append_replicate_zeroTerm`: appending $k$ zero terms leaves the Hamiltonian
  unchanged.
* `localTermValid_zeroTerm`: the zero term is valid on $n \ge 2$ qubits.
* `one_div_le_of_padCount`: with $k = \lceil 1/g \rceil$ zero terms (`padCount`), a list of $L$
  terms padded to $L + k$ terms satisfies $1/(L + k + 1) \le g$ for every rational $g > 0$.

Sources: J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the local Hamiltonian problem,
SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Section 1 (the promise
gap of the local Hamiltonian problem).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open scoped ComplexOrder
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

/-- **Encoded zero entry.** The pair of rational encodings $(0/1, 0/1)$. -/
def zeroEntry : RatEnc × RatEnc := ((false, 0, 1), (false, 0, 1))

/-- **The zero term.** The 2-local term on qubits $0$ and $1$ whose $16$ entries all encode
$0$. -/
def zeroTerm : LocalTerm := (0, 1, List.replicate 16 zeroEntry)

theorem toComplex_zeroEntry : toComplex zeroEntry = 0 := by
  apply Complex.ext <;> simp [toComplex, zeroEntry, toRat]

-- Reading a replicated list with the replicated value as default.
private theorem getD_replicate_self {α : Type*} (n i : ℕ) (a : α) :
    (List.replicate n a).getD i a = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem matrixOfEntries_zeroTerm : matrixOfEntries zeroTerm.2.2 = 0 := by
  ext p q
  simp only [matrixOfEntries, zeroTerm, Matrix.zero_apply]
  rw [show ((false, 0, 1), (false, 0, 1)) = zeroEntry from rfl,
    getD_replicate_self, toComplex_zeroEntry]

/-- **The zero term embeds as the zero matrix.** -/
theorem embedTerm_zeroTerm (n : ℕ) : embedTerm n zeroTerm = 0 := by
  ext s t
  simp only [embedTerm, matrixOfEntries_zeroTerm, Matrix.zero_apply, ite_self]

-- Adding zeros on the right of a left fold changes nothing.
private theorem foldl_add_replicate_zero {M : Type*} [AddMonoid M] (A : M) (k : ℕ) :
    (List.replicate k (0 : M)).foldl (· + ·) A = A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- **Zero terms do not change the Hamiltonian.** For every number $n$ of qubits, list of
2-local terms and $k \in \mathbb{N}$, appending $k$ copies of the zero term to the list leaves
its Hamiltonian on $n$ qubits unchanged. -/
theorem hamiltonian_append_replicate_zeroTerm (n : ℕ) (terms : List LocalTerm) (k : ℕ) :
    hamiltonian n (terms ++ List.replicate k zeroTerm) = hamiltonian n terms := by
  simp only [hamiltonian, List.map_append, List.map_replicate, embedTerm_zeroTerm,
    List.foldl_append]
  exact foldl_add_replicate_zero _ k

/-- **The zero term is valid** on at least two qubits. -/
theorem localTermValid_zeroTerm {n : ℕ} (hn : 2 ≤ n) : localTermValid n zeroTerm := by
  refine ⟨show 0 < 1 by omega, show 1 < n by omega, by simp [zeroTerm],
    fun e he => ?_, ?_, ?_⟩
  · rw [show e = zeroEntry from List.eq_of_mem_replicate he]
    simp [zeroEntry]
  · rw [matrixOfEntries_zeroTerm]
    exact Matrix.PosSemidef.zero
  · simp [matrixOfEntries_zeroTerm]

/-- **Number of zero terms.** For a rational gap $g$, the number $\lceil 1/g \rceil$. -/
def padCount (g : ℚ) : ℕ := ⌈g⁻¹⌉₊

/-- **Enough zero terms.** For a rational $g > 0$ and every $L \in \mathbb{N}$, with
$k = \lceil 1/g \rceil$ we have $1/(L + k + 1) \le g$. -/
theorem one_div_le_of_padCount {g : ℚ} (hg : 0 < g) (L : ℕ) :
    1 / ((L : ℚ) + (padCount g : ℚ) + 1) ≤ g := by
  have hk : g⁻¹ ≤ (padCount g : ℚ) := Nat.le_ceil _
  have hD : g⁻¹ ≤ (L : ℚ) + (padCount g : ℚ) + 1 := by
    have : (0 : ℚ) ≤ L := Nat.cast_nonneg L
    linarith
  have hD0 : (0 : ℚ) < (L : ℚ) + (padCount g : ℚ) + 1 := by positivity
  rw [div_le_iff₀ hD0]
  calc (1 : ℚ) = g * g⁻¹ := (mul_inv_cancel₀ hg.ne').symm
    _ ≤ g * ((L : ℚ) + (padCount g : ℚ) + 1) := mul_le_mul_of_nonneg_left hD hg.le

end Cslib.Complexity.Classes.QMA.Hardness
