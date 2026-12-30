/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DecomposableLookupTables
public import Batteries.Data.BitVec.Basic
import Batteries.Data.BitVec.Lemmas
import CSLibExt.Complexity.Algebraic.CircuitComposition

/-!
# Bitwise instruction tables

Bitwise AND, OR and exclusive OR of two words act on each chunk of bits separately. So, over any
field and for `c ≥ 1`, the lookup table of AND on two words of `c * m` bits is `c`-decomposable,
every subtable being the table of AND on two words of `m` bits, whose multilinear extension a
circuit of at most `3 * m` gates computes.

Sources: A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*,
EUROCRYPT (2024), IACR ePrint 2023/1217 (not read; unverified); S. Setty, J. Thaler and R. Wahby,
*Unlocking the Lookup Singularity with Lasso*, EUROCRYPT (2024), IACR ePrint 2023/1216 (not read;
unverified).
-/

@[expose] public section

namespace Cslib.Complexity.DecomposableLookupTables

open Cslib.Complexity.Algebraic

/-- **Lookup table of bitwise AND.** Let $F$ be a field and $W \in \mathbb{N}$. The table of AND on
two $W$-bit words has one entry in $F$ for each index $s \in \{0,1\}^{W+W}$, so $2^{2W}$ entries.
The first $W$ bits of $s$ are the bits of a word $x$ and the last $W$ bits those of a word $y$, in
both cases the least significant bit first, and the entry at $s$ is the natural number
$\mathrm{AND}(x, y)$ read in $F$. -/
def bitwiseAndTable (F : Type*) [Field F] (W : ℕ) (s : Fin (W + W) → Bool) : F :=
  ((BitVec.ofFnLE (fun p => s (Fin.castAdd W p)) &&&
    BitVec.ofFnLE (fun p => s (Fin.natAdd W p))).toNat : F)

/-- **Chunked indices of two-word tables.** Let $c, m \in \mathbb{N}$. A family
$r = (r_0, \dots, r_{c-1})$ of indices $r_i \in \{0,1\}^{m+m}$ corresponds to one index
$s \in \{0,1\}^{cm+cm}$ of a table on two words $x$ and $y$ of $cm$ bits: the first $m$ bits of
$r_i$ are the bits $im, \dots, im + m - 1$ of $x$, and the last $m$ bits of $r_i$ are the bits
$im, \dots, im + m - 1$ of $y$. This is a bijection. -/
def chunkPairEquiv (c m : ℕ) :
    (Fin c → Fin (m + m) → Bool) ≃ (Fin (c * m + c * m) → Bool) where
  toFun r := Fin.append (fun p => r p.divNat (Fin.castAdd m p.modNat))
    (fun p => r p.divNat (Fin.natAdd m p.modNat))
  invFun s i := Fin.append (fun j => s (Fin.castAdd (c * m) (finProdFinEquiv (i, j))))
    (fun j => s (Fin.natAdd (c * m) (finProdFinEquiv (i, j))))
  left_inv r := by
    funext i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact congrArg (fun q : Fin c × Fin m => r q.1 (Fin.castAdd m q.2))
        (finProdFinEquiv.symm_apply_apply (i, j))
    · exact congrArg (fun q : Fin c × Fin m => r q.1 (Fin.natAdd m q.2))
        (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv s := by
    funext p
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact congrArg (fun q => s (Fin.castAdd (c * m) q)) (finProdFinEquiv.apply_symm_apply p)
    · exact congrArg (fun q => s (Fin.natAdd (c * m) q)) (finProdFinEquiv.apply_symm_apply p)

/-- A natural number below `2 ^ (c * m)` is the sum of its `c` base-`2 ^ m` digits, digit `i`
weighted by `2 ^ (i * m)`. -/
private theorem sum_chunks {c m n : ℕ} (hn : n < 2 ^ (c * m)) :
    n = ∑ i : Fin c, 2 ^ (i.val * m) * (n / 2 ^ (i.val * m) % 2 ^ m) := by
  have hn' : n < (2 ^ m) ^ c := by rwa [← pow_mul, mul_comm m c]
  have h := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨n, hn'⟩ : Fin ((2 ^ m) ^ c)))
  rw [finFunctionFinEquiv_apply] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_comm i.val m, pow_mul, mul_comm]
  rfl

/-- A word of `c * m` bits is the sum of its `c` chunks of `m` bits, chunk `i` weighted by
`2 ^ (i * m)`. -/
private theorem toNat_eq_sum_chunks {c m : ℕ} (x : BitVec (c * m)) :
    x.toNat = ∑ i : Fin c, 2 ^ (i.val * m) * (x.extractLsb' (i.val * m) m).toNat := by
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] using sum_chunks x.isLt

/-- Over a field `F`, the entry of the table of AND on two words of `c * m` bits at a chunked index
`r` is the sum of the entries of the table of AND on two words of `m` bits at the chunks of `r`,
entry `i` weighted by `2 ^ (i * m)`. -/
private theorem bitwiseAndTable_chunkPairEquiv (F : Type*) [Field F] {c m : ℕ}
    (r : Fin c → Fin (m + m) → Bool) :
    bitwiseAndTable F (c * m) (chunkPairEquiv c m r) =
      ∑ i : Fin c, 2 ^ (i.val * m) * bitwiseAndTable F m (r i) := by
  have hchunk (f : Fin c → Fin m → Bool) (i : Fin c) :
      (BitVec.ofFnLE fun p : Fin (c * m) => f p.divNat p.modNat).extractLsb' (i.val * m) m =
        BitVec.ofFnLE (f i) := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have hp : i.val * m + j = (finProdFinEquiv (i, (⟨j, hj⟩ : Fin m))).val := by
      rw [finProdFinEquiv_apply_val, mul_comm, add_comm]
    rw [BitVec.getElem_extractLsb', hp, BitVec.getLsbD_eq_getElem (Fin.isLt _),
      BitVec.getElem_ofFnLE, BitVec.getElem_ofFnLE]
    exact congrArg (fun q : Fin c × Fin m => f q.1 q.2)
      (finProdFinEquiv.symm_apply_apply (i, (⟨j, hj⟩ : Fin m)))
  simp only [bitwiseAndTable, chunkPairEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
  rw [toNat_eq_sum_chunks]
  simp only [BitVec.extractLsb'_and, hchunk (fun i j => r i (Fin.castAdd m j)),
    hchunk (fun i j => r i (Fin.natAdd m j))]
  push_cast
  rfl

/-- Over a field `F`, the entry of the table of AND on two words of `m` bits is the sum of `2 ^ j`
over the bit positions `j` set in both words. -/
private theorem bitwiseAndTable_eq_sum (F : Type*) [Field F] {m : ℕ} (s : Fin (m + m) → Bool) :
    bitwiseAndTable F m s =
      ∑ j : Fin m, 2 ^ j.val * if s (Fin.castAdd m j) ∧ s (Fin.natAdd m j) then 1 else 0 := by
  have h := sum_chunks (c := m) (m := 1) (n := (BitVec.ofFnLE (fun p => s (Fin.castAdd m p)) &&&
    BitVec.ofFnLE (fun p => s (Fin.natAdd m p))).toNat) (by rw [mul_one]; exact BitVec.isLt _)
  rw [bitwiseAndTable, h]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_one, ← Nat.toNat_testBit, BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem j.isLt,
    BitVec.getElem_and, BitVec.getElem_ofFnLE, BitVec.getElem_ofFnLE]
  cases s (Fin.castAdd m j) <;> cases s (Fin.natAdd m j) <;> simp

/-- Let `F` be a field, `x : Fin n → F` and `u ≠ v` in `Fin n`. The products
`∏ i, (if a i then x i else 1 - x i)`, over the Boolean vectors `a` whose coordinates `u` and `v`
are both true, sum to `x u * x v`. -/
private theorem sum_weight_pair {F : Type*} [Field F] {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (x : Fin n → F) :
    ∑ a : Fin n → Bool, (if a u ∧ a v then 1 else 0) * ∏ i, (if a i then x i else 1 - x i) =
      x u * x v := by
  let f (i : Fin n) (b : Bool) : F :=
    if b then x i else if i = u ∨ i = v then 0 else 1 - x i
  have hf (a : Fin n → Bool) :
      (if a u ∧ a v then 1 else 0) * ∏ i, (if a i then x i else 1 - x i) = ∏ i, f i (a i) := by
    split_ifs with h
    · rw [one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = u ∨ i = v
      · rcases hi with rfl | rfl <;> simp [f, h]
      · simp [f, hi]
    · rw [zero_mul, eq_comm]
      rcases not_and_or.mp h with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [f, h])
      · exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [f, h])
  have hs (i : Fin n) : ∑ b, f i b = if i = u ∨ i = v then x i else 1 := by
    by_cases hi : i = u ∨ i = v <;> simp [f, hi]
  rw [Finset.sum_congr rfl fun a _ => hf a, ← Fintype.prod_sum,
    Finset.prod_congr rfl fun i _ => hs i, ← Finset.prod_filter]
  have : ({i | i = u ∨ i = v} : Finset (Fin n)) = {u, v} := by ext; simp
  rw [this, Finset.prod_pair huv]

/-- Over a field `F`, the multilinear extension of the table of AND on two words of `m` bits is the
sum over the bit positions `j` of `2 ^ j` times the product of the two coordinates for bit `j`. -/
private theorem tableMultilinearExt_bitwiseAndTable {F : Type*} [Field F] {m : ℕ}
    (z : Fin (m + m) → F) :
    tableMultilinearExt (bitwiseAndTable F m) z =
      ∑ j : Fin m, 2 ^ j.val * (z (Fin.castAdd m j) * z (Fin.natAdd m j)) := by
  have h (j : Fin m) : Fin.castAdd m j ≠ Fin.natAdd m j := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp_rw [tableMultilinearExt, MetaMathlibExt.Complexity.KeyTheorems.Algebrization.multilinearExt,
    decide_eq_true_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    bitwiseAndTable_eq_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_weight_pair (h _)]

/-- The circuit whose gate and output `j` multiply the inputs `j` and `m + j`. -/
private def pairProducts (F : Type*) (m : ℕ) : ArithmeticCircuit F (Fin (m + m)) (Fin m) where
  size := m
  gate j := .mul (.input (Fin.castAdd m j)) (.input (Fin.natAdd m j))
  output := .node

/-- Over a field `F`, output `j` of the pair-product circuit is the product of the inputs `j` and
`m + j`. -/
private theorem evaluate_pairProducts {F : Type*} [Field F] {m : ℕ} (z : Fin (m + m) → F)
    (j : Fin m) :
    (pairProducts F m).evaluate z j = z (Fin.castAdd m j) * z (Fin.natAdd m j) := by
  simp [pairProducts, ArithmeticCircuit.evaluate, ArithmeticCircuit.evaluateNode,
    ArithmeticOperand.evaluate, ArithmeticGate.evaluate]

/-- Over a field `F`, some circuit with at most `3 * m` gates computes the multilinear extension of
the table of AND on two words of `m` bits. -/
private theorem exists_circuit_bitwiseAndTable (F : Type*) [Field F] (m : ℕ) :
    ∃ E : ArithmeticCircuit F (Fin (m + m)) Unit, E.size ≤ 3 * m ∧
      ∀ z, E.evaluate z () = tableMultilinearExt (bitwiseAndTable F m) z := by
  refine ⟨(ArithmeticCircuit.linearCombination (fun (_ : Unit) (j : Fin m) => (2 : F) ^ j.val)
    fun _ j => j).subst (pairProducts F m), ?_, fun z => ?_⟩
  · rw [ArithmeticCircuit.size_subst, ArithmeticCircuit.size_linearCombination]
    simp only [pairProducts, Fintype.card_unit, Fintype.card_fin]
    omega
  · rw [ArithmeticCircuit.evaluate_subst, ArithmeticCircuit.evaluate_linearCombination,
      tableMultilinearExt_bitwiseAndTable]
    simp only [evaluate_pairProducts]

/-- **Bitwise instruction tables decompose into small chunk tables.** Let $F$ be a field and let
$c, m \in \mathbb{N}$ with $c \ge 1$. Put $W = cm$, so that $W/c = m$, and write
$\mathrm{AND}_n(x, y)$ for the bitwise AND of two $n$-bit words, read as a natural number.

- **Words.** Let $x, y$ be $W$-bit words. For $i < c$ let $x_i$ be the $m$-bit word formed by the
  bits $im, \dots, im + m - 1$ of $x$, and let $y_i$ be the same chunk of $y$. Then
  $x = \sum_{i<c} 2^{im} x_i$ and
  $\mathrm{AND}_W(x, y) = \sum_{i<c} 2^{im}\, \mathrm{AND}_m(x_i, y_i)$. The second equation also
  holds with bitwise OR, and with bitwise exclusive OR, in place of AND on both sides.
- **Table.** Index the table of $\mathrm{AND}_W$, which has $2^{2W}$ entries in $F$, by $c$ chunks
  $r = (r_0, \dots, r_{c-1})$ of $2m$ bits, where $r_i$ holds the bits of $x_i$ followed by the bits
  of $y_i$, least significant bit first. Its entry at $r$ is $\sum_{i<c} 2^{im}\, T[r_i]$, where $T$
  is the table of $\mathrm{AND}_m$, which has $2^{2m} = 2^{2W/c}$ entries in $F$.
- **Decomposability.** With this indexing the table of $\mathrm{AND}_W$ is $c$-decomposable with $c$
  subtables and cost constants $2$ and $0$. The previous formula writes it with $T$ as every
  subtable.
- **Extension.** At every $(a, b) \in F^m \times F^m$ the multilinear extension of $T$ is
  $\widetilde{T}(a, b) = \sum_{j<m} 2^j a_j b_j$.
- **Cost.** One arithmetic circuit over $F$ with $2m$ inputs, one output and at most $3m = 3W/c$
  gates evaluates to $\widetilde{T}(a, b)$ at every $(a, b) \in F^m \times F^m$.

Evaluation in time $O(W/c)$ is read as the circuit bound in the last item, with the cost convention
of decomposable lookup tables: each addition, subtraction or multiplication is one gate, and
constants (here the powers of two) and input access are free. The constants $2$, $0$ and $3$ are
derived here.
For $m = 0$ every word is empty and both tables have the single entry $0$.

Source: A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*,
EUROCRYPT 2024, and its version IACR ePrint 2023/1217 (not read; unverified); [S. Setty, J. Thaler
and R. Wahby, *Unlocking the Lookup Singularity with Lasso*, EUROCRYPT 2024, LNCS 14656 (not read;
unverified)][setty2024lasso], and its version IACR ePrint 2023/1216 (not read; unverified). -/
theorem bitwise_table_decomposition (F : Type*) [Field F] {c : ℕ} (hc : 0 < c) (m : ℕ) :
    (∀ x y : BitVec (c * m),
      x.toNat = ∑ i : Fin c, 2 ^ (i.val * m) * (x.extractLsb' (i.val * m) m).toNat ∧
      (x &&& y).toNat = ∑ i : Fin c, 2 ^ (i.val * m) *
        (x.extractLsb' (i.val * m) m &&& y.extractLsb' (i.val * m) m).toNat ∧
      (x ||| y).toNat = ∑ i : Fin c, 2 ^ (i.val * m) *
        (x.extractLsb' (i.val * m) m ||| y.extractLsb' (i.val * m) m).toNat ∧
      (x ^^^ y).toNat = ∑ i : Fin c, 2 ^ (i.val * m) *
        (x.extractLsb' (i.val * m) m ^^^ y.extractLsb' (i.val * m) m).toNat) ∧
    (∀ r : Fin c → Fin (m + m) → Bool, bitwiseAndTable F (c * m) (chunkPairEquiv c m r) =
      ∑ i : Fin c, 2 ^ (i.val * m) * bitwiseAndTable F m (r i)) ∧
    IsDecomposableTable F c c 2 0
      (fun r : Fin c → Fin (m + m) → Bool => bitwiseAndTable F (c * m) (chunkPairEquiv c m r)) ∧
    (∀ z : Fin (m + m) → F, tableMultilinearExt (bitwiseAndTable F m) z =
      ∑ j : Fin m, 2 ^ j.val * (z (Fin.castAdd m j) * z (Fin.natAdd m j))) ∧
    ∃ E : ArithmeticCircuit F (Fin (m + m)) Unit, E.size ≤ 3 * m ∧
      ∀ z, E.evaluate z () = tableMultilinearExt (bitwiseAndTable F m) z := by
  refine ⟨fun x y => ⟨toNat_eq_sum_chunks x, ?_, ?_, ?_⟩, bitwiseAndTable_chunkPairEquiv F, ?_,
    tableMultilinearExt_bitwiseAndTable, exists_circuit_bitwiseAndTable F m⟩
  · simpa only [BitVec.extractLsb'_and] using toNat_eq_sum_chunks (x &&& y)
  · simpa only [BitVec.extractLsb'_or] using toNat_eq_sum_chunks (x ||| y)
  · simpa only [BitVec.extractLsb'_xor] using toNat_eq_sum_chunks (x ^^^ y)
  · obtain ⟨E, hsize, hE⟩ := exists_circuit_bitwiseAndTable F m
    refine ⟨hc, fun _ => bitwiseAndTable F m, fun _ => E,
      ∑ i : Fin c, MvPolynomial.C (2 ^ (i.val * m)) * MvPolynomial.X i, id, fun _ => hE,
      fun _ => ?_, fun j => ?_, ?_, fun r => ?_⟩
    · exact hsize.trans (by have := Nat.le_mul_of_pos_left (m + m) hc; omega)
    · refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
      rw [MvPolynomial.degreeOf_X]
      split_ifs <;> simp
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
      exact hc
    · simp [bitwiseAndTable_chunkPairEquiv]

end Cslib.Complexity.DecomposableLookupTables

end
