/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Complexity
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# An arity-independent gate bound for synthesizing NAND

Count wire functions, including the input projections. A line whose function is already
available need not be built. A line producing a new function contributes one new table and
costs one gate. The number of arguments read by that gate never enters the count.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The uniform NAND gate cap and the bound
based on distinct truth tables are proved here.
-/

public section

namespace Cslib.Circuits

open Set

variable {σ : Signature} {U : Type*} {n g m : ℕ}

private theorem available_empty (I : Interpretation σ U) :
    available I (.empty : Program σ n 0) = inputs n := by
  apply Set.Subset.antisymm _ (inputs_subset_available _)
  rintro _ ⟨w, rfl⟩
  cases w with
  | input i => exact ⟨i, rfl⟩
  | gate j => exact j.elim0

private theorem available_gate (I : Interpretation σ U) (p : Program σ n g) (l : Line σ n g) :
    available I (p.gate l) = available I p ∪ {fun x ↦ l.eval I x (p.eval I x)} := by
  have hold (w : Wire n g) : (p.gate l).wireFunction I w.castSucc = p.wireFunction I w :=
    funext fun x ↦ p.trace_gate_castSucc l I x w
  have hlast := p.gateFunction_gate_last l I
  apply Set.Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    cases w using Wire.lastCases with
    | last => exact Or.inr hlast
    | castSucc w => exact Or.inl ⟨w, (hold w).symm⟩
  · rintro f (⟨w, rfl⟩ | hf)
    · exact ⟨w.castSucc, hold w⟩
    · exact ⟨.gate (Fin.last g), hlast.trans (Set.mem_singleton_iff.mp hf).symm⟩

/-- **Pay once per new wire function.** Fix any gate signature with specified finite arities,
an interpretation on a type $U$, and a straight-line program on $n$ inputs. Let $A$ be the set
of functions $(U^n\to U)$ on its input and gate wires and $P$ the set of input projections.
From any program already supplying $P$, all of $A$ can be synthesized while retaining its old
functions, with at most $\max\{|A|-|P|,0\}$ additional gates. Each gate, including a nullary
constant if supplied by the signature, costs one; reading a wire is free.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The bound that charges only newly realized
wire functions is proved here. -/
theorem Program.synthesis_available_of_distinct_count (p : Program σ n g) (I : Interpretation σ U) :
    Synthesis I (inputs n) (available I p) ((available I p).ncard - (inputs (U := U) n).ncard) := by
  induction p with
  | empty => rw [available_empty, Nat.sub_self]; exact Synthesis.of_subset Subset.rfl
  | gate p l ih =>
    let f := fun x ↦ l.eval I x (p.eval I x)
    rw [available_gate]
    change Synthesis I (inputs n) (available I p ∪ {f})
      ((available I p ∪ {f}).ncard - (inputs (U := U) n).ncard)
    by_cases hf : f ∈ available I p
    · simpa only [Set.union_singleton, Set.insert_eq_of_mem hf] using ih
    · have hgate : Synthesis I (inputs n ∪ available I p) {f} 1 :=
        Synthesis.gate l.op (fun j ↦ p.wireFunction I (l.wires j))
          (fun j ↦ Or.inr ⟨l.wires j, rfl⟩)
      have hfin : (available I p).Finite := Set.finite_range _
      have hP := Set.ncard_le_ncard (inputs_subset_available (I := I) p) hfin
      refine (ih.comp hgate).mono Subset.rfl Subset.rfl ?_
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hf hfin]
      omega

private theorem ncard_bool_inputs (n : ℕ) : (inputs (U := Bool) n).ncard = n := by
  have h : Function.Injective (fun (i : Fin n) (x : Fin n → Bool) ↦ x i) := by
    intro i j hij
    have hp := congrFun hij (fun k ↦ decide (i = k))
    simpa using hp
  exact (Set.ncard_range_of_injective h).trans (Nat.card_fin n)

/-- **Boolean circuit compression including projections.** Fix an arbitrary Boolean gate basis:
each symbol has a specified finite arity and a Boolean operation of that arity, with no common
fan-in bound required. Every circuit over it on $n$ input bits and $m$ designated outputs has
an equivalent circuit over the same basis using at most $\max\{2^{2^n}-n,0\}$ gates. Here gates
cost one, including available nullary constants; inputs, fan-out, and output selectors cost
nothing. Repeated outputs are allowed. No completeness assumption is needed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The compression bound with the input
projections already available is proved here. -/
theorem Circuit.exists_equivalent_size_le_truthTables (c : Circuit σ n m)
    (I : Interpretation σ Bool) : ∃ d : Circuit σ n m, d.eval I = c.eval I ∧
      d.size ≤ 2 ^ (2 ^ n) - n := by
  let f := fun j ↦ c.program.wireFunction I (c.outputs j)
  have hsub : Set.range f ⊆ available I c.program := by
    rintro _ ⟨j, rfl⟩
    exact ⟨c.outputs j, rfl⟩
  have hcount : (available I c.program).ncard ≤ 2 ^ (2 ^ n) := by
    simpa [Nat.card_fun, Nat.card_eq_fintype_card] using (available I c.program).ncard_le_card
  have hsize : (available I c.program).ncard - (inputs (U := Bool) n).ncard ≤ 2 ^ (2 ^ n) - n := by
    rw [ncard_bool_inputs]
    exact Nat.sub_le_sub_right hcount n
  have h := (c.program.synthesis_available_of_distinct_count I).mono Subset.rfl hsub hsize
  obtain ⟨d, hd, hsize⟩ := h.exists_circuit_outputs
  exact ⟨d, funext hd, hsize⟩

/-- **Fourteen-gate NAND from any implementation of NAND.** Suppose a Boolean basis of operations
with specified finite arities computes binary NAND on its two inputs. Then a single-output
circuit over that very basis computes $\neg(x_0\land x_1)$ in at most $14$ gates, regardless of
primitive arities. Selecting or duplicating input wires is free; nullary gates, if present,
count as gates. No assumption about producing constants with zero inputs is necessary.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The fourteen-gate cap on a realizable
two-input NAND is proved here. -/
theorem exists_nand_size_le_fourteen_of_computable (I : Interpretation σ Bool)
    (h : ∃ c : Circuit σ 2 1, c.Computes I (single fun x ↦ !(x 0 && x 1))) :
    ∃ d : Circuit σ 2 1, d.Computes I (single fun x ↦ !(x 0 && x 1)) ∧ d.size ≤ 14 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, he, hd⟩ := c.exists_equivalent_size_le_truthTables I
  exact ⟨d, fun x ↦ (congrFun he x).trans (hc x), by simpa using hd⟩

/-- **Uniform NAND gate cap over complete Boolean bases.** For every functionally complete
Boolean interpretation of primitive symbols with specified finite arities, there is a two-input,
single-output circuit computing $\neg(x_0\land x_1)$ using at most $14$ gates. CSLib completeness
provides circuits for all scalar Boolean functions at every input arity, including zero.
Constant inputs are not supplied for free; any nullary gate costs one. The constant $14$
does not depend on the choice, number or arities of the primitive symbols.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The same cap under functional completeness
is proved here. -/
theorem exists_nand_size_le_fourteen (I : Interpretation σ Bool) [I.IsComplete] :
    ∃ d : Circuit σ 2 1, d.Computes I (single fun x ↦ !(x 0 && x 1)) ∧ d.size ≤ 14 :=
  exists_nand_size_le_fourteen_of_computable I (Interpretation.IsComplete.exists_computes_single _)

/-- **Uniform bound for a set of fixed-arity Boolean operations.** Let $B$ be any subset of
operations $\{0,1\}^k\to\{0,1\}$, all with the same finite arity $k$. Suppose that for each
positive input count $n$ every scalar Boolean function on $n$ bits is computed by a circuit
whose gates are drawn from $B$. Then two-input NAND has such a circuit of size at most $14$,
independent of $k$ and $B$. Only operation gates are counted; input wires are free, but no
constant input bits are supplied. The hypothesis does not require circuits on zero inputs.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The common fourteen-gate bound for complete
fixed-arity families is proved here. -/
theorem exists_nand_size_le_fourteen_of_universal_set {k : ℕ} (B : Set ((Fin k → Bool) → Bool))
    (hB : ∀ n : ℕ, 0 < n → ∀ f : (Fin n → Bool) → Bool,
      ∃ c : Circuit (⟨B, fun _ ↦ k⟩ : Signature) n 1,
        c.Computes (fun op args ↦ op.val args) (single f)) :
    ∃ d : Circuit (⟨B, fun _ ↦ k⟩ : Signature) 2 1,
      d.Computes (fun op args ↦ op.val args) (single fun x ↦ !(x 0 && x 1)) ∧ d.size ≤ 14 :=
  exists_nand_size_le_fourteen_of_computable _ (hB 2 (by decide) _)

end Cslib.Circuits
