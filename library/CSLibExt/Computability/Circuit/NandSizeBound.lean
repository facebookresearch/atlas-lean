/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Synthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A gate bound for binary NAND circuits

The size is the number of gates in a single straight-line circuit with designated output wires.
The same bound applies to every truth table of the given input and output lengths.
-/

public section

namespace Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ v => !(v 0 && v 1)) : Interpretation Nand Bool)

-- Both constants become available for the price of three gates, regardless of the input value.
private theorem synthesize_nand_constants {n : ℕ} (i : Fin n) :
    Synthesis evalNand (inputs n) {fun _ => true, fun _ => false} 3 := by
  have hx : Synthesis evalNand (inputs n) {fun x => x i} 0 := Synthesis.of_mem ⟨i, rfl⟩
  have hone : Synthesis evalNand (inputs n) {fun _ => true} 2 := by
    convert hx.binary (hx.unary ()) () using 2
    funext x
    change true = !(x i && !(x i && x i))
    cases x i <;> rfl
  have hwire : Synthesis evalNand (inputs n ∪ {fun _ => true}) {fun _ => true} 0 :=
    Synthesis.of_mem (Set.mem_union_right _ rfl)
  simpa [Set.pair_comm] using hone.comp (hwire.unary ())

-- Keep the ambient wires fixed: v lists just the coordinates still to be inspected.
private theorem synthesize_nand_table {n k : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (hinputs : inputs n ⊆ s) (hconst : ∀ b : Bool, (fun _ => b) ∈ s)
    (v : Fin k → Fin n) (f : (Fin k → Bool) → Bool) :
    Synthesis evalNand s {fun x => f (x ∘ v)} (4 * (2 ^ k - 1)) := by
  induction k with
  | zero =>
    have h (x : Fin n → Bool) : x ∘ v = Fin.elim0 := Subsingleton.elim _ _
    simpa only [h, pow_zero, Nat.sub_self, Nat.mul_zero] using
      (Synthesis.of_mem (I := evalNand) (hconst (f Fin.elim0)))
  | succ k ih =>
    have sel : Synthesis evalNand s {fun x => x (v 0)} 0 :=
      Synthesis.of_mem (hinputs ⟨v 0, rfl⟩)
    have lo := ih (Fin.tail v) (fun z => f (Fin.cons false z))
    have hi := ih (Fin.tail v) (fun z => f (Fin.cons true z))
    -- NAND(lo, NOT(sel)) and NAND(hi, sel) feed the final NAND.
    convert (lo.binary (sel.unary ()) ()).binary (hi.binary sel ()) () using 1
    · congr 1
      funext x
      change f (x ∘ v) = !(!(f (Fin.cons false (x ∘ Fin.tail v)) && !(x (v 0) && x (v 0))) &&
        !(f (Fin.cons true (x ∘ Fin.tail v)) && x (v 0)))
      have h := Fin.cons_self_tail (x ∘ v)
      change Fin.cons (x (v 0)) (x ∘ Fin.tail v) = x ∘ v at h
      cases hv : x (v 0) <;> rw [hv] at h <;> simp [h]
    · rw [pow_succ]
      have : 0 < 2 ^ k := Nat.two_pow_pos _
      omega

/-- **A gate bound for multioutput NAND circuits.** Every Boolean function on $n>0$ input bits
with $m>0$ output bits is computed by a single
circuit with at most $4m2^n$ binary NAND gates. The circuit has no primitive constant gates;
fan-out and the designation of output wires do not count as gates.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 web draft, §6.1, p. 102, paragraph following
Definition 6.1, <https://theory.cs.princeton.edu/complexity/book.pdf>. The authors state
universality of AND, OR and NOT for Boolean maps. The multioutput bound $4m2^n$ for
constant-free NAND gates on nonempty input tuples is proved here. -/
theorem exists_nand_circuit_size_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : (Fin n → Bool) → Fin m → Bool) :
    ∃ c : Circuit Nand n m, c.Computes evalNand f ∧ c.size ≤ 4 * m * 2 ^ n := by
  have hc := synthesize_nand_constants (⟨0, hn⟩ : Fin n)
  have hconst (b : Bool) : (fun _ => b) ∈ inputs n ∪ {fun _ => true, fun _ => false} :=
    Set.mem_union_right _ (by cases b <;> simp)
  have hout (j : Fin m) := synthesize_nand_table Set.subset_union_left hconst id (fun x => f x j)
  obtain ⟨c, hf, hs⟩ := (hc.trans (Synthesis.family _ _ hout)).exists_circuit_outputs
  refine ⟨c, hf, hs.trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change 3 + m * (4 * (2 ^ n - 1)) ≤ _
  rw [← Nat.mul_assoc, Nat.mul_comm m 4, Nat.mul_sub, Nat.mul_one]
  have h : 4 * m ≤ 4 * m * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

end Cslib.Circuits
