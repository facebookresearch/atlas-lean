/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Operations

/-!
# Fixed programs on adjacent wires

A program acts on a list with at most five live bits. The shape of each operation
depends on its index and the current list length. The correctness check tracks these
lengths independently of the values and validates the Boolean action on both inputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- The two instructions on a zero-based wire index. -/
inductive Op
  | dup (j : ℕ)
  | nand (j : ℕ)

namespace Op

/-- Predicted wire count after one instruction on `n` wires. For a valid instruction
this equals the length of its output on any input of length `n`. -/
def count (n : ℕ) : Op → ℕ
  | .dup _ => n + 1
  | .nand _ => n - 1

/-- Ensure the input indices exist and neither wire list exceeds length five. -/
def valid (n : ℕ) : Op → Bool
  | .dup j => decide (j < n ∧ n < 5)
  | .nand j => decide (j + 1 < n ∧ n ≤ 5)

/-- Construct the block for an instruction on `n` wires. It implements the instruction
when `valid n` accepts it. -/
def block (n : ℕ) : Op → Block
  | .dup j => (splitFirst (n - (j + 1))).extendLanes j (n + 1)
  | .nand j => (mergeFirst (n - (j + 2))).extendLanes j n

/-- The corresponding action on the list of live bits. -/
def act : Op → List Bool → List Bool
  | .dup j => dupAt j
  | .nand j => nandAt j

/-- The two instructions cost two and five tile rows, respectively. -/
def rows : Op → ℕ
  | .dup _ => 2
  | .nand _ => 5

private theorem step {n : ℕ} {op : Op} (h : valid n op) :
    (block n op).Computes n (count n op) op.act ∧ (block n op).height = op.rows := by
  cases op with
  | dup j =>
    have hj := of_decide_eq_true (show decide (j < n ∧ n < 5) from h)
    let k := n - (j + 1)
    have he : j + k + 1 = n := by unfold k; omega
    have he' : j + k + 2 = n + 1 := by omega
    have hh := (heights j k).1
    have hc := dup_computes j k (by omega)
    rw [he'] at hh hc
    rw [he] at hc
    exact ⟨hc, hh⟩
  | nand j =>
    have hj := of_decide_eq_true (show decide (j + 1 < n ∧ n ≤ 5) from h)
    let k := n - (j + 2)
    have he : j + k + 2 = n := by unfold k; omega
    have he' : j + k + 1 = n - 1 := by omega
    have hh := (heights j k).2.1
    have hc := nand_computes j k (by omega)
    rw [he] at hh hc
    rw [he'] at hc
    exact ⟨hc, hh⟩

/-- Stack a list of instructions and finish with a single straight row. -/
def compile (n : ℕ) : List Op → Block
  | [] => idle n
  | op :: ops => (block n op).stack (compile (count n op) ops)

/-- Execute the instructions on their list of input bits. -/
def run : List Op → List Bool → List Bool
  | [] => id
  | op :: ops => run ops ∘ op.act

/-- Check all live wire counts starting at `n`, requiring two outputs. -/
def check (n : ℕ) : List Op → Bool
  | [] => n == 2
  | op :: ops => valid n op && check (count n op) ops

/-- Validated programs implement their list functions in a strip of width 128.
The height is one plus the sum of instruction heights. -/
theorem computes {n : ℕ} {ops : List Op} (h : check n ops) :
    (compile n ops).Computes n 2 (run ops) ∧
      (compile n ops).height = (ops.map rows).sum + 1 := by
  induction ops generalizing n with
  | nil =>
    have : n = 2 := beq_iff_eq.mp h
    subst n
    exact ⟨idle_computes (by decide), rfl⟩
  | cons op ops ih =>
    rw [check, Bool.and_eq_true] at h
    obtain ⟨hx, hy⟩ := step h.1
    obtain ⟨hu, hv⟩ := ih h.2
    exact ⟨hx.stack hu, by simp only [compile, stack, hy, hv, List.map_cons,
      List.sum_cons, Nat.add_assoc]⟩

end Op

open Op

/-- Replace the pair at index `j` by its XOR, using two copies of the inner NAND. -/
def xorOps (j : ℕ) : List Op :=
  [.dup j, .dup (j + 2), .nand (j + 1), .dup (j + 1), .nand j, .nand (j + 1), .nand j]

/-- Exchange two bits by three alternating XOR updates. -/
def swapOps : List Op :=
  [.dup 1] ++ xorOps 0 ++ [.dup 0] ++ xorOps 1 ++ [.dup 1] ++ xorOps 0

/-- Before exchanging the wires, OR the second bit's match to the optional polarity
into the first. Absence selects the plain exchange. -/
def program : Option Bool → List Op
  | none => swapOps
  | some false => [.dup 1, .dup 0, .nand 0, .nand 0] ++ swapOps
  | some true => [.dup 1, .dup 0, .nand 0, .dup 1, .nand 1, .nand 0] ++ swapOps

/-- Update the accumulator with one variable, for a missing or signed literal. -/
def update (p : Option Bool) (a x : Bool) : Bool := a || (p == some x)

/-- For each optional polarity, all instruction indices and wire counts are valid.
The outgoing pair contains the original variable followed by the new accumulator. -/
theorem program_spec (p : Option Bool) :
    Op.check 2 (program p) ∧
      ∀ a x : Bool, Op.run (program p) [a, x] = [x, update p a x] := by
  cases p with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

/-- Add straight wires below the fixed programs to bring each strip to height 107. -/
def padded (p : Option Bool) : Block :=
  (Op.compile 2 (program p)).stack ((idle 2).copies (105 - ((program p).map rows).sum))

private theorem padded_spec (p : Option Bool) :
    (padded p).Computes 2 2 (Op.run (program p)) ∧ (padded p).height = 107 := by
  obtain ⟨h, e⟩ := Op.computes (program_spec p).1
  have hi := idle_computes (n := 2) (by decide)
  have hcopy (k : ℕ) : ((idle 2).copies k).Computes 2 2 id :=
    ⟨(copies_width _ _).trans hi.width, fun _ e => e, hi.drive.copies k⟩
  refine ⟨h.stack (hcopy _), ?_⟩
  have hl : ((program p).map rows).sum ≤ 105 := by
    cases p with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  simp only [padded, stack, e, copies_height, show (idle 2).height = 1 from rfl, one_mul]
  omega

/-- The padded strip computes the two-wire operation on the standard contacts
of its two inputs. -/
theorem padded_drives (p : Option Bool) :
    (padded p).Drives (fun _ : Bool × Bool => True)
      (fun a => bundle [a.1, a.2]) (fun a => bundle [a.2, update p a.1 a.2]) := by
  apply (padded_spec p).1.drive.reindex (fun a => [a.1, a.2])
  · intros; rfl
  · rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩) h <;> simp at h
    exact ⟨(a, b), trivial, rfl⟩
  · simp
  · intros; rfl
  · intro a _
    rw [(program_spec p).2]

/-- The three padded programs all have width 128 and height 107. -/
theorem padded_size (p : Option Bool) :
    (padded p).width = 128 ∧ (padded p).height = 107 :=
  ⟨(padded_spec p).1.width, (padded_spec p).2⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
