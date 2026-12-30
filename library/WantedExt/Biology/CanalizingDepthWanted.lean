/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.OrderedSetPartition

/-!
# Canalizing depth and ordered layers of Boolean functions

The nested rule and the layer representation are independent specifications. Cores are
functions on the original cube that ignore the selected coordinates. The sampling claim
uses fair bits and counts instructions on a unit-cost natural-number RAM.
-/

@[expose] public section

namespace BooleanFunction.Canalizing

open Cslib.Decidability (RAMInstr RAMState ramExecN ramInit)

abbrev Rule (n : ℕ) := (Fin n → ZMod 2) → ZMod 2

variable {n : ℕ}

def IsCanalizing (f : Rule n) : Prop :=
  (∃ x y, f x ≠ f y) ∧ ∃ i a b, ∀ x, x i = a → f x = b

-- An empty sequence of tests leaves just the noncanalizing core.
def HasDepth (f : Rule n) (k : ℕ) : Prop :=
  ∃ (i : Fin k ↪ Fin n) (a b : Fin k → ZMod 2) (g : Rule n),
    DependsOn g (Set.range i)ᶜ ∧ ¬ IsCanalizing g ∧
    (∀ j : Fin k, j.val + 1 = k → g ≠ fun _ => b j) ∧
    ∀ x, (∀ j, (∀ l < j, x (i l) ≠ a l) → x (i j) = a j → f x = b j) ∧
      ((∀ j, x (i j) ≠ a j) → f x = g x)

-- A proposal includes the bits on the unselected coordinates, even though they are unused.
structure Layers (n : ℕ) where
  selected : Finset (Fin n)
  blocks : List (Finset (Fin n))
  partition : MetaMathlibExt.IsOrderedSetPartition selected blocks
  a : Fin n → ZMod 2
  b : ZMod 2
  core : Rule n
  remaining : DependsOn core (selected : Set (Fin n))ᶜ

-- No outer bit for an empty partition. Otherwise the outermost addition is b, not 1.
def Layers.eval (d : Layers n) : Rule n := fun x =>
  match d.blocks with
  | [] => d.core x
  | first :: rest =>
    let M := fun B : Finset (Fin n) => ∏ i ∈ B, (x i + d.a i)
    M first * rest.foldr (fun B p => M B * p + 1) (d.core x) + d.b

-- Depth zero samples all noncanalizing rules, including zero. Positive depth uses a
-- nonzero polynomial core and applies the two constant-core exceptions.
def Layers.Accept (d : Layers n) : Prop :=
  ¬ IsCanalizing d.core ∧ (d.blocks ≠ [] → d.core ≠ 0) ∧
  (d.core = 1 → 1 < d.blocks.length → ∀ B, d.blocks.getLast? = some B → 2 ≤ B.card) ∧
  (d.core = 1 → d.blocks.length = 1 → d.selected.card = 1 → d.b = 0)

-- The normal form is for nonzero rules; unused bit slots have a fixed encoding.
def Layers.Normal (d : Layers n) : Prop :=
  d.Accept ∧ d.core ≠ 0 ∧ (∀ i ∉ d.selected, d.a i = 0) ∧ (d.blocks = [] → d.b = 0)

abbrev Proposal (n k : ℕ) := {d : Layers n // d.selected.card = k}

-- Registers record the proposal itself, not just the success flag. Rows of both tables
-- use the little-endian input index. The output table is required only upon acceptance.
def Layers.Recorded (d : Layers n) (s : RAMState) : Prop :=
  s.regs 0 = d.b.val ∧ (∀ i, s.regs (1 + i.val) = (d.a i).val) ∧
  (∀ i ∉ d.selected, s.regs (1 + n + i.val) = 0) ∧
  (∀ j : Fin d.blocks.length, ∀ i ∈ d.blocks.get j, s.regs (1 + n + i.val) = j.val + 1) ∧
  (d.Accept → s.acc = 1) ∧ (¬ d.Accept → s.acc = 0) ∧
  ∀ x : Fin n → ZMod 2,
    let row := ∑ i, (x i).val * 2 ^ i.val
    s.regs (1 + 2 * n + row) = (d.core x).val ∧
    (d.Accept → s.regs (1 + 2 * n + 2 ^ n + row) = (d.eval x).val)

-- Each proposal has one seed; surplus seeds reject. The first program computes the number
-- of fair bits, and the second materializes the proposal, tests it and writes the result.
-- Expected work per success is total work over the seeds divided by the success count.
def Samples (width trial : List RAMInstr) (C n k : ℕ) : Prop :=
  let successes := Nat.card {d : Proposal n k // d.val.Accept}
  0 < successes ∧
  (∃ m : ℕ, 0 < m ∧ ∀ f : Rule n,
    let count := Nat.card {d : Proposal n k // d.val.Accept ∧ d.val.eval = f}
    (HasDepth f k → count = m) ∧ (¬ HasDepth f k → count = 0)) ∧
  ∃ (t w : ℕ) (draw : (Fin w → Bool) → Option (Proposal n k)) (time : (Fin w → Bool) → ℕ),
    let init := ramExecN width t (ramInit [n, k])
    width.length ≤ init.pc ∧ init.acc = w ∧
    (∀ d, ∃! u, draw u = some d) ∧
    (∀ u, let input := n :: k :: w :: List.ofFn (fun i => (u i).toNat)
          let s := ramExecN trial (time u) (ramInit input)
          trial.length ≤ s.pc ∧ match draw u with
          | none => s.acc = 0
          | some d => d.val.Recorded s) ∧
    (∑ u, (t + w + time u)) ≤ C * (n + 1) * 2 ^ n * successes

/-- **Canalizing depth and the layer decomposition of Boolean functions.** The ATLAS page
credits Paul, Pogudin, Qin and Laubenbacher for the depth definitions, the layer decomposition
of He and Macaulay and the positive-depth sampler. The target is as follows.

A nonconstant Boolean function is canalizing if fixing one input bit can force its value.
Every Boolean function on $n$ bits has a unique depth $k$:
it tests $k$ distinct coordinates in order and returns the prescribed output at the first
match. With no match it uses a noncanalizing function of the remaining variables, not
identically the last test's output if $k > 0$.

Each nonzero function has a unique ordered list of nonempty disjoint layers, literal bits,
nonzero noncanalizing core on the remaining variables and outer bit. Over $\mathbb{F}_2$ each
layer multiplies the inner value by the product of its shifted bits, then adds one, except
that the outer layer adds the outer bit. For core one, the last
of several layers has size at least two, and a sole singleton layer has outer bit zero.
With no layers there is only the core. The sum of the layer sizes equals the depth.

For every $0 ≤ k ≤ n$, uniform proposals of $n+1$ bits, a $k$-subset, an ordered partition
of it and a core truth table, conditioned on the core and layer restrictions, give equal
positive multiplicity to every depth-$k$ function and none to others. The expected work
is $O(n 2^n)$ uniformly in $k$. The cost convention here uses two fixed natural-number RAM
programs for the bit count and trial, fair bit draws, one seed per proposal, rejection of
spare seeds, and explicit truth-table output.

The depth-zero case is an extension here: the sampler returns the core without an outer
bit and allows the zero core, so the zero function is among the outputs. Algorithm 2,
step 1(d), always requires a nonzero core; the source neither states nor proves this
extended sampling claim (not read; unverified).

Source: [E. Paul, G. Pogudin, W. Qin and R. Laubenbacher, *The dynamics of canalizing Boolean
networks* (Definitions 3–6, Theorem 1, Algorithms 2–3 and Remarks 2–3)][paul2020canalizing]
(not read; unverified). -/
theorem_wanted depth_layers_and_sampling :
    (∀ (n : ℕ) (f : Rule n), ∃! k, HasDepth f k) ∧
    (∀ (n : ℕ) (f : Rule n), f ≠ 0 → ∃! d : Layers n, d.Normal ∧ d.eval = f) ∧
    (∀ (n : ℕ) (d : Layers n), d.Normal → HasDepth d.eval (d.blocks.map Finset.card).sum) ∧
    ∃ (width trial : List RAMInstr) (C : ℕ), ∀ n k, k ≤ n → Samples width trial C n k

end BooleanFunction.Canalizing
