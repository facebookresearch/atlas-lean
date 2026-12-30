/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Trace

/-!
# Local circuits for adjacent lanes

Each slot has width twelve. The signal enters at column two and leaves at
column two in the same slot or one of its neighbors. A straight traversal
has six binary gates. A detour by two grid edges changes the polarity.

The NAND circuit has three ternary gates in row two. Their exact-one
constraints on `(!x, A, B)`, `(!y, A, C)` and `(B, C, t)` force `A = x && y`.
The output path below the branch in column eight inverts this bit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Patch

@[expose] public section

/-- Elementary operations on one or two slots. -/
inductive Chip
  /-- Empty slot. -/
  | blank
  /-- Carry one bit. -/
  | wire
  /-- Move one slot to the right. -/
  | right
  /-- Move one slot to the left. -/
  | left
  /-- Duplicate to the right. -/
  | fork
  /-- Combine two bits and put the result in the left slot. -/
  | nand
  /-- Arbitrary initial bit. -/
  | free
  /-- Discard a bit. -/
  | stop
  /-- Start with false. -/
  | low
  /-- Require true. -/
  | check
  /-- Require true and independently start with false. -/
  | reset
  deriving DecidableEq

namespace Chip

/-- Physical layouts with a common height of twelve. -/
def layout : Chip → Patch
  | .blank => ⟨12, 12, [], [],
      [],
      []⟩
  | .wire => ⟨12, 12, [2], [2],
      [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 1, .we⟩, ⟨(2, 4), 1, .we⟩, ⟨(2, 6), 1, .we⟩, ⟨(2, 8), 1, .we⟩,
       ⟨(2, 10), 1, .we⟩],
      [⟨(2, 1), 1, .we⟩, ⟨(2, 3), 1, .we⟩, ⟨(2, 5), 1, .we⟩, ⟨(2, 7), 1, .we⟩, ⟨(2, 9), 1, .we⟩,
       ⟨(2, 11), 1, .we⟩]⟩
  | .right => ⟨24, 12, [2], [14],
      [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 1, .we⟩, ⟨(2, 4), 1, .we⟩, ⟨(3, 5), 0, .we⟩, ⟨(5, 5), 0, .we⟩,
       ⟨(7, 5), 0, .we⟩, ⟨(9, 5), 0, .we⟩, ⟨(11, 5), 0, .we⟩, ⟨(13, 5), 0, .we⟩,
       ⟨(14, 6), 1, .we⟩, ⟨(14, 8), 1, .we⟩, ⟨(14, 10), 1, .we⟩],
      [⟨(2, 1), 1, .we⟩, ⟨(2, 3), 1, .we⟩, ⟨(2, 5), 1, .wn⟩, ⟨(4, 5), 0, .we⟩, ⟨(6, 5), 0, .we⟩,
       ⟨(8, 5), 0, .we⟩, ⟨(10, 5), 0, .we⟩, ⟨(12, 5), 0, .we⟩, ⟨(14, 5), 3, .wn⟩,
       ⟨(14, 7), 1, .we⟩, ⟨(14, 9), 1, .we⟩, ⟨(14, 11), 1, .we⟩]⟩
  | .left => ⟨24, 12, [14], [2],
      [⟨(14, 0), 1, .we⟩, ⟨(14, 2), 1, .we⟩, ⟨(14, 4), 1, .we⟩, ⟨(13, 5), 0, .we⟩,
       ⟨(11, 5), 0, .we⟩, ⟨(9, 5), 0, .we⟩, ⟨(7, 5), 0, .we⟩, ⟨(5, 5), 0, .we⟩,
       ⟨(3, 5), 0, .we⟩, ⟨(2, 6), 1, .we⟩, ⟨(2, 8), 1, .we⟩, ⟨(2, 10), 1, .we⟩],
      [⟨(14, 1), 1, .we⟩, ⟨(14, 3), 1, .we⟩, ⟨(14, 5), 0, .wn⟩, ⟨(12, 5), 0, .we⟩,
       ⟨(10, 5), 0, .we⟩, ⟨(8, 5), 0, .we⟩, ⟨(6, 5), 0, .we⟩, ⟨(4, 5), 0, .we⟩,
       ⟨(2, 5), 2, .wn⟩, ⟨(2, 7), 1, .we⟩, ⟨(2, 9), 1, .we⟩, ⟨(2, 11), 1, .we⟩]⟩
  | .fork => ⟨24, 12, [2], [2, 14],
      [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 1, .we⟩, ⟨(2, 4), 1, .we⟩, ⟨(2, 6), 1, .we⟩, ⟨(2, 8), 1, .we⟩,
       ⟨(2, 10), 1, .we⟩, ⟨(3, 5), 0, .we⟩, ⟨(5, 5), 0, .we⟩, ⟨(7, 5), 0, .we⟩,
       ⟨(9, 5), 0, .we⟩, ⟨(11, 5), 0, .we⟩, ⟨(13, 5), 0, .we⟩, ⟨(14, 6), 1, .we⟩,
       ⟨(14, 8), 1, .we⟩, ⟨(14, 10), 1, .we⟩],
      [⟨(2, 1), 1, .we⟩, ⟨(2, 3), 1, .we⟩, ⟨(2, 5), 1, .wne⟩, ⟨(2, 7), 1, .we⟩,
       ⟨(2, 9), 1, .we⟩, ⟨(2, 11), 1, .we⟩, ⟨(4, 5), 0, .we⟩, ⟨(6, 5), 0, .we⟩,
       ⟨(8, 5), 0, .we⟩, ⟨(10, 5), 0, .we⟩, ⟨(12, 5), 0, .we⟩, ⟨(14, 5), 3, .wn⟩,
       ⟨(14, 7), 1, .we⟩, ⟨(14, 9), 1, .we⟩, ⟨(14, 11), 1, .we⟩]⟩
  | .nand => ⟨24, 12, [2, 14], [2],
      [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 1, .wne⟩, ⟨(2, 4), 1, .we⟩, ⟨(3, 5), 0, .we⟩,
       ⟨(5, 5), 0, .we⟩, ⟨(7, 5), 0, .we⟩, ⟨(9, 5), 0, .we⟩, ⟨(11, 5), 0, .we⟩,
       ⟨(13, 5), 0, .we⟩, ⟨(14, 4), 1, .we⟩, ⟨(14, 2), 3, .wne⟩, ⟨(14, 0), 1, .we⟩,
       ⟨(4, 2), 0, .we⟩, ⟨(6, 2), 0, .we⟩, ⟨(8, 2), 2, .wne⟩, ⟨(10, 2), 0, .we⟩,
       ⟨(12, 2), 0, .we⟩, ⟨(8, 6), 1, .we⟩, ⟨(9, 7), 3, .wn⟩, ⟨(9, 9), 0, .wn⟩,
       ⟨(7, 9), 0, .we⟩, ⟨(5, 9), 0, .we⟩, ⟨(3, 9), 0, .we⟩, ⟨(2, 10), 1, .we⟩],
      [⟨(2, 1), 1, .we⟩, ⟨(2, 3), 1, .we⟩, ⟨(2, 5), 1, .wn⟩, ⟨(4, 5), 0, .we⟩, ⟨(6, 5), 0, .we⟩,
       ⟨(8, 5), 2, .wne⟩, ⟨(10, 5), 0, .we⟩, ⟨(12, 5), 0, .we⟩, ⟨(14, 5), 0, .wn⟩,
       ⟨(14, 3), 1, .we⟩, ⟨(14, 1), 1, .we⟩, ⟨(3, 2), 0, .we⟩, ⟨(5, 2), 0, .we⟩,
       ⟨(7, 2), 0, .we⟩, ⟨(9, 2), 0, .we⟩, ⟨(11, 2), 0, .we⟩, ⟨(13, 2), 0, .we⟩,
       ⟨(8, 3), 0, .n⟩, ⟨(8, 7), 1, .wn⟩, ⟨(9, 8), 1, .we⟩, ⟨(8, 9), 0, .we⟩,
       ⟨(6, 9), 0, .we⟩, ⟨(4, 9), 0, .we⟩, ⟨(2, 9), 2, .wn⟩, ⟨(2, 11), 1, .we⟩]⟩
  | .free => ⟨12, 12, [], [2],
      [⟨(2, 2), 1, .we⟩, ⟨(2, 4), 1, .we⟩, ⟨(2, 6), 1, .we⟩, ⟨(2, 8), 1, .we⟩,
       ⟨(2, 10), 1, .we⟩],
      [⟨(2, 1), 2, .n⟩, ⟨(2, 3), 1, .we⟩, ⟨(2, 5), 1, .we⟩, ⟨(2, 7), 1, .we⟩, ⟨(2, 9), 1, .we⟩,
       ⟨(2, 11), 1, .we⟩]⟩
  | .stop => ⟨12, 12, [2], [],
      [⟨(2, 0), 1, .we⟩],
      [⟨(2, 1), 0, .n⟩]⟩
  | .low => ⟨12, 12, [], [2],
      [⟨(2, 8), 2, .n⟩, ⟨(2, 10), 1, .we⟩],
      [⟨(2, 9), 1, .we⟩, ⟨(2, 11), 1, .we⟩]⟩
  | .check => ⟨12, 12, [2], [],
      [⟨(2, 0), 1, .wn⟩, ⟨(3, 1), 0, .wn⟩, ⟨(2, 2), 0, .n⟩],
      [⟨(3, 0), 3, .wn⟩, ⟨(2, 1), 2, .wn⟩]⟩
  | .reset => ⟨12, 12, [2], [2],
      [⟨(2, 0), 1, .wn⟩, ⟨(3, 1), 0, .wn⟩, ⟨(2, 2), 0, .n⟩, ⟨(2, 8), 2, .n⟩, ⟨(2, 10), 1, .we⟩],
      [⟨(3, 0), 3, .wn⟩, ⟨(2, 1), 2, .wn⟩, ⟨(2, 9), 1, .we⟩, ⟨(2, 11), 1, .we⟩]⟩

/-- Word relation of each layout for computation and for connectivity.
A NAND connects its inputs. Reset allows unrelated input and output colors. -/
def rule (c : Chip) (m : Mode) (x y : List Bool) : Prop :=
  match c, m with
  | .blank, _ => x = [] ∧ y = []
  | .wire, _ | .left, _ | .right, _ => ∃ a, x = [a] ∧ y = [a]
  | .fork, _ => ∃ a, x = [a] ∧ y = [a, a]
  | .nand, .logic => ∃ a b, x = [a, b] ∧ y = [!(a && b)]
  | .nand, .link => ∃ a, x = [a, a] ∧ y = [a]
  | .free, _ | .low, .link => x = [] ∧ ∃ b, y = [b]
  | .stop, _ | .check, .link => (∃ a, x = [a]) ∧ y = []
  | .low, .logic => x = [] ∧ y = [false]
  | .check, .logic => x = [true] ∧ y = []
  | .reset, .logic => x = [true] ∧ y = [false]
  | .reset, .link => (∃ a, x = [a]) ∧ ∃ b, y = [b]

end Chip

end

namespace Chip

private def unary (m : Mode) (a : Bool) := m = .logic → a = true

private def binary (m : Mode) (a b : Bool) := b = if m = .logic then !a else a

private def triple (m : Mode) (a b c : Bool) : Prop :=
  if m = .logic then (a = true ∧ b = false ∧ c = false) ∨
    (a = false ∧ b = true ∧ c = false) ∨ (a = false ∧ b = false ∧ c = true)
  else a = b ∧ b = c

private def condition (m : Mode) : List Bool → Prop
  | [a] => unary m a
  | [a, b] => binary m a b
  | [a, b, c] => triple m a b c
  | _ => False

private instance decCondition (m : Mode) (l : List Bool) : Decidable (condition m l) := by
  unfold condition
  split <;> try simp only [unary, binary, triple]
  all_goals infer_instance

private theorem local_test (m : Mode) (v : Cell → Bool) (t : Tile) :
    test m t v ↔ condition m ((List.finRange t.shape.arity).map (v ∘ t.read)) := by
  have aux (s : Shape) : ∀ f : s.Arm → Bool,
      (match m with
      | .logic => ∃! i, f i = true
      | .link => ∀ i j, f i = f j) ↔ condition m ((List.finRange s.arity).map f) := by
    cases m <;> cases s <;>
      simp only [ExistsUnique] <;> decide +kernel
  cases m <;> exact aux t.shape (v ∘ t.read)

private def laws (m : Mode) (v : Cell → Bool) (l : List Tile) : Prop :=
  l.foldr (fun t r => condition m ((List.finRange t.shape.arity).map (v ∘ t.read)) ∧ r) True

private theorem laws_iff (m : Mode) (v : Cell → Bool) (l : List Tile) :
    (∀ t ∈ l, test m t v) ↔ laws m v l := by
  induction l with
  | nil => simp [laws]
  | cons t l ih => rw [List.forall_mem_cons, local_test, ih]; rfl

private theorem valid (c : Chip) : c.layout.Valid := by
  cases c <;> constructor <;> decide +kernel

-- Reduce the gate list to equations before doing Boolean reasoning.
private def equations (m : Mode) (v : Cell → Bool) : Chip → Prop
  | .blank =>
    True
  | .wire =>
    binary m (v (2, -1)) (v (2, 1)) ∧ binary m (v (2, 1)) (v (2, 3)) ∧
    binary m (v (2, 3)) (v (2, 5)) ∧ binary m (v (2, 5)) (v (2, 7)) ∧
    binary m (v (2, 7)) (v (2, 9)) ∧ binary m (v (2, 9)) (v (2, 11)) ∧ True
  | .right =>
    binary m (v (2, -1)) (v (2, 1)) ∧ binary m (v (2, 1)) (v (2, 3)) ∧
    binary m (v (2, 3)) (v (2, 5)) ∧ binary m (v (2, 5)) (v (4, 5)) ∧
    binary m (v (4, 5)) (v (6, 5)) ∧ binary m (v (6, 5)) (v (8, 5)) ∧
    binary m (v (8, 5)) (v (10, 5)) ∧ binary m (v (10, 5)) (v (12, 5)) ∧
    binary m (v (12, 5)) (v (14, 5)) ∧ binary m (v (14, 5)) (v (14, 7)) ∧
    binary m (v (14, 7)) (v (14, 9)) ∧ binary m (v (14, 9)) (v (14, 11)) ∧ True
  | .left =>
    binary m (v (14, -1)) (v (14, 1)) ∧ binary m (v (14, 1)) (v (14, 3)) ∧
    binary m (v (14, 3)) (v (14, 5)) ∧ binary m (v (12, 5)) (v (14, 5)) ∧
    binary m (v (10, 5)) (v (12, 5)) ∧ binary m (v (8, 5)) (v (10, 5)) ∧
    binary m (v (6, 5)) (v (8, 5)) ∧ binary m (v (4, 5)) (v (6, 5)) ∧
    binary m (v (2, 5)) (v (4, 5)) ∧ binary m (v (2, 5)) (v (2, 7)) ∧
    binary m (v (2, 7)) (v (2, 9)) ∧ binary m (v (2, 9)) (v (2, 11)) ∧ True
  | .fork =>
    binary m (v (2, -1)) (v (2, 1)) ∧ binary m (v (2, 1)) (v (2, 3)) ∧
    binary m (v (2, 3)) (v (2, 5)) ∧ binary m (v (2, 5)) (v (2, 7)) ∧
    binary m (v (2, 7)) (v (2, 9)) ∧ binary m (v (2, 9)) (v (2, 11)) ∧
    binary m (v (2, 5)) (v (4, 5)) ∧ binary m (v (4, 5)) (v (6, 5)) ∧
    binary m (v (6, 5)) (v (8, 5)) ∧ binary m (v (8, 5)) (v (10, 5)) ∧
    binary m (v (10, 5)) (v (12, 5)) ∧ binary m (v (12, 5)) (v (14, 5)) ∧
    binary m (v (14, 5)) (v (14, 7)) ∧ binary m (v (14, 7)) (v (14, 9)) ∧
    binary m (v (14, 9)) (v (14, 11)) ∧ True
  | .nand =>
    binary m (v (2, -1)) (v (2, 1)) ∧ triple m (v (2, 1)) (v (3, 2)) (v (2, 3)) ∧
    binary m (v (2, 3)) (v (2, 5)) ∧ binary m (v (2, 5)) (v (4, 5)) ∧
    binary m (v (4, 5)) (v (6, 5)) ∧ binary m (v (6, 5)) (v (8, 5)) ∧
    binary m (v (8, 5)) (v (10, 5)) ∧ binary m (v (10, 5)) (v (12, 5)) ∧
    binary m (v (12, 5)) (v (14, 5)) ∧ binary m (v (14, 3)) (v (14, 5)) ∧
    triple m (v (14, 3)) (v (13, 2)) (v (14, 1)) ∧
    binary m (v (14, -1)) (v (14, 1)) ∧ binary m (v (3, 2)) (v (5, 2)) ∧
    binary m (v (5, 2)) (v (7, 2)) ∧ triple m (v (9, 2)) (v (8, 3)) (v (7, 2)) ∧
    binary m (v (9, 2)) (v (11, 2)) ∧ binary m (v (11, 2)) (v (13, 2)) ∧
    binary m (v (8, 5)) (v (8, 7)) ∧ binary m (v (9, 8)) (v (8, 7)) ∧
    binary m (v (8, 9)) (v (9, 8)) ∧ binary m (v (6, 9)) (v (8, 9)) ∧
    binary m (v (4, 9)) (v (6, 9)) ∧ binary m (v (2, 9)) (v (4, 9)) ∧
    binary m (v (2, 9)) (v (2, 11)) ∧ True
  | .free =>
    binary m (v (2, 1)) (v (2, 3)) ∧ binary m (v (2, 3)) (v (2, 5)) ∧
    binary m (v (2, 5)) (v (2, 7)) ∧ binary m (v (2, 7)) (v (2, 9)) ∧
    binary m (v (2, 9)) (v (2, 11)) ∧ True
  | .stop =>
    binary m (v (2, -1)) (v (2, 1)) ∧ True
  | .low =>
    unary m (v (2, 9)) ∧ binary m (v (2, 9)) (v (2, 11)) ∧ True
  | .check =>
    binary m (v (2, -1)) (v (3, 0)) ∧ binary m (v (2, 1)) (v (3, 0)) ∧
    unary m (v (2, 1)) ∧ True
  | .reset =>
    binary m (v (2, -1)) (v (3, 0)) ∧ binary m (v (2, 1)) (v (3, 0)) ∧
    unary m (v (2, 1)) ∧ unary m (v (2, 9)) ∧ binary m (v (2, 9)) (v (2, 11)) ∧ True

private theorem equations_iff (c : Chip) (m : Mode) (v : Cell → Bool) :
    (∀ t ∈ c.layout.gates, test m t v) ↔ equations m v c := by
  rw [laws_iff]
  cases c <;> rfl

private theorem sound (c : Chip) (m : Mode) {x y : List Bool} :
    c.layout.Rel m x y → c.rule m x y := by
  rintro ⟨v, h, rfl, rfl⟩
  rw [equations_iff] at h
  cases c <;> cases m <;>
    simp only [layout, bits, rule, equations, unary, binary, triple, ↓reduceIte, reduceCtorEq,
      List.map_cons, List.map_nil, List.cons.injEq, Int.reduceSub, and_true, exists_eq_left',
      Bool.exists_bool] at h ⊢
  all_goals first | grind | cases h₀ : v (2, -1) <;> grind | cases h₁ : v (14, -1) <;> grind

/-- Each elementary circuit is valid and every component reaches an
exposed input or output. In particular the two parts of reset can be
covered from opposite sides. -/
public theorem covered (c : Chip) : c.layout.Covered := by
  refine ⟨valid c, ?_⟩
  rintro v x y ⟨h, rfl, rfl⟩ b hx hy
  rw [equations_iff] at h
  cases c <;> simp [layout, bits, equations, unary, binary, triple] at h hx hy ⊢ <;> grind

private theorem witness {p : Patch} {x y : List Bool} (cells : List Cell)
    (h : let v := fun s => decide (s ∈ cells)
         (∀ t ∈ p.gates, condition .logic ((List.finRange t.shape.arity).map (v ∘ t.read))) ∧
           bits v 0 p.ins = x ∧ bits v p.h p.outs = y) :
    p.Rel .logic x y := by
  exact ⟨fun s => decide (s ∈ cells), fun t ht => (local_test _ _ _).mpr (h.1 t ht), h.2⟩

-- List all the true signal positions for each permitted assignment.
private theorem realize (c : Chip) {x y : List Bool} :
    c.rule .logic x y → c.layout.Rel .logic x y := by
  cases c with
  | blank =>
    rintro ⟨rfl, rfl⟩
    exact witness [] (by decide +kernel)
  | wire =>
    rintro ⟨a, rfl, rfl⟩
    cases a
    · exact witness [(2, 1), (2, 5), (2, 9)] (by decide +kernel)
    · exact witness [(2, -1), (2, 3), (2, 7), (2, 11)] (by decide +kernel)
  | right =>
    rintro ⟨a, rfl, rfl⟩
    cases a
    · exact witness
        [(2, 1), (2, 5), (6, 5), (10, 5), (14, 5), (14, 9)] (by decide +kernel)
    · exact witness
        [(2, -1), (2, 3), (4, 5), (8, 5), (12, 5), (14, 7), (14, 11)]
        (by decide +kernel)
  | left =>
    rintro ⟨a, rfl, rfl⟩
    cases a
    · exact witness
        [(2, 5), (2, 9), (6, 5), (10, 5), (14, 1), (14, 5)] (by decide +kernel)
    · exact witness
        [(2, 7), (2, 11), (4, 5), (8, 5), (12, 5), (14, -1), (14, 3)] (by decide +kernel)
  | fork =>
    rintro ⟨a, rfl, rfl⟩
    cases a
    · exact witness
        [(2, 1), (2, 5), (2, 9), (6, 5), (10, 5), (14, 5), (14, 9)] (by decide +kernel)
    · exact witness
        [(2, -1), (2, 3), (2, 7), (2, 11), (4, 5), (8, 5), (12, 5), (14, 7), (14, 11)]
        (by decide +kernel)
  | nand =>
    rintro ⟨a, b, rfl, rfl⟩
    cases a <;> cases b
    · exact witness
        [(2, 1), (2, 5), (2, 11), (4, 9), (5, 2), (6, 5), (8, 3), (8, 7), (8, 9), (10, 5),
         (11, 2), (14, 1), (14, 5)] (by decide +kernel)
    · exact witness
        [(2, 1), (2, 5), (2, 11), (4, 9), (5, 2), (6, 5), (8, 7), (8, 9), (9, 2), (10, 5),
         (13, 2), (14, -1), (14, 5)] (by decide +kernel)
    · exact witness
        [(2, -1), (2, 5), (2, 11), (3, 2), (4, 9), (6, 5), (7, 2), (8, 7), (8, 9), (10, 5),
         (11, 2), (14, 1), (14, 5)] (by decide +kernel)
    · exact witness
        [(2, -1), (2, 3), (2, 9), (4, 5), (5, 2), (6, 9), (8, 3), (8, 5), (9, 8), (11, 2),
         (12, 5), (14, -1), (14, 3)] (by decide +kernel)
  | free =>
    rintro ⟨rfl, a, rfl⟩
    cases a
    · exact witness [(2, 1), (2, 5), (2, 9)] (by decide +kernel)
    · exact witness [(2, 3), (2, 7), (2, 11)] (by decide +kernel)
  | stop =>
    rintro ⟨⟨a, rfl⟩, rfl⟩
    cases a
    · exact witness [(2, 1)] (by decide +kernel)
    · exact witness [(2, -1)] (by decide +kernel)
  | low =>
    rintro ⟨rfl, rfl⟩
    exact witness [(2, 9)] (by decide +kernel)
  | check =>
    rintro ⟨rfl, rfl⟩
    exact witness [(2, -1), (2, 1)] (by decide +kernel)
  | reset =>
    rintro ⟨rfl, rfl⟩
    exact witness [(2, -1), (2, 1), (2, 9)] (by decide +kernel)

private theorem color (c : Chip) {x y : List Bool} :
    c.rule .link x y → c.layout.Rel .link x y := by
  cases c with
  | blank => rintro ⟨rfl, rfl⟩; exact ⟨fun _ => false, by simp [layout], rfl, rfl⟩
  | wire | right | left | fork | nand =>
    rintro ⟨a, rfl, rfl⟩
    exact ⟨fun _ => a, fun _ _ _ _ => rfl, rfl, rfl⟩
  | free | low =>
    rintro ⟨rfl, a, rfl⟩
    exact ⟨fun _ => a, fun _ _ _ _ => rfl, rfl, rfl⟩
  | check | stop =>
    rintro ⟨⟨a, rfl⟩, rfl⟩
    exact ⟨fun _ => a, fun _ _ _ _ => rfl, rfl, rfl⟩
  | reset =>
    rintro ⟨⟨a, rfl⟩, b, rfl⟩
    refine ⟨fun s => if s.2 ≤ 2 then a else b, ?_, rfl, rfl⟩
    rw [equations_iff]
    simp [equations, unary, binary]

/-- For every elementary patch, its two trace relations coincide with
the stated computation and connectivity rules on all pairs of words. -/
public theorem rel (c : Chip) (m : Mode) (x y : List Bool) :
    c.layout.Rel m x y ↔ c.rule m x y := by
  refine ⟨sound c m, ?_⟩
  cases m
  · exact realize c
  · exact color c

end Chip

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
