/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup

/-!
# The tree of a rectangular literal table

A backbone carries pairs of arms. In each clause row an ordinary arm has one
extended leaf unless its literal satisfies the clause. The two outside pairs
have both leaves extended. Unused extensions hang from spare backbone teeth,
so the numbering and the size of the tree are independent of the literals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

/-- A table with `n` variables and `m` rows. For `i < n` and `j < m`, `bit i b j`
records whether row `j` contains the literal that variable `i` equals `b`. -/
structure Table where
  n : ℕ
  m : ℕ
  bit : ℕ → Bool → ℕ → Bool

/-- One assignment matches, in each row below `m`, some variable below `n`. -/
def Table.Sat (t : Table) : Prop :=
  ∃ a : ℕ → Bool, ∀ j < t.m, ∃ i < t.n, t.bit i (a i) j = true

/-- Names before numbering. The first and last backbone vertices are caps.
The final hub index on each arm is also a cap. -/
inductive Vertex where
  | bar (k : ℕ)
  | tooth (x : ℕ) (b : Bool)
  | hub (i : ℕ) (b : Bool) (r : ℕ)
  | leaf (i : ℕ) (b : Bool) (r : ℕ) (s : Bool)
  | flag (i : ℕ) (b : Bool) (j : ℕ) (s : Bool)

open Vertex

/-- Abscissa of station i, with the first center at zero. -/
def station (i : ℕ) := 2 + 4 * i

/-- Starting offset of arm `b` in pair `i` for blocks of `h` vertices per arm,
numbering pairs from zero and putting false first. -/
def offset (h i : ℕ) (b : Bool) := i * (2 * h) + b.toNat * h

namespace Table

variable (t : Table)

/-- Number of stations, including two guards and a dummy variable. -/
def cols := t.n + 3

/-- Start of the region for unused extensions. -/
def start := 4 * t.cols + 4

/-- Number of backbone centers. -/
def width := t.start + t.cols * (2 * (t.m * 2))

/-- Backbone abscissa reserved for flag `s` in row `j` of arm `b` at station `i`.
If inactive, the flag hangs from the true tooth there. -/
def spare (i : ℕ) (b : Bool) (j : ℕ) (s : Bool) :=
  t.start + (offset (t.m * 2) i b + (j * 2 + s.toNat))

/-- At stations 1 through `t.n`, a hit means that row `j` contains the literal
for variable `i - 1` with value `b`. Station `t.n + 1` has a hit exactly for true.
Neither guard, at 0 and `t.n + 2`, has a hit. -/
def hit (i : ℕ) (b : Bool) (j : ℕ) : Bool :=
  if i = 0 then false else if i = t.n + 2 then false
  else if i = t.n + 1 then b else t.bit (i - 1) b j

/-- Both flags extend a guard. At all other stations, the flag extends a leaf
exactly when `s` is false and arm `b` has no hit in row `j`. -/
def active (i : ℕ) (b : Bool) (j : ℕ) (s : Bool) : Bool :=
  if i = 0 then true else if i = t.n + 2 then true
  else if s then false else !t.hit i b j

/-- Each vertex other than the initial cap names its predecessor toward that cap. -/
def parent : Vertex → Vertex
  | bar k => bar (k - 1)
  | tooth x _ => bar (x + 1)
  | hub i b 0 => tooth (station i) b
  | hub i b (r + 1) => hub i b r
  | leaf i b r _ => hub i b r
  | flag i b j s =>
    if t.active i b j s then leaf i b (j + 1) s else tooth (t.spare i b j s) true

/-- Index bounds for vertices, including the initial cap. -/
def Valid : Vertex → Prop
  | bar k => k < t.width + 2
  | tooth x _ => x < t.width
  | hub i _ r => i < t.cols ∧ r < t.m + 3
  | leaf i _ r _ => i < t.cols ∧ r < t.m + 2
  | flag i _ j _ => i < t.cols ∧ j < t.m

/-- Concatenate the lists given by `f` over all stations in increasing order,
taking the false arm before the true arm at each station. -/
def arms (f : ℕ → Bool → List Vertex) : List Vertex :=
  (List.range t.cols).flatMap fun i => f i false ++ f i true

/-- All nonroot vertices in order of increasing label. -/
def children : List Vertex :=
  (List.range (t.width + 1)).map (fun k => bar (k + 1)) ++
  (List.range t.width).flatMap (fun x => [tooth x false, tooth x true]) ++
  t.arms (fun i b => (List.range (t.m + 3)).map (hub i b)) ++
  t.arms (fun i b => (List.range (t.m + 2)).flatMap fun r =>
    [leaf i b r false, leaf i b r true]) ++
  t.arms (fun i b => (List.range t.m).flatMap fun j =>
    [flag i b j false, flag i b j true])

/-- Number of nonroot vertices up through the teeth. -/
def teethEnd := (t.width + 1) + t.width * 2

/-- Number of nonroot vertices up through the arm caps. -/
def hubsEnd := t.teethEnd + t.cols * (2 * (t.m + 3))

/-- Number of nonroot vertices up through the lateral leaves. -/
def leavesEnd := t.hubsEnd + t.cols * (2 * ((t.m + 2) * 2))

/-- Number of edges. -/
def size := t.leavesEnd + t.cols * (2 * (t.m * 2))

/-- Zero-based vertex numbers, consecutive on each block. -/
def label : Vertex → ℕ
  | bar k => k
  | tooth x b => 1 + (t.width + 1) + x * 2 + b.toNat
  | hub i b r => 1 + t.teethEnd + offset (t.m + 3) i b + r
  | leaf i b r s => 1 + t.hubsEnd + offset ((t.m + 2) * 2) i b + r * 2 + s.toNat
  | flag i b j s => 1 + t.leavesEnd + offset (t.m * 2) i b + j * 2 + s.toNat

/-- Encodable instance, oriented from child to parent. -/
def tree : UnitLengthTreeGridEmbeddingInstance :=
  (1 + t.size, t.children.map fun v => (t.label v, t.label (t.parent v)))

/-- For `i < t.cols`, even the point two units to the right of station `i` lies strictly
before the region reserved for unused extensions. -/
theorem station_lt {i : ℕ} (hi : i < t.cols) : station i + 2 < t.start := by
  unfold station start
  omega

private theorem spare_lt {i j : ℕ} (hi : i < t.cols) (hj : j < t.m) (b s : Bool) :
    t.spare i b j s < t.width := by
  have h := Nat.mul_le_mul_right (2 * (t.m * 2)) (show i + 1 ≤ t.cols from hi)
  rw [Nat.succ_mul] at h
  cases b <;> cases s <;>
    simp only [spare, width, offset, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul] <;> omega

/-- The parent of every valid vertex is valid. -/
theorem parent_valid {v : Vertex} (hv : t.Valid v) : t.Valid (t.parent v) := by
  cases v with
  | bar k => simp only [Valid, parent] at *; omega
  | tooth x b => simp only [Valid, parent] at *; omega
  | hub i b r =>
    change i < t.cols ∧ _ at hv
    have := t.station_lt hv.1
    cases r <;> simp only [Valid, parent, width] at * <;> omega
  | leaf i b r s => simp only [Valid, parent] at *; omega
  | flag i b j s =>
    simp only [Valid] at hv
    simp only [parent]
    split
    · exact ⟨hv.1, by omega⟩
    · exact t.spare_lt hv.1 hv.2 b s

/-- The children list contains exactly the valid vertices other than the root `bar 0`. -/
theorem mem_children (v : Vertex) : v ∈ t.children ↔ t.Valid v ∧ v ≠ bar 0 := by
  cases v with
  | bar k =>
    suffices (∃ i < t.width + 1, k = i + 1) ↔ k < t.width + 2 ∧ k ≠ 0 by
      simpa [children, arms, Valid, List.mem_flatMap, eq_comm] using this
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h, h'⟩; exact ⟨k - 1, by omega, by omega⟩
  | tooth x b => cases b <;> simp [children, arms, Valid, List.mem_flatMap]
  | hub i b r => cases b <;> simp [children, arms, Valid, List.mem_flatMap]
  | leaf i b r s => cases b <;> cases s <;> simp [children, arms, Valid, List.mem_flatMap]
  | flag i b j s => cases b <;> cases s <;> simp [children, arms, Valid, List.mem_flatMap]

private theorem blocks {f : ℕ → List Vertex} {a h : ℕ} (n : ℕ)
    (hf : ∀ i, (f i).map t.label = List.range' (a + i * h) h) :
    ((List.range n).flatMap f).map t.label = List.range' a (n * h) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, ih,
      hf, List.range'_append_1, Nat.succ_mul]

private theorem arm_blocks {f : ℕ → Bool → List Vertex} {a h : ℕ}
    (hf : ∀ i b, (f i b).map t.label = List.range' (a + offset h i b) h) :
    (t.arms f).map t.label = List.range' a (t.cols * (2 * h)) := by
  apply t.blocks
  intro i
  rw [List.map_append, hf, hf]
  simp only [offset, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero,
    ← Nat.add_assoc, List.range'_append_1]
  rw [two_mul h]

/-- The labels in the children list run consecutively from `1` through `t.size` in order. -/
theorem labels : t.children.map t.label = List.range' 1 t.size := by
  unfold children size leavesEnd hubsEnd teethEnd
  rw [List.map_append, List.map_append, List.map_append, List.map_append]
  rw [← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1,
    ← List.range'_append_1]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_) ?_
  · rw [List.map_map, List.range'_eq_map_range]
    simp [Function.comp_def, label, Nat.add_comm]
  · apply t.blocks
    intro i
    rfl
  · apply t.arm_blocks
    intro i b
    rw [List.map_map, List.range'_eq_map_range]
    rfl
  · apply t.arm_blocks
    intro i b
    apply t.blocks
    intro r
    rfl
  · apply t.arm_blocks
    intro i b
    apply t.blocks
    intro j
    rfl

/-- Every valid vertex has label strictly below `1 + t.size`. -/
theorem label_lt {v : Vertex} (hv : t.Valid v) : t.label v < 1 + t.size := by
  by_cases h : v = bar 0
  · subst v
    simp [label]
  have he := List.mem_map_of_mem (f := t.label) ((t.mem_children v).mpr ⟨hv, h⟩)
  rw [labels, List.mem_range'_1] at he
  exact he.2

/-- Two valid vertices with equal labels are equal. -/
theorem label_inj {u v : Vertex} (hu : t.Valid u) (hv : t.Valid v)
    (e : t.label u = t.label v) : u = v := by
  have hm : ∀ w, t.Valid w → w ∈ bar 0 :: t.children := by
    intro w hw
    by_cases h : w = bar 0
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr ((t.mem_children w).mpr ⟨hw, h⟩))
  have hd : ((bar 0 :: t.children).map t.label).Nodup := by
    rw [List.map_cons, labels, List.nodup_cons, List.mem_range'_1]
    exact ⟨by simp [label], List.nodup_range' _⟩
  exact List.inj_on_of_nodup_map hd (hm u hu) (hm v hv) e

private theorem offset_bound {i : ℕ} (hi : i < t.cols) (b : Bool) (h : ℕ) :
    offset h i b + h ≤ t.cols * (2 * h) := by
  have he := Nat.mul_le_mul_right (2 * h) (show i + 1 ≤ t.cols from hi)
  rw [Nat.succ_mul] at he
  cases b <;> simp [offset] <;> omega

/-- Each vertex in the children list has a strictly larger label than its parent. -/
theorem parent_lt {v : Vertex} (hv : v ∈ t.children) :
    t.label (t.parent v) < t.label v := by
  rw [mem_children] at hv
  obtain ⟨hv, hn⟩ := hv
  have hp := t.parent_valid hv
  cases v with
  | bar k => simp only [parent, label, ne_eq, bar.injEq, Valid] at *; omega
  | tooth x b => simp only [parent, label, Valid] at *; omega
  | hub i b r =>
    cases r with
    | zero =>
      simp only [Valid, parent] at hp
      cases b <;> simp [label, parent, teethEnd] <;> omega
    | succ r => simp [parent, label]
  | leaf i b r s =>
    simp only [Valid] at hv
    have := t.offset_bound hv.1 b (t.m + 3)
    simp only [parent, label, hubsEnd]
    omega
  | flag i b j s =>
    simp only [Valid] at hv
    have := t.offset_bound hv.1 b ((t.m + 2) * 2)
    have := t.spare_lt hv.1 hv.2 b s
    simp only [parent]
    split
    · simp only [label, leavesEnd]
      omega
    · simp [label, leavesEnd, hubsEnd, teethEnd]
      omega

end Table
end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb
