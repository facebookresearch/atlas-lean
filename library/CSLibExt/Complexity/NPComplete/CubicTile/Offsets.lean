/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Matching
public import CSLibExt.Complexity.NPComplete.CubicTile.PathBlocks
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Offsets of the path groups

Arrange the 471 groups by site position. The parity of the preceding
occupied slots gives the carry bit for the next group. Even total occupancy
makes every block the same size and gives it the same neutral score.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Finset

noncomputable section

namespace Mode

open Classical in
/-- Page of a slot, with no value when the slot needs a filler. -/
def color (z : Mode) (a : ℕ) : Option Bool :=
  if Used z true a then some true else if Used z false a then some false else none

variable {z : Mode} {a i j : ℕ} {p : Bool}

/-- The value of a slot's color identifies its unique occupied page. -/
theorem color_iff : z.color a = some p ↔ Used z p a := by
  unfold color
  split_ifs with hu hl
  · exact ⟨fun he => Option.some.inj he ▸ hu,
      fun h => congrArg some (h.bounds.2 _ hu)⟩
  · exact ⟨fun he => Option.some.inj he ▸ hl,
      fun h => congrArg some (h.bounds.2 _ hl)⟩
  · cases p <;> simp [hu, hl]

/-- Count of occupied slots strictly before the group at position `i`. -/
def prefixCount (z : Mode) (i : ℕ) : ℕ :=
  ∑ a ∈ range (3 * i), (z.color a).isSome.toNat

/-- Group placed at site position `i` with its three contact pages and
the parity bit carried in from the left. -/
def shape (z : Mode) (i : ℕ) : Shape :=
  ⟨z.color (3 * i), z.color (3 * i + 1), z.color (3 * i + 2),
    decide (z.prefixCount i % 2 = 1)⟩

/-- The three contact pages of a group are exactly the occupied pages of
the corresponding slots. -/
theorem page_iff (hj : j < 3) :
    (z.shape i).page j = some p ↔ Used z p (3 * i + j) := by
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;> exact color_iff

private theorem advance (z : Mode) (i : ℕ) :
    z.prefixCount (i + 1) = z.prefixCount i + (z.shape i).degree := by
  unfold prefixCount
  rw [Nat.mul_succ, sum_range_add]
  simp [Shape.degree, shape, sum_range_succ, add_assoc]

private theorem carry_eq (z : Mode) (i : ℕ) :
    (z.shape i).carry.toNat = z.prefixCount i % 2 := by
  rcases Nat.mod_two_eq_zero_or_one (z.prefixCount i) with h | h <;> simp [shape, h]

/-- Outgoing parity of each group is incoming parity at the next position. -/
theorem next_eq (z : Mode) (i : ℕ) :
    (z.shape i).next = (z.shape (i + 1)).carry.toNat := by
  rw [Shape.next, carry_eq, carry_eq, advance, Nat.mod_add_mod]

/-- The total number of contacts counted by the groups is the cardinality
of the occupied slot set. -/
theorem prefixCount_end (z : Mode) : z.prefixCount 471 = (occupied z).card := by
  classical
  have he (a : ℕ) : (z.color a).isSome.toNat = if ∃ p, Used z p a then 1 else 0 := by
    simp only [← color_iff]
    cases z.color a <;> simp
  simp only [prefixCount, he, sum_boole]
  rfl

/-- No parity bit is carried across a block boundary. -/
theorem carry_end (z : Mode) : (z.shape 471).carry.toNat = 0 := by
  rw [carry_eq, prefixCount_end]
  obtain ⟨k, hk⟩ := occupied_even z
  omega

/-- First position of the group relative to the start of the block. -/
def offset (z : Mode) (i : ℕ) := 56 * i - 9 * (z.shape i).carry.toNat

/-- Successive groups occupy adjacent half-open intervals. -/
theorem offset_succ (z : Mode) (i : ℕ) :
    z.offset (i + 1) = z.offset i + (z.shape i).size := by
  have hc : (z.shape i).carry.toNat ≤ 1 := by cases (z.shape i).carry <;> decide
  have hn : (z.shape (i + 1)).carry.toNat ≤ 1 := by cases (z.shape (i + 1)).carry <;> decide
  unfold offset Shape.size
  rw [next_eq]
  by_cases hi : i = 0
  · subst i
    rw [show (z.shape 0).carry.toNat = 0 from rfl]
    omega
  · omega

/-- One block ends at position 26376, independent of all seven flags. -/
theorem offset_end (z : Mode) : z.offset 471 = 26376 := by
  rw [offset, carry_end]

/-- Group start positions increase strictly. -/
theorem strictMono_offset (z : Mode) : StrictMono z.offset := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [offset_succ]
  have := (z.shape k).bounds.1
  omega

/-- The 471 group sizes sum to the constant length of a block by
`Finset.sum_range_induction` on the successive offsets. -/
theorem sum_size (z : Mode) : (∑ i : Fin 471, (z.shape i).size) = 26376 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (z.shape i).size), ← z.offset_end]
  exact sum_range_induction _ z.offset (by simp [offset]) 471 (fun k _ => z.offset_succ k)

/-- The total neutral score of a block is 8949, before counting chosen sites. -/
theorem sum_score (z : Mode) : (∑ i : Fin 471, (z.shape i).score) = 8949 := by
  have hs (j : ℕ) : (∑ i ∈ range j, (z.shape i).score) +
      3 * (z.shape j).carry.toNat = 19 * j := by
    induction j with
    | zero => rw [sum_range_zero]; rfl
    | succ i ih =>
      have := (z.shape i).score_eq
      rw [next_eq] at this
      rw [sum_range_succ]
      omega
  rw [Fin.sum_univ_eq_sum_range (fun i => (z.shape i).score)]
  simpa [carry_end] using hs 471

end Mode

/-- A path group, indexed by the physical cell and the site position along
its spine. The latter is not the original site number. -/
abbrev Site (m n : ℕ) := Coord m n × Fin 471

/-- Number of output vertices for an `m` by `n` grid. -/
def order (m n : ℕ) := 26376 * (m * n)

variable {m n : ℕ} {g h : Site m n} {bits : List Bool} {a b : ℕ}

/-- Data determining the path and fillers of one site. -/
def groupShape (bits : List Bool) (g : Site m n) : Shape := (mode bits g.1).shape g.2

/-- Number of preceding groups on the spine. -/
def index (g : Site m n) := 471 * rank g.1 + g.2.val

/-- Global position of a vertex at offset `a` in a given group. -/
def vertex (bits : List Bool) (g : Site m n) (a : ℕ) :=
  26376 * rank g.1 + (mode bits g.1).offset g.2 + a

/-- Positions inside the given group lie in its block of 26376 vertices. -/
theorem vertex_block (ha : a < (groupShape bits g).size) :
    26376 * rank g.1 ≤ vertex bits g a ∧ vertex bits g a < 26376 * (rank g.1 + 1) := by
  have hi := (mode bits g.1).strictMono_offset.monotone
    (show g.2.val + 1 ≤ 471 from g.2.isLt)
  rw [Mode.offset_succ, Mode.offset_end] at hi
  unfold vertex
  unfold groupShape at ha
  omega

/-- Every position of a group is below the vertex count of the grid. -/
theorem vertex_lt (ha : a < (groupShape bits g).size) : vertex bits g a < order m n :=
  (vertex_block ha).2.trans_le (Nat.mul_le_mul_left 26376 (snake m n g.1).isLt)

/-- Each index identifies one site. -/
theorem index_injective : Function.Injective (index (m := m) (n := n)) := by
  intro g h he
  unfold index at he
  exact Prod.ext (rank_injective (by omega)) (Fin.ext (by omega))

/-- The order of groups strictly separates all the vertices inside them. -/
theorem vertex_lt_of_index_lt (ha : a < (groupShape bits g).size)
    (hb : b < (groupShape bits h).size) (he : index g < index h) :
    vertex bits g a < vertex bits h b := by
  have h₁ := vertex_block ha
  have h₂ := vertex_block hb
  unfold index at he
  by_cases hx : rank g.1 = rank h.1
  · have hy := rank_injective hx
    have hi := (mode bits h.1).strictMono_offset.monotone
      (show g.2.val + 1 ≤ h.2.val by omega)
    rw [Mode.offset_succ] at hi
    unfold vertex
    unfold groupShape at ha
    rw [hy] at ha ⊢
    omega
  · omega

/-- Among positions strictly below their respective group sizes, the global vertex number
determines the group and position. -/
theorem vertex_inj (ha : a < (groupShape bits g).size) (hb : b < (groupShape bits h).size)
    (he : vertex bits g a = vertex bits h b) : g = h ∧ a = b := by
  rcases lt_trichotomy (index g) (index h) with hl | hl | hl
  · exact ((vertex_lt_of_index_lt ha hb hl).ne he).elim
  · obtain rfl := index_injective hl
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · exact ((vertex_lt_of_index_lt hb ha hl).ne he.symm).elim

/-- Across all cells the group sizes sum to the vertex count. -/
theorem total_size (m n : ℕ) (bits : List Bool) :
    ∑ g : Site m n, (groupShape bits g).size = order m n := by
  rw [Fintype.sum_prod_type]
  simp [groupShape, Mode.sum_size, order, Nat.mul_comm]

/-- Across all cells the total neutral score is 8949 per cell. -/
theorem total_score (m n : ℕ) (bits : List Bool) :
    ∑ g : Site m n, (groupShape bits g).score = m * n * 8949 := by
  rw [Fintype.sum_prod_type]
  simp [groupShape, Mode.sum_score]

/-- Assemble local selections into a set of global vertex numbers. -/
def gather (bits : List Bool) (t : Site m n → Finset ℕ) :=
  univ.biUnion fun g => (t g).image (vertex bits g)

/-- Membership in a union of group images, by `Finset.mem_biUnion` and
`Finset.mem_image`. -/
theorem mem_gather {t : Site m n → Finset ℕ} :
    a ∈ gather bits t ↔ ∃ g b, b ∈ t g ∧ vertex bits g b = a := by
  simp only [gather, mem_biUnion, mem_univ, true_and, mem_image]

/-- Valid local selections add their sizes, since the group images are disjoint.
This is `Finset.card_biUnion` followed by `Finset.card_image_of_injective`. -/
theorem card_gather {t : Site m n → Finset ℕ}
    (ht : ∀ g a, a ∈ t g → a < (groupShape bits g).size) :
    (gather bits t).card = ∑ g, (t g).card := by
  unfold gather
  rw [card_biUnion]
  · exact sum_congr rfl fun g _ => card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  · intro g _ h _ hne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨b, hb, he⟩ := mem_image.mp hw
    exact hne (vertex_inj (ht _ _ ha) (ht _ _ hb) he.symm).1

/-- Each vertex number below the total count belongs to a group. The proof
fills the range by `Finset.eq_of_subset_of_card_le` and the size sum. -/
theorem exists_vertex (bits : List Bool) (ha : a < order m n) :
    ∃ g : Site m n, ∃ b < (groupShape bits g).size, vertex bits g b = a := by
  let t := fun g : Site m n => range (groupShape bits g).size
  have hg : gather bits t = range (order m n) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨g, b, hb, rfl⟩ := mem_gather.mp hv
      exact mem_range.mpr (vertex_lt (mem_range.mp hb))
    · rw [card_gather (fun _ _ h => mem_range.mp h), card_range]
      simp only [card_range, total_size, le_refl]
  have hh : a ∈ gather bits t := hg.symm ▸ mem_range.mpr ha
  simpa only [t, mem_range] using mem_gather.mp hh

end

end MetaMathlibExt.Complexity.NPComplete.CubicTile
