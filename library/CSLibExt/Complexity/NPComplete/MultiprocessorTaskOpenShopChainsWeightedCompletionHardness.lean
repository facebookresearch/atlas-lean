/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted completion time in a two-machine open shop

The construction uses singleton stages on different machines. A large common component
of the objective forces blocks of jobs to run without interruption, with both machines
busy throughout. Two long blocks overlap in the middle, leaving two one-lane windows.
Congruences force every item chain to use both windows; its cut between them records a
bin. Minimising the weighted spans of these chains, with a correction for middle blocks
in the second window, minimises a sum of squared cumulative bin-load discrepancies.

Here is the counting argument. With `n` input numbers and `m = n / 3` bins, put `q = n + 2`
and replace each number `v` by `a = q v + 1`, the target `B` by `b = q B + 3`. The low digit
checks the triple size. An item has blocks of `a`, then `q a` for each of the `m - 1` cuts,
then `(q - 1) a` jobs. The number of its jobs placed early is `1` modulo `q` exactly when it
uses both windows, and `0` otherwise. Its bin is the number of middle blocks placed early.

For cut `k`, write `A` for the total, `c` for the mass above the cut, `y` for the prescribed
mass above it. Counting pairs in order outwards from the gap gives a term proportional to
`c² + (A - c)²` in the span bound. Charging a middle block in the late window adds a term
`4 y (A - c)` on the same scale. Subtracting the cost at `c = y` gives `2 (c - y)²` plus a
linear term that sums to zero because the early window is full. The gap exceeds the entire
possible error from replacing middle-block completion times by `0` or the gap length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MultiprocessorTaskOpenShopChainsTardiness (MultiprocessorTaskOpenShopChainsTardinessInstance)
open ThreePartition (ThreePartitionInstance threePartitionDec ThreePartitionFeasible)

private abbrev Inst := MultiprocessorTaskOpenShopChainsTardinessInstance

/-! ### Composition with the bounded 3-PARTITION reduction -/

-- Decoding a pair whose first block is a canonical encoding.
private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (y : List Bool) :
    bitDecode (α := α × β) (delimit (bitEncode a) ++ y) =
      (bitDecode (α := β) y).map fun b => (a, b) := by
  change (match undelimit (delimit (bitEncode a) ++ y) with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [bitDecode_bitEncode]
  cases bitDecode (α := β) y <;> rfl

private theorem polyCanonical_inst : PolyCanonical (List Bool × ThreePartitionInstance) :=
  polyCanonical_prod (polyCanonical_list polyCanonical_bool)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)

private theorem polyDecodable_inst : PolyDecodable (List Bool × ThreePartitionInstance) :=
  polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)

-- A fixed malformed instance (zero machines), the image of undecodable bit strings.
private def badInst : Inst := (0, [], [], [], 0)

private theorem not_wellFormed_badInst : ¬ WellFormed badInst := by
  rintro ⟨⟨h, -⟩, -⟩
  exact absurd h (by decide)

open Classical in
-- A gadget `g M i` that is raw polynomial-time when `M` is given in unary, and that preserves
-- the answer whenever every number of `i` is at most `M`, composes with the bounded reduction
-- from SAT to 3-PARTITION.
private theorem reduce_of_gadget (g : ℕ → ThreePartitionInstance → Inst)
    (hg : PolyRaw (fun q : List Bool × ThreePartitionInstance => g q.1.length q.2))
    (hcorr : ∀ (M : ℕ) (i : ThreePartitionInstance), (∀ a ∈ i.1, a ≤ M) → i.2 ≤ M →
      ((ThreePartition.WellFormed i ∧ ThreePartitionFeasible i) ↔
        (WellFormed (g M i) ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible
          (g M i)))) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopChainsWeightedCompletionDec := by
  obtain ⟨f, hf, hfe, p, hp⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  let pre : List Bool → List Bool := fun x =>
    delimit (bitEncode (List.replicate (p.eval x.length) true)) ++ f x
  have hpre : IsPolyTime pre :=
    polyPack (MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (polyReplicate p) polyEncode) hf
  let G : List Bool × ThreePartitionInstance → Inst := fun q => g q.1.length q.2
  have hH := PolyRaw.decodeElim polyCanonical_inst polyDecodable_inst hg badInst
  refine ⟨fun x => bitEncode ((bitDecode (α := List Bool × ThreePartitionInstance)
    (pre x)).elim badInst G), MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.comp hpre hH) polyEncode, fun x => ?_⟩
  rw [hfe x]
  simp only [pre, decode_pair_delimit, multiprocessorTaskOpenShopChainsWeightedCompletionDec,
    bitDecode_bitEncode, threePartitionDec]
  cases hx : bitDecode (α := ThreePartitionInstance) (f x) with
  | none =>
    simp only [Option.map_none, Option.elim_none]
    exact (decide_eq_false fun h => not_wellFormed_badInst h.1).symm
  | some i =>
    obtain ⟨ha, hb⟩ := hp x i hx
    simp only [Option.map_some, Option.elim_some, G, List.length_replicate]
    exact decide_eq_decide.mpr (hcorr _ i ha hb)

/-! ### Encoding blocks of jobs -/

open Finset

-- Row, column, length in jobs, and weight on the last job. Each row is one chain.
private abbrev Block := ℕ × ℕ × ℕ × ℕ
private abbrev Cell := Block × ℕ

private def link (u v : Cell) : Prop :=
  u.1.1 = v.1.1 ∧ ((u.1.2.1 = v.1.2.1 ∧ u.2 + 1 = v.2) ∨
    (u.1.2.1 + 1 = v.1.2.1 ∧ u.2 + 1 = u.1.2.2.1 ∧ v.2 = 0))

private instance instDecidableLink (u v : Cell) : Decidable (link u v) := by
  unfold link
  infer_instance

private def chainArcs (us : List Cell) : List (ℕ × ℕ) :=
  us.zipIdx.flatMap fun u => us.zipIdx.flatMap fun v =>
    if link u.1 v.1 then [(u.2, v.2)] else []

private def shop (T K : ℕ) (bs : List Block) : Inst :=
  let us := bs.flatMap fun b => ((List.range T).filter (· < b.2.2.1)).map (b, ·)
  (2, [[0], [1]], us.map (fun u => ([1, 1], if u.2 + 1 = u.1.2.2.1 then u.1.2.2.2 else 0)),
    chainArcs us, K)

/-! ### The two windows -/

private structure Data where
  x : List ℕ
  b : ℕ

namespace Data

private abbrev Item (p : Data) := Fin p.x.length
private def r (p : Data) := p.x.length / 3 - 1
private abbrev Layer (p : Data) := Fin p.r
private def q (p : Data) := p.x.length + 2
private def a (p : Data) (i : p.Item) := p.x.get i
private def total (p : Data) := p.x.sum
private def sq (p : Data) := (p.x.map fun v => v * v).sum
private def y (p : Data) (k : ℕ) := (p.r - k) * p.b
private def ys (p : Data) := (List.range p.r).map p.y
private def early (p : Data) := p.total + p.q * p.ys.sum
private def late (p : Data) := (p.q - 1) * p.total + p.q * (p.ys.map (p.total - ·)).sum
private def error (p : Data) :=
  4 * p.q * p.total * p.ys.sum * (2 * (p.early + p.late))
private def gap (p : Data) := p.error + 1
private def T (p : Data) := 2 * (p.early + p.gap + p.late)
private def lenA (p : Data) := p.early + p.gap
private def lenB (p : Data) := p.gap + p.late

private def Good (p : Data) : Prop :=
  (∀ i, p.a i % p.q = 1) ∧ p.total = p.x.length / 3 * p.b

-- First and last block of each item, with one middle block per threshold between bins.
private abbrev Part (p : Data) := Option (Option p.Layer)
private abbrev Idx (p : Data) := Option (Option (p.Item × p.Part))
private abbrev tag {p : Data} (i : p.Item) (j : p.Part) : p.Idx := some (some (i, j))
private abbrev mid {p : Data} (k : p.Layer) : p.Part := some (some k)
private abbrev last {p : Data} : p.Part := some none

private def size (p : Data) (v : ℕ) : p.Part → ℕ
  | none => v
  | some none => (p.q - 1) * v
  | some (some _) => p.q * v

private def length (p : Data) : p.Idx → ℕ
  | none => p.lenA
  | some none => p.lenB
  | some (some (i, j)) => p.size (p.a i) j

private def col (p : Data) : p.Part → ℕ
  | none => 0
  | some none => p.r + 1
  | some (some k) => k.val + 1

private def before (p : Data) (s : p.Idx → ℕ) : Prop :=
  ∀ i j k, p.col j < p.col k → s (tag i j) + 2 * p.size (p.a i) j ≤ s (tag i k)

private def fits (p : Data) (s : p.Idx → ℕ) : Prop :=
  ∀ b, s b + 2 * p.length b ≤ p.T

private def active (p : Data) (s : p.Idx → ℕ) (b : p.Idx) (t : ℕ) : Prop :=
  s b ≤ t ∧ t < s b + 2 * p.length b

private def depth (p : Data) (s : p.Idx → ℕ) : Prop :=
  ∀ b c d t, b ≠ c → c ≠ d → b ≠ d → p.active s b t → p.active s c t → ¬p.active s d t

private def lanes (p : Data) (s : p.Idx → ℕ) : Prop :=
  ∃ l : p.Idx → Bool, (∀ b, Even (s b)) ∧
    ∀ b c t, b ≠ c → l b = l c → p.active s b t → ¬p.active s c t

private def anchored (p : Data) (s : p.Idx → ℕ) : Prop :=
  s none = 0 ∧ s (some none) = 2 * p.early

private def endAt (p : Data) (s : p.Idx → ℕ) (b : p.Idx) := s b + 2 * p.length b
private def span (p : Data) (s : p.Idx → ℕ) :=
  ∑ i : p.Item, p.a i * (p.endAt s (tag i last) - p.endAt s (tag i none))
private def adjust (p : Data) (s : p.Idx → ℕ) :=
  ∑ i : p.Item, ∑ k : p.Layer, 4 * p.q * p.a i * p.y k * p.endAt s (tag i (mid k))
private def score (p : Data) (s : p.Idx → ℕ) := 2 * p.gap * p.span s + p.adjust s

private def levelCost (A y c : ℕ) := c * c + (A - c) * (A - c) + 4 * y * (A - c)
private def fixedCost (p : Data) :=
  2 * p.gap * p.total + p.q * (p.total * p.total) + (p.q * (p.r + 1) - 2) * p.sq
private def goalCost (p : Data) :=
  p.fixedCost + p.q * (p.ys.map fun y => levelCost p.total y y).sum
private def budget (p : Data) := 2 * p.gap * p.goalCost + p.error

-- Encoding the priorities. The leading common cost is the sum of operation finish times
-- plus the sum, over blocks, of the offsets from each operation to the block's end.
private def offset (l : ℕ) := l * (2 * l - 1)
private def base (p : Data) :=
  p.T * (p.T + 1) + (offset p.lenA + offset p.lenB +
    (p.x.map fun v => offset v + offset ((p.q - 1) * v) + p.r * offset (p.q * v)).sum)
private def bonus (p : Data) := 2 * p.gap * p.base + p.budget
private def pin (p : Data) := p.bonus + 1
private def rest (p : Data) :=
  p.pin * (p.base + 2 * p.lenA - 2 * p.lenB * p.T) + p.bonus
private def heavy (p : Data) := p.rest + 1
private def K (p : Data) := p.heavy * p.base + p.rest
private def normal (p : Data) (l : ℕ) := (p.heavy + p.pin + 2 * p.gap) * (2 * l)
private def row (p : Data) (i v : ℕ) : List Block :=
  [(i + 2, 0, v, p.normal v - 2 * p.gap * v),
    (i + 2, p.r + 1, (p.q - 1) * v, p.normal ((p.q - 1) * v) + 2 * p.gap * v)] ++
    (List.range p.r).map fun k =>
      (i + 2, k + 1, p.q * v, p.normal (p.q * v) + 4 * p.q * v * p.y k)
private def blocks (p : Data) : List Block :=
  [(0, 0, p.lenA, p.normal p.lenA + p.pin),
    (1, 0, p.lenB, (p.heavy + 2 * p.gap) * (2 * p.lenB))] ++
    p.x.zipIdx.flatMap fun z => p.row z.2 z.1
private def instanceOf (p : Data) := shop p.T p.K p.blocks

private def load (p : Data) (t : p.Item → ℕ) (k : ℕ) :=
  ∑ i, if k < t i then p.a i else 0
private def balanced (p : Data) : Prop :=
  ∃ t : p.Item → ℕ, (∀ i, t i ≤ p.r) ∧ ∀ k : p.Layer, p.load t k = p.y k

/-! ### Sizes and loads -/

private theorem q_ge (p : Data) : 2 ≤ p.q := by unfold q; omega

private theorem a_pos {p : Data} (h : p.Good) (i : p.Item) : 0 < p.a i := by
  have hi := h.1 i
  by_contra! he
  simp [Nat.eq_zero_of_le_zero he] at hi

private theorem size_pos {p : Data} (h : p.Good) (i : p.Item) (j : p.Part) :
    0 < p.size (p.a i) j := by
  have hq := p.q_ge
  rcases j with _ | (_ | k)
  · exact a_pos h i
  · exact Nat.mul_pos (by omega : 0 < p.q - 1) (a_pos h i)
  · exact Nat.mul_pos (by omega : 0 < p.q) (a_pos h i)

private theorem length_pos {p : Data} (h : p.Good) (b : p.Idx) : 0 < p.length b := by
  rcases b with _ | (_ | ⟨i, j⟩)
  · simp [length, lenA, gap]
  · simp [length, lenB, gap]
  · exact size_pos h i j

private theorem sum_items (p : Data) (f : ℕ → ℕ) :
    ∑ i, f (p.a i) = (p.x.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ p.x.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

private theorem sum_a (p : Data) : ∑ i, p.a i = p.total := by
  simpa [total] using p.sum_items id

private theorem sum_sq (p : Data) : ∑ i, p.a i * p.a i = p.sq := p.sum_items (fun v => v * v)

private theorem sum_layer (p : Data) (f : ℕ → ℕ) :
    ∑ k : p.Layer, f (p.y k) = (p.ys.map f).sum := by
  rw [ys, List.map_map, Fin.sum_univ_eq_sum_range (fun i => f (p.y i)), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  rfl

private theorem sum_y (p : Data) : ∑ k : p.Layer, p.y k = p.ys.sum := by
  simpa using p.sum_layer id

private theorem y_le {p : Data} (h : p.Good) (k : ℕ) : p.y k ≤ p.total := by
  rw [h.2, y, r]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem load_le (p : Data) (t : p.Item → ℕ) (k : ℕ) : p.load t k ≤ p.total := by
  rw [← p.sum_a]
  exact sum_le_sum fun j _ => by split <;> omega

private theorem windows {p : Data} (h : p.Good) :
    p.early + p.late = p.q * (p.r + 1) * p.total := by
  have hd : p.ys.sum + (p.ys.map (p.total - ·)).sum = p.r * p.total := by
    rw [← p.sum_y, ← p.sum_layer, ← sum_add_distrib]
    simp [Nat.add_sub_cancel' (y_le h _), Layer]
  have hv : p.total + (p.q - 1) * p.total = p.q * p.total := by
    rw [← one_add_mul, show 1 + (p.q - 1) = p.q by have := p.q_ge; omega]
  unfold early late
  nlinarith only [hv, congrArg (p.q * ·) hd]

private theorem sum_parts (p : Data) (i : p.Item) :
    ∑ j, p.size (p.a i) j = p.q * (p.r + 1) * p.a i := by
  have hq := p.q_ge
  simp only [Part, Fintype.sum_option, size, sum_const, card_univ, Layer,
    Fintype.card_fin, smul_eq_mul]
  have he : p.a i + (p.q - 1) * p.a i = p.q * p.a i := by
    rw [← one_add_mul, show 1 + (p.q - 1) = p.q by omega]
  nlinarith only [he]

private theorem total_length {p : Data} (h : p.Good) : ∑ b, p.length b = p.T := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [length, sum_parts, ← mul_sum, sum_a]
  rw [← windows h, T, lenA, lenB]
  omega

private theorem total_offset (p : Data) :
    p.T * (p.T + 1) + ∑ b, offset (p.length b) = p.base := by
  simp only [Idx, Part, Fintype.sum_option, Fintype.sum_prod_type, length, size, sum_const,
    card_univ, Layer, Fintype.card_fin, smul_eq_mul]
  rw [base, ← sum_items]
  simp only [sum_add_distrib]
  ring

/-! ### Indexing the emitted jobs -/

private def rowId (p : Data) : p.Idx → ℕ
  | none => 0
  | some none => 1
  | some (some (i, _)) => i.val + 2

private def column (p : Data) : p.Idx → ℕ
  | none | some none => 0
  | some (some (_, j)) => p.col j

private def pay (p : Data) : p.Idx → ℕ
  | none => p.normal p.lenA + p.pin
  | some none => (p.heavy + 2 * p.gap) * (2 * p.lenB)
  | some (some (i, none)) => p.normal (p.a i) - 2 * p.gap * p.a i
  | some (some (i, some none)) => p.normal ((p.q - 1) * p.a i) + 2 * p.gap * p.a i
  | some (some (i, some (some k))) =>
    p.normal (p.q * p.a i) + 4 * p.q * p.a i * p.y k

private def block (p : Data) (b : p.Idx) : Block :=
  (p.rowId b, p.column b, p.length b, p.pay b)

private abbrev U (p : Data) := Σ b, Fin (p.length b)
private def cell (p : Data) (u : p.U) : Cell := (p.block u.1, u.2.val)
private def cells (p : Data) := p.blocks.flatMap fun b =>
  ((List.range p.T).filter (· < b.2.2.1)).map (b, ·)

private theorem col_inj (p : Data) : Function.Injective p.col := by
  rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [col, Fin.ext_iff] <;> omega

private theorem key_inj {p : Data} {b c : p.Idx} (hr : p.rowId b = p.rowId c)
    (hc : p.column b = p.column c) : b = c := by
  rcases b with _ | (_ | ⟨i, j⟩) <;> rcases c with _ | (_ | ⟨k, l⟩) <;>
    simp only [rowId, column, Option.some.injEq, Prod.mk.injEq] at hr hc ⊢ <;> try omega
  exact ⟨Fin.ext (Nat.add_right_cancel hr), p.col_inj hc⟩

private theorem u_inj {p : Data} {u v : p.U} (hr : p.rowId u.1 = p.rowId v.1)
    (hc : p.column u.1 = p.column v.1) (hl : u.2.val = v.2.val) : u = v := by
  obtain ⟨b, j⟩ := u
  obtain ⟨c, k⟩ := v
  obtain rfl : b = c := key_inj hr hc
  exact congrArg (Sigma.mk b) (Fin.ext hl)

private theorem cell_inj (p : Data) : Function.Injective p.cell := by
  intro u v h
  exact u_inj (congrArg (fun x : Cell => x.1.1) h)
    (congrArg (fun x : Cell => x.1.2.1) h) (congrArg Prod.snd h)

private theorem mem_block (p : Data) (b : p.Idx) : p.block b ∈ p.blocks := by
  rcases b with _ | (_ | ⟨i, j⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(p.a i, i.val),
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt), ?_⟩)
    rcases j with _ | (_ | k)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)

private theorem cells_le (p : Data) : p.cells.length ≤ ∑ b, p.length b := by
  have aux (l : List Block) : (l.flatMap fun b =>
      ((List.range p.T).filter (· < b.2.2.1)).map (b, ·)).length ≤ (l.map (·.2.2.1)).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
        List.sum_cons]
      apply Nat.add_le_add _ ih
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
        List.toFinset_range]
      exact (card_le_card (t := range b.2.2.1) fun k hk =>
        mem_range.mpr (of_decide_eq_true (mem_filter.mp hk).2)).trans_eq (card_range _)
  refine (aux p.blocks).trans_eq ?_
  let f (v : ℕ) := v + ((p.q - 1) * v + p.r * (p.q * v))
  have er (z : ℕ × ℕ) : ((p.row z.2 z.1).map (·.2.2.1)).sum = f z.1 := by
    simp [row, Function.comp_def, List.sum_replicate, f]
  have ez (l : List (ℕ × ℕ)) :
      (l.flatMap (fun a => (p.row a.2 a.1).map (·.2.2.1))).sum = ((l.map Prod.fst).map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.sum_append, er, ih]; rfl
  simp only [blocks, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, List.map_flatMap, ez, List.zipIdx_map_fst,
    Idx, Fintype.sum_option, Fintype.sum_prod_type, length, size,
    sum_const, card_univ, Layer, Fintype.card_fin, smul_eq_mul]
  rw [add_assoc, ← p.sum_items f]

private theorem index_exists {p : Data} (h : p.Good) :
    ∃ e : p.U ≃ Fin p.cells.length, ∀ u, p.cells.get (e u) = p.cell u := by
  have hm (u : p.U) : p.cell u ∈ p.cells := by
    have hle : p.length u.1 ≤ p.T := by
      rw [← total_length h]
      exact single_le_sum (f := p.length) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact List.mem_flatMap.mpr ⟨_, p.mem_block u.1, List.mem_map.mpr ⟨u.2.val,
      List.mem_filter.mpr ⟨List.mem_range.mpr (u.2.isLt.trans_le hle),
        decide_eq_true u.2.isLt⟩, rfl⟩⟩
  choose f hf using fun u => List.mem_iff_get.mp (hm u)
  have hin : Function.Injective f := fun u v huv => p.cell_inj (by rw [← hf, ← hf, huv])
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hin, le_antisymm (Fintype.card_le_of_injective f hin) ?_⟩), hf⟩
  simpa only [U, Fintype.card_sigma, Fintype.card_fin] using p.cells_le

private theorem mem_arcs (us : List Cell) (i j : ℕ) :
    (i, j) ∈ chainArcs us ↔ ∃ u v, us[i]? = some u ∧ us[j]? = some v ∧ link u v := by
  simp only [chainArcs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,k⟩, hk, ⟨v,l⟩, hl, he⟩
    dsimp only at he
    split at he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp he)
      exact ⟨u, v, List.mem_zipIdx_iff_getElem?.mp hk,
        List.mem_zipIdx_iff_getElem?.mp hl, by assumption⟩
    · simp at he
  · rintro ⟨u, v, hi, hj, he⟩
    exact ⟨(u, i), List.mem_zipIdx_iff_getElem?.mpr hi,
      (v, j), List.mem_zipIdx_iff_getElem?.mpr hj, by simp [he]⟩

private theorem nodup_arcs (us : List Cell) : (chainArcs us).Nodup := by
  have hp : us.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  have get {e : ℕ × ℕ} {u v : Cell × ℕ}
      (h : e ∈ if link u.1 v.1 then [(u.2, v.2)] else []) : e = (u.2,v.2) := by
    split at h
    · exact List.mem_singleton.mp h
    · simp at h
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun v _ => by split <;> simp, ?_⟩
    refine hp.imp fun {v w} hv e he he' => ?_
    exact hv.ne (Prod.mk.inj ((get (u := u) (v := v) he).symm.trans
      (get (u := u) (v := w) he'))).2
  · refine hp.imp fun {u v} hu e he he' => ?_
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp he
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp he'
    exact hu.ne (congrArg Prod.fst ((get (u := u) (v := w) hw).symm.trans
      (get (u := v) (v := z) hz)))

private def step (p : Data) (u v : p.U) :=
  p.rowId u.1 = p.rowId v.1 ∧
    ((p.column u.1 = p.column v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (p.column u.1 + 1 = p.column v.1 ∧ u.2.val + 1 = p.length u.1 ∧ v.2.val = 0))

private theorem step_unique {p : Data} {u v w : p.U} (h : p.step u v) (h' : p.step u w) :
    v = w := by
  unfold step at h h'
  have hv : u.2.val + 1 = v.2.val → u.2.val + 1 < p.length u.1 := by
    intro he
    have hh : u.1 = v.1 := key_inj h.1 (by omega)
    rw [he, hh]
    exact v.2.isLt
  have hw : u.2.val + 1 = w.2.val → u.2.val + 1 < p.length u.1 := by
    intro he
    have hh : u.1 = w.1 := key_inj h'.1 (by omega)
    rw [he, hh]
    exact w.2.isLt
  apply u_inj <;> omega

private theorem step_unique' {p : Data} {u v w : p.U} (h : p.step v u) (h' : p.step w u) :
    v = w := by
  unfold step at h h'
  have hr : p.rowId v.1 = p.rowId w.1 := by omega
  have hc : p.column v.1 = p.column w.1 := by omega
  have hl := congrArg p.length (key_inj hr hc)
  exact u_inj hr hc (by omega)

private theorem arc_index {p : Data} {e : p.U ≃ Fin p.cells.length}
    (he : ∀ u, p.cells.get (e u) = p.cell u) (u v : p.U) :
    ((e u).val, (e v).val) ∈ chainArcs p.cells ↔ p.step u v := by
  rw [mem_arcs, List.getElem?_eq_getElem (e u).isLt, List.getElem?_eq_getElem (e v).isLt]
  simp only [Option.some.injEq, ← List.get_eq_getElem, he]
  constructor
  · rintro ⟨_, _, rfl, rfl, hu⟩
    exact hu
  · exact fun hu => ⟨_, _, rfl, rfl, hu⟩

private theorem wellFormed (p : Data) (h : p.Good) : WellFormed p.instanceOf := by
  obtain ⟨e, he⟩ := index_exists h
  have arc : ∀ a ∈ chainArcs p.cells, ∃ u v, a = ((e u).val, (e v).val) ∧ p.step u v := by
    rintro ⟨i,j⟩ hij
    obtain ⟨u,v,hu,hv,_⟩ := (mem_arcs _ _ _).mp hij
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hv
    obtain ⟨u',hu'⟩ := e.surjective ⟨i,hi⟩
    obtain ⟨v',hv'⟩ := e.surjective ⟨j,hj⟩
    exact ⟨u', v', by rw [hu',hv'], (arc_index he _ _).mp (by rw [hu',hv']; exact hij)⟩
  have hlen : p.instanceOf.2.2.1.length = p.cells.length := List.length_map _
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · change MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed 2 [[0], [1]]
    unfold MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed
    decide
  · change UnitFlowShopPrecedenceMakespan.UnitJobs 2 ((p.cells.map _).map Prod.fst)
    simp [UnitFlowShopPrecedenceMakespan.UnitJobs, Function.comp_def]
  · rw [hlen]
    change F3UnitChainsLateJobs.ChainsWellFormed p.cells.length (chainArcs p.cells)
    refine ⟨nodup_arcs _, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨u,v,rfl,_⟩ := arc a ha
      exact ⟨(e u).isLt, (e v).isLt⟩
    · intro a ha b hb hab
      obtain ⟨u,v,rfl,hu⟩ := arc a ha
      obtain ⟨w,z,rfl,hw⟩ := arc b hb
      obtain rfl : u = w := e.injective (Fin.ext hab)
      rw [step_unique hu hw]
    · intro a ha b hb hab
      obtain ⟨u,v,rfl,hu⟩ := arc a ha
      obtain ⟨w,z,rfl,hw⟩ := arc b hb
      obtain rfl : v = z := e.injective (Fin.ext hab)
      rw [step_unique' hu hw]
    · let rank (j : ℕ) := if hj : j < p.cells.length then
        let u := e.symm ⟨j,hj⟩
        p.column u.1 * p.T + u.2.val else 0
      have hr (u : p.U) : rank (e u).val = p.column u.1 * p.T + u.2.val := by
        unfold rank
        rw [dite_eq_left (e u).isLt]
        exact congrArg (fun v : p.U => p.column v.1 * p.T + v.2.val) (e.symm_apply_apply u)
      have inc {i j : ℕ} (hij : (i,j) ∈ chainArcs p.cells) : rank i < rank j := by
        obtain ⟨u,v,hij',hu⟩ := arc _ hij
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij'
        rw [hr,hr]
        rcases hu.2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
        · rw [h₁]; omega
        · rw [← h₁, add_mul, one_mul]
          have hl : p.length u.1 ≤ p.T := by
            rw [← total_length h]
            exact single_le_sum (f := p.length) (fun _ _ => Nat.zero_le _) (mem_univ _)
          omega
      have mon {i j : ℕ} (hi : Relation.TransGen (fun i j => (i,j) ∈ chainArcs p.cells) i j) :
          rank i < rank j := by
        induction hi with
        | single h₁ => exact inc h₁
        | tail _ h₁ ih => exact ih.trans (inc h₁)
      exact fun i hi => lt_irrefl _ (mon hi)
  · rw [hlen]
    exact (e ⟨none, ⟨0,length_pos h _⟩⟩).isLt.bot_lt

/-! ### Schedules on the indexed jobs -/

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)

private abbrev Times (p : Data) := p.U → Fin 2 → ℕ
private def finish {p : Data} (S : p.Times) (u : p.U) := max (S u 0) (S u 1) + 1
private def runs (p : Data) (S : p.Times) :=
  (∀ t, Function.Injective fun u => S u t) ∧ (∀ u, S u 0 ≠ S u 1) ∧
  ∀ u v, p.step u v → ∀ t, finish S u ≤ S v t

private def finalJob {p : Data} (h : p.Good) (b : p.Idx) : p.U :=
  ⟨b, ⟨p.length b - 1, by have := length_pos h b; omega⟩⟩
private def ends {p : Data} (h : p.Good) (S : p.Times) (b : p.Idx) := finish S (finalJob h b)
private def cost (p : Data) (C : p.Idx → ℕ) := ∑ b, p.pay b * C b
private def std (p : Data) (C : p.Idx → ℕ) := ∑ b, (2 * p.length b) * C b

private theorem slot_disjoint (m n : ℕ) :
    Disjoint (Ico m (m + 1)) (Ico n (n + 1)) ↔ m ≠ n := by
  rw [Finset.disjoint_left]
  simp only [mem_Ico]
  constructor
  · intro h he
    exact h (a := m) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  · intro h t ht ht'
    omega

private theorem complete_two {n : ℕ} (σ : Fin n → Fin 2 → ℕ) (i : Fin n) :
    completionTime (fun _ _ => 1) σ i = max (σ i 0) (σ i 1) + 1 := by
  rw [completionTime]
  apply le_antisymm
  · apply Finset.sup_le
    intro s _
    fin_cases s <;> simp
  · have h₀ := Finset.le_sup (f := fun s => σ i s + 1) (mem_univ (0 : Fin 2))
    have h₁ := Finset.le_sup (f := fun s => σ i s + 1) (mem_univ (1 : Fin 2))
    change max (σ i 0) (σ i 1) + 1 ≤ univ.sup (fun s => σ i s + 1)
    omega

private theorem schedule_iff {p : Data} (e : p.U ≃ Fin p.cells.length)
    (he : ∀ u, p.cells.get (e u) = p.cell u) (σ : Fin p.cells.length → Fin 2 → ℕ) :
    IsMPTOpenShopPrecedenceSchedule [[0], [1]] (chainArcs p.cells) σ ↔
      p.runs (fun u => σ (e u)) := by
  constructor
  · rintro ⟨⟨hjob, hmach⟩, hstep⟩
    refine ⟨fun t u v heq => ?_, fun u => ?_, fun u v huv t => ?_⟩
    · by_contra hne
      have hh : (e u, t) ≠ (e v, t) := fun hx => hne (e.injective (Prod.mk.inj hx).1)
      have ht : ∃ k, k ∈ ([[0],[1]] : List (List ℕ)).get t ∧
          k ∈ ([[0],[1]] : List (List ℕ)).get t := by
        fin_cases t <;> simp
      exact (slot_disjoint _ _).mp (hmach (e u) t (e v) t hh ht) heq
    · exact (slot_disjoint _ _).mp (hjob (e u) 0 1 (by decide))
    · have hh := hstep (e u) (e v) ((arc_index he u v).mpr huv) t
      erw [complete_two σ (e u)] at hh
      exact hh
  · rintro ⟨hm, hj, hs⟩
    refine ⟨⟨fun i t t' ht => ?_, fun i t j s hn ht => ?_⟩, fun i j hij s => ?_⟩
    · obtain ⟨u,rfl⟩ := e.surjective i
      apply (slot_disjoint _ _).mpr
      fin_cases t <;> fin_cases t' <;> first | exact (ht rfl).elim | exact hj u | exact (hj u).symm
    · have hts : t = s := by fin_cases t <;> fin_cases s <;> simp_all
      subst s
      obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      exact (slot_disjoint _ _).mpr fun h => hn (by rw [hm t h])
    · obtain ⟨u,rfl⟩ := e.surjective i
      obtain ⟨v,rfl⟩ := e.surjective j
      erw [complete_two σ (e u)]
      exact hs u v ((arc_index he u v).mp hij) s

private def wt (u : Cell) := if u.2 + 1 = u.1.2.2.1 then u.1.2.2.2 else 0

private theorem cost_index {p : Data} (h : p.Good) (e : p.U ≃ Fin p.cells.length)
    (he : ∀ u, p.cells.get (e u) = p.cell u) (σ : Fin p.cells.length → Fin 2 → ℕ) :
    ∑ j, wt (p.cells.get j) * completionTime (fun _ _ => 1) σ j =
      p.cost (ends h (fun u => σ (e u))) := by
  rw [← e.sum_comp, Fintype.sum_sigma, cost]
  refine sum_congr rfl fun b _ => ?_
  let k : Fin (p.length b) := (finalJob h b).2
  rw [sum_eq_single k]
  · rw [he, complete_two]
    have hk : k.val + 1 = p.length b := by
      have := length_pos h b
      change p.length b - 1 + 1 = _
      omega
    simp only [wt, cell, block, hk, ↓reduceIte]
    rfl
  · intro j _ hj
    have hne : j.val + 1 ≠ p.length b := by
      intro heq
      apply hj
      apply Fin.ext
      change j.val = p.length b - 1
      omega
    simp only [he, wt, cell, block, hne, ↓reduceIte, zero_mul]
  · exact fun hn => (hn (mem_univ k)).elim

private theorem feasible_iff {p : Data} (h : p.Good) :
    MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible p.instanceOf ↔
      ∃ S, p.runs S ∧ p.cost (ends h S) ≤ p.K := by
  obtain ⟨e,he⟩ := index_exists h
  let js := p.cells.map fun u => (([1,1] : List ℕ), wt u)
  let d : Fin p.cells.length ≃ Fin js.length := finCongr (List.length_map _).symm
  have hd (i : Fin p.cells.length) : (js.get (d i)).2 = wt (p.cells.get i) := by simp [js,d]
  have conv (σ : Fin js.length → Fin 2 → ℕ) :
      (IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells) σ ∧
        ∑ i, (js.get i).2 * completionTime (fun _ _ => 1) σ i ≤ p.K) ↔
        p.runs (fun u => σ (d (e u))) ∧ p.cost (ends h (fun u => σ (d (e u)))) ≤ p.K := by
    rw [← schedule_iff e he (fun i => σ (d i)), ← cost_index h e he (fun i => σ (d i)),
      ← d.sum_comp (fun i => (js.get i).2 * completionTime (fun _ _ => 1) σ i)]
    simp only [hd, complete_two]
    suffices IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells) σ ↔
        IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells) (fun i => σ (d i)) by
      rw [this]
    have cast {n m : ℕ} (eq : n = m) (f : Fin m → Fin 2 → ℕ) :
        IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells) f ↔
        IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells)
          (fun i => f (finCongr eq i)) := by subst m; rfl
    exact cast (List.length_map _).symm σ
  change (∃ σ : Fin js.length → Fin 2 → ℕ,
    IsMPTOpenShopPrecedenceSchedule [[0],[1]] (chainArcs p.cells) σ ∧
      ∑ i, (js.get i).2 * completionTime (fun _ _ => 1) σ i ≤ p.K) ↔ _
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨_, (conv σ).mp hσ⟩
  · rintro ⟨S,hS⟩
    refine ⟨fun i => S (e.symm (d.symm i)), (conv _).mpr ?_⟩
    simpa only [Equiv.symm_apply_apply] using hS

-- Among injections into the natural numbers, the smallest sum uses the initial interval.
private theorem timestamps {ι : Type} [Fintype ι] (f : ι → ℕ) (hf : Function.Injective f)
    {n : ℕ} (hn : Fintype.card ι = n) :
    (∑ k ∈ range n, k) ≤ ∑ i, f i ∧
    ((∑ i, f i) = (∑ k ∈ range n, k) ↔ ∀ i, f i < n) := by
  let s := univ.image f
  have hc : s.card = n := by rw [show s = _ from rfl, card_image_of_injective _ hf, card_univ, hn]
  have hs : ∑ k ∈ s, k = ∑ i, f i := sum_image hf.injOn
  have eq (h : ∀ i, f i < n) : s = range n := by
    refine eq_of_subset_of_card_le ?_ (by rw [hc, card_range])
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (h i)
  by_cases h : ∀ i, f i < n
  · rw [eq h] at hs
    exact ⟨hs.le, iff_of_true hs.symm h⟩
  have he : s ≠ range n := fun h' => h fun i => mem_range.mp (h' ▸ mem_image_of_mem f (mem_univ i))
  have hi : (s ∩ range n).card < n := by
    have hle : (s ∩ range n).card ≤ n := (card_le_card inter_subset_left).trans_eq hc
    apply lt_of_le_of_ne hle
    intro hsame
    have h₁ : s ∩ range n = s := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h₂ : s ∩ range n = range n := eq_of_subset_of_card_le inter_subset_right
      (by rw [card_range, hsame])
    exact he (h₁.symm.trans h₂)
  let a := s ∩ range n
  have ha : a ⊆ s := inter_subset_left
  have hb : a ⊆ range n := inter_subset_right
  have heq : (range n \ a).card = (s \ a).card := by
    rw [card_sdiff_of_subset ha, card_sdiff_of_subset hb, card_range, hc]
  have hlt : ∑ k ∈ range n \ a, k < ∑ k ∈ s \ a, k := by
    calc
      _ < ∑ _k ∈ range n \ a, n := by
        apply sum_lt_sum_of_nonempty
        · rw [← card_pos, card_sdiff_of_subset hb, card_range]
          exact Nat.sub_pos_of_lt hi
        exact fun k hk => mem_range.mp (mem_sdiff.mp hk).1
      _ = ∑ _k ∈ s \ a, n := by rw [sum_const, sum_const, heq]
      _ ≤ _ := by
        refine sum_le_sum fun k hk => le_of_not_gt fun hk' => ?_
        exact (mem_sdiff.mp hk).2 (mem_inter.mpr ⟨(mem_sdiff.mp hk).1, mem_range.mpr hk'⟩)
  have lt' := Nat.add_lt_add_right hlt (∑ k ∈ a, k)
  rw [sum_sdiff hb, sum_sdiff ha, hs] at lt'
  exact ⟨lt'.le, iff_of_false lt'.ne' h⟩

private theorem has_bound {p : Data} (S : p.Times) (u : p.U) (t : Fin 2) :
    S u t + 1 ≤ finish S u := by
  fin_cases t <;> simp [finish]

private theorem same_block {p : Data} {S : p.Times} (hr : p.runs S) (b : p.Idx)
    (i j : Fin (p.length b)) (hij : i < j) (t : Fin 2) :
    finish S ⟨b,i⟩ ≤ S ⟨b,j⟩ t := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact (Nat.not_lt_zero _ hij).elim
  | succ j ih =>
    let v : Fin (p.length b) := ⟨j, by omega⟩
    have h := hr.2.2 ⟨b, v⟩ ⟨b,⟨j+1, hj⟩⟩ ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩ t
    by_cases he : i = v
    · rw [he]; exact h
    have hl : i < v := by
      change i.val < j
      have hne : i.val ≠ j := fun h => he (Fin.ext h)
      change i.val < j + 1 at hij
      omega
    exact (ih v.isLt hl).trans ((Nat.le_of_lt (has_bound S ⟨b,v⟩ t)).trans h)

private theorem within_block {p : Data} (h : p.Good) {S : p.Times} (hr : p.runs S)
    (b : p.Idx) (j : Fin (p.length b)) (t : Fin 2) : S ⟨b,j⟩ t + 1 ≤ ends h S b := by
  let k : Fin (p.length b) := (finalJob h b).2
  by_cases he : j = k
  · subst j; exact has_bound S _ t
  have hj : j < k := by
    change j.val < p.length b - 1
    have hn := Fin.val_ne_of_ne he
    change j.val ≠ p.length b - 1 at hn
    omega
  exact (has_bound S _ t).trans ((same_block hr b j k hj 0).trans
    (Nat.le_of_lt (has_bound S _ 0)))

private def lag {p : Data} (h : p.Good) (S : p.Times) (b : p.Idx)
    (j : Fin (p.length b) × Fin 2) := ends h S b - (S ⟨b,j.1⟩ j.2 + 1)

private theorem lag_inj {p : Data} (h : p.Good) {S : p.Times} (hr : p.runs S) (b : p.Idx) :
    Function.Injective (lag h S b) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ he
  have hi := within_block h hr b i t
  have hj := within_block h hr b j u
  simp only [lag] at he
  have et : S ⟨b,i⟩ t = S ⟨b,j⟩ u := by omega
  rcases lt_trichotomy i j with hl | rfl | hl
  · have := same_block hr b i j hl u
    have := has_bound S ⟨b,i⟩ t
    omega
  · have hn := hr.2.1 ⟨b,i⟩
    fin_cases t <;> fin_cases u <;> simp_all
  · have := same_block hr b j i hl t
    have := has_bound S ⟨b,j⟩ u
    omega

private theorem card_U {p : Data} (h : p.Good) : Fintype.card p.U = p.T := by
  simp only [U, Fintype.card_sigma, Fintype.card_fin, total_length h]

private theorem std_bound {p : Data} (h : p.Good) {S : p.Times} (hr : p.runs S) :
    p.base ≤ p.std (ends h S) ∧
    (p.std (ends h S) = p.base ↔
      (∀ u t, S u t < p.T) ∧ ∀ b j, lag h S b j < 2 * p.length b) := by
  let X (t : Fin 2) := ∑ u, S u t
  let Y (b : p.Idx) := ∑ j, lag h S b j
  let R := ∑ k ∈ range p.T, k
  have ht (t : Fin 2) : R ≤ X t ∧ (X t = R ↔ ∀ u, S u t < p.T) :=
    timestamps _ (hr.1 t) (card_U h)
  have hy (b : p.Idx) : offset (p.length b) ≤ Y b ∧
      (Y b = offset (p.length b) ↔ ∀ j, lag h S b j < 2 * p.length b) := by
    have hs := timestamps _ (lag_inj h hr b) (n := 2 * p.length b)
      (by simp [Nat.mul_comm])
    have hh : (∑ k ∈ range (2 * p.length b), k) = offset (p.length b) := by
      have hg := sum_range_id_mul_two (2 * p.length b)
      unfold offset
      nlinarith only [hg]
    rwa [hh] at hs
  have id : p.std (ends h S) = (∑ t, X t) + 2 * p.T + ∑ b, Y b := by
    have h₁ : (∑ t, X t) + 2 * p.T = ∑ b : p.Idx,
        ∑ j : Fin (p.length b) × Fin 2, (S ⟨b,j.1⟩ j.2 + 1) := by
      have ht₁ : ∑ b, p.length b * 2 = 2 * p.T := by
        rw [← sum_mul, total_length h, mul_comm]
      simp only [Fintype.sum_prod_type, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
        Fintype.card_prod, Fintype.card_fin, mul_one, ht₁]
      unfold X
      rw [sum_comm, Fintype.sum_sigma]
    rw [h₁, ← sum_add_distrib, std]
    refine sum_congr rfl fun b _ => ?_
    unfold Y
    rw [← sum_add_distrib]
    symm
    calc
      _ = ∑ _j : Fin (p.length b) × Fin 2, ends h S b := by
        refine sum_congr rfl fun j _ => ?_
        exact Nat.add_sub_cancel' (within_block h hr b j.1 j.2)
      _ = _ := by simp [mul_comm]
  have hg : (∑ _ : Fin 2, R) + 2 * p.T = p.T * (p.T + 1) := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, R]
    have := sum_range_id_mul_two p.T
    cases hT : p.T with
    | zero => simp
    | succ n => rw [hT] at this; simp only [Nat.add_sub_cancel] at this; nlinarith only [this]
  have hx := sum_le_sum (s := univ) fun t _ => (ht t).1
  have hz := sum_le_sum (s := univ) fun b _ => (hy b).1
  rw [id, ← total_offset p, ← hg]
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    constructor
    · intro u t
      apply (ht t).2.mp _ u
      by_contra hne
      have := sum_lt_sum (s := univ) (fun v _ => (ht v).1)
        ⟨t, mem_univ _, lt_of_le_of_ne (ht t).1 (Ne.symm hne)⟩
      omega
    · intro b
      apply (hy b).2.mp
      by_contra hne
      have := sum_lt_sum (s := univ) (fun v _ => (hy v).1)
        ⟨b, mem_univ _, lt_of_le_of_ne (hy b).1 (Ne.symm hne)⟩
      omega
  · rintro ⟨hx',hy'⟩
    rw [sum_congr rfl (fun t _ => (ht t).2.mpr (fun u => hx' u t)),
      sum_congr rfl (fun b _ => (hy b).2.mpr (hy' b))]

-- When equality holds in the standard cost bound, each block covers every slot
-- of its final interval and no slot outside it.
private theorem rigid {p : Data} (h : p.Good) {S : p.Times} (hr : p.runs S)
    (he : p.std (ends h S) = p.base) :
    ∃ s, p.endAt s = ends h S ∧ p.fits s ∧ p.before s ∧ p.depth s := by
  obtain ⟨ht, hl⟩ := (std_bound h hr).2.mp he
  let C := ends h S
  let s := fun b => C b - 2 * p.length b
  have sur (b : p.Idx) (k : ℕ) (hk : k < 2 * p.length b) :
      ∃ j : Fin (p.length b) × Fin 2, lag h S b j = k := by
    have hs : (univ.image (lag h S b)) = range (2 * p.length b) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro t hmem
        obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
        exact mem_range.mpr (hl b j)
      · rw [card_image_of_injective _ (lag_inj h hr b), card_univ, card_range]
        simp [mul_comm]
    obtain ⟨j,_,hj⟩ := mem_image.mp (hs.symm ▸ mem_range.mpr hk : k ∈ univ.image (lag h S b))
    exact ⟨j,hj⟩
  have ge (b : p.Idx) : 2 * p.length b ≤ C b := by
    have hb := length_pos h b
    obtain ⟨⟨j,t⟩,hj⟩ := sur b (2 * p.length b - 1) (by omega)
    have := within_block h hr b j t
    unfold C
    simp only [lag] at hj
    omega
  have eq (b : p.Idx) : s b + 2 * p.length b = C b := Nat.sub_add_cancel (ge b)
  have hit (b : p.Idx) (t : ℕ) (ha : p.active s b t) :
      ∃ j : Fin (p.length b), ∃ k, S ⟨b,j⟩ k = t := by
    rw [active, eq] at ha
    obtain ⟨⟨j,k⟩,hj⟩ := sur b (C b - (t + 1)) (by have := eq b; omega)
    have hh := within_block h hr b j k
    refine ⟨j,k,?_⟩
    simp only [C, lag] at hj ha
    omega
  have st (b : p.Idx) : s b = S ⟨b,⟨0,length_pos h b⟩⟩ 0 ∨
      s b = S ⟨b,⟨0,length_pos h b⟩⟩ 1 := by
    have hb := length_pos h b
    obtain ⟨j,t,hj⟩ := hit b (s b) ⟨le_rfl, by omega⟩
    have hz : j = ⟨0,hb⟩ := by
      by_contra hn
      have hz' : j.val ≠ 0 := fun he' => hn (Fin.ext he')
      have hh := same_block hr b ⟨0,hb⟩ j (show 0 < j.val from Nat.pos_of_ne_zero hz') t
      have hg := has_bound S ⟨b,⟨0,hb⟩⟩ 0
      have hl' := hl b (⟨0,hb⟩,0)
      simp only [lag] at hl'
      unfold s C at hj
      omega
    subst j
    fin_cases t
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have adj (i : p.Item) (j k : p.Part) (hc : p.col j + 1 = p.col k) :
      C (tag i j) ≤ s (tag i k) := by
    let u := finalJob h (tag i j)
    let v : p.U := ⟨tag i k, ⟨0,length_pos h _⟩⟩
    have hv : p.step u v := by
      refine ⟨rfl, Or.inr ⟨hc, ?_, rfl⟩⟩
      have hh := length_pos h (tag i j)
      change p.length (tag i j) - 1 + 1 = p.length (tag i j)
      omega
    rcases st (tag i k) with h₀ | h₁
    · rw [h₀]; exact hr.2.2 u v hv 0
    · rw [h₁]; exact hr.2.2 u v hv 1
  refine ⟨s, funext eq, fun b => ?_, ?_, ?_⟩
  · rw [eq]
    unfold C ends finish
    have := ht (finalJob h b) 0
    have := ht (finalJob h b) 1
    omega
  · intro i j k hjk
    change s (tag i j) + 2 * p.length (tag i j) ≤ _
    rw [eq]
    have ex (m : ℕ) (hm : m ≤ p.r + 1) : ∃ l, p.col l = m := by
      rcases m with _ | m
      · exact ⟨none,rfl⟩
      by_cases hmr : m = p.r
      · exact ⟨last, by rw [hmr]; rfl⟩
      · exact ⟨mid ⟨m,by omega⟩,rfl⟩
    have hk : p.col k ≤ p.r + 1 := by rcases k with _ | (_ | l) <;> simp [col]
    suffices ∀ m ≤ p.r + 1, p.col j < m → ∀ l, p.col l = m → C (tag i j) ≤ s (tag i l) from
      this (p.col k) hk hjk k rfl
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm hj l hl'
      obtain ⟨u,hu⟩ := ex m (by omega)
      by_cases hjm : p.col j = m
      · exact adj i j l (by omega)
      exact (ih (by omega) (by omega) u hu).trans ((Nat.le.intro (eq (tag i u))).trans
        (adj i u l (by omega)))
  · intro b c d t hbc hcd hbd h₁ h₂ h₃
    obtain ⟨i,k,hi⟩ := hit b t h₁
    obtain ⟨j,l,hj⟩ := hit c t h₂
    obtain ⟨w,m,hw⟩ := hit d t h₃
    have ne {b c : p.Idx} {i : Fin (p.length b)} {j : Fin (p.length c)}
        {k l : Fin 2} (hb : S ⟨b,i⟩ k = t) (hc : S ⟨c,j⟩ l = t) (hn : b ≠ c) : k ≠ l := by
      rintro rfl
      exact hn (congrArg Sigma.fst (hr.1 k (hb.trans hc.symm)))
    have := ne hi hj hbc
    have := ne hi hw hbd
    have := ne hj hw hcd
    omega

private theorem heavy_le (p : Data) (C : p.Idx → ℕ) : p.heavy * p.std C ≤ p.cost C := by
  rw [std, cost, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  rcases b with _ | (_ | ⟨i, _ | (_ | k)⟩) <;>
    simp only [length, pay, normal, size, add_mul]
  · omega
  · omega
  · rw [show 2 * p.gap * (2 * p.a i) = 2 * (2 * p.gap * p.a i) by ring]
    omega
  · omega
  · omega

private theorem cost_eq {p : Data} {s : p.Idx → ℕ} (hb : p.before s) :
    p.cost (p.endAt s) + p.pin * (2 * p.lenB * p.endAt s (some none)) =
      (p.heavy + p.pin + 2 * p.gap) * p.std (p.endAt s) + p.pin * p.endAt s none + p.score s := by
  let f := p.endAt s
  let M := p.heavy + p.pin + 2 * p.gap
  have row_eq (i : p.Item) :
      ∑ j : p.Part, p.pay (tag i j) * f (tag i j) =
        M * (∑ j : p.Part, 2 * p.length (tag i j) * f (tag i j)) +
        2 * p.gap * (p.a i * (f (tag i last) - f (tag i none))) +
        ∑ k : p.Layer, 4 * p.q * p.a i * p.y k * f (tag i (mid k)) := by
    have he : f (tag i none) ≤ f (tag i last) :=
      (hb i none last (by simp [col])).trans (Nat.le_add_right _ _)
    have hm : 2 * p.gap * p.a i ≤ M * (2 * p.a i) := by
      unfold M
      nlinarith
    have hh : (M * (2 * p.a i) - 2 * p.gap * p.a i) * f (tag i none) +
        (2 * p.gap * p.a i) * f (tag i none) = M * (2 * p.a i) * f (tag i none) := by
      rw [← add_mul, Nat.sub_add_cancel hm]
    have hx := congrArg (fun d => 2 * p.gap * p.a i * d) (Nat.sub_add_cancel he)
    simp only [Part, Fintype.sum_option, tag, last, mid, pay, length, size, normal,
      add_mul, sum_add_distrib, ← mul_sum] at *
    unfold M at *
    simp only [add_mul] at hh
    nlinarith only [hh,hx]
  rw [cost, std, Fintype.sum_option, Fintype.sum_option,
    Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
  have sum_eq := sum_congr (s₁ := univ) rfl fun i _ => row_eq i
  simp only [sum_add_distrib, ← mul_sum] at sum_eq
  unfold M f tag at sum_eq
  rw [sum_eq]
  simp only [pay, length, normal, score, span, adjust, tag]
  ring

private theorem score_iff {p : Data} {s : p.Idx → ℕ} (hf : p.fits s) (hb : p.before s)
    (he : p.std (p.endAt s) = p.base) :
    p.cost (p.endAt s) ≤ p.K ↔ p.anchored s ∧ p.score s ≤ p.budget := by
  have ha : p.endAt s none = s none + 2 * p.lenA := rfl
  have hB : p.endAt s (some none) = s (some none) + 2 * p.lenB := rfl
  have hT : p.T = 2 * p.early + 2 * p.lenB := by rw [T, lenB]; ring
  have ht : p.endAt s (some none) ≤ p.T := hf _
  have hp : 0 < p.lenB := by unfold lenB gap; omega
  have hn : 2 * p.lenB * p.T ≤ p.base + 2 * p.lenA := by
    apply le_trans (Nat.mul_le_mul_right _ (show 2 * p.lenB ≤ p.T by omega))
    exact (Nat.mul_le_mul_left p.T (show p.T ≤ p.T + 1 by omega)).trans
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have H := cost_eq hb
  rw [he, ha] at H
  have aux : p.K + p.pin * (2 * p.lenB * p.T) =
      (p.heavy + p.pin + 2 * p.gap) * p.base + p.pin * (2 * p.lenA) + p.budget := by
    rw [K, rest, bonus]
    have := congrArg (p.pin * ·) (Nat.sub_add_cancel hn)
    nlinarith only [this]
  constructor
  · intro h
    have hle : p.pin * (s none + 2 * p.lenB * (p.T - p.endAt s (some none))) + p.score s ≤
        p.budget := by
      have eq := congrArg (fun t => p.pin * (2 * p.lenB * t)) (Nat.sub_add_cancel ht)
      nlinarith only [h, aux, H, eq]
    have hz : s none + 2 * p.lenB * (p.T - p.endAt s (some none)) = 0 := by
      by_contra hn'
      have h₁ := Nat.mul_le_mul_left p.pin (Nat.pos_of_ne_zero hn')
      have h₂ : p.budget < p.pin := by unfold pin bonus; omega
      omega
    have h₃ : p.endAt s (some none) = p.T := by
      by_contra h₄
      have := Nat.mul_pos (by omega : 0 < 2 * p.lenB)
        (by omega : 0 < p.T - p.endAt s (some none))
      omega
    rw [hz] at hle
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨h₁,h₂⟩,hc⟩
    rw [h₁, zero_add, show p.endAt s (some none) = p.T by omega] at H
    omega

private theorem pack (p : Data) (h : p.Good) (s : p.Idx → ℕ) (hf : p.fits s)
    (hb : p.before s) (hl : p.lanes s) (ha : p.anchored s) (hc : p.score s ≤ p.budget) :
    MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible p.instanceOf := by
  obtain ⟨l,he,hd⟩ := hl
  let S : p.Times := fun u t => s u.1 + 2 * u.2.val + (if l u.1 then 1 - t.val else t.val)
  have reach (u : p.U) (t : Fin 2) : p.active s u.1 (S u t) := by
    unfold active S
    split <;> omega
  have doneU (u : p.U) : finish S u = s u.1 + 2 * (u.2.val + 1) := by
    cases hu : l u.1 <;> simp [finish, S, hu] <;> omega
  have done : ends h S = p.endAt s := by
    funext b
    rw [ends, doneU]
    change s b + 2 * (p.length b - 1 + 1) = _
    rw [Nat.sub_add_cancel (length_pos h b)]
    rfl
  have hr : p.runs S := by
    refine ⟨?_,?_,?_⟩
    · intro t u v h₀
      change S u t = S v t at h₀
      have hh : l u.1 = l v.1 := by
        obtain ⟨x,hx⟩ := he u.1
        obtain ⟨y,hy⟩ := he v.1
        unfold S at h₀
        cases hu : l u.1 <;> cases hv : l v.1 <;> simp [hu,hv] at h₀ ⊢ <;> omega
      have eq : u.1 = v.1 := by
        by_contra hne
        exact hd _ _ _ hne hh (reach u t) (h₀.symm ▸ reach v t)
      apply u_inj (congrArg p.rowId eq) (congrArg p.column eq)
      unfold S at h₀
      rw [hh, congrArg s eq] at h₀
      omega
    · intro u
      cases hu : l u.1 <;> simp [S, hu]
    · rintro ⟨b,i⟩ ⟨c,j⟩ ⟨hrow, hpart | hn⟩ t
      · obtain rfl : b = c := key_inj hrow hpart.1
        have hi : i.val + 1 = j.val := hpart.2
        rw [doneU]
        change s b + 2 * (i.val + 1) ≤ s b + 2 * j.val + _
        rw [hi]
        exact Nat.le_add_right _ _
      · have le : s b + 2 * p.length b ≤ s c := by
          have col₁ : p.column b + 1 = p.column c := hn.1
          change p.rowId b = p.rowId c at hrow
          rcases b with _ | (_ | ⟨u,v⟩) <;> rcases c with _ | (_ | ⟨w,z⟩) <;>
            simp only [rowId, column] at hrow col₁ <;> try omega
          obtain rfl : u = w := Fin.ext (by omega)
          exact hb u v z (by omega)
        rw [doneU]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 i.isLt) _).trans
          (le.trans (reach ⟨c,j⟩ t).1)
  have hs : p.std (ends h S) = p.base := by
    apply (std_bound h hr).2.mpr
    refine ⟨fun u t => (reach u t).2.trans_le (hf _), ?_⟩
    rintro b ⟨i,t⟩
    have hl' := (reach ⟨b,i⟩ t).1
    simp only [lag, done, endAt]
    change s b ≤ S ⟨b,i⟩ t at hl'
    have := length_pos h b
    omega
  rw [done] at hs
  apply (feasible_iff h).mpr
  exact ⟨S,hr,by rw [done]; exact (score_iff hf hb hs).mpr ⟨ha,hc⟩⟩

private theorem unpack (p : Data) (h : p.Good)
    (hf : MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible p.instanceOf) :
    ∃ s, p.fits s ∧ p.before s ∧ p.depth s ∧ p.anchored s ∧ p.score s ≤ p.budget := by
  obtain ⟨S, hr, hc⟩ := (feasible_iff h).mp hf
  have he : p.std (ends h S) = p.base := by
    refine le_antisymm (le_of_not_gt fun hh => ?_) (std_bound h hr).1
    have h₁ := Nat.mul_le_mul_left p.heavy (Nat.succ_le_of_lt hh)
    have h₂ := (p.heavy_le _).trans hc
    rw [Nat.mul_succ] at h₁
    rw [K] at h₂
    have h₃ : p.rest < p.heavy := Nat.lt_succ_self _
    omega
  obtain ⟨s, hs, ht, hb, hd⟩ := rigid h hr he
  rw [← hs] at he hc
  exact ⟨s, ht, hb, hd, (score_iff ht hb he).mp hc⟩

/-! ### Reading cuts from the two windows -/

private def volume (p : Data) (d : p.Item → p.Part → Bool) (i : p.Item) :=
  ∑ j, if d i j then p.size (p.a i) j else 0

private def single (p : Data) (s : p.Idx → ℕ) :=
  ∀ i j u v t, p.active s (tag i j) t → p.active s (tag u v) t → (i,j) = (u,v)

private theorem capacity {p : Data} {s : p.Idx → ℕ} (hs : p.single s)
    (d : p.Item → p.Part → Bool) (L R : ℕ)
    (hr : ∀ i j, d i j → L ≤ s (tag i j) ∧ p.endAt s (tag i j) ≤ R) :
    2 * ∑ i, p.volume d i ≤ R - L := by
  let F := univ.filter fun z : p.Item × p.Part => d z.1 z.2
  let J (z : p.Item × p.Part) := Ico (s (tag z.1 z.2)) (p.endAt s (tag z.1 z.2))
  have hj : (F : Set (p.Item × p.Part)).PairwiseDisjoint J := by
    intro x _ y _ hn
    refine Finset.disjoint_left.mpr fun {t} hx hy => ?_
    exact hn (hs x.1 x.2 y.1 y.2 t (mem_Ico.mp hx) (mem_Ico.mp hy))
  have sub : F.biUnion J ⊆ Ico L R := by
    intro t ht
    obtain ⟨z,hz,hj⟩ := mem_biUnion.mp ht
    obtain ⟨h₁,h₂⟩ := hr z.1 z.2 (mem_filter.mp hz).2
    exact mem_Ico.mpr ⟨h₁.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le h₂⟩
  have h := card_le_card sub
  rw [card_biUnion hj, Nat.card_Ico, show F = _ from rfl, sum_filter, Fintype.sum_prod_type] at h
  simpa only [J, Nat.card_Ico, endAt, tag, length, Nat.add_sub_cancel_left, volume,
    mul_sum, mul_ite, mul_zero] using h

private theorem window_property {p : Data} (h : p.Good) {s : p.Idx → ℕ} (hf : p.fits s)
    (hd : p.depth s) (ha : p.anchored s) : p.single s ∧
    ∀ i j, p.endAt s (tag i j) ≤ 2 * p.early ∨ 2 * p.lenA ≤ s (tag i j) := by
  have ha₁ (t : ℕ) (ht : t < 2 * p.lenA) : p.active s none t := by
    simp only [active, ha.1, length, zero_add, Nat.zero_le, true_and, ht]
  have ha₂ (t : ℕ) (ht : 2 * p.early ≤ t) (ht' : t < p.T) : p.active s (some none) t := by
    rw [active, ha.2, length, ← show p.T = 2 * p.early + 2 * p.lenB by rw [T,lenB]; ring]
    exact ⟨ht,ht'⟩
  have hg : 2 * p.early < 2 * p.lenA := by unfold lenA gap; omega
  constructor
  · intro i j u v t hi hu
    by_contra hn
    have hne : tag i j ≠ tag u v := by simpa only [tag, ne_eq, Option.some.injEq] using hn
    by_cases ht : t < 2 * p.lenA
    · exact hd _ _ _ t hne (by simp [tag]) (by simp [tag]) hi hu (ha₁ t ht)
    · exact hd _ _ _ t hne (by simp [tag]) (by simp [tag]) hi hu
        (ha₂ t (by omega) (hi.2.trans_le (hf _)))
  · intro i j
    by_contra! hn
    let t := max (2 * p.early) (s (tag i j))
    have hp := length_pos h (tag i j)
    have hi : p.active s (tag i j) t := by unfold t active; unfold endAt at hn; omega
    exact hd none (some none) (tag i j) t (by simp) (by simp [tag]) (by simp [tag])
      (ha₁ t (by unfold t; omega)) (ha₂ t (le_max_left _ _) (hi.2.trans_le (hf _))) hi

private theorem volume_add (p : Data) (d : p.Item → p.Part → Bool) (i : p.Item) :
    p.volume d i + p.volume (fun u j => !(d u j)) i = p.q * (p.r + 1) * p.a i := by
  rw [← p.sum_parts i, volume, volume, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by cases he : d i j <;> simp

private theorem volumes_add {p : Data} (h : p.Good) (d : p.Item → p.Part → Bool) :
    ∑ i, p.volume d i + ∑ i, p.volume (fun u j => !(d u j)) i = p.early + p.late := by
  rw [← sum_add_distrib, sum_congr rfl (fun i _ => p.volume_add d i), ← mul_sum,
    p.sum_a, windows h]

private theorem sum_mod_eq {ι : Type} [Fintype ι] (f : ι → ℕ) (m : ℕ) :
    (∑ i, f i) % m = (∑ i, f i % m) % m := by
  have he : (∑ i, f i % m) + m * (∑ i, f i / m) = ∑ i, f i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
  conv => lhs; rw [← he, Nat.add_mul_mod_self_left]

private theorem all_split {p : Data} (h : p.Good) (d : p.Item → p.Part → Bool)
    (hd : ∀ i j k, p.col j < p.col k → d i k → d i j)
    (he : ∑ i, p.volume d i = p.early) : ∀ i, d i none ∧ ¬d i last := by
  have hq := p.q_ge
  have residue (i : p.Item) : p.volume d i % p.q = if d i none ∧ ¬d i last then 1 else 0 := by
    by_cases hl : d i last
    · have all (j : p.Part) : d i j := by
        by_cases hj : j = last
        · exact hj.symm ▸ hl
        exact hd i j last (by rcases j with _ | (_ | k) <;> simp [last,col] at hj ⊢) hl
      rw [volume, sum_congr rfl (fun j _ => ite_eq_left (all j)), sum_parts, mul_assoc]
      simp [hl]
    · have hh : ∑ k : p.Layer, (if d i (mid k) then p.q * p.a i else 0) =
          p.q * ∑ k : p.Layer, if d i (mid k) then p.a i else 0 := by
        simp [mul_sum, mul_ite]
      rw [volume, Fintype.sum_option, Fintype.sum_option]
      change ((if d i none then p.a i else 0) +
        ((if d i last then (p.q - 1) * p.a i else 0) +
        ∑ k : p.Layer, if d i (mid k) then p.q * p.a i else 0)) % p.q = _
      rw [hh, ite_eq_right hl, zero_add, Nat.add_mul_mod_self_left]
      by_cases hn : d i none <;> simp [hn, hl, h.1 i]
  have hm : p.early % p.q = p.x.length := by
    rw [early, Nat.add_mul_mod_self_left, ← sum_a, sum_mod_eq p.a p.q,
      sum_congr rfl (fun i _ => h.1 i), sum_const, card_univ, smul_eq_mul, mul_one]
    simp [Item, Nat.mod_eq_of_lt (show p.x.length < p.q by unfold q; omega)]
  have heq := congrArg (· % p.q) he
  rw [hm, sum_mod_eq, sum_congr rfl (fun i _ => residue i), ← sum_filter, sum_const, smul_eq_mul,
    mul_one] at heq
  let G := univ.filter fun i => d i none ∧ ¬d i last
  have hn : G.card ≤ p.x.length := by simpa [Item] using card_le_univ G
  have hg : G.card = p.x.length := by
    change G.card % p.q = _ at heq
    rw [Nat.mod_eq_of_lt (show G.card < p.q by unfold q; omega)] at heq
    exact heq
  have hu : G = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [Item, hg])
  intro i
  exact (mem_filter.mp (show i ∈ G from hu.symm ▸ mem_univ i)).2

private def leftOf (p : Data) (t : p.Item → ℕ) (i : p.Item) (j : p.Part) :=
  decide (p.col j ≤ t i)

private def L (p : Data) (t : p.Item → ℕ) := p.volume (p.leftOf t)
private def R (p : Data) (t : p.Item → ℕ) := p.volume fun i j => !(p.leftOf t i j)

private theorem L_eq {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r) (i : p.Item) :
    p.L t i = p.a i + p.q * ∑ k : p.Layer, if k.val < t i then p.a i else 0 := by
  rw [L, volume, Fintype.sum_option, Fintype.sum_option]
  simp only [leftOf, col, size, decide_eq_true_eq, Nat.zero_le, ↓reduceIte,
    not_le_of_gt (Nat.lt_succ_of_le (ht i)), zero_add, Nat.succ_le_iff, mul_sum, mul_ite, mul_zero]

private theorem R_eq {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r) (i : p.Item) :
    p.R t i = (p.q - 1) * p.a i + p.q * ∑ k : p.Layer, if k.val < t i then 0 else p.a i := by
  rw [R, volume, Fintype.sum_option, Fintype.sum_option]
  simp only [leftOf, col, size, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.zero_le, not_true_eq_false, ↓reduceIte, not_le_of_gt (Nat.lt_succ_of_le (ht i)),
    not_false_eq_true, zero_add, Nat.succ_le_iff, mul_sum, mul_ite, mul_zero, ite_not]

private theorem sum_L {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r) :
    ∑ i, p.L t i = p.total + p.q * ∑ k : p.Layer, p.load t k := by
  rw [sum_congr rfl (fun i _ => L_eq ht i), sum_add_distrib, sum_a, ← mul_sum, sum_comm]
  rfl

private def cut (p : Data) (s : p.Idx → ℕ) (t : p.Item → ℕ) : Prop :=
  ∀ i j, (p.leftOf t i j → p.endAt s (tag i j) ≤ 2 * p.early) ∧
    (¬p.leftOf t i j → 2 * p.lenA ≤ s (tag i j))

private theorem get_cut {p : Data} (h : p.Good) {s : p.Idx → ℕ} (hf : p.fits s)
    (hb : p.before s) (hd : p.depth s) (ha : p.anchored s) :
    p.single s ∧ ∃ t, (∀ i, t i ≤ p.r) ∧ p.cut s t ∧
      (∑ k : p.Layer, p.load t k) = ∑ k : p.Layer, p.y k := by
  obtain ⟨hs,hw⟩ := window_property h hf hd ha
  let d (i : p.Item) (j : p.Part) := decide (p.endAt s (tag i j) ≤ 2 * p.early)
  have mono (i : p.Item) (j k : p.Part) (hjk : p.col j < p.col k) (hk : d i k) : d i j := by
    have hj : p.endAt s (tag i j) ≤ s (tag i k) := hb i j k hjk
    exact decide_eq_true (hj.trans ((Nat.le_add_right _ _).trans (of_decide_eq_true hk)))
  have he : 2 * ∑ i, p.volume d i ≤ 2 * p.early := by
    exact capacity hs d 0 (2 * p.early) fun i j hij => ⟨Nat.zero_le _, of_decide_eq_true hij⟩
  have hl := capacity hs (fun i j => !(d i j)) (2 * p.lenA) p.T fun i j hij =>
    ⟨(hw i j).resolve_left (by simpa [d] using hij), hf _⟩
  have eq : ∑ i, p.volume d i = p.early := by
    have := volumes_add h d
    unfold lenA T at hl
    omega
  have hsp := all_split h d mono eq
  let A (i : p.Item) := univ.filter fun j => d i j
  have hA (i : p.Item) : (A i).Nonempty := ⟨none, mem_filter.mpr ⟨mem_univ _, (hsp i).1⟩⟩
  choose f hmem hmax using fun i => exists_max_image (A i) p.col (hA i)
  let t (i : p.Item) := p.col (f i)
  have ht (i : p.Item) : t i ≤ p.r := by
    have hn : f i ≠ last := fun h' => (hsp i).2 (h' ▸ (mem_filter.mp (hmem i)).2)
    unfold t
    rcases hj : f i with _ | (_ | k) <;> simp [col,last,hj] at hn ⊢
  have deq : d = p.leftOf t := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [leftOf, decide_eq_true_eq (p := p.col j ≤ t i)]
    refine ⟨fun h' => hmax i j (mem_filter.mpr ⟨mem_univ _, h'⟩), fun h' => ?_⟩
    have hj := (mem_filter.mp (hmem i)).2
    rcases lt_or_eq_of_le h' with hlt | heq
    · exact mono i j (f i) hlt hj
    · exact (p.col_inj heq).symm ▸ hj
  refine ⟨hs, t, ht, fun i j => ?_, ?_⟩
  · rw [← deq]
    exact ⟨fun h' => of_decide_eq_true h', fun h' =>
      (hw i j).resolve_left fun h'' => h' (decide_eq_true h'')⟩
  · rw [deq] at eq
    change ∑ i, p.L t i = p.early at eq
    rw [sum_L ht, early, ← sum_y, Nat.add_left_cancel_iff] at eq
    exact Nat.eq_of_mul_eq_mul_left (by have := p.q_ge; omega) eq

/-! ### The weighted span lower bound -/

-- In either window order the items outwards from the long overlap. Counting
-- weighted pairs in this order gives a term for every pair and a diagonal term.
private def cumulative {ι : Type} [Fintype ι] (f w : ι → ℕ) (i : ι) :=
  ∑ j, if f j ≤ f i then w j else 0

private theorem ordered_pairs {ι : Type} [Fintype ι] (f w : ι → ℕ) (hf : Function.Injective f) :
    (∑ i, w i * (2 * cumulative f w i)) = (∑ i, w i) * (∑ i, w i) + ∑ i, w i * w i := by
  classical
  let D (i j : ι) := if f j ≤ f i then w i * w j else 0
  have hpair (i j : ι) : D i j + D j i = w i * w j + (if j = i then w i * w i else 0) := by
    unfold D
    rcases lt_trichotomy (f j) (f i) with h | h | h
    · simp [h.le, not_le.mpr h, show j ≠ i from fun h' => h.ne (by rw [h'])]
    · rw [hf h]; simp
    · simp [h.le, not_le.mpr h, show j ≠ i from fun h' => h.ne (by rw [h']), mul_comm]
  have hh := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => hpair i j
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum, ← sum_mul] at hh
  rw [sum_comm (f := fun i j => D j i)] at hh
  calc
    _ = 2 * ∑ i, ∑ j, D i j := by
      simp only [cumulative, D, mul_sum, mul_ite, mul_zero]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_left_comm]
    _ = _ := by rw [two_mul]; exact hh

private def cumCost {ι : Type} [Fintype ι] (f a w : ι → ℕ) :=
  ∑ i, a i * (2 * cumulative f w i)

private theorem sum_layers {ι κ : Type} [Fintype ι] [Fintype κ]
    (f a : ι → ℕ) (w : κ → ι → ℕ) (m q : ℕ) :
    cumCost f a (fun i => m * a i + q * ∑ k, w k i) =
      m * cumCost f a a + q * ∑ k, cumCost f a (w k) := by
  have e (i : ι) : cumulative f (fun i => m * a i + q * ∑ k, w k i) i =
      m * cumulative f a i + q * ∑ k, cumulative f (w k) i := by
    unfold cumulative
    rw [sum_comm (f := fun k j => if f j ≤ f i then w k j else 0),
      mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : f j ≤ f i <;> simp [hj]
  unfold cumCost
  rw [sum_comm (f := fun k i => a i * (2 * cumulative f (w k) i)),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [e, ← mul_sum, ← mul_sum]
  ring

private def hi (p : Data) (t : p.Item → ℕ) (k : p.Layer) (i : p.Item) :=
  if k.val < t i then p.a i else 0
private def lo (p : Data) (t : p.Item → ℕ) (k : p.Layer) (i : p.Item) :=
  if k.val < t i then 0 else p.a i

private theorem hi_lo (p : Data) (t : p.Item → ℕ) (k : p.Layer) (i : p.Item) :
    p.hi t k i + p.lo t k i = p.a i := by unfold hi lo; split <;> simp

private theorem lo_sum (p : Data) (t : p.Item → ℕ) (k : p.Layer) :
    ∑ i, p.lo t k i = p.total - p.load t k := by
  have he := sum_congr (s₁ := univ) rfl fun i _ => p.hi_lo t k i
  rw [sum_add_distrib, sum_a] at he
  rw [← he, show p.load t k = ∑ i, p.hi t k i from rfl, Nat.add_sub_cancel_left]

private def excess (p : Data) (t f g : p.Item → ℕ) (k : p.Layer) :=
  cumCost f (p.lo t k) (p.hi t k) + cumCost g (p.hi t k) (p.lo t k)

private def idealSpan (p : Data) (t : p.Item → ℕ) :=
  p.fixedCost + p.q * ∑ k : p.Layer,
    (p.load t k * p.load t k + (p.total - p.load t k) * (p.total - p.load t k))

private theorem layer_pair (p : Data) (t f g : p.Item → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) (k : p.Layer) :
    cumCost f p.a (p.hi t k) + cumCost g p.a (p.lo t k) =
      (p.load t k * p.load t k + (p.total - p.load t k) * (p.total - p.load t k)) +
        p.sq + p.excess t f g k := by
  have hh : cumCost f p.a (p.hi t k) = cumCost f (p.hi t k) (p.hi t k) +
      cumCost f (p.lo t k) (p.hi t k) := by
    unfold cumCost
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← add_mul, hi_lo]
  have hl : cumCost g p.a (p.lo t k) = cumCost g (p.hi t k) (p.lo t k) +
      cumCost g (p.lo t k) (p.lo t k) := by
    unfold cumCost
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← add_mul, hi_lo]
  have hs : ∑ i, p.hi t k i * p.hi t k i + ∑ i, p.lo t k i * p.lo t k i = p.sq := by
    rw [← sum_add_distrib, ← sum_sq]
    exact sum_congr rfl fun i _ => by unfold hi lo; split <;> simp
  rw [hh, hl, excess]
  unfold cumCost
  rw [ordered_pairs f _ hf, ordered_pairs g _ hg, lo_sum,
    show (∑ i, p.hi t k i) = p.load t k from rfl]
  omega

private theorem count_span {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r)
    (f g : p.Item → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) :
    cumCost f p.a (p.L t) + cumCost g p.a (p.R t) + 2 * p.gap * p.total =
      p.idealSpan t + 2 * p.sq + p.q * ∑ k, p.excess t f g k := by
  have h₁ : p.L t = fun i => 1 * p.a i + p.q * ∑ k, p.hi t k i := by
    funext i
    rw [one_mul]
    exact L_eq ht i
  have h₂ : p.R t = fun i => (p.q - 1) * p.a i + p.q * ∑ k, p.lo t k i :=
    funext (R_eq ht)
  have h₃ : cumCost f p.a p.a = p.total * p.total + p.sq := by
    unfold cumCost; rw [ordered_pairs _ _ hf, sum_a, sum_sq]
  have h₄ : cumCost g p.a p.a = p.total * p.total + p.sq := by
    unfold cumCost; rw [ordered_pairs _ _ hg, sum_a, sum_sq]
  have h₅ := sum_congr (s₁ := univ) rfl fun k _ => p.layer_pair t f g hf hg k
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    show Fintype.card p.Layer = p.r by simp [Layer]] at h₅
  have hq := p.q_ge
  have h₆ : p.q * (p.r + 1) - 2 + 2 = p.q * (p.r + 1) := by
    apply Nat.sub_add_cancel; nlinarith
  rw [h₁, h₂, sum_layers, sum_layers, h₃, h₄, idealSpan, fixedCost]
  have eq (v : ℕ) : v + (p.q - 1) * v = p.q * v := by
    rw [← one_add_mul, show 1 + (p.q - 1) = p.q by omega]
  nlinarith only [eq (p.total * p.total + p.sq), congrArg (p.q * ·) h₅,
    congrArg (· * p.sq) h₆]

private def widthL (p : Data) (s : p.Idx → ℕ) (i : p.Item) := 2 * p.early - s (tag i none)
private def widthR (p : Data) (s : p.Idx → ℕ) (i : p.Item) :=
  p.endAt s (tag i last) - 2 * p.lenA

private theorem span_eq {p : Data} {s : p.Idx → ℕ} {t : p.Item → ℕ}
    (ht : ∀ i, t i ≤ p.r) (hc : p.cut s t) :
    p.span s + 2 * p.sq = (∑ i, p.a i * p.widthL s i) + (∑ i, p.a i * p.widthR s i) +
      2 * p.gap * p.total := by
  rw [span, ← p.sum_sq, ← p.sum_a, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h₁ := (hc i none).1 (by simp [leftOf,col])
  have h₂ := (hc i last).2 (by simp [leftOf,col,ht i])
  have he : (p.endAt s (tag i last) - p.endAt s (tag i none)) + 2 * p.a i =
      p.widthL s i + p.widthR s i + 2 * p.gap := by
    change s (tag i none) + 2 * p.a i ≤ _ at h₁
    have hx : p.endAt s (tag i none) = s (tag i none) + 2 * p.a i := rfl
    have hy : s (tag i last) ≤ p.endAt s (tag i last) := Nat.le_add_right _ _
    unfold widthL widthR
    unfold lenA at h₂ ⊢
    omega
  nlinarith only [congrArg (p.a i * ·) he]

private theorem actual_span {p : Data} (h : p.Good) {s : p.Idx → ℕ} {t : p.Item → ℕ}
    (ht : ∀ i, t i ≤ p.r) (hc : p.cut s t) (hs : p.single s) (hb : p.before s) :
    p.idealSpan t ≤ p.span s := by
  have hL (i : p.Item) : s (tag i none) + 2 * p.a i ≤ 2 * p.early :=
    (hc i none).1 (by simp [leftOf,col])
  have hR (i : p.Item) : 2 * p.lenA ≤ s (tag i last) :=
    (hc i last).2 (by simp [leftOf,col,ht i])
  have eq (i j : p.Item) (b : p.Part) (hh : s (tag i b) = s (tag j b)) : i = j := by
    have active₁ (u : p.Item) : p.active s (tag u b) (s (tag u b)) := by
      have := length_pos h (tag u b)
      exact ⟨le_rfl,by omega⟩
    exact (Prod.mk.inj (hs i b j b _ (active₁ i) (hh.symm ▸ active₁ j))).1
  have hfi : Function.Injective (p.widthL s) := by
    intro i j hij
    apply eq i j none
    unfold widthL at hij
    have := hL i
    have := hL j
    omega
  have hgi : Function.Injective (p.widthR s) := by
    intro i j hij
    have hi := hR i
    have hj := hR j
    unfold widthR endAt at hij
    have h₁ := length_pos h (tag i last)
    have h₂ := length_pos h (tag j last)
    have ha (u : p.Item) : p.active s (tag u last) (p.endAt s (tag u last) - 1) := by
      have := length_pos h (tag u last)
      unfold active endAt
      omega
    have he : p.endAt s (tag i last) = p.endAt s (tag j last) := by unfold endAt; omega
    exact (Prod.mk.inj (hs i last j last _ (ha i) (by rw [he]; exact ha j))).1
  have hleft : cumCost (p.widthL s) p.a (p.L t) ≤ ∑ i, p.a i * p.widthL s i := by
    refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    let d (j : p.Item) (k : p.Part) :=
      if p.widthL s j ≤ p.widthL s i then p.leftOf t j k else false
    have he (j : p.Item) : p.volume d j =
        if p.widthL s j ≤ p.widthL s i then p.L t j else 0 := by
      by_cases hj : p.widthL s j ≤ p.widthL s i <;> simp [d,hj,L,volume]
    unfold cumulative widthL
    change 2 * (∑ j, if p.widthL s j ≤ p.widthL s i then p.L t j else 0) ≤ _
    rw [← sum_congr rfl (fun j _ => he j)]
    apply capacity hs d (s (tag i none)) (2 * p.early)
    intro j k hjk
    by_cases hji : p.widthL s j ≤ p.widthL s i
    · have hk : p.leftOf t j k := by simpa [d,hji] using hjk
      refine ⟨?_, (hc j k).1 hk⟩
      have hle : s (tag i none) ≤ s (tag j none) := by
        unfold widthL at hji
        have := hL i
        have := hL j
        omega
      by_cases heq : p.col k = 0
      · rw [show k = none from p.col_inj heq]; exact hle
      exact hle.trans ((Nat.le_add_right _ _).trans (hb j none k (by rw [col]; omega)))
    · simp [d,hji] at hjk
  have hright : cumCost (p.widthR s) p.a (p.R t) ≤ ∑ i, p.a i * p.widthR s i := by
    refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    let d (j : p.Item) (k : p.Part) :=
      if p.widthR s j ≤ p.widthR s i then !(p.leftOf t j k) else false
    have he (j : p.Item) : p.volume d j =
        if p.widthR s j ≤ p.widthR s i then p.R t j else 0 := by
      by_cases hj : p.widthR s j ≤ p.widthR s i <;> simp [d,hj,R,volume]
    unfold cumulative
    rw [← sum_congr rfl (fun j _ => he j)]
    apply capacity hs d (2 * p.lenA) (p.endAt s (tag i last))
    intro j k hjk
    by_cases hji : p.widthR s j ≤ p.widthR s i
    · have hk : ¬p.leftOf t j k := by simpa [d,hji] using hjk
      refine ⟨(hc j k).2 hk, ?_⟩
      have hle : p.endAt s (tag j last) ≤ p.endAt s (tag i last) := by
        unfold widthR at hji
        have hi := (hR i).trans (Nat.le_add_right _ (2 * p.length (tag i last)))
        have hj := (hR j).trans (Nat.le_add_right _ (2 * p.length (tag j last)))
        unfold endAt at hji ⊢
        omega
      by_cases heq : k = last
      · rw [heq]; exact hle
      have hl : p.col k < p.col last := by
        rcases k with _ | (_ | u) <;> simp [last,col] at heq ⊢
      exact (hb j k last hl).trans ((Nat.le_add_right _ _).trans hle)
    · simp [d,hji] at hjk
  have := count_span ht _ _ hfi hgi
  have := span_eq ht hc
  omega

private def bill (p : Data) (t : p.Item → ℕ) :=
  p.q * ∑ k : p.Layer, 4 * p.y k * (p.total - p.load t k)

private theorem adjust_bounds {p : Data} {s : p.Idx → ℕ} {t : p.Item → ℕ}
    (hf : p.fits s) (hc : p.cut s t) :
    2 * p.gap * p.bill t ≤ p.adjust s ∧ p.adjust s ≤ 2 * p.gap * p.bill t + p.error := by
  let A (i : p.Item) (k : p.Layer) := 4 * p.q * p.a i * p.y k
  let B (i : p.Item) (k : p.Layer) := if k.val < t i then 0 else A i k
  let D := 2 * (p.early + p.late)
  have eb : p.bill t = ∑ i, ∑ k, B i k := by
    rw [bill, mul_sum, sum_comm (f := B)]
    refine sum_congr rfl fun k _ => ?_
    rw [← p.lo_sum t k, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold B A lo
    split <;> ring
  have ea : p.error = ∑ i, ∑ k, A i k * D := by
    unfold error A D
    simp only [← sum_mul, ← mul_sum, sum_y, sum_a]
  have point (i : p.Item) (k : p.Layer) :
      2 * p.gap * B i k ≤ A i k * p.endAt s (tag i (mid k)) ∧
      A i k * p.endAt s (tag i (mid k)) ≤ 2 * p.gap * B i k + A i k * D := by
    unfold B
    split_ifs with hk
    · have he := (hc i (mid k)).1 (by simp [leftOf,col,hk])
      simp only [mul_zero, zero_le, true_and, zero_add]
      exact Nat.mul_le_mul_left _ (he.trans (by unfold D; omega))
    · have he := (hc i (mid k)).2 (by simp [leftOf,col,hk])
      have ht : p.endAt s (tag i (mid k)) ≤ p.T := hf _
      rw [mul_comm (2 * p.gap) (A i k), ← mul_add]
      refine ⟨Nat.mul_le_mul_left _ ?_, Nat.mul_le_mul_left _ (ht.trans ?_)⟩
      · unfold endAt
        unfold lenA at he
        omega
      · unfold T D; omega
  rw [eb, ea, adjust]
  simp only [mul_sum, ← sum_add_distrib]
  exact ⟨sum_le_sum fun i _ => sum_le_sum fun k _ => (point i k).1,
    sum_le_sum fun i _ => sum_le_sum fun k _ => (point i k).2⟩

private theorem ideal_bill (p : Data) (t : p.Item → ℕ) :
    p.idealSpan t + p.bill t = p.fixedCost +
      p.q * ∑ k : p.Layer, levelCost p.total (p.y k) (p.load t k) := by
  rw [idealSpan, bill, add_assoc, ← mul_add, ← sum_add_distrib]
  rfl

private theorem target_level (p : Data) : p.goalCost = p.fixedCost +
    p.q * ∑ k : p.Layer, levelCost p.total (p.y k) (p.y k) := by
  rw [goalCost, p.sum_layer (fun y => levelCost p.total y y)]

private theorem level_strict {A y c : ℕ} (hc : c ≤ A) (hy : y ≤ A) (hne : c ≠ y) :
    levelCost A y y + 2 * A * y < levelCost A y c + 2 * A * c := by
  unfold levelCost
  have h₁ := Nat.sub_add_cancel hc
  have h₂ := Nat.sub_add_cancel hy
  have e : y * y + c * c > 2 * y * c := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  nlinarith only [e, congrArg (fun v => v * v) h₁, congrArg (fun v => v * v) h₂,
    congrArg (c * ·) h₁, congrArg (y * ·) h₁, congrArg (y * ·) h₂]

private theorem loads_equal {p : Data} (h : p.Good) {t : p.Item → ℕ}
    (he : (∑ k : p.Layer, p.load t k) = ∑ k : p.Layer, p.y k)
    (hle : p.idealSpan t + p.bill t ≤ p.goalCost) : ∀ k : p.Layer, p.load t k = p.y k := by
  rw [ideal_bill, target_level, Nat.add_le_add_iff_left] at hle
  have hh := Nat.le_of_mul_le_mul_left hle (by have := p.q_ge; omega)
  by_contra! hn
  obtain ⟨k,hk⟩ := hn
  let v (i : p.Layer) (c : ℕ) := levelCost p.total (p.y i) c + 2 * p.total * c
  have st (i : p.Layer) (hi : p.load t i ≠ p.y i) : v i (p.y i) < v i (p.load t i) :=
    level_strict (p.load_le t i) (y_le h i) hi
  have hs : (∑ i, v i (p.y i)) < ∑ i, v i (p.load t i) := by
    refine sum_lt_sum (fun i _ => ?_) ⟨k,mem_univ _, st _ hk⟩
    by_cases hi : p.load t i = p.y i
    · rw [hi]
    exact (st i hi).le
  simp only [v, sum_add_distrib, ← mul_sum, he] at hs
  omega

/-! ### Constructing an optimal placement -/

private theorem cumulative_bounds {ι : Type} [Fintype ι] (f w : ι → ℕ) (i : ι) :
    w i ≤ cumulative f w i ∧ cumulative f w i ≤ ∑ j, w j := by
  rw [cumulative, ← sum_filter]
  exact ⟨single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (by simp),
    sum_le_sum_of_subset (filter_subset _ _)⟩

private theorem cumulative_step {ι : Type} [Fintype ι] {f : ι → ℕ} (w : ι → ℕ)
    {i j : ι} (h : f i < f j) : cumulative f w i + w j ≤ cumulative f w j := by
  classical
  rw [cumulative, cumulative, ← sum_filter, ← sum_filter, add_comm,
    ← sum_insert (by simp [not_le.mpr h])]
  apply sum_le_sum_of_subset
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · simp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h.le⟩

private def key (p : Data) (v : p.Item → ℕ) (i : p.Item) := v i * p.q + i.val

private theorem key_le {p : Data} {v : p.Item → ℕ} {i j : p.Item}
    (hle : p.key v i ≤ p.key v j) : v i ≤ v j := by
  by_contra! hn
  have he := Nat.mul_le_mul_right p.q (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul] at he
  have hq : j.val < p.q := by unfold q; omega
  unfold key at hle
  omega

private theorem key_injective (p : Data) (v : p.Item → ℕ) : Function.Injective (p.key v) := by
  intro i j hij
  have h := le_antisymm (key_le hij.le) (key_le hij.ge)
  unfold key at hij
  rw [h] at hij
  exact Fin.ext (Nat.add_left_cancel hij)

private theorem excess_zero {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r) (k : p.Layer) :
    p.excess t (p.key t) (p.key (fun i => p.r - t i)) k = 0 := by
  rw [excess, cumCost, cumCost]
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · refine sum_eq_zero fun i _ => ?_
    by_cases hi : k.val < t i
    · simp [lo,hi]
    have hz : cumulative (p.key t) (p.hi t k) i = 0 := by
      refine sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · exact ite_eq_right (not_lt.mpr ((key_le hj).trans (not_lt.mp hi)))
      · rfl
    rw [hz]; simp
  · refine sum_eq_zero fun i _ => ?_
    by_cases hi : k.val < t i
    · have hz : cumulative (p.key (fun u => p.r - t u)) (p.lo t k) i = 0 := by
        refine sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · have hh : p.r - t j ≤ p.r - t i := key_le hj
          have := ht i
          exact ite_eq_left (show k.val < t j by omega)
        · rfl
      rw [hz]; simp
    · simp [Data.hi,hi]

-- Contributions of a chain to the selected window; `true` means the early window.
private def piece (p : Data) (t : p.Item → ℕ) (v : Bool) (i : p.Item) (j : p.Part) :=
  if p.leftOf t i j = v then p.size (p.a i) j else 0
private def vol (p : Data) (t : p.Item → ℕ) (v : Bool) := if v then p.L t else p.R t
private def limit (p : Data) (v : Bool) := if v then p.early else p.late
private def start (p : Data) (t f g : p.Item → ℕ) (v : Bool) (i : p.Item) :=
  if v then p.early - cumulative f (p.L t) i
  else p.lenA + (cumulative g (p.R t) i - p.R t i)

private theorem piece_sum (p : Data) (t : p.Item → ℕ) (v : Bool) (i : p.Item) :
    ∑ j, p.piece t v i j = p.vol t v i := by
  cases v <;> simp [vol, piece, L, R, volume]

private def place (p : Data) (t f g : p.Item → ℕ) : p.Idx → ℕ
  | none => 0
  | some none => 2 * p.early
  | some (some (i,j)) =>
    let v := p.leftOf t i j
    2 * (p.start t f g v i + (cumulative p.col (p.piece t v i) j - p.size (p.a i) j))

private theorem place_at {p : Data} (t f g : p.Item → ℕ) (i : p.Item) (j : p.Part) (v : Bool)
    (hv : p.leftOf t i j = v) :
    2 * p.start t f g v i ≤ p.place t f g (tag i j) ∧
    p.endAt (p.place t f g) (tag i j) =
      2 * (p.start t f g v i + cumulative p.col (p.piece t v i) j) ∧
    p.endAt (p.place t f g) (tag i j) ≤ 2 * (p.start t f g v i + p.vol t v i) := by
  obtain ⟨h₁,h₂⟩ := cumulative_bounds p.col (p.piece t v i) j
  rw [piece_sum] at h₂
  rw [show p.piece t v i j = p.size (p.a i) j by simp [piece,hv]] at h₁
  simp only [endAt, length, place, hv]
  omega

private theorem start_bounds {p : Data} {t : p.Item → ℕ}
    (hL : ∑ i, p.L t i = p.early) (hR : ∑ i, p.R t i = p.late)
    (f g : p.Item → ℕ) (i : p.Item) :
    p.start t f g true i + p.L t i ≤ p.early ∧
    p.lenA ≤ p.start t f g false i ∧ p.start t f g false i + p.R t i ≤ p.lenA + p.late := by
  have he := cumulative_bounds f (p.L t) i
  have hl := cumulative_bounds g (p.R t) i
  simp only [start, ↓reduceIte, Bool.false_eq_true]
  omega

private theorem placed {p : Data} {t : p.Item → ℕ}
    (hL : ∑ i, p.L t i = p.early) (hR : ∑ i, p.R t i = p.late)
    (f g : p.Item → ℕ) :
    p.fits (p.place t f g) ∧ p.cut (p.place t f g) t ∧ p.before (p.place t f g) := by
  let s := p.place t f g
  have hA : 2 * p.early ≤ 2 * p.lenA := by rw [lenA]; omega
  have hT : p.T = 2 * (p.lenA + p.late) := rfl
  have hc : p.cut s t := by
    intro i j
    obtain ⟨h₁,h₂,_⟩ := start_bounds hL hR f g i
    constructor
    · intro hj
      exact (place_at t f g i j true hj).2.2.trans (Nat.mul_le_mul_left 2 h₁)
    · intro hj
      exact (Nat.mul_le_mul_left 2 h₂).trans
        (place_at t f g i j false (Bool.eq_false_iff.mpr hj)).1
  refine ⟨?_,hc,?_⟩
  · rintro (_ | (_ | ⟨i,j⟩))
    · change 0 + 2 * p.lenA ≤ p.T
      omega
    · change 2 * p.early + 2 * p.lenB ≤ p.T
      rw [T,lenB]; omega
    · change p.endAt s (tag i j) ≤ p.T
      by_cases hj : p.leftOf t i j
      · exact ((hc i j).1 hj).trans (by omega)
      rw [hT]
      exact (place_at t f g i j false (Bool.eq_false_iff.mpr hj)).2.2.trans
        (Nat.mul_le_mul_left 2 (start_bounds hL hR f g i).2.2)
  · intro i j k hlt
    change p.endAt (p.place t f g) (tag i j) ≤ p.place t f g (tag i k)
    by_cases hsame : p.leftOf t i j = p.leftOf t i k
    · have he := cumulative_step (p.piece t (p.leftOf t i k) i) hlt
      rw [show p.piece t (p.leftOf t i k) i k = p.size (p.a i) k by simp [piece]] at he
      rw [(place_at t f g i j _ hsame).2.1]
      simp only [place]
      omega
    · have hm : p.leftOf t i j ∧ ¬p.leftOf t i k := by
        simp only [leftOf, decide_eq_decide, decide_eq_true_eq] at hsame ⊢
        omega
      exact ((hc i j).1 hm.1).trans (hA.trans ((hc i k).2 hm.2))

private theorem start_separate {p : Data} {t f g : p.Item → ℕ}
    (hL : ∑ i, p.L t i = p.early) (hf : Function.Injective f) (hg : Function.Injective g)
    (v : Bool) (i j : p.Item) (hne : i ≠ j) :
    p.start t f g v i + p.vol t v i ≤ p.start t f g v j ∨
    p.start t f g v j + p.vol t v j ≤ p.start t f g v i := by
  have hi := cumulative_bounds f (p.L t) i
  have hj := cumulative_bounds f (p.L t) j
  simp only [start, vol]
  cases v
  · have hi' := cumulative_bounds g (p.R t) i
    have hj' := cumulative_bounds g (p.R t) j
    rcases lt_or_gt_of_ne (hg.ne hne) with hl | hl <;>
      have := cumulative_step (p.R t) hl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · rcases lt_or_gt_of_ne (hf.ne hne) with hl | hl <;>
      have := cumulative_step (p.L t) hl <;> simp only [↓reduceIte] <;> omega

private def lane (p : Data) (t : p.Item → ℕ) : p.Idx → Bool
  | none => false
  | some none => true
  | some (some (i,j)) => p.leftOf t i j

private theorem placed_lanes {p : Data} {t f g : p.Item → ℕ}
    (hL : ∑ i, p.L t i = p.early) (hf : Function.Injective f) (hg : Function.Injective g)
    (hc : p.cut (p.place t f g) t) (hb : p.before (p.place t f g)) : p.lanes (p.place t f g) := by
  let s := p.place t f g
  have sep (i : p.Item) (j : p.Part) (u : p.Item) (k : p.Part)
      (hne : tag i j ≠ tag u k) (he : p.leftOf t i j = p.leftOf t u k) :
      p.endAt s (tag i j) ≤ s (tag u k) ∨ p.endAt s (tag u k) ≤ s (tag i j) := by
    by_cases hi : i = u
    · subst u
      have h : p.col j ≠ p.col k := fun hx => hne (by rw [p.col_inj hx])
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl (hb i j k h')
      · exact Or.inr (hb i k j h')
    obtain ⟨hj,_,hj'⟩ := place_at t f g i j _ he
    obtain ⟨hk,_,hk'⟩ := place_at t f g u k _ rfl
    rcases start_separate hL hf hg (p.leftOf t u k) i u hi with h | h
    · exact Or.inl (hj'.trans ((Nat.mul_le_mul_left _ h).trans hk))
    · exact Or.inr (hk'.trans ((Nat.mul_le_mul_left _ h).trans hj))
  have dis (b c : p.Idx) (hne : b ≠ c) (he : p.lane t b = p.lane t c) :
      p.endAt s b ≤ s c ∨ p.endAt s c ≤ s b := by
    rcases b with _ | (_ | ⟨i,j⟩) <;> rcases c with _ | (_ | ⟨u,k⟩)
    · exact (hne rfl).elim
    · exact (Bool.false_ne_true he).elim
    · left
      change 0 + 2 * p.lenA ≤ _
      rw [zero_add]
      exact (hc u k).2 (fun hk => Bool.false_ne_true (he.trans hk))
    · exact (Bool.false_ne_true he.symm).elim
    · exact (hne rfl).elim
    · exact Or.inr ((hc u k).1 he.symm)
    · right
      change 0 + 2 * p.lenA ≤ _
      rw [zero_add]
      exact (hc i j).2 (fun hj => Bool.false_ne_true (he.symm.trans hj))
    · exact Or.inl ((hc i j).1 he)
    · exact sep i j u k hne he
  refine ⟨p.lane t, ?_, fun b c u hne he h₁ h₂ => ?_⟩
  · rintro (_ | (_ | ⟨i,j⟩)) <;> simp [place]
  · have := dis b c hne he
    change p.active s b u at h₁
    change p.active s c u at h₂
    unfold endAt at this
    unfold active at h₁ h₂
    omega

private theorem placed_widths {p : Data} {t : p.Item → ℕ} (ht : ∀ i, t i ≤ p.r)
    (hL : ∑ i, p.L t i = p.early) (f g : p.Item → ℕ) (i : p.Item) :
    p.widthL (p.place t f g) i = 2 * cumulative f (p.L t) i ∧
    p.widthR (p.place t f g) i = 2 * cumulative g (p.R t) i := by
  have hfirst : p.leftOf t i none = true := by simp [leftOf,col]
  have hlast : p.leftOf t i last = false := by simp [leftOf,col,ht i]
  have h₁ : cumulative p.col (p.piece t true i) none = p.a i := by
    rw [cumulative, sum_eq_single none]
    · simp [piece, hfirst, size]
    · intro j _ hj
      have hne : p.col j ≠ p.col none := p.col_inj.ne hj
      exact ite_eq_right (by rw [col] at hne ⊢; omega)
    · simp
  have h₂ : cumulative p.col (p.piece t false i) last = p.R t i := by
    have hall (j : p.Part) : p.col j ≤ p.col last := by
      rcases j with _ | (_ | k) <;> simp [col]
    rw [cumulative, sum_congr rfl (fun j _ => ite_eq_left (hall j)), piece_sum]
    rfl
  constructor
  · have := cumulative_bounds f (p.L t) i
    simp only [widthL, place, hfirst, h₁, size, start, ↓reduceIte]
    omega
  · have := cumulative_bounds g (p.R t) i
    rw [widthR, (place_at t f g i last false hlast).2.1, h₂]
    simp only [start, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem arrange (p : Data) (h : p.Good) (hbal : p.balanced) :
    ∃ s, p.fits s ∧ p.before s ∧ p.lanes s ∧ p.anchored s ∧ p.score s ≤ p.budget := by
  obtain ⟨t,ht,hy⟩ := hbal
  let f := p.key t
  let g := p.key (fun i => p.r - t i)
  let s := p.place t f g
  have hf : Function.Injective f := p.key_injective _
  have hg : Function.Injective g := p.key_injective _
  have hL : ∑ i, p.L t i = p.early := by
    rw [sum_L ht, sum_congr rfl (fun k _ => hy k), sum_y, early]
  have hR : ∑ i, p.R t i = p.late := by
    have h' := volumes_add h (p.leftOf t)
    change (∑ i, p.L t i) + (∑ i, p.R t i) = _ at h'
    omega
  obtain ⟨hfit,hc,hb⟩ := placed hL hR f g
  refine ⟨s,hfit,hb,placed_lanes hL hf hg hc hb,⟨rfl,rfl⟩,?_⟩
  have he : p.span s = p.idealSpan t := by
    have hh := count_span ht f g hf hg
    have h₁ (i : p.Item) : p.widthL s i = 2 * cumulative f (p.L t) i :=
      (placed_widths ht hL f g i).1
    have h₂ (i : p.Item) : p.widthR s i = 2 * cumulative g (p.R t) i :=
      (placed_widths ht hL f g i).2
    have hz : (∑ k, p.excess t f g k) = 0 := sum_eq_zero fun k _ => excess_zero ht k
    rw [hz, mul_zero, add_zero] at hh
    have he' := span_eq ht hc
    change p.span s + 2 * p.sq = (∑ i, p.a i * p.widthL s i) +
      (∑ i, p.a i * p.widthR s i) + 2 * p.gap * p.total at he'
    simp only [h₁,h₂] at he'
    exact Nat.add_right_cancel (he'.trans hh)
  have hgoal : p.goalCost = p.idealSpan t + p.bill t := by
    rw [target_level, ideal_bill]
    simp only [hy]
  rw [score, he, budget, hgoal, mul_add, add_assoc]
  exact Nat.add_le_add_left (adjust_bounds hfit hc).2 _

private theorem recover (p : Data) (h : p.Good) (s : p.Idx → ℕ) (hf : p.fits s)
    (hb : p.before s) (hd : p.depth s) (ha : p.anchored s) (hc : p.score s ≤ p.budget) :
    p.balanced := by
  obtain ⟨hs,t,ht,hcut,he⟩ := get_cut h hf hb hd ha
  refine ⟨t,ht,loads_equal h he ?_⟩
  have h₁ := actual_span h ht hcut hs hb
  have h₂ := (adjust_bounds hf hcut).1
  have hu : 2 * p.gap * (p.idealSpan t + p.bill t) ≤ p.budget := by
    rw [mul_add]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) h₂).trans hc
  by_contra! hl
  have hh := Nat.mul_le_mul_left (2 * p.gap) (Nat.succ_le_of_lt hl)
  have hgap : p.error < 2 * p.gap := by unfold gap; omega
  rw [budget] at hu
  rw [Nat.mul_succ] at hh
  omega

end Data

private def padded (M : ℕ) (i : ThreePartitionInstance) : Data :=
  ⟨i.1.map (fun v => (i.1.length + 2) * min v M + 1), (i.1.length + 2) * min i.2 M + 3⟩

private def gadget (M : ℕ) (i : ThreePartitionInstance) : Inst :=
  if i.1.length % 3 = 0 ∧ i.1.sum = i.1.length / 3 * i.2 then (padded M i).instanceOf
  else badInst

/-! ### Polynomial computation of the gadget -/

section Poly

open PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem pfst {γ : Type} [BitstringEncoding γ] {f : α → γ} (hf : PolyRaw f) :
    PolyRaw fun z : α × β => f z.1 := PolyRaw.comp (g := f) fst hf

private theorem pSum : PolyRaw (fun l : List ℕ => l.sum) := by
  refine ⟨fun x => firstFrame (Partition.reduceToSubsetSum x),
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
      polyFirstFrame, fun xs => ?_⟩
  simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  rfl

private theorem pFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun z : α × β => f z.1 z.2) :
    PolyRaw (fun z => (l z).filter (f z)) := by
  refine (listFlatMap (f := fun x y => if f x y then [y] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton snd) nil)).congr fun z => ?_
  induction l z with
  | nil => rfl
  | cons v vs ih => cases h : f z v <;> simp [h, ih]

-- The number of jobs is polynomial because we can compute the time horizon in unary.
private def Small (f : α → ℕ) : Prop := PolyRaw fun x => List.range (f x)

private theorem Small.raw {f : α → ℕ} (h : Small f) : PolyRaw f :=
  (PolyRaw.comp h PolyRaw.length).congr fun _ => List.length_range

private theorem Small.ofList {l : α → List β} (hl : PolyRaw l) :
    Small fun x => (l x).length := PolyRaw.comp (f := l) hl rangeLength

private theorem Small.c (k : ℕ) : Small (fun _ : α => k) := PolyRaw.const _

private theorem Small.plus {f g : α → ℕ} (h : Small f) (h' : Small g) :
    Small fun x => f x + g x := by
  simpa [List.length_range] using Small.ofList (PolyRaw.append h h')

private theorem Small.times {f g : α → ℕ} (h : Small f) (h' : Small g) :
    Small fun x => f x * g x := by
  have hs := Small.ofList (listFlatMap (f := fun x _ => List.range (g x)) h
    (PolyRaw.comp (g := fun x => List.range (g x)) fst h'))
  simpa [List.length_flatMap, List.sum_replicate] using hs

private theorem Small.mono {f g : α → ℕ} (h : Small g) (hf : PolyRaw f)
    (hle : ∀ z, f z ≤ g z) : Small f := by
  have ht : PolyRaw (fun z : α × ℕ => decide (z.2 < f z.1)) :=
    PolyRaw.comp (PolyRaw.pair snd (pfst hf)) natLt
  refine (pFilter (f := fun z k => decide (k < f z)) h ht).congr fun z => ?_
  have e (n m : ℕ) : ((List.range n).filter fun k => decide (k < m)) = List.range (min m n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hn : n < m
      · simp [hn, min_eq_right hn.le, List.range_succ]
      · simp [hn, min_eq_left (show m ≤ n by omega), min_eq_left (show m ≤ n + 1 by omega)]
  exact (e _ _).trans (by rw [min_eq_left (hle z)])

private theorem pMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => min (f x) (g x)) :=
  (natSub hf (natSub hf hg)).congr fun x => by omega

private theorem pLink {u v : α → Cell} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun z => decide (link (u z) (v z))) := by
  have eq {f g : α → ℕ} (h : PolyRaw f) (h' : PolyRaw g) :=
    PolyRaw.comp (PolyRaw.pair h h') natEq
  have ur := PolyRaw.comp hu fst
  have vr := PolyRaw.comp hv fst
  have uc := PolyRaw.comp (PolyRaw.comp ur snd) fst
  have vc := PolyRaw.comp (PolyRaw.comp vr snd) fst
  have ui := PolyRaw.comp (PolyRaw.comp hu snd) PolyRaw.succ
  have vi := PolyRaw.comp hv snd
  have ul := PolyRaw.comp (PolyRaw.comp (PolyRaw.comp ur snd) snd) fst
  refine (boolOp (· && ·) (eq (PolyRaw.comp ur fst) (PolyRaw.comp vr fst))
    (boolOp (· || ·) (boolOp (· && ·) (eq uc vc) (eq ui vi))
      (boolOp (· && ·) (eq (PolyRaw.comp uc PolyRaw.succ) vc)
        (boolOp (· && ·) (eq ui ul) (eq vi (PolyRaw.const 0)))))).congr fun z => ?_
  simp [link]

private theorem pArcs : PolyRaw chainArcs := by
  have ht : PolyRaw fun z : ((List Cell × Cell × ℕ) × Cell × ℕ) =>
      if link z.1.2.1 z.2.1 then [(z.1.2.2, z.2.2)] else [] := by
    refine (PolyRaw.ite (pLink (PolyRaw.comp (pfst snd) fst) (PolyRaw.comp snd fst))
      (PolyRaw.singleton (PolyRaw.pair (PolyRaw.comp (pfst snd) snd)
        (PolyRaw.comp snd snd))) PolyRaw.nil).congr fun z => ?_
    simp
  exact listFlatMap zipIdx (listFlatMap (pfst zipIdx) ht)

private theorem pShop {T K : α → ℕ} {bs : α → List Block}
    (hT : Small T) (hK : PolyRaw K) (hb : PolyRaw bs) :
    PolyRaw fun z => shop (T z) (K z) (bs z) := by
  have hp : PolyRaw (fun z : (α × Block) × ℕ => decide (z.2 < z.1.2.2.2.1)) :=
    PolyRaw.comp (PolyRaw.pair snd (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp
      (pfst snd) snd) snd) fst)) natLt
  have hu : PolyRaw (fun z => (bs z).flatMap fun b =>
      ((List.range (T z)).filter (· < b.2.2.1)).map (b, ·)) :=
    listFlatMap hb (listMap (pFilter (PolyRaw.comp (g := fun x => List.range (T x)) fst hT) hp)
      (PolyRaw.pair (pfst snd) snd))
  have hw : PolyRaw (fun u : Cell => if u.2 + 1 = u.1.2.2.1 then u.1.2.2.2 else 0) := by
    have h : PolyRaw (fun u : Cell => u.1.2.2) := PolyRaw.comp (pfst snd) snd
    refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp snd PolyRaw.succ)
      (PolyRaw.comp h fst)) natEq) (PolyRaw.comp h snd) (PolyRaw.const 0)).congr fun u => ?_
    simp
  exact PolyRaw.pair (PolyRaw.const 2) (PolyRaw.pair (PolyRaw.const [[0], [1]])
    (PolyRaw.pair (listMap hu (PolyRaw.pair (PolyRaw.const [1, 1]) (PolyRaw.comp snd hw)))
      (PolyRaw.pair (PolyRaw.comp hu pArcs) hK)))

private theorem smallSum {f : α → List ℕ} {g : α → ℕ} (hf : PolyRaw f) (hg : Small g)
    (h : ∀ x, ∀ v ∈ f x, v ≤ g x) : Small fun x => (f x).sum := by
  apply ((Small.ofList hf).times hg).mono (PolyRaw.comp (f := f) hf pSum)
  intro x
  suffices ∀ l : List ℕ, (∀ v ∈ l, v ≤ g x) → l.sum ≤ l.length * g x from this _ (h x)
  intro l
  induction l with
  | nil => simp
  | cons v l ih =>
    intro hv
    rw [List.sum_cons, List.length_cons, add_mul, one_mul, add_comm _ (g x)]
    exact Nat.add_le_add (hv _ (by simp)) (ih fun w hw => hv _ (by simp [hw]))

private theorem pOffset {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun z => Data.offset (f z) :=
  natMul hf (natSub (natMul (PolyRaw.const 2) hf) (PolyRaw.const 1))

private theorem pRow {p : α → Data} {v i : α → ℕ} (hv : PolyRaw v) (hi : PolyRaw i)
    (hq : PolyRaw fun x => (p x).q) (hr : Small fun x => (p x).r)
    (hb : PolyRaw fun x => (p x).b) (hg : PolyRaw fun x => (p x).gap)
    (hh : PolyRaw fun x => (p x).heavy) (hp : PolyRaw fun x => (p x).pin) :
    PolyRaw fun x => (p x).row (i x) (v x) := by
  have hN {l : α → ℕ} (hl : PolyRaw l) : PolyRaw fun x => (p x).normal (l x) :=
    natMul (natAdd (natAdd hh hp) (natMul (PolyRaw.const 2) hg)) (natMul (PolyRaw.const 2) hl)
  have hi' := natAdd hi (PolyRaw.const 2)
  have hl := natMul (natSub hq (PolyRaw.const 1)) hv
  have ha := natMul (natMul (PolyRaw.const 2) hg) hv
  have h₁ := PolyRaw.pair hi' (PolyRaw.pair (PolyRaw.const (0 : ℕ))
    (PolyRaw.pair hv (natSub (hN hv) ha)))
  have h₂ := PolyRaw.pair hi' (PolyRaw.pair (natAdd hr.raw (PolyRaw.const 1))
    (PolyRaw.pair hl (natAdd (hN hl) ha)))
  have hm := natMul hq hv
  have hy : PolyRaw fun z : α × ℕ => (p z.1).y z.2 :=
    natMul (natSub (pfst hr.raw) snd) (pfst hb)
  exact PolyRaw.append (PolyRaw.cons h₁ (PolyRaw.singleton h₂))
    (listMap hr (PolyRaw.pair (pfst hi') (PolyRaw.pair (PolyRaw.comp snd PolyRaw.succ)
      (PolyRaw.pair (pfst hm) (natAdd (pfst (hN hm))
        (natMul (pfst (natMul (natMul (PolyRaw.const 4) hq) hv)) hy))))))

private theorem pScales {p : α → Data} (hx : PolyRaw fun z => (p z).x)
    (hb : Small fun z => (p z).b) (ha : Small fun z => (p z).total) :
    (Small fun z => (p z).q) ∧ (Small fun z => (p z).r) ∧ (PolyRaw fun z => (p z).ys) ∧
    (Small fun z => (p z).early) ∧ (Small fun z => (p z).late) ∧
    (Small fun z => (p z).error) := by
  have n := Small.ofList hx
  have q : Small fun z => (p z).q := n.plus (Small.c 2)
  have r : Small fun z => (p z).r := n.mono
    (natSub (natDiv n.raw (PolyRaw.const 3)) (PolyRaw.const 1)) (fun _ => by unfold Data.r; omega)
  have hy : PolyRaw fun z => (p z).ys := listMap r
    (natMul (natSub (pfst r.raw) snd) (pfst hb.raw))
  have hys : Small fun z => (p z).ys.sum := by
    apply smallSum hy (r.times hb)
    intro z v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcs : Small fun z => ((p z).ys.map ((p z).total - ·)).sum := by
    apply smallSum (listMap hy (natSub (pfst ha.raw) snd)) ha
    intro z v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.sub_le _ _
  have qe := q.mono (natSub q.raw (PolyRaw.const 1)) (fun _ => Nat.sub_le _ _)
  have e : Small fun z => (p z).early := ha.plus (q.times hys)
  have l : Small fun z => (p z).late := (qe.times ha).plus (q.times hcs)
  have err : Small fun z => (p z).error :=
    ((((Small.c 4).times q).times ha).times hys).times ((Small.c 2).times (e.plus l))
  exact ⟨q, r, hy, e, l, err⟩

private theorem pData {p : α → Data} (hx : PolyRaw fun z => (p z).x)
    (hb : Small fun z => (p z).b) (ha : Small fun z => (p z).total) :
    PolyRaw fun z => (p z).instanceOf := by
  obtain ⟨q, r, hy, e, l, err⟩ := pScales (p := p) hx hb ha
  have qe := q.mono (natSub q.raw (PolyRaw.const 1)) (fun _ => Nat.sub_le _ _)
  have g : Small fun z => (p z).gap := by unfold Data.gap; exact err.plus (Small.c 1)
  have t : Small fun z => (p z).T := by
    unfold Data.T
    exact (Small.c 2).times ((e.plus g).plus l)
  have la : PolyRaw fun z => (p z).lenA := by unfold Data.lenA; exact natAdd e.raw g.raw
  have lb : PolyRaw fun z => (p z).lenB := by unfold Data.lenB; exact natAdd g.raw l.raw
  have sq : PolyRaw fun z => (p z).sq := PolyRaw.comp
    (f := fun z => (p z).x.map fun v => v * v) (listMap hx (natMul snd snd)) pSum
  have base : PolyRaw fun z => (p z).base := by
    unfold Data.base
    have h : PolyRaw fun z => (p z).x.map fun v => Data.offset v +
        Data.offset (((p z).q - 1) * v) + (p z).r * Data.offset ((p z).q * v) :=
      listMap hx (natAdd (natAdd (pOffset snd) (pOffset (natMul (pfst qe.raw) snd)))
        (natMul (pfst r.raw) (pOffset (natMul (pfst q.raw) snd))))
    exact natAdd (natMul t.raw (natAdd t.raw (PolyRaw.const 1)))
      (natAdd (natAdd (pOffset la) (pOffset lb)) (PolyRaw.comp h pSum))
  have dg := natMul (PolyRaw.const 2) g.raw
  have fixed : PolyRaw fun z => (p z).fixedCost := by
    unfold Data.fixedCost
    exact natAdd (natAdd (natMul dg ha.raw) (natMul q.raw (natMul ha.raw ha.raw)))
      (natMul (natSub (natMul q.raw (natAdd r.raw (PolyRaw.const 1))) (PolyRaw.const 2)) sq)
  have level : PolyRaw fun z => (p z).ys.map fun y => Data.levelCost (p z).total y y := by
    unfold Data.levelCost
    have hc : PolyRaw fun u : α × ℕ => (p u.1).total - u.2 := natSub (pfst ha.raw) snd
    exact listMap hy (natAdd (natAdd (natMul snd snd) (natMul hc hc))
      (natMul (natMul (PolyRaw.const 4) snd) hc))
  have goal : PolyRaw fun z => (p z).goalCost := by
    unfold Data.goalCost
    exact natAdd fixed (natMul q.raw (PolyRaw.comp level pSum))
  have bonus : PolyRaw fun z => (p z).bonus := by
    unfold Data.bonus Data.budget
    exact natAdd (natMul dg base) (natAdd (natMul dg goal) err.raw)
  have pin : PolyRaw fun z => (p z).pin := by
    unfold Data.pin
    exact natAdd bonus (PolyRaw.const 1)
  have rest : PolyRaw fun z => (p z).rest := by
    unfold Data.rest
    exact natAdd (natMul pin (natSub (natAdd base (natMul (PolyRaw.const 2) la))
      (natMul (natMul (PolyRaw.const 2) lb) t.raw))) bonus
  have heavy : PolyRaw fun z => (p z).heavy := by
    unfold Data.heavy
    exact natAdd rest (PolyRaw.const 1)
  have K : PolyRaw fun z => (p z).K := by
    unfold Data.K
    exact natAdd (natMul heavy base) rest
  have rows : PolyRaw fun z => (p z).x.zipIdx.flatMap fun w => (p z).row w.2 w.1 :=
    listFlatMap (PolyRaw.comp hx zipIdx) (pRow (α := α × ℕ × ℕ) (p := fun z => p z.1)
      (i := fun z => z.2.2) (v := fun z => z.2.1)
      (PolyRaw.comp snd fst) (PolyRaw.comp snd snd) (pfst q.raw)
      (PolyRaw.comp (g := fun z => List.range (p z).r) fst r) (pfst hb.raw)
      (pfst g.raw) (pfst heavy) (pfst pin))
  have wa := natAdd (natMul (natAdd (natAdd heavy pin) dg) (natMul (PolyRaw.const 2) la)) pin
  have wb := natMul (natAdd heavy dg) (natMul (PolyRaw.const 2) lb)
  have blocks : PolyRaw fun z => (p z).blocks := by
    unfold Data.blocks Data.normal
    exact PolyRaw.append (PolyRaw.cons (PolyRaw.pair (PolyRaw.const 0)
      (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair la wa))) (PolyRaw.singleton
        (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.pair (PolyRaw.const 0)
          (PolyRaw.pair lb wb))))) rows
  unfold Data.instanceOf
  exact pShop (T := fun z => (p z).T) (K := fun z => (p z).K)
    (bs := fun z => (p z).blocks) t K blocks

private theorem poly_gadget : PolyRaw (fun z : List Bool × ThreePartitionInstance =>
    gadget z.1.length z.2) := by
  let Z := List Bool × ThreePartitionInstance
  let p (z : Z) := padded z.1.length z.2
  have m : Small fun z : Z => z.1.length := Small.ofList fst
  have l : PolyRaw fun z : Z => z.2.1 := PolyRaw.comp snd fst
  have b : PolyRaw fun z : Z => z.2.2 := PolyRaw.comp snd snd
  have n := Small.ofList l
  have q := n.plus (Small.c 2)
  have b' := m.mono (pMin b m.raw) fun x => min_le_right _ _
  have hb : Small fun z => (p z).b := (q.times b').plus (Small.c 3)
  have hx : PolyRaw fun z => (p z).x := listMap l (natAdd (natMul (pfst q.raw)
    (pMin snd (pfst m.raw))) (PolyRaw.const 1))
  have ha : Small fun z => (p z).total := by
    apply smallSum hx ((q.times m).plus (Small.c 1))
    intro z v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _
  have hp := pData (p := p) hx hb ha
  have hd := natDiv n.raw (PolyRaw.const 3)
  have hm := natSub n.raw (natMul (PolyRaw.const 3) hd)
  have test := boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair hm (PolyRaw.const 0)) natEq)
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp l pSum) (natMul hd b)) natEq)
  refine (PolyRaw.ite test hp (PolyRaw.const badInst)).congr fun z => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, gadget, Nat.mod_eq_sub_mul_div, p]

end Poly

private def cum {ι : Type} [Fintype ι] (a t : ι → ℕ) (k : ℕ) :=
  ∑ j, if k ≤ t j then a j else 0

private theorem cum_step {ι : Type} [Fintype ι] (a t : ι → ℕ) (k : ℕ) :
    cum a t k = (∑ j, if t j = k then a j else 0) + cum a t (k + 1) := by
  unfold cum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

private theorem cum_iff {ι : Type} [Fintype ι] (a t : ι → ℕ) (m b : ℕ)
    (ht : ∀ j, t j < m) :
    (∀ k < m, (∑ j, if t j = k then a j else 0) = b) ↔
    ((∑ j, a j) = m * b ∧ ∀ k < m - 1, cum a t (k + 1) = (m - 1 - k) * b) := by
  have h0 : cum a t 0 = ∑ j, a j := by simp [cum]
  have hm : cum a t m = 0 := sum_eq_zero fun j _ => ite_eq_right (not_le.mpr (ht j))
  have step {k : ℕ} (hk : k < m) : (m - k) * b = b + (m - (k + 1)) * b := by
    rw [show m - k = 1 + (m - (k + 1)) by omega, add_mul, one_mul]
  constructor
  · intro h
    have e : ∀ k ≤ m, cum a t k = (m - k) * b := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => simp [hm]
      | of_succ k hk ih => rw [cum_step, h k hk, ih, step hk]
    exact ⟨by simpa [h0] using e 0 (Nat.zero_le m), fun k hk => by
      rw [e _ (by omega), show m - (k + 1) = m - 1 - k by omega]⟩
  · rintro ⟨hs, h⟩ k hk
    have e : ∀ j ≤ m, cum a t j = (m - j) * b := by
      rintro (_ | j) hj
      · simpa [h0] using hs
      by_cases he : j + 1 = m
      · simp [he, hm]
      rw [h j (by omega), show m - (j + 1) = m - 1 - j by omega]
    have hh := cum_step a t k
    rw [e _ hk.le, e (k + 1) hk, step hk] at hh
    exact Nat.add_right_cancel hh.symm

private theorem padded_bin (l : List ℕ) (B k : ℕ) (g : ℕ → ℕ) (hk : k < l.length / 3) :
    (((List.range l.length).filter fun j => g j == k).length = 3 ∧
      (∑ j ∈ range l.length, if g j = k then l.getD j 0 else 0) = B) ↔
      (∑ j : Fin l.length, if g j = k then (l.length + 2) * l.get j + 1 else 0) =
        (l.length + 2) * B + 3 := by
  let F := (range l.length).filter fun j => g j = k
  have hc : ((List.range l.length).filter fun j => g j == k).length = F.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range]
    simp [F]
  have he : (∑ j : Fin l.length, if g j = k then (l.length + 2) * l.get j + 1 else 0) =
      (l.length + 2) * (∑ j ∈ range l.length, if g j = k then l.getD j 0 else 0) + F.card := by
    have er := Fin.sum_univ_eq_sum_range
      (fun j => if g j = k then (l.length + 2) * l.getD j 0 + 1 else 0) l.length
    simp only [List.getD_eq_getElem _ _ (Fin.isLt _), List.get_eq_getElem] at er ⊢
    rw [er, ← sum_filter, ← sum_filter, sum_add_distrib, ← mul_sum]
    simp [F]
  rw [hc, he]
  have hf : F.card ≤ l.length := (card_filter_le _ _).trans_eq (card_range _)
  constructor
  · rintro ⟨e, h⟩
    rw [e, h]
  · intro h
    have hm := congrArg (· % (l.length + 2)) h
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : F.card < l.length + 2),
      Nat.mod_eq_of_lt (by omega : 3 < l.length + 2)] at hm
    rw [hm] at h
    exact ⟨hm, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)⟩

private theorem padded_bins_iff (l : List ℕ) (B : ℕ) :
    ThreePartitionFeasible (l, B) ↔ ∃ t : Fin l.length → ℕ,
      (∀ j, t j < l.length / 3) ∧ ∀ k < l.length / 3,
        (∑ j, if t j = k then (l.length + 2) * l.get j + 1 else 0) = (l.length + 2) * B + 3 := by
  constructor
  · rintro ⟨xs, -, hx, hh⟩
    exact ⟨fun j => xs.getD j 0, fun j => hx j j.isLt,
      fun k hk => (padded_bin l B k (fun j => xs.getD j 0) hk).mp (hh k hk)⟩
  · rintro ⟨t, ht, h⟩
    have e (j : Fin l.length) : (List.ofFn t).getD j 0 = t j := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    refine ⟨List.ofFn t, by simp, fun j hj => ?_, fun k hk => ?_⟩
    · exact (e ⟨j, hj⟩).trans_lt (ht _)
    · apply (padded_bin l B k (fun j => (List.ofFn t).getD j 0) hk).mpr
      simpa only [e] using h k hk

private theorem padded_correct (M : ℕ) (i : ThreePartitionInstance)
    (hv : ∀ a ∈ i.1, a ≤ M) (ht : i.2 ≤ M) (hw : ThreePartition.WellFormed i) :
    (ThreePartitionFeasible i → i.1.sum = i.1.length / 3 * i.2) ∧
    (i.1.sum = i.1.length / 3 * i.2 →
      (padded M i).Good ∧ (ThreePartitionFeasible i ↔ (padded M i).balanced)) := by
  rcases i with ⟨l, B⟩
  change ∀ a ∈ l, a ≤ M at hv
  change B ≤ M at ht
  change l.length % 3 = 0 at hw
  dsimp only
  let p := padded M (l, B)
  let v (j : Fin l.length) := (l.length + 2) * l.get j + 1
  have hn : p.x.length = l.length := by simp [p, padded]
  have hb : p.b = (l.length + 2) * B + 3 := by simp [p, padded, min_eq_left ht]
  have hr : p.r = l.length / 3 - 1 := by rw [Data.r, hn]
  let e : p.Item ≃ Fin l.length := finCongr hn
  have ha (j : p.Item) : p.a j = v (e j) := by
    simp only [Data.a, List.get_eq_getElem, v, e, finCongr_apply]
    simp only [p, padded, List.getElem_map]
    rw [min_eq_left (hv _ (List.getElem_mem _))]
    rfl
  have ht₁ : p.total = ∑ j, v j := by
    rw [← e.sum_comp v, ← List.sum_ofFn, Data.total]
    conv => lhs; rw [← List.ofFn_get p.x]
    exact congrArg List.sum (congrArg List.ofFn (funext ha))
  have ht₂ : p.total = (l.length + 2) * l.sum + l.length := by
    rw [ht₁]
    simp only [v, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, ← List.sum_ofFn, List.ofFn_get]
  have hsum : p.total = l.length / 3 * p.b ↔ l.sum = l.length / 3 * B := by
    rw [ht₂, hb, mul_add, show l.length / 3 * 3 = l.length by omega,
      Nat.add_right_cancel_iff, mul_left_comm, Nat.mul_right_inj (by omega : l.length + 2 ≠ 0)]
  have htiff (t : Fin l.length → ℕ) (he : ∀ j, t j < l.length / 3) :
      (∀ k < l.length / 3, (∑ j, if t j = k then v j else 0) = p.b) ↔
      (p.total = l.length / 3 * p.b ∧ ∀ k < p.r, cum v t (k + 1) = p.y k) := by
    rw [cum_iff v t _ _ he, ← ht₁]
    simp only [Data.y, hr]
  rw [padded_bins_iff]
  change ((∃ t : Fin l.length → ℕ, (∀ j, t j < l.length / 3) ∧
    ∀ k < l.length / 3, (∑ j, if t j = k then v j else 0) = (l.length + 2) * B + 3) → _) ∧ _
  rw [← hb]
  constructor
  · rintro ⟨t, he, h⟩
    exact hsum.mp ((htiff t he).mp h).1
  intro hs
  have ht' := hsum.mpr hs
  change p.Good ∧ (_ ↔ p.balanced)
  refine ⟨⟨fun j => ?_, by rw [ht', hn]⟩, ?_⟩
  · rw [ha, Data.q, hn]
    unfold v
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨t, he, h⟩
    refine ⟨fun j => t (e j), fun j => ?_, fun k => ?_⟩
    · change t (e j) ≤ p.r
      rw [hr]
      have := he (e j)
      omega
    rw [← ((htiff t he).mp h).2 k k.isLt, cum, ← e.sum_comp]
    simp only [Data.load, ha, Nat.succ_le_iff]
  · rintro ⟨t, he, h⟩
    have hlt (j : Fin l.length) : t (e.symm j) < l.length / 3 := by
      have := he (e.symm j)
      have := j.isLt
      omega
    refine ⟨fun j => t (e.symm j), hlt, (htiff _ hlt).mpr ⟨ht', fun k hk => ?_⟩⟩
    rw [← h ⟨k, hk⟩, cum, ← e.sum_comp]
    simp only [Data.load, ha, Equiv.symm_apply_apply, Nat.succ_le_iff]

private theorem gadget_exists : ∃ g : ℕ → ThreePartitionInstance → Inst,
    PolyRaw (fun q : List Bool × ThreePartitionInstance => g q.1.length q.2) ∧
    ∀ (M : ℕ) (i : ThreePartitionInstance), (∀ a ∈ i.1, a ≤ M) → i.2 ≤ M →
      ((ThreePartition.WellFormed i ∧ ThreePartitionFeasible i) ↔
        (WellFormed (g M i) ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible
          (g M i))) := by
  refine ⟨gadget, poly_gadget, fun M i hv ht => ?_⟩
  unfold gadget
  split_ifs with hi
  · have hw : ThreePartition.WellFormed i := hi.1
    obtain ⟨h, he⟩ := (padded_correct M i hv ht hw).2 hi.2
    rw [and_iff_right hw, he, and_iff_right (Data.wellFormed _ h)]
    constructor
    · intro hb
      obtain ⟨s, hf, ho, hl, ha, hc⟩ := Data.arrange _ h hb
      exact Data.pack _ h s hf ho hl ha hc
    · intro hfeas
      obtain ⟨s, hf, ho, hd, ha, hc⟩ := Data.unpack _ h hfeas
      exact Data.recover _ h s hf ho hd ha hc
  · exact ⟨fun h => (hi ⟨h.1, (padded_correct M i hv ht h.1).1 h.2⟩).elim,
      fun h => (not_wellFormed_badInst h.1).elim⟩

/-- **SAT reduces to `OMPT2|chains; p_ij = 1|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopChainsWeightedCompletionDec := by
  obtain ⟨g, hg, hc⟩ := gadget_exists
  exact reduce_of_gadget g hg hc

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
