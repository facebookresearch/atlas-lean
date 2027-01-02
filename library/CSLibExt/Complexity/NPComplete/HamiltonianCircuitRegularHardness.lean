/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on `k`-regular graphs, for every fixed `k ≥ 4`

The reduction first applies the maps `reduce3` and `reduceHam` of `Karp.ThreeSat` and
`Karp.HamPath`. They turn a formula into the digraph of a Hamiltonian path instance whose clause
vertices have at most three arcs in and three arcs out. The two steps below, derived here, turn
that digraph into a `k`-regular graph.

**A balanced digraph.** Join the target `t` to the source `s` by an arc (`closed`), so that
Hamiltonian paths from `s` to `t` become Hamiltonian circuits. Every vertex that is not a clause,
other than `s` and `t`, now has two arcs from and two arcs to such vertices, at most one arc from a
clause and at most one arc to a clause. Replace each of these vertices `w`, `s` and `t` included, by
a chain `w₀ → w₁ → w₂`: arcs into `w` enter `w₀` and arcs out of `w` leave `w₂` (`split`). The
middle copy has one arc in and one arc out, so a circuit runs through the whole chain. In
particular it uses no arc from a first copy to the last copy of another vertex, nor the arc from
`w₀` to `w₂`, and we may add such spare arcs freely (`spare`): from `w₀` to `w₂` for `w` other than
`s` and `t`, from `t₀` to `s₂`, and from `v₀` to `u₂` whenever a literal gives arcs `u → j → v`
through its clause `j`. Then every vertex has as many arcs in as out, at most three.

**A regular graph.** Replace each vertex `y` of the balanced digraph, with `d` arcs in and `d` arcs
out, by an entry, an exit and a filler with `k + 1` vertices, and each arc `y → z` by an edge from
the exit of `y` to the entry of `z`. The filler is the complete graph on `1, …, k + 1` without the
first `k - d` edges of the path `1, k + 1, 2, k, 3, …`. For each missing edge, its first end on the
path is joined to the entry and its second end to the exit instead. This makes the graph
`k`-regular (`regular`). A filler has no neighbours but its own entry and exit, so a Hamiltonian
cycle runs through it once, from one of them to the other (`Lap.cross`), and it crosses all the
fillers in the same direction (`Lap.follow`). Conversely, entry, `1`, `2`, …, `k + 1`, exit is a
path, since `1 ≤ d ≤ 3 < k`.

The graph is written with `PolyRaw` as a filter of the pairs of its vertex numbers, from the path
instance read as a list of numbers in unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph)
open Cslib.Complexity Cslib.Complexity.Karp
open SimpleGraph

/-! ### From a balanced digraph to a regular graph -/

section Units

variable (k N : ℕ) (A : ℕ → ℕ → Bool)

private def indeg (y : ℕ) : ℕ := ((List.range N).filter fun z => A z y).length

-- Vertex `p` of the unit of `y` has the number `(k + 3) * y + p`. Here 0 is the entry,
-- 1, ..., k + 1 are the filler and k + 2 is the exit. For `p < q`, `inner k r p q` tells whether
-- `p` and `q` are adjacent when the filler lacks the first `r` edges of the path
-- 1, k + 1, 2, k, 3, ...
private def inner (r p q : ℕ) : Bool :=
  if p = 0 then
    decide (q < k + 2) && (decide (2 * q < r + 2) || decide (2 * (k + 1) + 1 < r + 2 * q))
  else if q = k + 2 then
    (decide (2 ≤ p) && decide (2 * p ≤ r + 2)) || decide (2 * (k + 1) + 1 ≤ r + 2 * p)
  else !((decide (p + q = k + 2) && decide (2 * p < r + 2)) ||
    (decide (p + q = k + 3) && decide (2 * p ≤ r + 2)))

private def keep (a b : ℕ) : Bool :=
  (decide (a / (k + 3) = b / (k + 3)) && (decide (a % (k + 3) < b % (k + 3)) &&
    inner k (k - indeg N A (a / (k + 3))) (a % (k + 3)) (b % (k + 3)))) ||
  (decide (a % (k + 3) = k + 2) && (decide (b % (k + 3) = 0) &&
    A (a / (k + 3)) (b / (k + 3))))

private def instanceOf : HamiltonianCycleUndirectedInstance :=
  ((k + 3) * N, ((List.range ((k + 3) * N)) ×ˢ (List.range ((k + 3) * N))).filter
    fun e => keep k N A e.1 e.2)

private abbrev gadget : SimpleGraph (Fin ((k + 3) * N)) := Graph (instanceOf k N A)

variable {k N A}

private theorem mem_edges {a b : ℕ} : (a, b) ∈ (instanceOf k N A).2 ↔
    (a < (k + 3) * N ∧ b < (k + 3) * N) ∧ keep k N A a b = true := by
  simp only [instanceOf, List.mem_filter, List.mem_product, List.mem_range]

private theorem keep_iff {a b : ℕ} : keep k N A a b = true ↔
    (a / (k + 3) = b / (k + 3) ∧ a % (k + 3) < b % (k + 3) ∧
      inner k (k - indeg N A (a / (k + 3))) (a % (k + 3)) (b % (k + 3)) = true) ∨
    (a % (k + 3) = k + 2 ∧ b % (k + 3) = 0 ∧ A (a / (k + 3)) (b / (k + 3)) = true) := by
  simp only [keep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem adj_iff {a b : Fin ((k + 3) * N)} : (gadget k N A).Adj a b ↔
    keep k N A a b = true ∨ keep k N A b a = true := by
  change (edgeGraph ((k + 3) * N) (instanceOf k N A).2).Adj a b ↔ _
  rw [edgeGraph, fromRel_adj, mem_edges, mem_edges]
  simp only [a.isLt, b.isLt, and_self, true_and, and_iff_right_iff_imp]
  rintro h rfl
  rw [or_self, keep_iff] at h
  omega

private theorem inner_iff {r p q : ℕ} : inner k r p q = true ↔
    (p = 0 ∧ q < k + 2 ∧ (2 * q < r + 2 ∨ 2 * (k + 1) + 1 < r + 2 * q)) ∨
    (p ≠ 0 ∧ q = k + 2 ∧ ((2 ≤ p ∧ 2 * p ≤ r + 2) ∨ 2 * (k + 1) + 1 ≤ r + 2 * p)) ∨
    (p ≠ 0 ∧ q ≠ k + 2 ∧ ¬ (p + q = k + 2 ∧ 2 * p < r + 2) ∧
      ¬ (p + q = k + 3 ∧ 2 * p ≤ r + 2)) := by
  unfold inner
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₁, h₂]
  · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    omega

private theorem parent_wellFormed (hN : 0 < N) :
    HamiltonianCycleUndirected.WellFormed (instanceOf k N A) := by
  refine ⟨show 0 < (k + 3) * N by positivity,
    (List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨⟨ha, hb⟩, h⟩ := mem_edges.mp he
  change keep k N A a b = true at h
  rw [keep_iff, inner_iff] at h
  refine ⟨ha, hb, ?_, fun (h' : (b, a) ∈ _) => ?_⟩
  · rintro (rfl : a = b)
    omega
  · have := keep_iff.mp (mem_edges.mp h').2
    rw [inner_iff] at this
    omega

/-! ### Degrees -/

-- Adjacency inside a unit, in either order.
private def link (r p q : ℕ) : Prop :=
  (p < q ∧ inner k r p q = true) ∨ (q < p ∧ inner k r q p = true)

private theorem link_entry {r q : ℕ} : link (k := k) r 0 q ↔
    (1 ≤ q ∧ q ≤ k + 1) ∧ (2 * q < r + 2 ∨ 2 * (k + 1) + 1 < r + 2 * q) := by
  rw [link, inner_iff, inner_iff]
  omega

private theorem link_exit {r q : ℕ} : link (k := k) r (k + 2) q ↔
    (1 ≤ q ∧ q ≤ k + 1) ∧ ((2 ≤ q ∧ 2 * q ≤ r + 2) ∨ 2 * (k + 1) + 1 ≤ r + 2 * q) ∨
    (k + 2 < q ∧ q ≠ k + 2) := by
  rw [link, inner_iff, inner_iff]
  omega

private theorem link_filler {r p q : ℕ} (hp : 1 ≤ p ∧ p ≤ k + 1) (hq : 1 ≤ q ∧ q ≤ k + 1) :
    link (k := k) r p q ↔ p ≠ q ∧
      ¬ (p + q = k + 2 ∧ (2 * p < r + 2 ∨ 2 * q < r + 2)) ∧
      ¬ (p + q = k + 3 ∧ (2 * p ≤ r + 2 ∨ 2 * q ≤ r + 2)) := by
  rw [link, inner_iff, inner_iff]
  omega

private theorem link_symm {r p q : ℕ} : link (k := k) r p q ↔ link (k := k) r q p := or_comm

private theorem unit_div {y p : ℕ} (hp : p < k + 3) : ((k + 3) * y + p) / (k + 3) = y := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]

private theorem unit_mod {y p : ℕ} (hp : p < k + 3) : ((k + 3) * y + p) % (k + 3) = p := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private theorem unit_lt {y p : ℕ} (hy : y < N) (hp : p < k + 3) :
    (k + 3) * y + p < (k + 3) * N := by
  calc (k + 3) * y + p < (k + 3) * y + (k + 3) := by omega
    _ = (k + 3) * (y + 1) := by ring
    _ ≤ (k + 3) * N := Nat.mul_le_mul_left _ hy

private theorem unit_inj {y y' p p' : ℕ} (hp : p < k + 3) (hp' : p' < k + 3)
    (h : (k + 3) * y + p = (k + 3) * y' + p') : y = y' ∧ p = p' :=
  ⟨by rw [← unit_div (k := k) (y := y) hp, h, unit_div hp'],
    by rw [← unit_mod (k := k) (y := y) hp, h, unit_mod hp']⟩

private theorem keep_unit {y z p q : ℕ} (hp : p < k + 3) (hq : q < k + 3) :
    (keep k N A ((k + 3) * y + p) ((k + 3) * z + q) = true ∨
      keep k N A ((k + 3) * z + q) ((k + 3) * y + p) = true) ↔
    (y = z ∧ link (k := k) (k - indeg N A y) p q) ∨
    (p = k + 2 ∧ q = 0 ∧ A y z = true) ∨ (p = 0 ∧ q = k + 2 ∧ A z y = true) := by
  rw [keep_iff, keep_iff, unit_div hp, unit_div hq, unit_mod hp, unit_mod hq, link]
  constructor
  · rintro ((⟨rfl, h⟩ | h) | (⟨rfl, h⟩ | ⟨h, h', h''⟩))
    · exact .inl ⟨rfl, .inl h⟩
    · exact .inr (.inl h)
    · exact .inl ⟨rfl, .inr h⟩
    · exact .inr (.inr ⟨h', h, h''⟩)
  · rintro (⟨rfl, h | h⟩ | h | ⟨h, h', h''⟩)
    · exact .inl (.inl ⟨rfl, h⟩)
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inl (.inr h)
    · exact .inr (.inr ⟨h', h, h''⟩)

open Classical in
private theorem degree_eq {y p : ℕ} (hy : y < N) (hp : p < k + 3) :
    (gadget k N A).degree ⟨(k + 3) * y + p, unit_lt hy hp⟩ =
      ((Finset.range (k + 3)).filter fun q => link (k := k) (k - indeg N A y) p q).card +
      (if p = k + 2 then ((Finset.range N).filter fun z => A y z = true).card else 0) +
      (if p = 0 then ((Finset.range N).filter fun z => A z y = true).card else 0) := by
  let S₁ := ((Finset.range (k + 3)).filter fun q => link (k := k) (k - indeg N A y) p q).image
    fun q => (k + 3) * y + q
  let S₂ := (if p = k + 2 then (Finset.range N).filter fun z => A y z = true else ∅).image
    fun z => (k + 3) * z
  let S₃ := (if p = 0 then (Finset.range N).filter fun z => A z y = true else ∅).image
    fun z => (k + 3) * z + (k + 2)
  have hS : ((gadget k N A).neighborFinset ⟨(k + 3) * y + p, unit_lt hy hp⟩).map
      Fin.valEmbedding = S₁ ∪ S₂ ∪ S₃ := by
    ext b
    simp only [Finset.mem_map, mem_neighborFinset, Fin.valEmbedding_apply, Finset.mem_union, S₁,
      S₂, S₃, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [adj_iff] at hc
      have hq : c.val % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
      have hz : c.val / (k + 3) < N := Nat.div_lt_of_lt_mul c.isLt
      have e := Nat.div_add_mod c.val (k + 3)
      rw [← e, keep_unit hp hq] at hc
      rcases hc with ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
      · exact .inl (.inl ⟨_, ⟨hq, h'⟩, by rw [h, e]⟩)
      · exact .inl (.inr ⟨c.val / (k + 3), by simp [h, hz, h''], by omega⟩)
      · exact .inr ⟨c.val / (k + 3), by simp [h, hz, h''], by omega⟩
    · rintro ((⟨q, ⟨hq, h⟩, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · exact ⟨⟨_, unit_lt hy hq⟩, adj_iff.mpr ((keep_unit hp hq).mpr (.inl ⟨rfl, h⟩)), rfl⟩
      · split_ifs at hz with h
        · simp only [Finset.mem_filter, Finset.mem_range] at hz
          exact ⟨⟨(k + 3) * z + 0, unit_lt hz.1 (by omega)⟩, adj_iff.mpr
            ((keep_unit hp (by omega)).mpr (.inr (.inl ⟨h, rfl, hz.2⟩))), rfl⟩
        · simp at hz
      · split_ifs at hz with h
        · simp only [Finset.mem_filter, Finset.mem_range] at hz
          exact ⟨⟨(k + 3) * z + (k + 2), unit_lt hz.1 (by omega)⟩, adj_iff.mpr
            ((keep_unit hp (by omega)).mpr (.inr (.inr ⟨h, rfl, hz.2⟩))), rfl⟩
        · simp at hz
  have no_exit {q} (h : link (k := k) (k - indeg N A y) (k + 2) q) (hq : q < k + 3) : q ≠ 0 := by
    rintro rfl
    simp only [link, inner_iff] at h
    omega
  have no_entry {q} (h : link (k := k) (k - indeg N A y) 0 q) (hq : q < k + 3) : q ≠ k + 2 := by
    rintro rfl
    simp only [link, inner_iff] at h
    omega
  have d₁ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    rintro _ ⟨q, ⟨hq, h⟩, rfl⟩ ⟨z, hz, e⟩
    split_ifs at hz with hp'
    · subst hp'
      exact no_exit h hq (unit_inj (y := z) (p := 0) (by omega) hq e).2.symm
    · simp at hz
  have d₂ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    simp only [S₁, S₂, S₃, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_union]
    rintro _ (⟨q, ⟨hq, h⟩, rfl⟩ | ⟨z', hz', rfl⟩) ⟨z, hz, e⟩
    · split_ifs at hz with hp'
      · subst hp'
        exact no_entry h hq (unit_inj (by omega) hq e).2.symm
      · simp at hz
    · have := (unit_inj (k := k) (y := z) (y' := z') (p' := 0) (by omega) (by omega) e).2
      omega
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, hS,
    Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁]
  congr 1
  · congr 1
    · exact Finset.card_image_of_injective _ fun a b h => by simpa using h
    · rw [Finset.card_image_of_injective _ fun a b h => by simpa using h]
      split_ifs <;> simp
  · rw [Finset.card_image_of_injective _ fun a b h => by simpa using h]
    split_ifs <;> simp

private theorem indeg_eq (y : ℕ) :
    indeg N A y = ((Finset.range N).filter fun z => A z y = true).card := rfl

-- The filler vertex number `i` on the path 1, k + 1, 2, k, 3, ...
private def zig (k i : ℕ) : ℕ := if i % 2 = 0 then i / 2 + 1 else k + 1 - i / 2

open Classical in
private theorem card_entry {r : ℕ} (hr : r ≤ k) :
    ((Finset.range (k + 3)).filter fun q => link (k := k) r 0 q).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  symm
  apply Finset.card_nbij (zig k)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_range] at hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, link_entry, zig]
    split_ifs <;> omega
  · intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [zig, zig] at h
    split_ifs at h <;> omega
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, link_entry] at hq
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, zig]
    by_cases h : 2 * q < r + 2
    · exact ⟨2 * (q - 1), by omega, by split_ifs <;> omega⟩
    · exact ⟨2 * (k + 1 - q) + 1, by omega, by split_ifs <;> omega⟩

open Classical in
private theorem card_exit {r : ℕ} (hr : r ≤ k) :
    ((Finset.range (k + 3)).filter fun q => link (k := k) r (k + 2) q).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  symm
  apply Finset.card_nbij fun i => zig k (i + 1)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_range] at hi
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, link_exit, zig]
    split_ifs <;> omega
  · intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [zig] at h
    split_ifs at h <;> omega
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, link_exit] at hq
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, zig]
    by_cases h : 2 ≤ q ∧ 2 * q ≤ r + 2
    · exact ⟨2 * (q - 1) - 1, by omega, by split_ifs <;> omega⟩
    · exact ⟨2 * (k + 1 - q), by omega, by split_ifs <;> omega⟩

-- A filler vertex trades each missing filler neighbour for the entry or the exit.
open Classical in
private theorem card_filler {r p : ℕ} (hr : r ≤ k) (hp : 1 ≤ p ∧ p ≤ k + 1) :
    ((Finset.range (k + 3)).filter fun q => link (k := k) r p q).card = k := by
  have hc : ((Finset.Icc 1 (k + 1)).erase p).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr hp), Nat.card_Icc]
    omega
  conv_rhs => rw [← hc]
  symm
  apply Finset.card_nbij fun q =>
    if link (k := k) r p q then q
    else if (p + q = k + 2 ∧ p < q) ∨ (p + q = k + 3 ∧ q < p) then 0 else k + 2
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    dsimp only
    split_ifs with h h'
    · exact ⟨by omega, h⟩
    · rw [link_filler hp hq.2] at h
      exact ⟨by omega, link_symm.mpr (link_entry.mpr (by omega))⟩
    · rw [link_filler hp hq.2] at h
      exact ⟨by omega, link_symm.mpr (link_exit.mpr (by omega))⟩
  · intro q hq q' hq' h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hq hq'
    dsimp only at h
    split_ifs at h with a b
    · exact h
    all_goals first | omega | (rw [link_filler hp (by omega)] at *; omega)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq, h⟩ := hq
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    have key (x : ℕ) (hx : x ≠ p ∧ 1 ≤ x ∧ x ≤ k + 1) (hl : ¬ link (k := k) r p x)
        (he : (if (p + x = k + 2 ∧ p < x) ∨ (p + x = k + 3 ∧ x < p) then 0 else k + 2) = q) :
        ∃ x, (x ≠ p ∧ 1 ≤ x ∧ x ≤ k + 1) ∧ (if link (k := k) r p x then x else
          if (p + x = k + 2 ∧ p < x) ∨ (p + x = k + 3 ∧ x < p) then 0 else k + 2) = q :=
      ⟨x, hx, by rw [ite_eq_right hl, he]⟩
    by_cases h0 : q = 0
    · rw [h0, link_symm, link_entry] at h
      by_cases hs : 2 * p < r + 2
      · exact key (k + 2 - p) (by omega) (by rw [link_filler hp (by omega)]; omega)
          (by rw [ite_eq_left (by omega), h0])
      · exact key (k + 3 - p) (by omega) (by rw [link_filler hp (by omega)]; omega)
          (by rw [ite_eq_left (by omega), h0])
    · by_cases h1 : q = k + 2
      · rw [h1, link_symm, link_exit] at h
        by_cases hs : 2 ≤ p ∧ 2 * p ≤ r + 2
        · exact key (k + 3 - p) (by omega) (by rw [link_filler hp (by omega)]; omega)
            (by rw [ite_eq_right (by omega), h1])
        · exact key (k + 2 - p) (by omega) (by rw [link_filler hp (by omega)]; omega)
            (by rw [ite_eq_right (by omega), h1])
      · refine ⟨q, ⟨?_, by omega⟩, by rw [ite_eq_left h]⟩
        rintro rfl
        exact (link_filler hp hp).mp h |>.1 rfl

open Classical in
private theorem regular (hin : ∀ y < N, indeg N A y ≤ k)
    (hbal : ∀ y < N, ((Finset.range N).filter fun z => A y z = true).card = indeg N A y) :
    (gadget k N A).IsRegularOfDegree k := by
  intro v
  have hq : v.val % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
  have hz : v.val / (k + 3) < N := Nat.div_lt_of_lt_mul v.isLt
  have e := Nat.div_add_mod v.val (k + 3)
  have hv : v = ⟨(k + 3) * (v.val / (k + 3)) + v.val % (k + 3), unit_lt hz hq⟩ := Fin.ext e.symm
  have hd := hin _ hz
  rw [hv, degree_eq hz hq, hbal _ hz, ← indeg_eq]
  by_cases h₀ : v.val % (k + 3) = 0
  · rw [h₀, card_entry (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    omega
  · by_cases h₁ : v.val % (k + 3) = k + 2
    · rw [h₁, card_exit (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      omega
    · rw [card_filler (by omega) (by omega), ite_eq_right h₁, ite_eq_right h₀, add_zero, add_zero]

/-! ### Circuits of the digraph and circuits of the graph -/

-- A closed walk of the digraph through each of its vertices once, read from time 0 to time `N`.
private structure Round (N : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → ℕ) : Prop where
  lt : ∀ i ≤ N, v i < N
  inj : ∀ i < N, ∀ j < N, v i = v j → i = j
  arc : ∀ i < N, A (v i) (v (i + 1)) = true
  close : v N = v 0

private theorem link_step {r p : ℕ} (h₁ : 1 ≤ r) (h₂ : r < k) (hp : p < k + 2) :
    link (k := k) r p (p + 1) := by
  by_cases h₀ : p = 0
  · rw [h₀, link_entry]
    omega
  · by_cases h : p = k + 1
    · rw [h, link_symm, link_exit]
      omega
    · rw [link_filler (by omega) (by omega)]
      omega

private theorem Round.one_le_indeg {v : ℕ → ℕ} (hv : Round N A v) {i : ℕ} (hi : i < N) :
    1 ≤ indeg N A (v i) := by
  obtain ⟨j, hj, hji⟩ : ∃ j < N, v (j + 1) = v i := by
    by_cases h : i = 0
    · exact ⟨N - 1, by omega, by rw [Nat.sub_add_cancel (by omega), hv.close, h]⟩
    · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩
  rw [indeg_eq]
  exact Finset.card_pos.mpr ⟨v j, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hv.lt j hj.le), hji ▸ hv.arc j hj⟩⟩

private theorem expand (hN : 0 < N) (hin : ∀ y < N, indeg N A y < k) {v : ℕ → ℕ}
    (hv : Round N A v) : (gadget k N A).IsHamiltonian := by
  have hM : 3 ≤ (k + 3) * N := by nlinarith
  have hq (i : ℕ) : i % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
  have hz (i : Fin ((k + 3) * N)) : i.val / (k + 3) < N := Nat.div_lt_of_lt_mul i.isLt
  let f (i : Fin ((k + 3) * N)) : Fin ((k + 3) * N) :=
    ⟨(k + 3) * v (i.val / (k + 3)) + i.val % (k + 3), unit_lt (hv.lt _ (hz i).le) (hq _)⟩
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨h₁, h₂⟩ := unit_inj (hq _) (hq _) (congrArg Fin.val e)
    have := hv.inj _ (hz i) _ (hz j) h₁
    exact Fin.ext (by rw [← Nat.div_add_mod i.val (k + 3), this, h₂, Nat.div_add_mod])
  have step (i j : Fin ((k + 3) * N)) (h : (j - i).val = 1) : (gadget k N A).Adj (f i) (f j) := by
    rw [adj_iff, keep_unit (hq _) (hq _)]
    have e := Nat.div_add_mod i.val (k + 3)
    have hij : j.val = i.val + 1 ∨ (i.val + 1 = (k + 3) * N ∧ j.val = 0) := by
      rcases lt_or_ge j i with hji | hji
      · rw [Fin.coe_sub_iff_lt.mpr hji] at h; omega
      · rw [Fin.sub_val_of_le hji] at h; omega
    by_cases hi : i.val % (k + 3) = k + 2
    · refine .inr (.inl ⟨hi, ?_⟩)
      have hs : i.val + 1 = (k + 3) * (i.val / (k + 3) + 1) := by rw [mul_add]; omega
      have ha := hv.arc _ (hz i)
      rcases hij with hj | ⟨hj, hj'⟩
      · rw [hj, hs, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega)]
        exact ⟨rfl, ha⟩
      · have hl : i.val / (k + 3) + 1 = N :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 3) (hs.symm.trans hj)
        rw [hl, hv.close] at ha
        rw [hj', Nat.zero_mod, Nat.zero_div]
        exact ⟨rfl, ha⟩
    · have hj : j.val = (k + 3) * (i.val / (k + 3)) + (i.val % (k + 3) + 1) := by
        rcases hij with hj | ⟨hj, hj'⟩
        · omega
        · exfalso
          have h' : (i.val + 1) % (k + 3) = 0 := by rw [hj, Nat.mul_mod_right]
          rw [← e, add_assoc, unit_mod (by have := hq i.val; omega)] at h'
          omega
      have hp : i.val % (k + 3) + 1 < k + 3 := by have := hq i.val; omega
      rw [hj, unit_div hp, unit_mod hp]
      have := hin _ (hv.lt _ (hz i).le)
      have := hv.one_le_indeg (hz i)
      exact .inl ⟨rfl, link_step (by omega) (by omega) (by omega)⟩
  rw [isHamiltonian_iff_cycleGraph_isContained (by simpa using hM), Fintype.card_fin]
  exact ⟨⟨f, fun {i j} h => (cycleGraph_adj'.mp h).elim (fun e => (step j i e).symm) (step i j)⟩,
    inj⟩

-- A Hamiltonian cycle read as a periodic sequence of labels.
private structure Lap (k N : ℕ) (A : ℕ → ℕ → Bool) (u : ℤ → ℕ) : Prop where
  adj : ∀ i, keep k N A (u i) (u (i + 1)) = true ∨ keep k N A (u (i + 1)) (u i) = true
  eq_iff : ∀ i j, u i = u j ↔ (((k + 3) * N : ℕ) : ℤ) ∣ i - j
  lt : ∀ i, u i < (k + 3) * N
  surj : ∀ b < (k + 3) * N, ∃ i, u i = b

private theorem exists_lap (hN : 0 < N) (hg : (gadget k N A).IsHamiltonian) :
    ∃ u, Lap k N A u := by
  have hM : 3 ≤ (k + 3) * N := by nlinarith
  rw [isHamiltonian_iff_cycleGraph_isContained (by simpa using hM), Fintype.card_fin] at hg
  obtain ⟨f⟩ := hg
  have hm (i : ℤ) : 0 ≤ i % ((k + 3) * N : ℕ) ∧ i % ((k + 3) * N : ℕ) < ((k + 3) * N : ℕ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let c (i : ℤ) : Fin ((k + 3) * N) := ⟨(i % ((k + 3) * N : ℕ)).toNat, by have := hm i; omega⟩
  have hc (i j : ℤ) : c i = c j ↔ (((k + 3) * N : ℕ) : ℤ) ∣ i - j := by
    rw [← Int.modEq_iff_dvd, Int.ModEq, Fin.ext_iff]
    have := hm i
    have := hm j
    dsimp only [c]
    omega
  refine ⟨fun i => (f (c i)).val, fun i => ?_, fun i j => ?_, fun i => (f (c i)).isLt,
    fun b hb => ?_⟩
  · rw [← adj_iff]
    apply f.toHom.map_rel
    rw [cycleGraph_adj']
    right
    have h₀ := hm i
    have h₁ : (i + 1) % ((k + 3) * N : ℕ) = (i % ((k + 3) * N : ℕ) + 1) % ((k + 3) * N : ℕ) :=
      (Int.emod_add_emod i _ 1).symm
    by_cases h : i % ((k + 3) * N : ℕ) + 1 < ((k + 3) * N : ℕ)
    · rw [Int.emod_eq_of_lt (by omega) h] at h₁
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp only [c]; omega))]
      dsimp only [c]
      omega
    · rw [show i % ((k + 3) * N : ℕ) + 1 = ((k + 3) * N : ℕ) by omega, Int.emod_self] at h₁
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp only [c]; omega))]
      dsimp only [c]
      omega
  · rw [← hc]
    exact ⟨fun h => f.injective (Fin.ext h), fun h => by rw [h]⟩
  · obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp f.injective) ⟨b, hb⟩
    refine ⟨a.val, ?_⟩
    have : c a.val = a := Fin.ext (by
      dsimp only [c]
      rw [Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega)]
      omega)
    rw [this]
    exact congrArg Fin.val ha

private theorem Lap.reverse {u : ℤ → ℕ} (h : Lap k N A u) : Lap k N A fun i => u (-i) where
  adj i := by
    have := h.adj (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at this
    exact this.symm
  eq_iff i j := by rw [h.eq_iff, ← dvd_neg]; ring_nf
  lt i := h.lt _
  surj b hb := by
    obtain ⟨i, hi⟩ := h.surj b hb
    exact ⟨-i, by rw [neg_neg, hi]⟩

private theorem Lap.eq_of_near {u : ℤ → ℕ} (h : Lap k N A u) {i j : ℤ} (hij : u i = u j)
    (h₁ : i < j + ((k + 3) * N : ℕ)) (h₂ : j < i + ((k + 3) * N : ℕ)) : i = j := by
  obtain ⟨d, hd⟩ := (h.eq_iff i j).mp hij
  have : d = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hd' | hd' <;> nlinarith
  rw [this, mul_zero] at hd
  omega

private theorem Lap.window {u : ℤ → ℕ} (h : Lap k N A u) {b : ℕ} (hb : b < (k + 3) * N) (c : ℤ) :
    ∃ i, c ≤ i ∧ i < c + ((k + 3) * N : ℕ) ∧ u i = b := by
  obtain ⟨i, hi⟩ := h.surj b hb
  have h₁ := Int.emod_nonneg (i - c) (show (((k + 3) * N : ℕ) : ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (i - c) (show 0 < (((k + 3) * N : ℕ) : ℤ) by omega)
  refine ⟨c + (i - c) % ((k + 3) * N : ℕ), by omega, by omega, ?_⟩
  rw [← hi, h.eq_iff, show c + (i - c) % ((k + 3) * N : ℕ) - i =
    -((i - c) - (i - c) % ((k + 3) * N : ℕ)) by ring, dvd_neg]
  exact Int.dvd_self_sub_emod

-- The label `a` is a filler vertex of the unit `y`.
private def Mid (k y a : ℕ) : Prop := a / (k + 3) = y ∧ 1 ≤ a % (k + 3) ∧ a % (k + 3) ≤ k + 1

private theorem Mid.next {y a b : ℕ} (ha : Mid k y a)
    (h : keep k N A a b = true ∨ keep k N A b a = true) :
    Mid k y b ∨ b = (k + 3) * y ∨ b = (k + 3) * y + (k + 2) := by
  obtain ⟨rfl, h₁, h₂⟩ := ha
  have hb := Nat.div_add_mod b (k + 3)
  have hq : b % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
  rw [keep_iff, keep_iff] at h
  have he : a / (k + 3) = b / (k + 3) := by omega
  rw [he]
  unfold Mid
  omega

private theorem exit_next {y b : ℕ} (hb : b < (k + 3) * N)
    (h : keep k N A ((k + 3) * y + (k + 2)) b = true ∨
      keep k N A b ((k + 3) * y + (k + 2)) = true) :
    Mid k y b ∨ ∃ z < N, b = (k + 3) * z ∧ A y z = true := by
  have hb' := Nat.div_add_mod b (k + 3)
  have hq : b % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
  rw [← hb', keep_unit (by omega) hq] at h
  rcases h with ⟨h, h'⟩ | ⟨-, h, h'⟩ | ⟨h, -⟩
  · rw [link_exit] at h'
    exact .inl ⟨h.symm, by omega⟩
  · exact .inr ⟨_, Nat.div_lt_of_lt_mul hb, by omega, h'⟩
  · omega

private theorem Mid.eq {y a : ℕ} (h : Mid k y a) : a = (k + 3) * y + a % (k + 3) := by
  obtain ⟨rfl, -⟩ := h
  exact (Nat.div_add_mod _ _).symm

private theorem mid_label {y p : ℕ} (h₁ : 1 ≤ p) (h₂ : p ≤ k + 1) : Mid k y ((k + 3) * y + p) := by
  rw [Mid, unit_div (by omega), unit_mod (by omega)]
  exact ⟨rfl, h₁, h₂⟩

private theorem not_mid_entry {y z : ℕ} : ¬ Mid k z ((k + 3) * y) := by
  rw [Mid, Nat.mul_mod_right]
  omega

private theorem not_mid_exit {y z : ℕ} : ¬ Mid k z ((k + 3) * y + (k + 2)) := by
  rw [Mid, unit_mod (by omega)]
  omega

-- A run of consecutive times inside one filler lasts at most `k + 1` steps.
private theorem Lap.run_le {u : ℤ → ℕ} (h : Lap k N A u) {y : ℕ} {a b : ℤ}
    (hab : b ≤ a + ((k + 3) * N : ℕ)) (hm : ∀ i, a < i → i < b → Mid k y (u i)) :
    b - a - 1 ≤ k + 1 := by
  have hc : (Finset.Ioo a b).card ≤ (Finset.Icc 1 (k + 1)).card := by
    apply Finset.card_le_card_of_injOn fun i => u i % (k + 3)
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_Ioo] at hi
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (hm i hi.1 hi.2).2)
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
      dsimp only at hij
      refine h.eq_of_near ?_ (by omega) (by omega)
      rw [(hm i hi.1 hi.2).eq, (hm j hj.1 hj.2).eq, hij]
  rw [Int.card_Ioo, Nat.card_Icc] at hc
  omega

-- The sequence `u` crosses the filler of `y` between the times `i` and `i + (k + 2)`,
-- from the label `s` to the label `t`.
private structure Cross (k y s t : ℕ) (u : ℤ → ℕ) (i : ℤ) : Prop where
  start : u i = s
  stop : u (i + (k + 2)) = t
  mid : ∀ j, i < j → j < i + (k + 2) → Mid k y (u j)
  cover : ∀ a, Mid k y a → ∃ j, i < j ∧ j < i + (k + 2) ∧ u j = a

-- The filler touches the rest of the graph only at its entry and its exit. So a tour, which
-- also visits another unit, runs through the whole filler once, from one of them to the other.
private theorem Lap.cross {u : ℤ → ℕ} (h : Lap k N A u) (hN : 2 ≤ N) {y : ℕ} (hy : y < N) :
    ∃ i, Cross k y ((k + 3) * y) ((k + 3) * y + (k + 2)) u i ∨
      Cross k y ((k + 3) * y + (k + 2)) ((k + 3) * y) u i := by
  have hM : 2 * (k + 3) ≤ (k + 3) * N := by nlinarith
  set M := (k + 3) * N
  have hent : (k + 3) * y < M := unit_lt (p := 0) hy (by omega)
  obtain ⟨c, -, -, hc⟩ := h.window (unit_lt (p := 1) hy (by omega)) 0
  have hcm : Mid k y (u c) := hc ▸ mid_label le_rfl (by omega)
  obtain ⟨e, he₁, he₂, he⟩ := h.window hent c
  have hf : ∃ n : ℕ, ¬ Mid k y (u (c + n)) :=
    ⟨(e - c).toNat, by rw [show c + ((e - c).toNat : ℤ) = e by omega, he]; exact not_mid_entry⟩
  have hb : ∃ n : ℕ, ¬ Mid k y (u (c - n)) := by
    refine ⟨(c - e + M).toNat, ?_⟩
    rw [show c - ((c - e + M).toNat : ℤ) = e - M by omega,
      (h.eq_iff (e - M) e).mpr ⟨-1, by ring⟩, he]
    exact not_mid_entry
  classical
  have hf₀ : Nat.find hf ≠ 0 := fun h0 => Nat.find_spec hf (by rw [h0]; simpa using hcm)
  have hb₀ : Nat.find hb ≠ 0 := fun h0 => Nat.find_spec hb (by rw [h0]; simpa using hcm)
  have hf₁ : Nat.find hf ≤ (e - c).toNat := Nat.find_min' hf (by
    rw [show c + ((e - c).toNat : ℤ) = e by omega, he]; exact not_mid_entry)
  have hb₁ : Nat.find hb ≤ (c - e + M).toNat := Nat.find_min' hb (by
    rw [show c - ((c - e + M).toNat : ℤ) = e - M by omega,
      (h.eq_iff (e - M) e).mpr ⟨-1, by ring⟩, he]
    exact not_mid_entry)
  set b : ℤ := c + Nat.find hf with hbdef
  set a : ℤ := c - Nat.find hb with hadef
  have hmid : ∀ i, a < i → i < b → Mid k y (u i) := by
    intro i hi hi'
    by_contra hne
    rcases le_or_gt c i with hci | hci
    · exact Nat.find_min hf (m := (i - c).toNat) (by omega)
        (by rwa [show c + ((i - c).toNat : ℤ) = i by omega])
    · exact Nat.find_min hb (m := (c - i).toNat) (by omega)
        (by rwa [show c - ((c - i).toNat : ℤ) = i by omega])
  have hlen := h.run_le (show b ≤ a + M by omega) hmid
  have hb' : u b = (k + 3) * y ∨ u b = (k + 3) * y + (k + 2) := by
    have := (hmid (b - 1) (by omega) (by omega)).next (h.adj (b - 1))
    rw [sub_add_cancel] at this
    exact this.resolve_left (Nat.find_spec hf)
  have ha' : u a = (k + 3) * y ∨ u a = (k + 3) * y + (k + 2) :=
    ((hmid (a + 1) (by omega) (by omega)).next (h.adj a).symm).resolve_left (Nat.find_spec hb)
  have hne : u a ≠ u b := fun hab => by
    have := h.eq_of_near hab (by omega) (by omega)
    omega
  -- Neither end recurs before time `a + M`, so a second run through the filler would last
  -- from `b` to `a + M`.
  have hout : ∀ d, b < d → d < a + M → ¬ Mid k y (u d) := by
    intro d hd hd' hdm
    have stop {i : ℤ} (hi : b < i) (hi' : i < a + M) (hm : Mid k y (u i) ∨ u i = (k + 3) * y ∨
        u i = (k + 3) * y + (k + 2)) : Mid k y (u i) := by
      refine hm.resolve_right fun hx => ?_
      have : u i = u a ∨ u i = u b := by omega
      rcases this with h' | h' <;> have := h.eq_of_near h' (by omega) (by omega) <;> omega
    have up (n : ℕ) (hn : d + n < a + M) : Mid k y (u (d + n)) := by
      induction n with
      | zero => simpa using hdm
      | succ n ih =>
        have := (ih (by omega)).next (h.adj (d + n))
        rw [add_assoc] at this
        exact_mod_cast stop (by omega) (by omega) this
    have down (n : ℕ) (hn : b < d - n) : Mid k y (u (d - n)) := by
      induction n with
      | zero => simpa using hdm
      | succ n ih =>
        have := h.adj (d - (n + 1 : ℕ))
        rw [show d - ((n + 1 : ℕ) : ℤ) + 1 = d - n by omega] at this
        exact stop (by omega) (by omega) ((ih (by omega)).next this.symm)
    have := h.run_le (a := b) (b := a + M) (y := y) (by omega) fun i hi hi' => by
      rcases le_or_gt d i with hdi | hdi
      · have := up (i - d).toNat (by omega)
        rwa [show d + ((i - d).toNat : ℤ) = i by omega] at this
      · have := down (d - i).toNat (by omega)
        rwa [show d - ((d - i).toNat : ℤ) = i by omega] at this
    omega
  have hcov : ∀ x, Mid k y x → ∃ j, a < j ∧ j < b ∧ u j = x := by
    intro x hx
    obtain ⟨i, hi, hi', rfl⟩ := h.window (b := x) (by
      rw [hx.eq]; exact unit_lt hy (Nat.mod_lt _ (by omega))) a
    refine ⟨i, lt_of_le_of_ne hi ?_, ?_, rfl⟩
    · rintro rfl
      exact Nat.find_spec hb hx
    · by_contra hib
      rcases eq_or_lt_of_le (not_lt.mp hib) with rfl | hlt
      · exact Nat.find_spec hf hx
      · exact hout i hlt hi' hx
  have hlen' : k + 1 ≤ b - a - 1 := by
    have : (Finset.Icc 1 (k + 1)).card ≤ ((Finset.Ioo a b).image fun i => u i % (k + 3)).card := by
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_Icc] at hp
      obtain ⟨j, hj, hj', hu⟩ := hcov _ (mid_label hp.1 hp.2)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj, hj'⟩, by
        rw [hu, unit_mod (by omega)]⟩
    have := this.trans Finset.card_image_le
    rw [Int.card_Ioo, Nat.card_Icc] at this
    omega
  have hb2 : a + (k + 2) = b := by omega
  refine ⟨a, ?_⟩
  rcases ha' with ha' | ha'
  · exact .inl ⟨ha', by rw [hb2]; omega, by rwa [hb2], by rwa [hb2]⟩
  · exact .inr ⟨ha', by rw [hb2]; omega, by rwa [hb2], by rwa [hb2]⟩

private theorem Lap.shift {u : ℤ → ℕ} (h : Lap k N A u) {i j : ℤ} (hij : u i = u j) (n : ℤ) :
    u (i + n) = u (j + n) := by
  rw [h.eq_iff] at hij ⊢
  rwa [add_sub_add_right_eq_sub]

-- A tour that crosses the unit `y` forwards crosses the next unit forwards too.
private theorem Lap.follow {u : ℤ → ℕ} (h : Lap k N A u) (hN : 2 ≤ N) {y : ℕ} {i : ℤ}
    (hc : Cross k y ((k + 3) * y) ((k + 3) * y + (k + 2)) u i) :
    ∃ z < N, A y z = true ∧
      Cross k z ((k + 3) * z) ((k + 3) * z + (k + 2)) u (i + (k + 3)) := by
  have hM : 2 * (k + 3) ≤ (k + 3) * N := by nlinarith
  have ha := h.adj (i + (k + 2))
  rw [hc.stop, show i + ((k : ℤ) + 2) + 1 = i + (k + 3) by ring] at ha
  rcases exit_next (h.lt _) ha with hm | ⟨z, hz, he, hyz⟩
  · obtain ⟨j, hj, hj', hu⟩ := hc.cover _ hm
    have := h.eq_of_near hu (by omega) (by omega)
    omega
  refine ⟨z, hz, hyz, ?_⟩
  obtain ⟨i', hi' | hi'⟩ := h.cross hN hz
  · have hs := h.shift (hi'.start.trans he.symm)
    have back (j : ℤ) : u (j - i' + (i + (k + 3))) = u j := by
      rw [add_comm, ← hs]
      congr 1
      ring
    refine ⟨he, by rw [← hs, hi'.stop], fun j hj hj' => ?_, fun a ha => ?_⟩
    · have := hi'.mid (j - (i + (k + 3)) + i') (by omega) (by omega)
      rwa [← back, show j - (i + (k + 3)) + i' - i' + (i + ((k : ℤ) + 3)) = j by ring] at this
    · obtain ⟨j, hj, hj', hu⟩ := hi'.cover a ha
      exact ⟨j - i' + (i + (k + 3)), by omega, by omega, by rw [back, hu]⟩
  · have hs := h.shift (hi'.stop.trans he.symm) (-1)
    have := hi'.mid (i' + (k + 2) + -1) (by omega) (by omega)
    rw [hs, show i + ((k : ℤ) + 3) + -1 = i + (k + 2) by ring, hc.stop] at this
    exact absurd this not_mid_exit

private theorem contract (hN : 2 ≤ N) (hg : (gadget k N A).IsHamiltonian) {y : ℕ} (hy : y < N) :
    ∃ v, Round N A v ∧ v 0 = y := by
  obtain ⟨u, i, h, hi⟩ : ∃ u i, Lap k N A u ∧
      Cross k y ((k + 3) * y) ((k + 3) * y + (k + 2)) u i := by
    obtain ⟨u, h⟩ := exists_lap (by omega) hg
    obtain ⟨i, hi | hi⟩ := h.cross hN hy
    · exact ⟨u, i, h, hi⟩
    · refine ⟨_, -(i + (k + 2)), h.reverse, by rw [neg_neg, hi.stop], ?_, fun j hj hj' => ?_,
        fun a ha => ?_⟩
      · rw [show -(-(i + ((k : ℤ) + 2)) + (k + 2)) = i by ring, hi.start]
      · exact hi.mid _ (by omega) (by omega)
      · obtain ⟨j, hj, hj', hu⟩ := hi.cover a ha
        exact ⟨-j, by omega, by omega, by rw [neg_neg, hu]⟩
  have hpos : 0 < k + 3 := by omega
  let v (n : ℕ) := u (i + (k + 3) * n) / (k + 3)
  have run (n : ℕ) : v n < N ∧ Cross k (v n) ((k + 3) * v n) ((k + 3) * v n + (k + 2)) u
      (i + (k + 3) * n) := by
    induction n with
    | zero =>
      have : v 0 = y := by simp [v, hi.start, Nat.mul_div_cancel_left _ hpos]
      rw [this]
      simpa using ⟨hy, hi⟩
    | succ n ih =>
      obtain ⟨z, hz, -, hc⟩ := h.follow hN ih.2
      rw [show i + ((k : ℤ) + 3) * n + (k + 3) = i + (k + 3) * (n + 1 : ℕ) by push_cast; ring] at hc
      have : v (n + 1) = z := by
        simp only [v, hc.start, Nat.mul_div_cancel_left _ hpos]
      rw [this]
      exact ⟨hz, hc⟩
  refine ⟨v, ⟨fun n _ => (run n).1, fun n hn m hm he => ?_, fun n _ => ?_, ?_⟩, ?_⟩
  · have := h.eq_of_near (i := i + (k + 3) * n) (j := i + (k + 3) * m)
      (by rw [(run n).2.start, (run m).2.start, he]) (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    have : (n : ℤ) = m := by nlinarith
    exact_mod_cast this
  · obtain ⟨z, hz, ha, hc⟩ := h.follow hN (run n).2
    rw [show i + ((k : ℤ) + 3) * n + (k + 3) = i + (k + 3) * (n + 1 : ℕ) by push_cast; ring] at hc
    have : v (n + 1) = z := by
      simp only [v, hc.start, Nat.mul_div_cancel_left _ hpos]
    rwa [this]
  · dsimp only [v]
    rw [(h.eq_iff (i + (k + 3) * N) (i + (k + 3) * (0 : ℕ))).mpr ⟨1, by push_cast; ring⟩]
  · simp [v, hi.start, Nat.mul_div_cancel_left _ hpos]

end Units

/-! ### Balancing the digraph of a Hamiltonian path instance -/

private abbrev Edges := List (ℕ × ℕ)

section Balance

variable (s t : ℕ) (es : Edges)

-- The digraph closed up by the arc from `t` to `s`, the only arc into `s`.
private def closed (w z : ℕ) : Bool :=
  if z = s then decide (w = t) else decide ((w, z) ∈ es)

-- The vertices below `s` are kept. A vertex `w ≥ s` becomes a chain of three, the
-- numbers `s + 3 * (w - s) + c` for `c = 0, 1, 2`.
private def own (y : ℕ) : ℕ := if y < s then y else s + (y - s) / 3

private def chain (w c : ℕ) : ℕ := s + 3 * (w - s) + c

-- The spare arcs, from the first copy of `v` to the last copy of `u`. No circuit uses them,
-- because the middle copy of `v` can only be entered from the first one.
private def spare (v u : ℕ) : Bool :=
  (decide (v = u) && (!decide (v = s) && !decide (v = t))) ||
  ((decide (v = t) && (decide (u = s) && !decide (s = t))) ||
  ((decide (u = v + 1) || decide (v = u + 1)) &&
    es.any fun e => decide (e.1 = u) && (decide (e.2 < s) && decide ((e.2, v) ∈ es))))

-- The arcs of the split digraph: from an exit copy to an entry copy, along a chain, and spare.
private def split (y z : ℕ) : Bool :=
  ((decide (y < s) || decide ((y - s) % 3 = 2)) &&
    ((decide (z < s) || decide ((z - s) % 3 = 0)) && closed s t es (own s y) (own s z))) ||
  ((decide (s ≤ y) && (decide ((y - s) % 3 < 2) && decide (z = y + 1))) ||
  ((decide (s ≤ y) && decide ((y - s) % 3 = 0)) &&
    ((decide (s ≤ z) && decide ((z - s) % 3 = 2)) && spare s t es (own s y) (own s z))))

-- The number of vertices of the split digraph.
private def size (n : ℕ) : ℕ := s + 3 * (n - s)

-- The copies of the vertex `w` in the order of a circuit.
private def block (w : ℕ) : List ℕ :=
  if w < s then [w] else [chain s w 0, chain s w 1, chain s w 2]

variable {s t es}

private theorem split_iff {y z : ℕ} : split s t es y z = true ↔
    ((y < s ∨ (y - s) % 3 = 2) ∧ (z < s ∨ (z - s) % 3 = 0) ∧
      closed s t es (own s y) (own s z) = true) ∨
    (s ≤ y ∧ (y - s) % 3 < 2 ∧ z = y + 1) ∨
    ((s ≤ y ∧ (y - s) % 3 = 0) ∧ (s ≤ z ∧ (z - s) % 3 = 2) ∧
      spare s t es (own s y) (own s z) = true) := by
  simp only [split, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem own_chain {w c : ℕ} (hw : s ≤ w) (hc : c < 3) : own s (chain s w c) = w := by
  unfold own chain
  split_ifs <;> omega

private theorem own_of_lt {y : ℕ} (hy : y < s) : own s y = y := by
  rw [own, ite_eq_left hy]

private theorem chain_mod {w c : ℕ} (hc : c < 3) : (chain s w c - s) % 3 = c := by
  unfold chain
  omega

private theorem le_chain {w c : ℕ} : s ≤ chain s w c := by
  unfold chain
  omega

private theorem chain_lt {n w c : ℕ} (hw : s ≤ w) (hn : w < n) (hc : c < 3) :
    chain s w c < size s n := by
  unfold chain size
  omega

private theorem own_lt {n y : ℕ} (hs : s < n) (hy : y < size s n) : own s y < n := by
  unfold size at hy
  unfold own
  split_ifs <;> omega

private theorem mem_block {w y : ℕ} : y ∈ block s w ↔ own s y = w := by
  unfold block own chain
  split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

private theorem block_nodup (w : ℕ) : (block s w).Nodup := by
  unfold block chain
  split_ifs <;> simp

private theorem block_ne_nil (w : ℕ) : block s w ≠ [] := by
  unfold block
  split_ifs <;> simp

private theorem block_chain (w : ℕ) : (block s w).IsChain fun y z => split s t es y z = true := by
  unfold block
  split_ifs with h
  · exact List.isChain_singleton _
  · rw [List.isChain_cons_cons, List.isChain_cons_cons]
    have step (c) (hc : c < 2) : split s t es (chain s w c) (chain s w (c + 1)) = true :=
      split_iff.mpr (.inr (.inl ⟨le_chain, by rw [chain_mod (by omega)]; exact hc, rfl⟩))
    exact ⟨step 0 (by omega), step 1 (by omega), List.isChain_singleton _⟩

private theorem block_link (w z : ℕ) :
    (∀ x ∈ (block s w).getLast?, ∀ y ∈ (block s z).head?, split s t es x y = true) ↔
      closed s t es w z = true := by
  have hx : ∃ x, (block s w).getLast? = some x ∧ (x < s ∨ (x - s) % 3 = 2) ∧ own s x = w := by
    unfold block
    split_ifs with h
    · exact ⟨w, rfl, .inl h, own_of_lt h⟩
    · exact ⟨_, rfl, .inr (chain_mod (by omega)), own_chain (by omega) (by omega)⟩
  have hy : ∃ y, (block s z).head? = some y ∧ (y < s ∨ (y - s) % 3 = 0) ∧ own s y = z := by
    unfold block
    split_ifs with h
    · exact ⟨z, rfl, .inl h, own_of_lt h⟩
    · exact ⟨_, rfl, .inr (chain_mod (by omega)), own_chain (by omega) (by omega)⟩
  obtain ⟨x, hx, hx', hxw⟩ := hx
  obtain ⟨y, hy, hy', hyz⟩ := hy
  simp only [hx, hy, Option.mem_some_iff, forall_eq']
  rw [split_iff, hxw, hyz]
  refine ⟨fun h => ?_, fun h => .inl ⟨hx', hy', h⟩⟩
  rcases h with h | h | h
  · exact h.2.2
  · omega
  · omega

private theorem blocks_chain (p : List ℕ) :
    (p.flatMap (block s)).IsChain (fun y z => split s t es y z = true) ↔
      p.IsChain fun w z => closed s t es w z = true := by
  rw [List.flatMap_def, List.isChain_flatten (by simp [block_ne_nil]), List.isChain_map]
  simp only [block_link, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨And.right, fun h => ⟨fun w _ => block_chain w, h⟩⟩

private theorem blocks_nodup {p : List ℕ} (hp : p.Nodup) : (p.flatMap (block s)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun w _ => block_nodup w, hp.imp fun {w z} hne => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro y hy hz
  exact hne ((mem_block.mp hy).symm.trans (mem_block.mp hz))

private theorem mem_blocks {p : List ℕ} {y : ℕ} : y ∈ p.flatMap (block s) ↔ own s y ∈ p := by
  simp only [List.mem_flatMap, mem_block]
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun h => ⟨_, h, rfl⟩⟩

private theorem closed_iff {n : ℕ} {p : List ℕ} : IsHamPath n es s t p ↔
    p.Nodup ∧ (∀ w, w ∈ p ↔ w < n) ∧ p.head? = some s ∧
      (p ++ [s]).IsChain fun w z => closed s t es w z = true := by
  have hmem {p : List ℕ} (hd : p.Nodup) :
      (p.length = n ∧ ∀ w ∈ p, w < n) ↔ ∀ w, w ∈ p ↔ w < n := by
    constructor
    · rintro ⟨hl, hlt⟩ w
      have hsub : p ⊆ List.range n := fun w hw => List.mem_range.mpr (hlt w hw)
      have := (hd.subperm hsub).perm_of_length_le (by rw [List.length_range, hl])
      rw [this.mem_iff, List.mem_range]
    · intro h
      have := (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr fun w =>
        (h w).trans List.mem_range.symm
      exact ⟨by rw [this.length_eq, List.length_range], fun w hw => (h w).mp hw⟩
  rw [IsHamPath]
  refine and_congr_right fun hd => ?_
  rw [← and_assoc, hmem hd]
  refine and_congr_right fun hm => and_congr_right fun hh => ?_
  have hp : p ≠ [] := by rintro rfl; simp at hh
  rw [List.head?_eq_some_head hp, List.head_eq_getElem, Option.some.injEq] at hh
  have hne (i : ℕ) (hi : i + 1 < p.length) : p[i + 1] ≠ s := by
    rw [← hh, ne_eq, hd.getElem_inj_iff]
    omega
  rw [List.isChain_append, List.getLast?_eq_some_getLast hp]
  simp only [List.isChain_singleton, List.head?_cons, Option.mem_some_iff, forall_eq', true_and,
    Option.some.injEq, closed, ite_true, decide_eq_true_eq]
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [ite_eq_right (hne i hi), decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h, (hm _).mp (List.getElem_mem _), (hm _).mp (List.getElem_mem _)⟩⟩

private theorem Round.surj {N : ℕ} {A : ℕ → ℕ → Bool} {v : ℕ → ℕ} (hv : Round N A v) {y : ℕ}
    (hy : y < N) : ∃ i < N, v i = y := by
  have hi : Function.Injective fun i : Fin N => (⟨v i, hv.lt i i.isLt.le⟩ : Fin N) :=
    fun i j h => Fin.ext (hv.inj i i.isLt j j.isLt (congrArg Fin.val h))
  obtain ⟨i, h⟩ := Finite.surjective_of_injective hi ⟨y, hy⟩
  exact ⟨i, i.isLt, congrArg Fin.val h⟩

private theorem round_of_path {n : ℕ} (hs : s < n) {p : List ℕ} (hp : IsHamPath n es s t p) :
    ∃ v, Round (size s n) (split s t es) v := by
  obtain ⟨hd, hm, hh, hc⟩ := closed_iff.mp hp
  let q := p.flatMap (block s)
  have hqm (y : ℕ) : y ∈ q ↔ y < size s n := by
    rw [mem_blocks, hm]
    exact ⟨fun h => by unfold own at h; unfold size; split_ifs at h <;> omega, own_lt hs⟩
  have hql : q.length = size s n := by
    rw [((List.perm_ext_iff_of_nodup (blocks_nodup hd) List.nodup_range).mpr fun y =>
      (hqm y).trans List.mem_range.symm).length_eq, List.length_range]
  have hqc : (q ++ [chain s s 0]).IsChain fun y z => split s t es y z = true := by
    refine ((blocks_chain (p ++ [s])).mpr hc).prefix ?_
    rw [List.flatMap_append, List.prefix_append_right_inj]
    simp [block]
  have hl : (q ++ [chain s s 0]).length = size s n + 1 := by simp [hql]
  have hpos : 0 < size s n := by unfold size; omega
  have h0 : q[0]'(by omega) = chain s s 0 := by
    obtain ⟨p', rfl⟩ : ∃ p', p = s :: p' := by
      cases p with
      | nil => simp at hh
      | cons a p' => exact ⟨p', by simpa using hh⟩
    simp [q, block]
  let v (i : ℕ) := (q ++ [chain s s 0]).getD i 0
  have hv (i : ℕ) (hi : i < size s n) : v i = q[i]'(by omega) := by
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
  have hv' : v (size s n) = chain s s 0 := by
    simp only [v]
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
    simp
  refine ⟨v, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hi with h | rfl
    · rw [hv i h]
      exact (hqm _).mp (List.getElem_mem _)
    · rw [hv']
      exact chain_lt le_rfl hs (by omega)
  · rw [hv i hi, hv j hj] at h
    exact (blocks_nodup hd).getElem_inj_iff.mp h
  · simp only [v]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.isChain_iff_getElem.mp hqc i (by omega)
  · rw [hv', hv 0 hpos, h0]

private theorem path_of_round {n : ℕ} (hs : s < n) {v : ℕ → ℕ}
    (hv : Round (size s n) (split s t es) v) (h0 : v 0 = chain s s 0) :
    ∃ p, IsHamPath n es s t p := by
  have hmod : (v 0 - s) % 3 = 0 ∧ s ≤ v 0 := by rw [h0]; exact ⟨chain_mod (by omega), le_chain⟩
  -- The middle copy of a row vertex comes right after the first one, and the last one next.
  have mid {i : ℕ} (hi : i < size s n) (hy : s ≤ v i ∧ (v i - s) % 3 = 0) :
      i + 1 < size s n ∧ v (i + 1) = v i + 1 := by
    have hlt := hv.lt i hi.le
    obtain ⟨j, hj, he⟩ := hv.surj (y := v i + 1) (by unfold size at hlt ⊢; omega)
    have hj0 : j ≠ 0 := by rintro rfl; omega
    have ha := hv.arc (j - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), he, split_iff] at ha
    have : v (j - 1) = v i := by omega
    have := hv.inj _ (by omega) _ hi this
    obtain rfl : j = i + 1 := by omega
    exact ⟨hj, he⟩
  have last {i : ℕ} (hi : i < size s n) (hy : s ≤ v i ∧ (v i - s) % 3 = 1) :
      i + 1 < size s n ∧ v (i + 1) = v i + 1 := by
    have ha := hv.arc i hi
    rw [split_iff] at ha
    have he : v (i + 1) = v i + 1 := by omega
    refine ⟨lt_of_le_of_ne hi fun h => ?_, he⟩
    rw [h, hv.close] at he
    omega
  have next {i : ℕ} (hi : i < size s n) (hy : v i < s ∨ (v i - s) % 3 = 2) :
      v (i + 1) < s ∨ (v (i + 1) - s) % 3 = 0 := by
    have ha := hv.arc i hi
    rw [split_iff] at ha
    rcases ha with h | h | h
    · exact h.2.1
    · omega
    · omega
  have read (m : ℕ) : ∀ i, i + m = size s n → (m = 0 ∨ v i < s ∨ (v i - s) % 3 = 0) →
      ∃ p : List ℕ, (List.range' i m).map v = p.flatMap (block s) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hm hy
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact ⟨[], rfl⟩
      have hi : i < size s n := by omega
      by_cases hlt : v i < s
      · obtain ⟨p, hp⟩ := ih (m - 1) (by omega) (i + 1) (by omega) (.inr (next hi (.inl hlt)))
        refine ⟨v i :: p, ?_⟩
        rw [show m = m - 1 + 1 by omega, List.range'_succ, List.map_cons, hp, List.flatMap_cons,
          block, ite_eq_left hlt]
        rfl
      · have hy' : s ≤ v i ∧ (v i - s) % 3 = 0 := by omega
        obtain ⟨h₁, e₁⟩ := mid hi hy'
        obtain ⟨h₂, e₂⟩ := last h₁ (by omega)
        obtain ⟨p, hp⟩ := ih (m - 3) (by omega) (i + 1 + 1 + 1) (by omega)
          (.inr (next h₂ (by omega)))
        refine ⟨own s (v i) :: p, ?_⟩
        have hb : block s (own s (v i)) = [v i, v (i + 1), v (i + 1 + 1)] := by
          rw [e₂, e₁, block, own, ite_eq_right hlt, ite_eq_right (by omega)]
          simp only [chain, List.cons.injEq, and_true]
          omega
        rw [show m = m - 3 + 1 + 1 + 1 by omega, List.range'_succ, List.range'_succ,
          List.range'_succ, List.map_cons, List.map_cons, List.map_cons, hp, List.flatMap_cons, hb]
        rfl
  obtain ⟨p, hp⟩ := read (size s n) 0 (by omega) (.inr (.inr hmod.1))
  rw [← List.range_eq_range'] at hp
  have hqm (y : ℕ) : own s y ∈ p ↔ y < size s n := by
    rw [← mem_blocks, ← hp, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hv.lt i (List.mem_range.mp hi).le
    · intro h
      obtain ⟨i, hi, he⟩ := hv.surj h
      exact ⟨i, List.mem_range.mpr hi, he⟩
  have hqd : (p.flatMap (block s)).Nodup := by
    rw [← hp, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj h
    exact hv.inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  have hpos : 0 < size s n := by unfold size; omega
  refine ⟨p, closed_iff.mpr ⟨?_, fun w => ?_, ?_, ?_⟩⟩
  · refine (List.nodup_flatMap.mp hqd).2.imp fun {w z} hdj hwz => ?_
    subst hwz
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (block_ne_nil (s := s) w)
    exact List.disjoint_left.mp hdj hy hy
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (block_ne_nil (s := s) w)
    rw [← mem_block.mp hy, hqm]
    refine ⟨own_lt hs, fun h => ?_⟩
    unfold own at h
    unfold size
    split_ifs at h <;> omega
  · have hh := congrArg List.head? hp
    rw [show size s n = size s n - 1 + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.head?_cons, h0] at hh
    cases p with
    | nil => simp at hh
    | cons w p =>
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (block_ne_nil w)] at hh
      have := mem_block.mp (List.mem_of_mem_head? hh.symm)
      rw [own_chain le_rfl (by omega)] at this
      rw [List.head?_cons, this]
  · rw [← blocks_chain, List.flatMap_append, ← hp, List.isChain_append]
    have hall : ((List.range (size s n)).map v ++ [chain s s 0]).IsChain
        fun y z => split s t es y z = true := by
      have : (List.range (size s n)).map v ++ [chain s s 0] =
          (List.range (size s n + 1)).map v := by
        rw [List.range_succ, List.map_append, List.map_singleton, hv.close, h0]
      rw [this, List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_range] at hi
      simp only [List.getElem_range]
      exact hv.arc i (by omega)
    rw [List.isChain_append] at hall
    refine ⟨hall.1, ?_, ?_⟩
    · rw [List.flatMap_singleton]
      exact block_chain s
    · have : ([s].flatMap (block s)).head? = [chain s s 0].head? := by simp [block]
      rw [this]
      exact hall.2.2

/-! ### Degrees in the split digraph -/

private def outdeg (N : ℕ) (A : ℕ → ℕ → Bool) (y : ℕ) : ℕ :=
  ((Finset.range N).filter fun z => A y z = true).card

private theorem sum_size (n : ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ Finset.range (size s n), f y = ∑ j ∈ Finset.range s, f j +
      ∑ i ∈ Finset.range (n - s), (f (chain s (s + i) 0) + f (chain s (s + i) 1) +
        f (chain s (s + i) 2)) := by
  rw [size, Finset.sum_range_add]
  congr 1
  induction n - s with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [chain, Nat.add_sub_cancel_left, add_assoc, add_zero]

private theorem sum_vertices {n : ℕ} (hs : s ≤ n) (f : ℕ → ℕ) :
    ∑ z ∈ Finset.range n, f z =
      ∑ j ∈ Finset.range s, f j + ∑ i ∈ Finset.range (n - s), f (s + i) := by
  conv_lhs => rw [show n = s + (n - s) by omega]
  rw [Finset.sum_range_add]

private theorem split_exit {y z : ℕ} (hy : y < s ∨ (y - s) % 3 = 2) : split s t es y z = true ↔
    (z < s ∨ (z - s) % 3 = 0) ∧ closed s t es (own s y) (own s z) = true := by
  rw [split_iff]
  refine ⟨fun h => ?_, fun h => .inl ⟨hy, h⟩⟩
  rcases h with h | h | h
  · exact h.2
  · omega
  · omega

private theorem split_first {w z : ℕ} (hw : s ≤ w) : split s t es (chain s w 0) z = true ↔
    z = chain s w 1 ∨ (s ≤ z ∧ (z - s) % 3 = 2) ∧ spare s t es w (own s z) = true := by
  have h₁ : (chain s w 0 - s) % 3 = 0 := chain_mod (by omega)
  have h₂ : s ≤ chain s w 0 := le_chain
  rw [split_iff, own_chain hw (by omega), show chain s w 1 = chain s w 0 + 1 from rfl]
  constructor
  · rintro (h | h | h)
    · omega
    · exact .inl h.2.2
    · exact .inr h.2
  · rintro (h | h)
    · exact .inr (.inl ⟨h₂, by omega, h⟩)
    · exact .inr (.inr ⟨⟨h₂, h₁⟩, h⟩)

private theorem split_mid {w z : ℕ} : split s t es (chain s w 1) z = true ↔ z = chain s w 2 := by
  have h₁ : (chain s w 1 - s) % 3 = 1 := chain_mod (by omega)
  have h₂ : s ≤ chain s w 1 := le_chain
  rw [split_iff, show chain s w 2 = chain s w 1 + 1 from rfl]
  constructor
  · rintro (h | h | h) <;> omega
  · intro h
    exact .inr (.inl ⟨h₂, by omega, h⟩)

private theorem chain_eq_iff {w z c d : ℕ} (hw : s ≤ w) (hz : s ≤ z) (hc : c < 3) (hd : d < 3) :
    chain s w c = chain s z d ↔ w = z ∧ c = d := by
  unfold chain
  omega

private theorem indeg_sum (N : ℕ) (A : ℕ → ℕ → Bool) (y : ℕ) :
    indeg N A y = ∑ z ∈ Finset.range N, if A z y = true then 1 else 0 := by
  rw [indeg_eq, Finset.card_filter]

private theorem outdeg_sum (N : ℕ) (A : ℕ → ℕ → Bool) (y : ℕ) :
    outdeg N A y = ∑ z ∈ Finset.range N, if A y z = true then 1 else 0 := by
  rw [outdeg, Finset.card_filter]

private theorem sum_eq_one {m a : ℕ} (ha : a < m) {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ i < m, P i ↔ i = a) : ∑ i ∈ Finset.range m, (if P i then 1 else 0) = 1 := by
  rw [Finset.sum_congr rfl fun i hi => by rw [if_congr (h i (Finset.mem_range.mp hi)) rfl rfl],
    Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_range.mpr ha)]

variable (s t es) in
-- The conditions on the source digraph that make the split digraph balanced.
private structure Balanced (n : ℕ) : Prop where
  low : ∀ j < s, outdeg n (closed s t es) j = indeg n (closed s t es) j
  into : ∀ w, s ≤ w → w < n → indeg n (closed s t es) w =
    1 + ∑ i ∈ Finset.range (n - s), if spare s t es w (s + i) = true then 1 else 0
  out : ∀ w, s ≤ w → w < n → outdeg n (closed s t es) w =
    1 + ∑ i ∈ Finset.range (n - s), if spare s t es (s + i) w = true then 1 else 0
  indeg_le : ∀ w < n, indeg n (closed s t es) w ≤ 3
  outdeg_le : ∀ w < n, outdeg n (closed s t es) w ≤ 3

private theorem Balanced.degrees {n : ℕ} (hs : s < n) (h : Balanced s t es n) {y : ℕ}
    (hy : y < size s n) : outdeg (size s n) (split s t es) y = indeg (size s n) (split s t es) y ∧
      indeg (size s n) (split s t es) y ≤ 3 := by
  have row (i : ℕ) : s ≤ s + i := Nat.le_add_right _ _
  have m₀ (w : ℕ) : (chain s w 0 - s) % 3 = 0 := chain_mod (by omega)
  have m₁ (w : ℕ) : (chain s w 1 - s) % 3 = 1 := chain_mod (by omega)
  have m₂ (w : ℕ) : (chain s w 2 - s) % 3 = 2 := chain_mod (by omega)
  have l (w c : ℕ) : s ≤ chain s w c := le_chain
  -- An entry copy has the in-neighbours of its vertex.
  have ent (hy' : y < s ∨ (y - s) % 3 = 0) :
      indeg (size s n) (split s t es) y = indeg n (closed s t es) (own s y) := by
    rw [indeg_sum, indeg_sum, sum_size, sum_vertices hs.le]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => if_congr ?_ rfl rfl
      rw [split_exit (.inl (Finset.mem_range.mp hj)), own_of_lt (Finset.mem_range.mp hj)]
      simp only [hy', true_and]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have n₀ : ¬ split s t es (chain s (s + i) 0) y = true := by
        rw [split_first (row i)]
        have := m₁ (s + i)
        have := l (s + i) 1
        omega
      have n₁ : ¬ split s t es (chain s (s + i) 1) y = true := by
        rw [split_mid]
        have := m₂ (s + i)
        have := l (s + i) 2
        omega
      rw [ite_eq_right n₀, ite_eq_right n₁, if_congr (split_exit (.inr (m₂ _))) rfl rfl,
        own_chain (row i) (by omega)]
      simp only [hy', true_and, zero_add]
  -- An exit copy has the out-neighbours of its vertex.
  have exi (hy' : y < s ∨ (y - s) % 3 = 2) :
      outdeg (size s n) (split s t es) y = outdeg n (closed s t es) (own s y) := by
    rw [outdeg_sum, outdeg_sum, sum_size, sum_vertices hs.le]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => if_congr ?_ rfl rfl
      rw [split_exit hy', own_of_lt (Finset.mem_range.mp hj)]
      simp only [Finset.mem_range.mp hj, true_or, true_and]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have n₁ : ¬ split s t es y (chain s (s + i) 1) = true := by
        rw [split_exit hy', m₁]
        have := l (s + i) 1
        omega
      have n₂ : ¬ split s t es y (chain s (s + i) 2) = true := by
        rw [split_exit hy', m₂]
        have := l (s + i) 2
        omega
      rw [ite_eq_right n₁, ite_eq_right n₂, if_congr (split_exit hy') rfl rfl,
        own_chain (row i) (by omega)]
      simp only [m₀, or_true, true_and, add_zero]
  by_cases hlt : y < s
  · rw [ent (.inl hlt), exi (.inl hlt), own_of_lt hlt]
    exact ⟨h.low y hlt, h.indeg_le y (by omega)⟩
  obtain ⟨w, hw, hwn, c, hc, rfl⟩ : ∃ w, s ≤ w ∧ w < n ∧ ∃ c < 3, y = chain s w c :=
    ⟨own s y, by unfold own; split_ifs; omega, own_lt hs hy, (y - s) % 3,
      Nat.mod_lt _ (by omega), by unfold own chain; split_ifs; omega⟩
  have one : ∑ i ∈ Finset.range (n - s), (if s + i = w then 1 else 0) = 1 :=
    sum_eq_one (a := w - s) (by omega) fun i _ => by omega
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · -- The first copy.
    have hin := ent (.inr (m₀ _))
    rw [own_chain hw (by omega)] at hin
    have hout : outdeg (size s n) (split s t es) (chain s w 0) =
        1 + ∑ i ∈ Finset.range (n - s), if spare s t es w (s + i) = true then 1 else 0 := by
      rw [outdeg_sum, sum_size, Finset.sum_eq_zero fun j hj => ite_eq_right ?_, zero_add]
      · refine Eq.trans ?_ (congrArg (· + ∑ i ∈ Finset.range (n - s),
          if spare s t es w (s + i) = true then 1 else 0) one)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have n₀ : ¬ split s t es (chain s w 0) (chain s (s + i) 0) = true := by
          rw [split_first hw, chain_eq_iff (row i) hw (by omega) (by omega), m₀]
          omega
        have e₁ : split s t es (chain s w 0) (chain s (s + i) 1) = true ↔ s + i = w := by
          rw [split_first hw, chain_eq_iff (row i) hw (by omega) (by omega), m₁]
          omega
        have e₂ : split s t es (chain s w 0) (chain s (s + i) 2) = true ↔
            spare s t es w (s + i) = true := by
          rw [split_first hw, chain_eq_iff (row i) hw (by omega) (by omega), m₂,
            own_chain (row i) (by omega)]
          simp [l]
        rw [ite_eq_right n₀, if_congr e₁ rfl rfl, if_congr e₂ rfl rfl, zero_add]
      · rw [split_first hw]
        have := l w 1
        have := Finset.mem_range.mp hj
        omega
    rw [hin, hout, h.into w hw hwn]
    exact ⟨rfl, h.into w hw hwn ▸ h.indeg_le w hwn⟩
  · -- The middle copy.
    have hin : indeg (size s n) (split s t es) (chain s w 1) = 1 := by
      rw [indeg_sum, sum_size, Finset.sum_eq_zero fun j hj => ite_eq_right ?_, zero_add]
      · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) one
        have e₀ : split s t es (chain s (s + i) 0) (chain s w 1) = true ↔ s + i = w := by
          rw [split_first (row i), chain_eq_iff hw (row i) (by omega) (by omega), m₁]
          omega
        have n₁ : ¬ split s t es (chain s (s + i) 1) (chain s w 1) = true := by
          rw [split_mid, chain_eq_iff hw (row i) (by omega) (by omega)]
          omega
        have n₂ : ¬ split s t es (chain s (s + i) 2) (chain s w 1) = true := by
          rw [split_exit (.inr (m₂ _)), m₁]
          have := l w 1
          omega
        rw [if_congr e₀ rfl rfl, ite_eq_right n₁, ite_eq_right n₂, add_zero, add_zero]
      · rw [split_exit (.inl (Finset.mem_range.mp hj)), m₁]
        have := l w 1
        omega
    have hout : outdeg (size s n) (split s t es) (chain s w 1) = 1 := by
      rw [outdeg_sum]
      exact sum_eq_one (chain_lt hw hwn (by omega)) fun i _ => split_mid
    omega
  · -- The last copy.
    have hout := exi (.inr (m₂ _))
    rw [own_chain hw (by omega)] at hout
    have hin : indeg (size s n) (split s t es) (chain s w 2) =
        1 + ∑ i ∈ Finset.range (n - s), if spare s t es (s + i) w = true then 1 else 0 := by
      rw [indeg_sum, sum_size, Finset.sum_eq_zero fun j hj => ite_eq_right ?_, zero_add]
      · refine Eq.trans ?_ (congrArg (· + ∑ i ∈ Finset.range (n - s),
          if spare s t es (s + i) w = true then 1 else 0) one)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e₀ : split s t es (chain s (s + i) 0) (chain s w 2) = true ↔
            spare s t es (s + i) w = true := by
          rw [split_first (row i), chain_eq_iff hw (row i) (by omega) (by omega), m₂,
            own_chain hw (by omega)]
          simp [l]
        have e₁ : split s t es (chain s (s + i) 1) (chain s w 2) = true ↔ s + i = w := by
          rw [split_mid, chain_eq_iff hw (row i) (by omega) (by omega)]
          omega
        have n₂ : ¬ split s t es (chain s (s + i) 2) (chain s w 2) = true := by
          rw [split_exit (.inr (m₂ _)), m₂]
          have := l w 2
          omega
        rw [if_congr e₀ rfl rfl, if_congr e₁ rfl rfl, ite_eq_right n₂, add_zero, add_comm]
      · rw [split_exit (.inl (Finset.mem_range.mp hj)), m₂]
        have := l w 2
        omega
    rw [hin, hout, h.out w hw hwn]
    exact ⟨rfl, h.out w hw hwn ▸ h.outdeg_le w hwn⟩

end Balance

/-! ### Degrees in the digraph of a formula -/

section Formula

open Cslib.CookLevin Cslib.Logic.LegacyPL

variable {φ : CNF}

private theorem row_cases {w : ℕ} (h₁ : φ.length ≤ w)
    (h₂ : w ≤ hpT φ.length (hamVars φ).length) : (∃ i ≤ (hamVars φ).length, w = hpT φ.length i) ∨
      ∃ i < (hamVars φ).length, ∃ l ≤ 3 * φ.length, w = hpR φ.length i l := by
  have e := Nat.div_add_mod (w - φ.length) (3 * φ.length + 2)
  have hr := Nat.mod_lt (w - φ.length) (show 0 < 3 * φ.length + 2 by omega)
  have hT : hpT φ.length ((w - φ.length) / (3 * φ.length + 2)) + (w - φ.length) %
      (3 * φ.length + 2) = w := by rw [hpT, mul_comm]; omega
  have hi : (w - φ.length) / (3 * φ.length + 2) ≤ (hamVars φ).length := by
    by_contra h
    have := hpT_add_le (m := φ.length) (not_le.mp h)
    omega
  by_cases h0 : (w - φ.length) % (3 * φ.length + 2) = 0
  · exact .inl ⟨_, hi, by omega⟩
  · refine .inr ⟨_, lt_of_le_of_ne hi fun h => ?_, (w - φ.length) % (3 * φ.length + 2) - 1,
      by omega, by rw [hpR]; omega⟩
    rw [h] at hT
    omega

private theorem length_pos {i : ℕ} (hi : i < (hamVars φ).length) : 0 < φ.length := by
  rcases Nat.eq_zero_or_pos φ.length with h | h
  · rw [List.length_eq_zero_iff.mp h] at hi
    simp [hamVars, varsOf] at hi
  · exact h

private theorem into_top {i u : ℕ} (hi : i < (hamVars φ).length) :
    (u, hpT φ.length (i + 1)) ∈ hamEdges φ ↔
      u = hpR φ.length i 0 ∨ u = hpR φ.length i (3 * φ.length) := by
  constructor
  · intro h
    have no {i' l : ℕ} (hl : l ≤ 3 * φ.length) : hpT φ.length (i + 1) ≠ hpR φ.length i' l :=
      (hpR_ne_hpT hl).symm
    obtain ⟨i', -, hc⟩ := hamEdges_cases h
    rcases hc with ⟨-, e | e⟩ | ⟨hu, e⟩ | ⟨l, hl, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨j, hj, ⟨-, e⟩ | ⟨-, e | e⟩⟩
    · exact absurd e (no (Nat.zero_le _))
    · exact absurd e (no le_rfl)
    · rwa [Nat.succ_injective (hpT_inj e)]
    · exact absurd e (no hl)
    · exact absurd e (no hl.le)
    · exact absurd (e ▸ le_hpT φ.length (i + 1)) (by omega)
    · exact absurd e (no (by omega))
    · exact absurd e (no (by omega))
  · rintro (rfl | rfl)
    · exact mem_hamEdges.mpr ⟨i, hi, .inl (.inl (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
    · exact mem_hamEdges.mpr ⟨i, hi, .inl (.inl (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩

private theorem from_top {i u : ℕ} (hi : i < (hamVars φ).length) :
    (hpT φ.length i, u) ∈ hamEdges φ ↔
      u = hpR φ.length i 0 ∨ u = hpR φ.length i (3 * φ.length) := by
  refine ⟨hpT_arc, ?_⟩
  rintro (rfl | rfl)
  · exact mem_hamEdges.mpr ⟨i, hi, .inl (.inl (.inl ⟨rfl, rfl⟩))⟩
  · exact mem_hamEdges.mpr ⟨i, hi, .inl (.inl (.inr (.inl ⟨rfl, rfl⟩)))⟩

private theorem into_row {i l u : ℕ} (hi : i < (hamVars φ).length) (hl : l ≤ 3 * φ.length)
    (hu : φ.length ≤ u) : (u, hpR φ.length i l) ∈ hamEdges φ ↔
      u = (if l = 3 * φ.length then hpT φ.length i else hpR φ.length i (l + 1)) ∨
      u = (if l = 0 then hpT φ.length i else hpR φ.length i (l - 1)) := by
  constructor
  · intro h
    have := hamEdges_to_hpR h hl
    split_ifs <;> omega
  · split_ifs with h₁ h₂ h₂
    · have := length_pos hi
      omega
    · rintro (rfl | rfl)
      · exact h₁ ▸ (from_top hi).mpr (.inr rfl)
      · have := (row_mem_hamEdges hi (l := l - 1) (by omega)).1
        rwa [Nat.sub_add_cancel (by omega)] at this
    · rintro (rfl | rfl)
      · exact (row_mem_hamEdges hi (by omega)).2
      · exact h₂ ▸ (from_top hi).mpr (.inl rfl)
    · rintro (rfl | rfl)
      · exact (row_mem_hamEdges hi (by omega)).2
      · have := (row_mem_hamEdges hi (l := l - 1) (by omega)).1
        rwa [Nat.sub_add_cancel (by omega)] at this

private theorem from_row {i l u : ℕ} (hi : i < (hamVars φ).length) (hl : l ≤ 3 * φ.length)
    (hu : φ.length ≤ u) : (hpR φ.length i l, u) ∈ hamEdges φ ↔
      u = (if l = 3 * φ.length then hpT φ.length (i + 1) else hpR φ.length i (l + 1)) ∨
      u = (if l = 0 then hpT φ.length (i + 1) else hpR φ.length i (l - 1)) := by
  constructor
  · intro h
    have := hamEdges_from_hpR h hl
    split_ifs <;> omega
  · split_ifs with h₁ h₂ h₂
    · have := length_pos hi
      omega
    · rintro (rfl | rfl)
      · exact h₁ ▸ (into_top hi).mpr (.inr rfl)
      · have := (row_mem_hamEdges hi (l := l - 1) (by omega)).2
        rwa [Nat.sub_add_cancel (by omega)] at this
    · rintro (rfl | rfl)
      · exact (row_mem_hamEdges hi (by omega)).1
      · exact h₂ ▸ (into_top hi).mpr (.inl rfl)
    · rintro (rfl | rfl)
      · exact (row_mem_hamEdges hi (by omega)).1
      · have := (row_mem_hamEdges hi (l := l - 1) (by omega)).2
        rwa [Nat.sub_add_cancel (by omega)] at this

-- The row position of the arc into clause `j` for a literal of sign `b`, less `3 * j + 1`.
-- The arc out of the clause for that literal has the other one of the two positions.
private def slot (b : Bool) : ℕ := if b then 0 else 1

private theorem to_clause {u j : ℕ} (hj : j < φ.length) : (u, j) ∈ hamEdges φ ↔
    ∃ i < (hamVars φ).length, ∃ b, ((hamVars φ).getD i 0, b) ∈ φ.getD j [] ∧
      u = hpR φ.length i (3 * j + 1 + slot b) := by
  constructor
  · intro h
    obtain ⟨i, hi, hu⟩ := hamEdges_to_clause h hj
    refine ⟨i, hi, ?_⟩
    rcases hu with rfl | rfl
    · rcases hpR_arc_clause (by omega) hj h with ⟨-, h'⟩ | ⟨h', -⟩
      · exact ⟨true, h', rfl⟩
      · omega
    · rcases hpR_arc_clause (by omega) hj h with ⟨h', -⟩ | ⟨-, h'⟩
      · omega
      · exact ⟨false, h', rfl⟩
  · rintro ⟨i, hi, b, hb, rfl⟩
    refine mem_hamEdges.mpr ⟨i, hi, .inr ⟨j, hj, ?_⟩⟩
    cases b
    · exact .inr ⟨hb, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨hb, .inl ⟨rfl, rfl⟩⟩

private theorem from_clause {u j : ℕ} (hj : j < φ.length) : (j, u) ∈ hamEdges φ ↔
    ∃ i < (hamVars φ).length, ∃ b, ((hamVars φ).getD i 0, b) ∈ φ.getD j [] ∧
      u = hpR φ.length i (3 * j + 1 + slot (!b)) := by
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := mem_hamEdges.mp h
    refine ⟨i, hi, ?_⟩
    have h1 := le_hpT φ.length i
    rcases h with (h | ⟨l, hl, h⟩) | ⟨j', hj', ⟨hb, h | ⟨rfl, h⟩⟩ | ⟨hb, h | ⟨rfl, h⟩⟩⟩
    · simp only [hpR] at h
      omega
    · simp only [hpR] at h
      omega
    · simp only [hpR] at h
      omega
    · exact ⟨true, hb, h⟩
    · simp only [hpR] at h
      omega
    · exact ⟨false, hb, h⟩
  · rintro ⟨i, hi, b, hb, rfl⟩
    refine mem_hamEdges.mpr ⟨i, hi, .inr ⟨j, hj, ?_⟩⟩
    cases b
    · exact .inr ⟨hb, .inr ⟨rfl, rfl⟩⟩
    · exact .inl ⟨hb, .inr ⟨rfl, rfl⟩⟩

private theorem slot_le (b : Bool) : slot b ≤ 1 := by
  cases b <;> simp [slot]

private theorem slot_not (b : Bool) : slot b + slot (!b) = 1 := by
  cases b <;> rfl

private theorem no_into_start (u : ℕ) : (u, hpT φ.length 0) ∉ hamEdges φ := by
  intro h
  obtain ⟨i, -, hc⟩ := hamEdges_cases h
  have h1 := le_hpT φ.length i
  simp only [hpR, hpT_succ, hpT_zero] at hc h1
  rcases hc with hc | hc | ⟨l', hl', hc⟩ | ⟨j, hj, hc⟩ <;> omega

private theorem no_from_stop (u : ℕ) :
    (hpT φ.length (hamVars φ).length, u) ∉ hamEdges φ := by
  intro h
  obtain ⟨i, hi, hc⟩ := hamEdges_cases h
  have h1 := hpT_add_le (m := φ.length) hi
  have h2 := le_hpT φ.length i
  simp only [hpR, hpT_succ] at hc
  rcases hc with hc | hc | ⟨l', hl', hc⟩ | ⟨j, hj, hc⟩ <;> omega

-- An arc `j → w` from a clause to a row vertex and the arc `u → j` for the same literal.
private def Mate (φ : CNF) (u w : ℕ) : Prop :=
  (u = w + 1 ∨ w = u + 1) ∧ ∃ j < φ.length, (u, j) ∈ hamEdges φ ∧ (j, w) ∈ hamEdges φ

private theorem clause_pos {j w : ℕ} (hj : j < φ.length)
    (h : (j, w) ∈ hamEdges φ ∨ (w, j) ∈ hamEdges φ) :
    ∃ i, ∃ d ≤ 1, w = hpT φ.length i + (3 * j + 2 + d) := by
  rcases h with h | h
  · obtain ⟨i, -, b, -, rfl⟩ := (from_clause hj).mp h
    exact ⟨i, _, slot_le _, by rw [hpR]; ring⟩
  · obtain ⟨i, -, b, -, rfl⟩ := (to_clause hj).mp h
    exact ⟨i, _, slot_le _, by rw [hpR]; ring⟩

private theorem same_row {i i' x x' : ℕ} (hx : 1 ≤ x ∧ x ≤ 3 * φ.length)
    (hx' : 1 ≤ x' ∧ x' ≤ 3 * φ.length) (h : hpT φ.length i + x ≤ hpT φ.length i' + x' + 2)
    (h' : hpT φ.length i' + x' ≤ hpT φ.length i + x + 2) : i = i' := by
  by_contra hne
  have := hpT_sep (m := φ.length) hne
  omega

private theorem clause_unique {j j' w : ℕ} (hj : j < φ.length) (hj' : j' < φ.length)
    (h : (j, w) ∈ hamEdges φ ∨ (w, j) ∈ hamEdges φ)
    (h' : (j', w) ∈ hamEdges φ ∨ (w, j') ∈ hamEdges φ) : j = j' := by
  obtain ⟨i, d, hd, e⟩ := clause_pos hj h
  obtain ⟨i', d', hd', e'⟩ := clause_pos hj' h'
  obtain rfl := same_row (φ := φ) (i := i) (i' := i') (x := 3 * j + 2 + d)
    (x' := 3 * j' + 2 + d') (by omega) (by omega) (by omega) (by omega)
  omega

private theorem mate_unique {u u' w w' : ℕ} (h : Mate φ u w) (h' : Mate φ u' w')
    (he : u = u' ∨ w = w') : u = u' ∧ w = w' := by
  obtain ⟨ha, j, hj, hu, hw⟩ := h
  obtain ⟨ha', j', hj', hu', hw'⟩ := h'
  obtain ⟨i₁, d₁, h₁, e₁⟩ := clause_pos hj (.inr hu)
  obtain ⟨i₂, d₂, h₂, e₂⟩ := clause_pos hj (.inl hw)
  obtain ⟨i₃, d₃, h₃, e₃⟩ := clause_pos hj' (.inr hu')
  obtain ⟨i₄, d₄, h₄, e₄⟩ := clause_pos hj' (.inl hw')
  obtain rfl := same_row (φ := φ) (i := i₁) (i' := i₂) (x := 3 * j + 2 + d₁)
    (x' := 3 * j + 2 + d₂) (by omega) (by omega) (by omega) (by omega)
  obtain rfl := same_row (φ := φ) (i := i₃) (i' := i₄) (x := 3 * j' + 2 + d₃)
    (x' := 3 * j' + 2 + d₄) (by omega) (by omega) (by omega) (by omega)
  obtain rfl := same_row (φ := φ) (i := i₁) (i' := i₃) (x := 3 * j + 2 + d₁)
    (x' := 3 * j' + 2 + d₃) (by omega) (by omega) (by omega) (by omega)
  omega

private theorem exists_mate {j w : ℕ} (hj : j < φ.length) :
    ((j, w) ∈ hamEdges φ → ∃ u, Mate φ u w) ∧ ((w, j) ∈ hamEdges φ → ∃ u, Mate φ w u) := by
  constructor
  · intro h
    obtain ⟨i, hi, b, hb, e⟩ := (from_clause hj).mp h
    refine ⟨_, ?_, j, hj, (to_clause hj).mpr ⟨i, hi, b, hb, rfl⟩, h⟩
    have := slot_not b
    simp only [hpR] at e ⊢
    omega
  · intro h
    obtain ⟨i, hi, b, hb, e⟩ := (to_clause hj).mp h
    refine ⟨_, ?_, j, hj, h, (from_clause hj).mpr ⟨i, hi, b, hb, rfl⟩⟩
    have := slot_not b
    simp only [hpR] at e ⊢
    omega

private theorem Mate.lt {u w : ℕ} (h : Mate φ u w) :
    (φ.length < u ∧ u < hpT φ.length (hamVars φ).length) ∧
      φ.length < w ∧ w < hpT φ.length (hamVars φ).length := by
  obtain ⟨-, j, hj, hu, hw⟩ := h
  have key {w : ℕ} (i : ℕ) (hi : i < (hamVars φ).length) (b : Bool)
      (e : w = hpR φ.length i (3 * j + 1 + slot b)) :
      φ.length < w ∧ w < hpT φ.length (hamVars φ).length := by
    have := slot_le b
    have := le_hpT φ.length i
    have := hpT_add_le (m := φ.length) hi
    rw [hpR] at e
    omega
  obtain ⟨i, hi, b, -, e⟩ := (to_clause hj).mp hu
  obtain ⟨i', hi', b', -, e'⟩ := (from_clause hj).mp hw
  exact ⟨key i hi _ e, key i' hi' _ e'⟩

/-! ### Counting the neighbours -/

-- The target of the path instance of `φ`, and its digraph closed up by an arc to the source.
local notation "tgt" => hpT φ.length (List.length (hamVars φ))
local notation "dig" => closed φ.length (hpT φ.length (List.length (hamVars φ))) (hamEdges φ)

private theorem closed_formula {u w : ℕ} :
    dig u w = true ↔ (w = φ.length ∧ u = tgt) ∨ (u, w) ∈ hamEdges φ := by
  unfold closed
  split_ifs with h
  · have := no_into_start (φ := φ) u
    rw [hpT_zero] at this
    simp [h, this]
  · simp [h]

private theorem spare_formula {v u : ℕ} :
    spare φ.length tgt (hamEdges φ) v u = true ↔ (v = u ∧ v ≠ φ.length ∧ v ≠ tgt) ∨
      (v = tgt ∧ u = φ.length ∧ φ.length ≠ tgt) ∨ Mate φ u v := by
  simp only [spare, Mate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← ne_eq]
  refine or_congr_right (or_congr_right (and_congr_right fun _ => ?_))
  constructor
  · rintro ⟨⟨a, b⟩, he, rfl, hb, h⟩
    exact ⟨b, hb, he, h⟩
  · rintro ⟨j, hj, h, h'⟩
    exact ⟨(u, j), h, rfl, hj, h'⟩

open Classical in
private theorem sum_unique {a : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i < a, ∀ j < a, P i → P j → i = j) :
    ∑ i ∈ Finset.range a, (if P i then 1 else 0) = if ∃ i < a, P i then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi, h⟩ := h
    exact sum_eq_one hi fun j hj => ⟨fun hj' => hP j hj i hi hj' h, fun e => e ▸ h⟩
  · exact Finset.sum_eq_zero fun i hi =>
      ite_eq_right fun hp => h ⟨i, Finset.mem_range.mp hi, hp⟩

private theorem sum_two {m n a b : ℕ} (hab : a ≠ b) (ha : m ≤ a ∧ a < n) (hb : m ≤ b ∧ b < n)
    {P : ℕ → Prop} [DecidablePred P] (h : ∀ u, m ≤ u → (P u ↔ u = a ∨ u = b)) :
    ∑ i ∈ Finset.range (n - m), (if P (m + i) then 1 else 0) = 2 := by
  rw [← Finset.card_filter, ← Finset.card_pair (a := a - m) (b := b - m) (by omega)]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_range, h _ (by omega), Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem rows_into {w : ℕ} (h₁ : φ.length < w) (h₂ : w ≤ tgt) : ∃ a b, a ≠ b ∧
      (φ.length ≤ a ∧ a < tgt + 1) ∧ (φ.length ≤ b ∧ b < tgt + 1) ∧
      ∀ u, φ.length ≤ u → ((u, w) ∈ hamEdges φ ↔ u = a ∨ u = b) := by
  rcases row_cases h₁.le h₂ with ⟨i, hi, rfl⟩ | ⟨i, hi, l, hl, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      rw [h, hpT_zero] at h₁
      omega
    have := length_pos hi
    have := le_hpT φ.length i
    have := hpT_add_le (m := φ.length) hi
    refine ⟨_, _, ?_, ?_, ?_, fun u _ => into_top hi⟩ <;> simp only [hpR] <;> omega
  · have := length_pos hi
    have := le_hpT φ.length i
    have := hpT_add_le (m := φ.length) hi
    refine ⟨_, _, ?_, ?_, ?_, fun u hu => into_row hi hl hu⟩ <;> simp only [hpR] <;>
      split_ifs <;> omega

private theorem rows_from {w : ℕ} (h₁ : φ.length ≤ w) (h₂ : w < tgt) : ∃ a b, a ≠ b ∧
      (φ.length ≤ a ∧ a < tgt + 1) ∧ (φ.length ≤ b ∧ b < tgt + 1) ∧
      ∀ u, φ.length ≤ u → ((w, u) ∈ hamEdges φ ↔ u = a ∨ u = b) := by
  rcases row_cases h₁ h₂.le with ⟨i, hi, rfl⟩ | ⟨i, hi, l, hl, rfl⟩
  · replace hi : i < (hamVars φ).length := lt_of_le_of_ne hi fun h => by
      rw [h] at h₂
      omega
    have := length_pos hi
    have := le_hpT φ.length i
    have := hpT_add_le (m := φ.length) hi
    refine ⟨_, _, ?_, ?_, ?_, fun u _ => from_top hi⟩ <;> simp only [hpR] <;> omega
  · have := length_pos hi
    have := le_hpT φ.length i
    have := hpT_add_le (m := φ.length) hi
    refine ⟨_, _, ?_, ?_, ?_, fun u hu => from_row hi hl hu⟩ <;> simp only [hpR, hpT_succ] <;>
      split_ifs <;> omega

open Classical in
-- Each clause arc at a row vertex comes with exactly one mate, on the other side of the clause.
private theorem sum_mates (w : ℕ) :
    ∑ j ∈ Finset.range φ.length, (if (j, w) ∈ hamEdges φ then 1 else 0) =
      ∑ i ∈ Finset.range (tgt + 1 - φ.length),
        (if Mate φ (φ.length + i) w then 1 else 0) ∧
    ∑ j ∈ Finset.range φ.length, (if (w, j) ∈ hamEdges φ then 1 else 0) =
      ∑ i ∈ Finset.range (tgt + 1 - φ.length),
        (if Mate φ w (φ.length + i) then 1 else 0) := by
  constructor
  · rw [sum_unique fun i hi j hj h h' => clause_unique hi hj (.inl h) (.inl h'),
      sum_unique fun i hi j hj h h' => by have := mate_unique h h' (.inr rfl); omega]
    refine if_congr ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨i, _, h⟩ => ?_⟩ rfl rfl
    · obtain ⟨u, hu⟩ := (exists_mate hj).1 h
      have := hu.lt
      exact ⟨u - φ.length, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩
    · obtain ⟨-, j, hj, -, h⟩ := h
      exact ⟨j, hj, h⟩
  · rw [sum_unique fun i hi j hj h h' => clause_unique hi hj (.inr h) (.inr h'),
      sum_unique fun i hi j hj h h' => by have := mate_unique h h' (.inl rfl); omega]
    refine if_congr ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨i, _, h⟩ => ?_⟩ rfl rfl
    · obtain ⟨u, hu⟩ := (exists_mate hj).2 h
      have := hu.lt
      exact ⟨u - φ.length, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩
    · obtain ⟨-, j, hj, h, -⟩ := h
      exact ⟨j, hj, h⟩

open Classical in
private theorem sum_or {a c : ℕ} (hc : c < a) {P Q : ℕ → Prop} [DecidablePred P]
    (h : ∀ i, P i ↔ i = c ∨ Q i) (hn : ¬ Q c) :
    ∑ i ∈ Finset.range a, (if P i then 1 else 0) =
      1 + ∑ i ∈ Finset.range a, (if Q i then 1 else 0) := by
  refine Eq.trans ?_ (congrArg (· + ∑ i ∈ Finset.range a, (if Q i then 1 else 0))
    (sum_eq_one (P := fun i => i = c) hc fun _ _ => Iff.rfl))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = c
  · subst hi
    rw [ite_eq_left ((h i).mpr (.inl rfl)), ite_eq_left rfl, ite_eq_right hn]
  · by_cases hq : Q i <;> simp [h i, hi, hq]

open Classical in
private theorem indeg_row {w : ℕ} (h₁ : φ.length < w) (h₂ : w ≤ tgt) : indeg (tgt + 1) dig w =
    ∑ j ∈ Finset.range φ.length, (if (j, w) ∈ hamEdges φ then 1 else 0) + 2 := by
  have hc (u : ℕ) := closed_formula (φ := φ) (u := u) (w := w)
  simp only [h₁.ne', false_and, false_or] at hc
  rw [indeg_sum, sum_vertices (s := φ.length) (by omega)]
  obtain ⟨a, b, hab, ha, hb, h⟩ := rows_into h₁ h₂
  congr 1
  · exact Finset.sum_congr rfl fun j _ => if_congr (hc j) rfl rfl
  · rw [← sum_two hab ha hb h]
    exact Finset.sum_congr rfl fun j _ => if_congr (hc _) rfl rfl

open Classical in
private theorem outdeg_row {w : ℕ} (h₁ : φ.length ≤ w) (h₂ : w < tgt) : outdeg (tgt + 1) dig w =
    ∑ j ∈ Finset.range φ.length, (if (w, j) ∈ hamEdges φ then 1 else 0) + 2 := by
  have hc (u : ℕ) := closed_formula (φ := φ) (u := w) (w := u)
  simp only [h₂.ne, and_false, false_or] at hc
  rw [outdeg_sum, sum_vertices (s := φ.length) (by omega)]
  obtain ⟨a, b, hab, ha, hb, h⟩ := rows_from h₁ h₂
  congr 1
  · exact Finset.sum_congr rfl fun j _ => if_congr (hc j) rfl rfl
  · rw [← sum_two hab ha hb h]
    exact Finset.sum_congr rfl fun j _ => if_congr (hc _) rfl rfl

private theorem indeg_start : indeg (tgt + 1) dig φ.length = 1 := by
  rw [indeg_sum]
  refine sum_eq_one (a := tgt) (by omega) fun u _ => ?_
  have := no_into_start (φ := φ) u
  rw [hpT_zero] at this
  rw [closed_formula]
  simp [this]

private theorem outdeg_stop : outdeg (tgt + 1) dig tgt = 1 := by
  have := le_hpT φ.length (hamVars φ).length
  rw [outdeg_sum]
  refine sum_eq_one (a := φ.length) (by omega) fun u _ => ?_
  rw [closed_formula]
  simp [no_from_stop]

private theorem lits_le {S : ℕ → Prop} [DecidablePred S] {a : ℕ}
    (hS : ∀ i < a, ∀ j < a, S i → S j → i = j) :
    ∑ i ∈ Finset.range a, (if S i then 1 else 0) ≤ 1 := by
  classical
  rw [sum_unique hS]
  split_ifs <;> omega

-- Both degrees of a clause vertex count the literals of the clause.
private theorem clause_degrees (h3 : ∀ C ∈ φ, C.length ≤ 3) {j : ℕ} (hj : j < φ.length) :
    outdeg (tgt + 1) dig j = indeg (tgt + 1) dig j ∧ indeg (tgt + 1) dig j ≤ 3 := by
  let L : Finset (ℕ × Bool) := ((Finset.range (hamVars φ).length) ×ˢ Finset.univ).filter
    fun q => ((hamVars φ).getD q.1 0, q.2) ∈ φ.getD j []
  have hT := le_hpT φ.length (hamVars φ).length
  have hlt {i : ℕ} (hi : i < (hamVars φ).length) (b : Bool) :
      hpR φ.length i (3 * j + 1 + slot b) < tgt + 1 := by
    have := slot_le b
    have := hpT_add_le (m := φ.length) hi
    rw [hpR]
    omega
  have inj (f : Bool → Bool) (hf : Function.Injective f) :
      Set.InjOn (fun q : ℕ × Bool => hpR φ.length q.1 (3 * j + 1 + slot (f q.2))) (L : Set _) := by
    rintro ⟨i, b⟩ _ ⟨i', b'⟩ _ h
    have h₁ := slot_le (f b)
    have h₂ := slot_le (f b')
    obtain ⟨hi, hb⟩ := hpR_inj (l := 3 * j + 1 + slot (f b)) (l' := 3 * j + 1 + slot (f b'))
      (by omega) (by omega) h
    obtain rfl : i = i' := hi
    have : f b = f b' := by
      revert hb
      cases f b <;> cases f b' <;> simp [slot]
    exact Prod.ext rfl (hf this)
  have hin : indeg (tgt + 1) dig j = L.card := by
    rw [indeg_eq, ← Finset.card_image_of_injOn (inj _ Function.injective_id)]
    congr 1
    ext u
    rw [Finset.mem_filter, closed_formula, to_clause hj]
    simp only [Finset.mem_range, hj.ne, false_and, false_or, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, L, id]
    constructor
    · rintro ⟨-, i, hi, b, hb, rfl⟩
      exact ⟨i, b, ⟨hi, hb⟩, rfl⟩
    · rintro ⟨i, b, ⟨hi, hb⟩, rfl⟩
      exact ⟨hlt hi b, i, hi, b, hb, rfl⟩
  have hout : outdeg (tgt + 1) dig j = L.card := by
    have hnot : Function.Injective (! ·) := fun a b h => by cases a <;> cases b <;> simp_all
    rw [outdeg, ← Finset.card_image_of_injOn (inj _ hnot)]
    congr 1
    ext u
    rw [Finset.mem_filter, closed_formula, from_clause hj]
    have hne : j ≠ tgt := by omega
    simp only [Finset.mem_range, hne, and_false, false_or, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, L]
    constructor
    · rintro ⟨-, i, hi, b, hb, rfl⟩
      exact ⟨i, b, ⟨hi, hb⟩, rfl⟩
    · rintro ⟨i, b, ⟨hi, hb⟩, rfl⟩
      exact ⟨hlt hi _, i, hi, b, hb, rfl⟩
  have hL : L.card ≤ 3 := by
    have : L.card ≤ (φ.getD j []).toFinset.card := by
      apply Finset.card_le_card_of_injOn fun q => ((hamVars φ).getD q.1 0, q.2)
      · intro q hq
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
      · rintro ⟨i, b⟩ hq ⟨i', b'⟩ hq' h
        have hi := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        have hi' := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq').1).1
        simp only [Prod.mk.injEq] at h
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
        exact Prod.ext ((List.nodup_dedup _).getElem_inj_iff.mp h.1) h.2
    refine this.trans ((List.toFinset_card_le _).trans ?_)
    rw [List.getD_eq_getElem _ _ hj]
    exact h3 _ (List.getElem_mem _)
  exact ⟨hout.trans hin.symm, hin ▸ hL⟩

private theorem balanced (h3 : ∀ C ∈ φ, C.length ≤ 3) :
    Balanced φ.length tgt (hamEdges φ) (tgt + 1) where
  low j hj := (clause_degrees h3 hj).1
  into w hw hwn := by
    classical
    rcases eq_or_lt_of_le hw with rfl | hlt
    · rw [indeg_start, Finset.sum_eq_zero fun i _ => ite_eq_right ?_, add_zero]
      rw [spare_formula]
      rintro (h | h | h)
      · exact h.2.1 rfl
      · exact h.2.2 h.1
      · have := h.lt
        omega
    · rw [indeg_row hlt (by omega), (sum_mates w).1,
        sum_or (c := (if w = tgt then φ.length else w) - φ.length)
          (P := fun i => spare φ.length _ (hamEdges φ) w (φ.length + i) = true)
          (Q := fun i => Mate φ (φ.length + i) w)]
      · omega
      · split_ifs <;> omega
      · intro i
        rw [spare_formula, ← or_assoc]
        refine or_congr_left ?_
        split_ifs <;> omega
      · intro h
        have := h.lt
        have := h.1
        split_ifs at * <;> omega
  out w hw hwn := by
    classical
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hwn) with rfl | hlt
    · rw [outdeg_stop, Finset.sum_eq_zero fun i _ => ite_eq_right ?_, add_zero]
      rw [spare_formula]
      rintro (h | h | h)
      · exact h.2.2 h.1
      · exact h.2.2 h.2.1.symm
      · have := h.lt
        omega
    · rw [outdeg_row hw hlt, (sum_mates w).2,
        sum_or (c := (if w = φ.length then tgt else w) - φ.length)
          (P := fun i => spare φ.length _ (hamEdges φ) (φ.length + i) w = true)
          (Q := fun i => Mate φ w (φ.length + i))]
      · omega
      · split_ifs <;> omega
      · intro i
        rw [spare_formula, ← or_assoc]
        refine or_congr_left ?_
        split_ifs <;> omega
      · intro h
        have := h.lt
        have := h.1
        split_ifs at * <;> omega
  indeg_le w hwn := by
    classical
    rcases lt_trichotomy w φ.length with h | rfl | h
    · exact (clause_degrees h3 h).2
    · rw [indeg_start]
      omega
    · rw [indeg_row h (by omega)]
      have := lits_le (a := φ.length) (S := fun j => (j, w) ∈ hamEdges φ)
        fun i hi j hj h h' => clause_unique hi hj (.inl h) (.inl h')
      omega
  outdeg_le w hwn := by
    classical
    by_cases h : w < φ.length
    · exact (clause_degrees h3 h).1 ▸ (clause_degrees h3 h).2
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hwn) with rfl | hlt
      · rw [outdeg_stop]
        omega
      · rw [outdeg_row (by omega) hlt]
        have := lits_le (a := φ.length) (S := fun j => (w, j) ∈ hamEdges φ)
          fun i hi j hj h h' => clause_unique hi hj (.inr h) (.inr h')
        omega

end Formula

/-! ### Computing the graph in polynomial time -/

section Computation

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private theorem polyIf {β : Type} [MetaMathlibExt.BitstringEncoding β] {P : α → Prop}
    [DecidablePred P] {f g : α → β} (hP : PolyRaw fun a => decide (P a)) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => if P a then f a else g a :=
  (hP.ite hf hg).congr fun a => by simp only [decide_eq_true_eq]

private theorem polySelect {β : Type} [MetaMathlibExt.BitstringEncoding β] {l : α → List β}
    {p : α → β → Bool} (hl : PolyRaw l) (hp : PolyRaw fun q : α × β => p q.1 q.2) :
    PolyRaw fun a => (l a).filter (p a) := by
  have h : PolyRaw fun q : α × β => (Option.guard (p q.1) q.2).toList :=
    (hp.ite PolyRaw.snd.singleton .nil).congr fun q => by cases h : p q.1 q.2 <;> simp [h]
  refine (hl.listFlatMap (f := fun a b => (Option.guard (p a) b).toList) h).congr fun a => ?_
  rw [← List.filterMap_eq_flatMap_toList, List.filterMap_eq_filter]

private theorem polyAny {β : Type} [MetaMathlibExt.BitstringEncoding β] {l : α → List β}
    {p : α → β → Bool} (hl : PolyRaw l) (hp : PolyRaw fun q : α × β => p q.1 q.2) :
    PolyRaw fun a => (l a).any (p a) :=
  (((PolyRaw.const 0).pair ((polySelect hl hp).comp .length)).comp .natLt).congr fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_pos_iff_exists_mem, List.any_eq_true]
    simp only [List.mem_filter]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp .natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

private theorem polyLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  (hp.ite (.const false) (.const true)).congr fun a => by cases p a <;> rfl

private theorem polyMod {f : α → ℕ} (hf : PolyRaw f) (m : ℕ) : PolyRaw fun a => f a % m :=
  (hf.pair (.const m)).comp BinaryNatArith.natMod_raw

private theorem polyMem {l : α → Edges} {f g : α → ℕ} (hl : PolyRaw l) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => decide ((f a, g a) ∈ l a) :=
  (polyAny (p := fun a e => decide (e.1 = f a) && decide (e.2 = g a)) hl
    (.boolOp Bool.and (polyEq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hf))
      (polyEq (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hg)))).congr fun a => by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, y⟩, h, h'⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rwa [← h'.1, ← h'.2]
    · exact fun h => ⟨_, h, by simp⟩

private theorem polySplit {s t y z : α → ℕ} {l : α → Edges} (hs : PolyRaw s) (ht : PolyRaw t)
    (hl : PolyRaw l) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw fun a => split (s a) (t a) (l a) (y a) (z a) := by
  have off {y : α → ℕ} (hy : PolyRaw y) : PolyRaw fun a => y a - s a :=
    (hy.pair hs).comp BinaryNatArith.natSub_raw
  have own {y : α → ℕ} (hy : PolyRaw y) : PolyRaw fun a => own (s a) (y a) :=
    polyIf (polyLt hy hs) hy ((hs.pair (((off hy).pair (.const 3)).comp
      BinaryNatArith.natDiv_raw)).comp BinaryNatArith.natAdd_raw)
  have closed {y z : α → ℕ} (hy : PolyRaw y) (hz : PolyRaw z) :
      PolyRaw fun a => closed (s a) (t a) (l a) (y a) (z a) :=
    polyIf (polyEq hz hs) (polyEq hy ht) (polyMem hl hy hz)
  have spare {v u : α → ℕ} (hv : PolyRaw v) (hu : PolyRaw u) :
      PolyRaw fun a => spare (s a) (t a) (l a) (v a) (u a) := by
    refine .boolOp Bool.or (.boolOp Bool.and (polyEq hv hu)
      (.boolOp Bool.and (polyNot (polyEq hv hs)) (polyNot (polyEq hv ht)))) (.boolOp Bool.or
        (.boolOp Bool.and (polyEq hv ht) (.boolOp Bool.and (polyEq hu hs) (polyNot (polyEq hs ht))))
        (.boolOp Bool.and (.boolOp Bool.or (polyEq hu (hv.comp .succ))
          (polyEq hv (hu.comp .succ))) (polyAny
            (p := fun a e => decide (e.1 = u a) && (decide (e.2 < s a) &&
              decide ((e.2, v a) ∈ l a))) hl ?_)))
    exact .boolOp Bool.and (polyEq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hu))
      (.boolOp Bool.and (polyLt (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hs))
        (polyMem (PolyRaw.fst.comp hl) (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hv)))
  have pos {y : α → ℕ} (hy : PolyRaw y) : PolyRaw fun a => (y a - s a) % 3 :=
    polyMod (off hy) 3
  exact .boolOp Bool.or
    (.boolOp Bool.and (.boolOp Bool.or (polyLt hy hs) (polyEq (pos hy) (.const 2)))
      (.boolOp Bool.and (.boolOp Bool.or (polyLt hz hs) (polyEq (pos hz) (.const 0)))
        (closed (own hy) (own hz))))
    (.boolOp Bool.or
      (.boolOp Bool.and (polyLe hs hy) (.boolOp Bool.and (polyLt (pos hy) (.const 2))
        (polyEq hz (hy.comp .succ))))
      (.boolOp Bool.and (.boolOp Bool.and (polyLe hs hy) (polyEq (pos hy) (.const 0)))
        (.boolOp Bool.and (.boolOp Bool.and (polyLe hs hz) (polyEq (pos hz) (.const 2)))
          (spare (own hy) (own hz)))))

private theorem polyInner (k : ℕ) {r p q : α → ℕ} (hr : PolyRaw r) (hp : PolyRaw p)
    (hq : PolyRaw q) : PolyRaw fun a => inner k (r a) (p a) (q a) := by
  have add {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a + g a :=
    (hf.pair hg).comp BinaryNatArith.natAdd_raw
  have twice {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => 2 * f a :=
    ((PolyRaw.const 2).pair hf).comp BinaryNatArith.natMul_raw
  have hr₂ := add hr (.const 2)
  have big := PolyRaw.const (α := α) (2 * (k + 1) + 1)
  have hpq := add hp hq
  exact polyIf (polyEq hp (.const 0))
    (.boolOp Bool.and (polyLt hq (.const (k + 2)))
      (.boolOp Bool.or (polyLt (twice hq) hr₂) (polyLt big (add hr (twice hq)))))
    (polyIf (polyEq hq (.const (k + 2)))
      (.boolOp Bool.or (.boolOp Bool.and (polyLe (.const 2) hp) (polyLe (twice hp) hr₂))
        (polyLe big (add hr (twice hp))))
      (polyNot (.boolOp Bool.or
        (.boolOp Bool.and (polyEq hpq (.const (k + 2))) (polyLt (twice hp) hr₂))
        (.boolOp Bool.and (polyEq hpq (.const (k + 3))) (polyLe (twice hp) hr₂)))))

-- The graph of a digraph on `N a` vertices whose arcs are decided in polynomial time.
private theorem polyInstance (k : ℕ) {N : α → ℕ} {A : α → ℕ → ℕ → Bool} (hN : PolyRaw N)
    (hA : PolyRaw fun q : α × (ℕ × ℕ) => A q.1 q.2.1 q.2.2) {c : ℕ}
    (hc : ∀ a, N a ≤ c * (bitEncode a).length) : PolyRaw fun a => instanceOf k (N a) (A a) := by
  have hr : PolyRaw fun a => List.range (N a) :=
    PolyRaw.range hN (Polynomial.C c * Polynomial.X) fun a => by simpa using hc a
  have hM : PolyRaw fun a => (k + 3) * N a :=
    ((PolyRaw.const (k + 3)).pair hN).comp BinaryNatArith.natMul_raw
  have hR : PolyRaw fun a => List.range ((k + 3) * N a) :=
    PolyRaw.range hM (Polynomial.C ((k + 3) * c) * Polynomial.X) fun a => by
      simpa [mul_assoc] using Nat.mul_le_mul_left (k + 3) (hc a)
  have hdeg {y : α × (ℕ × ℕ) → ℕ} (hy : PolyRaw y) :
      PolyRaw fun q : α × (ℕ × ℕ) => indeg (N q.1) (A q.1) (y q) := by
    have h := polySelect (p := fun (q : α × (ℕ × ℕ)) z => A q.1 z (y q)) (PolyRaw.fst.comp hr)
      (((PolyRaw.fst.comp .fst).pair (PolyRaw.snd.pair (PolyRaw.fst.comp hy))).comp hA)
    exact h.comp .length
  have dv {y : α × (ℕ × ℕ) → ℕ} (hy : PolyRaw y) : PolyRaw fun q => y q / (k + 3) :=
    (hy.pair (.const (k + 3))).comp BinaryNatArith.natDiv_raw
  have ha : PolyRaw fun q : α × (ℕ × ℕ) => q.2.1 := PolyRaw.snd.comp .fst
  have hb : PolyRaw fun q : α × (ℕ × ℕ) => q.2.2 := PolyRaw.snd.comp .snd
  have pairs : PolyRaw fun a => List.range ((k + 3) * N a) ×ˢ List.range ((k + 3) * N a) :=
    hR.listFlatMap (f := fun a x => (List.range ((k + 3) * N a)).map (Prod.mk x))
      ((PolyRaw.fst.comp hR).listMap (f := fun q y => (q.2, y))
        ((PolyRaw.fst.comp .snd).pair .snd))
  refine hM.pair (polySelect (p := fun a e => keep k (N a) (A a) e.1 e.2) pairs ?_)
  exact .boolOp Bool.or
    (.boolOp Bool.and (polyEq (dv ha) (dv hb))
      (.boolOp Bool.and (polyLt (polyMod ha _) (polyMod hb _))
        (polyInner k (((PolyRaw.const k).pair (hdeg (dv ha))).comp BinaryNatArith.natSub_raw)
          (polyMod ha _) (polyMod hb _))))
    (.boolOp Bool.and (polyEq (polyMod ha _) (.const (k + 2)))
      (.boolOp Bool.and (polyEq (polyMod hb _) (.const 0))
        ((PolyRaw.fst.pair ((dv ha).pair (dv hb))).comp hA)))

-- A number in unary is a list of empty bit strings. The input lists the source, the target,
-- the number of vertices and then the two ends of each arc in turn.
private abbrev Unary := List (List Bool)
private abbrev Input := Unary × Unary × Unary × List Unary

private def ends (l : List Unary) : Edges :=
  l.zipIdx.flatMap fun p => l.zipIdx.flatMap fun q =>
    if decide (p.2 % 2 = 0) && decide (q.2 = p.2 + 1) then [(p.1.length, q.1.length)] else []

private def build (k : ℕ) (p : Input) : HamiltonianCycleUndirectedInstance :=
  instanceOf k (size p.1.length p.2.2.1.length)
    (split p.1.length p.2.1.length (ends p.2.2.2))

private theorem polyEnds : PolyRaw ends := by
  refine PolyRaw.listFlatMapIdx (f := fun (l : List Unary) (p : Unary × ℕ) =>
    l.zipIdx.flatMap fun (q : Unary × ℕ) =>
      if decide (p.2 % 2 = 0) && decide (q.2 = p.2 + 1) then [(p.1.length, q.1.length)] else [])
    .id (PolyRaw.listFlatMapIdx (h := fun u : List Unary × (Unary × ℕ) => u.1)
      (f := fun u q => if decide (u.2.2 % 2 = 0) && decide (q.2 = u.2.2 + 1) then
        [(u.2.1.length, q.1.length)] else []) .fst ?_)
  have hp : PolyRaw fun v : (List Unary × (Unary × ℕ)) × (Unary × ℕ) => v.1.2 :=
    PolyRaw.fst.comp .snd
  exact (PolyRaw.boolOp Bool.and (polyEq (polyMod (hp.comp .snd) 2) (.const 0))
    (polyEq (PolyRaw.snd.comp .snd) ((hp.comp .snd).comp .succ))).ite
      (((hp.comp .fst).comp .length).pair ((PolyRaw.snd.comp .fst).comp .length)).singleton .nil

private theorem polyBuild (k : ℕ) : PolyRaw (build k) := by
  have hs : PolyRaw fun p : Input => p.1.length := PolyRaw.fst.comp .length
  have ht : PolyRaw fun p : Input => p.2.1.length := (PolyRaw.snd.comp .fst).comp .length
  have hn : PolyRaw fun p : Input => p.2.2.1.length :=
    ((PolyRaw.snd.comp .snd).comp .fst).comp .length
  have he : PolyRaw fun p : Input => ends p.2.2.2 :=
    ((PolyRaw.snd.comp .snd).comp .snd).comp polyEnds
  have hN : PolyRaw fun p : Input => size p.1.length p.2.2.1.length :=
    (hs.pair (((PolyRaw.const 3).pair ((hn.pair hs).comp BinaryNatArith.natSub_raw)).comp
      BinaryNatArith.natMul_raw)).comp BinaryNatArith.natAdd_raw
  refine polyInstance k (A := fun p : Input => split p.1.length p.2.1.length (ends p.2.2.2)) hN
    (polySplit (PolyRaw.fst.comp hs) (PolyRaw.fst.comp ht) (PolyRaw.fst.comp he)
      (PolyRaw.snd.comp .fst) (PolyRaw.snd.comp .snd)) (c := 3) fun p => ?_
  obtain ⟨u, v, w, l⟩ := p
  have hu := PolyRaw.length_le_encode_list u
  have hw := PolyRaw.length_le_encode_list w
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, size]
  omega

end Computation

/-! ### Reading the encoded path instance -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.CookLevin

private def unary (m : ℕ) : Unary := List.replicate m []

private def flat (es : Edges) : List Unary := es.flatMap fun e => [unary e.1, unary e.2]

-- A path instance is a sequence of numbers in unary, each closed by a zero. Doubling every
-- one into a one and a zero turns it into the encoding of a list of numbers in unary.
private def frame : List Bool → List Bool :=
  StreamScan.scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private theorem frame_append (x y : List Bool) : frame (x ++ y) = frame x ++ frame y := by
  induction x with
  | nil => rfl
  | cons b x ih => exact (congrArg _ ih).trans (List.append_assoc ..).symm

private theorem frame_unary (m : ℕ) (r : List Bool) :
    frame (List.replicate m true ++ false :: r) = delimit (bitEncode (unary m)) ++ frame r := by
  have h : frame (List.replicate m true) ++ [false] = delimit (bitEncode (unary m)) := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg ([true, false] ++ ·) ih
  rw [frame_append, ← h, List.append_assoc]
  rfl

private theorem frame_path (s t n : ℕ) (es : Edges) : frame (Path.encodeP s t n es) =
    bitEncode ((unary s, unary t, unary n, flat es) : Input) := by
  have edges : frame (edgeBits es) = bitEncode (flat es) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.append_assoc,
        frame_unary, List.singleton_append, frame_unary, ← edgeBits, ih]
      rfl
  rw [Path.encodeP, encodeE_eq, frame_unary, frame_unary, frame_unary, edges]
  rfl

private theorem flat_get (es : Edges) (i : ℕ) :
    (flat es)[2 * i]? = es[i]?.map (fun e => unary e.1) ∧
      (flat es)[2 * i + 1]? = es[i]?.map (fun e => unary e.2) := by
  induction es generalizing i with
  | nil => simp [flat]
  | cons e es ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i

private theorem mem_ends {es : Edges} {e : ℕ × ℕ} : e ∈ ends (flat es) ↔ e ∈ es := by
  simp only [ends, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?,
    List.mem_ite_nil_right, Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton]
  constructor
  · rintro ⟨x, i, hx, y, j, hy, ⟨hi, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ m, i = 2 * m := ⟨i / 2, by omega⟩
    rw [(flat_get es i).1, Option.map_eq_some_iff] at hx
    rw [(flat_get es i).2, Option.map_eq_some_iff] at hy
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', he', rfl⟩ := hy
    obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
    simpa [unary] using List.mem_of_getElem? he
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨unary e.1, 2 * i, by rw [(flat_get es i).1, hi]; rfl, unary e.2, 2 * i + 1,
      by rw [(flat_get es i).2, hi]; rfl, by omega, by simp [unary]⟩

private theorem split_congr {s t : ℕ} {es es' : Edges} (h : ∀ e, e ∈ es ↔ e ∈ es') :
    split s t es = split s t es' := by
  have hc : closed s t es = closed s t es' := by
    funext w z
    simp only [closed, h]
  have hp : spare s t es = spare s t es' := by
    funext v u
    have : (es.any fun e => decide (e.1 = u) && (decide (e.2 < s) && decide ((e.2, v) ∈ es))) =
        es'.any fun e => decide (e.1 = u) && (decide (e.2 < s) && decide ((e.2, v) ∈ es')) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, h]
    rw [spare, spare, this]
  funext y z
  rw [split, split, hc, hp]

private theorem build_frame (k s t n : ℕ) (es : Edges) :
    build k (unary s, unary t, unary n, flat es) = instanceOf k (size s n) (split s t es) := by
  have : split s t (ends (flat es)) = split s t es := split_congr fun _ => mem_ends
  simp only [build, unary, List.length_replicate, this]

/-! ### The reduction -/

private theorem two_le_size {s n : ℕ} (hs : s < n) : 2 ≤ size s n := by
  unfold size
  omega

private theorem sound {k s t n : ℕ} {es : Edges} (hs : s < n)
    (h : hamiltonianCircuitRegularDec k (bitEncode (instanceOf k (size s n) (split s t es))) =
      true) : ∃ p, IsHamPath n es s t p := by
  simp only [hamiltonianCircuitRegularDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨v, hv, h0⟩ := contract (two_le_size hs) h.2.2 (chain_lt le_rfl hs (by omega : 0 < 3))
  exact path_of_round hs hv h0

private theorem complete {k : ℕ} (hk : 4 ≤ k) {φ : CNF} (h3 : ∀ C ∈ φ, C.length ≤ 3)
    (h : ∃ p, IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ) φ.length
      (hpT φ.length (hamVars φ).length) p) :
    hamiltonianCircuitRegularDec k (bitEncode (instanceOf k
      (size φ.length (hpT φ.length (hamVars φ).length + 1))
      (split φ.length (hpT φ.length (hamVars φ).length) (hamEdges φ)))) = true := by
  have hs : φ.length < hpT φ.length (hamVars φ).length + 1 := Nat.lt_succ_of_le (le_hpT _ _)
  have hN := two_le_size hs
  have hd {y : ℕ} := (balanced h3).degrees hs (y := y)
  obtain ⟨p, hp⟩ := h
  obtain ⟨v, hv⟩ := round_of_path hs hp
  simp only [hamiltonianCircuitRegularDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨parent_wellFormed (by omega), ?_⟩, ?_, expand (by omega) (fun y hy => ?_) hv⟩
  · exact regular (fun y hy => (hd hy).2.trans (by omega)) fun y hy => (hd hy).1
  · change 3 ≤ (k + 3) * _
    nlinarith
  · have := (hd hy).2
    omega

/-- **SAT reduces to HAMILTONIAN CIRCUIT on `k`-regular graphs for every fixed `k ≥ 4`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Picouleau (1994) (abstract). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitRegular (k : ℕ) (_hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (hamiltonianCircuitRegularDec k) := by
  obtain ⟨F, hF, hbuild⟩ := polyBuild k
  have hr : IsPolyTime frame := StreamScan.polyScan _ _ _
  refine ⟨F ∘ frame ∘ reduceHam ∘ reduce3,
    ((isPolyTime_reduce3.comp isPolyTime_reduceHam).comp hr).comp hF, fun x => ?_⟩
  have spec (s t n : ℕ) (es : Edges) : F (frame (Path.encodeP s t n es)) =
      bitEncode (instanceOf k (size s n) (split s t es)) := by
    rw [frame_path, hbuild, build_frame]
  simp only [Function.comp_apply]
  cases hx : decodeCNF x with
  | none =>
    rw [DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx, reduce3, hx, reduceHam,
      show decodeCNF [] = none from rfl, noHam, spec]
    symm
    rw [Bool.eq_false_iff]
    intro h
    have := (hamPathDec_encodeP 0 0 2 []).mpr (sound (by omega) h)
    rw [← noHam, hamPathDec_noHam] at this
    exact Bool.false_ne_true this
  | some φ =>
    rw [decodeCNF_eq_some_iff] at hx
    subst hx
    have h3 (C) (hC : C ∈ to3 φ) : C.length ≤ 3 :=
      of_decide_eq_true (List.all_eq_true.mp (is3_to3 φ) C hC)
    rw [reduce3, decodeCNF_encodeCNF]
    dsimp only
    rw [reduceHam, decodeCNF_encodeCNF]
    dsimp only
    rw [toHam, spec, hpT_zero, Bool.eq_iff_iff, DenseSAT.ToBinary.satDec_encodeCNF,
      ← cnfSat_to3_iff, ← exists_isHamPath_iff_cnfSat, hpT_zero]
    exact ⟨complete _hk h3, sound (Nat.lt_succ_of_le (le_hpT _ _))⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular
