/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# SAT reduces to pathwidth of chordal dominoes

`satDec_polyManyOneRed_pathwidthChordalDomino` goes via CLIQUE. A full central bag forces each
arm of a tree of cliques onto one side. Increasing connector sizes impose simultaneous bounds
on both sides, one per level. These bounds select a clique in the input graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open PathwidthChordalGraphs (Graph IsPathDecomposition PathwidthChordalGraphsInstance
  PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.Karp
open Finset

noncomputable section

abbrev Bits := List Bool

/-! ### The two-sided allocation problem -/

-- Only increasing pairs are queried.
def samePair (c p : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame p))

structure Profile where
  n : ℕ
  k : ℕ
  es : Bits

namespace Profile

variable (p : Profile)

def edge (u v : ℕ) := anyF samePair (bitEncode (u, v)) p.es

def arms := 2 * (p.n + 1)
def last := p.n * p.n + 3
def peak := p.n + p.last
def cap := (p.arms + 2) * p.peak + 4

def lo (j : ℕ) := (j - 3) / p.n
def hi (j : ℕ) := (j - 3) % p.n

def bad (j : ℕ) : Bool :=
  decide (p.lo j < p.hi j) && decide (p.hi j < p.n) && !(p.edge (p.lo j) (p.hi j))

def mark (a b : ℕ) := if a = b then 1 else 0

-- Level zero is a sentinel. Level one fixes equal side sizes; level two forces at least
-- k real arms on the side of the anchor n. Each later level tests one missing edge.
def wt (i j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then
    if i = p.n then p.k + 2 else if i < p.n then 1 else 2
  else p.n + j + if p.bad j then mark i p.n + mark i (p.lo j) + mark i (p.hi j) else 0

def bound (j : ℕ) : ℕ :=
  if j = 1 then p.n + 1 else if j = 2 then p.arms else (p.n + 1) * (p.n + j) + 2

def Fits (s : Finset ℕ) := ∀ j, 1 ≤ j → j ≤ p.last → ∑ i ∈ s, p.wt i j ≤ p.bound j

def Split := ∃ s ⊆ range p.arms, p.Fits s ∧ p.Fits (range p.arms \ s)

theorem arms_pos : 0 < p.arms := by unfold arms; omega

theorem last_ge : 3 ≤ p.last := by unfold last; omega

theorem final (i : ℕ) : p.wt i p.last = p.peak := by
  have h : p.hi p.last = 0 := by simp [hi, last]
  have hb : p.bad p.last = false := by simp [bad, h]
  have := p.last_ge
  simp [wt, hb, peak, show p.last ≠ 0 by omega, show p.last ≠ 1 by omega,
    show p.last ≠ 2 by omega]

theorem later (i j : ℕ) (h : 3 ≤ j) : p.n + j ≤ p.wt i j ∧ p.wt i j ≤ p.n + j + 1 := by
  simp only [wt, ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
    ite_eq_right (show j ≠ 2 by omega)]
  split
  · rename_i hb
    simp [bad] at hb
    unfold mark
    split_ifs <;> omega
  · omega

theorem positive (i j : ℕ) (hj : 1 ≤ j) : 0 < p.wt i j := by
  by_cases h : 3 ≤ j
  · have := p.later i j h; omega
  unfold wt
  split_ifs <;> omega

theorem mono (hk : p.k ≤ p.n) (i : ℕ) : Monotone (p.wt i) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : 3 ≤ j
  · have := p.later i j h
    have := p.later i (j + 1) (by omega)
    omega
  by_cases hj : j = 2
  · subst j
    apply le_trans _ (p.later i 3 le_rfl).1
    simp [wt]
    split_ifs <;> omega
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [wt]
  · exact p.positive i 2 (by decide)

theorem le_peak (hk : p.k ≤ p.n) (i j : ℕ) (hj : j ≤ p.last) : p.wt i j ≤ p.peak :=
  (p.mono hk i hj).trans_eq (p.final i)

theorem room (j : ℕ) (hj : j ≤ p.last) : p.bound j + p.peak < p.cap := by
  have h : p.bound j ≤ p.arms * p.peak + 2 := by
    have h₁ := Nat.mul_le_mul_left p.arms (show 1 ≤ p.peak from by
      unfold peak; have := p.last_ge; omega)
    have h₂ := Nat.mul_le_mul (show p.n + 1 ≤ p.arms by unfold arms; omega)
      (show p.n + j ≤ p.peak by unfold peak; omega)
    unfold bound
    split_ifs <;> simp only [Nat.mul_one, arms] at * <;> omega
  rw [cap, Nat.add_mul]
  omega

def Complete (s : Finset ℕ) : Prop := ∀ u ∈ s, ∀ v ∈ s, u < v → p.edge u v = true

theorem size_le {s : Finset ℕ} (h : p.Fits s) : s.card ≤ p.n + 1 := by
  simpa [wt, bound] using h 1 le_rfl (by have := p.last_ge; omega)

theorem second (s : Finset ℕ) :
    (∑ i ∈ s, p.wt i 2) + (s.filter (· < p.n)).card =
      s.card * 2 + if p.n ∈ s then p.k else 0 := by
  have h (i : ℕ) : p.wt i 2 + (if i < p.n then 1 else 0) =
      2 + if i = p.n then p.k else 0 := by
    simp [wt]
    split_ifs <;> omega
  simpa [sum_add_distrib] using sum_congr (s₁ := s) rfl (fun i _ => h i)

theorem test (s : Finset ℕ) (j : ℕ) (hj : 3 ≤ j) (hs : s.card = p.n + 1) :
    (∑ i ∈ s, p.wt i j) ≤ p.bound j ↔
      (p.bad j = true → p.n ∈ s → p.lo j ∈ s → p.hi j ∈ s → False) := by
  have h₀ : j ≠ 0 := by omega
  have h₁ : j ≠ 1 := by omega
  have h₂ : j ≠ 2 := by omega
  cases h : p.bad j <;>
    simp [wt, bound, h₀, h₁, h₂, h, mark, sum_add_distrib, hs]
  split_ifs <;> simp_all

theorem fits_iff (s : Finset ℕ) (hs : s.card = p.n + 1) :
    p.Fits s ↔ (p.n ∈ s → p.k ≤ (s.filter (· < p.n)).card ∧ p.Complete (s.filter (· < p.n))) := by
  have h₂ := p.second s
  rw [hs] at h₂
  have hl := p.last_ge
  constructor
  · intro h ha
    have h' : (∑ i ∈ s, p.wt i 2) ≤ 2 * (p.n + 1) := h 2 (by decide) (by omega)
    rw [ite_eq_left ha] at h₂
    refine ⟨by omega, ?_⟩
    intro u hu v hv huv
    obtain ⟨hum, hun⟩ := mem_filter.mp hu
    obtain ⟨hvm, hvn⟩ := mem_filter.mp hv
    let j := u * p.n + v + 3
    have hj : 3 ≤ j := by unfold j; omega
    have he : j ≤ p.last := by
      have := Nat.mul_le_mul_right p.n hun
      rw [Nat.succ_mul] at this
      unfold j last
      omega
    have hu' : p.lo j = u := by
      simp [lo, j, Nat.mul_comm u, Nat.mul_add_div (show 0 < p.n by omega), Nat.div_eq_of_lt hvn]
    have hv' : p.hi j = v := by simp [hi, j, Nat.mod_eq_of_lt hvn]
    by_contra hh
    exact (p.test s j hj hs).mp (h j (by omega) he)
      (by simp [bad, hu', hv', huv, hvn]; simpa using hh) ha (hu' ▸ hum) (hv' ▸ hvm)
  · intro h j hj hj'
    by_cases a : j = 1
    · simp [a, wt, bound, hs]
    by_cases b : j = 2
    · subst j
      simp [bound, arms]
      by_cases ha : p.n ∈ s
      · rw [ite_eq_left ha] at h₂
        have := (h ha).1
        omega
      · rw [ite_eq_right ha] at h₂
        omega
    apply (p.test s j (by omega) hs).mpr
    intro hb ha hu hv
    simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at hb
    have e := (h ha).2 _ (mem_filter.mpr ⟨hu, by omega⟩) _ (mem_filter.mpr ⟨hv, by omega⟩)
      hb.1.1
    simp [e] at hb

theorem split_iff : p.Split ↔ ∃ t ⊆ range p.n, t.card = p.k ∧ p.Complete t := by
  have hn : p.n ∈ range p.arms := mem_range.mpr (by unfold arms; omega)
  have hr : range p.n ⊆ range p.arms := range_mono (mem_range.mp hn).le
  constructor
  · rintro ⟨s, hs, h, h'⟩
    have he := card_sdiff_of_subset hs
    rw [card_range] at he
    have harm : p.arms = 2 * (p.n + 1) := rfl
    have := p.size_le h
    have := p.size_le h'
    obtain ⟨u, hu, hfit, hcard⟩ : ∃ u, p.n ∈ u ∧ p.Fits u ∧ u.card = p.n + 1 := by
      by_cases ha : p.n ∈ s
      · exact ⟨s, ha, h, by omega⟩
      · exact ⟨_, mem_sdiff.mpr ⟨hn, ha⟩, h', by omega⟩
    obtain ⟨hk, hc⟩ := (p.fits_iff u hcard).mp hfit hu
    obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq hk
    exact ⟨t, fun _ hv => mem_range.mpr (mem_filter.mp (ht hv)).2, ht',
      fun a ha b hb => hc a (ht ha) b (ht hb)⟩
  · rintro ⟨t, ht, ht', hc⟩
    have hk := card_le_card ht
    rw [card_range] at hk
    let u := t ∪ (range p.arms \ range p.n)
    have ha : p.n ∈ u := mem_union_right _ (mem_sdiff.mpr ⟨hn, by simp⟩)
    have hsize : p.n + 1 ≤ u.card := by
      have he := card_sdiff_of_subset hr
      rw [card_range, card_range] at he
      have harm : p.arms = 2 * (p.n + 1) := rfl
      exact le_trans (by omega : p.n + 1 ≤ (range p.arms \ range p.n).card)
        (card_le_card subset_union_right)
    obtain ⟨s, h₁, h₂, h₃⟩ := exists_subsuperset_card_eq
      (insert_subset ha (show t ⊆ u from subset_union_left))
      ((card_insert_le ..).trans (Nat.add_le_add_right hk 1)) hsize
    have hs : s ⊆ range p.arms := h₂.trans (union_subset (ht.trans hr) sdiff_subset)
    have hns : p.n ∈ s := h₁ (mem_insert_self ..)
    have hf : s.filter (· < p.n) = t := by
      ext i
      rw [mem_filter]
      constructor
      · rintro ⟨hi, hi'⟩
        exact (mem_union.mp (h₂ hi)).resolve_right fun h => (mem_sdiff.mp h).2 (mem_range.mpr hi')
      · exact fun hi => ⟨h₁ (mem_insert_of_mem hi), mem_range.mp (ht hi)⟩
    refine ⟨s, hs, (p.fits_iff s h₃).mpr (fun _ => by rw [hf]; exact ⟨ht'.ge, hc⟩), ?_⟩
    apply (p.fits_iff _ (by rw [card_sdiff_of_subset hs, card_range, arms, h₃]; omega)).mpr
    exact fun h => ((mem_sdiff.mp h).2 hns).elim

/-! ### A tree of events and the graph on its slots

Event `pos i j` on arm `i` at level `j` has a block of vertices. Its first `wt i j`
vertices also belong to the next event. At the last level every arm leads to the same root.
Unused slots are isolated. -/

def pos (i j : ℕ) := p.arms * j + i
def root := p.arms * (p.last + 1)
def stride := p.cap + p.peak
def count := p.stride * (p.root + 1)
def base (x : ℕ) := x / p.stride
def off (x : ℕ) := x % p.stride
def arm (e : ℕ) := e % p.arms
def level (e : ℕ) := e / p.arms
def parent (e : ℕ) := if e + p.arms < p.root then e + p.arms else p.root

def links (e : ℕ) := if e = p.root then 0 else p.wt (p.arm e) (p.level e)

def size (e : ℕ) :=
  if e = p.root then 2 * p.peak + 4 else if e < p.arms then 0 else
    p.cap - (p.bound (p.level e) + p.wt (p.arm e) (p.level e - 1)) + p.links e

def top (x : ℕ) := if p.off x < p.links (p.base x) then p.parent (p.base x) else p.base x

def Active (x : ℕ) := p.off x < p.size (p.base x)

def On (x e : ℕ) := p.Active x ∧ (p.base x = e ∨ p.top x = e)

def meets (x y : ℕ) : Bool :=
  decide (p.off x < p.size (p.base x)) && decide (p.off y < p.size (p.base y)) &&
    (decide (p.base x = p.base y) || decide (p.base x = p.top y) ||
      decide (p.top x = p.base y) || decide (p.top x = p.top y))

def edges := ((List.range p.count) ×ˢ (List.range p.count)).filter fun e =>
  decide (e.1 < e.2) && p.meets e.1 e.2

abbrev output : PathwidthChordalGraphsInstance := (p.count, p.edges, p.cap - 1)

abbrev V := Fin p.count

theorem meet_iff (x y : ℕ) : p.meets x y = true ↔ ∃ e, p.On x e ∧ p.On y e := by
  simp only [meets, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, On, Active]
  constructor
  · rintro ⟨⟨ha, hb⟩, ((h | h) | h) | h⟩
    · exact ⟨_, ⟨ha, .inl h⟩, hb, .inl rfl⟩
    · exact ⟨_, ⟨ha, .inl h⟩, hb, .inr rfl⟩
    · exact ⟨_, ⟨ha, .inr h⟩, hb, .inl rfl⟩
    · exact ⟨_, ⟨ha, .inr h⟩, hb, .inr rfl⟩
  · rintro ⟨e, ⟨ha, hx⟩, hb, hy⟩
    exact ⟨⟨ha, hb⟩, by omega⟩

theorem edge_iff (x y : ℕ) : (x, y) ∈ p.edges ↔
    x < p.count ∧ y < p.count ∧ x < y ∧ ∃ e, p.On x e ∧ p.On y e := by
  simp [edges, meet_iff, and_assoc]

theorem adj (x y : p.V) : (Graph p.output).Adj x y ↔
    x ≠ y ∧ ∃ e, p.On x e ∧ p.On y e := by
  change (edgeGraph p.count p.edges).Adj x y ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, p.edge_iff, p.edge_iff]
  simp only [Fin.isLt, true_and]
  constructor
  · rintro ⟨h, ⟨_, he⟩ | ⟨_, e, hy, hx⟩⟩
    · exact ⟨h, he⟩
    · exact ⟨h, e, hx, hy⟩
  · rintro ⟨h, e, hx, hy⟩
    refine ⟨h, ?_⟩
    rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun he => h (Fin.ext he)) with hl | hl
    · exact .inl ⟨hl, e, hx, hy⟩
    · exact .inr ⟨hl, e, hy, hx⟩

theorem stride_pos : 0 < p.stride := by unfold stride cap; omega

theorem base_le (x : p.V) : p.base x ≤ p.root := by
  have h : x.val < p.stride * (p.root + 1) := x.isLt
  rw [Nat.mul_comm] at h
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p.stride_pos).mpr h)

theorem top_ge (x : p.V) : p.base x ≤ p.top x := by
  have h := p.base_le x
  unfold top parent
  split_ifs <;> omega

-- In any induced subgraph, a vertex minimizing top is simplicial: a neighbor that
-- only meets it at the lower end must either stop there or have the same parent.
theorem common {x y : p.V} (h : (Graph p.output).Adj x y) (hle : p.top x ≤ p.top y) :
    p.On y (p.top x) := by
  obtain ⟨_, e, ⟨_, hx⟩, hy, hy'⟩ := (p.adj x y).mp h
  refine ⟨hy, ?_⟩
  have := p.top_ge x
  have := p.top_ge y
  have step (v : p.V) : p.top v = p.base v ∨ p.top v = p.parent (p.base v) := by
    unfold top
    split <;> simp
  have := step x
  have := step y
  grind

def event (e : ℕ) : Finset p.V := by classical exact univ.filter (fun x => p.On x e)

@[simp] theorem mem_event {e : ℕ} {x : p.V} : x ∈ p.event e ↔ p.On x e := by
  classical simp [event]

theorem clique (e : ℕ) : (Graph p.output).IsClique (p.event e : Set p.V) := by
  intro x hx y hy h
  exact (p.adj x y).mpr ⟨h, e, (p.mem_event).mp hx, (p.mem_event).mp hy⟩

theorem domino (x : p.V) :
    {s : Set p.V | Maximal (Graph p.output).IsClique s ∧ x ∈ s}.ncard ≤ 2 := by
  classical
  by_cases ha : p.Active x
  · let c (e : ℕ) : Set p.V := p.event e
    apply le_trans (Set.ncard_le_ncard (t := {c (p.base x), c (p.top x)}) ?_)
    · exact (Set.ncard_insert_le ..).trans (by simp)
    rintro s ⟨hs, hx⟩
    obtain ⟨v, hv, hm⟩ := s.toFinset.exists_min_image (fun v => p.top v)
      ⟨x, Set.mem_toFinset.mpr hx⟩
    have hv' := Set.mem_toFinset.mp hv
    have hvA : p.Active v := by
      by_cases h : v = x
      · exact h.symm ▸ ha
      · obtain ⟨_, _, hx', _⟩ := (p.adj _ _).mp (hs.1 hv' hx h)
        exact hx'.1
    have sub : s ⊆ c (p.top v) := by
      intro y hy
      apply p.mem_event.mpr
      by_cases h : v = y
      · subst y; exact ⟨hvA, Or.inr rfl⟩
      · exact p.common (hs.1 hv' hy h) (hm y (Set.mem_toFinset.mpr hy))
    have eq := Set.Subset.antisymm sub (hs.2 (p.clique _) sub)
    have h := (p.mem_event.mp (sub hx)).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq]
    exact h.imp (fun e => congrArg c e.symm) (fun e => congrArg c e.symm)
  · apply le_trans (Set.ncard_le_ncard (t := {{x}}) ?_) (by simp)
    rintro s ⟨hs, hx⟩
    apply Set.mem_singleton_iff.mpr
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hx)
    intro y hy
    by_contra h
    obtain ⟨_, _, _, he⟩ := (p.adj y x).mp (hs.1 hy hx h)
    exact ha he.1

theorem chordal (k : ℕ) (hk : 4 ≤ k) :
    ¬(SimpleGraph.cycleGraph k).IsIndContained (Graph p.output) := by
  rintro ⟨f⟩
  obtain ⟨i, _, hmin⟩ := univ.exists_min_image (fun i : Fin k => p.top (f i))
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let a : Fin k := ⟨if i.val = 0 then k - 1 else i.val - 1, by split <;> omega⟩
  let b : Fin k := ⟨if i.val + 1 = k then 0 else i.val + 1, by split <;> omega⟩
  have near (u v : Fin k) : (SimpleGraph.cycleGraph k).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      u.val = 0 ∧ v.val + 1 = k ∨ v.val = 0 ∧ u.val + 1 = k := by
    rw [SimpleGraph.cycleGraph_adj']
    have := Fin.coe_int_sub_eq_ite u v
    have := Fin.coe_int_sub_eq_ite v u
    split_ifs at * <;> omega
  have ha : (SimpleGraph.cycleGraph k).Adj i a := by
    rw [near]; dsimp only [a]; split <;> omega
  have hb : (SimpleGraph.cycleGraph k).Adj i b := by
    rw [near]; dsimp only [b]; split <;> omega
  have hn : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    dsimp only [a, b] at he
    split_ifs at he <;> omega
  have hd : ¬(SimpleGraph.cycleGraph k).Adj a b := by
    have := (near i a).mp ha
    have := (near i b).mp hb
    rw [near]
    omega
  exact hd (f.map_rel_iff.mp ((p.adj _ _).mpr ⟨f.injective.ne hn, p.top (f i),
    p.common (f.map_rel_iff.mpr ha) (hmin a (mem_univ _)),
    p.common (f.map_rel_iff.mpr hb) (hmin b (mem_univ _))⟩))

theorem well : WellFormed p.output := by
  refine ⟨⟨⟨List.Nodup.filter _ (List.nodup_range.product List.nodup_range), ?_⟩,
    p.chordal, show 0 < p.cap - 1 by unfold cap; omega⟩, p.domino⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, hxy, _⟩ := (p.edge_iff x y).mp h
  exact ⟨hx, hy, hxy.ne, fun hr => hxy.not_gt ((p.edge_iff y x).mp hr).2.2.1⟩

/-! ### Sizes and incidences of the event cliques -/

variable {p} {i j e : ℕ}

theorem pos_lt (hi : i < p.arms) (hj : j ≤ p.last) : p.pos i j < p.root := by
  unfold pos root
  rw [Nat.mul_succ]
  have := Nat.mul_le_mul_left p.arms hj
  omega

theorem pos_ge (p : Profile) (i : ℕ) (hj : 1 ≤ j) : p.arms ≤ p.pos i j := by
  have h := Nat.mul_le_mul_left p.arms hj
  unfold pos
  omega

theorem next_pos (p : Profile) (i j : ℕ) : p.pos i j + p.arms = p.pos i (j + 1) := by
  simp [pos, Nat.mul_succ, Nat.add_right_comm]

theorem pos_arm (hi : i < p.arms) (j : ℕ) : p.arm (p.pos i j) = i := by
  simp [arm, pos, Nat.mod_eq_of_lt hi]

theorem pos_level (hi : i < p.arms) (j : ℕ) : p.level (p.pos i j) = j := by
  simp [level, pos, Nat.mul_add_div p.arms_pos, Nat.div_eq_of_lt hi]

theorem links_pos (hi : i < p.arms) (hj : j ≤ p.last) : p.links (p.pos i j) = p.wt i j := by
  simp [links, (pos_lt hi hj).ne, pos_arm hi, pos_level hi]

theorem size_pos (hi : i < p.arms) (hj : 1 ≤ j) (hl : j ≤ p.last) :
    p.size (p.pos i j) = p.cap - (p.bound j + p.wt i (j - 1)) + p.wt i j := by
  simp [size, (pos_lt hi hl).ne, (p.pos_ge i hj).not_gt, links_pos hi hl, pos_level hi, pos_arm hi]

theorem root_pos (p : Profile) : 0 < p.root := Nat.mul_pos p.arms_pos (Nat.succ_pos _)

theorem coords (h : e < p.root) :
    p.arm e < p.arms ∧ p.level e ≤ p.last ∧ p.pos (p.arm e) (p.level e) = e := by
  rw [root, Nat.mul_comm] at h
  exact ⟨Nat.mod_lt _ p.arms_pos, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p.arms_pos).mpr h),
    Nat.div_add_mod _ _⟩

def chunk (p : Profile) (e b : ℕ) : Finset p.V :=
  univ.filter fun x => p.base x = e ∧ p.off x < b

@[simp] theorem mem_chunk {b : ℕ} {x : p.V} :
    x ∈ p.chunk e b ↔ p.base x = e ∧ p.off x < b := by simp [chunk]

theorem slot (he : e ≤ p.root) {b : ℕ} (hb : b < p.stride) :
    ∃ x : p.V, p.base x = e ∧ p.off x = b := by
  have h : p.stride * (e + 1) ≤ p.stride * (p.root + 1) :=
    Nat.mul_le_mul_left p.stride (Nat.succ_le_succ he)
  rw [Nat.mul_succ] at h
  refine ⟨⟨p.stride * e + b, show p.stride * e + b < p.stride * (p.root + 1) by omega⟩, ?_⟩
  simp [base, off, Nat.mul_add_div p.stride_pos, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]

theorem chunk_card (he : e ≤ p.root) {b : ℕ} (hb : b ≤ p.stride) : (p.chunk e b).card = b := by
  refine Eq.trans ?_ (card_range b)
  apply card_bij (fun (x : p.V) _ => p.off x)
  · exact fun x hx => mem_range.mpr (mem_chunk.mp hx).2
  · intro x hx y hy heq
    apply Fin.ext
    rw [← Nat.div_add_mod x.val p.stride, ← Nat.div_add_mod y.val p.stride]
    change p.stride * p.base x + p.off x = p.stride * p.base y + p.off y
    rw [(mem_chunk.mp hx).1, (mem_chunk.mp hy).1, heq]
  · intro a ha
    obtain ⟨x, hx, hx'⟩ := slot he ((mem_range.mp ha).trans_le hb)
    exact ⟨x, mem_chunk.mpr ⟨hx, hx'.trans_lt (mem_range.mp ha)⟩, hx'⟩

def con (p : Profile) (i j : ℕ) := p.chunk (p.pos i j) (p.wt i j)

theorem con_card (hk : p.k ≤ p.n) (hi : i < p.arms) (hj : j ≤ p.last) :
    (p.con i j).card = p.wt i j :=
  chunk_card (pos_lt hi hj).le ((p.le_peak hk i j hj).trans (Nat.le_add_left ..))

theorem con_arm (hi : i < p.arms) {x : p.V} (hx : x ∈ p.con i j) : p.arm (p.base x) = i :=
  (congrArg p.arm (mem_chunk.mp hx).1).trans (pos_arm hi j)

theorem link_active (p : Profile) (e : ℕ) : p.links e ≤ p.size e := by
  unfold size
  split
  · simp [links, *]
  split
  · rename_i h
    simp [links, level, Nat.div_eq_of_lt h, wt]
  · omega

theorem connector (hi : i < p.arms) (hl : j ≤ p.last) {x : p.V} (hx : x ∈ p.con i j) :
    p.Active x ∧ p.base x = p.pos i j ∧ p.top x = p.parent (p.pos i j) := by
  obtain ⟨hb, ho⟩ := mem_chunk.mp hx
  rw [← links_pos hi hl, ← hb] at ho
  exact ⟨ho.trans_le (p.link_active _), hb, by rw [top, ite_eq_left ho, hb]⟩

theorem incidence {x : p.V} : x ∈ p.event e ↔
    x ∈ p.chunk e (p.size e) ∨ (p.off x < p.links (p.base x) ∧ p.parent (p.base x) = e) := by
  rw [mem_event, mem_chunk, On, Active, top]
  have := p.link_active (p.base x)
  split <;> grind

theorem stage (hi : i < p.arms) (hj : 1 ≤ j) (hl : j ≤ p.last) :
    p.event (p.pos i j) = p.chunk (p.pos i j) (p.size (p.pos i j)) ∪ p.con i (j - 1) := by
  have prev : p.pos i (j - 1) + p.arms = p.pos i j := by
    rw [next_pos, Nat.sub_add_cancel hj]
  have lt := pos_lt hi hl
  ext x
  rw [incidence, mem_union]
  apply or_congr_right
  rw [con, mem_chunk, ← links_pos hi (show j - 1 ≤ p.last by omega), parent]
  split_ifs <;> grind

theorem event_card (hk : p.k ≤ p.n) (hi : i < p.arms) (hj : 1 ≤ j) (hl : j ≤ p.last) :
    (p.event (p.pos i j)).card + p.bound j = p.cap + p.wt i j := by
  have hp : j - 1 ≤ p.last := by omega
  have := p.room j hl
  have := p.le_peak hk i (j - 1) hp
  have := p.le_peak hk i j hl
  have hs : p.size (p.pos i j) ≤ p.stride := by rw [size_pos hi hj hl, stride]; omega
  rw [stage hi hj hl, card_union_of_disjoint, chunk_card (pos_lt hi hl).le hs,
    con_card hk hi hp, size_pos hi hj hl]
  · omega
  · apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_chunk.mp hx).1.symm.trans (mem_chunk.mp hy).1
    have := congrArg p.level h
    rw [pos_level hi, pos_level hi] at this
    omega

theorem event_arm (hi : i < p.arms) (hj : 1 ≤ j) (hl : j ≤ p.last) {x : p.V}
    (hx : x ∈ p.event (p.pos i j)) : p.arm (p.base x) = i := by
  rw [stage hi hj hl] at hx
  rcases mem_union.mp hx with h | h
  · rw [(mem_chunk.mp h).1, pos_arm hi]
  · exact con_arm hi h

theorem parent_next (hi : i < p.arms) (hj : j < p.last) :
    p.parent (p.pos i j) = p.pos i (j + 1) := by
  rw [parent, next_pos, ite_eq_left (pos_lt hi hj)]

theorem parent_last (p : Profile) (i : ℕ) : p.parent (p.pos i p.last) = p.root := by
  rw [parent, next_pos]
  simp [pos, root]

theorem core (p : Profile) : p.event p.root = p.chunk p.root (2 * p.peak + 4) ∪
    (range p.arms).biUnion (fun i => p.con i p.last) := by
  ext x
  rw [incidence, mem_union, show p.size p.root = 2 * p.peak + 4 by simp [size]]
  apply or_congr_right
  constructor
  · rintro ⟨ho, he⟩
    have h : p.base x < p.root := lt_of_le_of_ne (p.base_le x) fun hh => by
      simp [links, hh] at ho
    obtain ⟨hi, hl, hp⟩ := coords h
    have ht : p.level (p.base x) = p.last := by
      by_contra! hn
      have h' := parent_next hi (lt_of_le_of_ne hl hn)
      rw [hp, he] at h'
      exact (pos_lt hi (Nat.succ_le_of_lt (lt_of_le_of_ne hl hn))).ne h'.symm
    rw [ht] at hp
    refine mem_biUnion.mpr ⟨_, mem_range.mpr hi, mem_chunk.mpr ⟨hp.symm, ?_⟩⟩
    rwa [← links_pos hi le_rfl, hp]
  · intro h
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp h
    have hi := mem_range.mp ha
    obtain ⟨hb, ho⟩ := mem_chunk.mp hx
    rw [hb, links_pos hi le_rfl, parent_last]
    exact ⟨ho, rfl⟩

theorem disjoint_con {s : Finset ℕ} (hs : s ⊆ range p.arms) (f : ℕ → ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun i => p.con i (f i)) := by
  intro i hi b hb hne
  exact disjoint_left.mpr fun _ hx hy => hne
    ((con_arm (mem_range.mp (hs hi)) hx).symm.trans (con_arm (mem_range.mp (hs hb)) hy))

theorem core_card (p : Profile) (hk : p.k ≤ p.n) : (p.event p.root).card = p.cap := by
  have hd : Disjoint (p.chunk p.root (2 * p.peak + 4))
      ((range p.arms).biUnion (fun i => p.con i p.last)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hy
    exact (pos_lt (mem_range.mp hi) le_rfl).ne
      ((mem_chunk.mp he).1.symm.trans (mem_chunk.mp hx).1)
  have hs : 2 * p.peak + 4 ≤ p.stride := by rw [stride, cap, Nat.add_mul]; omega
  rw [core, card_union_of_disjoint hd, chunk_card le_rfl hs,
    card_biUnion (disjoint_con (p := p) (Subset.refl _) (fun _ => p.last)),
    sum_congr rfl (g := fun _ => p.peak) (fun i hi =>
      (con_card hk (mem_range.mp hi) le_rfl).trans (p.final i)), sum_const, card_range,
    smul_eq_mul, cap, Nat.add_mul]
  omega

/-! ### Recover a split from a decomposition -/

variable {r : ℕ} {X : Fin r → Finset p.V} {t : ℕ → Fin r}

theorem choose_times (hX : IsPathDecomposition (Graph p.output) X) :
    ∃ t : ℕ → Fin r, ∀ e, p.event e ⊆ X (t e) := by
  classical
  have nv : 0 < p.count := Nat.mul_pos p.stride_pos (Nat.succ_pos _)
  have first (x : p.V) : ∃ u, x ∈ X u ∧ ∀ v, x ∈ X v → u ≤ v := by
    let s := univ.filter (x ∈ X ·)
    obtain ⟨u, hu⟩ := hX.1 x
    have hs : s.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
    exact ⟨s.min' hs, (mem_filter.mp (min'_mem s hs)).2,
      fun v hv => min'_le s v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
  choose f hf hm using first
  refine Classical.axiomOfChoice (β := fun _ : ℕ => Fin r) (r := fun e v => p.event e ⊆ X v) ?_
  intro e
  by_cases he : (p.event e).Nonempty
  · obtain ⟨x, hx, hmax⟩ := (p.event e).exists_max_image f he
    refine ⟨f x, fun y hy => ?_⟩
    by_cases h : x = y
    · subst y; exact hf x
    obtain ⟨u, hx', hy'⟩ := hX.2.1 x y (p.clique e hx hy h)
    exact hX.2.2 y _ _ _ (hmax y hy) (hm x u hx') (hf y) hy'
  · exact ⟨f ⟨0, nv⟩, fun x hx => (he ⟨x, hx⟩).elim⟩

def Between (u v w : Fin r) := u ≤ v ∧ v ≤ w ∨ w ≤ v ∧ v ≤ u

theorem spans (hX : IsPathDecomposition (Graph p.output) X)
    (ht : ∀ e, p.event e ⊆ X (t e)) (hi : i < p.arms) (hl : j ≤ p.last) {v : Fin r}
    (hv : Between (t (p.pos i j)) v (t (p.parent (p.pos i j)))) : p.con i j ⊆ X v := by
  intro x hx
  obtain ⟨ha, hb, he⟩ := connector hi hl hx
  have h₁ := ht _ (p.mem_event.mpr ⟨ha, .inl hb⟩)
  have h₂ := ht _ (p.mem_event.mpr ⟨ha, .inr he⟩)
  rcases hv with h | h
  · exact hX.2.2 _ _ _ _ h.1 h.2 h₁ h₂
  · exact hX.2.2 _ _ _ _ h.1 h.2 h₂ h₁

theorem same_side (hk : p.k ≤ p.n) (hX : IsPathDecomposition (Graph p.output) X)
    (ht : ∀ e, p.event e ⊆ X (t e)) (hc : X (t p.root) = p.event p.root)
    (hi : i < p.arms) (hj : 1 ≤ j) (hl : j ≤ p.last) :
    t (p.pos i j) < t p.root ↔ t (p.pos i 1) < t p.root := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih (by omega)]
    have hh : ¬Between (t (p.pos i j)) (t p.root) (t (p.pos i (j + 1))) := by
      intro h
      rw [← parent_next hi hl] at h
      have hj' : j < p.last := hl
      have sub := spans hX ht hi hj'.le h
      rw [hc] at sub
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (p.con i j).card by
        rw [con_card hk hi hj'.le]; exact p.positive i j hj)
      obtain ⟨_, hb, he⟩ := connector hi hj'.le hx
      rw [parent_next hi hl] at he
      have := (p.mem_event.mp (sub hx)).2
      have := pos_lt hi hl
      have := pos_lt hi hj'.le
      omega
    unfold Between at hh
    omega

-- The first crossing can occur later than j: bags need not run monotonically along an arm.
theorem crossing (hX : IsPathDecomposition (Graph p.output) X)
    (ht : ∀ e, p.event e ⊆ X (t e)) (hi : i < p.arms) (hl : j ≤ p.last) {v : Fin r}
    (hv : Between (t (p.pos i j)) v (t p.root)) :
    ∃ l, j ≤ l ∧ l ≤ p.last ∧ p.con i l ⊆ X v := by
  induction hl using Nat.decreasingInduction with
  | self => exact ⟨_, le_rfl, le_rfl, spans hX ht hi le_rfl (by rwa [parent_last])⟩
  | of_succ j hj ih =>
    by_cases h : Between (t (p.pos i j)) v (t (p.pos i (j + 1)))
    · exact ⟨_, le_rfl, hj.le, spans hX ht hi hj.le (by rwa [parent_next hi hj])⟩
    obtain ⟨l, h₁, h₂, h₃⟩ := ih (by unfold Between at *; omega)
    exact ⟨l, by omega, h₂, h₃⟩

theorem side_bound (hk : p.k ≤ p.n) (hX : IsPathDecomposition (Graph p.output) X)
    (ht : ∀ e, p.event e ⊆ X (t e)) (hcap : ∀ v, (X v).card ≤ p.cap)
    {s : Finset ℕ} (hs : s ⊆ range p.arms) (b : Prop)
    (hb : ∀ i ∈ s, t (p.pos i 1) < t p.root ↔ b) : p.Fits s := by
  classical
  have hc : X (t p.root) = p.event p.root :=
    (eq_of_subset_of_card_le (ht _) ((hcap _).trans_eq (p.core_card hk).symm)).symm
  intro j hj hl
  by_cases hne : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hne]
  let q (i : ℕ) := (t (p.pos i j)).val
  let c := (t p.root).val
  obtain ⟨a, ha, hm⟩ := s.exists_min_image (fun i => (q i - c) + (c - q i)) hne
  have side (i : ℕ) (hi : i ∈ s) : q i < c ↔ b :=
    (same_side hk hX ht hc (mem_range.mp (hs hi)) hj hl).trans (hb i hi)
  have ha' := mem_range.mp (hs ha)
  let v := t (p.pos a j)
  have charge (i : ℕ) (hi : i ∈ s.erase a) : ∃ l, j ≤ l ∧ l ≤ p.last ∧ p.con i l ⊆ X v := by
    have his := (mem_erase.mp hi).2
    apply crossing hX ht (mem_range.mp (hs his)) hl
    have := (side i his).trans (side a ha).symm
    have := hm i his
    change q i ≤ q a ∧ q a ≤ c ∨ c ≤ q a ∧ q a ≤ q i
    omega
  choose! f h₁ h₂ h₃ using charge
  have hsub := (erase_subset a s).trans hs
  let U := (s.erase a).biUnion (fun i => p.con i (f i))
  have hu : U ⊆ X v := biUnion_subset.mpr h₃
  have hd : Disjoint (p.event (p.pos a j)) U := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hy
    exact (mem_erase.mp hi).1 ((con_arm (mem_range.mp (hsub hi)) he).symm.trans
      (event_arm ha' hj hl hx))
  have h := (card_le_card (union_subset (ht (p.pos a j)) hu)).trans (hcap v)
  unfold U at h
  rw [card_union_of_disjoint hd, card_biUnion (disjoint_con hsub f)] at h
  have hle : (∑ i ∈ s.erase a, p.wt i j) ≤ ∑ i ∈ s.erase a, (p.con i (f i)).card := by
    apply sum_le_sum
    intro i hi
    rw [con_card hk (mem_range.mp (hsub hi)) (h₂ i hi)]
    exact p.mono hk i (h₁ i hi)
  have := event_card hk ha' hj hl
  rw [← add_sum_erase _ _ ha]
  omega

theorem necessary (hk : p.k ≤ p.n) (h : PathwidthChordalGraphsFeasible p.output) : p.Split := by
  obtain ⟨r, X, hX, hcap⟩ := h
  change ∀ v, (X v).card ≤ p.cap - 1 + 1 at hcap
  rw [Nat.sub_add_cancel (by unfold cap; omega : 1 ≤ p.cap)] at hcap
  obtain ⟨t, ht⟩ := choose_times (p := p) hX
  let s := (range p.arms).filter fun i => t (p.pos i 1) < t p.root
  have hs : s ⊆ range p.arms := filter_subset _ _
  refine ⟨s, hs, side_bound hk hX ht hcap hs True (fun _ h => iff_true_intro (mem_filter.mp h).2),
    side_bound hk hX ht hcap sdiff_subset False ?_⟩
  intro i hi
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
  exact iff_false_intro fun h => hb (mem_filter.mpr ⟨ha, h⟩)

/-! ### A layout from a split

On either side, use event number as time from the outside. At an event only its own arm
can contribute private vertices. An earlier arm in the round contributes its current
connector; a later one can still contribute its previous connector. -/

theorem top_le (p : Profile) (x : p.V) : p.top x ≤ p.root := by
  have := p.base_le x
  unfold top parent
  split_ifs <;> omega

theorem active_ge {x : p.V} (ha : p.Active x) : p.arms ≤ p.base x := by
  by_contra! h
  have hr : p.arms ≤ p.root := by rw [root, Nat.mul_succ]; omega
  simp [Active, size, h, (h.trans_le hr).ne] at ha

theorem other_arm (hi : i < p.arms) (hl : j ≤ p.last) {x : p.V}
    (hb : p.base x ≤ p.pos i j) (ht : p.pos i j ≤ p.top x) {a : ℕ}
    (ha : p.arm (p.base x) = a) (hne : a ≠ i) :
    x ∈ p.con a (if a < i then j else j - 1) := by
  obtain ⟨ha', hd, he⟩ := coords (hb.trans_lt (pos_lt hi hl))
  rw [ha] at ha' he
  have hlt : p.base x < p.pos i j := lt_of_le_of_ne hb fun h =>
    hne (ha.symm.trans ((congrArg p.arm h).trans (pos_arm hi j)))
  have ho : p.off x < p.links (p.base x) := by
    by_contra h
    rw [top, ite_eq_right h] at ht
    omega
  rw [top, ite_eq_left ho, parent] at ht
  have hm : p.pos i j ≤ p.base x + p.arms := by split at ht <;> omega
  have heq : p.level (p.base x) = if a < i then j else j - 1 := by
    unfold pos at he hlt hm
    split
    · by_contra! hh
      rcases lt_or_gt_of_ne hh with h | h
      · have := Nat.mul_le_mul_left p.arms (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left p.arms (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this
        omega
    · by_contra! hh
      by_cases h : j ≤ p.level (p.base x)
      · have := Nat.mul_le_mul_left p.arms h
        omega
      · have := Nat.mul_le_mul_left p.arms (show p.level (p.base x) + 1 + 1 ≤ j by omega)
        rw [Nat.mul_succ, Nat.mul_succ] at this
        omega
  rw [← heq, con, mem_chunk, ← links_pos ha' hd, he]
  exact ⟨rfl, ho⟩

theorem same_arm (hi : i < p.arms) (hl : j ≤ p.last) {x : p.V} (ha : p.Active x)
    (hb : p.base x ≤ p.pos i j) (ht : p.pos i j ≤ p.top x) (h : p.arm (p.base x) = i) :
    x ∈ p.event (p.pos i j) := by
  apply p.mem_event.mpr
  refine ⟨ha, ?_⟩
  obtain ⟨_, _, he⟩ := coords (hb.trans_lt (pos_lt hi hl))
  rw [h] at he
  by_cases hd : j ≤ p.level (p.base x)
  · have := Nat.mul_le_mul_left p.arms hd
    unfold pos at he hb ⊢
    omega
  · have := Nat.mul_le_mul_left p.arms (show p.level (p.base x) + 1 ≤ j by omega)
    rw [Nat.mul_succ] at this
    unfold pos at he ht ⊢
    unfold top parent at ht ⊢
    split_ifs at * <;> omega

theorem load (hk : p.k ≤ p.n) {s : Finset ℕ} (hs : s ⊆ range p.arms) (hf : p.Fits s)
    (he : e < p.root) (Y : Finset p.V)
    (hy : ∀ x ∈ Y, p.Active x ∧ p.arm (p.base x) ∈ s ∧ p.base x ≤ e ∧ e ≤ p.top x) :
    Y.card ≤ p.cap := by
  by_cases hne : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hi, hl, heq⟩ := coords he
  have hj : 1 ≤ p.level e := (Nat.le_div_iff_mul_le p.arms_pos).mpr (by
    rw [one_mul]; exact (active_ge (hy x hx).1).trans (hy x hx).2.2.1)
  generalize p.arm e = i at hi heq
  generalize p.level e = j at hj hl heq
  subst e
  let f (a : ℕ) := if a < i then j else j - 1
  let U := (s.erase i).biUnion fun a => p.con a (f a)
  have hu : U.card ≤ ∑ a ∈ s.erase i, p.wt a j := by
    refine card_biUnion_le.trans (sum_le_sum fun a ha => ?_)
    have h : f a ≤ j := by unfold f; split <;> omega
    rw [con_card hk (mem_range.mp (hs (mem_erase.mp ha).2)) (h.trans hl)]
    exact p.mono hk a h
  have sub (v : p.V) (hv : v ∈ Y) (hne : p.arm (p.base v) ≠ i) : v ∈ U := by
    obtain ⟨_, h, hb, ht⟩ := hy v hv
    exact mem_biUnion.mpr ⟨_, mem_erase.mpr ⟨hne, h⟩, other_arm hi hl hb ht rfl hne⟩
  have hsum := hf j hj hl
  by_cases h : i ∈ s
  · have hsub : Y ⊆ p.event (p.pos i j) ∪ U := by
      intro v hv
      obtain ⟨ha, _, hb, ht⟩ := hy v hv
      by_cases h' : p.arm (p.base v) = i
      · exact mem_union_left _ (same_arm hi hl ha hb ht h')
      · exact mem_union_right _ (sub v hv h')
    have := (card_le_card hsub).trans (card_union_le ..)
    have := event_card hk hi hj hl
    rw [← add_sum_erase _ _ h] at hsum
    omega
  · have hsub : Y ⊆ U := fun v hv => sub v hv fun h' => h (h' ▸ (hy v hv).2.1)
    rw [erase_eq_of_notMem h] at hu
    have := p.room j hl
    have := card_le_card hsub
    omega

variable (p) (s : Finset ℕ)

-- Reflect the right side about the core and put one singleton per unused slot at the end.
open Classical in
def present (x : p.V) (q : ℕ) : Prop :=
  if p.Active x then
    if p.arm (p.base x) ∈ s then p.base x ≤ q ∧ q ≤ p.top x
    else p.base x + q ≤ 2 * p.root ∧ 2 * p.root ≤ p.top x + q
  else q = 2 * p.root + 1 + x.val

abbrev Time := Fin (2 * p.root + 1 + p.count)

def bag (q : p.Time) : Finset p.V := by classical exact univ.filter fun x => p.present s x q

theorem in_bag (q : p.Time) (x : p.V) : x ∈ p.bag s q ↔ p.present s x q := by
  classical simp [bag]

def time (e : ℕ) : p.Time :=
  ⟨if p.arm e ∈ s then min e p.root else 2 * p.root - e, by split <;> omega⟩

theorem at_time {x : p.V} (h : p.On x e) : x ∈ p.bag s (p.time s e) := by
  obtain ⟨ha, he⟩ := h
  have := p.top_le x
  have := p.top_ge x
  have h' : e = p.root ∨ p.arm (p.base x) = p.arm e := by
    rcases he with he | he
    · exact .inr (congrArg _ he)
    rw [← he, top, parent]
    split_ifs <;> simp [arm]
  rw [in_bag, present, ite_eq_left ha]
  dsimp only [time]
  split_ifs <;> grind

theorem layout : IsPathDecomposition (Graph p.output) (p.bag s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases ha : p.Active x
    · exact ⟨_, p.at_time s (e := p.base x) ⟨ha, .inl rfl⟩⟩
    · refine ⟨⟨2 * p.root + 1 + x.val, Nat.add_lt_add_left x.isLt _⟩, ?_⟩
      rw [in_bag, present, ite_eq_right ha]
  · intro x y h
    obtain ⟨_, e, hx, hy⟩ := (p.adj x y).mp h
    exact ⟨p.time s e, p.at_time s hx, p.at_time s hy⟩
  · intro x a b c hab hbc ha hc
    rw [in_bag, present] at ha hc ⊢
    split_ifs at * <;> omega

theorem layout_bound (hk : p.k ≤ p.n) (hs : s ⊆ range p.arms) (hf : p.Fits s)
    (hg : p.Fits (range p.arms \ s)) (q : p.Time) : (p.bag s q).card ≤ p.cap := by
  have h (x : p.V) (hx : x ∈ p.bag s q) := (p.in_bag s q x).mp hx
  by_cases hq : 2 * p.root < q.val
  · have eq (x : p.V) (hx : x ∈ p.bag s q) : q.val = 2 * p.root + 1 + x.val := by
      have h' := h x hx
      have := p.top_le x
      unfold present at h'
      split_ifs at h' <;> omega
    have le : (p.bag s q).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      Fin.ext (Nat.add_left_cancel ((eq x hx).symm.trans (eq y hy))))
    exact le.trans (by unfold cap; omega)
  rcases lt_trichotomy q.val p.root with hq' | hq' | hq'
  · apply load hk hs hf hq'
    intro x hx
    have h' := h x hx
    have := p.top_le x
    unfold present at h'
    split_ifs at h' <;> first | exact ⟨by assumption, by assumption, h'⟩ | omega
  · rw [← p.core_card hk]
    apply card_le_card
    intro x hx
    have h' := h x hx
    have := p.top_le x
    rw [mem_event, On]
    unfold present at h'
    split_ifs at h' <;> first | exact ⟨by assumption, .inr (by omega)⟩ | omega
  · apply load hk sdiff_subset hg (show 2 * p.root - q.val < p.root by omega)
    intro x hx
    have h' := h x hx
    have := p.top_le x
    unfold present at h'
    split_ifs at h' <;> try omega
    exact ⟨by assumption, mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ p.arms_pos),
      by assumption⟩, by omega, by omega⟩

theorem feasible (hk : p.k ≤ p.n) : PathwidthChordalGraphsFeasible p.output ↔ p.Split := by
  refine ⟨necessary hk, ?_⟩
  rintro ⟨u, hu, hf, hg⟩
  refine ⟨_, p.bag u, p.layout u, fun q => ?_⟩
  change _ ≤ p.cap - 1 + 1
  rw [Nat.sub_add_cancel (by unfold cap; omega : 1 ≤ p.cap)]
  exact p.layout_bound u hk hu hf hg q

end Profile

/-! ### The polynomial-time bit map

Use the validated CLIQUE conversion to read the three fields. Only the vertex count
controls the enumeration of pairs. It is unary in the original CLIQUE input, so the
number of output slots is itself computable in unary. -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyDecode polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF BinaryNatArith

def readProfile (w : Bits) : Profile :=
  ⟨decodeNat (firstFrame w), decodeNat (firstFrame (afterFrame (afterFrame w))),
    firstFrame (afterFrame w)⟩

def emit (w : Bits) : Bits :=
  let p := readProfile w
  if w.isEmpty || decide (p.n < p.k) then [] else bitEncode p.output

def reduction (x : Bits) := emit (cliqueToDensest x)

theorem fields (n k m : ℕ) (es : List (ℕ × ℕ)) :
    readProfile (bitEncode (n, es, k, m)) = ⟨n, k, bitEncode es⟩ := by
  simp [readProfile, PolyRaw.encode_pair]

theorem unary : PolyCount (fun x => (readProfile (cliqueToDensest x)).n) := by
  have h (x : Bits) : (readProfile (cliqueToDensest x)).n ≤ x.length := by
    unfold cliqueToDensest
    cases hx : decodeKG x with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨k, n, b⟩ := v
      rw [decodeKG_eq_some_iff] at hx
      dsimp only
      split
      · rw [fields, hx]
        simp [encodeKG]
        omega
      · exact Nat.zero_le _
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hc := (polyPack (isPolyTime_cliqueToDensest.comp polyFirstFrame) hid).comp
    isPolyTime_clampedUnary
  have eq (x : Bits) : clampedUnary (delimit (firstFrame (cliqueToDensest x)) ++ x) =
      List.replicate (readProfile (cliqueToDensest x)).n false ++ [true] := by
    rw [clampedUnary, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl]
    exact congrArg (fun a => List.replicate a false ++ [true]) (min_eq_left (h x))
  simp only [Function.comp_def, eq] at hc
  -- Only the length of this string matters.
  simpa [PolyCount, Function.comp_def] using PolyCount.length (hc.comp polyTail)

abbrev Fast (f : Bits → ℕ) := IsPolyTime f

namespace Fast

variable {f g : Bits → ℕ}

theorem const (n : ℕ) : Fast (fun _ => n) := polyDecode (polyConst (bitEncode n))

theorem read {u : Bits → Bits} (hu : IsPolyTime u) : Fast (fun x => decodeNat (u x)) := by
  apply polyDecode
  simp only [BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode]
  exact hu.comp NormalizeMachine.isPolyTime_normalizeNat

theorem pair (hf : Fast f) (hg : Fast g) : IsPolyTime (fun x => (f x, g x)) :=
  polyDecode (polyPack (hf.comp polyEncode) (hg.comp polyEncode))

theorem add (hf : Fast f) (hg : Fast g) : Fast (fun x => f x + g x) :=
  (hf.pair hg).comp isPolyTime_natAdd

theorem mul (hf : Fast f) (hg : Fast g) : Fast (fun x => f x * g x) :=
  (hf.pair hg).comp isPolyTime_natMul

theorem sub (hf : Fast f) (hg : Fast g) : Fast (fun x => f x - g x) :=
  (hf.pair hg).comp isPolyTime_natSub

theorem div (hf : Fast f) (hg : Fast g) : Fast (fun x => f x / g x) :=
  (hf.pair hg).comp isPolyTime_natDiv

theorem mod (hf : Fast f) (hg : Fast g) : Fast (fun x => f x % g x) :=
  (hf.pair hg).comp isPolyTime_natMod

theorem lt (hf : Fast f) (hg : Fast g) : IsPolyTime (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp isPolyTime_natLt

theorem eq (hf : Fast f) (hg : Fast g) : IsPolyTime (fun x => decide (f x = g x)) := by
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    polyNatEq (hf.comp polyEncode) (hg.comp polyEncode)

theorem branch {b : Bits → Bool} (hb : IsPolyTime b) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if b x then f x else g x) := by
  apply polyDecode
  simp only [apply_ite bitEncode]
  exact polyIte hb (hf.comp polyEncode) (hg.comp polyEncode)

theorem cond {P : Bits → Prop} [∀ x, Decidable (P x)]
    (hb : IsPolyTime (fun x => decide (P x))) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if P x then f x else g x) := by
  simpa only [decide_eq_true_eq] using branch hb hf hg

theorem mark (hf : Fast f) (hg : Fast g) : Fast (fun x => Profile.mark (f x) (g x)) :=
  cond (hf.eq hg) (const 1) (const 0)

end Fast

structure Fields (p : Bits → Profile) : Prop where
  n : Fast (fun x => (p x).n)
  k : Fast (fun x => (p x).k)
  es : IsPolyTime (fun x => (p x).es)

namespace Fields

open Fast (const cond branch)

variable {p : Bits → Profile} (h : Fields p) {i j : Bits → ℕ}

include h

theorem arms : Fast (fun x => (p x).arms) := (const 2).mul (h.n.add (const 1))

theorem last : Fast (fun x => (p x).last) := (h.n.mul h.n).add (const 3)

theorem peak : Fast (fun x => (p x).peak) := h.n.add h.last

theorem cap : Fast (fun x => (p x).cap) :=
  ((h.arms.add (const 2)).mul h.peak).add (const 4)

theorem root : Fast (fun x => (p x).root) := h.arms.mul (h.last.add (const 1))

theorem stride : Fast (fun x => (p x).stride) := h.cap.add h.peak

theorem edge (hi : Fast i) (hj : Fast j) : IsPolyTime (fun x => (p x).edge (i x) (j x)) := by
  apply polyAnyF (P := samePair) _ ((hi.pair hj).comp polyEncode) h.es
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

theorem wt (hi : Fast i) (hj : Fast j) : Fast (fun x => (p x).wt (i x) (j x)) := by
  have lo := (hj.sub (const 3)).div h.n
  have up := (hj.sub (const 3)).mod h.n
  have bad := combine Bool.and (combine Bool.and (lo.lt up) (up.lt h.n))
    (polyNotB (h.edge lo up))
  exact cond (hj.eq (const 0)) (const 0) (cond (hj.eq (const 1)) (const 1)
    (cond (hj.eq (const 2))
      (cond (hi.eq h.n) (h.k.add (const 2)) (cond (hi.lt h.n) (const 1) (const 2)))
      ((h.n.add hj).add (branch bad (((hi.mark h.n).add (hi.mark lo)).add (hi.mark up))
        (const 0)))))

theorem bound (hj : Fast j) : Fast (fun x => (p x).bound (j x)) :=
  cond (hj.eq (const 1)) (h.n.add (const 1)) (cond (hj.eq (const 2)) h.arms
    (((h.n.add (const 1)).mul (h.n.add hj)).add (const 2)))

theorem links (hi : Fast i) : Fast (fun x => (p x).links (i x)) :=
  cond (hi.eq h.root) (const 0) (h.wt (hi.mod h.arms) (hi.div h.arms))

theorem size (hi : Fast i) : Fast (fun x => (p x).size (i x)) := by
  have l := hi.div h.arms
  exact cond (hi.eq h.root) (((const 2).mul h.peak).add (const 4))
    (cond (hi.lt h.arms) (const 0) ((h.cap.sub ((h.bound l).add
      (h.wt (hi.mod h.arms) (l.sub (const 1))))).add (h.links hi)))

theorem top (hi : Fast i) : Fast (fun x => (p x).top (i x)) := by
  have b := hi.div h.stride
  have u := b.add h.arms
  exact cond ((hi.mod h.stride).lt (h.links b)) (cond (u.lt h.root) u h.root) b

theorem meets (hi : Fast i) (hj : Fast j) : IsPolyTime fun x => (p x).meets (i x) (j x) := by
  have a := hi.div h.stride
  have b := hj.div h.stride
  exact combine Bool.and (combine Bool.and ((hi.mod h.stride).lt (h.size a))
    ((hj.mod h.stride).lt (h.size b))) (combine Bool.or (combine Bool.or
      (combine Bool.or (a.eq b) (a.eq (h.top hj))) ((h.top hi).eq b))
      ((h.top hi).eq (h.top hj)))

end Fields

def writePair (p : Profile) (i j : ℕ) : Bits :=
  if decide (i < j) && p.meets i j then bitEncode [(i, j)] else []

theorem encode_edges (p : Profile) : bitEncode p.edges = (List.range p.count).flatMap
    (fun i => (List.range p.count).flatMap (writePair p i)) := by
  change bitEncode (List.filter _ (List.product _ _)) = _
  rw [List.product, List.filter_flatMap, PolyRaw.encode_flatMap]
  apply congrArg (List.flatMap · (List.range p.count))
  funext i
  generalize List.range p.count = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons, writePair, apply_ite bitEncode,
      PolyRaw.encode_cons, PolyRaw.encode_nil, ih]
    split <;> simp

theorem poly_edges {p : Bits → Profile} (h : Fields p)
    (hc : PolyCount (fun x => (p x).count)) : IsPolyTime fun x => bitEncode (p x).edges := by
  simp only [encode_edges]
  apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := fun x i =>
    (List.range (p x).count).flatMap (writePair (p x) i)) hc
  apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := fun x =>
    writePair (p (afterFrame x)) (firstFrame x).length)
    (n := fun x => (p (afterFrame x)).count) (polyAfterFrame.comp hc)
  have h' : Fields (fun x => p (afterFrame (afterFrame x))) :=
    ⟨polyAfterFrame.comp (polyAfterFrame.comp h.n), polyAfterFrame.comp (polyAfterFrame.comp h.k),
      polyAfterFrame.comp (polyAfterFrame.comp h.es)⟩
  have hi : Fast (fun x => (firstFrame (afterFrame x)).length) :=
    polyDecode (PolyCount.length (polyAfterFrame.comp polyFirstFrame)).binary
  have hj : Fast (fun x => (firstFrame x).length) :=
    polyDecode (PolyCount.length polyFirstFrame).binary
  apply polyIte (combine Bool.and (hi.lt hj) (h'.meets hi hj)) _ (polyConst [])
  exact polyPack ((hi.pair hj).comp polyEncode) (polyConst [])

theorem poly : IsPolyTime reduction := by
  let p (x : Bits) := readProfile (cliqueToDensest x)
  have hw := isPolyTime_cliqueToDensest
  have h : Fields p := ⟨Fast.read (hw.comp polyFirstFrame),
    Fast.read (((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame),
    (hw.comp polyAfterFrame).comp polyFirstFrame⟩
  have ha := (PolyCount.const 2).mul (unary.add (.const 1))
  have hd := (unary.mul unary).add (.const 3)
  have ht := unary.add hd
  have hr := ha.mul (hd.add (.const 1))
  have hc : PolyCount (fun x => (p x).count) :=
    ((((ha.add (.const 2)).mul ht).add (.const 4)).add ht).mul (hr.add (.const 1))
  exact polyIte (combine Bool.or (hw.comp polyIsEmpty) (h.n.lt h.k)) (polyConst [])
    (polyPack hc.binary (polyPack (poly_edges h hc) ((h.cap.sub (.const 1)).comp polyEncode)))

/-! ### Correctness on all bit strings -/

theorem edge_read (n k u v : ℕ) (es : List (ℕ × ℕ)) :
    (Profile.mk n k (bitEncode es)).edge u v = true ↔ (u, v) ∈ es := by
  have h (b : Bits) (e : ℕ × ℕ) (hb : bitDecode b = some e) :
      samePair (bitEncode (u, v)) b = decide ((u, v) = e) := by
    obtain ⟨a, d⟩ := e
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    change some (decodeNat (firstFrame b)) = some a at h₁
    change some (decodeNat (afterFrame b)) = some d at h₂
    simp [samePair, PolyRaw.encode_pair, Option.some.inj h₁, Option.some.inj h₂]
  unfold Profile.edge
  rw [anyF_decode (Q := fun e => decide ((u, v) = e)) (bitDecode_bitEncode es) h]
  simp

theorem on_graph {n k : ℕ} {b : Bits} (hb : b.length = (pairs n).length) :
    pathwidthChordalDominoDec (emit (bitEncode (n, edgesOfBits n b, k, k.choose 2))) = true ↔
      ∃ s, (toGraph n b).IsNClique k s := by
  let es := edgesOfBits n b
  let p := Profile.mk n k (bitEncode es)
  have hnil : (bitEncode (n, es, k, k.choose 2)).isEmpty = false := by
    have h : delimit (encodeNat n) ≠ [] := by
      intro he
      have := congrArg List.length he
      rw [length_delimit, List.length_nil] at this
      omega
    simp [PolyRaw.encode_pair, h]
  change pathwidthChordalDominoDec (emit (bitEncode (n, es, k, k.choose 2))) = true ↔ _
  rw [emit, fields, exists_natClique_iff]
  simp only [hnil, Bool.false_or, decide_eq_true_eq]
  by_cases hk : n < k
  · rw [ite_eq_left hk]
    have hno : pathwidthChordalDominoDec [] = false := rfl
    rw [hno]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨s, hs, he, _⟩
    have h := card_le_card (show s ⊆ range n from fun i hi => mem_range.mpr (hs i hi))
    rw [card_range, he] at h
    omega
  rw [ite_eq_right hk]
  change pathwidthChordalDominoDec (bitEncode p.output) = true ↔ _
  simp only [pathwidthChordalDominoDec, bitDecode_bitEncode, decide_eq_true_eq, p.well, true_and,
    p.feasible (Nat.le_of_not_gt hk), p.split_iff]
  apply exists_congr
  intro s
  have hsub : s ⊆ range p.n ↔ ∀ v ∈ s, v < n := by simp [subset_iff, p]
  rw [hsub]
  apply and_congr_right
  intro hs
  apply and_congr_right
  intro _
  unfold Profile.Complete
  refine forall_congr' fun u => forall_congr' fun _ => forall_congr' fun v =>
    forall_congr' fun hv => forall_congr' fun huv => ?_
  exact (edge_read n k u v es).trans (mem_edges hb huv (hs _ hv))

theorem correct (x : Bits) : cliqueDec x = pathwidthChordalDominoDec (reduction x) := by
  have bad : pathwidthChordalDominoDec (emit []) = false := rfl
  rw [reduction, cliqueToDensest]
  cases hx : decodeKG x with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hx]
    exact bad.symm
  | some t =>
    obtain ⟨k, n, b⟩ := t
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    by_cases hb : b.length = (pairs n).length
    · simpa only [hb, ite_true, true_and] using (on_graph (k := k) hb).symm
    · simp [hb, bad]

end

/-- **SAT reduces to PATHWIDTH OF CHORDAL DOMINOES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kloks, Kratsch and Müller (1995). -/
public theorem satDec_polyManyOneRed_pathwidthChordalDomino :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthChordalDominoDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduction, poly, correct⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino
