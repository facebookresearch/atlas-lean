/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.Digraph.Orientation

/-!
# Restricted sets of rooted acyclic networks

Let `G` be a finite digraph that is acyclic (`Digraph.IsAcyclic`) and rooted at `r`: every vertex
is reached from `r` by a directed path. Write `u ≤ v` when a directed path leads from `u` to `v`.

A set `B` of vertices is restricted (`IsRestricted`) when, if `r ∉ B`, a vertex outside `B`, its
anchor (`IsAnchor`), has an arc into `B` and is the start of every arc entering `B`, and, if
`r ∈ B`, no arc enters `B`. A set is closed (`IsClosed`) when it contains every vertex between two
of its members. The smallest restricted set `R(v)` of a vertex `v` (`smallestRestricted`) is the
intersection of the restricted sets containing `v`. It is also the result of a closure procedure
(`IsRun`), which starts from `{v}` and repeatedly adjoins a vertex outside the current set that has
an arc into it and that the procedure's rule allows (`CanAdjoin`).

`restrictedSets_smallestRestricted` proves the basic properties of restricted sets and of `R(v)`:
restricted sets are closed and are reached from their anchor; unions of restricted sets that meet,
or that are joined by an arc, are restricted; the procedure reaches a set to which no vertex can be
adjoined, and that set is `R(v)` whatever the order of the additions; `R(v)` is restricted, the
smallest restricted set containing `v`, and connected; and a vertex with a single parent is its own
smallest restricted set.

## References

* [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks*
  (Section 3)][willson2010restricted] (not read; unverified)
-/

public section

open Relation

namespace Domains.Biology.Phylogenetics.RestrictedSets

variable {V : Type*}

/-- **Anchor of a set of vertices.** In a digraph $G$, a vertex $w$ is an anchor of a set $B$ of
vertices when $w \notin B$, some arc $(w, b)$ has $b \in B$, and every arc $(u, b)$ with
$u \notin B$ and $b \in B$ starts at $u = w$: all arcs entering $B$ from outside come from $w$.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks*
(Section 3, p. 7)][willson2010restricted] (not read; unverified). -/
def IsAnchor (G : Digraph V) (B : Set V) (w : V) : Prop :=
  w ∉ B ∧ (∃ b ∈ B, G.Adj w b) ∧ ∀ u b, G.Adj u b → u ∉ B → b ∈ B → u = w

/-- **Restricted set of vertices.** In a digraph $G$, with a vertex $r$ (the root in
`restrictedSets_smallestRestricted`), a set $B$ of vertices is restricted when, if $r \notin B$, it
has an anchor: a vertex $w \notin B$ such that some arc $(w, b)$ has $b \in B$ and every arc
entering $B$ from outside starts at $w$ (`IsAnchor`); and, if $r \in B$, no arc enters $B$ from
outside: every arc $(w, b)$ with $b \in B$ has $w \in B$. A restricted set is nonempty.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks*
(Section 3, p. 7)][willson2010restricted] (not read; unverified). -/
def IsRestricted (G : Digraph V) (r : V) (B : Set V) : Prop :=
  (r ∈ B → ∀ w b, G.Adj w b → b ∈ B → w ∈ B) ∧ (r ∉ B → ∃ w, IsAnchor G B w)

/-- **Closed set of vertices.** In a digraph $G$, write $u \le v$ when a directed path, possibly
of length $0$, leads from $u$ to $v$. A set $B$ of vertices is closed when every vertex $v$ with
$b_1 \le v \le b_2$ for some $b_1, b_2 \in B$ lies in $B$.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks*
(Section 3, p. 7)][willson2010restricted] (not read; unverified), stated there with
$b_1 < v < b_2$. -/
def IsClosed (G : Digraph V) (B : Set V) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v, ReflTransGen G.Adj b₁ v → ReflTransGen G.Adj v b₂ → v ∈ B

/-- **A vertex the closure procedure may adjoin.** In a digraph $G$, write $u \le v$ when a
directed path, possibly of length $0$, leads from $u$ to $v$. For a set $S$ of vertices, a vertex
$u$ may be adjoined to $S$ when $u \notin S$, some arc $(u, w)$ has $w \in S$, and either
(a) $u \not\le w'$ for some $w' \in S$, or (b) some arc $(u', v')$ with $u' \notin S$,
$u' \ne u$ and $v' \in S$ has $u \not\le u'$.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks* (Section 3,
algorithm Smallest restricted set, step (2), p. 9)][willson2010restricted]
(not read; unverified). -/
def CanAdjoin (G : Digraph V) (S : Set V) (u : V) : Prop :=
  u ∉ S ∧ (∃ w ∈ S, G.Adj u w) ∧
    ((∃ w' ∈ S, ¬ ReflTransGen G.Adj u w') ∨
      ∃ u' v', u' ∉ S ∧ u' ≠ u ∧ v' ∈ S ∧ G.Adj u' v' ∧ ¬ ReflTransGen G.Adj u u')

/-- **Runs of the closure procedure.** For a digraph $G$ and a vertex $v$, the sets reached by the
procedure that starts from $\{v\}$ and, at each step, adjoins one vertex $u$ that may be adjoined
to the current set $S$ (`CanAdjoin`), giving $S \cup \{u\}$. The procedure stops at a set to which
no vertex may be adjoined.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks* (Section 3,
algorithm Smallest restricted set, p. 9)][willson2010restricted] (not read; unverified). -/
inductive IsRun (G : Digraph V) (v : V) : Set V → Prop
  /-- The procedure starts from `{v}`. -/
  | start : IsRun G v {v}
  /-- A step adjoins a vertex that may be adjoined. -/
  | adjoin {S : Set V} {u : V} : IsRun G v S → CanAdjoin G S u → IsRun G v (insert u S)

/-- **Smallest restricted set of a vertex.** In a digraph $G$, with a vertex $r$ (the root in
`restrictedSets_smallestRestricted`), the set $R(v)$ of a vertex $v$: the intersection of all
restricted sets (`IsRestricted`) that contain $v$.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks* (Section 3,
algorithm Smallest restricted set, p. 9, and Theorem 3.6, p. 10)][willson2010restricted]
(not read; unverified), where $R(v)$ is the result of the closure procedure. -/
def smallestRestricted (G : Digraph V) (r v : V) : Set V :=
  ⋂₀ {B | IsRestricted G r B ∧ v ∈ B}

-- Unfolds `IsAnchor`.
theorem isAnchor_iff {G : Digraph V} {B : Set V} {w : V} :
    IsAnchor G B w ↔ w ∉ B ∧ (∃ b ∈ B, G.Adj w b) ∧ ∀ u b, G.Adj u b → u ∉ B → b ∈ B → u = w := by
  rw [IsAnchor]

-- Unfolds `IsRestricted`.
theorem isRestricted_iff {G : Digraph V} {r : V} {B : Set V} :
    IsRestricted G r B ↔
      (r ∈ B → ∀ w b, G.Adj w b → b ∈ B → w ∈ B) ∧ (r ∉ B → ∃ w, IsAnchor G B w) := by
  rw [IsRestricted]

-- Unfolds `IsClosed`.
theorem isClosed_iff {G : Digraph V} {B : Set V} :
    IsClosed G B ↔
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ v, ReflTransGen G.Adj b₁ v → ReflTransGen G.Adj v b₂ → v ∈ B := by
  rw [IsClosed]

-- Unfolds `CanAdjoin`.
theorem canAdjoin_iff {G : Digraph V} {S : Set V} {u : V} :
    CanAdjoin G S u ↔ u ∉ S ∧ (∃ w ∈ S, G.Adj u w) ∧
      ((∃ w' ∈ S, ¬ ReflTransGen G.Adj u w') ∨
        ∃ u' v', u' ∉ S ∧ u' ≠ u ∧ v' ∈ S ∧ G.Adj u' v' ∧ ¬ ReflTransGen G.Adj u u') := by
  rw [CanAdjoin]

-- Unfolds membership in `smallestRestricted`.
theorem mem_smallestRestricted_iff {G : Digraph V} {r v u : V} :
    u ∈ smallestRestricted G r v ↔ ∀ B, IsRestricted G r B → v ∈ B → u ∈ B := by
  rw [smallestRestricted, Set.mem_sInter]
  exact ⟨fun h B hB hv => h B ⟨hB, hv⟩, fun h B hB => h B hB.1 hB.2⟩

variable {G : Digraph V} {r : V}

private theorem eq_of_reflTransGen (hG : G.IsAcyclic) {u v : V} (h₁ : ReflTransGen G.Adj u v)
    (h₂ : ReflTransGen G.Adj v u) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.1 h₁ with h | h
  · exact h.symm
  · exact absurd (h.trans_left h₂) (hG u)

private theorem exists_last_entry {R : V → V → Prop} {C : Set V} {x b : V}
    (h : ReflTransGen R x b) (hx : x ∉ C) (hb : b ∈ C) :
    ∃ u, u ∉ C ∧ ReflTransGen R x u ∧ TransGen (fun p q => R p q ∧ q ∈ C) u b := by
  induction h with
  | refl => exact absurd hb hx
  | @tail c d hxc hcd ih =>
    by_cases hc : c ∈ C
    · obtain ⟨u, hu, hxu, hub⟩ := ih hc
      exact ⟨u, hu, hxu, hub.tail ⟨hcd, hb⟩⟩
    · exact ⟨c, hc, hxc, TransGen.single ⟨hcd, hb⟩⟩

private theorem exists_step {R : V → V → Prop} {C : Set V} {u b : V}
    (h : TransGen (fun p q => R p q ∧ q ∈ C) u b) : ∃ y, R u y ∧ y ∈ C := by
  obtain ⟨y, ⟨h₁, h₂⟩, -⟩ := TransGen.head'_iff.1 h
  exact ⟨y, h₁, h₂⟩

private theorem transGen_of_isAnchor (hr : ∀ v, ReflTransGen G.Adj r v) {B : Set V} {w : V}
    (hrB : r ∉ B) (hw : IsAnchor G B w) {b : V} (hb : b ∈ B) :
    TransGen (fun x y => G.Adj x y ∧ y ∈ B) w b := by
  obtain ⟨u, hu, -, hub⟩ := exists_last_entry (hr b) hrB hb
  obtain ⟨y, huy, hy⟩ := exists_step hub
  rw [← hw.2.2 u y huy hu hy]
  exact hub

private theorem reflTransGen_of_isAnchor (hr : ∀ v, ReflTransGen G.Adj r v) {B : Set V} {w : V}
    (hrB : r ∉ B) (hw : IsAnchor G B w) {b : V} (hb : b ∈ B) : ReflTransGen G.Adj w b :=
  (TransGen.mono (fun _ _ h => h.1) _ _ (transGen_of_isAnchor hr hrB hw hb)).to_reflTransGen

private theorem isClosed_of_isRestricted (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {B : Set V} (hB : IsRestricted G r B) : IsClosed G B := by
  intro b₁ hb₁ b₂ hb₂ v h₁ h₂
  by_contra hv
  obtain ⟨u, hu, hvu, hub⟩ := exists_last_entry h₂ hv hb₂
  obtain ⟨y, huy, hy⟩ := exists_step hub
  by_cases hrB : r ∈ B
  · exact hu (hB.1 hrB u y huy hy)
  · obtain ⟨w, hw⟩ := hB.2 hrB
    rw [hw.2.2 u y huy hu hy] at hvu
    have hwb₁ : TransGen G.Adj w b₁ :=
      TransGen.mono (fun _ _ h => h.1) _ _ (transGen_of_isAnchor hr hrB hw hb₁)
    exact hG w (hwb₁.trans_left (h₁.trans hvu))

private theorem isAnchor_unique {B : Set V} {w w' : V} (hw : IsAnchor G B w)
    (hw' : IsAnchor G B w') : w = w' := by
  obtain ⟨b, hb, hwb⟩ := hw.2.1
  exact hw'.2.2 w b hwb hw.1 hb

private theorem isRestricted_of_entries (hr : ∀ v, ReflTransGen G.Adj r v) {S : Set V}
    (hne : S.Nonempty) (hroot : r ∈ S → ∀ w b, G.Adj w b → b ∈ S → w ∈ S)
    (huniq : ∀ u b u' b', G.Adj u b → u ∉ S → b ∈ S → G.Adj u' b' → u' ∉ S → b' ∈ S → u = u') :
    IsRestricted G r S := by
  refine ⟨hroot, fun hrS => ?_⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨u, hu, -, hus⟩ := exists_last_entry (hr s) hrS hs
  obtain ⟨y, huy, hy⟩ := exists_step hus
  exact ⟨u, hu, ⟨y, hy, huy⟩, fun u' b' hu'b' hu' hb' => huniq u' b' u y hu'b' hu' hb' huy hu hy⟩

private theorem anchor_eq_of_inter (hr : ∀ v, ReflTransGen G.Adj r v) {B C : Set V} {x : V}
    (hxB : x ∈ B) (hxC : x ∈ C) (hrB : r ∉ B) {a b : V} (ha : IsAnchor G B a)
    (hb : IsAnchor G C b) (haC : a ∉ C) (hbB : b ∉ B) : a = b := by
  have hax := transGen_of_isAnchor hr hrB ha hxB
  obtain ⟨u, hu, hau, hux⟩ := exists_last_entry hax.to_reflTransGen haC hxC
  obtain ⟨y, ⟨huy, -⟩, hy⟩ := exists_step hux
  have hub : u = b := hb.2.2 u y huy hu hy
  rcases hau.cases_tail with h | ⟨c, -, hcu⟩
  · rw [← hub, h]
  · exact absurd (hub ▸ hcu.2) hbB

private theorem anchor_mem_of_root_mem (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {B C : Set V} {x : V} (hxB : x ∈ B) (hxC : x ∈ C) (hrB : r ∉ B) (hC : IsRestricted G r C)
    (hrC : r ∈ C) {a : V} (ha : IsAnchor G B a) : a ∈ C :=
  isClosed_of_isRestricted hG hr hC r hrC x hxC a (hr a) (reflTransGen_of_isAnchor hr hrB ha hxB)

private theorem isRestricted_union_of_inter (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {B C : Set V} (hB : IsRestricted G r B) (hC : IsRestricted G r C) (hBC : (B ∩ C).Nonempty) :
    IsRestricted G r (B ∪ C) := by
  obtain ⟨x, hxB, hxC⟩ := hBC
  -- An arc entering `B ∪ C` that ends in `B` starts at an anchor of `B`, and then `r ∉ B`.
  have entB : ∀ u d, G.Adj u d → u ∉ B ∪ C → d ∈ B → r ∉ B ∧ ∀ a, IsAnchor G B a → u = a :=
    fun u d hud hu hd => ⟨fun h => hu (Or.inl (hB.1 h u d hud hd)),
      fun a ha => ha.2.2 u d hud (fun h => hu (Or.inl h)) hd⟩
  have entC : ∀ u d, G.Adj u d → u ∉ B ∪ C → d ∈ C → r ∉ C ∧ ∀ a, IsAnchor G C a → u = a :=
    fun u d hud hu hd => ⟨fun h => hu (Or.inr (hC.1 h u d hud hd)),
      fun a ha => ha.2.2 u d hud (fun h => hu (Or.inr h)) hd⟩
  refine isRestricted_of_entries hr ⟨x, Or.inl hxB⟩ ?_ ?_
  · intro hr' w d hwd hd
    by_contra hw
    rcases hd with hd | hd
    · obtain ⟨hrB, hwa⟩ := entB w d hwd hw hd
      obtain ⟨a, ha⟩ := hB.2 hrB
      have hrC : r ∈ C := hr'.resolve_left hrB
      exact hw (Or.inr (hwa a ha ▸ anchor_mem_of_root_mem hG hr hxB hxC hrB hC hrC ha))
    · obtain ⟨hrC, hwa⟩ := entC w d hwd hw hd
      obtain ⟨a, ha⟩ := hC.2 hrC
      have hrB : r ∈ B := hr'.resolve_right hrC
      exact hw (Or.inl (hwa a ha ▸ anchor_mem_of_root_mem hG hr hxC hxB hrC hB hrB ha))
  · intro u d u' d' hud hu hd hu'd' hu' hd'
    rcases hd with hd | hd <;> rcases hd' with hd' | hd'
    · obtain ⟨hrB, h₁⟩ := entB u d hud hu hd
      obtain ⟨a, ha⟩ := hB.2 hrB
      exact (h₁ a ha).trans ((entB u' d' hu'd' hu' hd').2 a ha).symm
    · obtain ⟨hrB, h₁⟩ := entB u d hud hu hd
      obtain ⟨hrC, h₂⟩ := entC u' d' hu'd' hu' hd'
      obtain ⟨a, ha⟩ := hB.2 hrB
      obtain ⟨b, hb⟩ := hC.2 hrC
      have hua := h₁ a ha
      have hub := h₂ b hb
      rw [hua, hub]
      exact anchor_eq_of_inter hr hxB hxC hrB ha hb (fun h => hu (Or.inr (hua ▸ h)))
        (fun h => hu' (Or.inl (hub ▸ h)))
    · obtain ⟨hrC, h₁⟩ := entC u d hud hu hd
      obtain ⟨hrB, h₂⟩ := entB u' d' hu'd' hu' hd'
      obtain ⟨a, ha⟩ := hB.2 hrB
      obtain ⟨b, hb⟩ := hC.2 hrC
      have hub := h₁ b hb
      have hua := h₂ a ha
      rw [hua, hub]
      exact (anchor_eq_of_inter hr hxB hxC hrB ha hb (fun h => hu' (Or.inr (hua ▸ h)))
        (fun h => hu (Or.inl (hub ▸ h)))).symm
    · obtain ⟨hrC, h₁⟩ := entC u d hud hu hd
      obtain ⟨b, hb⟩ := hC.2 hrC
      exact (h₁ b hb).trans ((entC u' d' hu'd' hu' hd').2 b hb).symm

private theorem isRestricted_union_of_adj (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {B C : Set V} (hB : IsRestricted G r B) (hC : IsRestricted G r C) {b c : V} (hb : b ∈ B)
    (hc : c ∈ C) (hbc : G.Adj b c) : IsRestricted G r (B ∪ C) := by
  by_cases hBC : (B ∩ C).Nonempty
  · exact isRestricted_union_of_inter hG hr hB hC hBC
  have hbC : b ∉ C := fun h => hBC ⟨b, hb, h⟩
  have hrC : r ∉ C := fun h => hbC (hC.1 h b c hbc hc)
  obtain ⟨a, ha⟩ := hC.2 hrC
  have hba : b = a := ha.2.2 b c hbc hbC hc
  -- Every arc entering `B ∪ C` ends in `B`: one ending in `C` would start at `a = b ∈ B`.
  have hent : ∀ u d, G.Adj u d → u ∉ B ∪ C → d ∈ B ∪ C → d ∈ B := by
    intro u d hud hu hd
    rcases hd with hd | hd
    · exact hd
    · have hua : u = a := ha.2.2 u d hud (fun h => hu (Or.inr h)) hd
      exact absurd (Or.inl (by rw [hua, ← hba]; exact hb)) hu
  refine isRestricted_of_entries hr ⟨b, Or.inl hb⟩ ?_ ?_
  · intro hr' w d hwd hd
    by_contra hw
    have hdB := hent w d hwd hw hd
    rcases hr' with hrB | hrC'
    · exact hw (Or.inl (hB.1 hrB w d hwd hdB))
    · exact hrC hrC'
  · intro u d u' d' hud hu hd hu'd' hu' hd'
    have hdB := hent u d hud hu hd
    have hd'B := hent u' d' hu'd' hu' hd'
    have hrB : r ∉ B := fun h => hu (Or.inl (hB.1 h u d hud hdB))
    obtain ⟨a', ha'⟩ := hB.2 hrB
    exact (ha'.2.2 u d hud (fun h => hu (Or.inl h)) hdB).trans
      (ha'.2.2 u' d' hu'd' (fun h => hu' (Or.inl h)) hd'B).symm

private theorem IsRun.mem_self {v : V} {S : Set V} (h : IsRun G v S) : v ∈ S := by
  induction h with
  | start => exact Set.mem_singleton v
  | adjoin _ _ ih => exact Set.mem_insert_of_mem _ ih

private theorem IsRun.subset (hr : ∀ v, ReflTransGen G.Adj r v) {v : V} {S : Set V}
    (h : IsRun G v S) {B : Set V} (hB : IsRestricted G r B) (hvB : v ∈ B) : S ⊆ B := by
  induction h with
  | start => exact Set.singleton_subset_iff.2 hvB
  | @adjoin S u _ hu ih =>
    refine Set.insert_subset_iff.2 ⟨?_, ih⟩
    by_contra huB
    obtain ⟨-, ⟨w, hwS, huw⟩, hcase⟩ := hu
    have hrB : r ∉ B := fun h => huB (hB.1 h u w huw (ih hwS))
    obtain ⟨a, ha⟩ := hB.2 hrB
    have hua : u = a := ha.2.2 u w huw huB (ih hwS)
    have reach : ∀ b ∈ B, ReflTransGen G.Adj u b := fun b hb => by
      rw [hua]
      exact reflTransGen_of_isAnchor hr hrB ha hb
    rcases hcase with ⟨w', hw'S, hnot⟩ | ⟨u', v', hu'S, hu'u, hv'S, hu'v', hnot⟩
    · exact hnot (reach w' (ih hw'S))
    · by_cases hu'B : u' ∈ B
      · exact hnot (reach u' hu'B)
      · exact hu'u ((ha.2.2 u' v' hu'v' hu'B (ih hv'S)).trans hua.symm)

private theorem IsRun.path {v : V} {S : Set V} (h : IsRun G v S) :
    ∀ w ∈ S, ReflTransGen (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) w v := by
  induction h with
  | start =>
    intro w hw
    rw [Set.mem_singleton_iff.1 hw]
  | @adjoin S u _ hu ih =>
    have mono : ∀ w, ReflTransGen (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) w v →
        ReflTransGen (fun x y => G.Adj x y ∧ x ∈ insert u S ∧ y ∈ insert u S) w v :=
      fun w h => ReflTransGen.mono (fun x y hxy =>
        ⟨hxy.1, Set.mem_insert_of_mem _ hxy.2.1, Set.mem_insert_of_mem _ hxy.2.2⟩) _ _ h
    intro w hw
    rcases hw with rfl | hw
    · obtain ⟨-, ⟨w₀, hw₀, hww₀⟩, -⟩ := hu
      exact ReflTransGen.head ⟨hww₀, Set.mem_insert _ _, Set.mem_insert_of_mem _ hw₀⟩
        (mono w₀ (ih w₀ hw₀))
    · exact mono w (ih w hw)

private theorem isRestricted_of_terminal (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {v : V} {S : Set V} (hS : IsRun G v S) (hterm : ∀ u, ¬ CanAdjoin G S u) :
    IsRestricted G r S := by
  refine isRestricted_of_entries hr ⟨v, hS.mem_self⟩ ?_ ?_
  · intro hrS w b hwb hb
    by_contra hw
    refine hterm w ⟨hw, ⟨b, hb, hwb⟩, Or.inl ⟨r, hrS, fun hwr => hw ?_⟩⟩
    rw [eq_of_reflTransGen hG hwr (hr w)]
    exact hrS
  · intro u b u' b' hub hu hb hu'b' hu' hb'
    by_contra hne
    have h₁ : ReflTransGen G.Adj u u' := by
      by_contra hn
      exact hterm u ⟨hu, ⟨b, hb, hub⟩, Or.inr ⟨u', b', hu', fun h => hne h.symm, hb', hu'b', hn⟩⟩
    have h₂ : ReflTransGen G.Adj u' u := by
      by_contra hn
      exact hterm u' ⟨hu', ⟨b', hb', hu'b'⟩, Or.inr ⟨u, b, hu, hne, hb, hub, hn⟩⟩
    exact hne (eq_of_reflTransGen hG h₁ h₂)

private theorem exists_terminal [Finite V] (v : V) :
    ∃ S, IsRun G v S ∧ ∀ u, ¬ CanAdjoin G S u := by
  have key : ∀ S : Set V, IsRun G v S → ∃ T, IsRun G v T ∧ ∀ u, ¬ CanAdjoin G T u := by
    intro S
    induction S using WellFoundedGT.induction with
    | _ S ih =>
      intro hS
      by_cases hterm : ∀ u, ¬ CanAdjoin G S u
      · exact ⟨S, hS, hterm⟩
      · obtain ⟨u, hu⟩ := not_forall_not.1 hterm
        exact ih (insert u S) (Set.ssubset_insert hu.1) (hS.adjoin hu)
  exact key {v} IsRun.start

private theorem isRestricted_singleton (hG : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v)
    {v : V} (hv : ∃! u, G.Adj u v) : IsRestricted G r {v} := by
  obtain ⟨p, hp, huniq⟩ := hv
  have hpv : p ≠ v := fun h => hG.irrefl v (h ▸ hp)
  refine ⟨fun hrv => ?_, fun _ => ⟨p, hpv, ⟨v, rfl, hp⟩, fun u b hub _ hb => huniq u (hb ▸ hub)⟩⟩
  rw [Set.mem_singleton_iff.1 hrv] at hr
  exact absurd ((TransGen.single hp).trans_left (hr p)) (hG p)

/-- **Restricted sets and the smallest restricted set of a vertex.** Let $G$ be a digraph on a
finite set of vertices that is acyclic (no directed cycle) and has root $r$ (every vertex is
reached from $r$ by a directed path), and write $u \le v$ when a directed path, possibly of length
$0$, leads from $u$ to $v$. A set $B$ of vertices is restricted when, if $r \notin B$, a single
vertex $w \notin B$, its anchor, has an arc into $B$ and is the start of every arc that enters $B$
from outside, and, if $r \in B$, no arc enters $B$ from outside (`IsRestricted`, `IsAnchor`). It
is closed when every $v$ with $b_1 \le v \le b_2$ for some $b_1, b_2 \in B$ lies in $B$
(`IsClosed`). The smallest restricted set $R(v)$ of a vertex $v$ is the intersection of the
restricted sets containing $v$ (`smallestRestricted`). The closure procedure starts from $\{v\}$
and, while possible, adjoins to the current set $S$ a vertex $u \notin S$ with an arc into $S$ such
that (a) $u \not\le w'$ for some $w' \in S$, or (b) some arc $(u', v')$ with $u' \notin S$,
$u' \ne u$ and $v' \in S$ has $u \not\le u'$ (`IsRun`, `CanAdjoin`). Then:

* $\le$ is antisymmetric, so it is a partial order;
* every restricted set is closed, a set has at most one anchor, and if $r \notin B$ and $w$ is an
  anchor of $B$, every $b \in B$ is reached from $w$ by a directed path whose vertices after the
  first lie in $B$;
* if $B$ and $C$ are restricted and meet, or some arc goes from $B$ to $C$, then $B \cup C$ is
  restricted;
* the procedure reaches a set to which no vertex can be adjoined, and every such set is $R(v)$,
  whatever the order of the additions; every set the procedure reaches is contained in $R(v)$;
* $R(v)$ is restricted and contains $v$; it is contained in every restricted set containing $v$,
  so it is the smallest one; and $u \in R(v)$ implies $R(u) \subseteq R(v)$;
* every $w \in R(v)$ has a directed path to $v$ whose vertices all lie in $R(v)$, and $R(v)$ is
  connected in the undirected graph of $G$ (`Digraph.toSimpleGraphInclusive`: two vertices are
  adjacent when an arc joins them);
* a vertex $v$ with exactly one parent has $R(v) = \{v\}$, and if $G$ is a rooted tree at $r$
  (`Digraph.IsRootedTree`: $G$ is acyclic and rooted at $r$, no arc enters $r$, and every other
  vertex has exactly one parent) then every set $\{v\}$ is restricted.

Source: [S. J. Willson, *Restricted trees: simplifying networks with bottlenecks* (Section 2,
pp. 3–5, for the finite digraphs, the partial order and connectedness; Section 3: Lemmas 3.1 and
3.2, p. 7, Theorem 3.3 and Lemma 3.4, pp. 8–9, algorithm Smallest restricted set and the remarks
after it, p. 9, Theorems 3.5 and 3.6 and Corollary 3.7, pp. 9–10, and Lemma 3.8, p. 11;
Section 4, p. 12, for rooted trees)][willson2010restricted] (not read; unverified), stated there
for rooted acyclic $X$-networks, whose digraphs are finite, and here for every finite rooted acyclic
digraph; derived here for the uniqueness of the anchor and the runs contained in $R(v)$. -/
theorem restrictedSets_smallestRestricted [Finite V] (hG : G.IsAcyclic)
    (hr : ∀ v, ReflTransGen G.Adj r v) :
    (∀ u v, ReflTransGen G.Adj u v → ReflTransGen G.Adj v u → u = v) ∧
    (∀ B, IsRestricted G r B → IsClosed G B) ∧
    (∀ B w w', IsAnchor G B w → IsAnchor G B w' → w = w') ∧
    (∀ B w, r ∉ B → IsAnchor G B w → ∀ b ∈ B, TransGen (fun x y => G.Adj x y ∧ y ∈ B) w b) ∧
    (∀ B C, IsRestricted G r B → IsRestricted G r C → (B ∩ C).Nonempty →
      IsRestricted G r (B ∪ C)) ∧
    (∀ B C, IsRestricted G r B → IsRestricted G r C → (∃ b ∈ B, ∃ c ∈ C, G.Adj b c) →
      IsRestricted G r (B ∪ C)) ∧
    (∀ v, (∃ S, IsRun G v S ∧ ∀ u, ¬ CanAdjoin G S u) ∧
      (∀ S, IsRun G v S → (∀ u, ¬ CanAdjoin G S u) → S = smallestRestricted G r v) ∧
      (∀ S, IsRun G v S → S ⊆ smallestRestricted G r v) ∧
      IsRestricted G r (smallestRestricted G r v) ∧ v ∈ smallestRestricted G r v ∧
      (∀ B, IsRestricted G r B → v ∈ B → smallestRestricted G r v ⊆ B) ∧
      (∀ u ∈ smallestRestricted G r v, smallestRestricted G r u ⊆ smallestRestricted G r v) ∧
      (∀ w ∈ smallestRestricted G r v, ReflTransGen (fun x y => G.Adj x y ∧
        x ∈ smallestRestricted G r v ∧ y ∈ smallestRestricted G r v) w v) ∧
      (G.toSimpleGraphInclusive.induce (smallestRestricted G r v)).Preconnected ∧
      ((∃! u, G.Adj u v) → smallestRestricted G r v = {v})) ∧
    (G.IsRootedTree r → ∀ v, IsRestricted G r {v}) := by
  have hsub : ∀ v S, IsRun G v S → S ⊆ smallestRestricted G r v := fun v S hS =>
    Set.subset_sInter fun B hB => hS.subset hr hB.1 hB.2
  have hterm_eq : ∀ v S, IsRun G v S → (∀ u, ¬ CanAdjoin G S u) →
      S = smallestRestricted G r v := fun v S hS hterm =>
    (hsub v S hS).antisymm
      (Set.sInter_subset_of_mem ⟨isRestricted_of_terminal hG hr hS hterm, hS.mem_self⟩)
  refine ⟨fun u v => eq_of_reflTransGen hG, fun B hB => isClosed_of_isRestricted hG hr hB,
    fun B w w' => isAnchor_unique, fun B w hrB hw b hb => transGen_of_isAnchor hr hrB hw hb,
    fun B C hB hC hBC => isRestricted_union_of_inter hG hr hB hC hBC,
    fun B C hB hC ⟨b, hb, c, hc, hbc⟩ => isRestricted_union_of_adj hG hr hB hC hb hc hbc,
    fun v => ?_, fun hT v => ?_⟩
  · obtain ⟨S, hS, hterm⟩ := exists_terminal (G := G) v
    have hSR := hterm_eq v S hS hterm
    have hres : IsRestricted G r (smallestRestricted G r v) :=
      hSR ▸ isRestricted_of_terminal hG hr hS hterm
    have hmem : v ∈ smallestRestricted G r v := Set.mem_sInter.2 fun B hB => hB.2
    have hpath : ∀ w ∈ smallestRestricted G r v, ReflTransGen (fun x y => G.Adj x y ∧
        x ∈ smallestRestricted G r v ∧ y ∈ smallestRestricted G r v) w v := by
      rw [← hSR]
      exact hS.path
    refine ⟨⟨S, hS, hterm⟩, hterm_eq v, hsub v, hres, hmem,
      fun B hB hvB => Set.sInter_subset_of_mem ⟨hB, hvB⟩,
      fun u hu => Set.sInter_subset_of_mem ⟨hres, hu⟩, hpath, ?_, fun hv => ?_⟩
    · -- Every vertex of `R(v)` is joined to `v` inside `R(v)`.
      have reach : ∀ w (hw : w ∈ smallestRestricted G r v),
          (G.toSimpleGraphInclusive.induce (smallestRestricted G r v)).Reachable ⟨w, hw⟩
            ⟨v, hmem⟩ := by
        intro w hw
        induction hpath w hw using ReflTransGen.head_induction_on with
        | refl => exact SimpleGraph.Reachable.refl _
        | @head a c hac _ ih =>
          refine SimpleGraph.Reachable.trans ?_ (ih hac.2.2)
          refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
            ((SimpleGraph.fromRel_adj G.Adj a c).2 ⟨fun h => ?_, Or.inl hac.1⟩))
          have hac' : G.Adj a c := hac.1
          rw [show a = c from h] at hac'
          exact hG.irrefl c hac'
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact (reach a ha).trans (reach b hb).symm
    · have h₁ : smallestRestricted G r v ⊆ {v} := Set.sInter_subset_of_mem
        (show ({v} : Set V) ∈ {B | IsRestricted G r B ∧ v ∈ B} from
          ⟨isRestricted_singleton hG hr hv, Set.mem_singleton v⟩)
      exact h₁.antisymm (Set.singleton_subset_iff.2 hmem)
  · by_cases hvr : v = r
    · subst hvr
      exact ⟨fun _ w b hwb hb => absurd (Set.mem_singleton_iff.1 hb ▸ hwb) (hT.2.1 w),
        fun h => absurd rfl h⟩
    · exact isRestricted_singleton hG hr (hT.2.2.1 v hvr)

end Domains.Biology.Phylogenetics.RestrictedSets
