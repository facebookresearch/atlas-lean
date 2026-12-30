/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/71.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 71

We give a direct proof with a non-optimal degree bound. After pruning, we
maximise a path subject to a recursive extension condition at its first vertex.
This lets us grow equal-length arms back to the path while avoiding previously
used vertices. Two endpoints have the same index modulo the common difference;
the path between them contributes a multiple of that difference to the cycle.
-/
module

public import MathlibExt.Combinatorics.AP.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

open SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem71Wanted

/-! Source record `FC-ErdosProblem71`, ported from FormalConjectures
`ErdosProblems/71.lean` (`theorem erdos_71`) and checked against
erdosproblems.com/71. `IsAPOfLength` is MathlibExt's; average degree is
entry-local (used once). The `answer(True)` wrapper is elaborated to a direct
proposition. Status: resolved true (Erdős–Burr conjecture, proved by
Bollobás [Bo77]; optimal `c(P)` unknown). -/

/-- The average degree of `G`. -/
@[expose] public noncomputable def averageDegree {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

/-- Every even-containing infinite AP forces cycles at high average degree. -/
@[expose] public def conjecture : Prop :=
  ∀ P : Set ℕ, P.IsAPOfLength ⊤ → (∃ n ∈ P, Even n) →
    ∃ c : ℚ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], c ≤ averageDegree G →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length ∈ P

open Finset

variable {V : Type} {G : SimpleGraph V} {U : Finset V} {x z : V}

-- The degree bound is expressed by the ability to avoid any small forbidden set.
private def Room (G : SimpleGraph V) (U : Finset V) (D : ℕ) : Prop :=
  ∀ x ∈ U, ∀ B : Finset V, B.card ≤ D → ∃ y ∈ U, G.Adj y x ∧ y ∉ B

section Density

variable [DecidableRel G.Adj]

private def weight (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ U, if G.Adj x y then 1 else 0

-- Deleting a vertex costs its degree twice, once in each orientation.
private lemma weight_erase [DecidableEq V] (hx : x ∈ U) :
    weight G U = weight G (U.erase x) + 2 * (U.filter (G.Adj x)).card := by
  have h : ∀ y, (if G.Adj y x then 1 else 0 : ℕ) = if G.Adj x y then 1 else 0 := by
    intro y
    simp only [G.adj_comm y x]
  have e : ∑ y ∈ U.erase x, (if G.Adj x y then 1 else 0 : ℕ) = (U.filter (G.Adj x)).card := by
    rw [← Nat.cast_id (U.filter (G.Adj x)).card, ← sum_boole]
    exact sum_erase U (by simp)
  unfold weight
  rw [← add_sum_erase U _ hx, sum_boole, Nat.cast_id]
  have row (y : V) : (∑ w ∈ U, if G.Adj y w then 1 else 0 : ℕ) =
      (if G.Adj x y then 1 else 0) + ∑ w ∈ U.erase x, if G.Adj y w then 1 else 0 := by
    rw [← h]
    exact (add_sum_erase U (fun w => if G.Adj y w then 1 else 0) hx).symm
  simp_rw [row]
  rw [sum_add_distrib, e]
  rw [two_mul]
  ac_rfl

private lemma prune (D : ℕ) (S : Finset V) (hs : 2 * D * S.card < weight G S) :
    ∃ U : Finset V, U.Nonempty ∧ Room G U D := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, D < (S.filter (G.Adj x)).card
    · refine ⟨S, ?_, ?_⟩
      · by_contra! he
        simp [he, weight] at hs
      intro x hx B hb
      obtain ⟨y, hy, hyB⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt (h x hx))
      exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm, hyB⟩
    push Not at h
    obtain ⟨x, hx, hlow⟩ := h
    apply ih _ (erase_ssubset hx)
    rw [weight_erase hx] at hs
    have he : 2 * D * S.card = 2 * D * (S.erase x).card + 2 * D := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hx]
    omega

private lemma room_of_average [Fintype V] (D : ℕ) (h : 2 * (D : ℚ) + 1 ≤ averageDegree G) :
    ∃ U : Finset V, U.Nonempty ∧ Room G U D := by
  unfold averageDegree at h
  have hpos : 0 < Fintype.card V := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, div_zero] at h
    exact (not_lt_of_ge h)
      (add_pos_of_nonneg_of_pos (mul_nonneg (by decide) (Nat.cast_nonneg _)) one_pos)
  have hl : 2 * (D : ℚ) < (∑ v, (G.degree v : ℚ)) / Fintype.card V :=
    lt_of_lt_of_le (lt_add_one _) h
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hpos), ← Nat.cast_sum] at hl
  apply prune (G := G) D univ
  simp only [weight, sum_boole, Nat.cast_id, ← G.neighborFinset_eq_filter,
    card_neighborFinset_eq_degree, card_univ]
  exact_mod_cast hl

end Density

-- A path can branch to depth n if, even after banning b vertices, we can extend
-- at the front and branch to depth n-1. Each step increases the budget by m.
private def Branches (U : Finset V) (m : ℕ) : ℕ → ℕ → ∀ {x z : V}, G.Walk x z → Prop
  | 0, _, _, _, _ => True
  | n + 1, b, x, _, p => ∀ C : Finset V, C.card ≤ b →
      ∃ y ∈ U, ∃ h : G.Adj y x, y ∉ C ∧ y ∉ p.support ∧
        Branches U m n (b + m) (p.cons h)

variable {m n b D : ℕ} {p : G.Walk x z}

private lemma branches_of_room (hd : Room G U D) (hx : x ∈ U)
    (hl : p.length + 1 + b + n * (m + 1) ≤ D) : Branches U m n b p := by
  classical
  induction n generalizing x b with
  | zero => trivial
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    intro C hc
    have hs := p.support.toFinset_card_le
    rw [Walk.length_support] at hs
    obtain ⟨y, hy, h, hy'⟩ := hd x hx (C ∪ p.support.toFinset)
      ((card_union_le _ _).trans (by omega))
    simp only [mem_union, List.mem_toFinset, not_or] at hy'
    exact ⟨y, hy, h, hy'.1, hy'.2, ih hy (by rw [Walk.length_cons]; omega)⟩

-- The tail of an arm avoids the forbidden set, and meets the old path only
-- at the arm's last vertex.
private def Arm (p : G.Walk x z) (s : ℕ) (B : Finset V) (a : V) (r : G.Walk x a) : Prop :=
  a ∈ p.support ∧ r.IsPath ∧ r.length = s ∧
    ∀ v ∈ r.support.tail, v ∉ B ∧ (v ∈ p.support → v = a)

-- Failure at the next depth supplies a blocking set of size b. Spend the extra
-- budget m on avoiding B as well. Descend until the blocker forces a return.
private lemma return_arm (hd : Room G U D) (hx : x ∈ U) (hl : b + (n + 1) * m ≤ D)
    (hg : Branches U m n (b + m) p) (hb : ¬ Branches U m (n + 1) b p)
    (B : Finset V) (hB : B.card + n ≤ m) :
    ∃ a, ∃ r : G.Walk x a, Arm p (n + 1) B a r := by
  classical
  induction n generalizing x b B with
  | zero =>
    rw [Branches] at hb
    push Not at hb
    obtain ⟨C, hc, hblock⟩ := hb
    rw [Nat.zero_add, one_mul] at hl
    obtain ⟨y, hy, h, hy'⟩ := hd x hx (B ∪ C) ((card_union_le _ _).trans (by omega))
    simp only [mem_union, not_or] at hy'
    have hmem : y ∈ p.support := by
      by_contra hn
      exact hblock y hy h hy'.2 hn trivial
    refine ⟨y, h.symm.toWalk, hmem, h.symm.isPath_toWalk, rfl, ?_⟩
    simpa [Adj.toWalk] using hy'.1
  | succ n ih =>
    rw [Branches] at hb hg
    push Not at hb
    obtain ⟨C, hc, hblock⟩ := hb
    obtain ⟨y, hy, h, hy', hyp, hg'⟩ := hg (B ∪ C) ((card_union_le _ _).trans (by omega))
    simp only [mem_union, not_or] at hy'
    obtain ⟨a, r, ha, hr, hlen, hav⟩ := ih hy (b := b + m)
      (by rw [Nat.succ_mul] at hl; omega) hg' (hblock y hy h hy'.2 hyp)
      (insert x B) (by have := card_insert_le x B; omega)
    have hxr : x ∉ r.support := by
      intro hm
      rcases r.mem_support_iff.mp hm with he | ht
      · exact h.ne he.symm
      exact (hav _ ht).1 (mem_insert_self _ _)
    rw [Walk.support_cons, List.mem_cons] at ha
    have hay : a ≠ y := by
      rintro rfl
      rw [(Walk.isPath_iff_nil.mp hr).eq_nil] at hlen
      simp at hlen
    refine ⟨a, r.cons h.symm, ha.resolve_left hay,
      hr.cons hxr, by rw [Walk.length_cons, hlen], ?_⟩
    intro v hv
    change v ∈ r.support at hv
    rcases r.mem_support_iff.mp hv with rfl | hv'
    · exact ⟨hy'.1, fun e => (hyp e).elim⟩
    exact ⟨fun e => (hav _ hv').1 (mem_insert_of_mem e), fun e =>
      (hav _ hv').2 (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ e)⟩

-- Maximise the length of a path retaining depth n at the front. Depth n+1
-- there would let us prepend a vertex while retaining depth n.
private lemma exists_fan [Finite V] (hne : U.Nonempty) (hd : Room G U D)
    (hl : 1 + m + n * (m + 1) ≤ D) :
    ∃ (x z : V) (p : G.Walk x z), p.IsPath ∧ ∀ B : Finset V, B.card + n ≤ m →
      ∃ a, ∃ r : G.Walk x a, Arm p (n + 1) B a r := by
  let S : Set ℕ := {l | ∃ (x z : V) (p : G.Walk x z), x ∈ U ∧ p.IsPath ∧
    Branches U m n m p ∧ p.length = l}
  have hfin : S.Finite := (Set.finite_le_nat (Nat.card V)).subset
    fun _ ⟨_, _, _, _, hp, _, he⟩ => he ▸ hp.length_lt_natCard.le
  obtain ⟨v, hv⟩ := hne
  have h0 : 0 ∈ S := ⟨v, v, .nil, hv, .nil, branches_of_room hd hv hl, rfl⟩
  obtain ⟨_, ⟨x, z, p, hx, hp, hg, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨0, h0⟩
  have hb : ¬ Branches U m (n + 1) 0 p := by
    intro h
    obtain ⟨y, hy, e, -, hy', hg'⟩ := h ∅ (by simp)
    rw [zero_add] at hg'
    have hm : (p.cons e).length ≤ p.length :=
      hmax (show (p.cons e).length ∈ S from ⟨y, z, p.cons e, hy, hp.cons hy', hg', rfl⟩)
        (by simp)
    simp at hm
  refine ⟨x, z, p, hp, return_arm hd hx ?_ (by simpa using hg) hb⟩
  rw [Nat.succ_mul]
  rw [Nat.mul_add, Nat.mul_one] at hl
  omega

-- Greedy pigeonhole: after picking an arm, either another disjoint arm has
-- its colour or we can discard that colour at a cost of s forbidden vertices.
private lemma matching_arms {s : ℕ} (colour : V → ℕ)
    (hf : ∀ B : Finset V, B.card ≤ m → ∃ a, ∃ r : G.Walk x a, Arm p s B a r)
    (C : Finset ℕ) (B : Finset V) (hc : B.card + C.card * s ≤ m)
    (hall : ∀ a (r : G.Walk x a), Arm p s B a r → colour a ∈ C) :
    ∃ (a b : V) (r : G.Walk x a) (t : G.Walk x b) (A E : Finset V),
      Arm p s A a r ∧ Arm p s E b t ∧ colour a = colour b ∧
        r.support.tail.Disjoint t.support.tail := by
  classical
  induction C using Finset.strongInductionOn generalizing B with
  | _ C ih =>
    obtain ⟨a, r, hr⟩ := hf B (by omega)
    have ha := hall _ _ hr
    let B' := B ∪ r.support.tail.toFinset
    by_cases h : ∃ b, ∃ t : G.Walk x b, Arm p s B' b t ∧ colour a = colour b
    · obtain ⟨b, t, ht, he⟩ := h
      refine ⟨a, b, r, t, B, B', hr, ht, he, ?_⟩
      intro w hw hw'
      exact (ht.2.2.2 w hw').1 (mem_union_right _ (List.mem_toFinset.mpr hw))
    apply ih _ (erase_ssubset ha) B'
    · have ht := r.support.tail.toFinset_card_le
      rw [List.length_tail, Walk.length_support, hr.2.2.1] at ht
      have hu : B'.card ≤ B.card + r.support.tail.toFinset.card := card_union_le _ _
      have he := congrArg (· * s) (card_erase_add_one ha)
      rw [Nat.add_mul, one_mul] at he
      omega
    intro b t ht
    refine mem_erase.mpr ⟨fun e => h ⟨b, t, ht, e.symm⟩, hall b t ?_⟩
    refine ⟨ht.1, ht.2.1, ht.2.2.1, fun w hw => ?_⟩
    exact ⟨fun e => (ht.2.2.2 w hw).1 (mem_union_left _ e), (ht.2.2.2 w hw).2⟩

-- The section between two vertices in order on p has length the difference
-- of their indices. It omits x when the first vertex is not x.
private lemma segment [DecidableEq V] {a b : V} (hp : p.IsPath)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hxa : x ≠ a)
    (hab : p.support.idxOf a ≤ p.support.idxOf b) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.support ⊆ p.support ∧ x ∉ q.support ∧
      q.length = p.support.idxOf b - p.support.idxOf a := by
  let l := p.takeUntil b hb
  have hl := hp.takeUntil hb
  have hi : (p.takeUntil a ha).length ≤ l.length := by
    simpa only [l, Walk.length_takeUntil] using hab
  have he : l.getVert (p.takeUntil a ha).length = a :=
    (Walk.getVert_takeUntil hb hi).trans (Walk.getVert_length_takeUntil ha)
  have ha' : a ∈ l.support := he ▸ l.getVert_mem_support _
  have hk : (l.takeUntil a ha').length = (p.takeUntil a ha).length :=
    hl.getVert_injOn (l.length_takeUntil_le_length ha') hi
      ((Walk.getVert_length_takeUntil ha').trans he.symm)
  refine ⟨l.dropUntil a ha', hl.dropUntil ha',
    List.Subset.trans (l.support_dropUntil_subset_support ha')
      (p.support_takeUntil_subset_support hb), ?_, ?_⟩
  · have hh : ((l.takeUntil _ ha').append (l.dropUntil _ ha')).IsPath := by
      rw [l.take_spec]; exact hl
    intro hx
    exact hh.ne_of_mem_support_of_append hxa (l.takeUntil _ ha').start_mem_support hx rfl
  · have hlen := congrArg Walk.length (l.take_spec ha')
    rw [Walk.length_append, hk, Walk.length_takeUntil] at hlen
    change _ + _ = (p.takeUntil b hb).length at hlen
    rw [Walk.length_takeUntil] at hlen
    omega

private lemma start_not_mem_tail (hp : p.IsPath) : x ∉ p.support.tail := by
  have h := hp.support_nodup
  exact (List.nodup_cons.mp (p.cons_tail_support.symm ▸ h : (x :: p.support.tail).Nodup)).1

-- Join the two arms through x. This gives a second path between the same
-- endpoints as the segment, and the paths share no interior vertices.
private lemma close_arms [DecidableEq V] {a b : V} {A E : Finset V}
    {r : G.Walk x a} {t : G.Walk x b} {d : ℕ} (hp : p.IsPath)
    (hr : Arm p (n + 1) A a r) (ht : Arm p (n + 1) E b t)
    (hd : r.support.tail.Disjoint t.support.tail)
    (he : p.support.idxOf a ≡ p.support.idxOf b [MOD d])
    (hab : p.support.idxOf a ≤ p.support.idxOf b) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∃ k, w.length = 2 * (n + 1) + k * d := by
  have hxa : x ≠ a := by
    rintro rfl
    have := (Walk.isPath_iff_nil.mp hr.2.1).length_eq_zero
    rw [hr.2.2.1] at this
    omega
  obtain ⟨q, hq, hsub, hx, hlen⟩ := segment hp hr.1 ht.1 hxa hab
  have hrt : (r.reverse.append t).IsPath := by
    refine (Walk.isPath_append _ _).mpr ⟨hr.2.1.reverse, ht.2.1.tail, ?_⟩
    intro v hv hw
    rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_iff] at hv
    rcases hv with rfl | hv
    · exact start_not_mem_tail ht.2.1 hw
    exact hd hv hw
  have hlong : 1 < (r.reverse.append t).length := by
    rw [Walk.length_append, Walk.length_reverse, hr.2.2.1, ht.2.2.1]
    omega
  obtain ⟨k, hk⟩ := he.dvd'
  refine ⟨a, (r.reverse.append t).append q.reverse,
    hrt.isCycle_append hq.reverse ?_ (.inl hlong), k, ?_⟩
  · intro v hv hw
    have hqv := List.mem_of_mem_tail hw
    rw [Walk.support_reverse, List.mem_reverse] at hqv
    have hne : v ≠ x := fun h => hx (h ▸ hqv)
    have hv' := List.mem_of_mem_tail hv
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv'
    rcases hv' with hr' | ht'
    · have eq := (hr.2.2.2 v ((r.mem_support_iff.mp hr').resolve_left hne)).2 (hsub hqv)
      exact start_not_mem_tail hrt (eq ▸ hv)
    · have eq := (ht.2.2.2 v ((t.mem_support_iff.mp ht').resolve_left hne)).2 (hsub hqv)
      exact start_not_mem_tail hq.reverse (eq ▸ hw)
  · rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_reverse,
      hr.2.2.1, ht.2.2.1, hlen, hk, mul_comm d k, two_mul]

private lemma cycle_of_room [Finite V] (d n : ℕ) (hd : 0 < d) (hne : U.Nonempty)
    (h : Room G U D) (hl : 1 + (d * (n + 1) + n) + n * (d * (n + 1) + n + 1) ≤ D) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∃ k, w.length = 2 * (n + 1) + k * d := by
  classical
  obtain ⟨x, z, p, hp, hf⟩ := exists_fan (n := n) (m := d * (n + 1) + n) hne h hl
  obtain ⟨a, b, r, t, A, E, hr, ht, he, hdis⟩ :=
    matching_arms (p := p) (s := n + 1) (m := d * (n + 1)) (fun v => p.support.idxOf v % d)
      (fun B hB => hf B (by omega)) (range d) ∅ (by simp)
      (fun _ _ _ => mem_range.mpr (Nat.mod_lt _ hd))
  rcases le_total (p.support.idxOf a) (p.support.idxOf b) with hab | hba
  · exact close_arms hp hr ht hdis he hab
  · exact close_arms hp ht hr hdis.symm (Eq.symm he) hba

/--
Resolved true: The site and database record 'proved (Lean)' (Bollobas 1977). Bollobas's Theorem
1' gives a vertex x0 with d = k+1 paths of length s into a path P whenever the minimum degree is
>= ((k+1)^s - 1)/k. Pigeonhole on endpoints gives a cycle of length 2s + (multiple of k) for any
modulus k, including even k. Pick k = d (the AP difference) and 2s >= a with 2s ≡ a (mod d):
possible because P contains an even number. That cycle length lies in P, with the length >=
first term handled. High average degree gives a subgraph of high minimum degree. MathlibExt
Set.IsAPOfLength ⊤ forces an infinite AP (difference >= 1). The proof here does not import
or replay any external Lean proof.

Source: T. F. Bloom, Erdos
Problem #71 (accessed 26 Nov 2026), https://www.erdosproblems.com/71; B. Bollobas, Cycles modulo
k, Bull. London Math. Soc. 9 (1977) 97-98,
https://jayyhk.github.io/papers/bollobas1977/bollobas1977.pdf.
The `formal-conjectures` record `erdos_71` links a formal proof at
https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/71/Erdos71.lean (not read; unverified).
Moved from `OpenConjectures/GraphTheory/ErdosProblem71`.
-/
public theorem conjecture_holds : conjecture := by
  intro P hP heven
  obtain ⟨a, d, hcard, rfl⟩ := hP
  have hd : 0 < d := by
    by_contra! hd
    obtain rfl := Nat.eq_zero_of_le_zero hd
    simp at hcard
  obtain ⟨_, ⟨i, -, hi⟩, j, hj⟩ := heven
  rw [smul_eq_mul, hj] at hi
  -- Move two steps along the progression to get a positive half-length.
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show j + d ≠ 0 by omega)
  let m := d * (n + 1) + n
  let D := 1 + m + n * (m + 1)
  refine ⟨2 * (D : ℚ) + 1, ?_⟩
  intro V _ _ G _ h
  obtain ⟨U, hne, hU⟩ := room_of_average D h
  obtain ⟨v, w, hw, k, hk⟩ := cycle_of_room d n hd hne hU le_rfl
  refine ⟨v, w, hw, i + 2 + k, ENat.natCast_lt_top _, ?_⟩
  rw [Nat.succ_eq_add_one] at hn
  rw [smul_eq_mul, hk, ← hn]
  calc
    a + (i + 2 + k) * d = (a + i * d) + 2 * d + k * d := by ring
    _ = 2 * (j + d) + k * d := by rw [hi]; ring

end MathlibExt.GraphTheory.ErdosProblem71Wanted
