/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.RodCutting

import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Memoized rod cutting

CLRS fourth edition, section14.1, pages368–370, uses a top-down saved revenue cache.
The source's nonnegative known-revenue guard is generalized to `Option.some` so signed
and fractional optimum revenues are cached too. Every positive piece is sold.

One event is charged per AUX entry/cache probe, actual first-cut candidate, and cache write.
Allocation, initialization, arithmetic, comparisons, vector operations and control are free.
These events do not represent full RAM, bit or space costs.

Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RodCutting

universe u

open scoped BigOperators

@[no_expose] private def scanCandidates {α : Type u} [Add α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (solve : (k : Nat) → k < j → Vector (Option α) (n + 1) →
      TimeM Nat (α × Vector (Option α) (n + 1))) :
    (count : Nat) → count < j → Vector (Option α) (n + 1) →
      TimeM Nat (α × Vector (Option α) (n + 1))
  | 0, hcount, cache => do
      let child ← solve (j - 1) (by omega) cache
      TimeM.tick 1
      pure (prices[0]'(by omega) + child.1, child.2)
  | count + 1, hcount, cache => do
      let previous ← scanCandidates prices j hjn solve count (by omega) cache
      let child ← solve (j - (count + 2)) (by omega) previous.2
      TimeM.tick 1
      pure (max previous.1 (prices[count + 1]'(by omega) + child.1), child.2)

@[no_expose] private def memoizedAuxWorker {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) :
    TimeM Nat (α × Vector (Option α) (n + 1)) := do
  TimeM.tick 1
  match cache[j]'(by omega) with
  | some value => pure (value, cache)
  | none =>
      match hlength : j with
      | 0 => do
          TimeM.tick 1
          pure (0, cache.set 0 (some 0) (by omega))
      | k + 1 => do
          let best ← scanCandidates prices (k + 1) (by omega)
            (fun l hlt saved => memoizedAuxWorker prices l (by omega) saved)
            k (by omega) cache
          TimeM.tick 1
          pure (best.1, best.2.set (k + 1) (some best.1) (by omega))
termination_by j
decreasing_by omega

/-- **Memoized rod-cutting auxiliary (CLRS MEMOIZED-CUT-ROD-AUX).** Let $\alpha$ be an additive
commutative monoid with a linear order, let $p = (p_1, \dots, p_n) \in \alpha^n$ be prices, where
$p_i$ is the price of a piece of length $i$, and let $c = (c_0, \dots, c_n)$ be a cache whose
entries are each either unknown or a value in $\alpha$. For $j \le n$ the procedure returns a value
and an updated cache, and counts events, as follows. It first charges one event for probing $c_j$.
If $c_j$ is a known value $v$, it returns $v$ and the unchanged cache $c$. Otherwise, if $j = 0$,
it charges one event for a write and returns $0$ with $c_0$ set to $0$. If $j \ge 1$, then for
$i = 1, \dots, j$ in turn it calls itself on length $j - i$ with the cache returned by the previous
call (starting from $c$), obtaining a value $q_i$, and charges one event for the candidate
$p_i + q_i$. It then charges one event for a write and returns
$q = \max(p_1 + q_1, \dots, p_j + q_j)$ with entry $j$ of the last returned cache set to $q$. The
event count is the total over the whole recursion.

Known entries are returned as they are, whatever their sign, including at length zero. -/
public def memoizedCutRodAux {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) :
    TimeM Nat (α × Vector (Option α) (n + 1)) :=
  memoizedAuxWorker prices j hjn cache

/-- **The memoized cut-rod procedure (CLRS MEMOIZED-CUT-ROD).** Let $\alpha$ be an additive
commutative monoid with a linear order and let $p = (p_1, \dots, p_n) \in \alpha^n$ be prices, where
$p_i$ is the price of a piece of length $i$. The procedure runs the memoized rod-cutting auxiliary
on length $n$ with the cache $(c_0, \dots, c_n)$ whose entries are all unknown, and returns the
value it computes, discarding the final cache. Its event count is that of the auxiliary call. -/
public def memoizedCutRod {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) : TimeM Nat α := do
  let result ← memoizedCutRodAux prices n le_rfl (Vector.replicate (n + 1) none)
  pure result.1


/-- **A cache hit in memoized rod cutting returns at once.** Let $\alpha$ be an additive commutative
monoid with a linear order, let $p \in \alpha^n$ be a vector of prices, let $c = (c_0, \dots, c_n)$
be a cache whose entries are each unknown or a value in $\alpha$, and let $j \le n$. If $c_j$ is a
known value $v$, then the memoized rod-cutting auxiliary on length $j$ and cache $c$ returns $v$
and the unchanged cache $c$, and charges exactly one event. -/
public theorem memoizedCutRodAux_hit {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) (value : α)
    (hcache : cache[j]'(by omega) = some value) :
    memoizedCutRodAux prices j hjn cache = ⟨(value, cache), 1⟩ := by
  rw [memoizedCutRodAux, memoizedAuxWorker.eq_def]
  apply TimeM.ext <;> simp [hcache, TimeM.tick]

private lemma scan_first_transport {α : Type u} [Add α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (solve : (k : Nat) → k < j → Vector (Option α) (n + 1) →
      TimeM Nat (α × Vector (Option α) (n + 1)))
    (P : Vector (Option α) (n + 1) → Prop)
    (hsolve : ∀ (k : Nat) (hk : k < j) (saved : Vector (Option α) (n + 1)),
      P saved → P (solve k hk saved).ret.2)
    (count : Nat) (hcount : count < j) (cache : Vector (Option α) (n + 1))
    (hfirst : P (solve (j - 1) (by omega) cache).ret.2) :
    P (scanCandidates prices j hjn solve count hcount cache).ret.2 := by
  induction count with
  | zero => simpa only [scanCandidates, TimeM.ret_bind, TimeM.ret_pure] using hfirst
  | succ count ih =>
      simpa only [scanCandidates, TimeM.ret_bind, TimeM.ret_pure] using
        hsolve (j - (count + 2)) (by omega) _ (ih (by omega) hfirst)

private lemma aux_protected {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) (k : Nat) (hkn : k ≤ n)
    (hprotect : (∃ value : α, cache[k]'(by omega) = some value) ∨ j < k) :
    (memoizedCutRodAux prices j hjn cache).ret.2[k]'(by omega) = cache[k] := by
  unfold memoizedCutRodAux
  fun_induction memoizedAuxWorker prices j hjn cache with
  | case1 j hjn cache ih =>
      cases h : cache[j]'(by omega) with
      | some value => simp
      | none =>
          have hne : j ≠ k := by rintro rfl; simp [h] at hprotect
          cases j with
          | zero =>
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              exact Vector.getElem_set_ne _ _ hne
          | succ j =>
              have hstep (l : Nat) (hl : l < j + 1) (saved : Vector (Option α) (n + 1))
                  (hs : saved[k]'(by omega) = cache[k]) :=
                (ih j rfl l hl saved
                  (hprotect.imp (fun ⟨v, hv⟩ => ⟨v, hs.trans hv⟩) (by omega))).trans hs
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              rw [Vector.getElem_set_ne _ _ hne]
              exact scan_first_transport prices (j + 1) hjn _
                (fun saved => saved[k]'(by omega) = cache[k]) hstep j (by omega) cache
                (hstep _ (by omega) cache rfl)


/-- **The memoized auxiliary preserves known and higher cache entries.** Let $\alpha$ be an additive
commutative monoid with a linear order, let $p \in \alpha^n$ be a vector of prices, let
$c = (c_0, \dots, c_n)$ be a cache whose entries are each unknown or a value in $\alpha$, let
$j \le n$, and let $c'$ be the cache returned by the memoized rod-cutting auxiliary on length $j$
and cache $c$. Then for every $k \le n$, if $c_k$ is a known value $v$, then $c'_k = v$; and for
every $k$ with $j < k \le n$, $c'_k = c_k$. -/
public theorem memoizedCutRodAux_preserves {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) :
    (∀ (k : Nat) (hkn : k ≤ n) (value : α), cache[k]'(by omega) = some value →
      (memoizedCutRodAux prices j hjn cache).ret.2[k]'(by omega) = some value) ∧
    ∀ (k : Nat) (hkn : k ≤ n), j < k →
      (memoizedCutRodAux prices j hjn cache).ret.2[k]'(by omega) = cache[k] := by
  constructor
  · intro k hkn value hvalue
    exact (aux_protected prices j hjn cache k hkn (Or.inl ⟨value, hvalue⟩)).trans hvalue
  · intro k hkn hlt
    exact aux_protected prices j hjn cache k hkn (Or.inr hlt)

private lemma aux_saved {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) :
    (memoizedCutRodAux prices j hjn cache).ret.2[j]'(by omega) =
      some (memoizedCutRodAux prices j hjn cache).ret.1 := by
  rw [memoizedCutRodAux, memoizedAuxWorker.eq_def]
  cases h : cache[j]'(by omega) <;> cases j <;> simp [h]

/-- **Memoized rod cutting on the empty rod.** Let $\alpha$ be an additive commutative monoid with
a linear order. For the empty price vector ($n = 0$), the memoized cut-rod procedure returns $0$
and charges exactly $2$ events: one cache probe and one cache write. -/
public theorem memoizedCutRod_zero {α : Type u} [AddCommMonoid α] [LinearOrder α]
    (prices : Vector α 0) : memoizedCutRod prices = ⟨0, 2⟩ := by
  rw [memoizedCutRod, memoizedCutRodAux, memoizedAuxWorker.eq_def]
  apply TimeM.ext <;> simp [TimeM.tick]


private lemma scan_optimal {α : Type u} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (solve : (k : Nat) → k < j → Vector (Option α) (n + 1) →
      TimeM Nat (α × Vector (Option α) (n + 1)))
    (P : Vector (Option α) (n + 1) → Prop)
    (hsolve : ∀ (k : Nat) (hk : k < j) (saved : Vector (Option α) (n + 1)),
      P saved → P (solve k hk saved).ret.2 ∧
        IsGreatest (Set.range fun parts : Composition k =>
          compositionRevenue prices parts (by omega)) (solve k hk saved).ret.1)
    (count : Nat) (hcount : count < j) (cache : Vector (Option α) (n + 1))
    (hcache : P cache) :
    P (scanCandidates prices j hjn solve count hcount cache).ret.2 ∧
    (∃ i : Fin j, i.val ≤ count ∧ ∃ parts : Composition (j - (i.val + 1)),
      prices[i.val]'(by omega) + compositionRevenue prices parts (by omega) =
        (scanCandidates prices j hjn solve count hcount cache).ret.1) ∧
    ∀ (i : Fin j), i.val ≤ count → ∀ parts : Composition (j - (i.val + 1)),
      prices[i.val]'(by omega) + compositionRevenue prices parts (by omega) ≤
        (scanCandidates prices j hjn solve count hcount cache).ret.1 := by
  induction count with
  | zero =>
      obtain ⟨hvalid, hattain, hupper⟩ := hsolve (j - 1) (by omega) cache hcache
      simp only [scanCandidates, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨hvalid, ?_, ?_⟩
      · obtain ⟨parts, hparts⟩ := hattain
        exact ⟨⟨0, hcount⟩, le_rfl, parts, congrArg (prices[0]'(by omega) + ·) hparts⟩
      · intro i hi parts
        have hi0 : i.val = 0 := by omega
        have hiEq : i = ⟨0, hcount⟩ := Fin.ext hi0
        subst i
        exact add_le_add le_rfl (hupper (Set.mem_range_self parts))
  | succ count ih =>
      obtain ⟨hvalid, ⟨i, hi, parts, hparts⟩, hupper⟩ := ih (by omega)
      obtain ⟨hchild, ⟨newParts, hnew⟩, hnewUpper⟩ := hsolve (j - (count + 2))
        (by omega) (scanCandidates prices j hjn solve count (by omega) cache).ret.2 hvalid
      simp only [scanCandidates, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨hchild, ?_, ?_⟩
      · by_cases hbetter :
            (scanCandidates prices j hjn solve count (by omega) cache).ret.1 ≥
              prices[count + 1]'(by omega) +
                (solve (j - (count + 2)) (by omega)
                  (scanCandidates prices j hjn solve count (by omega) cache).ret.2).ret.1
        · exact ⟨i, by omega, parts, hparts.trans (max_eq_left hbetter).symm⟩
        · refine ⟨⟨count + 1, hcount⟩, le_rfl, newParts, ?_⟩
          simpa only [Nat.add_assoc, Nat.reduceAdd] using
            (congrArg (prices[count + 1]'(by omega) + ·) hnew).trans
              (max_eq_right (le_of_not_ge hbetter)).symm
      · intro i hi parts
        by_cases hold : i.val ≤ count
        · exact (hupper i hold parts).trans (le_max_left _ _)
        · have hi1 : i.val = count + 1 := by omega
          have hiEq : i = ⟨count + 1, hcount⟩ := Fin.ext hi1
          subst i
          exact (add_le_add le_rfl (hnewUpper (Set.mem_range_self parts))).trans
            (le_max_right _ _)


private lemma firstCuts_optimal {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat)
    (hjn : j ≤ n) (hpos : 0 < j) (best : α)
    (hattain : ∃ i : Fin j, ∃ parts : Composition (j - (i.val + 1)),
      prices[i.val]'(by omega) + compositionRevenue prices parts (by omega) = best)
    (hupper : ∀ (i : Fin j) (parts : Composition (j - (i.val + 1))),
      prices[i.val]'(by omega) + compositionRevenue prices parts (by omega) ≤ best) :
    IsGreatest (Set.range fun parts : Composition j => compositionRevenue prices parts hjn)
      best := by
  constructor
  · obtain ⟨i, parts, hparts⟩ := hattain
    refine ⟨((Composition.single (i.val + 1) (by omega)).append parts).cast (by omega), ?_⟩
    dsimp only
    rw [compositionRevenue_cast, compositionRevenue_append, compositionRevenue_single]
    simpa only [Nat.add_sub_cancel] using hparts
  · rintro value ⟨parts, rfl⟩
    induction parts using Composition.recOnSingleAppend with
    | zero => omega
    | single_append k m tail _ih =>
        dsimp only
        rw [compositionRevenue_append, compositionRevenue_single]
        have hcut := hupper ⟨k, by omega⟩ (tail.cast (by dsimp; omega))
        dsimp only at hcut
        rw [compositionRevenue_cast] at hcut
        simpa only [Nat.add_sub_cancel] using hcut


@[no_expose] private def CacheValid {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (cache : Vector (Option α) (n + 1)) : Prop :=
  ∀ (k : Nat) (hk : k ≤ n) (value : α), cache[k]'(by omega) = some value →
    IsGreatest (Set.range fun parts : Composition k => compositionRevenue prices parts hk) value

private lemma cacheValid_set {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (cache : Vector (Option α) (n + 1))
    (j : Nat) (hjn : j ≤ n) (value : α) (hvalid : CacheValid prices cache)
    (hvalue : IsGreatest
      (Set.range fun parts : Composition j => compositionRevenue prices parts hjn) value) :
    CacheValid prices (cache.set j (some value) (by omega)) := by
  intro k hk v hv
  rcases eq_or_ne j k with rfl | hne
  · rw [Vector.getElem_set_self] at hv
    exact Option.some.inj hv ▸ hvalue
  · exact hvalid k hk v ((Vector.getElem_set_ne _ _ hne).symm.trans hv)

private lemma aux_valid {α : Type u} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) (hvalid : CacheValid prices cache) :
    CacheValid prices (memoizedCutRodAux prices j hjn cache).ret.2 ∧
    IsGreatest (Set.range fun parts : Composition j => compositionRevenue prices parts hjn)
      (memoizedCutRodAux prices j hjn cache).ret.1 := by
  unfold memoizedCutRodAux
  fun_induction memoizedAuxWorker prices j hjn cache with
  | case1 j hjn cache ih =>
      cases h : cache[j]'(by omega) with
      | some value =>
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          exact ⟨hvalid, hvalid j hjn value h⟩
      | none =>
          cases j with
          | zero =>
              have hzero : IsGreatest (Set.range fun parts : Composition 0 =>
                  compositionRevenue prices parts hjn) (0 : α) :=
                ⟨⟨Composition.ones 0, compositionRevenue_zero prices _⟩,
                  by rintro value ⟨parts, rfl⟩; simp⟩
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              exact ⟨cacheValid_set prices cache 0 hjn 0 hvalid hzero, hzero⟩
          | succ j =>
              obtain ⟨hscanValid, ⟨i, _, parts, hparts⟩, hupper⟩ := scan_optimal prices (j + 1)
                hjn _ (CacheValid prices) (ih j rfl) j (by omega) cache hvalid
              have hrow := firstCuts_optimal prices (j + 1) hjn (by omega) _ ⟨i, parts, hparts⟩
                fun cut tail => hupper cut (by omega) tail
              simp only [TimeM.ret_bind, TimeM.ret_pure]
              exact ⟨cacheValid_set prices _ (j + 1) hjn _ hscanValid hrow, hrow⟩


/-- **Correctness of the memoized rod-cutting auxiliary.** Let $\alpha$ be a linearly ordered
additive commutative monoid (that is, $a \le b$ implies $a + c \le b + c$) and let
$p = (p_1, \dots, p_n) \in \alpha^n$ be prices, where $p_i$ is the price of a piece of length $i$.
Call a cache $c = (c_0, \dots, c_n)$, whose entries are each unknown or a value in $\alpha$, valid
if for every known entry $c_k = v$ the value $v$ is the greatest composition revenue over
compositions of $k$. If $c$ is valid, $j \le n$, and the memoized rod-cutting auxiliary on length
$j$ and cache $c$ returns the value $q$ and the cache $c'$, then $q$ is the greatest composition
revenue over compositions of $j$, the cache $c'$ is valid, and $c'_j = q$. -/
public theorem memoizedCutRodAux_correct {α : Type u} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1))
    (hvalid : ∀ (k : Nat) (hk : k ≤ n) (value : α), cache[k]'(by omega) = some value →
      IsGreatest (Set.range fun parts : Composition k => compositionRevenue prices parts hk)
        value) :
    IsGreatest (Set.range fun parts : Composition j => compositionRevenue prices parts hjn)
      (memoizedCutRodAux prices j hjn cache).ret.1 ∧
    (∀ (k : Nat) (hk : k ≤ n) (value : α),
      (memoizedCutRodAux prices j hjn cache).ret.2[k]'(by omega) = some value →
        IsGreatest (Set.range fun parts : Composition k => compositionRevenue prices parts hk)
          value) ∧
    (memoizedCutRodAux prices j hjn cache).ret.2[j]'(by omega) =
      some (memoizedCutRodAux prices j hjn cache).ret.1 := by
  obtain ⟨hcache, hvalue⟩ := aux_valid prices j hjn cache hvalid
  exact ⟨hvalue, hcache, aux_saved prices j hjn cache⟩

/-- **Correctness of memoized rod cutting.** Let $\alpha$ be a linearly ordered additive commutative
monoid (that is, $a \le b$ implies $a + c \le b + c$) and let $p = (p_1, \dots, p_n) \in \alpha^n$
be prices, where $p_i$ is the price of a piece of length $i$. The value returned by the memoized
cut-rod procedure on $p$ is the greatest composition revenue over compositions of $n$: it is the
revenue of some composition of $n$, and it is at least the revenue of every composition of $n$. -/
public theorem memoizedCutRod_correct {α : Type u} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : Nat} (prices : Vector α n) :
    IsGreatest (Set.range fun parts : Composition n => compositionRevenue prices parts le_rfl)
      (memoizedCutRod prices).ret := by
  have hvalid : CacheValid prices (Vector.replicate (n + 1) none) := by
    intro k hk value hvalue
    simp at hvalue
  simpa only [memoizedCutRod, TimeM.ret_bind, TimeM.ret_pure] using
    (aux_valid prices n le_rfl (Vector.replicate (n + 1) none) hvalid).2

@[no_expose] private def pendingPotential {α : Type u} {n : Nat}
    (cache : Vector (Option α) (n + 1)) : Nat :=
  ∑ k : Fin (n + 1), match cache[k.val] with
    | none => 2 * k.val + 1
    | some _ => 0

private lemma potential_set {α : Type u} {n : Nat}
    (cache : Vector (Option α) (n + 1)) (j : Nat) (hjn : j ≤ n) (value : α)
    (hj : cache[j]'(by omega) = none) :
    pendingPotential (cache.set j (some value) (by omega)) + (2 * j + 1) =
      pendingPotential cache := by
  have hmem := Finset.mem_univ (⟨j, by omega⟩ : Fin (n + 1))
  rw [pendingPotential, pendingPotential, ← Finset.sum_erase_add _ _ hmem,
    ← Finset.sum_erase_add _ _ hmem]
  simp only [Vector.getElem_set_self, hj, Nat.add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Vector.getElem_set_ne _ _ fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h.symm)]

private lemma scan_potential {α : Type u} [Add α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (solve : (k : Nat) → k < j → Vector (Option α) (n + 1) →
      TimeM Nat (α × Vector (Option α) (n + 1)))
    (hsolve : ∀ (k : Nat) (hk : k < j) (saved : Vector (Option α) (n + 1)),
      (solve k hk saved).time + pendingPotential (solve k hk saved).ret.2 =
        1 + pendingPotential saved)
    (count : Nat) (hcount : count < j) (cache : Vector (Option α) (n + 1)) :
    (scanCandidates prices j hjn solve count hcount cache).time +
        pendingPotential (scanCandidates prices j hjn solve count hcount cache).ret.2 =
      2 * (count + 1) + pendingPotential cache := by
  induction count <;>
    simp only [scanCandidates, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_tick]
  case zero =>
    have hchild := hsolve (j - 1) (by omega) cache
    omega
  case succ count ih =>
    have hprevious := ih (by omega)
    have hchild := hsolve (j - (count + 2)) (by omega)
      (scanCandidates prices j hjn solve count (by omega) cache).ret.2
    omega

private lemma aux_potential {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n)
    (cache : Vector (Option α) (n + 1)) :
    (memoizedCutRodAux prices j hjn cache).time +
        pendingPotential (memoizedCutRodAux prices j hjn cache).ret.2 =
      1 + pendingPotential cache := by
  unfold memoizedCutRodAux
  fun_induction memoizedAuxWorker prices j hjn cache with
  | case1 j hjn cache ih =>
      cases h : cache[j]'(by omega) with
      | some value => simp
      | none =>
          cases j with
          | zero =>
              have := potential_set cache 0 hjn (0 : α) h
              simp only [TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, TimeM.ret_bind,
                TimeM.ret_pure]
              omega
          | succ j =>
              let solve := fun (l : Nat) (hl : l < j + 1) (saved : Vector (Option α) (n + 1)) =>
                memoizedAuxWorker prices l (by omega) saved
              have hscan := scan_potential prices (j + 1) hjn solve (ih j rfl) j (by omega) cache
              have hkeep (l : Nat) (hl : l < j + 1) (saved : Vector (Option α) (n + 1)) :=
                (memoizedCutRodAux_preserves prices l (by omega) saved).2 (j + 1) hjn hl
              have hnone := scan_first_transport prices (j + 1) hjn solve
                (fun saved => saved[j + 1]'(by omega) = none)
                (fun l hl saved hs => (hkeep l hl saved).trans hs) j (by omega) cache
                ((hkeep _ (by omega) cache).trans h)
              have hwrite := potential_set _ (j + 1) hjn
                (scanCandidates prices (j + 1) hjn solve j (by omega) cache).ret.1 hnone
              dsimp only [solve] at hscan hwrite
              simp only [TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, TimeM.ret_bind,
                TimeM.ret_pure]
              omega

private lemma aux_prefix {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n) :
    ∀ (k : Nat) (hk : k ≤ j), ∃ value : α,
      (memoizedCutRodAux prices j hjn (Vector.replicate (n + 1) none)).ret.2[k]'(by omega) =
        some value := by
  intro k hk
  induction j, hk using Nat.le_induction with
  | base => exact ⟨_, aux_saved prices k hjn (Vector.replicate (n + 1) none)⟩
  | succ j hkj ih =>
      rw [memoizedCutRodAux, memoizedAuxWorker.eq_def]
      simp only [Vector.getElem_replicate, TimeM.ret_bind, TimeM.ret_pure]
      rw [Vector.getElem_set_ne _ _ (Nat.lt_succ_of_le hkj).ne']
      exact scan_first_transport prices (j + 1) hjn _
        (fun saved => ∃ value : α, saved[k]'(by omega) = some value)
        (fun l hl saved ⟨value, hvalue⟩ => ⟨value,
          (memoizedCutRodAux_preserves prices l (by omega) saved).1 k (by omega) value hvalue⟩)
        j (by omega) _ (ih (by omega))

private lemma potential_empty {α : Type u} (n : Nat) :
    pendingPotential (Vector.replicate (n + 1) (none : Option α)) = (n + 1) ^ 2 := by
  simp only [pendingPotential, Vector.getElem_replicate]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      grind

private lemma potential_full {α : Type u} {n : Nat}
    (cache : Vector (Option α) (n + 1))
    (hfull : ∀ (k : Nat) (hk : k ≤ n), ∃ value : α, cache[k]'(by omega) = some value) :
    pendingPotential cache = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨value, hvalue⟩ := hfull k.val (by omega)
  simp only [hvalue]

/-- **The memoized auxiliary fills the cache up to the requested length.** Let $\alpha$ be a
linearly ordered additive commutative monoid (that is, $a \le b$ implies $a + c \le b + c$), let
$p = (p_1, \dots, p_n) \in \alpha^n$ be prices, where $p_i$ is the price of a piece of length $i$,
and let $j \le n$. If the memoized rod-cutting auxiliary is run on length $j$ with the cache
$(c_0, \dots, c_n)$ whose entries are all unknown, then for every $k \le j$ entry $k$ of the
returned cache is a known value, and that value is the greatest composition revenue over
compositions of $k$. -/
public theorem memoizedCutRodAux_complete {α : Type u} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {n : Nat} (prices : Vector α n) (j : Nat) (hjn : j ≤ n) :
    ∀ (k : Nat) (hk : k ≤ j), ∃ value : α,
      (memoizedCutRodAux prices j hjn (Vector.replicate (n + 1) none)).ret.2[k]'(by omega) =
        some value ∧
      IsGreatest (Set.range fun parts : Composition k =>
        compositionRevenue prices parts (by omega)) value := by
  intro k hk
  obtain ⟨value, hvalue⟩ := aux_prefix prices j hjn k hk
  refine ⟨value, hvalue, ?_⟩
  exact (aux_valid prices j hjn (Vector.replicate (n + 1) none) (by
    intro l hl v hv
    simp at hv)).1 k (by omega) value hvalue

/-- **Event count of memoized rod cutting.** Let $\alpha$ be an additive commutative monoid with a
linear order and let $p \in \alpha^n$ be a vector of prices. The memoized cut-rod procedure on $p$
charges exactly $n^2 + 2n + 2$ events, where one event is charged per cache probe, per first-cut
candidate, and per cache write.

Allocation, initialization, arithmetic, comparisons and control are not charged. -/
public theorem memoizedCutRod_time {α : Type u} [AddCommMonoid α] [LinearOrder α]
    {n : Nat} (prices : Vector α n) :
    (memoizedCutRod prices).time = n ^ 2 + 2 * n + 2 := by
  have hcost := aux_potential prices n le_rfl (Vector.replicate (n + 1) none)
  have hfull := potential_full
    (memoizedCutRodAux prices n le_rfl (Vector.replicate (n + 1) none)).ret.2
    (aux_prefix prices n le_rfl)
  rw [hfull, potential_empty] at hcost
  simp only [memoizedCutRod, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
  have hpoly : (n + 1) ^ 2 + 1 = n ^ 2 + 2 * n + 2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

end Cslib.Algorithms.Lean.RodCutting
