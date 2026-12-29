/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
public import Mathlib.Data.ENat.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Find

/-!
# Lengths and distances in a directed graph

Lengths count edges, so the one-vertex walk has length zero. Distance takes values in `ℕ∞`:
there is no symmetry assumption, and an unreachable target is at distance `⊤`.
-/

@[expose] public section

namespace Digraph

open Relation

variable {V W : Type*} {G : Digraph V} {H : Digraph W} {a b c : V} {m n : ℕ}

/-- There is a directed walk from `a` to `b` with exactly `n` edges. Vertices may repeat. -/
def ReachesIn (G : Digraph V) (n : ℕ) (a b : V) : Prop :=
  ∃ w, G.IsWalkBetween a b w ∧ w.length = n + 1

private theorem reachesIn_iff_cons : G.ReachesIn n a b ↔
    ∃ t : List V, (a :: t).IsChain G.Adj ∧ (a :: t).getLast? = some b ∧ t.length = n := by
  constructor
  · rintro ⟨w, hw, hn⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hw.2.1
    exact ⟨t, hw.1, hw.2.2, by simpa using hn⟩
  · rintro ⟨t, hc, hl, hn⟩
    exact ⟨a :: t, ⟨hc, rfl, hl⟩, by simp [hn]⟩

@[simp] theorem reachesIn_zero : G.ReachesIn 0 a b ↔ a = b := by
  simp [reachesIn_iff_cons, and_comm]

/-- Splitting off the first edge characterizes exact reachability at successor length. -/
theorem reachesIn_succ : G.ReachesIn (n + 1) a c ↔ ∃ b, G.Adj a b ∧ G.ReachesIn n b c := by
  constructor
  · rintro h
    obtain ⟨t, hc, hl, hn⟩ := reachesIn_iff_cons.mp h
    cases t with
    | nil => simp at hn
    | cons b t =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hc
      exact ⟨b, hab, reachesIn_iff_cons.mpr ⟨t, ht, by simpa using hl, by simpa using hn⟩⟩
  · rintro ⟨b, hab, h⟩
    obtain ⟨t, ht, hl, hn⟩ := reachesIn_iff_cons.mp h
    exact reachesIn_iff_cons.mpr ⟨b :: t, List.isChain_cons_cons.mpr ⟨hab, ht⟩,
      by simpa using hl, by simp [hn]⟩

@[simp] theorem reachesIn_one : G.ReachesIn 1 a b ↔ G.Adj a b := by
  simp [reachesIn_succ]

/-- A walk of length `m + n` splits after `m` edges, and the two pieces concatenate. -/
theorem reachesIn_add : G.ReachesIn (m + n) a c ↔
    ∃ b, G.ReachesIn m a b ∧ G.ReachesIn n b c := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_add, reachesIn_succ, ih]
    constructor
    · rintro ⟨v, hav, b, hvb, hbc⟩
      exact ⟨b, ⟨v, hav, hvb⟩, hbc⟩
    · rintro ⟨b, ⟨v, hav, hvb⟩, hbc⟩
      exact ⟨v, hav, b, hvb, hbc⟩

/-- A closed walk at the target may be traversed any number of times after reaching it. -/
theorem ReachesIn.add_mul {d : ℕ} (h : G.ReachesIn n a b) (loop : G.ReachesIn d b b) (k : ℕ) :
    G.ReachesIn (n + k * d) a b := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact reachesIn_add.mpr ⟨b, ih, loop⟩

/-- Lift a prescribed walk edge by edge from `x`. Each outgoing edge at an image must lift
from that particular preimage. The lifted vertex list projects to the entire given walk. -/
theorem IsWalkBetween.exists_lift {f : V → W}
    (loc : ∀ x y, H.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    {x : V} {y : W} {w : List W} (h : H.IsWalkBetween (f x) y w) :
    ∃ z p, f z = y ∧ G.IsWalkBetween x z p ∧ p.map f = w := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h.2.1
  induction t generalizing x with
  | nil =>
    exact ⟨x, [x], by simpa using h.2.2, by simp [IsWalkBetween], rfl⟩
  | cons u t ih =>
    obtain ⟨e, hc⟩ := List.isChain_cons_cons.mp h.1
    obtain ⟨v, hxv, rfl⟩ := loc x u e
    have ht : H.IsWalkBetween (f v) y (f v :: t) := ⟨hc, rfl, by simpa using h.2.2⟩
    obtain ⟨z, p, hz, hp, he⟩ := ih ht
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.2.1
    exact ⟨z, x :: v :: l, hz, ⟨List.isChain_cons_cons.mpr ⟨hxv, hp.1⟩, rfl,
      by simpa using hp.2.2⟩, congrArg (List.cons (f x)) he⟩

/-- Exact-length reachability lifts from a specified starting vertex when each outgoing edge
at an image has an outgoing lift. The endpoint is some lift, not a chosen one. -/
theorem ReachesIn.lift {f : V → W}
    (loc : ∀ x y, H.Adj (f x) y → ∃ z, G.Adj x z ∧ f z = y)
    {x : V} {y : W} (h : H.ReachesIn n (f x) y) :
    ∃ z, f z = y ∧ G.ReachesIn n x z := by
  obtain ⟨w, hw, hn⟩ := h
  obtain ⟨z, p, hz, hp, rfl⟩ := hw.exists_lift loc
  exact ⟨z, hz, p, hp, by simpa using hn⟩

/-- A vertex is reachable precisely when some exact walk length is realized. -/
theorem exists_reachesIn_iff : (∃ n, G.ReachesIn n a b) ↔ ReflTransGen G.Adj a b := by
  rw [reflTransGen_iff_exists_isWalkBetween]
  constructor
  · rintro ⟨_, w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hw.2.1
    exact ⟨t.length, a :: t, hw, rfl⟩

/-- Each reachable target has an extended natural distance: the least edge count of any walk
from `a` to `b`. The distance is `⊤` when no such walk exists. -/
noncomputable def edist (G : Digraph V) (a b : V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : G.ReachesIn n a b), (n : ℕ∞)

/-- Any walk gives an upper bound on the directed distance. -/
theorem ReachesIn.edist_le (h : G.ReachesIn n a b) : G.edist a b ≤ n :=
  iInf₂_le n h

/-- A reachable target is reached by a walk whose length realizes the distance. -/
theorem exists_reachesIn_edist (h : ReflTransGen G.Adj a b) :
    ∃ n : ℕ, G.ReachesIn n a b ∧ G.edist a b = n := by
  classical
  have hex := exists_reachesIn_iff.mpr h
  refine ⟨Nat.find hex, Nat.find_spec hex, le_antisymm (Nat.find_spec hex).edist_le ?_⟩
  exact le_iInf₂ fun k hk => by exact_mod_cast Nat.find_min' hex hk

/-- Directed distance is infinite precisely for unreachable ordered pairs. -/
@[simp] theorem edist_eq_top : G.edist a b = ⊤ ↔ ¬ ReflTransGen G.Adj a b := by
  constructor
  · intro ht hr
    obtain ⟨n, -, hn⟩ := exists_reachesIn_edist hr
    simp [ht] at hn
  · intro h
    have hn (n : ℕ) : ¬ G.ReachesIn n a b := fun hr => h (exists_reachesIn_iff.mp ⟨n, hr⟩)
    simp [edist, hn]

/-- The distance is `n` exactly when `n` is realized and no smaller length is realized. -/
theorem edist_eq_natCast_iff : G.edist a b = n ↔
    G.ReachesIn n a b ∧ ∀ k < n, ¬ G.ReachesIn k a b := by
  constructor
  · intro he
    have hr : ReflTransGen G.Adj a b := by
      by_contra hn
      simp [edist_eq_top.mpr hn] at he
    obtain ⟨k, hk, he'⟩ := exists_reachesIn_edist hr
    have hkn : k = n := by exact_mod_cast he'.symm.trans he
    refine ⟨hkn ▸ hk, fun l hlt hl => ?_⟩
    have hle := hl.edist_le
    rw [he] at hle
    exact hlt.not_ge (by exact_mod_cast hle)
  · rintro ⟨hn, hmin⟩
    obtain ⟨k, hk, he⟩ := exists_reachesIn_edist (exists_reachesIn_iff.mp ⟨n, hn⟩)
    refine le_antisymm hn.edist_le ?_
    rw [he]
    exact_mod_cast (le_of_not_gt fun hlt => hmin k hlt hk)

@[simp] theorem edist_self (G : Digraph V) (a : V) : G.edist a a = 0 :=
  nonpos_iff_eq_zero.mp ((reachesIn_zero.mpr rfl : G.ReachesIn 0 a a).edist_le)

/-- Directed distances satisfy the triangle inequality, including infinite distances. -/
theorem edist_triangle (G : Digraph V) (a b c : V) :
    G.edist a c ≤ G.edist a b + G.edist b c := by
  by_cases hab : ReflTransGen G.Adj a b
  · by_cases hbc : ReflTransGen G.Adj b c
    · obtain ⟨m, hm, em⟩ := exists_reachesIn_edist hab
      obtain ⟨n, hn, en⟩ := exists_reachesIn_edist hbc
      rw [em, en, ← Nat.cast_add]
      exact (reachesIn_add.mpr ⟨b, hm, hn⟩).edist_le
    · simp [edist_eq_top.mpr hbc]
  · simp [edist_eq_top.mpr hab]

/-- Loop erasure of a shortest walk gives a shortest simple path with the same endpoints. -/
theorem exists_isPathBetween_edist (h : ReflTransGen G.Adj a b) :
    ∃ p, G.IsPathBetween a b p ∧ G.edist a b = ↑(p.length - 1) := by
  obtain ⟨n, ⟨w, hw, hn⟩, he⟩ := exists_reachesIn_edist h
  obtain ⟨p, hp, hsub⟩ := hw.exists_isPathBetween_sublist
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hp.1.2.1
  have hr : G.ReachesIn t.length a b := ⟨a :: t, hp.1, rfl⟩
  have hle := hsub.length_le
  simp only [List.length_cons] at hle ⊢
  refine ⟨a :: t, hp, ?_⟩
  simp only [List.length_cons, Nat.add_sub_cancel]
  apply le_antisymm hr.edist_le
  rw [he]
  exact_mod_cast (show t.length ≤ n by omega)

/-- In a finite digraph the distance of a reachable pair is strictly below the vertex count. -/
theorem edist_lt_card [Finite V] (h : ReflTransGen G.Adj a b) :
    G.edist a b < (Nat.card V : ℕ∞) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨p, hp, he⟩ := exists_isPathBetween_edist h
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hp.1.2.1
  have hlen := hp.2.length_le_card
  rw [he, Nat.card_eq_fintype_card]
  simp only [List.length_cons, Nat.add_sub_cancel] at hlen ⊢
  exact_mod_cast (show t.length < Fintype.card V by omega)

/-- The directed diameter of a set is the supremum of distances over ordered pairs of its
vertices. Walks are taken in the ambient digraph, not in the induced subgraph. -/
noncomputable def ediam (G : Digraph V) (s : Set V) : ℕ∞ :=
  ⨆ (a : s) (b : s), G.edist a b

/-- A diameter bound is equivalent to a uniform distance bound for all ordered pairs. -/
theorem ediam_le_iff {s : Set V} {d : ℕ∞} : G.ediam s ≤ d ↔
    ∀ a ∈ s, ∀ b ∈ s, G.edist a b ≤ d := by
  simp [ediam]

/-- Enlarging a vertex set cannot decrease its ambient directed diameter. -/
theorem ediam_mono (G : Digraph V) : Monotone G.ediam := by
  intro s t h
  exact ediam_le_iff.mpr fun a ha b hb => ediam_le_iff.mp le_rfl a (h ha) b (h hb)

end Digraph
