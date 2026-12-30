/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/590.lean` (google-deepmind/formal-conjectures, commit
691a43d8bdeb9e653ed9f2b9e0f6afd480799d54):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.SetTheory.Cardinal.SimpleGraph
public import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite partition relations on `ω ^ ω`

This module proves the partition relation `ω ^ ω → (ω ^ ω, m)²` for every finite `m`
(`ramseyFiniteCardinal_holds`) and its case `m = 3` (`ramseyOmegaOmega_holds`).
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace MathlibExt.Combinatorics.ErdosProblem590Wanted

/-- The `ω^ω` Ramsey statement (established). -/
def ramseyOmegaOmega : Prop :=
  OrdinalCardinalRamsey (ω ^ ω : Ordinal.{u}) (ω ^ ω : Ordinal.{u}) (3 : Cardinal.{u})

/-! Source record `FC-ErdosProblem590`, ported from FormalConjectures
`ErdosProblems/590.lean` (`theorem erdos_590` and its `two`,
`ge_three_false`, and `finite_cardinal` variants) and checked against
erdosproblems.com/590. `OrdinalCardinalRamsey` is MathlibExt's (ported from
FC's `FormalConjecturesForMathlib`). Status: resolved (Chang [Ch72], Specker
[Sp57], Milnor, Larson [La73]). -/

/-- The finite-cardinal `ω^ω` Ramsey statements (established). -/
def ramseyFiniteCardinal : Prop :=
  ∀ (m : ℕ),
    OrdinalCardinalRamsey (ω ^ ω : Ordinal.{u}) (ω ^ ω : Ordinal.{u}) (m : Cardinal.{u})

private inductive Query where
  | leaf (color : Bool)
  | read (next : ℕ → Query)

private inductive Answers : Query → List ℕ → Bool → Prop where
  | leaf (c : Bool) : Answers (.leaf c) [] c
  | read {q : ℕ → Query} {x xs c} : Answers (q x) xs c → Answers (.read q) (x :: xs) c

private def Stable (q : Query) (S : Set ℕ) (c : Bool) : Prop :=
  ∀ xs d, Answers q xs d → xs.Pairwise (· < ·) → (∀ x ∈ xs, x ∈ S) → d = c

private theorem infinite_above {S : Set ℕ} (hS : S.Infinite) (a : ℕ) :
    {x ∈ S | a < x}.Infinite := by
  apply (hS.sdiff (Finset.range (a + 1)).finite_toSet).mono
  rintro x ⟨hx, hn⟩
  exact ⟨hx, by simpa using hn⟩

-- At step i choose a pivot in the current reservoir and an infinite subreservoir above it.
private theorem fuse {P : ℕ → ℕ → Set ℕ → Bool → Prop}
    {X : Set ℕ} (hX : X.Infinite)
    (step : ∀ i (S : Set ℕ), S.Infinite → ∃ a ∈ S, ∃ B ⊆ S,
      B.Infinite ∧ (∀ z ∈ B, a < z) ∧ ∃ c, P i a B c) :
    ∃ e : ℕ ↪o ℕ, (∀ j, e j ∈ X) ∧ ∀ i, ∃ B c, P i (e i) B c ∧
      ∀ j, i < j → e j ∈ B := by
  classical
  let State := {S : Set ℕ // S.Infinite}
  have dec (i : ℕ) (S : State) : ∃ a ∈ S.val, ∃ B : State, B.val ⊆ S.val ∧
      (∀ z ∈ B.val, a < z) ∧ ∃ c, P i a B.val c := by
    obtain ⟨a, ha, B, hBS, hB, hab, c, hc⟩ := step i S.val S.property
    exact ⟨a, ha, ⟨B, hB⟩, hBS, hab, c, hc⟩
  choose pivot hp next hnext hab col hcol using dec
  let A : ℕ → State := Nat.rec ⟨X, hX⟩ (fun i S ↦ next i S)
  let e (i : ℕ) := pivot i (A i)
  have anti : Antitone (fun i ↦ (A i).val) := antitone_nat_of_succ_le fun i ↦ hnext i (A i)
  have later {i j : ℕ} (h : i < j) : e j ∈ (next i (A i)).val :=
    anti (Nat.succ_le_of_lt h) (hp j (A j))
  have mono : StrictMono e := fun i j h ↦ hab i (A i) _ (later h)
  refine ⟨OrderEmbedding.ofStrictMono e mono, fun j ↦ ?_, fun i ↦ ?_⟩
  · exact anti (Nat.zero_le j) (hp j (A j))
  · exact ⟨(next i (A i)).val, col i (A i), hcol i (A i), fun _ h ↦ later h⟩

private theorem stabilize (q : Query) {X : Set ℕ} (hX : X.Infinite) :
    ∃ B ⊆ X, B.Infinite ∧ ∃ c, Stable q B c := by
  classical
  induction q generalizing X with
  | leaf c =>
    refine ⟨X, Set.Subset.rfl, hX, c, ?_⟩
    intro xs d hd _ _
    cases hd
    rfl
  | read q ih =>
    have step (i : ℕ) (S : Set ℕ) (hS : S.Infinite) :
        ∃ a ∈ S, ∃ B ⊆ S, B.Infinite ∧ (∀ z ∈ B, a < z) ∧ ∃ c, Stable (q a) B c := by
      obtain ⟨a, ha⟩ := hS.nonempty
      obtain ⟨B, hB, hi, c, hc⟩ := ih a (infinite_above hS a)
      exact ⟨a, ha, B, fun _ h ↦ (hB h).1, hi, fun _ h ↦ (hB h).2, c, hc⟩
    obtain ⟨e, he, hh⟩ := fuse (P := fun _ a B c ↦ Stable (q a) B c) hX step
    choose B color hB htail using hh
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
    let I := color ⁻¹' {c}
    have hI : I.Infinite := Set.infinite_coe_iff.mp hc
    refine ⟨e '' I, ?_, hI.image e.injective.injOn, c, ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact he i
    · intro xs d hd hp hm
      cases hd with
      | @read _ x xs _ hd =>
        obtain ⟨i, hi, hx⟩ := hm x (List.mem_cons_self ..)
        subst x
        have hp' := List.pairwise_cons.mp hp
        apply (hB i xs d hd hp'.2 ?_).trans hi
        intro z hz
        obtain ⟨j, _, rfl⟩ := hm z (List.mem_cons_of_mem _ hz)
        exact htail i j (e.lt_iff_lt.mp (hp'.1 _ hz))

-- The ith reader is homogeneous only on the tail after the ith pivot.
private theorem stabilize_family (p : ℕ → Query) : ∃ e : ℕ ↪o ℕ, ∀ i,
    ∃ c, Stable (p i) (e '' Set.Ioi i) c := by
  classical
  have step (i : ℕ) (S : Set ℕ) (hS : S.Infinite) :
      ∃ a ∈ S, ∃ B ⊆ S, B.Infinite ∧ (∀ z ∈ B, a < z) ∧ ∃ c, Stable (p i) B c := by
    obtain ⟨a, ha⟩ := hS.nonempty
    obtain ⟨B, hB, hi, c, hc⟩ := stabilize (p i) (infinite_above hS a)
    exact ⟨a, ha, B, fun _ h ↦ (hB h).1, hi, fun _ h ↦ (hB h).2, c, hc⟩
  obtain ⟨e, _, hh⟩ := fuse (P := fun i _ B c ↦ Stable (p i) B c) Set.infinite_univ step
  refine ⟨e, fun i ↦ ?_⟩
  obtain ⟨B, c, hc, ht⟩ := hh i
  refine ⟨c, fun xs d ha hp hm ↦ hc xs d ha hp ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := hm x hx
  exact ht j hj

private def readMany : ℕ → (List ℕ → Query) → Query
  | 0, k => k []
  | n + 1, k => .read fun a ↦ readMany n (fun xs ↦ k (a :: xs))

private theorem answers_readMany (xs : List ℕ) (k : List ℕ → Query) {ys c}
    (h : Answers (k xs) ys c) : Answers (readMany xs.length k) (xs ++ ys) c := by
  induction xs generalizing k with
  | nil => exact h
  | cons a xs ih => exact Answers.read (ih (fun zs ↦ k (a :: zs)) h)

private def leftRuns {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: as => a :: leftRuns as

private def rightRuns {α : Type*} (as : List α) : List α := leftRuns as.tail

private theorem leftRuns_cons {α : Type*} (a : α) (as : List α) :
    leftRuns (a :: as) = a :: rightRuns as := by cases as <;> rfl

private theorem leftRuns_map {α β : Type*} (f : α → β) (as : List α) :
    leftRuns (as.map f) = (leftRuns as).map f := by
  induction as using leftRuns.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b as ih => simp only [List.map_cons, leftRuns, ih]

private theorem rightRuns_map {α β : Type*} (f : α → β) (as : List α) :
    rightRuns (as.map f) = (rightRuns as).map f := by
  cases as with
  | nil => rfl
  | cons a as => exact leftRuns_map f as

private theorem leftRuns_length {α : Type*} (as : List α) :
    (leftRuns as).length = (as.length + 1) / 2 := by
  induction as using leftRuns.induct with
  | case1 => simp [leftRuns]
  | case2 => simp [leftRuns]
  | case3 a b as ih => simp only [leftRuns, List.length_cons]; omega

private theorem rightRuns_length {α : Type*} (as : List α) :
    (rightRuns as).length = as.length / 2 := by
  cases as with
  | nil => simp [rightRuns, leftRuns]
  | cons a as => exact leftRuns_length as

private def weave {α : Type*} [Inhabited α] : ℕ → List α → List α → List α
  | 0, _, _ => []
  | n + 1, a, b => a.headD default :: weave n b a.tail

private theorem weave_runs {α : Type*} [Inhabited α] (as : List α) :
    weave as.length (leftRuns as) (rightRuns as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [leftRuns_cons]
    exact congrArg (a :: ·) ih

private def endsFrom : ℕ → List ℕ → List ℕ
  | _, [] => []
  | n, a :: as => (n + a) :: endsFrom (n + a) as

private def lengthsFrom : ℕ → List ℕ → List ℕ
  | _, [] => []
  | n, a :: as => (a - n) :: lengthsFrom a as

private theorem lengths_ends (n : ℕ) (as : List ℕ) :
    lengthsFrom n (endsFrom n as) = as := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => simp [lengthsFrom, endsFrom, ih]

private theorem ends_length (n : ℕ) (as : List ℕ) : (endsFrom n as).length = as.length := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => simp [endsFrom, ih]

private def readBlocks : List ℕ → (List (List ℕ) → Query) → Query
  | [], k => k []
  | n :: ns, k => readMany n (fun a ↦ readBlocks ns (fun as ↦ k (a :: as)))

private theorem answers_readBlocks (as : List (List ℕ)) (k : List (List ℕ) → Query) {ys c}
    (h : Answers (k as) ys c) :
    Answers (readBlocks (as.map List.length) k) (as.flatten ++ ys) c := by
  induction as generalizing k with
  | nil => exact h
  | cons a as ih =>
    simpa only [List.flatten_cons, List.append_assoc, List.map_cons, readBlocks] using
      answers_readMany a _ (ih (fun zs ↦ k (a :: zs)) h)

private def hdr (as : List (List ℕ)) := endsFrom 0 (as.map List.length)

-- Read the left header, the first left run, then the right header. The headers determine
-- every remaining run length, so this is a terminating variable-length query.
private def formQuery (col : List ℕ → List ℕ → Bool) (n : ℕ) : Query :=
  readMany ((n + 1) / 2) fun c ↦ readMany (c.headD 0) fun a ↦ readMany (n / 2) fun d ↦
    readBlocks (weave n (lengthsFrom 0 c) (lengthsFrom 0 d)).tail fun as ↦
      .leaf (col (leftRuns (a :: as)).flatten (rightRuns (a :: as)).flatten)

private def pack (a : List ℕ) (as : List (List ℕ)) : List ℕ :=
  hdr (leftRuns (a :: as)) ++ a ++ hdr (rightRuns (a :: as)) ++ as.flatten

private theorem answers_form (col : List ℕ → List ℕ → Bool) (a : List ℕ) (as : List (List ℕ)) :
    Answers (formQuery col (a :: as).length) (pack a as)
      (col (leftRuns (a :: as)).flatten (rightRuns (a :: as)).flatten) := by
  let ws := a :: as
  have hc : (hdr (leftRuns ws)).length = (ws.length + 1) / 2 := by
    simp [hdr, ends_length, leftRuns_length]
  have hd : (hdr (rightRuns ws)).length = ws.length / 2 := by
    simp [hdr, ends_length, rightRuns_length]
  have hhead : (hdr (leftRuns ws)).headD 0 = a.length := by
    rw [show ws = a :: as from rfl, leftRuns_cons]
    exact Nat.zero_add _
  have hw : weave ws.length (lengthsFrom 0 (hdr (leftRuns ws)))
      (lengthsFrom 0 (hdr (rightRuns ws))) = ws.map List.length := by
    simpa only [hdr, lengths_ends, rightRuns_map, leftRuns_map, List.length_map]
      using weave_runs (ws.map List.length)
  unfold formQuery pack
  simp only [List.append_assoc]
  rw [← hc]
  apply answers_readMany
  rw [hhead]
  apply answers_readMany
  rw [← hd]
  apply answers_readMany
  rw [hw]
  let k (bs : List (List ℕ)) :=
    Query.leaf (col (leftRuns (a :: bs)).flatten (rightRuns (a :: bs)).flatten)
  simpa [ws, k] using (answers_readBlocks as k (ys := []) (Answers.leaf _))

-- The order of two disjoint paths is recorded by maximal nonempty alternating runs.
private structure Braid (p q : List ℕ) (rs : List (List ℕ)) : Prop where
  left_eq : (leftRuns rs).flatten = p
  right_eq : (rightRuns rs).flatten = q
  nonempty : ∀ b ∈ rs, b ≠ []
  increasing : rs.flatten.Pairwise (· < ·)

private theorem mem_sides {α : Type*} (rs : List (List α)) {x : α} (h : x ∈ rs.flatten) :
    x ∈ (leftRuns rs).flatten ∨ x ∈ (rightRuns rs).flatten := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    rw [leftRuns_cons]
    change x ∈ a ++ (rightRuns rs).flatten ∨ x ∈ (leftRuns rs).flatten
    rcases List.mem_append.mp h with ha | hr
    · exact Or.inl (List.mem_append_left _ ha)
    · rcases ih hr with hl | hr
      · exact Or.inr hl
      · exact Or.inl (List.mem_append_right _ hr)

private theorem split_below (b : ℕ) (p : List ℕ) (hp : p.Pairwise (· < ·)) (hn : b ∉ p) :
    ∃ l r, p = l ++ r ∧ (∀ x ∈ l, x < b) ∧ (∀ x ∈ r, b < x) := by
  induction p with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a p ih =>
    rcases List.pairwise_cons.mp hp with ⟨ha, hs⟩
    by_cases hab : a < b
    · obtain ⟨l, r, hr, hl, h⟩ := ih hs (fun hb ↦ hn (List.mem_cons_of_mem _ hb))
      exact ⟨a :: l, r, congrArg (a :: ·) hr, by simpa [hab] using hl, h⟩
    · have hba : b < a := lt_of_le_of_ne (Nat.le_of_not_gt hab)
        (fun h ↦ hn (List.mem_cons.mpr (Or.inl h)))
      refine ⟨[], a :: p, rfl, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hba
      · exact hba.trans (ha _ hx)

private theorem make_braid (a : ℕ) (p q : List ℕ) (hp : (a :: p).Pairwise (· < ·))
    (hq : q.Pairwise (· < ·)) (ha : ∀ b ∈ q, a < b) (hd : ∀ x ∈ a :: p, x ∉ q) :
    ∃ rs, Braid (a :: p) q rs := by
  cases q with
  | nil =>
    refine ⟨[a :: p], ⟨by simp [leftRuns], rfl, by simp, by simpa using hp⟩⟩
  | cons b bs =>
    have hbp : b ∉ p := fun h ↦ hd b (List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
    obtain ⟨l, r, he, hlow, hhigh⟩ := split_below b p (List.pairwise_cons.mp hp).2 hbp
    have hs : ((a :: l) ++ r).Pairwise (· < ·) := by simpa only [he, List.cons_append] using hp
    obtain ⟨hl, hr, between⟩ := List.pairwise_append.mp hs
    have hdr : ∀ z ∈ b :: bs, z ∉ r := fun z hz hrz ↦
      hd z (List.mem_cons_of_mem _ (by simpa only [he] using List.mem_append_right l hrz)) hz
    obtain ⟨rs, h⟩ := make_braid b bs r hq hr hhigh hdr
    have front : ∀ x ∈ a :: l, x < b := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha _ (List.mem_cons_self ..)
      · exact hlow _ hx
    refine ⟨(a :: l) :: rs, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [leftRuns_cons, List.flatten_cons, h.right_eq, he]
      rfl
    · exact h.left_eq
    · simpa using h.nonempty
    · rw [List.flatten_cons, List.pairwise_append]
      refine ⟨hl, h.increasing, fun x hx y hy ↦ ?_⟩
      rcases mem_sides rs hy with hy | hy
      · rw [h.left_eq] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact front x hx
        · exact (front x hx).trans ((List.pairwise_cons.mp hq).1 _ hy)
      · rw [h.right_eq] at hy
        exact between _ hx _ hy
termination_by p.length + q.length
decreasing_by simp_all; omega

private theorem leftRuns_mem {α : Type*} (as : List α) {a : α} (ha : a ∈ leftRuns as) :
    a ∈ as := by
  induction as using leftRuns.induct with
  | case1 => exact ha
  | case2 => exact ha
  | case3 x y as ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

private theorem size_flatten {α : Type*} (as : List (List α)) (hne : ∀ a ∈ as, a ≠ []) :
    as.length ≤ as.flatten.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hpos : 0 < a.length := List.length_pos_iff.mpr (hne _ (List.mem_cons_self ..))
    have h := ih (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem braid_length {p q rs} (h : Braid p q rs) : rs.length ≤ 2 * p.length := by
  have hl := size_flatten (leftRuns rs) (fun a ha ↦ h.nonempty a (leftRuns_mem rs ha))
  rw [h.left_eq, leftRuns_length] at hl
  omega

-- A stage has room for the cumulative-length markers and a finite chunk of coordinates.
-- Different stages are separated; the descendants of a branching node need not be.
private def clock (e : ℕ ↪o ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => let k := clock e n + n + 2; k + e k + 1

private theorem clock_strict (e : ℕ ↪o ℕ) : StrictMono (clock e) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [clock]
  omega

private def start (e : ℕ ↪o ℕ) (t : ℕ) := e (clock e t)
private def middle (e : ℕ ↪o ℕ) (t : ℕ) := e (clock e t + t + 2)
private def marker (e : ℕ ↪o ℕ) (t j : ℕ) := e (clock e t + j)
private def previous (e : ℕ ↪o ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => marker e r j

private def segment (e : ℕ ↪o ℕ) (r j t : ℕ) : List ℕ :=
  (List.range (marker e r j - previous e r j)).map (fun i ↦ e (clock e t + t + 2 + i))

private theorem previous_lt (e : ℕ ↪o ℕ) (r j : ℕ) : previous e r j < marker e r j := by
  cases j with
  | zero =>
    have h : 0 < clock e r := lt_of_lt_of_le (by decide : 0 < 1)
      ((clock_strict e).monotone (Nat.zero_le r))
    exact h.trans_le (e.strictMono.id_le _)
  | succ j => exact e.strictMono (by omega)

private theorem segment_bounds (e : ℕ ↪o ℕ) {r j t : ℕ} (hr : r ≤ t) (hj : j ≤ r)
    {z : ℕ} (hz : z ∈ segment e r j t) :
    z ∈ Set.range e ∧ middle e t ≤ z ∧ z < start e (t + 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have hb : i < marker e r j := lt_of_lt_of_le (List.mem_range.mp hi) (Nat.sub_le _ _)
  have hm : marker e r j ≤ middle e t := e.monotone (by
    have hk := (clock_strict e).monotone hr
    omega)
  refine ⟨Set.mem_range_self _, e.monotone (Nat.le_add_right ..), e.strictMono ?_⟩
  change clock e t + t + 2 + i < clock e t + t + 2 + e (clock e t + t + 2) + 1
  change marker e r j ≤ e (clock e t + t + 2) at hm
  omega

private def lookup (e : ℕ ↪o ℕ) (r : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | _, [], _ => []
  | j, t :: ts, z => if t = z then segment e r j t else lookup e r (j + 1) ts z

private theorem maps_eq {α β : Type*} {f g : α → β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x (List.mem_cons_self ..), List.cons.injEq, true_and]
    exact ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))

private theorem lookup_tail (e : ℕ ↪o ℕ) (r j t : ℕ) {ts : List ℕ} (ht : t ∉ ts) :
    ts.map (lookup e r j (t :: ts)) = ts.map (lookup e r (j + 1) ts) := by
  apply maps_eq
  intro x hx
  simp [lookup, show t ≠ x from fun h ↦ ht (h ▸ hx)]

private theorem lookup_mem (e : ℕ ↪o ℕ) (r j : ℕ) {ts : List ℕ} {t : ℕ} (ht : t ∈ ts) :
    ∃ k < ts.length, lookup e r j ts t = segment e r (j + k) t := by
  induction ts generalizing j with
  | nil => simp at ht
  | cons a as ih =>
    by_cases ha : a = t
    · subst t
      exact ⟨0, Nat.zero_lt_succ _, by simp [lookup]⟩
    · obtain ⟨k, hk, h⟩ := ih (j + 1) ((List.mem_cons.mp ht).resolve_left (Ne.symm ha))
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      simpa only [lookup, ite_eq_right ha, show j + (k + 1) = j + 1 + k by omega] using h

private def endsOf (i : ℕ) (parts : List (List ℕ)) := endsFrom i (parts.map List.length)

private theorem lookup_header (e : ℕ ↪o ℕ) (r j : ℕ) (ts : List ℕ) (hd : ts.Nodup)
    {z : ℕ} (hz : z ∈ endsOf (previous e r j) (ts.map (lookup e r j ts))) :
    ∃ k < ts.length, z = marker e r (j + k) := by
  induction ts generalizing j with
  | nil => simp [endsOf, endsFrom] at hz
  | cons a as ih =>
    have ha := List.nodup_cons.mp hd
    have he : previous e r j + (segment e r j a).length = marker e r j := by
      simp only [segment, List.length_map, List.length_range]
      have := previous_lt e r j
      omega
    have hat : lookup e r j (a :: as) a = segment e r j a := by simp [lookup]
    change z ∈ (previous e r j + (lookup e r j (a :: as) a).length) ::
      endsOf (previous e r j + (lookup e r j (a :: as) a).length)
        (as.map (lookup e r j (a :: as))) at hz
    rw [hat, lookup_tail e r j a ha.1, he] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨k, hk, h⟩ := ih (j + 1) ha.2 h
      exact ⟨k + 1, Nat.succ_lt_succ hk, by
        rwa [show j + (k + 1) = j + 1 + k by omega]⟩

private theorem ends_append (i : ℕ) (as bs : List (List ℕ)) :
    endsOf i (as ++ bs) = endsOf i as ++ endsOf (i + as.flatten.length) bs := by
  induction as generalizing i with
  | nil => simp [endsOf, endsFrom]
  | cons a as ih =>
    change (i + a.length) :: endsOf (i + a.length) (as ++ bs) =
      ((i + a.length) :: endsOf (i + a.length) as) ++ endsOf (i + (a :: as).flatten.length) bs
    rw [ih]
    simp [Nat.add_assoc]

private theorem end_mem (i : ℕ) (as : List (List ℕ)) (h : as ≠ []) :
    i + as.flatten.length ∈ endsOf i as := by
  induction as generalizing i with
  | nil => exact (h rfl).elim
  | cons a as ih =>
    cases as with
    | nil => simp [endsOf, endsFrom]
    | cons b bs =>
      change _ ∈ (i + a.length) :: endsOf (i + a.length) (b :: bs)
      apply List.mem_cons_of_mem
      simpa only [List.flatten_cons, List.length_append, Nat.add_assoc] using
        ih (i + a.length) (by simp)

private theorem coarse_ends (i : ℕ) (gs : List (List (List ℕ))) (hne : ∀ g ∈ gs, g ≠ [])
    {z : ℕ} (hz : z ∈ endsOf i (gs.map List.flatten)) : z ∈ endsOf i gs.flatten := by
  induction gs generalizing i with
  | nil => exact hz
  | cons g gs ih =>
    rw [List.flatten_cons, ends_append]
    rcases List.mem_cons.mp hz with rfl | h
    · exact List.mem_append_left _ (end_mem _ g (hne g (List.mem_cons_self ..)))
    · exact List.mem_append_right _ (ih _ (fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)) h)

private theorem ends_pairwise (i : ℕ) (bs : List (List ℕ)) (hn : ∀ b ∈ bs, b ≠ []) :
    (∀ z ∈ endsOf i bs, i < z) ∧ (endsOf i bs).Pairwise (· < ·) := by
  induction bs generalizing i with
  | nil => simp [endsOf, endsFrom]
  | cons b bs ih =>
    have hp : 0 < b.length := List.length_pos_iff.mpr (hn b (List.mem_cons_self ..))
    obtain ⟨hl, hs⟩ := ih (i + b.length) (fun x hx ↦ hn x (List.mem_cons_of_mem _ hx))
    have hlt : i < i + b.length := by omega
    refine ⟨?_, List.pairwise_cons.mpr ⟨hl, hs⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hlt
    · exact hlt.trans (hl _ hz)

private theorem start_mono (e : ℕ ↪o ℕ) : StrictMono (start e) := e.strictMono.comp (clock_strict e)

private theorem middle_mono (e : ℕ ↪o ℕ) : Monotone (middle e) := by
  intro i j h
  exact e.monotone (Nat.add_le_add_right (Nat.add_le_add ((clock_strict e).monotone h) h) _)

private theorem start_le_middle (e : ℕ ↪o ℕ) (t : ℕ) : start e t ≤ middle e t :=
  e.monotone (by omega)

private structure Chart (e : ℕ ↪o ℕ) (r : ℕ) (ts : List ℕ) where
  data : ℕ → List ℕ
  used : ∀ t ∈ ts, data t ≠ [] ∧ (data t).Pairwise (· < ·) ∧
    ∀ z ∈ data t, z ∈ Set.range e ∧ middle e t ≤ z ∧ z < start e (t + 1)
  header : ∀ z ∈ hdr (ts.map data),
    z ∈ Set.range e ∧ start e r ≤ z ∧ z < middle e r

private def pathChart (e : ℕ ↪o ℕ) (r : ℕ) (ts : List ℕ) (hs : ts.Pairwise (· < ·))
    (hn : ts.length ≤ r) (hr : ∀ t ∈ ts, r ≤ t) : Chart e r ts where
  data := lookup e r 0 ts
  used := by
    intro t ht
    obtain ⟨k, hk, he⟩ := lookup_mem e r 0 ht
    rw [he, Nat.zero_add]
    have hpos := previous_lt e r k
    refine ⟨?_, ?_, fun z hz ↦ segment_bounds e (hr t ht) (by omega) hz⟩
    · intro h
      have hl := congrArg List.length h
      simp only [segment, List.length_map, List.length_range, List.length_nil] at hl
      omega
    · apply List.pairwise_map.mpr
      exact List.pairwise_lt_range.imp (fun h ↦ e.strictMono (Nat.add_lt_add_left h _))
  header := by
    intro z hz
    obtain ⟨k, hk, he⟩ := lookup_header e r 0 ts hs.nodup hz
    rw [Nat.zero_add] at he
    subst z
    exact ⟨Set.mem_range_self _, e.monotone (Nat.le_add_right ..), e.strictMono (by omega)⟩

private def collect {α β : Type*} (f : α → List β) (as : List α) := (as.map f).flatten

private theorem collect_groups {α β : Type*} (f : α → List β) (gs : List (List α)) :
    (gs.map (collect f)).flatten = collect f gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [collect, ih, List.map_append, List.flatten_append] at *

private theorem map_groups {α β : Type*} (f : α → β) (gs : List (List α)) :
    (gs.map (List.map f)).flatten = gs.flatten.map f := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g.map f ++ (gs.map (List.map f)).flatten = (g ++ gs.flatten).map f
    rw [ih, List.map_append]

private theorem collected_end {α : Type*} (f : α → List ℕ) (gs : List (List α))
    (hn : ∀ g ∈ gs, g ≠ []) {z : ℕ} (hz : z ∈ hdr (gs.map (collect f))) :
    z ∈ hdr (gs.flatten.map f) := by
  have hg : ∀ g ∈ gs.map (List.map f), g ≠ [] := by
    intro g h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    simpa using hn _ ha
  have h := coarse_ends 0 (gs.map (List.map f)) hg (z := z) (by
    simpa [hdr, endsOf, collect, List.map_map, Function.comp_def] using hz)
  change z ∈ endsOf 0 (gs.flatten.map f)
  simpa only [map_groups] using h

private theorem collect_mem {α β : Type*} {f : α → List β} {ts : List α} {z : β} :
    z ∈ collect f ts ↔ ∃ t ∈ ts, z ∈ f t := by simp [collect]

private theorem collect_sorted {f : ℕ → List ℕ} {ts : List ℕ}
    (ht : ts.Pairwise (· < ·)) (hs : ∀ t ∈ ts, (f t).Pairwise (· < ·))
    (hsep : ∀ t ∈ ts, ∀ v ∈ ts, t < v → ∀ x ∈ f t, ∀ y ∈ f v, x < y) :
    (collect f ts).Pairwise (· < ·) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨hbefore, htail⟩ := List.pairwise_cons.mp ht
    apply List.pairwise_append.mpr
    refine ⟨hs t (List.mem_cons_self ..), ih htail (fun v hv ↦ hs v (List.mem_cons_of_mem _ hv))
      (fun v hv w hw ↦ hsep v (List.mem_cons_of_mem _ hv) w (List.mem_cons_of_mem _ hw)), ?_⟩
    intro x hx y hy
    obtain ⟨v, hv, hy⟩ := collect_mem.mp hy
    exact hsep t (List.mem_cons_self ..) v (List.mem_cons_of_mem _ hv) (hbefore v hv) x hx y hy

private theorem insert_sorted {a b ins : List ℕ} (h : (a ++ b).Pairwise (· < ·))
    (hi : ins.Pairwise (· < ·)) (hl : ∀ x ∈ a, ∀ y ∈ ins, x < y)
    (hr : ∀ x ∈ ins, ∀ y ∈ b, x < y) : (a ++ ins ++ b).Pairwise (· < ·) := by
  obtain ⟨ha, hb, hab⟩ := List.pairwise_append.mp h
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨ha, hi, hl⟩, hb, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hab _ hx
  · exact hr _ hx

private theorem sideHeader (e : ℕ ↪o ℕ) {a : ℕ} {ts : List ℕ} (P : Chart e a ts)
    (d : ℕ → List ℕ) (ds : ∀ t ∈ ts, d t = P.data t) (gs : List (List ℕ))
    (he : gs.flatten = ts) (hn : ∀ g ∈ gs, g ≠ []) {z : ℕ} (hz : z ∈ hdr (gs.map (collect d))) :
    z ∈ Set.range e ∧ start e a ≤ z ∧ z < middle e a := by
  have h := collected_end d gs hn hz
  rw [he, maps_eq ds] at h
  exact P.header z h

private theorem head_lower {a : ℕ} {xs : List ℕ} (h : (a :: xs).Pairwise (· < ·)) :
    ∀ t ∈ a :: xs, a ≤ t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact le_rfl
  · exact ((List.pairwise_cons.mp h).1 _ ht).le

-- Coalescing adjacent chunks retains a subsequence of each header. Insert the right
-- header between the initial left run and the first right coordinate to recover the code.
private theorem braid_value (e : ℕ ↪o ℕ) (col : List ℕ → List ℕ → Bool)
    {a b : ℕ} {p q : List ℕ} {rs : List (List ℕ)} (P : Chart e a (a :: p))
    (Q : Chart e b (b :: q)) (h : Braid (a :: p) (b :: q) rs) (hab : a < b)
    (dis : ∀ t ∈ b :: q, t ∉ a :: p) (cut : rs.length < clock e a) {c : Bool}
    (hc : Stable (formQuery col rs.length) (e '' Set.Ioi rs.length) c) :
    col (collect P.data (a :: p)) (collect Q.data (b :: q)) = c := by
  classical
  let d (t : ℕ) := if t ∈ a :: p then P.data t else Q.data t
  have dx : ∀ t ∈ a :: p, d t = P.data t := fun t ht ↦ ite_eq_left ht
  have dy : ∀ t ∈ b :: q, d t = Q.data t := fun t ht ↦ ite_eq_right (dis t ht)
  have spec (t : ℕ) (ht : t ∈ rs.flatten) : d t ≠ [] ∧ (d t).Pairwise (· < ·) ∧
      ∀ z ∈ d t, z ∈ Set.range e ∧ middle e t ≤ z ∧ z < start e (t + 1) := by
    rcases mem_sides rs ht with hx | hy
    · rw [h.left_eq] at hx
      rw [dx t hx]
      exact P.used _ hx
    · rw [h.right_eq] at hy
      rw [dy t hy]
      exact Q.used _ hy
  let w := rs.map (collect d)
  have hxl : (leftRuns w).flatten = collect P.data (a :: p) := by
    rw [show leftRuns w = (leftRuns rs).map (collect d) from leftRuns_map ..,
      collect_groups, h.left_eq]
    exact congrArg List.flatten (maps_eq dx)
  have hyl : (rightRuns w).flatten = collect Q.data (b :: q) := by
    rw [show rightRuns w = (rightRuns rs).map (collect d) from rightRuns_map ..,
      collect_groups, h.right_eq]
    exact congrArg List.flatten (maps_eq dy)
  have hch {z} (hz : z ∈ hdr (leftRuns w)) := sideHeader e P d dx (leftRuns rs) h.left_eq
    (fun g hg ↦ h.nonempty _ (leftRuns_mem _ hg)) ((leftRuns_map ..) ▸ hz)
  have hdh {z} (hz : z ∈ hdr (rightRuns w)) := sideHeader e Q d dy (rightRuns rs) h.right_eq
    (fun g hg ↦ h.nonempty _ (List.mem_of_mem_tail (leftRuns_mem _ hg))) ((rightRuns_map ..) ▸ hz)
  have hn {g} (hg : g ∈ rs) : collect d g ≠ [] := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (h.nonempty _ hg)
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (spec _ (List.mem_flatten.mpr ⟨g, hg, ht⟩)).1
    exact fun he ↦ by simpa [he] using (collect_mem.mpr ⟨t, ht, hz⟩ : z ∈ collect d g)
  have hwne {g} (hg : g ∈ w) : g ≠ [] := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    exact hn ht
  have hcs := (ends_pairwise 0 (leftRuns w) (fun _ ht ↦ hwne (leftRuns_mem _ ht))).2
  have hds := (ends_pairwise 0 (rightRuns w)
    (fun _ ht ↦ hwne (List.mem_of_mem_tail (leftRuns_mem _ ht)))).2
  have hsort : w.flatten.Pairwise (· < ·) := by
    rw [show w.flatten = collect d rs.flatten from collect_groups ..]
    apply collect_sorted h.increasing (fun t ht ↦ (spec _ ht).2.1)
    intro t ht v hv htv x hx y hy
    exact ((spec _ ht).2.2 _ hx).2.2.trans_le
      (((start_mono e).monotone (Nat.succ_le_of_lt htv)).trans
      ((start_le_middle e v).trans ((spec _ hv).2.2 _ hy).2.1))
  cases rs with
  | nil => have he := h.left_eq; simp [leftRuns] at he
  | cons u rs =>
    cases rs with
    | nil => have he := h.right_eq; simp [rightRuns, leftRuns] at he
    | cons v rs =>
      cases u with
      | nil => exact False.elim (h.nonempty _ (List.mem_cons_self ..) rfl)
      | cons a' us =>
        cases v with
        | nil => exact False.elim (h.nonempty _ (by simp) rfl)
        | cons b' vs =>
          have haa : a' = a := congrArg (List.headD · 0) h.left_eq
          have hbb : b' = b := by
            have he := h.right_eq
            rw [rightRuns, List.tail_cons, leftRuns_cons, List.flatten_cons] at he
            exact congrArg (List.headD · 0) he
          subst a' b'
          let u := a :: us
          let tail := (b :: vs) :: rs
          let x₀ := collect d u
          let more := tail.map (collect d)
          have htime : (u ++ tail.flatten).Pairwise (· < ·) := h.increasing
          obtain ⟨_, hbt, before⟩ := List.pairwise_append.mp htime
          have ba (t) (ht : t ∈ u) : t < b := before _ ht _ (List.mem_cons_self ..)
          have bb (t) (ht : t ∈ tail.flatten) : b ≤ t := head_lower hbt _ ht
          have above (z) (hz : z ∈ more.flatten) : z ∈ Set.range e ∧ middle e b ≤ z := by
            rw [show more.flatten = collect d tail.flatten from collect_groups ..] at hz
            obtain ⟨t, ht, hz⟩ := collect_mem.mp hz
            have hspec := (spec t (List.mem_append_right u ht)).2.2 z hz
            exact ⟨hspec.1, ((middle_mono e) (bb _ ht)).trans hspec.2.1⟩
          have early (z) (hz : z ∈ x₀) :
              z ∈ Set.range e ∧ middle e a ≤ z ∧ z < start e b := by
            obtain ⟨t, ht, hz⟩ := collect_mem.mp hz
            have hspec := (spec t (List.mem_append_left _ ht)).2.2 z hz
            exact ⟨hspec.1, ((middle_mono e) (head_lower htime _ (List.mem_append_left _ ht))).trans
              hspec.2.1, hspec.2.2.trans_le ((start_mono e).monotone (ba _ ht))⟩
          have hab' : middle e a < start e b := by
            apply lt_of_lt_of_le (b := start e (a + 1)) _ ((start_mono e).monotone hab)
            exact e.strictMono (by change _ < _ + _ + 1; omega)
          have interior : (x₀ ++ hdr (rightRuns w) ++ more.flatten).Pairwise (· < ·) :=
            insert_sorted hsort hds (fun _ hx _ hy ↦ (early _ hx).2.2.trans_le (hdh hy).2.1)
              (fun _ hx _ hy ↦ (hdh hx).2.2.trans_le (above _ hy).2)
          have hxall (z) (hz : z ∈ x₀ ++ hdr (rightRuns w) ++ more.flatten) :
              z ∈ Set.range e ∧ middle e a ≤ z := by
            rcases List.mem_append.mp hz with hz | hz
            · rcases List.mem_append.mp hz with hz | hz
              · exact ⟨(early _ hz).1, (early _ hz).2.1⟩
              · exact ⟨(hdh hz).1, hab'.le.trans (hdh hz).2.1⟩
            · exact ⟨(above _ hz).1, ((middle_mono e) hab.le).trans (above _ hz).2⟩
          have hpack : pack x₀ more = hdr (leftRuns w) ++
              (x₀ ++ hdr (rightRuns w) ++ more.flatten) := by simp [pack, List.append_assoc]; rfl
          have hsorted : (pack x₀ more).Pairwise (· < ·) := by
            rw [hpack, List.pairwise_append]
            exact ⟨hcs, interior, fun _ hx _ hy ↦ (hch hx).2.2.trans_le (hxall _ hy).2⟩
          have hm (z) (hz : z ∈ pack x₀ more) : z ∈ e '' Set.Ioi (u :: tail).length := by
            rw [hpack] at hz
            have hz' : z ∈ Set.range e ∧ start e a ≤ z := by
              rcases List.mem_append.mp hz with hz | hz
              · exact ⟨(hch hz).1, (hch hz).2.1⟩
              · exact ⟨(hxall _ hz).1, (start_le_middle e a).trans (hxall _ hz).2⟩
            obtain ⟨i, rfl⟩ := hz'.1
            exact ⟨i, cut.trans_le (e.le_iff_le.mp hz'.2), rfl⟩
          rw [← hxl, ← hyl]
          apply hc (pack x₀ more) _ _ hsorted hm
          have hh := answers_form col x₀ more
          have hsize : (x₀ :: more).length = (u :: tail).length := by
            simp only [List.length_cons, more, List.length_map]
          rw [hsize] at hh
          exact hh

private theorem left_sublist {α : Type*} (as : List α) : (leftRuns as).Sublist as := by
  induction as using leftRuns.induct with
  | case1 => exact .refl _
  | case2 => exact .refl _
  | case3 a b as ih => exact (ih.cons b).cons_cons a

private theorem flatten_sub {α : Type*} {as bs : List (List α)} (h : as.Sublist bs) :
    as.flatten.Sublist bs.flatten := by
  induction h with
  | slnil => exact .refl _
  | cons l h ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons l h ih => exact ih.append_left l

private theorem braid_left_sorted {p q rs} (h : Braid p q rs) : p.Pairwise (· < ·) :=
  h.left_eq ▸ h.increasing.sublist (flatten_sub (left_sublist rs))

private theorem braid_right_sorted {p q rs} (h : Braid p q rs) : q.Pairwise (· < ·) :=
  h.right_eq ▸ h.increasing.sublist (flatten_sub ((left_sublist rs.tail).trans rs.tail_sublist))

private theorem sides_perm {α : Type*} (rs : List (List α)) :
    rs.flatten.Perm ((leftRuns rs).flatten ++ (rightRuns rs).flatten) := by
  induction rs with
  | nil => exact .refl _
  | cons g gs ih =>
    rw [leftRuns_cons, List.flatten_cons, List.flatten_cons, List.append_assoc]
    exact (ih.trans List.perm_append_comm).append_left g

private theorem braid_dis {p q rs} (h : Braid p q rs) {x : ℕ} (hx : x ∈ q) : x ∉ p := by
  have hh := (sides_perm rs).nodup_iff.mp h.increasing.nodup
  rw [h.left_eq, h.right_eq] at hh
  intro hp
  have hd := (List.nodup_append.mp hh).2.2
  exact hd x hp x hx rfl

private theorem prepend_pair {p q rs} (h : Braid p q rs) {a b : ℕ} (hab : a < b)
    (ha : ∀ z ∈ p ++ q, b < z) : Braid (a :: p) (b :: q) ([a] :: [b] :: rs) := by
  have low (z) (hz : z ∈ rs.flatten) : b < z := by
    rcases mem_sides rs hz with hz | hz
    · exact ha _ (List.mem_append_left _ (h.left_eq ▸ hz))
    · exact ha _ (List.mem_append_right _ (h.right_eq ▸ hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [leftRuns, List.flatten_cons, List.singleton_append, List.cons.injEq, true_and]
      using congrArg (a :: ·) h.left_eq
  · rw [show rightRuns ([a] :: [b] :: rs) = [b] :: rightRuns rs from leftRuns_cons [b] rs,
      List.flatten_cons, h.right_eq]
    rfl
  · simpa using h.nonempty
  · change (a :: b :: rs.flatten).Pairwise (· < ·)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨hab, fun _ hz ↦ hab.trans (low _ hz)⟩, low, h.increasing⟩

-- The two base schedules are X₀⋯Xₘ₋₁ and X₀⋯Xₘ₋₁Xₘ₋₁⋯X₀. Prepending X₀⋯Xₘ₋₁ adds two
-- alternating runs in every two-letter projection, so these realize every form length ≥ 2.
private theorem schedule (m : ℕ) : ∀ k t : ℕ, ∃ P : ℕ → List ℕ,
    (∀ i < m, (∀ x ∈ P i, t + m ≤ x) ∧ (P i).length < k + 2) ∧
    ∀ i j, i < j → j < m →
      ∃ rs, Braid ((t + i) :: P i) ((t + j) :: P j) rs ∧ rs.length = k + 2
  | 0, t => ⟨fun _ ↦ [], by simp, fun i j hij _ ↦
      ⟨[[t + i], [t + j]], by constructor <;> simp [leftRuns, rightRuns, hij], rfl⟩⟩
  | 1, t => ⟨fun i ↦ [t + 2 * m - i], by simp; omega, fun i j hij hj ↦
      ⟨[[t + i], [t + j, t + 2 * m - j], [t + 2 * m - i]],
        by constructor <;> simp [leftRuns, rightRuns]; omega, rfl⟩⟩
  | k + 2, t => by
    obtain ⟨P, hP, hB⟩ := schedule m k (t + m)
    have low (i : ℕ) (hi : i < m) : ∀ x ∈ (t + m + i) :: P i, t + m ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := (hP i hi).1 x hx
        omega
    refine ⟨fun i ↦ (t + m + i) :: P i, fun i hi ↦ ⟨low i hi, ?_⟩, fun i j hij hj ↦ ?_⟩
    · have := (hP i hi).2
      simp only [List.length_cons]
      omega
    · obtain ⟨rs, h, hl⟩ := hB i j hij hj
      refine ⟨[t + i] :: [t + j] :: rs, prepend_pair h (by omega) (fun z hz ↦ ?_), by simp [hl]⟩
      rcases List.mem_append.mp hz with hz | hz
      · have := low i (hij.trans hj) z hz
        omega
      · have := low j hj z hz
        omega

private def word (e : ℕ ↪o ℕ) (r : ℕ) (ts : List ℕ) := collect (lookup e r 0 ts) ts

private theorem eval_path (e : ℕ ↪o ℕ) (col : List ℕ → List ℕ → Bool) (c : ℕ → Bool)
    (hc : ∀ k, Stable (formQuery col k) (e '' Set.Ioi k) (c k)) {a b p q rs}
    (h : Braid (a :: p) (b :: q) rs) (hab : a < b) (cut : rs.length < a)
    (hp : (a :: p).length ≤ a) (hq : (b :: q).length ≤ b) :
    col (word e a (a :: p)) (word e b (b :: q)) = c rs.length := by
  have hx := braid_left_sorted h
  have hy := braid_right_sorted h
  apply braid_value e col (pathChart e a (a :: p) hx hp (head_lower hx))
    (pathChart e b (b :: q) hy hq (head_lower hy)) h hab (fun _ ↦ braid_dis h)
    (cut.trans_le ((clock_strict e).id_le _)) (hc _)

private theorem not_cliqueFree_of_family {V : Type*} (G : SimpleGraph V) {m : ℕ} (f : Fin m → V)
    (h : ∀ i j, i < j → G.Adj (f i) (f j)) : ¬ G.CliqueFree m :=
  let g : SimpleGraph.completeGraph (Fin m) →g G := ⟨f, fun {i j} hij ↦
    (lt_or_gt_of_ne hij).elim (h i j) (fun h' ↦ (h j i h').symm)⟩
  SimpleGraph.IsContained.not_cliqueFree ⟨⟨g, SimpleGraph.Hom.injective_of_top_hom g⟩⟩

private theorem cliqueFree_comap {V W : Type*} (G : SimpleGraph W) (f : V → W) {m : ℕ}
    (hG : G.CliqueFree m) : (G.comap f).CliqueFree m := by
  by_contra h
  obtain ⟨g⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained m).mp h
  exact not_cliqueFree_of_family G (f ∘ g) (fun _ _ hij ↦ g.toHom.map_adj hij.ne) hG

private theorem different_paths (G : SimpleGraph (List ℕ)) {m : ℕ} (hG : G.CliqueFree m) :
    ∃ e : ℕ ↪o ℕ, ∀ a b p q, a < b → (a :: p).Pairwise (· < ·) →
      (b :: q).Pairwise (· < ·) → (∀ t ∈ a :: p, t ∉ b :: q) →
      2 * (a :: p).length < a → (b :: q).length ≤ b →
      ¬ G.Adj (word e a (a :: p)) (word e b (b :: q)) := by
  classical
  let col (x y : List ℕ) := decide (G.Adj x y)
  obtain ⟨e, he⟩ := stabilize_family (formQuery col)
  choose c hc using he
  have red (k : ℕ) : c (k+2) = false := by
    by_contra hne
    obtain ⟨P, hP, hB⟩ := schedule m k (k + 3)
    refine not_cliqueFree_of_family G
      (fun i : Fin m ↦ word e (k + 3 + i) ((k + 3 + i) :: P i)) (fun i j hij ↦ ?_) hG
    obtain ⟨rs, h, hl⟩ := hB i j hij j.isLt
    have hi := (hP i i.isLt).2
    have hj := (hP j j.isLt).2
    have hh := eval_path e col c hc h (by omega) (by omega)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    rw [hl, Bool.eq_true_of_not_eq_false hne] at hh
    exact of_decide_eq_true hh
  refine ⟨e, fun a b p q hab hp hq hd ca cb ↦ ?_⟩
  obtain ⟨rs, h⟩ := make_braid a p (b :: q) hp hq
    (fun z hz ↦ hab.trans_le (head_lower hq z hz)) hd
  have hh := eval_path e col c hc h hab ((braid_length h).trans_lt ca) (by omega) cb
  have hpos : 2 ≤ rs.length := by
    cases rs with
    | nil => have he := h.left_eq; simp [leftRuns] at he
    | cons v rs =>
      cases rs with
      | nil => have he := h.right_eq; simp [rightRuns, leftRuns] at he
      | cons w ws => simp
  have hc' : c rs.length = false := by simpa [Nat.sub_add_cancel hpos] using red (rs.length-2)
  rw [hc'] at hh
  exact of_decide_eq_false hh

private abbrev Grid : ℕ → Type
  | 0 => PUnit.{1}
  | n + 1 => ℕ ×ₗ Grid n

private instance gridOrder (n : ℕ) : LinearOrder (Grid n) :=
  Nat.rec (motive := fun n ↦ LinearOrder (Grid n)) (inferInstanceAs (LinearOrder PUnit.{1}))
    (fun n ih ↦ letI := ih; inferInstanceAs (LinearOrder (ℕ ×ₗ Grid n))) n

private instance gridWF (n : ℕ) : WellFoundedLT (Grid n) :=
  Nat.rec (motive := fun n ↦ WellFoundedLT (Grid n)) (inferInstanceAs (WellFoundedLT PUnit.{1}))
    (fun n ih ↦ letI := ih; inferInstanceAs (WellFoundedLT (ℕ ×ₗ Grid n))) n

private instance gridCountable (n : ℕ) : Countable (Grid n) :=
  Nat.rec (motive := fun n ↦ Countable (Grid n)) (inferInstanceAs (Countable PUnit.{1}))
    (fun n ih ↦ letI := ih; inferInstanceAs (Countable (ℕ × Grid n))) n

private def gridZero : (n : ℕ) → Grid n
  | 0 => PUnit.unit
  | n + 1 => toLex (0, gridZero n)

private theorem grid_type (n : ℕ) : typeLT (Grid n) = ω ^ (n : Ordinal) := by
  induction n with
  | zero => simp [Grid]
  | succ n ih =>
    change typeLT (ℕ ×ₗ Grid n) = ω ^ ((n + 1 : ℕ) : Ordinal)
    rw [type_lt_prod_lex, type_nat_lt, ih, Nat.cast_add, Nat.cast_one, opow_add_one]

private theorem grid_mono (n : ℕ) {ι : Type*} [Finite ι] (f : Grid n → ι) :
    ∃ e : Grid n ↪o Grid n, ∃ c, ∀ x, f (e x) = c := by
  classical
  induction n with
  | zero => exact ⟨(OrderIso.refl _).toOrderEmbedding, f PUnit.unit, fun x ↦ by cases x; rfl⟩
  | succ n ih =>
    have part (i : ℕ) := ih (fun x ↦ f (toLex (i, x)))
    choose g c hc using part
    obtain ⟨v, h⟩ := Finite.exists_infinite_fiber c
    let A := c ⁻¹' {v}
    have hA : A.Infinite := Set.infinite_coe_iff.mp h
    let k := Nat.nth A.Mem
    have hk : StrictMono k := Nat.nth_strictMono hA
    let emb (p : Grid (n + 1)) : Grid (n + 1) :=
      toLex (k (ofLex p).1, g (k (ofLex p).1) (ofLex p).2)
    have hm : StrictMono emb := by
      intro x y hxy
      rcases Prod.Lex.lt_iff.mp hxy with h | ⟨h, h'⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hk h))
      · apply Prod.Lex.toLex_lt_toLex.mpr
        right
        refine ⟨congrArg k h, ?_⟩
        rw [h]
        exact (g _).strictMono h'
    refine ⟨OrderEmbedding.ofStrictMono emb hm, v, fun x ↦ ?_⟩
    exact (hc _ _).trans (Nat.nth_mem_of_infinite hA _)

private theorem transversal {ι κ V : Type*} [Countable ι] [Nonempty ι]
    (G : SimpleGraph V) (F : ι → κ → V)
    (avail : ∀ i (s : Finset V), ∃ j, ∀ x ∈ s, ¬ G.Adj x (F i j)) :
    ∃ g : ι → κ, ∀ i j, i ≠ j → ¬ G.Adj (F i (g i)) (F j (g j)) := by
  classical
  let _ := Encodable.ofCountable ι
  let enumerate : ℕ → ι := Function.invFun Encodable.encode
  have hen (x : ι) : enumerate (Encodable.encode x) = x :=
    Function.leftInverse_invFun Encodable.encode_injective x
  choose choosePoint hpoint using avail
  let hist : ℕ → Finset V := Nat.rec ∅ fun i s ↦
    insert (F (enumerate i) (choosePoint (enumerate i) s)) s
  let val (i : ℕ) := F (enumerate i) (choosePoint (enumerate i) (hist i))
  have hh : Monotone hist := monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert ..
  have safe {i j : ℕ} (hij : i < j) : ¬ G.Adj (val i) (val j) := by
    apply hpoint (enumerate j) (hist j) (val i)
    apply hh (Nat.succ_le_of_lt hij)
    exact Finset.mem_insert_self ..
  let g (i : ι) := choosePoint i (hist (Encodable.encode i))
  have he (i : ι) : F i (g i) = val (Encodable.encode i) := by simp [g, val, hen]
  refine ⟨g, fun i j hij ↦ ?_⟩
  rw [he, he]
  rcases lt_or_gt_of_ne (fun h ↦ hij (Encodable.encode_injective h)) with hl | hl
  · exact safe hl
  · exact fun h ↦ safe hl h.symm

-- Read a pair of addresses as one longer address, compared lexicographically.
private def join (k : ℕ) : (n : ℕ) → Grid n → Grid k → Grid (k + n)
  | 0, _, y => y
  | n + 1, x, y => toLex ((ofLex x).1, join k n (ofLex x).2 y)

private theorem join_lt_left (k n : ℕ) {x x' : Grid n} (h : x < x') (y y' : Grid k) :
    join k n x y < join k n x' y' := by
  induction n with
  | zero => exact False.elim (lt_irrefl _ ((Subsingleton.elim x x') ▸ h))
  | succ n ih =>
    rcases Prod.Lex.lt_iff.mp h with hl | ⟨he, hl⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he, ih hl⟩)

private theorem join_lt_right (k n : ℕ) (x : Grid n) {y y' : Grid k} (h : y < y') :
    join k n x y < join k n x y' := by
  induction n with
  | zero => exact h
  | succ n ih => exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ih _⟩)

-- Thin within a single block of finite rank. If no neighborhood is large in a fiber,
-- any finite set of old vertices can be avoided there by monochromatic thinning.
private theorem red_block (n m : ℕ) (G : SimpleGraph (Grid (n * m)))
    (hG : G.CliqueFree (m + 1)) : ∃ f : Grid n ↪o Grid (n * m), ∀ x y, ¬ G.Adj (f x) (f y) := by
  classical
  induction m with
  | zero => exact ((SimpleGraph.cliqueFree_one.mp hG).false (gridZero _)).elim
  | succ m ih =>
    let hall (i : Grid n) (j : Grid (n * m)) : Grid (n * (m + 1)) := join (n * m) n i j
    by_cases h : ∃ (z : Grid (n * (m + 1))) (i : Grid n) (g : Grid (n * m) ↪o Grid (n * m)),
        ∀ j, G.Adj z (hall i (g j))
    · obtain ⟨z, i, g, h⟩ := h
      let emb : Grid (n * m) ↪o Grid (n * (m + 1)) := OrderEmbedding.ofStrictMono
        (fun j ↦ hall i (g j)) (fun _ _ hlt ↦ join_lt_right _ _ _ (g.strictMono hlt))
      obtain ⟨f, hf⟩ := ih (G.comap emb) fun s hs ↦ hG _
        (((hs.map (f := emb.toEmbedding)).mono (SimpleGraph.map_comap_le _ _)).insert (a := z)
          (by
            intro b hb
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
            exact h j))
      exact ⟨f.trans emb, hf⟩
    · have avail (i : Grid n) (s : Finset (Grid (n * (m + 1)))) :
          ∃ j, ∀ z ∈ s, ¬ G.Adj z (hall i j) := by
        by_contra! hbad
        choose z hz hb using hbad
        obtain ⟨g, c, hc⟩ := grid_mono (n * m) (fun j ↦ (⟨z j, hz j⟩ : ↥s))
        exact h ⟨c.val, i, g, fun j ↦ by
          have hh : z (g j) = c.val := congrArg Subtype.val (hc j)
          rw [← hh]
          exact hb _⟩
      let _ : Nonempty (Grid n) := ⟨gridZero n⟩
      obtain ⟨g, hg⟩ := transversal G hall avail
      refine ⟨OrderEmbedding.ofStrictMono (fun i ↦ hall i (g i))
        (fun _ _ hlt ↦ join_lt_left _ _ hlt _ _), fun x y ↦ ?_⟩
      by_cases e : x = y
      · subst y
        exact G.loopless.irrefl _
      · exact hg x y e

private abbrev Vert := (ω ^ ω : Ordinal.{u}).ToType

private theorem type_le_embedding {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] [WellFoundedLT B] (f : A ↪o B) : typeLT A ≤ typeLT B := by
  let g : ((· < ·) : A → A → Prop) ↪r ((· < ·) : B → B → Prop) :=
    ⟨f.toEmbedding, f.lt_iff_lt⟩
  exact g.ordinal_type_le

private theorem grid_sup_bound {o : Ordinal.{u}} (h : ∀ n : ℕ, ω ^ (n : Ordinal) ≤ o) :
    ω ^ ω ≤ o := by
  have hh : ∀ i : Set.Iio (ω : Ordinal.{u}), ω ^ i.val ≤ o := by
    intro i
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.property
    simpa only [hn] using h n
  exact (Ordinal.opow_le_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).2
    (fun b hb ↦ hh ⟨b, hb⟩)

private inductive Ahead : List ℕ → List ℕ → Prop where
  | head {a b : ℕ} {xs ys : List ℕ} (h : a < b) : Ahead (a :: xs) (b :: ys)
  | next (a : ℕ) {xs ys : List ℕ} (h : Ahead xs ys) : Ahead (a :: xs) (a :: ys)

private theorem ahead_prefix (p : List ℕ) {x y} (h : Ahead x y) : Ahead (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .next a ih

private def address : (n : ℕ) → Grid n → List ℕ
  | 0, _ => []
  | n+1, x => (ofLex x).1 :: address n (ofLex x).2

private theorem address_length (n : ℕ) (x : Grid n) : (address n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [address, ih]

private theorem address_lt (n : ℕ) {x y : Grid n} (h : x < y) :
    Ahead (address n x) (address n y) := by
  induction n with
  | zero => exact False.elim (lt_irrefl _ ((Subsingleton.elim x y) ▸ h))
  | succ n ih =>
    rcases Prod.Lex.lt_iff.mp h with hl | ⟨he, hl⟩
    · exact .head hl
    · simp only [address, he]
      exact .next _ (ih hl)

-- Use a different pairing-function fiber for each grid. Along one path the second
-- index increases; the first differing child determines the lexicographic comparison.
private def district (n k : ℕ) := Nat.pair n (4*n + 8 + k)

private theorem district_eq (n k : ℕ) : district n k = (4*n + 8 + k)*(4*n + 8 + k)+n := by
  simp [district, Nat.pair, show n < 4*n+8+k by omega]

private theorem district_mono (n : ℕ) : StrictMono (district n) := by
  intro k l h
  rw [district_eq, district_eq]
  exact Nat.add_lt_add_right (Nat.mul_self_lt_mul_self (Nat.add_lt_add_left h _)) _

private theorem level_lt {n m : ℕ} (hn : n < m) : district n 0 < district m 0 := by
  rw [district_eq, district_eq]
  exact Nat.add_lt_add (Nat.mul_self_lt_mul_self (by omega)) hn

private theorem level_size (n : ℕ) : 2*(n+1) < district n 0 := by
  rw [district_eq]
  have h := Nat.le_mul_of_pos_left (4*n+8+0) (by omega : 0 < 4*n+8+0)
  omega

private theorem district_disjoint {i j k l : ℕ} (h : i ≠ j) : district i k ≠ district j l := by
  intro he
  have hh := congrArg Nat.unpair he
  simp [district, h] at hh

private def times (n : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, a :: as => district n (k+a+1) :: times n (k+a+1) as

private theorem time_length (n k : ℕ) (xs : List ℕ) : (times n k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => simp [times, ih]

private theorem time_mem (n k : ℕ) (xs : List ℕ) {t} (ht : t ∈ times n k xs) :
    ∃ l, k < l ∧ t = district n l := by
  induction xs generalizing k with
  | nil => simp [times] at ht
  | cons a xs ih =>
    rcases List.mem_cons.mp ht with h | h
    · exact ⟨_, by omega, h⟩
    · obtain ⟨l, hl, he⟩ := ih _ h
      exact ⟨l, by omega, he⟩

private theorem times_sorted (n k : ℕ) (xs : List ℕ) :
    (district n k :: times n k xs).Pairwise (· < ·) := by
  induction xs generalizing k with
  | nil => simp [times]
  | cons a xs ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (k+a+1)⟩
    intro z hz
    obtain ⟨l, hl, rfl⟩ := time_mem n k (a :: xs) hz
    exact district_mono n hl

private def emitPath (e : ℕ ↪o ℕ) (r : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, t :: ts => segment e r j t ++ emitPath e r (j+1) ts

private theorem word_eq_emit (e : ℕ ↪o ℕ) (r j : ℕ) (ts : List ℕ) (ht : ts.Nodup) :
    collect (lookup e r j ts) ts = emitPath e r j ts := by
  induction ts generalizing j with
  | nil => rfl
  | cons a ts ih =>
    have h := List.nodup_cons.mp ht
    have hat : lookup e r j (a :: ts) a = segment e r j a := by simp [lookup]
    change lookup e r j (a :: ts) a ++ (ts.map (lookup e r j (a :: ts))).flatten =
      segment e r j a ++ emitPath e r (j+1) ts
    rw [hat, lookup_tail e r j a h.1]
    exact congrArg (segment e r j a ++ ·) (ih (j+1) h.2)

private theorem emit_length (e : ℕ ↪o ℕ) (r j : ℕ) (ts : List ℕ) :
    (emitPath e r j ts).length + previous e r j = previous e r (j+ts.length) := by
  induction ts generalizing j with
  | nil => simp [emitPath]
  | cons a ts ih =>
    have ht := ih (j+1)
    have hlt := previous_lt e r j
    change _ + marker e r j = _ at ht
    simp only [emitPath, List.length_append, segment, List.length_map, List.length_range,
      List.length_cons]
    rw [show j + (ts.length + 1) = j+1+ts.length by omega]
    omega

private theorem emit_ahead (e : ℕ ↪o ℕ) (n r j k : ℕ) {xs ys : List ℕ} (h : Ahead xs ys)
    (hr : r ≤ district n k) (hb : j + xs.length ≤ r) :
    Ahead (emitPath e r j (times n k xs)) (emitPath e r j (times n k ys)) := by
  induction h generalizing j k with
  | @head a b xs ys hab =>
    let t := district n (k+a+1)
    let v := district n (k+b+1)
    have ht : r ≤ t := hr.trans ((district_mono n).monotone (by omega))
    have htv : t < v := district_mono n (by omega)
    have hj : j ≤ r := by omega
    have nonempty (w : ℕ) : segment e r j w ≠ [] := by
      intro hh
      have hl := congrArg List.length hh
      simp only [segment, List.length_map, List.length_range, List.length_nil] at hl
      have := previous_lt e r j
      omega
    obtain ⟨x, us, hx⟩ := List.exists_cons_of_ne_nil (nonempty t)
    obtain ⟨y, vs, hy⟩ := List.exists_cons_of_ne_nil (nonempty v)
    have xx := segment_bounds e ht hj (z := x) (hx ▸ List.mem_cons_self ..)
    have yy := segment_bounds e (ht.trans htv.le) hj (z := y) (hy ▸ List.mem_cons_self ..)
    change Ahead (segment e r j t ++ _) (segment e r j v ++ _)
    rw [hx,hy]
    exact .head (xx.2.2.trans_le (((start_mono e).monotone htv).trans
      ((start_le_middle e v).trans yy.2.1)))
  | next a h ih =>
    apply ahead_prefix
    apply ih (j+1) (k+a+1) (hr.trans ((district_mono n).monotone (by omega)))
    simp only [List.length_cons] at hb
    omega

-- On a fixed-length word, the coordinates are the coefficients of an ordinal in base ω.
private noncomputable def rankWord : List ℕ → Ordinal.{u}
  | [] => 0
  | a :: as => ω ^ (as.length : Ordinal) * a + rankWord as

private theorem rank_bound (xs : List ℕ) : rankWord.{u} xs < ω ^ (xs.length : Ordinal) := by
  induction xs with
  | nil => simp [rankWord]
  | cons a as ih =>
    let w : Ordinal.{u} := ω ^ (as.length : Ordinal)
    calc
      rankWord (a :: as) < w*a + w := add_lt_add_right ih _
      _ = w * ((a : Ordinal) + 1) := by rw [mul_add, mul_one]
      _ ≤ w * ω := by
        apply mul_le_mul_right
        simp
      _ = _ := by simp [w, opow_add_one]

private theorem rank_ahead {xs ys : List ℕ} (h : Ahead xs ys) (hl : xs.length = ys.length) :
    rankWord.{u} xs < rankWord ys := by
  induction h with
  | @head a b xs ys hab =>
    have he : xs.length = ys.length := Nat.succ.inj hl
    let w : Ordinal.{u} := ω ^ (ys.length : Ordinal)
    calc
      rankWord (a :: xs) < w*a + w := by
        simpa only [rankWord, w, ← he] using add_lt_add_right (rank_bound.{u} xs) (ω ^
          (xs.length : Ordinal) * a)
      _ = w * ((a : Ordinal) + 1) := by rw [mul_add, mul_one]
      _ ≤ w * b := by
        apply mul_le_mul_right
        exact_mod_cast hab
      _ ≤ rankWord (b :: ys) := le_add_right le_rfl
  | @next a xs ys h ih =>
    have he := Nat.succ.inj hl
    simp only [rankWord, he]
    exact add_lt_add_right (ih he) _

private noncomputable def vertex (xs : List ℕ) : Vert.{u} :=
  Ordinal.ToType.mk ⟨rankWord xs, (rank_bound xs).trans_le
    (Ordinal.opow_le_opow_right omega0_pos (Ordinal.omega0_le.mp le_rfl _))⟩

private noncomputable def pathEmbedding (e : ℕ ↪o ℕ) (n : ℕ) : Grid n ↪o Vert.{u} :=
  OrderEmbedding.ofStrictMono (fun x ↦ vertex (word e (district n 0)
    (district n 0 :: times n 0 (address n x)))) (by
    intro x y hxy
    apply Ordinal.ToType.mk.strictMono
    apply rank_ahead
    · unfold word
      rw [word_eq_emit _ _ _ _ (times_sorted ..).nodup,
        word_eq_emit _ _ _ _ (times_sorted ..).nodup]
      apply ahead_prefix
      apply emit_ahead _ _ _ _ _ (address_lt _ hxy) le_rfl
      have := level_size n
      rw [address_length]
      omega
    · unfold word
      rw [word_eq_emit _ _ _ _ (times_sorted ..).nodup,
        word_eq_emit _ _ _ _ (times_sorted ..).nodup]
      have hx := emit_length e (district n 0) 0 (district n 0 :: times n 0 (address n x))
      have hy := emit_length e (district n 0) 0 (district n 0 :: times n 0 (address n y))
      simp only [previous, Nat.add_zero, Nat.zero_add, List.length_cons, time_length,
        address_length] at hx hy
      exact hx.trans hy.symm)

private theorem mixedBlocks (G : SimpleGraph Vert.{u}) {m : ℕ} (hG : G.CliqueFree m) :
    ∃ F : (n : ℕ) → (Grid n ↪o Vert.{u}),
      ∀ i j, i < j → ∀ x y, ¬ G.Adj (F i x) (F j y) := by
  obtain ⟨e, he⟩ := different_paths (G.comap vertex) (cliqueFree_comap G vertex hG)
  refine ⟨pathEmbedding e, fun i j hij x y ↦ he _ _ _ _ (level_lt hij)
    (times_sorted ..) (times_sorted ..) ?_ ?_ ?_⟩
  · intro t hx hy
    have owned (n : ℕ) (xs : List ℕ) (ht : t ∈ district n 0 :: times n 0 xs) :
        ∃ k, t = district n k := by
      rcases List.mem_cons.mp ht with hl | hl
      · exact ⟨0, hl⟩
      · obtain ⟨k, _, hk⟩ := time_mem n 0 xs hl
        exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := owned i _ hx
    obtain ⟨l, hl⟩ := owned j _ hy
    exact district_disjoint hij.ne (hk.symm.trans hl)
  · simpa only [List.length_cons, time_length, address_length] using level_size i
  · simp only [List.length_cons, time_length, address_length]
    have := level_size j
    omega

private theorem lift_finite_power (n : ℕ) :
    Ordinal.lift.{u} (ω ^ (n : Ordinal.{0})) = ω ^ (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ, opow_add_one, Ordinal.lift_mul, lift_omega0, ih]

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Milner (extending Chang) and Larson [La73]: omega^omega -> (omega^omega, m)^2
for every finite m (m <= 2 trivial), per erdosproblems.com/590. Source: Erdős Problems #590,
https://www.erdosproblems.com/590. Moved from `OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem ramseyFiniteCardinal_holds : ramseyFiniteCardinal := by
  classical
  intro m red blue hc
  by_cases hb : ∃ s, blue.IsClique s ∧ #s = m
  · exact Or.inr hb
  left
  have free : blue.CliqueFree m := fun s hs ↦ hb ⟨s, hs.isClique, by simp [hs.card_eq]⟩
  obtain ⟨F, hf⟩ := mixedBlocks blue free
  have each (n : ℕ) := red_block n (m + 1) (blue.comap (F (n * (m + 1))))
    (cliqueFree_comap blue _ (free.mono (by omega)))
  choose f h using each
  let S : Set Vert := {v | ∃ n x, F (n * (m + 1)) (f n x) = v}
  refine ⟨S, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨i, x, rfl⟩ _ ⟨j, y, rfl⟩ hne
    rw [hc.eq_compl, SimpleGraph.compl_adj]
    refine ⟨hne, ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hf _ _ (Nat.mul_lt_mul_of_pos_right hij m.succ_pos) _ _
    · exact h i x y
    · exact fun hb' ↦ hf _ _ (Nat.mul_lt_mul_of_pos_right hji m.succ_pos) _ _ hb'.symm
  · simpa only [Ordinal.type_toType] using
      type_le_embedding (OrderEmbedding.subtype (fun x ↦ x ∈ S))
  · apply grid_sup_bound
    intro n
    let g : ULift.{_} (Grid n) ↪o S := OrderEmbedding.ofStrictMono
      (fun x ↦ ⟨F (n * (m + 1)) (f n x.down), n, x.down, rfl⟩) (fun _ _ hlt ↦
        (F (n * (m + 1))).strictMono ((f n).strictMono hlt))
    have ht : Ordinal.lift.{_} (typeLT (Grid n)) ≤ typeLT S := by
      simpa using type_le_embedding g
    rwa [grid_type, lift_finite_power] at ht

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Chang [Ch72]: omega^omega -> (omega^omega, 3)^2, per erdosproblems.com/590.
Source: Erdős Problems #590, https://www.erdosproblems.com/590. Moved from
`OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem ramseyOmegaOmega_holds : ramseyOmegaOmega := by
  simpa [ramseyOmegaOmega] using ramseyFiniteCardinal_holds 3

end MathlibExt.Combinatorics.ErdosProblem590Wanted
