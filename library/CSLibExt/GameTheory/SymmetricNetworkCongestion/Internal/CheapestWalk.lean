/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cheapest walks by repeated relaxation

`cheapestWalk A s t` searches the finite list of arcs `A` for a cheapest walk from `s` to `t`. It
keeps a log of the walks to `t` found so far, each with its first vertex and its cost. Relaxing an
arc puts it in front of a cheapest logged walk from its head. The search relaxes all arcs `|A|`
times over.

Costs may be negative; a cost is stored as a pair of natural numbers and stands for their
difference. `cheapestWalk_spec` assumes that some walk from `s` to `t` exists and that a potential
makes every reduced cost positive. Then the result is a walk from `s` to `t` that visits no vertex
twice and costs no more than any other such walk. `cheapestWalk_spec_of_scaled` allows reduced costs
that vanish, provided that all costs are scaled up and then raised by one.

This module is internal to `CSLibExt.GameTheory.SymmetricNetworkCongestion`. Its declarations are
public only because modules cannot share private ones.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ### The search -/

-- An arc of a search graph: its tail, its head, its cost, and a tag that names it.
abbrev Arc := ℕ × ℕ × (ℕ × ℕ) × (ℕ × Bool)

def arcTail (a : Arc) : ℕ := a.1
def arcHead (a : Arc) : ℕ := a.2.1
def arcTag (a : Arc) : ℕ × Bool := a.2.2.2

-- The cost `(p, q)` stands for `p - q`.
def costVal (c : ℕ × ℕ) : ℤ := (c.1 : ℤ) - c.2
def arcCost (a : Arc) : ℤ := costVal a.2.2.1
def costLt (c d : ℕ × ℕ) : Bool := decide (c.1 + d.2 < d.1 + c.2)

-- A logged walk: its first vertex, its cost and its arcs.
abbrev Entry := ℕ × (ℕ × ℕ) × List Arc

def entriesAt (T : List Entry) (v : ℕ) : List Entry := T.filter fun e => decide (e.1 = v)

def cheapest (e : Entry) (l : List Entry) : Entry :=
  l.foldl (fun b e => if costLt e.2.1 b.2.1 then e else b) e

-- A cheapest entry at `v`, as a list with at most one element.
def bestAt (T : List Entry) (v : ℕ) : List Entry :=
  ((entriesAt T v).take 1).map fun e => cheapest e (entriesAt T v)

def relax (T : List Entry) (a : Arc) : List Entry :=
  ((bestAt T a.2.1).map fun e =>
    (a.1, (a.2.2.1.1 + e.2.1.1, a.2.2.1.2 + e.2.1.2), a :: e.2.2)) ++ T

def walkLog (A : List Arc) (t : ℕ) : List Entry :=
  (A.flatMap fun _ => A).foldl relax [(t, (0, 0), [])]

def cheapestWalk (A : List Arc) (s t : ℕ) : List Arc :=
  (bestAt (walkLog A t) s).flatMap fun e => e.2.2

/-! ### Walks without repeated vertices -/

section Simple

variable {V E : Type*} {tail head : E → V}

-- Cutting out closed parts leaves a walk without repeated vertices.
theorem exists_simple_walk {t : V} (l : List E) : ∀ {u : V}, IsArcWalk tail head u t l →
    ∃ q : List E, q.Sublist l ∧ IsArcWalk tail head u t q ∧ (u :: q.map head).Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    intro u h
    by_cases hu : u ∈ l.map head
    · -- The walk returns to its first vertex: keep only the part after a return.
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
      obtain ⟨m, -, h₂⟩ := walk_append h
      obtain ⟨q, hq, hw, hs⟩ := ih l₂.length
        (by rw [List.length_append, List.length_cons]; omega) l₂ rfl (walk_tail h₂)
      exact ⟨q, (hq.cons e).trans (List.sublist_append_right _ _), hw, hs⟩
    · cases l with
      | nil => exact ⟨[], .refl _, h, by simp⟩
      | cons a l =>
        obtain ⟨ha, hl⟩ := walk_cons_pair h
        obtain ⟨q, hq, hw, hs⟩ := ih l.length (Nat.lt_succ_self _) l rfl hl
        have hq' := hq.cons_cons a
        exact ⟨a :: q, hq', walk_cons_mk ha hw,
          List.nodup_cons.2 ⟨fun h' => hu ((hq'.map head).subset h'), hs⟩⟩

theorem length_le_of_nodup {A l : List E} {u : V} (hl : l ⊆ A) (hs : (u :: l.map head).Nodup) :
    l.length ≤ A.length :=
  ((List.Nodup.of_map head (List.nodup_cons.1 hs).2).subperm hl).length_le

-- Leaving out arcs of cost at least one saves at least one per arc.
theorem sum_map_add_length_le {r : E → ℤ} {q l : List E} (h : q.Sublist l)
    (hr : ∀ a ∈ l, 1 ≤ r a) : (q.map r).sum + l.length ≤ (l.map r).sum + q.length := by
  induction h with
  | slnil => simp
  | cons a h ih =>
    have h₁ := ih fun b hb => hr b (List.mem_cons_of_mem _ hb)
    have h₂ := hr a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    omega
  | cons_cons a h ih =>
    have h₁ := ih fun b hb => hr b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    omega

-- Potential differences telescope along a walk.
theorem sum_map_sub_walk (π : V → ℤ) {t : V} : ∀ {l : List E} {u : V}, IsArcWalk tail head u t l →
    (l.map fun a => π (head a) - π (tail a)).sum = π t - π u
  | [], _, h => by simp [h.1 rfl]
  | a :: l, u, h => by
    obtain ⟨hu, hl⟩ := walk_cons_pair h
    rw [List.map_cons, List.sum_cons, sum_map_sub_walk π hl, hu]
    ring

-- Reducing costs by a potential changes the cost of a walk only through its endpoints.
theorem sum_map_reducedCost (c : E → ℤ) (π : V → ℤ) {u t : V} {l : List E}
    (h : IsArcWalk tail head u t l) :
    (l.map fun a => c a + π (tail a) - π (head a)).sum = (l.map c).sum + π u - π t := by
  have h₁ := sum_map_sub_walk π h
  have h₂ : (l.map fun a => c a + π (tail a) - π (head a)).sum +
      (l.map fun a => π (head a) - π (tail a)).sum = (l.map c).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun a _ => by ring)
  omega

end Simple

/-! ### Correctness of the search -/

theorem costLt_iff {c d : ℕ × ℕ} : costLt c d = true ↔ costVal c < costVal d := by
  simp only [costLt, costVal, decide_eq_true_eq]
  omega

theorem cheapest_spec (l : List Entry) : ∀ e, cheapest e l ∈ e :: l ∧
    ∀ e' ∈ e :: l, costVal (cheapest e l).2.1 ≤ costVal e'.2.1 := by
  induction l with
  | nil => intro e; simp [cheapest]
  | cons a l ih =>
    intro e
    change cheapest (if costLt a.2.1 e.2.1 then a else e) l ∈ _ ∧
      ∀ e' ∈ _, costVal (cheapest (if costLt a.2.1 e.2.1 then a else e) l).2.1 ≤ _
    obtain ⟨hm, hle⟩ := ih (if costLt a.2.1 e.2.1 then a else e)
    have h₀ := hle _ List.mem_cons_self
    simp only [List.mem_cons, forall_eq_or_imp] at hm hle ⊢
    have h := costLt_iff (c := a.2.1) (d := e.2.1)
    split_ifs at hm hle h₀ h ⊢ with hc
    · exact ⟨Or.inr hm, by have := h.1 hc; omega, hle⟩
    · exact ⟨by tauto, h₀, by have := mt h.2 hc; omega, hle.2⟩

theorem bestAt_spec (T : List Entry) (v : ℕ) : (bestAt T v = [] ∧ ∀ e ∈ T, e.1 ≠ v) ∨
    ∃ e ∈ T, bestAt T v = [e] ∧ e.1 = v ∧
      ∀ e' ∈ T, e'.1 = v → costVal e.2.1 ≤ costVal e'.2.1 := by
  have hmem : ∀ e, e ∈ entriesAt T v ↔ e ∈ T ∧ e.1 = v := fun e => by simp [entriesAt]
  cases h : entriesAt T v with
  | nil =>
    refine Or.inl ⟨by simp [bestAt, h], fun e he hv => ?_⟩
    have := (hmem e).2 ⟨he, hv⟩
    simp [h] at this
  | cons e l =>
    obtain ⟨h₁, h₂⟩ := cheapest_spec (e :: l) e
    rw [← h] at h₁ h₂
    have h₃ : cheapest e (entriesAt T v) ∈ entriesAt T v := by
      rcases List.mem_cons.1 h₁ with h' | h'
      · rw [h', h]; exact List.mem_cons_self
      · exact h'
    obtain ⟨h₄, h₅⟩ := (hmem _).1 h₃
    exact Or.inr ⟨_, h₄, by simp [bestAt, h], h₅, fun e' he' hv =>
      h₂ _ (List.mem_cons_of_mem _ ((hmem e').2 ⟨he', hv⟩))⟩

-- Every logged entry records a walk to `t` and its cost.
theorem walkLog_sound (A : List Arc) (t : ℕ) : ∀ e ∈ walkLog A t, e.2.2 ⊆ A ∧
    IsArcWalk arcTail arcHead e.1 t e.2.2 ∧ costVal e.2.1 = (e.2.2.map arcCost).sum := by
  refine List.foldlRecOn _ _ (motive := fun T : List Entry => ∀ e ∈ T, e.2.2 ⊆ A ∧
    IsArcWalk arcTail arcHead e.1 t e.2.2 ∧ costVal e.2.1 = (e.2.2.map arcCost).sum) ?_
    fun T hT a ha => ?_
  · intro e he
    rw [List.mem_singleton.1 he]
    exact ⟨List.nil_subset _, walk_nil, rfl⟩
  · obtain ⟨-, -, haA⟩ := List.mem_flatMap.1 ha
    intro e he
    simp only [relax, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | he
    · rcases bestAt_spec T a.2.1 with ⟨hb, -⟩ | ⟨e₀, he₀, hb, hv, -⟩
      · simp [hb] at he'
      · rw [hb, List.mem_singleton] at he'
        subst he'
        obtain ⟨h₁, h₂, h₃⟩ := hT _ he₀
        refine ⟨List.cons_subset.2 ⟨haA, h₁⟩, walk_cons_mk rfl (by rw [hv] at h₂; exact h₂), ?_⟩
        simp only [List.map_cons, List.sum_cons, ← h₃, arcCost, costVal]
        push_cast
        ring
    · exact hT e he

-- A walk whose arcs are relaxed from last to first is matched by an entry that costs no more.
theorem relax_complete (t : ℕ) (L : List Arc) : ∀ (l : List Arc) (u : ℕ),
    IsArcWalk arcTail arcHead u t l → l.Sublist L.reverse →
      ∃ e ∈ L.foldl relax [(t, (0, 0), [])],
        e.1 = u ∧ costVal e.2.1 ≤ (l.map arcCost).sum := by
  induction L using List.reverseRecOn with
  | nil =>
    intro l u hw hs
    obtain rfl : l = [] := by simpa using hs
    exact ⟨_, List.mem_singleton_self _, (hw.1 rfl).symm, by simp [costVal]⟩
  | append_singleton L a ih =>
    intro l u hw hs
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.sublist_cons_iff] at hs
    rcases hs with hs | ⟨r, rfl, hs⟩
    · obtain ⟨e, he, h⟩ := ih l u hw hs
      exact ⟨e, List.mem_append_right _ he, h⟩
    · obtain ⟨hu, hr⟩ := walk_cons_pair hw
      obtain ⟨e, he, h₁, h₂⟩ := ih r _ hr hs
      rcases bestAt_spec (L.foldl relax [(t, (0, 0), [])]) a.2.1 with
        ⟨-, hb⟩ | ⟨e₀, he₀, hb, hv, hle⟩
      · exact absurd h₁ (hb e he)
      · refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨e₀, by rw [hb]; simp, rfl⟩), hu, ?_⟩
        have := hle e he h₁
        simp only [List.map_cons, List.sum_cons, arcCost, costVal] at this h₂ ⊢
        push_cast
        omega

theorem sublist_rounds (A : List Arc) : ∀ (B l : List Arc), l ⊆ A → l.length ≤ B.length →
    l.Sublist (B.flatMap fun _ => A)
  | _, [], _, _ => List.nil_sublist _
  | [], a :: l, _, h => by simp at h
  | b :: B, a :: l, hA, h => by
    rw [List.flatMap_cons, ← List.singleton_append]
    exact (List.singleton_sublist.2 (hA List.mem_cons_self)).append
      (sublist_rounds A B l (fun x hx => hA (List.mem_cons_of_mem _ hx)) (by simpa using h))

theorem cheapestWalk_le {A : List Arc} {s t : ℕ} {l : List Arc} (hl : l ⊆ A)
    (hlen : l.length ≤ A.length) (hw : IsArcWalk arcTail arcHead s t l) :
    cheapestWalk A s t ⊆ A ∧ IsArcWalk arcTail arcHead s t (cheapestWalk A s t) ∧
      ((cheapestWalk A s t).map arcCost).sum ≤ (l.map arcCost).sum := by
  have hs : l.Sublist (A.flatMap fun _ => A).reverse := by
    rw [← List.reverse_reverse l, List.reverse_sublist]
    exact sublist_rounds A A _ (by simpa using hl) (by simpa using hlen)
  obtain ⟨e, he, h₁, h₂⟩ := relax_complete t _ l s hw hs
  rcases bestAt_spec (walkLog A t) s with ⟨-, hb⟩ | ⟨e₀, he₀, hb, hv, hle⟩
  · exact absurd h₁ (hb e he)
  · obtain ⟨h₃, h₄, h₅⟩ := walkLog_sound A t e₀ he₀
    have hW : cheapestWalk A s t = e₀.2.2 := by simp [cheapestWalk, hb]
    rw [hW]
    rw [hv] at h₄
    exact ⟨h₃, h₄, h₅ ▸ (hle e he h₁).trans h₂⟩

theorem cheapestWalk_spec {A : List Arc} {s t : ℕ} (π : ℕ → ℤ)
    (hπ : ∀ a ∈ A, 1 ≤ arcCost a + π (arcTail a) - π (arcHead a))
    {l₀ : List Arc} (h₀ : l₀ ⊆ A) (hw₀ : IsArcWalk arcTail arcHead s t l₀) :
    cheapestWalk A s t ⊆ A ∧ IsArcWalk arcTail arcHead s t (cheapestWalk A s t) ∧
      (s :: (cheapestWalk A s t).map arcHead).Nodup ∧
      ∀ l ⊆ A, IsArcWalk arcTail arcHead s t l → (s :: l.map arcHead).Nodup →
        ((cheapestWalk A s t).map arcCost).sum ≤ (l.map arcCost).sum := by
  obtain ⟨q₀, hq₀, hqw₀, hqs₀⟩ := exists_simple_walk _ hw₀
  have hA₀ : q₀ ⊆ A := List.Subset.trans hq₀.subset h₀
  obtain ⟨h₁, h₂, -⟩ := cheapestWalk_le hA₀ (length_le_of_nodup hA₀ hqs₀) hqw₀
  refine ⟨h₁, h₂, ?_, fun l hl hw hs => (cheapestWalk_le hl (length_le_of_nodup hl hs) hw).2.2⟩
  -- Cutting a closed part out of the result would make it cheaper.
  obtain ⟨q, hq, hqw, hqs⟩ := exists_simple_walk _ h₂
  have hA : q ⊆ A := List.Subset.trans hq.subset h₁
  have h₃ := (cheapestWalk_le hA (length_le_of_nodup hA hqs) hqw).2.2
  have h₄ := sum_map_add_length_le hq fun a ha => hπ a (h₁ ha)
  rw [sum_map_reducedCost arcCost π h₂, sum_map_reducedCost arcCost π hqw] at h₄
  rwa [← hq.eq_of_length_le (by omega)]

-- If every arc costs `M * c a + 1`, where `M` exceeds the number of arcs, then the reduced costs of
-- `c` need only be nonnegative, and the result is cheapest for them among all walks.
theorem cheapestWalk_spec_of_scaled {A : List Arc} {M : ℕ} (hM : A.length < M) {c : Arc → ℤ}
    (hc : ∀ a ∈ A, arcCost a = M * c a + 1) {π : ℕ → ℤ}
    (hπ : ∀ a ∈ A, 0 ≤ c a + π (arcTail a) - π (arcHead a)) {s t : ℕ} {l₀ : List Arc}
    (h₀ : l₀ ⊆ A) (hw₀ : IsArcWalk arcTail arcHead s t l₀) :
    cheapestWalk A s t ⊆ A ∧ IsArcWalk arcTail arcHead s t (cheapestWalk A s t) ∧
      (s :: (cheapestWalk A s t).map arcHead).Nodup ∧
      ∀ l ⊆ A, IsArcWalk arcTail arcHead s t l →
        ((cheapestWalk A s t).map fun a => c a + π (arcTail a) - π (arcHead a)).sum ≤
          (l.map fun a => c a + π (arcTail a) - π (arcHead a)).sum := by
  obtain ⟨hWA, hW, hWs, hmin⟩ := cheapestWalk_spec (fun v => M * π v) (fun a ha => by
    have := mul_nonneg (Int.natCast_nonneg M) (hπ a ha)
    rw [hc a ha]
    linarith) h₀ hw₀
  refine ⟨hWA, hW, hWs, fun l hl hw => ?_⟩
  have hsum : ∀ l ⊆ A, (l.map arcCost).sum = M * (l.map c).sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      obtain ⟨ha, hl⟩ := List.cons_subset.1 hl
      rw [List.map_cons, List.sum_cons, ih hl, hc a ha, List.map_cons, List.sum_cons,
        List.length_cons]
      push_cast
      ring
  -- It suffices to compare with a walk `q` without repeated vertices, whose length is below `M`.
  obtain ⟨q, hq, hqw, hqs⟩ := exists_simple_walk _ hw
  have hqA : q ⊆ A := List.Subset.trans hq.subset hl
  refine le_trans ?_ ((hq.map _).sum_le_sum fun y hy => ?_)
  · have h₁ := hmin q hqA hqw hqs
    have h₂ := length_le_of_nodup hqA hqs
    rw [hsum _ hWA, hsum q hqA] at h₁
    rw [sum_map_reducedCost c π hW, sum_map_reducedCost c π hqw]
    have h₃ : ((cheapestWalk A s t).map c).sum ≤ (q.map c).sum := by
      by_contra h
      have h₄ : (M : ℤ) * ((q.map c).sum + 1) ≤ M * ((cheapestWalk A s t).map c).sum :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      have h₅ : (q.length : ℤ) < M := by omega
      have h₆ : (0 : ℤ) ≤ (cheapestWalk A s t).length := Int.natCast_nonneg _
      linarith
    omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact hπ a (hl ha)

end MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal
