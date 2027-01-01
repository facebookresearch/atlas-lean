/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalGraphSandwichDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.NaeThreeSatReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to INTERVAL GRAPH SANDWICH

INTERVAL GRAPH SANDWICH asks for closed real intervals, one per vertex, such that the pairs of a
list `E₁` meet and all pairs outside a list `E₂` are disjoint. This module proves
`satDec_polyManyOneRed_intervalGraphSandwich`: SAT reduces to INTERVAL GRAPH SANDWICH by a
polynomial-time many-one reduction. The reduction goes through NOT-ALL-EQUAL 3-SAT.

A central interval `C` is disjoint from an interval for each literal, so every literal lies on the
left or on the right of `C`. For intervals `x`, `y`, `z`, ask for two disjoint connecting
intervals, one meeting `x` and `z` and the other meeting `y` and `z`.

* When `z` is `C`, the intervals `x` and `y` lie on opposite sides of `C`: on a common side, both
  connecting intervals would contain the same endpoint of `C`. Take `x` and `y` to be the two
  literals of a variable.
* When `z` is not `C`, one of `x` and `y` lies on the same side of `C` as `z`: otherwise both
  connecting intervals would contain `C`. For a clause with literals `a`, `b`, `c`, take `x = a`,
  `y = b` and `z = ¬c`. This says that `a`, `b`, `c` do not all lie on one side.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding
open IntervalGraphCompletionLineGraphs (meets interval_labels intersects)
open NaeThreeSat (NaeThreeSatInstance)

/-! ### Instances from lists of named intervals -/

-- The names of the intervals. The interval `C` is `(0, 0, 0, 0)` and a literal with code `x > 0` is
-- `(0, x, 0, 0)`. The connecting intervals for `x`, `y`, `z` are `(1, x, z, y)`, which must meet
-- `x` and `z`, and `(2, y, z, x)`, which must meet `y` and `z`.
private abbrev Name := ℕ × ℕ × ℕ × ℕ

private def mustMeet (p q : Name) : Bool :=
  !decide (p.1 = 0) && decide (q.1 = 0) && (decide (q.2.1 = p.2.1) || decide (q.2.1 = p.2.2.1))

private def mustPart (p q : Name) : Bool :=
  decide (p.1 = 0) && decide (q.1 = 0) && decide (p.2.1 = 0) && !decide (q.2.1 = 0) ||
    decide (p.1 = 1) && decide (q.1 = 2) && decide (p.2 = (q.2.2.2, q.2.2.1, q.2.1))

-- Both relations are symmetrized. A pair that must meet is allowed.
private def required (p q : Name) : Bool := mustMeet p q || mustMeet q p

private def allowed (p q : Name) : Bool := !(mustPart p q || mustPart q p)

-- The increasing pairs of positions in `V` whose names are related by `r`.
private def edges (V : List Name) (r : Name → Name → Bool) : List (ℕ × ℕ) :=
  (List.range V.length ×ˢ List.range V.length).filter fun e =>
    decide (e.1 < e.2) && r (V.getD e.1 0) (V.getD e.2 0)

-- The vertices are the positions in `V`. Equal names at different positions are not constrained.
private def named (V : List Name) : IntervalGraphSandwichInstance :=
  (V.length, edges V required, edges V allowed)

private theorem mem_edges {V : List Name} {r : Name → Name → Bool} {e : ℕ × ℕ} :
    e ∈ edges V r ↔ (e.1 < V.length ∧ e.2 < V.length) ∧ e.1 < e.2 ∧
      r (V.getD e.1 0) (V.getD e.2 0) = true := by
  obtain ⟨i, j⟩ := e
  simp [edges, List.mem_product]

private theorem allowed_of_required {p q : Name} (h : required p q = true) :
    allowed p q = true := by
  simp only [required, allowed, mustMeet, mustPart, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_eq_false'] at h ⊢
  omega

private theorem wellFormed_named (V : List Name) : WellFormed (named V) := by
  have simple (r : Name → Name → Bool) : (edges V r).Nodup ∧ ∀ e ∈ edges V r,
      e.1 < V.length ∧ e.2 < V.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges V r := by
    refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩
    obtain ⟨⟨h₁, h₂⟩, hlt, -⟩ := mem_edges.mp he
    exact ⟨h₁, h₂, hlt.ne, fun h => hlt.asymm (mem_edges.mp h).2.1⟩
  refine ⟨simple required, simple allowed, fun e he => .inl ?_⟩
  obtain ⟨h, hlt, hm⟩ := (mem_edges (r := required)).mp he
  exact (mem_edges (r := allowed)).mpr ⟨h, hlt, allowed_of_required hm⟩

private theorem adj_edges {V : List Name} {r : Name → Name → Bool} (hr : ∀ p q, r p q = r q p)
    (u v : Fin V.length) : (edgeGraph V.length (edges V r)).Adj u v ↔
      u ≠ v ∧ r (V.get u) (V.get v) = true := by
  have name (w : Fin V.length) : V.getD w 0 = V.get w := by simp
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_edges, name, u.isLt, v.isLt, true_and,
    hr (V.get v) (V.get u), ← or_and_right]
  exact and_congr_right fun h => and_iff_right (lt_or_gt_of_ne (Fin.val_ne_of_ne h))

private theorem feasible_named (V : List Name) : IntervalGraphSandwichFeasible (named V) ↔
    ∃ t : Name → ℕ × ℕ, (∀ p ∈ V, (t p).1 ≤ (t p).2) ∧ ∀ p ∈ V, ∀ q ∈ V,
      (mustMeet p q = true → meets (t p) (t q)) ∧ (mustPart p q = true → ¬ meets (t p) (t q)) := by
  classical
  have lower (u v : Fin V.length) := adj_edges (V := V) (r := required)
    (fun _ _ => Bool.or_comm _ _) u v
  have upper (u v : Fin V.length) := adj_edges (V := V) (r := allowed)
    (fun _ _ => congrArg Bool.not (Bool.or_comm _ _)) u v
  constructor
  · rintro ⟨H, hlo, hhi, hH⟩
    obtain ⟨t, ht, ha⟩ := interval_labels hH
    -- Every name in `V` takes the interval of one of its positions.
    let s (p : Name) : ℕ × ℕ := if h : ∃ u, V.get u = p then t h.choose else (0, 0)
    have hs (p : Name) (hp : p ∈ V) : ∃ u, V.get u = p ∧ s p = t u := by
      have h := List.mem_iff_get.mp hp
      exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩
    refine ⟨s, fun p hp => ?_, fun p hp q hq => ?_⟩
    · obtain ⟨u, -, hu⟩ := hs p hp
      exact hu ▸ (ht u).2.2
    obtain ⟨u, rfl, hu⟩ := hs p hp
    obtain ⟨v, rfl, hv⟩ := hs q hq
    rw [hu, hv]
    constructor
    · intro h
      have huv : u ≠ v := by
        rintro rfl
        simp [mustMeet] at h
      exact (ha u v huv).mp (hlo ((lower u v).mpr ⟨huv, Bool.or_eq_true_iff.mpr (.inl h)⟩))
    · intro h hm
      have huv : u ≠ v := by
        rintro rfl
        simp only [mustPart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at h
        omega
      have := ((upper u v).mp (hhi ((ha u v huv).mpr hm))).2
      rw [allowed, h, Bool.true_or] at this
      exact Bool.false_ne_true this
  · rintro ⟨t, ht, ha⟩
    have hin (u : Fin V.length) : V.get u ∈ V := V.get_mem u
    let H : SimpleGraph (Fin V.length) := {
      Adj := fun u v => u ≠ v ∧ meets (t (V.get u)) (t (V.get v))
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
    refine ⟨H, fun u v h => ?_, fun u v h => (upper u v).mpr ⟨h.1, ?_⟩, ?_⟩
    · obtain ⟨huv, h⟩ := (lower u v).mp h
      refine ⟨huv, ?_⟩
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact (ha _ (hin u) _ (hin v)).1 h
      · exact ((ha _ (hin v) _ (hin u)).1 h).symm
    · rw [allowed, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
      exact ⟨fun h' => (ha _ (hin u) _ (hin v)).2 h' h.2,
        fun h' => (ha _ (hin v) _ (hin u)).2 h' h.2.symm⟩
    · have hr (u : Fin V.length) : ((t (V.get u)).1 : ℝ) ≤ (t (V.get u)).2 :=
        Nat.cast_le.mpr (ht _ (hin u))
      refine ⟨fun u => (t (V.get u)).1, fun u => (t (V.get u)).2, hr, fun u v huv => ?_⟩
      rw [intersects (hr u) (hr v), Nat.cast_le, Nat.cast_le]
      exact and_iff_right huv

/-! ### The intervals of a formula -/

-- The code of the literal `(v, b)`.
private def code (l : ℕ × Bool) : ℕ := if l.2 = true then 2 * l.1 + 2 else 2 * l.1 + 1

private def negate (l : ℕ × Bool) : ℕ × Bool := (l.1, !l.2)

-- The names for the condition on `x`, `y`, `z`.
private def gadget (x y z : ℕ) : List Name :=
  [(0, x, 0, 0), (0, y, 0, 0), (0, z, 0, 0), (1, x, z, y), (2, y, z, x)]

private def clauseNames (c : List (ℕ × Bool)) : List Name :=
  c.flatMap (fun l => gadget (code l) (code (negate l)) 0) ++
    gadget (code (c.getD 0 (0, true))) (code (c.getD 1 (0, true)))
      (code (negate (c.getD 2 (0, true))))

private def formulaNames (φ : List (List (ℕ × Bool))) : List Name := φ.flatMap clauseNames

-- A clause that is not all equal, for an assignment `a`.
private def Nae (a : ℕ → Bool) (c : List (ℕ × Bool)) : Prop :=
  (∃ l ∈ c, a l.1 = l.2) ∧ ∃ l ∈ c, ¬ a l.1 = l.2

-- Two disjoint intervals joining `x` and `y` to `c` separate them.
private theorem opposite {c x y p q : ℕ × ℕ} (_ : c.1 ≤ c.2) (_ : x.1 ≤ x.2) (_ : y.1 ≤ y.2)
    (_ : p.1 ≤ p.2) (_ : q.1 ≤ q.2) (hcx : ¬ meets c x) (hcy : ¬ meets c y) (hpx : meets p x)
    (hpc : meets p c) (hqy : meets q y) (hqc : meets q c) (hpq : ¬ meets p q) :
    c.2 < x.1 ↔ ¬ c.2 < y.1 := by
  simp only [meets] at hcx hcy hpx hpc hqy hqc hpq
  omega

-- Two disjoint intervals joining `x` and `y` to `z` cannot both cross `c`.
private theorem oneSide {c x y z p q : ℕ × ℕ} (_ : c.1 ≤ c.2) (hcx : ¬ meets c x)
    (hcy : ¬ meets c y) (hcz : ¬ meets c z) (_ : x.1 ≤ x.2) (_ : y.1 ≤ y.2) (_ : z.1 ≤ z.2)
    (_ : p.1 ≤ p.2) (_ : q.1 ≤ q.2) (hpx : meets p x) (hpz : meets p z) (hqy : meets q y)
    (hqz : meets q z) (hpq : ¬ meets p q) :
    (c.2 < x.1 ↔ c.2 < z.1) ∨ (c.2 < y.1 ↔ c.2 < z.1) := by
  simp only [meets] at hcx hcy hcz hpx hpz hqy hqz hpq
  omega

private theorem code_ne_zero (l : ℕ × Bool) : code l ≠ 0 := by
  unfold code
  split <;> omega

-- Read the value of a variable off the side of its positive literal.
private theorem nae_of_intervals {t : Name → ℕ × ℕ} {c : List (ℕ × Bool)} (hc : c.length = 3)
    (ht : ∀ p ∈ clauseNames c, (t p).1 ≤ (t p).2)
    (ha : ∀ p ∈ clauseNames c, ∀ q ∈ clauseNames c,
      (mustMeet p q = true → meets (t p) (t q)) ∧ (mustPart p q = true → ¬ meets (t p) (t q))) :
    Nae (fun v => decide ((t (0, 0, 0, 0)).2 < (t (0, code (v, true), 0, 0)).1)) c := by
  obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.mp hc
  let right (l : ℕ × Bool) : Prop := (t (0, 0, 0, 0)).2 < (t (0, code l, 0, 0)).1
  have hC : (0, 0, 0, 0) ∈ clauseNames [a, b, d] := by simp [clauseNames, gadget]
  have sub (l : ℕ × Bool) (hl : l ∈ [a, b, d]) (p : Name)
      (hp : p ∈ gadget (code l) (code (negate l)) 0) : p ∈ clauseNames [a, b, d] :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hp⟩)
  have last (p : Name) (hp : p ∈ gadget (code a) (code b) (code (negate d))) :
      p ∈ clauseNames [a, b, d] := List.mem_append_right _ hp
  have away (x : ℕ) (hx : x ≠ 0) (h : (0, x, 0, 0) ∈ clauseNames [a, b, d]) :
      ¬ meets (t (0, 0, 0, 0)) (t (0, x, 0, 0)) := (ha _ hC _ h).2 (by simp [mustPart, hx])
  have flip (l : ℕ × Bool) (hl : l ∈ [a, b, d]) : right l ↔ ¬ right (negate l) := by
    have m := sub l hl
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at m
    obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := m
    exact opposite (ht _ hC) (ht _ m₁) (ht _ m₂) (ht _ m₄) (ht _ m₅)
      (away _ (code_ne_zero _) m₁) (away _ (code_ne_zero _) m₂)
      ((ha _ m₄ _ m₁).1 (by simp [mustMeet])) ((ha _ m₄ _ m₃).1 (by simp [mustMeet]))
      ((ha _ m₅ _ m₂).1 (by simp [mustMeet])) ((ha _ m₅ _ m₃).1 (by simp [mustMeet]))
      ((ha _ m₄ _ m₅).2 (by simp [mustPart]))
  have value (l : ℕ × Bool) (hl : l ∈ [a, b, d]) : decide (right (l.1, true)) = l.2 ↔ right l := by
    obtain ⟨v, s⟩ := l
    cases s
    · have := flip _ hl
      simp only [negate, Bool.not_false] at this
      simp [this]
    · simp
  have main : (right a ↔ right (negate d)) ∨ (right b ↔ right (negate d)) := by
    have m := last
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at m
    obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := m
    exact oneSide (ht _ hC) (away _ (code_ne_zero _) m₁) (away _ (code_ne_zero _) m₂)
      (away _ (code_ne_zero _) m₃) (ht _ m₁) (ht _ m₂) (ht _ m₃) (ht _ m₄) (ht _ m₅)
      ((ha _ m₄ _ m₁).1 (by simp [mustMeet])) ((ha _ m₄ _ m₃).1 (by simp [mustMeet]))
      ((ha _ m₅ _ m₂).1 (by simp [mustMeet])) ((ha _ m₅ _ m₃).1 (by simp [mustMeet]))
      ((ha _ m₄ _ m₅).2 (by simp [mustPart]))
  have hd := flip d (by simp)
  have va := value a (by simp)
  have vb := value b (by simp)
  have vd := value d (by simp)
  simp only [Nae, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  change (decide (right (a.1, true)) = a.2 ∨ decide (right (b.1, true)) = b.2 ∨
    decide (right (d.1, true)) = d.2) ∧ (¬ decide (right (a.1, true)) = a.2 ∨
    ¬ decide (right (b.1, true)) = b.2 ∨ ¬ decide (right (d.1, true)) = d.2)
  rw [va, vb, vd]
  tauto

/-! ### Intervals from an assignment -/

-- The truth value of the literal with code `x`.
private def truth (a : ℕ → Bool) (x : ℕ) : Bool := a ((x - 1) / 2) == decide (x % 2 = 0)

private theorem truth_code (a : ℕ → Bool) (l : ℕ × Bool) :
    truth a (code l) = decide (a l.1 = l.2) := by
  obtain ⟨v, s⟩ := l
  cases s
  · have h₁ : (2 * v + 1 - 1) / 2 = v := by omega
    have h₂ : ¬ (2 * v + 1) % 2 = 0 := by omega
    simp only [truth, code, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
    cases a v <;> rfl
  · have h₁ : (2 * v + 2 - 1) / 2 = v := by omega
    have h₂ : (2 * v + 2) % 2 = 0 := by omega
    simp only [truth, code, ↓reduceIte, h₁, h₂]
    cases a v <;> rfl

-- `C` is `[4, 6]`, true literals are `[7, 9]` and false literals are `[1, 3]`.
private def place (s : ℕ → Bool) (p : Name) : ℕ × ℕ :=
  if p.1 = 0 then if p.2.1 = 0 then (4, 6) else if s p.2.1 = true then (7, 9) else (1, 3)
  else if p.2.2.1 = 0 then if s p.2.1 = true then (6, 7) else (3, 4)
  else if s p.2.1 = s p.2.2.1 then
    if s p.2.1 = true then (7 + p.1, 7 + p.1) else (3 - p.1, 3 - p.1)
  else (3, 7)

-- The condition on `x`, `y`, `z` that a connecting interval stands for.
private def Holds (s : ℕ → Bool) (p : Name) : Prop :=
  p.1 = 0 ∨ (p.1 = 1 ∨ p.1 = 2) ∧ p.2.1 ≠ 0 ∧ (p.2.2.1 = 0 → s p.2.1 ≠ s p.2.2.2) ∧
    (p.2.2.1 ≠ 0 → s p.2.1 = s p.2.2.1 ∨ s p.2.2.2 = s p.2.2.1)

private theorem place_valid (s : ℕ → Bool) (p : Name) : (place s p).1 ≤ (place s p).2 := by
  unfold place
  split_ifs <;> simp

private theorem place_meets {s : ℕ → Bool} {p q : Name} (hp : Holds s p)
    (h : mustMeet p q = true) : meets (place s p) (place s q) := by
  obtain ⟨k, x, z, y⟩ := p
  obtain ⟨k', e, z', y'⟩ := q
  simp only [mustMeet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨hk, rfl⟩, he⟩ := h
  simp only [Holds, hk, false_or] at hp
  obtain ⟨hk', hx, -, -⟩ := hp
  simp only [place, hk, ↓reduceIte, meets]
  rcases he with he | he <;> rcases hk' with rfl | rfl <;> by_cases hz : z = 0 <;>
    cases h₁ : s x <;> cases h₂ : s z <;> simp [he, hx, hz, h₁, h₂]

private theorem place_parts {s : ℕ → Bool} {p q : Name} (hp : Holds s p)
    (h : mustPart p q = true) : ¬ meets (place s p) (place s q) := by
  obtain ⟨k, x, z, y⟩ := p
  obtain ⟨k', x', z', y'⟩ := q
  simp only [mustPart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · cases h : s x' <;> simp [place, meets, hx, h]
  · simp only [Holds] at hp
    simp only [place, meets]
    by_cases hz : z = 0 <;> cases h₁ : s x <;> cases h₂ : s y <;> cases h₃ : s z <;> simp_all

private theorem holds_of_nae {a : ℕ → Bool} {c : List (ℕ × Bool)} (hc : c.length = 3)
    (h : Nae a c) : ∀ p ∈ clauseNames c, Holds (truth a) p := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := List.length_eq_three.mp hc
  have neg (l : ℕ × Bool) : truth a (code (negate l)) = !truth a (code l) := by
    obtain ⟨v, b⟩ := l
    rw [truth_code, truth_code]
    cases h : a v <;> cases b <;> simp [negate, h]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨l, -, hp⟩ := List.mem_flatMap.mp hp
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [Holds, code_ne_zero, neg]
  · have key : truth a (code l₁) = truth a (code (negate l₃)) ∨
        truth a (code l₂) = truth a (code (negate l₃)) := by
      simp only [Nae, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at h
      rw [neg, truth_code, truth_code, truth_code]
      by_cases h₁ : a l₁.1 = l₁.2 <;> by_cases h₂ : a l₂.1 = l₂.2 <;>
        by_cases h₃ : a l₃.1 = l₃.2 <;> simp_all
    change p ∈ gadget (code l₁) (code l₂) (code (negate l₃)) at hp
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [Holds, code_ne_zero, key, key.symm]

private theorem feasible_formula {φ : List (List (ℕ × Bool))} (hφ : ∀ c ∈ φ, c.length = 3) :
    IntervalGraphSandwichFeasible (named (formulaNames φ)) ↔ ∃ a, ∀ c ∈ φ, Nae a c := by
  rw [feasible_named]
  constructor
  · rintro ⟨t, ht, ha⟩
    have sub (c) (hc : c ∈ φ) (p) (hp : p ∈ clauseNames c) : p ∈ formulaNames φ :=
      List.mem_flatMap.mpr ⟨c, hc, hp⟩
    exact ⟨_, fun c hc => nae_of_intervals (hφ c hc) (fun p hp => ht p (sub c hc p hp))
      fun p hp q hq => ha p (sub c hc p hp) q (sub c hc q hq)⟩
  · rintro ⟨a, ha⟩
    have holds (p) (hp : p ∈ formulaNames φ) : Holds (truth a) p := by
      obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
      exact holds_of_nae (hφ c hc) (ha c hc) p hp
    exact ⟨place (truth a), fun p _ => place_valid _ p, fun p hp q _ =>
      ⟨place_meets (holds p hp), place_parts (holds p hp)⟩⟩

/-! ### The reduction from NOT-ALL-EQUAL 3-SAT -/

private def valid (i : NaeThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && c.all fun l => decide (l.1 < i.1)

-- A malformed instance: its only allowed edge is a loop at a vertex that does not exist.
private def malformed : IntervalGraphSandwichInstance := (0, [], [(0, 0)])

private def ofFormula (i : NaeThreeSatInstance) : IntervalGraphSandwichInstance :=
  if valid i = true then named (formulaNames i.2) else malformed

private theorem not_wellFormed_malformed : ¬ WellFormed malformed := fun h =>
  absurd (h.2.1.2 (0, 0) (by simp [malformed])).1 (Nat.not_lt_zero 0)

private theorem valid_iff (i : NaeThreeSatInstance) :
    valid i = true ↔ NaeThreeSat.WellFormed i := by
  simp [valid, NaeThreeSat.WellFormed]

private theorem naeFeasible_iff {i : NaeThreeSatInstance} (hi : NaeThreeSat.WellFormed i) :
    NaeThreeSat.NaeThreeSatFeasible i ↔ ∃ a, ∀ c ∈ i.2, Nae a c := by
  constructor
  · rintro ⟨as, -, h⟩
    exact ⟨fun v => as.getD v false, h⟩
  · rintro ⟨a, h⟩
    refine ⟨(List.range i.1).map a, by simp, fun c hc => ?_⟩
    have value (l) (hl : l ∈ c) : ((List.range i.1).map a).getD l.1 false = a l.1 := by
      simp [List.getD_eq_getElem?_getD, (hi c hc).2 l hl]
    obtain ⟨⟨l, hl, h₁⟩, m, hm, h₂⟩ := h c hc
    exact ⟨⟨l, hl, (value l hl).trans h₁⟩, m, hm, fun h => h₂ ((value m hm).symm.trans h)⟩

private theorem ofFormula_correct (i : NaeThreeSatInstance) :
    WellFormed (ofFormula i) ∧ IntervalGraphSandwichFeasible (ofFormula i) ↔
      NaeThreeSat.WellFormed i ∧ NaeThreeSat.NaeThreeSatFeasible i := by
  unfold ofFormula
  split_ifs with h
  · have hi := (valid_iff i).mp h
    rw [and_iff_right (wellFormed_named _), and_iff_right hi, naeFeasible_iff hi]
    exact feasible_formula fun c hc => (hi c hc).1
  · exact iff_of_false (fun h' => not_wellFormed_malformed h'.1)
      fun h' => h ((valid_iff i).mpr h'.1)

private theorem poly_formulaNames : PolyRaw formulaNames := by
  unfold formulaNames clauseNames gadget code negate
  fun_prop

private theorem poly_named : PolyRaw named := by
  unfold named edges required allowed mustMeet mustPart
  simp only [SProd.sprod, List.product]
  fun_prop

private theorem poly_ofFormula : PolyRaw ofFormula := by
  have h : PolyRaw fun i : NaeThreeSatInstance => named (formulaNames i.2) :=
    (PolyRaw.snd.comp poly_formulaNames).comp poly_named
  unfold ofFormula valid
  fun_prop

-- A bit string that does not decode to a formula goes to the malformed instance.
private def fromFormula (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim malformed ofFormula)

private theorem fromFormula_correct (x : List Bool) :
    NaeThreeSat.naeThreeSatDec x = intervalGraphSandwichDec (fromFormula x) := by
  rw [NaeThreeSat.naeThreeSatDec, intervalGraphSandwichDec, fromFormula, bitDecode_bitEncode]
  cases bitDecode (α := NaeThreeSatInstance) x with
  | none => simp [not_wellFormed_malformed]
  | some i => exact decide_eq_decide.mpr (ofFormula_correct i).symm

private theorem poly_fromFormula :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fromFormula := by
  refine (PolyRaw.decodeElim ?_ ?_ poly_ofFormula malformed).comp
    KeyTheorems.PHCollapse.polyEncode
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · open FrameLoop in
    exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

/-- **SAT reduces to INTERVAL GRAPH SANDWICH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Golumbic and Shamir (1993); Golumbic, Kaplan, and Shamir
(1994). -/
public theorem satDec_polyManyOneRed_intervalGraphSandwich :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intervalGraphSandwichDec :=
  NaeThreeSat.satDec_polyManyOneRed_naeThreeSat.trans
    ⟨fromFormula, poly_fromFormula, fromFormula_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich
