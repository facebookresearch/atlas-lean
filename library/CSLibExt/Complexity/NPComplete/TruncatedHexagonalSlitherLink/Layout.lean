/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Clues

/-!
# Routing a cycle on the truncated grid

Specify just the horizontal links. At an endpoint of a horizontal run the vertical link is
compulsory. Two more columns on the right close the path along the first and last rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet SimpleGraph

/-- The horizontal link from `x` to `x+1` is present in the main rectangle, on the narrow
return path, or on one of the two bridges joining them. -/
def bar (s x y : ℕ) : Prop :=
  4 ≤ y ∧ y ≤ s + 3 ∧ 6 ≤ x ∧ (x < 3 * s + 5 ∨
    ((y = 4 ∨ y = s + 3) ∧ x < 3 * s + 8) ∨
    (4 < y ∧ y < s + 3 ∧ x = 3 * s + 8))

/-- At an endpoint exactly one of the two horizontal links is present. -/
def turn (s x y : ℕ) : Prop := ¬(bar s (x - 1) y ↔ bar s x y)

/-- **Matching vertical links.** When `s` is even and at least 16, each down-point is a
run endpoint exactly when the up-point immediately below it is one. -/
theorem turn_pair {s x y : ℕ} (hs : 16 ≤ s) (hp : s % 2 = 0) (he : (x + y) % 2 = 0) :
    turn s x y ↔ turn s x (y + 1) := by
  unfold turn bar
  by_cases h₁ : x = 6
  · omega
  by_cases h₂ : x = 3 * s + 5
  · omega
  by_cases h₃ : x = 3 * s + 8
  · omega
  by_cases h₄ : x = 3 * s + 9 <;> omega

/-- The possible neighbors at one triangle with entrance `p`, exit `q`, and third flag `r`.
If `t` holds, route via `r` instead of taking the direct side. -/
def strand (p q r : Point) (t : Prop) (u v : Point) : Prop :=
  (u = p ∧ (v = p.swap ∨ (t ∧ v = r) ∨ (¬t ∧ v = q))) ∨
  (u = q ∧ (v = q.swap ∨ (t ∧ v = r) ∨ (¬t ∧ v = p))) ∨
  (t ∧ u = r ∧ (v = p ∨ v = q))

/-- The local routing relation with horizontal detours at selected down-points only. -/
def block (s : ℕ) (d : BitsAt) (x y : ℕ) (u v : Point) : Prop :=
  let p := west x y
  let q := east x y
  let r := pole x y
  (bar s (x - 1) y ∧ bar s x y ∧ strand p q r ((x+y)%2 = 0 ∧ d x y = 1) u v) ∨
  (bar s (x - 1) y ∧ ¬bar s x y ∧ strand p r q False u v) ∨
  (¬bar s (x - 1) y ∧ bar s x y ∧ strand q r p False u v)

variable (a : ExactHittingSetInstance) (d : BitsAt)

private theorem large : 16 ≤ span a := by unfold span; omega

private theorem even_span : span a % 2 = 0 := by unfold span; omega

private theorem active {x y : ℕ} (h : bar (span a) (x - 1) y ∨ bar (span a) x y) :
    Inside (board a) x y := by
  unfold Inside; rw [height_board, width_board]; unfold bar at h; omega

private theorem strand_sub {G : SimpleGraph Point} {p q r u v : Point} {t : Prop}
    (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : G.Adj q r) (hp : G.Adj p p.swap)
    (hq : G.Adj q q.swap) (h : strand p q r t u v) : G.Adj u v := by
  rcases h with ⟨rfl, rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨rfl, rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
    ⟨_, rfl, rfl | rfl⟩ <;> first | assumption | exact Adj.symm (by assumption)

private theorem block_sub {x y : ℕ} {u v : Point} (h : block (span a) d x y u v) :
    (Graph (board a)).Adj u v := by
  rcases h with ⟨hl, _, h⟩ | ⟨hl, _, h⟩ | ⟨_, hr, h⟩
  · have F := full_of_inside (active a (Or.inl hl))
    exact strand_sub F.lr F.lv F.rv F.l F.r h
  · have F := full_of_inside (active a (Or.inl hl))
    exact strand_sub F.lv F.lr F.rv.symm F.l F.v h
  · have F := full_of_inside (active a (Or.inr hr))
    exact strand_sub F.rv F.lr.symm F.lv.symm F.r F.v h

private theorem strand_rev {p q r u v : Point} {t : Prop} {z : Site}
    (e : p.1 = z) (f : q.1 = z) (g : r.1 = z) (h : strand p q r t u v) :
    (v = u.swap ∧ (u = p ∨ u = q)) ∨ (v.1 = z ∧ strand p q r t v u) := by
  unfold strand at *; grind

private theorem exits {x y : ℕ} {u : Point}
    (h : (u = west x y ∧ bar (span a) (x - 1) y) ∨ (u = east x y ∧ bar (span a) x y) ∨
      (u = pole x y ∧ turn (span a) x y)) : block (span a) d x y u u.swap := by
  rcases h with ⟨rfl, hl⟩ | ⟨rfl, hr⟩ | ⟨rfl, ht⟩
  · by_cases hr : bar (span a) x y <;> simp [block, strand, hl, hr]
  · by_cases hl : bar (span a) (x - 1) y <;> simp [block, strand, hl, hr]
  · unfold turn at ht
    by_cases hl : bar (span a) (x - 1) y <;> by_cases hr : bar (span a) x y <;>
      simp [block, strand, hl, hr] at *

private theorem reverse_exit {x y : ℕ} {u : Point}
    (h : (u = west x y ∧ bar (span a) (x - 1) y) ∨ (u = east x y ∧ bar (span a) x y) ∨
      (u = pole x y ∧ turn (span a) x y)) : block (span a) d u.2.1 u.2.2 u.swap u := by
  suffices block (span a) d u.2.1 u.2.2 u.swap u.swap.swap by simpa using this
  apply exits
  rcases h with ⟨rfl, hl⟩ | ⟨rfl, hr⟩ | ⟨rfl, ht⟩
  · have hx := (active a (Or.inl hl)).1
    exact Or.inr (Or.inl ⟨by simp [west, east, Nat.sub_add_cancel (show 1 ≤ x by omega)], hl⟩)
  · exact Or.inl ⟨by simp [west, east], by simpa [east] using hr⟩
  · right; right
    have hy : 1 ≤ y := by unfold turn bar at ht; omega
    by_cases he : (x + y) % 2 = 0
    · have ho : (x + (y + 1)) % 2 ≠ 0 := by omega
      simpa [pole, he, ho] using (turn_pair (large a) (even_span a) he).mp ht
    · have ho : (x + (y - 1)) % 2 = 0 := by omega
      have hv := (turn_pair (large a) (even_span a) ho).mpr (by rwa [Nat.sub_add_cancel hy])
      simpa [pole, he, ho, Nat.sub_add_cancel hy] using hv

private theorem reverse_block {x y : ℕ} {u v : Point} (h : block (span a) d x y u v) :
    block (span a) d v.1.1 v.1.2 v u := by
  rcases h with ⟨hl, hr, h⟩ | ⟨hl, hr, h⟩ | ⟨hl, hr, h⟩
  · rcases strand_rev (z := (x,y)) rfl rfl rfl h with ⟨rfl, hu⟩ | ⟨e, hv⟩
    · apply reverse_exit a d (x := x) (y := y); grind
    · rw [e]; exact .inl ⟨hl, hr, hv⟩
  · rcases strand_rev (z := (x,y)) rfl rfl rfl h with ⟨rfl, hu⟩ | ⟨e, hv⟩
    · apply reverse_exit a d (x := x) (y := y); unfold turn; grind
    · rw [e]; exact .inr (.inl ⟨hl, hr, hv⟩)
  · rcases strand_rev (z := (x,y)) rfl rfl rfl h with ⟨rfl, hu⟩ | ⟨e, hv⟩
    · apply reverse_exit a d (x := x) (y := y); unfold turn; grind
    · rw [e]; exact .inr (.inr ⟨hl, hr, hv⟩)

/-- The graph consisting of exactly the routed edges. -/
def route : SimpleGraph Point :=
  fromRel fun u v => block (span a) d u.1.1 u.1.2 u v

/-- The local neighbor description accounts for both orientations of each edge. -/
theorem route_adj {u v : Point} :
    (route a d).Adj u v ↔ block (span a) d u.1.1 u.1.2 u v := by
  rw [route, fromRel_adj]
  exact ⟨fun h => h.2.elim id (reverse_block a d),
    fun h => ⟨(block_sub a d h).ne, Or.inl h⟩⟩

/-- All the routed edges are sides of dodecagons in the board. -/
theorem route_le : route a d ≤ Graph (board a) :=
  fun _ _ h => block_sub a d ((route_adj a d).mp h)

private theorem strand_degree {p q r u : Point} {t : Prop} (ep : p.1 = q.1)
    (er : p.1 = r.1) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : p ≠ p.swap) (hq : q ≠ q.swap) (h : ∃ v, strand p q r t u v) :
    {v | strand p q r t u v}.ncard = 2 := by
  have np (w : Point) (he : p.1 = w.1) : p.swap ≠ w := by
    intro e; rw [← e] at he; exact hp (Prod.ext he he.symm)
  have nq (w : Point) (he : q.1 = w.1) : q.swap ≠ w := by
    intro e; rw [← e] at he; exact hq (Prod.ext he he.symm)
  apply Set.ncard_eq_two.mpr
  by_cases hu : u = p
  · subst u
    by_cases ht : t
    · exact ⟨p.swap, r, np _ er, by ext; simp [strand, ht, hpq, hpr]⟩
    · exact ⟨p.swap, q, np _ ep, by ext; simp [strand, ht, hpq]⟩
  by_cases hv : u = q
  · subst u
    by_cases ht : t
    · exact ⟨q.swap, r, nq _ (ep.symm.trans er), by ext; simp [strand, ht, hu, hqr]⟩
    · exact ⟨q.swap, p, nq _ ep.symm, by ext; simp [strand, ht, hu]⟩
  obtain ⟨v, he⟩ := h
  simp only [strand, hu, hv, false_and, false_or] at he
  exact ⟨p, q, hpq, by ext; simp [strand, he.1, he.2.1, hpr.symm, hqr.symm]⟩

/-- Each nonisolated flag has two neighbors, including the middle flag of a detour. -/
theorem route_cycles : (route a d).IsCycles := by
  rintro u ⟨v, hv⟩
  let x := u.1.1
  let y := u.1.2
  have eq : (route a d).neighborSet u = {v | block (span a) d x y u v} :=
    Set.ext fun _ => route_adj a d
  rw [eq]
  have h : block (span a) d x y u v := (route_adj a d).mp hv
  have F := full_of_inside (active a (x := x) (y := y) (by unfold block at h; grind))
  by_cases hl : bar (span a) (x - 1) y <;> by_cases hr : bar (span a) x y <;>
    simp only [block, hl, hr, not_true, not_false_eq_true, false_and, true_and, or_false,
      false_or] at h ⊢
  · exact strand_degree rfl rfl F.lr.ne F.lv.ne F.rv.ne F.l.ne F.r.ne ⟨v, h⟩
  · exact strand_degree rfl rfl F.lv.ne F.lr.ne F.rv.symm.ne F.l.ne F.v.ne ⟨v, h⟩
  · exact strand_degree rfl rfl F.rv.ne F.lr.symm.ne F.lv.symm.ne F.r.ne F.v.ne ⟨v, h⟩

/-- The route uses only finitely many flags despite the unbounded point type. -/
theorem route_finite : (route a d).support.Finite := by
  let b := 6 * span a + 40
  let S := Set.Iic b ×ˢ Set.Iic b
  have hs : S.Finite := (Set.finite_Iic b).prod (Set.finite_Iic b)
  apply (hs.prod hs).subset
  rintro ⟨⟨x,y⟩, q⟩ ⟨v, hv⟩
  have h : block (span a) d x y ((x,y),q) v := (route_adj a d).mp hv
  have ha : bar (span a) (x - 1) y ∨ bar (span a) x y := by unfold block at h; grind
  have he : ((x,y),q) = west x y ∨ ((x,y),q) = east x y ∨ ((x,y),q) = pole x y := by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> unfold strand at h <;> grind
  change (x ≤ b ∧ y ≤ b) ∧ q.1 ≤ b ∧ q.2 ≤ b
  unfold bar at ha
  simp only [west, east, pole, Prod.mk.injEq, true_and] at he
  dsimp only [b]
  split at he <;> rcases he with rfl | rfl | rfl <;> simp only <;> omega

/-- Each horizontal bar is an edge of the route. -/
theorem route_bar {x y : ℕ} (h : bar (span a) x y) :
    (route a d).Adj (east x y) (west (x + 1) y) := by
  have H := exits a d (x := x) (y := y) (u := east x y) (.inr (.inl ⟨rfl, h⟩))
  rw [route_adj]; exact H

/-- The vertical link is present at each turn. -/
theorem route_turn {x y : ℕ} (h : turn (span a) x y) :
    (route a d).Adj (pole x y) (pole x y).swap :=
  (route_adj a d).mpr (exits a d (x := x) (y := y) (.inr (.inr ⟨rfl, h⟩)))

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
