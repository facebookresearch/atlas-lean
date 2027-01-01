/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Ear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A path of pairs from a triangulated polygon

Consider a clockwise triangulation with distinct vertices, a paired
base, and a positive even number of intermediate vertices. Assume
the negated signed doubled area is at most `t` and each clockwise
triangle on these vertices of cost at most `t` contains two mates.
At the base triangle, two nonempty subpaths would both need the
mate of its third vertex. Distinctness rules this out. Evenness
leaves a second triangle, which removes the other endpoint of the
base and exposes the next pair.

This argument gives the two boundary lists in opposite orders, together
with a lower bound charging two triangles to each successive link.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {a b c x y : V} {l r u v : List (V)} {m : (V) → V} {t : ℝ}

/-- The two vertices name each other under the map `m`. -/
def Mates (m : (V) → V) (a b : V) : Prop := m a = b ∧ m b = a

/-- Every strictly clockwise triangle from the list with absolute twice
area at most `t` contains two mates. -/
def Paired (m : (V) → V) (t : ℝ) (l : List (V)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, turn x y z < 0 → -turn x y z ≤ t →
    Mates m x y ∨ Mates m y z ∨ Mates m z x

/-- Read the first endpoints in order and the second endpoints in reverse. -/
def rails (ps : List (D)) := ps.map Prod.fst ++ (ps.map Prod.snd).reverse

/-- Smaller of the two sums of absolute doubled triangle areas obtained
by splitting the quadrilateral in the order `p.1, q.1, q.2, p.2`. -/
def toll (p q : D) : ℝ :=
  min (|turn p.1 q.1 p.2| + |turn q.1 q.2 p.2|)
      (|turn p.1 q.2 p.2| + |turn p.1 q.1 q.2|)

/-- Sum of successive link costs starting at `p`. -/
def cost (p : D) : List (D) → ℝ
  | [] => 0
  | q :: ps => toll p q + cost q ps

/-- The condition on affordable triangles passes to subcollections of vertices. -/
theorem Paired.subset (h : Paired m t l) (hr : r ⊆ l) : Paired m t r :=
  fun x hx y hy z hz => h x (hr hx) y (hr hy) z (hr hz)

private theorem caps (h₁ : Fill (-1) a l b) (h₂ : Fill (-1) b r c)
    (ht : 0 < -1 * turn a b c) (h : -area a (l ++ b :: r) c ≤ t) :
    -area a l b ≤ t ∧ -area b r c ≤ t ∧ -turn a b c ≤ t := by
  rw [area_split] at h
  have hl := h₁.area_sign
  have hr := h₂.area_sign
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem third (h : Fill (-1) a l b) (hn : l ≠ [])
    (hp : Paired m t (a :: b :: l)) (ht : -area a l b ≤ t) (hab : ¬Mates m a b) :
    ∃ x ∈ l, Mates m a x ∨ Mates m b x := by
  cases h with
  | nil => contradiction
  | @split x c z u v left right sign =>
    have h₀ := (caps left right sign ht).2.2
    refine ⟨c, by simp, ?_⟩
    rcases hp a (by simp) c (by simp) b (by simp) (by linarith) h₀ with h | h | h
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact (hab h.symm).elim

private theorem unique_side (h : Fill (-1) a l x) (h' : Fill (-1) x r b)
    (sign : 0 < -1 * turn a x b) (hm : Mates m a b)
    (hd : (a :: b :: (l ++ x :: r)).Nodup)
    (hp : Paired m t (a :: b :: (l ++ x :: r))) (ht : -area a (l ++ x :: r) b ≤ t) :
    l = [] ∨ r = [] := by
  obtain ⟨hl, hr, _⟩ := caps h h' sign ht
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hd
  obtain ⟨⟨_, hal, hax, har⟩, ⟨hbl, hbx, hbr⟩, hrest⟩ := hd
  by_contra! hn
  have h₁ : ¬Mates m a x := fun he => hbx (hm.1.symm.trans he.1)
  have h₂ : ¬Mates m x b := fun he => hax (hm.2.symm.trans he.2)
  obtain ⟨y, hy, hy'⟩ := third h hn.1 (hp.subset (by
    intro p h
    simp only [List.mem_cons, List.mem_append] at h ⊢
    tauto)) hl h₁
  obtain ⟨z, hz, hz'⟩ := third h' hn.2 (hp.subset (by
    intro p h
    simp only [List.mem_cons, List.mem_append] at h ⊢
    tauto)) hr h₂
  have hyx := hy'.resolve_left (fun he => hbl ((hm.1.symm.trans he.1).symm ▸ hy))
  have hzx := hz'.resolve_right (fun he => har ((hm.2.symm.trans he.1).symm ▸ hz))
  exact (List.nodup_append.mp hrest).2.2 y hy z (List.mem_cons_of_mem _ hz)
    (hyx.1.symm.trans hzx.1)

private theorem blocked (h : Fill (-1) a l b) (hp : Paired m t (a :: b :: l))
    (ht : -area a l b ≤ t) (ha : m a ∉ b :: l) (hb : m b ∉ l) : l = [] := by
  by_contra hn
  obtain ⟨x, hx, hm⟩ := third h hn hp ht (fun e => ha (by rw [e.1]; simp))
  rcases hm with h' | h'
  · exact ha (List.mem_cons_of_mem _ (by rwa [h'.1]))
  · exact hb (by rwa [h'.1])

private def Peel (m : (V) → V) (a b : V) (l : List (V)) : Prop :=
  ∃ x y u, l = x :: (u ++ [y]) ∧ Mates m x y ∧ Fill (-1) x u y ∧
    toll (a, b) (x, y) - area x u y ≤ -area a l b

private theorem peel_left (h : Fill (-1) x r b) (sign : 0 < -1 * turn a x b)
    (hm : Mates m a b) (hn : r ≠ []) (hd : (a :: b :: x :: r).Nodup)
    (hp : Paired m t (a :: b :: x :: r)) (ht : -area a (x :: r) b ≤ t) :
    Peel m a b (x :: r) := by
  have hr := (caps (.nil a x) h sign ht).2.1
  cases h with
  | nil => contradiction
  | @split p y q u v left right h₁ =>
    obtain ⟨_, hv, hy⟩ := caps left right h₁ hr
    have hy' := hp x (by simp) y (by simp) b (by simp) (by linarith) hy
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hd
    obtain ⟨⟨_, hax, _, hay, hav⟩, ⟨hbx, _⟩, ⟨_, _, hxv⟩, _⟩ := hd
    have hxy : Mates m x y := by
      rcases hy' with h' | h' | h'
      · exact h'
      · exact (hay (hm.2.symm.trans h'.2)).elim
      · exact (hax (hm.2.symm.trans h'.1)).elim
    have hv' : v = [] := by
      apply blocked right (hp.subset (by
        intro p h
        simp only [List.mem_cons, List.mem_append] at h ⊢
        tauto)) hv
      · rw [hxy.2]
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm hbx, hxv⟩
      · rw [hm.2]; exact hav
    subst v
    refine ⟨x, y, u, rfl, hxy, left, ?_⟩
    rw [show area a (x :: (u ++ [y])) b =
      area a [] x + area x (u ++ [y]) b + turn a x b from area_split a x b [] _,
      area_split, area_nil, area_nil]
    have he := min_le_left (|turn a x b| + |turn x y b|) (|turn a y b| + |turn a x y|)
    rw [abs_of_neg (show turn a x b < 0 by linarith),
      abs_of_neg (show turn x y b < 0 by linarith)] at he
    unfold toll
    dsimp only
    rw [abs_of_neg (show turn a x b < 0 by linarith),
      abs_of_neg (show turn x y b < 0 by linarith)]
    linarith only [he]

private theorem peel_right (h : Fill (-1) a l y) (sign : 0 < -1 * turn a y b)
    (hm : Mates m a b) (hn : l ≠ []) (hd : (a :: b :: (l ++ [y])).Nodup)
    (hp : Paired m t (a :: b :: (l ++ [y]))) (ht : -area a (l ++ [y]) b ≤ t) :
    Peel m a b (l ++ [y]) := by
  have hl := (caps h (.nil y b) sign ht).1
  cases h with
  | nil => contradiction
  | @split p x q u v h₁ h₂ hs =>
    obtain ⟨hu, _, hx⟩ := caps h₁ h₂ hs hl
    have hx' := hp a (by simp) x (by simp) y (by simp) (by linarith) hx
    have hd' := hd
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hd
    obtain ⟨_, ⟨⟨hbu, hbx, _⟩, hby⟩, _⟩ := hd
    have hxy : Mates m x y := by
      rcases hx' with h' | h' | h'
      · exact (hbx (hm.1.symm.trans h'.1)).elim
      · exact h'
      · exact (hby (hm.1.symm.trans h'.2)).elim
    have hu' : u = [] := by
      apply blocked h₁ (hp.subset (by
        intro p h
        simp only [List.mem_cons, List.mem_append] at h ⊢
        tauto)) hu
      · rw [hm.1]
        simp [hbx, hbu]
      · rw [hxy.1]
        have h₀ := (List.nodup_append.mp (List.nodup_cons.mp
          (List.nodup_cons.mp hd').2).2).2.2
        exact fun h => h₀ y (List.mem_append_left _ h) y (by simp) rfl
    subst u
    refine ⟨x, y, v, rfl, hxy, h₂, ?_⟩
    rw [area_split, area_split, area_nil, area_nil]
    have he := min_le_right (|turn a x b| + |turn x y b|) (|turn a y b| + |turn a x y|)
    rw [abs_of_neg (show turn a y b < 0 by linarith),
      abs_of_neg (show turn a x y < 0 by linarith)] at he
    unfold toll
    dsimp only
    rw [abs_of_neg (show turn a y b < 0 by linarith),
      abs_of_neg (show turn a x y < 0 by linarith)]
    linarith only [he]

private theorem peel (h : Fill (-1) a l b) (hm : Mates m a b) (hn : l ≠ [])
    (he : l.length % 2 = 0) (hd : (a :: b :: l).Nodup)
    (hp : Paired m t (a :: b :: l)) (ht : -area a l b ≤ t) : Peel m a b l := by
  cases h with
  | nil => contradiction
  | @split _ x _ u v left right sign =>
    rcases unique_side left right sign hm hd hp ht with h | h
    · subst u
      exact peel_left right sign hm (by intro h; simp [h] at he) hd hp ht
    · subst v
      exact peel_right left sign hm (by intro h; simp [h] at he) hd hp ht

/-- The lesser of the two sums of absolute doubled triangle areas is nonnegative. -/
theorem toll_nonneg (p q : D) : 0 ≤ toll p q :=
  le_min (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The next pair brackets the remaining two lists of endpoints. -/
theorem rails_cons (p : D) (ps : List (D)) :
    rails (p :: ps) = p.1 :: (rails ps ++ [p.2]) := by simp [rails]

/-- The two lists of endpoints contain twice as many entries as there are pairs. -/
theorem rails_length (ps : List (D)) : (rails ps).length = 2 * ps.length := by
  simp [rails, two_mul]

/-- Suppose a clockwise triangulation has a paired base, no repeated
vertices, and an even number of intermediate vertices. If the negated
signed twice area is at most `t` and each clockwise triangle on the
vertices of cost at most `t` contains a pair, the intermediate vertices
run along opposite sides of an ordered list of pairs. The link costs
from the base sum to at most the negated signed twice area. -/
theorem Fill.pairs (h : Fill (-1) a l b) (hm : Mates m a b) (he : l.length % 2 = 0)
    (hd : (a :: b :: l).Nodup) (hp : Paired m t (a :: b :: l)) (ht : -area a l b ≤ t) :
    ∃ ps, l = rails ps ∧ (∀ p ∈ ps, Mates m p.1 p.2) ∧ cost (a, b) ps ≤ -area a l b := by
  induction l using WellFounded.induction (measure (List.length (α := V))).wf generalizing a b with
  | h l ih =>
    by_cases hn : l = []
    · subst l
      exact ⟨[], rfl, by simp, by simp [cost, area_nil]⟩
    obtain ⟨x, y, u, rfl, hxy, hf, hl⟩ := peel h hm hn he hd hp ht
    have he' : u.length % 2 = 0 := by
      simp only [List.length_cons, List.length_append, List.length_nil] at he
      omega
    have hp' : Paired m t (x :: y :: u) := hp.subset (by
      intro p hh
      simp only [List.mem_cons, List.mem_append] at hh ⊢
      tauto)
    have hd' : (x :: y :: u).Nodup := by
      have hu := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
      simpa using ((List.perm_middle (a := y) (l₁ := u) (l₂ := [])).cons x).nodup hu
    have ht' : -area x u y ≤ t := by linarith [toll_nonneg (a, b) (x, y)]
    obtain ⟨ps, hu, hps, hc⟩ := ih u (show u.length < (x :: (u ++ [y])).length by simp)
      hf hxy he' hd' hp' ht'
    refine ⟨(x, y) :: ps, by rw [rails_cons, hu], ?_, ?_⟩
    · intro p hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hxy
      · exact hps _ hmem'
    · rw [cost]
      linarith only [hc, hl]

/-- For a distinct list in general position, suppose the first two
vertices are mates and all remaining vertices are strictly to the
right of that first directed edge. Suppose there is a positive even
number of remaining vertices. If the boundary is clear, its signed
twice area is at least `-t`, and every clockwise triangle on these
vertices of cost at most `t` contains a pair, the remaining list is
the two rails of a sequence of pairs with total link cost at most `t`,
starting at the reversed first edge. -/
theorem ordered_pairs (hn : l ≠ []) (he : l.length % 2 = 0)
    (hd : (b :: a :: l).Nodup) (hg : General (b :: a :: l))
    (hc : Clear (edges (b :: a :: l))) (hr : ∀ p ∈ l, turn b a p < 0)
    (hm : Mates m a b) (hp : Paired m t (b :: a :: l))
    (ht : -t ≤ total (edges (b :: a :: l))) :
    ∃ ps, l = rails ps ∧ (∀ p ∈ ps, Mates m p.1 p.2) ∧ cost (a, b) ps ≤ t := by
  have hf := clockwise hn hd hg hc hr
  have hs : -area a l b ≤ t := by
    have hv := (rotate (b :: a :: l) 1).map term
    rw [area_eq, total]
    have hh := hv.sum_eq
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append] at hh
    unfold total at ht
    rw [hh]
    linarith
  have hs' := List.Perm.swap a b l
  obtain ⟨ps, hps, hh, hcost⟩ :=
    hf.pairs hm he (hs'.nodup hd) (hp.subset hs'.symm.subset) hs
  exact ⟨ps, hps, hh, hcost.trans hs⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary
