/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to shortest total path length spanning tree

Represent a choice of colour by grouping leaves under the same child of a root. Many pendant
vertices at the root force every child to be attached directly. In the resulting tree, the
only variable part of the distance sum counts pairs of leaves with a common parent. Repeated
copies of each vertex make this reward large enough to enforce all edge tests at once.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open GraphColoring.Hardness GraphColoring.Transducer
open SimpleGraph

private abbrev V (d : ℕ) (B L : Type) := Fin 1 ⊕ Fin d ⊕ B ⊕ L

section Tree

variable {d : ℕ} {B L : Type}

private abbrev root : V d B L := .inl 0
private abbrev pin (i : Fin d) : V d B L := .inr (.inl i)
private abbrev hub (b : B) : V d B L := .inr (.inr (.inl b))
private abbrev tip (l : L) : V d B L := .inr (.inr (.inr l))

private def arc (R : L → B → Prop) : V d B L → V d B L → Prop
  | .inl _, .inr (.inl _) => True
  | .inl _, .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr l)), .inr (.inr (.inl b)) => R l b
  | _, _ => False

private def net (d : ℕ) (R : L → B → Prop) : SimpleGraph (V d B L) :=
  SimpleGraph.fromRel (arc R)

-- There are d pins adjacent only to the root, b hubs and l tips. In a height-two tree
-- with every hub adjacent to the root and parents f for the tips, the unordered cost is
-- d² + d(2b + 3l) + b² + 3bl + 2l² - l - score f. Count ordered pairs in the proof.
private def variableCost (b l : ℕ) := b * b + 3 * b * l + 2 * l * l
private def pins (b l k : ℕ) := variableCost b l + l + k + 1
private def limit (b l k : ℕ) :=
  let d := pins b l k
  d * d + d * (2 * b + 3 * l) + variableCost b l - (l + k)

private noncomputable def cost {X : Type} [Fintype X] (T : SimpleGraph X) :=
  ∑ x, ∑ y, T.dist x y

private def score [Fintype L] [DecidableEq B] (f : L → B) :=
  ∑ x, ∑ y, if f x = f y then 1 else 0

private theorem first_step {X : Type} {T : SimpleGraph X} (hc : T.Connected) {x y : X}
    (hne : x ≠ y) : ∃ z, T.Adj x z ∧ T.dist z y + 1 = T.dist x y := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h w =>
    refine ⟨z, h, ?_⟩
    have hk := hc.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr h] at hk
    have := dist_le w
    rw [Walk.length_cons] at hw
    omega

private theorem pin_only {R : L → B → Prop} {T : SimpleGraph (V d B L)} (hs : T ≤ net d R)
    {i : Fin d} {x} (h : T.Adj (pin i) x) : x = root := by
  have := (fromRel_adj _ _ _).mp (hs h) |>.2
  rcases x with a | i | b | l
  · exact congrArg Sum.inl (Subsingleton.elim a 0)
  all_goals simp [arc] at this

private theorem tip_only {R : L → B → Prop} {T : SimpleGraph (V d B L)} (hs : T ≤ net d R)
    {l : L} {x} (h : T.Adj (tip l) x) : ∃ b, x = hub b ∧ R l b := by
  have := (fromRel_adj _ _ _).mp (hs h) |>.2
  rcases x with a | i | b | y
  · simp [arc] at this
  · simp [arc] at this
  · exact ⟨b, rfl, this.resolve_right id⟩
  · simp [arc] at this

private theorem pin_dist {R : L → B → Prop} {T : SimpleGraph (V d B L)} (hs : T ≤ net d R)
    (hc : T.Connected) (i : Fin d) {x} (hne : pin i ≠ x) :
    T.dist (pin i) x = T.dist root x + 1 := by
  obtain ⟨z, hz, hd⟩ := first_step hc hne
  rwa [pin_only hs hz, eq_comm] at hd

private def star (d : ℕ) (f : L → B) := net d (fun l b => f l = b)

private theorem star_le {f : L → B} {T : SimpleGraph (V d B L)}
    (hp : ∀ i, T.Adj root (pin i)) (hh : ∀ b, T.Adj root (hub b))
    (ht : ∀ l, T.Adj (tip l) (hub (f l))) : star d f ≤ T := by
  have h : ∀ x y : V d B L, arc (fun l b => f l = b) x y → T.Adj x y := by
    rintro (a | i | b | l) (a' | j | c | m) he <;> try contradiction
    · simpa [root, Subsingleton.elim a 0, pin] using hp j
    · simpa [root, Subsingleton.elim a 0, hub] using hh c
    · change f l = c at he
      exact he ▸ ht l
  intro x y ha
  rcases ha.2 with he | he
  · exact h x y he
  · exact (h y x he).symm

private theorem star_connected (d : ℕ) (f : L → B) : (star d f).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  have hh (b : B) : (star d f).Adj root (hub b) := ⟨by simp [root, hub], Or.inl trivial⟩
  rintro (a | i | b | l)
  · rw [Subsingleton.elim a 0]
  · exact Adj.reachable (G := star d f) ⟨by simp [root], Or.inl trivial⟩
  · exact (hh b).reachable
  · exact (hh (f l)).reachable.trans (Adj.reachable (G := star d f)
      ⟨by simp [hub], Or.inr rfl⟩)

private theorem tip_dist {f : L → B} {T : SimpleGraph (V d B L)} (hs : T ≤ star d f)
    (hc : T.Connected) (l : L) {x} (hne : tip l ≠ x) :
    T.dist (tip l) x = T.dist (hub (f l)) x + 1 := by
  obtain ⟨z, hz, hd⟩ := first_step hc hne
  obtain ⟨b, rfl, rfl⟩ := tip_only hs hz
  exact hd.symm

private theorem star_tree (d : ℕ) (f : L → B) : (star d f).IsTree := by
  refine isTree_of_minimal_connected ⟨star_connected d f, ?_⟩
  intro T hc hs
  apply star_le
  · intro i
    rw [adj_comm, ← dist_eq_one_iff_adj, pin_dist hs hc i (by simp [root, pin]), dist_self]
  · intro b
    obtain ⟨z, hz, hd⟩ := first_step hc (x := hub b) (y := root) (by simp [root, hub])
    have ha := (hs hz).2
    rcases z with a | i | b' | l
    · rw [Subsingleton.elim a 0] at hz; exact hz.symm
    · simp [arc] at ha
    · simp [arc] at ha
    · obtain ⟨c, he, he'⟩ := tip_only hs hz.symm
      have h : f l = b := he'.trans (by simpa [hub] using he.symm)
      have hl := tip_dist hs hc l (x := root) (by simp [root, tip])
      rw [h] at hl
      change T.dist (tip l) root + 1 = T.dist (hub b) root at hd
      omega
  · intro l
    obtain ⟨z, hz, _⟩ := first_step hc (x := tip l) (y := root) (by simp [root, tip])
    obtain ⟨b, rfl, rfl⟩ := tip_only hs hz
    exact hz

private theorem spoke {R : L → B → Prop} {T : SimpleGraph (V d B L)} (hs : T ≤ net d R)
    (hh : ∀ b, T.Adj root (hub b)) (ht : T.IsTree) :
    ∃ f : L → B, (∀ l, R l (f l)) ∧ T = star d f := by
  have hc := ht.connected
  have hex (l : L) : ∃ b, R l b ∧ T.Adj (tip l) (hub b) := by
    obtain ⟨z, hz, _⟩ := first_step hc (x := tip l) (y := root) (by simp [root, tip])
    obtain ⟨b, rfl, hb⟩ := tip_only hs hz
    exact ⟨b, hb, hz⟩
  choose f hf he using hex
  have hp (i : Fin d) : T.Adj root (pin i) := by
    rw [adj_comm, ← dist_eq_one_iff_adj, pin_dist hs hc i (by simp [root, pin]), dist_self]
  have h := star_le hp hh he
  exact ⟨f, hf, le_antisymm ((isTree_iff_minimal_connected.mp ht).le_of_le
    (star_connected d f) h) h⟩

private noncomputable def block {X Y Z : Type} [Fintype X] [Fintype Y]
    (T : SimpleGraph Z) (a : X → Z) (b : Y → Z) := ∑ i, ∑ j, T.dist (a i) (b j)

private theorem swap_block {X Y Z : Type} [Fintype X] [Fintype Y]
    (T : SimpleGraph Z) (a : X → Z) (b : Y → Z) : block T a b = block T b a := by
  unfold block
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => dist_comm

private theorem diagonal_block {X Z : Type} [Fintype X] (T : SimpleGraph Z) (a : X → Z)
    (h : ∀ i j, i ≠ j → T.dist (a i) (a j) = 2) :
    block T a a + 2 * Fintype.card X = 2 * Fintype.card X * Fintype.card X := by
  classical
  have he (i j : X) : T.dist (a i) (a j) + (if i = j then 2 else 0) = 2 := by
    by_cases hij : i = j
    · simp [hij]
    · simp [h i j hij, hij]
  have hh := congrArg (fun g : X → X → ℕ => ∑ i, ∑ j, g i j) (funext fun i => funext (he i))
  simp [Finset.sum_add_distrib] at hh
  unfold block
  nlinarith

variable [Fintype B] [Fintype L]

private theorem expand_cost (T : SimpleGraph (V d B L)) :
    cost T = block T pin pin + block T hub hub + block T tip tip +
      2 * ((∑ i, T.dist root (pin i)) + (∑ b, T.dist root (hub b)) +
        (∑ l, T.dist root (tip l)) + block T pin hub + block T pin tip + block T tip hub) := by
  have h₁ := swap_block T hub pin
  have h₂ := swap_block T tip pin
  have h₃ := swap_block T hub tip
  simp only [cost, V, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_add_distrib,
    dist_self, block, pin, root, hub, tip] at h₁ h₂ h₃ ⊢
  simp_rw [dist_comm (v := (Sum.inl 0 : V d B L))]
  omega

private theorem pin_cost {R : L → B → Prop} {T : SimpleGraph (V d B L)} (hs : T ≤ net d R)
    (hc : T.Connected) :
    cost T = 2 * (d * d + d * (Fintype.card B + Fintype.card L) +
      (d + 1) * ((∑ b, T.dist root (hub b)) + ∑ l, T.dist root (tip l))) +
        block T hub hub + block T tip tip + 2 * block T tip hub := by
  have hp (i : Fin d) : T.dist root (pin i) = 1 := by
    rw [dist_comm, pin_dist hs hc i (by simp [pin, root]), dist_self]
  have hpp := diagonal_block T pin (fun i j h => by
    rw [pin_dist hs hc i (by simp [pin, h]), hp])
  rw [Fintype.card_fin] at hpp
  have hph : block T pin hub = d * ((∑ b, T.dist root (hub b)) + Fintype.card B) := by
    simp [block, fun i b => pin_dist hs hc i (x := hub b) (by simp [pin, hub]),
      Finset.sum_add_distrib]
  have hpt : block T pin tip = d * ((∑ l, T.dist root (tip l)) + Fintype.card L) := by
    simp [block, fun i l => pin_dist hs hc i (x := tip l) (by simp [pin, tip]),
      Finset.sum_add_distrib]
  rw [expand_cost, hph, hpt]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  nlinarith

private theorem force_spokes {k : ℕ} {R : L → B → Prop} {T : SimpleGraph (V d B L)}
    (hd : d = pins (Fintype.card B) (Fintype.card L) k) (hs : T ≤ net d R)
    (hc : T.Connected) (hb : cost T ≤ 2 * limit (Fintype.card B) (Fintype.card L) k) :
    ∀ b, T.Adj root (hub b) := by
  intro b
  by_contra h
  have hhub : Fintype.card B < ∑ i, T.dist root (hub i) := by
    have he : (∑ _i : B, (1 : ℕ)) < ∑ i, T.dist root (hub i) := by
      apply Finset.sum_lt_sum
      · exact fun i _ => hc.pos_dist_of_ne (by simp [root, hub])
      · exact ⟨b, Finset.mem_univ _, hc.one_lt_dist_of_ne_of_not_adj (by simp [root, hub]) h⟩
    simpa using he
  have htip : 2 * Fintype.card L ≤ ∑ i, T.dist root (tip i) := by
    have he : (∑ _i : L, (2 : ℕ)) ≤ ∑ i, T.dist root (tip i) := by
      exact Finset.sum_le_sum fun i _ => hc.one_lt_dist_of_ne_of_not_adj
        (by simp [root, tip]) (fun he => by simpa [arc] using (hs he).2)
    simpa [mul_comm] using he
  rw [pin_cost hs hc] at hb
  unfold limit at hb
  rw [← hd] at hb
  have hlt : variableCost (Fintype.card B) (Fintype.card L) < d := by rw [hd, pins]; omega
  have hl := Nat.mul_le_mul_left d (Nat.add_le_add hhub htip)
  have hb' := Nat.sub_le (d * d + d * (2 * Fintype.card B + 3 * Fintype.card L) +
    variableCost (Fintype.card B) (Fintype.card L)) (Fintype.card L + k)
  nlinarith

variable [DecidableEq B]

private theorem star_cost (d : ℕ) (f : L → B) :
    cost (star d f) + 2 * (Fintype.card L + score f) =
      2 * (d * d + d * (2 * Fintype.card B + 3 * Fintype.card L) +
        variableCost (Fintype.card B) (Fintype.card L)) := by
  classical
  let T := star d f
  have hc := star_connected d f
  have hh (b : B) : T.dist root (hub b) = 1 :=
    dist_eq_one_iff_adj.mpr ⟨by simp [root, hub], Or.inl trivial⟩
  have ht (l : L) : T.dist root (tip l) = 2 := by
    rw [dist_comm, tip_dist le_rfl hc l (by simp [root, tip]), dist_comm, hh]
  have hh' (b c : B) (hne : b ≠ c) : T.dist (hub b) (hub c) = 2 := by
    have hlo := hc.one_lt_dist_of_ne_of_not_adj (u := hub b) (v := hub c)
      (by simp [hub, hne]) (fun h => by simpa [arc] using h.2)
    have hhi := hc.dist_triangle (u := hub b) (v := root) (w := hub c)
    change T.dist (hub b) (hub c) ≤ T.dist (hub b) root + T.dist root (hub c) at hhi
    rw [dist_comm (u := hub b) (v := root), hh, hh] at hhi
    exact le_antisymm hhi hlo
  have hth (l : L) (b : B) : T.dist (tip l) (hub b) + (if f l = b then 2 else 0) = 3 := by
    rw [tip_dist le_rfl hc l (by simp [tip, hub])]
    by_cases h : f l = b
    · simp [h]
    · rw [ite_eq_right h, hh' _ _ h]
  have htt (l m : L) : T.dist (tip l) (tip m) + (if f l = f m then 2 else 0) +
      (if l = m then 2 else 0) = 4 := by
    by_cases h : l = m
    · simp [h]
    rw [ite_eq_right h, dist_comm, tip_dist le_rfl hc m (by simp [tip, Ne.symm h]), dist_comm]
    have he := hth l (f m)
    dsimp only [T] at he
    omega
  have h₁ := diagonal_block T hub hh'
  have h₂ : block T tip hub + 2 * Fintype.card L = 3 * Fintype.card B * Fintype.card L := by
    have h := congrArg (fun g : L → B → ℕ => ∑ i, ∑ j, g i j) (funext fun i => funext (hth i))
    simp [Finset.sum_add_distrib] at h
    unfold block
    nlinarith
  have h₃ : block T tip tip + 2 * score f + 2 * Fintype.card L =
      4 * Fintype.card L * Fintype.card L := by
    have h := congrArg (fun g : L → L → ℕ => ∑ i, ∑ j, g i j) (funext fun i => funext (htt i))
    simp [Finset.sum_add_distrib] at h
    unfold block score
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    nlinarith
  change cost T + _ = _
  rw [pin_cost (T := T) (R := fun l b => f l = b) le_rfl hc]
  simp only [hh, ht, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, variableCost]
  nlinarith

private theorem limit_pos (b l k : ℕ) : 0 < limit b l k := by
  have hp : l + k < pins b l k := by unfold pins; omega
  unfold limit
  apply Nat.sub_pos_of_lt
  exact lt_of_lt_of_le hp (le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < pins b l k))
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem tree_iff (R : L → B → Prop) (k b l : ℕ)
    (hb : Fintype.card B = b) (hl : Fintype.card L = l) :
    (∃ T ≤ net (pins b l k) R, T.IsTree ∧ cost T ≤ 2 * limit b l k) ↔
    ∃ f : L → B, (∀ l, R l (f l)) ∧ k ≤ score f := by
  subst b l
  let d := pins (Fintype.card B) (Fintype.card L) k
  have he (f : L → B) : cost (star d f) ≤ 2 * limit (Fintype.card B) (Fintype.card L) k ↔
      k ≤ score f := by
    have hp := limit_pos (Fintype.card B) (Fintype.card L) k
    have hw := star_cost d f
    dsimp only [limit, d] at hp hw ⊢
    omega
  constructor
  · rintro ⟨T, hs, ht, h⟩
    obtain ⟨f, hf, rfl⟩ := spoke hs (force_spokes rfl hs ht.connected h) ht
    exact ⟨f, hf, (he f).mp h⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨star d f, star_le (fun _ => ⟨by simp [root, pin], Or.inl trivial⟩)
      (fun _ => ⟨by simp [root, hub], Or.inl trivial⟩)
      (fun l => ⟨by simp [tip, hub], Or.inl (hf l)⟩), star_tree d f, (he f).mpr h⟩

end Tree

private abbrev Edges := List (ℕ × ℕ)
private abbrev Hubs (n : ℕ) := Fin n × Fin 3
private abbrev Tests (es : Edges) := Fin es.length × Fin 3
-- Each test (edge, colour) can choose either endpoint, but not that colour. A single
-- copy matching all test choices is therefore a proper colouring. With m tests the
-- test-test contribution is at most m², less than the number of copies.
private def copies (m : ℕ) := m * m + 1
private abbrev Tips (n : ℕ) (es : Edges) :=
  (Fin (copies (es.length * 3)) × Fin n) ⊕ Tests es
private def reward (n m : ℕ) := n * copies m * copies m + 2 * copies m * m

private def allowed (n : ℕ) (es : Edges) : Tips n es → Hubs n → Prop
  | .inl (_, i), b => i = b.1
  | .inr (j, a), b => b.2 ≠ a ∧ (b.1.val = (es.get j).1 ∨ b.1.val = (es.get j).2)

-- In a fixed copy, at most one vertex can match the given hub.
private theorem sum_hits {n : ℕ} (g : Fin n → Hubs n) (hg : ∀ i, i = (g i).1) (b : Hubs n) :
    (∑ i, if g i = b then 1 else 0) = if g b.1 = b then 1 else 0 := by
  apply Finset.sum_eq_single_of_mem b.1 (Finset.mem_univ _)
  intro i _ hi
  exact ite_eq_right fun h => hi ((hg i).trans (congrArg Prod.fst h))

private theorem score_split {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (f : X ⊕ Y → Z) : score f = score (fun x => f (.inl x)) + score (fun y => f (.inr y)) +
      2 * ∑ x, ∑ y, if f (.inl x) = f (.inr y) then 1 else 0 := by
  have h : (∑ y, ∑ x, if f (.inr y) = f (.inl x) then 1 else 0) =
      ∑ x, ∑ y, if f (.inl x) = f (.inr y) then 1 else 0 := by
    rw [Finset.sum_comm]
    simp_rw [eq_comm (a := f (.inr _))]
  simp only [score, Fintype.sum_sum_type, Finset.sum_add_distrib, h]
  ring

private theorem score_bound {X Z : Type} [Fintype X] [DecidableEq Z] (f : X → Z) :
    score f ≤ Fintype.card X * Fintype.card X := by
  calc
    score f ≤ ∑ _x : X, ∑ _y : X, (1 : ℕ) := by
      unfold score
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split <;> decide
    _ = _ := by simp

private theorem copies_score {a n : ℕ} (g : Fin a × Fin n → Hubs n)
    (hg : ∀ r i, i = (g (r, i)).1) :
    score g = ∑ r, ∑ i, ∑ s, if g (s, i) = g (r, i) then 1 else 0 := by
  simp only [score, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun s _ => ?_
  simp_rw [eq_comm (a := g (r, i))]
  exact (sum_hits (fun j => g (s, j)) (hg s) (g (r, i))).trans (by rw [← hg r i])

private theorem copies_cross {a n : ℕ} {Y : Type} [Fintype Y] (g : Fin a × Fin n → Hubs n)
    (hg : ∀ r i, i = (g (r, i)).1) (t : Y → Hubs n) :
    (∑ x, ∑ y, if g x = t y then 1 else 0) =
      ∑ r, ∑ y, if g (r, (t y).1) = t y then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => sum_hits (fun i => g (r, i)) (hg r) (t y)

-- If every copy misses a test, the loss on cross pairs exceeds all test-test rewards.
private theorem common_copy {n m : ℕ} {Y : Type} [Fintype Y] (hm : m = Fintype.card Y)
    (g : Fin (copies m) × Fin n → Hubs n) (hg : ∀ r i, i = (g (r, i)).1)
    (t : Y → Hubs n) (hs : reward n m ≤ score (Sum.elim g t)) :
    ∃ r, ∀ y, g (r, (t y).1) = t y := by
  subst m
  by_contra! h
  rw [score_split] at hs
  simp only [Sum.elim_inl, Sum.elim_inr] at hs
  erw [copies_score g hg, copies_cross g hg t] at hs
  let m := Fintype.card Y
  have hc : (∑ r, ∑ y, if g (r, (t y).1) = t y then 1 else 0) + copies m ≤ copies m * m := by
    have hrow (r : Fin (copies m)) :
        (∑ y, if g (r, (t y).1) = t y then 1 else 0) < ∑ _y : Y, (1 : ℕ) := by
      obtain ⟨y, hy⟩ := h r
      exact Finset.sum_lt_sum (fun _ _ => by split <;> decide)
        ⟨y, Finset.mem_univ _, by rw [ite_eq_right hy]; decide⟩
    simpa [Finset.sum_add_distrib, m] using Finset.sum_le_sum
      (s := Finset.univ) (fun r _ => Nat.succ_le_of_lt (hrow r))
  have hb : (∑ r, ∑ i, ∑ s, if g (s, i) = g (r, i) then 1 else 0) ≤ n * copies m * copies m := by
    calc
      _ ≤ ∑ _r : Fin (copies m), ∑ _i : Fin n, ∑ _s : Fin (copies m), (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => by split <;> decide
      _ = _ := by simp; ring
  unfold reward at hs
  dsimp only [m] at hb hc
  have ht := score_bound (fun y => t y)
  rw [mul_assoc 2] at hs
  have ha : Fintype.card Y * Fintype.card Y < copies (Fintype.card Y) := Nat.lt_succ_self _
  omega

private theorem score_iff (n : ℕ) (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ f : Tips n es → Hubs n, (∀ l, allowed n es l (f l)) ∧
      reward n (es.length * 3) ≤ score f) ↔ ∃ c, ColProper c es := by
  have hm : Fintype.card (Tests es) = es.length * 3 := by simp [Tests]
  constructor
  · rintro ⟨f, hf, hs⟩
    have hc : ∃ r, ∀ y : Tests es, f (.inl (r, (f (.inr y)).1)) = f (.inr y) := by
      apply common_copy hm.symm (fun x => f (.inl x)) (fun r i => hf (.inl (r, i)))
        (fun y => f (.inr y))
      rwa [show Sum.elim (fun x => f (.inl x)) (fun y => f (.inr y)) = f by
        funext x; cases x <;> rfl]
    obtain ⟨r, hr⟩ := hc
    let c (v : ℕ) := if h : v < n then (f (.inl (r, ⟨v, h⟩))).2 else 0
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    let y : Tests es := (j, c (es.get j).1)
    let b := f (.inr y)
    have h : b.2 ≠ c (es.get j).1 ∧ (b.1.val = (es.get j).1 ∨ b.1.val = (es.get j).2) :=
      hf (.inr y)
    have hb' : c b.1 = b.2 := by
      simp only [c, dite_eq_left b.1.isLt, Fin.eta]
      exact congrArg Prod.snd (hr y)
    apply h.1
    rw [← hb']
    rcases h.2 with ha | ha
    · rw [ha]
    · rw [ha, heq]
  · rintro ⟨c, hc⟩
    have chooseTest (y : Tests es) : ∃ i : Fin n,
        allowed n es (.inr y) (i, c i) := by
      obtain ⟨j, a⟩ := y
      have he := List.get_mem es j
      by_cases h : c (es.get j).1 = a
      · exact ⟨⟨_, (hb _ he).2⟩, fun h' => hc _ he (h.trans h'.symm), Or.inr rfl⟩
      · exact ⟨⟨_, (hb _ he).1⟩, h, Or.inl rfl⟩
    choose v hv using chooseTest
    let g (x : Fin (copies (es.length * 3)) × Fin n) : Hubs n := (x.2, c x.2)
    let t (y : Tests es) : Hubs n := (v y, c (v y))
    refine ⟨Sum.elim g t, ?_, ?_⟩
    · rintro (x | y)
      · exact rfl
      · exact hv y
    rw [score_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    erw [copies_score g (fun _ _ => rfl), copies_cross g (fun _ _ => rfl) t]
    simp only [g, t, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hm, reward]
    nlinarith [Nat.zero_le (score t)]

private def hubCount (n : ℕ) := n * 3
private def tipCount (n m : ℕ) := copies m * n + m
private def pinCount (n m : ℕ) := pins (hubCount n) (tipCount n m) (reward n m)
private def size (n m : ℕ) := 1 + (pinCount n m + (hubCount n + tipCount n m))

private def touches (es : Edges) (j i : ℕ) : Bool :=
  ((es.drop j).take 1).any fun e => decide (i = e.1) || decide (i = e.2)

private def accept (n : ℕ) (es : Edges) (e : ℕ × ℕ) : Bool :=
  let m := es.length * 3
  let base := 1 + pinCount n m
  let top := base + hubCount n
  let b := e.2 - base
  let l := e.1 - top
  let t := l - copies m * n
  (decide (e.1 = 0) && decide (0 < e.2) && decide (e.2 < top)) ||
    (decide (top ≤ e.1) && decide (base ≤ e.2) && decide (e.2 < top) &&
      if l < copies m * n then decide (l % n = b / 3)
      else decide (b % 3 ≠ t % 3) && touches es (t / 3) (b / 3))

private def make (n : ℕ) (es : Edges) : ShortestTotalPathLengthSpanningTreeInstance :=
  let m := es.length * 3
  let vs := List.range (size n m)
  (size n m, (vs ×ˢ vs).filter (accept n es), limit (hubCount n) (tipCount n m) (reward n m))

private theorem make_wf (n : ℕ) (es : Edges) : WellFormed (make n es) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, limit_pos _ _ _⟩
  rintro ⟨u, v⟩ he
  simp only [make, List.mem_filter, List.mem_product, List.mem_range] at he ⊢
  refine ⟨he.1.1, he.1.2, ?_⟩
  simp only [accept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  omega

private abbrev Vertices (n : ℕ) (es : Edges) :=
  V (pinCount n (es.length * 3)) (Hubs n) (Tips n es)

private def number (n : ℕ) (es : Edges) : Vertices n es ≃ Fin (size n (es.length * 3)) :=
  let tips := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let body := (Equiv.sumCongr finProdFinEquiv tips).trans finSumFinEquiv
  let rest := (Equiv.sumCongr (Equiv.refl _) body).trans finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl _) rest).trans finSumFinEquiv

private theorem tip_hub (n : ℕ) (es : Edges) (l : Tips n es) (b : Hubs n) :
    accept n es ((number n es (tip l)).val, (number n es (hub b)).val) = true ↔
      allowed n es l b := by
  let base := 1 + pinCount n (es.length * 3)
  let top := base + hubCount n
  let e : Tips n es ≃ Fin (tipCount n (es.length * 3)) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  have h₁ : (number n es (tip l)).val = top + (e l).val := by
    change 1 + (pinCount n (es.length * 3) + (hubCount n + (e l).val)) = _
    dsimp only [top, base]; omega
  have h₂ : (number n es (hub b)).val = base + (finProdFinEquiv b).val := by
    change 1 + (_ + (finProdFinEquiv b).val) = _
    dsimp only [base]; omega
  have hb := (finProdFinEquiv b).isLt
  change (finProdFinEquiv b).val < hubCount n at hb
  have h₀ : 0 < base := Nat.add_pos_left (by decide) _
  have ht : 0 < top := Nat.add_pos_left h₀ _
  have h₃ : base + (finProdFinEquiv b).val < top := Nat.add_lt_add_left hb base
  rw [h₁, h₂]
  simp only [accept, show 1 + pinCount n (es.length * 3) = base from rfl,
    show base + hubCount n = top from rfl, Nat.add_sub_cancel_left, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true, show ¬top + (e l).val = 0 by omega, false_and,
    false_or, Nat.le_add_right, h₃, true_and]
  have hdiv : (finProdFinEquiv b).val / 3 = b.1.val := by
    change (b.2.val + 3 * b.1.val) / 3 = _
    omega
  have hmod : (finProdFinEquiv b).val % 3 = b.2.val := by
    change (b.2.val + 3 * b.1.val) % 3 = _
    omega
  rw [hdiv, hmod]
  rcases l with ⟨r, i⟩ | ⟨j, a⟩
  · have h : (e (.inl (r, i))).val < copies (es.length * 3) * n :=
      (finProdFinEquiv (r, i)).isLt
    have hd : (e (.inl (r, i))).val % n = i.val := by
      change (i.val + n * r.val) % n = i.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    simp [h, hd, allowed, Fin.ext_iff]
  · have h : (e (.inr (j, a))).val = copies (es.length * 3) * n + (a.val + 3 * j.val) := rfl
    rw [h]
    simp [show ¬copies (es.length * 3) * n + (a.val + 3 * j.val) <
        copies (es.length * 3) * n by omega,
      show (a.val + 3 * j.val) / 3 = j.val by omega, show (a.val + 3 * j.val) % 3 = a.val by omega,
      touches, List.take_one_drop_eq_of_lt_length j.isLt, allowed, Fin.ext_iff]

private theorem accept_iff (n : ℕ) (es : Edges) (x y : Vertices n es) :
    accept n es ((number n es x).val, (number n es y).val) = true ↔ arc (allowed n es) x y := by
  have h₀ (a : Fin 1) : (number n es (.inl a)).val = 0 := by
    rw [Subsingleton.elim a 0]; rfl
  have hp (i : Fin (pinCount n (es.length * 3))) : (number n es (pin i)).val = 1 + i.val := rfl
  have hh (b : Hubs n) : (number n es (hub b)).val =
      1 + (pinCount n (es.length * 3) + (finProdFinEquiv b).val) := rfl
  have ht (l : Tips n es) : 1 + pinCount n (es.length * 3) + hubCount n ≤
      (number n es (tip l)).val := by
    let e : Tips n es ≃ Fin (tipCount n (es.length * 3)) :=
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
    change _ ≤ 1 + (pinCount n (es.length * 3) + (hubCount n + (e l).val))
    omega
  have h₁ (b : Hubs n) : (finProdFinEquiv b).val < hubCount n := (finProdFinEquiv b).isLt
  have forward (u v : ℕ) (ha : accept n es (u, v) = true) :
      (u = 0 ∧ 0 < v ∧ v < 1 + pinCount n (es.length * 3) + hubCount n) ∨
      (1 + pinCount n (es.length * 3) + hubCount n ≤ u ∧
        1 + pinCount n (es.length * 3) ≤ v ∧ v < 1 + pinCount n (es.length * 3) + hubCount n) := by
    simp only [accept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    omega
  constructor
  · intro he
    have h := forward _ _ he
    rcases x with a | i | b | l
    · rw [h₀] at h
      rcases y with c | j | r | m
      · rw [h₀] at h; omega
      · trivial
      · trivial
      · have := ht m; change _ ≤ (number n es (.inr (.inr (.inr m)))).val at this; omega
    · rw [hp] at h; omega
    · rw [hh] at h; have := h₁ b; omega
    · have := ht l
      change _ ≤ (number n es (.inr (.inr (.inr l)))).val at this
      rcases y with c | j | r | m
      · rw [h₀] at h; omega
      · rw [hp] at h; omega
      · exact (tip_hub n es l r).mp he
      · have hm := ht m; change _ ≤ (number n es (.inr (.inr (.inr m)))).val at hm; omega
  · intro he
    rcases x with a | i | b | l <;> rcases y with c | j | r | m <;> try contradiction
    · rw [h₀, hp]
      simp only [accept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨⟨trivial, by omega⟩, by omega⟩
    · rw [h₀, hh]
      have := h₁ r
      simp only [accept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨⟨trivial, by omega⟩, by omega⟩
    · exact (tip_hub n es l r).mpr he

private theorem graph_number (n : ℕ) (es : Edges) :
    (Graph (make n es)).comap (number n es) = net (pinCount n (es.length * 3)) (allowed n es) := by
  ext x y
  have he (x y : Vertices n es) :
      ((number n es x).val, (number n es y).val) ∈ (make n es).2.1 ↔ arc (allowed n es) x y := by
    simp only [make, List.mem_filter, List.mem_product, List.mem_range, Fin.isLt, true_and,
      accept_iff]
  exact and_congr (not_congr (number n es).injective.eq_iff) (or_congr (he x y) (he y x))

private theorem twice_total {n : ℕ} (T : SimpleGraph (Fin n)) : cost T = 2 * totalPathLength T := by
  let w (x y : Fin n) := if x < y then T.dist x y else 0
  have he (x y : Fin n) : T.dist x y = w x y + w y x := by
    rcases lt_trichotomy x y with h | h | h
    · simp [w, h, not_lt_of_ge h.le]
    · simp [w, h]
    · simp [w, h, not_lt_of_ge h.le, dist_comm (u := y) (v := x)]
  have hh : (∑ x, ∑ y, w y x) = ∑ x, ∑ y, w x y := Finset.sum_comm
  unfold cost totalPathLength
  simp only [Finset.sum_filter, two_mul]
  calc
    _ = ∑ x, ∑ y, (w x y + w y x) := Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => he x y
    _ = _ := by simp only [Finset.sum_add_distrib, hh]; rfl

private theorem cost_comap {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (G : SimpleGraph Y) : cost (G.comap e) = cost G := by
  unfold cost
  rw [← e.sum_comp (fun x => ∑ y, G.dist x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← e.sum_comp (fun y => G.dist (e x) y)]
  exact Finset.sum_congr rfl fun y _ => ((Iso.comap e G).dist_eq x y).symm

private theorem make_iff (n : ℕ) (es : Edges) :
    (WellFormed (make n es) ∧ ShortestTotalPathLengthSpanningTreeFeasible (make n es)) ↔
    ∃ T ≤ net (pinCount n (es.length * 3)) (allowed n es), T.IsTree ∧
      cost T ≤ 2 * limit (hubCount n) (tipCount n (es.length * 3)) (reward n (es.length * 3)) := by
  rw [and_iff_right (make_wf n es), ← graph_number]
  let e : Vertices n es ≃ Fin (make n es).1 := number n es
  constructor
  · rintro ⟨T, hs, ht, hc⟩
    refine ⟨T.comap e, fun _ _ h => hs h, (Iso.comap e T).isTree_iff.mpr ht, ?_⟩
    rw [cost_comap, twice_total]
    exact Nat.mul_le_mul_left _ hc
  · rintro ⟨T, hs, ht, hc⟩
    refine ⟨T.comap e.symm, ?_, (Iso.comap e.symm T).isTree_iff.mpr ht, ?_⟩
    · intro x y h
      have h' : (Graph (make n es)).Adj (e (e.symm x)) (e (e.symm y)) := hs h
      simpa using h'
    · rw [← cost_comap e.symm T, twice_total] at hc
      exact Nat.le_of_mul_le_mul_left hc (by decide)

section Encoding

variable {X : Type} [MetaMathlibExt.BitstringEncoding X]

private theorem poly_filter {l : X → Edges} {p : X → (ℕ × ℕ) → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : X × (ℕ × ℕ) => p q.1 q.2)) :
    PolyRaw (fun x => (l x).filter (p x)) := by
  refine (hl.listFlatMap (f := fun x e => if p x e then [e] else [])
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons e es ih => cases h : p x e <;> simp [h, ih]

private theorem poly_touches {es : X → Edges} {j i : X → ℕ} (he : PolyRaw es)
    (hj : PolyRaw j) (hi : PolyRaw i) : PolyRaw (fun x => touches (es x) (j x) (i x)) := by
  let p := fun x (e : ℕ × ℕ) => decide (i x = e.1) || decide (i x = e.2)
  have hp : PolyRaw (fun q : X × (ℕ × ℕ) => p q.1 q.2) :=
    PolyRaw.boolOp (· || ·) (((PolyRaw.fst.comp hi).pair PolyRaw.snd_fst).comp PolyRaw.natEq)
      (((PolyRaw.fst.comp hi).pair PolyRaw.snd_snd).comp PolyRaw.natEq)
  have h := poly_filter (p := p) ((he.pair hj).comp PolyRaw.dropTakeOne) hp
  refine (((PolyRaw.const 0).pair (h.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_pos_iff_exists_mem,
    List.mem_filter, touches, List.any_eq_true, p]

private theorem poly_mod {a b : X → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => a x % b x) :=
  (ha.natSub (hb.natMul (ha.natDiv hb))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

private theorem poly_le {a b : X → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => decide (a x ≤ b x)) :=
  ((ha.pair (hb.comp PolyRaw.succ)).comp PolyRaw.natLt).congr fun x => by simp

private theorem poly_square {v : X → List ℕ} (hv : PolyRaw v) :
    PolyRaw (fun x => v x ×ˢ v x) := by
  have hm : PolyRaw (fun qi : X × ℕ => (v qi.1).map (Prod.mk qi.2)) :=
    (PolyRaw.fst.comp hv).listMap (f := fun qi => Prod.mk qi.2)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)
  exact hv.listFlatMap (f := fun x i => (v x).map (Prod.mk i)) hm

private theorem poly_ne {a b : X → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => decide (a x ≠ b x)) := by
  refine (((ha.pair hb).comp PolyRaw.natEq).ite (PolyRaw.const false)
    (PolyRaw.const true)).congr fun x => ?_
  by_cases h : a x = b x <;> simp [h]

private theorem poly_counts {n m : X → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw (fun x => pinCount (n x) (m x)) ∧ PolyRaw (fun x => size (n x) (m x)) ∧
      PolyRaw (fun x => limit (hubCount (n x)) (tipCount (n x) (m x)) (reward (n x) (m x))) := by
  have ha := (hm.natMul hm).natAdd (PolyRaw.const 1)
  have hb := hn.natMul (PolyRaw.const 3)
  have hl := (ha.natMul hn).natAdd hm
  have hk := ((hn.natMul ha).natMul ha).natAdd (((PolyRaw.const 2).natMul ha).natMul hm)
  have hv := ((hb.natMul hb).natAdd (((PolyRaw.const 3).natMul hb).natMul hl)).natAdd
    (((PolyRaw.const 2).natMul hl).natMul hl)
  have hd := ((hv.natAdd hl).natAdd hk).natAdd (PolyRaw.const 1)
  exact ⟨hd, (PolyRaw.const 1).natAdd (hd.natAdd (hb.natAdd hl)),
    (((hd.natMul hd).natAdd (hd.natMul (((PolyRaw.const 2).natMul hb).natAdd
      ((PolyRaw.const 3).natMul hl)))).natAdd hv).natSub (hl.natAdd hk)⟩

private theorem poly_accept {n u v : X → ℕ} {es : X → Edges} (hn : PolyRaw n) (he : PolyRaw es)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun x => accept (n x) (es x) (u x, v x)) := by
  have hm := (he.comp PolyRaw.length).natMul (PolyRaw.const 3)
  have ha := (PolyRaw.const 1).natAdd (poly_counts hn hm).1
  have ht := ha.natAdd (hn.natMul (PolyRaw.const 3))
  have hb := hv.natSub ha
  have hl := hu.natSub ht
  have hw := ((hm.natMul hm).natAdd (PolyRaw.const 1)).natMul hn
  have hj := hl.natSub hw
  have hi := hb.natDiv (PolyRaw.const 3)
  have hlt := (hv.pair ht).comp PolyRaw.natLt
  have hne := poly_ne (poly_mod hb (PolyRaw.const 3)) (poly_mod hj (PolyRaw.const 3))
  have htest := PolyRaw.boolOp (· && ·) hne
    (poly_touches he (hj.natDiv (PolyRaw.const 3)) hi)
  have hc := ((hl.pair hw).comp PolyRaw.natLt).ite (((poly_mod hl hn).pair hi).comp PolyRaw.natEq)
    htest
  have hroot := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    ((hu.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (((PolyRaw.const 0).pair hv).comp PolyRaw.natLt)) hlt
  have htip := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (poly_le ht hu) (poly_le ha hv)) hlt
  refine (PolyRaw.boolOp (· || ·) hroot (PolyRaw.boolOp (· && ·) htip hc)).congr fun x => ?_
  simp only [accept, copies, hubCount, decide_eq_true_eq]
  rfl

end Encoding

private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

private theorem size_bound : ∃ p : Polynomial ℕ, ∀ q : Input,
    size (4 * q.1.length) (q.2.2.1.length * 3) ≤ p.eval (bitEncode q).length := by
  let n : Polynomial ℕ := Polynomial.C 4 * Polynomial.X
  let m : Polynomial ℕ := Polynomial.X * Polynomial.C 3
  let a := m * m + 1
  let b := n * Polynomial.C 3
  let l := a * n + m
  let k := n * a * a + Polynomial.C 2 * a * m
  let v := b * b + Polynomial.C 3 * b * l + Polynomial.C 2 * l * l
  refine ⟨1 + (v + l + k + 1 + (b + l)), fun q => ?_⟩
  have h : q.1.length ≤ (bitEncode q).length ∧ q.2.2.1.length ≤ (bitEncode q).length := by
    rw [PolyRaw.encode_prod q, PolyRaw.encode_prod q.2, PolyRaw.encode_prod q.2.2]
    simp only [List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list q.1
    have := PolyRaw.length_le_encode_list q.2.2.1
    omega
  simp only [n, m, a, b, l, k, v, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, size, pinCount, pins, variableCost, tipCount,
    hubCount, reward, copies]
  gcongr <;> first | exact h.1 | exact h.2

private theorem poly_make : PolyRaw (fun q : Input => make (4 * q.1.length) q.2.2.1) := by
  have hn : PolyRaw (fun q : Input => 4 * q.1.length) :=
    (PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)
  have he : PolyRaw (fun q : Input => q.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  obtain ⟨_, hs, hl⟩ := poly_counts hn ((he.comp PolyRaw.length).natMul (PolyRaw.const 3))
  obtain ⟨p, hp⟩ := size_bound
  have hr := hs.range p hp
  have hv := poly_square hr
  have ha := poly_filter (p := fun q e => accept (4 * q.1.length) q.2.2.1 e) hv
    (poly_accept (PolyRaw.fst.comp hn) (PolyRaw.fst.comp he) PolyRaw.snd_fst PolyRaw.snd_snd)
  exact hs.pair (ha.pair hl)

private theorem correct {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    shortestTotalPathLengthSpanningTreeDec
      (bitEncode (make (4 * (encodeE n es).length) (gad n es))) = col3Dec (encodeE n es) := by
  have hsize : n + 3 * es.length ≤ 4 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    have h : es.length ≤ (edgeBits es).length := by
      clear hb
      induction es with
      | nil => simp
      | cons e es ih => simp [edgeBits] at *; omega
    omega
  have hg := (gad_good n es n le_rfl fun e he => ⟨(hb e he).1, (hb e he).2.1⟩).2
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hh := tree_iff (allowed (4 * (encodeE n es).length) (gad n es))
    (reward (4 * (encodeE n es).length) ((gad n es).length * 3))
    (hubCount (4 * (encodeE n es).length))
    (tipCount (4 * (encodeE n es).length) ((gad n es).length * 3))
    (by simp [Hubs, hubCount]) (by simp [Tips, Tests, tipCount])
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right
    (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from fun e he => ⟨(hb e he).1, (hb e he).2.1⟩),
    ← colorable_target_iff hb]
  simp only [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [make_iff]
  exact hh.trans ((score_iff _ _ fun e he =>
    ⟨lt_of_lt_of_le (ht e he).1 hsize, lt_of_lt_of_le (ht e he).2.1 hsize⟩).trans
    (colorable_iff_exists_colProper ht).symm)

/-- **SAT reduces to SHORTEST TOTAL PATH LENGTH SPANNING TREE.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND3]; Johnson, Lenstra, and
Rinnooy Kan (1978). -/
public theorem satDec_polyManyOneRed_shortestTotalPathLengthSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortestTotalPathLengthSpanningTreeDec := by
  obtain ⟨F, hF, h⟩ := poly_make
  have hpack := FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    isPolyTime_convF
  refine ⟨_, isPolyTime_reduceCol.comp (hpack.comp hF), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [hx, convF_encodeE, ← PolyRaw.encode_pair, h]
  exact (correct hb).symm

end MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
