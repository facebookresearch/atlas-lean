/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.Fagin.Arith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- These public predicates do not expose their bodies to ordinary imports.
import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs
import all CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs

/-!
# From CLIQUE to treewidth on dually chordal graphs

For `1 ≤ k ≤ n`, the left clique contains `k(n + 1 - k)` copies of each input vertex (row).
The right clique contains the tokens `((i, j), t)` for row `i` in layer `t`. Identify opposite
orientations of a pair in every positive layer, and in layer zero only on input edges. Join each
copy to its row's tokens. The universal vertex gives a maximum neighbourhood ordering and is the
only neighbour of the unused labels.

At a cut, take the left copies from the current row onwards and the tokens incident to the
prefix through that row. Sharing a token saves one place exactly when both rows are in the
prefix. With a `k`-clique first, these cuts plus the universal vertex give bags within budget.
Conversely, in a completion from ranked bags the left vertices' right neighbourhoods are nested:
incomparable ones give a chordless four-cycle. Order rows by the smallest such neighbourhood
among their copies. At the `k`th cut the budget forces every possible saving in layer zero.

The references for the hardness statement are A. Brandstädt, V. D. Chepoi and F. F. Dragan,
*The algorithmic use of hypertree structure and maximum neighbourhood orderings*, Discrete
Applied Mathematics 82 (1998), §9, Theorem 9.2 (not read; unverified), and S. Arnborg,
D. G. Corneil and A. Proskurowski, *Complexity of finding embeddings in a k-tree*, SIAM Journal
on Algebraic and Discrete Methods 8 (1987), pp. 277–284 (not read; unverified).
The direct reduction from CLIQUE is proved here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

noncomputable section

open Finset Treewidth Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith (mul_add_uniq)
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

abbrev Slot := (ℕ × ℕ) × ℕ
abbrev Edges := List (ℕ × ℕ)

def linked (E : Edges) (i j : ℕ) : Prop := (i, j) ∈ E ∨ (j, i) ∈ E

def shared (E : Edges) (p : Slot) : Prop := 0 < p.2 ∨ linked E p.1.1 p.1.2

def active (E : Edges) (p : Slot) : Prop := ¬(p.1.2 < p.1.1 ∧ shared E p)

def touches (E : Edges) (i : ℕ) (p : Slot) : Prop :=
  i = p.1.1 ∨ shared E p ∧ i = p.1.2

def number (n k : ℕ) (p : Slot) := (p.1.1 * n + p.1.2) * k + p.2

structure Data where
  n : ℕ
  k : ℕ
  E : Edges
  pos : 0 < k
  le : k ≤ n

namespace Data

variable (g : Data)

def copies := g.k * (g.n + 1 - g.k)
def budget := g.copies * (g.n + 1) + g.k * g.k.choose 2
def block := g.n * g.n * g.k
abbrev V := Fin (g.block + g.block + 1)
def z : g.V := Fin.last _
def grid := (range g.n ×ˢ range g.n) ×ˢ range g.k
def left (p : Slot) : g.V := Fin.ofNat _ (number g.n g.k p)
def right (p : Slot) : g.V := Fin.ofNat _ (g.block + number g.n g.k p)

variable {g} {p q : Slot} {S T : Finset ℕ}

theorem mem_grid : p ∈ g.grid ↔ p.1.1 < g.n ∧ p.1.2 < g.n ∧ p.2 < g.k := by
  simp [grid, and_assoc]

theorem digit_lt {a b m d : ℕ} (ha : a < m) (hb : b < d) : a * d + b < m * d := by
  rw [mul_comm a]
  exact Nat.mul_add_lt_mul_of_lt_of_lt ha hb

theorem number_lt (hp : p ∈ g.grid) : number g.n g.k p < g.block := by
  obtain ⟨hi, hj, ht⟩ := mem_grid.mp hp
  exact digit_lt (digit_lt hi hj) ht

theorem number_inj (hp : p ∈ g.grid) (hq : q ∈ g.grid)
    (h : number g.n g.k p = number g.n g.k q) : p = q := by
  obtain ⟨_, hj, ht⟩ := mem_grid.mp hp
  obtain ⟨_, hl, hs⟩ := mem_grid.mp hq
  obtain ⟨ha, hb⟩ := mul_add_uniq ht hs h
  obtain ⟨hc, hd⟩ := mul_add_uniq hj hl ha
  exact Prod.ext (Prod.ext hc hd) hb

theorem left_val (hp : p ∈ g.grid) : (g.left p).val = number g.n g.k p :=
  Nat.mod_eq_of_lt (by have := number_lt hp; omega)

theorem right_val (hp : p ∈ g.grid) : (g.right p).val = g.block + number g.n g.k p :=
  Nat.mod_eq_of_lt (by have := number_lt hp; omega)

theorem left_inj (hp : p ∈ g.grid) (hq : q ∈ g.grid) (h : g.left p = g.left q) : p = q :=
  number_inj hp hq (by rw [← left_val hp, ← left_val hq, h])

theorem right_inj (hp : p ∈ g.grid) (hq : q ∈ g.grid) (h : g.right p = g.right q) : p = q :=
  number_inj hp hq (Nat.add_left_cancel (by rw [← right_val hp, ← right_val hq, h]))

-- Row copies, and all tokens touched by at least one row of S.
variable (g)

def clones (S : Finset ℕ) := (S ×ˢ Ico (g.k - 1) g.n) ×ˢ range g.k

def L (S : Finset ℕ) := (g.clones S).image g.left

open Classical in
def tokens (S : Finset ℕ) := g.grid.filter fun p =>
  active g.E p ∧ (p.1.1 ∈ S ∨ shared g.E p ∧ p.1.2 ∈ S)

def U (S : Finset ℕ) := (g.tokens S).image g.right

variable {g}

theorem mem_clones (hS : S ⊆ range g.n) :
    p ∈ g.clones S ↔ p ∈ g.grid ∧ g.k ≤ p.1.2 + 1 ∧ p.1.1 ∈ S := by
  simp only [clones, mem_product, mem_Ico, mem_range, mem_grid]
  have : p.1.1 ∈ S → p.1.1 < g.n := fun h => mem_range.mp (hS h)
  by_cases h : p.1.1 ∈ S
  · have := this h
    simp only [h, and_true, true_and, this]
    omega
  · simp [h]

theorem card_L (hS : S ⊆ range g.n) : (g.L S).card = S.card * g.copies := by
  rw [L, card_image_of_injOn]
  · simp only [clones, card_product, card_range, Nat.card_Ico, copies]
    rw [show g.n - (g.k - 1) = g.n + 1 - g.k by have := g.pos; omega]
    ring
  · exact fun _ hp _ hq => left_inj ((mem_clones hS).mp hp).1 ((mem_clones hS).mp hq).1

-- A descending shared slot in a selected row is lost. Swapping its endpoints
-- gives either a new token outside the selected rows or a saving inside them.
def increasing (S : Finset ℕ) := (S ×ˢ S).filter fun e => e.1 < e.2

open Classical in
def savings (g : Data) (S : Finset ℕ) := (increasing S ×ˢ range g.k).filter (shared g.E)

def flip (p : Slot) : Slot := ((p.1.2, p.1.1), p.2)

open Classical in
theorem mem_tokens : p ∈ g.tokens S ↔ p ∈ g.grid ∧ active g.E p ∧
    (p.1.1 ∈ S ∨ shared g.E p ∧ p.1.2 ∈ S) := mem_filter

theorem card_U (hS : S ⊆ range g.n) :
    (g.U S).card + (g.savings S).card = S.card * g.n * g.k := by
  let A := (S ×ˢ range g.n) ×ˢ range g.k
  let B := g.tokens S
  have hd : Disjoint (g.savings S) (B \ A) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [savings, increasing, mem_filter, mem_product, mem_sdiff, A] at hx hy
    exact hy.2 ⟨⟨hx.1.1.1.1, hS hx.1.1.1.2⟩, hx.1.2⟩
  have hm (x : Slot) : x ∈ A \ B ↔ flip x ∈ g.savings S ∪ (B \ A) := by
    have h₁ : x.1.1 ∈ S → x.1.1 < g.n := fun h => mem_range.mp (hS h)
    have h₂ : x.1.2 ∈ S → x.1.2 < g.n := fun h => mem_range.mp (hS h)
    have hs : shared g.E (flip x) ↔ shared g.E x := by simp [shared, linked, flip, or_comm]
    simp only [mem_sdiff, A, B, mem_tokens, savings, increasing, mem_union, mem_filter,
      mem_product, mem_range, mem_grid, active, hs]
    dsimp only [flip]
    grind only
  have hc : (A \ B).card = (g.savings S ∪ (B \ A)).card := by
    apply card_bij (fun x _ => flip x) (fun x hx => (hm x).mp hx)
    · exact fun _ _ _ _ h => congrArg flip h
    · exact fun x hx => ⟨flip x, (hm (flip x)).mpr hx, rfl⟩
  rw [card_union_of_disjoint hd] at hc
  have ha : A.card = S.card * g.n * g.k := by simp [A]
  have hb : (g.U S).card = B.card := by
    exact card_image_of_injOn fun _ h _ h' => right_inj (mem_tokens.mp h).1 (mem_tokens.mp h').1
  have hu := card_sdiff_add_card A B
  rw [union_comm] at hu
  have := card_sdiff_add_card B A
  omega

def Complete (g : Data) (S : Finset ℕ) := ∀ i ∈ S, ∀ j ∈ S, i < j → linked g.E i j

theorem card_increasing (S : Finset ℕ) : (increasing S).card = S.card.choose 2 :=
  card_product_filter_lt

theorem savings_eq : (g.savings S).card = S.card.choose 2 * g.k ↔ g.Complete S := by
  classical
  have h : (increasing S ×ˢ range g.k).card = S.card.choose 2 * g.k := by
    rw [card_product, card_range, card_increasing]
  rw [← h, savings, card_filter_eq_iff]
  constructor
  · intro hall i hi j hj hij
    have := hall ((i, j), 0) (mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩, mem_range.mpr g.pos⟩)
    exact this.resolve_left (Nat.lt_irrefl _)
  · intro hC p hp
    obtain ⟨hp, _⟩ := mem_product.mp hp
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    exact Or.inr (hC _ (mem_product.mp hm).1 _ (mem_product.mp hm).2 hlt)

theorem savings_ge (hC : g.Complete T) (ht : T ⊆ S) :
    S.card.choose 2 * (g.k - 1) + T.card.choose 2 ≤ (g.savings S).card := by
  let A := increasing S ×ˢ Ico 1 g.k
  let B := increasing T ×ˢ ({0} : Finset ℕ)
  have hd : Disjoint A B := by
    simp only [disjoint_left, A, B, mem_product, mem_Ico, mem_singleton]
    grind
  have hsub : A ∪ B ⊆ g.savings S := by
    intro p hp
    simp only [A, B, mem_union, mem_product, mem_Ico, mem_singleton, increasing, mem_filter,
      savings, mem_range] at hp ⊢
    rcases hp with ⟨h, hl, hr⟩ | ⟨⟨⟨hi, hj⟩, hij⟩, he⟩
    · exact ⟨⟨h, hr⟩, Or.inl hl⟩
    · exact ⟨⟨⟨⟨ht hi, ht hj⟩, hij⟩, he ▸ g.pos⟩, Or.inr (hC _ hi _ hj hij)⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  simpa [A, B, card_increasing] using hc

-- Width at a cut: the prefix S and the suffix T both contain the current row.
theorem twice_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' n.even_mul_pred_self.two_dvd,
    Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _)]

theorem choose_bound (x y : ℕ) : x * y ≤ x.choose 2 + y.choose 2 + x := by
  rcases le_or_gt y x with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [twice_choose (y + d), twice_choose y]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    nlinarith [twice_choose x, twice_choose (x + d), Nat.le_mul_self d]

theorem cut_iff (hS : S ⊆ range g.n) (hT : T ⊆ range g.n)
    (hc : S.card + T.card = g.n + 1) :
    (g.L T).card + (g.U S).card ≤ g.budget ↔
      S.card * g.k * (g.k - 1) ≤ (g.savings S).card + g.k * g.k.choose 2 := by
  have hi : g.copies + g.k * (g.k - 1) = g.n * g.k := by
    rw [copies, ← Nat.mul_add, show g.n + 1 - g.k + (g.k - 1) = g.n by
      have := g.pos; have := g.le; omega, mul_comm]
  rw [card_L hT, budget, ← hc]
  have he := congrArg (fun a => S.card * a) hi
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← card_U hS] at he
  rw [mul_add, mul_comm g.copies, mul_comm g.copies]
  omega

theorem cut_forces (hS : S ⊆ range g.n) (hT : T ⊆ range g.n)
    (hc : S.card + T.card = g.n + 1) (hk : S.card = g.k)
    (hw : (g.L T).card + (g.U S).card ≤ g.budget) : g.Complete S := by
  classical
  have hi := (cut_iff hS hT hc).mp hw
  have hb := card_filter_le (increasing S ×ˢ range g.k) (shared g.E)
  rw [card_product, card_range, card_increasing] at hb
  apply savings_eq.mp
  refine le_antisymm hb ?_
  have he : g.k * (g.k - 1) = 2 * g.k.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' g.k.even_mul_pred_self.two_dvd]
  rw [hk, mul_assoc, he] at hi
  rw [hk]
  linarith

theorem cut_bound {C : Finset ℕ} (hS : S ⊆ range g.n) (hT : T ⊆ range g.n)
    (hc : S.card + T.card = g.n + 1) (hC : g.Complete C) (hk : C.card = g.k)
    (hn : S ⊆ C ∨ C ⊆ S) : (g.L T).card + (g.U S).card ≤ g.budget := by
  apply (cut_iff hS hT hc).mpr
  have he : g.k - 1 + 1 = g.k := Nat.sub_add_cancel g.pos
  rcases hn with h | h
  · rw [savings_eq.mpr (show g.Complete S from fun i hi j hj => hC i (h hi) j (h hj))]
    have hi := Nat.mul_le_mul_left g.k (choose_bound S.card g.k)
    have hj := congrArg (fun a => S.card * g.k * a) he
    linarith
  · have hs := savings_ge hC h
    rw [hk] at hs
    have hi := Nat.mul_le_mul_left (g.k - 1) (choose_bound g.k S.card)
    have hj := congrArg (fun a => g.k.choose 2 * a) he
    have hh := congrArg (fun a => g.k * a) he
    -- k(k-1) = 2 choose(k,2).
    have h2 := twice_choose g.k
    linarith

-- Reading vertices by rows
variable {x y : g.V}

theorem mem_L (hS : S ⊆ range g.n) : x ∈ g.L S ↔
    ∃ p ∈ g.grid, g.k ≤ p.1.2 + 1 ∧ p.1.1 ∈ S ∧ g.left p = x := by
  simp only [L, mem_image, mem_clones hS, and_assoc]

theorem mem_U : x ∈ g.U S ↔
    ∃ p ∈ g.grid, active g.E p ∧ (∃ i ∈ S, touches g.E i p) ∧ g.right p = x := by
  have ht (p : Slot) : (∃ i ∈ S, touches g.E i p) ↔
      p.1.1 ∈ S ∨ shared g.E p ∧ p.1.2 ∈ S := by
    simp only [touches]
    grind
  simp only [U, mem_image, mem_tokens, ht, and_assoc]

theorem L_mono (h : S ⊆ T) : g.L S ⊆ g.L T := by
  apply image_mono
  exact product_subset_product (product_subset_product h Subset.rfl) Subset.rfl

theorem U_mono (h : S ⊆ T) : g.U S ⊆ g.U T := by
  intro x hx
  obtain ⟨p, hp, ha, ⟨i, hi, hit⟩, rfl⟩ := mem_U.mp hx
  exact mem_U.mpr ⟨p, hp, ha, ⟨i, h hi, hit⟩, rfl⟩

theorem row_L (hS : S ⊆ range g.n) (hx : x ∈ g.L S) : ∃ i ∈ S, x ∈ g.L {i} := by
  obtain ⟨p, hp, ha, hi, rfl⟩ := (mem_L hS).mp hx
  exact ⟨_, hi, (mem_L (singleton_subset_iff.mpr (hS hi))).mpr
    ⟨p, hp, ha, mem_singleton_self _, rfl⟩⟩

theorem row_U (hx : x ∈ g.U S) : ∃ i ∈ S, x ∈ g.U {i} := by
  obtain ⟨p, hp, ha, ⟨i, hi, hit⟩, rfl⟩ := mem_U.mp hx
  exact ⟨i, hi, mem_U.mpr ⟨p, hp, ha, ⟨i, mem_singleton_self _, hit⟩, rfl⟩⟩

theorem L_lt (hS : S ⊆ range g.n) (hx : x ∈ g.L S) : x.val < g.block := by
  obtain ⟨p, hp, _, _, rfl⟩ := (mem_L hS).mp hx
  rw [left_val hp]
  exact number_lt hp

theorem U_bounds (hx : x ∈ g.U S) : g.block ≤ x.val ∧ x.val < g.z.val := by
  obtain ⟨p, hp, _, _, rfl⟩ := mem_U.mp hx
  rw [right_val hp]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (number_lt hp) _⟩

theorem separate (hS : S ⊆ range g.n) (hx : x ∈ g.L S) (hy : y ∈ g.U T) : x ≠ y := by
  exact fun e => (L_lt hS hx).not_ge (e.symm ▸ (U_bounds hy).1)

theorem copies_pos (g : Data) : 0 < g.copies :=
  Nat.mul_pos g.pos (by have := g.le; omega)

def Pair (g : Data) (x y : g.V) := y = g.z ∨
  x ∈ g.L (range g.n) ∧ y ∈ g.L (range g.n) ∨ x ∈ g.U (range g.n) ∧ y ∈ g.U (range g.n) ∨
  ∃ i ∈ range g.n, x ∈ g.L {i} ∧ y ∈ g.U {i}

def Model (g : Data) (G : SimpleGraph g.V) :=
  ∀ x y, G.Adj x y ↔ x ≠ y ∧ (g.Pair x y ∨ g.Pair y x)

-- Completing each ranked bag to a clique gives a supergraph without induced four-cycles.
section
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def fill (B : Fin n → Finset (Fin n)) (x y : Fin n) := y ∈ B x ∨ x ∈ B y

theorem fillFacts (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (u : Fin n) :
    (∀ v ∈ B u, d v < d u) ∧
    ∀ v ∈ B u, ∀ w ∈ B u, v ≠ w → fill B v w := by
  induction u using (measure d).wf.induction with
  | h u ih =>
    rcases hp u with h | ⟨p, hp, sub⟩
    · simp [h]
    have H := ih p hp
    constructor
    · intro v hv
      rcases mem_insert.mp (sub hv) with rfl | h
      · exact hp
      · exact (H.1 _ h).trans hp
    · intro v hv w hw ne
      rcases mem_insert.mp (sub hv) with h | h <;> rcases mem_insert.mp (sub hw) with g | g
      · exact (ne (h.trans g.symm)).elim
      · exact Or.inl (h.symm ▸ g)
      · exact Or.inr (g.symm ▸ h)
      · exact H.2 v h w g ne

theorem fillCompletion (h : TreewidthAtMost G k) :
    ∃ H : Fin n → Fin n → Prop, (∀ u v, G.Adj u v → H u v) ∧ (∀ u v, H u v → H v u) ∧
      (∀ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, u ≠ v → H u v) → s.card ≤ k + 1) ∧
      ∀ a b c e, a ≠ c → b ≠ e → H a b → H b c → H c e → H e a → H a c ∨ H b e := by
  obtain ⟨d, B, _, hw, he, hp⟩ := h.rankedBags
  have f := fillFacts d B hp
  have top {x y : Fin n} (xy : fill B x y) (hd : d y ≤ d x) : y ∈ B x :=
    xy.resolve_right fun bad => (not_lt_of_ge hd) ((f y).1 x bad)
  have symm : ∀ x y, fill B x y → fill B y x := fun _ _ hxy => hxy.symm
  refine ⟨fill B, he, symm, ?_, ?_⟩
  · intro s hs
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := s.exists_max_image d h
      have sub : s ⊆ insert x (B x) := by
        intro y hy
        by_cases hxy : x = y
        · exact mem_insert.mpr (Or.inl hxy.symm)
        · exact mem_insert.mpr (Or.inr (top (hs x hx y hy hxy) (hmax y hy)))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (hw x) _))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · intro a b c e ac be ab bc ce ea
    by_cases ma : d b ≤ d a ∧ d e ≤ d a
    · exact Or.inr ((f a).2 _ (top ab ma.1) _ (top (symm _ _ ea) ma.2) be)
    by_cases mc : d b ≤ d c ∧ d e ≤ d c
    · exact Or.inr ((f c).2 _ (top (symm _ _ bc) mc.1) _ (top ce mc.2) be)
    by_cases hb : d e ≤ d b
    · exact Or.inl ((f b).2 _ (top (symm _ _ ab) (by omega)) _ (top bc (by omega)) ac)
    · exact Or.inl ((f e).2 _ (top ea (by omega)) _ (top (symm _ _ ce) (by omega)) ac)

end

theorem small_rows (s : Finset ℕ) (w : ℕ → ℕ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ S ⊆ s, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → w i ≤ w j := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S, hs, hc, hmin⟩ := ih (by omega)
    have hn : (s \ S).Nonempty := by
      have := card_sdiff_add_card_eq_card hs
      exact card_pos.mp (by omega)
    obtain ⟨a, ha, hma⟩ := exists_min_image _ w hn
    obtain ⟨has, haS⟩ := mem_sdiff.mp ha
    refine ⟨insert a S, insert_subset has hs, by rw [card_insert_of_notMem haS, hc], ?_⟩
    intro i hi j hj hjS
    have ht : j ∉ S := fun h => hjS (mem_insert_of_mem h)
    rcases mem_insert.mp hi with rfl | h
    · exact hma j (mem_sdiff.mpr ⟨hj, ht⟩)
    · exact hmin i h j hj ht

variable {G : SimpleGraph g.V}

theorem lower (hg : g.Model G) (hw : TreewidthAtMost G g.budget) :
    ∃ S ⊆ range g.n, S.card = g.k ∧ g.Complete S := by
  classical
  obtain ⟨H, he, sym, cap, chord⟩ := fillCompletion hw
  have pair (x y : g.V) (hne : x ≠ y) (h : g.Pair x y) : H x y :=
    he x y ((hg x y).mpr ⟨hne, Or.inl h⟩)
  let rows := range g.n
  let Q (x : g.V) := (g.U rows).filter (H x)
  have nested (x y : g.V) (hx : x ∈ g.L rows) (hy : y ∈ g.L rows)
      (hle : (Q x).card ≤ (Q y).card) : Q x ⊆ Q y := by
    by_contra hn
    have hn' : ¬ Q y ⊆ Q x := fun h => hn (eq_of_subset_of_card_le h hle).ge
    obtain ⟨r, hr, hr'⟩ := not_subset.mp hn
    obtain ⟨s, hs, hs'⟩ := not_subset.mp hn'
    have xy : x ≠ y := by rintro rfl; contradiction
    have rs : r ≠ s := by rintro rfl; contradiction
    obtain ⟨hr, hxr⟩ := mem_filter.mp hr
    obtain ⟨hs, hys⟩ := mem_filter.mp hs
    rcases chord x r s y (separate Subset.rfl hx hs) (separate Subset.rfl hy hr).symm
        hxr (pair r s rs (.inr (.inr (.inl ⟨hr, hs⟩)))) (sym _ _ hys)
        (pair y x xy.symm (.inr (.inl ⟨hy, hx⟩))) with h | h
    · exact hs' (mem_filter.mpr ⟨hs, h⟩)
    · exact hr' (mem_filter.mpr ⟨hr, sym _ _ h⟩)
  have pick (i : ℕ) (hi : i ∈ rows) :
      ∃ x ∈ g.L {i}, ∀ y ∈ g.L {i}, (Q x).card ≤ (Q y).card := by
    apply exists_min_image _ (fun y => (Q y).card)
    rw [← card_pos, card_L (singleton_subset_iff.mpr hi), card_singleton, one_mul]
    exact g.copies_pos
  choose! f hf hmin using pick
  let w (i : ℕ) := (Q (f i)).card
  obtain ⟨S, hS, hk, hsmall⟩ := small_rows rows w (k := g.k) (by simpa [rows] using g.le)
  obtain ⟨a, ha, hmax⟩ := exists_max_image S w (card_pos.mp (hk.symm ▸ g.pos))
  let T := insert a (rows \ S)
  have hT : T ⊆ rows := insert_subset (hS ha) sdiff_subset
  have hc : S.card + T.card = g.n + 1 := by
    have := card_sdiff_add_card_eq_card hS
    have hn : rows.card = g.n := card_range _
    rw [show T = _ from rfl, card_insert_of_notMem (by simp [ha])]
    omega
  have cross : ∀ x ∈ g.L T, ∀ r ∈ g.U S, H x r := by
    intro x hx r hr
    obtain ⟨i, hi, hir⟩ := row_U hr
    obtain ⟨j, hj, hjx⟩ := row_L hT hx
    have hle : w i ≤ w j := by
      rcases mem_insert.mp hj with rfl | h
      · exact hmax _ hi
      · exact hsmall _ hi _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have his := singleton_subset_iff.mpr (hS hi)
    have hfi := hf i (hS hi)
    have hsub := nested (f i) x (L_mono his hfi) (L_mono hT hx)
      (hle.trans (hmin j (hT hj) x hjx))
    have hrq : r ∈ Q (f i) := mem_filter.mpr ⟨U_mono hS hr,
      pair _ _ (separate his hfi hir) (.inr (.inr (.inr ⟨i, hS hi, hfi, hir⟩)))⟩
    exact (mem_filter.mp (hsub hrq)).2
  have hcap := cap (insert g.z (g.L T ∪ g.U S)) (by
    intro u hu v hv hne
    simp only [mem_insert, mem_union] at hu hv
    rcases hu with rfl | hu | hu
    · exact sym _ _ (pair _ _ hne.symm (.inl rfl))
    · rcases hv with rfl | hv | hv
      · exact pair _ _ hne (.inl rfl)
      · exact pair _ _ hne (.inr (.inl ⟨L_mono hT hu, L_mono hT hv⟩))
      · exact cross _ hu _ hv
    · rcases hv with rfl | hv | hv
      · exact pair _ _ hne (.inl rfl)
      · exact sym _ _ (cross _ hv _ hu)
      · exact pair _ _ hne (.inr (.inr (.inl ⟨U_mono hS hu, U_mono hS hv⟩))))
  have hz : g.z ∉ g.L T ∪ g.U S := by
    intro h
    rcases mem_union.mp h with h | h
    · have := L_lt hT h
      simp [z] at this
    · exact (U_bounds h).2.false
  rw [card_insert_of_notMem hz, card_union_of_disjoint
    (disjoint_left.mpr fun _ hl hr => separate hT hl hr rfl)] at hcap
  exact ⟨S, hS, hk, cut_forces hS hT hc hk (by omega)⟩

-- Convert an ordered family of bags to ranked bags. Vertices missing from
-- the family can only be leaves at z; they get rank before all the others.
theorem path_bags {N k : ℕ} {G : SimpleGraph (Fin N)} (z : Fin N) (hk : 0 < k)
    (I : Finset ℕ) (hn : I.Nonempty) (w : ℕ → ℕ) (K : ℕ → Finset (Fin N))
    (hz : ∀ i ∈ I, z ∈ K i) (hw : ∀ i ∈ I, (K i).card ≤ k + 1)
    (conv : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I, w i ≤ w j → w j ≤ w l → K i ∩ K l ⊆ K j)
    (he : ∀ x y, G.Adj x y → x = z ∨ y = z ∨ ∃ i ∈ I, x ∈ K i ∧ y ∈ K i) :
    TreewidthAtMost G k := by
  classical
  let occ (x : Fin N) := I.filter fun i => x ∈ K i
  let last (x : Fin N) := (occ x).sup fun i => w i + 1
  let key (x : Fin N) := last x * N + x.val
  let co (x y : Fin N) := x = z ∨ y = z ∨ ∃ i ∈ I, x ∈ K i ∧ y ∈ K i
  let B (x : Fin N) := univ.filter fun y => key x < key y ∧ co x y
  let d (x : Fin N) := (univ.filter fun y => key x < key y).card
  have key_inj {x y} (h : key x = key y) : x = y := Fin.ext (mul_add_uniq x.isLt y.isLt h).2
  have dec {x y} (h : key x < key y) : d y < d x := by
    apply card_lt_card
    refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp ha).2⟩, ?_⟩
    intro hs
    exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ y, h⟩))).2
  have clique (x : Fin N) : (B x).card ≤ k ∧ ∀ y ∈ B x, ∀ v ∈ B x, co y v := by
    rcases (occ x).eq_empty_or_nonempty with hem | hne
    · have hx : x ≠ z := by
        intro h
        obtain ⟨i, hi⟩ := hn
        have : i ∈ occ x := mem_filter.mpr ⟨hi, h.symm ▸ hz i hi⟩
        simp [hem] at this
      have sub : B x ⊆ {z} := by
        intro y hy
        rcases (mem_filter.mp hy).2.2 with h | h | ⟨i, hi, hxi, _⟩
        · contradiction
        · exact mem_singleton.mpr h
        · have : i ∈ occ x := mem_filter.mpr ⟨hi, hxi⟩
          simp [hem] at this
      exact ⟨(card_le_card sub).trans (by rw [card_singleton]; exact hk),
        fun _ hy _ _ => Or.inl (mem_singleton.mp (sub hy))⟩
    obtain ⟨j, hj, hmax⟩ := exists_mem_eq_sup _ hne (fun i => w i + 1)
    obtain ⟨hj, hxj⟩ := mem_filter.mp hj
    have sub : B x ⊆ K j := by
      intro y hy
      obtain ⟨_, hlt, hco⟩ := mem_filter.mp hy
      have hle : last x ≤ last y := by
        by_contra! h
        exact (digit_lt h y.isLt).not_ge ((Nat.le_add_right ..).trans hlt.le)
      change last x = w j + 1 at hmax
      have hn' : (occ y).Nonempty := by
        by_contra! h
        simp [last, h, hmax] at hle
      obtain ⟨l, hl, hlmax⟩ := exists_mem_eq_sup _ hn' (fun i => w i + 1)
      obtain ⟨hl, hyl⟩ := mem_filter.mp hl
      change last y = w l + 1 at hlmax
      have jl : w j ≤ w l := by omega
      rcases hco with e | e | ⟨i, hi, hxi, hyi⟩
      · have hlj : w l + 1 ≤ last x := le_sup (f := fun i => w i + 1)
          (show l ∈ occ x from mem_filter.mpr ⟨hl, e.symm ▸ hz l hl⟩)
        exact conv l hl j hj l hl (by omega) jl (mem_inter.mpr ⟨hyl, hyl⟩)
      · exact e.symm ▸ hz j hj
      · have hij : w i + 1 ≤ last x := le_sup (f := fun i => w i + 1)
          (show i ∈ occ x from mem_filter.mpr ⟨hi, hxi⟩)
        exact conv i hi j hj l hl (by omega) jl (mem_inter.mpr ⟨hyi, hyl⟩)
    have hc := (card_le_card (insert_subset hxj sub)).trans (hw j hj)
    rw [card_insert_of_notMem (by simp [B])] at hc
    exact ⟨by omega, fun _ hy _ hv => Or.inr (Or.inr ⟨j, hj, sub hy, sub hv⟩)⟩
  refine treewidthAtMost_of_rankedBags d B (fun x => (clique x).1) ?_ ?_
  · intro x y h
    rcases lt_or_gt_of_ne (mt key_inj h.ne) with hlt | hlt
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hlt, he _ _ h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hlt, he _ _ h.symm⟩)
  · intro x
    rcases (B x).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    obtain ⟨p, hp, hm⟩ := (B x).exists_min_image key h
    refine Or.inr ⟨p, dec (mem_filter.mp hp).2.1, fun y hy => mem_insert.mpr ?_⟩
    rcases (hm _ hy).eq_or_lt with h | h
    · exact Or.inl (key_inj h).symm
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h, (clique x).2 _ hp _ hy⟩)

-- A clique comes first in the row order. Each left vertex remains up to its
-- row; each right vertex starts at the first row that touches it.
theorem upper (hg : g.Model G) {C : Finset ℕ} (hC : C ⊆ range g.n)
    (hk : C.card = g.k) (hc : g.Complete C) : TreewidthAtMost G g.budget := by
  let I := range g.n
  let w (i : ℕ) := if i ∈ C then i else g.n + i
  let P (i : ℕ) := I.filter fun j => w j ≤ w i
  let T (i : ℕ) := I.filter fun j => w i ≤ w j
  let K (i : ℕ) := insert g.z (g.L (T i) ∪ g.U (P i))
  have psub (i) : P i ⊆ I := filter_subset ..
  have tsub (i) : T i ⊆ I := filter_subset ..
  have hn : I.Nonempty := ⟨0, mem_range.mpr (g.pos.trans_le g.le)⟩
  have hb : 0 < g.budget := Nat.add_pos_left (Nat.mul_pos g.copies_pos (Nat.succ_pos _)) _
  refine path_bags g.z hb I hn w K (fun _ _ => mem_insert_self ..) ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    have hun : P i ∪ T i = I := by
      ext j
      simp only [P, T, mem_union, mem_filter]
      grind only
    have hin : P i ∩ T i = {i} := by
      ext j
      simp only [P, T, I, mem_inter, mem_filter, mem_range, mem_singleton, w]
      split_ifs <;> grind
    have hsum := card_union_add_card_inter (P i) (T i)
    rw [hun, hin, card_singleton, card_range] at hsum
    have hnested : P i ⊆ C ∨ C ⊆ P i := by
      by_cases h : i ∈ C
      · left
        intro j hj
        by_contra hj'
        have hle := (mem_filter.mp hj).2
        simp only [w, h, hj', ite_true, ite_false] at hle
        omega
      · right
        intro j hj
        have := mem_range.mp (hC hj)
        refine mem_filter.mpr ⟨hC hj, ?_⟩
        simp only [w, hj, h, ite_true, ite_false]
        omega
    exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (cut_bound (psub i) (tsub i) hsum.symm hc hk hnested)) _)
  · intro i _ j _ l _ hij hjl x hx
    obtain ⟨hxi, hxl⟩ := mem_inter.mp hx
    have hp : P i ⊆ P j := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans hij⟩
    have ht : T l ⊆ T j := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1, hjl.trans (mem_filter.mp h).2⟩
    simp only [K, mem_insert, mem_union] at hxi hxl ⊢
    rcases hxi with h | hl | hu
    · exact .inl h
    · rcases hxl with h | h | h
      · exact .inl h
      · exact .inr (.inl (L_mono ht h))
      · exact (separate (tsub i) hl h rfl).elim
    · exact .inr (.inr (U_mono hp hu))
  · have edge (x y : g.V) (h : g.Pair x y) : y = g.z ∨ ∃ i ∈ I, x ∈ K i ∧ y ∈ K i := by
      rcases h with h | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨i, hi, hx, hy⟩
      · exact .inl h
      · obtain ⟨i, hi, hm⟩ := exists_min_image I w hn
        have ht : I ⊆ T i := fun j hj => mem_filter.mpr ⟨hj, hm j hj⟩
        have sub : g.L I ⊆ K i := fun _ h => mem_insert_of_mem (mem_union_left _ (L_mono ht h))
        exact .inr ⟨i, hi, sub hx, sub hy⟩
      · obtain ⟨i, hi, hm⟩ := exists_max_image I w hn
        have hp : I ⊆ P i := fun j hj => mem_filter.mpr ⟨hj, hm j hj⟩
        have sub : g.U I ⊆ K i := fun _ h => mem_insert_of_mem (mem_union_right _ (U_mono hp h))
        exact .inr ⟨i, hi, sub hx, sub hy⟩
      · have ht : {i} ⊆ T i := singleton_subset_iff.mpr (mem_filter.mpr ⟨hi, le_rfl⟩)
        have hp : {i} ⊆ P i := singleton_subset_iff.mpr (mem_filter.mpr ⟨hi, le_rfl⟩)
        exact .inr ⟨i, hi, mem_insert_of_mem (mem_union_left _ (L_mono ht hx)),
          mem_insert_of_mem (mem_union_right _ (U_mono hp hy))⟩
    intro x y h
    rcases ((hg x y).mp h).2 with h | h
    · exact .inr (edge x y h)
    · rcases edge y x h with h | ⟨i, hi, hy, hx⟩
      · exact .inl h
      · exact .inr (.inr ⟨i, hi, hx, hy⟩)

-- Encoding the edges. Tags 0 and 1 address the two blocks; tag 2 has
-- only one valid address, the apex. Enumeration uses the input length m.
abbrev Addr := ℕ × Slot

def addresses (m : ℕ) : List Addr :=
  let r := List.range m
  r ×ˢ ((r ×ˢ r) ×ˢ r)

def Valid (g : Data) (a : Addr) := a.2 ∈ g.grid ∧
  (a.1 < 2 ∨ a.1 = 2 ∧ a.2 = ((0, 0), 0))

def code (g : Data) (a : Addr) := a.1 * g.block + number g.n g.k a.2

def point (g : Data) (a : Addr) : g.V := Fin.ofNat _ (g.code a)

variable {a b : Addr} {m : ℕ}

theorem code_le (h : g.Valid a) : g.code a ≤ g.block + g.block := by
  rcases h with ⟨hp, ht | ⟨ht, he⟩⟩
  · have := digit_lt ht (number_lt hp)
    rw [two_mul] at this
    exact this.le
  · simp [code, he, ht, number, two_mul]

theorem point_val (h : g.Valid a) : (g.point a).val = g.code a :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (code_le h))

theorem code_inj (ha : g.Valid a) (hb : g.Valid b) (h : g.code a = g.code b) : a = b := by
  obtain ⟨ht, hn⟩ := mul_add_uniq (number_lt ha.1) (number_lt hb.1) h
  exact Prod.ext ht (number_inj ha.1 hb.1 hn)

theorem point_inj (ha : g.Valid a) (hb : g.Valid b) (h : g.point a = g.point b) : a = b :=
  code_inj ha hb (by rw [← point_val ha, ← point_val hb, h])

theorem zero_valid (g : Data) : g.Valid (2, ((0, 0), 0)) := by
  have hn := g.pos.trans_le g.le
  exact ⟨mem_grid.mpr ⟨hn, hn, g.pos⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem point_z (g : Data) : g.point (2, ((0, 0), 0)) = g.z := by
  apply Fin.ext
  rw [point_val g.zero_valid]
  simp [code, number, two_mul, z]

theorem point_left (g : Data) (p : Slot) : g.point (0, p) = g.left p := by
  simp [point, code, left]

theorem point_right (g : Data) (p : Slot) : g.point (1, p) = g.right p := by
  simp [point, code, right]

theorem mem_addresses (hm : g.n ≤ m) (ht : 2 < m) (ha : g.Valid a) : a ∈ addresses m := by
  obtain ⟨hp, hs⟩ := ha
  obtain ⟨hi, hj, hl⟩ := mem_grid.mp hp
  have h := g.le
  rcases a with ⟨t, ⟨i, j⟩, l⟩
  simp only [addresses, List.mem_product, List.mem_range]
  dsimp only at hi hj hl hs
  omega

theorem point_surj (x : g.V) : ∃ a, g.Valid a ∧ g.point a = x := by
  have hn : (g.grid.image (number g.n g.k)) = range g.block := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (number_lt hp)
    · rw [card_range, card_image_of_injOn (fun _ hp _ hq => number_inj hp hq)]
      simp [grid, block]
  by_cases hl : x.val < g.block
  · obtain ⟨p, hp, he⟩ := mem_image.mp (hn.symm ▸ mem_range.mpr hl :
      x.val ∈ g.grid.image (number g.n g.k))
    exact ⟨(0, p), ⟨hp, .inl (by norm_num)⟩,
      Fin.ext (by rw [point_left, left_val hp, he])⟩
  by_cases hr : x.val < g.block + g.block
  · have hx : x.val - g.block ∈ g.grid.image (number g.n g.k) := by rw [hn, mem_range]; omega
    obtain ⟨p, hp, he⟩ := mem_image.mp hx
    refine ⟨(1, p), ⟨hp, .inl (by norm_num)⟩, Fin.ext ?_⟩
    rw [point_right, right_val hp, he]
    omega
  · exact ⟨_, g.zero_valid, g.point_z.trans (Fin.ext (by simp [z]; omega))⟩

def liveL (k : ℕ) (a : Addr) := a.1 = 0 ∧ k ≤ a.2.1.2 + 1

def liveR (E : Edges) (a : Addr) := a.1 = 1 ∧ active E a.2

def forward (g : Data) (a b : Addr) := b.1 = 2 ∨
  liveL g.k a ∧ liveL g.k b ∨ liveR g.E a ∧ liveR g.E b ∨
  liveL g.k a ∧ liveR g.E b ∧ touches g.E a.2.1.1 b.2

theorem point_L (ha : g.Valid a) (hS : S ⊆ range g.n) :
    g.point a ∈ g.L S ↔ liveL g.k a ∧ a.2.1.1 ∈ S := by
  rw [mem_L hS]
  constructor
  · rintro ⟨p, hp, hl, hi, h⟩
    obtain rfl : (0, p) = a := point_inj ⟨hp, Or.inl (by norm_num)⟩ ha ((g.point_left p).trans h)
    exact ⟨⟨rfl, hl⟩, hi⟩
  · rintro ⟨⟨ht, hl⟩, hi⟩
    exact ⟨a.2, ha.1, hl, hi, (g.point_left _).symm.trans (congrArg g.point (Prod.ext ht.symm rfl))⟩

theorem point_U (ha : g.Valid a) :
    g.point a ∈ g.U S ↔ liveR g.E a ∧ ∃ i ∈ S, touches g.E i a.2 := by
  rw [mem_U]
  constructor
  · rintro ⟨p, hp, hl, hi, h⟩
    obtain rfl : (1, p) = a := point_inj ⟨hp, Or.inl (by norm_num)⟩ ha ((g.point_right p).trans h)
    exact ⟨⟨rfl, hl⟩, hi⟩
  · rintro ⟨⟨ht, hl⟩, hi⟩
    exact ⟨a.2, ha.1, hl, hi,
      (g.point_right _).symm.trans (congrArg g.point (Prod.ext ht.symm rfl))⟩

theorem point_pair (ha : g.Valid a) (hb : g.Valid b) :
    g.Pair (g.point a) (g.point b) ↔ g.forward a b := by
  have hz : g.point b = g.z ↔ b.1 = 2 := by
    constructor
    · intro h
      exact congrArg Prod.fst (point_inj hb g.zero_valid (h.trans g.point_z.symm))
    · intro h
      have h' := (hb.2.resolve_left (by omega)).2
      exact (congrArg g.point (Prod.ext h h')).trans g.point_z
  have i (a : Addr) (h : g.Valid a) : a.2.1.1 ∈ range g.n := mem_range.mpr (mem_grid.mp h.1).1
  have r (a : Addr) (h : g.Valid a) : ∃ j ∈ range g.n, touches g.E j a.2 :=
    ⟨_, i a h, .inl rfl⟩
  rw [Pair, hz, point_L ha Subset.rfl, point_L hb Subset.rfl, point_U ha, point_U hb,
    and_iff_left (i a ha), and_iff_left (i b hb), and_iff_left (r a ha), and_iff_left (r b hb)]
  unfold forward
  refine or_congr_right (or_congr_right (or_congr_right ?_))
  constructor
  · rintro ⟨j, hj, hl, hr⟩
    rw [point_L ha (singleton_subset_iff.mpr hj), mem_singleton] at hl
    rw [point_U hb] at hr
    exact ⟨hl.1, hr.1, by simpa [hl.2] using hr.2⟩
  · rintro ⟨hl, hr, ht⟩
    exact ⟨_, i a ha, (point_L ha (singleton_subset_iff.mpr (i a ha))).mpr
      ⟨hl, mem_singleton_self _⟩, (point_U hb).mpr ⟨hr, _, mem_singleton_self _, ht⟩⟩

-- One oriented edge per accepted pair.
def accept (g : Data) (a b : Addr) :=
  g.Valid a ∧ g.Valid b ∧ g.code a < g.code b ∧ (g.forward a b ∨ g.forward b a)

open Classical in
def edgeList (g : Data) (m : ℕ) : Edges :=
  (((addresses m) ×ˢ (addresses m)).filter fun e => decide (g.accept e.1 e.2)).map
    fun e => (g.code e.1, g.code e.2)

def output (g : Data) (m : ℕ) : TreewidthInstance :=
  (g.block + g.block + 1, g.edgeList m, g.budget)

theorem edges_wf (g : Data) (m : ℕ) : WellFormed (g.output m) := by
  classical
  have nodup : (addresses m).Nodup := by
    unfold addresses
    exact List.nodup_range.product ((List.nodup_range.product List.nodup_range).product
      List.nodup_range)
  have bounds (e) (he : e ∈ g.edgeList m) : e.1 < e.2 ∧ e.2 ≤ g.block + g.block := by
    obtain ⟨⟨a, b⟩, h, rfl⟩ := List.mem_map.mp he
    have h' : g.accept a b := of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨h'.2.2.1, code_le h'.2.1⟩
  constructor
  · apply List.Nodup.map_on _ ((nodup.product nodup).filter _)
    intro a ha b hb he
    have ha' : g.accept a.1 a.2 := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : g.accept b.1 b.2 := of_decide_eq_true (List.mem_filter.mp hb).2
    exact Prod.ext (code_inj ha'.1 hb'.1 (Prod.mk.inj he).1)
      (code_inj ha'.2.1 hb'.2.1 (Prod.mk.inj he).2)
  · intro e he
    obtain ⟨hl, hr⟩ := bounds e he
    exact ⟨hl.trans (Nat.lt_succ_of_le hr), Nat.lt_succ_of_le hr, hl.ne,
      fun h => hl.not_gt (bounds _ h).1⟩

theorem edge_iff (hm : g.n ≤ m) (ht : 2 < m) (x y : g.V) :
    (x.val, y.val) ∈ g.edgeList m ↔ x.val < y.val ∧ (g.Pair x y ∨ g.Pair y x) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, he, h⟩ := List.mem_map.mp h
    obtain ⟨ha, hb, hlt, hf⟩ : g.accept a b := of_decide_eq_true (List.mem_filter.mp he).2
    have hx : g.point a = x := Fin.ext ((point_val ha).trans (Prod.mk.inj h).1)
    have hy : g.point b = y := Fin.ext ((point_val hb).trans (Prod.mk.inj h).2)
    rw [← hx, ← hy, point_pair ha hb, point_pair hb ha, point_val ha, point_val hb]
    exact ⟨hlt, hf⟩
  · obtain ⟨a, ha, rfl⟩ := point_surj x
    obtain ⟨b, hb, rfl⟩ := point_surj y
    rw [point_pair ha hb, point_pair hb ha, point_val ha, point_val hb]
    intro h
    exact List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨mem_addresses hm ht ha, mem_addresses hm ht hb⟩,
        decide_eq_true (show g.accept a b from ⟨ha, hb, h⟩)⟩, rfl⟩

theorem model_output (hm : g.n ≤ m) (ht : 2 < m) : g.Model (Graph (g.output m)) := by
  intro x y
  change (edgeGraph _ (g.edgeList m)).Adj x y ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, edge_iff hm ht, edge_iff hm ht]
  have inj : x.val = y.val → x = y := Fin.ext
  grind only

theorem dually (hg : g.Model G) : IndependentSetDuallyChordal.DuallyChordal G := by
  refine ⟨Equiv.refl _, fun i => ⟨g.z, Fin.le_last i, ?_, ?_⟩⟩
  · by_cases h : i = g.z
    · exact .inl h.symm
    · exact .inr ((hg _ _).mpr ⟨h, .inl (.inl rfl)⟩)
  · intro _ _ _ l _ _
    by_cases h : l = g.z
    · exact .inl h
    · exact .inr ((hg _ _).mpr ⟨Ne.symm h, .inr (.inl rfl)⟩)

open BitstringEncoding in
theorem output_iff (hm : g.n ≤ m) (ht : 2 < m) :
    treewidthDuallyChordalDec (bitEncode (g.output m)) = true ↔
      ∃ S ⊆ range g.n, S.card = g.k ∧ g.Complete S := by
  have h := model_output hm ht
  have hw : DuallyChordalWellFormed (g.output m) := ⟨g.edges_wf m, dually h⟩
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right hw]
  exact ⟨lower h, fun ⟨_, hs, hk, hc⟩ => upper h hs hk hc⟩

end Data

-- Bundle each operation on the packed word with its time bound.
open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

namespace Emit

abbrev Bits := List Bool

structure Fast (α : Type) [BitstringEncoding α] where
  run : Bits → α
  poly : IsPolyTime run

abbrev W := Fast Bits
abbrev B := Fast Bool

def input : W := ⟨id, polyDecode polyEncode⟩
def first (a : W) : W := ⟨_, a.poly.comp polyFirstFrame⟩
def rest (a : W) : W := ⟨_, a.poly.comp polyAfterFrame⟩
def lit (t : Bits) : W := ⟨_, polyConst t⟩
def num (n : ℕ) := lit (encodeNat n)
def plus (a b : W) : W := ⟨_, polyEncodeAdd a.poly b.poly⟩
def times (a b : W) : W := ⟨_, polyEncodeMul a.poly b.poly⟩
def eqn (a b : W) : B := ⟨_, polyNatEq a.poly b.poly⟩
def lt (a b : W) : B := ⟨_, polyNatLt a.poly b.poly⟩
def neg (b : B) : B := ⟨_, polyNotB b.poly⟩
def both (a b : B) : B := ⟨_, combine Bool.and a.poly b.poly⟩
def either (a b : B) : B := ⟨_, combine Bool.or a.poly b.poly⟩
def branch (b : B) (x y : W) : W := ⟨_, polyIte b.poly x.poly y.poly⟩
def pack (a b : W) : W := ⟨_, polyPack a.poly b.poly⟩
def len (a : W) : W := ⟨_, (PolyCount.length a.poly).binary⟩
def tail (d : ℕ) : W := rest^[d] input
def read (d : ℕ) : W := first (tail d)

-- Each new counter is pushed in front of the preceding d counters.
-- The loop bound always comes from the original word, not a binary field.
def loop (d : ℕ) (body : W) : W :=
  ⟨fun s => (List.range ((read d).run s).length).flatMap
    (fun j => body.run (delimit (encodeNat j) ++ s)), by
    apply polyFlatMapRange (f := fun x j => body.run (delimit (encodeNat j) ++ x))
      (PolyCount.length (read d).poly)
    exact (polyPack (PolyCount.length polyFirstFrame).binary polyAfterFrame).comp body.poly⟩

def matchEdge (c p : Bits) :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame p))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame p)))

def hasEdge (es i j : W) : B :=
  let a := first (first input)
  let b := rest (first input)
  let u := first (rest input)
  let v := rest (rest input)
  let test := either (both (eqn a u) (eqn b v)) (both (eqn a v) (eqn b u))
  ⟨_, polyAnyF (P := matchEdge) test.poly (pack i j).poly es.poly⟩

theorem matchEdge_iff (E : Edges) (i j : ℕ) :
    anyF matchEdge (delimit (encodeNat i) ++ encodeNat j) (bitEncode E) = true ↔ linked E i j := by
  have h : anyF matchEdge (delimit (encodeNat i) ++ encodeNat j) (bitEncode E) =
      E.any (fun e => decide ((i, j) = e ∨ (j, i) = e)) := by
    apply anyF_decode (bitDecode_bitEncode E)
    rintro v ⟨u, w⟩ hv
    obtain ⟨hu, hw⟩ := decode_pair_fields hv
    have h₁ : decodeNat (firstFrame v) = u := Option.some.inj hu
    have h₂ : decodeNat (afterFrame v) = w := Option.some.inj hw
    simp [matchEdge, h₁, h₂, and_comm]
  rw [h, List.any_eq_true]
  simp only [decide_eq_true_eq, linked]
  grind

-- A tag and three coordinates, read in reverse push order.
structure Fields where
  tag : W
  i : W
  j : W
  t : W

def fields (d : ℕ) : Fields := ⟨read (d + 3), read (d + 2), read (d + 1), read d⟩

def size (n k : W) := times (times n n) k

def label (n k : W) (a : Fields) :=
  plus (times a.tag (size n k)) (plus (times (plus (times a.i n) a.j) k) a.t)

def valid (n k : W) (a : Fields) :=
  let zero := both (both (eqn a.i (num 0)) (eqn a.j (num 0))) (eqn a.t (num 0))
  both (both (lt a.i n) (both (lt a.j n) (lt a.t k)))
    (either (lt a.tag (num 2)) (both (eqn a.tag (num 2)) zero))

def share (es : W) (a : Fields) := either (lt (num 0) a.t) (hasEdge es a.i a.j)

def onL (k : W) (a : Fields) := both (eqn a.tag (num 0)) (neg (lt (plus a.j (num 1)) k))

def onR (es : W) (a : Fields) := both (eqn a.tag (num 1)) (neg (both (lt a.j a.i) (share es a)))

def direction (k es : W) (a b : Fields) :=
  let hit := either (eqn a.i b.i) (both (share es b) (eqn a.i b.j))
  either (eqn b.tag (num 2)) (either (both (onL k a) (onL k b))
    (either (both (onR es a) (onR es b)) (both (onL k a) (both (onR es b) hit))))

def emit (n k es : W) (a b : Fields) :=
  let x := label n k a
  let y := label n k b
  let goes := either (direction k es a b) (direction k es b a)
  let keep := both (valid n k a) (both (valid n k b) (both (lt x y) goes))
  branch keep (pack (pack x y) (lit [])) (lit [])

def allEdges := loop 0 (loop 1 (loop 2 (loop 3 (loop 4 (loop 5 (loop 6 (loop 7
  (emit (read 9) (read 11) (read 10) (fields 4) (fields 0)))))))))

def threshold : W :=
  let count := len (loop 0 (branch (both (lt (read 0) (read 2))
    (neg (lt (plus (read 0) (num 1)) (read 4)))) (lit [false]) (lit [])))
  plus (times (times (read 3) count) (plus (read 1) (num 1))) (times (read 3) (tail 4))

def mainMap : W :=
  let yes := lit (bitEncode ((1, [], 0) : TreewidthInstance))
  let bad : B := ⟨_, (tail 1).poly.comp polyIsEmpty⟩
  let b := size (read 1) (read 3)
  branch (either bad (lt (read 1) (read 3))) (lit []) (branch (eqn (read 3) (num 0)) yes
    (pack (plus (plus b b) (num 1)) (pack allEdges threshold)))

def reduce (x : Bits) := mainMap.run (delimit x ++ cliqueToDensest x)

theorem poly : IsPolyTime reduce :=
  (polyPack input.poly isPolyTime_cliqueToDensest).comp mainMap.poly

-- Correctness on packed bit strings
variable {g : Data} {n k es : W} {s : Bits} {a b : Fields} {x y : Data.Addr}

structure Reads (s : Bits) (a : Fields) (x : Data.Addr) : Prop where
  tag : a.tag.run s = encodeNat x.1
  i : a.i.run s = encodeNat x.2.1.1
  j : a.j.run s = encodeNat x.2.1.2
  t : a.t.run s = encodeNat x.2.2

theorem label_run (hn : n.run s = encodeNat g.n) (hk : k.run s = encodeNat g.k)
    (ha : Reads s a x) : (label n k a).run s = encodeNat (g.code x) := by
  simp only [label, plus, times, size, ha.tag, ha.i, ha.j, ha.t, hn, hk, decode_encodeNat]
  rfl

theorem valid_run (hn : n.run s = encodeNat g.n) (hk : k.run s = encodeNat g.k)
    (ha : Reads s a x) : (valid n k a).run s = true ↔ g.Valid x := by
  simp only [valid, both, either, lt, eqn, num, lit, ha.tag, ha.i, ha.j, ha.t, hn, hk,
    decode_encodeNat, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Data.Valid,
    Data.mem_grid, Prod.ext_iff]

theorem share_run {E : Edges} (he : es.run s = bitEncode E) (ha : Reads s a x) :
    (share es a).run s = true ↔ shared E x.2 := by
  simp only [share, either, lt, hasEdge, pack, num, lit, ha.t, ha.i, ha.j, he, decode_encodeNat,
    Bool.or_eq_true, decide_eq_true_eq, matchEdge_iff, shared]

theorem left_run {l : ℕ} (hk : k.run s = encodeNat l) (ha : Reads s a x) :
    (onL k a).run s = true ↔ Data.liveL l x := by
  simp [onL, both, neg, lt, eqn, plus, num, lit, ha.tag, ha.j, hk, Data.liveL]

theorem right_run {E : Edges} (he : es.run s = bitEncode E) (ha : Reads s a x) :
    (onR es a).run s = true ↔ Data.liveR E x := by
  simp only [onR, both, neg, lt, eqn, num, lit, ha.tag, ha.i, ha.j, decode_encodeNat,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff,
    share_run he ha, ne_eq, Data.liveR, active]

theorem direction_run (hk : k.run s = encodeNat g.k) (he : es.run s = bitEncode g.E)
    (ha : Reads s a x) (hb : Reads s b y) :
    (direction k es a b).run s = true ↔ g.forward x y := by
  simp only [direction, both, either, eqn, num, lit, ha.i, hb.i, hb.j, hb.tag, decode_encodeNat,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, left_run hk ha, left_run hk hb,
    right_run he ha, right_run he hb, share_run he hb, Data.forward, touches]

open Classical in
theorem emit_run (hn : n.run s = encodeNat g.n) (hk : k.run s = encodeNat g.k)
    (he : es.run s = bitEncode g.E) (ha : Reads s a x) (hb : Reads s b y) :
    (emit n k es a b).run s =
      if g.accept x y then delimit (bitEncode (g.code x, g.code y)) else [] := by
  simp only [emit, both, either, lt, branch, pack, lit, label_run hn hk ha, label_run hn hk hb,
    decode_encodeNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, valid_run hn hk ha,
    valid_run hn hk hb, direction_run hk he ha hb, direction_run hk he hb ha, List.append_nil]
  congr 1

theorem tail_run (d : ℕ) (s : Bits) : (tail d).run s = afterFrame^[d] s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tail, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg afterFrame ih

theorem read_run (d : ℕ) (s : Bits) : (read d).run s = firstFrame (afterFrame^[d] s) :=
  congrArg firstFrame (tail_run d s)

def payload (n k m : ℕ) (es : Edges) : Bits :=
  delimit (encodeNat n) ++ (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat m))

open Classical in
theorem serialize (g : Data) (l : List (Data.Addr × Data.Addr)) :
    bitEncode ((l.filter fun e => decide (g.accept e.1 e.2)).map
      fun e => (g.code e.1, g.code e.2)) = l.flatMap fun e =>
        if g.accept e.1 e.2 then delimit (bitEncode (g.code e.1, g.code e.2)) else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_cons]
    by_cases h : g.accept a.1 a.2
    · simp only [h, decide_true, ite_true, List.map_cons, ← ih]
      rfl
    · simp [h, ih]

theorem edges_run (g : Data) (fuel : Bits) (m : ℕ) :
    allEdges.run (delimit fuel ++ payload g.n g.k m g.E) = bitEncode (g.edgeList fuel.length) := by
  rw [Data.edgeList, serialize]
  simp only [allEdges, loop, read_run, Function.iterate_succ_apply, Function.iterate_zero_apply,
    firstFrame_delimit, afterFrame_delimit, Data.addresses, SProd.sprod, List.product,
    List.flatMap_assoc, List.flatMap_map]
  iterate 8 (apply List.flatMap_congr; intro _ _)
  apply emit_run <;> first | constructor <;>
    simp [fields, read_run, Function.iterate_succ_apply, payload] |
    simp [read_run, Function.iterate_succ_apply, payload]

theorem count_run (g : Data) (m : ℕ) (hm : g.n ≤ m) :
    ((List.range m).flatMap fun j => if j < g.n ∧ g.k ≤ j + 1 then [false] else []).length =
      g.n + 1 - g.k := by
  let P (j : ℕ) := j < g.n ∧ g.k ≤ j + 1
  have count (l : List ℕ) : (l.flatMap fun j => if P j then [false] else []).length =
      (l.filter fun j => decide (P j)).length := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : P a <;> simp [h, ih]
  rw [count, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have h : ((List.range m).filter fun j => decide (P j)).toFinset = Ico (g.k - 1) g.n := by
    ext j
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, P, List.mem_range, mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  have := g.pos
  omega

theorem threshold_run (g : Data) (fuel : Bits) (hm : g.n ≤ fuel.length) :
    threshold.run (delimit fuel ++ payload g.n g.k (g.k.choose 2) g.E) = encodeNat g.budget := by
  simp only [threshold, plus, times, len, loop, branch, both, neg, lt, num, lit, read_run,
    tail_run, Function.iterate_succ_apply, Function.iterate_zero_apply, firstFrame_delimit,
    afterFrame_delimit, payload, decode_encodeNat, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, count_run g _ hm,
    BinaryNatEncoding.bitEncode_nat]
  rfl

theorem empty_run (fuel : Bits) : mainMap.run (delimit fuel ++ []) = [] := by
  simp only [mainMap, Function.comp_apply, branch, either, tail_run, Function.iterate_succ_apply,
    Function.iterate_zero_apply, afterFrame_delimit, List.isEmpty_nil, Bool.true_or, ite_true]
  rfl

theorem main_run (fuel : Bits) (n k : ℕ) (es : Edges) :
    mainMap.run (delimit fuel ++ payload n k (k.choose 2) es) =
      if n < k then [] else if k = 0 then bitEncode ((1, [], 0) : TreewidthInstance) else
        delimit (encodeNat (n * n * k + n * n * k + 1)) ++
          (delimit (allEdges.run (delimit fuel ++ payload n k (k.choose 2) es)) ++
            threshold.run (delimit fuel ++ payload n k (k.choose 2) es)) := by
  have hem : (payload n k (k.choose 2) es).isEmpty = false := by
    unfold payload
    cases encodeNat n <;> rfl
  simp only [mainMap, Function.comp_apply, branch, either, lt, eqn, pack, plus, times, size, num,
    lit, tail_run, read_run, Function.iterate_succ_apply, Function.iterate_zero_apply,
    afterFrame_delimit, hem, Bool.false_or]
  simp only [payload, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq]

theorem main_output (g : Data) (fuel : Bits) (hm : g.n ≤ fuel.length) :
    mainMap.run (delimit fuel ++ payload g.n g.k (g.k.choose 2) g.E) =
      bitEncode (g.output fuel.length) := by
  rw [main_run, ite_eq_right (not_lt.mpr g.le), ite_eq_right g.pos.ne', edges_run,
    threshold_run g fuel hm]
  rfl

theorem singleton_yes : treewidthDuallyChordalDec (bitEncode ((1, [], 0) : TreewidthInstance)) =
    true := by
  simp only [treewidthDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], Equiv.refl _, fun i => ⟨i, le_rfl, Or.inl rfl,
    fun _ _ _ _ _ _ => .inl (Subsingleton.elim ..)⟩⟩, ?_⟩
  exact treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (by simp)
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim) (fun _ => Or.inl rfl)

theorem correct (x : Bits) : cliqueDec x = treewidthDuallyChordalDec (reduce x) := by
  have no : treewidthDuallyChordalDec [] = false := rfl
  unfold reduce cliqueToDensest
  cases hd : decodeKG x with
  | none =>
    rw [empty_run, no]
    exact kgDec_of_decodeKG_eq_none hd
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hd
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true, exists_natClique_iff]
      let fuel := encodeKG k n bits
      change _ ↔ treewidthDuallyChordalDec
        (mainMap.run (delimit fuel ++ payload n k (k.choose 2) (edgesOfBits n bits))) = true
      by_cases hkn : n < k
      · rw [main_run, ite_eq_left hkn, no]
        refine iff_of_false ?_ (by decide)
        rintro ⟨S, hS, hcard, _⟩
        have hi : S ⊆ range n := fun j hj => mem_range.mpr (hS j hj)
        have := card_le_card hi
        rw [hcard, card_range] at this
        omega
      by_cases hk : k = 0
      · rw [main_run, ite_eq_right hkn, ite_eq_left hk, singleton_yes]
        exact iff_of_true ⟨∅, by simp [hk]⟩ rfl
      let g : Data := ⟨n, k, edgesOfBits n bits, Nat.pos_of_ne_zero hk, le_of_not_gt hkn⟩
      have hm : g.n ≤ fuel.length := by simp [g, fuel, encodeKG]; omega
      have ht : 2 < fuel.length := by simp [fuel, encodeKG]; omega
      rw [main_output g fuel hm, Data.output_iff hm ht]
      have edge {i j : ℕ} (hij : i < j) (hj : j < n) :
          linked g.E i j ↔ adjBits n bits i j = true := by
        change (i, j) ∈ edgesOfBits n bits ∨ (j, i) ∈ edgesOfBits n bits ↔ _
        rw [or_iff_left (fun h => hij.not_gt (edge_increasing h).1), mem_edges hb hij hj]
      constructor
      · rintro ⟨S, hS, hs, hc⟩
        exact ⟨S, fun j hj => mem_range.mpr (hS j hj), hs,
          fun i hi j hj h => (edge h (hS j hj)).mpr (hc i hi j hj h)⟩
      · rintro ⟨S, hS, hs, hc⟩
        exact ⟨S, fun _ hj => mem_range.mp (hS hj), hs,
          fun i hi j hj h => (edge h (mem_range.mp (hS hj))).mp (hc i hi j hj h)⟩
    · simp only [hb, ite_false, false_and, empty_run, no, Bool.false_eq_true]

end Emit

end

/-- **SAT reduces to TREEWIDTH OF DUALLY CHORDAL GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brandstädt, Chepoi and Dragan (1998), Theorem 9.2; Arnborg,
Corneil and Proskurowski (1987). -/
public theorem satDec_polyManyOneRed_treewidthDuallyChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthDuallyChordalDec :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans ⟨Emit.reduce, Emit.poly, Emit.correct⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
