/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Spread
import Mathlib.Tactic.Linarith

/-!
# Propagation of the two marginal inventories

For an aligned, admissible non-root row, `spread_price` recovers the visible
face's price sum from the separate children without assuming a joint law.
The price must satisfy `LinearTag`: at level 2 and weight 4, `2 * f 3 = f 2 + f 4`.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset

noncomputable section

/-- A non-root profile of level at most three has level at most two. -/
theorem layers {p : Profile} (h : p.root = false) (hp : p.level ≤ 3) : p.level ≤ 2 := by
  simp only [Profile.root, beq_eq_false_iff_ne] at h
  omega

private theorem contrib_lt {k a b i : ℕ} (hk : k < 2) (ha : a ≤ 2 ^ (k + 1)) (hb : b ≤ 2 ^ (k + 1))
    (hi : i < classes k a) : (contribution k a b i).1 < classes (k + 1) (a + b) := by
  have e : ∀ l : Fin 2, ∀ x y : Fin (2 ^ (l.val + 1) + 1), ∀ j : Fin (classes l x),
      (contribution l x y j).1 < classes (l.val + 1) (x.val + y.val) := by decide +kernel
  exact e ⟨k, hk⟩ ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩ ⟨i, hi⟩

namespace Row

variable {r : Row} {n : ℕ} {s : Axis} (h : r.Admissible)

include h

/-- The child level of an admissible row is at most two. -/
theorem Admissible.child_level : r.source.childLevel ≤ 2 := by
  have := (shape_spec h.shape).2.1
  unfold Profile.childLevel
  omega

/-- Each face weight of a card in an admissible row is at most `2^(childLevel+1)`. -/
theorem Admissible.child_bound (i : r.Atom) (a : Axis) :
    (r.weights i).get a ≤ 2 ^ (r.source.childLevel + 1) := by
  rw [h.parent, ← (h.card i).2.2.2.1]
  change _ ≤ (r.weights i).total
  cases a <;> simp only [Weights.get, Weights.total] <;> omega

/-- In an admissible non-root row, paired labels add to the visible source label. -/
theorem Admissible.combined_weight (hr : r.source.root = false) (i : r.Atom) (b : Bool) :
    (r.weights i).label b + (r.weights (h.other i)).label b = r.source.weight.label b := by
  have a := h.weight_eq i hr
  cases b
  · exact a.2.1
  · exact a.2.2

private theorem Admissible.hist_eq (hr : r.source.root = false) (b : Bool) :
    let a := r.source.hist b
    a.length = classes r.source.level (r.source.weight.label b) ∧
      ∀ i : Fin a.length, r.histMass b i = 2 * a.get i := by
  have hc : r.checkHist b = true := by
    have j := (shape_spec h.shape).2.2.2
    cases b
    · exact j.1
    · exact j.2
  simp only [checkHist, hr, h.active, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, ids, List.mem_range] at hc
  exact ⟨hc.1.1, fun i => by
    have v := hc.2 _ i.isLt
    rw [List.getElem?_eq_getElem i.isLt] at v
    exact v⟩

/-- In an admissible row, each side price list has the required length and satisfies `LinearTag`,
and unforced cards with the same label have identical price lists. -/
theorem Admissible.side_price (i : r.Atom) (b : Bool) :
    let t := r.entry i
    (t.test b).price.length = classes r.source.childLevel (t.weight.label b) ∧
    LinearTag r.source.childLevel (t.weight.label b) (t.raw b) ∧
    (t.weight.forced b = false → ∀ j, (r.weights j).label b = t.weight.label b →
      (r.weights j).forced b = false → ((r.entry j).test b).price = (t.test b).price) := by
  have u : r.uniform b (r.entry i) = true := by
    have z := (h.card i).2.2.2.2.2.2
    cases b
    · exact z.1
    · exact z.2
  simp only [uniform, Bool.and_eq_true, beq_iff_eq] at u
  refine ⟨u.1.1, ?_, ?_⟩
  · intro hl hw
    have hr : r.source.root = true := by
      by_contra! hn
      have := h.depth_lt ((Bool.not_eq_true _).mp hn)
      omega
    simpa only [hr, hw, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      beq_iff_eq] using u.1.2
  · intro h₀ j he h₁
    have e := u.2
    rw [h₀, Bool.false_or, List.all_eq_true] at e
    have e' := e _ (List.get_mem _ j)
    change ((r.weights j).forced b || (r.weights j).label b != (r.weights i).label b ||
      ((r.entry j).test b).price == ((r.entry i).test b).price) = true at e'
    change (r.weights j).label b = (r.weights i).label b at he
    simpa only [h₁, he, bne_self_eq_false, Bool.false_or, beq_iff_eq] using e'

omit h in
private def childPrice (r : Row) (i : r.Atom) (b : Bool) (f : ℕ → ℤ) : ℕ → ℤ :=
  halfPrice r.source.childLevel ((r.weights i).label b)
    (r.source.weight.label b - (r.weights i).label b) f

private theorem sums_from_hist (hr : r.source.root = false) (b : Bool) (f : ℕ → ℤ)
    (hs : ∀ i, ((r.entry i).child.hist b).length = classes r.source.childLevel
      ((r.weights i).label b)) :
    ∑ i, totalOf ((r.entry i).child.hist b) (r.childPrice i b f) =
      2 * totalOf (r.source.hist b) f := by
  let P := r.source.hist b
  let C := fun i => (r.entry i).child.hist b
  let a := fun i => (r.weights i).label b
  let contrib := fun i j => contribution r.source.childLevel (a i) (r.source.weight.label b - a i) j
  obtain ⟨hlen, hval⟩ := h.hist_eq hr b
  have ht (i : r.Atom) (j : Fin (C i).length) : (contrib i j).1 < P.length := by
    have he := h.combined_weight hr i b
    have h1 := h.child_bound i (visible b)
    have h2 := h.child_bound (h.other i) (visible b)
    rw [Weights.get_visible] at h1 h2
    have hi : (j : ℕ) < classes r.source.childLevel (a i) := by rw [← hs]; exact j.isLt
    dsimp only [P, contrib, a]
    rw [hlen, ← he, Nat.add_sub_cancel_left, ← h.parent]
    exact contrib_lt (h.depth_lt hr) h1 h2 hi
  have hm (k : Fin P.length) :
      ∑ i, ∑ j : Fin (C i).length,
        (if (contrib i j).1 = k.val then (C i).get j * (contrib i j).2 else 0) =
      2 * P.get k := by
    rw [← hval k, histMass, ← Fin.sum_univ_fun_getElem]
    refine sum_congr rfl fun i _ => ?_
    simp only [← List.get_eq_getElem]
    rw [← sum_ids]
    refine sum_congr rfl fun j _ => ?_
    rw [List.getElem?_eq_getElem j.isLt]
    simp only [beq_iff_eq]
    rfl
  rw [totalOf_sum, mul_sum]
  have weightEq (k : Fin P.length) : 2 * ((P.get k : ℤ) * f k) =
      ∑ i, ∑ j : Fin (C i).length,
        (((if (contrib i j).1 = k.val then (C i).get j * (contrib i j).2 else 0 : ℕ) : ℤ)
          * f k) := by
    rw [← mul_assoc, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, ← hm]
    simp only [Nat.cast_sum, sum_mul]
  change _ = ∑ k : Fin P.length, 2 * ((P.get k : ℤ) * f k)
  simp_rw [weightEq]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [totalOf_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (⟨(contrib i j).1, ht i j⟩ : Fin P.length)]
  · change ((C i).get j : ℤ) * ((↑(contrib i j).2 : ℤ) * f (contrib i j).1) = _
    simp only [↓reduceIte, Nat.cast_mul, mul_assoc]
  · intro k _ he
    have ne : (contrib i j).1 ≠ k.val := fun e => he (Fin.ext e.symm)
    simp [ne]
  · simp

/-- A row is aligned if both child histograms of each card have the corresponding class counts as
lengths. -/
def Aligned (r : Row) : Prop := ∀ i b, ((r.entry i).child.hist b).length =
  classes r.source.childLevel ((r.weights i).label b)

private theorem Admissible.spread_price (hr : r.source.root = false) (hs : r.Aligned)
    (b : Bool) (v : r.Input n (visible b)) (d : r.Hand n) (f : ℕ → ℤ)
    (hf : LinearTag r.source.level (r.source.weight.label b) f) :
    ∑ j, f (tag r.source.level (h.spread d v j)) = (n : ℤ) * totalOf (r.source.hist b) f := by
  let g (i : r.Atom) (x : Block) := r.childPrice i b f (tag r.source.childLevel x)
  have left (i : r.Atom) : ∑ k, g i ((v i).val k) =
      (n : ℤ) * totalOf ((r.entry i).child.hist b) (r.childPrice i b f) := by
    have e := (v i).property.2 b (Or.inl rfl) (r.childPrice i b f) (by
      intro hh
      rw [(h.card i).2.1] at hh
      have := h.depth_lt hr
      omega)
    rw [(h.card i).2.1] at e
    exact e
  have per (j : r.Slots n) : 2 * f (tag r.source.level (h.paint v j)) =
      g j.1 (h.get v j (front r)) + (if r.source.root then 0 else
        g (h.swap n j).1 (h.get v (h.swap n j) (rear r))) := by
    have a := h.combined_weight hr j.1 b
    simp only [paint, hr, Bool.false_eq_true, ↓reduceIte, ← h.parent]
    rw [price_combine (h.depth_lt hr) _ _ (f := f)]
    · simp only [h.get_weight, h.swap_fst, Weights.get_visible, g, childPrice, ← a,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
    · rw [h.get_weight, h.get_weight, h.swap_fst, Weights.get_visible, Weights.get_visible,
        a, h.parent]
      exact hf
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  unfold spread
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp d.order (fun j => f (tag r.source.level (h.paint v j))), mul_sum]
  simp_rw [per]
  rw [h.grid_sum v g]
  simp_rw [left]
  rw [← mul_sum, sums_from_hist h hr b f (fun i => hs i b)]
  ring

omit h in
/-- Identify the repeated source positions of an admissible row with its slots. -/
def Admissible.order (h : r.Admissible) (n : ℕ) : Fin (r.source.count * n) ≃ r.Slots n :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, ← sum_mul, h.mass])).symm

/-- For an aligned admissible non-root row, spreading any input by a hand and indexing by source
position produces a certified tape. -/
theorem Admissible.certifies (hr : r.source.root = false) (hs : r.Aligned)
    (s : Axis) (v : r.Input n s) (d : r.Hand n) :
    Certified r.source n s (h.spread d v ∘ h.order n) := by
  refine ⟨fun j => h.weight_spread hr v d _, ?_⟩
  intro b h₀ f hf
  rcases h₀ with rfl | ⟨ht, _⟩
  · exact (Equiv.sum_comp (h.order n) (fun j => f (tag r.source.level (h.spread d v j)))).trans
      (h.spread_price hr hs b v d f hf)
  · have bad := (Weights.forced_spec ht).1
    have hh := h.active
    simp [Profile.terminal, hr, bad] at hh

end Row
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
