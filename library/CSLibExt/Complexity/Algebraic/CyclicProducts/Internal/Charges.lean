/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Moments
import Mathlib.Tactic.Linarith

/-!
# Transferring conditional charges across crossed products

For a fixed visible label, subtract the common price of its unforced cards.
The remaining prices are supported only where a zero component forces the
observed tag to coincide with the tag on one of the already identified faces.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Row

open Finset

noncomputable section

variable {r : Row} {n : ℕ}

private abbrev Prices (r : Row) := r.Atom → ℕ → ℤ

/-- Keep the whole block at the root and otherwise take the selected half. -/
@[expose] public def focus (r : Row) (q : Bool) (x : Block) :=
  if r.source.root then x else if q then rhs r.source.childLevel x else lhs r.source.childLevel x

/-- Read the child-level tag of the focused block. -/
@[expose] public def takeTag (r : Row) (q : Bool) (x : Block) :=
  tag r.source.childLevel (r.focus q x)

/-- For an admissible row, use the original index on the front and the other index on the rear. -/
@[expose] public def Admissible.atWing (h : r.Admissible) (q : Bool) (i : r.Atom) :=
  if q then h.other i else i

/-- Evaluate the card's side cost on the observed tags, using zero for the second tag at the
root. -/
@[expose] public def readCost (r : Row) (b : Bool) (i : r.Atom) (x : Block) :=
  r.cost b (r.entry i) (r.takeTag false x) (if r.source.root then 0 else r.takeTag true x)

private def Admissible.charge (h : r.Admissible) (d : r.Hand n) (v : r.Grid n) (p : r.Prices) :=
  ∑ j, (p (d.val j) (r.takeTag false (v j)) + (if r.source.root then 0 else
      p (h.other (d.val j)) (r.takeTag true (v j))))

private def amount (r : Row) (b : Bool) (p : r.Prices) :=
  ∑ i, totalOf ((r.entry i).child.hist b) (p i)

private def Admissible.Paid (h : r.Admissible) (b : Bool) (d : r.Hand n) (v : r.Grid n)
    (p : r.Prices) :
    Prop := h.charge d v p = (n : ℤ) * r.amount b p

private def Affine (r : Row) (b : Bool) (p : r.Prices) :=
  ∀ i, LinearTag r.source.childLevel ((r.weights i).label b) (p i)

private def price (r : Row) (b : Bool) : r.Prices := fun i => (r.entry i).raw b

private def Tracked (r : Row) (b : Bool) (s : Axis) (p : r.Prices) :=
  ∀ i, p i ≠ 0 → s = visible b ∨
    (r.weights i).forced b = true ∧ s = witnessAxis (r.weights i) b

variable {x y z : r.Grid n} {d : r.Hand n} {b : Bool} {p q : r.Prices}

private theorem Admissible.Paid.add {h : r.Admissible} (hp : h.Paid b d x p) (hq : h.Paid b d x q) :
    h.Paid b d x (p + q) := by
  unfold Paid charge amount totalOf at *
  cases hr : r.source.root <;>
    simp only [Pi.add_apply, hr, Bool.false_eq_true, ↓reduceIte, add_zero, mul_add,
      List.sum_map_add, sum_add_distrib] at * <;> linarith

private theorem Admissible.Paid.transfer {h : r.Admissible} {e : r.Hand n} (hp : h.Paid b d x p)
    (same : ∀ j a, (a = true → r.source.root = false) →
      p (h.atWing a (d.val j)) (r.takeTag a (x j)) = p (h.atWing a (e.val j)) (r.takeTag a (y j))) :
    h.Paid b e y p := by
  unfold Paid at *
  rw [← hp]
  symm
  refine sum_congr rfl fun j _ => congrArg₂ (· + ·) (same j false (by simp)) ?_
  cases hr : r.source.root
  · exact same j true (fun _ => hr)
  · rfl

variable (h : r.Admissible)

include h

private theorem Admissible.front_tag {s : Axis} (v : r.Input n s) (j : r.Slots n) :
    r.takeTag false (h.paint v j) = tag r.source.childLevel (h.get v j (front r)) := by
  cases hr : r.source.root
  · simp only [takeTag, focus, paint, hr, Bool.false_eq_true, ↓reduceIte,
      left_combine (h.depth_lt hr), tag_clear]
  · simp only [takeTag, focus, paint, hr, ↓reduceIte]

private theorem Admissible.rear_tag {s : Axis} (v : r.Input n s) (j : r.Slots n)
    (hr : r.source.root = false) :
    r.takeTag true (h.paint v j) = tag r.source.childLevel (h.get v (h.swap n j) (rear r)) := by
  simp only [takeTag, focus, paint, hr, Bool.false_eq_true, ↓reduceIte,
    right_combine (h.depth_lt hr), tag_clear]

private theorem Admissible.paid {s : Axis} (v : r.Input n s) (d : r.Hand n)
    (ha : r.Affine b p) (ht : r.Tracked b s p) : h.Paid b d (h.spread d v) p := by
  let g (i : r.Atom) (w : Block) := p i (tag r.source.childLevel w)
  have each (i : r.Atom) : ∑ k, g i ((v i).val k) =
      (n : ℤ) * totalOf ((r.entry i).child.hist b) (p i) := by
    by_cases he : p i = 0
    · simp [g, he, totalOf]
    have hf : LinearTag (r.entry i).child.level ((r.weights i).label b) (p i) := by
      rw [(h.card i).2.1]; exact ha i
    have hz := (v i).property.2 b (ht i he) _ hf
    rw [(h.card i).2.1] at hz
    exact hz
  unfold Paid charge amount
  rw [mul_sum]
  simp_rw [← each]
  rw [← h.grid_sum v g]
  conv_rhs => rw [← Equiv.sum_comp d.order]
  refine sum_congr rfl fun j _ => ?_
  simp only [spread, Function.comp_apply, g, h.front_tag, h.swap_fst, Deal.fst]
  cases hr : r.source.root
  · rw [h.rear_tag v _ hr]
  · rfl

private theorem Admissible.same_label (a : Bool) (i j : r.Atom)
    (eq : (r.weights i).label b = (r.weights j).label b) :
    (r.weights (h.atWing a i)).label b = (r.weights (h.atWing a j)).label b := by
  cases a
  · exact eq
  · change (r.weights (h.other i)).label b = (r.weights (h.other j)).label b
    by_cases hr : r.source.root = false
    · have := h.combined_weight hr i b
      have := h.combined_weight hr j b
      omega
    · simp only [other, dite_eq_right hr, eq]

/-- In an admissible row, a focused spread block has the selected wing's card weight on its face
at child level. -/
public theorem Admissible.focus_weight {s : Axis} (v : r.Input n s) (d : r.Hand n) (j : r.Slots n)
    (a : Bool) : weight r.source.childLevel (r.focus a (h.spread d v j)) =
      (r.weights (h.atWing a (d.val j))).get s := by
  cases hr : r.source.root
  · cases a <;> simp only [spread, Function.comp_apply, paint, focus, hr, Bool.false_eq_true,
      ↓reduceIte, left_combine (h.depth_lt hr), right_combine (h.depth_lt hr), weight_clear,
      h.get_weight, h.swap_fst, Deal.fst, atWing]
  · simp only [spread, Function.comp_apply, paint, focus, hr, ↓reduceIte, h.get_weight, Deal.fst,
      atWing, other, Bool.true_eq_false, ↓reduceDIte, ite_self]

/-- In an admissible row, focusing a source-level link on either wing gives a child-level link. -/
public theorem Admissible.focus_link {x y z : Block} (l : link r.source.level x y z) (a : Bool) :
    link r.source.childLevel (r.focus a x) (r.focus a y) (r.focus a z) := by
  cases hr : r.source.root
  · rw [← h.parent, cut_link (h.depth_lt hr)] at l
    cases a <;> simp only [focus, hr, Bool.false_eq_true, ↓reduceIte]
    · exact l.1
    · exact l.2
  · have h3 : r.source.level = 3 := beq_iff_eq.mp hr
    rw [h3] at l
    simp only [focus, hr, ↓reduceIte, Profile.childLevel, h3]
    exact l

private theorem Admissible.base_price (b : Bool) :
    ∃ p : r.Prices, r.Affine b p ∧
      (∀ i j, (r.weights i).label b = (r.weights j).label b → p i = p j) ∧
      ∀ i, (r.weights i).forced b = false → p i = r.price b i := by
  classical
  let ok (j : ℕ) (i : r.Atom) := (r.weights i).label b = j ∧ (r.weights i).forced b = false
  let f (j : ℕ) : ℕ → ℤ := if t : ∃ i, ok j i then r.price b t.choose else 0
  refine ⟨fun i => f ((r.weights i).label b), ?_, fun i j e => congrArg f e, ?_⟩
  · intro i
    dsimp only [f]
    split
    · rename_i t
      have he : (r.weights t.choose).label b = (r.weights i).label b := t.choose_spec.1
      exact fun hh h4 => (h.side_price t.choose b).2.1 hh (he.trans h4)
    · intro _ _; simp
  · intro i hi
    have t : ∃ j, ok ((r.weights i).label b) j := ⟨i, rfl, hi⟩
    dsimp only [f]
    rw [dite_eq_left t]
    have e := (h.side_price i b).2.2 hi _ t.choose_spec.1 t.choose_spec.2
    funext k
    unfold price Card.raw
    rw [e]

omit h in
private def Select (r : Row) (b : Bool) (s : Axis) (p : r.Prices) : r.Prices :=
  fun i => if witnessAxis (r.weights i) b = s then r.price b i - p i else 0

private theorem Admissible.paid_correction {s : Axis} (v : r.Input n s) (a : r.Hand n)
    (hp : r.Affine b p) (hz : ∀ i, (r.weights i).forced b = false → p i = r.price b i)
    (eq : ∀ j u, let i := h.atWing u (a.val j)
      (r.weights i).forced b = true → witnessAxis (r.weights i) b = s →
      r.takeTag u (h.spread a v j) = r.takeTag u (y j)) :
    h.Paid b a y (r.Select b s p) := by
  have hot (i : r.Atom) (he : r.Select b s p i ≠ 0) :
      (r.weights i).forced b = true ∧ witnessAxis (r.weights i) b = s := by
    by_cases hx : (r.weights i).forced b = false
    · simp [Select, hz i hx] at he
    · refine ⟨by simpa using hx, ?_⟩
      by_contra e
      simp [Select, e] at he
  have aff : r.Affine b (r.Select b s p) := by
    intro i h2 hw
    have h1 := (h.side_price i b).2.1 h2 hw
    have h0 := hp i h2 hw
    unfold Select
    split
    · simp only [Pi.sub_apply, price]; omega
    · simp
  have tr : r.Tracked b s (r.Select b s p) := fun i hi =>
    Or.inr ⟨(hot i hi).1, (hot i hi).2.symm⟩
  refine (h.paid v a aff tr).transfer ?_
  intro j u _
  by_cases he : r.Select b s p (h.atWing u (a.val j)) = 0
  · rw [he]; rfl
  · obtain ⟨hu, hw⟩ := hot _ he
    rw [eq j u hu hw]

omit h in
private theorem forced_tag {k : ℕ} (hk : k ≤ 2) {x y z : Block} (hl : link k x y z)
    (hz : weight k z = 0) : tag k x = tag k y := by
  have he := link_forced ((link_cycle k z x y).mpr hl) hz
  simpa only [tag_clear, dual_tag hk] using congrArg (tag k) he

private theorem Admissible.crossed (a c : r.Hand n) (u : r.Input n .x) (v : r.Input n .y)
    (w : r.Input n (visible b))
    (he : ∀ j, (r.weights (a.val j)).label b = (r.weights (c.val j)).label b)
    (hl : ∀ j, ∀ q, let i := h.atWing q (a.val j)
      let obs := r.takeTag q (h.spread c w j)
      (r.weights i).forced b = true →
        (if witnessAxis (r.weights i) b = .x then r.takeTag q (h.spread a u j)
         else r.takeTag q (h.spread a v j)) = obs) :
    h.Paid b a (h.spread c w) (r.price b) := by
  obtain ⟨p, hp, hs, hz⟩ := h.base_price b
  have base : h.Paid b a (h.spread c w) p := by
    refine (h.paid w c hp (fun _ _ => Or.inl rfl)).transfer ?_
    intro j q _
    rw [hs _ _ (h.same_label q _ _ (he j).symm)]
  have ex : h.Paid b a (h.spread c w) (r.Select b .x p) := by
    refine h.paid_correction u a hp hz ?_
    intro j q
    dsimp only
    intro hf hw
    simpa only [hw, ↓reduceIte] using hl j q hf
  have ey : h.Paid b a (h.spread c w) (r.Select b .y p) := by
    refine h.paid_correction v a hp hz ?_
    intro j q
    dsimp only
    intro hf hw
    simpa only [hw, reduceCtorEq, ↓reduceIte] using hl j q hf
  have sum : p + r.Select b .x p + r.Select b .y p = r.price b := by
    funext i t
    by_cases e : (b && (r.weights i).x == 0) = true <;>
      simp only [Select, witnessAxis, Pi.add_apply, e, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Pi.zero_apply, Pi.sub_apply] <;> ring
  rw [← sum]
  exact (base.add ex).add ey

private theorem Admissible.total_eq {v : r.Grid n} (hc : h.Paid b d v (r.price b)) :
    ∑ j, r.readCost b (d.val j) (v j) = (n : ℤ) * r.totalSide b := by
  have localEq (j : r.Slots n) : r.readCost b (d.val j) (v j) =
      ((r.entry (d.val j)).test b).base +
      (r.price b (d.val j) (r.takeTag false (v j)) + (if r.source.root then 0 else
        r.price b (h.other (d.val j)) (r.takeTag true (v j)))) := by
    cases hr : r.source.root
    · simp only [readCost, cost, hr, Bool.false_eq_true, ↓reduceIte, price, h.partner_eq _ hr,
        add_assoc]
    · simp only [readCost, cost, hr, ↓reduceIte, price, add_zero]
  simp_rw [localEq]
  rw [sum_add_distrib, show (∑ j, (((r.entry (d.val j)).test b).base : ℤ)) =
      ∑ i, (r.copies i * n) • (((r.entry i).test b).base : ℤ) from
      d.sum (fun i => (((r.entry i).test b).base : ℤ))]
  unfold Paid charge amount at hc
  rw [hc, totalSide, ← Fin.sum_univ_fun_getElem, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [copies, entry, List.get_eq_getElem, nsmul_eq_mul, Nat.cast_mul, price, totalOf,
    mul_add]
  ring

/-- For an admissible row with pointwise linked spreads, if the y and z hands match the x hand's
respective labels everywhere, charging the y spread against the x hand gives `n` times the y
total. -/
public theorem Admissible.crossY (a c e : r.Hand n) (u : r.Input n .x) (v : r.Input n .y)
    (w : r.Input n .z)
    (hy : ∀ j, (r.weights (a.val j)).y = (r.weights (c.val j)).y)
    (hz : ∀ j, (r.weights (a.val j)).z = (r.weights (e.val j)).z)
    (hl : ∀ j, link r.source.level (h.spread a u j) (h.spread c v j) (h.spread e w j)) :
    ∑ j, r.readCost false (a.val j) (h.spread c v j) = (n : ℤ) * r.totalSide false := by
  apply h.total_eq
  refine h.crossed (b := false) a c u v v hy ?_
  intro j q
  dsimp only
  intro he
  have hz' : (r.weights (h.atWing q (a.val j))).z = 0 := by
    simp only [Weights.forced, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at he
    exact he.1.1
  have eq : (r.weights (h.atWing q (a.val j))).z = (r.weights (h.atWing q (e.val j))).z :=
    h.same_label (b := true) q _ _ (hz j)
  change r.takeTag q (h.spread a u j) = _
  exact forced_tag h.child_level (h.focus_link (hl j) q) ((h.focus_weight w e j q).trans
    (eq.symm.trans hz'))

/-- For an admissible row with pointwise linked spreads and the same hand on x and y, if the z
labels match that hand everywhere, charging the z spread against it gives `n` times the z total. -/
public theorem Admissible.crossZ (a e : r.Hand n) (u : r.Input n .x) (v : r.Input n .y)
    (w : r.Input n .z)
    (hz : ∀ j, (r.weights (a.val j)).z = (r.weights (e.val j)).z)
    (hl : ∀ j, link r.source.level (h.spread a u j) (h.spread a v j) (h.spread e w j)) :
    ∑ j, r.readCost true (a.val j) (h.spread e w j) = (n : ℤ) * r.totalSide true := by
  apply h.total_eq
  refine h.crossed (b := true) a e u v w hz ?_
  intro j q
  dsimp only
  intro he
  have l := h.focus_link (hl j) q
  simp only [Weights.forced, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at he
  rcases he.2 with hx | hy
  · simp only [witnessAxis, hx.1, beq_self_eq_true, Bool.and_self, ↓reduceIte, reduceCtorEq]
    exact forced_tag h.child_level ((link_cycle _ _ _ _).mp l) ((h.focus_weight u a j q).trans hx.1)
  · have nx : ((r.weights (h.atWing q (a.val j))).x == 0) = false := beq_eq_false_iff_ne.mpr hy.2
    simp only [witnessAxis, nx, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact (forced_tag h.child_level ((link_cycle _ _ _ _).mpr l)
      ((h.focus_weight v a j q).trans hy.1)).symm

/-- For a visible input and hand in an admissible row, the read-cost discounts at each slot sum
to at most one over cards matching its visible label. -/
public theorem Admissible.read_sum (b : Bool) (c : r.Hand n) (v : r.Input n (visible b))
    (j : r.Slots n) :
    (∑ i, if (r.weights i).label b == (r.weights (c.val j)).label b then
      Real.exp (-(r.readCost b i (h.spread c v j) : ℝ) / unitCost) else 0) ≤ 1 := by
  have ht (q : Bool) := tag_bound h.child_level (r.focus q (h.spread c v j))
  simp only [h.focus_weight, Weights.get_visible] at ht
  apply h.side_sum
  · rw [← Weights.get_visible, ← h.parent]
    exact h.child_bound _ _
  · exact ht false
  · cases hr : r.source.root
    · rw [obs, ite_eq_right (by simp [hr]), ite_eq_right (by simp), List.mem_range,
        ← h.combined_weight hr (c.val j) b, Nat.add_sub_cancel_left]
      exact ht true
    · simp [obs, hr]

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Row
