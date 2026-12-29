/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Certificate
public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Entropy
import Mathlib.Tactic.Linarith

/-!
# Interpretation of the local tests
For an admissible (nonterminal) row `r`:

- Each permitted weight triple has exactly one card.
- Each tested conditional cost gives a subprobability on the cards with the indicated label.
- For `k²` repetitions with `k > 0`, the logarithm of the number of distinct deals
  is at least `k² * r.entropy / unitCost - errorBudget r.copies * k`.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset

/-- For an additive commutative monoid, summing over `Fin xs.length` equals summing over
`ids xs`. -/
theorem sum_ids {A R : Type} [AddCommMonoid R] (xs : List A) (f : ℕ → R) :
    ∑ i : Fin xs.length, f i.val = ((ids xs).map f).sum := by
  rw [ids, Fin.sum_univ_eq_sum_range, ← List.sum_toFinset f (List.nodup_range (n := xs.length))]
  congr 1
  ext i
  simp

/-- Each row of a verified table passes the shape check. -/
theorem Row.legal {rs : List Row} (H : Verified rs) {r : Row} (hr : r ∈ rs) :
    r.checkShape = true := List.all_eq_true.mp H.shape r hr

namespace Row

/-- A card index ranges over the row's list of cards. -/
abbrev Atom (r : Row) := Fin r.cards.length
/-- Read the card at a valid index. -/
abbrev entry (r : Row) := r.cards.get
/-- Read the weight triple of the indexed card. -/
abbrev weights (r : Row) (i : r.Atom) := (r.entry i).weight
/-- Read the multiplicity of the indexed card. -/
abbrev copies (r : Row) (i : r.Atom) := (r.entry i).count
/-- The slots contain `n` times the prescribed number of copies of each card. -/
abbrev Slots (r : Row) (n : ℕ) := Positions r.copies n
/-- A hand deals the row's card indices with multiplicities scaled by `n`. -/
abbrev Hand (r : Row) (n : ℕ) := Deal r.copies n

variable {r : Row}

/-- An admissible row is nonterminal and passes both shape and normalisation checks. -/
structure Admissible (r : Row) : Prop where
  shape : r.checkShape = true
  active : r.source.terminal = false
  norm : r.checkNorm = true

variable (h : r.Admissible)

/-- A nonterminal row in a verified table is admissible. -/
theorem admissible_of_mem {rs : List Row} (H : Verified rs) (hr : r ∈ rs)
    (ha : r.source.terminal = false) : r.Admissible := by
  refine ⟨Row.legal H hr, ha, ?_⟩
  simpa only [ha, Bool.false_or] using List.all_eq_true.mp H.normalized r hr

/-- Passing the shape check gives positive count, level at most three, the required total weight
off the root and both histogram checks. -/
theorem shape_spec (h : r.checkShape = true) : 0 < r.source.count ∧ r.source.level ≤ 3 ∧
    (r.source.root = true ∨ r.source.weight.total = 2 ^ (r.source.level + 1)) ∧
    r.checkHist false = true ∧ r.checkHist true = true := by
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

include h

/-- An admissible row has positive level, correct total count and distinct card weights covering
every allowed triple, with every card checked. -/
theorem Admissible.spec : 0 < r.source.level ∧ (r.cards.map Card.count).sum = r.source.count ∧
    (r.cards.map Card.weight).Nodup ∧ r.complete = true ∧ ∀ i, r.checkCard (r.entry i) = true := by
  have a := h.shape
  simp only [checkShape, h.active, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc] at a
  obtain ⟨_, _, _, _, _, l, _, _, s, nd, c, m⟩ := a
  exact ⟨l, s, nd, c, fun i => m _ (List.get_mem _ i)⟩

/-- Each card of an admissible row satisfies the count, level, weight, entropy and price tests,
with a complementary mirror of equal multiplicity off the root. -/
theorem Admissible.card (i : r.Atom) :
    let e := r.entry i
    0 < e.count ∧ e.child.level = r.source.childLevel ∧
    e.child.count = r.source.fan * e.count ∧ e.weight.total = 2 ^ r.source.level ∧
    digits * e.count ≤ r.source.count * below e.entropy rounds ∧
    (r.source.root = true ∨ (e.mirror < r.cards.length ∧
      (r.partner e).weight = r.source.weight.complement e.weight ∧
      (r.partner e).count = e.count ∧ e.weight.x + (r.partner e).weight.x = r.source.weight.x ∧
      e.weight.y + (r.partner e).weight.y = r.source.weight.y ∧
      e.weight.z + (r.partner e).weight.z = r.source.weight.z)) ∧
    r.uniform false e = true ∧ r.uniform true e = true := by
  simpa only [checkCard, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    and_assoc, ge_iff_le, Card.weight] using h.spec.2.2.2.2 i

/-- In an admissible row, a weight triple determines at most one card index. -/
theorem Admissible.injective : Function.Injective r.weights := by
  intro i j he
  have inj := List.Nodup.get_inj_iff h.spec.2.2.1
    (i := i.cast (List.length_map (f := Card.weight)).symm)
    (j := j.cast (List.length_map (f := Card.weight)).symm)
  simpa [Row.weights, Row.entry, List.get_eq_getElem] using inj.mp (by
    simpa [Row.weights, Row.entry, List.get_eq_getElem] using he)

/-- Each allowed weight triple occurs in an admissible row. -/
theorem Admissible.full (w : Weights) (hw : r.source.allowed w = true) :
    ∃ i, r.weights i = w := by
  have ht : w.x + w.y + w.z = 2 ^ r.source.level := by
    exact of_decide_eq_true (by simpa only [Profile.allowed, Weights.total,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hw).1)
  have c := h.spec.2.2.2.1
  simp only [complete, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at c
  have t := c w.x (by omega) w.y (by omega)
  rw [show (⟨w.x, w.y, 2 ^ r.source.level - (w.x + w.y)⟩ : Weights) = w by
    rw [show 2 ^ r.source.level - (w.x + w.y) = w.z by omega]] at t
  obtain ⟨e, he, rfl⟩ := t.resolve_left (by simp [hw])
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  exact ⟨i, rfl⟩

/-- The card multiplicities of an admissible row sum to its source count. -/
theorem Admissible.mass : ∑ i, r.copies i = r.source.count :=
  (Fin.sum_univ_fun_getElem r.cards Card.count).trans h.spec.2.1

/-- For an admissible row and `k > 0`, the log hand count at `k²` is at least
`k² * r.entropy / unitCost - errorBudget r.copies * k`. -/
theorem Admissible.deal_lower {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 * r.entropy / unitCost ≤
      Real.log (Fintype.card (r.Hand (k ^ 2))) + errorBudget r.copies * k := by
  have v := inventory_rate r.copies (fun _ => Unit) (fun i => (r.entry i).entropy)
    (fun i => (h.card i).1) (shape_spec h.shape).1 h.mass (fun _ => by simp) hk
    (fun i => by simpa only [Fintype.card_unit, mul_one] using (h.card i).2.2.2.2.1)
  have e : ∑ i, r.copies i * (r.entry i).entropy = r.entropy :=
    Fin.sum_univ_fun_getElem r.cards fun a => a.count * a.entropy
  simpa only [e, Fintype.card_unit, one_pow, prod_const_one, mul_one, Hand, Deal,
    Fintype.card_coe] using v.2

omit h in
private theorem prob_sum (test : Card → Bool) (f : Card → ℤ)
    (hc : (r.cards.map fun e => if test e then upperCost (f e) else 0).sum ≤ digits) :
    (∑ i, if test (r.entry i) then Real.exp (-(f (r.entry i) : ℝ) / unitCost) else 0) ≤ 1 := by
  rw [← Fin.sum_univ_fun_getElem] at hc
  have hd : 0 < (digits : ℝ) := by positivity
  refine le_trans (b := ∑ i : r.Atom, ((if test (r.entry i) then upperCost (f (r.entry i))
    else 0 : ℕ) : ℝ) / digits) (sum_le_sum fun i hi => ?_) ?_
  · by_cases e : test (r.entry i) = true
    · have hi' := (single_le_sum (f := fun i => if test (r.entry i) then upperCost (f (r.entry i))
        else 0) (fun _ _ => Nat.zero_le _) hi).trans hc
      simp only [e, ↓reduceIte, upperCost] at hi' ⊢
      split at hi'
      · omega
      · rename_i hn
        rw [ite_eq_right hn]
        have a := (discount_bounds (f (r.entry i)).toNat).2
        unfold discount at a
        have eq : ((f (r.entry i)).toNat : ℝ) = (f (r.entry i) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hn)
        rw [eq] at a
        exact a
    · rw [ite_eq_right e, ite_eq_right e, Nat.cast_zero, zero_div]
  · rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ hd, one_mul]
    exact_mod_cast hc

/-- For an admissible row and x weight at most `2^level`, the corresponding first-cost discounts
sum to at most one. -/
theorem Admissible.first_sum (j : ℕ) (hj : j ≤ 2 ^ r.source.level) :
    (∑ i, if (r.weights i).x == j then Real.exp (-(r.first (r.weights i) : ℝ) / unitCost)
      else 0) ≤ 1 := by
  have hn := List.all_eq_true.mp h.norm j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  exact prob_sum (r := r) (fun e => e.weight.x == j) (fun e => r.first e.weight) hn.1.1

/-- For an admissible row, label at most `2^level`, valid first class and permitted second
observation, the matching side-cost discounts sum to at most one. -/
theorem Admissible.side_sum (s : Bool) (a i j : ℕ) (ha : a ≤ 2 ^ r.source.level)
    (hi : i < classes r.source.childLevel a) (hj : j ∈ r.obs s a) :
    (∑ e, if (r.weights e).label s == a then Real.exp (-(r.cost s (r.entry e) i j : ℝ) /
      unitCost) else 0) ≤ 1 := by
  have hn := List.all_eq_true.mp h.norm a (List.mem_range.mpr (Nat.lt_succ_of_le ha))
  simp only [Bool.and_eq_true] at hn
  have hs : r.checkSide s a = true := by
    cases s
    · exact hn.1.2
    · exact hn.2
  have hi' := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  exact prob_sum (r := r) (fun e => e.weight.label s == a) (fun e => r.cost s e i j)
    (of_decide_eq_true (List.all_eq_true.mp hi' j hj))

end Row
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
