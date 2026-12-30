/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Positive
public import MathlibExt.MeasureTheory.ScottishBook163.Admission

/-!
# Finite prices and independence of a prefix

Suppose a mark in `limitFamily k` has weight less than `16` and at least a quarter of its
indices in `(m,n]`. For every prefix through `m`, the pullback of its carrier under prefix
replacement is covered by a clopen of rank at most `n`, independent of that prefix, whose
level-`k` cost is at most twice the mark's weight.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemma 6.5)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter TopologicalSpace
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- The finite price of a clopen at a limiting layer, valued in nonnegative reals. -/
noncomputable def cost (k : ℕ) (X : Event) : ℝ≥0 := (limitCost k X).toNNReal

/-- Embedding the finite cost into the extended nonnegative reals recovers the limiting cover
cost. -/
@[simp] theorem coe_cost (k : ℕ) (X : Event) : (cost k X : ℝ≥0∞) = limitCost k X :=
  ENNReal.coe_toNNReal (limitCost_ne_top k X)

/-- The bottom clopen costs zero. -/
@[simp] theorem cost_bot (k : ℕ) : cost k ⊥ = 0 := by simp [cost, limitCost]

/-- The finite price is monotone in the covered event. -/
theorem cost_mono (k : ℕ) : Monotone (cost k) := fun _ _ h ↦
  ENNReal.coe_le_coe.mp (by rw [coe_cost, coe_cost]; exact coverCost_mono _ h)

/-- A union costs at most the sum of its two prices. -/
theorem cost_sup_le (k : ℕ) (X Y : Event) : cost k (X ⊔ Y) ≤ cost k X + cost k Y := by
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_add, coe_cost, coe_cost, coe_cost]
  exact coverCost_sup_le _ _ _

/-- The cost of a finite union is bounded by the total cost of its pieces. -/
theorem cost_sup_finset {ι : Type*} (k : ℕ) (S : Finset ι) (X : ι → Event) :
    cost k (S.sup X) ≤ ∑ i ∈ S, cost k (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sup_insert, sum_insert hi]; exact (cost_sup_le _ _ _).trans (add_le_add le_rfl ih)

/-- Price is nondecreasing with the starting level because fewer covering marks are available. -/
theorem cost_level_mono {k l : ℕ} (h : k ≤ l) (X : Event) : cost k X ≤ cost l X := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_cost, coe_cost]
  refine coverCost_antitone (fun y hy ↦ ?_) X
  rcases hy with hbase | hmark
  · exact Or.inl hbase
  · obtain ⟨r, hr, hm⟩ := Set.mem_iUnion₂.mp hmark
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨r, h.trans hr, hm⟩)

/-- The finite price of the whole product is at least sixteen at every level. -/
theorem sixteen_le_cost (k : ℕ) : 16 ≤ cost k ⊤ := by
  apply ENNReal.coe_le_coe.mp
  simpa only [ENNReal.coe_ofNat, coe_cost] using sixteen_le_limitCost k

/-- The event depends only on coordinates strictly later than `m`. -/
def Free (m : ℕ) (X : Event) : Prop := ∀ a b : Point,
  (∀ i, m < i → a i = b i) → (a ∈ X ↔ b ∈ X)

/-- Largest part of an event independent of a prescribed prefix. -/
noncomputable def freeCore (m : ℕ) (X : Event) : Event :=
  ⟨⋂ u : Prefix m, ((pinPreimage m (extendPrefix u) X : Event) : Set Point),
    isClopen_iInter_of_finite (fun u ↦ (pinPreimage m (extendPrefix u) X).isClopen)⟩

/-- Membership in the prefix-independent core means that every replacement prefix gives a point of
the event. -/
theorem mem_freeCore {m : ℕ} {X : Event} {a : Point} :
    a ∈ freeCore m X ↔ ∀ u : Prefix m, pin m (extendPrefix u) a ∈ X := Set.mem_iInter

/-- The prefix-independent core is contained in the original event. -/
theorem freeCore_le (m : ℕ) (X : Event) : freeCore m X ≤ X := by
  intro a ha
  have h := mem_freeCore.mp ha (restrictPrefix m a)
  have he : pin m (extendPrefix (restrictPrefix m a)) a = a := by
    funext i; by_cases hi : i ≤ m <;> simp [pin, extendPrefix, restrictPrefix, hi]
  exact he ▸ h

/-- Membership in the core does not depend on the replaced coordinates. -/
theorem freeCore_free (m : ℕ) (X : Event) : Free m (freeCore m X) := by
  intro a b hab
  simp only [mem_freeCore]
  apply forall_congr'
  intro u
  have he : pin m (extendPrefix u) a = pin m (extendPrefix u) b := by
    funext i
    by_cases hi : i ≤ m
    · simp [pin, hi]
    · simp [pin, hi, hab i (Nat.lt_of_not_ge hi)]
  rw [he]

/-- Taking the prefix-independent core preserves any upper bound on the rank. -/
theorem AtRank.freeCore {m n : ℕ} {X : Event} (h : AtRank n X) : AtRank n (freeCore m X) := by
  intro a b hab
  simp only [mem_freeCore]
  exact forall_congr' fun u ↦ h _ _ (hab.pin _ (extendPrefix u))

/-- Replacing early coordinates preserves membership in a prefix-independent event. -/
theorem Free.mem_pin {m : ℕ} {X : Event} (h : Free m X) (z : Point) {y : Point} :
    pin m z y ∈ X ↔ y ∈ X := h _ _ (fun i hi ↦ by simp [pin, hi.not_ge])

/-- A finite join of events independent of the same prefix is independent of that prefix. -/
theorem Free.finset_sup {ι : Type*} {m : ℕ} (S : Finset ι) (X : ι → Event)
    (h : ∀ i ∈ S, Free m (X i)) : Free m (S.sup X) := by
  intro a b hab
  change a ∈ (↑(S.sup X) : Set Point) ↔ b ∈ (↑(S.sup X) : Set Point)
  simp only [Clopens.coe_finset_sup, Set.mem_iUnion]
  exact exists_congr fun i ↦ exists_congr fun hi ↦ h i hi _ _ hab

/-- A finite join of events of rank at most `m` still has rank at most `m`. -/
theorem AtRank.finset_sup {ι : Type*} {m : ℕ} (S : Finset ι) (X : ι → Event)
    (h : ∀ i ∈ S, AtRank m (X i)) : AtRank m (S.sup X) := by
  intro a b hab
  change a ∈ (↑(S.sup X) : Set Point) ↔ b ∈ (↑(S.sup X) : Set Point)
  simp only [Clopens.coe_finset_sup, Set.mem_iUnion]
  exact exists_congr fun i ↦ exists_congr fun hi ↦ h i hi _ _ hab

/-- Projection of a cheap mark of the limiting family to a prefix-independent event. -/
theorem project_limit {k : ℕ} {x : Mark Event} (hx : x ∈ limitFamily k) (hw : x.weight < 16)
    (m n : ℕ) (z : Point) (hkeep : x.indices.card ≤
      4 * (x.indices.filter (fun i ↦ m < i ∧ i ≤ n)).card) :
    ∃ A : Event, AtRank n A ∧ Free m A ∧
      pinPreimage m z x.carrier ≤ A ∧ cost k A ≤ 2 * x.weight := by
  obtain ⟨G, hG⟩ := exists_finset_cheap_marks n
  have h2 : 2 * x.weight < 32 := by
    calc _ < 2 * 16 := mul_lt_mul_of_pos_left hw (by norm_num)
         _ = _ := by norm_num
  have hf : ∀ᶠ p in levels.toFilter, ∃ y ∈ (↑G : Set (Mark Event)), y ∈ stage k p ∧
      AtRank n y.carrier ∧ pinPreimage m z x.carrier ≤ y.carrier ∧ y.weight ≤ 2 * x.weight := by
    refine (eventually_mem_stage hx).mono fun p hp ↦ ?_
    obtain ⟨y, hy, hc, hr, hi, hwt⟩ := project_mark hp m n z hkeep
    exact ⟨y, hG k p y hy (hwt.trans_lt h2) hr hi, hy, hr, hc, hwt⟩
  obtain ⟨y, _, h⟩ := (Ultrafilter.eventually_exists_mem_iff G.finite_toSet).mp hf
  obtain ⟨_, _, hr, hcov, hwt⟩ := h.exists
  have hy := (cheap_mem_limitFamily_iff (hwt.trans_lt h2)).mpr (h.mono fun _ hp ↦ hp.1)
  refine ⟨freeCore m y.carrier, hr.freeCore, freeCore_free _ _, ?_,
    (cost_mono k (freeCore_le _ _)).trans ?_⟩
  · intro a ha
    apply mem_freeCore.mpr
    intro u
    apply hcov
    change pin m z (pin m (extendPrefix u) a) ∈ x.carrier
    rw [pin_pin]; exact ha
  · refine le_trans (b := y.weight) ?_ hwt
    apply ENNReal.coe_le_coe.mp
    rw [coe_cost]; exact coverCost_le_weight hy

end MathlibExt.MeasureTheory.Talagrand
