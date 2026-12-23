/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Avoidance
public import MathlibExt.MeasureTheory.ScottishBook163.Compression

/-!
# Admission of thin marks at the limit

Let `x` be a mark with a nonempty set of positive indices of cardinality at most `thinBudget k`
and weight `price k (thinBudget k) x.indices.card`. Suppose the whole space costs at least `2`
at stage `(k + 1,p)` for almost every `p` in the level ultrafilter. The mark belongs to
`limitLayer k` if, for every pair of its indices `m < n`, each rank-`m` atom contains a hole of
rank at most `n` disjoint from the carrier whose prefix pullback has limiting cost at least `4`
at level `k + 1`.

## References

* [M. Talagrand, *Maharam's problem* (§6, Corollary 6.4)][talagrand2006maharam]
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

private theorem eventually_thinAt {k m n : ℕ} {X : Event}
    (hfloor : ∀ᶠ p in levels.toFilter, 2 ≤ coverCost (stage k p) ⊤)
    (hh : ∀ u : Point, ∃ C : Event, AtRank n C ∧ (∀ y ∈ C, Agree m y u) ∧ Disjoint C X ∧
      4 ≤ limitCost k (pinPreimage m u C)) :
    ∀ᶠ p in levels.toFilter, ThinAt (coverCost (stage k p)) m n X := by
  choose C hC hatom hdis hmass using fun q : Prefix m ↦ hh (extendPrefix q)
  have he : ∀ᶠ p in levels.toFilter, ∀ q : Prefix m,
      1 ≤ coverCost (stage k p) (pinPreimage m (extendPrefix q) (C q)) :=
    eventually_all.mpr fun q ↦ eventually_one_le_of_four_le (hmass q) hfloor
  refine he.mono fun p hp u ↦ ?_
  let q := restrictPrefix m u
  have hag := agree_extendPrefix m u
  refine ⟨C q, hC q, fun y hy i hi ↦ (hatom q y hy i hi).trans (hag i hi), hdis q, ?_⟩
  have heq : pinPreimage m (extendPrefix q) (C q) = pinPreimage m u (C q) := by
    apply SetLike.ext
    intro y
    have hpin : pin m (extendPrefix q) y = pin m u y := by
      funext i
      by_cases hi : i ≤ m <;> simp [pin, hi, q, extendPrefix, restrictPrefix]
    change (pin m (extendPrefix q) y ∈ C q) ↔ (pin m u y ∈ C q)
    rw [hpin]
  exact heq ▸ hp q

/-- Canonically priced thin marks whose holes have limiting mass at least four are admitted
at almost every truncation, under the finite-stage whole-space lower bound. -/
theorem mem_limitLayer_of_holes {k : ℕ} {x : Mark Event}
    (hfloor : ∀ᶠ p in levels.toFilter, 2 ≤ coverCost (stage (k + 1) p) ⊤)
    (hne : x.indices.Nonempty) (hz : 0 ∉ x.indices) (hc : x.indices.card ≤ thinBudget k)
    (hw : x.weight = price k (thinBudget k) x.indices.card)
    (hh : ∀ m ∈ x.indices, ∀ n ∈ x.indices, m < n → ∀ u : Point, ∃ C : Event, AtRank n C ∧
      (∀ y ∈ C, Agree m y u) ∧ Disjoint C x.carrier ∧ 4 ≤ limitCost (k + 1) (pinPreimage m u C)) :
    x ∈ limitLayer k := by
  have he (m n : x.indices) : ∀ᶠ p in levels.toFilter,
      m.val < n.val → ThinAt (coverCost (stage (k + 1) p)) m n x.carrier := by
    by_cases hmn : m.val < n.val
    · exact (eventually_thinAt hfloor (hh m m.property n n.property hmn)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hmn h).elim
  have hall := eventually_all.mpr fun m ↦ eventually_all.mpr (he m)
  have hp : ∀ᶠ p in levels.toFilter, k < p := Ultrafilter.of_le atTop (eventually_gt_atTop k)
  refine (hall.and hp).mono fun p ⟨h, hkp⟩ ↦ ?_
  rw [newMarks, ite_eq_left hkp]
  exact ⟨hne, hz, hc, hw, fun m hm n hn hmn ↦ h ⟨m, hm⟩ ⟨n, hn⟩ hmn⟩

end MathlibExt.MeasureTheory.Talagrand
