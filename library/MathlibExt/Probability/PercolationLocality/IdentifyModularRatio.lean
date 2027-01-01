/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TypeBalance

/-! # Recovering the modular edge weights of a marked transitive limit -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open scoped ENNReal

variable {V A : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Finite type balance identifies the modular ratio.** In a connected locally finite
mark-transitive graph, take an oriented edge from $o$ to $u$. If every finite type with centre
$o$ and pin $u$ satisfies neighbour balance at $o$ for a given score on marks, the score of
$(o,u)$ equals its modular ratio for the full group of mark-preserving automorphisms.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem score_eq_modularRatio (hc : G.Connected) (m : V → V → A) (ht : MarkTransitive G m)
    (score : A → ℝ≥0∞) {o u : V} (hu : G.Adj o u)
    (hbal : ∀ r, TypeBalance G m o score G m o u r) :
    score (m o u) = ENNReal.ofReal (modularRatio (markedAut G m) o u) := by
  classical
  let Γ := markedAut G m
  obtain ⟨r, hr⟩ := exists_radius_detecting_suborbit hc m o u (G.neighborFinset o)
  let I (z : G.neighborSet o) := typeIndicator G m o u r G m z o
  have constant (z : G.neighborSet o) (hz : I z ≠ 0) :
      m o z = m o u ∧ modularRatio Γ o z = modularRatio Γ o u := by
    have hpin : MarkedBallMatch G G (pinMark m u) (pinMark m z.val) o o r := by
      by_contra h
      exact hz (ite_eq_right h)
    have hloc := matchesAtRadius_of_pinMatch hpin
    have hsub := (hr r le_rfl z ((G.mem_neighborFinset _ _).mpr z.property)).mp hloc
    rw [← suborbit_markedAut] at hsub
    obtain ⟨g, hg⟩ := hsub
    have ho : g.val • o = o := g.property
    change g.val • u = z.val at hg
    have hmarked := g.val.property.2 o u
    change m (g.val • o) (g.val • u) = m o u at hmarked
    rw [ho, hg] at hmarked
    exact ⟨hmarked, by simpa only [ho, hg] using modularRatio_smul Γ g.val o u⟩
  have hself : I ⟨u, hu⟩ = 1 := ite_eq_left (markedBallMatch_refl G (pinMark m u) o r)
  have hpos : (∑ z, I z) ≠ 0 := by
    have hle := Finset.single_le_sum (f := I) (fun _ _ => zero_le) (Finset.mem_univ ⟨u, hu⟩)
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hself ▸ hle))
  have htop : (∑ z, I z) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro z _
    dsimp [I, typeIndicator]
    split <;> simp
  have hactual := neighbor_type_mass_transport hc m ht m
    (fun g x y => g.property.2 x y) o G m o u r
  apply (ENNReal.mul_right_inj hpos htop).mp
  calc (∑ z, I z) * score (m o u) = ∑ z : G.neighborSet o, I z * score (m o z) := by
         rw [Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro z _
         by_cases hz : I z = 0
         · simp [hz]
         · rw [(constant z hz).1]
       _ = ∑ z : G.neighborSet o, typeIndicator G m o u r G m o z := (hbal r).symm
       _ = _ := hactual
       _ = (∑ z, I z) * ENNReal.ofReal (modularRatio Γ o u) := by
         rw [Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro z _
         change I z * _ = I z * _
         by_cases hz : I z = 0
         · simp [hz]
         · rw [(constant z hz).2]

end MathlibExt.Probability.PercolationLocality
