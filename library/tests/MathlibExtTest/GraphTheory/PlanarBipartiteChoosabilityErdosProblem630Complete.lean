/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Complete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathlibExtTest.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Complete

open MathlibExt.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Wanted

/-- Positive test: `planarBipartiteThreeChoosable_holds` establishes Erdős Problem 630. -/
example : planarBipartiteThreeChoosable := planarBipartiteThreeChoosable_holds

/-- Positive nonzero instance: the complete bipartite graph `K_{2, 4}` (which is planar and
bipartite) is `3`-list-colorable by `planarBipartiteThreeChoosable_holds`. -/
private def k24 : SimpleGraph (Fin 2 ⊕ Fin 4) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

private lemma k24_isBipartite : k24.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u => match u with | Sum.inl _ => 0 | Sum.inr _ => 1) (by
    intro u v huv
    cases u <;> cases v <;> simp [k24] at huv ⊢)⟩

private lemma k24_isPlanar : k24.IsPlanar := by
  right
  let f : Fin 2 ⊕ Fin 4 → ℝ × ℝ := fun u => match u with
    | Sum.inl i => ((i : ℝ) * 2 - 1, 0)
    | Sum.inr j => (0, (j : ℝ) + 1)
  have hf_inj : Function.Injective f := by
    rintro (i1 | j1) (i2 | j2) h
    · simp only [f, Prod.mk.injEq] at h
      have hi : (i1 : ℝ) = (i2 : ℝ) := by linarith
      exact congrArg Sum.inl (Fin.ext (Nat.cast_injective hi))
    · simp only [f, Prod.mk.injEq] at h
      have : (0 : ℝ) < (j2 : ℝ) + 1 := by positivity
      linarith
    · simp only [f, Prod.mk.injEq] at h
      have : (0 : ℝ) < (j1 : ℝ) + 1 := by positivity
      linarith
    · simp only [f, Prod.mk.injEq] at h
      have hj : (j1 : ℝ) = (j2 : ℝ) := by linarith
      exact congrArg Sum.inr (Fin.ext (Nat.cast_injective hj))
  refine ⟨f, hf_inj, fun u v huv h => huv.ne (hf_inj h), ?_⟩
  intro u v x y huv hxy hne p ⟨hp1, hp2⟩
  -- Every edge of k24 joins (-1, 0) or (1, 0) to (0, j + 1); two distinct edges only meet at
  -- endpoints because the x-coordinate determines the side (±1) and the y/x ratio determines j!
  have hseg : ∀ (i : Fin 2) (j : Fin 4) (q : ℝ × ℝ),
      q ∈ SimpleGraph.Segment (f (Sum.inl i)) (f (Sum.inr j)) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q.1 = (1 - t) * ((i : ℝ) * 2 - 1) ∧
        q.2 = t * ((j : ℝ) + 1) := by
    rintro i j q ⟨t, ht0, ht1, hq1, hq2⟩
    exact ⟨t, ht0, ht1, by simp only [f] at hq1; linarith, by simp only [f] at hq2; linarith⟩
  have hseg_symm : ∀ a b : ℝ × ℝ, SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
    intro a b; ext q; constructor
    · rintro ⟨t, ht0, ht1, h1, h2⟩
      exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨t, ht0, ht1, h1, h2⟩
      exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
  have hcase : ∀ (i1 i2 : Fin 2) (j1 j2 : Fin 4),
      (i1 ≠ i2 ∨ j1 ≠ j2) →
      p ∈ SimpleGraph.Segment (f (Sum.inl i1)) (f (Sum.inr j1)) →
      p ∈ SimpleGraph.Segment (f (Sum.inl i2)) (f (Sum.inr j2)) →
      p ∈ ({f (Sum.inl i1), f (Sum.inr j1)} : Set (ℝ × ℝ)) ∩
          {f (Sum.inl i2), f (Sum.inr j2)} := by
    intro i1 i2 j1 j2 hne' h1 h2
    obtain ⟨t1, ht10, ht11, hx1, hy1⟩ := hseg i1 j1 p h1
    obtain ⟨t2, ht20, ht21, hx2, hy2⟩ := hseg i2 j2 p h2
    have hi_val : ∀ i : Fin 2, (i : ℝ) * 2 - 1 = -1 ∨ (i : ℝ) * 2 - 1 = 1 := fun i => by
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    by_cases hi : i1 = i2
    · subst hi
      have hj : j1 ≠ j2 := hne'.resolve_left (not_not.mpr rfl)
      have hjr : (j1 : ℝ) ≠ (j2 : ℝ) := fun h => hj (Fin.ext (Nat.cast_injective h))
      have hne0 : (i1 : ℝ) * 2 - 1 ≠ 0 := by rcases hi_val i1 with h | h <;> linarith
      have ht : t1 = t2 := by
        have h12 : 1 - t1 = 1 - t2 := mul_right_cancel₀ hne0 (hx1.symm.trans hx2)
        linarith
      subst ht
      have ht0 : t1 = 0 := by
        by_contra h0
        have : t1 * ((j1 : ℝ) - (j2 : ℝ)) = 0 := by linarith
        exact mul_ne_zero h0 (sub_ne_zero.mpr hjr) this
      subst ht0
      have hp_eq : p = f (Sum.inl i1) := Prod.ext (by simp [f, hx1]) (by simp [f, hy1])
      rw [hp_eq]; simp
    · have hsign : ((i1 : ℝ) * 2 - 1) * ((i2 : ℝ) * 2 - 1) = -1 := by
        rcases i1 with ⟨v1, hv1⟩; rcases i2 with ⟨v2, hv2⟩
        have hne_v : v1 ≠ v2 := fun h => hi (Fin.ext h)
        have : (v1 = 0 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have hprod : (1 - t1) * (1 - t2) * (-1) = p.1 ^ 2 := by
        calc (1 - t1) * (1 - t2) * (-1)
            = ((1 - t1) * ((i1 : ℝ) * 2 - 1)) * ((1 - t2) * ((i2 : ℝ) * 2 - 1)) := by
              rw [← hsign]; ring
          _ = p.1 * p.1 := by rw [← hx1, ← hx2]
          _ = p.1 ^ 2 := by ring
      have hsq : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
      have hnn : 0 ≤ (1 - t1) * (1 - t2) := mul_nonneg (by linarith) (by linarith)
      have hp1_zero : p.1 = 0 := by nlinarith
      have hne1 : (i1 : ℝ) * 2 - 1 ≠ 0 := by rcases hi_val i1 with h | h <;> linarith
      have hne2 : (i2 : ℝ) * 2 - 1 ≠ 0 := by rcases hi_val i2 with h | h <;> linarith
      have ht1_eq : t1 = 1 := by
        have : (1 - t1) * ((i1 : ℝ) * 2 - 1) = 0 := hx1.symm.trans hp1_zero
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hne1
      have ht2_eq : t2 = 1 := by
        have : (1 - t2) * ((i2 : ℝ) * 2 - 1) = 0 := hx2.symm.trans hp1_zero
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hne2
      subst ht1_eq; subst ht2_eq
      have hj_eq : j1 = j2 := by
        have : (j1 : ℝ) = (j2 : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective this)
      subst hj_eq
      have hp_eq : p = f (Sum.inr j1) := Prod.ext (by simp [f, hp1_zero]) (by simp [f, hy1])
      rw [hp_eq]; simp
  cases u with
  | inl i1 =>
    cases v with
    | inl _ => exact huv.elim
    | inr j1 =>
      cases x with
      | inl i2 =>
        cases y with
        | inl _ => exact hxy.elim
        | inr j2 =>
          have hne' : i1 ≠ i2 ∨ j1 ≠ j2 := by
            by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
          exact hcase i1 i2 j1 j2 hne' hp1 hp2
      | inr j2 =>
        cases y with
        | inr _ => exact hxy.elim
        | inl i2 =>
          have hne' : i1 ≠ i2 ∨ j1 ≠ j2 := by
            by_contra h; push Not at h
            exact hne (by rw [h.1, h.2, Set.pair_comm])
          rw [hseg_symm] at hp2
          simpa [Set.pair_comm] using hcase i1 i2 j1 j2 hne' hp1 hp2
  | inr j1 =>
    cases v with
    | inr _ => exact huv.elim
    | inl i1 =>
      cases x with
      | inl i2 =>
        cases y with
        | inl _ => exact hxy.elim
        | inr j2 =>
          have hne' : i1 ≠ i2 ∨ j1 ≠ j2 := by
            by_contra h; push Not at h
            exact hne (by rw [h.1, h.2, Set.pair_comm])
          rw [hseg_symm] at hp1
          simpa [Set.pair_comm] using hcase i1 i2 j1 j2 hne' hp1 hp2
      | inr j2 =>
        cases y with
        | inr _ => exact hxy.elim
        | inl i2 =>
          have hne' : i1 ≠ i2 ∨ j1 ≠ j2 := by
            by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
          rw [hseg_symm] at hp1 hp2
          simpa [Set.pair_comm] using hcase i1 i2 j1 j2 hne' hp1 hp2

example : k24.IsListColorable 3 :=
  planarBipartiteThreeChoosable_holds (Fin 2 ⊕ Fin 4) k24 k24_isPlanar k24_isBipartite

/-- Negative boundary test: the bound `3` in Erdős Problem 630 is sharp! The planar bipartite
graph `K_{2, 4}` is NOT `2`-list-colorable: assign `{0, 1}` and `{2, 3}` to the two left vertices
and `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` to the four right vertices. -/
example : ¬ k24.IsListColorable 2 := by
  intro h2
  let lists : Fin 2 ⊕ Fin 4 → Finset (Fin 4) := fun u => match u with
    | Sum.inl 0 => {0, 1}
    | Sum.inl 1 => {2, 3}
    | Sum.inr 0 => {0, 2}
    | Sum.inr 1 => {0, 3}
    | Sum.inr 2 => {1, 2}
    | Sum.inr 3 => {1, 3}
  have hcards : ∀ u, 2 ≤ (lists u).card := by
    rintro (i | j)
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  obtain ⟨c, hc⟩ := h2 (Fin 4) lists hcards
  have hL0 : c (Sum.inl 0) = 0 ∨ c (Sum.inl 0) = 1 := by simpa [lists] using hc (Sum.inl 0)
  have hL1 : c (Sum.inl 1) = 2 ∨ c (Sum.inl 1) = 3 := by simpa [lists] using hc (Sum.inl 1)
  rcases hL0 with h0 | h0 <;> rcases hL1 with h1 | h1
  · have hR : c (Sum.inr 0) = 0 ∨ c (Sum.inr 0) = 2 := by simpa [lists] using hc (Sum.inr 0)
    rcases hR with hr | hr
    · exact c.valid (show k24.Adj (Sum.inl 0) (Sum.inr 0) from trivial) (h0.trans hr.symm)
    · exact c.valid (show k24.Adj (Sum.inl 1) (Sum.inr 0) from trivial) (h1.trans hr.symm)
  · have hR : c (Sum.inr 1) = 0 ∨ c (Sum.inr 1) = 3 := by simpa [lists] using hc (Sum.inr 1)
    rcases hR with hr | hr
    · exact c.valid (show k24.Adj (Sum.inl 0) (Sum.inr 1) from trivial) (h0.trans hr.symm)
    · exact c.valid (show k24.Adj (Sum.inl 1) (Sum.inr 1) from trivial) (h1.trans hr.symm)
  · have hR : c (Sum.inr 2) = 1 ∨ c (Sum.inr 2) = 2 := by simpa [lists] using hc (Sum.inr 2)
    rcases hR with hr | hr
    · exact c.valid (show k24.Adj (Sum.inl 0) (Sum.inr 2) from trivial) (h0.trans hr.symm)
    · exact c.valid (show k24.Adj (Sum.inl 1) (Sum.inr 2) from trivial) (h1.trans hr.symm)
  · have hR : c (Sum.inr 3) = 1 ∨ c (Sum.inr 3) = 3 := by simpa [lists] using hc (Sum.inr 3)
    rcases hR with hr | hr
    · exact c.valid (show k24.Adj (Sum.inl 0) (Sum.inr 3) from trivial) (h0.trans hr.symm)
    · exact c.valid (show k24.Adj (Sum.inl 1) (Sum.inr 3) from trivial) (h1.trans hr.symm)

end MathlibExtTest.GraphTheory.PlanarBipartiteChoosabilityErdosProblem630Complete
