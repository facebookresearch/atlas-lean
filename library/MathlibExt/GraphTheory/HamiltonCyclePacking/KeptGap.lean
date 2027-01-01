/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.KeptStars

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogMoments
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogEvents
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidChain
import Mathlib.Tactic

/-!
# A gap at the maximum degree of a thinning
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n t m : ℕ} {G R : Finset (Sym2 (Fin n))} {p D l : ℝ}

private theorem common_pair {u v : Fin n} (h : u ≠ v) {e : Sym2 (Fin n)} (h1 : u ∈ e) (h2 : v ∈ e) :
    e = s(u, v) := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h1
  rcases Sym2.mem_iff.mp h2 with h2 | h2
  · exact absurd h2.symm h
  · rw [h2]

/- The small stars are unlikely to be close together. -/
private theorem pr_near_stars (h0 : 0 ≤ p) (h1 : p ≤ 1) (hd : ∀ v, (#{w | s(v, w) ∈ G} : ℝ) ≤ D)
    (F : Fin n → Finset (Sym2 (Fin n))) (hf : ∀ v, F v ⊆ pairsAt R v) (hm : ∀ v, #(F v) = m)
    (t : ℕ) : pr R p (fun S => ∃ x ∈ univ, ∃ y ∈ hop G x 4, x ≠ y ∧
        #(S ∩ F x) ≤ t ∧ #(S ∩ F y) ≤ t) ≤ n * ((D + 1) ^ 4 * (binC m p (t + 1)) ^ 2) := by
  classical
  have hF (v) : F v ⊆ R := (hf v).trans (filter_subset _ _)
  rw [show (n : ℝ) = (#(univ : Finset (Fin n)) : ℝ) by simp]
  refine pr_exists_card_le h0 h1 univ _ ?_
  intro x _
  refine le_trans (pr_exists_card_le h0 h1 (hop G x 4) _ ?_)
    (mul_le_mul_of_nonneg_right (card_hop hd x 4) (sq_nonneg _))
  intro y _
  by_cases hxy : x = y
  · exact pr_void (fun _ _ h => h.1 hxy) (sq_nonneg _)
  have hc : #(F x ∩ F y) ≤ 1 := by
    have hh : F x ∩ F y ⊆ {s(x, y)} := by
      intro e he
      obtain ⟨h2, h3⟩ := mem_inter.mp he
      exact mem_singleton.mpr (common_pair hxy (mem_filter.mp (hf x h2)).2
        (mem_filter.mp (hf y h3)).2)
    exact (card_le_card hh).trans (card_singleton _).le
  exact le_trans (pr_mono h0 h1 fun _ _ h => h.2)
    (pr_small_product_le h0 h1 hc (hF x) (hF y) (hm x) (hm y) t)

/- The number of small stars is bounded by its expectation divided by the threshold. -/
private theorem pr_many_stars (h0 : 0 ≤ p) (h1 : p ≤ 1) (F : Fin n → Finset (Sym2 (Fin n)))
    (hf : ∀ v, F v ⊆ R) (hm : ∀ v, #(F v) = m) (t : ℕ) {b : ℝ} (hb : 0 < b) :
    pr R p (fun S => b < (#{v | #(S ∩ F v) ≤ t} : ℝ)) ≤ n * binC m p t / b := by
  classical
  rw [le_div_iff₀ hb, mul_comm, pr_eq_ex, ← ex_const_mul]
  refine le_trans (ex_mono (g := fun S => ∑ v, if #(S ∩ F v) ≤ t then (1 : ℝ) else 0) h0 h1 ?_) ?_
  · intro S _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    split_ifs <;> linarith
  · rw [ex_sum]
    have e : (n : ℝ) * binC m p t = ∑ _v : Fin n, binC m p t := by simp
    rw [e]
    refine sum_le_sum fun v _ => ?_
    exact le_of_eq ((ex_ite_eq_pr R p (fun S => #(S ∩ F v) ≤ t)).trans
      ((pr_card_inter_le (hf v) p t).trans (by rw [hm])))

/-- Outside a small separated set, the missing degree is below some vertex's missing degree. -/
def GapOff (G H : Finset (Sym2 (Fin n))) (l : ℝ) : Prop :=
  ∃ X : Finset (Fin n), Apart G X ∧ (#X : ℝ) ≤ Real.exp (l / 4) ∧ ∃ v, ∀ w ∉ X,
    (#{x | s(w, x) ∈ H} : ℝ) + l / 2000 ≤ #{x | s(v, x) ∈ H}

/-- For `n > 0`, `l ≥ 10000` and `0 ≤ p < 1`, suppose `R` lies in a board graph `G` of maximum
degree at most `D`, every degree in `R` is at least `m` and the stated excess-degree and
deletion-rate bounds hold. The probability that `R` minus its random `p`-subset fails `GapOff` in
`G` is bounded by the four error terms below. -/
theorem pr_no_gapOff (hn : 0 < n) (hl : 10000 ≤ l) (h0 : 0 ≤ p) (h1 : p < 1)
    (hG : G ⊆ completeBoard n) (hr : R ⊆ G) (hd : ∀ v, (#{w | s(v, w) ∈ G} : ℝ) ≤ D)
    (hlow : ∀ v, m ≤ #{w | s(v, w) ∈ R})
    (hextra : ∀ v, (1 - p) * ((#{w | s(v, w) ∈ R} : ℝ) - m) * Real.exp 40000 ≤ 1)
    (hlo : 2 / 5 * l ≤ m * (1 - p)) (hhi : 200 * (m * (1 - p)) ≤ (m : ℝ)) :
    pr R p (fun S => ¬ GapOff G (R \ S) l) ≤
      (D + 1) / (n * Real.exp (-(15 / 16 * l))) +
      (n * ((D + 1) ^ 4 * Real.exp (-(7 / 8 * l)) ^ 2) +
      (n * Real.exp (-(7 / 8 * l)) / Real.exp (l / 4) + n * Real.exp (1 - 10 * l))) := by
  classical
  obtain ⟨t, ht, ht'⟩ := kept_quantiles hl h0 h1 hlo hhi
  let T := t + ⌊l / 1000⌋₊
  have hex (v) : ∃ F ⊆ pairsAt R v, #F = m :=
      exists_subset_card_eq (by rw [card_pairsAt]; exact hlow v)
  choose F hf hm using hex
  have hF (v) : F v ⊆ R := (hf v).trans (filter_subset _ _)
  let Y (v) := pairsAt R v \ F v
  have hd0 := (Nat.cast_nonneg (α := ℝ) _).trans (hd ⟨0, hn⟩)
  have hdep : ∀ v, (#{w | ¬ Disjoint (F v) (F w)} : ℝ) ≤ D + 1 := by
    intro v
    have h2 : ({w | ¬ Disjoint (F v) (F w)} : Finset (Fin n)) ⊆
      insert v ({w | s(v, w) ∈ G} : Finset (Fin n)) := by
      intro w hw
      by_cases h : v = w
      · subst w; exact mem_insert_self _ _
      obtain ⟨e, h2, h3⟩ := not_disjoint_iff.mp (mem_filter.mp hw).2
      have h4 := mem_filter.mp (hf v h2)
      rw [common_pair h h4.2 (mem_filter.mp (hf w h3)).2] at h4
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hr h4.1⟩)
    have h3 := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card h2).trans (card_insert_le _ _))
    push_cast at h3; linarith [hd v]
  have htn : 0 < binC m p t := lt_of_lt_of_le (Real.exp_pos _) ht
  have ha := pr_no_small_stars (t := t) h0 h1.le F hF hm hdep (by positivity)
  have hb := pr_near_stars h0 h1.le hd F hf hm T
  have hc := pr_many_stars h0 h1.le F hF hm T (Real.exp_pos (l / 4))
  have hy : pr R p (fun S => ∃ v ∈ (univ : Finset (Fin n)), l / 4000 ≤
      #((R \ S) ∩ Y v)) ≤ n * Real.exp (1 - 10 * l) := by
    rw [show p = 1 - (1 - p) by ring, pr_compl,
      show (n : ℝ) = (#(univ : Finset (Fin n)) : ℝ) by simp]
    refine pr_exists_card_le (by linarith) (by linarith) univ _ ?_
    intro v _
    refine le_trans (pr_mono (B := fun S => l / 4000 ≤ #(S ∩ Y v)) (by linarith)
      (by linarith) ?_) ((pr_card_ge_le (t := 40000) (by linarith) (by linarith)
        (by norm_num)).trans ?_)
    · intro S hS h
      rwa [Finset.sdiff_sdiff_eq_self hS] at h
    · have he : (#(Y v) : ℝ) = (#{w | s(v, w) ∈ R} : ℝ) - m := by
        unfold Y
        rw [card_sdiff_of_subset (hf v), hm, card_pairsAt, Nat.cast_sub (hlow v)]
      rw [he]
      exact Real.exp_le_exp.mpr (by linarith [hextra v])
  refine le_trans (pr_mono h0 h1.le ?_) ((pr_or_le_add h0 h1.le ha
    (pr_or_le_add h0 h1.le hb (pr_or_le_add h0 h1.le hc hy))).trans ?_)
  · intro S hS hno
    by_contra! h
    obtain ⟨⟨v, hv⟩, hnear, hcard, hsmall⟩ := h
    let X : Finset (Fin n) := {x | #(S ∩ F x) ≤ T}
    apply hno
    refine ⟨X, apart_of_hop (fun _ he => not_isDiag_of_mem_completeBoard (hG he)) ?_, hcard,
      v, fun w hw => ?_⟩
    · intro x hx y hy hy'
      by_contra hne
      exact (hnear x (mem_univ x) y hy' hne (mem_filter.mp hx).2).not_ge (mem_filter.mp hy).2
    · have hw' : T < #(S ∩ F w) := lt_of_not_ge fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hsw := hsmall w (mem_univ w)
      have hcount (z) : (#{x | s(z, x) ∈ R \ S} : ℝ) + #(S ∩ F z) =
          m + (#((R \ S) ∩ Y z) : ℝ) := by
        rw [← card_pairsAt]
        have e : pairsAt (R \ S) z = (F z \ (S ∩ F z)) ∪ ((R \ S) ∩ Y z) := by
          ext e
          simp only [pairsAt, Y, mem_union, mem_filter, mem_sdiff, mem_inter]
          have h1 : e ∈ F z → e ∈ R ∧ z ∈ e := fun he => mem_filter.mp (hf z he)
          tauto
        have hh : Disjoint (F z \ (S ∩ F z)) ((R \ S) ∩ Y z) := disjoint_left.mpr
          fun _ h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_sdiff.mp h1).1
        rw [e, card_union_of_disjoint hh, card_sdiff_of_subset inter_subset_right,
          Nat.cast_add, Nat.cast_sub (card_le_card inter_subset_right), hm]
        ring
      have hfloor : l / 1000 < (⌊l / 1000⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hw1 : (t : ℝ) + ⌊l / 1000⌋₊ < #(S ∩ F w) := by exact_mod_cast hw'
      have hv1 : (#(S ∩ F v) : ℝ) ≤ t := by exact_mod_cast hv
      linarith [hcount w, hcount v, Nat.cast_nonneg (α := ℝ) #((R \ S) ∩ Y v)]
  · have hbt : binC m p T ≤ Real.exp (-(7 / 8 * l)) := (binC_mono h0 h1.le
      (Nat.le_succ T)).trans ht'
    have htt : binC m p (T + 1) ≤ Real.exp (-(7 / 8 * l)) := ht'
    have hnn := binC_mono_nonneg h0 h1.le (m := m) (T + 1)
    gcongr

end MathlibExt.GraphTheory.HamiltonCyclePacking
