/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.FirstExposure
public import MathlibExt.GraphTheory.RamseyInducedSizes.CollisionSupport
import MathlibExt.GraphTheory.RamseyInducedSizes.DegreeQuantiles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Selecting separated typical petals from the first exposure

Counting the distinct degree labels after deleting nontypical petals retains a square-root-sized
set of labels. A lower and an upper quantile of its distinct labels are separated regardless of
multiplicities in the original family.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem reps {V α : Type*} [DecidableEq α] (F : Finset V) (f : V → α) :
    ∃ T ⊆ F, Set.InjOn f T ∧ T.card = (F.image f).card := by
  obtain ⟨T,hT,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (F : Set V) (F.image f)
    (by simpa only [coe_image] using Set.surjOn_image f (F : Set V))
  exact ⟨T,hT,hi,(card_image_of_injOn hi).symm.trans (congrArg card he)⟩

/-- If at least `3t` distinct natural labels occur on `F` and `s ≤ t`, `t > 0`, two disjoint
`s`-element subsets can be chosen so that the high labels exceed the low labels by at least
`t - 1`, independently of `s`. -/
public theorem choose_separated_labels {V : Type*} (F : Finset V) (f : V → ℕ) {s t : ℕ}
    (ht : 0 < t) (hst : s ≤ t) (hcount : 3 * t ≤ (F.image f).card) :
    ∃ L ⊆ F, ∃ H ⊆ F, L.card = s ∧ H.card = s ∧ Disjoint L H ∧
      ∀ x ∈ L, ∀ y ∈ H, f x + t ≤ f y + 1 := by
  classical
  obtain ⟨T,hT,hi,hc⟩ := reps F f
  have hclass (u : V) (_ : u ∈ T) : ((T.filter (fun v => f v = f u)).card : ℝ) ≤ 1 := by
    have h : (T.filter (fun v => f v = f u)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxT,hxv⟩ := mem_filter.mp hx
      obtain ⟨hyT,hyv⟩ := mem_filter.mp hy
      exact hi hxT hyT (hxv.trans hyv.symm)
    exact_mod_cast h
  obtain ⟨A,hA,B,hB,ha,hb,hd,hgap,_⟩ := degree_quantiles T f ht (hc ▸ hcount) zero_le_one hclass
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (ha.symm ▸ hst)
  obtain ⟨H,hH,hh⟩ := exists_subset_card_eq (hb.symm ▸ hst)
  refine ⟨L,hL.trans (hA.trans hT),H,hH.trans (hB.trans hT),hl,hh,hd.mono hL hH, ?_⟩
  intro x hx y hy
  have hg := hgap x (hL hx) y (hH hy)
  exact_mod_cast (by linarith only [hg] : (f x : ℝ) + t ≤ f y + 1)

/-- For a good outer sample `R`, one can choose equally sized low and high subfamilies of the
switching petals `P` and keep at least half the candidates `X` typical. If `3t` distinct labels
are ensured by the displayed collision budget, `s ≤ t` switches can be made across a gap of
at least `t - 1`. All chosen petals satisfy the same first-exposure window and the candidates
retain their pairwise separation on `R`. -/
public theorem first_stage_groups {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U R : Finset V) (P X : Finset (Finset V)) {k d m s t : ℕ} {δ : ℝ}
    (hgood : FirstStageGood G U P X k d m δ R) (ht : 0 < t) (hst : s ≤ t) (hp : P.Nonempty)
    (hbudget : 3 * (t : ℝ) * (P.card + 160 * (P.card : ℝ) ^ 2 / Real.sqrt (δ * m / (2 * k))) ≤
      ((P.card : ℝ) / 2) ^ 2) :
    let f x := entries G.Adj x R
    let typical x := |(f x : ℝ) - 2 * m / U.card * d| ≤ 64 * k * Real.sqrt (2 * m)
    ∃ L ⊆ P, ∃ H ⊆ P, ∃ Y ⊆ X, L.card = s ∧ H.card = s ∧ Disjoint L H ∧ X.card ≤ 2 * Y.card ∧
      (∀ x ∈ L ∪ H ∪ Y, typical x) ∧ (∀ x ∈ L, ∀ y ∈ H, f x + t ≤ f y + 1) ∧
      (Y : Set (Finset V)).Pairwise (fun x y => δ * m ≤ (disagreements G R x y).card) := by
  classical
  intro f typical
  obtain ⟨hsep, hX, hP, hC⟩ := hgood
  have hcnt (F : Finset (Finset V))
      (h : ((F.filter (fun x => ¬typical x)).card : ℝ) ≤ F.card / 2) :
      F.card ≤ 2 * (F.filter typical).card := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := F) typical)
    rw [Nat.cast_add] at he
    exact_mod_cast (by linarith only [h,he] : (F.card : ℝ) ≤ 2 * (F.filter typical).card)
  have hcP := hcnt P (by simpa only [typical, not_le] using hP)
  have hcX := hcnt X (by simpa only [typical, not_le] using hX)
  let T := P.filter typical
  have hsup := support_from_collisions f (show T ⊆ P from filter_subset _ _)
  have htotal : (T.card : ℝ)^2 ≤ ((T.image f).card : ℝ) *
      ((P.card : ℝ) + (offCollisions P f).card) := by exact_mod_cast hsup
  have hc : ((offCollisions P f).card : ℝ) ≤ 160 * (P.card : ℝ)^2 / Real.sqrt (δ*m / (2*k)) := hC
  let K := (P.card : ℝ) + 160 * (P.card : ℝ)^2 / Real.sqrt (δ*m / (2*k))
  have hK : 0 < K := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (card_pos.mpr hp)) (by positivity)
  have hT : (P.card : ℝ)/2 ≤ T.card := by
    have h : (P.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hcP
    linarith only [h]
  have hlabels : 3*t ≤ (T.image f).card := by
    have h₁ := (hbudget.trans (pow_le_pow_left₀ (by positivity) hT 2)).trans htotal
    have hK' : (P.card : ℝ) + (offCollisions P f).card ≤ K := add_le_add le_rfl hc
    have h₂ := mul_le_mul_of_nonneg_left hK' (Nat.cast_nonneg (α := ℝ) (T.image f).card)
    have h₃ : (3 * (t : ℝ)) * K ≤ (T.image f).card * K := h₁.trans h₂
    exact_mod_cast (le_of_mul_le_mul_right h₃ hK)
  obtain ⟨L,hL,H,hH,hL',hH',hd,hg⟩ := choose_separated_labels T f ht hst hlabels
  refine ⟨L,hL.trans (filter_subset _ _),H,hH.trans (filter_subset _ _),X.filter typical,
    filter_subset _ _,hL',hH',hd,hcX,?_,hg,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hlu | hY
    · rcases mem_union.mp hlu with hl | hh
      · exact (mem_filter.mp (hL hl)).2
      · exact (mem_filter.mp (hH hh)).2
    · exact (mem_filter.mp hY).2
  · intro x hx y hy hxy
    exact hsep (x,y) (mem_offDiag.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,hxy⟩)

end MathlibExt.GraphTheory.RamseyInducedSizes
