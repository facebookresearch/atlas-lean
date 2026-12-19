/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Combinatorics.RandomSubset

/-!
# The rectangle alteration bound

For natural numbers `r ≥ 2` and `n ≥ 1`, we construct a subset of the `n × n` grid with at
least $\frac12 n^{2-2/(r+1)}$ cells and no full $r \times r$ rectangle. We average the
number of selected cells minus the number of full rectangles, then remove one cell from
each full rectangle of a selection attaining at least that average.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Lemma 4.4, p. 17. https://math.colgate.edu/~integers/y1/y1.pdf
* Fan Chung, *Turán number for complete balanced bipartite graphs*, deletion argument in the
  section on the conjecture for complete bipartite graphs, cited as [3] by Geneson.
  https://www.math.ucsd.edu/~erdosproblems/erdos/newproblems/TuranKrr.html
-/

open Finset MeasureTheory
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval

namespace MetaMathlibExt

-- Exchange the sum over sample outcomes and the sum over forbidden sets.
open Classical in
private theorem average_card_filter {α β : Type*} [Fintype α] (p : I)
    (B : Finset β) (T : β → Finset α) :
    ∑ ω : α → Bool, (randomSubsetLaw (fun _ : α => p)).real {ω} *
      ((B.filter fun b => ω ∈ containsEvent (T b)).card : ℝ) =
      ∑ b ∈ B, (p : ℝ) ^ (T b).card := by
  classical
  let μ := randomSubsetLaw (fun _ : α => p)
  calc
    _ = ∑ ω : α → Bool, ∑ b ∈ B, if ω ∈ containsEvent (T b) then μ.real {ω} else 0 := by
      refine sum_congr rfl fun ω _ => ?_
      rw [natCast_card_filter, mul_sum]
      exact sum_congr rfl fun b _ => by split_ifs <;> simp [μ]
    _ = ∑ b ∈ B, (p : ℝ) ^ (T b).card := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_measureReal_singleton]
      have hevent : (↑(univ.filter fun ω => ω ∈ containsEvent (T b)) : Set (α → Bool)) =
          containsEvent (T b) := by ext ω; simp
      rw [hevent, randomSubsetLaw_real_containsEvent]
      simp

-- Optimize the score (selected cells minus completed forbidden sets), then hit each
-- completed forbidden set with one deletion. The forbidden sets need not be distinct.
private theorem exists_avoiding {α β : Type*} [Fintype α] (p : I)
    (B : Finset β) (T : β → Finset α) (hT : ∀ b ∈ B, (T b).Nonempty) :
    ∃ S : Finset α, (∀ b ∈ B, ¬ T b ⊆ S) ∧
      (Fintype.card α : ℝ) * (p : ℝ) - (∑ b ∈ B, (p : ℝ) ^ (T b).card) ≤ S.card := by
  classical
  let μ := randomSubsetLaw (fun _ : α => p)
  let cells (ω : α → Bool) := univ.filter fun a => ω a = true
  let bad (ω : α → Bool) := B.filter fun b => ω ∈ containsEvent (T b)
  let score (ω : α → Bool) : ℝ := (cells ω).card - (bad ω).card
  have hcontains (ω : α → Bool) (U : Finset α) : ω ∈ containsEvent U ↔ U ⊆ cells ω := by
    simp [containsEvent, cells, Finset.subset_iff]
  have havgCells : ∑ ω : α → Bool, μ.real {ω} * ((cells ω).card : ℝ) =
      (Fintype.card α : ℝ) * (p : ℝ) := by
    simpa [μ, cells, containsEvent, nsmul_eq_mul] using
      (average_card_filter p (univ : Finset α) (fun a => {a}))
  obtain ⟨ω, -, hω⟩ := exists_max_image univ score univ_nonempty
  have havg : (Fintype.card α : ℝ) * (p : ℝ) - (∑ b ∈ B, (p : ℝ) ^ (T b).card) ≤ score ω := by
    calc
      _ = ∑ η : α → Bool, μ.real {η} * score η := by
        simp only [score, mul_sub, sum_sub_distrib]
        rw [havgCells, average_card_filter p B T]
      _ ≤ ∑ η : α → Bool, μ.real {η} * score ω :=
        sum_le_sum fun η hη => mul_le_mul_of_nonneg_left (hω η hη) measureReal_nonneg
      _ = score ω := by rw [← sum_mul, sum_measureReal_singleton]; simp [μ]
  let pick (b : ↥(bad ω)) : α := (hT b.1 (mem_filter.mp b.2).1).choose
  have hpick (b : ↥(bad ω)) : pick b ∈ T b.1 := (hT b.1 (mem_filter.mp b.2).1).choose_spec
  let D := (bad ω).attach.image pick
  have hD : D ⊆ cells ω := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := mem_image.mp ha
    exact (hcontains ω (T b.1)).mp (mem_filter.mp b.2).2 (hpick b)
  refine ⟨cells ω \ D, ?_, ?_⟩
  · intro b hb hsub
    let b' : ↥(bad ω) := ⟨b, mem_filter.mpr
      ⟨hb, (hcontains ω (T b)).mpr (hsub.trans sdiff_subset)⟩⟩
    exact (mem_sdiff.mp (hsub (hpick b'))).2 (mem_image.mpr ⟨b', mem_attach _ _, rfl⟩)
  · have hcard : D.card ≤ (bad ω).card := card_image_le.trans_eq card_attach
    rw [card_sdiff_of_subset hD, Nat.cast_sub (card_le_card hD)]
    exact havg.trans (sub_le_sub_left (by exact_mod_cast hcard) _)

/-- **Large sets of grid cells with no $r \times r$ all-ones submatrix.** For all natural numbers
$r \ge 2$ and $n \ge 1$ there is a set $S$ of cells of the $n \times n$ grid
$\{0, \dots, n - 1\}^2$ with $|S| \ge \frac{1}{2} n^{2 - 2/(r+1)}$ that contains no $r \times r$
all-ones submatrix: there are no sets $R, C \subseteq \{0, \dots, n - 1\}$ with $|R| = |C| = r$
and $R \times C \subseteq S$.

In the language of 0-1 matrix extremal functions this says $\operatorname{ex}(n, J_{r,r}) \ge
\frac{1}{2} n^{2-2/(r+1)}$ for the $r \times r$ all-ones matrix $J_{r,r}$; it is the cited
Kővári–Sós–Turán-type lower bound, with the paper's explicit constant.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 4.4
(`integers-2024-A1-lem-4-4`). -/
public theorem exists_large_Jrr_free_cells {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ S : Finset (Fin n × Fin n),
      (¬ ∃ R C : Finset (Fin n), R.card = r ∧ C.card = r ∧ R ×ˢ C ⊆ S) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 2 / (r + 1)) ≤ S.card := by
  classical
  let a : ℝ := 2 / ((r : ℝ) + 1)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  let p : I := ⟨(n : ℝ) ^ (-a), Real.rpow_nonneg hn₀.le _,
    Real.rpow_le_one_of_one_le_of_nonpos hn₁ (neg_nonpos.mpr (by dsimp [a]; positivity))⟩
  let rows := (univ : Finset (Fin n)).powersetCard r
  let B := rows ×ˢ rows
  let T (b : Finset (Fin n) × Finset (Fin n)) := b.1 ×ˢ b.2
  have hcards (b) (hb : b ∈ B) : b.1.card = r ∧ b.2.card = r := by
    exact ⟨(mem_powersetCard.mp (mem_product.mp hb).1).2,
      (mem_powersetCard.mp (mem_product.mp hb).2).2⟩
  obtain ⟨S, hS, hsize⟩ := exists_avoiding p B T fun b hb => by
    obtain ⟨h₁, h₂⟩ := hcards b hb
    exact (card_pos.mp (by omega : 0 < b.1.card)).product (card_pos.mp (by omega : 0 < b.2.card))
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨R, C, hR, hC, hRC⟩
    have hmem : (R, C) ∈ B := mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hR⟩, mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩
    exact hS (R, C) hmem hRC
  -- There are `choose n r` choices for each side of a rectangle, and `r²` cells in each.
  have hcount : ∑ b ∈ B, (p : ℝ) ^ (T b).card = (n.choose r : ℝ)^2 * (p : ℝ)^(r * r) := by
    calc
      _ = ∑ _ ∈ B, (p : ℝ)^(r * r) := by
        refine sum_congr rfl fun b hb => ?_
        change (p : ℝ) ^ (b.1 ×ˢ b.2).card = _
        rw [card_product, (hcards b hb).1, (hcards b hb).2]
      _ = _ := by simp [B, rows, nsmul_eq_mul, pow_two]
  have hfac : (2 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast (show 2 ≤ r.factorial from Nat.factorial_le hr)
  have hchoose : (n.choose r : ℝ) ≤ (n : ℝ)^r / 2 :=
    (Nat.choose_le_pow_div r n).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac)
  have hpPow (k : ℕ) : (p : ℝ)^k = (n : ℝ) ^ (-a * (k : ℝ)) := by
    simp only [p, Real.rpow_mul hn₀.le, Real.rpow_natCast]
  have hmass : (n : ℝ)^(2 : ℕ) * (p : ℝ) = (n : ℝ)^((2 : ℝ) - a) := by
    change (n : ℝ)^(2 : ℕ) * (n : ℝ)^(-a) = _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hn₀]
    norm_num [sub_eq_add_neg]
  have hbalance : ((n : ℝ)^r)^2 * (p : ℝ)^(r * r) = (n : ℝ)^((2 : ℝ) - a) := by
    rw [← pow_mul, ← Real.rpow_natCast, hpPow, ← Real.rpow_add hn₀]
    congr 1
    push_cast
    dsimp [a]
    field_simp
    ring
  have hcost : ∑ b ∈ B, (p : ℝ) ^ (T b).card ≤ (n : ℝ)^((2 : ℝ) - a) / 4 := by
    rw [hcount, ← hbalance]
    calc
      _ ≤ ((n : ℝ)^r / 2)^2 * (p : ℝ)^(r * r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hchoose 2) (by positivity)
      _ = _ := by ring
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two, hmass] at hsize
  change (1 / 2 : ℝ) * (n : ℝ)^((2 : ℝ) - a) ≤ S.card
  linarith [Real.rpow_nonneg hn₀.le ((2 : ℝ) - a)]

end MetaMathlibExt
