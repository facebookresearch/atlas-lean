/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Scored procurement with a misspecified quality weight -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QualityScoreAward
open Finset

/-- **Winning at a rival score.** With public quality weight $t$, a supplier delivering
quality $q$ against a competing net score $s$ receives $tq-s$. Its cost is $f+bq^2/2$.
The supplier may also decline for zero. A positive production slope $b$ and nonnegative
quality weight make $t/b$ a feasible quality without needing a quality ceiling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.2.2, p. 269, gives the dominant
report criterion. The quality-adjusted payment and supply profit are defined here. -/
def profit (t s f b q : ℝ) := t * q - s - f - b * q ^ 2 / 2

/-- **Break-even scores and two distinct losses of a quality award.** For a nonempty
finite supplier pool, fixed costs $f_i$ and strictly positive curvatures $b_i$, the
break-even score of $i$ is $t^2/(2b_i)-f_i$. Against each rival score the unique
profit-maximizing production quality is $t/b_i$; the supplier can profit strictly from
winning exactly below its break-even score. Give the award to a supplier maximizing that
score, with arbitrary ties. If the buyer's actual quality weight is $v≥0$, the gap to
best achievable surplus equals the loss from choosing the wrong supplier at weight $v$
plus $(v-t)^2/(2b_i)$ at the selected supplier. Efficiency holds exactly when the weights
agree and the chosen firm also maximizes the true break-even score. An award is required
even when all scores are negative; there is no outside project.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.2.2, p. 269, describes bid
incentives. The score, quality distortion and allocation comparison are proved here. -/
theorem award {I : Type*} [Fintype I] [Nonempty I] (b f : I → ℝ) (pos : ∀ i, 0 < b i)
    (t v : ℝ) (wt : 0 ≤ t) (wv : 0 ≤ v) :
    let S := fun (r : ℝ) i => r ^ 2 / (2 * b i) - f i
    let Q := fun (r : ℝ) i => r / b i
    let V := univ.sup' univ_nonempty (S v)
    (∀ i s, IsGreatest {z | ∃ q : ℝ, 0 ≤ q ∧ profit t s (f i) (b i) q=z} (S t i - s) ∧
      (∀ q, profit t s (f i) (b i) q=S t i - s ↔ q=Q t i) ∧
      ((∃ q : ℝ, 0 ≤ q ∧ 0 < profit t s (f i) (b i) q) ↔ s < S t i)) ∧
      IsGreatest {z | ∃ i q, 0 ≤ q ∧ profit v 0 (f i) (b i) q=z} V ∧
      ∃ i, (∀ j, S t j ≤ S t i) ∧ ∀ j, (∀ h, S t h ≤ S t j) →
        V - profit v 0 (f j) (b j) (Q t j)=(V - S v j) + (v - t) ^ 2 / (2 * b j) ∧
          (profit v 0 (f j) (b j) (Q t j)=V ↔ S v j=V ∧ v=t) := by
  intro S Q V
  have gap r i q s : S r i - s - profit r s (f i) (b i) q=b i * (q - Q r i) ^ 2 / 2 := by
    dsimp [S, Q, profit]; field_simp [(pos i).ne']; ring
  have eq r i s : profit r s (f i) (b i) (Q r i)=S r i - s := by
    have z := gap r i (Q r i) s
    rw [sub_self, zero_pow (by decide), mul_zero, zero_div] at z; linarith
  have le r i s q : profit r s (f i) (b i) q ≤ S r i - s := by
    linarith [gap r i q s, mul_nonneg (pos i).le (sq_nonneg (q - Q r i))]
  have best i : S v i ≤ V := le_sup' (S v) (mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · intro i s; refine ⟨⟨⟨Q t i, div_nonneg wt (pos i).le, eq ..⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨q, _, rfl⟩; exact le ..
    · intro q; constructor
      · intro h; by_contra ne; linarith only [h, gap t i q s,
          mul_pos (pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · rintro rfl; exact eq ..
    · constructor
      · rintro ⟨q, _, h⟩; linarith [le t i s q]
      · intro h; exact ⟨_, div_nonneg wt (pos i).le, by rw [eq]; linarith⟩
  · obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (S v)
    exact ⟨⟨i, Q v i, div_nonneg wv (pos i).le, by rw [eq, sub_zero]; exact h.symm⟩,
      by rintro _ ⟨j, q, _, rfl⟩; linarith [le v j 0 q, best j]⟩
  · obtain ⟨i, _, maxi⟩ := exists_max_image (univ : Finset I) (S t) univ_nonempty
    refine ⟨i, fun j => maxi j (mem_univ _), ?_⟩; intro j _
    have h : S v j - profit v 0 (f j) (b j) (Q t j)=(v - t) ^ 2 / (2 * b j) := by
      dsimp [S, Q, profit]; field_simp [(pos j).ne']; ring
    refine ⟨by linarith only [h],⟨?_, ?_⟩⟩
    · intro e; have same : v=t := by
        by_contra ne; linarith only [e, h, best j, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
          (show 0 < 2 * b j by linarith [pos j])]
      have z : (v - t) ^ 2 / (2 * b j)=0 := by rw [same]; simp
      rw [z] at h; exact ⟨by linarith only [e, h], same⟩
    · rintro ⟨win, rfl⟩; rw [eq, sub_zero, win]

end MathlibExt.GameTheory.QualityScoreAward
