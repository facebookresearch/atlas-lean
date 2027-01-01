/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Concentrated and divisible shelf promotion -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ShelfPromotionPremium
open Finset

/-- **Rival market share from purchases of shelf promotion.** At shelf $i$ the rival
receives the fraction $y_i/(x_i+y_i)$ of its market weight. The incumbent spends
$x_i$ and the rival spends $y_i$; an empty shelf generates no rival receipts.
The weights sum to one and each promotion budget is one. The incumbent minimizes
the rival's share, against either a single-shelf campaign or arbitrary spending.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares random
choices. The promotional spending and proportional share rule are specified here. -/
def share {I : Type*} [Fintype I] (w x y : I → ℝ) := ∑ i, w i * y i / (x i + y i)

/-- **Restricting the rival to one shelf changes the uniquely best promotion plan
exactly for nonuniform weights.**
On $n≥2$ shelves assume the market weights sum to one and each exceeds $1/(n+1)$; both
players choose nonnegative spending of total one. Against a rival that must put its whole budget on
one shelf the least worst rival share is $1/(n+1)$. The only attaining plan spends $(n+1)w_i-1$ on
each shelf. Against a rival allowed any nonnegative spending vector of total one, the least worst
share is instead one half and the unique incumbent plan spends $w_i$ on each shelf. Thus the
guarantee improves by $1/2-1/(n+1)$ independently of the market weights; the two plans coincide only
for equally weighted shelves.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the
comparison context. The guarantees for the two spending restrictions are derived here. -/
theorem premium {I : Type*} [Fintype I] (w : I → ℝ) (many : 2 ≤ Fintype.card I)
    (mass : ∑ i, w i = 1) (big : ∀ i, 1 / ((Fintype.card I : ℝ) + 1) < w i) :
    let n : ℝ := Fintype.card I; let k := 1 / (n + 1)
    let X := fun i => (n + 1) * w i - 1
    let plan := fun x : I → ℝ => (∀ i, 0≤x i) ∧ ∑ i, x i=1
    let one := fun x c => plan x ∧ ∀ i, w i / (1 + x i)≤c
    let spread := fun x c => plan x ∧ ∀ y, plan y → share w x y≤c
    one X k ∧ spread w (1 / 2) ∧ (∀ x c, one x c → k≤c ∧ (c=k → x=X)) ∧
      (∀ x c, spread x c → 1 / 2≤c ∧ (c=1 / 2 → x=w)) ∧ (X=w ↔ ∀ i, w i=1 / n) := by
  classical
  intro n k X plan one spread
  have nr : 2≤n := by dsimp [n]; exact_mod_cast many
  have np : 0<n + 1 := by linarith
  have kp : 0<k := one_div_pos.mpr np
  have wp i : 0<w i := kp.trans (big i)
  have wx : plan w := ⟨fun i => (wp i).le, mass⟩
  have xx : plan X := by
    constructor
    · intro i; have h := (div_lt_iff₀ np).1 (big i); dsimp [X]; nlinarith only [h]
    · dsimp [X]; rw [sum_sub_distrib,← mul_sum, mass]; simp [n]
  have fixed i : w i / (1 + X i)=k := by
    apply (div_eq_iff (by linarith only [xx.1 i] : 0<1 + X i).ne').2
    dsimp [X, k]; field_simp [np.ne']; ring
  have gap z (nn : ∀ i, 0≤z i) (sz : ∑ i, z i=1) :
      4 * share w z w=2+∑ i, (w i - z i) ^ 2 / (z i + w i) := by
    dsimp [share]; rw [mul_sum]; have term i : 4 * (w i * w i / (z i + w i))=
        3 * w i - z i + (w i - z i) ^ 2 / (z i + w i) := by
      field_simp [(add_pos_of_nonneg_of_pos (nn i) (wp i)).ne']; ring
    simp_rw [term]; rw [sum_add_distrib, sum_sub_distrib,← mul_sum, mass, sz]; ring
  have positive z (h : plan z) i : 0≤(w i - z i) ^ 2 / (z i + w i) :=
    div_nonneg (sq_nonneg _) (add_nonneg (h.1 i) (wp i).le)
  refine ⟨⟨xx, fun i => (fixed i).le⟩,⟨wx, ?_⟩, ?_, ?_, ?_⟩
  · intro y hy; have eq : share w w y + share w y w=1 := by
      dsimp [share]; rw [← sum_add_distrib,← mass]; apply sum_congr rfl; intro i _
      rw [add_comm (y i) (w i)]; field_simp [(add_pos_of_pos_of_nonneg (wp i) (hy.1 i)).ne']; ring
    linarith only [eq, gap y hy.1 hy.2,
      sum_nonneg (fun i (_ : i ∈ (univ : Finset I)) => positive y hy i)]
  · rintro x c ⟨hx, h⟩
    have le i := (div_le_iff₀ (show 0<1 + x i by linarith only [hx.1 i])).1 (h i)
    have agg := sum_le_sum (s := (univ : Finset I)) (fun i _ => le i)
    rw [mass,← mul_sum, sum_add_distrib, hx.2] at agg
    simp only [sum_const, nsmul_eq_mul, card_univ, mul_one] at agg
    have bound : k≤c := (div_le_iff₀ np).2 agg
    refine ⟨bound, ?_⟩; rintro rfl; have rel i : X i≤x i := by
      have t := le i; dsimp [k] at t; field_simp [np.ne'] at t; dsimp [X]; linarith only [t]
    funext i; have e := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset I)) => rel j)).1
      (xx.2.trans hx.2.symm) i (mem_univ i); exact e.symm
  · rintro x c ⟨hx, h⟩; have lim := h w wx; have id := gap x hx.1 hx.2
    have sn := sum_nonneg (fun i (_ : i ∈ (univ : Finset I)) => positive x hx i)
    refine ⟨by linarith, ?_⟩; rintro rfl
    have zero : (∑ i, (w i - x i) ^ 2 / (x i + w i))=0 := by linarith
    funext i
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => positive x hx j)).1 zero i (mem_univ i)
    have t := (div_eq_zero_iff.mp e).resolve_right (add_pos_of_nonneg_of_pos (hx.1 i) (wp i)).ne'
    nlinarith only [t, sq_nonneg (w i - x i)]
  · constructor
    · intro e i; have t := congrFun e i; dsimp [X] at t
      apply (eq_div_iff (by linarith : 0<n).ne').2; nlinarith only [t]
    · intro e; funext i; dsimp [X]; rw [e i]; field_simp [(by linarith : 0<n).ne']; ring

end MathlibExt.GameTheory.ShelfPromotionPremium
