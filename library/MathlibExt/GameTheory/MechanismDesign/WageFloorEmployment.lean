/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Competitive and monopsony employment under a wage floor -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WageFloorEmployment

/-- **Hiring profit at one wage for all workers.** A firm hiring quantity $q≥0$ sells
output worth $vq-dq^2/2$. The common wage must cover both a floor $F$ and the last
worker's reservation wage $c+bq$. Aggregate opportunity cost of the workers is instead
$cq+bq^2/2$. The positive slopes $b,d$ allow different supply and product-demand curves.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates total
surplus. The uniform wage bill and private hiring profit are defined here. -/
def profit (v c b d F q : ℝ) := v * q - d * q ^ 2 / 2 - q * max F (c + b * q)

/-- **Every wage floor and its unique hiring response.** Assume positive slopes and a
product intercept above the initial supply wage. Write $M=(v-c)/(d+2b)$ for unregulated
employment and $E=(v-c)/(d+b)$ for efficient employment. Floors through $c+bM$ have no
effect. Between $c+bM$ and $c+bE$ the firm hires the full willing supply $(F-c)/b$;
above that range it hires $\max(0,(v-F)/d)$. Exactly the competitive wage $c+bE$ induces
$E$. At every other floor the welfare shortfall is $(d+b)(q-E)^2/2$ at the chosen $q$.
All coincident branch endpoints give the same employment; a floor at or above $v$ shuts
hiring down.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The buyer's complete floor response and the efficient wage are proved here. -/
theorem hiring (v c b d : ℝ) (valuable : c < v) (supply : 0 < b) (demand : 0 < d) :
    let M := (v - c) / (d + 2 * b); let E := (v - c) / (d + b)
    let W := fun q => (v - c) * q - (d + b) * q ^ 2 / 2
    0 < M ∧ M < E ∧ ∀ F,
      let Q := if F ≤ c + b * M then M else if F ≤ c + b * E then (F - c) / b
        else max 0 ((v - F) / d)
      0 ≤ Q ∧ (∀ q, 0 ≤ q → profit v c b d F q ≤ profit v c b d F Q ∧
        (profit v c b d F q=profit v c b d F Q ↔ q=Q)) ∧ (Q=E ↔ F=c + b * E) ∧
        W E - W Q=(d + b) * (Q - E) ^ 2 / 2 := by
  intro M E W
  have md : 0 < d + 2 * b := by linarith
  have ed := add_pos demand supply
  have m : M * (d + 2 * b)=v - c := div_mul_cancel₀ _ md.ne'
  have e : E * (d + b)=v - c := div_mul_cancel₀ _ ed.ne'
  have mp : 0 < M := div_pos (sub_pos.mpr valuable) md
  have ep : 0 < E := div_pos (sub_pos.mpr valuable) ed
  have order : M < E := (lt_div_iff₀ ed).2 (by nlinarith only [m, mul_pos mp supply])
  refine ⟨mp, order, ?_⟩; intro F Q
  let A := fun q : ℝ => (v - F) * q - d * q ^ 2 / 2
  let B := fun q : ℝ => (v - c) * q - (d + 2 * b) * q ^ 2 / 2
  have bound q (nq : 0 ≤ q) : profit v c b d F q=min (A q) (B q) := by
    dsimp [profit, A, B]; rcases le_total F (c + b * q) with l|l
    · rw [max_eq_right l, min_eq_right] <;> nlinarith only [mul_nonneg nq (sub_nonneg.mpr l)]
    · rw [max_eq_left l, min_eq_left] <;> nlinarith only [mul_nonneg nq (sub_nonneg.mpr l)]
  have a x y : A y - A x=(v - F - d * y) * (y - x) + d * (x - y) ^ 2 / 2 := by dsimp [A]; ring
  have bb x y : B y - B x=(v - c - (d + 2 * b) * y) * (y - x) + (d + 2 * b) * (x - y) ^ 2 / 2 := by
    dsimp [B]; ring
  have cmp y : A y - B y=y * (c + b * y - F) := by dsimp [A, B]; ring
  have proof (y : ℝ) (ny : 0 ≤ y) (neq : ∀ x, 0 ≤ x → x ≠ y → min (A x) (B x) < min (A y) (B y)) :
      0 ≤ y ∧ ∀ x, 0 ≤ x → profit v c b d F x ≤ profit v c b d F y ∧
        (profit v c b d F x=profit v c b d F y ↔ x=y) := by
    refine ⟨ny, ?_⟩; intro x nx; rw [bound x nx, bound y ny]; by_cases eq : x=y
    · simp [eq]
    · exact ⟨(neq x nx eq).le, by simp [eq, (neq x nx eq).ne]⟩
  have bind : (0 ≤ Q ∧ ∀ q, 0 ≤ q → profit v c b d F q ≤ profit v c b d F Q ∧
      (profit v c b d F q=profit v c b d F Q ↔ q=Q)) ∧ (Q=E ↔ F=c + b * E) := by
    dsimp [Q]; split_ifs with lo hi
    · have atM : B M ≤ A M := by linarith only [cmp M, mul_nonneg mp.le (sub_nonneg.mpr lo)]
      refine ⟨proof M mp.le ?_, ?_⟩
      · intro x _ ne; rw [min_eq_right atM]; apply lt_of_le_of_lt (min_le_right ..)
        have z : v - c - (d + 2 * b) * M=0 := by linarith only [m]
        have h := bb x M; rw [z, zero_mul, zero_add] at h
        linarith only [h, mul_pos md (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · have z := mul_pos supply (sub_pos.mpr order)
        exact iff_of_false order.ne (by intro eq; nlinarith only [eq, lo, z])
    · let y := (F - c) / b; have key : y * b=F - c := div_mul_cancel₀ _ supply.ne'
      have my : M < y := (lt_div_iff₀ supply).2 (by linarith only [lo])
      have ye : y ≤ E := (div_le_iff₀ supply).2 (by linarith only [hi])
      have eq : A y=B y := by
        have z : c + b * y - F=0 := by linarith only [key]
        have h := cmp y; rw [z, mul_zero] at h; linarith only [h]
      have yeq : y=E ↔ F=c + b * E := by
        constructor
        · intro same; rw [same] at key; linarith only [key]
        · intro same; exact (div_eq_iff supply.ne').2 (by linarith only [same])
      refine ⟨proof y (mp.trans my).le ?_, yeq⟩
      intro x _ ne; rw [eq, min_self]; rcases lt_or_gt_of_ne ne with lt|gt
      · apply lt_of_le_of_lt (min_le_left ..); rw [← eq]
        have der : 0 ≤ v - F - d * y := by
          nlinarith only [key, e, mul_nonneg ed.le (sub_nonneg.mpr ye)]
        linarith only [a x y, mul_nonneg der (sub_nonneg.mpr lt.le),
          mul_pos demand (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · apply lt_of_le_of_lt (min_le_right ..)
        have der : v - c - (d + 2 * b) * y ≤ 0 := by nlinarith only [m, mul_pos md (sub_pos.mpr my)]
        linarith only [bb x y, mul_nonneg_of_nonpos_of_nonpos der (sub_nonpos.mpr gt.le),
          mul_pos md (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · let y := max 0 ((v - F) / d); have ny : 0 ≤ y := le_max_left ..
      have ye : y < E := max_lt ep ((div_lt_iff₀ demand).2 (by linarith only [hi, e]))
      have ay : A y ≤ B y := by
        linarith only [cmp y, mul_nonpos_of_nonneg_of_nonpos ny (show c + b * y - F ≤ 0 by
          nlinarith only [hi, mul_pos supply (sub_pos.mpr ye)])]
      refine ⟨proof y ny ?_, iff_of_false ye.ne (fun z => hi z.le)⟩
      intro x nx ne; rw [min_eq_left ay]
      apply lt_of_le_of_lt (min_le_left ..)
      have sq := mul_pos demand (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      have h := a x y; rcases le_or_gt v F with up|dn
      · have yz : y=0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) demand.le)
        rw [yz] at h sq ⊢; nlinarith only [h, sq, mul_nonneg nx (sub_nonneg.mpr up)]
      · have yz : y=(v - F) / d := max_eq_right (div_nonneg (sub_nonneg.mpr dn.le) demand.le)
        have der : v - F - d * y=0 := by rw [yz]; field_simp [demand.ne']; ring
        rw [der, zero_mul, zero_add] at h; linarith only [h, sq]
  refine ⟨bind.1.1, bind.1.2, bind.2, ?_⟩; dsimp [W]; linear_combination (Q - E) * e

end MathlibExt.GameTheory.WageFloorEmployment
