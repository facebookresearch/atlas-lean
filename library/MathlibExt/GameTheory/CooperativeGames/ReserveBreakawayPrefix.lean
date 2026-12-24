/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Breakaway tests for proportional reserve assessments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReserveBreakawayPrefix
open Finset

/-- **Effective number of independent exposures in a coalition.** Member $i$ has
positive standalone reserve $w_i$. Independent fluctuations require a common reserve
of the square root of the sum of squared standalone reserves. The effective number
is the square of the standalone sum divided by the squared common reserve. For
the empty group the value is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The reserve requirement and proportional charges are specified here. -/
def number {I : Type*} (w : I → ℝ) (S : Finset I) := (∑ i ∈ S, w i) ^ 2 / (∑ i ∈ S, (w i) ^ 2)

/-- **A most overassessed subpool includes every smaller exposure.** In a finite
nonempty population, allocate the required reserve in proportion to each member's
positive standalone reserve. A subpool can leave if its own reserve costs less
than its combined charges. To exclude all profitable exits it suffices to check
groups every one of whose members is strictly smaller than every outsider. Indeed
every maximizer of the effective number has this property, including tied exposure
sizes without splitting a size at the boundary. Testing only groups obtained by
one deletion need not suffice: three unit exposures and two of size one hundred
pass either single-deletion test, but the three small exposures should leave.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The proportional assessments and coalition test are derived here. -/
theorem breakaway {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ) (pos : ∀ i, 0 < w i) :
    let X := fun S : Finset I => ∑ i ∈ S, w i
    let Y := fun S : Finset I => ∑ i ∈ S, (w i) ^ 2
    let bill := fun T => X T * Real.sqrt (Y univ) / X univ
    let small := fun T : Finset I => ∀ i ∈ T,∀ j ∉ T, w i<w j
    (∀ T : Finset I, bill T≤Real.sqrt (Y T) ↔ number w T≤number w univ) ∧
      (∀ S, (∀ T, number w T≤number w S) → small S) ∧
      ((∀ T, bill T≤Real.sqrt (Y T)) ↔ ∀ T, small T → bill T≤Real.sqrt (Y T)) ∧
        let e := fun n m : ℝ => (n + 100 * m) ^ 2 / (n + 10000 * m)
        e 2 2<e 3 2 ∧ e 3 1<e 3 2 ∧ e 3 2<e 3 0 := by
  classical
  intro X Y bill small
  have xp T (hn : Finset.Nonempty T) : 0<X T := sum_pos (fun i _ => pos i) hn
  have yp T (hn : Finset.Nonempty T) : 0<Y T := sum_pos (fun i _ => sq_pos_of_pos (pos i)) hn
  have xn T : 0≤X T := sum_nonneg (fun i _ => (pos i).le)
  have yn T : 0≤Y T := sum_nonneg (fun i _ => sq_nonneg _)
  have ux := xp univ univ_nonempty; have uy := yp univ univ_nonempty
  have link T : bill T≤Real.sqrt (Y T) ↔ number w T≤number w univ := by
    rcases T.eq_empty_or_nonempty with empty|hn
    · rw [empty]; have h : 0≤number w univ := div_nonneg (sq_nonneg _) (yn univ)
      simpa [bill, X, Y, number] using h
    · change X T * Real.sqrt (Y univ) / X univ≤Real.sqrt (Y T) ↔
        (X T) ^ 2 / Y T≤(X univ) ^ 2 / Y univ
      rw [div_le_iff₀ ux,← sq_le_sq₀ (mul_nonneg (xn T) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) ux.le), mul_pow, mul_pow, Real.sq_sqrt uy.le,
        Real.sq_sqrt (yn T), div_le_div_iff₀ (yp T hn) uy, mul_comm (Y T)]
  have separate S (best : ∀ T, number w T≤number w S) : small S := by
    intro i hi j hj; have hn : S.Nonempty := ⟨i, hi⟩; have py := yp S hn
    have compare T : (X T) ^ 2 * Y S≤(X S) ^ 2 * Y T := by
      rcases T.eq_empty_or_nonempty with empty|ne
      · rw [empty]; simp [X, Y]
      · exact (div_le_div_iff₀ (yp T ne) py).1 (best T)
    have rem := compare (S.erase i); have add := compare (insert j S)
    have sx : X (S.erase i)=X S - w i := by
      dsimp [X]; linarith only [sum_erase_add (s := S) w hi]
    have sy : Y (S.erase i)=Y S - (w i) ^ 2 := by
      dsimp [Y]; linarith only [sum_erase_add (s := S) (fun z => (w z) ^ 2) hi]
    rw [sx, sy] at rem
    have sx' : X (insert j S)=w j + X S := sum_insert hj
    have sy' : Y (insert j S)=(w j) ^ 2 + Y S := sum_insert hj
    rw [sx', sy'] at add
    have l : w i * ((X S) ^ 2 + Y S)≤2 * X S * Y S := by
      apply (mul_le_mul_iff_left₀ (pos i)).1; nlinarith only [rem]
    have r : 2 * X S * Y S≤w j * ((X S) ^ 2 - Y S) := by
      apply (mul_le_mul_iff_left₀ (pos j)).1; nlinarith only [add]
    by_contra! bad; nlinarith only [l, r, mul_le_mul_of_nonneg_right bad (sq_nonneg (X S)),
      mul_pos (pos i) py, mul_pos (pos j) py]
  refine ⟨link, separate,⟨fun h T _ => h T, ?_⟩, by norm_num⟩
  intro checks T
  obtain ⟨S, _, peak⟩ :=
    exists_max_image ((univ : Finset I).powerset) (number w) (powerset_nonempty _)
  have best R : number w R≤number w S := peak R (mem_powerset.mpr (subset_univ _))
  exact (link T).2 ((best T).trans ((link S).1 (checks S (separate S best))))

end MathlibExt.GameTheory.ReserveBreakawayPrefix
