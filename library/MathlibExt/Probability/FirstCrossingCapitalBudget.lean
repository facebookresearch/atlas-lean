/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First crossings on finite betting trees

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Lemma 2.20, p. 22. Vadhan states a tail bound at a fixed time for one nonnegative
variable. The finite adaptive crossing accounting and equality conditions are established here.

This is a stopped-budget refinement of Ville's maximal inequality on finite trees: the
measure-theoretic finite-horizon bound is `MeasureTheory.Supermartingale.ville_maximal_ineq_finite`
(in `MathlibExt.Probability.Statistics.Sequential.Ville`), while the three slack accounts and
the equality criterion are new here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstCrossingCapitalBudget
open Finset
variable {B : Type*} [Fintype B]

/-- **Continuation value on a finite tree.** At a node, take the weighted sum of the values
at its children. Histories store the most recent symbol first. Transition probabilities may
depend on the full history.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Lemma 2.20, p. 22. Vadhan's Markov inequality concerns one random variable. This
history-dependent finite-tree expectation is defined here. -/
noncomputable def next (p : List B → B → ℝ) (h : List B) (v : List B → ℝ) :=
  ∑ b, p h b * v (b::h)

/-- **First-crossing accounts.** For transition weights `p`, capital `v`, a real threshold `t`,
a remaining horizon `n` and a history `h` (most recent symbol first), `accounts p v t n h` is a
vector of four reals: crossing mass, weighted overshoot, capital left on misses and weighted
loss before stopping. These are weighted sums for arbitrary real weights; the expectation
interpretation applies when each transition row is nonnegative and sums to one.
Play stops at the first history, among the current one and the next `n`
ones, whose capital satisfies `t ≤ v`; the current history (time zero) and the horizon both
count. If `t ≤ v h`, the value is `![1, v h - t, 0, 0]`, whatever the remaining horizon. If
`v h < t` and `n = 0`, it is `![0, 0, v h, 0]`. If `v h < t` and the horizon is `n + 1`, each
entry is the `next p h`-weighted sum of that entry at the children with horizon `n`, and the
last entry also adds the one-step drift `v h - next p h v`. So the last entry is the weighted
sum of the drifts `v h' - next p h' v` over the steps actually taken, including on paths that
never reach `t`; no drift is charged at a history where play has already stopped.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Lemma 2.20, p. 22. The fixed-time tail bound motivates the question. The four stopped
quantities are defined here. -/
noncomputable def accounts (p : List B → B → ℝ) (v : List B → ℝ) (t : ℝ) :
    ℕ → List B → Fin 4 → ℝ
  | 0,h => if t ≤ v h then ![1,v h-t,0,0] else ![0,0,v h,0]
  | n+1,h => if t ≤ v h then ![1,v h-t,0,0] else fun k ↦
      next p h (fun l ↦ accounts p v t n l k) + if k=3 then v h-next p h v else 0

/-- **Exact stopped budget.** For any real transition weights `p`, any real capital `v`, any
real threshold `t`, any horizon `n` and any history `h`, the accounts `A = accounts p v t n h`
satisfy `t * A 0 + A 1 + A 2 + A 3 = v h`: the capital at `h` is the threshold times the
crossing mass, plus the weighted overshoot, the capital left on misses and the weighted loss
before stopping. These weighted sums represent expectations when each transition row is
nonnegative and sums to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Lemma 2.20, p. 22. Lemma 2.20 gives Markov's fixed-time inequality. The exact
first-crossing decomposition is proved here. -/
theorem budget (p : List B → B → ℝ) (v : List B → ℝ) (t : ℝ) (n : ℕ) (h : List B) :
    let A := accounts p v t n h
    t*A 0 + A 1 + A 2 + A 3 = v h := by
  induction n generalizing h with
  | zero => by_cases l : t ≤ v h <;> simp [accounts,l]
  | succ n ih =>
    by_cases l : t ≤ v h
    · simp [accounts,l]
    · simp only [accounts,l,ite_false,Fin.reduceEq,ite_true,add_zero]; unfold next
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]; rw [← add_assoc,← sum_add_distrib]
      have e b : t*(p h b*accounts p v t n (b::h) 0) + p h b*accounts p v t n (b::h) 1 +
          p h b*accounts p v t n (b::h) 2 + p h b*accounts p v t n (b::h) 3 = p h b*v (b::h) := by
        linear_combination p h b * ih (b::h)
      simp_rw [e]; ring

/-- **Anytime threshold bound and equality.** Assume that every transition weight `p h b` is
nonnegative, that every row sums to one (`∑ b, p h b = 1` for every history `h`), that the
capital `v` is nonnegative at every history and that `next p h v ≤ v h` at every history. Let
`t > 0`, let `n` be a horizon and let `h` be any history; write `A = accounts p v t n h`. Then,
starting from `h` under the supplied transition rows, the crossing mass satisfies
`0 ≤ A 0 ≤ 1` and `A 0 ≤ v h / t`, where a crossing is `t ≤ v` at any of the times `0, …, n`
after `h`, the horizon included. Moreover `A 0 = v h / t` if and only if the expected
overshoot `A 1`, the capital left on misses `A 2` and the expected loss before stopping `A 3`
are all zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Lemma 2.20, p. 22. The source gives a bound at one time. Its adaptive finite-horizon form
with an equality certificate is derived here. -/
theorem crossing (p : List B → B → ℝ) (hp : ∀ h b, 0 ≤ p h b) (hs : ∀ h, ∑ b, p h b = 1)
    (v : List B → ℝ) (hv : ∀ h, 0 ≤ v h) (hc : ∀ h, next p h v ≤ v h) (t : ℝ) (ht : 0 < t)
    (n : ℕ) (h : List B) :
    let A := accounts p v t n h
    (0 ≤ A 0 ∧ A 0 ≤ 1) ∧ A 0 ≤ v h/t ∧ (A 0 = v h/t ↔ A 1=0 ∧ A 2=0 ∧ A 3=0) := by
  have nn (m : ℕ) (l : List B) (k : Fin 4) : 0 ≤ accounts p v t m l k := by
    induction m generalizing l with
    | zero => by_cases e : t ≤ v l <;> fin_cases k <;> simp [accounts,e,hv,sub_nonneg]
    | succ m ih =>
      by_cases e : t ≤ v l
      · fin_cases k <;> simp [accounts,e,sub_nonneg]
      · simp only [accounts,e,ite_false]
        refine add_nonneg (sum_nonneg fun b _ ↦ mul_nonneg (hp ..) (ih _)) ?_
        split_ifs <;> grind [hc l]
  have maxone (m : ℕ) (l : List B) : accounts p v t m l 0 ≤ 1 := by
    induction m generalizing l with
    | zero => by_cases e : t ≤ v l <;> simp [accounts,e]
    | succ m ih =>
      by_cases e : t ≤ v l
      · simp [accounts,e]
      · simp only [accounts,e,ite_false,Fin.reduceEq,add_zero]; unfold next; rw [← hs l]
        exact sum_le_sum fun b _ ↦ mul_le_of_le_one_right (hp ..) (ih _)
  have e := budget p v t n h; dsimp only at e ⊢
  have a := nn n h 1; have b := nn n h 2; have c := nn n h 3
  refine ⟨⟨nn n h 0,maxone n h⟩,(le_div_iff₀ ht).mpr (by linarith),?_⟩
  rw [eq_div_iff ht.ne']; constructor <;> intro z <;> grind

end MathlibExt.Probability.FirstCrossingCapitalBudget
