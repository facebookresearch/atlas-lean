/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli

/-! # The unique irregular even index at 37 -/

namespace MetaMathlibExt

private def tab (n : ℕ) : ℚ := ([
    1, 1 / 2, 1 / 6, 0, -1 / 30,
    0, 1 / 42, 0, -1 / 30, 0,
    5 / 66, 0, -691 / 2730, 0, 7 / 6,
    0, -3617 / 510, 0, 43867 / 798, 0,
    -174611 / 330, 0, 854513 / 138, 0, -236364091 / 2730,
    0, 8553103 / 6, 0, -23749461029 / 870, 0,
    8615841276005 / 14322, 0, -7709321041217 / 510, 0, 2577687858367 / 6] : List ℚ).getD n 0

private lemma tabRec (i : Fin 35) : tab i = 1 - ∑ k ∈ Finset.range i.val,
    (Nat.fast_choose i k : ℚ) / ((i : ℚ) - k + 1) * tab k := by
  exact (show ∀ j : Fin 35, tab j = 1 - ∑ k ∈ Finset.range j.val,
    (Nat.fast_choose j k : ℚ) / ((j : ℚ) - k + 1) * tab k by decide +kernel) i

private lemma tabSpec (n : ℕ) (hn : n < 35) : bernoulli' n = tab n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [bernoulli'_def, tabRec ⟨n,hn⟩, Nat.choose_eq_fast_choose]
    congr 1; apply Finset.sum_congr rfl; intro i hi
    have h := Finset.mem_range.mp hi
    rw [ih i h (h.trans hn)]

/-- **The numerator of the thirty-second Bernoulli number is the unique one divisible by 37.**
Among the even indices from $2$ through $34$, the numerator of $B_n$ is divisible by $37$
exactly when $n=32$.

Source: F. Lemmermeyer, [*Reciprocity Laws: From Euler to Eisenstein*, Chapter 11](https://web.archive.org/web/20170922233407id_/http://www.rzuser.uni-heidelberg.de/%7Ehb3/RL11.pdf),
§11.4, worked example, p. 381. -/
public theorem bernoulli_thirty_seven_unique_even_index (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 17) :
    (37 : ℤ) ∣ (bernoulli (2 * k)).num ↔ 2 * k = 32 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), tabSpec _ (by omega)]
  exact (show ∀ j : Fin 18, 1 ≤ j.val → ((37 : ℤ) ∣ (tab (2 * j.val)).num ↔ 2 * j.val = 32)
    by decide +kernel) ⟨k,by omega⟩ h₁

end MetaMathlibExt
