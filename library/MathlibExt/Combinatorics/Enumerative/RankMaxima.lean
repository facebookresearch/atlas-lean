/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankDistances
import MathlibExt.GameTheory.SocialChoice.KemenyAgreement
import MathlibExt.GameTheory.SocialChoice.KendallTauPermutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How far apart two rankings of n items can be

Two leaderboards rank the same $n$ models. Kendall's tau counts the pairs of models that they order
differently, and Spearman's footrule adds up, over the models, the differences of their places.
Kendall's tau is at most $n(n - 1)/2$, the number of all pairs, with equality exactly when one
ranking is the reverse of the other. Spearman's footrule is at most $\lfloor{n^2/2}\rfloor$,
attained by a ranking and its reverse; other pairs attain it too, for instance the places $(2,0,1)$
against $(0,1,2)$. Both measures lie between $0$ and these maxima. For $n = 0$ and $n = 1$ both
maxima are $0$.

**Setting.** Rankings, Kendall's tau and Spearman's footrule are those of `RankDistances`: a
ranking of $n$ items is a permutation of `Fin n`, read as the place of each item. The reverse of
a ranking puts item $c$ at the place `Fin.rev` of its old place.

* `kendallTau_le`, `kendallTau_eq_choose_two_iff`: Kendall's tau is at most $n(n - 1)/2$, with
  equality exactly for a ranking and its reverse.
* `spearmanFootrule_le`, `spearmanFootrule_rev`: Spearman's footrule is at most
  $\lfloor{n^2/2}\rfloor$, attained by a ranking and its reverse.

## References

* R. Fagin, R. Kumar and D. Sivakumar, *Comparing top k lists*, SIAM Journal on Discrete Mathematics
  17 (2003), Section 2, for the two measures.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset MathlibExt.GameTheory

-- The sum of `|2c - (n - 1)|` over the positions `c` of `n` items.
private def spread (n : ℕ) : ℤ := ∑ c ∈ range n, |2 * (c : ℤ) - (n - 1)|

-- Two more items add `2 (n + 1)` to the sum.
private theorem spread_add_two (n : ℕ) : spread (n + 2) = spread n + 2 * (n + 1) := by
  unfold spread
  rw [sum_range_succ, sum_range_succ']
  have h : ∀ c ∈ range n,
      |2 * ((c + 1 : ℕ) : ℤ) - ((n + 2 : ℕ) - 1)| = |2 * (c : ℤ) - (n - 1)| := by
    intro c _
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h]
  push_cast
  have e1 : |2 * ((n : ℤ) + 1) - (n + 2 - 1)| = n + 1 := by
    rw [show 2 * ((n : ℤ) + 1) - (n + 2 - 1) = n + 1 by ring]
    exact abs_of_nonneg (by positivity)
  have e2 : |2 * (0 : ℤ) - (n + 2 - 1)| = n + 1 := by
    rw [show 2 * (0 : ℤ) - (n + 2 - 1) = -(n + 1) by ring, abs_neg]
    exact abs_of_nonneg (by positivity)
  simp only [mul_zero, zero_sub] at e2 ⊢
  rw [e1, abs_neg]
  rw [abs_neg] at e2
  rw [show (n : ℤ) + 2 - 1 = n + 1 by ring] at e2 ⊢
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ n + 1)]
  ring

-- The sum equals `⌊n² / 2⌋`.
private theorem spread_eq (n : ℕ) : spread n = ((n ^ 2 / 2 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [spread]
  | one => simp [spread]
  | more n ih _ =>
    rw [spread_add_two, ih]
    have : (n + 2) ^ 2 / 2 = n ^ 2 / 2 + 2 * (n + 1) := by
      rw [show (n + 2) ^ 2 = n ^ 2 + 2 * (2 * (n + 1)) by ring, Nat.add_mul_div_left _ _ two_pos]
    rw [this]
    push_cast
    ring

-- Moving a sum over positions through a ranking.
private theorem sum_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ℕ → ℤ) :
    ∑ c, f (σ c).val = ∑ c ∈ range n, f c := by
  rw [Equiv.sum_comp σ (fun c => f c.val), Fin.sum_univ_eq_sum_range]

/-- **Spearman's footrule of two rankings of $n$ items is at most $\lfloor{n^2/2}\rfloor$.** For
rankings $\sigma$ and $\tau$ of $n$ items, $\sum_c |\sigma(c) - \tau(c)| \le \lfloor{n^2/2}\rfloor$;
for $n \le 1$ both sides are $0$.

Source: the measure of R. Fagin, R. Kumar and D. Sivakumar, *Comparing top k lists*, SIAM Journal
on Discrete Mathematics 17 (2003), Section 2. Derived here: this statement. -/
theorem spearmanFootrule_le {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    spearmanFootrule σ τ ≤ n ^ 2 / 2 := by
  have h : (2 * spearmanFootrule σ τ : ℤ) ≤ 2 * spread n := by
    unfold spearmanFootrule
    push_cast
    rw [mul_sum]
    calc ∑ c, 2 * |((σ c).val : ℤ) - (τ c).val|
        ≤ ∑ c, (|2 * ((σ c).val : ℤ) - (n - 1)| + |2 * ((τ c).val : ℤ) - (n - 1)|) := by
          refine sum_le_sum fun c _ => ?_
          have := abs_sub_le (2 * ((σ c).val : ℤ)) (n - 1) (2 * ((τ c).val : ℤ))
          rw [abs_sub_comm (n - 1 : ℤ)] at this
          calc 2 * |((σ c).val : ℤ) - (τ c).val| = |2 * ((σ c).val : ℤ) - 2 * (τ c).val| := by
                rw [← abs_two, ← abs_mul, abs_two]; ring_nf
            _ ≤ _ := this
      _ = 2 * spread n := by
          rw [sum_add_distrib, sum_comp_perm σ (fun c => |2 * (c : ℤ) - (n - 1)|),
            sum_comp_perm τ (fun c => |2 * (c : ℤ) - (n - 1)|)]
          unfold spread
          ring
  rw [spread_eq] at h
  exact_mod_cast (by linarith : (spearmanFootrule σ τ : ℤ) ≤ ((n ^ 2 / 2 : ℕ) : ℤ))

/-- **A ranking of $n$ items and its reverse have Spearman's footrule $\lfloor{n^2/2}\rfloor$.** For
a ranking $\tau$ of $n$ items and the ranking that puts each item $c$ at the reverse place of
$\tau(c)$, the footrule is $\lfloor{n^2/2}\rfloor$. Other pairs of rankings can attain it too, for
instance when $n = 3$.

Source: derived here. -/
theorem spearmanFootrule_rev {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    spearmanFootrule (τ.trans Fin.revPerm) τ = n ^ 2 / 2 := by
  have h : (spearmanFootrule (τ.trans Fin.revPerm) τ : ℤ) = spread n := by
    unfold spearmanFootrule
    push_cast
    unfold spread
    rw [← sum_comp_perm τ (fun c => |2 * (c : ℤ) - (n - 1)|)]
    refine sum_congr rfl fun c _ => ?_
    rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have := (τ c).isLt
    rw [← abs_neg]
    congr 1
    push_cast [Nat.cast_sub (by omega : (τ c).val + 1 ≤ n)]
    ring
  rw [spread_eq] at h
  exact_mod_cast h

-- A ranking and its reverse are at total distance `n.choose 2` from every ranking.
private theorem kendallTau_add_kendallTau_rev {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kendallTau σ τ + kendallTau (σ.trans Fin.revPerm) τ = n.choose 2 := by
  classical
  have h := SocialChoice.kendallTau_add_kendallTau_of_reverse (r := orderOfPerm σ)
    (r' := orderOfPerm (σ.trans Fin.revPerm)) (fun x y => Fin.rev_lt_rev) (orderOfPerm τ)
  rwa [← SocialChoice.kendallTau_eq_kendallTau_orderOfPerm,
    ← SocialChoice.kendallTau_eq_kendallTau_orderOfPerm, Fintype.card_fin] at h

/-- **Two rankings of $n$ items order at most $n(n - 1)/2$ pairs differently.** For rankings
$\sigma$ and $\tau$ of $n$ items, Kendall's tau is at most $\binom{n}{2}$, the number of all pairs;
for $n \le 1$ both sides are $0$.

Source: the measure of R. Fagin, R. Kumar and D. Sivakumar, *Comparing top k lists*, SIAM Journal
on Discrete Mathematics 17 (2003), Section 2. Derived here: this statement, a corollary of the fact
that a ranking and its reversal are at total distance $\binom{n}{2}$ from every ranking. -/
theorem kendallTau_le {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : kendallTau σ τ ≤ n.choose 2 :=
  (Nat.le_add_right _ _).trans_eq (kendallTau_add_kendallTau_rev σ τ)

/-- **Two rankings of $n$ items order all pairs differently exactly when one is the reverse of the
other.** For rankings $\sigma$ and $\tau$ of $n$ items, Kendall's tau is $\binom{n}{2}$ if and only
if $\sigma(c) = n - 1 - \tau(c)$ for every item $c$, with places counted from $0$.

Source: derived here, as a corollary of the fact that a ranking and its reversal are at total
distance $\binom{n}{2}$ from every ranking, and that only equal rankings are at distance $0$. -/
theorem kendallTau_eq_choose_two_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    kendallTau σ τ = n.choose 2 ↔ ∀ c, σ c = Fin.rev (τ c) := by
  have h := kendallTau_add_kendallTau_rev σ τ
  have h0 : kendallTau σ τ = n.choose 2 ↔ kendallTau (σ.trans Fin.revPerm) τ = 0 := by omega
  rw [h0, kendallTau_eq_zero_iff, Equiv.ext_iff]
  refine forall_congr' fun c => ?_
  rw [Equiv.trans_apply, Fin.revPerm_apply]
  exact ⟨fun e => by rw [← e, Fin.rev_rev], fun e => by rw [e, Fin.rev_rev]⟩

end MetaMathlibExt
