/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BDeuPurity
public import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expansion bound on BDeu scores of SNP patterns

A SNP pattern has disease status with `r` states and a parent set of SNPs with `q` joint
genotype instantiations. Adding SNPs whose joint genotypes have `v` combined states splits
each instantiation `j` into `v` instantiations `(j, l)`, and the counts `s j k` into counts
`t (j, l) k` with `∑ l, t (j, l) k = s j k`. The BDeu local score of the expanded pattern is
at most a product over the original cells that depends only on the counts `s`, the prior
equivalent sample size `α` and `v`, so a search may use it to rank patterns before
expanding them.

## Main results

* `bdeuLocalScore_expansion_le`: the BDeu local score of every expansion is at most
  `∏ j, ∏ k, Γ(a) Γ(b + s j k) / (Γ(a + s j k) Γ(b))`, where `a = α/(qv)` and
  `b = α/(rqv)`.

## Implementation notes

The declaration keeps the name it had as a wanted statement. The proof is derived here. With
`(x)ₙ = Γ(x + n)/Γ(x) = x (x + 1) ⋯ (x + n - 1)` (`Real.Gamma_add_nat_eq`), an expanded row
with counts `t₁, …, t_r` and total `M` contributes `∏ k, (b)_{t_k} / (a)_M`; as
`(a)_m (a)_n ≤ (a)_{m+n}`, this is at most `∏ k, g(t_k)` with `g(n) = (b)_n/(a)_n`. Since
`b ≤ a`, the factors `(b + i)/(a + i)` of `g` increase with `i`, so `g(m) g(n) ≤ g(m + n)`,
and the product over the `v` rows that split one original cell is at most `g` of the cell's
count.

## References

* X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic interactions from
  high-dimensional datasets: ameliorating the curse of dimensionality", PLoS ONE 7 (2012),
  e46771, https://doi.org/10.1371/journal.pone.0046771, section "SNP Patterns and a Bound for
  SNP Patterns": Eq. (3) and the bound that follows it, both for a disease with two states.
-/

@[expose] public section

namespace WantedExt.Biology.BDeuExpansionWanted

open WantedExt.Biology.BDeuPurityWanted

open Finset

/-- The rising factorial `x (x + 1) ⋯ (x + n - 1)`. -/
private noncomputable def rise (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (x + i)

private theorem rise_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rise x n :=
  prod_pos fun i _ => by positivity

/-- For `0 < x`, `Γ(x + n) / Γ(x)` is the rising factorial. -/
private theorem gamma_add_nat_div_gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) / Real.Gamma x = rise x n := by
  rw [Real.Gamma_add_nat_eq n (fun j _ => by positivity), mul_div_assoc,
    div_self (Real.Gamma_pos_of_pos hx).ne', mul_one, rise]
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- Rising factorials are super-multiplicative in their length. -/
private theorem rise_mul_le {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    rise x m * rise x n ≤ rise x (m + n) := by
  rw [rise, rise, rise, prod_range_add]
  gcongr with i hi
  exact Nat.le_add_left i m

private theorem prod_rise_le {ι : Type*} {x : ℝ} (hx : 0 ≤ x) (u : Finset ι) (c : ι → ℕ) :
    ∏ k ∈ u, rise x (c k) ≤ rise x (∑ k ∈ u, c k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [rise]
  | insert k u hk ih =>
    rw [prod_insert hk, sum_insert hk]
    exact (mul_le_mul_of_nonneg_left ih (prod_nonneg fun i _ => by positivity)).trans
      (rise_mul_le hx _ _)

/-- The ratio `g(n) = (b)ₙ / (a)ₙ` of rising factorials. -/
private noncomputable def ratio (b a : ℝ) (n : ℕ) : ℝ :=
  rise b n / rise a n

private theorem ratio_nonneg {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (n : ℕ) :
    0 ≤ ratio b a n :=
  (div_pos (rise_pos hb n) (rise_pos ha n)).le

/-- For `0 < b ≤ a`, the ratio `(b)ₙ / (a)ₙ` is super-multiplicative in `n`. -/
private theorem ratio_mul_le {b a : ℝ} (hb : 0 < b) (hba : b ≤ a) (m n : ℕ) :
    ratio b a m * ratio b a n ≤ ratio b a (m + n) := by
  have ha : 0 < a := hb.trans_le hba
  have hr : ∀ n, ratio b a n = ∏ i ∈ range n, (b + i) / (a + i) := fun n => by
    rw [ratio, rise, rise, prod_div_distrib]
  rw [hr, hr, hr, prod_range_add]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_)
    (prod_nonneg fun i _ => by positivity)
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem prod_ratio_le {ι : Type*} {b a : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (u : Finset ι) (c : ι → ℕ) :
    ∏ l ∈ u, ratio b a (c l) ≤ ratio b a (∑ l ∈ u, c l) := by
  classical
  have ha : 0 < a := hb.trans_le hba
  induction u using Finset.induction_on with
  | empty => simp [ratio, rise]
  | insert l u hl ih =>
    rw [prod_insert hl, sum_insert hl]
    exact (mul_le_mul_of_nonneg_left ih (ratio_nonneg hb ha _)).trans
      (ratio_mul_le hb hba _ _)

/-- Adding SNPs with `v` combined genotype states to a pattern with `q` parent
instantiations and `r` disease states gives $qv$ expanded instantiations.
For every natural-valued split `t` preserving each original count $s_{jk}$,
the expanded BDeu local score is bounded by the displayed product, which depends
only on the original counts, the prior equivalent sample size $\alpha > 0$, and `v`.
Expanded row totals are the sums of `t` over disease states. The hypotheses
$0 < q$, $0 < r$, and $0 < v$ record the source's nonempty state spaces.

Source: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771, section "SNP patterns and a bound
for SNP patterns", Eq. (3) and the subsequent bound, both stated there for a
disease with two states ($r = 2$); for other `r` this theorem generalizes the
source's bound,
https://doi.org/10.1371/journal.pone.0046771. -/
theorem bdeuLocalScore_expansion_le {q r v : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hv : 0 < v) (α : ℝ) (hα : 0 < α)
    (s : Fin q → Fin r → ℕ) (t : Fin (q * v) → Fin r → ℕ)
    (hsplit : ∀ j k, ∑ l : Fin v, t (finProdFinEquiv (j, l)) k = s j k) :
    bdeuLocalScore α (fun i => ∑ k, t i k) t ≤
      ∏ j, ∏ k, (Real.Gamma (α / ((q * v : ℕ) : ℝ)) *
        Real.Gamma (α / ((r * q * v : ℕ) : ℝ) + (s j k : ℝ)) /
        (Real.Gamma (α / ((q * v : ℕ) : ℝ) + (s j k : ℝ)) *
          Real.Gamma (α / ((r * q * v : ℕ) : ℝ)))) := by
  have hqv : (0 : ℝ) < ((q * v : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hq hv)
  have hrqv : (0 : ℝ) < ((r * q * v : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos hr hq) hv)
  have hle : ((q * v : ℕ) : ℝ) ≤ ((r * q * v : ℕ) : ℝ) := by
    rw [Nat.mul_assoc]
    exact_mod_cast Nat.le_mul_of_pos_left _ hr
  unfold bdeuLocalScore
  rw [show r * (q * v) = r * q * v from (Nat.mul_assoc r q v).symm]
  set a : ℝ := α / ((q * v : ℕ) : ℝ) with ha_def
  set b : ℝ := α / ((r * q * v : ℕ) : ℝ) with hb_def
  have ha : 0 < a := div_pos hα hqv
  have hb : 0 < b := div_pos hα hrqv
  have hba : b ≤ a := div_le_div_of_nonneg_left hα.le hqv hle
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  -- each expanded row is at most the product of the ratios of its cells
  have hrow : ∀ i : Fin (q * v),
      Real.Gamma a / Real.Gamma (a + ((∑ k, t i k : ℕ) : ℝ)) *
          ∏ k, Real.Gamma (b + (t i k : ℝ)) / Real.Gamma b ≤
        ∏ k, ratio b a (t i k) := by
    intro i
    rw [← inv_div, gamma_add_nat_div_gamma ha]
    simp_rw [gamma_add_nat_div_gamma hb]
    simp only [ratio, prod_div_distrib]
    rw [div_eq_mul_inv, mul_comm]
    gcongr
    all_goals first
      | exact prod_nonneg fun k _ => (rise_pos hb _).le
      | exact prod_pos fun k _ => rise_pos ha _
      | exact prod_rise_le ha.le _ _
  have hrow_nonneg : ∀ i : Fin (q * v), 0 ≤
      Real.Gamma a / Real.Gamma (a + ((∑ k, t i k : ℕ) : ℝ)) *
          ∏ k, Real.Gamma (b + (t i k : ℝ)) / Real.Gamma b := fun i =>
    mul_nonneg (div_pos (Real.Gamma_pos_of_pos ha)
      (Real.Gamma_pos_of_pos (by positivity))).le
      (prod_nonneg fun k _ => (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos hb)).le)
  -- each factor of the bound is the ratio of the original count
  have htarget : ∀ n : ℕ, Real.Gamma a * Real.Gamma (b + (n : ℝ)) /
      (Real.Gamma (a + (n : ℝ)) * Real.Gamma b) = ratio b a n := fun n => by
    rw [ratio, ← gamma_add_nat_div_gamma ha, ← gamma_add_nat_div_gamma hb]
    have := (Real.Gamma_pos_of_pos (show 0 < a + (n : ℝ) by positivity)).ne'
    field_simp
  simp_rw [htarget]
  calc _ ≤ ∏ i : Fin (q * v), ∏ k, ratio b a (t i k) :=
        prod_le_prod₀ (fun i _ => hrow_nonneg i) fun i _ => hrow i
    _ = ∏ j, ∏ k, ∏ l : Fin v, ratio b a (t (finProdFinEquiv (j, l)) k) := by
        rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
        exact prod_congr rfl fun j _ => prod_comm
    _ ≤ ∏ j, ∏ k, ratio b a (s j k) := by
        refine prod_le_prod₀ (fun j _ => prod_nonneg fun k _ =>
          prod_nonneg fun l _ => ratio_nonneg hb ha _) fun j _ => ?_
        refine prod_le_prod₀ (fun k _ => prod_nonneg fun l _ => ratio_nonneg hb ha _)
          fun k _ => ?_
        rw [← hsplit j k]
        exact prod_ratio_le hb hba _ _

end WantedExt.Biology.BDeuExpansionWanted
