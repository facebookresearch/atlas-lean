/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biochemistry.ConvenienceRateLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Haldane relation of the convenience rate law

For the convenience rate law of a reversible enzymatic reaction without activators or
inhibitors, with positive stoichiometric coefficients, turnover rates and substrate and product
constants, at a positive enzyme concentration and positive substrate and product concentrations
where the rate vanishes, the mass-action ratio of products to substrates equals the ratio of the
turnover rates times the ratio of the products' and substrates' constants, each raised to its
stoichiometric coefficient.
-/

public section

namespace Domains.Biology.Biochemistry.ConvenienceRateLawHaldane

open WantedExt.Biology.ConvenienceRateLawWanted

/-- **Haldane relation of the convenience rate law.** Consider a reaction
$\alpha_1A_1+\alpha_2A_2+\cdots\rightleftharpoons\beta_1B_1+\beta_2B_2+\cdots$ with positive
integer stoichiometric coefficients $\alpha_i$ and $\beta_j$, positive turnover rates
$k^{\mathrm{cat}}_+$ and $k^{\mathrm{cat}}_-$, and positive substrate and product constants
$k^{\mathrm M}_{a_i}$ and $k^{\mathrm M}_{b_j}$. With the normalized concentrations
$\tilde a_i=a_i/k^{\mathrm M}_{a_i}$ and $\tilde b_j=b_j/k^{\mathrm M}_{b_j}$, its convenience
rate law without activators or inhibitors is

$$
v(a,b)=E\,
\frac{k^{\mathrm{cat}}_+\prod_i\tilde a_i^{\,\alpha_i}-
k^{\mathrm{cat}}_-\prod_j\tilde b_j^{\,\beta_j}}
{\prod_i\bigl(\sum_{m=0}^{\alpha_i}\tilde a_i^{\,m}\bigr)+
\prod_j\bigl(\sum_{m=0}^{\beta_j}\tilde b_j^{\,m}\bigr)-1}.
$$

Take it at enzyme concentration $E > 0$ and substrate and product concentrations $a_i > 0$ and
$b_j > 0$. If $v(a,b)=0$, then

$$
\frac{\prod_j b_j^{\,\beta_j}}{\prod_i a_i^{\,\alpha_i}}
=\frac{k^{\mathrm{cat}}_+}{k^{\mathrm{cat}}_-}\,
\frac{\prod_j\bigl(k^{\mathrm M}_{b_j}\bigr)^{\beta_j}}
{\prod_i\bigl(k^{\mathrm M}_{a_i}\bigr)^{\alpha_i}}.
$$

Source: as stated on the repository page [Haldane relation of the convenience rate law](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/convenience-kinetics/haldane-relation-of-the-convenience-rate-law.md),
which credits [W. Liebermeister and E. Klipp, *Bringing metabolic networks to life: convenience
rate law and thermodynamic constraints* (published open-access version (PubMed Central
PMC1781438): Results, "Thermodynamic dependence between parameters", Eq. (15), Eq. (16) and
Eq. (17))][liebermeister2006bringing] (not read; unverified). -/
theorem prod_div_prod_eq_of_rate_eq_zero {nA nB : ℕ} (α : Fin nA → ℕ) (β : Fin nB → ℕ)
    (a Ka : Fin nA → ℝ) (b Kb : Fin nB → ℝ) (E kPlus kMinus : ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hE : 0 < E) (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus)
    (hKa : ∀ i, 0 < Ka i) (hKb : ∀ j, 0 < Kb j)
    (hv : (convenience_rate_law nA nB 0 0 α β a Ka b Kb E kPlus kMinus Fin.elim0 Fin.elim0
      Fin.elim0 Fin.elim0 Fin.elim0 hα hβ (fun i => (ha i).le) (fun j => (hb j).le) hE.le
      hkPlus hkMinus hKa hKb (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0)).val = 0) :
    (∏ j, b j ^ β j) / (∏ i, a i ^ α i) =
      kPlus / kMinus * ((∏ j, Kb j ^ β j) / (∏ i, Ka i ^ α i)) := by
  have hspec := (convenience_rate_law nA nB 0 0 α β a Ka b Kb E kPlus kMinus Fin.elim0
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 hα hβ (fun i => (ha i).le) (fun j => (hb j).le)
    hE.le hkPlus hkMinus hKa hKb (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0)).property
  rw [hv] at hspec
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hspec
  -- Each geometric sum of a positive normalized concentration is at least one.
  have hgeo : ∀ (x : ℝ) (k : ℕ), 0 < x → 1 ≤ ∑ m ∈ Finset.range (k + 1), x ^ m := by
    intro x k hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have : 0 ≤ ∑ m ∈ Finset.range k, x ^ (m + 1) :=
      Finset.sum_nonneg fun m _ => (pow_pos hx _).le
    linarith
  have hA : 1 ≤ ∏ i, ∑ m ∈ Finset.range (α i + 1), (a i / Ka i) ^ m :=
    Finset.one_le_prod₀ fun i _ => hgeo _ _ (div_pos (ha i) (hKa i))
  have hB : 1 ≤ ∏ j, ∑ m ∈ Finset.range (β j + 1), (b j / Kb j) ^ m :=
    Finset.one_le_prod₀ fun j _ => hgeo _ _ (div_pos (hb j) (hKb j))
  have hden : 0 < (∏ i, ∑ m ∈ Finset.range (α i + 1), (a i / Ka i) ^ m) +
      (∏ j, ∑ m ∈ Finset.range (β j + 1), (b j / Kb j) ^ m) - 1 := by linarith
  -- The rate vanishes, so its numerator vanishes.
  have hnum : kPlus * (∏ i, (a i / Ka i) ^ α i) = kMinus * (∏ j, (b j / Kb j) ^ β j) := by
    have h0 := hspec.symm
    rw [div_eq_zero_iff, mul_eq_zero] at h0
    rcases h0 with (h0 | h0) | h0
    · exact absurd h0 hE.ne'
    · linarith
    · exact absurd h0 hden.ne'
  simp only [div_pow, Finset.prod_div_distrib] at hnum
  have hPa : 0 < ∏ i, a i ^ α i := Finset.prod_pos fun i _ => pow_pos (ha i) _
  have hPKa : 0 < ∏ i, Ka i ^ α i := Finset.prod_pos fun i _ => pow_pos (hKa i) _
  have hPb : 0 < ∏ j, b j ^ β j := Finset.prod_pos fun j _ => pow_pos (hb j) _
  have hPKb : 0 < ∏ j, Kb j ^ β j := Finset.prod_pos fun j _ => pow_pos (hKb j) _
  field_simp at hnum ⊢
  linear_combination -hnum

end Domains.Biology.Biochemistry.ConvenienceRateLawHaldane
