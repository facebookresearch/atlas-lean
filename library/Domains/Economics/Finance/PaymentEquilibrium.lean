/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.BrouwerFixedPoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Clearing vectors and payment equilibria in financial networks

Eisenberg and Noe's clearing vectors are the payments of interlinked institutions that settle
their obligations pro rata from their outside assets and the payments they receive. Acemoglu,
Ozdaglar and Tahbaz-Salehi add a senior outside obligation and costly early liquidation of a
long-term project. Their payment equilibria exist whenever the face values of the debts are
nonnegative, and without senior obligations and long-term returns they are given by the clearing
vectors of the network with no outside liabilities.

## Main definitions

* `IsClearingVector`: the clearing vectors of a network for a shock.

## Main results

* `exists_isPaymentEquilibrium_and_isPaymentEquilibrium_zero_iff`: existence, and the reduction
  to clearing vectors.

The other public declarations are helpers, each with a `--` comment: `totalObligation`,
`relativeLiability`, `interbankLiabilities`, `funds` and `IsPaymentEquilibrium`, the payment
equilibria with senior debt and costly liquidation, which the theorem's docstring defines.

## Implementation notes

* **Existence.** The repayment of bank $j$ to bank $i \ne j$ lies in the segment $[0, y_{ij}]$,
  written here as $y_{ij}$ times the second of two weights $(1 - t, t)$ of a simplex. The map
  sending repayments to those that the liquidation and repayment equations then give is
  continuous and maps the product of these segments to itself, so Brouwer's theorem for
  products of simplices gives a fixed point, which is a payment equilibrium.
* **Clearing vectors.** With $v = A = 0$ no bank liquidates, and the repayments of bank $j$ add
  up to $[\min\{y_j, h_j\}]^+$, which is the clearing condition of the network in which bank $j$
  owes bank $i$ the amount $y_{ij}$.

## References

* L. Eisenberg and T. H. Noe, *Systemic Risk in Financial Systems*, Management Science 47(2)
  (2001), 236–249 (not read; unverified).
* P. Glasserman and H. P. Young, *Contagion in Financial Networks*, Journal of Economic
  Literature 54(3) (2016), 779–831, as deposited in LSE Research Online (the version read): §5
  and §5.1.
* D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Systemic Risk and Stability in Financial
  Networks*, American Economic Review 105(2) (2015), 564–608, as hosted by the MIT Department
  of Economics (the version read): §I, §II and Appendix B.
-/

@[expose] public section

namespace Domains.Economics.Finance.FinancialNetwork

open Finset Convexity MathlibExt.Topology.BrouwerFixedPoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Eisenberg–Noe clearing vectors -/

-- The total nominal obligation `p̄ i = b i + ∑_{j ≠ i} p̄ i j` of institution `i`, where `b i` is
-- what it owes the outside sector and `p̄ i j` what it owes institution `j`.
@[nolint docBlame]
def totalObligation (b : ι → ℝ) (pbar : ι → ι → ℝ) (i : ι) : ℝ :=
  b i + ∑ j ∈ univ.erase i, pbar i j

-- The relative liability `p̄ i j / p̄ i` of institution `i` to institution `j ≠ i`, which is `0`
-- when `p̄ i = 0`, and `0` for `j = i`.
@[nolint docBlame]
noncomputable def relativeLiability (b : ι → ℝ) (pbar : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else pbar i j / totalObligation b pbar i

/-- **Eisenberg–Noe clearing vectors.** Consider finitely many financial institutions.
Institution $i$ holds outside assets $c_i$, owes the outside sector $b_i$, and owes institution
$j \ne i$ the nominal amount $\bar p_{ij}$; its total nominal obligation is
$\bar p_i = b_i + \sum_{j \ne i} \bar p_{ij}$. The relative liabilities are
$a_{ij} = \bar p_{ij} / \bar p_i$ for $j \ne i$, read as $0$ when $\bar p_i = 0$, and
$a_{ii} = 0$. For a shock $x$, a clearing vector is a vector $p$ with $p_i \ge 0$ and

$$
p_i = \min\Big(\bar p_i,\ \Big(c_i - x_i + \sum_j a_{ji} p_j\Big)^+\Big)
$$

for every $i$, where $t^+ = \max(t, 0)$: $p_i$ is the total payment of institution $i$, of which
$a_{ij} p_i$ goes to institution $j$.

Source: introduced here, for the clearing vectors of L. Eisenberg and T. H. Noe, *Systemic Risk
in Financial Systems*, Management Science 47(2) (2001), 236–249 (not read; unverified),
as presented by
P. Glasserman and H. P. Young, *Contagion in Financial Networks*, Journal of Economic Literature
54(3) (2016), 779–831, as deposited in LSE Research Online (the version read): §5, equation (3)
(p. 795), and §5.1, equation (6) (p. 796), which state it for nonnegative outside assets,
outside obligations and nominal amounts and a shock with $0 \le x_i \le c_i$. -/
def IsClearingVector (c b x : ι → ℝ) (pbar : ι → ι → ℝ) (p : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ p i ∧ p i = min (totalObligation b pbar i)
    (max (c i - x i + ∑ j, relativeLiability b pbar j i * p j) 0)

/-! ### Payment equilibria with senior debt and costly liquidation -/

-- The interbank liabilities `y_j = ∑_{i ≠ j} y i j` of bank `j`, where `y i j` is the face value
-- of its debt to bank `i`.
@[nolint docBlame]
def interbankLiabilities (y : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ univ.erase j, y i j

-- The funds `h_j = c j + z j + ∑_{s ≠ j} x j s` of bank `j` before any liquidation, where
-- `x j s` is the repayment of bank `s` to bank `j`.
@[nolint docBlame]
def funds (c z : ι → ℝ) (x : ι → ι → ℝ) (j : ι) : ℝ :=
  c j + z j + ∑ s ∈ univ.erase j, x j s

-- The payment equilibria of banks with face values `y`, cash `c`, returns `z`, senior obligation
-- `v`, recovery fraction `ζ` and long-term return `A`: liquidations `ℓ` and repayments `x i j` of
-- bank `j` to bank `i ≠ j` that satisfy the liquidation and repayment equations.
@[nolint docBlame]
def IsPaymentEquilibrium (y : ι → ι → ℝ) (c z : ι → ℝ) (v ζ A : ℝ) (x : ι → ι → ℝ)
    (ℓ : ι → ℝ) : Prop :=
  (∀ j, ℓ j = max (min ((v + interbankLiabilities y j - funds c z x j) / ζ) A) 0) ∧
    ∀ i j, i ≠ j → x i j = y i j / interbankLiabilities y j *
      max (min (interbankLiabilities y j) (funds c z x j + ζ * ℓ j - v)) 0

/-! ### Existence -/

section Existence

variable {y : ι → ι → ℝ}

-- Nonnegative face values give nonnegative interbank liabilities.
private theorem interbankLiabilities_nonneg (hy : ∀ i j, i ≠ j → 0 ≤ y i j) (j : ι) :
    0 ≤ interbankLiabilities y j :=
  sum_nonneg fun i hi => hy i j (ne_of_mem_erase hi)

-- Each face value owed by bank `j` is at most its interbank liabilities.
private theorem le_interbankLiabilities (hy : ∀ i j, i ≠ j → 0 ≤ y i j) {i j : ι}
    (hij : i ≠ j) : y i j ≤ interbankLiabilities y j :=
  single_le_sum (f := fun k => y k j) (fun k hk => hy k j (ne_of_mem_erase hk))
    (mem_erase.mpr ⟨hij, mem_univ i⟩)

-- The liquidation of bank `j` that the repayments `x` give.
private noncomputable def liquidation (y : ι → ι → ℝ) (c z : ι → ℝ) (v ζ A : ℝ)
    (x : ι → ι → ℝ) (j : ι) : ℝ :=
  max (min ((v + interbankLiabilities y j - funds c z x j) / ζ) A) 0

-- The repayment of bank `j` to bank `i` that the repayments `x` give.
private noncomputable def repayment (y : ι → ι → ℝ) (c z : ι → ℝ) (v ζ A : ℝ)
    (x : ι → ι → ℝ) (i j : ι) : ℝ :=
  y i j / interbankLiabilities y j *
    max (min (interbankLiabilities y j)
      (funds c z x j + ζ * liquidation y c z v ζ A x j - v)) 0

-- The repayment of bank `j` to bank `i ≠ j` lies between `0` and the face value.
private theorem repayment_mem (hy : ∀ i j, i ≠ j → 0 ≤ y i j) (c z : ι → ℝ) (v ζ A : ℝ)
    (x : ι → ι → ℝ) {i j : ι} (hij : i ≠ j) :
    0 ≤ repayment y c z v ζ A x i j ∧ repayment y c z v ζ A x i j ≤ y i j := by
  unfold repayment
  set Y := interbankLiabilities y j
  set m := max (min Y (funds c z x j + ζ * liquidation y c z v ζ A x j - v)) 0
  have hY : 0 ≤ Y := interbankLiabilities_nonneg hy j
  have hm0 : 0 ≤ m := le_max_right _ _
  have hmY : m ≤ Y := max_le (min_le_left _ _) hY
  have hyY : y i j ≤ Y := le_interbankLiabilities hy hij
  have hy0 : 0 ≤ y i j := hy i j hij
  rcases hY.eq_or_lt with hY0 | hYpos
  · have : y i j = 0 := le_antisymm (hY0 ▸ hyY) hy0
    simp [this]
  · refine ⟨mul_nonneg (div_nonneg hy0 hY) hm0, ?_⟩
    calc y i j / Y * m ≤ y i j / Y * Y := mul_le_mul_of_nonneg_left hmY (div_nonneg hy0 hY)
      _ = y i j := div_mul_cancel₀ _ hYpos.ne'

-- The repayments are continuous in the repayments they are computed from.
private theorem continuous_repayment {T : Type*} [TopologicalSpace T] (y : ι → ι → ℝ)
    (c z : ι → ℝ) (v ζ A : ℝ) {X : T → ι → ι → ℝ} (hX : ∀ i j, Continuous fun t => X t i j)
    (i j : ι) : Continuous fun t => repayment y c z v ζ A (X t) i j := by
  have hf : Continuous fun t => funds c z (X t) j :=
    continuous_const.add (continuous_finsetSum _ fun s _ => hX j s)
  have hl : Continuous fun t => liquidation y c z v ζ A (X t) j :=
    (((continuous_const.sub hf).div_const ζ).min continuous_const).max continuous_const
  exact continuous_const.mul
    ((continuous_const.min ((hf.add (continuous_const.mul hl)).sub continuous_const)).max
      continuous_const)

-- A payment equilibrium exists: Brouwer's theorem on the product of the segments `[0, y i j]`.
private theorem exists_isPaymentEquilibrium (hy : ∀ i j, i ≠ j → 0 ≤ y i j) (c z : ι → ℝ)
    (v ζ A : ℝ) : ∃ x ℓ, IsPaymentEquilibrium y c z v ζ A x ℓ := by
  classical
  -- The repayments are the face values scaled by the second weights.
  let X : (ι × ι → StdSimplex ℝ (Fin 2)) → ι → ι → ℝ :=
    fun σ i j => y i j * (σ (i, j)).weights 1
  have hX : ∀ i j, Continuous fun σ => X σ i j := fun i j =>
    continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ 1).comp (continuous_apply (i, j)))
  -- The share of the face value that the equations give back.
  let t : (ι × ι → StdSimplex ℝ (Fin 2)) → ι × ι → ℝ :=
    fun σ q => repayment y c z v ζ A (X σ) q.1 q.2 / y q.1 q.2
  have ht : ∀ σ (q : ι × ι), q.1 ≠ q.2 ∧ 0 < y q.1 q.2 → 0 ≤ t σ q ∧ t σ q ≤ 1 := by
    intro σ q hq
    obtain ⟨h0, h1⟩ := repayment_mem hy c z v ζ A (X σ) hq.1
    exact ⟨div_nonneg h0 hq.2.le, (div_le_one hq.2).mpr h1⟩
  let g : (ι × ι → StdSimplex ℝ (Fin 2)) → ι × ι → StdSimplex ℝ (Fin 2) := fun σ q =>
    if hq : q.1 ≠ q.2 ∧ 0 < y q.1 q.2 then
      ofFun (fun k : Fin 2 => if k = 1 then t σ q else 1 - t σ q)
        (fun k => by
          split_ifs
          · exact (ht σ q hq).1
          · linarith [(ht σ q hq).2])
        (by simp [Fin.sum_univ_two])
    else ofFun (fun k : Fin 2 => if k = 1 then 0 else 1)
      (fun k => by split_ifs <;> norm_num) (by simp [Fin.sum_univ_two])
  have hg : Continuous g := by
    refine continuous_pi fun q => ?_
    by_cases hq : q.1 ≠ q.2 ∧ 0 < y q.1 q.2
    · simp only [g, dite_eq_left hq]
      refine continuous_of_continuous_weights fun k => ?_
      simp only [ofFun_weights]
      have htc : Continuous fun σ => t σ q :=
        (continuous_repayment y c z v ζ A hX q.1 q.2).div_const _
      by_cases hk : k = 1
      · simp only [hk, ↓reduceIte]
        exact htc
      · simp only [hk, ↓reduceIte]
        exact continuous_const.sub htc
    · simp only [g, dite_eq_right hq]
      exact continuous_const
  obtain ⟨σ, hσ⟩ := exists_fixedPoint_pi g hg
  refine ⟨X σ, liquidation y c z v ζ A (X σ), fun j => rfl, fun i j hij => ?_⟩
  change X σ i j = repayment y c z v ζ A (X σ) i j
  rcases (hy i j hij).lt_or_eq with hpos | hzero
  · have hw := congrArg (fun s : StdSimplex ℝ (Fin 2) => s.weights 1) (congrFun hσ (i, j))
    simp only [g, dite_eq_left (show (i, j).1 ≠ (i, j).2 ∧ 0 < y (i, j).1 (i, j).2 from
      ⟨hij, hpos⟩), ofFun_weights, ↓reduceIte] at hw
    change y i j * (σ (i, j)).weights 1 = _
    rw [← hw]
    change y i j * (repayment y c z v ζ A (X σ) i j / y i j) = _
    field_simp
  · simp [X, repayment, ← hzero]

end Existence

/-! ### Clearing vectors as payment equilibria -/

section Clearing

variable {y : ι → ι → ℝ}

-- With repayments `x i j = (y i j / y_j) p j`, the payments received in the network in which
-- bank `j` owes bank `i` the amount `y i j` are the repayments to each bank.
private theorem sum_relativeLiability_mul {x : ι → ι → ℝ} {p : ι → ℝ}
    (hx : ∀ i j, i ≠ j → x i j = y i j / interbankLiabilities y j * p j) (j : ι) :
    ∑ k, relativeLiability 0 (fun j i => y i j) k j * p k = ∑ s ∈ univ.erase j, x j s := by
  rw [← sum_erase (f := fun k => relativeLiability 0 (fun j i => y i j) k j * p k) (a := j) univ
    (by simp [relativeLiability])]
  refine sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := ne_of_mem_erase hk
  rw [hx j k hkj.symm]
  simp [relativeLiability, hkj, totalObligation, interbankLiabilities]

-- The total obligation of bank `j` in that network is its interbank liabilities.
private theorem totalObligation_zero (j : ι) :
    totalObligation 0 (fun j i => y i j) j = interbankLiabilities y j := by
  simp [totalObligation, interbankLiabilities]

-- Truncating at a nonnegative cap and at `0` commute.
private theorem max_min_eq_min_max {Y h : ℝ} (hY : 0 ≤ Y) :
    max (min Y h) 0 = min Y (max h 0) := by
  rcases le_total Y h with hYh | hhY
  · rw [min_eq_left hYh, max_eq_left hY, min_eq_left (hYh.trans (le_max_left h 0))]
  · rw [min_eq_right hhY]
    rcases le_total h 0 with h0 | h0
    · rw [max_eq_right h0, min_eq_right hY]
    · rw [max_eq_left h0, min_eq_right hhY]

end Clearing

/-- **Payment equilibria with senior debt and costly liquidation.** Consider finitely many banks
over the dates $t = 0, 1, 2$. Bank $j$ holds cash $c_j$ and a project that pays $z_j$ at $t = 1$
and, if held to maturity, $A$ at $t = 2$; liquidating it early recovers the fraction $\zeta$ of
the liquidated value. Bank $j$ owes a senior outside obligation $v$ at $t = 1$ and bank $i \ne j$
the face value $y_{ij} \ge 0$, and $y_j = \sum_{i \ne j} y_{ij}$. Given repayments $x_{js}$ of
each bank $s$ to each bank $j \ne s$, bank $j$ has the funds
$h_j = c_j + z_j + \sum_{s \ne j} x_{js}$. A payment equilibrium is a collection of repayments
$x_{ij}$, for banks $i \ne j$, and liquidations $\ell_j$ with

$$
\ell_j = \Big[\min\Big\{\frac{v + y_j - h_j}{\zeta},\ A\Big\}\Big]^+, \qquad
  x_{ij} = \frac{y_{ij}}{y_j}\Big[\min\{y_j,\ h_j + \zeta \ell_j - v\}\Big]^+
$$

for every bank $j$ and every bank $i \ne j$, where $[t]^+ = \max\{t, 0\}$, and where
$y_{ij} / y_j$ is read as $0$ when $y_j = 0$ and $(v + y_j - h_j) / \zeta$ as $0$ when
$\zeta = 0$.
1. For all real $c_j$, $z_j$, $v$, $\zeta$ and $A$, a payment equilibrium exists.
2. With no senior obligation and no long-term return, $v = A = 0$, the payment equilibria are
   the collections of liquidations $\ell = 0$ and repayments $x_{ij} = (y_{ij} / y_j) p_j$ for
   the banks $i \ne j$, read as $0$ when $y_j = 0$, where $p$ is an Eisenberg–Noe clearing
   vector, for no shock, of the institutions with outside assets $c_j + z_j$, no outside
   obligations, and nominal amounts $\bar p_{ji} = y_{ij}$ owed by each institution $j$ to
   each institution $i \ne j$.

Source: derived here, for Definition 2 and Proposition 1 of D. Acemoglu, A. Ozdaglar and
A. Tahbaz-Salehi, *Systemic Risk and Stability in Financial Networks*, American Economic Review
105(2) (2015), 564–608, as hosted by the MIT Department of Economics (the version read): §I
(pp. 569–570), equations (1) and (2) (pp. 570–571), Definition 2 (p. 571) and Proposition 1
(p. 572), its existence part, which are stated there for $\zeta < 1$ and $v > 0$, and the
remark after Definition 2 (p. 571) that payment equilibria generalize the clearing vectors of
L. Eisenberg and T. H. Noe, *Systemic Risk in Financial Systems*, Management Science 47(2) (2001),
236–249 (not read; unverified). -/
theorem exists_isPaymentEquilibrium_and_isPaymentEquilibrium_zero_iff (y : ι → ι → ℝ)
    (hy : ∀ i j, i ≠ j → 0 ≤ y i j) (c z : ι → ℝ) (ζ : ℝ) :
    (∀ v A : ℝ, ∃ x ℓ, IsPaymentEquilibrium y c z v ζ A x ℓ) ∧
    ∀ (x : ι → ι → ℝ) (ℓ : ι → ℝ), IsPaymentEquilibrium y c z 0 ζ 0 x ℓ ↔
      ℓ = 0 ∧ ∃ p : ι → ℝ, IsClearingVector (fun j => c j + z j) 0 0 (fun j i => y i j) p ∧
        ∀ i j, i ≠ j → x i j = y i j / interbankLiabilities y j * p j := by
  refine ⟨fun v A => exists_isPaymentEquilibrium hy c z v ζ A, fun x ℓ => ⟨?_, ?_⟩⟩
  · rintro ⟨hℓ, hxe⟩
    have hℓ0 : ℓ = 0 := funext fun j => by
      rw [hℓ j]
      exact max_eq_right (min_le_right _ _)
    have hx : ∀ i j, i ≠ j → x i j = y i j / interbankLiabilities y j *
        max (min (interbankLiabilities y j) (funds c z x j)) 0 := fun i j hij => by
      rw [hxe i j hij, hℓ0]
      simp
    refine ⟨hℓ0, fun j => max (min (interbankLiabilities y j) (funds c z x j)) 0,
      fun j => ⟨le_max_right _ _, ?_⟩, hx⟩
    dsimp only
    rw [sum_relativeLiability_mul hx j, totalObligation_zero,
      max_min_eq_min_max (interbankLiabilities_nonneg hy j)]
    simp [funds]
  · rintro ⟨rfl, p, hp, hx⟩
    refine ⟨fun j => (max_eq_right (min_le_right _ _)).symm, fun i j hij => ?_⟩
    rw [hx i j hij]
    congr 1
    have hpj := (hp j).2
    rw [sum_relativeLiability_mul hx j, totalObligation_zero,
      ← max_min_eq_min_max (interbankLiabilities_nonneg hy j)] at hpj
    rw [hpj]
    simp [funds]

end Domains.Economics.Finance.FinancialNetwork
