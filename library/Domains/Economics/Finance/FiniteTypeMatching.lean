/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Meeting rates and the population equation for finitely many types

The distribution of types is a row vector. At each distribution, changes of type with and
without meetings determine a rate matrix. We characterize the population equation coordinate
by coordinate, without assuming that the path has a two-sided derivative at zero.
-/

namespace Population

open Set Matrix ProbabilityTheory Finset

/-- The probability simplex on $K$ types consists of nonnegative row vectors with sum one.
The subtype of `EuclideanSpace` carries the Euclidean metric. `Fin K` numbers the types from zero.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous Time Random Matching*
(§2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and
equations (1)–(2))][duffie2025matching] (not read; unverified). -/
public abbrev Simplex (K : ℕ) :=
  {p : EuclideanSpace ℝ (Fin K) // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Matching data for $K \ge 2$ types: an initial distribution, nonnegative rates of changing
type without a meeting, and for each ordered pair a continuous nonnegative meeting rate and a
distribution of the first participant's type after the meeting. The flows $p_i θ_{ij}(p)$ are
symmetric in the two types and Lipschitz in the Euclidean metric on the simplex.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous Time Random Matching*
(§2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and
equations (1)–(2))][duffie2025matching] (not read; unverified). -/
public structure Data (K : ℕ) where
  /-- The model has at least two types. -/
  size : 2 ≤ K
  /-- The initial distribution of types. -/
  init : Simplex K
  /-- Rate from type $i$ to a distinct type $j$ without a meeting. Diagonal values are unused. -/
  η : Fin K → Fin K → ℝ
  /-- Only off-diagonal rates are constrained. -/
  nonneg : ∀ i j, i ≠ j → 0 ≤ η i j
  /-- Rate at which a type $i$ agent meets agents of type $j$ at distribution $p$. -/
  θ : Fin K → Fin K → Simplex K → ℝ
  /-- Meeting rates are nonnegative, including for pairs of the same type. -/
  pos : ∀ i j p, 0 ≤ θ i j p
  /-- Each meeting rate depends continuously on the population distribution. -/
  cont : ∀ i j, Continuous (θ i j)
  /-- Both types account for the same flow of meetings. -/
  balance : ∀ i j p, p.val i * θ i j p = p.val j * θ j i p
  /-- Each flow, rather than the rate alone, must be Lipschitz. -/
  lip : ∀ i j, ∃ L, LipschitzWith L (fun p : Simplex K ↦ p.val i * θ i j p)
  /-- Distribution of the new type of the type $i$ participant after meeting type $j$. -/
  ν : Fin K → Fin K → Simplex K

variable {K : ℕ} (d : Data K)

/-- For matching data on $K \ge 2$ types and distribution $p$, the rate from $i$ to $j \ne i$
is $R_{ij}(p)=η_{ij}+\sum_l θ_{il}(p)ν_{il,j}$. The diagonal is minus the total rate of
leaving $i$, so the values $η_{ii}$ are unused.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous Time Random Matching*
(§2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and
equations (1)–(2))][duffie2025matching] (not read; unverified). -/
@[expose] public noncomputable def generator (p : Simplex K) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j ↦
    let rate (r : Fin K) := d.η i r + ∑ l, d.θ i l p * (d.ν i l).val r
    if i = j then -(∑ r ∈ Finset.univ.erase i, rate r) else rate j

/-- For matching data on $K \ge 2$ types, a simplex-valued path solves the population equation
if $x(0)=p^0$ and $x'(t)=x(t)R(x(t))$ for every $t \ge 0$. The product uses the row vector
of type masses (`Matrix.vecMul`). `HasDerivWithinAt` on $[0,\infty)$ takes the derivative from
the right at zero. The values of the extension to negative times are unrestricted.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous Time Random Matching*
(§2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and
equations (1)–(2))][duffie2025matching] (not read; unverified). -/
@[expose] public def solution (x : ℝ → Simplex K) : Prop :=
  x 0 = d.init ∧ ∀ t ≥ 0, HasDerivWithinAt (fun s i ↦ (x s).val i)
    ((fun i ↦ (x t).val i) ᵥ* generator d (x t)) (Ici 0) t

/-- For matching data on $K \ge 2$ types and any distribution $p$, `Data.balance` gives
$p_i θ_{ij}(p)=p_j θ_{ji}(p)$. The generator has entries $η_{ij}+\sum_l θ_{il}(p)ν_{il,j}$
for $i \ne j$ and $-\sum_{j \ne i}R_{ij}(p)$ on the diagonal. We verify
`ProbabilityTheory.IsRateMatrix` and use `ProbabilityTheory.IsRateMatrix.diag_eq`.

A simplex-valued path solves the equation exactly when it starts at $p^0$ and each coordinate
has derivative $\sum_i x_i(t)R_{ij}(x(t))$ within $[0,\infty)$ at every $t \ge 0$. This uses
`hasDerivWithinAt_pi` and `Matrix.vecMul_apply_eq_sum`. For a solution at $t > 0$ the row vector
has ordinary derivative $x(t)R(x(t))$ by `HasDerivWithinAt.hasDerivAt` and `Ici_mem_nhds`.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous Time Random Matching*
(§2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and
equations (1)–(2))][duffie2025matching] (not read; unverified). -/
public theorem rules (p : Simplex K) (x : ℝ → Simplex K) :
    (∀ i j, p.val i * d.θ i j p = p.val j * d.θ j i p) ∧
    (∀ i j, i ≠ j → generator d p i j = d.η i j + ∑ l, d.θ i l p * (d.ν i l).val j) ∧
    (∀ i, generator d p i i = -(∑ j ∈ Finset.univ.erase i, generator d p i j)) ∧
    IsRateMatrix (generator d p) ∧
    (solution d x ↔ x 0 = d.init ∧ ∀ t ≥ 0, ∀ j,
      HasDerivWithinAt (fun s ↦ (x s).val j) (∑ i, (x t).val i * generator d (x t) i j) (Ici 0) t) ∧
    (solution d x → ∀ t > 0, HasDerivAt (fun s i ↦ (x s).val i)
      ((fun i ↦ (x t).val i) ᵥ* generator d (x t)) t) := by
  have off (i j) (h : i ≠ j) :
      generator d p i j = d.η i j + ∑ l, d.θ i l p * (d.ν i l).val j := ite_eq_right h
  have hR : IsRateMatrix (generator d p) := by
    constructor
    · intro i j hij
      rw [off i j hij]
      exact add_nonneg (d.nonneg i j hij) (sum_nonneg fun l _ ↦
        mul_nonneg (d.pos i l p) ((d.ν i l).property.1 j))
    · intro i
      rw [← sum_erase_add _ _ (mem_univ i),
        sum_congr rfl (fun j hj ↦ off i j (ne_of_mem_erase hj).symm)]
      simp [generator]
  refine ⟨fun i j ↦ d.balance i j p, off, hR.diag_eq, hR, ?_, ?_⟩
  · exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ hasDerivWithinAt_pi
  · exact fun h t ht ↦ (h.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

end Population
