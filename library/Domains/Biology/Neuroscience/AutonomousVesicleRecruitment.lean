/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Autonomous release sites and the readily releasable pool

A site can hold at most one vesicle. At a snapshot its full-state indicator is zero or one;
for a two-state site with deterministic transition rates its full-state probability can lie
anywhere in `[0, 1]`. The instantaneous net flux has the same weighted-sum formula in both
cases. The differential equation below is for mean occupancy, not the derivative of an
integer-valued jump path. Capacity is the number of sites, not the initial occupancy.

The segmented calculation at the end uses the paper's measured release per bin. It is not
an exact time discretization of the continuous differential equation.
-/

@[expose] public section

namespace SynapticReleaseSite

open MeasureTheory
open scoped NNReal

/-- For `n` sites with real state weights `wᵢ` and nonnegative unitary rates `rᵢ`, this
is `∑ rᵢ wᵢ / ∑ wᵢ`. For nonnegative weights of positive total mass, it is the weighted
mean rate. Full or empty indicators give the mean on the corresponding sites, with zero
for an empty group. More generally, the formula gives zero whenever the total weight is zero.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined
Readily Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS
Computational Biology 12 (2016), Methods, Lemma 2, https://doi.org/10.1371/journal.pcbi.1004855. -/
noncomputable def meanRate {n : ℕ} (w : Fin n → ℝ) (r : Fin n → ℝ≥0) : ℝ :=
  (∑ i, (r i : ℝ) * w i) / ∑ i, w i

private theorem meanRate_mul_mass {n : ℕ} (w : Fin n → ℝ) (r : Fin n → ℝ≥0)
    (hw : ∀ i, 0 ≤ w i) : meanRate w r * (∑ i, w i) = ∑ i, (r i : ℝ) * w i := by
  by_cases hz : (∑ i, w i) = 0
  · have hall (i : Fin n) : w i = 0 := by
      have hle : w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      exact le_antisymm (hle.trans hz.le) (hw i)
    simp [hall]
  · exact div_mul_cancel₀ _ hz

/-- With `n` sites, full weights `0 ≤ fᵢ ≤ 1`, and nonnegative recruitment and release rates
`αᵢ, βᵢ`, the sum of the net site fluxes equals the empty-weighted mean recruitment rate
multiplied by the number of vacancies minus the full-weighted mean release rate multiplied
by occupancy. For binary indicators these are the means on the empty and full sites;
either mean is zero when its group is empty. The weighted version is derived here.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Eq. 1, Fig. 6B and Methods, Lemma 2,
https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem siteFlux_eq {n : ℕ} (f : Fin n → ℝ) (α β : Fin n → ℝ≥0)
    (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    (∑ i, ((α i : ℝ) * (1 - f i) - (β i : ℝ) * f i)) =
      meanRate (fun i => 1 - f i) α * (n - ∑ i, f i) - meanRate f β * (∑ i, f i) := by
  have hv : (∑ i, (1 - f i)) = (n : ℝ) - ∑ i, f i := by simp [Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, ← hv, meanRate_mul_mass _ _ (fun i => sub_nonneg.mpr (hf i).2),
    meanRate_mul_mass _ _ (fun i => (hf i).1)]

/-- For a binary configuration with the finite set `full` of occupied sites, a release
probability `pᵢ ∈ [0,1]` at each site, and nonnegative stimulation frequency `ν`, the mean
unitary release rate over occupied sites times their number equals `ν` times the sum of their
release probabilities per spike. An empty occupied set gives zero on both sides.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Results, Eq. 1, Fig. 6B and Methods, Lemma 2,
https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem bulkRelease_per_spike {n : ℕ} (full : Finset (Fin n))
    (p : Fin n → Set.Icc (0 : ℝ≥0) 1) (ν : ℝ≥0) :
    meanRate (fun i => if i ∈ full then 1 else 0) (fun i => (p i).1 * ν) * full.card =
      (∑ i ∈ full, ((p i).1 : ℝ)) * ν := by
  have hm : (∑ i : Fin n, if i ∈ full then (1 : ℝ) else 0) = full.card := by simp
  rw [← hm, meanRate_mul_mass (fun i : Fin n => if i ∈ full then 1 else 0) _
    (fun i => by split <;> simp), Finset.sum_mul]
  simp [mul_ite]

/-- At time `t`, suppose each of `n` sites has full-state probability `fᵢ(t) ∈ [0,1]` and
satisfies the two-state forward equation `fᵢ′(t) = αᵢ(1 − fᵢ(t)) − βᵢ fᵢ(t)` with nonnegative
instantaneous rates. Then the derivative of the total mean occupancy `∑ fᵢ(t)` is the mean
recruitment rate over vacancies times remaining capacity minus the mean release rate over
occupied sites times occupancy. The rates may differ across sites and are needed only at `t`.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Eq. 1, Fig. 6B and Methods, Lemma 2,
https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem hasDerivAt_pool {n : ℕ} (f : Fin n → ℝ → ℝ) (α β : Fin n → ℝ≥0) (t : ℝ)
    (hf : ∀ i, f i t ∈ Set.Icc 0 1)
    (hd : ∀ i, HasDerivAt (f i) ((α i : ℝ) * (1 - f i t) - (β i : ℝ) * f i t) t) :
    HasDerivAt (fun s => ∑ i, f i s)
      (meanRate (fun i => 1 - f i t) α * (n - ∑ i, f i t) -
        meanRate (fun i => f i t) β * (∑ i, f i t)) t := by
  rw [← siteFlux_eq (fun i => f i t) α β hf]
  exact HasDerivAt.fun_sum fun i _ => hd i

/-- For a pool of capacity `N`, let `x` be continuous on `[0,t]` with `0 ≤ t`. Suppose the
bulk fluxes `α(s)(N − x(s))` and `β(s)x(s)` are interval integrable and `x′` is their
difference in the interior. Cumulative release equals initial minus final occupancy plus
cumulative recruitment. Starting full and ending empty makes the depletion term exactly `N`.
The identity also holds for signed fluxes as a balance law.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Results, Eq. 1 and Fig. 7A, https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem cumulativeRelease {N : ℕ} {t : ℝ} {x α β : ℝ → ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn x (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x (α s * (N - x s) - β s * x s) s)
    (ha : IntervalIntegrable (fun s => α s * (N - x s)) volume 0 t)
    (hb : IntervalIntegrable (fun s => β s * x s) volume 0 t) :
    (∫ s in 0..t, β s * x s) = (x 0 - x t) + ∫ s in 0..t, α s * (N - x s) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd (ha.sub hb)
  rw [intervalIntegral.integral_sub ha hb] at h
  linarith

/-- Suppose `N` is capacity, `x` the steady occupancy, the unitary recruitment rate `α` is
positive, and `β` is the nonnegative unitary release rate. If the net flux vanishes and the
bulk release is `Rν` for release `R` per action potential and frequency `ν`, then capacity
is `Rν/α + x`. Thus using `Rν/α` alone neglects exactly `x`, not an identically zero term.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Results, Eq. 1 and Methods, Lemma 4,
https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem steadyStateCapacity {N : ℕ} {x : ℝ} {α β R ν : ℝ≥0} (hα : 0 < α)
    (hsteady : (α : ℝ) * (N - x) - (β : ℝ) * x = 0)
    (hrelease : (R : ℝ) * ν = (β : ℝ) * x) :
    (N : ℝ) = (R : ℝ) * ν / α + x := by
  have ha : (α : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < α from hα)
  have h : (R : ℝ) * ν / α = (N : ℝ) - x :=
    (div_eq_iff ha).2 (by linarith only [hsteady, hrelease, mul_comm (α : ℝ) (N - x)])
  linarith

/-- With nonnegative unitary rates `α, β` of positive sum, zero net flux in a pool of
capacity `N` forces the steady occupancy to be `αN/(α+β)`. This applies to a subdivision
of sites as well as to the whole pool.
Sources: K. Mahfooz, M. Singh, R. Renden and
J. F. Wesseling, “A Well-Defined Readily Releasable Pool with Fixed Capacity for Storing
Vesicles at Calyx of Held”, PLoS Computational Biology 12 (2016), Methods, Lemma 7, Eq. 8,
https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem steadyStateOccupancy {N : ℕ} {x : ℝ} {α β : ℝ≥0} (hab : 0 < (α : ℝ) + β)
    (hsteady : (α : ℝ) * (N - x) - (β : ℝ) * x = 0) :
    x = (α : ℝ) * N / ((α : ℝ) + β) := by
  apply (eq_div_iff (ne_of_gt hab)).2
  linarith only [hsteady, mul_sub (α : ℝ) (N : ℝ) x, mul_add x (α : ℝ) (β : ℝ),
    mul_comm x (α : ℝ), mul_comm x (β : ℝ)]

/-- At the same positive unitary release rate `β`, bulk release from a steady pool is
strictly less than from a full pool if its capacity `N` is positive, `α` is nonnegative,
and recruitment minus release is zero. This is depletion-induced depression in the
constant-rate comparison, not a claim that unitary release probability itself decreases.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Results, Eq. 1 and Fig. 6, https://doi.org/10.1371/journal.pcbi.1004855
(strict inequality derived here). -/
theorem steadyRelease_lt_full {N : ℕ} {x : ℝ} {α β : ℝ≥0} (hN : 0 < N) (hβ : 0 < β)
    (hsteady : (α : ℝ) * (N - x) - (β : ℝ) * x = 0) : (β : ℝ) * x < (β : ℝ) * N := by
  have hb : (0 : ℝ) < β := hβ
  have hab : 0 < (α : ℝ) + β := add_pos_of_nonneg_of_pos α.2 hb
  apply mul_lt_mul_of_pos_left _ hb
  rw [steadyStateOccupancy hab hsteady, div_lt_iff₀ hab]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith only [mul_pos hn hb]

/-- For a positive unitary rate `α`, bulk recruitment `α(N − x)` equals the empty-pool
value `αN` if and only if occupancy `x` is zero. At a fixed nonzero occupancy the bulk
rate is still linear in `α`, but with a different coefficient.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016),
Results, Eq. 1 and Fig. 6, https://doi.org/10.1371/journal.pcbi.1004855. -/
theorem recruitment_eq_empty_iff {N : ℕ} {x : ℝ} {α : ℝ≥0} (hα : 0 < α) :
    (α : ℝ) * (N - x) = (α : ℝ) * N ↔ x = 0 := by
  rw [mul_right_inj' (ne_of_gt (show (0 : ℝ) < α from hα))]
  simp

/-- On a rest interval `[0,t]` with `0 ≤ t`, let occupancy `x` be continuous and satisfy
`x′(s) = α(N − x(s))` in its interior (no release, constant nonnegative recruitment rate).
The deficit from capacity is its initial value times `exp(−αt)`. This includes partial or
complete initial depletion, a full initial pool, zero recovery rate and zero duration.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Results, Eqs. 1 and 3 and Fig. 8, https://doi.org/10.1371/journal.pcbi.1004855
(arbitrary initial deficit derived here). -/
theorem restRecovery {N : ℕ} {α : ℝ≥0} {x : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn x (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt x ((α : ℝ) * (N - x s)) s) :
    (N : ℝ) - x t = (N - x 0) * Real.exp (-((α : ℝ) * t)) := by
  let g (s : ℝ) := (N - x s) * Real.exp ((α : ℝ) * s)
  have hg : ContinuousOn g (Set.Icc 0 t) :=
    (continuousOn_const.sub hc).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg' (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt g 0 s := by
    have he : HasDerivAt (fun u : ℝ => (α : ℝ) * u) (α : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (α : ℝ)
    have h := ((hd s hs).const_sub (N : ℝ)).mul he.exp
    convert h using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg hg'
    (intervalIntegrable_const : IntervalIntegrable (fun _ => (0 : ℝ)) volume 0 t)
  have hconst : g t = g 0 := sub_eq_zero.mp (by simpa using h.symm)
  have heq : (N - x t) * Real.exp ((α : ℝ) * t) = N - x 0 := by simpa [g] using hconst
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Real.exp_ne_zero _)).2 heq

/-- Starting full with zero vacancy and recruitment, `segmentState R a Δ n` is the pair
`(Vₙ,Qₙ)` for bin `n` (first bin `0`). Its update first sets `Vₙ₊₁ = Vₙ + Rₙ − Qₙ`, then
`Qₙ₊₁ = Vₙ₊₁ aₙ Δ`. The nonnegative inputs are observed release per bin, the unitary rate
sampled at the preceding bin's midpoint, and the bin duration. Arbitrary inputs need not
be physically admissible.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined
Readily Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS
Computational Biology 12 (2016), Methods, “MATLAB code for estimating” recruitment from Eq. 1,
https://doi.org/10.1371/journal.pcbi.1004855. -/
noncomputable def segmentState (R a : ℕ → ℝ≥0) (Δ : ℝ≥0) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let prev := segmentState R a Δ n
    let v' := prev.1 + R n - prev.2
    (v', v' * a n * Δ)

/-- For any nonnegative release samples `R`, rate samples `a`, and segment duration `Δ`,
the sum of releases in bins `0,…,n−1` equals the vacancy at the start of bin `n` plus the
sum of recruitments from those same bins, starting from the model's full initial pool.
Sources: K. Mahfooz, M. Singh, R. Renden and J. F. Wesseling, “A Well-Defined Readily
Releasable Pool with Fixed Capacity for Storing Vesicles at Calyx of Held”, PLoS Computational
Biology 12 (2016), Methods, “MATLAB code for estimating” recruitment from Eq. 1,
https://doi.org/10.1371/journal.pcbi.1004855 (telescoping identity derived here). -/
theorem cumulativeSegmentRelease (R a : ℕ → ℝ≥0) (Δ : ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range n, (R k : ℝ)) =
      (segmentState R a Δ n).1 + ∑ k ∈ Finset.range n, (segmentState R a Δ k).2 := by
  induction n with
  | zero => simp [segmentState]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    change _ = ((segmentState R a Δ n).1 + R n - (segmentState R a Δ n).2) + _
    ring

end SynapticReleaseSite
