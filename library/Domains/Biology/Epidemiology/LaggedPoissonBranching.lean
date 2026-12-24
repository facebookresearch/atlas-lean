/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Domains.Biology.Ecology.Leslie
import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Growth rate and extinction of a lagged Poisson branching epidemic

Let $I_n$ be the number of new cases at time $n$, where each case produces, independently,
$\mathrm{Poisson}(\Psi_l)$ new cases with delay $l \in \{1, \dots, d\}$, and let
$R_\infty = \sum_l \Psi_l$. The vector $\tilde I_n = (I_n, \dots, I_{n-d+1})$ is a $d$-type
Bienaymé–Galton–Watson process: an individual of type $h$ is a case $h - 1$ steps old, with
offspring generating function $f^{(h)}(s) = s_{h+1} \exp(-\Psi_h (1 - s_1))$ ($s_{d+1} := 1$), and
its mean matrix $\tilde M$ has first column $(\Psi_1, \dots, \Psi_d)$, ones on the superdiagonal and
zeros elsewhere.

For $\Psi_l > 0$, the Perron root $\rho$ of $\tilde M$ is the unique positive solution of
$\sum_l \Psi_l \rho^{-l} = 1$ ($\tilde M^{\mathsf T}$ is the Leslie matrix with fertilities
$\Psi_l$ and survival $1$), and $\rho \le 1$ exactly when $R_\infty \le 1$. For $\Psi_l \ge 0$,
the extinction probabilities from one individual of each type are
$q_h = \exp(-\sum_{l \ge h} \Psi_l (1 - q_1))$; $q_1$ is the smallest root in $[0, 1]$ of
$x = e^{-R_\infty (1 - x)}$, it equals $1$ exactly when $R_\infty \le 1$ and otherwise is less
than $1$ and decreasing in $R_\infty$; from an initial vector of cases, with independent processes
from the initial cases, the probability of extinction is the product of the $q_h$ over the initial
cases.

## Main results

* `laggedPoisson_perronRoot`: the Perron root of the mean matrix and its threshold.
* `laggedPoisson_extinctionProb`: the extinction probabilities.

## References

* [C. Jacob, *Branching processes: their role in epidemiology* (Section 5,
  Propositions 7–11)][jacob2010branching] (not read; unverified)
-/

public section

namespace Domains.Biology.Epidemiology.LaggedPoissonBranching

open Matrix MeasureTheory Filter Topology Set MathlibExt.Probability.MultitypeGaltonWatson

/-- **Growth rate of a lagged Poisson branching epidemic.** Let $d \ge 1$, let
$\Psi_1, \dots, \Psi_d > 0$ be the mean numbers of new cases that one case produces with delays
$1, \dots, d$, and let $\tilde M$ be the $d \times d$ matrix with first column
$(\Psi_1, \dots, \Psi_d)$, ones on the superdiagonal and zeros elsewhere: the mean matrix of the
vector of the last $d$ case counts. Then there is $\rho > 0$ with
$\sum_{l=1}^{d} \Psi_l \rho^{-l} = 1$, and it is the only positive solution of this equation; $\rho$
is the Perron root of $\tilde M$: $u \tilde M = \rho u$ for a row vector $u$ with positive entries,
and every complex eigenvalue $\mu$ of $\tilde M$ has $|\mu| \le \rho$. Moreover $\rho \le 1$ if and
only if $R_\infty = \sum_{l=1}^{d} \Psi_l \le 1$.

Source: Derived here from the repository page
[Growth rate and extinction probability of a lagged Poisson branching epidemic](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/branching-processes-with-lagged-poisson-offspring/growth-rate-and-extinction-of-a-lagged-poisson-branching-epidemic.md),
which credits [C. Jacob, *Branching processes: their role in epidemiology* (Section 5,
Propositions 7–11)][jacob2010branching] (not read; unverified). -/
theorem laggedPoisson_perronRoot {m : ℕ} (Ψ : Fin (m + 1) → ℝ) (hΨ : ∀ l, 0 < Ψ l) :
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j => if j.val = 0 then Ψ i else if j.val = i.val + 1 then 1 else 0
    ∃ ρ : ℝ, 0 < ρ ∧ ∑ l, Ψ l / ρ ^ (l.val + 1) = 1 ∧
      (∀ ρ' : ℝ, 0 < ρ' → ∑ l, Ψ l / ρ' ^ (l.val + 1) = 1 → ρ' = ρ) ∧
      (∃ u : Fin (m + 1) → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* M = ρ • u) ∧
      (∀ μ : ℂ, Matrix.det (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
          M.map Complex.ofReal) = 0 → ‖μ‖ ≤ ρ) ∧
      (ρ ≤ 1 ↔ ∑ l, Ψ l ≤ 1) := by
  intro M
  have hM : M = (MathlibExt.Biology.Ecology.Leslie.leslieMatrix Ψ 1)ᵀ := by
    ext i j
    simp [M, MathlibExt.Biology.Ecology.Leslie.leslieMatrix, transpose_apply]
  have hirr : (MathlibExt.Biology.Ecology.Leslie.leslieMatrix Ψ 1).IsIrreducible :=
    MathlibExt.Biology.Ecology.Leslie.isIrreducible_leslieMatrix (fun j => (hΨ j).le) (hΨ _)
      (fun _ => one_pos)
  obtain ⟨r, v, hr, hv, hev, hdom, hsum⟩ :=
    MathlibExt.Biology.Ecology.Leslie.exists_perron_root_sum_eq_one hirr
  have hsurv : ∀ i, MathlibExt.Biology.Ecology.Leslie.survivorship (1 : Fin (m + 1) → ℝ) i = 1 :=
    fun i => by simp [MathlibExt.Biology.Ecology.Leslie.survivorship]
  simp only [hsurv, mul_one] at hsum
  -- The Euler–Lotka function is strictly decreasing on `(0, ∞)`.
  have hanti : ∀ a b : ℝ, 0 < a → a < b →
      ∑ l, Ψ l / b ^ (l.val + 1) < ∑ l, Ψ l / a ^ (l.val + 1) := by
    intro a b ha hab
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro l _
    exact div_lt_div_of_pos_left (hΨ l) (pow_pos ha _) (pow_lt_pow_left₀ hab ha.le (by omega))
  have hone : ∑ l, Ψ l / (1 : ℝ) ^ (l.val + 1) = ∑ l, Ψ l := by simp
  refine ⟨r, hr, hsum, ?_, ⟨v, hv, ?_⟩, ?_, ?_⟩
  · intro ρ' hρ' h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti ρ' r hρ' hlt
      linarith
    · have := hanti r ρ' hr hgt
      linarith
  · rw [hM, vecMul_transpose, hev]
  · intro μ hμ
    apply hdom μ
    rw [hM] at hμ
    rwa [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, ← Matrix.transpose_map, Matrix.transpose_transpose] at hμ
  · constructor
    · intro hle
      rcases hle.lt_or_eq with hlt | heq
      · have := hanti r 1 hr hlt
        linarith
      · rw [heq] at hsum
        linarith
    · intro hR
      by_contra hgt
      have := hanti 1 r one_pos (not_le.1 hgt)
      linarith

/-- **Extinction probabilities of a lagged Poisson branching epidemic.** Let $d \ge 1$, let
$\Psi_1, \dots, \Psi_d \ge 0$ and $R_\infty = \sum_{l=1}^{d} \Psi_l$, and consider a $d$-type
Bienaymé–Galton–Watson process in which an individual of type $h$ (a case $h - 1$ steps old) has
the offspring generating function $f^{(h)}(s) = s_{h+1} \exp(-\Psi_h (1 - s_1))$ on $[0, 1]^d$, with
$s_{d+1} := 1$. Let $q_h$ be its extinction probability from one individual of type $h$. Then:

1. $q_h = \exp\bigl(-\sum_{l=h}^{d} \Psi_l (1 - q_1)\bigr)$ for every type $h$;
2. $q_1 = e^{-R_\infty (1 - q_1)}$, and $q_1 \le x$ for every root $x \in [0, 1]$ of
   $x = e^{-R_\infty (1 - x)}$: $q_1$ is the smallest root in $[0, 1]$;
3. $q_1 = 1$ if and only if $R_\infty \le 1$;
4. if $R_\infty > 1$, then for every $R' > R_\infty$ the smallest root in $[0, 1]$ of
   $x = e^{-R' (1 - x)}$ is less than $q_1$, so $q_1$ decreases strictly in $R_\infty$;
5. for an initial vector $z$ of cases, $z_h$ of type $h$, with independent processes from the
   initial cases, the probability that generation $k$ is empty tends, as $k \to \infty$, to
   $\prod_h q_h^{z_h}$.

Source: Derived here from the repository page
[Growth rate and extinction probability of a lagged Poisson branching epidemic](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/branching-processes-with-lagged-poisson-offspring/growth-rate-and-extinction-of-a-lagged-poisson-branching-epidemic.md),
which credits [C. Jacob, *Branching processes: their role in epidemiology* (Section 5,
Propositions 7–11)][jacob2010branching] (not read; unverified). -/
theorem laggedPoisson_extinctionProb {m : ℕ} (Ψ : Fin (m + 1) → ℝ) (hΨ : ∀ l, 0 ≤ Ψ l)
    (ν : Fin (m + 1) → Measure (Fin (m + 1) → ℕ)) [∀ h, IsProbabilityMeasure (ν h)]
    (hν : ∀ s ∈ Icc (0 : Fin (m + 1) → ℝ) 1, ∀ h : Fin (m + 1),
      genFun ν s h = (if h = Fin.last m then 1 else s (h + 1)) * Real.exp (-(Ψ h * (1 - s 0)))) :
    let q := extinctionProb ν
    let R := ∑ l, Ψ l
    (∀ h, q h = Real.exp (-((∑ l ∈ Finset.Ici h, Ψ l) * (1 - q 0)))) ∧
      q 0 = Real.exp (-(R * (1 - q 0))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, x = Real.exp (-(R * (1 - x))) → q 0 ≤ x) ∧
      (q 0 = 1 ↔ R ≤ 1) ∧
      (1 < R → ∀ R' : ℝ, R < R' → ∀ x' ∈ Icc (0 : ℝ) 1, x' = Real.exp (-(R' * (1 - x'))) →
        (∀ y ∈ Icc (0 : ℝ) 1, y = Real.exp (-(R' * (1 - y))) → x' ≤ y) → x' < q 0) ∧
      ∀ z : Fin (m + 1) → ℕ, Tendsto (fun k => (offspringSum (fun j => law ν j k) z).real {0})
        atTop (𝓝 (∏ h, q h ^ z h)) := by
  intro q R
  set S : Fin (m + 1) → ℝ := fun h => ∑ l ∈ Finset.Ici h, Ψ l with hS_def
  have hS_nonneg : ∀ h, 0 ≤ S h := fun h => Finset.sum_nonneg fun l _ => hΨ l
  have hS_last : S (Fin.last m) = Ψ (Fin.last m) := by
    simp only [hS_def]
    rw [show Finset.Ici (Fin.last m) = {Fin.last m} by ext l; simp [Fin.last_le_iff],
      Finset.sum_singleton]
  have hS_step : ∀ h : Fin (m + 1), h ≠ Fin.last m → S h = Ψ h + S (h + 1) := by
    intro h hh
    simp only [hS_def]
    rw [← Finset.insert_Ioi, Finset.sum_insert (by simp)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext l
    have hlt : h.val < m := Fin.val_lt_last hh
    simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def,
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hh)]
    omega
  have hS_zero : S 0 = R := by
    simp only [hS_def, R]
    congr 1
    ext l
    simp
  -- Every root `x ∈ [0, 1]` of the scalar equation gives a fixed point of the generating map.
  have hfix : ∀ x ∈ Icc (0 : ℝ) 1, x = Real.exp (-(R * (1 - x))) →
      (fun h => Real.exp (-(S h * (1 - x)))) ∈ Icc (0 : Fin (m + 1) → ℝ) 1 ∧
        genFun ν (fun h => Real.exp (-(S h * (1 - x)))) =
          fun h => Real.exp (-(S h * (1 - x))) := by
    intro x hx hroot
    have hmem : (fun h => Real.exp (-(S h * (1 - x)))) ∈ Icc (0 : Fin (m + 1) → ℝ) 1 :=
      ⟨fun h => (Real.exp_pos _).le, fun h => Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg (hS_nonneg h) (by linarith [hx.2])))⟩
    refine ⟨hmem, funext fun h => ?_⟩
    rw [hν _ hmem h]
    have h0 : Real.exp (-(S 0 * (1 - x))) = x := by rw [hS_zero, ← hroot]
    simp only [h0]
    split_ifs with hh
    · rw [one_mul, hh, hS_last]
    · rw [← Real.exp_add, hS_step h hh]
      congr 1
      ring
  have hq := extinctionProb_mem_Icc ν
  have hqfix := genFun_extinctionProb ν
  have hrec : ∀ h, q h = (if h = Fin.last m then 1 else q (h + 1)) *
      Real.exp (-(Ψ h * (1 - q 0))) := fun h =>
    (congrFun hqfix h).symm.trans (hν _ hq h)
  -- The extinction probabilities, by backward induction from the oldest type.
  have hform : ∀ h, q h = Real.exp (-(S h * (1 - q 0))) := by
    intro h
    induction h using Fin.reverseInduction with
    | last =>
      rw [hrec]
      simp only [↓reduceIte, one_mul, hS_last]
    | cast i ih =>
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      have hsucc : i.castSucc + 1 = i.succ := Fin.coeSucc_eq_succ
      rw [hrec]
      simp only [hne, ↓reduceIte]
      rw [hsucc, ih, ← Real.exp_add, hS_step _ hne, hsucc]
      congr 1
      ring
  have hq0 : q 0 = Real.exp (-(R * (1 - q 0))) := by
    have h := hform 0
    rwa [hS_zero] at h
  have hleast : ∀ x ∈ Icc (0 : ℝ) 1, x = Real.exp (-(R * (1 - x))) → q 0 ≤ x := by
    intro x hx hroot
    obtain ⟨hmem, hgen⟩ := hfix x hx hroot
    have h := extinctionProb_le_of_genFun_le ν hmem hgen.le 0
    have h0 : Real.exp (-(S 0 * (1 - x))) = x := by rw [hS_zero, ← hroot]
    simpa [h0] using h
  -- The scalar equation has a root in `[0, 1)` exactly when `R > 1`.
  have hno_root : R ≤ 1 → ∀ x ∈ Ico (0 : ℝ) 1, x < Real.exp (-(R * (1 - x))) := by
    intro hR x hx
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun l _ => hΨ l
    rcases hR0.lt_or_eq with hRpos | hR0'
    · have hy : -(R * (1 - x)) ≠ 0 := by
        have : 0 < R * (1 - x) := mul_pos hRpos (by linarith [hx.2])
        linarith
      have h := Real.add_one_lt_exp hy
      nlinarith [hx.2]
    · rw [← hR0', zero_mul, neg_zero, Real.exp_zero]
      exact hx.2
  have hroot_lt : 1 < R → ∃ x ∈ Icc (0 : ℝ) 1, x < 1 ∧ x = Real.exp (-(R * (1 - x))) := by
    intro hR
    obtain ⟨τ, hτ0, hτ1, hg⟩ :=
      MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.exists_finalSizeGap_eq_zero hR
    unfold MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.finalSizeGap at hg
    exact ⟨1 - τ, ⟨by linarith, by linarith⟩, by linarith, by rw [sub_sub_cancel]; linarith⟩
  refine ⟨hform, hq0, hleast, ⟨fun h1 => ?_, fun hR => ?_⟩, ?_, ?_⟩
  · by_contra hR
    obtain ⟨x, hx, hx1, hroot⟩ := hroot_lt (not_le.1 hR)
    linarith [hleast x hx hroot]
  · by_contra hne
    have hlt : q 0 < 1 := lt_of_le_of_ne (hq.2 0) hne
    have := hno_root hR (q 0) ⟨hq.1 0, hlt⟩
    linarith
  · intro hR R' hRR' x' hx' hroot' hmin'
    obtain ⟨x, hx, hx1, hroot⟩ := hroot_lt hR
    have hq01 : q 0 < 1 := lt_of_le_of_lt (hleast x hx hroot) hx1
    have hneg : Real.exp (-(R' * (1 - q 0))) - q 0 < 0 := by
      have : Real.exp (-(R' * (1 - q 0))) < Real.exp (-(R * (1 - q 0))) := by
        apply Real.exp_lt_exp.2
        have : 0 < 1 - q 0 := by linarith
        nlinarith
      linarith
    have hcont : ContinuousOn (fun y : ℝ => Real.exp (-(R' * (1 - y))) - y) (Icc 0 (q 0)) :=
      (by fun_prop : Continuous fun y : ℝ => Real.exp (-(R' * (1 - y))) - y).continuousOn
    have hpos : 0 ≤ Real.exp (-(R' * (1 - 0))) - 0 := by simp [(Real.exp_pos _).le]
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (hq.1 0) hcont ⟨hneg.le, hpos⟩
    have hyne : y ≠ q 0 := by
      rintro rfl
      linarith
    have hyq : y < q 0 := lt_of_le_of_ne hy.2 hyne
    have := hmin' y ⟨hy.1, by linarith⟩ (by linarith)
    linarith
  · intro z
    have hzero : ∀ (μ : Measure (Fin (m + 1) → ℕ)) [IsProbabilityMeasure μ],
        ∫ x, ∏ l, (0 : Fin (m + 1) → ℝ) l ^ x l ∂μ = μ.real {0} := by
      intro μ _
      have hind : (fun x : Fin (m + 1) → ℕ => ∏ l, (0 : Fin (m + 1) → ℝ) l ^ x l) =
          ({0} : Set (Fin (m + 1) → ℕ)).indicator 1 := by
        funext x
        by_cases hx : x = 0
        · simp [hx]
        · obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
            by_contra h
            push Not at h
            exact hx (funext h)
          rw [Set.indicator_of_notMem (by simpa using hx)]
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zero_pow hl])
      rw [hind, integral_indicator_one (measurableSet_singleton 0)]
    have hk : ∀ k, (offspringSum (fun j => law ν j k) z).real {0} =
        ∏ j, (law ν j k).real {0} ^ z j := by
      intro k
      rw [← hzero, integral_prod_pow_offspringSum]
      congr 1
      funext j
      rw [genFun, hzero]
    simp_rw [hk]
    exact tendsto_finsetProd _ fun j _ => (tendsto_law_real_zero ν j).pow _

end Domains.Biology.Epidemiology.LaggedPoissonBranching
