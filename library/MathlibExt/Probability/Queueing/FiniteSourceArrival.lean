/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.FiniteBirthDeathQueue
public import Mathlib.Data.Nat.Factorial.Basic
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary

/-! # Failure-epoch sampling in the finite-source repair queue -/

public section

open Finset Matrix

namespace ProbabilityTheory

private noncomputable abbrev weight (ρ : ℝ) (m i : ℕ) : ℝ := m.descFactorial i * ρ ^ i
private noncomputable abbrev normalizer (ρ : ℝ) (m : ℕ) := ∑ i : Fin (m + 1), weight ρ m i

private lemma normalizer_pos {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : 0 < normalizer ρ m := by
  apply sum_pos'; · intro i _; unfold weight; positivity
  exact ⟨0, mem_univ _, by simp [weight]⟩

-- Derive the factorial weights for an actual stationary vector of the queue generator.
private lemma stationary_weights {m : ℕ} {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu)
    {p : Fin (m + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hstat : p ᵥ* finiteSourceRateMatrix m lam mu = 0) :
    IsDetailedBalance p (finiteSourceRateMatrix m lam mu) ∧
      ∀ i, p i = weight (lam / mu) m i / normalizer (lam / mu) m := by
  have hQ := isRateMatrix_finiteSourceRateMatrix (N := m) hl.le hm.le
  obtain ⟨hb, _, hu, _⟩ := finite_birth_death_stationary_law hQ
    (fun _ _ ↦ finiteSourceRateMatrix_eq_zero) (fun k ↦ by simpa using hm)
  have he := (hu p).mp ⟨hp, hp1, hstat⟩
  have hdb : IsDetailedBalance p (finiteSourceRateMatrix m lam mu) := he ▸ hb
  refine ⟨hdb, ?_⟩
  let ρ := lam / mu
  have hratio (i : Fin (m + 1)) : p i = weight ρ m i * p 0 := by
    induction i using Fin.induction with
    | zero => simp [weight]
    | succ k ih =>
      have h := hdb k.castSucc k.succ
      rw [finiteSourceRateMatrix_castSucc_succ, finiteSourceRateMatrix_succ_castSucc, ih] at h
      apply mul_right_cancel₀ hm.ne'
      rw [← h]
      simp only [weight, Fin.val_castSucc, Fin.val_succ, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub k.isLt.le, pow_succ, ρ]
      field_simp
  have hsum : normalizer ρ m * p 0 = 1 := by
    rw [← hp1]; exact (sum_mul ..).trans (sum_congr rfl fun i _ ↦ (hratio i).symm)
  have hp0 : p 0 = 1 / normalizer ρ m := (eq_div_iff (normalizer_pos (div_pos hl hm) m).ne').mpr
    ((mul_comm ..).trans hsum)
  exact fun i ↦ (hratio i).trans (by rw [hp0, mul_one_div])

/-- **A failure sees the repair queue with one fewer machine.**
Consider $N\ge1$ machines, failure rate $\lambda>0$ per working machine, and a single repairer
of rate $\mu>0$. Write $\pi_m$ for the stationary law of the number of failed machines with
population $m$ and $Z_m=\sum_{j=0}^m m! (\lambda/\mu)^j/(m-j)!$. The stationary failure flux
from state $i<N$ is $F_i=(N-i)\lambda\pi_N(i)$. Its total $\Lambda=\sum_{i<N}F_i$ is positive,
and the probability $F_i/\Lambda$ seen just before a failure is $\pi_{N-1}(i)$. In particular,
$\Lambda=\lambda(N-\mathbb E_{\pi_N}X)=\mu(1-\pi_N(0))=N\lambda Z_{N-1}/Z_N$.

Sources:
- O. J. Boxma, *Stochastic Performance Modelling* (2017),
  [§7.7, Remark 7.13, (7.13)–(7.14), and §7.8, arrival theorem and Remark 7.14, pp. 60–62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=60),
  for the repair model's equilibrium probabilities and the reduced-population sampling law.
  Boxma states the arrival theorem for closed product-form networks and gives the
  machine-repair equilibrium law; its single-repairer form and the three throughput
  expressions are not stated there and are proved here.
- S. S. Lavenberg and M. Reiser, *Stationary state probabilities at arrival instants for closed
  queueing networks with multiple types of customers*,
  [abstract, J. Appl. Probab. 17 (1980), 1048–1061](https://doi.org/10.2307/3213214),
  for the general arrival-epoch identity. -/
theorem finite_source_arrival_law (m : ℕ) {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu)
    {p : Fin (m + 2) → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hstat : p ᵥ* finiteSourceRateMatrix (m + 1) lam mu = 0)
    {q : Fin (m + 1) → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hstat' : q ᵥ* finiteSourceRateMatrix m lam mu = 0) :
    let Z := fun k : ℕ ↦ ∑ i : Fin (k + 1), (k.descFactorial i : ℝ) * (lam / mu) ^ i.val
    let F := fun i : Fin (m + 1) ↦ ((m + 1 : ℕ) - (i : ℝ)) * lam * p i.castSucc
    let Λ := ∑ i, F i
    (∀ i, F i / Λ = q i) ∧ 0 < Λ ∧
      Λ = lam * ((m + 1 : ℕ) - ∑ i, i.val * p i) ∧ Λ = mu * (1 - p 0) ∧
      Λ = (m + 1 : ℕ) * lam * Z m / Z (m + 1) := by
  intro Z F Λ
  have ⟨hdb, hpf⟩ := stationary_weights hl hm hp hp1 hstat
  have hqf := (stationary_weights hl hm hq hq1 hstat').2
  let ρ := lam / mu
  have hZ (k) : 0 < Z k := normalizer_pos (div_pos hl hm) k
  let C := (m + 1 : ℕ) * lam * Z m / Z (m + 1)
  have hC : 0 < C := div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hl) (hZ m))
    (hZ (m + 1))
  have hscale (i : Fin (m + 1)) : F i = C * q i := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_descFactorial m i)
    simp only [Nat.cast_mul, Nat.cast_sub i.isLt.le] at e
    dsimp only [F, C]; rw [hpf, hqf]
    change (_ - _) * lam * (((m + 1).descFactorial i : ℝ) * ρ ^ i.val / Z (m + 1)) =
      _ * lam * Z m / Z (m + 1) * ((m.descFactorial i : ℝ) * ρ ^ i.val / Z m)
    field_simp [(hZ m).ne', (hZ (m + 1)).ne']
    linear_combination ρ ^ i.val * e
  have hΛ : Λ = C := by dsimp only [Λ]; simp_rw [hscale, ← mul_sum, hq1, mul_one]
  refine ⟨fun i ↦ by rw [hscale, hΛ]; exact mul_div_cancel_left₀ _ hC.ne', hΛ ▸ hC, ?_, ?_, hΛ⟩
  · let g := fun i : Fin (m + 2) ↦ ((m + 1 : ℕ) - (i : ℝ)) * lam * p i
    have he : Λ = ∑ i, g i := by rw [Fin.sum_univ_castSucc]; simp [Λ, F, g]
    rw [he]
    calc (∑ i, g i) = lam * ((m + 1 : ℕ) * (∑ i, p i) - ∑ i, i.val * p i) := by
           rw [mul_sum, ← sum_sub_distrib, mul_sum]
           exact sum_congr rfl fun i _ ↦ by dsimp [g]; ring
         _ = _ := by rw [hp1, mul_one]
  · have hedge (i : Fin (m + 1)) : F i = mu * p i.succ := by
      have h := hdb i.castSucc i.succ
      simpa only [F, finiteSourceRateMatrix_castSucc_succ, finiteSourceRateMatrix_succ_castSucc,
        mul_comm (p _) _] using h
    have hsum := hp1; rw [Fin.sum_univ_succ] at hsum
    dsimp only [Λ]; simp_rw [hedge, ← mul_sum]; congr 1; linarith

end ProbabilityTheory
