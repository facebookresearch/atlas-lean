/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.Typical.AEP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.InformationTheory.GallagerExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

noncomputable section

open Finset Filter Real
open scoped BigOperators Topology
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

namespace InformationTheory

private def varN {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  ∑ i, (p i).toReal * (selfInformationNatsZeroExtension p i - shannonEntropyNats p) ^ 2

-- If y = -log p exceeds L = log D, write z = y-L. Then D p exp z = 1.
-- This lets us sum the bound without needing a positive lower bound on p.
private lemma atom_excess {D p : ℝ} (hD : 1 ≤ D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (-log p) * (-log p - log D) ≤ (log D + 2) / D := by
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hl : 0 ≤ log D := log_nonneg hD
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst p
    simp only [zero_mul]
    positivity
  let y := -log p
  let L := log D
  change p * y * (y - L) ≤ (L + 2) / D
  have hy : 0 ≤ y := neg_nonneg.mpr (log_nonpos hp.le hp1)
  by_cases h : y ≤ L
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hy)
      (sub_nonpos.mpr h)).trans (div_nonneg (by linarith) hd.le)
  let z := y - L
  have hz : 0 ≤ z := (sub_pos.mpr (lt_of_not_ge h)).le
  have hid : D * p * exp z = 1 := by
    dsimp only [z, y, L]
    rw [exp_sub, exp_neg, exp_log hp, exp_log hd]
    field_simp [hp.ne', hd.ne']
  have h₁ : z ≤ exp z := by linarith only [Real.add_one_le_exp z]
  have h₂ : z ^ 2 ≤ 2 * exp z := by
    have hq := Real.pow_div_factorial_le_exp z hz 2
    norm_num [Nat.factorial] at hq
    linarith only [hq]
  have hprod : z * (z + L) ≤ (L + 2) * exp z := by
    nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ hl]
  apply (le_div_iff₀ hd).2
  calc
    p * y * (y - L) * D = (D * p) * (z * (z + L)) := by dsimp [z]; ring
    _ ≤ (D * p) * ((L + 2) * exp z) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg hd.le hp.le)
    _ = (L + 2) * (D * p * exp z) := by ring
    _ = L + 2 := by rw [hid, mul_one]

private lemma var_upper (k : ℕ) (p : PMF (Fin (k + 1))) :
    varN p ≤ log ((k : ℝ) + 1) ^ 2 / 4 + log ((k : ℝ) + 1) + 2 := by
  let D := (k : ℝ) + 1
  let L := log D
  let w := fun i => (p i).toReal
  let X := selfInformationNatsZeroExtension p
  let H := shannonEntropyNats p
  have hd : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd' : D ≠ 0 := (lt_of_lt_of_le zero_lt_one hd).ne'
  have norm : (∑ i, w i) = 1 := sum_toReal_eq_one p
  have mean : (∑ i, w i * X i) = H := (shannonEntropyNats_eq_sum_mul_selfInformation p).symm
  have term (i : Fin (k + 1)) :
      w i * X i * (X i - L) ≤ (L + 2) / D := by
    have hx : X i = -log (w i) := by
      change (if w i = 0 then 0 else -log (w i)) = _
      by_cases h : w i = 0 <;> simp [h]
    have hw : w i ≤ 1 := by
      simpa only [w, ENNReal.toReal_one] using
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i))
    rw [hx]
    exact atom_excess hd ENNReal.toReal_nonneg hw
  have hexcess : (∑ i, w i * X i * (X i - L)) ≤ L + 2 := by
    calc
      _ ≤ ∑ _i : Fin (k + 1), (L + 2) / D := sum_le_sum fun i _ => term i
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        change D * ((L + 2) / D) = L + 2
        field_simp [hd']
  have split : varN p = (∑ i, w i * X i * (X i - L)) + H * (L - H) := by
    calc
      varN p = ∑ i, (w i * X i * (X i - L) + (w i * X i) * (L - 2 * H) +
          w i * H ^ 2) := by
        change (∑ i, w i * (X i - H) ^ 2) = _
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        simp only [sum_add_distrib, ← sum_mul, mean, norm, one_mul]
        ring
  change varN p ≤ L ^ 2 / 4 + L + 2
  rw [split]
  nlinarith only [hexcess, sq_nonneg (H - L / 2)]

private lemma score_reciprocal {α : Type*} (p : PMF α) (i : α) {t : ℝ}
    (ht : 0 < t) (hm : (p i).toReal = 1 / t) :
    selfInformationNatsZeroExtension p i = log t := by
  rw [selfInformationNatsZeroExtension, hm, ite_eq_right (one_div_pos.mpr ht).ne',
    one_div, log_inv, neg_neg]

private lemma half_heavy (k : ℕ) (hk : 0 < k) :
    ∃ p : PMF (Fin (k + 1)), (p 0).toReal = 1 / 2 ∧
      (∀ j : Fin k, (p j.succ).toReal = 1 / (2 * (k : ℝ))) ∧
      shannonEntropyNats p = log 2 + log (k : ℝ) / 2 ∧
      varN p = log (k : ℝ) ^ 2 / 4 := by
  classical
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let w : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
  have hw : ∀ i, 0 ≤ w i := by
    rw [Fin.forall_fin_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    exact ⟨by norm_num, fun _ => by positivity⟩
  have hw1 : (∑ i, w i) = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkR.ne']; ring
  let p := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hw1, ENNReal.ofReal_one])
  have hp (i) : (p i).toReal = w i := ENNReal.toReal_ofReal (hw i)
  have h0 : (p 0).toReal = 1 / 2 := by simpa only [w, Fin.cons_zero] using hp 0
  have hj (j : Fin k) : (p j.succ).toReal = 1 / (2 * (k : ℝ)) := by
    simpa only [w, Fin.cons_succ] using hp j.succ
  have x0 := score_reciprocal p 0 (by norm_num : (0 : ℝ) < 2) h0
  have xj (j : Fin k) :
      selfInformationNatsZeroExtension p j.succ = log 2 + log (k : ℝ) := by
    rw [score_reciprocal p j.succ (mul_pos (by norm_num) hkR) (hj j),
      log_mul (by norm_num) hkR.ne']
  have hm : shannonEntropyNats p = log 2 + log (k : ℝ) / 2 := by
    rw [shannonEntropyNats_eq_sum_mul_selfInformation, Fin.sum_univ_succ]
    simp only [h0, hj, x0, xj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkR.ne']; ring
  refine ⟨p, h0, hj, hm, ?_⟩
  rw [varN, Fin.sum_univ_succ, hm]
  simp only [h0, hj, x0, xj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkR.ne']; ring

/-- **The largest finite-alphabet varentropy has leading coefficient one quarter.**

On $k+1$ symbols, write $V_k(p)$ for the varentropy of a law $p$: the
$p$-weighted variance of its self-information in nats, where zero-mass symbols
contribute nothing. Write $M_k$ for the supremum of $V_k(p)$ over all laws $p$
on these symbols, and $L_k=\log(k+1)$. For every $k\ge1$, the law $p$ with mass
$1/2$ on the first symbol and mass $1/(2k)$ on each of the other $k$ symbols has
entropy $H(p)=\log 2+\log(k)/2$ and varentropy $V_k(p)=\log^2(k)/4$, and
$$\frac{\log^2 k}{4}\le M_k\le \frac{L_k^2}{4}+L_k+2.$$
Moreover $M_k/L_k^2$ tends to $1/4$ as $k\to\infty$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
discussion after Theorem 29.6 and footnote 3, p. 584. The text states the order
of maximal varentropy and gives the half-heavy law for the lower bound. The
finite bounds and leading coefficient here are derived; the entropy-estimation
minimax theorem is not proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem large_alphabet_varentropy :
    let V := fun (k : ℕ) (p : PMF (Fin (k + 1))) =>
      ∑ i, (p i).toReal * (selfInformationNatsZeroExtension p i - shannonEntropyNats p) ^ 2
    let M := fun k => sSup (Set.range (V k))
    let L := fun k : ℕ => log ((k : ℝ) + 1)
    (∀ k : ℕ, 0 < k →
      (∃ p : PMF (Fin (k + 1)), (p 0).toReal = 1 / 2 ∧
        (∀ j : Fin k, (p j.succ).toReal = 1 / (2 * (k : ℝ))) ∧
        shannonEntropyNats p = log 2 + log (k : ℝ) / 2 ∧ V k p = log (k : ℝ) ^ 2 / 4) ∧
      log (k : ℝ) ^ 2 / 4 ≤ M k ∧ M k ≤ L k ^ 2 / 4 + L k + 2) ∧
    Tendsto (fun k => M k / L k ^ 2) atTop (𝓝 (1 / 4)) := by
  intro V M L
  have finiteBounds (k : ℕ) (hk : 0 < k) :
      log (k : ℝ) ^ 2 / 4 ≤ M k ∧ M k ≤ L k ^ 2 / 4 + L k + 2 := by
    have ub : ∀ y ∈ Set.range (V k), y ≤ L k ^ 2 / 4 + L k + 2 := by
      rintro _ ⟨p, rfl⟩
      exact var_upper k p
    obtain ⟨p, _, _, _, hv⟩ := half_heavy k hk
    have hmem : V k p ∈ Set.range (V k) := ⟨p, rfl⟩
    exact ⟨hv ▸ le_csSup ⟨_, ub⟩ hmem, csSup_le ⟨_, hmem⟩ ub⟩
  refine ⟨fun k hk => ⟨half_heavy k hk, finiteBounds k hk⟩, ?_⟩
  have hinf : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop))
  have hi : Tendsto (fun k => (L k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hinf
  have low : Tendsto (fun k => (1 - log 2 * (L k)⁻¹) ^ 2 / 4) atTop (𝓝 (1 / 4)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := log 2)).mul hi)).pow 2).div_const 4
  have up : Tendsto (fun k => 1 / 4 + (L k)⁻¹ + 2 * ((L k)⁻¹) ^ 2)
      atTop (𝓝 (1 / 4)) := by
    simpa using (((tendsto_const_nhds (x := (1 / 4 : ℝ))).add hi).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hi.pow 2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hp : 0 < L k := log_pos (by linarith)
    have h₂ : log 2 ≤ L k := log_le_log (by norm_num) (by linarith)
    have h₃ : L k - log 2 ≤ log (k : ℝ) := by
      have hh : log ((k : ℝ) + 1) ≤ log (2 * (k : ℝ)) :=
        log_le_log (by positivity) (by linarith)
      rw [log_mul (by norm_num) (by linarith : (k : ℝ) ≠ 0)] at hh
      dsimp only [L]
      linarith
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h₂) h₃ 2
    calc
      _ = ((L k - log 2) ^ 2 / 4) / L k ^ 2 := by field_simp [hp.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        ((by linarith only [hsq] : (L k - log 2) ^ 2 / 4 ≤ log (k : ℝ) ^ 2 / 4).trans
          (finiteBounds k hk).1) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hp : 0 < L k := log_pos (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
    calc
      _ ≤ (L k ^ 2 / 4 + L k + 2) / L k ^ 2 :=
        div_le_div_of_nonneg_right (finiteBounds k hk).2 (sq_nonneg _)
      _ = _ := by field_simp [hp.ne']

end InformationTheory
