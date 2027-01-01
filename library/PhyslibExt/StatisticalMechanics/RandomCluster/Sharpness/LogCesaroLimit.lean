/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OSSS.Integration
public import MathlibExt.Probability.OSSS.BetaThresholdBound
public import PhyslibExt.StatisticalMechanics.RandomCluster.WiredDomChain
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Logarithmic Cesàro limits and the mean-field lower bound

Logarithmic Cesàro averages of convergent sequences, their use for the wired box crossing, and the
mean-field lower bound at the threshold derived from limsup estimates.

## i. Overview

`logCesaro u n = (1 / log n) ∑ u i / i` converges to the limit of `u` (`logCesaro_tendsto`), via
`harmonicReal n / log n → 1`. For the threshold set of a monotone family of sums, the limsup
estimates give the mean-field lower bounds `meanField_lower_of_threshold_rate` and
`meanField_lower_at_threshold`. These real-analysis lemmas are conditional on their monotonicity and
limit hypotheses. `wiredBox_logCesaro_tendsto` is unconditional.

## ii. Key results

- `logCesaro_tendsto`: logarithmic Cesàro averages preserve limits.
- `meanField_lower_at_threshold`: mean-field lower bound above the threshold.

## iii. Table of contents

- A. Harmonic numbers and logarithmic Cesàro averages
- B. Thresholds and mean-field bounds

## iv. References

* H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster and Potts
  models via decision trees*, Ann. of Math. 189 (2019).
-/

@[expose] public section

open scoped BigOperators
open Filter Topology Real Finset


namespace StatMech
namespace OSSS
namespace LogCesaroLimit

open BetaThresholdBound

/-! ## A. Harmonic numbers and logarithmic Cesàro averages -/

/-- The harmonic number `∑_{i=1}^{n} 1 / i` as a real number. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (n + 1), 1 / (i : ℝ)

lemma harmonicReal_eq (n : ℕ) : harmonicReal n = (harmonic n : ℝ) := by
  rw [harmonicReal, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  · intro i _
    rw [one_div]

/-- If `a n - log n` converges to a finite limit, then `a n / log n → 1`. -/
private lemma tendsto_div_log_one_of_sub_log {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => a n - Real.log (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ => a n / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hne : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≠ 0 := hlog.eventually_ne_atTop 0
  have hlo : (fun n : ℕ => a n - Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) :=
    Asymptotics.isLittleO_of_tendsto' (hne.mono fun _ hn h0 => absurd h0 hn)
      (h.div_atTop hlog)
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hlo.isEquivalent

lemma harmonicReal_div_log_tendsto_one :
    Tendsto (fun n => harmonicReal n / Real.log (n : ℝ)) atTop (nhds 1) :=
  tendsto_div_log_one_of_sub_log (c := Real.eulerMascheroniConstant)
    (by simpa only [harmonicReal_eq] using tendsto_harmonic_sub_log)

/-- The logarithmic Cesàro average `(1 / log n) ∑_{i=1}^{n} u i / i`. -/
noncomputable def logCesaro (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.log (n : ℝ)) * ∑ i ∈ Finset.Ico 1 (n + 1), u i / (i : ℝ)

private lemma weighted_error_tendsto_zero {u : ℕ → ℝ}
    (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n => logCesaro u n) atTop (nhds 0) := by
  have hshift := (Asymptotics.isLittleO_one_iff ℝ).2 ((tendsto_add_atTop_iff_nat 1).2 hu)
  have hterm : (fun i : ℕ => u (i + 1) / ((i : ℝ) + 1)) =o[atTop]
      (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
    simpa only [div_eq_mul_inv] using hshift.mul_isBigO
      (Asymptotics.isBigO_refl (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop)
  have hsum : (fun n => ∑ i ∈ Ico 1 (n + 1), u i / (i : ℝ)) =o[atTop]
      (fun n => harmonicReal n) := by
    simpa only [harmonicReal, sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm 1,
      Nat.cast_add, Nat.cast_one] using
      hterm.sum_range (fun i => by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hlog : Asymptotics.IsEquivalent atTop harmonicReal (fun n => Real.log (n : ℝ)) :=
    Asymptotics.isEquivalent_of_tendsto_one harmonicReal_div_log_tendsto_one
  simpa only [logCesaro, div_eq_inv_mul, mul_one] using
    (hsum.trans_isEquivalent hlog).tendsto_div_nhds_zero

/-- Logarithmic Cesàro averages preserve limits. -/
lemma logCesaro_tendsto {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (nhds l)) :
    Tendsto (fun n => logCesaro u n) atTop (nhds l) := by
  have herr : Tendsto (fun n => u n - l) atTop (nhds 0) := by
    simpa using hu.sub_const l
  have hzero := weighted_error_tendsto_zero herr
  have hnorm : Tendsto (fun n => l * (harmonicReal n / Real.log (n : ℝ))) atTop (nhds l) := by
    simpa using harmonicReal_div_log_tendsto_one.const_mul l
  have hdecomp : ∀ᶠ n in atTop,
      logCesaro u n = logCesaro (fun i => u i - l) n +
        l * (harmonicReal n / Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    unfold logCesaro harmonicReal
    have hsum :
        (∑ i ∈ Finset.Ico 1 (n + 1), u i / (i : ℝ)) =
          (∑ i ∈ Finset.Ico 1 (n + 1), (u i - l) / (i : ℝ)) +
            l * ∑ i ∈ Finset.Ico 1 (n + 1), 1 / (i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi0 : (i : ℝ) ≠ 0 := by
        simp only [Finset.mem_Ico] at hi
        exact_mod_cast (show i ≠ 0 by omega)
      field_simp
      ring
    rw [hsum]
    field_simp
  have hadd : Tendsto
      (fun n => logCesaro (fun i => u i - l) n + l * (harmonicReal n / Real.log (n : ℝ)))
      atTop (nhds l) := by
    simpa using hzero.add hnorm
  exact hadd.congr' (hdecomp.mono fun _ h => h.symm)

lemma meanLogTerm_tendsto {fseq : ℕ → ℝ → ℝ} {x l : ℝ}
    (h : Tendsto (fun n => fseq n x) atTop (nhds l)) :
    Tendsto (fun n => Integration.meanLogTerm fseq n x) atTop (nhds l) := by
  simpa only [Integration.meanLogTerm, logCesaro] using logCesaro_tendsto h

lemma logRatio_partialSum_tendsto_one {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (nhds l)) (hl : 0 < l) :
    Tendsto
      (BetaThresholdBound.logRatio
        (fun n => ∑ k ∈ Finset.range n, u k))
      atTop (nhds 1) := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, u k
  let avg : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * S n
  have havg : Tendsto avg atTop (nhds l) := by
    simpa [avg, S] using hu.cesaro
  have hlogavg : Tendsto (fun n => Real.log (avg n)) atTop
      (nhds (Real.log l)) := havg.log hl.ne'
  have havgPos : ∀ᶠ n in atTop, 0 < avg n :=
    havg.eventually (Ioi_mem_nhds hl)
  have hsub : Tendsto (fun n : ℕ => Real.log (S n) - Real.log (n : ℝ)) atTop
      (nhds (Real.log l)) := by
    refine hlogavg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, havgPos] with n hn havgn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hS : S n = (n : ℝ) * avg n := by
      unfold avg
      field_simp
    rw [hS, Real.log_mul hn0 havgn.ne']
    ring
  exact tendsto_div_log_one_of_sub_log hsub

lemma wiredBox_logCesaro_tendsto {d : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto
      (fun n => logCesaro
        (fun k => IsingFK.boxBoundaryConnProfile d hp hp1 (by norm_num : (0 : ℝ) < 2) k) n)
      atTop (nhds (FK.fkTheta d hp hp1 (by norm_num : (0 : ℝ) < 2) (q := 2))) :=
  logCesaro_tendsto (FK.boxBoundaryConnProfile_tendsto hp hp1)

/-! ## B. Thresholds and mean-field bounds -/

lemma thresholdSet_upward {Sgf : ℝ → ℕ → ℝ}
    (hmono : ∀ {a b : ℝ}, a ≤ b → ∀ n, Sgf a n ≤ Sgf b n)
    (hpos : ∀ b n, 2 ≤ n → 0 < Sgf b n)
    (hcob : ∀ b, IsCoboundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    (hbdd : ∀ b, IsBoundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ thresholdSet Sgf) :
    b ∈ thresholdSet Sgf := by
  have hev : ∀ᶠ n : ℕ in atTop, logRatio (Sgf a) n ≤ logRatio (Sgf b) n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold logRatio
    exact (div_le_div_iff_of_pos_right hlogn).2
      (Real.log_le_log (hpos a n hn) (hmono hab n))
  exact ha.trans (limsup_le_limsup hev (hcob a) (hbdd b))

lemma one_le_limsup_of_beta1_lt {Sgf : ℝ → ℕ → ℝ}
    (hne : (thresholdSet Sgf).Nonempty)
    (hmono : ∀ {a b : ℝ}, a ≤ b → ∀ n, Sgf a n ≤ Sgf b n)
    (hpos : ∀ b n, 2 ≤ n → 0 < Sgf b n)
    (hcob : ∀ b, IsCoboundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    (hbdd : ∀ b, IsBoundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    {b : ℝ} (hb : beta1 Sgf < b) :
    1 ≤ limsup (logRatio (Sgf b)) atTop := by
  unfold beta1 at hb
  obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt hne hb
  exact thresholdSet_upward hmono hpos hcob hbdd hab.le ha

lemma thresholdRate_limit_data {Sgf : ℝ → ℕ → ℝ}
    (hne : (thresholdSet Sgf).Nonempty)
    (hmono : ∀ {a b : ℝ}, a ≤ b → ∀ n, Sgf a n ≤ Sgf b n)
    (hpos : ∀ b n, 2 ≤ n → 0 < Sgf b n)
    (hcob : ∀ b, IsCoboundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    (hbdd : ∀ b, IsBoundedUnder (· ≤ ·) atTop (logRatio (Sgf b)))
    {b : ℝ} (hb : beta1 Sgf < b) :
    ∃ (mseq : ℕ → ℝ) (m : ℝ), Tendsto mseq atTop (nhds m) ∧ 1 ≤ m := by
  let m := limsup (logRatio (Sgf b)) atTop
  exact ⟨fun _ => m, m, tendsto_const_nhds, one_le_limsup_of_beta1_lt hne hmono hpos hcob hbdd hb⟩

lemma meanField_lower_of_limsup {T : ℕ → ℝ → ℝ} {rate error : ℕ → ℝ}
    {β' β fβ fβ' : ℝ} (hββ : β' ≤ β)
    (hTβ : Tendsto (fun n => T n β) atTop (nhds fβ))
    (hTβ' : Tendsto (fun n => T n β') atTop (nhds fβ'))
    (herror : Tendsto error atTop (nhds 0))
    (hcob : IsCoboundedUnder (· ≤ ·) atTop rate)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop rate)
    (hm1 : 1 ≤ limsup rate atTop)
    (hbound : ∀ᶠ n in atTop,
      (β - β') * (rate n + error n) ≤ T n β - T n β') :
    β - β' ≤ fβ - fβ' := by
  obtain ⟨s, hsrate, hs⟩ := exists_seq_tendsto_limsup hcob hbdd
  have hmseq : Tendsto (fun j => rate (s j) + error (s j)) atTop
      (nhds (limsup rate atTop)) := by
    simpa using hsrate.add (herror.comp hs)
  exact Integration.meanField_lower
    (fun j x => T (s j) x) (fun j => rate (s j) + error (s j))
    β' β fβ fβ' (limsup rate atTop) hββ hm1
    (hTβ.comp hs) (hTβ'.comp hs) hmseq (hs.eventually hbound)

lemma meanField_lower_of_threshold_rate
    (fseq fpseq : ℕ → ℝ → ℝ) (Sig : ℕ → ℝ → ℝ)
    (β' β fβ fβ' C : ℝ) (hββ : β' ≤ β)
    (hf : ∀ i x, x ∈ Set.Icc β' β →
      HasDerivAt (fun x => fseq i x) (fpseq i x) x)
    (hSrec : ∀ i x, Sig (i + 1) x = Sig i x + fseq i x)
    (hfnn : ∀ i x, 1 ≤ i → x ∈ Set.Icc β' β → 0 ≤ fseq i x)
    (hSpos : ∀ i x, 1 ≤ i → x ∈ Set.Icc β' β → 0 < Sig i x)
    (hdiff : ∀ i : ℕ, ∀ x, 1 ≤ i → x ∈ Set.Icc β' β →
      ((i : ℝ) / Sig i x) * fseq i x ≤ fpseq i x)
    (hSmono : ∀ n x, 1 ≤ n → x ∈ Set.Icc β' β → Sig n β' ≤ Sig (n + 1) x)
    (hS1le : ∀ x ∈ Set.Icc β' β, Sig 1 x ≤ C)
    (hTβ : Tendsto (fun n => Integration.meanLogTerm fseq n β) atTop (nhds fβ))
    (hTβ' : Tendsto (fun n => Integration.meanLogTerm fseq n β') atTop (nhds fβ'))
    (hcob : IsCoboundedUnder (· ≤ ·) atTop (logRatio (fun n => Sig n β')))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (logRatio (fun n => Sig n β')))
    (hm1 : 1 ≤ limsup (logRatio (fun n => Sig n β')) atTop) :
    β - β' ≤ fβ - fβ' := by
  let err : ℕ → ℝ := fun n => -Real.log C / Real.log (n : ℝ)
  have herr : Tendsto err atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [err] using (tendsto_const_nhds.div_atTop hlog :
      Tendsto (fun n : ℕ => -Real.log C / Real.log (n : ℝ)) atTop (nhds 0))
  apply meanField_lower_of_limsup hββ hTβ hTβ' herr hcob hbdd hm1
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply Integration.integrated_meanField fseq fpseq Sig n β' β
    (logRatio (fun n => Sig n β') n + err n) hββ hlogn hf hSrec hfnn hSpos hdiff
  intro x hx
  have hSn : 0 < Sig n β' := hSpos n β' hn1 ⟨le_rfl, hββ⟩
  have hSnext : 0 < Sig (n + 1) x := hSpos (n + 1) x (by omega) hx
  have hS1 : 0 < Sig 1 x := hSpos 1 x le_rfl hx
  have hlogLeft : Real.log (Sig n β') ≤ Real.log (Sig (n + 1) x) :=
    Real.log_le_log hSn (hSmono n x hn1 hx)
  have hlogRight : Real.log (Sig 1 x) ≤ Real.log C :=
    Real.log_le_log hS1 (hS1le x hx)
  unfold logRatio err
  calc
    Real.log ((fun n => Sig n β') n) / Real.log (n : ℝ) +
        -Real.log C / Real.log (n : ℝ)
        = (Real.log (Sig n β') - Real.log C) / Real.log (n : ℝ) := by ring
    _ ≤ (Real.log (Sig (n + 1) x) - Real.log (Sig 1 x)) / Real.log (n : ℝ) :=
      (div_le_div_iff_of_pos_right hlogn).2 (by linarith)

lemma meanField_lower_at_threshold {f : ℝ → ℝ} {β₁ β : ℝ} (hβ : β₁ < β)
    (hfnn : ∀ β', β₁ < β' → β' < β → 0 ≤ f β')
    (hinterior : ∀ β', β₁ < β' → β' < β →
      β - β' ≤ f β - f β') :
    β - β₁ ≤ f β := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min ε (β - β₁) / 2
  have hgap : 0 < β - β₁ := sub_pos.mpr hβ
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδε : δ ≤ ε := by
    dsimp [δ]
    have := min_le_left ε (β - β₁)
    linarith
  have hδgap : δ < β - β₁ := by
    dsimp [δ]
    have := min_le_right ε (β - β₁)
    linarith
  let β' := β₁ + δ
  have hβ'1 : β₁ < β' := by dsimp [β']; linarith
  have hβ'2 : β' < β := by dsimp [β']; linarith
  have hb := hinterior β' hβ'1 hβ'2
  have hf' := hfnn β' hβ'1 hβ'2
  dsimp [β'] at hb hf' ⊢
  linarith

end LogCesaroLimit
end OSSS
end StatMech
