/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Calculus.Deriv.Slope

namespace InformationTheory

open Real Set Filter
open scoped Topology

/-- **Rare pulses separate the two orientations of a binary Z channel.**
Let $h$ be the binary entropy in natural logarithms and fix $0<d<1$. For real $t$ put
$E(t)=h((1-d)t)-t\,h(d)$ and $I(t)=h(d+(1-d)t)-(1-t)\,h(d)$. Then $E(t)/t$ tends to $+\infty$
as $t$ decreases to $0$, $I(t)/t$ tends to $-\log d$ as $t$ decreases to $0$, and $-\log d$ is
the least upper bound of the values $I(t)/t$ for $0<t\le1$. These expressions are the closed
forms of the input-output mutual information, per unit expected cost, of the Z channel that
erases each one with probability $d$ (for $E$), resp. turns each zero into a one with
probability $d$ (for $I$), with input one sent with probability $t$ at cost one and zero at
cost zero; this identification is not proved here.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.21, p. 466, asks for unbounded or $\log_2(1/d)$ bits
per orange under deletion or false insertion. The limits and the least upper bound of the two
closed forms, in nats, are proved here; their identification with mutual information and a
block coding theorem are not.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sparse_z_channel_cost (d : ℝ) (hd : d ∈ Ioo 0 1) :
    let erase := fun t => binEntropy ((1 - d) * t)-t * binEntropy d
    let insert := fun t => binEntropy (d + (1 - d) * t)-(1 - t) * binEntropy d
    Tendsto (fun t => erase t / t) (𝓝[>] 0) atTop ∧
      Tendsto (fun t => insert t / t) (𝓝[>] 0) (𝓝 (-log d)) ∧
      IsLUB ((fun t => insert t / t) '' Ioc (0:ℝ) 1) (-log d) := by
  intro erase ins
  let a := 1 - d
  have ap : 0 < a := sub_pos.mpr hd.2
  have al : a < 1 := by dsimp [a]; linarith [hd.1]
  have hb := hasDerivAt_binEntropy hd.1.ne' hd.2.ne
  have dv : HasDerivAt ins (-log d) 0 := by
    have path : HasDerivAt (fun t : ℝ => d + a * t) a 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul a).const_add d)
    have outer : HasDerivAt binEntropy (log (1 - d)-log d) (d + a * 0) := by simpa using hb
    have h := (outer.comp 0 path).sub (((hasDerivAt_id 0).const_sub 1).mul_const (binEntropy d))
    change HasDerivAt _ _ _ at h
    change HasDerivAt ins _ _ at h
    convert h using 1
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog_def]; dsimp [a]; ring
  have at0 : ins 0 = 0 := by simp [ins]
  have lim : Tendsto (fun t => ins t / t) (𝓝[>] 0) (𝓝 (-log d)) := by
    simpa [at0, div_eq_inv_mul] using dv.tendsto_slope_zero_right
  have tangent (u : ℝ) (h : u ∈ Icc 0 1) :
      binEntropy u ≤ binEntropy d + (log (1 - d)-log d) * (u - d) := by
    rcases lt_trichotomy u d with h'|rfl|h'
    · have g := strictConcave_binEntropy.lt_slope_of_hasDerivAt h ⟨hd.1.le, hd.2.le⟩ h' hb
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h')] at g; nlinarith
    · simp
    · have g := strictConcave_binEntropy.slope_lt_of_hasDerivAt ⟨hd.1.le, hd.2.le⟩ h h' hb
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h')] at g; nlinarith
  have ub (t : ℝ) (ht : t ∈ Ioc 0 1) : ins t / t ≤ -log d := by
    apply (div_le_iff₀ ht.1).mpr
    have arg : d + a * t ∈ Icc 0 1 := ⟨add_nonneg hd.1.le (mul_nonneg ap.le ht.1.le), by
      have h := mul_le_mul_of_nonneg_left ht.2 ap.le; dsimp [a] at * ; linarith⟩
    have bound := tangent (d + a * t) arg
    have slope : binEntropy d + (log (1 - d)-log d) * a = -log d := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; dsimp [negMulLog, a]; ring
    change binEntropy (d + a * t)-(1 - t) * binEntropy d ≤ _
    nlinarith [congrArg (fun z => t * z) slope]
  have small_mem : Iio (1 : ℝ) ∈ 𝓝[>] 0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  refine ⟨?_, lim, ⟨?_, ?_⟩⟩
  · have lg : Tendsto (fun t : ℝ => a * (-log t)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop ap (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)
    have low : Tendsto (fun t : ℝ => a * (-log t)-(a * log a + binEntropy d)) (𝓝[>] 0) atTop :=
      by simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-(a * log a + binEntropy d)) lg
    apply tendsto_atTop_mono' _ _ low
    filter_upwards [self_mem_nhdsWithin, small_mem] with t ht small
    have tp : 0 < t := ht
    have atp := mul_pos ap tp
    have at1 : a * t ≤ 1 := by
      nlinarith [mul_nonneg ap.le (sub_nonneg.mpr (show t < 1 from small).le)]
    have extra := negMulLog_nonneg (sub_nonneg.mpr at1) (by linarith : 1 - a * t ≤ 1)
    dsimp only [erase]; change _ ≤ (binEntropy (a * t)-_) / t
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub (a * t)]
    change _ ≤ (-(a * t) * log (a * t) + negMulLog (1 - a * t)-t * binEntropy d) / t
    rw [log_mul ap.ne' tp.ne']
    apply (le_div_iff₀ tp).mpr; nlinarith
  · rintro _ ⟨t, ht, rfl⟩; exact ub t ht
  · intro y hy; apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, small_mem] with t ht small
    exact hy ⟨t, ⟨ht, (show t < 1 from small).le⟩, rfl⟩

end InformationTheory
