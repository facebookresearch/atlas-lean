/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the harmonic row means

For a conductor $uv$ with two distinct prime factors, summing over a whole number of periods
produces the difference $H_{uvn}-H_{vn}-H_{un}+H_n$. Both the logarithms and the constant
terms in its asymptotic expansion cancel.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Real
open scoped Topology

private noncomputable def multipleTerm (l i : ℕ) : ℝ := if l ∣ i + 1 then l / ((i : ℝ) + 1) else 0

private theorem sum_multipleTerm (l n : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (l * n), multipleTerm l i = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, harmonic_succ, Rat.cast_add]
    congr 1
    rw [Finset.sum_eq_single (l - 1)]
    · have he : l * n + (l - 1) + 1 = l * (n + 1) := by rw [Nat.mul_succ]; omega
      have hdiv : l ∣ l * n + (l - 1) + 1 := he ▸ dvd_mul_right l (n + 1)
      have hreal : ((l * n + (l - 1) : ℕ) : ℝ) + 1 = (l : ℝ) * (n + 1) := by exact_mod_cast he
      simp only [multipleTerm, hdiv, ↓reduceIte, hreal, Rat.cast_inv, Nat.cast_add_one]
      field_simp
      push_cast
      rfl
    · intro i hi hne
      have hi' := Finset.mem_range.mp hi
      have hn : ¬l ∣ l * n + i + 1 := by
        rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_right l n)]
        intro h
        have hle := Nat.le_of_dvd (Nat.succ_pos i) h
        omega
      simp only [multipleTerm, hn, ↓reduceIte]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

private theorem scale_tendsto (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a * n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n ha) tendsto_id

private theorem harmonic_scaled (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (harmonic (a * n) : ℝ) - log n)
      atTop (𝓝 (eulerMascheroniConstant + log a)) := by
  have h := (tendsto_harmonic_sub_log.comp (scale_tendsto a ha)).add_const (log (a : ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

/-- **Harmonic cancellation at a product modulus.** For positive integers $u,v$, let
$A(y)=1-u[u\mid y]-v[v\mid y]+uv[uv\mid y]$, where brackets are indicators. The partial sums
$\sum_{y=1}^{uvn}A(y)/y$ tend to zero as $n\to\infty$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.25)–(17.28))][openmaths2026classnumbersi]. -/
public theorem harmonic_zero_mode (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (u * v * n),
      ((1 : ℝ) - (if u ∣ i + 1 then (u : ℝ) else 0) - (if v ∣ i + 1 then (v : ℝ) else 0) +
        (if u * v ∣ i + 1 then (u * v : ℝ) else 0)) / (i + 1)) atTop (𝓝 0) := by
  have hp := Nat.mul_pos hu hv
  have hc := (((harmonic_scaled (u * v) hp).sub (harmonic_scaled v hv)).sub
    (harmonic_scaled u hu)).add tendsto_harmonic_sub_log
  convert hc using 1
  · funext n
    have he (i : ℕ) : ((1 : ℝ) - (if u ∣ i + 1 then (u : ℝ) else 0) -
        (if v ∣ i + 1 then (v : ℝ) else 0) + (if u * v ∣ i + 1 then (u * v : ℝ) else 0)) /
        (i + 1) = multipleTerm 1 i - multipleTerm u i - multipleTerm v i +
          multipleTerm (u * v) i := by
      simp only [multipleTerm, one_dvd, ↓reduceIte, Nat.cast_one, Nat.cast_mul]
      split_ifs <;> ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      show (∑ i ∈ Finset.range (u * v * n), multipleTerm 1 i) = (harmonic (u * v * n) : ℝ) by
        simpa using sum_multipleTerm 1 (u * v * n) (by decide),
      show (∑ i ∈ Finset.range (u * v * n), multipleTerm u i) = (harmonic (v * n) : ℝ) by
        simpa [Nat.mul_assoc] using sum_multipleTerm u (v * n) hu,
      show (∑ i ∈ Finset.range (u * v * n), multipleTerm v i) = (harmonic (u * n) : ℝ) by
        simpa [Nat.mul_left_comm, Nat.mul_assoc] using sum_multipleTerm v (u * n) hv,
      sum_multipleTerm (u * v) n hp]
    ring
  · rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    congr 1
    ring

end MetaMathlibExt.StarkHeegner
