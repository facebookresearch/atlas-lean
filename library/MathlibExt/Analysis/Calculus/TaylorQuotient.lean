/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Taylor quotients and vanishing derivatives

For a real function $f$ of class $C^{n+1}$ on a closed interval and an interior point $c$,
the criterion for $f(x)/(x-c)^{n+1}$ to have a finite limit as $x\to c$ is posed as an exercise
in Jiří Lebl, *Basic Analysis I*, v6.3, §4.3, Exercise 4.3.6, p. 174. The exact Taylor-coefficient
value and the absolute blow-up alternative are derived here.
-/

public section

open Filter Set Topology

namespace RealAnalysis

/-- **Value of a finite Taylor quotient.** Let $m\ge 0$ and let $f$ be a real function of class
$C^m$ at $c$, that is, on some neighbourhood of $c$. Suppose $f^{(j)}(c)=0$ for $0\le j<m$,
where $f^{(0)}=f$. Then $f(x)/(x-c)^m$ tends to $f^{(m)}(c)/m!$ as $x\to c$ through $x\ne c$.
The setting of the source, $f$ of class $C^m$ on $[a,b]$ with $a<c<b$, is a special case.

Source: the finite-limit criterion for a positive exponent is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §4.3, Exercise 4.3.6, p. 174. The exact Taylor-coefficient value and
the case $m=0$ are derived here. -/
theorem tendsto_taylorQuotient_of_vanishing {c : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ m f c)
    (hv : ∀ j < m, iteratedDeriv j f c = 0) :
    Tendsto (fun x => f x / (x - c) ^ m) (𝓝[≠] c) (𝓝 (iteratedDeriv m f c / m.factorial)) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨a, b, hc, hsub⟩ : ∃ a b, c ∈ Ioo a b ∧ Icc a b ⊆ u := by
    refine ⟨c - ε / 2, c + ε / 2, ⟨by linarith, by linarith⟩, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  replace hf : ContDiffOn ℝ m f (Icc a b) := hfu.mono hsub
  have hmem := Icc_mem_nhds hc.1 hc.2
  have hcc := Ioo_subset_Icc_self hc
  have hD (j : ℕ) (hj : j ≤ m) : iteratedDerivWithin j f (Icc a b) c = iteratedDeriv j f c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hc.1.trans hc.2))
      ((hf.contDiffAt hmem).of_le (by exact_mod_cast hj)) hcc
  have hp (x : ℝ) : taylorWithinEval f m (Icc a b) c x =
      ((x - c) ^ m) * (iteratedDeriv m f c / m.factorial) := by
    rw [taylor_within_apply, Finset.sum_eq_single m]
    · rw [hD m le_rfl, smul_eq_mul]; ring
    · intro j hj hjm
      have hlt : j < m := by have := Finset.mem_range.mp hj; omega
      simp [hD j hlt.le, hv j hlt]
    · simp
  have h := Real.taylor_tendsto (convex_Icc a b) hcc hf
  rw [nhdsWithin_eq_nhds.mpr hmem] at h
  have h' := (h.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))).add_const
    (iteratedDeriv m f c / m.factorial)
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (notMem_singleton_iff.mp hx)
  rw [hp]
  field_simp
  ring
/-- **Blow-up before a finite Taylor quotient can occur.** Let $m\ge 0$ and let $f$ be real and
of class $C^{m-1}$ at $c$, that is, on some neighbourhood of $c$. If $f^{(j)}(c)\ne 0$ for some
$0\le j<m$, counting $f$ as its zeroth derivative, then $|f(x)/(x-c)^m|$ tends to infinity as
$x\to c$, $x\ne c$. Only the order $j$ of the first non-vanishing derivative is used. The setting
of the source, $f$ of class $C^m$ on $[a,b]$ with $a<c<b$, is a special case.

Source: the finite-limit criterion for a positive exponent is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §4.3, Exercise 4.3.6, p. 174. Divergence in absolute value when a
lower derivative does not vanish is proved here. -/
theorem tendsto_abs_taylorQuotient_atTop {c : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ (m - 1 : ℕ) f c)
    (hne : ∃ j < m, iteratedDeriv j f c ≠ 0) :
    Tendsto (fun x => |f x / (x - c) ^ m|) (𝓝[≠] c) atTop := by
  classical
  let j := Nat.find hne
  obtain ⟨hjm, hnon⟩ := Nat.find_spec hne
  have hv {k : ℕ} (hk : k < j) : iteratedDeriv k f c = 0 := by
    by_contra h
    exact Nat.find_min hne hk ⟨lt_trans hk hjm, h⟩
  have hreg : ContDiffAt ℝ j f c := hf.of_le (by exact_mod_cast (by omega : j ≤ m - 1))
  have hquot := tendsto_taylorQuotient_of_vanishing hreg (fun _ hk => hv hk)
  have hpos : 0 < |iteratedDeriv j f c / j.factorial| :=
    abs_pos.mpr (div_ne_zero hnon (by positivity))
  have hexp : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hjm
  have hpow := (tendsto_pow_atTop (α := ℝ) hexp).comp
    (tendsto_norm_sub_self_nhdsNE c).inv_tendsto_nhdsGT_zero
  apply (hquot.abs.pos_mul_atTop hpos hpow).congr'
  filter_upwards with x
  have hn : m = j + (m - j) := by omega
  change |f x / (x - c) ^ j| * (‖x - c‖⁻¹) ^ (m - j) = |f x / (x - c) ^ m|
  conv_rhs => rw [hn, pow_add]
  simp [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_inv, mul_assoc, mul_comm]

/-- **Vanishing derivatives characterize existence of the Taylor quotient limit.** Suppose a
real function $f$ is $C^{n+1}$ at $c$, that is, on some neighbourhood of $c$. Its derivatives at
$c$ of orders $0$ through $n$ are all zero (order zero means $f(c)$) if and only if
$f(x)/(x-c)^{n+1}$ has a finite limit as $x\to c$ through $x\ne c$. The setting of the source,
$f$ of class $C^{n+1}$ on $[a,b]$ with $a<c<b$, is a special case.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §4.3, Exercise 4.3.6,
p. 174, <https://www.jirka.org/ra/>. -/
theorem vanishing_iff_exists_tendsto_taylorQuotient {c : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f c) :
    (∀ j ≤ n, iteratedDeriv j f c = 0) ↔
      ∃ L : ℝ, Tendsto (fun x => f x / (x - c) ^ (n + 1)) (𝓝[≠] c) (𝓝 L) := by
  constructor
  · intro hv
    exact ⟨_, tendsto_taylorQuotient_of_vanishing hf (fun j hj => hv j (by omega))⟩
  · rintro ⟨L, hL⟩ j hj
    by_contra h
    have hf' : ContDiffAt ℝ ((n + 1) - 1 : ℕ) f c := by
      simpa using hf.of_le (by norm_cast; omega)
    exact not_tendsto_atTop_of_tendsto_nhds hL.abs
      (tendsto_abs_taylorQuotient_atTop hf' ⟨j, by omega, h⟩)

end RealAnalysis
