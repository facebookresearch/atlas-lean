/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hausdorff dimension of the Mandelbrot boundary (Shishikura)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Dynamics.MandelbrotBoundary` —
mandelbrot_boundary_dimh (manifest `manifests/problems/mandelbrot_boundary_dimh.toml`, rev 1,
submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Dynamics.MandelbrotBoundaryWanted` namespace.
Mathematical
statements are unchanged. Source: M. Shishikura, The Hausdorff dimension of the boundary of the
Mandelbrot set and Julia sets, Ann. of Math. 147 (1998). Listed as §260 in O. Knill, Some
Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §260.
The present module also holds the definitions `Tc` and `Mandelbrot` and the statement
`mandelbrot_boundary_dimh`, moved here from the wanted library with their statements and
documentation unchanged, and supplies the proof.
-/
module

public import Mathlib

import MathlibExt.Analysis.Complex.Hurwitz
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Hausdorff dimension of the Mandelbrot boundary (Shishikura)

This file proves that the topological boundary of the Mandelbrot set has Hausdorff dimension `2`.

## Main definitions

* `MathlibExt.Dynamics.MandelbrotBoundaryWanted.Dynamics.MandelbrotBoundary.Tc`: the quadratic
  family `z ↦ z ^ 2 + c`.
* `MathlibExt.Dynamics.MandelbrotBoundaryWanted.Dynamics.MandelbrotBoundary.Mandelbrot`: the set of
  parameters `c` for which the orbit of `0` under this map is bounded.

## Main results

`MathlibExt.Dynamics.MandelbrotBoundaryWanted.Dynamics.MandelbrotBoundary.mandelbrot_boundary_dimh`
says that the frontier of the Mandelbrot set has Hausdorff dimension `2`.

## Proof outline

The upper bound is the dimension of the plane. For the lower bound, let `0 < t < 2`. The proof works
with the family `z ↦ l * z + z ^ 2`, which is conjugate to `z ^ 2 + c` for `c = l / 2 - l ^ 2 / 4`,
and shows that the boundary has dimension at least `t`.

1. Choose `q = 2 ^ k - 1` with `2 < (q + 1) * (2 - t)` and a primitive `q`-th root of unity `l₀`.
   Reduction modulo a prime above two shows that the `q`-th iterate for `l₀` is
   `z + A * z ^ (q + 1)` up to higher order terms, with `A ≠ 0`. In the coordinate
   `W = -1 / (q * A * z ^ q)` it is close to the translation by one, and the critical orbit
   converges to the origin.
2. For `l₀` there are a point `y ≠ 0` near the origin whose orbit lands at the origin, and a point
   `zs` of the filled Julia set that is joined to infinity by a ray outside the filled Julia set and
   avoids the critical orbit, the forward orbit of `y`, and the backward orbit of `y` under the
   local inverse fixing the origin.
3. Arbitrarily close to `l₀` there are parameters `l` whose critical orbit passes near the origin,
   meets the backward orbit of the continuation `Y(l)` (with `Y(l₀) = y`) and lands at the origin,
   staying close to the orbits in step 2.
   They come from the minimum modulus principle and uniform estimates in the coordinate `W`; no
   Fatou coordinates are constructed.
4. For such `l` the origin is a repelling fixed point, and the filled Julia set has no interior and
   zero area.
5. For such `l`, Koebe distortion along chains of discs that avoid the critical orbit gives, for
   every escaping point `x` with `‖x‖ < d`, an inverse branch of an iterate that maps a fixed disc
   around the origin close to `x`, at a scale at most a constant times `d ^ (q + 1)`.
6. Counting area yields finitely many of these branches, `M` of them, of comparable scale `r`, with
   separated images and `1 ≤ M * r ^ t` up to normalization of `r`. They form an iterated function
   system.
7. The branches persist for nearby parameters. Solving for the parameters whose critical orbit lands
   on the limit set gives boundary points of the Mandelbrot set coded by sequences of `M` symbols.
   Reading the code as digits in base `M` is a Hölder function of exponent `t` on these points, and
   its image contains `[0, 1)`.

## Implementation notes

The definitions and the statement keep their original full names, so the namespace reads
`MandelbrotBoundaryWanted` and repeats `Dynamics`; the `dupNamespace` linter is turned off for these
three declarations only. All other declarations are private.

## References

* M. Shishikura, The Hausdorff dimension of the boundary of the Mandelbrot set and Julia sets, Ann.
  of Math. 147 (1998).
* O. Knill, Some Fundamental Theorems in Mathematics, §260
  (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
* Problem `mandelbrot_boundary_dimh` of the lean-eval benchmark (leanprover/lean-eval), from which
  the definitions and the statement are taken.
-/

namespace MathlibExt.Dynamics.MandelbrotBoundaryWanted
namespace Dynamics.MandelbrotBoundary

@[expose] public section

open Function MeasureTheory

set_option linter.dupNamespace false in
/-- **Quadratic family.** For each complex number $c$, the map $T_c : \mathbb{C} \to \mathbb{C}$ is
given by $T_c(z) = z^2 + c$. -/
def Tc (c : ℂ) (z : ℂ) : ℂ :=
  z ^ 2 + c

set_option linter.dupNamespace false in
/-- **Mandelbrot set.** The Mandelbrot set is the set $M$ of complex numbers $c$ for which the orbit
of $0$ under the quadratic map $T_c(z) = z^2 + c$ is bounded: there is a real number $R$ with
$|T_c^n(0)| \le R$ for every $n \in \mathbb{N}$, where $T_c^n$ is the $n$-th iterate of $T_c$ and
$T_c^0$ is the identity. -/
def Mandelbrot : Set ℂ :=
  { c : ℂ | ∃ R : ℝ, ∀ n : ℕ, ‖(Tc c)^[n] 0‖ ≤ R }

end

/-! ### The family `l * z + z ^ 2`, escaping points, and lifting through iterates -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- The quadratic family with fixed point `0` of multiplier `l`. -/
private def fl (l z : ℂ) : ℂ := l * z + z ^ 2

/-- Points whose orbit under `fl l` stays in the closed disc of radius `3`. -/
private def KJ (l : ℂ) : Set ℂ := {z | ∀ n : ℕ, ‖(fl l)^[n] z‖ ≤ 3}

private theorem fl_zero (l : ℂ) : fl l 0 = 0 := by simp [fl]

private theorem iter_zero (l : ℂ) (n : ℕ) : (fl l)^[n] 0 = 0 := iterate_fixed (fl_zero l) n

private theorem fl_eq_iff (l z w : ℂ) : fl l z = fl l w ↔ z = w ∨ z + w = -l := by
  have : fl l z - fl l w = (z - w) * (z + w + l) := by simp only [fl]; ring
  rw [← sub_eq_zero, this, mul_eq_zero, sub_eq_zero]
  refine or_congr Iff.rfl ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

private theorem differentiable_fl (l : ℂ) : Differentiable ℂ (fl l) := by
  unfold fl; fun_prop

private theorem differentiable_iter (l : ℂ) (n : ℕ) : Differentiable ℂ (fl l)^[n] :=
  (differentiable_fl l).iterate n

private theorem fl_growth {l z : ℂ} (hl : ‖l‖ ≤ 3 / 2) (hz : 3 ≤ ‖z‖) : 3 / 2 * ‖z‖ ≤ ‖fl l z‖ := by
  have h1 : fl l z = z * (z + l) := by simp only [fl]; ring
  rw [h1, norm_mul]
  have h2 : ‖z‖ - ‖l‖ ≤ ‖z + l‖ := by
    have := norm_sub_norm_le z (-l)
    simpa using this
  nlinarith [norm_nonneg z]

private theorem iter_growth {l z : ℂ} (hl : ‖l‖ ≤ 3 / 2) (hz : 3 ≤ ‖z‖) (n : ℕ) :
    (3 / 2) ^ n * ‖z‖ ≤ ‖(fl l)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ']
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
    have h2 : 3 ≤ ‖(fl l)^[n] z‖ := by nlinarith
    have := fl_growth hl h2
    nlinarith

private theorem norm_le_of_iter_le {l z : ℂ} (hl : ‖l‖ ≤ 3 / 2) {R : ℝ} (hR : 3 ≤ R) {n : ℕ}
    (h : ‖(fl l)^[n] z‖ ≤ R) : ‖z‖ ≤ R := by
  by_contra hc
  push Not at hc
  have h1 := iter_growth hl (hR.trans hc.le) n
  have h2 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [norm_nonneg z]

/-- For `‖l‖ ≤ 3 / 2`, an orbit that is bounded along arbitrarily large times is in `KJ`. -/
private theorem mem_KJ_of_frequently {l z : ℂ} (hl : ‖l‖ ≤ 3 / 2) {R : ℝ}
    (h : ∀ m : ℕ, ∃ n, m ≤ n ∧ ‖(fl l)^[n] z‖ ≤ R) : z ∈ KJ l := by
  intro k
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨n, hn, hb⟩ := h (k + j)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := iter_growth hl hc.le (j + i)
  rw [← iterate_add_apply, show j + i + k = k + j + i by ring, pow_add] at h1
  have h2 : (1 : ℝ) ≤ (3 / 2) ^ i := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) < (3 / 2) ^ j := by positivity
  nlinarith [mul_le_mul h2 hc.le (by norm_num) (by positivity : (0 : ℝ) ≤ (3 / 2) ^ i)]

private theorem isClosed_KJ (l : ℂ) : IsClosed (KJ l) := by
  have : KJ l = ⋂ n : ℕ, {z | ‖(fl l)^[n] z‖ ≤ 3} := by ext z; simp [KJ]
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_le (differentiable_iter l n).continuous.norm continuous_const

private theorem KJ_subset (l : ℂ) : KJ l ⊆ closedBall 0 3 := fun z hz => by
  simpa using hz 0

private theorem isCompact_KJ (l : ℂ) : IsCompact (KJ l) :=
  (isCompact_closedBall 0 3).of_isClosed_subset (isClosed_KJ l) (KJ_subset l)

private theorem iter_mem_KJ {l z : ℂ} (hz : z ∈ KJ l) (n : ℕ) : (fl l)^[n] z ∈ KJ l := fun k => by
  rw [← iterate_add_apply]; exact hz _

private theorem mem_KJ_of_iter {l z : ℂ} (hl : ‖l‖ ≤ 3 / 2) {n : ℕ} (hz : (fl l)^[n] z ∈ KJ l) :
    z ∈ KJ l := by
  refine mem_KJ_of_frequently hl (R := 3) fun m => ⟨m + n, Nat.le_add_right _ _, ?_⟩
  rw [iterate_add_apply]; exact hz m

private theorem zero_mem_KJ (l : ℂ) : (0 : ℂ) ∈ KJ l := fun n => by simp [iter_zero]

/-- Holomorphic square roots on a disc with prescribed value at the centre. -/
private theorem exists_sqrt_ball {c a : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (h0 : ∀ z ∈ ball c r, g z ≠ 0) (ha : a ^ 2 = g c) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c r) ∧ s c = a ∧ ∀ z ∈ ball c r, s z ^ 2 = g z := by
  have hc : c ∈ ball c r := mem_ball_self hr
  obtain ⟨L, hL, hLc, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    c r g hg h0 (Complex.log (g c)) (Complex.exp_log (h0 c hc)) hc
  refine ⟨fun z => Complex.exp ((L z - L c) / 2) * a, ?_, by simp, fun z hz => ?_⟩
  · exact ((hL.sub_const _).div_const _).cexp.mul_const _
  · have h1 := hLe z hz
    have h2 := hLe c hc
    rw [mul_pow, ← Complex.exp_nat_mul, ha]
    rw [show ((2 : ℕ) : ℂ) * ((L z - L c) / 2) = L z - L c by push_cast; ring, Complex.exp_sub,
      h1, h2, div_mul_cancel₀ _ (h0 c hc)]

/-- Lifting a holomorphic map on a disc through an iterate of `fl l`, when the map meets the
critical orbit at most at the centre and the chosen preimage of the centre avoids the critical
value. -/
private theorem lift_aux {l w₀ : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball w₀ r)) (n : ℕ) : ∀ x : ℂ, (fl l)^[n] x = h w₀ →
    (∀ i, 1 ≤ i → i ≤ n → ∀ w ∈ ball w₀ r, w ≠ w₀ → h w ≠ (fl l)^[i] (-l / 2)) →
    (∀ i, 1 ≤ i → i ≤ n → (fl l)^[i] x ≠ fl l (-l / 2)) →
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball w₀ r) ∧ k w₀ = x ∧
      ∀ w ∈ ball w₀ r, (fl l)^[n] (k w) = h w := by
  induction n with
  | zero => exact fun x hx _ _ => ⟨h, hh, hx.symm, fun w _ => rfl⟩
  | succ n ih =>
    intro x hx H1 H2
    obtain ⟨k, hk, hk0, hkn⟩ := ih (fl l x) (by simpa using hx)
      (fun i h1 h2 => H1 i h1 (by omega)) (fun i h1 h2 => by
        have := H2 (i + 1) (by omega) (by omega)
        simpa using this)
    have hne : ∀ w ∈ ball w₀ r, k w + l ^ 2 / 4 ≠ 0 := by
      intro w hw h0
      have hkw : k w = fl l (-l / 2) := by
        simp only [fl]; linear_combination h0
      have h1 : h w = (fl l)^[n + 1] (-l / 2) := by
        rw [← hkn w hw, hkw, iterate_succ_apply]
      by_cases hw0 : w = w₀
      · subst hw0; exact H2 1 le_rfl (by omega) (by rw [iterate_one, ← hk0, hkw])
      · exact H1 (n + 1) (by omega) le_rfl w hw hw0 h1
    obtain ⟨s, hs, hs0, hs2⟩ := exists_sqrt_ball (a := x + l / 2) hr
      (hk.add_const (l ^ 2 / 4)) hne (by simp only [hk0, fl]; ring)
    refine ⟨fun w => s w - l / 2, hs.sub_const _, by simp [hs0], fun w hw => ?_⟩
    have h2 : fl l (s w - l / 2) = k w := by
      have := hs2 w hw
      simp only [fl]; linear_combination this
    rw [iterate_succ_apply, h2, hkn w hw]

/-- The lift exists as soon as the map avoids the critical orbit. -/
private theorem lift_avoid {l w₀ : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball w₀ r)) {n : ℕ} {x : ℂ} (hx : (fl l)^[n] x = h w₀)
    (H : ∀ i, 1 ≤ i → i ≤ n → ∀ w ∈ ball w₀ r, h w ≠ (fl l)^[i] (-l / 2)) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball w₀ r) ∧ k w₀ = x ∧
      ∀ w ∈ ball w₀ r, (fl l)^[n] (k w) = h w := by
  refine lift_aux hr hh n x hx (fun i h1 h2 w hw _ => H i h1 h2 w hw) fun i h1 h2 h3 => ?_
  refine H (n - i + 1) (by omega) (by omega) w₀ (mem_ball_self hr) ?_
  rw [← hx, iterate_succ_apply, ← h3, ← iterate_add_apply]
  congr 2; omega

/-- A minimum modulus argument producing a zero: a function continuous on the closed disc and
holomorphic on the open disc whose value at the centre is smaller than on the boundary vanishes in
the open disc. -/
private theorem exists_zero_of_small {f : ℂ → ℂ} {z₀ : ℂ} {r m : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball z₀ r)) (hm : ∀ z ∈ sphere z₀ r, m ≤ ‖f z‖)
    (h0 : ‖f z₀‖ < m) : ∃ z ∈ ball z₀ r, f z = 0 := by
  by_contra hc
  push Not at hc
  have hmpos : 0 < m := (norm_nonneg _).trans_lt h0
  have hne : ∀ z ∈ closure (ball z₀ r), f z ≠ 0 := by
    intro z hz
    rw [closure_ball z₀ hr.ne'] at hz
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · exact hc z h
    · intro h1
      have := hm z h
      rw [h1, norm_zero] at this
      linarith
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hf.inv hne)
    (C := m⁻¹) (fun z hz => by
      rw [frontier_ball z₀ hr.ne'] at hz
      simp only [Pi.inv_apply, norm_inv]
      exact inv_anti₀ hmpos (hm z hz)) (subset_closure (mem_ball_self hr))
  simp only [Pi.inv_apply, norm_inv] at h1
  have h2 : 0 < ‖f z₀‖ := norm_pos_iff.2 (hc z₀ (mem_ball_self hr))
  have := (inv_le_inv₀ h2 hmpos).1 h1
  linarith

end

/-! ### Koebe distortion -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- The quarter theorem for an injective holomorphic map on an arbitrary disc. -/
private theorem quarter {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ))
    (hinj : InjOn φ (ball u ρ)) :
    ball (φ u) (ρ * ‖deriv φ u‖ / 4) ⊆ φ '' ball u ρ := by
  have hu : u ∈ ball u ρ := mem_ball_self hρ
  have hd0 : deriv φ u ≠ 0 :=
    Complex.deriv_ne_zero_of_injOn isOpen_ball hφ hinj hu
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, u + ρ * z ∈ ball u ρ := by
    intro z hz
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ, sub_zero] at hz ⊢
    nlinarith
  have hdu : HasDerivAt φ (deriv φ u) u :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hda : HasDerivAt (fun z : ℂ => (φ (u + ρ * z) - φ u) / (ρ * deriv φ u)) 1 0 := by
    have h1 : HasDerivAt (fun z : ℂ => u + ρ * z) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ)).const_add u
    have h2 : HasDerivAt φ (deriv φ u) (u + ρ * 0) := by simpa using hdu
    have h3 := ((h2.comp (0 : ℂ) h1).sub_const (φ u)).div_const (ρ * deriv φ u)
    rwa [mul_comm (deriv φ u), div_self (mul_ne_zero hρ' hd0)] at h3
  have key := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter
    (fun z : ℂ => (φ (u + ρ * z) - φ u) / (ρ * deriv φ u))
    ((((hφ.comp (by fun_prop) hmaps)).sub_const _).div_const _)
    (fun a ha b hb hab => by
      have h1 : φ (u + ρ * a) = φ (u + ρ * b) := by
        have := (div_left_inj₀ (mul_ne_zero hρ' hd0)).1 hab
        linear_combination this
      have := hinj (hmaps a ha) (hmaps b hb) h1
      have h2 : (ρ : ℂ) * a = ρ * b := by linear_combination this
      exact mul_left_cancel₀ hρ' h2)
    (by simp) hda.deriv
  intro w hw
  have hpos : 0 < ρ * ‖deriv φ u‖ := mul_pos hρ (norm_pos_iff.2 hd0)
  obtain ⟨z, hz, hzw⟩ := key (show (w - φ u) / (ρ * deriv φ u) ∈ ball (0 : ℂ) (1 / 4) by
    rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, div_lt_iff₀ hpos]
    rw [mem_ball, dist_eq_norm] at hw
    linarith)
  refine ⟨u + ρ * z, hmaps z hz, ?_⟩
  have := (div_left_inj₀ (mul_ne_zero hρ' hd0)).1 hzw
  linear_combination this

/-- An injective holomorphic map omits a value near the image of the centre. -/
private theorem exists_omitted {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) :
    ∃ w, w ∉ φ '' ball u ρ ∧ ‖φ u - w‖ ≤ 2 * ρ * ‖deriv φ u‖ := by
  by_contra hc
  push Not at hc
  have hu : u ∈ ball u ρ := mem_ball_self hρ
  have hd0 : deriv φ u ≠ 0 :=
    Complex.deriv_ne_zero_of_injOn isOpen_ball hφ hinj hu
  have hpos : 0 < ‖deriv φ u‖ := norm_pos_iff.2 hd0
  set r := 2 * ρ * ‖deriv φ u‖ with hr
  have hrpos : 0 < r := by positivity
  have hsub : closedBall (φ u) r ⊆ φ '' ball u ρ := by
    intro w hw
    by_contra h
    have := hc w h
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
    linarith
  have hinv := Complex.hasDerivAt_invFunOn isOpen_ball hφ hinj hu
  have hdiff : DifferentiableOn ℂ (invFunOn φ (ball u ρ)) (φ '' ball u ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Complex.hasDerivAt_invFunOn isOpen_ball hφ hinj hz).differentiableAt
      |>.differentiableWithinAt
  have hcl : DiffContOnCl ℂ (fun w => invFunOn φ (ball u ρ) w - u) (ball (φ u) r) :=
    ((hdiff.mono hsub).sub_const u).diffContOnCl_ball Subset.rfl
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrpos hcl (C := ρ) (fun w hw => by
    have := invFunOn_mem (hsub (sphere_subset_closedBall hw))
    rw [mem_ball, dist_eq_norm] at this
    exact this.le)
  rw [deriv_sub_const, hinv.deriv, norm_inv, hr] at hb
  have : ρ / (2 * ρ * ‖deriv φ u‖) = ‖deriv φ u‖⁻¹ / 2 := by field_simp
  rw [this] at hb
  have : 0 < ‖deriv φ u‖⁻¹ := by positivity
  linarith

/-- The distortion constant. -/
private noncomputable def KC : ℝ := 64 * Real.exp 4

private theorem one_le_KC : 1 ≤ KC := by
  have : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  unfold KC; linarith

private theorem KC_pos : 0 < KC := one_pos.trans_le one_le_KC

private theorem koebe_aux {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {v : ℂ}
    (hv : v ∈ ball u (ρ / 2)) :
    ‖φ v - φ u‖ ≤ 4 * Real.exp 4 * ρ * ‖deriv φ u‖ ∧
    ‖deriv φ v‖ ≤ 16 * Real.exp 4 * ‖deriv φ u‖ := by
  obtain ⟨w, hw, hwn⟩ := exists_omitted hρ hφ hinj
  have hu : u ∈ ball u ρ := mem_ball_self hρ
  have hne : ∀ z ∈ ball u ρ, φ z - w ≠ 0 := fun z hz h =>
    hw ⟨z, hz, sub_eq_zero.1 h⟩
  obtain ⟨L, hL, -, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    u ρ (fun z => φ z - w) (hφ.sub_const w) hne (Complex.log (φ u - w))
    (Complex.exp_log (hne u hu)) hu
  have hsub : ball u (ρ / 2) ⊆ ball u ρ := ball_subset_ball (by linarith)
  -- the quarter theorem bounds the derivative by the distance to the omitted value
  have hq : ∀ z ∈ ball u (ρ / 2), ‖deriv φ z‖ ≤ 8 / ρ * ‖φ z - w‖ := by
    intro z hz
    have hzb : ball z (ρ / 2) ⊆ ball u ρ := by
      refine ball_subset_ball' ?_
      rw [mem_ball] at hz; linarith
    have h1 := quarter (half_pos hρ) (hφ.mono hzb) (hinj.mono hzb)
    have h2 : w ∉ ball (φ z) (ρ / 2 * ‖deriv φ z‖ / 4) := fun h =>
      hw (image_mono hzb (h1 h))
    rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith
  have hLd : ∀ z ∈ ball u (ρ / 2), ‖deriv L z‖ ≤ 8 / ρ := by
    intro z hz
    have hzo := isOpen_ball.mem_nhds (hsub hz)
    have h1 : HasDerivAt L (deriv L z) z := (hL.differentiableAt hzo).hasDerivAt
    have h2 : HasDerivAt φ (deriv φ z) z := (hφ.differentiableAt hzo).hasDerivAt
    have h3 : deriv φ z = Complex.exp (L z) * deriv L z := by
      have h4 := h1.cexp.congr_of_eventuallyEq
        (f₁ := fun z => φ z - w) (Filter.eventually_of_mem hzo fun y hy => (hLe y hy).symm)
      exact (h2.sub_const w).unique h4
    have h5 := hq z hz
    rw [h3, ← hLe z (hsub hz), norm_mul, mul_comm] at h5
    exact le_of_mul_le_mul_right h5 (norm_pos_iff.2 (Complex.exp_ne_zero _))
  have hmv : ‖L v - L u‖ ≤ 4 := by
    have := (convex_ball u (ρ / 2)).norm_image_sub_le_of_norm_deriv_le (f := L)
      (fun z hz => hL.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hLd
      (mem_ball_self (half_pos hρ)) hv
    refine this.trans ?_
    rw [mem_ball, dist_eq_norm] at hv
    calc 8 / ρ * ‖v - u‖ ≤ 8 / ρ * (ρ / 2) := by gcongr
      _ = 4 := by field_simp; norm_num
  have hbd : ‖φ v - w‖ ≤ Real.exp 4 * ‖φ u - w‖ := by
    have h1 : φ v - w = Complex.exp (L v - L u) * (φ u - w) := by
      rw [Complex.exp_sub, hLe v (hsub hv), hLe u hu, div_mul_cancel₀ _ (hne u hu)]
    rw [h1, norm_mul, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans hmv
  have he : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hdn := norm_nonneg (deriv φ u)
  constructor
  · calc ‖φ v - φ u‖ = ‖(φ v - w) - (φ u - w)‖ := by congr 1; ring
      _ ≤ ‖φ v - w‖ + ‖φ u - w‖ := norm_sub_le _ _
      _ ≤ Real.exp 4 * ‖φ u - w‖ + Real.exp 4 * ‖φ u - w‖ := by
          have := norm_nonneg (φ u - w); nlinarith
      _ ≤ Real.exp 4 * (2 * ρ * ‖deriv φ u‖) + Real.exp 4 * (2 * ρ * ‖deriv φ u‖) := by gcongr
      _ = _ := by ring
  · calc ‖deriv φ v‖ ≤ 8 / ρ * ‖φ v - w‖ := hq v hv
      _ ≤ 8 / ρ * (Real.exp 4 * (2 * ρ * ‖deriv φ u‖)) := by
          gcongr; exact hbd.trans (by gcongr)
      _ = _ := by field_simp; ring

/-- Koebe growth for an injective holomorphic map on a disc. -/
private theorem koebe_growth {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {v : ℂ}
    (hv : v ∈ ball u (ρ / 2)) : ‖φ v - φ u‖ ≤ KC * ρ * ‖deriv φ u‖ := by
  refine (koebe_aux hρ hφ hinj hv).1.trans ?_
  have := Real.exp_pos 4
  unfold KC; gcongr; linarith

/-- Koebe distortion, upper bound. -/
private theorem koebe_deriv_le {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {v : ℂ}
    (hv : v ∈ ball u (ρ / 2)) : ‖deriv φ v‖ ≤ KC * ‖deriv φ u‖ := by
  refine (koebe_aux hρ hφ hinj hv).2.trans ?_
  have := Real.exp_pos 4
  unfold KC; gcongr; linarith

/-- Koebe distortion, lower bound. -/
private theorem koebe_deriv_ge {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {v : ℂ}
    (hv : v ∈ ball u (ρ / 4)) : ‖deriv φ u‖ ≤ 16 * Real.exp 4 * ‖deriv φ v‖ := by
  have hsub : ball v (3 * ρ / 4) ⊆ ball u ρ := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hv; linarith
  refine (koebe_aux (by positivity) (hφ.mono hsub) (hinj.mono hsub) (v := u) ?_).2
  rw [mem_ball] at hv ⊢; rw [dist_comm]
  linarith

/-- Koebe distortion: lower Lipschitz bound. -/
private theorem koebe_colip {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {a b : ℂ}
    (ha : a ∈ ball u (ρ / 8)) (hb : b ∈ ball u (ρ / 8)) :
    ‖deriv φ u‖ * ‖a - b‖ ≤ KC * ‖φ a - φ b‖ := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hs : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hsl : ‖a - b‖ < ρ / 4 := by
    rw [← dist_eq_norm]
    rw [mem_ball] at ha hb
    linarith [dist_triangle_right a b u]
  have hsub : ball a ‖a - b‖ ⊆ ball u ρ := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at ha; linarith
  have h1 := quarter hs (hφ.mono hsub) (hinj.mono hsub)
  have h2 : φ b ∉ ball (φ a) (‖a - b‖ * ‖deriv φ a‖ / 4) := by
    intro h
    obtain ⟨z, hz, hzb⟩ := h1 h
    have hbb : b ∈ ball u ρ := ball_subset_ball (by linarith) hb
    have := hinj (hsub hz) hbb hzb
    rw [this, mem_ball, dist_eq_norm, norm_sub_rev] at hz
    exact lt_irrefl _ hz
  rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev (φ b)] at h2
  have h3 := koebe_deriv_ge hρ hφ hinj (ball_subset_ball (by linarith) ha : a ∈ ball u (ρ / 4))
  calc ‖deriv φ u‖ * ‖a - b‖ ≤ 16 * Real.exp 4 * ‖deriv φ a‖ * ‖a - b‖ := by gcongr
    _ = 64 * Real.exp 4 * (‖a - b‖ * ‖deriv φ a‖ / 4) := by ring
    _ ≤ 64 * Real.exp 4 * ‖φ a - φ b‖ := by gcongr
    _ = _ := rfl

end

/-! ### Inverse branches on discs and their persistence under perturbation -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- If a disc avoids the critical orbit from time `1` to time `n`, then every point that lands in
the disc after `n` steps carries an inverse branch of the `n`-th iterate on the whole disc. -/
private theorem lift_off {l c : ℂ} {r : ℝ} (n : ℕ) : ∀ x : ℂ, (fl l)^[n] x ∈ ball c r →
    (∀ i, 1 ≤ i → i ≤ n → (fl l)^[i] (-l / 2) ∉ ball c r) →
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball c r) ∧ k ((fl l)^[n] x) = x ∧
      ∀ w ∈ ball c r, (fl l)^[n] (k w) = w := by
  induction n with
  | zero => exact fun x _ _ => ⟨id, differentiableOn_id, rfl, fun w _ => rfl⟩
  | succ n ih =>
    intro x hx H
    rw [iterate_succ_apply] at hx
    obtain ⟨k, hk, hk0, hkn⟩ := ih (fl l x) hx (fun i h1 h2 => H i h1 (by omega))
    set w₁ := (fl l)^[n] (fl l x) with hw₁
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hx)
    have hne : ∀ w ∈ ball c r, k w + l ^ 2 / 4 ≠ 0 := by
      intro w hw h0
      have hkw : k w = fl l (-l / 2) := by
        simp only [fl]; linear_combination h0
      refine H (n + 1) (by omega) le_rfl ?_
      rw [iterate_succ_apply, ← hkw, hkn w hw]; exact hw
    have hc : c ∈ ball c r := mem_ball_self hr
    obtain ⟨L, hL, -, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
      c r (fun w => k w + l ^ 2 / 4) (hk.add_const _) hne _ (Complex.exp_log (hne c hc)) hc
    have hs2 : ∀ w ∈ ball c r,
        (Complex.exp ((L w - L w₁) / 2) * (x + l / 2)) ^ 2 = k w + l ^ 2 / 4 := by
      intro w hw
      have h1 : Complex.exp (L w) = k w + l ^ 2 / 4 := hLe w hw
      have h2 : Complex.exp (L w₁) = k w₁ + l ^ 2 / 4 := hLe w₁ hx
      rw [mul_pow, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * ((L w - L w₁) / 2) = L w - L w₁ by push_cast; ring, Complex.exp_sub,
        h1, h2, div_mul_eq_mul_div, div_eq_iff (hne w₁ hx), hk0]
      simp only [fl]; ring
    refine ⟨fun w => Complex.exp ((L w - L w₁) / 2) * (x + l / 2) - l / 2,
      (((hL.sub_const _).div_const _).cexp.mul_const _).sub_const _, ?_, fun w hw => ?_⟩
    · rw [iterate_succ_apply, ← hw₁]; simp
    · have h2 : fl l (Complex.exp ((L w - L w₁) / 2) * (x + l / 2) - l / 2) = k w := by
        have := hs2 w hw
        simp only [fl]; linear_combination this
      rw [iterate_succ_apply, h2, hkn w hw]

/-- A right inverse of an iterate is injective. -/
private theorem injOn_of_rinv {l : ℂ} {n : ℕ} {k : ℂ → ℂ} {s : Set ℂ}
    (h : ∀ w ∈ s, (fl l)^[n] (k w) = w) : InjOn k s := fun a ha b hb hab => by
  rw [← h a ha, ← h b hb, hab]

private theorem deriv_rinv {l : ℂ} {n : ℕ} {k : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hk : DifferentiableOn ℂ k s) (h : ∀ w ∈ s, (fl l)^[n] (k w) = w) {w : ℂ} (hw : w ∈ s) :
    deriv (fl l)^[n] (k w) * deriv k w = 1 := by
  have h1 := ((differentiable_iter l n).differentiableAt (x := k w)).hasDerivAt
  have h2 := h1.comp w (hk.differentiableAt (hs.mem_nhds hw)).hasDerivAt
  exact h2.unique ((hasDerivAt_id w).congr_of_eventuallyEq
    (eventually_of_mem (hs.mem_nhds hw) h))

/-- The family is jointly differentiable. -/
private theorem differentiable_iter_joint (n : ℕ) :
    Differentiable ℂ fun p : ℂ × ℂ => (fl p.1)^[n] p.2 := by
  induction n with
  | zero => simp only [iterate_zero, id]; fun_prop
  | succ n ih =>
    simp only [iterate_succ_apply']
    unfold fl at ih ⊢
    fun_prop

private theorem fl_sub_le {l a b : ℂ} (hl : ‖l‖ ≤ 3 / 2) (ha : ‖a‖ ≤ 3) (hb : ‖b‖ ≤ 3) :
    ‖fl l a - fl l b‖ ≤ 8 * ‖a - b‖ := by
  have h1 : fl l a - fl l b = (a + b + l) * (a - b) := by simp only [fl]; ring
  rw [h1, norm_mul]
  gcongr
  calc ‖a + b + l‖ ≤ ‖a‖ + ‖b‖ + ‖l‖ := norm_add₃_le
    _ ≤ 8 := by linarith

/-- For `‖l‖ ≤ 3 / 2`, iterates are Lipschitz along orbits ending in the disc of radius `3`. -/
private theorem iter_sub_le {l a b : ℂ} (hl : ‖l‖ ≤ 3 / 2) (n : ℕ) (ha : ‖(fl l)^[n] a‖ ≤ 3)
    (hb : ‖(fl l)^[n] b‖ ≤ 3) : ‖(fl l)^[n] a - (fl l)^[n] b‖ ≤ 8 ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∀ {z}, ‖(fl l)^[n + 1] z‖ ≤ 3 → ‖(fl l)^[n] z‖ ≤ 3 := fun {z} h => by
      rw [iterate_succ_apply'] at h
      exact norm_le_of_iter_le hl le_rfl (n := 1) h
    have h1 := ih (key ha) (key hb)
    rw [iterate_succ_apply', iterate_succ_apply']
    calc _ ≤ 8 * ‖(fl l)^[n] a - (fl l)^[n] b‖ := fl_sub_le hl (key ha) (key hb)
      _ ≤ 8 * (8 ^ n * ‖a - b‖) := by gcongr
      _ = _ := by ring

/-- Inverse branches persist under perturbation of the parameter, jointly holomorphically. -/
private theorem persist {l₁ c : ℂ} {δ r : ℝ} (hr : r < δ) (n : ℕ) : ∀ φ : ℂ → ℂ,
    DifferentiableOn ℂ φ (ball c δ) → (∀ w ∈ ball c δ, (fl l₁)^[n] (φ w) = w) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ (ball l₁ ε ×ˢ ball c r) ∧
      (∀ z ∈ ball c r, Φ (l₁, z) = φ z) ∧
      ∀ l ∈ ball l₁ ε, ∀ z ∈ ball c r, (fl l)^[n] (Φ (l, z)) = z := by
  have key : ∀ n : ℕ, ∀ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball c δ) → (∀ w ∈ ball c δ, (fl l₁)^[n] (φ w) = w) →
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ (∀ z ∈ closedBall c r, (l₁, z) ∈ U) ∧ ∃ Φ : ℂ × ℂ → ℂ,
        DifferentiableOn ℂ Φ U ∧ (∀ z ∈ closedBall c r, Φ (l₁, z) = φ z) ∧
        ∀ p ∈ U, (fl p.1)^[n] (Φ p) = p.2 := by
    intro n
    induction n with
    | zero =>
      intro φ _ h
      refine ⟨univ, isOpen_univ, by simp, Prod.snd, differentiable_snd.differentiableOn, ?_, ?_⟩
      · exact fun z hz => (h z (closedBall_subset_ball hr hz)).symm
      · exact fun p _ => rfl
    | succ n ih =>
      intro φ hφ h
      have hinj := injOn_of_rinv h
      have hne : ∀ z ∈ ball c δ, fl l₁ (φ z) + l₁ ^ 2 / 4 ≠ 0 := by
        intro z hz h0
        have h1 := deriv_rinv isOpen_ball hφ h hz
        have h2 : φ z + l₁ / 2 = 0 := by
          have : (φ z + l₁ / 2) ^ 2 = 0 := by simp only [fl] at h0; linear_combination h0
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        have h3 : HasDerivAt (fl l₁) (l₁ + 2 * φ z) (φ z) := by
          have h4 := ((hasDerivAt_id' (φ z)).const_mul l₁).fun_add
            ((hasDerivAt_id' (φ z)).fun_pow 2)
          have h5 : fl l₁ = fun i => l₁ * i + i ^ 2 := rfl
          rw [h5]; simpa using h4
        have h4 : deriv (fl l₁)^[n + 1] (φ z) = 0 := by
          have h5 := ((differentiable_iter l₁ n).differentiableAt (x := fl l₁ (φ z))).hasDerivAt
          have h6 := h5.comp (φ z) h3
          rw [iterate_succ, h6.deriv, show l₁ + 2 * φ z = 2 * (φ z + l₁ / 2) by ring, h2]; simp
        rw [h4, zero_mul] at h1
        exact zero_ne_one h1
      have hφ' : DifferentiableOn ℂ (fun z => fl l₁ (φ z)) (ball c δ) :=
        (differentiable_fl l₁).comp_differentiableOn hφ
      obtain ⟨U, hU, hUc, Φ, hΦ, hΦ1, hΦn⟩ := ih (fun z => fl l₁ (φ z)) hφ'
        (fun w hw => by have := h w hw; rwa [iterate_succ_apply] at this)
      let ϱ : ℂ × ℂ → ℂ := fun p => (Φ p + p.1 ^ 2 / 4) / (fl l₁ (φ p.2) + l₁ ^ 2 / 4)
      let V : Set (ℂ × ℂ) := U ∩ Prod.snd ⁻¹' ball c δ
      have hV : IsOpen V := hU.inter (isOpen_ball.preimage continuous_snd)
      have hsnd : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball c δ) →
          DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.2) V := fun hg =>
        hg.comp differentiable_snd.differentiableOn fun p hp => hp.2
      have hϱ : DifferentiableOn ℂ ϱ V := by
        have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ => fl l₁ (φ p.2) + l₁ ^ 2 / 4) V :=
          hsnd (hφ'.add_const (l₁ ^ 2 / 4))
        have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ => Φ p + p.1 ^ 2 / 4) V :=
          (hΦ.mono inter_subset_left).fun_add (Differentiable.differentiableOn (by fun_prop))
        have h3 := h2.fun_mul (h1.fun_inv fun p hp => hne p.2 hp.2)
        simpa only [ϱ, div_eq_mul_inv] using h3
      refine ⟨V ∩ ϱ ⁻¹' Complex.slitPlane,
        hϱ.continuousOn.isOpen_inter_preimage hV Complex.isOpen_slitPlane, ?_,
        fun p => -p.1 / 2 + (φ p.2 + l₁ / 2) * ϱ p ^ (((2 : ℕ) : ℂ)⁻¹), ?_, ?_, ?_⟩
      · intro z hz
        have hz' := closedBall_subset_ball hr hz
        refine ⟨⟨hUc z hz, hz'⟩, ?_⟩
        rw [mem_preimage]
        simp only [ϱ, hΦ1 z hz, div_self (hne z hz')]
        exact Complex.one_mem_slitPlane
      · refine (Differentiable.differentiableOn (by fun_prop)).add
          (((hsnd (hφ.add_const _)).mono inter_subset_left).mul ?_)
        exact (hϱ.mono inter_subset_left).cpow_const fun p hp => hp.2
      · intro z hz
        have hz' := closedBall_subset_ball hr hz
        simp only [ϱ, hΦ1 z hz, div_self (hne z hz'), Complex.one_cpow]
        ring
      · intro p hp
        have h1 : fl p.1 (-p.1 / 2 + (φ p.2 + l₁ / 2) * ϱ p ^ (((2 : ℕ) : ℂ)⁻¹)) = Φ p := by
          have h2 := Complex.cpow_nat_inv_pow (ϱ p) two_ne_zero
          have h3 : ϱ p * (fl l₁ (φ p.2) + l₁ ^ 2 / 4) = Φ p + p.1 ^ 2 / 4 :=
            div_mul_cancel₀ _ (hne _ hp.1.2)
          simp only [fl] at h3 ⊢
          linear_combination (φ p.2 + l₁ / 2) ^ 2 * h2 + h3
        rw [iterate_succ_apply, h1, hΦn p hp.1.1]
  intro φ hφ h
  obtain ⟨U, hU, hUc, Φ, hΦ, hΦ1, hΦn⟩ := key n φ hφ h
  obtain ⟨u, v, hu, -, hlu, hcv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := l₁))
    (isCompact_closedBall c r) hU (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain rfl : a = l₁ := ha
      exact hUc b hb)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu l₁ (hlu rfl)
  have hsub : ball l₁ ε ×ˢ ball c r ⊆ U := fun p hp =>
    huv ⟨hεu hp.1, hcv (ball_subset_closedBall hp.2)⟩
  exact ⟨ε, hε, Φ, hΦ.mono hsub, fun z hz => hΦ1 z (ball_subset_closedBall hz),
    fun l hl z hz => hΦn (l, z) (hsub ⟨hl, hz⟩)⟩

end

/-! ### The first nonlinear coefficient at a root of unity of order `2 ^ k - 1` -/

section
open Function Polynomial

/-- The iterates of `l * X + X ^ 2` as polynomials. -/
private noncomputable def itp {R : Type*} [CommRing R] (l : R) : ℕ → R[X]
  | 0 => X
  | n + 1 => C l * itp l n + itp l n ^ 2

private theorem eval_itp (l z : ℂ) (n : ℕ) : (itp l n).eval z = (fl l)^[n] z := by
  induction n with
  | zero => simp [itp]
  | succ n ih => rw [iterate_succ_apply', ← ih]; simp [itp, fl]

private theorem map_itp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (l : R) (n : ℕ) :
    (itp l n).map φ = itp (φ l) n := by
  induction n with
  | zero => simp [itp]
  | succ n ih => simp [itp, ih]

private theorem itp_form {R : Type*} [CommRing R] (l : R) (n : ℕ) :
    ∃ G : R[X], itp l n = X * (C (l ^ n) + X * G) := by
  induction n with
  | zero => exact ⟨0, by simp [itp]⟩
  | succ n ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨C l * G + (C (l ^ n) + X * G) ^ 2, ?_⟩
    rw [itp, hG, pow_succ' l n, C_mul]; ring

private theorem itp_comp {R : Type*} [CommRing R] (l : R) (n : ℕ) :
    (itp l n).comp (C l * X + X ^ 2) = C l * itp l n + itp l n ^ 2 := by
  induction n with
  | zero => simp [itp]
  | succ n ih =>
    conv_lhs => rw [itp]
    rw [add_comp, mul_comp, pow_comp, C_comp, ih]
    rfl

/-- At a primitive root of unity the `q`-th iterate is tangent to the identity to order `q`. -/
private theorem itp_tangent {l : ℂ} {q : ℕ} (hq : 2 ≤ q) (hl : IsPrimitiveRoot l q) :
    ∃ H : ℂ[X], itp l q = X + X ^ (q + 1) * H := by
  have hl0 : l ≠ 0 := hl.ne_zero (by omega)
  have key : ∀ j, j + 1 ≤ q → ∃ H : ℂ[X], itp l q = X + X ^ (j + 2) * H := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨G, hG⟩ := itp_form l q
      refine ⟨G, ?_⟩
      rw [hG, hl.pow_eq_one, C_1]; ring
    | succ j ih =>
      intro hj
      obtain ⟨H, hH⟩ := ih (by omega)
      have h1 := itp_comp l q
      rw [hH] at h1
      simp only [add_comp, mul_comp, X_comp, pow_comp] at h1
      have h2 : X ^ (j + 2) * ((C l + X) ^ (j + 2) * H.comp (C l * X + X ^ 2)) =
          X ^ (j + 2) * (C l * H + 2 * X * H + X ^ (j + 2) * H ^ 2) := by
        have : (C l * X + X ^ 2 : ℂ[X]) ^ (j + 2) = X ^ (j + 2) * (C l + X) ^ (j + 2) := by
          rw [← mul_pow]; ring
        rw [this] at h1
        linear_combination h1
      have h3 := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h2
      have h4 := congrArg (Polynomial.eval 0) h3
      simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_comp, add_zero, mul_zero,
        zero_mul, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
        zero_pow] at h4
      have h5 : Polynomial.eval 0 H = 0 := by
        by_contra hne
        have h6 : l ^ (j + 2) = l := mul_right_cancel₀ hne h4
        have h7 : l ^ (j + 1) = 1 := by
          refine mul_right_cancel₀ hl0 ?_
          rw [← pow_succ, one_mul]; exact h6
        have := hl.dvd_of_pow_eq_one _ h7
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      obtain ⟨H', hH'⟩ : X ∣ H := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h5
      exact ⟨H', by rw [hH, hH']; ring⟩
  obtain ⟨H, hH⟩ := key (q - 1) (by omega)
  exact ⟨H, by rw [hH]; congr 3; omega⟩

/-- In characteristic two, if `l ^ (2 ^ k - 1) = 1` and `l ^ (2 ^ i - 1) ≠ 1` for `1 ≤ i < k`,
then `X ^ (2 ^ k + 1)` does not divide the `(2 ^ k - 1)`-th iterate minus `X`. -/
private theorem char_two_obstruction {F : Type*} [Field F] [CharP F 2] {l : F} {k : ℕ} (hk : 1 ≤ k)
    (hl : l ^ (2 ^ k - 1) = 1) (hne : ∀ i, 1 ≤ i → i < k → l ^ (2 ^ i - 1) ≠ 1) :
    ¬ (X ^ (2 ^ k + 1) ∣ itp l (2 ^ k - 1) - X) := by
  intro hdvd
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hl; exact zero_ne_one hl
  have hlk : l ^ (2 ^ k) = l := by
    conv_rhs => rw [← one_mul l, ← hl, ← pow_succ]
    congr 1; omega
  have hd : ∀ i, 1 ≤ i → i < k → l - l ^ (2 ^ i) ≠ 0 := by
    intro i h1 h2 h
    have h3 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    refine hne i h1 h2 (mul_right_cancel₀ hl0 ?_)
    rw [← pow_succ, one_mul, Nat.sub_add_cancel h3]
    exact (sub_eq_zero.1 h).symm
  let c : ℕ → F := fun i => ∏ j ∈ Finset.range i, (l - l ^ (2 ^ (j + 1)))⁻¹
  have hc0 : c 0 = 1 := by simp [c]
  have hcs : ∀ i, i + 1 < k → c (i + 1) * (l - l ^ (2 ^ (i + 1))) = c i := by
    intro i hi
    simp only [c, Finset.prod_range_succ]
    rw [mul_assoc, inv_mul_cancel₀ (hd _ (by omega) hi), mul_one]
  have hcne : ∀ i, i < k → c i ≠ 0 := by
    intro i hi
    refine Finset.prod_ne_zero_iff.2 fun j hj => inv_ne_zero (hd _ (by omega) ?_)
    rw [Finset.mem_range] at hj; omega
  let L : F[X] → F[X] := fun Y => ∑ i ∈ Finset.range k, C (c i) * Y ^ (2 ^ i)
  have hLstep : ∀ Y, L (C l * Y + Y ^ 2) = C l * L Y + C (c (k - 1)) * Y ^ (2 ^ k) := by
    intro Y
    have h1 : ∀ m, m + 1 ≤ k →
        ∑ i ∈ Finset.range (m + 1), C (c i) * (C l * Y + Y ^ 2) ^ (2 ^ i) =
        C l * ∑ i ∈ Finset.range (m + 1), C (c i) * Y ^ (2 ^ i) + C (c m) * Y ^ (2 ^ (m + 1)) := by
      intro m
      induction m with
      | zero => intro _; simp [hc0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ _ (m + 1),
          add_pow_char_pow, ← hcs m (by omega)]
        simp only [mul_pow, ← pow_mul, ← C_pow, C_mul, C_sub]
        rw [show 2 * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) by ring]
        ring
    have h2 := h1 (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h2
    exact h2
  have hcoef : ∀ n : ℕ, (L (itp l n)).coeff (2 ^ k) * l = n * c (k - 1) * l ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [itp, L, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Nat.cast_zero, zero_mul]
      rw [Finset.sum_eq_zero, zero_mul]
      intro i hi
      rw [Finset.mem_range] at hi
      have : 2 ^ k ≠ 2 ^ i := fun h => by
        have := Nat.pow_right_injective le_rfl h; omega
      simp [this]
    | succ n ih =>
      rw [itp, hLstep, coeff_add, coeff_C_mul, coeff_C_mul]
      obtain ⟨G, hG⟩ := itp_form l n
      have h1 : (itp l n ^ (2 ^ k)).coeff (2 ^ k) = l ^ n := by
        have h2 := coeff_X_pow_mul ((C (l ^ n) + X * G) ^ (2 ^ k)) (2 ^ k) 0
        rw [zero_add] at h2
        rw [hG, mul_pow, h2, coeff_zero_eq_eval_zero]
        simp only [eval_pow, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]
        rw [← pow_mul, mul_comm, pow_mul, hlk]
      rw [h1]
      push_cast
      linear_combination l * ih
  have hz : (L (itp l (2 ^ k - 1))).coeff (2 ^ k) = 0 := by
    have h1 : X ^ (2 ^ k + 1) ∣ L (itp l (2 ^ k - 1)) - L X := by
      simp only [L, ← Finset.sum_sub_distrib, ← mul_sub]
      exact Finset.dvd_sum fun i _ =>
        Dvd.dvd.mul_left (hdvd.trans (sub_dvd_pow_sub_pow _ _ _)) _
    have h2 := (X_pow_dvd_iff.1 h1) (2 ^ k) (Nat.lt_succ_self _)
    have h3 := hcoef 0
    simp only [itp, Nat.cast_zero, zero_mul, mul_eq_zero, hl0, or_false] at h3
    rw [coeff_sub, h3, sub_zero] at h2
    exact h2
  have h1 := hcoef (2 ^ k - 1)
  rw [hz, zero_mul, hl, mul_one] at h1
  have h3 : ((2 ^ k - 1 : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    have : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
    push_cast at this ⊢
    rw [this, zero_pow (by omega)]; simp
  exact mul_ne_zero h3 (hcne _ (by omega)) h1.symm

/-- Two is not a unit among the algebraic integers. -/
private theorem two_not_unit : Ideal.span {(2 : integralClosure ℤ ℂ)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have h1 : (2 : ℂ) * (u : ℂ) = 1 := by
    exact congrArg (Subtype.val) hu
  have h2 : (u : ℂ) = algebraMap ℚ ℂ (1 / 2) := by
    simp only [map_div₀, map_one, map_ofNat]
    linear_combination h1 / 2
  have h3 : IsIntegral ℤ (algebraMap ℚ ℂ (1 / 2)) := h2 ▸ u.2
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
    at h3
  obtain ⟨y, hy⟩ := h3
  have h4 : (2 * y : ℚ) = 1 := by
    simp only [algebraMap_int_eq, eq_intCast] at hy
    rw [hy]; norm_num
  have h5 : 2 * y = 1 := by exact_mod_cast h4
  omega

/-- The coefficient of order `q + 1` is nonzero when `q = 2 ^ k - 1` with `2 ≤ k`. -/
private theorem itp_expansion {l : ℂ} {k : ℕ} (hk : 2 ≤ k) (hl : IsPrimitiveRoot l (2 ^ k - 1)) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ G : ℂ[X],
      itp l (2 ^ k - 1) = X + X ^ (2 ^ k) * (C A + X * G) := by
  have h4k : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set q := 2 ^ k - 1 with hq
  have hqk : q + 1 = 2 ^ k := by omega
  obtain ⟨H, hH⟩ := itp_tangent (by omega) hl
  rw [hqk] at hH
  refine ⟨H.eval 0, fun hH0 => ?_, ?_⟩
  swap
  · obtain ⟨G, hG⟩ : X ∣ H - C (H.eval 0) := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp
    exact ⟨G, by rw [hH, ← hG]; ring⟩
  -- the root of unity is an algebraic integer; reduce modulo a prime above two
  have hli : IsIntegral ℤ l := by
    refine ⟨X ^ q - 1, monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hl.pow_eq_one]
  let O := integralClosure ℤ ℂ
  let l' : O := ⟨l, hli⟩
  have hl' : IsPrimitiveRoot l' q :=
    IsPrimitiveRoot.of_map_of_injective (f := O.val) (by exact hl) Subtype.val_injective
  obtain ⟨P, hP, hP2⟩ := Ideal.exists_le_maximal _ two_not_unit
  let _ : Field (O ⧸ P) := Ideal.Quotient.field P
  let π : O →+* O ⧸ P := Ideal.Quotient.mk P
  have h2 : (2 : O ⧸ P) = 0 := by
    have : π 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2
      (hP2 (Ideal.subset_span (Set.mem_singleton _)))
    exact (map_ofNat π 2).symm.trans this
  have : CharP (O ⧸ P) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  refine char_two_obstruction (F := O ⧸ P) (l := π l') (k := k) (by omega) ?_ ?_ ?_
  · rw [← map_pow, hl'.pow_eq_one, map_one]
  · intro i h1 h3 h
    have h5 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) h3
    have h6 : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h1
    have h7 : q = (q - 1) + 1 := by omega
    have h8 := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := q - 1) (μ := l') (h7 ▸ hl')
    have h9 := congrArg π h8
    rw [map_prod, Finset.prod_eq_zero (i := 2 ^ i - 1 - 1)] at h9
    · have h10 : ((q - 1 : ℕ) : O ⧸ P) + 1 = 1 := by
        have h11 : q - 1 = 2 * (2 ^ (k - 1) - 1) := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        rw [h11]; push_cast; rw [h2]; ring
      rw [map_add, map_natCast, map_one, h10] at h9
      exact zero_ne_one h9
    · rw [Finset.mem_range]; omega
    · rw [show 2 ^ i - 1 - 1 + 1 = 2 ^ i - 1 by omega, map_sub, map_one, map_pow, h, sub_self]
  · rw [← map_itp, X_pow_dvd_iff]
    intro d hd
    have h1 : (itp l' q).coeff d = (X : O[X]).coeff d := by
      apply Subtype.val_injective
      have h3 : ((itp l' q).map O.val.toRingHom).coeff d = ((X : O[X]).map O.val.toRingHom).coeff
        d := by
        rw [map_itp]
        change (itp l q).coeff d = _
        obtain ⟨H', hH'⟩ : X ∣ H := by
          rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hH0
        have h4 : X ^ (2 ^ k + 1) ∣ itp l q - X := ⟨H', by rw [hH, hH']; ring⟩
        have h5 := X_pow_dvd_iff.1 h4 d hd
        rw [coeff_sub, sub_eq_zero] at h5
        rw [h5, Polynomial.map_X]
      rw [coeff_map, coeff_map] at h3
      exact h3
    rw [coeff_sub, coeff_map, h1, ← coeff_map, Polynomial.map_X, sub_self]

end

/-! ### One turn around the parabolic point in the coordinate `W` -/

section
open Function Metric Set Filter Topology

/-- A parabolic parameter: a primitive `q`-th root of unity together with the leading terms of the
`q`-th iterate at the fixed point. -/
private structure Par where
  /-- the order of the multiplier -/
  q : ℕ
  /-- the multiplier -/
  l0 : ℂ
  /-- the leading coefficient -/
  A : ℂ
  /-- the higher order terms -/
  G : Polynomial ℂ
  hq : 3 ≤ q
  hl : IsPrimitiveRoot l0 q
  hA : A ≠ 0
  hG : itp l0 q = Polynomial.X + Polynomial.X ^ (q + 1) * (Polynomial.C A + Polynomial.X * G)

namespace Par
variable (p : Par)

private theorem q_pos : 0 < p.q := by have := p.hq; omega

private theorem q_ne : (p.q : ℂ) ≠ 0 := by exact_mod_cast p.q_pos.ne'

private theorem norm_l0 : ‖p.l0‖ = 1 := p.hl.norm'_eq_one p.q_pos.ne'

private theorem l0_ne : p.l0 ≠ 0 := p.hl.ne_zero p.q_pos.ne'

/-- The coordinate in which the parabolic dynamics is close to a translation. -/
private noncomputable def W (z : ℂ) : ℂ := -(p.q * p.A * z ^ p.q)⁻¹

private theorem W_ne {z : ℂ} (hz : z ≠ 0) : p.W z ≠ 0 :=
  neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (mul_ne_zero p.q_ne p.hA) (pow_ne_zero _ hz)))

private theorem norm_W (z : ℂ) : ‖p.W z‖ = (p.q * ‖p.A‖ * ‖z‖ ^ p.q)⁻¹ := by
  simp [W]

private theorem iter_l0 (z : ℂ) :
    (fl p.l0)^[p.q] z = z + z ^ (p.q + 1) * (p.A + z * p.G.eval z) := by
  rw [← eval_itp, p.hG]; simp

/-- Points with large `W z` are small. -/
private theorem exists_norm_lt {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ, 0 < R ∧
    ∀ z : ℂ, R ≤ ‖p.W z‖ → ‖z‖ < δ := by
  have hA := norm_pos_iff.2 p.hA
  have hq : (0 : ℝ) < p.q := by exact_mod_cast p.q_pos
  refine ⟨(p.q * ‖p.A‖ * δ ^ p.q)⁻¹ + 1, by positivity, fun z hz => ?_⟩
  by_contra hc
  push Not at hc
  rw [norm_W] at hz
  have : (p.q * ‖p.A‖ * ‖z‖ ^ p.q)⁻¹ ≤ (p.q * ‖p.A‖ * δ ^ p.q)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    gcongr
  linarith

private theorem exists_lt_norm_W (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ δ → R ≤ ‖p.W z‖ := by
  have hA := norm_pos_iff.2 p.hA
  have hq : (0 : ℝ) < p.q := by exact_mod_cast p.q_pos
  have h1 : Tendsto (fun x : ℝ => p.q * ‖p.A‖ * x ^ p.q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℝ => p.q * ‖p.A‖ * x ^ p.q) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [zero_pow p.q_pos.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0 : ℝ) < x := hx
      exact mem_Ioi.2 (by positivity)
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).eventually_ge_atTop R
  obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h2
  refine ⟨δ, hδ, fun z hz hzd => ?_⟩
  rw [norm_W]
  exact h3 ⟨norm_pos_iff.2 hz, hzd⟩

/-- The second order part of the iterates, as a function of both variables. -/
private def E : ℕ → ℂ × ℂ → ℂ
  | 0 => fun _ => 0
  | n + 1 => fun x => x.1 * E n x + (x.1 ^ n + x.2 * E n x) ^ 2

private theorem iter_eq_E (l z : ℂ) (n : ℕ) : (fl l)^[n] z = z * (l ^ n + z * E n (l, z)) := by
  induction n with
  | zero => simp [E]
  | succ n ih => rw [iterate_succ_apply', ih]; simp only [fl, E]; ring

private theorem contDiff_E (n : ℕ) : ContDiff ℝ 1 (E n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => simp only [E]; fun_prop

private theorem exists_lip_E (n : ℕ) (l0 : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l z : ℂ, ‖l - l0‖ ≤ 1 → ‖z‖ ≤ 1 →
    ‖E n (l, z) - E n (l0, z)‖ ≤ C * ‖l - l0‖ := by
  obtain ⟨K, hK⟩ := (contDiff_E n).contDiffOn (s := closedBall l0 1 ×ˢ closedBall (0 : ℂ) 1)
    |>.exists_lipschitzOnWith one_ne_zero ((convex_closedBall _ _).prod (convex_closedBall _ _))
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨K, K.2, fun l z hl hz => ?_⟩
  have h1 := hK.dist_le_mul (l, z) (by simp [dist_eq_norm, hl, hz]) (l0, z) (by simp [hz])
  simpa [dist_eq_norm, Prod.dist_eq] using h1

/-- The filter of admissible perturbations. -/
private noncomputable def Fl (B : ℝ) : Filter (ℂ × ℂ) :=
  (𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ)) ⊓ 𝓟 {x | ‖x.1 - p.l0‖ * ‖p.W x.2‖ ≤ B}

/-- Relative displacement of the `q`-th iterate. -/
private noncomputable def et (x : ℂ × ℂ) : ℂ := (x.1 ^ p.q)⁻¹ * (x.2 * E p.q x)

private theorem Fl_le (B : ℝ) : p.Fl B ≤ 𝓝 (p.l0, 0) := by
  refine inf_le_left.trans ?_
  rw [nhds_prod_eq]
  exact Filter.prod_mono le_rfl nhdsWithin_le_nhds

private theorem tendsto_et (B : ℝ) : Tendsto p.et (p.Fl B) (𝓝 0) := by
  have h : ContinuousAt p.et (p.l0, 0) := by
    unfold et
    refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ p.l0_ne)) ?_
    exact continuousAt_snd.mul (contDiff_E p.q).continuous.continuousAt
  have h2 : p.et (p.l0, 0) = 0 := by simp [et]
  have := h.tendsto.mono_left (p.Fl_le B)
  rwa [h2] at this

private theorem ev_ne (B : ℝ) : ∀ᶠ x in p.Fl B, x.2 ≠ 0 := by
  refine Filter.Eventually.filter_mono inf_le_left ?_
  exact (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)).prod_inr _

private theorem tendsto_W_et (B : ℝ) :
    Tendsto (fun x => -(p.q : ℂ) * (p.W x.2 * p.et x)) (p.Fl B) (𝓝 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_lip_E p.q p.l0
  -- the part coming from the parabolic map
  have h1 : Tendsto (fun x : ℂ × ℂ => (x.1 ^ p.q)⁻¹ * (1 + x.2 * p.G.eval x.2 / p.A))
      (p.Fl B) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℂ × ℂ => (x.1 ^ p.q)⁻¹ * (1 + x.2 * p.G.eval x.2 / p.A))
        (p.l0, 0) := by
      refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ p.l0_ne)) ?_
      have : Continuous fun x : ℂ × ℂ => p.G.eval x.2 := p.G.continuous.comp continuous_snd
      exact (continuous_const.add ((continuous_snd.mul this).div_const _)).continuousAt
    have := hc.tendsto.mono_left (p.Fl_le B)
    simpa [p.hl.pow_eq_one] using this
  -- the part coming from the perturbation
  have h2 : Tendsto (fun x : ℂ × ℂ => (x.1 ^ p.q)⁻¹ *
      (-(p.q : ℂ) * p.W x.2 * x.2 * (E p.q x - E p.q (p.l0, x.2)))) (p.Fl B) (𝓝 0) := by
    have h3 : Tendsto (fun x : ℂ × ℂ => (x.1 ^ p.q)⁻¹) (p.Fl B) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℂ × ℂ => (x.1 ^ p.q)⁻¹) (p.l0, 0) :=
        ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ p.l0_ne)
      have := hc.tendsto.mono_left (p.Fl_le B)
      simpa [p.hl.pow_eq_one] using this
    have h4 : Tendsto (fun x : ℂ × ℂ => p.q * C * B * ‖x.2‖) (p.Fl B) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℂ × ℂ => p.q * C * B * ‖x.2‖) (p.l0, 0) := by fun_prop
      have := hc.tendsto.mono_left (p.Fl_le B)
      simpa using this
    have h5 : Tendsto (fun x : ℂ × ℂ =>
        -(p.q : ℂ) * p.W x.2 * x.2 * (E p.q x - E p.q (p.l0, x.2))) (p.Fl B) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h4
      have h6 : ∀ᶠ x : ℂ × ℂ in p.Fl B, ‖x.1 - p.l0‖ ≤ 1 ∧ ‖x.2‖ ≤ 1 := by
        refine Filter.Eventually.filter_mono (p.Fl_le B) ?_
        have : closedBall p.l0 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 (p.l0, (0 : ℂ)) :=
          prod_mem_nhds (closedBall_mem_nhds _ one_pos) (closedBall_mem_nhds _ one_pos)
        filter_upwards [this] with x hx
        simpa [dist_eq_norm] using hx
      have h7 : ∀ᶠ x : ℂ × ℂ in p.Fl B, ‖x.1 - p.l0‖ * ‖p.W x.2‖ ≤ B :=
        mem_inf_of_right (mem_principal_self _)
      filter_upwards [h6, h7] with x h6 h7
      have h8 := hC x.1 x.2 h6.1 h6.2
      simp only [norm_mul, norm_neg, Complex.norm_natCast]
      calc (p.q : ℝ) * ‖p.W x.2‖ * ‖x.2‖ * ‖E p.q x - E p.q (p.l0, x.2)‖
          ≤ p.q * ‖p.W x.2‖ * ‖x.2‖ * (C * ‖x.1 - p.l0‖) := by gcongr
        _ = p.q * C * (‖x.1 - p.l0‖ * ‖p.W x.2‖) * ‖x.2‖ := by ring
        _ ≤ p.q * C * B * ‖x.2‖ := by gcongr
    simpa using h3.mul h5
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [p.ev_ne B] with x hx
  have h4 : x.2 * E p.q (p.l0, x.2) = x.2 ^ p.q * (p.A + x.2 * p.G.eval x.2) := by
    have h5 := p.iter_l0 x.2
    rw [iter_eq_E, p.hl.pow_eq_one] at h5
    refine mul_left_cancel₀ hx ?_
    linear_combination h5
  have h5 : -(p.q : ℂ) * p.W x.2 * x.2 ^ p.q = p.A⁻¹ := by
    have := p.q_ne
    have := p.hA
    have := pow_ne_zero p.q hx
    unfold W; field_simp
  have h6 : -(p.q : ℂ) * p.W x.2 * (x.2 * E p.q (p.l0, x.2)) = 1 + x.2 * p.G.eval x.2 / p.A := by
    have := p.hA
    rw [h4, ← mul_assoc, h5]; field_simp
  simp only [et]
  rw [← h6]; ring

/-- One step of the dynamics in the `W` coordinate. -/
private theorem one_step (B ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∃ η : ℝ, 0 < η ∧ ∀ l z : ℂ,
    ‖l - p.l0‖ ≤ η → z ≠ 0 → R ≤ ‖p.W z‖ → ‖l - p.l0‖ * ‖p.W z‖ ≤ B →
    (fl l)^[p.q] z ≠ 0 ∧
      ‖p.W ((fl l)^[p.q] z) - (((l ^ p.q) ^ p.q)⁻¹ * p.W z + 1)‖ ≤ ε := by
  -- the function `x ↦ (1 + x) ^ (-q)` to first order
  have hd : HasDerivAt (fun x : ℂ => ((1 + x) ^ p.q)⁻¹) (-(p.q : ℂ)) 0 := by
    have h1 : HasDerivAt (fun x : ℂ => (1 + x) ^ p.q) (p.q : ℂ) 0 := by
      have := ((hasDerivAt_id' (0 : ℂ)).const_add 1).fun_pow p.q
      simpa using this
    have := h1.fun_inv (by simp)
    simpa using this
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℂ → ℂ, Tendsto ρ (𝓝 0) (𝓝 0) ∧
      ∀ x, ((1 + x) ^ p.q)⁻¹ = 1 - p.q * x + x * ρ x := by
    refine ⟨fun x => dslope (fun x : ℂ => ((1 + x) ^ p.q)⁻¹) 0 x + p.q, ?_, fun x => ?_⟩
    · have h1 : ContinuousAt (dslope (fun x : ℂ => ((1 + x) ^ p.q)⁻¹) 0) 0 :=
        continuousAt_dslope_same.2 hd.differentiableAt
      have h2 := (h1.fun_add (continuousAt_const (y := (p.q : ℂ)))).tendsto
      rw [dslope_same, hd.deriv, neg_add_cancel] at h2
      exact h2
    · have := sub_smul_dslope (fun x : ℂ => ((1 + x) ^ p.q)⁻¹) 0 x
      simp only [sub_zero, smul_eq_mul, add_zero, one_pow, inv_one] at this
      linear_combination -this
  have hm : Tendsto (fun x : ℂ × ℂ => ((x.1 ^ p.q) ^ p.q)⁻¹) (p.Fl B) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℂ × ℂ => ((x.1 ^ p.q) ^ p.q)⁻¹) (p.l0, 0) :=
      ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ (pow_ne_zero _ p.l0_ne))
    have := hc.tendsto.mono_left (p.Fl_le B)
    simpa [p.hl.pow_eq_one] using this
  have h1 := p.tendsto_W_et B
  have h2 := hρ0.comp (p.tendsto_et B)
  have h3 : Tendsto (fun x : ℂ × ℂ => ((x.1 ^ p.q) ^ p.q)⁻¹ * (-(p.q : ℂ) * (p.W x.2 * p.et x)) +
      ((x.1 ^ p.q) ^ p.q)⁻¹ * (-(p.q : ℂ) * (p.W x.2 * p.et x)) * (-(p.q : ℂ))⁻¹ * ρ (p.et x) - 1)
      (p.Fl B) (𝓝 0) := by
    have := ((hm.mul h1).add (((hm.mul h1).mul_const (-(p.q : ℂ))⁻¹).mul h2)).sub_const 1
    simpa using this
  have h4 : ∀ᶠ x in p.Fl B, x.1 ≠ 0 := by
    refine Filter.Eventually.filter_mono (p.Fl_le B) ?_
    exact continuousAt_fst.eventually_ne p.l0_ne
  have h5 : ∀ᶠ x in p.Fl B, 1 + p.et x ≠ 0 := by
    have : Tendsto (fun x => 1 + p.et x) (p.Fl B) (𝓝 1) := by
      simpa using (p.tendsto_et B).const_add 1
    exact this.eventually_ne one_ne_zero
  have h6 : ∀ᶠ x : ℂ × ℂ in p.Fl B, (fl x.1)^[p.q] x.2 ≠ 0 ∧
      ‖p.W ((fl x.1)^[p.q] x.2) - (((x.1 ^ p.q) ^ p.q)⁻¹ * p.W x.2 + 1)‖ ≤ ε := by
    have h7 := (tendsto_zero_iff_norm_tendsto_zero.1 h3).eventually_le_const hε
    filter_upwards [h4, h5, h7, p.ev_ne B] with x h4 h5 h7 h8
    have h9 : (fl x.1)^[p.q] x.2 = x.1 ^ p.q * x.2 * (1 + p.et x) := by
      have := pow_ne_zero p.q h4
      rw [iter_eq_E, et]; field_simp
    refine ⟨by rw [h9]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h4) h8) h5, ?_⟩
    have h10 : p.W ((fl x.1)^[p.q] x.2) =
        ((x.1 ^ p.q) ^ p.q)⁻¹ * p.W x.2 * ((1 + p.et x) ^ p.q)⁻¹ := by
      rw [h9]; simp only [W, mul_pow, mul_inv]; ring
    have h11 := p.q_ne
    refine le_of_eq_of_le ?_ h7
    congr 1
    rw [h10, hρ]; field_simp; ring
  rw [Fl, eventually_inf_principal, eventually_prod_iff] at h6
  obtain ⟨pa, hpa, pb, hpb, h7⟩ := h6
  obtain ⟨η, hη, h8⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  rw [eventually_nhdsWithin_iff] at hpb
  obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  obtain ⟨R, hR, h10⟩ := p.exists_norm_lt hδ
  refine ⟨R, hR, η / 2, half_pos hη, fun l z hl hz hR' hB => ?_⟩
  refine h7 (h8 l ?_) (h9 z ?_ hz) hB
  · rw [mem_ball, dist_eq_norm]; linarith
  · rw [mem_ball_zero_iff]; exact h10 z hR'

end Par

end

/-! ### Nearly translating orbits and the attracted region -/

section
open Function Metric Set Filter Topology

private theorem norm_add_nat_ge {a : ℂ} (h : -‖a‖ / 2 ≤ a.re) (t : ℝ) (ht : 0 ≤ t) :
    (‖a‖ + t) / 2 ≤ ‖a + t‖ := by
  have h1 : ‖a + t‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * a.re + t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
    ring
  have h2 : ((‖a‖ + t) / 2) ^ 2 ≤ ‖a + t‖ ^ 2 := by
    rw [h1]
    nlinarith [sq_nonneg (‖a‖ - t), norm_nonneg a]
  exact abs_le_of_sq_le_sq' h2 (norm_nonneg _) |>.2

/-- Orbits of near translations. -/
private theorem seq_near {R ε : ℝ} (hR : 0 < R) (hε : ε ≤ 1 / 10) {U : ℕ → ℂ}
    (h : ∀ i, R ≤ ‖U i‖ → ‖U (i + 1) - (U i + 1)‖ ≤ ε) (h0 : 4 * R ≤ ‖U 0‖)
    (hre : -‖U 0‖ / 2 ≤ (U 0).re) (i : ℕ) :
    ‖U i - (U 0 + i)‖ ≤ ε * i ∧ (‖U 0‖ + i) / 4 ≤ ‖U i‖ := by
  have key : ∀ i : ℕ, ‖U i - (U 0 + i)‖ ≤ ε * i → (‖U 0‖ + i) / 4 ≤ ‖U i‖ := by
    intro i hi
    have h1 := norm_add_nat_ge hre i (Nat.cast_nonneg i)
    have h2 : ‖U 0 + ((i : ℝ) : ℂ)‖ ≤ ‖U i‖ + ‖U i - (U 0 + i)‖ := by
      rw [norm_sub_rev (U i)]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; push_cast; ring
    have h3 : ε * i ≤ 1 / 10 * i := by gcongr
    have := norm_nonneg (U 0)
    linarith
  induction i with
  | zero => simpa using by have := norm_nonneg (U 0); linarith
  | succ i ih =>
    have h1 := h i (by have := ih.2; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
    have h2 : ‖U (i + 1) - (U 0 + (i + 1 : ℕ))‖ ≤ ε * (i + 1 : ℕ) := by
      calc ‖U (i + 1) - (U 0 + (i + 1 : ℕ))‖
          = ‖(U (i + 1) - (U i + 1)) + (U i - (U 0 + i))‖ := by congr 1; push_cast; ring
        _ ≤ ε + ε * i := (norm_add_le _ _).trans (add_le_add h1 ih.1)
        _ = _ := by push_cast; ring
    exact ⟨h2, key _ h2⟩

/-- A near translation has arbitrarily large terms close in relative error to positive reals. -/
private theorem seq_asymp {U : ℕ → ℂ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (h1 : ∀ i, R₁ ≤ ‖U i‖ → ‖U (i + 1) - (U i + 1)‖ ≤ 1 / 10)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R, 0 < R ∧ ∀ i, R ≤ ‖U i‖ → ‖U (i + 1) - (U i + 1)‖ ≤ ε)
    (h0 : 4 * R₁ ≤ ‖U 0‖) (hre : -‖U 0‖ / 2 ≤ (U 0).re) (ε R : ℝ) (hε : 0 < ε) :
    ∃ i : ℕ, ∃ a : ℝ, R ≤ a ∧ 0 < a ∧ ‖U i - a‖ ≤ ε * a := by
  obtain ⟨R₂, hR₂, h2⟩ := h (min (ε / 2) (1 / 10)) (by positivity)
  have hs := seq_near hR₁ le_rfl h1 h0 hre
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (16 * R₂ + 2 * ‖U 0‖)
  have h3 : 4 * R₂ ≤ ‖U i₀‖ := by
    have := (hs i₀).2; have := norm_nonneg (U 0); linarith
  have h4 : -‖U i₀‖ / 2 ≤ (U i₀).re := by
    have h5 := (hs i₀).1
    have h6 := (Complex.abs_re_le_norm (U i₀ - (U 0 + i₀))).trans h5
    have h7 := abs_le.1 h6
    have h8 := abs_le.1 (Complex.abs_re_le_norm (U 0))
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re] at h7
    have := norm_nonneg (U 0); have := norm_nonneg (U i₀)
    linarith
  have hs2 := seq_near (U := fun j => U (i₀ + j)) hR₂ (min_le_right _ _)
    (fun i hi => h2 (i₀ + i) hi) h3 h4
  obtain ⟨j, hj⟩ := exists_nat_ge (max (max R 1) (2 * ‖U i₀‖ / ε))
  have hj1 : max R 1 ≤ j := (le_max_left _ _).trans hj
  refine ⟨i₀ + j, j, (le_max_left _ _).trans hj1, one_pos.trans_le ((le_max_right _ _).trans hj1),
    ?_⟩
  have h5 := (hs2 j).1
  have h6 : 2 * ‖U i₀‖ / ε ≤ j := (le_max_right _ _).trans hj
  rw [div_le_iff₀ hε] at h6
  have h7 : min (ε / 2) (1 / 10) * (j : ℝ) ≤ ε / 2 * j := by gcongr; exact min_le_left _ _
  calc ‖U (i₀ + j) - ((j : ℝ) : ℂ)‖ = ‖(U (i₀ + j) - (U (i₀ + 0) + j)) + U i₀‖ := by
        congr 1; push_cast; ring_nf
    _ ≤ ε / 2 * j + ‖U i₀‖ := (norm_add_le _ _).trans (by gcongr; exact h5.trans h7)
    _ ≤ ε * j := by linarith

namespace Par
variable (p : Par)

private theorem one_step_l0 (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, z ≠ 0 → R ≤ ‖p.W z‖ →
    (fl p.l0)^[p.q] z ≠ 0 ∧ ‖p.W ((fl p.l0)^[p.q] z) - (p.W z + 1)‖ ≤ ε := by
  obtain ⟨R, hR, η, hη, h⟩ := p.one_step 0 ε hε
  refine ⟨R, hR, fun z hz hR' => ?_⟩
  have := h p.l0 z (by simpa using hη.le) hz hR' (by simp)
  simpa [p.hl.pow_eq_one] using this

/-- A radius beyond which the return map is within `1 / 10` of a translation. -/
private noncomputable def R₁ : ℝ := (p.one_step_l0 (1 / 10) (by norm_num)).choose

private theorem R₁_pos : 0 < p.R₁ := (p.one_step_l0 (1 / 10) (by norm_num)).choose_spec.1

private theorem R₁_spec {z : ℂ} (hz : z ≠ 0) (h : p.R₁ ≤ ‖p.W z‖) :
    (fl p.l0)^[p.q] z ≠ 0 ∧ ‖p.W ((fl p.l0)^[p.q] z) - (p.W z + 1)‖ ≤ 1 / 10 :=
  (p.one_step_l0 (1 / 10) (by norm_num)).choose_spec.2 z hz h

/-- The region attracted to the parabolic point. -/
private def At : Set ℂ := {z | z ≠ 0 ∧ 4 * p.R₁ ≤ ‖p.W z‖ ∧ -‖p.W z‖ / 2 ≤ (p.W z).re}

private theorem At_orbit {z : ℂ} (hz : z ∈ p.At) (i : ℕ) : (fl p.l0)^[p.q * i] z ≠ 0 ∧
    ‖p.W ((fl p.l0)^[p.q * i] z) - (p.W z + i)‖ ≤ 1 / 10 * i ∧
    (‖p.W z‖ + i) / 4 ≤ ‖p.W ((fl p.l0)^[p.q * i] z)‖ := by
  -- the coordinate estimate needs the orbit to stay away from the fixed point
  have hR := p.R₁_pos
  have key : ∀ n, ∀ i ≤ n, (fl p.l0)^[p.q * i] z ≠ 0 ∧
      ‖p.W ((fl p.l0)^[p.q * i] z) - (p.W z + i)‖ ≤ 1 / 10 * i ∧
      (‖p.W z‖ + i) / 4 ≤ ‖p.W ((fl p.l0)^[p.q * i] z)‖ := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      have := norm_nonneg (p.W z)
      simpa [hz.1] using by linarith
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact ih i (by omega)
      obtain rfl : i = n + 1 := by omega
      obtain ⟨h1, h2, h3⟩ := ih n le_rfl
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h4 := p.R₁_spec h1 (by have := hz.2.1; linarith)
      rw [← iterate_add_apply, show p.q + p.q * n = p.q * (n + 1) by ring] at h4
      refine ⟨h4.1, ?_⟩
      have h5 : ‖p.W ((fl p.l0)^[p.q * (n + 1)] z) - (p.W z + (n + 1 : ℕ))‖ ≤
          1 / 10 * (n + 1 : ℕ) := by
        calc _ = ‖(p.W ((fl p.l0)^[p.q * (n + 1)] z) - (p.W ((fl p.l0)^[p.q * n] z) + 1)) +
              (p.W ((fl p.l0)^[p.q * n] z) - (p.W z + n))‖ := by congr 1; push_cast; ring
          _ ≤ 1 / 10 + 1 / 10 * n := (norm_add_le _ _).trans (add_le_add h4.2 h2)
          _ = _ := by push_cast; ring
      refine ⟨h5, ?_⟩
      have h6 := norm_add_nat_ge hz.2.2 (n + 1 : ℕ) (Nat.cast_nonneg _)
      have h7 : ‖p.W z + (((n + 1 : ℕ) : ℝ) : ℂ)‖ ≤ ‖p.W ((fl p.l0)^[p.q * (n + 1)] z)‖ +
          ‖p.W ((fl p.l0)^[p.q * (n + 1)] z) - (p.W z + (n + 1 : ℕ))‖ := by
        rw [norm_sub_rev (p.W ((fl p.l0)^[p.q * (n + 1)] z))]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; push_cast; ring
      have := norm_nonneg (p.W z)
      push_cast at *
      linarith
  exact key i i le_rfl

private theorem At_ne_zero {z : ℂ} (hz : z ∈ p.At) (n : ℕ) : (fl p.l0)^[n] z ≠ 0 := by
  intro h
  have h1 := (p.At_orbit hz n).1
  have h2 : p.q * n = (p.q * n - n) + n := by
    have : n ≤ p.q * n := Nat.le_mul_of_pos_left _ p.q_pos
    omega
  rw [h2, iterate_add_apply, h, iter_zero] at h1
  exact h1 rfl

private theorem At_asymp {z : ℂ} (hz : z ∈ p.At) (ε R : ℝ) (hε : 0 < ε) :
    ∃ i : ℕ, ∃ a : ℝ, R ≤ a ∧ 0 < a ∧ ‖p.W ((fl p.l0)^[p.q * i] z) - a‖ ≤ ε * a := by
  have hs : ∀ i, (fl p.l0)^[p.q * (i + 1)] z = (fl p.l0)^[p.q] ((fl p.l0)^[p.q * i] z) := by
    intro i; rw [← iterate_add_apply]; congr 2; ring
  refine seq_asymp (U := fun i => p.W ((fl p.l0)^[p.q * i] z)) p.R₁_pos ?_ ?_
    (by simpa using hz.2.1)
    (by simpa using hz.2.2) ε R hε
  · intro i hi
    rw [hs]; exact (p.R₁_spec (p.At_orbit hz i).1 hi).2
  · intro ε hε
    obtain ⟨R, hR, h⟩ := p.one_step_l0 ε hε
    refine ⟨R, hR, fun i hi => ?_⟩
    rw [hs]; exact (h _ (p.At_orbit hz i).1 hi).2

/-- Right inverse branch of `W` off `0`, depending on a root `b` of `-(q * A)`. -/
private noncomputable def chi (b w : ℂ) : ℂ := (b * Complex.exp (Complex.log w / p.q))⁻¹

private theorem chi_ne {b : ℂ} (hb : b ^ p.q = -(p.q * p.A)) (w : ℂ) : p.chi b w ≠ 0 := by
  refine inv_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _))
  rintro rfl
  rw [zero_pow p.q_pos.ne'] at hb
  exact mul_ne_zero p.q_ne p.hA (neg_eq_zero.1 hb.symm)

private theorem exp_pow {w : ℂ} (hw : w ≠ 0) : Complex.exp (Complex.log w / p.q) ^ p.q = w := by
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ p.q_ne, Complex.exp_log hw]

private theorem W_chi {b w : ℂ} (hb : b ^ p.q = -(p.q * p.A)) (hw : w ≠ 0) : p.W (p.chi b w) =
    w := by
  have := p.q_ne
  have := p.hA
  rw [W, chi, inv_pow, mul_pow, p.exp_pow hw, hb]; field_simp

private theorem differentiableAt_chi {b w : ℂ} (hb : b ^ p.q = -(p.q * p.A))
    (hw : w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (p.chi b) w := by
  refine DifferentiableAt.inv ?_ fun h => p.chi_ne hb w (by rw [chi, h, inv_zero])
  exact (((Complex.differentiableAt_log hw).div_const _).cexp).const_mul b

private theorem differentiableAt_W {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ p.W z := by
  refine (DifferentiableAt.inv (by fun_prop) ?_).neg
  exact mul_ne_zero (mul_ne_zero p.q_ne p.hA) (pow_ne_zero _ hz)

/-- Every nonzero point is in the image of a branch `chi`. -/
private theorem exists_chi {z : ℂ} (hz : z ≠ 0) : ∃ b : ℂ, b ^ p.q = -(p.q * p.A) ∧
    p.chi b (p.W z) = z := by
  have hW := p.W_ne hz
  have he := Complex.exp_ne_zero (Complex.log (p.W z) / p.q)
  refine ⟨(z * Complex.exp (Complex.log (p.W z) / p.q))⁻¹, ?_, ?_⟩
  · have := p.q_ne
    have := p.hA
    have := pow_ne_zero p.q hz
    rw [inv_pow, mul_pow, p.exp_pow hW, W]; field_simp
  · rw [chi]; field_simp

end Par

end

/-! ### The critical orbit enters the attracted region -/

section
open Function Metric Set Filter Topology
namespace Par
variable (p : Par)

private theorem mem_slit_of_re {w : ℂ} (h : 0 < w.re) : w ∈ Complex.slitPlane := Or.inl h

/-- The branch `chi` takes values in the attracted region on a right half plane. -/
private theorem chi_mem_At {b w : ℂ} (hb : b ^ p.q = -(p.q * p.A)) (hw : 4 * p.R₁ ≤ w.re) :
    p.chi b w ∈ p.At := by
  have hR := p.R₁_pos
  have h0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  refine ⟨p.chi_ne hb w, ?_, ?_⟩
  · rw [p.W_chi hb h0]; exact hw.trans (Complex.re_le_norm w)
  · rw [p.W_chi hb h0]; have := norm_nonneg w; linarith

private theorem deriv_W_chi {b w : ℂ} (hb : b ^ p.q = -(p.q * p.A)) (hw : 0 < w.re) :
    deriv p.W (p.chi b w) * deriv (p.chi b) w = 1 := by
  have h1 := (p.differentiableAt_W (p.chi_ne hb w)).hasDerivAt
  have h2 := (p.differentiableAt_chi hb (mem_slit_of_re hw)).hasDerivAt
  have h3 := h1.comp w h2
  refine h3.unique ((hasDerivAt_id w).congr_of_eventuallyEq ?_)
  have : ∀ᶠ y in 𝓝 w, 0 < y.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw)
  filter_upwards [this] with y hy
  exact p.W_chi hb (by rintro rfl; simp at hy)

private theorem At_orbit_fine (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ p.At, ∀ i : ℕ,
    ‖p.W ((fl p.l0)^[p.q * i] z) - (p.W z + i)‖ ≤ C + ε * i := by
  obtain ⟨R, hR, h⟩ := p.one_step_l0 ε hε
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (4 * R)
  refine ⟨1 / 10 * i₀, by positivity, fun z hz i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rcases Nat.lt_or_ge i i₀ with h1 | h1
    · have h2 := (p.At_orbit hz (i + 1)).2.1
      have h3 : ((i + 1 : ℕ) : ℝ) ≤ i₀ := by exact_mod_cast h1
      have h4 : 0 ≤ ε * ((i + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have h2 := p.At_orbit hz i
      have h3 : (i₀ : ℝ) ≤ i := by exact_mod_cast h1
      have h4 := h _ h2.1 (by have := norm_nonneg (p.W z); linarith [h2.2.2])
      rw [← iterate_add_apply, show p.q + p.q * i = p.q * (i + 1) by ring] at h4
      calc _ = ‖(p.W ((fl p.l0)^[p.q * (i + 1)] z) - (p.W ((fl p.l0)^[p.q * i] z) + 1)) +
              (p.W ((fl p.l0)^[p.q * i] z) - (p.W z + i))‖ := by congr 1; push_cast; ring
        _ ≤ ε + (1 / 10 * i₀ + ε * i) := (norm_add_le _ _).trans (add_le_add h4.2 ih)
        _ = _ := by push_cast; ring

/-- The critical orbit of the parabolic map enters the attracted region. -/
private theorem crit_enters : ∃ n, (fl p.l0)^[n] (-p.l0 / 2) ∈ p.At := by
  by_contra hc
  push Not at hc
  have hR₁ := p.R₁_pos
  obtain ⟨Rd, hRd, hd⟩ := p.exists_norm_lt one_pos
  obtain ⟨b0, hb0⟩ := IsAlgClosed.exists_pow_nat_eq (-(p.q * p.A)) p.q_pos
  set a0 : ℝ := 8 * (p.R₁ + Rd) with ha0
  have ha0pos : 0 < a0 := by positivity
  have hl0 : ‖p.l0‖ ≤ 3 / 2 := by rw [p.norm_l0]; norm_num
  have hdisc : ∀ w ∈ ball (a0 : ℂ) (a0 / 2), 4 * p.R₁ ≤ w.re := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (w - a0)).trans hw.le)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  set z0 := p.chi b0 a0 with hz0
  have hz0At : z0 ∈ p.At := p.chi_mem_At hb0 (by simp; linarith)
  have hWz0 : p.W z0 = a0 := p.W_chi hb0 (by exact_mod_cast ha0pos.ne')
  set κ := ‖deriv (p.chi b0) a0‖ with hκ
  have hκpos : 0 < κ := by
    refine norm_pos_iff.2 fun h => ?_
    have := p.deriv_W_chi hb0 (w := a0) (by simpa using ha0pos)
    rw [h, mul_zero] at this
    exact zero_ne_one this
  obtain ⟨C, hC0, hC⟩ := p.At_orbit_fine (κ * a0 / 192) (by positivity)
  -- the main inequality
  have main : ∀ n : ℕ, 1 ≤ n → κ ≤ 12 / n * (1 + (C + κ * a0 / 192 * n) / (a0 / 4)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set zn := (fl p.l0)^[p.q * n] z0 with hzn
    obtain ⟨hzn0, hzn1, -⟩ := p.At_orbit hz0At n
    obtain ⟨b, hb, hbz⟩ := p.exists_chi hzn0
    set wn := p.W zn with hwn
    rw [hWz0] at hzn1
    have hDn : ∀ w ∈ ball wn (n / 2), a0 ≤ w.re := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have h1 := abs_le.1 ((Complex.abs_re_le_norm (w - wn)).trans hw.le)
      have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hzn1)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at h1 h2
      linarith
    have hchi : DifferentiableOn ℂ (p.chi b) (ball wn (n / 2)) := fun w hw =>
      (p.differentiableAt_chi hb
        (mem_slit_of_re (ha0pos.trans_le (hDn w hw)))).differentiableWithinAt
    obtain ⟨T, hT, hT0, hTn⟩ := lift_avoid (l := p.l0) (half_pos hn0) hchi (n := p.q * n) (x := z0)
      hbz.symm (fun i _ _ w hw h => hc i (h ▸ p.chi_mem_At hb (by have := hDn w hw; linarith)))
    have hT3 : ∀ w ∈ ball wn (n / 2), ‖T w‖ ≤ 3 := by
      intro w hw
      refine norm_le_of_iter_le hl0 le_rfl (n := p.q * n) ?_
      rw [hTn w hw]
      have h1 := hDn w hw
      have h2 : w ≠ 0 := by rintro rfl; simp at h1; linarith
      have := hd (p.chi b w) (by
        rw [p.W_chi hb h2]; exact le_trans (by linarith) (h1.trans (Complex.re_le_norm w)))
      linarith
    have hsub : closedBall wn (n / 4 : ℝ) ⊆ ball wn (n / 2) := closedBall_subset_ball (by linarith)
    have hTd : ‖deriv T wn‖ ≤ 3 / (n / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        ((hT.mono hsub).diffContOnCl_ball Subset.rfl)
        fun w hw => hT3 w (hsub (sphere_subset_closedBall hw))
    -- the coordinate version of the iterate
    let Φ : ℂ → ℂ := fun w => p.W ((fl p.l0)^[p.q * n] (p.chi b0 w))
    have hΦ : ∀ w ∈ ball (a0 : ℂ) (a0 / 2), DifferentiableAt ℂ Φ w := by
      intro w hw
      have h1 := hdisc w hw
      have h2 := (p.At_orbit (p.chi_mem_At hb0 h1) n).1
      have h3 : DifferentiableAt ℂ ((fl p.l0)^[p.q * n] ∘ p.chi b0) w :=
        (differentiable_iter p.l0 (p.q * n)).differentiableAt.comp w
          (p.differentiableAt_chi hb0 (mem_slit_of_re (by linarith)))
      have h4 : DifferentiableAt ℂ (p.W ∘ ((fl p.l0)^[p.q * n] ∘ p.chi b0)) w :=
        DifferentiableAt.comp w (p.differentiableAt_W h2) h3
      exact h4
    have hsub2 : closedBall (a0 : ℂ) (a0 / 4) ⊆ ball (a0 : ℂ) (a0 / 2) :=
      closedBall_subset_ball (by linarith)
    have hΦd : ‖deriv (fun w => Φ w - (w + n)) a0‖ ≤ (C + κ * a0 / 192 * n) / (a0 / 4) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
      · refine DifferentiableOn.diffContOnCl_ball (U := closedBall (a0 : ℂ) (a0 / 4)) ?_ Subset.rfl
        exact fun w hw => ((hΦ w (hsub2 hw)).sub (by fun_prop)).differentiableWithinAt
      · intro w hw
        have h1 := hdisc w (hsub2 (sphere_subset_closedBall hw))
        have h2 := hC _ (p.chi_mem_At hb0 h1) n
        rwa [p.W_chi hb0 (by rintro rfl; simp at h1; linarith)] at h2
    have ha0mem : (a0 : ℂ) ∈ ball (a0 : ℂ) (a0 / 2) := mem_ball_self (half_pos ha0pos)
    have hΦ1 : ‖deriv Φ a0‖ ≤ 1 + (C + κ * a0 / 192 * n) / (a0 / 4) := by
      have h1 : HasDerivAt (fun w => Φ w - (w + n)) (deriv Φ a0 - 1) a0 :=
        (hΦ _ ha0mem).hasDerivAt.sub ((hasDerivAt_id' _).add_const _)
      rw [h1.deriv] at hΦd
      calc ‖deriv Φ a0‖ = ‖1 + (deriv Φ a0 - 1)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; gcongr)
    -- chain rules
    have hwnre : 0 < wn.re := ha0pos.trans_le (hDn wn (mem_ball_self (half_pos hn0)))
    have hc1 : deriv (fl p.l0)^[p.q * n] z0 * deriv T wn = deriv (p.chi b) wn := by
      have h1 : HasDerivAt (fl p.l0)^[p.q * n] (deriv (fl p.l0)^[p.q * n] z0) (T wn) := by
        rw [hT0]; exact (differentiable_iter _ _).differentiableAt.hasDerivAt
      have hmem := ball_mem_nhds wn (half_pos hn0)
      have h2 := h1.comp wn (hT.differentiableAt hmem).hasDerivAt
      have h3 := (p.differentiableAt_chi hb (mem_slit_of_re hwnre)).hasDerivAt
      exact h2.unique (h3.congr_of_eventuallyEq (eventually_of_mem hmem hTn))
    have hc2 : deriv Φ a0 = deriv p.W zn * (deriv (fl p.l0)^[p.q * n] z0 *
        deriv (p.chi b0) a0) := by
      have h1 : HasDerivAt (fl p.l0)^[p.q * n] (deriv (fl p.l0)^[p.q * n] z0) (p.chi b0 a0) :=
        (differentiable_iter _ _).differentiableAt.hasDerivAt
      have h2 := h1.comp (a0 : ℂ) (p.differentiableAt_chi hb0
        (mem_slit_of_re (by simpa using ha0pos))).hasDerivAt
      have h3 : HasDerivAt p.W (deriv p.W zn) (((fl p.l0)^[p.q * n] ∘ p.chi b0) a0) :=
        (p.differentiableAt_W hzn0).hasDerivAt
      exact (h3.comp (a0 : ℂ) h2).deriv
    have hc3 := p.deriv_W_chi hb hwnre
    rw [hbz] at hc3
    have hfin : deriv (p.chi b0) a0 = deriv T wn * deriv Φ a0 := by
      rw [hc2]
      calc deriv (p.chi b0) a0 = (deriv p.W zn * deriv (p.chi b) wn) * deriv (p.chi b0) a0 := by
            rw [hc3, one_mul]
        _ = _ := by rw [← hc1]; ring
    calc κ = ‖deriv T wn‖ * ‖deriv Φ a0‖ := by rw [hκ, hfin, norm_mul]
      _ ≤ 3 / (n / 4) * (1 + (C + κ * a0 / 192 * n) / (a0 / 4)) := by gcongr
      _ = _ := by field_simp; norm_num
  -- contradiction for large `n`
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 * 12 * (1 + 4 * C / a0) / κ))
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := main n hn1
  have h2 := (le_max_right _ _).trans_lt hn
  rw [div_lt_iff₀ hκpos] at h2
  have h3 : 12 / (n : ℝ) * (1 + (C + κ * a0 / 192 * n) / (a0 / 4)) =
      12 * (1 + 4 * C / a0) / n + κ / 4 := by field_simp; ring
  rw [h3] at h1
  have h4 : 12 * (1 + 4 * C / a0) / n ≤ κ / 4 := by
    rw [div_le_iff₀ hn0]; linarith
  linarith

end Par

end

/-! ### Roots of nonvanishing iterates -/

section
open Function Metric Set Filter Topology

/-- Comparing exponential growth rates. -/
private theorem lim_pow_le {a b : ℕ → ℝ} {A B c : ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (ha0 : ∀ n, 0 ≤ a n)
    (h : ∀ᶠ n in atTop, b n ^ N n ≤ c * a n ^ N n) : B ≤ A := by
  by_contra hc
  push Not at hc
  have hA : 0 ≤ A := ge_of_tendsto' ha ha0
  obtain ⟨r, hr1, hr2⟩ := exists_between hc
  obtain ⟨s, hs1, hs2⟩ := exists_between hr2
  have hr : 0 < r := hA.trans_lt hr1
  have h1 : Tendsto (fun n => (s / r) ^ N n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).2 hs1)).comp hN
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h.and ((ha.eventually_le_const hr1).and
    ((hb.eventually_const_le hs2).and (h1.eventually_gt_atTop |c|)))).exists
  have h2 : s ^ N n ≤ |c| * r ^ N n := by
    calc s ^ N n ≤ b n ^ N n := by gcongr; exact (hr.trans hs1).le
      _ ≤ c * a n ^ N n := hn1
      _ ≤ |c| * a n ^ N n := by gcongr; exacts [pow_nonneg (ha0 n) _, le_abs_self c]
      _ ≤ |c| * r ^ N n := by gcongr; exact ha0 n
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn4
  linarith

private theorem exists_root_fun {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} {N : ℕ} (hN : N ≠ 0)
    (hg : DifferentiableOn ℂ g (ball c r)) (h0 : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c r) ∧ ∀ z ∈ ball c r, s z ^ N = g z := by
  have hc : c ∈ ball c r := mem_ball_self hr
  obtain ⟨L, hL, -, hLe⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    c r g hg h0 (Complex.log (g c)) (Complex.exp_log (h0 c hc)) hc
  refine ⟨fun z => Complex.exp (L z / N), (hL.div_const _).cexp, fun z hz => ?_⟩
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hN), hLe z hz]

private theorem escape_double {l z : ℂ} (hl : ‖l‖ ≤ 1) (hz : 3 < ‖z‖) (k : ℕ) :
    (2 : ℝ) ^ 2 ^ k ≤ ‖(fl l)^[k] z‖ - 1 := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [iterate_succ_apply']
    set u := (fl l)^[k] z
    have h1 : (2 : ℝ) ≤ 2 ^ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
    have h2 : ‖u‖ * (‖u‖ - 1) ≤ ‖fl l u‖ := by
      have : fl l u = u * (u + l) := by simp only [fl]; ring
      rw [this, norm_mul]
      have := norm_sub_norm_le u (-l)
      simp only [norm_neg, sub_neg_eq_add] at this
      gcongr; linarith
    rw [pow_succ, pow_mul]
    nlinarith

namespace Par
variable (p : Par)

private theorem root_lemma {z₁ : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} {P : ℕ → ℂ → ℂ}
    (hP : ∀ n, DifferentiableOn ℂ (P n) (ball z₁ ρ)) (hne : ∀ n, ∀ z ∈ ball z₁ ρ, P n z ≠ 0)
    (hrec : ∀ n, ∀ z ∈ ball z₁ ρ, P (n + 1) z = P n z * ((fl p.l0)^[n] z + p.l0))
    (hfg : ∀ n, ∀ z ∈ ball z₁ ρ, (fl p.l0)^[n] z = g z * P n z)
    (hC : ∀ z ∈ ball z₁ ρ, ‖z‖ + 1 ≤ C) (hP0 : ∀ z ∈ ball z₁ ρ, ‖P 0 z‖ ≤ C)
    (h1 : ∀ n, ‖P n z₁‖ ≤ C) : ∀ z ∈ ball z₁ ρ, z ∈ KJ p.l0 := by
  by_contra hesc
  push Not at hesc
  obtain ⟨z₂, hz₂, hz₂K⟩ := hesc
  have hz₁ : z₁ ∈ ball z₁ ρ := mem_ball_self hρ
  have hl := p.norm_l0
  have hC1 : 1 ≤ C := by have := hC z₁ hz₁; have := norm_nonneg z₁; linarith
  have hN : ∀ n : ℕ, 2 ^ n ≠ 0 := fun n => by positivity
  -- growth of the iterates
  have hgrow : ∀ n, ∀ z ∈ ball z₁ ρ, ‖(fl p.l0)^[n] z‖ + 1 ≤ C ^ 2 ^ n := by
    intro n z hz
    induction n with
    | zero => simpa using hC z hz
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ 2 n, pow_mul]
      set u := (fl p.l0)^[n] z
      have h2 : ‖fl p.l0 u‖ ≤ ‖u‖ + ‖u‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hl, one_mul, norm_pow]
      have := norm_nonneg u
      nlinarith
  have hPb : ∀ n, ∀ z ∈ ball z₁ ρ, ‖P n z‖ ≤ C ^ 2 ^ n := by
    intro n z hz
    induction n with
    | zero => simpa using hP0 z hz
    | succ n ih =>
      rw [hrec n z hz, norm_mul, pow_succ 2 n, pow_mul, sq]
      have h2 : ‖(fl p.l0)^[n] z + p.l0‖ ≤ C ^ 2 ^ n :=
        (norm_add_le _ _).trans (by rw [hl]; exact hgrow n z hz)
      gcongr
  choose H hHd hHp using fun n => exists_root_fun hρ (hN n) (hP n) (hne n)
  have hHnorm : ∀ n, ∀ z ∈ ball z₁ ρ, ‖H n z‖ ^ 2 ^ n = ‖P n z‖ := fun n z hz => by
    rw [← norm_pow, hHp n z hz]
  have hHb : ∀ n, ∀ z ∈ ball z₁ ρ, ‖H n z‖ ≤ C := by
    intro n z hz
    refine le_of_pow_le_pow_left₀ (hN n) (by linarith) ?_
    rw [hHnorm n z hz]; exact hPb n z hz
  have hHne : ∀ n, ∀ z ∈ ball z₁ ρ, H n z ≠ 0 := by
    intro n z hz h
    have := hHp n z hz
    rw [h, zero_pow (hN n)] at this
    exact hne n z hz this.symm
  -- extract limits of two consecutive roots
  obtain ⟨φ, hφ, h', -, hh'⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball H hHd
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (by linarith) hHb)
  obtain ⟨ψ, hψ, k, hkd, hk⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball
    (fun n => H (φ n + 1)) (fun n => hHd _)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball (by linarith) fun n => hHb _)
  have hτ : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hh : TendstoLocallyUniformlyOn (fun n => H (φ (ψ n))) h' atTop (ball z₁ ρ) := by
    intro u hu x hx
    obtain ⟨t, ht, h2⟩ := hh' u hu x hx
    exact ⟨t, ht, hψ.tendsto_atTop.eventually h2⟩
  have hhd : DifferentiableOn ℂ h' (ball z₁ ρ) :=
    hh.differentiableOn (Eventually.of_forall fun n => hHd _) isOpen_ball
  have hNt : Tendsto (fun n => 2 ^ φ (ψ n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp hτ
  have hlim : ∀ z ∈ ball z₁ ρ, Tendsto (fun n => ‖H (φ (ψ n)) z‖) atTop (𝓝 ‖h' z‖) :=
    fun z hz => (hh.tendsto_at hz).norm
  have hlimk : ∀ z ∈ ball z₁ ρ, Tendsto (fun n => ‖H (φ (ψ n) + 1) z‖ ^ 2) atTop (𝓝 (‖k z‖ ^ 2)) :=
    fun z hz => ((hk.tendsto_at hz).norm).pow 2
  have hstep : ∀ n, ∀ z ∈ ball z₁ ρ, (‖H (n + 1) z‖ ^ 2) ^ 2 ^ n =
      ‖H n z‖ ^ 2 ^ n * ‖(fl p.l0)^[n] z + p.l0‖ := by
    intro n z hz
    rw [← pow_mul, ← pow_succ', hHnorm _ z hz, hrec n z hz, norm_mul, hHnorm _ z hz]
  -- escaping points
  have hg0 : ∀ z ∈ ball z₁ ρ, z ∉ KJ p.l0 → g z ≠ 0 := by
    intro z hz hzK h
    have := hfg 0 z hz
    rw [h, zero_mul, iterate_zero, id] at this
    exact hzK (this ▸ zero_mem_KJ _)
  have hescn : ∀ z, z ∉ KJ p.l0 → ∃ n₀, ∀ k, (2 : ℝ) ^ 2 ^ k ≤ ‖(fl p.l0)^[n₀ + k] z‖ - 1 := by
    intro z hzK
    simp only [KJ, mem_ofPred_eq, not_forall, not_le] at hzK
    obtain ⟨n₀, hn₀⟩ := hzK
    refine ⟨n₀, fun k => ?_⟩
    rw [add_comm, iterate_add_apply]
    exact escape_double hl.le hn₀ k
  have hbig : ∀ z, z ∉ KJ p.l0 → ∀ᶠ n in atTop, 2 ≤ ‖(fl p.l0)^[n] z‖ := by
    intro z hzK
    obtain ⟨n₀, hn₀⟩ := hescn z hzK
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hn₀ j
    have h2 : (1 : ℝ) ≤ 2 ^ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hU : ∀ z ∈ ball z₁ ρ, z ∉ KJ p.l0 → ‖k z‖ = ‖h' z‖ := by
    intro z hz hzK
    have hgz := norm_pos_iff.2 (hg0 z hz hzK)
    have h2 := (hlim z hz).pow 2
    have h3 : ∀ᶠ n in atTop, ‖g z‖ / 2 * (‖H (φ (ψ n)) z‖ ^ 2) ^ 2 ^ φ (ψ n) ≤
        (‖H (φ (ψ n) + 1) z‖ ^ 2) ^ 2 ^ φ (ψ n) ∧ (‖H (φ (ψ n) + 1) z‖ ^ 2) ^ 2 ^ φ (ψ n) ≤
        2 * ‖g z‖ * (‖H (φ (ψ n)) z‖ ^ 2) ^ 2 ^ φ (ψ n) := by
      filter_upwards [hτ.eventually (hbig z hzK)] with n hn
      set m := φ (ψ n)
      set u := (fl p.l0)^[m] z
      have h4 : ‖u‖ - 1 ≤ ‖u + p.l0‖ := by
        have := norm_sub_norm_le u (-p.l0)
        simpa [hl] using this
      have h5 : ‖u + p.l0‖ ≤ ‖u‖ + 1 := (norm_add_le _ _).trans (by rw [hl])
      have h6 : ‖u‖ = ‖g z‖ * ‖H m z‖ ^ 2 ^ m := by
        rw [hHnorm m z hz, ← norm_mul, ← hfg m z hz]
      have h7 : (‖H m z‖ ^ 2) ^ 2 ^ m = ‖H m z‖ ^ 2 ^ m * ‖H m z‖ ^ 2 ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, sq]
      have h8 : 0 ≤ ‖H m z‖ ^ 2 ^ m := by positivity
      rw [hstep m z hz, h7]
      constructor
      · calc _ = ‖H m z‖ ^ 2 ^ m * (‖u‖ / 2) := by rw [h6]; ring
          _ ≤ _ := by gcongr; linarith
      · calc _ ≤ ‖H m z‖ ^ 2 ^ m * (2 * ‖u‖) := by gcongr; linarith
          _ = _ := by rw [h6]; ring
    have h4 : ‖k z‖ ^ 2 ≤ ‖h' z‖ ^ 2 := lim_pow_le hNt h2 (hlimk z hz) (fun n => by positivity)
      (h3.mono fun n hn => hn.2)
    have h5 : ‖h' z‖ ^ 2 ≤ ‖k z‖ ^ 2 := by
      refine lim_pow_le (c := (‖g z‖ / 2)⁻¹) hNt (hlimk z hz) h2 (fun n => by positivity) ?_
      filter_upwards [h3] with n hn
      rw [le_inv_mul_iff₀ (by positivity)]; exact hn.1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (le_antisymm h4 h5)
  -- at an escaping point the limit is larger than one
  have hz₂1 : 1 < ‖h' z₂‖ := by
    obtain ⟨n₀, hn₀⟩ := hescn z₂ hz₂K
    set r : ℝ := (2 : ℝ) ^ (((2 : ℕ) ^ n₀ : ℕ) : ℝ)⁻¹ with hr
    have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
    have hr2 : r ^ 2 ^ n₀ = 2 := Real.rpow_inv_natCast_pow (by norm_num) (hN n₀)
    refine hr1.trans_le ?_
    refine lim_pow_le (c := ‖g z₂‖) hNt (hlim z₂ hz₂) tendsto_const_nhds
      (fun n => norm_nonneg _) ?_
    filter_upwards [hτ.eventually (eventually_ge_atTop n₀)] with n hn
    set m := φ (ψ n)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
    rw [hHnorm m z₂ hz₂, ← norm_mul, ← hfg m z₂ hz₂]
    have h2 := hn₀ j
    rw [← hj] at h2
    calc r ^ 2 ^ m = 2 ^ 2 ^ j := by rw [hj, pow_add, pow_mul, hr2]
      _ ≤ _ := by linarith
  -- the limits do not vanish
  have hne' : ∀ z ∈ ball z₁ ρ, h' z ≠ 0 :=
    hh.ne_zero_of_exists_ne_zero
      (Eventually.of_forall fun n => hHd _) isOpen_ball (convex_ball _ _).isPreconnected
      (Eventually.of_forall fun n => hHne _)
        ⟨z₂, hz₂, fun h => by rw [h, norm_zero] at hz₂1; linarith⟩
  -- the two limits have the same modulus everywhere
  have hkh : ∀ z ∈ ball z₁ ρ, ‖k z‖ = ‖h' z‖ := by
    have hqd : DifferentiableOn ℂ (fun z => k z / h' z) (ball z₁ ρ) := hkd.div hhd hne'
    have hopen : ∀ᶠ z in 𝓝 z₂, z ∈ ball z₁ ρ ∧ z ∉ KJ p.l0 :=
      (isOpen_ball.mem_nhds hz₂) |> fun h2 => Filter.inter_mem h2
        ((isClosed_KJ p.l0).isOpen_compl.mem_nhds hz₂K)
    have hone : ∀ᶠ z in 𝓝 z₂, ‖k z / h' z‖ = 1 := by
      filter_upwards [hopen] with z hz
      rw [norm_div, hU z hz.1 hz.2, div_self (norm_ne_zero_iff.2 (hne' z hz.1))]
    have hconst : ∀ᶠ z in 𝓝 z₂, k z / h' z = k z₂ / h' z₂ := by
      refine Complex.eventually_eq_of_isLocalMax_norm (f := fun z => k z / h' z) ?_ ?_
      · filter_upwards [hopen, isOpen_ball.mem_nhds hz₂] with z hz _
        exact hqd.differentiableAt (isOpen_ball.mem_nhds hz.1)
      · filter_upwards [hone] with z hz
        simp only [comp_apply, hz, hone.self_of_nhds, le_refl]
    have heq := (hqd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := k z₂ / h' z₂)) (convex_ball _ _).isPreconnected hz₂ hconst
    intro z hz
    have h2 := congrArg norm (heq hz)
    simp only at h2
    rw [hone.self_of_nhds, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hne' z hz))] at h2
    exact h2
  -- the limit has modulus at least one
  have hge : ∀ z ∈ ball z₁ ρ, 1 ≤ ‖h' z‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    obtain ⟨θ, hθ1, hθ2⟩ := exists_between hlt
    have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hθ1.le
    have h2 : Tendsto (fun n => ‖g z‖ * θ ^ 2 ^ φ (ψ n)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ2).comp hNt).const_mul ‖g z‖
      simpa using this
    have h3 : ∀ᶠ n in atTop, ‖(fl p.l0)^[φ (ψ n)] z‖ ≤ 1 / 2 := by
      filter_upwards [(hlim z hz).eventually_le_const hθ1,
        h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hn2
      rw [hfg _ z hz, norm_mul, ← hHnorm _ z hz]
      refine le_trans ?_ hn2
      gcongr
    have h4 : ∀ᶠ n in atTop, 1 / 2 * ‖H (φ (ψ n)) z‖ ^ 2 ^ φ (ψ n) ≤
        (‖H (φ (ψ n) + 1) z‖ ^ 2) ^ 2 ^ φ (ψ n) := by
      filter_upwards [h3] with n hn
      rw [hstep _ z hz, mul_comm]
      gcongr
      have := norm_sub_norm_le p.l0 (-(fl p.l0)^[φ (ψ n)] z)
      rw [norm_neg, sub_neg_eq_add, hl, add_comm p.l0] at this
      linarith
    have h5 : ‖h' z‖ ≤ ‖k z‖ ^ 2 := by
      refine lim_pow_le (c := 2) hNt (hlimk z hz) (hlim z hz) (fun n => by positivity) ?_
      filter_upwards [h4] with n hn
      linarith
    rw [hkh z hz] at h5
    have h6 := norm_pos_iff.2 (hne' z hz)
    nlinarith
  -- the minimum modulus principle
  have h2 : ‖h' z₁‖ ≤ 1 := by
    refine lim_pow_le (c := C) (a := fun _ => 1) hNt tendsto_const_nhds (hlim z₁ hz₁)
      (fun _ => zero_le_one) (Eventually.of_forall fun n => ?_)
    rw [hHnorm _ z₁ hz₁, one_pow, mul_one]; exact h1 _
  have hmax : IsMaxOn (norm ∘ fun z => (h' z)⁻¹) (ball z₁ ρ) z₁ := by
    intro z hz
    simp only [comp_apply, mem_ofPred_eq, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (hne' z₁ hz₁)) (h2.trans (hge z hz))
  have h3 := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected
    isOpen_ball (hhd.inv hne') hz₁ hmax hz₂
  simp only [comp_apply, Pi.inv_apply, norm_inv, const_apply] at h3
  have h4 := inv_injective h3
  linarith

end Par

end

/-! ### Prezeros near the filled Julia set and the target point -/

section
open Function Metric Set Filter Topology

/-- Local inverse branch of `fl l` fixing the origin (an inverse when `l ≠ 0`). -/
private noncomputable def gl (l w : ℂ) : ℂ := l / 2 * ((1 + 4 * w / l ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹) - 1)

private theorem fl_gl {l : ℂ} (hl : l ≠ 0) (w : ℂ) : fl l (gl l w) = w := by
  have h := Complex.cpow_nat_inv_pow (1 + 4 * w / l ^ 2) two_ne_zero
  set s := (1 + 4 * w / l ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹) with hs
  have h1 : fl l (gl l w) = l ^ 2 / 4 * (s ^ 2 - 1) := by
    simp only [fl, gl, ← hs]; ring
  rw [h1, h]; field_simp; ring

private theorem norm_gl_le {l : ℂ} (hl : l ≠ 0) (w : ℂ) : ‖l‖ * ‖gl l w‖ ≤ 2 * ‖w‖ := by
  have h := Complex.cpow_nat_inv_pow (1 + 4 * w / l ^ 2) two_ne_zero
  have hre : 0 ≤ ((1 + 4 * w / l ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹)).re := by
    rcases eq_or_ne (1 + 4 * w / l ^ 2) 0 with h0 | h0
    · rw [h0, Complex.zero_cpow (by simp)]; simp
    · rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
      have h1 := Complex.neg_pi_lt_log_im (1 + 4 * w / l ^ 2)
      have h2 := Complex.log_im_le_pi (1 + 4 * w / l ^ 2)
      have h3 : (Complex.log (1 + 4 * w / l ^ 2) * (((2 : ℕ) : ℂ)⁻¹)).im =
          (Complex.log (1 + 4 * w / l ^ 2)).im / 2 := by
        rw [show (((2 : ℕ) : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal]
        ring
      rw [h3]
      constructor <;> linarith
  set s := (1 + 4 * w / l ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹) with hs
  have h1 : l * gl l w * (s + 1) = 2 * w := by
    have : l * gl l w * (s + 1) = l ^ 2 / 2 * (s ^ 2 - 1) := by
      simp only [gl, ← hs]; ring
    rw [this, h]; field_simp; ring
  have h2 : 1 ≤ ‖s + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h3 := congrArg norm h1
  simp only [norm_mul, Complex.norm_ofNat] at h3
  calc ‖l‖ * ‖gl l w‖ ≤ ‖l‖ * ‖gl l w‖ * ‖s + 1‖ := le_mul_of_one_le_right (by positivity) h2
    _ = _ := h3

private theorem iter_gl {l : ℂ} (hl : l ≠ 0) (n : ℕ) (w : ℂ) : (fl l)^[n] ((gl l)^[n] w) = w :=
  LeftInverse.iterate (f := gl l) (g := fl l) (fl_gl hl) n w

private theorem iter_gl_le {l : ℂ} (hl : l ≠ 0) {n m : ℕ} (h : n ≤ m) (w : ℂ) :
    (fl l)^[n] ((gl l)^[m] w) = (gl l)^[m - n] w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iterate_add_apply, iter_gl hl, Nat.add_sub_cancel_left]

namespace Par
variable (p : Par)

private theorem escaping_near_zero {ρ : ℝ} (hρ : 0 < ρ) : ¬ ball (0 : ℂ) ρ ⊆ KJ p.l0 := by
  intro hK
  have hQ : ∀ n : ℕ, ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ Q 0 = n * p.A ∧
      ∀ z, (fl p.l0)^[p.q * n] z = z + z ^ (p.q + 1) * Q z := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, differentiable_const _, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hQd, hQ0, hQ⟩ := ih
      refine ⟨fun z => Q z + (1 + z ^ p.q * Q z) ^ (p.q + 1) *
        (p.A + (z + z ^ (p.q + 1) * Q z) * p.G.eval (z + z ^ (p.q + 1) * Q z)), ?_, ?_, ?_⟩
      · have : Differentiable ℂ fun z => p.G.eval (z + z ^ (p.q + 1) * Q z) :=
          p.G.differentiable.comp (by fun_prop)
        fun_prop
      · simp [hQ0, p.q_pos.ne']; ring
      · intro z
        rw [show p.q * (n + 1) = p.q + p.q * n by ring, iterate_add_apply, p.iter_l0, hQ]
        have h1 : (z + z ^ (p.q + 1) * Q z) ^ (p.q + 1) =
            z ^ (p.q + 1) * (1 + z ^ p.q * Q z) ^ (p.q + 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [h1]; ring
  set r := ρ / 2 with hr
  have hr0 : 0 < r := half_pos hρ
  have hA := norm_pos_iff.2 p.hA
  have key : ∀ n : ℕ, n * ‖p.A‖ ≤ (3 + r) / r ^ (p.q + 1) := by
    intro n
    obtain ⟨Q, hQd, hQ0, hQ⟩ := hQ n
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
      hQd.diffContOnCl (C := (3 + r) / r ^ (p.q + 1)) (fun z hz => by
        rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hz
        have h2 := hK (show z ∈ ball (0 : ℂ) ρ by rw [mem_ball_zero_iff, hz]; linarith) (p.q * n)
        have h3 : z ^ (p.q + 1) * Q z = (fl p.l0)^[p.q * n] z - z := by rw [hQ]; ring
        have h4 := congrArg norm h3
        rw [norm_mul, norm_pow, hz] at h4
        rw [le_div_iff₀ (by positivity), mul_comm, h4]
        exact (norm_sub_le _ _).trans (by rw [hz]; gcongr)) (subset_closure (mem_ball_self hr0))
    rw [hQ0, norm_mul, Complex.norm_natCast] at h1
    exact h1
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 + r) / r ^ (p.q + 1) / ‖p.A‖)
  rw [div_lt_iff₀ hA] at hn
  exact absurd (key n) (not_le.2 hn)

private theorem prezero_near_zero {ρ : ℝ} (hρ : 0 < ρ) : ∃ y : ℂ, y ≠ 0 ∧ ‖y‖ < ρ ∧
    ∃ n, (fl p.l0)^[n] y = 0 := by
  by_contra hc
  push Not at hc
  set r := min ρ 1 with hr
  have hr0 : 0 < r := lt_min hρ one_pos
  refine p.escaping_near_zero hr0 (p.root_lemma (C := 2) hr0 (g := fun z => z)
    (P := fun n z => p.l0 ^ n + z * E n (p.l0, z)) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have hE : ∀ n, Differentiable ℂ fun z => E n (p.l0, z) := by
      intro n
      induction n with
      | zero => exact differentiable_const _
      | succ n ih => simp only [E]; fun_prop
    intro n
    have := hE n
    exact Differentiable.differentiableOn (by fun_prop)
  · intro n z hz h
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [zero_mul, add_zero] at h
      exact pow_ne_zero _ p.l0_ne h
    · refine hc z hz0 ?_ n ?_
      · rw [mem_ball_zero_iff] at hz; exact hz.trans_le (min_le_left _ _)
      · rw [iter_eq_E, h, mul_zero]
  · intro n z _
    rw [iter_eq_E]; simp only [E]; ring
  · intro n z _; exact iter_eq_E _ _ _
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    have := hz.trans_le (min_le_right _ _); linarith
  · intro z _; simp [E]
  · intro n; simp [p.norm_l0]

private theorem prezero_near {z₁ : ℂ} (hz₁ : z₁ ∈ KJ p.l0) {ρ : ℝ} (hρ : 0 < ρ)
    (hesc : ¬ ball z₁ ρ ⊆ KJ p.l0) : ∃ y : ℂ, y ∈ ball z₁ ρ ∧ ∃ n, (fl p.l0)^[n] y = 0 := by
  by_contra hc
  push Not at hc
  refine hesc (p.root_lemma (C := max 3 (‖z₁‖ + ρ + 1)) hρ (g := fun _ => 1)
    (P := fun n z => (fl p.l0)^[n] z) ?_ (fun n z hz => hc z hz n) ?_ ?_ ?_ ?_ ?_)
  · exact fun n => (differentiable_iter _ n).differentiableOn
  · intro n z _; rw [iterate_succ_apply']; simp only [fl]; ring
  · intro n z _; rw [one_mul]
  · intro z hz
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z z₁
    linarith
  · intro z hz
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z z₁
    simp only [iterate_zero, id]
    linarith
  · exact fun n => (hz₁ n).trans (le_max_left _ _)

private theorem exists_norm_le : ∃ M : ℝ, ∀ z : ℂ, p.R₁ ≤ ‖p.W z‖ → ‖z‖ ≤ M := by
  have hR := p.R₁_pos
  by_contra hc
  push Not at hc
  have hA := norm_pos_iff.2 p.hA
  have hq : (0 : ℝ) < p.q := by exact_mod_cast p.q_pos
  obtain ⟨z, hz, hzM⟩ := hc (max 1 (p.q * ‖p.A‖ * p.R₁)⁻¹)
  have h1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hzM
  have h2 : (p.q * ‖p.A‖ * p.R₁)⁻¹ < ‖z‖ := (le_max_right _ _).trans_lt hzM
  have h3 : ‖z‖ ≤ ‖z‖ ^ p.q := le_self_pow₀ h1.le p.q_pos.ne'
  rw [norm_W, le_inv_comm₀ hR (by positivity)] at hz
  have h4 : p.q * ‖p.A‖ * ‖z‖ ≤ p.R₁⁻¹ := le_trans (by gcongr) hz
  rw [inv_lt_comm₀ (by positivity) (by positivity)] at h2
  have h5 : p.R₁⁻¹ * p.R₁ = 1 := inv_mul_cancel₀ hR.ne'
  have h6 : p.q * ‖p.A‖ * ‖z‖ * p.R₁ ≤ 1 := h5 ▸ by gcongr
  have h7 : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ (by positivity)
  have h8 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < ‖z‖)
  rw [h7] at h8
  linarith

private theorem At_subset : p.At ⊆ KJ p.l0 := by
  intro z hz
  obtain ⟨M, hM⟩ := p.exists_norm_le
  refine mem_KJ_of_frequently (by rw [p.norm_l0]; norm_num) (R := M) fun m => ⟨p.q * m, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left _ p.q_pos
  · refine hM _ ?_
    have h1 := (p.At_orbit hz m).2.2
    have h2 := hz.2.1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- The critical orbit lies in the interior of the filled Julia set. -/
private theorem crit_interior (n : ℕ) : (fl p.l0)^[n] (-p.l0 / 2) ∈ interior (KJ p.l0) := by
  obtain ⟨n₀, hn₀⟩ := p.crit_enters
  set z := (fl p.l0)^[n₀] (-p.l0 / 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (10 * (4 * p.R₁ + ‖p.W z‖) + n)
  have hR := p.R₁_pos
  have h0 := norm_nonneg (p.W z)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := p.At_orbit hn₀ m
  have h2 : 4 * p.R₁ < (p.W ((fl p.l0)^[p.q * m] z)).re := by
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1.2.1)
    have h4 := abs_le.1 (Complex.abs_re_le_norm (p.W z))
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re] at h3
    linarith
  have h3 : (fl p.l0)^[p.q * m] z ∈ interior (KJ p.l0) := by
    rw [mem_interior_iff_mem_nhds]
    have h4 : ∀ᶠ y in 𝓝 ((fl p.l0)^[p.q * m] z), y ≠ 0 ∧ 4 * p.R₁ < (p.W y).re :=
      (continuousAt_id.eventually_ne h1.1).and
        ((Complex.continuous_re.continuousAt.comp
          (p.differentiableAt_W h1.1).continuousAt).eventually (lt_mem_nhds h2))
    filter_upwards [h4] with y hy
    refine p.At_subset ⟨hy.1, hy.2.le.trans (Complex.re_le_norm _), ?_⟩
    have := norm_nonneg (p.W y); linarith [hy.2]
  have hnm : n ≤ p.q * m + n₀ := by
    have h4 : (n : ℝ) < m := by linarith
    have h5 : n < m := by exact_mod_cast h4
    have h6 : m ≤ p.q * m := Nat.le_mul_of_pos_left _ p.q_pos
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hnm
  have h4 : (fl p.l0)^[j] ((fl p.l0)^[n] (-p.l0 / 2)) = (fl p.l0)^[p.q * m] z := by
    rw [← iterate_add_apply, ← iterate_add_apply, show j + n = p.q * m + n₀ by omega]
  rw [mem_interior]
  refine ⟨(fl p.l0)^[j] ⁻¹' interior (KJ p.l0), ?_, ?_, ?_⟩
  · intro y hy
    exact mem_KJ_of_iter (by rw [p.norm_l0]; norm_num) (interior_subset hy)
  · exact isOpen_interior.preimage (differentiable_iter _ _).continuous
  · rw [mem_preimage, h4]; exact h3

private theorem crit_ne_zero (n : ℕ) : (fl p.l0)^[n] (-p.l0 / 2) ≠ 0 := by
  intro h
  obtain ⟨n₀, hn₀⟩ := p.crit_enters
  refine p.At_ne_zero hn₀ n ?_
  rw [← iterate_add_apply, add_comm, iterate_add_apply, h, iter_zero]

/-- A prezero `y` close to the origin, and a point `zs` of the filled Julia set, different from
the critical point and visible from infinity along a ray, which avoids the critical orbit and the
forward and backward orbits of `y`. -/
private theorem exists_target (R : ℝ) : ∃ y zs : ℂ, y ≠ 0 ∧ R ≤ ‖p.W y‖ ∧
    (∃ m, (fl p.l0)^[m] y = 0) ∧
    zs ∈ KJ p.l0 ∧ zs ≠ -p.l0 / 2 ∧ (∀ t : ℝ, 0 < t → zs + t * (zs - -p.l0 / 2) ∉ KJ p.l0) ∧
    (∀ n, (fl p.l0)^[n] (-p.l0 / 2) ≠ zs) ∧ (∀ n, (fl p.l0)^[n] y ≠ zs) ∧
    ∀ n, (gl p.l0)^[n] y ≠ zs := by
  have hl0 := p.l0_ne
  obtain ⟨δ, hδ, hδR⟩ := p.exists_lt_norm_W R
  obtain ⟨y, hy0, hyδ, hm⟩ := p.prezero_near_zero hδ
  set κ := -p.l0 / 2 with hκ
  -- maximise the distance to the critical point
  obtain ⟨zs, hzsK, hzsmax⟩ := (isCompact_KJ p.l0).exists_isMaxOn ⟨0, zero_mem_KJ _⟩
    (f := fun z => ‖z - κ‖) (by fun_prop)
  have hmax : ∀ z ∈ KJ p.l0, ‖z - κ‖ ≤ ‖zs - κ‖ := fun z hz => hzsmax hz
  have hbig : 1 / 2 < ‖zs - κ‖ := by
    have h1 : 1 - p.l0 ∈ KJ p.l0 := by
      have h2 : fl p.l0 (1 - p.l0) = 1 - p.l0 := by simp only [fl]; ring
      intro n
      rw [iterate_fixed h2]
      exact (norm_sub_le _ _).trans (by rw [p.norm_l0]; norm_num)
    refine lt_of_lt_of_le ?_ (hmax _ h1)
    have h3 : 1 - p.l0 - κ = 1 - p.l0 / 2 := by rw [hκ]; ring
    rw [h3]
    have h4 : p.l0.re < 1 := by
      have h5 : p.l0.re ≤ 1 := (Complex.re_le_norm _).trans p.norm_l0.le
      refine lt_of_le_of_ne h5 fun h6 => ?_
      have h7 : p.l0 = 1 := by
        have h8 := p.norm_l0
        have h9 := Complex.sq_norm p.l0
        rw [h8, Complex.normSq_apply, h6] at h9
        have h10 : p.l0.im = 0 := by nlinarith
        exact Complex.ext h6 h10
      have h8 := p.hl
      rw [h7] at h8
      have h9 := h8.unique IsPrimitiveRoot.one
      have := p.hq; omega
    have h5 : ‖1 - p.l0 / 2‖ ^ 2 = 1 + 1 / 4 - p.l0.re := by
      have h8 := p.norm_l0
      have h9 := Complex.sq_norm p.l0
      rw [h8, Complex.normSq_apply] at h9
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.sub_im,
        Complex.one_im, Complex.div_ofNat_im]
      nlinarith
    have h6 := norm_nonneg (1 - p.l0 / 2)
    nlinarith
  -- time to zero separates the points of the orbit of `y`
  obtain ⟨m₀, hm₀, hmin⟩ : ∃ m₀, (fl p.l0)^[m₀] y = 0 ∧ ∀ k < m₀, (fl p.l0)^[k] y ≠ 0 :=
    ⟨Nat.find hm, Nat.find_spec hm, fun k hk => Nat.find_min hm hk⟩
  let S : ℕ → ℂ := fun t => if t ≤ m₀ then (fl p.l0)^[m₀ - t] y else (gl p.l0)^[t - m₀] y
  have hS0 : S 0 = 0 := by simp [S, hm₀]
  have hSs : ∀ t, fl p.l0 (S (t + 1)) = S t := by
    intro t
    rcases Nat.lt_or_ge t m₀ with h | h
    · have h1 : m₀ - t = (m₀ - (t + 1)) + 1 := by omega
      simp only [S, h.le, Nat.succ_le_of_lt h, ite_true, h1, iterate_succ_apply']
    · have h2 : ¬ t + 1 ≤ m₀ := by omega
      have h1 : t + 1 - m₀ = (t - m₀) + 1 := by omega
      simp only [S, h2, ite_false, h1, iterate_succ_apply', fl_gl hl0]
      rcases h.eq_or_lt with h3 | h3
      · subst h3; simp
      · have : ¬ t ≤ m₀ := by omega
        simp [this]
  have hSit : ∀ i t, (fl p.l0)^[i] (S (t + i)) = S t := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro t
      rw [iterate_succ_apply, show t + (i + 1) = (t + i) + 1 by ring, hSs, ih]
  have hSne : ∀ t, S (t + 1) ≠ 0 := by
    intro t h
    have h1 : ∀ i, S (t + 1 + i) = 0 → False := by
      intro i hi
      -- go down to the point just before landing, or up to `y`
      rcases Nat.lt_or_ge (t + 1 + i) (m₀ + 1) with h2 | h2
      · have h3 : t + 1 + i ≤ m₀ := by omega
        simp only [S, h3, ite_true] at hi
        exact hmin _ (by omega) hi
      · have h4 := hSit (t + 1 + i - m₀) m₀
        rw [show m₀ + (t + 1 + i - m₀) = t + 1 + i by omega, hi, iter_zero] at h4
        have h5 : S m₀ = y := by simp [S]
        exact hy0 (h5 ▸ h4.symm)
    exact h1 0 (by simpa using h)
  have hSinj : ∀ a b, fl p.l0 (S (a + 1)) = fl p.l0 (S (b + 1)) → a = b := by
    have aux : ∀ a c, S a = S (a + (c + 1)) → False := by
      intro a c h
      have h1 := hSit a 0
      have h2 := hSit a (c + 1)
      rw [zero_add, h, add_comm a, h2] at h1
      exact hSne c (h1.trans hS0)
    intro a b h
    rw [hSs, hSs] at h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
      exact (aux a c (by rw [h, hc]; rfl)).elim
    · exact h1
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
      exact (aux b c (by rw [← h, hc]; rfl)).elim
  -- one of the two antipodal maximal points is good
  have hgood : ∀ z ∈ KJ p.l0, ‖z - κ‖ = ‖zs - κ‖ → (∀ t, S t ≠ z) →
      ∃ y zs : ℂ, y ≠ 0 ∧ R ≤ ‖p.W y‖ ∧ (∃ m, (fl p.l0)^[m] y = 0) ∧
      zs ∈ KJ p.l0 ∧ zs ≠ κ ∧ (∀ t : ℝ, 0 < t → zs + t * (zs - κ) ∉ KJ p.l0) ∧
      (∀ n, (fl p.l0)^[n] κ ≠ zs) ∧ (∀ n, (fl p.l0)^[n] y ≠ zs) ∧
      ∀ n, (gl p.l0)^[n] y ≠ zs := by
    intro z hzK hz hzS
    have hray : ∀ t : ℝ, 0 < t → z + t * (z - κ) ∉ KJ p.l0 := by
      intro t ht h
      have h1 := hmax _ h
      rw [show z + t * (z - κ) - κ = ((1 + t : ℝ) : ℂ) * (z - κ) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hz] at h1
      nlinarith
    refine ⟨y, z, hy0, hδR y hy0 hyδ.le, ⟨m₀, hm₀⟩, hzK, ?_, hray, ?_, ?_, ?_⟩
    · rintro rfl
      rw [sub_self, norm_zero] at hz; linarith
    · intro n hn
      have h1 := p.crit_interior n
      rw [hn, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h1
      obtain ⟨ε, hε, hεK⟩ := h1
      have h2 : 0 < ‖z - κ‖ := by rw [hz]; linarith
      refine hray (ε / 2 / ‖z - κ‖) (by positivity) (hεK ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ h2.ne']
      linarith
    · intro n hn
      rcases Nat.lt_or_ge m₀ n with h1 | h1
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h1
        rw [show m₀ + j + 1 = (j + 1) + m₀ by ring, iterate_add_apply, hm₀, iter_zero] at hn
        exact hzS 0 (hS0.trans hn)
      · refine hzS (m₀ - n) ?_
        have h2 : m₀ - (m₀ - n) = n := by omega
        simp only [S, Nat.sub_le, ite_true, h2, hn]
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | h1
      · refine hzS m₀ ?_
        simpa [S] using hn
      · refine hzS (m₀ + n) ?_
        have h2 : ¬ m₀ + n ≤ m₀ := by omega
        simp only [S, h2, ite_false, Nat.add_sub_cancel_left, hn]
  by_cases h1 : ∀ t, S t ≠ zs
  · exact hgood zs hzsK rfl h1
  push Not at h1
  obtain ⟨a, ha⟩ := h1
  set zs' := -p.l0 - zs with hzs'
  have hff : fl p.l0 zs' = fl p.l0 zs := (fl_eq_iff _ _ _).2 (Or.inr (by rw [hzs']; ring))
  have hK' : zs' ∈ KJ p.l0 := mem_KJ_of_iter (n := 1) (by rw [p.norm_l0]; norm_num)
    (by rw [iterate_one, hff]; exact iter_mem_KJ hzsK 1)
  have hn' : ‖zs' - κ‖ = ‖zs - κ‖ := by
    rw [← norm_neg]; congr 1; rw [hzs', hκ]; ring
  refine hgood zs' hK' hn' fun b hb => ?_
  have hn0 : ‖(0 : ℂ) - κ‖ = 1 / 2 := by rw [hκ]; simp [p.norm_l0]
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, hS0] at ha; rw [← ha, hn0] at hbig; linarith
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, hS0] at hb; rw [← hb, hn0] at hn'; linarith
  have h2 := hSinj a b (by rw [ha, hb, hff])
  rw [h2, hb] at ha
  have h3 : zs = κ := by rw [hzs'] at ha; rw [hκ]; linear_combination -ha / 2
  rw [h3, sub_self, norm_zero] at hbig
  linarith

end Par

end

/-! ### Parameters whose critical orbit lands at the origin -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- The forward orbit of the critical value. -/
private def PC (l : ℂ) : Set ℂ := {w | ∃ i, 1 ≤ i ∧ (fl l)^[i] (-l / 2) = w}

section
variable {l : ℂ} {N₀ : ℕ}

private theorem PC_finite (h0 : (fl l)^[N₀] (-l / 2) = 0) : (PC l).Finite := by
  refine (((Finset.range (N₀ + 1)).finite_toSet.image fun i => (fl l)^[i] (-l / 2))).subset ?_
  rintro w ⟨i, -, rfl⟩
  rcases Nat.lt_or_ge i (N₀ + 1) with h | h
  · exact ⟨i, by simpa using h, rfl⟩
  · refine ⟨N₀, by simp, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ i by omega)
    simp only [h0, add_comm N₀ j, iterate_add_apply, iter_zero]

private theorem crit_mem_KJ (hl : ‖l‖ ≤ 3 / 2) (h0 : (fl l)^[N₀] (-l / 2) = 0) : -l / 2 ∈ KJ l :=
  mem_KJ_of_iter hl (n := N₀) (h0 ▸ zero_mem_KJ l)

private theorem PC_subset (hl : ‖l‖ ≤ 3 / 2) (h0 : (fl l)^[N₀] (-l / 2) = 0) : PC l ⊆ KJ l := by
  rintro w ⟨i, -, rfl⟩
  exact iter_mem_KJ (crit_mem_KJ hl h0) i

private theorem iter_PC (h0 : (fl l)^[N₀] (-l / 2) = 0) {w : ℂ} (hw : w ∈ PC l) : (fl l)^[N₀] w =
    0 := by
  obtain ⟨i, -, rfl⟩ := hw
  rw [← iterate_add_apply, add_comm, iterate_add_apply, h0, iter_zero]

private theorem exists_ball_avoid (h0 : (fl l)^[N₀] (-l / 2) = 0) {c : ℂ} (hc : c ∉ PC l) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, 1 ≤ i → (fl l)^[i] (-l / 2) ∉ ball c ρ := by
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (PC_finite h0).isClosed.isOpen_compl c hc
  exact ⟨ρ, hρ, fun i hi hm => h hm ⟨i, hi, rfl⟩⟩

private theorem rinv_norm_le (hl : ‖l‖ ≤ 3 / 2) {n : ℕ} {k : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : ∀ w ∈ ball c r, (fl l)^[n] (k w) = w) {w : ℂ} (hw : w ∈ ball c r) :
    ‖k w‖ ≤ max 3 (‖c‖ + r) := by
  refine norm_le_of_iter_le hl (le_max_left _ _) (n := n) ?_
  rw [h w hw]
  refine le_trans ?_ (le_max_right _ _)
  rw [mem_ball, dist_eq_norm] at hw
  have := norm_le_norm_add_norm_sub' w c
  linarith

/-- If the critical orbit lands at the origin, no sequence of iterates with times tending to
infinity converges uniformly to the identity on a disc. -/
private theorem no_return (hl : ‖l‖ ≤ 3 / 2) (h0 : (fl l)^[N₀] (-l / 2) = 0) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {v : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball v r, ‖(fl l)^[m i] x - x‖ < ε) : False := by
  let V : Set ℂ := {z | ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ ball z ρ, ‖(fl l)^[m i] x - x‖ < ε}
  have hV : IsOpen V := by
    refine Metric.isOpen_iff.2 fun z ⟨ρ, hρ, hz⟩ => ⟨ρ, hρ, fun y hy => ?_⟩
    rw [mem_ball] at hy
    refine ⟨ρ - dist y z, by linarith, fun ε hε => (hz ε hε).mono fun i hi x hx => hi x ?_⟩
    exact ball_subset_ball' (by linarith) hx
  have hconn : IsPreconnected (PC l)ᶜ :=
    ((PC_finite h0).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hne : ((PC l)ᶜ ∩ V).Nonempty := by
    have hinf : (ball v r ∩ (PC l)ᶜ).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, ← sdiff_eq, sdiff_eq_empty] at hc
      exact (infinite_of_mem_nhds v (ball_mem_nhds v hr)) ((PC_finite h0).subset hc)
    obtain ⟨z, hz, hzP⟩ := hinf
    rw [mem_ball] at hz
    refine ⟨z, hzP, r - dist z v, by linarith, fun ε hε => (h ε hε).mono fun i hi x hx => hi x ?_⟩
    exact ball_subset_ball' (by linarith) hx
  have hcl : closure V ∩ (PC l)ᶜ ⊆ V := by
    rintro z ⟨hzV, hzP⟩
    obtain ⟨ρ, hρ, hav⟩ := exists_ball_avoid h0 hzP
    obtain ⟨v, hvV, hvz⟩ := Metric.mem_closure_iff.1 hzV ρ hρ
    rw [dist_comm] at hvz
    obtain ⟨ρv, hρv, hv⟩ := hvV
    set B : ℝ := max 3 (‖z‖ + ρ) with hB
    have hB3 : 3 ≤ B := le_max_left _ _
    set ρ₁ : ℝ := min (ρv / 2) ((ρ - dist v z) / 3) with hρ₁
    have hρ₁0 : 0 < ρ₁ := lt_min (by positivity) (by linarith)
    have hρ₁v : ρ₁ ≤ ρv / 2 := min_le_left _ _
    have hρ₁z : ρ₁ ≤ (ρ - dist v z) / 3 := min_le_right _ _
    have hsub : ball v (3 * ρ₁) ⊆ ball z ρ := ball_subset_ball' (by linarith)
    have hvb : v ∈ ball z ρ := hvz
    choose S hSd hSb hS using show ∀ i, ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (ball z ρ) ∧
        (∀ w ∈ ball z ρ, ‖S w‖ ≤ B) ∧ ((fl l)^[m i] v ∈ ball z ρ → S ((fl l)^[m i] v) = v ∧
          ∀ w ∈ ball z ρ, (fl l)^[m i] (S w) = w) by
      intro i
      by_cases hi : (fl l)^[m i] v ∈ ball z ρ
      · obtain ⟨S, h1, h2, h3⟩ := lift_off (m i) v hi (fun j hj _ => hav j hj)
        exact ⟨S, h1, fun w hw => rinv_norm_le hl h3 hw, fun _ => ⟨h2, h3⟩⟩
      · exact ⟨fun _ => 0, differentiableOn_const _, fun w _ => by simp; linarith,
          fun h => absurd h hi⟩
    -- pointwise convergence near `v`
    set τ : ℝ := min ρ₁ (ρ₁ * ρv / (2 * B)) with hτ
    have hτ0 : 0 < τ := lt_min hρ₁0 (by positivity)
    have hτ1 : τ ≤ ρ₁ := min_le_left _ _
    have hτ2 : τ ≤ ρ₁ * ρv / (2 * B) := min_le_right _ _
    have hSder : ∀ i, ∀ x ∈ ball v ρ₁, ‖deriv (S i) x‖ ≤ B / ρ₁ := by
      intro i x hx
      rw [mem_ball] at hx
      have h1 : closedBall x ρ₁ ⊆ ball z ρ :=
        (closedBall_subset_ball' (by linarith : ρ₁ + dist x v < 3 * ρ₁)).trans hsub
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ₁0
        (((hSd i).mono h1).diffContOnCl_ball Subset.rfl)
        fun w hw => hSb i w (h1 (sphere_subset_closedBall hw))
    have hpt : ∀ w ∈ ball v τ, Tendsto (fun i => S i w) atTop (𝓝 (id w)) := by
      intro w hw
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hv ε hε, hv τ hτ0] with i h1 h2
      have h3 := h2 v (mem_ball_self hρv)
      rw [← dist_eq_norm] at h3
      have h4 : (fl l)^[m i] v ∈ ball v ρ₁ := h3.trans_le hτ1
      have h5 : (fl l)^[m i] v ∈ ball z ρ := hsub (ball_subset_ball (by linarith) h4)
      obtain ⟨h6, h7⟩ := hS i h5
      rw [mem_ball] at hw
      have hw1 : w ∈ ball v ρ₁ := hw.trans_le hτ1
      have h8 : ‖S i w - S i ((fl l)^[m i] v)‖ ≤ B / ρ₁ * ‖w - (fl l)^[m i] v‖ :=
        (convex_ball v ρ₁).norm_image_sub_le_of_norm_deriv_le
          (fun x hx => (hSd i).differentiableAt
            (isOpen_ball.mem_nhds (hsub (ball_subset_ball (by linarith) hx)))) (hSder i) h4 hw1
      have h9 : ‖w - (fl l)^[m i] v‖ < 2 * τ := by
        rw [← dist_eq_norm]
        have := dist_triangle_right w ((fl l)^[m i] v) v
        linarith
      have h10 : S i w ∈ ball v ρv := by
        rw [mem_ball, dist_eq_norm, ← h6]
        have h11 : B / ρ₁ * ‖w - (fl l)^[m i] v‖ < B / ρ₁ * (2 * (ρ₁ * ρv / (2 * B))) := by
          have : 0 < B / ρ₁ := by positivity
          gcongr
          linarith
        have h12 : B / ρ₁ * (2 * (ρ₁ * ρv / (2 * B))) = ρv := by field_simp
        rw [h6] at h8 ⊢
        linarith
      have h11 := h1 _ h10
      rw [h7 w (hsub (ball_subset_ball (by linarith) hw1)), norm_sub_rev] at h11
      rw [dist_eq_norm]; exact h11
    have hSv : ball v τ ⊆ ball z ρ := (ball_subset_ball (by linarith)).trans hsub
    obtain ⟨g, hgd, hgS, hg⟩ := MathlibExt.Analysis.Complex.NormalFamilies.vitali isOpen_ball
      (convex_ball z ρ).isPreconnected S hSd
      (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
        isOpen_ball (by linarith) hSb) hSv
      ⟨v, hvb, by
        rw [accPt_iff_nhds]
        intro U hU
        have h1 := infinite_of_mem_nhds v (Filter.inter_mem hU (ball_mem_nhds v hτ0))
        obtain ⟨y, hy, hyv⟩ := h1.exists_notMem_finite (finite_singleton v)
        exact ⟨y, hy, hyv⟩⟩ id hpt
    have hgid : EqOn g id (ball z ρ) :=
      (hgd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_id) (convex_ball z ρ).isPreconnected hvb
        (eventually_of_mem (ball_mem_nhds v hτ0) hgS)
    have hcb : closedBall z (ρ / 2) ⊆ ball z ρ := closedBall_subset_ball (by linarith)
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall z (ρ / 2))).1 (hg.mono hcb)
    refine ⟨ρ / 4, by positivity, fun ε hε => ?_⟩
    set ε' := min ε (ρ / 4) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by positivity)
    have hε'1 : ε' ≤ ρ / 4 := min_le_right _ _
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε' / 3) (by positivity),
      hv τ hτ0] with i h1 h2 x hx
    have h3 := h2 v (mem_ball_self hρv)
    rw [← dist_eq_norm] at h3
    have h5 : (fl l)^[m i] v ∈ ball z ρ :=
      hsub (ball_subset_ball (by linarith) (h3.trans_le hτ1 : (fl l)^[m i] v ∈ ball v ρ₁))
    obtain ⟨-, h7⟩ := hS i h5
    rw [mem_ball] at hx
    have hcx : closedBall x ε' ⊆ closedBall z (ρ / 2) := closedBall_subset_closedBall' (by linarith)
    have h8 : ∀ y ∈ closedBall x ε', ‖S i y - y‖ < ε' / 3 := by
      intro y hy
      have := h1 y (hcx hy)
      rwa [hgid (hcb (hcx hy)), id, dist_comm, dist_eq_norm] at this
    obtain ⟨w, hw, hw0⟩ := exists_zero_of_small (f := fun w => S i w - x) (z₀ := x)
      (m := ε' / 2) hε'0
      ((((hSd i).mono (hcx.trans hcb)).sub_const x).diffContOnCl_ball Subset.rfl)
      (fun y hy => by
        have h9 := h8 y (sphere_subset_closedBall hy)
        rw [mem_sphere, dist_eq_norm] at hy
        have h10 : ‖y - x‖ ≤ ‖S i y - x‖ + ‖S i y - y‖ := by
          rw [norm_sub_rev (S i y) y]
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          congr 1; ring
        linarith)
      (by have := h8 x (mem_closedBall_self hε'0.le); linarith)
    have h9 : S i w = x := sub_eq_zero.1 hw0
    rw [← h9, h7 w (hcb (hcx (ball_subset_closedBall hw))), h9, ← dist_eq_norm]
    exact (mem_ball.1 hw).trans_le (min_le_left _ _)
  have hall := hconn.subset_of_closure_inter_subset hV hne hcl
  have h4 : (4 : ℂ) ∈ (PC l)ᶜ := fun h => by
    have := KJ_subset l (PC_subset hl h0 h)
    norm_num at this
  obtain ⟨ρ, hρ, hz⟩ := hall h4
  obtain ⟨i, hi1, hi2⟩ := ((hz 1 one_pos).and (hm.eventually_ge_atTop 1)).exists
  have h5 := hi1 4 (mem_ball_self hρ)
  have h6 := iter_growth (z := 4) hl (by norm_num) (m i)
  have h7 : (3 / 2 : ℝ) ≤ (3 / 2) ^ m i := le_self_pow₀ (by norm_num) (by omega)
  have h8 := norm_sub_norm_le ((fl l)^[m i] 4) 4
  have h9 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h9] at h6 h8
  linarith

/-- If the critical orbit lands at the origin, limits of iterates on a disc are constant. -/
private theorem no_limit (hl : ‖l‖ ≤ 3 / 2) (h0 : (fl l)^[N₀] (-l / 2) = 0) {n : ℕ → ℕ}
    (hn : StrictMono n) {v : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : TendstoLocallyUniformlyOn (fun i => (fl l)^[n i]) h atTop (ball v r)) :
    ∀ z ∈ ball v r, h z = h v := by
  by_contra hc
  push Not at hc
  obtain ⟨z₁, hz₁, hz₁v⟩ := hc
  have hv : v ∈ ball v r := mem_ball_self hr
  have hd : DifferentiableOn ℂ h (ball v r) := hh.differentiableOn
    (Eventually.of_forall fun i => (differentiable_iter l _).differentiableOn) isOpen_ball
  have hiso : ∀ᶠ z in 𝓝[≠] v, h z - h v ≠ 0 := by
    have ha : AnalyticOnNhd ℂ (fun z => h z - h v) (ball v r) :=
      (hd.sub_const _).analyticOnNhd isOpen_ball
    rcases (ha v hv).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball v r).isPreconnected hv h1
      exact absurd (sub_eq_zero.1 (this hz₁)) hz₁v
    · exact h1
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨s', hs', hs'2⟩ := Metric.eventually_nhds_iff_ball.1 hiso
  set s := min (s' / 2) (r / 2) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsr : closedBall v s ⊆ ball v r :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))
  obtain ⟨μ, hμ, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ sphere v s, μ ≤ ‖h z - h v‖ := by
    obtain ⟨z₂, hz₂, hmin⟩ := (isCompact_sphere v s).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hs0.le) (f := fun z => ‖h z - h v‖)
      ((hd.continuousOn.mono (sphere_subset_closedBall.trans hsr)).sub continuousOn_const).norm
    refine ⟨‖h z₂ - h v‖, norm_pos_iff.2 (hs'2 z₂ ?_ ?_), fun z hz => hmin hz⟩
    · rw [mem_ball, mem_sphere.1 hz₂]; exact (min_le_left _ _).trans_lt (by linarith)
    · rintro rfl
      rw [mem_sphere, dist_self] at hz₂; exact hs0.ne hz₂
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall v s)).1 (hh.mono hsr))
  have hdbl : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  refine no_return hl h0 (m := fun k => n (k + k) - n k) (v := h v) (r := μ / 4) ?_ (by positivity)
    ?_
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have := hn.add_le_nat k k
    simp only [id]; omega
  · intro ε hε
    have h1 := hunif (min (ε / 2) (μ / 4)) (by positivity)
    filter_upwards [h1, hdbl.eventually h1] with k hk1 hk2 w hw
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨z, hz, hz0⟩ := exists_zero_of_small (f := fun z => (fl l)^[n k] z - w) (z₀ := v)
      (m := μ / 2) hs0 ((differentiable_iter l _).sub_const w).diffContOnCl
      (fun z hz => by
        have h2 := hμ2 z hz
        have h3 := (hk1 z (sphere_subset_closedBall hz)).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at h3
        have h4 : ‖h z - h v‖ ≤ ‖(fl l)^[n k] z - w‖ + ‖h z - (fl l)^[n k] z‖ + ‖w - h v‖ := by
          refine le_trans (le_of_eq ?_) (norm_add₃_le)
          congr 1; ring
        linarith)
      (by
        have h3 := (hk1 v (mem_closedBall_self hs0.le)).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at h3
        have h4 : ‖(fl l)^[n k] v - w‖ ≤ ‖h v - (fl l)^[n k] v‖ + ‖w - h v‖ := by
          rw [← norm_neg]
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          congr 1; ring
        linarith)
    have hzw : (fl l)^[n k] z = w := sub_eq_zero.1 hz0
    have hzc := ball_subset_closedBall hz
    have h2 : (fl l)^[n (k + k) - n k] w = (fl l)^[n (k + k)] z := by
      rw [← hzw, ← iterate_add_apply, Nat.sub_add_cancel (hn.monotone (Nat.le_add_right k k))]
    have h3 := (hk1 z hzc).trans_le (min_le_left _ _)
    have h4 := (hk2 z hzc).trans_le (min_le_left _ _)
    rw [h2, ← hzw, ← dist_eq_norm]
    have := dist_triangle_left ((fl l)^[n (k + k)] z) ((fl l)^[n k] z) (h z)
    linarith

private theorem deriv_iter_zero (l : ℂ) (n : ℕ) : deriv (fl l)^[n] 0 = l ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ((differentiable_iter l n).differentiableAt (x := 0)).hasDerivAt
    rw [ih] at h1
    have h2 : HasDerivAt (fl l) l ((fl l)^[n] 0) := by
      rw [iter_zero]
      have h4 := ((hasDerivAt_id' (0 : ℂ)).const_mul l).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_pow 2)
      have h5 : fl l = fun i => l * i + i ^ 2 := rfl
      rw [h5]; simpa using h4
    have h3 := h2.comp 0 h1
    rw [iterate_succ', h3.deriv, pow_succ']

/-- Montel for iterates staying bounded on a disc. -/
private theorem montel_iter {n : ℕ → ℕ} {v : ℂ} {r B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ∀ z ∈ ball v r, ‖(fl l)^[n i] z‖ ≤ B) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ h, TendstoLocallyUniformlyOn (fun i => (fl l)^[n (φ i)]) h atTop (ball v r) := by
  obtain ⟨φ, hφ, h, -, hh⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball
    (fun i => (fl l)^[n i]) (fun i => (differentiable_iter l _).differentiableOn)
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      isOpen_ball hB hb)
  exact ⟨φ, hφ, h, hh⟩

private theorem deriv_tendsto_zero (hl : ‖l‖ ≤ 3 / 2) (h0 : (fl l)^[N₀] (-l / 2) = 0) {n : ℕ → ℕ}
    (hn : StrictMono n) {v : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : TendstoLocallyUniformlyOn (fun i => (fl l)^[n i]) h atTop (ball v r)) :
    Tendsto (fun i => deriv (fl l)^[n i] v) atTop (𝓝 0) := by
  have h1 := no_limit hl h0 hn hr hh
  have h2 := (hh.deriv (Eventually.of_forall fun i =>
    (differentiable_iter l _).differentiableOn) isOpen_ball).tendsto_at (mem_ball_self hr)
  have h3 : deriv h v = 0 := by
    have : h =ᶠ[𝓝 v] fun _ => h v := eventually_of_mem (ball_mem_nhds v hr) h1
    rw [this.deriv_eq, deriv_const]
  rwa [h3] at h2

/-- If `l ≠ 0` and the critical orbit lands at the origin, the fixed point at the origin is
repelling. -/
private theorem one_lt_norm (hl : ‖l‖ ≤ 3 / 2) (hl0 : l ≠ 0) (h0 : (fl l)^[N₀] (-l / 2) = 0) :
    1 < ‖l‖ := by
  by_contra hc
  push Not at hc
  have hfin : (PC l \ {0}).Finite := (PC_finite h0).subset sdiff_subset
  obtain ⟨ρ, hρ, hav⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 (by simp)
  choose k hkd hk0 hkn using fun n => lift_aux (l := l) (w₀ := 0) hρ (h := id) differentiableOn_id n
    0 (iter_zero l n) (fun i hi _ w hw hw0 h => hav hw ⟨⟨i, hi, h.symm⟩, hw0⟩)
    (fun i _ _ h => by
      rw [iter_zero] at h
      have : l ^ 2 = 0 := by simp only [fl] at h; linear_combination 4 * h
      exact hl0 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hder : ∀ n, l ^ n * deriv (k n) 0 = 1 := by
    intro n
    have := deriv_rinv isOpen_ball (hkd n) (hkn n) h00
    rwa [hk0, deriv_iter_zero] at this
  have hder1 : ∀ n, 1 ≤ ‖deriv (k n) 0‖ := by
    intro n
    have h1 := congrArg norm (hder n)
    rw [norm_mul, norm_pow, norm_one] at h1
    have h2 : ‖l‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
    nlinarith [norm_nonneg (deriv (k n) 0)]
  have hbd : ∀ n, ∀ z ∈ ball (0 : ℂ) (ρ / 4), ‖(fl l)^[n] z‖ ≤ ρ := by
    intro n z hz
    have h1 := quarter hρ (hkd n) (injOn_of_rinv (hkn n))
    rw [hk0] at h1
    obtain ⟨w, hw, rfl⟩ := h1 (ball_subset_ball (by nlinarith [hder1 n]) hz)
    rw [hkn n w hw]
    rw [mem_ball_zero_iff] at hw
    exact hw.le
  obtain ⟨φ, hφ, h, hh⟩ := montel_iter (n := id) hρ.le (fun i => hbd i)
  have h1 := deriv_tendsto_zero hl h0 (n := fun i => φ i) hφ (by positivity : 0 < ρ / 4) hh
  simp only [deriv_iter_zero] at h1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 3 (‖(0 : ℂ)‖ + ρ) / (ρ / 2) := ⟨_, rfl⟩
  have h2 : ∀ n, ‖deriv (k n) 0‖ ≤ C := by
    intro n
    rw [hC]
    have h3 : closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (((hkd n).mono h3).diffContOnCl_ball Subset.rfl)
      fun w hw => rinv_norm_le hl (hkn n) (h3 (sphere_subset_closedBall hw))
  have h3 := h1.norm.mul_const C
  rw [norm_zero, zero_mul] at h3
  obtain ⟨i, hi⟩ := (h3.eventually_lt_const one_pos).exists
  have h4 := congrArg norm (hder (φ i))
  rw [norm_mul, norm_one] at h4
  have h5 : ‖l ^ φ i‖ * ‖deriv (k (φ i)) 0‖ ≤ ‖l ^ φ i‖ * C := by
    gcongr; exact h2 _
  linarith

/-- If the origin is repelling, a bounded orbit that never lands at the origin accumulates at a
point whose own orbit has not landed at the origin at time `N₀`. -/
private theorem exists_accum (h1 : 1 < ‖l‖) {z₀ : ℂ} (hz : z₀ ∈ KJ l)
    (hne : ∀ n, (fl l)^[n] z₀ ≠ 0) :
    ∃ c : ℂ, (fl l)^[N₀] c ≠ 0 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (fl l)^[n i] z₀) atTop (𝓝 c) := by
  set ε := (‖l‖ - 1) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hfr : ∃ᶠ n in atTop, ε ≤ ‖(fl l)^[N₀] ((fl l)^[n] z₀)‖ := by
    rw [Filter.Frequently]
    intro hev
    obtain ⟨a, ha⟩ := eventually_atTop.1 hev
    have hb : ∀ k, ‖(fl l)^[N₀ + a + k] z₀‖ < ε := by
      intro k
      have := ha (a + k) (by omega)
      rwa [not_le, ← iterate_add_apply, ← add_assoc] at this
    have hg : ∀ k, (1 + ε) ^ k * ‖(fl l)^[N₀ + a] z₀‖ ≤ ‖(fl l)^[N₀ + a + k] z₀‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, iterate_succ_apply']
        set u := (fl l)^[N₀ + a + k] z₀
        have h2 : fl l u = u * (l + u) := by simp only [fl]; ring
        have h3 : 1 + ε ≤ ‖l + u‖ := by
          have h4 := norm_sub_norm_le l (-u)
          rw [norm_neg, sub_neg_eq_add] at h4
          have := hb k
          linarith
        rw [h2, norm_mul, pow_succ, mul_right_comm]
        exact mul_le_mul ih h3 (by positivity) (norm_nonneg _)
    have hpos := norm_pos_iff.2 (hne (N₀ + a))
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / ‖(fl l)^[N₀ + a] z₀‖) (by linarith : 1 < 1 + ε)
    rw [div_lt_iff₀ hpos] at hk
    linarith [hg k, hb k]
  obtain ⟨ψ, hψ, hψ2⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_closedBall (0 : ℂ) 3).tendsto_subseq
    (x := fun i => (fl l)^[ψ i] z₀) (fun i => by simpa using hz (ψ i))
  refine ⟨c, fun h => ?_, ψ ∘ φ, hψ.comp hφ, hc⟩
  have h2 := ((differentiable_iter l N₀).continuous.tendsto c).comp hc
  rw [h] at h2
  have h3 := ge_of_tendsto' h2.norm fun i => hψ2 (φ i)
  rw [norm_zero] at h3
  linarith

private theorem prezero_countable (l : ℂ) : {z | ∃ n, (fl l)^[n] z = 0}.Countable := by
  have h1 : ∀ n, {z | (fl l)^[n] z = 0}.Finite := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : {z | (fl l)^[n + 1] z = 0} = fl l ⁻¹' {z | (fl l)^[n] z = 0} := by
        ext z; simp
      rw [h2]
      refine ih.preimage' fun b _ => ?_
      rcases (fl l ⁻¹' {b}).eq_empty_or_nonempty with h3 | ⟨a, ha⟩
      · rw [h3]; exact finite_empty
      · refine (toFinite {a, -l - a}).subset fun z hz => ?_
        have h4 : fl l z = fl l a := by rw [mem_preimage, mem_singleton_iff] at hz ha; rw [hz, ha]
        rcases (fl_eq_iff l z a).1 h4 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr (by rw [mem_singleton_iff]; linear_combination h5)
  have h2 : {z | ∃ n, (fl l)^[n] z = 0} = ⋃ n, {z | (fl l)^[n] z = 0} := by ext z; simp
  rw [h2]
  exact countable_iUnion fun n => (h1 n).countable

/-- If `l ≠ 0` and the critical orbit lands at the origin, the filled Julia set has no interior. -/
private theorem KJ_no_ball (hl : ‖l‖ ≤ 3 / 2) (hl0 : l ≠ 0) (h0 : (fl l)^[N₀] (-l / 2) = 0) {v : ℂ}
    {r : ℝ}
    (hr : 0 < r) : ¬ ball v r ⊆ KJ l := by
  intro hK
  obtain ⟨z₀, hz₀, hz₀n⟩ : ∃ z₀ ∈ ball v r, ∀ n, (fl l)^[n] z₀ ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := ((prezero_countable l).dense_compl ℝ).inter_open_nonempty (ball v r)
      isOpen_ball ⟨v, mem_ball_self hr⟩
    exact ⟨z, hz, fun n hn => hz' ⟨n, hn⟩⟩
  obtain ⟨c, hc, n, hn, hnc⟩ := exists_accum (N₀ := N₀) (one_lt_norm hl hl0 h0) (hK hz₀) hz₀n
  obtain ⟨ρ, hρ, hav⟩ := exists_ball_avoid h0 (fun h => hc (iter_PC h0 h))
  rw [mem_ball] at hz₀
  have hr' : 0 < r - dist z₀ v := by linarith
  obtain ⟨φ, hφ, h, hh⟩ := montel_iter (l := l) (n := n) (v := z₀) (r := r - dist z₀ v)
    (B := 3) (by norm_num) (fun i z hz => hK (ball_subset_ball' (by linarith) hz) _)
  have h1 := deriv_tendsto_zero hl h0 (n := fun i => n (φ i)) (hn.comp hφ) hr' hh
  set C : ℝ := max 3 (‖c‖ + ρ) / (ρ / 4) with hC
  have h2 := h1.norm.mul_const C
  rw [norm_zero, zero_mul] at h2
  obtain ⟨i, hi1, hi2⟩ := ((h2.eventually_lt_const one_pos).and
    ((hnc.comp hφ.tendsto_atTop).eventually (ball_mem_nhds c (half_pos hρ)))).exists
  simp only [comp_apply] at hi2
  set u := (fl l)^[n (φ i)] z₀ with hu
  have huρ : u ∈ ball c ρ := ball_subset_ball (by linarith) hi2
  obtain ⟨S, hS, hSu, hSn⟩ := lift_off (n (φ i)) z₀ huρ (fun j hj _ => hav j hj)
  rw [← hu] at hSu
  have h3 := deriv_rinv isOpen_ball hS hSn huρ
  rw [hSu] at h3
  have h4 : ‖deriv S u‖ ≤ C := by
    change dist u c < ρ / 2 at hi2
    have h3 : closedBall u (ρ / 4) ⊆ ball c ρ := closedBall_subset_ball' (by linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hS.mono h3).diffContOnCl_ball Subset.rfl)
      fun w hw => rinv_norm_le hl hSn (h3 (sphere_subset_closedBall hw))
  have h5 := congrArg norm h3
  rw [norm_mul, norm_one] at h5
  have h6 : ‖deriv (fl l)^[n (φ i)] z₀‖ * ‖deriv S u‖ ≤ ‖deriv (fl l)^[n (φ i)] z₀‖ * C := by gcongr
  linarith

/-- If `l ≠ 0` and the critical orbit lands at the origin, the filled Julia set has zero area. -/
private theorem volume_KJ (hl : ‖l‖ ≤ 3 / 2) (hl0 : l ≠ 0) (h0 : (fl l)^[N₀] (-l / 2) = 0) :
    volume (KJ l) = 0 := by
  by_contra hvol
  have hKm : MeasurableSet (KJ l) := (isClosed_KJ l).measurableSet
  have hnb : (ae (volume.restrict (KJ l))).NeBot := by
    rw [ae_neBot]
    intro h
    rw [Measure.restrict_eq_zero] at h; exact hvol h
  have h1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℂ) (KJ l)
  have h2 : ∀ᵐ x ∂volume.restrict (KJ l), x ∈ KJ l := ae_restrict_mem hKm
  have h3 : ∀ᵐ x ∂volume.restrict (KJ l), x ∉ {z | ∃ n, (fl l)^[n] z = 0} :=
    ae_restrict_of_ae ((prezero_countable l).measure_zero volume |> measure_eq_zero_iff_ae_notMem.1)
  obtain ⟨z₀, hd, hzK, hz0⟩ := (h1.and (h2.and h3)).exists
  simp only [mem_ofPred_eq, not_exists] at hz0
  obtain ⟨c, hc, n, hn, hnc⟩ := exists_accum (N₀ := N₀) (one_lt_norm hl hl0 h0) hzK hz0
  obtain ⟨ρ, hρ, hav⟩ := exists_ball_avoid h0 (fun h => hc (iter_PC h0 h))
  obtain ⟨e, he, heK⟩ : ∃ e ∈ ball c (ρ / 32), e ∉ KJ l := by
    by_contra h; push Not at h
    exact KJ_no_ball hl hl0 h0 (by positivity) h
  obtain ⟨τ', hτ', hτ'K⟩ := Metric.isOpen_iff.1 (isClosed_KJ l).isOpen_compl e heK
  set τ := min τ' (ρ / 32) with hτ
  have hτ0 : 0 < τ := lt_min hτ' (by positivity)
  have hτρ : τ ≤ ρ / 32 := min_le_right _ _
  have hτK : ∀ x ∈ ball e τ, x ∉ KJ l := fun x hx =>
    hτ'K (ball_subset_ball (min_le_left _ _) hx)
  -- pass to a tail so that all points are close to the limit
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
    (hnc.eventually (ball_mem_nhds c (by positivity : 0 < ρ / 32)))
  set u : ℕ → ℂ := fun i => (fl l)^[n (i₀ + i)] z₀ with hu
  have huc : ∀ i, dist (u i) c < ρ / 32 := fun i => hi₀ _ (Nat.le_add_right _ _)
  choose S hSd hSu hSn using fun i => lift_off (l := l) (n (i₀ + i)) z₀
    (ball_subset_ball (by linarith) (huc i) : u i ∈ ball c ρ) (fun j hj _ => hav j hj)
  have hsub : ∀ i, ball (u i) (ρ / 2) ⊆ ball c ρ := fun i =>
    ball_subset_ball' (by linarith [huc i])
  have hinj : ∀ i, InjOn (S i) (ball (u i) (ρ / 2)) := fun i =>
    (injOn_of_rinv (hSn i)).mono (hsub i)
  have hSd' : ∀ i, DifferentiableOn ℂ (S i) (ball (u i) (ρ / 2)) := fun i => (hSd i).mono (hsub i)
  have hSu' : ∀ i, S i (u i) = z₀ := hSu
  set r : ℕ → ℝ := fun i => ‖deriv (S i) (u i)‖ with hr
  have hr0 : ∀ i, 0 < r i := fun i => norm_pos_iff.2
    (Complex.deriv_ne_zero_of_injOn isOpen_ball (hSd' i) (hinj i) (mem_ball_self (by positivity)))
  have hrlim : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hc'
    rw [Filter.not_eventually] at hc'
    refine KJ_no_ball hl hl0 h0 (v := z₀) (r := ρ / 2 * ε / 4) (by positivity) fun z hz => ?_
    refine mem_KJ_of_frequently hl (R := ‖c‖ + ρ) fun m => ?_
    obtain ⟨i, him, hi⟩ := Filter.frequently_atTop.1 hc' m
    refine ⟨n (i₀ + i), him.trans ((Nat.le_add_left _ _).trans (hn.id_le _)), ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr0 i), not_lt] at hi
    have h4 := quarter (by positivity) (hSd' i) (hinj i)
    rw [hSu'] at h4
    obtain ⟨w, hw, rfl⟩ := h4 (ball_subset_ball (by gcongr) hz)
    have hw' := hsub i hw
    rw [hSn i w hw']
    rw [mem_ball, dist_eq_norm] at hw'
    have := norm_le_norm_add_norm_sub' w c
    linarith
  have hKC := KC_pos
  set R : ℕ → ℝ := fun i => KC * ρ * r i with hR
  have hRlim : Tendsto R atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => ?_⟩
    · simpa using hrlim.const_mul (KC * ρ)
    · exact mul_pos (mul_pos hKC hρ) (hr0 i)
  have hlim := hd.comp hRlim
  set b : ℕ → ℝ := fun i => τ * r i / (64 * Real.exp 4) with hb
  set κ : ENNReal := ENNReal.ofReal ((τ / (64 * Real.exp 4 * KC * ρ)) ^ 2) with hκ
  have hκ0 : 0 < κ := ENNReal.ofReal_pos.2 (by positivity)
  have key : ∀ i, volume (KJ l ∩ closedBall z₀ (R i)) / volume (closedBall z₀ (R i)) + κ ≤ 1 := by
    intro i
    have hRi : 0 < R i := mul_pos (mul_pos hKC hρ) (hr0 i)
    have hbi : 0 < b i := by have := hr0 i; positivity
    have heu : e ∈ ball (u i) (ρ / 2 / 4) := by
      rw [mem_ball] at he ⊢
      have := dist_triangle_right e (u i) c
      linarith [huc i]
    have h4 : ball e τ ⊆ ball (u i) (ρ / 2 / 2) := by
      refine ball_subset_ball' ?_
      rw [mem_ball] at heu; linarith
    have h5 : ball e τ ⊆ ball (u i) (ρ / 2) := h4.trans (ball_subset_ball (by linarith))
    have h6 := quarter hτ0 ((hSd' i).mono h5) ((hinj i).mono h5)
    have h7 := koebe_deriv_ge (by positivity) (hSd' i) (hinj i) heu
    have h8 : ball (S i e) (b i) ⊆ closedBall z₀ (R i) \ KJ l := by
      intro x hx
      have h9 : b i ≤ τ * ‖deriv (S i) e‖ / 4 := by
        rw [hb]
        simp only
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        calc τ * r i * 4 ≤ τ * (16 * Real.exp 4 * ‖deriv (S i) e‖) * 4 := by gcongr
          _ = _ := by ring
      obtain ⟨w, hw, rfl⟩ := h6 (ball_subset_ball h9 hx)
      refine ⟨?_, fun hK => hτK w hw ?_⟩
      · have h10 := koebe_growth (by positivity) (hSd' i) (hinj i) (h4 hw)
        rw [hSu'] at h10
        rw [mem_closedBall, dist_eq_norm]
        refine h10.trans ?_
        rw [hR]
        have := hr0 i
        change KC * (ρ / 2) * r i ≤ KC * ρ * r i
        gcongr; linarith
      · have := iter_mem_KJ hK (n (i₀ + i))
        rwa [hSn i w (hsub i (h5 hw))] at this
    have h9 : volume (KJ l ∩ closedBall z₀ (R i)) + volume (ball (S i e) (b i)) ≤
        volume (closedBall z₀ (R i)) := by
      rw [← measure_union _ measurableSet_ball]
      · refine measure_mono (union_subset inter_subset_right (h8.trans sdiff_subset))
      · exact Set.disjoint_left.2 fun x hx hx' => (h8 hx').2 hx.1
    have hV0 : volume (closedBall z₀ (R i)) ≠ 0 := (measure_closedBall_pos _ _ hRi).ne'
    have hVt : volume (closedBall z₀ (R i)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have h10 : volume (ball (S i e) (b i)) = κ * volume (closedBall z₀ (R i)) := by
      rw [Complex.volume_ball, Complex.volume_closedBall, ← mul_assoc, hκ,
        ← ENNReal.ofReal_pow hbi.le, ← ENNReal.ofReal_pow hRi.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have := (hr0 i).ne'
      simp only [hb, hR]
      field_simp
    rw [h10] at h9
    rw [← ENNReal.div_self hV0 hVt]
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right h9 _)
    rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hV0 hVt]
  have h4 := le_of_tendsto' (hlim.add_const κ) key
  have h5 : κ ≤ 0 := by
    have : (1 : ENNReal) + κ ≤ 1 + 0 := by simpa using h4
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 this
  exact absurd hκ0 (not_lt.2 h5)

end

end

/-! ### Coded sets and holomorphic families of iterated function systems -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- A set coded by sequences of `M` symbols, with points separated according to the first
different symbol, has large Hausdorff dimension. -/
private theorem dimH_coded {M : ℕ} {r t c : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (hc : 0 < c)
    (hM : 1 ≤ M * r ^ t) (E : (ℕ → Fin M) → ℂ)
    (hE : ∀ w w' : ℕ → Fin M, ∀ k, (∀ i < k, w i = w' i) → w k ≠ w' k → c * r ^ k ≤ ‖E w - E w'‖) :
    ENNReal.ofReal t ≤ dimH (range E) := by
  have hrt : r ^ t < 1 := Real.rpow_lt_one hr.le hr1 ht
  have hrt0 : 0 < r ^ t := Real.rpow_pos_of_pos hr t
  have hM1 : 1 < M := by
    have : (1 : ℝ) < M := by
      by_contra h
      push Not at h
      have h2 : (M : ℝ) * r ^ t ≤ 1 * r ^ t := by gcongr
      linarith
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hfirst : ∀ w w' : ℕ → Fin M, w ≠ w' → ∃ k, (∀ i < k, w i = w' i) ∧ w k ≠ w' k := by
    intro w w' h
    have h1 : ∃ k, w k ≠ w' k := Function.ne_iff.1 h
    exact ⟨Nat.find h1, fun i hi => by simpa using Nat.find_min h1 hi, Nat.find_spec h1⟩
  have hinj : Injective E := by
    intro w w' h
    by_contra hne
    obtain ⟨k, h1, h2⟩ := hfirst w w' hne
    have := hE w w' k h1 h2
    rw [h, sub_self, norm_zero] at this
    have : 0 < c * r ^ k := by positivity
    linarith
  have : Nonempty (ℕ → Fin M) := ⟨fun _ => ⟨0, by omega⟩⟩
  let f : ℂ → ℝ := fun z => Real.ofDigits (invFun E z)
  have hfE : ∀ w, f (E w) = Real.ofDigits w := fun w => by
    simp only [f, leftInverse_invFun hinj w]
  have hhold : HolderOnWith (Real.toNNReal ((c⁻¹) ^ t)) (Real.toNNReal t) f (range E) := by
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
    rw [hfE, hfE]
    rcases eq_or_ne w w' with rfl | hne
    · simp
    obtain ⟨k, h1, h2⟩ := hfirst w w' hne
    have h3 := hE w w' k h1 h2
    have h4 := Real.abs_ofDigits_sub_ofDigits_le h1
    have hpos : 0 < ‖E w - E w'‖ := lt_of_lt_of_le (by positivity) h3
    have h5 : ((M : ℝ) ^ k)⁻¹ ≤ (c⁻¹) ^ t * ‖E w - E w'‖ ^ t := by
      have h6 : ((M : ℝ) ^ k)⁻¹ ≤ (r ^ t) ^ k := by
        rw [← inv_pow]
        gcongr
        rw [inv_le_iff_one_le_mul₀ hM0]; linarith
      refine h6.trans ?_
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
        hr.le,
        mul_comm t, Real.rpow_mul hr.le, Real.rpow_natCast]
      gcongr
      rw [le_inv_mul_iff₀ hc]; exact h3
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ ht.le,
      ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofNNReal_toNNReal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h4.trans h5)
  have h1 := hhold.dimH_image_le (Real.toNNReal_pos.2 ht)
  have h2 : Ico (0 : ℝ) 1 ⊆ f '' range E := by
    intro x hx
    have : NeZero M := ⟨by omega⟩
    exact ⟨E (Real.digits x M), ⟨_, rfl⟩, by rw [hfE, Real.ofDigits_digits hM1 hx]⟩
  have h3 : dimH (Ico (0 : ℝ) 1) = 1 := by
    have h4 : (interior (Ico (0 : ℝ) 1)).Nonempty := by
      rw [interior_Ico]; exact ⟨1 / 2, by norm_num⟩
    simpa using Real.dimH_of_nonempty_interior h4
  have h4 := h3 ▸ (dimH_mono h2).trans h1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht)) (Or.inl ENNReal.coe_ne_top),
    one_mul] at h4
  exact h4

/-- Finite compositions of a family of maps along a word. -/
private def cp {M : ℕ} (Φ : Fin M → ℂ × ℂ → ℂ) (l e : ℂ) : ℕ → (ℕ → Fin M) → ℂ
  | 0, _ => e
  | k + 1, w => Φ (w 0) (l, cp Φ l e k fun i => w (i + 1))

/-- A holomorphic family of iterated function systems on a disc. -/
private structure Ifs (M : ℕ) (Φ : Fin M → ℂ × ℂ → ℂ) (D : Set ℂ) (R r s : ℝ) : Prop where
  hR : 0 < R
  hD : IsOpen D
  hr : 0 < r
  hs : 0 < s
  hd : ∀ i, DifferentiableOn ℂ (Φ i) (D ×ˢ ball 0 (2 * R))
  hb : ∀ i, ∀ l ∈ D, ∀ z ∈ ball (0 : ℂ) (2 * R), ‖Φ i (l, z)‖ ≤ R / 4
  hc : ∀ i, ∀ l ∈ D, ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R,
    r * ‖a - b‖ ≤ ‖Φ i (l, a) - Φ i (l, b)‖
  hsep : ∀ i j, i ≠ j → ∀ l ∈ D, ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R,
    s ≤ ‖Φ i (l, a) - Φ j (l, b)‖

namespace Ifs
variable {M : ℕ} {Φ : Fin M → ℂ × ℂ → ℂ} {D : Set ℂ} {R r s : ℝ} (H : Ifs M Φ D R r s)
include H

private theorem slice (i : Fin M) {l : ℂ} (hl : l ∈ D) :
    DifferentiableOn ℂ (fun z => Φ i (l, z)) (ball 0 (2 * R)) :=
  (H.hd i).comp (by fun_prop) fun _ hz => ⟨hl, hz⟩

private theorem mem_ball_R (i : Fin M) {l : ℂ} (hl : l ∈ D) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    Φ i (l, z) ∈ ball (0 : ℂ) R := by
  have hR := H.hR
  rw [mem_ball_zero_iff]
  have := H.hb i l hl z (ball_subset_ball (by linarith) hz)
  linarith

private theorem contract (i : Fin M) {l : ℂ} (hl : l ∈ D) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) R)
    (hb : b ∈ ball (0 : ℂ) R) : ‖Φ i (l, a) - Φ i (l, b)‖ ≤ 1 / 2 * ‖a - b‖ := by
  have hR := H.hR
  have h1 := H.slice i hl
  refine (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := fun z => Φ i (l, z))
    (fun x hx => h1.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx)))
    (fun x hx => ?_) hb ha
  rw [mem_ball] at hx
  have h2 : closedBall x (R / 2) ⊆ ball 0 (2 * R) := closedBall_subset_ball' (by linarith)
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
    ((h1.mono h2).diffContOnCl_ball Subset.rfl)
    (fun w hw => H.hb i l hl w (h2 (sphere_subset_closedBall hw)))
  refine h3.trans (le_of_eq ?_)
  field_simp; norm_num

private theorem cp_mem {l e : ℂ} (hl : l ∈ D) (he : e ∈ ball (0 : ℂ) R) (k : ℕ) (w : ℕ → Fin M) :
    cp Φ l e k w ∈ ball (0 : ℂ) R := by
  induction k generalizing w with
  | zero => exact he
  | succ k ih => exact H.mem_ball_R _ hl (ih _)

private theorem cp_sub_le {l e e' : ℂ} (hl : l ∈ D) (he : e ∈ ball (0 : ℂ) R)
    (he' : e' ∈ ball (0 : ℂ) R)
    (k j : ℕ) (w : ℕ → Fin M) :
    ‖cp Φ l e k w - cp Φ l e' (k + j) w‖ ≤ (1 / 2) ^ k * (2 * R) := by
  induction k generalizing w with
  | zero =>
    have h1 := H.cp_mem hl he' (0 + j) w
    rw [mem_ball_zero_iff] at he h1
    refine (norm_sub_le _ _).trans ?_
    simp only [cp, pow_zero, one_mul]
    linarith
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by ring]
    refine (H.contract _ hl (H.cp_mem hl he _ _) (H.cp_mem hl he' _ _)).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr
    exact ih _

private theorem cp_diff {e : ℂ} (he : e ∈ ball (0 : ℂ) R) (k : ℕ) (w : ℕ → Fin M) :
    DifferentiableOn ℂ (fun l => cp Φ l e k w) D := by
  have hR := H.hR
  induction k generalizing w with
  | zero => exact differentiableOn_const _
  | succ k ih =>
    refine (H.hd (w 0)).comp (f := fun l => (l, cp Φ l e k fun i => w (i + 1)))
      (differentiableOn_id.prodMk (ih _)) fun l hl => ⟨hl, ?_⟩
    exact ball_subset_ball (by linarith) (H.cp_mem hl he _ _)

/-- The coding map of the limit sets: holomorphic in the parameter, equivariant, and approximated by
finite compositions. -/
private theorem exists_coding : ∃ P : ℂ → (ℕ → Fin M) → ℂ,
    (∀ w, DifferentiableOn ℂ (fun l => P l w) D) ∧
    (∀ l ∈ D, ∀ w, P l w ∈ ball (0 : ℂ) R) ∧
    (∀ l ∈ D, ∀ w, P l w = Φ (w 0) (l, P l fun i => w (i + 1))) ∧
    (∀ l ∈ D, ∀ e ∈ ball (0 : ℂ) R, ∀ k w, ‖cp Φ l e k w - P l w‖ ≤ (1 / 2) ^ k * (2 * R)) := by
  have hR := H.hR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hcau : ∀ l ∈ D, ∀ w, CauchySeq fun k => cp Φ l 0 k w := by
    intro l hl w
    refine cauchySeq_of_le_geometric_two (C := 4 * R) fun k => ?_
    rw [dist_eq_norm]
    refine (H.cp_sub_le hl h0 h0 k 1 w).trans (le_of_eq ?_)
    rw [one_div, inv_pow]; field_simp; norm_num
  let P : ℂ → (ℕ → Fin M) → ℂ := fun l w => limUnder atTop fun k => cp Φ l 0 k w
  have hP : ∀ l ∈ D, ∀ w, Tendsto (fun k => cp Φ l 0 k w) atTop (𝓝 (P l w)) :=
    fun l hl w => (hcau l hl w).tendsto_limUnder
  have h4 : ∀ l ∈ D, ∀ e ∈ ball (0 : ℂ) R, ∀ k w,
      ‖cp Φ l e k w - P l w‖ ≤ (1 / 2) ^ k * (2 * R) := by
    intro l hl e he k w
    have h1 : Tendsto (fun j => cp Φ l 0 (k + j) w) atTop (𝓝 (P l w)) := by
      have := (tendsto_add_atTop_iff_nat k).2 (hP l hl w)
      simpa only [add_comm] using this
    exact le_of_tendsto' (tendsto_const_nhds.sub h1).norm fun j => H.cp_sub_le hl he h0 k j w
  have hmem' : ∀ l ∈ D, ∀ w, ‖P l w‖ ≤ R / 4 := by
    intro l hl w
    refine le_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 (hP l hl w)).norm
      (Eventually.of_forall fun k => ?_)
    exact H.hb _ l hl _ (ball_subset_ball (by linarith) (H.cp_mem hl h0 _ _))
  have hmem : ∀ l ∈ D, ∀ w, P l w ∈ ball (0 : ℂ) R := fun l hl w => by
    rw [mem_ball_zero_iff]; linarith [hmem' l hl w]
  refine ⟨P, fun w => ?_, hmem, fun l hl w => ?_, h4⟩
  · have h5 : TendstoLocallyUniformlyOn (fun k l => cp Φ l 0 k w) (fun l => P l w) atTop D := by
      refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h6 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * (2 * R)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const (2 * R)
        simpa using this
      filter_upwards [h6.eventually_lt_const hε] with k hk l hl
      rw [dist_comm, dist_eq_norm]
      exact (h4 l hl 0 h0 k w).trans_lt hk
    exact h5.differentiableOn (Eventually.of_forall fun k => H.cp_diff h0 k w) H.hD
  · have h5 := (tendsto_add_atTop_iff_nat 1).2 (hP l hl w)
    refine tendsto_nhds_unique h5 ?_
    have h6 : ContinuousAt (fun z => Φ (w 0) (l, z)) (P l fun i => w (i + 1)) :=
      ((H.slice (w 0) hl).differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith) (hmem l hl _)))).continuousAt
    exact h6.tendsto.comp (hP l hl fun i => w (i + 1))

private theorem coding_sep {P : ℂ → (ℕ → Fin M) → ℂ} (h1 : ∀ l ∈ D, ∀ w, P l w ∈ ball (0 : ℂ) R)
    (h2 : ∀ l ∈ D, ∀ w, P l w = Φ (w 0) (l, P l fun i => w (i + 1))) {l : ℂ} (hl : l ∈ D) (k : ℕ) :
    ∀ w w' : ℕ → Fin M, (∀ i < k, w i = w' i) → w k ≠ w' k → r ^ k * s ≤ ‖P l w - P l w'‖ := by
  induction k with
  | zero =>
    intro w w' _ h
    rw [h2 l hl w, h2 l hl w', pow_zero, one_mul]
    exact H.hsep _ _ h l hl _ (h1 l hl _) _ (h1 l hl _)
  | succ k ih =>
    intro w w' h h'
    rw [h2 l hl w, h2 l hl w', ← h 0 (by omega), pow_succ', mul_assoc]
    refine le_trans ?_ (H.hc (w 0) l hl _ (h1 l hl _) _ (h1 l hl _))
    have := H.hr
    gcongr
    exact ih _ _ (fun i hi => h (i + 1) (by omega)) h'

end Ifs

end

/-! ### The function `(exp z - 1) / z` -/

section
open Function Metric Set Filter Topology

/-- Removable extension of `(exp z - 1) / z` (`dslope Complex.exp 0`), taking value `1` at `0`. -/
private noncomputable def EE (z : ℂ) : ℂ := dslope Complex.exp 0 z

private theorem EE_mul (z : ℂ) : z * EE z = Complex.exp z - 1 := by
  have := sub_smul_dslope Complex.exp 0 z
  simpa [EE] using this

private theorem EE_zero : EE 0 = 1 := by simp [EE]

private theorem continuous_EE : Continuous EE := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | h
  · exact continuousAt_dslope_same.2 Complex.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne h).2 Complex.continuous_exp.continuousAt

private theorem EE_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖EE z - 1‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [EE_zero]
  have h1 := Complex.norm_exp_sub_one_sub_id_le hz
  have h2 : Complex.exp z - 1 - z = z * (EE z - 1) := by rw [mul_sub, EE_mul]; ring
  rw [h2, norm_mul, sq] at h1
  exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h)

private theorem EE_bounds : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ z : ℂ, ‖z‖ ≤ 2 * Real.pi * 998 / 999 → c ≤ ‖EE z‖ ∧ ‖EE z‖ ≤ C := by
  have hπ := Real.pi_pos
  have hK := isCompact_closedBall (0 : ℂ) (2 * Real.pi * 998 / 999)
  have hne : (closedBall (0 : ℂ) (2 * Real.pi * 998 / 999)).Nonempty :=
    ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne continuous_EE.norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne continuous_EE.norm.continuousOn
  have hpos : 0 < ‖EE a‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h1 := EE_mul a
    rw [h, mul_zero] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h1.symm)
    rw [mem_closedBall_zero_iff, hn] at ha
    have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos hπ]
    rw [h2] at ha
    rcases eq_or_ne n 0 with h0 | h0
    · rw [hn, h0] at h; simp [EE_zero] at h
    · have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      nlinarith
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (2 * Real.pi * 998 / 999) := mem_closedBall_self
    (by positivity)
  refine ⟨‖EE a‖, ‖EE b‖, hpos, ?_, ?_, fun z hz => ?_⟩
  · have := hmin h0
    simpa [EE_zero] using this
  · have := hmax h0
    simpa [EE_zero] using this
  · have hz' : z ∈ closedBall (0 : ℂ) (2 * Real.pi * 998 / 999) := by simpa using hz
    exact ⟨hmin hz', hmax hz'⟩

private theorem geom_EE {v : ℂ} (hv : v ≠ 0) (j : ℕ) :
    EE v * ∑ i ∈ Finset.range j, Complex.exp v ^ i = j * EE (j * v) := by
  have h1 := mul_geom_sum (Complex.exp v) j
  rw [← Complex.exp_nat_mul, ← EE_mul, ← EE_mul] at h1
  refine mul_left_cancel₀ hv ?_
  linear_combination h1

end

/-! ### Local inverse near the origin and backward orbits -/

section
open Function Metric Set Filter Topology

private theorem prod_roots {ϖ : ℂ} {q : ℕ} (hq : 0 < q) (h : IsPrimitiveRoot ϖ q) (ζ : ℂ) :
    ∏ i ∈ Finset.range q, (ζ - ϖ ^ i) = ζ ^ q - 1 := by
  have h1 := h.pow_sub_pow_eq_prod_sub_mul ζ 1 hq
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_bij (fun i _ => ϖ ^ i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Polynomial.mem_nthRootsFinset hq, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact h.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  · intro z hz
    rw [Polynomial.mem_nthRootsFinset hq] at hz
    have : NeZero q := ⟨hq.ne'⟩
    obtain ⟨i, hi, hi2⟩ := h.eq_pow_of_pow_eq_one hz
    exact ⟨i, Finset.mem_range.2 hi, hi2⟩
  · intro i _; rw [mul_one]

private theorem prod_close {q : ℕ} {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) {x y : ℕ → ℂ}
    (hx : ∀ i < q, ‖x i‖ ≤ B) (hy : ∀ i < q, ‖y i‖ ≤ B) (h : ∀ i < q, ‖x i - y i‖ ≤ ε) :
    ‖∏ i ∈ Finset.range q, x i - ∏ i ∈ Finset.range q, y i‖ ≤ q * ε * B ^ q := by
  have hprod : ∀ k ≤ q, ‖∏ i ∈ Finset.range k, y i‖ ≤ B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, norm_mul, pow_succ]
      gcongr
      exacts [ih (by omega), hy k (by omega)]
  have key : ∀ k ≤ q, ‖∏ i ∈ Finset.range k, x i - ∏ i ∈ Finset.range k, y i‖ ≤ k * ε * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set a := ∏ i ∈ Finset.range k, x i
      set b := ∏ i ∈ Finset.range k, y i
      have h1 : a * x k - b * y k = (a - b) * x k + b * (x k - y k) := by ring
      have hB0 : 0 ≤ B := by linarith
      have h2 : B ^ k ≤ B ^ (k + 1) := pow_le_pow_right₀ hB (Nat.le_succ k)
      rw [h1]
      calc _ ≤ ‖a - b‖ * ‖x k‖ + ‖b‖ * ‖x k - y k‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ k * ε * B ^ k * B + B ^ k * ε := by
            gcongr
            exacts [ih (by omega), hx k (by omega), hprod k (by omega), h k (by omega)]
        _ ≤ k * ε * B ^ (k + 1) + B ^ (k + 1) * ε := by rw [mul_assoc, ← pow_succ]; gcongr
        _ = _ := by push_cast; ring
  exact key q le_rfl

private theorem differentiableAt_gl' {l w : ℂ} (hl0 : l ≠ 0) (hw : 4 * ‖w‖ < ‖l‖ ^ 2) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => gl p.1 p.2) (l, w) := by
  have hln := norm_pos_iff.2 hl0
  have h1 : 1 + 4 * w / l ^ 2 ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rwa [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_lt_one (by positivity)]
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 + 4 * p.2 / p.1 ^ 2) (l, w) := by
    have h3 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1 ^ 2)⁻¹) (l, w) :=
      DifferentiableAt.fun_inv (by fun_prop) (pow_ne_zero _ hl0)
    simp only [div_eq_mul_inv]
    fun_prop
  have h4 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ => (1 + 4 * p.2 / p.1 ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹)) (l, w) :=
    h2.cpow_const h1
  unfold gl
  fun_prop

/-- Iterated local inverses depend holomorphically on all data. -/
private theorem gl_iter_diff {l y : ℂ → ℂ} {s : ℂ} (hl : DifferentiableAt ℂ l s)
    (hy : DifferentiableAt ℂ y s) (hl0 : l s ≠ 0) (j : ℕ)
    (h : ∀ i < j, 4 * ‖(gl (l s))^[i] (y s)‖ < ‖l s‖ ^ 2) :
    DifferentiableAt ℂ (fun s => (gl (l s))^[j] (y s)) s := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    simp only [iterate_succ_apply']
    exact (differentiableAt_gl' hl0 (h j (by omega))).comp s
      (f := fun s => (l s, (gl (l s))^[j] (y s))) (hl.prodMk (ih fun i hi => h i (by omega)))

private theorem gl_zero (l : ℂ) : gl l 0 = 0 := by simp [gl]

private theorem gl_ne_zero {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ 0) (i : ℕ) : (gl l)^[i] z ≠ 0 := fun
    h => by
  have := iter_gl hl i z
  rw [h, iter_zero] at this
  exact hz this.symm

private theorem gl_iter_le {l : ℂ} (hl : 1 / 2 ≤ ‖l‖) (z : ℂ) (i : ℕ) : ‖(gl l)^[i] z‖ ≤ 4 ^ i *
    ‖z‖ := by
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    have h1 := norm_gl_le hl0 ((gl l)^[i] z)
    rw [pow_succ', mul_assoc]
    nlinarith [norm_nonneg (gl l ((gl l)^[i] z))]

private theorem fl_le_three {l z : ℂ} (hl : ‖l‖ ≤ 2) (hz : ‖z‖ ≤ 1) : ‖fl l z‖ ≤ 3 * ‖z‖ := by
  have h1 : fl l z = (l + z) * z := by simp only [fl]; ring
  rw [h1, norm_mul]
  gcongr
  exact (norm_add_le _ _).trans (by linarith)

private theorem fl_iter_le {l : ℂ} (hl : ‖l‖ ≤ 2) {z : ℂ} {q : ℕ} (hz : 4 ^ q * ‖z‖ ≤ 1) {i : ℕ}
    (hi : i ≤ q) : ‖(fl l)^[i] z‖ ≤ 4 ^ i * ‖z‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 : (4 : ℝ) ^ i ≤ 4 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : ‖(fl l)^[i] z‖ ≤ 1 := h1.trans (le_trans (by gcongr) hz)
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (fl_le_three hl h3).trans (by nlinarith [norm_nonneg ((fl l)^[i] z)])

namespace Par
variable (p : Par)

/-- The comparison constant for one turn. -/
private noncomputable def Λ : ℝ := (4 ^ p.q) ^ p.q

private theorem one_le_Λ : 1 ≤ p.Λ := one_le_pow₀ (one_le_pow₀ (by norm_num))

private theorem W_comp {a b : ℂ} (hb : b ≠ 0) (h : ‖a‖ ≤ 4 ^ p.q * ‖b‖) (ha : a ≠ 0) :
    ‖p.W b‖ ≤ p.Λ * ‖p.W a‖ := by
  have hA := norm_pos_iff.2 p.hA
  have hq : (0 : ℝ) < p.q := by exact_mod_cast p.q_pos
  have ha' := norm_pos_iff.2 ha
  have hb' := norm_pos_iff.2 hb
  have hΛ : 0 < p.Λ := one_pos.trans_le p.one_le_Λ
  rw [norm_W, norm_W, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀
    (by positivity)]
  calc p.q * ‖p.A‖ * ‖a‖ ^ p.q ≤ p.q * ‖p.A‖ * (4 ^ p.q * ‖b‖) ^ p.q := by gcongr
    _ = _ := by rw [Λ, mul_pow]; ring

private theorem W_iter_gl {l z : ℂ} (hl : 1 / 2 ≤ ‖l‖) (hl2 : ‖l‖ ≤ 2) (hz : z ≠ 0)
    (hz1 : 4 ^ p.q * (4 ^ p.q * ‖z‖) ≤ 1) : (gl l)^[p.q] z ≠ 0 ∧
    ‖p.W z‖ ≤ p.Λ * ‖p.W ((gl l)^[p.q] z)‖ ∧ ‖p.W ((gl l)^[p.q] z)‖ ≤ p.Λ * ‖p.W z‖ := by
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := gl_ne_zero hl0 hz p.q
  have h2 := gl_iter_le hl z p.q
  refine ⟨h1, p.W_comp hz h2 h1, p.W_comp h1 ?_ hz⟩
  have h3 := fl_iter_le hl2 (z := (gl l)^[p.q] z) (q := p.q) (i := p.q)
    (le_trans (by gcongr) hz1) le_rfl
  rwa [iter_gl hl0] at h3

private theorem gl_ratio (i : ℕ) : Tendsto (fun x : ℂ × ℂ => (gl x.1)^[i] x.2 / x.2)
    (𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 (p.l0⁻¹ ^ i)) := by
  have hne : ∀ᶠ x : ℂ × ℂ in 𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ), x.2 ≠ 0 :=
    (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)).prod_inr _
  have hl1 : ∀ᶠ x : ℂ × ℂ in 𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ), 1 / 2 < ‖x.1‖ := by
    refine Eventually.prod_inl (p := fun l : ℂ => 1 / 2 < ‖l‖) ?_ _
    exact continuous_norm.continuousAt.eventually_const_lt (by simp only [p.norm_l0]; norm_num)
  have hz0 : Tendsto (fun x : ℂ × ℂ => ‖x.2‖) (𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h1.comp tendsto_snd
  have hg0 : ∀ i, Tendsto (fun x : ℂ × ℂ => (gl x.1)^[i] x.2) (𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    intro i
    refine squeeze_zero_norm' (hl1.mono fun x hx => gl_iter_le hx.le x.2 i) ?_
    simpa using hz0.const_mul ((4 : ℝ) ^ i)
  induction i with
  | zero =>
    refine tendsto_const_nhds.congr' (hne.mono fun x hx => ?_)
    simp [div_self hx]
  | succ i ih =>
    have h1 : Tendsto (fun x : ℂ × ℂ => (x.1 + (gl x.1)^[i + 1] x.2)⁻¹) (𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ))
        (𝓝 p.l0⁻¹) := by
      have := (tendsto_fst.add (hg0 (i + 1))).inv₀ (by simpa using p.l0_ne)
      simpa using this
    have h2 := h1.mul ih
    rw [← pow_succ'] at h2
    refine h2.congr' ?_
    filter_upwards [hne, hl1] with x hx hl
    have hl0 : x.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 := fl_gl hl0 ((gl x.1)^[i] x.2)
    rw [iterate_succ_apply']
    set u := gl x.1 ((gl x.1)^[i] x.2) with hu
    have h4 : (x.1 + u) * u = (gl x.1)^[i] x.2 := by rw [← h3]; simp only [fl]; ring
    have h5 : x.1 + u ≠ 0 := fun h => by
      rw [h, zero_mul] at h4
      exact gl_ne_zero hl0 hx i h4.symm
    rw [← h4]; field_simp

private theorem crit_tendsto : Tendsto (fun n => (fl p.l0)^[n] (-p.l0 / 2)) atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := p.crit_enters
  set x := (fl p.l0)^[n₀] (-p.l0 / 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h4q : (0 : ℝ) < 4 ^ p.q := by positivity
  obtain ⟨R, hR, h⟩ := p.exists_norm_lt (δ := min ε 1 / 4 ^ p.q) (by positivity)
  obtain ⟨I, hI⟩ := exists_nat_ge (4 * R)
  refine ⟨n₀ + p.q * I, fun n hn => ?_⟩
  set k := (n - n₀) / p.q
  set r := (n - n₀) % p.q
  have hrq : r < p.q := Nat.mod_lt _ p.q_pos
  have hkr : p.q * k + r = n - n₀ := Nat.div_add_mod _ _
  have hkI : I ≤ k := (Nat.le_div_iff_mul_le p.q_pos).2 (by rw [mul_comm]; omega)
  have h1 := p.At_orbit hn₀ k
  have h2 : ‖(fl p.l0)^[p.q * k] x‖ < min ε 1 / 4 ^ p.q := by
    refine h _ (le_trans ?_ h1.2.2)
    have : (I : ℝ) ≤ k := by exact_mod_cast hkI
    linarith [norm_nonneg (p.W x)]
  rw [lt_div_iff₀ h4q, mul_comm] at h2
  have h3 := fl_iter_le (l := p.l0) (by rw [p.norm_l0]; norm_num) (h2.le.trans (min_le_right _ _))
    hrq.le
  have h4 : (fl p.l0)^[n] (-p.l0 / 2) = (fl p.l0)^[r] ((fl p.l0)^[p.q * k] x) := by
    rw [← iterate_add_apply, ← iterate_add_apply]; congr 2; omega
  rw [dist_zero_right, h4]
  refine h3.trans_lt (lt_of_le_of_lt ?_ (h2.trans_le (min_le_left _ _)))
  gcongr
  exact (by norm_num : (1 : ℝ) ≤ 4)

/-- The backward orbit of a nonzero prezero with large coordinate `W` stays small and converges to
the origin, and in the coordinate `W` it is close to a translation orbit. -/
private theorem back_chain : ∃ R : ℝ, 0 < R ∧ ∀ y : ℂ, y ≠ 0 → R ≤ ‖p.W y‖ →
    (∃ m, (fl p.l0)^[m] y = 0) →
    (∀ i : ℕ, ‖-p.W ((gl p.l0)^[p.q * i] y) - (-p.W y + i)‖ ≤ 1 / 10 * i ∧
      (‖p.W y‖ + i) / 4 ≤ ‖p.W ((gl p.l0)^[p.q * i] y)‖) ∧
    (∀ n, ‖(gl p.l0)^[n] y‖ < 1 / 8) ∧
    Tendsto (fun n => (gl p.l0)^[n] y) atTop (𝓝 0) := by
  have h4q : (1 : ℝ) ≤ 4 ^ p.q := one_le_pow₀ (by norm_num)
  have hR₁ := p.R₁_pos
  have hΛ := p.one_le_Λ
  have hl1 : 1 / 2 ≤ ‖p.l0‖ := by rw [p.norm_l0]; norm_num
  have hl2 : ‖p.l0‖ ≤ 2 := by rw [p.norm_l0]; norm_num
  obtain ⟨Rs, hRs, hs⟩ := p.exists_norm_lt (δ := 1 / 8 / (4 ^ p.q * 4 ^ p.q)) (by positivity)
  set R₂ : ℝ := max (p.Λ * p.R₁) Rs with hR₂
  have hR₂0 : 0 < R₂ := hRs.trans_le (le_max_right _ _)
  have hR₂1 : p.R₁ ≤ R₂ := le_trans (by nlinarith) (le_max_left _ _)
  refine ⟨4 * R₂, by positivity, fun y hy hyR ⟨m, hm⟩ => ?_⟩
  have hnAt : y ∉ p.At := fun h => p.At_ne_zero h m hm
  have hre : (p.W y).re < -‖p.W y‖ / 2 := by
    by_contra hc
    exact hnAt ⟨hy, by linarith, not_lt.1 hc⟩
  have hz : ∀ i, (gl p.l0)^[p.q * i] y ≠ 0 := fun i => gl_ne_zero p.l0_ne hy _
  have key := seq_near (U := fun i => -p.W ((gl p.l0)^[p.q * i] y)) (R := R₂) (ε := 1 / 10) hR₂0
    le_rfl (fun i hi => by
      rw [norm_neg] at hi
      have h1 := hs _ ((le_max_right _ _).trans hi)
      rw [lt_div_iff₀ (by positivity)] at h1
      have h2 := p.W_iter_gl hl1 hl2 (hz i) (by linarith)
      rw [← iterate_add_apply, show p.q + p.q * i = p.q * (i + 1) by ring] at h2
      have h3 : p.R₁ ≤ ‖p.W ((gl p.l0)^[p.q * (i + 1)] y)‖ := by
        have h4 : p.Λ * p.R₁ ≤ p.Λ * ‖p.W ((gl p.l0)^[p.q * (i + 1)] y)‖ :=
          ((le_max_left _ _).trans hi).trans h2.2.1
        exact le_of_mul_le_mul_left h4 (by linarith)
      have h4 := (p.R₁_spec h2.1 h3).2
      rw [iter_gl_le p.l0_ne (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)),
        show p.q * (i + 1) - p.q = p.q * i by rw [Nat.mul_succ, Nat.add_sub_cancel]] at h4
      refine le_of_eq_of_le ?_ h4
      congr 1; ring)
    (by simpa using hyR) (by
      simp only [mul_zero, iterate_zero, id, norm_neg, Complex.neg_re]; linarith
        [norm_nonneg (p.W y)])
  simp only [mul_zero, iterate_zero, id, norm_neg] at key
  have hsm : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, (∀ z, R ≤ ‖p.W z‖ → ‖z‖ < δ / 4 ^ p.q) → ∀ n,
      4 * R ≤ ‖p.W y‖ + (n / p.q : ℕ) → ‖(gl p.l0)^[n] y‖ < δ := by
    intro δ hδ R hR n hn
    have h1 := (key (n / p.q)).2
    have h2 := hR _ (by linarith : R ≤ ‖p.W ((gl p.l0)^[p.q * (n / p.q)] y)‖)
    have h3 := gl_iter_le hl1 ((gl p.l0)^[p.q * (n / p.q)] y) (n % p.q)
    rw [← iterate_add_apply, Nat.mod_add_div] at h3
    rw [lt_div_iff₀ (by positivity)] at h2
    refine h3.trans_lt (lt_of_le_of_lt ?_ h2)
    rw [mul_comm]
    gcongr
    · norm_num
    · exact (Nat.mod_lt _ p.q_pos).le
  refine ⟨key, fun n => hsm (1 / 8) (by norm_num) R₂ (fun z hz => ?_) n ?_, ?_⟩
  · refine (hs z ((le_max_right _ _).trans hz)).trans_le ?_
    gcongr
    nlinarith
  · have : (0 : ℝ) ≤ (n / p.q : ℕ) := Nat.cast_nonneg _
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR, h⟩ := p.exists_norm_lt (δ := ε / 4 ^ p.q) (by positivity)
    obtain ⟨I, hI⟩ := exists_nat_ge (4 * R)
    refine ⟨p.q * I, fun n hn => ?_⟩
    rw [dist_zero_right]
    refine hsm ε hε R h n ?_
    have h1 : I ≤ n / p.q := (Nat.le_div_iff_mul_le p.q_pos).2 (by rw [mul_comm]; exact hn)
    have h2 : (I : ℝ) ≤ (n / p.q : ℕ) := by exact_mod_cast h1
    linarith [norm_nonneg (p.W y)]

/-- A prezero of the parabolic map carries an inverse branch, holomorphic in the parameter. -/
private theorem prezero_branch {y : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0) : ∃ ε δ : ℝ, 0 < ε ∧ 0 <
    δ ∧
    ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ (ball p.l0 ε ×ˢ ball 0 δ) ∧ Φ (p.l0, 0) = y ∧
      ∀ l ∈ ball p.l0 ε, ∀ z ∈ ball (0 : ℂ) δ, (fl l)^[m] (Φ (l, z)) = z := by
  have hfin : ((fun i => (fl p.l0)^[i] (-p.l0 / 2)) '' (Finset.range (m + 1) : Set ℕ)).Finite :=
    (Finset.range (m + 1)).finite_toSet.image _
  obtain ⟨δ, hδ, hav⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0
    (by rintro ⟨i, -, hi⟩; exact p.crit_ne_zero i hi)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  obtain ⟨S, hS, hSy, hSn⟩ := lift_off (l := p.l0) m y (c := 0) (r := δ) (by rw [hm]; exact h0)
    (fun i _ hi h => hav h ⟨i, by simpa using by omega, rfl⟩)
  rw [hm] at hSy
  obtain ⟨ε, hε, Φ, hΦd, hΦ1, hΦn⟩ := persist (half_lt_self hδ) m S hS hSn
  exact ⟨ε, δ / 2, hε, half_pos hδ, Φ, hΦd, (hΦ1 0 (mem_ball_self (half_pos hδ))).trans hSy, hΦn⟩

/-- A prezero of the parabolic map moves holomorphically with the parameter. -/
private theorem prezero_cont {y : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0) : ∃ ε : ℝ, 0 < ε ∧ ∃ Y : ℂ →
    ℂ,
    DifferentiableOn ℂ Y (ball p.l0 ε) ∧ Y p.l0 = y ∧ ∀ l ∈ ball p.l0 ε, (fl l)^[m] (Y l) = 0 := by
  obtain ⟨ε, δ, hε, hδ, Φ, hΦd, hΦ1, hΦn⟩ := p.prezero_branch hm
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  refine ⟨ε, hε, fun l => Φ (l, 0), ?_, hΦ1, fun l hl => hΦn l hl 0 h0⟩
  exact hΦd.comp (f := fun l : ℂ => (l, (0 : ℂ))) (by fun_prop) fun l hl => ⟨hl, h0⟩

end Par

end

/-! ### Conjugation to `z ^ 2 + c` and tools for the transfer -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- The parameter of the conjugate map `z ^ 2 + c`. -/
private noncomputable def cc (l : ℂ) : ℂ := l / 2 - l ^ 2 / 4

private theorem Tc_iter (l : ℂ) (n : ℕ) : (Tc (cc l))^[n] 0 = (fl l)^[n] (-l / 2) + l / 2 := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp only [Tc, cc, fl]; ring

private theorem cc_mem_iff {l : ℂ} (hl : ‖l‖ ≤ 3 / 2) : cc l ∈ Mandelbrot ↔ -l / 2 ∈ KJ l := by
  constructor
  · rintro ⟨R, hR⟩
    refine mem_KJ_of_frequently hl (R := R + ‖l / 2‖) fun m => ⟨m, le_rfl, ?_⟩
    have h1 := hR m
    rw [Tc_iter] at h1
    calc _ = ‖((fl l)^[m] (-l / 2) + l / 2) - l / 2‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
  · intro h
    refine ⟨3 + ‖l / 2‖, fun n => ?_⟩
    rw [Tc_iter]
    exact (norm_add_le _ _).trans (by gcongr; exact h n)

/-- Uniform closeness of a continuous family to its value at a parameter. -/
private theorem unif_close {F : ℂ × ℂ → ℂ} {l₁ c : ℂ} {ε r r' : ℝ} (hε : 0 < ε) (hr : r' < r)
    (hF : ContinuousOn F (ball l₁ ε ×ˢ ball c r)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l in 𝓝 l₁, ∀ z ∈ closedBall c r', ‖F (l, z) - F (l₁, z)‖ < η := by
  have hl₁ : l₁ ∈ ball l₁ ε := mem_ball_self hε
  have h1 : ContinuousOn (fun p : ℂ × ℂ => ‖F p - F (l₁, p.2)‖) (ball l₁ ε ×ˢ ball c r) :=
    (hF.sub (hF.comp (f := fun p : ℂ × ℂ => (l₁, p.2)) (by fun_prop) fun p hp => ⟨hl₁, hp.2⟩)).norm
  have h2 := h1.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) (isOpen_Iio (a := η))
  obtain ⟨u, v, hu, -, hlu, hcv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := l₁))
    (isCompact_closedBall c r') h2 (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain rfl : a = l₁ := ha
      exact ⟨⟨hl₁, closedBall_subset_ball hr hb⟩, by simpa using hη⟩)
  filter_upwards [hu.mem_nhds (hlu rfl)] with l hl z hz
  exact (huv ⟨hl, hcv hz⟩ : (l, z) ∈ _).2

private theorem escape_persist {l₁ e : ℂ} (he : e ∉ KJ l₁) : ∀ᶠ l in 𝓝 l₁, e ∉ KJ l := by
  simp only [KJ, mem_ofPred_eq, not_forall, not_le] at he ⊢
  obtain ⟨n, hn⟩ := he
  have h1 : Continuous fun l : ℂ => ‖(fl l)^[n] e‖ :=
    ((differentiable_iter_joint n).continuous.comp
      (by fun_prop : Continuous fun l : ℂ => (l, e))).norm
  filter_upwards [h1.continuousAt.eventually (lt_mem_nhds hn)] with l hl using ⟨n, hl⟩

/-- The position of the critical orbit at time `n`. -/
private noncomputable def Qn (n : ℕ) (l : ℂ) : ℂ := (fl l)^[n] (-l / 2)

private theorem differentiable_Qn (n : ℕ) : Differentiable ℂ (Qn n) := by
  have := (differentiable_iter_joint n).comp
    (by fun_prop : Differentiable ℂ fun l : ℂ => (l, -l / 2))
  exact this

private theorem Qn_six (n : ℕ) : Qn n 6 ≠ 0 := by
  have h1 : ∀ n, ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ (fl 6)^[n] (x : ℂ) = y := by
    intro n
    induction n with
    | zero => exact fun x hx => ⟨x, hx, rfl⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, h⟩ := ih x hx
      refine ⟨6 * y + y ^ 2, by positivity, ?_⟩
      rw [iterate_succ_apply', h]; simp [fl]
  rcases n with - | - | n
  · norm_num [Qn]
  · norm_num [Qn, fl]
  · obtain ⟨y, hy, h⟩ := h1 n 27 (by norm_num)
    have h2 : Qn (n + 1 + 1) 6 = y := by
      rw [← h, Qn, iterate_succ_apply, iterate_succ_apply]
      congr 1; norm_num [fl]
    rw [h2]; exact_mod_cast hy.ne'

private theorem Qn_isolated (n : ℕ) (l₁ : ℂ) : ∀ᶠ l in 𝓝[≠] l₁, Qn n l ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (Qn n) univ :=
    (differentiable_Qn n).differentiableOn.analyticOnNhd isOpen_univ
  rcases (ha l₁ trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h
    exact absurd (this (mem_univ 6)) (Qn_six n)
  · exact h

/-- Isolated zeros give small circles on which a function is bounded below. -/
private theorem exists_circle {F : ℂ → ℂ} {a : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 a) (hF : ContinuousOn F U)
    (h : ∀ᶠ l in 𝓝[≠] a, F l ≠ 0) : ∃ s : ℝ, 0 < s ∧ closedBall a s ⊆ U ∧
      ∃ m : ℝ, 0 < m ∧ ∀ z ∈ sphere a s, m ≤ ‖F z‖ := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨s', hs', hs'2⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h hU)
  have hs0 : 0 < s' / 2 := half_pos hs'
  have hsub : closedBall a (s' / 2) ⊆ ball a s' := closedBall_subset_ball (by linarith)
  have hsU : closedBall a (s' / 2) ⊆ U := fun z hz => (hs'2 (hsub hz)).2
  obtain ⟨z₂, hz₂, hmin⟩ := (isCompact_sphere a (s' / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hs0.le) (f := fun z => ‖F z‖)
    (hF.mono (sphere_subset_closedBall.trans hsU)).norm
  refine ⟨s' / 2, hs0, hsU, ‖F z₂‖, norm_pos_iff.2 ?_, fun z hz => hmin hz⟩
  refine (hs'2 (hsub (sphere_subset_closedBall hz₂))).1 ?_
  rintro rfl
  rw [mem_sphere, dist_self] at hz₂; exact hs0.ne hz₂

/-- Near a repelling fixed point (`1 + 2 * μ ≤ ‖l‖`), `gl l` contracts distance to the origin. -/
private theorem gl_contract {l w : ℂ} {μ : ℝ} (hμ : 0 < μ) (hl : 1 + 2 * μ ≤ ‖l‖)
    (hw : 2 * ‖w‖ ≤ μ) :
    ‖gl l w‖ ≤ (1 + μ)⁻¹ * ‖w‖ := by
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := norm_gl_le hl0 w
  have h2 : ‖gl l w‖ ≤ μ := by nlinarith [norm_nonneg (gl l w)]
  have h3 := fl_gl hl0 w
  have h4 : gl l w * (l + gl l w) = w := by
    have := h3
    simp only [fl] at this; linear_combination this
  have h5 : 1 + μ ≤ ‖l + gl l w‖ := by
    have := norm_sub_norm_le l (-gl l w)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have h6 := congrArg norm h4
  rw [norm_mul] at h6
  rw [le_inv_mul_iff₀ (by linarith), ← h6, mul_comm]
  gcongr

private theorem gl_iter_contract {l w : ℂ} {μ : ℝ} (hμ : 0 < μ) (hl : 1 + 2 * μ ≤ ‖l‖)
    (hw : 2 * ‖w‖ ≤ μ)
    (k : ℕ) : ‖(gl l)^[k] w‖ ≤ (1 + μ)⁻¹ ^ k * ‖w‖ ∧ ‖(gl l)^[k] w‖ ≤ ‖w‖ := by
  have h1 : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have h2 := gl_contract hμ hl (w := (gl l)^[k] w) (by linarith [ih.2])
    have h3 : (0 : ℝ) < (1 + μ)⁻¹ := by positivity
    constructor
    · refine h2.trans ?_
      rw [pow_succ', mul_assoc]; gcongr; exact ih.1
    · refine h2.trans (le_trans ?_ ih.2)
      exact mul_le_of_le_one_left (norm_nonneg _) h1

end

/-! ### Transfer to the parameter plane on a disc of parameters -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- Transfer, once the maps have been continued to a disc of parameters. -/
private theorem transfer_aux {l₁ : ℂ} {N₀ k₁ M : ℕ} {ε R r s t τ μ : ℝ} (hε : 0 < ε)
    (hcrit : Qn N₀ l₁ = 0)
    (hε1 : 2 * ε ≤ ‖l₁ - 1‖) (hμ : 0 < μ) (hDl : ∀ l ∈ ball l₁ ε, 1 + 2 * μ ≤ ‖l‖ ∧ ‖l‖ ≤ 3 / 2)
    (hR1 : R ≤ 1) (hr1 : r < 1) (ht : 0 < t) (hM : 1 ≤ M * r ^ t) {Φ : Fin M → ℂ × ℂ → ℂ}
    (H : Ifs M Φ (ball l₁ ε) R r s) {N : Fin M → ℕ} (hN : ∀ i, 1 ≤ N i)
    (hΦ : ∀ i, ∀ l ∈ ball l₁ ε, ∀ z ∈ ball (0 : ℂ) R, (fl l)^[N i] (Φ i (l, z)) = z)
    {Ψ : ℂ × ℂ → ℂ} (hΨd : DifferentiableOn ℂ Ψ (ball l₁ ε ×ˢ ball 0 (2 * R)))
    (hτ : 0 < τ) (hτμ : 2 * τ ≤ μ) (hτ1 : τ ≤ 1 / 8)
    (hΨb : ∀ l ∈ ball l₁ ε, ∀ z ∈ ball (0 : ℂ) (2 * R), ‖Ψ (l, z)‖ ≤ τ)
    (hΨ : ∀ l ∈ ball l₁ ε, ∀ z ∈ ball (0 : ℂ) R, (fl l)^[k₁] (Ψ (l, z)) = z)
    {e : ℂ} (he : e ∈ ball (0 : ℂ) R) (heK : ∀ l ∈ ball l₁ ε, e ∉ KJ l) :
    ENNReal.ofReal t ≤ dimH (frontier Mandelbrot) := by
  have hR := H.hR
  have hr := H.hr
  have hs := H.hs
  set D := ball l₁ ε with hD
  obtain ⟨P, hPd, hPm, hPs, hPc⟩ := H.exists_coding
  have hl₁ : l₁ ∈ D := mem_ball_self hε
  have hsub2 : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  -- a small circle around the parameter
  obtain ⟨ε₁, hε₁, hε₁D, m, hm, hmQ⟩ := exists_circle (isOpen_ball.mem_nhds hl₁ : D ∈ 𝓝 l₁)
    (differentiable_Qn N₀).continuous.continuousOn (Qn_isolated N₀ l₁)
  have hε₁ε : ε₁ < ε := by
    have h1 : l₁ + ε₁ ∈ closedBall l₁ ε₁ := by simp [abs_of_pos hε₁]
    have h2 := hε₁D h1
    simpa [hD, abs_of_pos hε₁] using h2
  have hθ0 : (0 : ℝ) < (1 + μ)⁻¹ := by positivity
  have hθ1 : (1 + μ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 + μ)⁻¹ ^ k * τ < m / 3 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const τ
    rw [zero_mul] at this
    exact (this.eventually_lt_const (by positivity)).exists
  -- the map transporting the invariant sets close to the origin
  let G : ℂ × ℂ → ℂ := fun p => (gl p.1)^[k] (Ψ p)
  have hl0 : ∀ l ∈ D, l ≠ 0 := fun l hl => norm_pos_iff.1 (by linarith [(hDl l hl).1])
  have hGb : ∀ l ∈ D, ∀ z ∈ ball (0 : ℂ) (2 * R), ‖G (l, z)‖ ≤ m / 3 ∧ ‖G (l, z)‖ ≤ τ := by
    intro l hl z hz
    have h1 := hΨb l hl z hz
    have h2 := gl_iter_contract hμ (hDl l hl).1 (w := Ψ (l, z)) (by linarith) k
    refine ⟨h2.1.trans (le_trans ?_ hk.le), h2.2.trans h1⟩
    gcongr
  have hGd : DifferentiableOn ℂ G (D ×ˢ ball 0 (2 * R)) := by
    have h1 : ∀ k : ℕ, DifferentiableOn ℂ (fun p : ℂ × ℂ => (gl p.1)^[k] (Ψ p))
        (D ×ˢ ball 0 (2 * R)) := by
      intro k
      induction k with
      | zero => exact hΨd
      | succ k ih =>
        simp only [iterate_succ_apply']
        intro p hp
        have h2 := hΨb p.1 hp.1 p.2 hp.2
        have h3 := (gl_iter_contract hμ (hDl p.1 hp.1).1 (w := Ψ p) (by linarith) k).2
        have h4 := differentiableAt_gl' (l := p.1) (w := (gl p.1)^[k] (Ψ p)) (hl0 _ hp.1)
          (by have := (hDl p.1 hp.1).1; nlinarith)
        exact h4.comp_differentiableWithinAt (f := fun p : ℂ × ℂ => (p.1, (gl p.1)^[k] (Ψ p))) p
          (differentiableWithinAt_fst.prodMk (ih p hp))
    exact h1 k
  have hGn : ∀ l ∈ D, ∀ z ∈ ball (0 : ℂ) R, (fl l)^[k₁ + k] (G (l, z)) = z := by
    intro l hl z hz
    rw [iterate_add_apply, iter_gl (hl0 l hl), hΨ l hl z hz]
  have hGco : ∀ l ∈ D, ∀ z ∈ ball (0 : ℂ) R, ∀ z' ∈ ball (0 : ℂ) R,
      ‖z - z'‖ ≤ 8 ^ (k₁ + k) * ‖G (l, z) - G (l, z')‖ := by
    intro l hl z hz z' hz'
    have h1 := iter_sub_le (hDl l hl).2 (k₁ + k) (a := G (l, z)) (b := G (l, z'))
      (by rw [hGn l hl z hz]; rw [mem_ball_zero_iff] at hz; linarith)
      (by rw [hGn l hl z' hz']; rw [mem_ball_zero_iff] at hz'; linarith)
    rwa [hGn l hl z hz, hGn l hl z' hz'] at h1
  have hGlip : ∀ l ∈ D, ∀ z ∈ ball (0 : ℂ) R, ∀ z' ∈ ball (0 : ℂ) R,
      ‖G (l, z) - G (l, z')‖ ≤ τ / (R / 2) * ‖z - z'‖ := by
    intro l hl z hz z' hz'
    have h1 : DifferentiableOn ℂ (fun z => G (l, z)) (ball 0 (2 * R)) :=
      hGd.comp (by fun_prop) fun _ hz => ⟨hl, hz⟩
    refine (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := fun z => G (l, z))
      (fun x hx => h1.differentiableAt (isOpen_ball.mem_nhds (hsub2 hx))) (fun x hx => ?_) hz' hz
    rw [mem_ball] at hx
    have h2 : closedBall x (R / 2) ⊆ ball 0 (2 * R) := closedBall_subset_ball' (by linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
      ((h1.mono h2).diffContOnCl_ball Subset.rfl)
      (fun w hw => (hGb l hl w (h2 (sphere_subset_closedBall hw))).2)
  -- composition with a holomorphic motion
  have hGP : ∀ p : ℂ → ℂ, DifferentiableOn ℂ p D → (∀ l ∈ D, p l ∈ ball (0 : ℂ) R) →
      DifferentiableOn ℂ (fun l => Qn N₀ l - G (l, p l)) D := by
    intro p hp hpb
    refine (differentiable_Qn N₀).differentiableOn.sub ?_
    exact hGd.comp (f := fun l => (l, p l)) (differentiableOn_id.prodMk hp)
      fun l hl => ⟨hl, hsub2 (hpb l hl)⟩
  -- solve for the parameters
  have hsolve : ∀ w, ∃ l ∈ ball l₁ ε₁, Qn N₀ l - G (l, P l w) = 0 := by
    intro w
    refine exists_zero_of_small (m := 2 * m / 3) hε₁
      (((hGP _ (hPd w) fun l hl => hPm l hl w).mono hε₁D).diffContOnCl_ball Subset.rfl) ?_ ?_
    · intro l hl
      have hlD := hε₁D (sphere_subset_closedBall hl)
      have h1 := hmQ l hl
      have h2 := (hGb l hlD _ (hsub2 (hPm l hlD w))).1
      have h3 := norm_sub_norm_le (Qn N₀ l) (G (l, P l w))
      linarith
    · rw [hcrit, zero_sub, norm_neg]
      have h2 := (hGb l₁ hl₁ _ (hsub2 (hPm l₁ hl₁ w))).1
      linarith
  choose lam hlam hlam0 using hsolve
  have hsub1 : ball l₁ ε₁ ⊆ D := ball_subset_closedBall.trans hε₁D
  have hlamD : ∀ w, lam w ∈ D := fun w => hsub1 (hlam w)
  -- uniform Lipschitz bound in the parameter
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ l ∈ D, ‖Qn N₀ l‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall l₁ ε).exists_bound_of_continuousOn
      (differentiable_Qn N₀).continuous.continuousOn
    exact ⟨B, fun l hl => hB l (ball_subset_closedBall hl)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB l₁ hl₁)
  set L : ℝ := (B + τ) / ((ε - ε₁) / 2) with hL
  have hερ : 0 < (ε - ε₁) / 2 := by linarith
  have hL0 : 0 < L := by positivity
  have hLip : ∀ w, ∀ a ∈ ball l₁ ε₁, ∀ b ∈ ball l₁ ε₁,
      ‖(Qn N₀ a - G (a, P a w)) - (Qn N₀ b - G (b, P b w))‖ ≤ L * ‖a - b‖ := by
    intro w a ha b hb
    have h1 := hGP _ (hPd w) fun l hl => hPm l hl w
    refine (convex_ball l₁ ε₁).norm_image_sub_le_of_norm_deriv_le
      (f := fun l => Qn N₀ l - G (l, P l w))
      (fun x hx => h1.differentiableAt (isOpen_ball.mem_nhds (hsub1 hx))) (fun x hx => ?_) hb ha
    rw [mem_ball] at hx
    have h2 : closedBall x ((ε - ε₁) / 2) ⊆ D := closedBall_subset_ball' (by linarith)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hερ
      ((h1.mono h2).diffContOnCl_ball Subset.rfl) (fun y hy => ?_)
    have hyD := h2 (sphere_subset_closedBall hy)
    exact (norm_sub_le _ _).trans
      (add_le_add (hB y hyD) (hGb y hyD _ (hsub2 (hPm y hyD w))).2)
  -- escaping points along finite words
  have hcpe : ∀ l ∈ D, ∀ j w, ∃ n, (fl l)^[n] (cp Φ l e j w) = e := by
    intro l hl j
    induction j with
    | zero => exact fun w => ⟨0, rfl⟩
    | succ j ih =>
      intro w
      obtain ⟨n, hn⟩ := ih fun i => w (i + 1)
      refine ⟨n + N (w 0), ?_⟩
      rw [cp, iterate_add_apply, hΦ _ l hl _ (H.cp_mem hl he _ _), hn]
  -- the parameters lie in the Mandelbrot set
  have hPK : ∀ l ∈ D, ∀ w, P l w ∈ KJ l := by
    intro l hl w
    have h1 : ∀ j w, ∃ n, j ≤ n ∧ ‖(fl l)^[n] (P l w)‖ ≤ R := by
      intro j
      induction j with
      | zero =>
        intro w
        have := hPm l hl w
        rw [mem_ball_zero_iff] at this
        exact ⟨0, le_rfl, this.le⟩
      | succ j ih =>
        intro w
        obtain ⟨n, hn, hn'⟩ := ih fun i => w (i + 1)
        refine ⟨n + N (w 0), by have := hN (w 0); omega, ?_⟩
        rw [hPs l hl w, iterate_add_apply, hΦ _ l hl _ (hPm l hl _)]
        exact hn'
    exact mem_KJ_of_frequently (hDl l hl).2 fun j => h1 j w
  have hin : ∀ w, cc (lam w) ∈ Mandelbrot := by
    intro w
    have hl := hlamD w
    rw [cc_mem_iff (hDl _ hl).2]
    refine mem_KJ_of_iter (hDl _ hl).2 (n := (k₁ + k) + N₀) ?_
    have h1 : (fl (lam w))^[N₀] (-lam w / 2) = G (lam w, P (lam w) w) := sub_eq_zero.1 (hlam0 w)
    rw [iterate_add_apply, h1, hGn _ hl _ (hPm _ hl w)]
    exact hPK _ hl w
  -- and are limits of parameters outside
  have hout : ∀ w, ∀ ε₂ : ℝ, 0 < ε₂ → ∃ l ∈ ball (lam w) ε₂, cc l ∉ Mandelbrot := by
    intro w ε₂ hε₂
    have hd := hGP _ (hPd w) fun l hl => hPm l hl w
    have hiso : ∀ᶠ l in 𝓝[≠] (lam w), Qn N₀ l - G (l, P l w) ≠ 0 := by
      have ha := hd.analyticOnNhd isOpen_ball
      rcases (ha _ (hlamD w)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · have h0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball _ _).isPreconnected (hlamD w) h
        obtain ⟨l, hl⟩ := NormedSpace.sphere_nonempty (x := l₁).2 hε₁.le
        have hlD := hε₁D (sphere_subset_closedBall hl)
        have h1 := hmQ l hl
        have h2 := (hGb l hlD _ (hsub2 (hPm l hlD w))).1
        have h3 := norm_sub_norm_le (Qn N₀ l) (G (l, P l w))
        have h4 : Qn N₀ l - G (l, P l w) = 0 := h0 hlD
        rw [h4, norm_zero] at h3
        linarith
      · exact h
    obtain ⟨s₂, hs₂, hs₂U, m₂, hm₂, hm₂F⟩ := exists_circle
      (Filter.inter_mem (isOpen_ball.mem_nhds (hlamD w)) (ball_mem_nhds _ hε₂))
      (hd.continuousOn.mono inter_subset_left) hiso
    have hLz : 0 < τ / (R / 2) := by positivity
    obtain ⟨j, hj⟩ : ∃ j : ℕ, τ / (R / 2) * ((1 / 2) ^ j * (2 * R)) < m₂ / 3 := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (2 * R)).const_mul (τ / (R / 2))
      rw [zero_mul, mul_zero] at this
      exact (this.eventually_lt_const (by positivity)).exists
    have hclose : ∀ l ∈ D, ‖G (l, cp Φ l e j w) - G (l, P l w)‖ < m₂ / 3 := fun l hl =>
      (hGlip l hl _ (H.cp_mem hl he j w) _ (hPm l hl w)).trans_lt
        (lt_of_le_of_lt (by gcongr; exact hPc l hl e he j w) hj)
    have hd2 := hGP _ (H.cp_diff he j w) fun l hl => H.cp_mem hl he j w
    obtain ⟨l, hl, hl0'⟩ := exists_zero_of_small (z₀ := lam w)
      (f := fun l => Qn N₀ l - G (l, cp Φ l e j w)) (m := 2 * m₂ / 3) hs₂
      ((hd2.mono (hs₂U.trans inter_subset_left)).diffContOnCl_ball Subset.rfl)
      (fun l hl => by
        have h1 := hm₂F l hl
        have h2 := hclose l (hs₂U (sphere_subset_closedBall hl)).1
        have h3 : ‖Qn N₀ l - G (l, P l w)‖ ≤ ‖Qn N₀ l - G (l, cp Φ l e j w)‖ +
            ‖G (l, cp Φ l e j w) - G (l, P l w)‖ := by
          refine le_trans (le_of_eq ?_) (norm_add_le _ _)
          congr 1; ring
        linarith)
      (by
        have h2 := hclose _ (hlamD w)
        have h3 : Qn N₀ (lam w) - G (lam w, cp Φ (lam w) e j w) =
            -(G (lam w, cp Φ (lam w) e j w) - G (lam w, P (lam w) w)) := by
          linear_combination hlam0 w
        rw [h3, norm_neg]; linarith)
    have hlU := hs₂U (ball_subset_closedBall hl)
    refine ⟨l, hlU.2, ?_⟩
    rw [cc_mem_iff (hDl l hlU.1).2]
    intro hK
    obtain ⟨n, hn⟩ := hcpe l hlU.1 j w
    refine heK l hlU.1 ?_
    have h1 : (fl l)^[N₀] (-l / 2) = G (l, cp Φ l e j w) := sub_eq_zero.1 hl0'
    have h2 := iter_mem_KJ hK (n + (k₁ + k) + N₀)
    rwa [iterate_add_apply, h1, iterate_add_apply, hGn l hlU.1 _ (H.cp_mem hlU.1 he j w), hn] at h2
  have hfr : range (fun w => cc (lam w)) ⊆ frontier Mandelbrot := by
    rintro _ ⟨w, rfl⟩
    refine ⟨subset_closure (hin w), fun hi => ?_⟩
    have hcont : Continuous cc := by unfold cc; fun_prop
    have h1 := (hcont.tendsto (lam w)) (isOpen_interior.mem_nhds hi)
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨l, hl, hl2⟩ := hout w ε₂ hε₂
    exact hl2 (interior_subset (h2 hl))
  refine le_trans ?_ (dimH_mono hfr)
  -- separation of the parameters
  have hc1 : 0 < ‖l₁ - 1‖ / 4 := by linarith
  have hcc : ∀ a ∈ D, ∀ b ∈ D, ‖l₁ - 1‖ / 4 * ‖a - b‖ ≤ ‖cc a - cc b‖ := by
    intro a ha b hb
    rw [mem_ball, dist_eq_norm] at ha hb
    have h1 : cc a - cc b = -((a + b - 2) / 4) * (a - b) := by simp only [cc]; ring
    rw [h1, norm_mul, norm_neg, norm_div, Complex.norm_ofNat]
    gcongr
    have h2 : 2 * ‖l₁ - 1‖ ≤ ‖a + b - 2‖ + ‖a - l₁‖ + ‖b - l₁‖ := by
      rw [← Complex.norm_ofNat (n := 2) , ← norm_mul]
      calc ‖(2 : ℂ) * (l₁ - 1)‖ = ‖(a + b - 2) + -(a - l₁) + -(b - l₁)‖ := by congr 1; ring
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg, norm_neg])
    linarith
  refine dimH_coded (c := ‖l₁ - 1‖ / 4 * ((8 ^ (k₁ + k))⁻¹ * s / L)) hr hr1 ht (by positivity) hM _
    ?_
  intro w w' j h1 h2
  have h3 := H.coding_sep hPm hPs (hlamD w) j w w' h1 h2
  have h4 := hGco _ (hlamD w) _ (hPm _ (hlamD w) w) _ (hPm _ (hlamD w) w')
  have h5 := hLip w' _ (hlam w) _ (hlam w')
  rw [hlam0 w', sub_zero, sub_eq_zero.1 (hlam0 w)] at h5
  refine le_trans ?_ (hcc _ (hlamD w) _ (hlamD w'))
  rw [mul_assoc]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hL0, mul_comm _ L]
  refine le_trans ?_ h5
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), mul_comm s]
  exact h3.trans h4

end

/-! ### Transfer to the parameter plane -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- Transfer of a finite conformal iterated function system from the dynamical plane to the
boundary of the Mandelbrot set. -/
private theorem transfer {l₁ : ℂ} {N₀ M : ℕ} {δ r s t : ℝ} (h1 : 1 < ‖l₁‖) (h2 : ‖l₁‖ < 3 / 2)
    (hcrit : (fl l₁)^[N₀] (-l₁ / 2) = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (hs : 0 < s) (hM : 1 ≤ M * r ^ t) {φ : Fin M → ℂ → ℂ} {N : Fin M → ℕ}
    (hN : ∀ i, 1 ≤ N i) (hφd : ∀ i, DifferentiableOn ℂ (φ i) (ball 0 δ))
    (hφn : ∀ i, ∀ w ∈ ball (0 : ℂ) δ, (fl l₁)^[N i] (φ i w) = w)
    (hφs : ∀ i, ∀ w ∈ ball (0 : ℂ) (δ / 2), ‖φ i w‖ ≤ δ / 128)
    (hφr : ∀ i, 2 * KC * r ≤ ‖deriv (φ i) 0‖)
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ ball (0 : ℂ) (δ / 2), ∀ b ∈ ball (0 : ℂ) (δ / 2),
      s ≤ ‖φ i a - φ j b‖)
    (hS : ∀ τ : ℝ, 0 < τ → ∃ k, ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (ball 0 δ) ∧
      (∀ w ∈ ball (0 : ℂ) δ, (fl l₁)^[k] (S w) = w) ∧ ∀ w ∈ ball (0 : ℂ) (δ / 2), ‖S w‖ ≤ τ)
    {e : ℂ} (he : e ∈ ball (0 : ℂ) (δ / 16)) (heK : e ∉ KJ l₁) :
    ENNReal.ofReal t ≤ dimH (frontier Mandelbrot) := by
  have hKC := KC_pos
  have hδ2 : δ / 2 < δ := by linarith
  have hδ8 : δ / 8 < δ / 2 := by linarith
  set μ : ℝ := (‖l₁‖ - 1) / 4 with hμ
  have hμ0 : 0 < μ := by linarith
  set τ : ℝ := min (μ / 2) (1 / 8) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  obtain ⟨k₁, S, hSd, hSn, hSb⟩ := hS (τ / 2) (by positivity)
  obtain ⟨ε₀, hε₀, Ψ, hΨd, hΨ1, hΨn⟩ := persist hδ2 k₁ S hSd hSn
  choose ε' hε' Φ hΦd hΦ1 hΦn using fun i => persist hδ2 (N i) (φ i) (hφd i) (hφn i)
  set η : ℝ := min (δ / 128) (min (s / 4) (δ / 8 * (KC * r))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ δ / 128 := min_le_left _ _
  have hη2 : η ≤ s / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ δ / 8 * (KC * r) := (min_le_right _ _).trans (min_le_right _ _)
  have hne1 : 0 < ‖l₁ - 1‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [sub_eq_zero.1 h, norm_one] at h1; exact lt_irrefl _ h1
  have hev : ∀ᶠ l in 𝓝 l₁, (∀ i, l ∈ ball l₁ (ε' i) ∧
      ∀ z ∈ closedBall (0 : ℂ) (δ / 8), ‖Φ i (l, z) - Φ i (l₁, z)‖ < η) ∧ (l ∈ ball l₁ ε₀ ∧
      ∀ z ∈ closedBall (0 : ℂ) (δ / 8), ‖Ψ (l, z) - Ψ (l₁, z)‖ < τ / 2) ∧ e ∉ KJ l ∧
      l ∈ ball l₁ (min (‖l₁ - 1‖ / 2) (min (2 * μ) (3 / 2 - ‖l₁‖))) := by
    refine (eventually_all.2 fun i => ?_).and
      (((show ∀ᶠ l in 𝓝 l₁, l ∈ ball l₁ ε₀ from ball_mem_nhds l₁ hε₀).and
      (unif_close hε₀ hδ8 hΨd.continuousOn (by positivity))).and
      ((escape_persist heK).and (ball_mem_nhds l₁ (lt_min (by positivity) (lt_min (by positivity)
        (by linarith))))))
    exact (show ∀ᶠ l in 𝓝 l₁, l ∈ ball l₁ (ε' i) from ball_mem_nhds l₁ (hε' i)).and
      (unif_close (hε' i) hδ8 (hΦd i).continuousOn hη0)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ε : ℝ := min ε₁ (‖l₁ - 1‖ / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (by positivity)
  have hb : ∀ l ∈ ball l₁ ε, l ∈ ball l₁ ε₁ := fun l hl => ball_subset_ball (min_le_left _ _) hl
  have h8 : ball (0 : ℂ) (δ / 8) ⊆ ball 0 (δ / 2) := ball_subset_ball hδ8.le
  have h8c : ball (0 : ℂ) (δ / 8) ⊆ closedBall 0 (δ / 8) := ball_subset_closedBall
  have h16 : ball (0 : ℂ) (δ / 16) ⊆ ball 0 (δ / 8) := ball_subset_ball (by linarith)
  have hR2 : 2 * (δ / 16) = δ / 8 := by ring
  have H : Ifs M Φ (ball l₁ ε) (δ / 16) r (s / 2) := by
    refine ⟨by positivity, isOpen_ball, hr, by positivity, fun i => ?_, fun i l hl z hz => ?_,
      fun i l hl a ha b hbb => ?_, fun i j hij l hl a ha b hbb => ?_⟩
    · rw [hR2]
      exact (hΦd i).mono fun p hp => ⟨((hball p.1 (hb _ hp.1)).1 i).1, h8 hp.2⟩
    · rw [hR2] at hz
      have h3 := ((hball l (hb _ hl)).1 i).2 z (h8c hz)
      rw [hΦ1 i z (h8 hz)] at h3
      have h4 := hφs i z (h8 hz)
      have h5 := norm_le_norm_add_norm_sub' (Φ i (l, z)) (φ i z)
      linarith
    · have hlb := (hball l (hb _ hl)).1 i
      have hd : DifferentiableOn ℂ (fun z => Φ i (l, z)) (ball 0 (δ / 2)) :=
        (hΦd i).comp (by fun_prop) fun _ hz => ⟨hlb.1, hz⟩
      have hinj : InjOn (fun z => Φ i (l, z)) (ball 0 (δ / 2)) :=
        injOn_of_rinv (hΦn i l hlb.1)
      have h3 := koebe_colip (half_pos hδ) hd hinj (a := a) (b := b)
        (by rwa [show δ / 2 / 8 = δ / 16 by ring]) (by rwa [show δ / 2 / 8 = δ / 16 by ring])
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (δ / 2) := mem_ball_self (half_pos hδ)
      have h00' : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
      have h4 : ‖deriv (fun z => Φ i (l, z) - φ i z) 0‖ ≤ η / (δ / 8) := by
        have h5 : closedBall (0 : ℂ) (δ / 8) ⊆ ball 0 (δ / 2) := closedBall_subset_ball hδ8
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
          (((hd.mono h5).fun_sub ((hφd i).mono
            (h5.trans (ball_subset_ball hδ2.le)))).diffContOnCl_ball Subset.rfl) fun z hz => ?_
        have h6 := hlb.2 z (sphere_subset_closedBall hz)
        rw [hΦ1 i z (h5 (sphere_subset_closedBall hz))] at h6
        exact h6.le
      rw [deriv_fun_sub (hd.differentiableAt (isOpen_ball.mem_nhds h00))
        ((hφd i).differentiableAt (isOpen_ball.mem_nhds h00'))] at h4
      have h5 : η / (δ / 8) ≤ KC * r := by rw [div_le_iff₀ (by positivity)]; linarith
      have h6 := hφr i
      have h7 := norm_le_norm_add_norm_sub (deriv (fun z => Φ i (l, z)) 0) (deriv (φ i) 0)
      have h9 : KC * r ≤ ‖deriv (fun z => Φ i (l, z)) 0‖ := by linarith
      have h10 : KC * (r * ‖a - b‖) ≤ KC * ‖Φ i (l, a) - Φ i (l, b)‖ := by
        rw [← mul_assoc]; exact le_trans (by gcongr) h3
      exact le_of_mul_le_mul_left h10 hKC
    · have h3 := ((hball l (hb _ hl)).1 i).2 a (h8c (h16 ha))
      have h4 := ((hball l (hb _ hl)).1 j).2 b (h8c (h16 hbb))
      rw [hΦ1 i a (h8 (h16 ha))] at h3
      rw [hΦ1 j b (h8 (h16 hbb)), norm_sub_rev] at h4
      have h5 := hsep i j hij a (h8 (h16 ha)) b (h8 (h16 hbb))
      have h6 : ‖φ i a - φ j b‖ ≤ ‖Φ i (l, a) - φ i a‖ + ‖Φ i (l, a) - Φ j (l, b)‖ +
          ‖φ j b - Φ j (l, b)‖ := by
        rw [norm_sub_rev (Φ i (l, a)) (φ i a), norm_sub_rev (φ j b)]
        refine le_trans (le_of_eq ?_) norm_add₃_le
        congr 1; ring
      linarith
  refine transfer_aux (N₀ := N₀) (k₁ := k₁) (Ψ := Ψ) (τ := τ) (μ := μ) (N := N) (e := e)
    hε0 hcrit ?_ hμ0 ?_ (by linarith) hr1 ht hM H hN ?_ ?_ hτ0 ?_ (min_le_right _ _) ?_ ?_ he ?_
  · have : ε ≤ ‖l₁ - 1‖ / 2 := min_le_right _ _
    linarith
  · intro l hl
    have h3 := (hball l (hb _ hl)).2.2.2
    rw [mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at h3
    have h4 := norm_le_norm_add_norm_sub l l₁
    have h5 := norm_le_norm_add_norm_sub' l l₁
    constructor
    · have := h3.2.1; rw [hμ] at this ⊢; linarith
    · linarith [h3.2.2]
  · exact fun i l hl z hz => hΦn i l ((hball l (hb _ hl)).1 i).1 z (h8 (h16 hz))
  · rw [hR2]
    exact hΨd.mono fun p hp => ⟨(hball p.1 (hb _ hp.1)).2.1.1, h8 hp.2⟩
  · have : τ ≤ μ / 2 := min_le_left _ _
    linarith
  · intro l hl z hz
    rw [hR2] at hz
    have h3 := (hball l (hb _ hl)).2.1.2 z (h8c hz)
    rw [hΨ1 z (h8 hz)] at h3
    have h4 := hSb z (h8 hz)
    have h5 := norm_le_norm_add_norm_sub' (Ψ (l, z)) (S z)
    linarith
  · exact fun l hl z hz => hΨn l (hball l (hb _ hl)).2.1.1 z (h8 (h16 hz))
  · exact fun l hl => (hball l (hb _ hl)).2.2.1

end

/-! ### Slightly rotating translations -/

section
open Function Metric Set Filter Topology

/-- Orbits of slightly rotating translations, on a scale of almost one full turn. -/
private theorem rec_bound : ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 1 ≤ K ∧ ∀ A : ℝ, ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥
    n₁,
    ∀ v : ℂ, v ≠ 0 → ‖v‖ * (999 * n) ≤ 2 * Real.pi → ∀ U : ℕ → ℂ, ‖U 0‖ ≤ A →
    -‖U 0‖ / 2 ≤ (U 0).re → ∀ J ≤ 998 * n, ∀ ε : ℝ, 0 ≤ ε → K * ε ≤ c →
    (∀ j < J, c * (‖U 0‖ + j) ≤ ‖U j‖ → ‖U j‖ ≤ K * (‖U 0‖ + j) →
      ‖U (j + 1) - (Complex.exp v * U j + 1)‖ ≤ ε) →
    ∀ j ≤ J, c * (‖U 0‖ + j) ≤ ‖U j‖ ∧ ‖U j‖ ≤ K * (‖U 0‖ + j) ∧
      ‖U j - ∑ i ∈ Finset.range j, Complex.exp v ^ i‖ ≤ K * A + K * ε * j := by
  obtain ⟨c₁, C₁, hc₁, hc₁1, hC₁, hEE⟩ := EE_bounds
  have hπ := Real.pi_pos
  set K₀ : ℝ := Real.exp (2 * Real.pi) with hK₀
  have hK₀1 : 1 ≤ K₀ := Real.one_le_exp (by positivity)
  refine ⟨c₁ / 16, K₀ + 2 * C₁ + 1, by positivity, by linarith, by linarith, fun A => ?_⟩
  -- the regime of bounded times
  obtain ⟨ϱ, hϱ, hϱ1⟩ : ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ z z' : ℂ, ‖z‖ < ϱ → ‖z'‖ < ϱ →
      ‖Complex.exp z - 1‖ ≤ 1 / 4 ∧ ‖EE z / EE z' - 1‖ ≤ 1 / 4 ∧ 1 / 2 ≤ ‖EE z‖ ∧ ‖EE z‖ ≤ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖Complex.exp z - 1‖ < 1 / 4 := by
      have : ContinuousAt (fun z : ℂ => ‖Complex.exp z - 1‖) 0 := by fun_prop
      exact this.eventually_lt_const (by simp)
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ‖EE p.1 / EE p.2 - 1‖ < 1 / 4 := by
      have : ContinuousAt (fun p : ℂ × ℂ => ‖EE p.1 / EE p.2 - 1‖) (0, 0) := by
        refine (ContinuousAt.sub (ContinuousAt.div ?_ ?_ ?_) continuousAt_const).norm
        · exact (continuous_EE.comp continuous_fst).continuousAt
        · exact (continuous_EE.comp continuous_snd).continuousAt
        · simp [EE_zero]
      exact this.eventually_lt_const (by simp [EE_zero])
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 / 2 < ‖EE z‖ :=
      continuous_EE.norm.continuousAt.eventually_const_lt (by simp only [EE_zero]; norm_num)
    have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖EE z‖ < 2 :=
      continuous_EE.norm.continuousAt.eventually_lt_const (by simp only [EE_zero]; norm_num)
    rw [nhds_prod_eq, eventually_prod_iff] at h2
    obtain ⟨pa, hpa, pb, hpb, h5⟩ := h2
    obtain ⟨ϱ, hϱ, h6⟩ := Metric.eventually_nhds_iff_ball.1
      ((h1.and (h3.and h4)).and (hpa.and hpb))
    refine ⟨ϱ, hϱ, fun z z' hz hz' => ?_⟩
    have h7 := h6 z (by simpa using hz)
    have h8 := h6 z' (by simpa using hz')
    exact ⟨h7.1.1.le, (h5 h7.2.1 h8.2.2).le, h7.1.2.1.le, h7.1.2.2.le⟩
  set A₀ : ℝ := 4 * K₀ * |A| / c₁ + 1 with hA₀
  have hA₀1 : 1 ≤ A₀ := by
    have : 0 ≤ 4 * K₀ * |A| / c₁ := by positivity
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (A₀ * (2 * Real.pi) / ϱ)
  refine ⟨n₁ + 1, by omega, fun n hn v hv hvn U hUA hre J hJ ε hε hKε hstep => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₁n : (n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
  have hA : 0 ≤ A := (norm_nonneg _).trans hUA
  have hU0 := norm_nonneg (U 0)
  have hvs : ∀ x : ℝ, 0 ≤ x → x ≤ A₀ → x * ‖v‖ < ϱ := by
    intro x hx hxA
    rw [div_lt_iff₀ hϱ] at hn₁
    have h1 : x * ‖v‖ * n ≤ A₀ * (2 * Real.pi) := by
      have h2 : ‖v‖ * n ≤ 2 * Real.pi := by
        have : 0 ≤ ‖v‖ * n := by positivity
        linarith
      calc x * ‖v‖ * n = x * (‖v‖ * n) := by ring
        _ ≤ _ := by gcongr
    have h2 : x * ‖v‖ * n < ϱ * n := by
      calc _ ≤ A₀ * (2 * Real.pi) := h1
        _ < n₁ * ϱ := hn₁
        _ ≤ ϱ * n := by rw [mul_comm]; gcongr
    exact lt_of_mul_lt_mul_right h2 hn0.le
  have hv1 : ‖v‖ < ϱ := by simpa using hvs 1 zero_le_one hA₀1
  have hEv := hϱ1 v v hv1 hv1
  have hjv : ∀ j : ℕ, j ≤ 998 * n → ‖(j : ℂ) * v‖ ≤ 2 * Real.pi * 998 / 999 := by
    intro j hj
    have hj' : (j : ℝ) ≤ 998 * n := by exact_mod_cast hj
    rw [norm_mul, Complex.norm_natCast, le_div_iff₀ (by norm_num)]
    calc (j : ℝ) * ‖v‖ * 999 ≤ 998 * n * ‖v‖ * 999 := by gcongr
      _ = ‖v‖ * (999 * n) * 998 := by ring
      _ ≤ _ := by gcongr
  have hexp : ∀ j : ℕ, j ≤ 998 * n → ‖Complex.exp v ^ j‖ ≤ K₀ := by
    intro j hj
    rw [← Complex.exp_nat_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((hjv j hj).trans ?_))
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  let Sg : ℕ → ℂ := fun j => ∑ i ∈ Finset.range j, Complex.exp v ^ i
  have hEv0 : EE v ≠ 0 := norm_pos_iff.1 (by linarith [hEv.2.2.1])
  have hSg : ∀ j, Sg j = j * (EE (j * v) / EE v) := by
    intro j
    rw [← mul_div_assoc, eq_div_iff hEv0, mul_comm, geom_EE hv]
  let T : ℕ → ℂ := fun j => Complex.exp v ^ j * U 0 + Sg j
  -- bounds for the exact solution
  have hTlow : ∀ j : ℕ, j ≤ 998 * n → c₁ / 8 * (‖U 0‖ + j) ≤ ‖T j‖ := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rcases le_or_gt (j : ℝ) A₀ with h | h
    · have h1 := hϱ1 (j * v) v (by
        rw [norm_mul, Complex.norm_natCast]; exact hvs j hj0 h) hv1
      have h2 := norm_add_nat_ge hre j hj0
      have h3 : ‖T j - (U 0 + (j : ℝ))‖ ≤ 1 / 4 * (‖U 0‖ + j) := by
        have h4 : T j - (U 0 + (j : ℝ)) = (Complex.exp (j * v) - 1) * U 0 +
            j * (EE (j * v) / EE v - 1) := by
          simp only [T, hSg, Complex.exp_nat_mul]; push_cast; ring
        rw [h4]
        calc _ ≤ ‖Complex.exp (j * v) - 1‖ * ‖U 0‖ + j * ‖EE (j * v) / EE v - 1‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              rw [norm_mul, norm_mul, Complex.norm_natCast]
          _ ≤ 1 / 4 * ‖U 0‖ + j * (1 / 4) := by gcongr; exacts [h1.1, h1.2.1]
          _ = _ := by ring
      have h4 := norm_sub_norm_le (U 0 + (j : ℝ)) (T j)
      rw [norm_sub_rev] at h4
      have h5 : c₁ / 8 * (‖U 0‖ + j) ≤ 1 / 4 * (‖U 0‖ + j) := by gcongr; linarith
      linarith
    · have h1 : c₁ / 2 * j ≤ ‖Sg j‖ := by
        have h2 := (hEE _ (hjv j hj)).1
        have h3 : c₁ / 2 ≤ ‖EE (j * v)‖ / ‖EE v‖ := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hEv.2.2.1])]
          nlinarith [hEv.2.2.2]
        rw [hSg, norm_mul, norm_div, Complex.norm_natCast, mul_comm]
        gcongr
      have h2 : ‖Complex.exp v ^ j * U 0‖ ≤ K₀ * A := by
        rw [norm_mul]
        exact mul_le_mul (hexp j hj) hUA hU0 (by positivity)
      have h3 : 4 * K₀ * A ≤ c₁ * j := by
        have h4 : 4 * K₀ * |A| / c₁ ≤ j := by linarith
        rwa [div_le_iff₀ hc₁, abs_of_nonneg hA, mul_comm (j : ℝ)] at h4
      have h4 : ‖Sg j‖ ≤ ‖T j‖ + ‖Complex.exp v ^ j * U 0‖ := by
        have : Sg j = T j - Complex.exp v ^ j * U 0 := by simp only [T]; ring
        rw [this]; exact norm_sub_le _ _
      have h5 : ‖U 0‖ ≤ j := by nlinarith
      nlinarith
  have hThigh : ∀ j : ℕ, j ≤ 998 * n → ‖T j‖ ≤ (K₀ + 2 * C₁) * (‖U 0‖ + j) := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : ‖Sg j‖ ≤ j * (2 * C₁) := by
      rw [hSg, norm_mul, norm_div, Complex.norm_natCast]
      gcongr
      rw [div_le_iff₀ (by linarith [hEv.2.2.1])]
      have := (hEE _ (hjv j hj)).2
      nlinarith [hEv.2.2.1]
    calc ‖T j‖ ≤ ‖Complex.exp v ^ j‖ * ‖U 0‖ + ‖Sg j‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ K₀ * ‖U 0‖ + j * (2 * C₁) := by gcongr; exact hexp j hj
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ K₀) hj0]
  -- the perturbed solution
  have hmain : ∀ j ≤ J, ‖U j - T j‖ ≤ ε * ∑ i ∈ Finset.range j, ‖Complex.exp v‖ ^ i ∧
      c₁ / 16 * (‖U 0‖ + j) ≤ ‖U j‖ ∧ ‖U j‖ ≤ (K₀ + 2 * C₁ + 1) * (‖U 0‖ + j) ∧
      ‖U j - T j‖ ≤ K₀ * ε * j := by
    have hfin : ∀ j ≤ J, ‖U j - T j‖ ≤ ε * ∑ i ∈ Finset.range j, ‖Complex.exp v‖ ^ i →
        c₁ / 16 * (‖U 0‖ + j) ≤ ‖U j‖ ∧ ‖U j‖ ≤ (K₀ + 2 * C₁ + 1) * (‖U 0‖ + j) ∧
        ‖U j - T j‖ ≤ K₀ * ε * j := by
      intro j hj h
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : ∑ i ∈ Finset.range j, ‖Complex.exp v‖ ^ i ≤ j * K₀ := by
        refine (Finset.sum_le_card_nsmul _ _ K₀ fun i hi => ?_).trans (by simp)
        rw [Finset.mem_range] at hi
        rw [← norm_pow]; exact hexp i (by omega)
      have h2 : ‖U j - T j‖ ≤ K₀ * ε * j := h.trans (by
        calc _ ≤ ε * (j * K₀) := by gcongr
          _ = _ := by ring)
      have h3 : K₀ * ε ≤ c₁ / 16 := by
        refine le_trans ?_ hKε
        gcongr; linarith
      have h4 : K₀ * ε * j ≤ c₁ / 16 * (‖U 0‖ + j) := by
        calc _ ≤ c₁ / 16 * j := by gcongr
          _ ≤ _ := by gcongr; linarith
      have h5 := hTlow j (hj.trans hJ)
      have h6 := hThigh j (hj.trans hJ)
      have h7 := norm_sub_norm_le (T j) (U j)
      rw [norm_sub_rev] at h7
      have h8 := norm_sub_norm_le (U j) (T j)
      refine ⟨by linarith, ?_, h2⟩
      have h9 : c₁ / 16 * (‖U 0‖ + j) ≤ 1 * (‖U 0‖ + j) := by gcongr; linarith
      linarith
    intro j
    induction j with
    | zero => intro hj; exact ⟨by simp [T, Sg], hfin 0 hj (by simp [T, Sg])⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3, -⟩ := ih (by omega)
      have h4 := hstep j (by omega) h2 h3
      have h5 : ‖U (j + 1) - T (j + 1)‖ ≤
          ε * ∑ i ∈ Finset.range (j + 1), ‖Complex.exp v‖ ^ i := by
        have h6 : U (j + 1) - T (j + 1) = (U (j + 1) - (Complex.exp v * U j + 1)) +
            Complex.exp v * (U j - T j) := by
          simp only [T, Sg, geom_sum_succ]; ring
        rw [h6, geom_sum_succ]
        calc _ ≤ ε + ‖Complex.exp v‖ * (ε * ∑ i ∈ Finset.range j, ‖Complex.exp v‖ ^ i) := by
              refine (norm_add_le _ _).trans (add_le_add h4 ?_)
              rw [norm_mul]; gcongr
          _ = _ := by ring
      exact ⟨h5, hfin _ hj h5⟩
  intro j hj
  obtain ⟨-, h1, h2, h3⟩ := hmain j hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨h1, h2, ?_⟩
  have h4 : U j - Sg j = (U j - T j) + Complex.exp v ^ j * U 0 := by simp only [T]; ring
  change ‖U j - Sg j‖ ≤ _
  rw [h4]
  have h5 : ‖Complex.exp v ^ j * U 0‖ ≤ K₀ * A := by
    rw [norm_mul]
    exact mul_le_mul (hexp j (hj.trans hJ)) hUA hU0 (by positivity)
  have h6 : K₀ * A ≤ (K₀ + 2 * C₁ + 1) * A := by gcongr; linarith
  have h7 : K₀ * ε * j ≤ (K₀ + 2 * C₁ + 1) * ε * j := by gcongr; linarith
  refine (norm_add_le _ _).trans ?_
  linarith

end

/-! ### Position after almost one turn -/

section
open Function Metric Set Filter Topology

/-- Position after almost one turn. -/
private theorem geom_forward {n : ℕ} (hn : 10 ≤ n) {s v : ℂ} (hs : ‖s - 1000 * n‖ ≤ n)
    (hv : v * s = 2 * Real.pi * Complex.I) :
    ‖∑ i ∈ Finset.range (998 * n), Complex.exp v ^ i - (998 * n - s)‖ ≤ 7 / 100 * n ∧
    ‖∑ i ∈ Finset.range (2 * n), Complex.exp (-v) ^ i - 2 * n‖ ≤ 3 / 100 * n ∧
    v ≠ 0 ∧ ‖v‖ * (999 * n) ≤ 2 * Real.pi := by
  have hπ := Real.pi_pos
  have hπ2 := Real.pi_lt_d2
  have hn0 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 999 * (n : ℝ) ≤ ‖s‖ := by
    have h1 := norm_sub_norm_le (1000 * (n : ℂ)) s
    rw [norm_sub_rev, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at h1
    linarith
  have hvn : ‖v‖ * ‖s‖ = 2 * Real.pi := by
    rw [← norm_mul, hv]; simp [abs_of_pos hπ]
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_mul] at hvn; linarith
  have h999 : ‖v‖ * (999 * n) ≤ 2 * Real.pi := by rw [← hvn]; gcongr
  have hvs : ‖v‖ * n ≤ 63 / 9990 := by nlinarith
  have hvsm : ‖v‖ ≤ 63 / 99900 := by nlinarith [norm_nonneg v]
  have hE1 := EE_sub_one_le (z := v) (by linarith)
  have hE1' := EE_sub_one_le (z := -v) (by rw [norm_neg]; linarith)
  rw [norm_neg] at hE1'
  have key : ∀ x y : ℂ, ‖y - 1‖ ≤ ‖v‖ → ∀ b : ℝ, ‖x - 1‖ ≤ b → 0 ≤ b →
      ‖x / y - 1‖ ≤ (b + ‖v‖) * (1 + 1 / 100) := by
    intro x y hy b hx hb
    have h1 : 1 - ‖v‖ ≤ ‖y‖ := by
      have := norm_sub_norm_le 1 (1 - y)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
      linarith
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have h2 : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
    rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hy0)]
    have h3 := norm_sub_le (x - 1) (y - 1)
    have h4 : 1 ≤ (1 + 1 / 100) * ‖y‖ := by linarith
    have h5 : 0 ≤ b + ‖v‖ := by positivity
    nlinarith
  have hEv0 : EE v ≠ 0 := by
    refine norm_pos_iff.1 ?_
    have := norm_sub_norm_le 1 (1 - EE v)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hEv0' : EE (-v) ≠ 0 := by
    refine norm_pos_iff.1 ?_
    have := norm_sub_norm_le 1 (1 - EE (-v))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    linarith
  refine ⟨?_, ?_, hv0, h999⟩
  · set u : ℂ := v * (998 * n - s) with hu
    have h2 : ‖998 * (n : ℂ) - s‖ ≤ 3 * n := by
      have h3 : 998 * (n : ℂ) - s = -(s - 1000 * n) - 2 * n := by ring
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]; linarith
    have hun : ‖u‖ ≤ 189 / 9990 := by
      rw [hu, norm_mul]
      calc _ ≤ ‖v‖ * (3 * n) := by gcongr
        _ ≤ _ := by linarith
    have h1 : ∑ i ∈ Finset.range (998 * n), Complex.exp v ^ i =
        (998 * n - s) * (EE u / EE v) := by
      rw [← mul_div_assoc, eq_div_iff hEv0]
      refine mul_left_cancel₀ hv0 ?_
      have h3 := mul_geom_sum (Complex.exp v) (998 * n)
      have h4 : Complex.exp v ^ (998 * n) = Complex.exp u := by
        rw [← Complex.exp_nat_mul]
        have : ((998 * n : ℕ) : ℂ) * v = u + 2 * Real.pi * Complex.I := by
          rw [hu, ← hv]; push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [h4, ← EE_mul, ← EE_mul, hu] at h3
      rw [← hu] at h3
      linear_combination h3 + EE u * hu
    rw [h1]
    have h3 : (998 * (n : ℂ) - s) * (EE u / EE v) - (998 * n - s) =
        (998 * n - s) * (EE u / EE v - 1) := by ring
    rw [h3, norm_mul]
    have h4 := key (EE u) (EE v) hE1 _ (EE_sub_one_le (by linarith)) (norm_nonneg u)
    calc _ ≤ 3 * n * ((‖u‖ + ‖v‖) * (1 + 1 / 100)) := by gcongr
      _ ≤ 3 * n * ((189 / 9990 + 63 / 99900) * (1 + 1 / 100)) := by gcongr
      _ ≤ _ := by linarith
  · have h1 := geom_EE (neg_ne_zero.2 hv0) (2 * n)
    have h2 : ∑ i ∈ Finset.range (2 * n), Complex.exp (-v) ^ i =
        2 * n * (EE ((2 * n : ℕ) * -v) / EE (-v)) := by
      rw [← mul_div_assoc, eq_div_iff hEv0', mul_comm, h1]; push_cast; ring
    have h3 : ‖((2 * n : ℕ) : ℂ) * -v‖ ≤ 126 / 9990 := by
      rw [norm_mul, norm_neg, Complex.norm_natCast]; push_cast; linarith
    rw [h2]
    have h4 : 2 * (n : ℂ) * (EE ((2 * n : ℕ) * -v) / EE (-v)) - 2 * n =
        2 * n * (EE ((2 * n : ℕ) * -v) / EE (-v) - 1) := by ring
    rw [h4, norm_mul]
    have h5 := key _ (EE (-v)) hE1' _ (EE_sub_one_le (by linarith)) (norm_nonneg _)
    have h6 : ‖2 * (n : ℂ)‖ = 2 * n := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    rw [h6]
    have h7 : ‖EE ((2 * n : ℕ) * -v) / EE (-v) - 1‖ ≤ 14 / 1000 := by linarith
    calc (2 : ℝ) * n * ‖EE ((2 * n : ℕ) * -v) / EE (-v) - 1‖ ≤ 2 * n * (14 / 1000) := by gcongr
      _ ≤ _ := by linarith

end

/-! ### Runs through the gate -/

section
open Function Metric Set Filter Topology
namespace Par
variable (p : Par)

/-- Forward and backward runs through the gate. -/
private theorem runs {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁1 : 4 ^ p.q * (4 ^ p.q * δ₁) ≤ 1) : ∃ R' : ℝ, 0 <
    R' ∧
    ∀ A : ℝ, ∃ n₁ : ℕ, 10 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ l v : ℂ, v ≠ 0 → ‖v‖ * (999 * n) ≤ 2 * Real.pi →
    ((l ^ p.q) ^ p.q)⁻¹ = Complex.exp v → ‖l - p.l0‖ ≤ 1 / n → 1 / 2 ≤ ‖l‖ → ‖l‖ ≤ 2 →
    (∀ x, R' ≤ ‖p.W x‖ → ‖p.W x‖ ≤ A → 0 ≤ (p.W x).re →
      (∀ j ≤ 998 * n, (fl l)^[p.q * j] x ≠ 0 ∧ ‖(fl l)^[p.q * j] x‖ < δ₁) ∧
      ‖p.W ((fl l)^[p.q * (998 * n)] x) - ∑ i ∈ Finset.range (998 * n), Complex.exp v ^ i‖ ≤
        2 / 100 * n) ∧
    (∀ x, R' ≤ ‖p.W x‖ → ‖p.W x‖ ≤ A → (p.W x).re ≤ 0 →
      (∀ j ≤ 2 * n, (gl l)^[p.q * j] x ≠ 0 ∧ ‖(gl l)^[p.q * j] x‖ < δ₁) ∧
      ‖-p.W ((gl l)^[p.q * (2 * n)] x) - ∑ i ∈ Finset.range (2 * n), Complex.exp (-v) ^ i‖ ≤
        2 / 100 * n) := by
  obtain ⟨c, K, hc, hc4, hK, hrec⟩ := rec_bound
  have hK0 : 0 < K := by linarith
  have hΛ := p.one_le_Λ
  have hΛ0 : 0 < p.Λ := by linarith
  set ε : ℝ := c / (300000 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : K * ε = c / 300000 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; nlinarith
  obtain ⟨R₀, hR₀, η₀, hη₀, hone⟩ := p.one_step (1000 * K * p.Λ) ε hε0
  obtain ⟨Rδ, hRδ, hsmall⟩ := p.exists_norm_lt hδ₁
  set R' : ℝ := p.Λ * max R₀ Rδ / c with hR'
  have hR'c : c * R' = p.Λ * max R₀ Rδ := by rw [hR']; field_simp
  have hmax0 : 0 < max R₀ Rδ := hR₀.trans_le (le_max_left _ _)
  refine ⟨R', by positivity, fun A => ?_⟩
  obtain ⟨n₁, hn₁1, hn₁⟩ := hrec A
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (max (100 * K * |A|) (max (1 / η₀) (2 / ε)))
  refine ⟨max 10 (max n₁ n₂), le_max_left _ _, fun n hn l v hv0 hvn hlq hln hl1 hl2 => ?_⟩
  have hn10 : 10 ≤ n := (le_max_left _ _).trans hn
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₂' : (n₂ : ℝ) ≤ n := by exact_mod_cast hnn₂
  have hKA : 100 * K * |A| ≤ n := ((le_max_left _ _).trans hn₂).trans hn₂'
  have hη : 1 / η₀ ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans hn₂).trans hn₂'
  have hεn : 2 / ε ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans hn₂).trans hn₂'
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hlη : ‖l - p.l0‖ ≤ η₀ := by
    refine hln.trans ?_
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hη₀] at hη; linarith
  have hAn : |A| ≤ n := by nlinarith [abs_nonneg A]
  have hKA' : K * A ≤ 1 / 100 * n := by nlinarith [le_abs_self A]
  have hA' := le_abs_self A
  -- common size estimates
  have hbig : ∀ x : ℂ, R' ≤ ‖p.W x‖ → ∀ j : ℕ, p.Λ * max R₀ Rδ ≤ c * (‖p.W x‖ + j) := by
    intro x hx j
    rw [← hR'c]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    gcongr; linarith
  have hBnd : ∀ x : ℂ, ‖p.W x‖ ≤ A → ∀ j : ℕ, j ≤ 998 * n → ∀ a : ℝ, 0 ≤ a →
      a ≤ p.Λ * (K * (‖p.W x‖ + j)) → ‖l - p.l0‖ * a ≤ 1000 * K * p.Λ := by
    intro x hx j hj a ha0 ha
    have hj' : (j : ℝ) ≤ 998 * n := by exact_mod_cast hj
    calc ‖l - p.l0‖ * a ≤ 1 / n * (p.Λ * (K * (n + 998 * n))) := by
          gcongr
          refine ha.trans ?_
          gcongr; linarith
      _ = 999 * K * p.Λ := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  constructor
  · intro x hxR hxA hxre
    have hx0 := norm_nonneg (p.W x)
    have key := hn₁ n hnn₁ v hv0 hvn (fun j => p.W ((fl l)^[p.q * j] x)) (by simpa using hxA)
      (by simp only [mul_zero, iterate_zero, id]; linarith) (998 * n) le_rfl ε hε0.le
      (by rw [hKε]; linarith) (fun j hj h1 h2 => by
        simp only [mul_zero, iterate_zero, id] at h1 h2
        have h3 := hbig x hxR j
        have hR₀' : R₀ ≤ ‖p.W ((fl l)^[p.q * j] x)‖ := by
          have : max R₀ Rδ ≤ p.Λ * max R₀ Rδ := le_mul_of_one_le_left hmax0.le hΛ
          exact (le_max_left _ _).trans (this.trans (h3.trans h1))
        have hz : (fl l)^[p.q * j] x ≠ 0 := by
          intro h
          rw [h, W, zero_pow p.q_pos.ne', mul_zero, inv_zero, neg_zero, norm_zero] at hR₀'
          linarith
        have h4 := (hone l _ hlη hz hR₀' (hBnd x hxA j (by omega) _ (norm_nonneg _)
          (h2.trans (le_mul_of_one_le_left (by positivity) hΛ)))).2
        rwa [hlq, ← iterate_add_apply, show p.q + p.q * j = p.q * (j + 1) by ring] at h4)
    simp only [mul_zero, iterate_zero, id] at key
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := (key j hj).1
      have h3 := hbig x hxR j
      have h4 : max R₀ Rδ ≤ p.Λ * max R₀ Rδ := le_mul_of_one_le_left hmax0.le hΛ
      have h5 := h4.trans (h3.trans h1)
      refine ⟨fun h => ?_, hsmall _ ((le_max_right _ _).trans h5)⟩
      rw [h, W, zero_pow p.q_pos.ne', mul_zero, inv_zero, neg_zero, norm_zero] at h5
      linarith
    · refine (key (998 * n) le_rfl).2.2.trans ?_
      rw [hKε]; push_cast
      have h1 : c * n ≤ 1 / 4 * n := by gcongr
      linarith
  · intro x hxR hxA hxre
    have hx0 := norm_nonneg (p.W x)
    have hxne : x ≠ 0 := by
      rintro rfl
      rw [W, zero_pow p.q_pos.ne', mul_zero, inv_zero, neg_zero, norm_zero] at hxR
      have : 0 < R' := by positivity
      linarith
    have hv2 : ‖v‖ ≤ 1 / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]
      have := Real.pi_lt_d2
      nlinarith [norm_nonneg v]
    have hv1 : ‖-v‖ ≤ 1 := by
      rw [norm_neg]; refine hv2.trans ?_
      rw [div_le_one (by positivity)]
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      linarith
    have hE1 : ‖Complex.exp (-v) - 1‖ ≤ ε := by
      refine (Complex.norm_exp_sub_one_le hv1).trans ?_
      rw [norm_neg]
      have h1 : 2 * ‖v‖ ≤ 1 / n := by
        have h2 : (1 : ℝ) / n = 2 * (1 / (2 * n)) := by field_simp
        rw [h2]; gcongr
      refine h1.trans ?_
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hε0] at hεn; linarith
    have hE2 : ‖Complex.exp (-v)‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' (Complex.exp (-v)) 1
      rw [norm_one] at this; linarith
    have key := hn₁ n hnn₁ (-v) (neg_ne_zero.2 hv0) (by rwa [norm_neg])
      (fun j => -p.W ((gl l)^[p.q * j] x)) (by simpa using hxA)
      (by simp only [mul_zero, iterate_zero, id, norm_neg, Complex.neg_re]; linarith) (2 * n)
      (by omega) (3 * ε) (by positivity)
      (by rw [show K * (3 * ε) = 3 * (K * ε) by ring, hKε]; linarith) (fun j hj h1 h2 => by
        simp only [mul_zero, iterate_zero, id, norm_neg] at h1 h2
        have h3 := hbig x hxR j
        have h4 : p.Λ * max R₀ Rδ ≤ ‖p.W ((gl l)^[p.q * j] x)‖ := h3.trans h1
        have h5 : max R₀ Rδ ≤ p.Λ * max R₀ Rδ := le_mul_of_one_le_left hmax0.le hΛ
        have hz : (gl l)^[p.q * j] x ≠ 0 := gl_ne_zero hl0 hxne _
        have h6 := hsmall _ ((le_max_right _ _).trans (h5.trans h4))
        have h7 := p.W_iter_gl hl1 hl2 hz (le_trans (by gcongr) hδ₁1)
        rw [← iterate_add_apply, show p.q + p.q * j = p.q * (j + 1) by ring] at h7
        obtain ⟨h7, h8, h9⟩ := h7
        have h10 : R₀ ≤ ‖p.W ((gl l)^[p.q * (j + 1)] x)‖ :=
          (le_max_left _ _).trans (le_of_mul_le_mul_left (h4.trans h8) hΛ0)
        have h11 := (hone l _ hlη h7 h10 (hBnd x hxA j (by omega) _ (norm_nonneg _)
          (h9.trans (by gcongr)))).2
        rw [iter_gl_le hl0 (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)),
          show p.q * (j + 1) - p.q = p.q * j by rw [Nat.mul_succ, Nat.add_sub_cancel], hlq] at h11
        set a := p.W ((gl l)^[p.q * j] x)
        set b := p.W ((gl l)^[p.q * (j + 1)] x)
        have h12 : Complex.exp (-v) * Complex.exp v = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have h13 : -b - (Complex.exp (-v) * -a + 1) =
            (Complex.exp (-v) - 1) + Complex.exp (-v) * (a - (Complex.exp v * b + 1)) := by
          linear_combination b * h12
        rw [h13]
        calc _ ≤ ε + 2 * ε := by
              refine (norm_add_le _ _).trans (add_le_add hE1 ?_)
              rw [norm_mul]; gcongr
          _ = 3 * ε := by ring)
    simp only [mul_zero, iterate_zero, id, norm_neg] at key
    refine ⟨fun j hj => ⟨gl_ne_zero hl0 hxne _, ?_⟩, ?_⟩
    · have h1 := (key j hj).1
      have h3 := hbig x hxR j
      have h4 : max R₀ Rδ ≤ p.Λ * max R₀ Rδ := le_mul_of_one_le_left hmax0.le hΛ
      exact hsmall _ ((le_max_right _ _).trans (h4.trans (h3.trans h1)))
    · refine (key (2 * n) le_rfl).2.2.trans ?_
      rw [show K * (3 * ε) = 3 * (K * ε) by ring, hKε]; push_cast
      have h1 : c * n ≤ 1 / 4 * n := by gcongr
      linarith

end Par

end

/-! ### The gate equation and bookkeeping of the critical orbit -/

section
open Function Metric Set Filter Topology
namespace Par
variable (p : Par)

/-- The part of the dynamical plane of the parabolic map near which the perturbed critical orbit
stays. -/
private def CS (y : ℂ) : Set ℂ := {z | z = 0 ∨ (∃ n, (fl p.l0)^[n] (-p.l0 / 2) = z) ∨
  (∃ n, (fl p.l0)^[n] y = z) ∨ ∃ n, (gl p.l0)^[n] y = z}

/-- The parameters close to the parabolic one, as a function of the inverse rotation angle. -/
private noncomputable def lam (s : ℂ) : ℂ := p.l0 * Complex.exp
    (-(2 * Real.pi * Complex.I / s) / p.q ^ 2)

private theorem lam_diff {s : ℂ} (hs : s ≠ 0) : DifferentiableAt ℂ p.lam s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => 2 * Real.pi * Complex.I / s) s := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_inv hs).const_mul _
  exact ((h1.fun_neg.div_const _).cexp).const_mul _

private theorem lam_pow (s : ℂ) :
    ((p.lam s ^ p.q) ^ p.q)⁻¹ = Complex.exp (2 * Real.pi * Complex.I / s) := by
  have h1 : (p.lam s ^ p.q) ^ p.q = Complex.exp (-(2 * Real.pi * Complex.I / s)) := by
    rw [lam, mul_pow, p.hl.pow_eq_one, one_mul, ← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    have := p.q_ne
    push_cast; field_simp
  rw [h1, Complex.exp_neg, inv_inv]

private theorem lam_near {s : ℂ} {n : ℕ} (hn : 10 ≤ n)
    (h : ‖2 * Real.pi * Complex.I / s‖ * (999 * n) ≤ 2 * Real.pi) : ‖p.lam s - p.l0‖ ≤ 1 / n := by
  set v := 2 * Real.pi * Complex.I / s
  have hn0 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_lt_d2
  have hv : ‖v‖ * n ≤ 1 / 2 := by linarith
  have hv1 : ‖v‖ ≤ 1 / 20 := by nlinarith [norm_nonneg v]
  have hq : (1 : ℝ) ≤ (p.q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p.q := by exact_mod_cast p.q_pos
    exact one_le_pow₀ this
  have h1 : ‖-v / p.q ^ 2‖ ≤ ‖v‖ := by
    rw [norm_div, norm_neg, norm_pow, Complex.norm_natCast]
    exact div_le_self (norm_nonneg v) hq
  have h2 : p.lam s - p.l0 = p.l0 * (Complex.exp (-v / p.q ^ 2) - 1) := by rw [lam]; ring
  rw [h2, norm_mul, p.norm_l0, one_mul, le_div_iff₀ (by linarith)]
  have h3 := Complex.norm_exp_sub_one_le (x := -v / p.q ^ 2) (by linarith)
  calc _ ≤ 2 * ‖v‖ * n := by gcongr; exact h3.trans (by gcongr)
    _ ≤ 1 := by linarith

/-- For `l` close to `p.l0` and small `z ≠ 0`, the `i`-th iterate of the local inverse is close to
multiplication by `p.l0⁻¹ ^ i`. -/
private theorem ratio_close {ε : ℝ} (hε : 0 < ε) : ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ l z : ℂ, ‖l -
    p.l0‖ < η →
    z ≠ 0 → ‖z‖ < δ → ∀ i < p.q, ‖(gl l)^[i] z / z - p.l0⁻¹ ^ i‖ ≤ ε := by
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 p.l0 ×ˢ 𝓝[≠] (0 : ℂ), ∀ i ∈ Finset.range p.q,
      ‖(gl x.1)^[i] x.2 / x.2 - p.l0⁻¹ ^ i‖ < ε := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    have h2 := ((p.gl_ratio i).sub_const (p.l0⁻¹ ^ i)).norm
    rw [sub_self, norm_zero] at h2
    exact h2.eventually_lt_const hε
  rw [eventually_prod_iff] at h1
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := h1
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  rw [eventually_nhdsWithin_iff] at hpb
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨η, δ, hη, hδ, fun l z hl hz hzδ i hi => ?_⟩
  exact (h3 (h4 l (by rwa [mem_ball, dist_eq_norm])) (h5 z (by simpa using hzδ) hz) i
    (Finset.mem_range.2 hi)).le

/-- The gate equation: two almost translating positions, on a circle of parameters. -/
private theorem gate_ineq {n : ℝ} (hn : 0 < n) {s U V : ℂ} (hU : ‖U - (998 * n - s)‖ ≤ 9 / 100 * n)
    (hV : ‖-V - 2 * n‖ ≤ 5 / 100 * n) (hs : ‖s - 1000 * n‖ ≤ n) :
    U ≠ 0 ∧ ‖V / U‖ ≤ 3 ∧ (s = 1000 * n → ‖V / U - 1‖ ≤ 1 / 12) ∧
    (‖s - 1000 * n‖ = n → 27 / 100 ≤ ‖V / U - 1‖) := by
  have h2n : ‖(2 * n : ℂ)‖ = 2 * n := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  have h1 : ‖(998 * n - s : ℂ)‖ ≤ ‖s - 1000 * n‖ + 2 * n := by
    have h3 : (998 * n - s : ℂ) = -(s - 1000 * n) - 2 * n := by ring
    rw [h3]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg, h2n]
  have h2 : 2 * n ≤ ‖(998 * n - s : ℂ)‖ + ‖s - 1000 * n‖ := by
    rw [← h2n]
    have h3 : (2 * n : ℂ) = -(998 * n - s) - (s - 1000 * n) := by ring
    nth_rw 1 [h3]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
  have hU1 : ‖(998 * n - s : ℂ)‖ ≤ ‖U‖ + 9 / 100 * n := by
    have h3 := norm_sub_norm_le (998 * n - s : ℂ) U
    rw [norm_sub_rev (998 * n - s : ℂ) U] at h3; linarith
  have hU2 : ‖U‖ ≤ ‖(998 * n - s : ℂ)‖ + 9 / 100 * n := by
    have h3 := norm_sub_norm_le U (998 * n - s : ℂ); linarith
  have hV1 : ‖V‖ ≤ 205 / 100 * n := by
    have h3 := norm_sub_norm_le (-V) (2 * n)
    rw [norm_neg, h2n] at h3; linarith
  have hUpos : 0 < ‖U‖ := by linarith
  have hU0 := norm_pos_iff.1 hUpos
  have hq : V / U - 1 = (V - U) / U := by field_simp
  have hD : V - U = (s - 1000 * n) + (-(-V - 2 * n) - (U - (998 * n - s))) := by ring
  have hD1 : ‖-(-V - 2 * n) - (U - (998 * n - s))‖ ≤ 14 / 100 * n := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]; linarith
  refine ⟨hU0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [norm_div, div_le_iff₀ hUpos]; linarith
  · rw [h, sub_self, norm_zero] at h2
    rw [hq, norm_div, div_le_iff₀ hUpos, hD, h, sub_self, zero_add]
    rw [h] at hD1 hU1
    linarith
  · rw [h] at h1
    rw [hq, norm_div, le_div_iff₀ hUpos]
    have h3 : ‖s - 1000 * n‖ ≤ ‖V - U‖ + ‖-(-V - 2 * n) - (U - (998 * n - s))‖ := by
      have h4 : s - 1000 * n = (V - U) - (-(-V - 2 * n) - (U - (998 * n - s))) := by
        rw [hD]; ring
      nth_rw 1 [h4]; exact norm_sub_le _ _
    rw [h] at h3
    linarith

private theorem W_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : p.W b / p.W a = (a / b) ^ p.q := by
  have := p.q_ne
  have := p.hA
  have := pow_ne_zero p.q ha
  have := pow_ne_zero p.q hb
  rw [W, W, div_pow]; field_simp

/-- Bookkeeping: once the critical orbit meets the backward orbit of a prezero, every point of it
is close to the limiting set. -/
private theorem gate_orbit {l y Yl : ℂ} {ρ δ₁ : ℝ} {m nX i a b j : ℕ} (hρ : 0 < ρ) (hl0 : l ≠ 0)
    (hl2 : ‖l‖ ≤ 2) (hi : i < p.q) (hδ : 4 ^ p.q * δ₁ < ρ) (hδ1 : 4 ^ p.q * δ₁ ≤ 1)
    (hT : (fl l)^[p.q * a] (Qn nX l) = (gl l)^[i + p.q * b + j] Yl) (hm' : (fl l)^[m] Yl = 0)
    (g4 : ∀ t < nX + 1, ‖Qn t l - Qn t p.l0‖ < ρ)
    (g5 : ∀ k < j + 1, ‖(gl l)^[k] Yl - (gl p.l0)^[k] y‖ < ρ)
    (g6 : ∀ t < m + 1, ‖(fl l)^[t] Yl - (fl p.l0)^[t] y‖ < ρ)
    (hsm : ∀ i ≤ p.q * b + p.q, ‖(gl l)^[i] ((gl l)^[j] Yl)‖ ≤ 4 ^ p.q * δ₁)
    (hfw : ∀ k ≤ a, ‖(fl l)^[p.q * k] (Qn nX l)‖ < δ₁) :
    (∃ n, (fl l)^[n] (-l / 2) = 0) ∧ ∀ t, ∃ z ∈ p.CS y, ‖(fl l)^[t] (-l / 2) - z‖ < ρ := by
  have hq0 := p.q_pos
  obtain ⟨J, hJ⟩ : ∃ J, J = i + p.q * b + j := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = p.q * a := ⟨_, rfl⟩
  have hQ : ∀ u, (fl l)^[u + nX] (-l / 2) = (fl l)^[u] (Qn nX l) := fun u => by
    rw [iterate_add_apply]; rfl
  rw [← hJ, ← hS] at hT
  have hT' : (fl l)^[S + nX] (-l / 2) = (gl l)^[J] Yl := by rw [hQ, hT]
  refine ⟨⟨m + J + (S + nX), ?_⟩, fun t => ?_⟩
  · rw [iterate_add_apply, hT', iterate_add_apply, iter_gl hl0, hm']
  · rcases Nat.lt_or_ge t (nX + 1) with h | h
    · exact ⟨_, Or.inr (Or.inl ⟨t, rfl⟩), g4 t h⟩
    rcases Nat.lt_or_ge (S + nX) t with h' | h'
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h'
      rw [show S + nX + u + 1 = (u + 1) + (S + nX) by ring, iterate_add_apply, hT']
      rcases Nat.lt_or_ge J (u + 1) with h2 | h2
      · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_lt h2
        rw [hw, show J + w + 1 = (w + 1) + J by ring, iterate_add_apply, iter_gl hl0]
        rcases Nat.lt_or_ge (w + 1) (m + 1) with h3 | h3
        · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨w + 1, rfl⟩)), g6 _ h3⟩
        · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show m ≤ w + 1 by omega)
          refine ⟨0, Or.inl rfl, ?_⟩
          rw [ha, add_comm, iterate_add_apply, hm', iter_zero]; simpa using hρ
      · rw [iter_gl_le hl0 h2]
        rcases Nat.lt_or_ge (J - (u + 1)) (j + 1) with h3 | h3
        · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨J - (u + 1), rfl⟩)), g5 _ h3⟩
        · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show j ≤ J - (u + 1) by omega)
          refine ⟨0, Or.inl rfl, ?_⟩
          rw [ha, add_comm, iterate_add_apply, sub_zero]
          exact (hsm a (by omega)).trans_lt hδ
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show nX ≤ t by omega)
      refine ⟨0, Or.inl rfl, ?_⟩
      have hu : u ≤ p.q * a := by omega
      have h1 := hfw (u / p.q) (Nat.div_le_of_le_mul hu)
      have h3 : 4 ^ p.q * ‖(fl l)^[p.q * (u / p.q)] (Qn nX l)‖ < 4 ^ p.q * δ₁ := by gcongr
      have h2 := fl_iter_le hl2 (q := p.q) (i := u % p.q)
        (z := (fl l)^[p.q * (u / p.q)] (Qn nX l)) (h3.le.trans hδ1) (Nat.mod_lt _ hq0).le
      rw [← iterate_add_apply, Nat.mod_add_div] at h2
      rw [sub_zero, add_comm nX u, hQ]
      have h4 : (4 : ℝ) ^ (u % p.q) ≤ 4 ^ p.q :=
        pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ hq0).le
      calc _ ≤ 4 ^ (u % p.q) * ‖(fl l)^[p.q * (u / p.q)] (Qn nX l)‖ := h2
        _ ≤ 4 ^ p.q * ‖(fl l)^[p.q * (u / p.q)] (Qn nX l)‖ := by gcongr
        _ < ρ := h3.trans hδ

end Par

end

/-! ### Parameters whose critical orbit goes through the gate -/

section
open Function Metric Set Filter Topology
namespace Par
variable (p : Par)

/-- Parameters whose critical orbit goes through the gate and lands at the origin. -/
private theorem gate : ∃ R : ℝ, 0 < R ∧ ∀ y : ℂ, y ≠ 0 → R ≤ ‖p.W y‖ → ∀ m, (fl p.l0)^[m] y = 0 →
    Tendsto (fun n => (gl p.l0)^[n] y) atTop (𝓝 0) ∧ ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η →
    ∃ l : ℂ, ‖l - p.l0‖ < η ∧ (∃ n, (fl l)^[n] (-l / 2) = 0) ∧
      ∀ i, ∃ z ∈ p.CS y, ‖(fl l)^[i] (-l / 2) - z‖ < ρ := by
  obtain ⟨R, hR, hback⟩ := p.back_chain
  refine ⟨R, hR, fun y hy hyR m hm => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hback y hy hyR ⟨m, hm⟩
  refine ⟨hb3, fun ρ hρ η hη => ?_⟩
  have hq0 := p.q_pos
  have hqR : (0 : ℝ) < p.q := by exact_mod_cast hq0
  have h4q : (1 : ℝ) ≤ 4 ^ p.q := one_le_pow₀ (by norm_num)
  set εG : ℝ := 1 / (20 * p.q * 5 ^ p.q) with hεG
  have hεG0 : 0 < εG := by positivity
  have hεG1 : εG ≤ 1 := by
    rw [hεG, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ p.q := by exact_mod_cast hq0
    have h2 : (1 : ℝ) ≤ 5 ^ p.q := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨η₂, δ₂, hη₂, hδ₂, hG⟩ := p.ratio_close hεG0
  set δ₁ : ℝ := min δ₂ (min ρ (1 / 64)) / (4 ^ p.q * 4 ^ p.q) with hδ₁
  have hmn : 0 < min δ₂ (min ρ (1 / 64)) := by positivity
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁m : 4 ^ p.q * (4 ^ p.q * δ₁) = min δ₂ (min ρ (1 / 64)) := by rw [hδ₁]; field_simp
  have hδ₁64 : 4 ^ p.q * (4 ^ p.q * δ₁) ≤ 1 / 64 :=
    hδ₁m.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₁ρ : 4 ^ p.q * (4 ^ p.q * δ₁) ≤ ρ :=
    hδ₁m.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁2 : 4 ^ p.q * (4 ^ p.q * δ₁) ≤ δ₂ := hδ₁m.le.trans (min_le_left _ _)
  have h4δ : 4 ^ p.q * δ₁ ≤ 4 ^ p.q * (4 ^ p.q * δ₁) := le_mul_of_one_le_left (by positivity) h4q
  have h4δ' : δ₁ ≤ 4 ^ p.q * δ₁ := le_mul_of_one_le_left (by positivity) h4q
  obtain ⟨R', hR', hruns⟩ := p.runs hδ₁0 (hδ₁64.trans (by norm_num))
  -- deep points on the critical orbit and on the backward orbit of `y`
  obtain ⟨n₀, hn₀⟩ := p.crit_enters
  set x := (fl p.l0)^[n₀] (-p.l0 / 2) with hx
  obtain ⟨iX, hiX⟩ := exists_nat_ge (4 * R' + 2 * ‖p.W x‖ + 2)
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (4 * R' + 2 * ‖p.W y‖ + 2)
  set nX := p.q * iX + n₀ with hnX
  have hWx := norm_nonneg (p.W x)
  have hWy := norm_nonneg (p.W y)
  have hX0 : Qn nX p.l0 ≠ 0 ∧ R' < ‖p.W (Qn nX p.l0)‖ ∧ 0 < (p.W (Qn nX p.l0)).re := by
    have h1 := p.At_orbit hn₀ iX
    have h2 : (fl p.l0)^[p.q * iX] x = Qn nX p.l0 := by rw [hx, ← iterate_add_apply]; rfl
    rw [h2] at h1
    refine ⟨h1.1, by linarith [h1.2.2], ?_⟩
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1.2.1)
    have h4 := abs_le.1 (Complex.abs_re_le_norm (p.W x))
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re] at h3
    linarith
  set Y0 := (gl p.l0)^[p.q * j₀] y with hY0
  have hY0' : Y0 ≠ 0 ∧ R' < ‖p.W Y0‖ ∧ (p.W Y0).re < 0 := by
    have h1 := hb1 j₀
    refine ⟨gl_ne_zero p.l0_ne hy _, by linarith [h1.2], ?_⟩
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1.1)
    have h4 := abs_le.1 (Complex.abs_re_le_norm (p.W y))
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.neg_re] at h3
    linarith
  set A : ℝ := max ‖p.W (Qn nX p.l0)‖ ‖p.W Y0‖ + 1 with hA
  obtain ⟨n₁, hn₁10, hn₁⟩ := hruns A
  obtain ⟨εY, hεY, Y, hYd, hY1, hYn⟩ := p.prezero_cont hm
  -- continuity at the parabolic parameter
  have hl₀ : p.l0 ∈ ball p.l0 εY := mem_ball_self hεY
  have hYat : ∀ l ∈ ball p.l0 εY, DifferentiableAt ℂ Y l := fun l hl =>
    hYd.differentiableAt (isOpen_ball.mem_nhds hl)
  have hgc : ∀ k, ContinuousAt (fun l => (gl l)^[k] (Y l)) p.l0 := fun k => by
    refine (gl_iter_diff (l := id) differentiableAt_id (hYat _ hl₀) p.l0_ne k fun i _ =>
      ?_).continuousAt
    have := hb2 i
    simp only [id, hY1, p.norm_l0]; linarith
  have hYc : ∀ t, ContinuousAt (fun l => (fl l)^[t] (Y l)) p.l0 := fun t =>
    ((differentiable_iter_joint t).differentiableAt.comp p.l0
      (f := fun l => (l, Y l)) (differentiableAt_id.prodMk (hYat _ hl₀))).continuousAt
  have hWX : ContinuousAt (fun l => p.W (Qn nX l)) p.l0 :=
    (p.differentiableAt_W hX0.1).continuousAt.comp_of_eq
      (differentiable_Qn nX).continuous.continuousAt rfl
  have hWY : ContinuousAt (fun l => p.W ((gl l)^[p.q * j₀] (Y l))) p.l0 := by
    refine (p.differentiableAt_W hY0'.1).continuousAt.comp_of_eq (hgc _) ?_
    simp only [hY1]; rfl
  have hev : ∀ᶠ l in 𝓝 p.l0, l ∈ ball p.l0 (min η (min η₂ (min (1 / 2) εY))) ∧
      (R' < ‖p.W (Qn nX l)‖ ∧ ‖p.W (Qn nX l)‖ < A ∧ 0 < (p.W (Qn nX l)).re) ∧
      (R' < ‖p.W ((gl l)^[p.q * j₀] (Y l))‖ ∧ ‖p.W ((gl l)^[p.q * j₀] (Y l))‖ < A ∧
        (p.W ((gl l)^[p.q * j₀] (Y l))).re < 0) ∧
      (∀ t ∈ Finset.range (nX + 1), ‖Qn t l - Qn t p.l0‖ < ρ) ∧
      (∀ k ∈ Finset.range (p.q * j₀ + 1), ‖(gl l)^[k] (Y l) - (gl p.l0)^[k] y‖ < ρ) ∧
      (∀ t ∈ Finset.range (m + 1), ‖(fl l)^[t] (Y l) - (fl p.l0)^[t] y‖ < ρ) ∧
      ∀ k ∈ Finset.range (p.q * j₀ + 1), 4 * ‖(gl l)^[k] (Y l)‖ < ‖l‖ ^ 2 := by
    have hY0e : (gl p.l0)^[p.q * j₀] (Y p.l0) = Y0 := by rw [hY1]
    refine (show ∀ᶠ l in 𝓝 p.l0, l ∈ ball p.l0 _ from ball_mem_nhds _ (by positivity)).and
      (((hWX.norm.eventually_const_lt hX0.2.1).and ((hWX.norm.eventually_lt_const ?_).and
        ((Complex.continuous_re.continuousAt.comp hWX).eventually_const_lt hX0.2.2))).and
      (((hWY.norm.eventually_const_lt ?_).and ((hWY.norm.eventually_lt_const ?_).and
        ((Complex.continuous_re.continuousAt.comp hWY).eventually_lt_const ?_))).and
      ((?_ : ∀ᶠ l in _, _).and ((?_ : ∀ᶠ l in _, _).and ((?_ : ∀ᶠ l in _, _).and ?_)))))
    · exact (le_max_left _ _).trans_lt (lt_add_one _)
    · simp only [hY0e]; exact hY0'.2.1
    · simp only [hY0e]; exact (le_max_right _ _).trans_lt (lt_add_one _)
    · simp only [comp_apply, hY0e]; exact hY0'.2.2
    · refine (Filter.eventually_all_finset _).2 fun t _ => ?_
      exact ((differentiable_Qn t).continuous.continuousAt.sub continuousAt_const).norm
        |>.eventually_lt_const (by simpa using hρ)
    · refine (Filter.eventually_all_finset _).2 fun k _ => ?_
      exact ((hgc k).sub continuousAt_const).norm.eventually_lt_const (by simpa [hY1] using hρ)
    · refine (Filter.eventually_all_finset _).2 fun t _ => ?_
      exact ((hYc t).sub continuousAt_const).norm.eventually_lt_const (by simpa [hY1] using hρ)
    · refine (Filter.eventually_all_finset _).2 fun k _ => ?_
      have h1 : ContinuousAt (fun l => ‖l‖ ^ 2 - 4 * ‖(gl l)^[k] (Y l)‖) p.l0 :=
        (continuous_norm.continuousAt.pow 2).sub ((hgc k).norm.const_mul 4)
      refine (h1.eventually_const_lt (u := 0) ?_).mono fun l hl => by linarith
      have := hb2 k
      simp only [hY1, p.norm_l0]; linarith
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- the scale
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (1 / η₁)
  set n := max n₁ n₃ with hn
  have hn10 : 10 ≤ n := hn₁10.trans (le_max_left _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnη : 1 / (n : ℝ) < η₁ := by
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
    rw [div_lt_iff₀ hη₁] at hn₃
    rw [div_lt_iff₀ hn0]; nlinarith
  -- everything known for one parameter of the disc
  have hpar : ∀ s ∈ closedBall (1000 * n : ℂ) n, s ≠ 0 ∧ p.lam s ∈ ball p.l0 η₁ ∧
      1 / 2 ≤ ‖p.lam s‖ ∧ ‖p.lam s‖ ≤ 3 / 2 ∧ p.lam s ∈ ball p.l0 εY ∧
      (∀ j ≤ 998 * n, (fl (p.lam s))^[p.q * j] (Qn nX (p.lam s)) ≠ 0 ∧
        ‖(fl (p.lam s))^[p.q * j] (Qn nX (p.lam s))‖ < δ₁) ∧
      (∀ j ≤ 2 * n, (gl (p.lam s))^[p.q * j] ((gl (p.lam s))^[p.q * j₀] (Y (p.lam s))) ≠ 0 ∧
        ‖(gl (p.lam s))^[p.q * j] ((gl (p.lam s))^[p.q * j₀] (Y (p.lam s)))‖ < δ₁) ∧
      ‖p.W ((fl (p.lam s))^[p.q * (998 * n)] (Qn nX (p.lam s))) - (998 * n - s)‖ ≤ 9 / 100 * n ∧
      ‖-p.W ((gl (p.lam s))^[p.q * (2 * n)] ((gl (p.lam s))^[p.q * j₀] (Y (p.lam s)))) - 2 * n‖ ≤
        5 / 100 * n := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hs
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := geom_forward hn10 hs (div_mul_cancel₀ (2 * Real.pi * Complex.I) hs0)
    have h5 := p.lam_near hn10 h4
    have h6 : p.lam s ∈ ball p.l0 η₁ := by
      rw [mem_ball, dist_eq_norm]; exact h5.trans_lt hnη
    obtain ⟨g1, g2, g3, -⟩ := hball _ h6
    rw [mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff, lt_min_iff] at g1
    have h7 : 1 / 2 ≤ ‖p.lam s‖ ∧ ‖p.lam s‖ ≤ 3 / 2 := by
      have h8 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans g1.2.2.1.le)
      rw [p.norm_l0] at h8
      constructor <;> linarith [h8.1, h8.2]
    obtain ⟨r1, r2⟩ := hn₁ n (le_max_left _ _) _ _ h3 h4 (p.lam_pow s) h5 h7.1 (by linarith [h7.2])
    obtain ⟨r3, r4⟩ := r1 _ g2.1.le g2.2.1.le g2.2.2.le
    obtain ⟨r5, r6⟩ := r2 _ g3.1.le g3.2.1.le g3.2.2.le
    refine ⟨hs0, h6, h7.1, h7.2, by rw [mem_ball, dist_eq_norm]; exact g1.2.2.2, r3, r5, ?_, ?_⟩
    · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add r4 h1).trans ?_)
      linarith
    · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add r6 h2).trans ?_)
      linarith
  let Y1 : ℂ → ℂ := fun l => (gl l)^[p.q * j₀] (Y l)
  let Z : ℂ → ℂ := fun s => (fl (p.lam s))^[p.q * (998 * n)] (Qn nX (p.lam s))
  let Y' : ℂ → ℂ := fun s => (gl (p.lam s))^[p.q * (2 * n)] (Y1 (p.lam s))
  have hsmall : ∀ s ∈ closedBall (1000 * n : ℂ) n, ∀ i ≤ p.q * (2 * n) + p.q,
      ‖(gl (p.lam s))^[i] (Y1 (p.lam s))‖ ≤ 4 ^ p.q * δ₁ := by
    intro s hs i hi
    obtain ⟨-, -, hl1, -, -, -, h1, -⟩ := hpar s hs
    obtain ⟨k, hk, r, hr, rfl⟩ : ∃ k ≤ 2 * n, ∃ r ≤ p.q, i = r + p.q * k := by
      rcases Nat.lt_or_ge i (p.q * (2 * n)) with h | h
      · exact ⟨i / p.q, (Nat.div_lt_of_lt_mul h).le, i % p.q, (Nat.mod_lt _ hq0).le,
          (Nat.mod_add_div _ _).symm⟩
      · exact ⟨2 * n, le_rfl, i - p.q * (2 * n), by omega, by omega⟩
    rw [iterate_add_apply]
    refine (gl_iter_le hl1 _ r).trans ?_
    gcongr
    · norm_num
    · exact (h1 k hk).2.le
  have hdiffY : ∀ s ∈ closedBall (1000 * n : ℂ) n, ∀ i ≤ p.q * (2 * n) + p.q,
      DifferentiableAt ℂ (fun s => (gl (p.lam s))^[i] (Y1 (p.lam s))) s := by
    intro s hs i hi
    obtain ⟨hs0, hη', hl1, -, hεY', -⟩ := hpar s hs
    have hl0 : p.lam s ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 : DifferentiableAt ℂ Y1 (p.lam s) :=
      gl_iter_diff (l := id) differentiableAt_id (hYat _ hεY') hl0 _ fun i hi =>
        (hball _ hη').2.2.2.2.2.2 i (Finset.mem_range.2 (by omega))
    refine gl_iter_diff (p.lam_diff hs0) (h1.comp s (p.lam_diff hs0)) hl0 _ fun j hj => ?_
    have h2 := hsmall s hs j (by omega)
    change 4 * ‖(gl (p.lam s))^[j] (Y1 (p.lam s))‖ < _
    nlinarith
  have hdiffZ : ∀ s ∈ closedBall (1000 * n : ℂ) n, DifferentiableAt ℂ Z s := by
    intro s hs
    have h1 := p.lam_diff (hpar s hs).1
    exact (differentiable_iter_joint _).differentiableAt.comp s
      (f := fun s => (p.lam s, Qn nX (p.lam s)))
      (h1.prodMk ((differentiable_Qn nX).differentiableAt.comp s h1))
  have hYne : ∀ s ∈ closedBall (1000 * n : ℂ) n, Y' s ≠ 0 := fun s hs =>
    ((hpar s hs).2.2.2.2.2.2.1 _ le_rfl).1
  have hZne : ∀ s ∈ closedBall (1000 * n : ℂ) n, Z s ≠ 0 := fun s hs =>
    ((hpar s hs).2.2.2.2.2.1 _ le_rfl).1
  let F : ℂ → ℂ := fun s => ∏ i ∈ Finset.range p.q, (Z s / Y' s - (gl (p.lam s))^[i] (Y' s) / Y' s)
  have hY'e : ∀ s i, (gl (p.lam s))^[i] (Y' s) =
      (gl (p.lam s))^[i + p.q * (2 * n)] (Y1 (p.lam s)) := fun s i => by
    rw [iterate_add_apply]
  have hFd : DifferentiableOn ℂ F (closedBall (1000 * n : ℂ) n) := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_finsetProd fun i hi => ?_
    have h1 : DifferentiableAt ℂ Y' s := hdiffY s hs _ (by omega)
    have h2 : DifferentiableAt ℂ (fun s => (gl (p.lam s))^[i] (Y' s)) s := by
      simp only [hY'e]
      exact hdiffY s hs _ (by rw [Finset.mem_range] at hi; omega)
    exact ((hdiffZ s hs).fun_div h1 (hYne s hs)).fun_sub (h2.fun_div h1 (hYne s hs))
  have hFapp : ∀ s ∈ closedBall (1000 * n : ℂ) n,
      ‖F s - (p.W (Y' s) / p.W (Z s) - 1)‖ ≤ 1 / 20 := by
    intro s hs
    obtain ⟨-, hη', hl1, -, -, -, h1, hU, hV⟩ := hpar s hs
    have hs' := hs
    rw [mem_closedBall, dist_eq_norm] at hs'
    obtain ⟨-, h2, -⟩ := gate_ineq hn0 (U := p.W (Z s)) (V := p.W (Y' s)) (s := s)
      (by exact_mod_cast hU) (by exact_mod_cast hV) (by exact_mod_cast hs')
    rw [p.W_div (hZne s hs) (hYne s hs)] at h2 ⊢
    have hq1 : (3 : ℝ) ≤ 3 ^ p.q := le_self_pow₀ (by norm_num) hq0.ne'
    have hζ : ‖Z s / Y' s‖ ≤ 3 := by
      refine le_of_pow_le_pow_left₀ hq0.ne' (by norm_num) ?_
      rw [← norm_pow]; exact h2.trans hq1
    have hlg := (hball _ hη').1
    rw [mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at hlg
    have hinv : IsPrimitiveRoot p.l0⁻¹ p.q := p.hl.inv
    rw [← prod_roots hq0 hinv]
    have hr1 : ∀ i, ‖p.l0⁻¹ ^ i‖ = 1 := fun i => by rw [norm_pow, norm_inv, p.norm_l0]; simp
    have hc : ∀ i < p.q, ‖(gl (p.lam s))^[i] (Y' s) / Y' s - p.l0⁻¹ ^ i‖ ≤ εG :=
      hG _ _ hlg.2.1 (hYne s hs) (by
        have := (h1 _ le_rfl).2
        exact this.trans_le (h4δ'.trans (h4δ.trans hδ₁2)))
    refine (prod_close (B := 5) (ε := εG) (by norm_num) hεG0.le (fun i hi => ?_) (fun i hi => ?_)
      fun i hi => ?_).trans (le_of_eq ?_)
    · have h3 := norm_le_norm_add_norm_sub' ((gl (p.lam s))^[i] (Y' s) / Y' s) (p.l0⁻¹ ^ i)
      have h4 := hc i hi
      rw [hr1] at h3
      exact (norm_sub_le _ _).trans (by linarith)
    · refine (norm_sub_le _ _).trans ?_
      rw [hr1]; linarith
    · rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hc i hi
    · rw [hεG]; field_simp
  -- solve
  obtain ⟨s, hs, hFs⟩ := exists_zero_of_small (f := F) (z₀ := (1000 * n : ℂ)) (m := 1 / 5) hn0
    (hFd.diffContOnCl_ball Subset.rfl)
    (fun s hs => by
      have hs2 := sphere_subset_closedBall hs
      obtain ⟨-, -, -, -, -, -, -, hU, hV⟩ := hpar s hs2
      rw [mem_sphere, dist_eq_norm] at hs
      have h1 := (gate_ineq hn0 (U := p.W (Z s)) (V := p.W (Y' s)) (s := s)
        (by exact_mod_cast hU) (by exact_mod_cast hV) (by push_cast; exact hs.le)).2.2.2
        (by push_cast; exact hs)
      have h2 := hFapp s hs2
      have h3 := norm_sub_norm_le (p.W (Y' s) / p.W (Z s) - 1) (F s)
      rw [norm_sub_rev _ (F s)] at h3
      linarith)
    (by
      have hs2 := mem_closedBall_self (x := (1000 * n : ℂ)) hn0.le
      obtain ⟨-, -, -, -, -, -, -, hU, hV⟩ := hpar _ hs2
      have h1 := (gate_ineq hn0 (U := p.W (Z (1000 * n))) (V := p.W (Y' (1000 * n)))
        (s := 1000 * n) (by exact_mod_cast hU) (by exact_mod_cast hV)
        (by push_cast; simp)).2.2.1 (by push_cast; rfl)
      have h2 := hFapp _ hs2
      have h3 := norm_sub_norm_le (F (1000 * n)) (p.W (Y' (1000 * n)) / p.W (Z (1000 * n)) - 1)
      linarith)
  have hsc := ball_subset_closedBall hs
  obtain ⟨-, hη', hl1, hl2, hεY', hfw, -⟩ := hpar s hsc
  obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.1 hFs
  rw [Finset.mem_range] at hi
  have hland : Z s = (gl (p.lam s))^[i] (Y' s) := by
    rw [div_sub_div_same, div_eq_zero_iff] at hi0
    exact sub_eq_zero.1 (hi0.resolve_right (hYne s hsc))
  have hsm := hsmall s hsc
  obtain ⟨g1, -, -, g4, g5, g6, -⟩ := hball _ hη'
  rw [mem_ball, dist_eq_norm, lt_min_iff] at g1
  have h6 : 4 ^ p.q * δ₁ < 4 ^ p.q * (4 ^ p.q * δ₁) :=
    lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by norm_num) hq0.ne')
  refine ⟨p.lam s, g1.1, p.gate_orbit (Yl := Y (p.lam s)) (i := i) (a := 998 * n) (b := 2 * n)
    (j := p.q * j₀) (δ₁ := δ₁) (nX := nX) (m := m) hρ (norm_pos_iff.1 (by linarith)) (by linarith)
    hi (by linarith) (by linarith) ?_ (hYn _ hεY') (fun t ht => g4 t (Finset.mem_range.2 ht))
    (fun t ht => g5 t (Finset.mem_range.2 ht)) (fun t ht => g6 t (Finset.mem_range.2 ht)) hsm
    fun k hk => (hfw k hk).2⟩
  rw [iterate_add_apply, iterate_add_apply]
  exact hland

end Par

end

/-! ### Counting separated points -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- Greedy choice of separated points in a set of large area. -/
private theorem exists_sep {S : Set ℂ} {ρ : ℝ} (M : ℕ)
    (h : (M : ENNReal) * volume (ball (0 : ℂ) ρ) < volume S) :
    ∃ x : Fin (M + 1) → ℂ, (∀ i, x i ∈ S) ∧ ∀ i j, i ≠ j → ρ ≤ dist (x i) (x j) := by
  have key : ∀ k ≤ M + 1, ∃ x : ℕ → ℂ, (∀ i < k, x i ∈ S) ∧
      ∀ i < k, ∀ j < i, ρ ≤ dist (x i) (x j) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, h1, h2⟩ := ih (by omega)
      have h3 : volume (⋃ i ∈ Finset.range k, ball (x i) ρ) < volume S := by
        refine lt_of_le_of_lt ?_ h
        refine (measure_biUnion_finset_le _ _).trans ?_
        simp only [Complex.volume_ball, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        omega
      obtain ⟨z, hz, hz'⟩ : ∃ z ∈ S, z ∉ ⋃ i ∈ Finset.range k, ball (x i) ρ := by
        by_contra hc
        push Not at hc
        exact absurd (measure_mono hc) (not_le.2 h3)
      simp only [mem_iUnion, Finset.mem_range, mem_ball, not_exists, not_lt] at hz'
      refine ⟨fun i => if i < k then x i else z, fun i hi => ?_, fun i hi j hj => ?_⟩
      · by_cases hik : i < k
        · simpa [hik] using h1 i hik
        · simpa [hik] using hz
      · by_cases hik : i < k
        · simpa [hik, hj.trans hik] using h2 i hik j hj
        · have hjk : j < k := by omega
          simpa [hik, hjk] using hz' j hjk
  obtain ⟨x, h1, h2⟩ := key (M + 1) le_rfl
  refine ⟨fun i => x i, fun i => h1 i i.2, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h3 | h3
  · rw [dist_comm]; exact h2 j j.2 i h3
  · exact h2 i i.2 j h3

/-- Counting: a size function bounded by a high power of the radius takes comparable values on
many well separated points. -/
private theorem packing {C t : ℝ} {q : ℕ} (hC : 1 ≤ C) (ht0 : 0 < t) (ht2 : t < 2)
    (hq : 2 < (q + 1) * (2 - t)) : ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ d : ℝ, 0 < d → d < d₁ → ∀ K : Set ℂ,
    volume K = 0 → ∀ s : ℂ → ℝ, (∀ x ∈ ball (0 : ℂ) d, x ∉ K → 0 < s x ∧ s x ≤ C * d ^ (q + 1)) →
    ∃ r : ℝ, 0 < r ∧ r / (2 * KC) < 1 ∧ ∃ M : ℕ, 1 ≤ M * (r / (2 * KC)) ^ t ∧ ∃ x : Fin M → ℂ,
      (∀ i, x i ∈ ball (0 : ℂ) d ∧ x i ∉ K ∧ r ≤ s (x i) ∧ s (x i) ≤ 2 * r) ∧
      ∀ i j, i ≠ j → 6 * C * r ≤ dist (x i) (x j) := by
  have hKC := KC_pos
  have hKC1 := one_le_KC
  have hC0 : 0 < C := by linarith
  have h2t : 0 < 2 - t := by linarith
  set θ : ℝ := (1 / 2 : ℝ) ^ (2 - t) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h2t
  set C₅ : ℝ := 72 * C ^ 2 * (2 * KC) ^ t * C ^ (2 - t) / (1 - θ) with hC₅
  have h1θ : 0 < 1 - θ := by linarith
  have hC₅0 : 0 < C₅ := by positivity
  set γ : ℝ := (q + 1) * (2 - t) - 2 with hγ
  have hγ0 : 0 < γ := by linarith
  obtain ⟨d₁, hd₁, hd₁1, hd₁2⟩ : ∃ d₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / C ∧ C₅ * d₁ ^ γ ≤ 1 := by
    have h1 : Tendsto (fun d : ℝ => C₅ * d ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun d : ℝ => C₅ * d ^ γ) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hγ0.le))
      have h3 := h2.tendsto
      simp only [Real.zero_rpow hγ0.ne', mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨d, h3, h4⟩ := ((h1.eventually_le_const one_pos).and
      (Ioc_mem_nhdsGT (by positivity : 0 < 1 / C))).exists
    exact ⟨d, h4.1, h4.2, h3⟩
  refine ⟨d₁, hd₁, fun d hd hdd K hK s hs => ?_⟩
  have hd1C : d ≤ 1 / C := hdd.le.trans hd₁1
  have hd1 : d ≤ 1 := hd1C.trans (by rw [div_le_one hC0]; exact hC)
  set a : ℝ := C * d ^ (q + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    calc a = C * d * d ^ q := by rw [ha, pow_succ]; ring
      _ ≤ C * (1 / C) * 1 := by gcongr; exact pow_le_one₀ hd.le hd1
      _ = 1 := by field_simp
  let r : ℕ → ℝ := fun k => a * (1 / 2) ^ (k + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k / (2 * KC) < 1 := by
    intro k
    rw [div_lt_one (by positivity)]
    have h1 : ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : r k ≤ 1 * 1 := by simp only [r]; gcongr
    linarith
  let S : ℕ → Set ℂ := fun k => {x | x ∈ ball (0 : ℂ) d ∧ x ∉ K ∧ r k ≤ s x ∧ s x ≤ 2 * r k}
  let Mk : ℕ → ℕ := fun k => ⌈((r k / (2 * KC)) ^ t)⁻¹⌉₊
  have hpt : ∀ k, 0 < (r k / (2 * KC)) ^ t := fun k => by have := hr0 k; positivity
  by_cases hex : ∃ k, (Mk k : ENNReal) * volume (ball (0 : ℂ) (6 * C * r k)) < volume (S k)
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨x, hx1, hx2⟩ := exists_sep _ hk
    refine ⟨r k, hr0 k, hr1 k, Mk k + 1, ?_, x, hx1, hx2⟩
    have h1 := Nat.le_ceil ((r k / (2 * KC)) ^ t)⁻¹
    rw [inv_le_iff_one_le_mul₀ (hpt k)] at h1
    refine h1.trans ?_
    have := (hpt k).le
    gcongr
    exact_mod_cast Nat.le_succ _
  · exfalso
    push Not at hex
    have hcov : ball (0 : ℂ) d ⊆ K ∪ ⋃ k, S k := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      right
      obtain ⟨h1, h2⟩ := hs x hx hxK
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := s x / a) (y := 1 / 2)
        (by positivity) ((div_le_one ha0).2 h2) (by norm_num) (by norm_num)
      rw [lt_div_iff₀ ha0] at hk1
      rw [div_le_iff₀ ha0] at hk2
      refine mem_iUnion.2 ⟨k, hx, hxK, ?_, ?_⟩
      · simp only [r]; linarith
      · simp only [r]; rw [pow_succ]; linarith
    have hterm : ∀ k, volume (S k) ≤ ENNReal.ofReal
        (Real.pi * (72 * C ^ 2 * (2 * KC) ^ t * a ^ (2 - t)) * θ ^ k) := by
      intro k
      refine (hex k).trans ?_
      have hrk := hr0 k
      have h1 : (Mk k : ℝ) ≤ 2 * ((r k / (2 * KC)) ^ t)⁻¹ := by
        have h2 : 1 ≤ ((r k / (2 * KC)) ^ t)⁻¹ :=
          (one_le_inv₀ (hpt k)).2 (Real.rpow_le_one (by positivity) (hr1 k).le ht0.le)
        have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((r k / (2 * KC)) ^ t)⁻¹)).le
        simp only [Mk]; linarith
      rw [Complex.volume_ball, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : r k ^ (2 - t) ≤ a ^ (2 - t) * θ ^ k := by
        simp only [r]
        rw [Real.mul_rpow ha0.le (by positivity)]
        gcongr
        rw [hθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        push_cast; nlinarith
      have h4 : ((r k / (2 * KC)) ^ t)⁻¹ * (r k) ^ 2 = (2 * KC) ^ t * r k ^ (2 - t) := by
        rw [Real.div_rpow hrk.le (by positivity), Real.rpow_sub hrk, Real.rpow_two]
        field_simp
      calc (Mk k : ℝ) * ((6 * C * r k) ^ 2 * Real.pi)
          ≤ 2 * ((r k / (2 * KC)) ^ t)⁻¹ * ((6 * C * r k) ^ 2 * Real.pi) := by gcongr
        _ = Real.pi * 72 * C ^ 2 * (((r k / (2 * KC)) ^ t)⁻¹ * (r k) ^ 2) := by ring
        _ = Real.pi * 72 * C ^ 2 * (2 * KC) ^ t * r k ^ (2 - t) := by rw [h4]; ring
        _ ≤ Real.pi * 72 * C ^ 2 * (2 * KC) ^ t * (a ^ (2 - t) * θ ^ k) := by gcongr
        _ = _ := by ring
    set b : ℝ := Real.pi * (72 * C ^ 2 * (2 * KC) ^ t * a ^ (2 - t)) with hb
    have hb0 : 0 < b := by positivity
    have h1 : volume (ball (0 : ℂ) d) ≤ ENNReal.ofReal (b * (1 - θ)⁻¹) := by
      calc volume (ball (0 : ℂ) d) ≤ volume K + ∑' k, volume (S k) :=
            (measure_mono hcov).trans ((measure_union_le _ _).trans
              (by gcongr; exact measure_iUnion_le _))
        _ = ∑' k, volume (S k) := by rw [hK, zero_add]
        _ ≤ ∑' k, ENNReal.ofReal (b * θ ^ k) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' k, b * θ ^ k) := (ENNReal.ofReal_tsum_of_nonneg
            (fun k => by positivity) ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left b)).symm
        _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : a ^ (2 - t) = C ^ (2 - t) * (d ^ γ * d ^ 2) := by
      rw [ha, Real.mul_rpow hC0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hd.le,
        ← Real.rpow_two, ← Real.rpow_add hd]
      congr 2; rw [hγ]; push_cast; ring
    have h3 : b * (1 - θ)⁻¹ = C₅ * d ^ γ * (d ^ 2 * Real.pi) := by
      rw [hb, h2, hC₅]; field_simp
    rw [h3] at h1
    have h4 : C₅ * d ^ γ < 1 := by
      refine lt_of_lt_of_le ?_ hd₁2
      gcongr
    have h5 : 0 < d ^ 2 * Real.pi := by positivity
    nlinarith

end

/-! ### Chains of discs -/

section
open Function Metric Set Filter Topology

/-- Parameters with `‖l‖ ≤ 3 / 2` whose postcritical set avoids `O`. -/
private def Gd (O : Set ℂ) (l : ℂ) : Prop := ‖l‖ ≤ 3 / 2 ∧ ∀ i, 1 ≤ i → (fl l)^[i] (-l / 2) ∉ O

/-- The scale of the inverse branch at `a`. -/
private noncomputable def sg (l : ℂ) (n : ℕ) (a : ℂ) : ℝ := ‖deriv (fl l)^[n] a‖⁻¹

private theorem sg_nonneg (l : ℂ) (n : ℕ) (a : ℂ) : 0 ≤ sg l n a := inv_nonneg.2 (norm_nonneg _)

/-- Inverse branches at `u` are comparable with inverse branches at `v`. -/
private def Rel (O : Set ℂ) (Λ : ℝ) (u v : ℂ) : Prop := ∀ l, Gd O l → ∀ n a, (fl l)^[n] a = u →
  ∃ b, (fl l)^[n] b = v ∧ ‖a - b‖ ≤ Λ * sg l n a ∧ sg l n b ≤ Λ * sg l n a ∧
    sg l n a ≤ Λ * sg l n b

private theorem sg_eq {l : ℂ} {n : ℕ} {S : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hS : DifferentiableOn ℂ S s)
    (h : ∀ w ∈ s, (fl l)^[n] (S w) = w) {w : ℂ} (hw : w ∈ s) : sg l n (S w) = ‖deriv S w‖ := by
  have h1 := congrArg norm (deriv_rinv hs hS h hw)
  rw [norm_mul, norm_one, mul_comm] at h1
  exact (eq_inv_of_mul_eq_one_left h1).symm

private theorem koebe_deriv_ge' {φ : ℂ → ℂ} {u : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableOn ℂ φ (ball u ρ)) (hinj : InjOn φ (ball u ρ)) {v : ℂ}
    (hv : v ∈ ball u (ρ / 4)) : ‖deriv φ u‖ ≤ KC * ‖deriv φ v‖ := by
  refine (koebe_deriv_ge hρ hφ hinj hv).trans ?_
  have := Real.exp_pos 4
  unfold KC; gcongr; linarith

private theorem rel_local {O : Set ℂ} {c : ℂ} {ε : ℝ} (hε : 0 < ε) (hO : ball c ε ⊆ O) {u v : ℂ}
    (hu : u ∈ ball c (ε / 16)) (hv : v ∈ ball c (ε / 16)) : Rel O (KC * (1 + ε)) u v := by
  rintro l ⟨-, hav⟩ n a rfl
  have hKC := KC_pos
  obtain ⟨S, hS, hSu, hSn⟩ := lift_off n a (ball_subset_ball (by linarith) hu : _ ∈ ball c ε)
    fun i hi _ h => hav i hi (hO h)
  set u := (fl l)^[n] a
  rw [mem_ball] at hu hv
  have hsub : ball u (ε / 2) ⊆ ball c ε := ball_subset_ball' (by linarith)
  have hd := hS.mono hsub
  have hinj := (injOn_of_rinv hSn).mono hsub
  have hvu : v ∈ ball u (ε / 2 / 4) := by
    rw [mem_ball]
    have := dist_triangle_right v u c
    linarith
  have hvu2 : v ∈ ball u (ε / 2 / 2) := ball_subset_ball (by linarith) hvu
  have hvu3 : v ∈ ball u (ε / 2) := ball_subset_ball (by linarith) hvu
  have h2 := sg_eq isOpen_ball hS hSn (hsub hvu3)
  have h3 := sg_eq isOpen_ball hS hSn (ball_subset_ball (by linarith) (mem_ball.2 hu) : u ∈ ball c
    ε)
  rw [hSu] at h3
  have hs0 := sg_nonneg l n a
  have hs1 := sg_nonneg l n (S v)
  refine ⟨S v, hSn v (hsub hvu3), ?_, ?_, ?_⟩
  · have h4 := koebe_growth (half_pos hε) hd hinj hvu2
    rw [hSu, ← h3, norm_sub_rev] at h4
    refine h4.trans ?_
    gcongr; linarith
  · have h4 := koebe_deriv_le (half_pos hε) hd hinj hvu2
    rw [← h2, ← h3] at h4
    refine h4.trans ?_
    gcongr; nlinarith
  · have h4 := koebe_deriv_ge' (half_pos hε) hd hinj hvu
    rw [← h2, ← h3] at h4
    refine h4.trans ?_
    gcongr; nlinarith

private theorem Rel.mono {O : Set ℂ} {Λ Λ' : ℝ} {u v : ℂ} (h : Rel O Λ u v) (hΛ : Λ ≤ Λ') :
    Rel O Λ' u v := by
  intro l hl n a ha
  obtain ⟨b, h1, h2, h3, h4⟩ := h l hl n a ha
  have hs0 := sg_nonneg l n a
  have hs1 := sg_nonneg l n b
  exact ⟨b, h1, h2.trans (by gcongr), h3.trans (by gcongr), h4.trans (by gcongr)⟩

private theorem Rel.trans {O : Set ℂ} {Λ Λ' : ℝ} {u v w : ℂ} (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ')
    (h : Rel O Λ u v) (h' : Rel O Λ' v w) : Rel O (Λ + Λ' * Λ) u w := by
  intro l hl n a ha
  obtain ⟨b, h1, h2, h3, h4⟩ := h l hl n a ha
  obtain ⟨c, h1', h2', h3', h4'⟩ := h' l hl n b h1
  have hs0 := sg_nonneg l n a
  have hs1 := sg_nonneg l n b
  have hs2 := sg_nonneg l n c
  have h5 : Λ' * sg l n b ≤ Λ' * (Λ * sg l n a) := by gcongr
  refine ⟨c, h1', ?_, ?_, ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub a b c
    nlinarith
  · nlinarith [mul_nonneg hΛ hs0]
  · have h6 : Λ * sg l n b ≤ Λ * (Λ' * sg l n c) := by gcongr
    nlinarith [mul_nonneg hΛ hs2]

private theorem rel_chain {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {u v : ℂ} (hu : u ∈ O)
    (hv : v ∈ O) : ∃ Λ : ℝ, 0 ≤ Λ ∧ Rel O Λ u v := by
  have hKC := KC_pos
  refine hc.induction₂' (fun u v => ∃ Λ : ℝ, 0 ≤ Λ ∧ Rel O Λ u v) (fun x hx => ?_) ?_ hu hv
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO x hx
    have hx' : x ∈ ball x (ε / 16) := mem_ball_self (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity : 0 < ε / 16))]
      with y hy
    exact ⟨⟨_, by positivity, rel_local hε h hx' hy⟩, _, by positivity, rel_local hε h hy hx'⟩
  · rintro x y z - - - ⟨Λ, h0, h⟩ ⟨Λ', h0', h'⟩
    exact ⟨_, by positivity, h.trans h0 h0' h'⟩

private theorem rel_compact {O A : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hA : IsCompact A)
    (hAO : A ⊆ O) {v : ℂ} (hv : v ∈ O) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ u ∈ A, Rel O Λ u v := by
  have hKC := KC_pos
  refine hA.induction_on (p := fun s => ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ u ∈ s, Rel O Λ u v)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨Λ, h0, h⟩
    exact ⟨Λ, h0, fun u hu => h u (hst hu)⟩
  · rintro s t ⟨Λ, h0, h⟩ ⟨Λ', h0', h'⟩
    refine ⟨max Λ Λ', le_max_of_le_left h0, fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact (h u hu).mono (le_max_left _ _)
    · exact (h' u hu).mono (le_max_right _ _)
  · intro x hx
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO x (hAO hx)
    obtain ⟨Λ, h0, h'⟩ := rel_chain hO hc (hAO hx) hv
    have hx' : x ∈ ball x (ε / 16) := mem_ball_self (by positivity)
    exact ⟨ball x (ε / 16), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), _,
      by positivity, fun u hu => (rel_local hε h hu hx').trans (by positivity) h0 h'⟩

private theorem preconn_outside : IsPreconnected {z : ℂ | 3 < ‖z‖} := by
  have h1 : IsPreconnected (Complex.exp '' {w : ℂ | Real.log 3 < w.re}) :=
    (convex_halfSpace_re_gt _).isPreconnected.image _ Complex.continuous_exp.continuousOn
  convert h1 using 1
  ext z
  constructor
  · intro hz
    have hz3 : 3 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    change Real.log 3 < (Complex.log z).re
    rw [Complex.log_re]
    exact Real.log_lt_log (by norm_num) hz3
  · rintro ⟨w, hw, rfl⟩
    have hw' : Real.log 3 < w.re := hw
    change 3 < ‖Complex.exp w‖
    rw [Complex.norm_exp]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).1 hw'

/-- For `‖l‖ ≤ 3 / 2`, an escaping orbit starting in the unit disc visits the annulus between
radii `10` and `115`. -/
private theorem first_hit {l x : ℂ} (hl : ‖l‖ ≤ 3 / 2) (hx : ‖x‖ < 1) (hK : x ∉ KJ l) :
    ∃ n, 1 ≤ n ∧ 10 ≤ ‖(fl l)^[n] x‖ ∧ ‖(fl l)^[n] x‖ ≤ 115 := by
  have hex : ∃ n, 10 ≤ ‖(fl l)^[n] x‖ := by
    simp only [KJ, mem_ofPred_eq, not_forall, not_le] at hK
    obtain ⟨n, hn⟩ := hK
    refine ⟨3 + n, ?_⟩
    rw [iterate_add_apply]
    have := iter_growth hl hn.le 3
    linarith
  classical
  have h1 := Nat.find_spec hex
  have h2 : ∀ m < Nat.find hex, ‖(fl l)^[m] x‖ < 10 := fun m hm => not_le.1 (Nat.find_min hex hm)
  set n := Nat.find hex
  have hn : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0, iterate_zero, id] at h1; linarith
  refine ⟨n, hn, h1, ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  have h3 := h2 m (by omega)
  rw [hm, iterate_succ_apply']
  set v := (fl l)^[m] x
  have h4 : ‖fl l v‖ ≤ ‖l‖ * ‖v‖ + ‖v‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
  nlinarith [norm_nonneg v, norm_nonneg l]

/-- When the postcritical orbit stays in `closedBall 0 3`, the scale of a point reaching radius
`10` is at most four times its modulus. -/
private theorem sg_le {l x : ℂ} {n : ℕ} (hav : ∀ i, 1 ≤ i → ‖(fl l)^[i] (-l / 2)‖ ≤ 3)
    (h10 : 10 ≤ ‖(fl l)^[n] x‖) : 0 < sg l n x ∧ sg l n x ≤ 4 * ‖x‖ := by
  set u := (fl l)^[n] x with hu
  have hfar : ∀ w ∈ ball u 1, 3 < ‖w‖ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_le_norm_add_norm_sub' u w
    rw [norm_sub_rev] at this
    linarith
  have huu : u ∈ ball u 1 := mem_ball_self one_pos
  obtain ⟨S, hS, hSu, hSn⟩ := lift_off (l := l) n x huu
    fun i hi _ h => absurd (hfar _ h) (not_lt.2 (hav i hi))
  have hinj := injOn_of_rinv hSn
  have h1 := sg_eq isOpen_ball hS hSn huu
  rw [← hu] at hSu
  rw [hSu] at h1
  have h2 := quarter one_pos hS hinj
  rw [hSu, ← h1, one_mul] at h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact norm_pos_iff.2 (Complex.deriv_ne_zero_of_injOn isOpen_ball hS hinj huu)
  · by_contra hc
    push Not at hc
    obtain ⟨w, hw, hw0⟩ := h2 (show (0 : ℂ) ∈ ball x (sg l n x / 4) by
      rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; linarith)
    have h3 := hSn w hw
    rw [hw0, iter_zero] at h3
    have h4 := hfar w hw
    rw [← h3, norm_zero] at h4
    linarith

end

/-! ### The region of continuation -/

section
open Function Metric Set Filter Topology
namespace Par
variable (p : Par)

private theorem CS_subset {y : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0) : p.CS y ⊆ KJ p.l0 := by
  have hl : ‖p.l0‖ ≤ 3 / 2 := by rw [p.norm_l0]; norm_num
  have hy : y ∈ KJ p.l0 := mem_KJ_of_iter hl (hm ▸ zero_mem_KJ _)
  rintro z (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact zero_mem_KJ _
  · exact interior_subset (p.crit_interior n)
  · exact iter_mem_KJ hy n
  · exact mem_KJ_of_iter hl (n := n) (by rw [iter_gl p.l0_ne]; exact hy)

private theorem CS_compact {y : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0)
    (hg : Tendsto (fun n => (gl p.l0)^[n] y) atTop (𝓝 0)) : IsCompact (p.CS y) := by
  have h1 : Tendsto (fun n => (fl p.l0)^[n] y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, iterate_add_apply, hm, iter_zero]
  have h2 := (p.crit_tendsto.isCompact_insert_range.union h1.isCompact_insert_range).union
    hg.isCompact_insert_range
  convert h2 using 1
  ext z
  simp only [CS, mem_ofPred_eq, mem_union, mem_insert_iff, mem_range]
  tauto

/-- The region through which inverse branches are continued. -/
private theorem exists_region {y zs : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0)
    (hg : Tendsto (fun n => (gl p.l0)^[n] y) atTop (𝓝 0)) (hzc : zs ≠ -p.l0 / 2)
    (hray : ∀ t : ℝ, 0 < t → zs + t * (zs - -p.l0 / 2) ∉ KJ p.l0)
    (h1 : ∀ n, (fl p.l0)^[n] (-p.l0 / 2) ≠ zs) (h2 : ∀ n, (fl p.l0)^[n] y ≠ zs)
    (h3 : ∀ n, (gl p.l0)^[n] y ≠ zs) : ∃ O : Set ℂ, ∃ d : ℝ, 0 < d ∧ IsOpen O ∧ IsPreconnected O ∧
      {z : ℂ | 3 < ‖z‖} ⊆ O ∧ ball zs d ⊆ O ∧
      ∀ w : ℂ, ‖w‖ ≤ 3 → (∃ z ∈ p.CS y, ‖w - z‖ < d) → w ∉ O := by
  set v := zs - -p.l0 / 2 with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hzc
  let L : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = zs + t * v}
  have hLcl : IsClosed L := by
    have h4 : L = {z | 0 ≤ ((z - zs) / v).re} ∩ {z | ((z - zs) / v).im = 0} := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        have : (zs + t * v - zs) / v = t := by field_simp; ring
        refine ⟨?_, ?_⟩
        · change 0 ≤ ((zs + t * v - zs) / v).re
          rw [this]; simpa using ht
        · change ((zs + t * v - zs) / v).im = 0
          rw [this]; simp
      · rintro ⟨h5, h6⟩
        refine ⟨((z - zs) / v).re, h5, ?_⟩
        have h7 : (((z - zs) / v).re : ℂ) = (z - zs) / v :=
          Complex.ext (by simp) (by simpa using h6.symm)
        rw [h7]; field_simp; ring
    rw [h4]
    have hc : Continuous fun z : ℂ => (z - zs) / v := by fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
  have hLconv : Convex ℝ L := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ a b ha hb hab
    refine ⟨a * t + b * t', by positivity, ?_⟩
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]; push_cast
    linear_combination zs * hab'
  have hdisj : Disjoint (p.CS y) L := by
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨t, ht, rfl⟩
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [Complex.ofReal_zero, zero_mul, add_zero] at hz
      rcases hz with hz | ⟨n, hz⟩ | ⟨n, hz⟩ | ⟨n, hz⟩
      · exact h2 m (hm.trans hz.symm)
      · exact h1 n hz
      · exact h2 n hz
      · exact h3 n hz
    · exact hray t h (p.CS_subset hm hz)
  obtain ⟨d, hd, hdd⟩ := hdisj.exists_thickenings (p.CS_compact hm hg) hLcl
  have hzL : zs ∈ L := ⟨0, le_rfl, by simp⟩
  refine ⟨{z : ℂ | 3 < ‖z‖} ∪ thickening d L, d, hd,
    (isOpen_lt continuous_const continuous_norm).union isOpen_thickening, ?_, subset_union_left,
    (ball_subset_thickening hzL d).trans subset_union_right, ?_⟩
  · refine preconn_outside.union' ?_ (hLconv.thickening d).isPreconnected
    have hvn := norm_pos_iff.2 hv0
    set t : ℝ := (4 + ‖zs‖) / ‖v‖ with ht
    have ht0 : 0 ≤ t := by positivity
    refine ⟨zs + t * v, ?_, self_subset_thickening hd L ⟨t, ht0, rfl⟩⟩
    change 3 < ‖zs + t * v‖
    have h4 : ‖(t : ℂ) * v‖ = 4 + ‖zs‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, ht]; field_simp
    have h5 := norm_sub_norm_le ((t : ℂ) * v) (-zs)
    rw [norm_neg, sub_neg_eq_add, add_comm ((t : ℂ) * v)] at h5
    linarith
  · rintro w hw ⟨z, hz, hwz⟩ (h | h)
    · exact absurd h (not_lt.2 hw)
    · refine Set.disjoint_left.1 hdd (Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩) h
      rwa [dist_eq_norm]

/-- Uniform bounds for the inverse branch at a prezero in the region. -/
private theorem prezero_bounds {zp : ℂ} {mp : ℕ} (hzp : (fl p.l0)^[mp] zp = 0) {εp : ℝ}
    (hεp : 0 < εp) :
    ∃ δ b₁ b₂ η : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < η ∧ ∀ l, ‖l - p.l0‖ < η →
      ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 δ) ∧ (∀ w ∈ ball (0 : ℂ) δ, (fl l)^[mp] (T w) = w) ∧
      (∀ w ∈ ball (0 : ℂ) δ, T w ∈ ball zp (εp / 8)) ∧ b₁ ≤ ‖deriv T 0‖ ∧ ‖deriv T 0‖ ≤ b₂ := by
  have hKC := KC_pos
  obtain ⟨ε₁, δ₁, hε₁, hδ₁, Φ, hΦd, hΦ0, hΦn⟩ := p.prezero_branch hzp
  have hdom : ball p.l0 ε₁ ×ˢ ball (0 : ℂ) δ₁ ∈ 𝓝 (p.l0, (0 : ℂ)) :=
    prod_mem_nhds (ball_mem_nhds _ hε₁) (ball_mem_nhds _ hδ₁)
  have hcont : ContinuousAt Φ (p.l0, 0) := (hΦd.differentiableAt hdom).continuousAt
  have h1 : ∀ᶠ x in 𝓝 (p.l0, (0 : ℂ)), Φ x ∈ ball zp (εp / 8) :=
    hcont.eventually (by rw [hΦ0]; exact ball_mem_nhds _ (by positivity))
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, hpa, pb, hpb, h2⟩ := h1
  obtain ⟨η₂, hη₂, h3⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set δ : ℝ := min δ₁ (min δ₂ 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, 1 / (4 * 8 ^ mp * KC), εp / 8 / (δ / 2), min (min ε₁ η₂) (1 / 2), hδ0, hδ1,
    by positivity, by positivity, by positivity, fun l hl => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hl
  have hl1 : l ∈ ball p.l0 ε₁ := by rw [mem_ball, dist_eq_norm]; exact hl.1.1
  have hl2 : l ∈ ball p.l0 η₂ := by rw [mem_ball, dist_eq_norm]; exact hl.1.2
  have hln : ‖l‖ ≤ 3 / 2 := by
    have := norm_le_norm_add_norm_sub' l p.l0
    rw [p.norm_l0] at this; linarith [hl.2]
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 δ₁ := ball_subset_ball (min_le_left _ _)
  have hTd : DifferentiableOn ℂ (fun w => Φ (l, w)) (ball 0 δ) :=
    hΦd.comp (by fun_prop) fun w hw => ⟨hl1, hsub hw⟩
  have hTn : ∀ w ∈ ball (0 : ℂ) δ, (fl l)^[mp] (Φ (l, w)) = w := fun w hw => hΦn l hl1 w (hsub hw)
  have hTb : ∀ w ∈ ball (0 : ℂ) δ, Φ (l, w) ∈ ball zp (εp / 8) := fun w hw =>
    h2 (h3 l hl2) (h4 w (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw))
  refine ⟨fun w => Φ (l, w), hTd, hTn, hTb, ?_, ?_⟩
  · have hw : ((δ / 4 : ℝ) : ℂ) ∈ ball (0 : ℂ) (δ / 2) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hw' := ball_subset_ball (by linarith : δ / 2 ≤ δ) hw
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ0
    have hwn : ‖((δ / 4 : ℝ) : ℂ)‖ = δ / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h5 := koebe_growth hδ0 hTd (injOn_of_rinv hTn) hw
    have h6 := iter_sub_le hln mp (a := Φ (l, ((δ / 4 : ℝ) : ℂ))) (b := Φ (l, 0))
      (by rw [hTn _ hw', hwn]; linarith) (by rw [hTn _ h00]; simp)
    rw [hTn _ hw', hTn _ h00, sub_zero, hwn] at h6
    rw [div_le_iff₀ (by positivity)]
    have h7 : δ / 4 ≤ 8 ^ mp * (KC * δ * ‖deriv (fun w => Φ (l, w)) 0‖) :=
      h6.trans (by gcongr)
    have h8 : δ * 1 ≤ δ * (‖deriv (fun w => Φ (l, w)) 0‖ * (4 * 8 ^ mp * KC)) := by linarith
    exact le_of_mul_le_mul_left h8 hδ0
  · have h5 : closedBall (0 : ℂ) (δ / 2) ⊆ ball 0 δ := closedBall_subset_ball (by linarith)
    have h6 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ0)
      (f := fun w => Φ (l, w) - zp) (C := εp / 8)
      (((hTd.mono h5).sub_const zp).diffContOnCl_ball Subset.rfl) fun w hw => by
        have := hTb w (h5 (sphere_subset_closedBall hw))
        rw [mem_ball, dist_eq_norm] at this
        exact this.le
    rwa [deriv_sub_const] at h6

end Par

end

/-! ### Inverse branches near escaping points -/

section
open Function Metric Set Filter Topology

/-- The inverse branch near an escaping point obtained by a chain of discs. -/
private theorem branch_point {O : Set ℂ} {l x zp : ℂ} {Λ εp δ b₁ b₂ : ℝ} {n mp : ℕ} {T : ℂ → ℂ}
    (hεp : 0 < εp) (hO : ball zp εp ⊆ O) (hG : Gd O l) (hΛ : 0 ≤ Λ)
    (hrel : Rel O Λ ((fl l)^[n] x) zp) (hsg : sg l n x ≤ 4 * ‖x‖)
    (hδ : 0 < δ) (hb₁ : 0 < b₁) (hTd : DifferentiableOn ℂ T (ball 0 δ))
    (hTn : ∀ w ∈ ball (0 : ℂ) δ, (fl l)^[mp] (T w) = w)
    (hTb : ∀ w ∈ ball (0 : ℂ) δ, T w ∈ ball zp (εp / 8)) (h1 : b₁ ≤ ‖deriv T 0‖)
    (h2 : ‖deriv T 0‖ ≤ b₂) : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 δ) ∧
      (∀ w ∈ ball (0 : ℂ) δ, (fl l)^[mp + n] (φ w) = w) ∧
      (∀ w ∈ ball (0 : ℂ) (δ / 2),
        ‖φ w - x‖ ≤ (KC * δ + (KC * εp + Λ ^ 2) * KC / b₁) * ‖deriv φ 0‖) ∧
      0 < ‖deriv φ 0‖ ∧ ‖deriv φ 0‖ ≤ 4 * KC * b₂ * Λ * ‖x‖ := by
  have hKC := KC_pos
  obtain ⟨b, hb, hxb, hσ1, hσ2⟩ := hrel l hG n x rfl
  have hzp : zp ∈ ball zp εp := mem_ball_self hεp
  obtain ⟨S, hS, hSb, hSn⟩ := lift_off (l := l) n b (c := zp) (r := εp) (by rw [hb]; exact hzp)
    fun i hi _ h => hG.2 i hi (hO h)
  rw [hb] at hSb
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  have hsub : ∀ w ∈ ball (0 : ℂ) δ, T w ∈ ball zp εp := fun w hw =>
    ball_subset_ball (by linarith) (hTb w hw)
  have hφd : DifferentiableOn ℂ (fun w => S (T w)) (ball 0 δ) := hS.comp hTd hsub
  have hφn : ∀ w ∈ ball (0 : ℂ) δ, (fl l)^[mp + n] (S (T w)) = w := fun w hw => by
    rw [iterate_add_apply, hSn _ (hsub w hw), hTn w hw]
  have hSinj := injOn_of_rinv hSn
  have hφinj := injOn_of_rinv hφn
  have hT0 := hsub 0 h00
  have hder : deriv (fun w => S (T w)) 0 = deriv S (T 0) * deriv T 0 :=
    ((hS.differentiableAt (isOpen_ball.mem_nhds hT0)).hasDerivAt.comp 0
      (hTd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt).deriv
  have hσb : sg l n b = ‖deriv S zp‖ := by rw [← sg_eq isOpen_ball hS hSn hzp, hSb]
  have hT02 : T 0 ∈ ball zp (εp / 2) := ball_subset_ball (by linarith) (hTb 0 h00)
  have hT04 : T 0 ∈ ball zp (εp / 4) := ball_subset_ball (by linarith) (hTb 0 h00)
  have k1 := koebe_deriv_le hεp hS hSinj hT02
  have k2 := koebe_deriv_ge' hεp hS hSinj hT04
  have k3 := koebe_growth hεp hS hSinj hT02
  rw [← hσb] at k1 k2 k3
  set s := ‖deriv (fun w => S (T w)) 0‖ with hs
  have hs' : s = ‖deriv S (T 0)‖ * ‖deriv T 0‖ := by rw [hs, hder, norm_mul]
  have hs0 : 0 < s := norm_pos_iff.2
    (Complex.deriv_ne_zero_of_injOn isOpen_ball hφd hφinj h00)
  have hσb0 := sg_nonneg l n b
  have hσx0 := sg_nonneg l n x
  have hb₂ : 0 < b₂ := (hb₁.trans_le h1).trans_le h2
  -- the scale at `b` in terms of the scale of the branch
  have k4 : sg l n b ≤ KC / b₁ * s := by
    have h3 : ‖deriv S (T 0)‖ * b₁ ≤ s := by rw [hs']; gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₁]
    calc sg l n b * b₁ ≤ KC * ‖deriv S (T 0)‖ * b₁ := by gcongr
      _ = KC * (‖deriv S (T 0)‖ * b₁) := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun w => S (T w), hφd, hφn, fun w hw => ?_, hs0, ?_⟩
  · have k5 := koebe_growth hδ hφd hφinj hw
    have k6 : ‖S (T w) - x‖ ≤ ‖S (T w) - S (T 0)‖ + ‖S (T 0) - S zp‖ + ‖x - b‖ := by
      rw [hSb, norm_sub_rev x b]
      refine le_trans (le_of_eq ?_) norm_add₃_le
      congr 1; ring
    calc _ ≤ KC * δ * s + KC * εp * sg l n b + Λ * (Λ * sg l n b) := by
          refine k6.trans (add_le_add (add_le_add k5 k3) (hxb.trans ?_))
          gcongr
      _ = KC * δ * s + (KC * εp + Λ ^ 2) * sg l n b := by ring
      _ ≤ KC * δ * s + (KC * εp + Λ ^ 2) * (KC / b₁ * s) := by gcongr
      _ = _ := by ring
  · calc s ≤ KC * (Λ * (4 * ‖x‖)) * b₂ := by
          rw [hs']
          gcongr
          refine k1.trans ?_
          gcongr
          exact hσ1.trans (by gcongr)
      _ = _ := by ring

namespace Par
variable (p : Par)

/-- Inverse branches near all escaping points `x` with `‖x‖ < d`, defined on a fixed disc around the
origin, with scales at most a constant times `‖x‖` and at most a constant times `d ^ (q + 1)`. -/
private theorem branches {y zs : ℂ} {m : ℕ} (hm : (fl p.l0)^[m] y = 0)
    (hg : Tendsto (fun n => (gl p.l0)^[n] y) atTop (𝓝 0)) (hzK : zs ∈ KJ p.l0)
    (hzc : zs ≠ -p.l0 / 2) (hray : ∀ t : ℝ, 0 < t → zs + t * (zs - -p.l0 / 2) ∉ KJ p.l0)
    (h1 : ∀ n, (fl p.l0)^[n] (-p.l0 / 2) ≠ zs) (h2 : ∀ n, (fl p.l0)^[n] y ≠ zs)
    (h3 : ∀ n, (gl p.l0)^[n] y ≠ zs) : ∃ δ C ρ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ C ∧ 0 < ρ ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / C → ∃ η : ℝ, 0 < η ∧ ∀ l : ℂ, ‖l - p.l0‖ < η →
      (∃ n, (fl l)^[n] (-l / 2) = 0) → (∀ i, ∃ z ∈ p.CS y, ‖(fl l)^[i] (-l / 2) - z‖ < ρ) →
      ∀ x : ℂ, ‖x‖ < d → x ∉ KJ l → ∃ N : ℕ, 1 ≤ N ∧ ∃ φ : ℂ → ℂ,
        DifferentiableOn ℂ φ (ball 0 δ) ∧ (∀ w ∈ ball (0 : ℂ) δ, (fl l)^[N] (φ w) = w) ∧
        (∀ w ∈ ball (0 : ℂ) (δ / 2), ‖φ w - x‖ ≤ C * ‖deriv φ 0‖) ∧ 0 < ‖deriv φ 0‖ ∧
        ‖deriv φ 0‖ ≤ C * ‖x‖ ∧ ‖deriv φ 0‖ ≤ C * d ^ (p.q + 1) := by
  have hKC := KC_pos
  have hl0 : ‖p.l0‖ ≤ 3 / 2 := by rw [p.norm_l0]; norm_num
  obtain ⟨O, ρ, hρ, hOo, hOc, hO3, hOz, hOav⟩ := p.exists_region hm hg hzc hray h1 h2 h3
  -- a prezero in the region
  obtain ⟨zp, hzpb, mp, hzp⟩ := p.prezero_near hzK hρ (fun hK => by
    have hvn : 0 < ‖zs - -p.l0 / 2‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    refine hray (ρ / 2 / ‖zs - -p.l0 / 2‖) (by positivity) (hK ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hvn.ne']
    linarith)
  have hzpO := hOz hzpb
  obtain ⟨εp, hεp, hεpO⟩ := Metric.isOpen_iff.1 hOo zp hzpO
  obtain ⟨δ, b₁, b₂, η₁, hδ, hδ1, hb₁, hb₂, hη₁, hT⟩ := p.prezero_bounds hzp hεp
  obtain ⟨Λ, hΛ, hrel⟩ := rel_compact hOo hOc
    ((isCompact_closedBall (0 : ℂ) 115).diff (isOpen_ball (x := (0 : ℂ)) (ε := 10)))
    (fun z hz => hO3 (by
      have h4 : ¬ ‖z‖ < 10 := fun h => hz.2 (by simpa using h)
      change 3 < ‖z‖; linarith)) hzpO
  -- a point moved by the return map
  obtain ⟨u, hu, huK⟩ : ∃ u ∈ ball (0 : ℂ) (δ / 8), u ∉ KJ p.l0 := by
    have := p.escaping_near_zero (by positivity : 0 < δ / 8)
    rwa [Set.not_subset] at this
  have hune : (fl p.l0)^[p.q] u ≠ u := by
    intro h
    refine huK (mem_KJ_of_frequently hl0 (R := ‖u‖) fun k => ⟨p.q * k,
      Nat.le_mul_of_pos_left _ p.q_pos, ?_⟩)
    rw [iterate_mul, iterate_fixed h]
  set ρ₁ : ℝ := min (‖(fl p.l0)^[p.q] u - u‖ / 2) (δ / 8) with hρ₁
  have hun : 0 < ‖(fl p.l0)^[p.q] u - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hune)
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hevu : ∀ᶠ l in 𝓝 p.l0, ρ₁ < ‖(fl l)^[p.q] u - u‖ := by
    have hc : Continuous fun l : ℂ => ‖(fl l)^[p.q] u - u‖ :=
      (((differentiable_iter_joint p.q).continuous.comp
        (by fun_prop : Continuous fun l : ℂ => (l, u))).sub continuous_const).norm
    exact hc.continuousAt.eventually_const_lt ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => p.A + z * p.G.eval z) (by
      have := p.G.continuous
      fun_prop)
  have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG 0 (by simp))
  -- constants
  set C₁ : ℝ := 4 * KC * b₂ * Λ with hC₁
  set C₂ : ℝ := KC * δ + (KC * εp + Λ ^ 2) * KC / b₁ with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C₃ : ℝ := 4 * KC / ρ₁ * (1 + CG * (1 + C₂ * C₁) ^ (p.q + 1)) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set C : ℝ := 1 + C₁ + C₂ + C₃ + C₂ * C₁ with hC
  have hC21 : 0 ≤ C₂ * C₁ := by positivity
  refine ⟨δ, C, ρ, hδ, hδ1, by linarith, hρ, fun d hd hdC => ?_⟩
  have hC0 : 0 < C := by linarith
  have hdC' : d * C ≤ 1 := by rwa [le_div_iff₀ hC0] at hdC
  have hdq : 0 < d ^ (p.q + 1) := by positivity
  have hclose := unif_close (F := fun x : ℂ × ℂ => (fl x.1)^[p.q] x.2) (l₁ := p.l0) (c := 0)
    (ε := 1) (r := 2) (r' := 1) one_pos (by norm_num)
    (differentiable_iter_joint p.q).continuous.continuousOn hdq
  obtain ⟨η₂, hη₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hevu.and hclose)
  refine ⟨min η₁ (min η₂ (1 / 2)), by positivity, fun l hl ⟨N₀, hN₀⟩ hCS x hx hxK => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hl
  obtain ⟨hl1, hl2, hl3⟩ := hl
  obtain ⟨hb1, hb2⟩ := hball l (by rw [mem_ball, dist_eq_norm]; exact hl2)
  have hln : ‖l‖ ≤ 3 / 2 := by
    have := norm_le_norm_add_norm_sub' l p.l0
    rw [p.norm_l0] at this; linarith
  have hcK : -l / 2 ∈ KJ l := mem_KJ_of_iter hln (n := N₀) (hN₀ ▸ zero_mem_KJ l)
  have hG : Gd O l := ⟨hln, fun i _ => hOav _ (hcK i) (hCS i)⟩
  have hd1 : d ≤ 1 := by nlinarith
  obtain ⟨n, hn1, hn2, hn3⟩ := first_hit hln (hx.trans_le hd1) hxK
  obtain ⟨-, hsg⟩ := sg_le (fun i _ => hcK i) hn2
  obtain ⟨T, hTd, hTn, hTb, hT1, hT2⟩ := hT l hl1
  obtain ⟨φ, hφd, hφn, hφx, hφ0, hφ1⟩ := branch_point hεp hεpO hG hΛ
    (hrel _ ⟨by simpa using hn3, by simpa using hn2⟩) hsg hδ hb₁ hTd hTn hTb hT1 hT2
  rw [← hC₂] at hφx
  rw [← hC₁] at hφ1
  have hx0 := norm_nonneg x
  refine ⟨mp + n, by omega, φ, hφd, hφn, fun w hw => (hφx w hw).trans ?_, hφ0, hφ1.trans ?_, ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  -- the image of a wandering disc
  have hφinj := injOn_of_rinv hφn
  have hu2 : u ∈ ball (0 : ℂ) (δ / 2) := ball_subset_ball (by linarith) hu
  have hu4 : u ∈ ball (0 : ℂ) (δ / 4) := ball_subset_ball (by linarith) hu
  have huδ : u ∈ ball (0 : ℂ) δ := ball_subset_ball (by linarith) hu
  have hsub : ball u ρ₁ ⊆ ball 0 δ := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hu
    have : ρ₁ ≤ δ / 8 := min_le_right _ _
    linarith
  set z := φ u with hz
  have hzx : ‖z‖ ≤ (1 + C₂ * C₁) * d := by
    have h4 := hφx u hu2
    have h5 := norm_le_norm_add_norm_sub' z x
    have h6 : C₂ * ‖deriv φ 0‖ ≤ C₂ * (C₁ * d) := by
      gcongr
      exact hφ1.trans (by gcongr)
    linarith
  have hz1 : ‖z‖ ≤ 1 := hzx.trans (le_trans (by rw [mul_comm]; gcongr; linarith) hdC')
  have hmove : ρ₁ * ‖deriv φ u‖ / 4 ≤ ‖(fl l)^[p.q] z - z‖ := by
    by_contra hc
    push Not at hc
    obtain ⟨v, hv, hv2⟩ := quarter hρ₁0 (hφd.mono hsub) (hφinj.mono hsub)
      (show (fl l)^[p.q] z ∈ ball (φ u) (ρ₁ * ‖deriv φ u‖ / 4) by rwa [mem_ball, dist_eq_norm])
    have h4 := hφn v (hsub hv)
    rw [hv2, ← iterate_add_apply, add_comm, iterate_add_apply, hz, hφn u huδ] at h4
    rw [← h4, mem_ball, dist_eq_norm] at hv
    linarith
  have hsmall : ‖(fl l)^[p.q] z - z‖ ≤ (1 + CG * (1 + C₂ * C₁) ^ (p.q + 1)) * d ^ (p.q + 1) := by
    have h4 := (hb2 z (by simpa using hz1)).le
    have h5 : ‖(fl p.l0)^[p.q] z - z‖ ≤ ((1 + C₂ * C₁) * d) ^ (p.q + 1) * CG := by
      rw [p.iter_l0, add_sub_cancel_left, norm_mul, norm_pow]
      gcongr
      exact hCG z (by simpa using hz1)
    have h6 := norm_sub_le_norm_sub_add_norm_sub ((fl l)^[p.q] z) ((fl p.l0)^[p.q] z) z
    rw [mul_pow] at h5
    linarith
  have hge := koebe_deriv_ge' hδ hφd hφinj hu4
  calc ‖deriv φ 0‖ ≤ KC * ‖deriv φ u‖ := hge
    _ = 4 * KC / ρ₁ * (ρ₁ * ‖deriv φ u‖ / 4) := by field_simp
    _ ≤ 4 * KC / ρ₁ * ((1 + CG * (1 + C₂ * C₁) ^ (p.q + 1)) * d ^ (p.q + 1)) := by
        gcongr; exact hmove.trans hsmall
    _ = C₃ * d ^ (p.q + 1) := by rw [hC₃]; ring
    _ ≤ C * d ^ (p.q + 1) := by gcongr; linarith

end Par

end

/-! ### The lower bound -/

section
open Function MeasureTheory Metric Set Filter Topology

/-- Lower bound from one parabolic parameter. -/
private theorem lower_bound (p : Par) {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2)
    (hq : 2 < (p.q + 1) * (2 - t)) :
    ENNReal.ofReal t ≤ dimH (frontier Mandelbrot) := by
  have hKC := KC_pos
  obtain ⟨R, hR, hgate⟩ := p.gate
  obtain ⟨y, zs, hy0, hyR, ⟨m, hm⟩, hzK, hzc, hray, h1, h2, h3⟩ := p.exists_target R
  obtain ⟨hg, hgate⟩ := hgate y hy0 hyR m hm
  obtain ⟨δ, C, ρ, hδ, hδ1, hC, hρ, hbr⟩ := p.branches hm hg hzK hzc hray h1 h2 h3
  obtain ⟨d₁, hd₁, hpack⟩ := packing hC ht0 ht2 hq
  obtain ⟨e, he, heK⟩ : ∃ e ∈ ball (0 : ℂ) (δ / 16), e ∉ KJ p.l0 := by
    have := p.escaping_near_zero (by positivity : 0 < δ / 16)
    rwa [Set.not_subset] at this
  obtain ⟨ηe, hηe, hηe2⟩ := Metric.eventually_nhds_iff_ball.1 (escape_persist heK)
  have hC0 : 0 < C := by linarith
  set d : ℝ := min (d₁ / 2) (min (1 / C) (δ / 128 / (1 + C * C))) with hd
  have hd0 : 0 < d := by positivity
  have hdd : d < d₁ := (min_le_left _ _).trans_lt (by linarith)
  have hdC : d ≤ 1 / C := (min_le_right _ _).trans (min_le_left _ _)
  have hdδ : (1 + C * C) * d ≤ δ / 128 := by
    have : d ≤ δ / 128 / (1 + C * C) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨η, hη, hbr⟩ := hbr d hd0 hdC
  obtain ⟨l, hl, ⟨N₀, hN₀⟩, hCS⟩ := hgate ρ hρ (min η (min ηe (1 / 4))) (by positivity)
  rw [lt_min_iff, lt_min_iff] at hl
  have hbr := hbr l hl.1 ⟨N₀, hN₀⟩ hCS
  have hln := abs_le.1 ((abs_norm_sub_norm_le l p.l0).trans hl.2.2.le)
  rw [p.norm_l0] at hln
  have hl2 : ‖l‖ < 3 / 2 := by linarith [hln.2]
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by linarith [hln.1])
  have hl1 := one_lt_norm hl2.le hl0 hN₀
  -- bound for the values of a branch
  have hval : ∀ x : ℂ, ∀ s : ℝ, s ≤ C * ‖x‖ → ∀ z : ℂ, ‖z - x‖ ≤ C * s →
      ‖z‖ ≤ (1 + C * C) * ‖x‖ := by
    intro x s hs z hz
    have h4 := norm_le_norm_add_norm_sub' z x
    have h5 : C * s ≤ C * (C * ‖x‖) := by gcongr
    linarith
  choose! N hN φ hφd hφn hφx hφ0 hφ1 hφ2 using hbr
  obtain ⟨r, hr, hr1, M, hM, x, hx, hxs⟩ := hpack d hd0 hdd (KJ l) (volume_KJ hl2.le hl0 hN₀)
    (fun x => ‖deriv (φ x) 0‖) (fun x hx hxK =>
      ⟨hφ0 x (by simpa using hx) hxK, hφ2 x (by simpa using hx) hxK⟩)
  have hxd : ∀ i, ‖x i‖ < d := fun i => by simpa using (hx i).1
  refine transfer (N₀ := N₀) (δ := δ) (r := r / (2 * KC)) (s := 2 * C * r) (φ := fun i => φ (x i))
    (N := fun i => N (x i)) (e := e) hl1 hl2 hN₀ hδ hδ1 (by positivity) hr1 ht0 (by positivity) hM
    (fun i => hN _ (hxd i) (hx i).2.1) (fun i => hφd _ (hxd i) (hx i).2.1)
    (fun i => hφn _ (hxd i) (hx i).2.1) (fun i w hw => ?_) (fun i => ?_)
      (fun i j hij a ha b hb => ?_)
    (fun τ hτ => ?_) he (hηe2 l (by rw [mem_ball, dist_eq_norm]; exact hl.2.1))
  · refine (hval _ _ (hφ1 _ (hxd i) (hx i).2.1) _ (hφx _ (hxd i) (hx i).2.1 w hw)).trans ?_
    refine le_trans ?_ hdδ
    gcongr; exact (hxd i).le
  · rw [mul_div_cancel₀ _ (by positivity)]; exact (hx i).2.2.1
  · have h4 := hφx _ (hxd i) (hx i).2.1 a ha
    have h5 := hφx _ (hxd j) (hx j).2.1 b hb
    have h6 := hxs i j hij
    rw [dist_eq_norm] at h6
    have h7 : C * ‖deriv (φ (x i)) 0‖ ≤ C * (2 * r) := by gcongr; exact (hx i).2.2.2
    have h8 : C * ‖deriv (φ (x j)) 0‖ ≤ C * (2 * r) := by gcongr; exact (hx j).2.2.2
    have h9 : ‖x i - x j‖ ≤ ‖φ (x i) a - x i‖ + ‖φ (x i) a - φ (x j) b‖ + ‖φ (x j) b - x j‖ := by
      rw [norm_sub_rev (φ (x i) a) (x i)]
      refine le_trans (le_of_eq ?_) norm_add₃_le
      congr 1; ring
    linarith
  · obtain ⟨x', hx', hx'K⟩ : ∃ x' ∈ ball (0 : ℂ) (min d (τ / (1 + C * C))), x' ∉ KJ l := by
      have := KJ_no_ball (v := 0) hl2.le hl0 hN₀ (by positivity : 0 < min d (τ / (1 + C * C)))
      rwa [Set.not_subset] at this
    rw [mem_ball_zero_iff, lt_min_iff] at hx'
    refine ⟨N x', φ x', hφd _ hx'.1 hx'K, hφn _ hx'.1 hx'K, fun w hw => ?_⟩
    refine (hval _ _ (hφ1 _ hx'.1 hx'K) _ (hφx _ hx'.1 hx'K w hw)).trans ?_
    have h4 := hx'.2.le
    rw [le_div_iff₀ (by positivity)] at h4; linarith

/-- The parabolic parameters used in the proof. -/
private theorem exists_par {k : ℕ} (hk : 2 ≤ k) : ∃ p : Par, p.q = 2 ^ k - 1 := by
  have h4k : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hl := Complex.isPrimitiveRoot_exp (2 ^ k - 1) (by omega)
  obtain ⟨A, hA, G, hG⟩ := itp_expansion hk hl
  exact ⟨⟨2 ^ k - 1, _, A, G, by omega, hl, hA, by
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega]; exact hG⟩, rfl⟩

private theorem lower_all {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    ENNReal.ofReal t ≤ dimH (frontier Mandelbrot) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (2 - t)) (one_lt_two (α := ℝ))
  have h2t : 0 < 2 - t := by linarith
  obtain ⟨p, hp⟩ := exists_par (k := k + 2) (by omega)
  refine lower_bound p ht0 ht2 ?_
  have h1 : (p.q : ℝ) + 1 = 2 ^ (k + 2) := by
    rw [hp, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [h1]
  rw [div_lt_iff₀ h2t] at hk
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

private theorem dimH_frontier : dimH (frontier Mandelbrot) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank ℂ, Complex.finrank_real_complex]; norm_num
  · refine le_of_forall_lt fun b hb => ?_
    obtain ⟨c, hbc, hc2⟩ := exists_between hb
    have hctop : c ≠ ⊤ := (hc2.trans_le le_top).ne
    have hc0 : 0 < c := pos_of_gt hbc
    have h1 : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hctop
    have h2 : c.toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hctop (by norm_num)).2 hc2
      simpa using this
    have h3 := lower_all h1 h2
    rw [ENNReal.ofReal_toReal hctop] at h3
    exact hbc.trans_le h3

end

set_option linter.dupNamespace false in
/-- **Hausdorff dimension of the Mandelbrot boundary (Shishikura).** The boundary of the
Mandelbrot set $M \subseteq \mathbb{C}$ has Hausdorff dimension $2$.

Source: M. Shishikura, The Hausdorff dimension of the boundary of the Mandelbrot set and Julia sets,
Ann. of Math. 147 (1998). Listed as §260 in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §260. Via
leanprover/lean-eval@38361be, problem `mandelbrot_boundary_dimh`. -/
public theorem mandelbrot_boundary_dimh :
    dimH (frontier Mandelbrot) = 2 :=
  dimH_frontier

end Dynamics.MandelbrotBoundary

end MathlibExt.Dynamics.MandelbrotBoundaryWanted
