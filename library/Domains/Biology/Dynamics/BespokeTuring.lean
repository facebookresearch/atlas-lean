/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.NondimensionalTuring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinetics with a prescribed Turing parameter region

Woolley, Krause and Gaffney's bespoke Turing systems: the kinetics (polynomial for $\alpha=2$)
$f(u, v) = (\alpha - 2) + (1 - \alpha) u + u^\alpha v$ and $g(u, v) = G + (F - G) v - F u v$ have
the steady state $(1, 1)$ with Jacobian $\begin{pmatrix} 1 & 1 \\ -F & -G \end{pmatrix}$ there.
With $\alpha = 2$, $F = S(p) + 2$ and $G = 2$, the system
$u_t = u_{xx} - u + u^2 v$, $v_t = D v_{xx} + 2 + S(p) v - (S(p) + 2) u v$ is Turing unstable at
$(1, 1)$ for every parameter $p$ of the region $\Omega = \{p : S(p) > 0\}$, once
$D > \sup_{p \in \Omega} \bigl(\sqrt{S(p)} + \sqrt{S(p) + 2}\bigr)^2$ and the domain is long
enough (`Domains.Biology.Dynamics.BespokeTuring.bespokeKinetics_turingUnstable`).

## Main results

* `Domains.Biology.Dynamics.BespokeTuring.bespokeKinetics_turingUnstable`: the steady state
  and the Jacobian of the kinetics, the system for `α = 2`, and Turing instability on the
  prescribed region.

## Implementation notes

* The Turing instability comes from `nondimensional_turing_conditions` with `F = S(p) + 2` and
  `G = 2`: its first part gives stability without diffusion and an unstable wavenumber, its sixth
  part turns the condition on `D` into the critical diffusion ratio, and its third part describes
  the unstable band of squared wavenumbers.
* The supremum is taken in the extended reals, so that it is `⊥` for an empty region and `⊤` when
  `S` is unbounded above on the region.
* One domain length serves every parameter of the region: the band of unstable wavenumbers has a
  width bounded below uniformly in `p`, because `√D` exceeds a bound for `√S(p) + √(S(p) + 2)`.
  The lemma placing a Neumann wavenumber in a band adapts the proof of
  `exists_neumann_mem_band` of `TuringPatterns`, with an explicit domain length.

## References

* T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*, Bull. Math. Biol. 83
  (2021), 41, doi:10.1007/s11538-021-00870-y, PMC7979634: Section 2.1, "Linear Analysis" (the
  region bounded by a level set and (22)), and Section 2.2, "Defining a Full Set of Kinetics"
  ((23)–(30)).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BespokeTuring

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns WantedExt.Biology.NondimensionalTuringWanted

-- The first reaction term `f(u, v) = (α - 2) + (1 - α) u + u ^ α v` of the bespoke kinetics.
@[nolint docBlame]
noncomputable def bespokeF (α u v : ℝ) : ℝ := (α - 2) + (1 - α) * u + u ^ α * v

-- The second reaction term `g(u, v) = G + (F - G) v - F u v` of the bespoke kinetics.
@[nolint docBlame]
def bespokeG (F G u v : ℝ) : ℝ := G + (F - G) * v - F * u * v

-- A Neumann wavenumber lies in a band `(qlo, qhi)` of squared wavenumbers with `0 ≤ qlo` once the
-- domain is long enough for the band's width in wavenumbers; adapted from the proof of
-- `exists_neumann_mem_band` of `TuringPatterns`, with the domain length made explicit.
private theorem exists_neumann_mem_band_of_le {qlo qhi L : ℝ} (hlo : 0 ≤ qlo) (hlt : qlo < qhi)
    (hL : 0 < L) (hroom : 2 * Real.pi ≤ (Real.sqrt qhi - Real.sqrt qlo) * L) :
    ∃ m : ℕ, 1 ≤ m ∧ qlo < (m * Real.pi / L) ^ 2 ∧ (m * Real.pi / L) ^ 2 < qhi := by
  set a := Real.sqrt qlo
  set b := Real.sqrt qhi
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = qlo := Real.sq_sqrt hlo
  have hb2 : b ^ 2 = qhi := Real.sq_sqrt (hlo.trans hlt.le)
  have hpi := Real.pi_pos
  set m := ⌊a * L / Real.pi⌋₊ + 1 with hm
  have hx : 0 ≤ a * L / Real.pi := div_nonneg (mul_nonneg ha hL.le) hpi.le
  have hmlo : a * L / Real.pi < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (a * L / Real.pi)
  have hmhi : (m : ℝ) ≤ a * L / Real.pi + 1 := by
    simpa [m] using add_le_add_right (Nat.floor_le hx) (1 : ℝ)
  have hal : a * L < m * Real.pi := (div_lt_iff₀ hpi).mp hmlo
  have hml : m * Real.pi ≤ a * L + Real.pi := by
    have h := mul_le_mul_of_nonneg_right hmhi hpi.le
    field_simp at h
    nlinarith only [h]
  have hwlo : a < m * Real.pi / L := (lt_div_iff₀ hL).mpr hal
  have hwhi : m * Real.pi / L < b := by
    apply (div_lt_iff₀ hL).mpr
    nlinarith only [hml, hroom, hpi]
  refine ⟨m, by simp [m], ?_, ?_⟩
  · nlinarith only [hwlo, ha, ha2]
  · nlinarith only [hwlo, hwhi, ha, hb, hb2]

-- For `0 < s` with `√s + √(s + 2) < √M` and `M < D`, the band
-- `(q₋, q₊) = ((D - 2 ∓ √((D - 2)² - 4 D s)) / (2 D))` of squared wavenumbers lies in `[0, 1]`
-- and is at least `(√D - √M) / (2 D)` wide in wavenumbers.
private theorem band_bound {D M s : ℝ} (hs : 0 < s)
    (hsM : Real.sqrt s + Real.sqrt (s + 2) < Real.sqrt M) (hMD : M < D) :
    0 ≤ (D - 2 - Real.sqrt ((D - 2) ^ 2 - 4 * D * s)) / (2 * D) ∧
      (D - 2 - Real.sqrt ((D - 2) ^ 2 - 4 * D * s)) / (2 * D) <
        (D - 2 + Real.sqrt ((D - 2) ^ 2 - 4 * D * s)) / (2 * D) ∧
      (Real.sqrt D - Real.sqrt M) / (2 * D) ≤
        Real.sqrt ((D - 2 + Real.sqrt ((D - 2) ^ 2 - 4 * D * s)) / (2 * D)) -
          Real.sqrt ((D - 2 - Real.sqrt ((D - 2) ^ 2 - 4 * D * s)) / (2 * D)) := by
  set a1 := Real.sqrt s with ha1
  set a2 := Real.sqrt (s + 2) with ha2
  have ha1n : 0 ≤ a1 := Real.sqrt_nonneg _
  have ha2n : 0 ≤ a2 := Real.sqrt_nonneg _
  have ha1sq : a1 ^ 2 = s := Real.sq_sqrt hs.le
  have ha2sq : a2 ^ 2 = s + 2 := Real.sq_sqrt (by linarith)
  have ha2one : 1 ≤ a2 := by
    rw [ha2, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hMpos : 0 < M := by
    by_contra hM
    rw [not_lt] at hM
    rw [Real.sqrt_eq_zero'.mpr hM] at hsM
    linarith
  have hD : 0 < D := hMpos.trans hMD
  set sD := Real.sqrt D with hsD
  set sM := Real.sqrt M with hsM_def
  have hsDsq : sD ^ 2 = D := Real.sq_sqrt hD.le
  have hMD' : sM < sD := Real.sqrt_lt_sqrt hMpos.le hMD
  set c := sD - sM with hc
  have hcpos : 0 < c := by linarith
  -- `D - 2 - 2 √D √s = (√D - √s - √(s + 2)) (√D - √s + √(s + 2)) ≥ c`.
  set a := D - 2 - 2 * (sD * a1) with ha
  have hfac : a = (sD - a1 - a2) * (sD - a1 + a2) := by
    rw [ha]
    linear_combination (-1 : ℝ) * hsDsq - ha1sq + ha2sq
  have hf1 : c ≤ sD - a1 - a2 := by linarith
  have hf2 : 1 ≤ sD - a1 + a2 := by linarith
  have hac : c ≤ a := by
    have h := mul_le_mul_of_nonneg_left hf2 (hcpos.le.trans hf1)
    rw [hfac]
    linarith
  -- The discriminant `X = (D - 2)² - 4 D s = a (D - 2 + 2 √D √s) ≥ c²`.
  set X := (D - 2) ^ 2 - 4 * D * s with hX
  set b := D - 2 + 2 * (sD * a1) with hb
  have hXab : X = a * b := by
    rw [hX, ha, hb]
    linear_combination (4 * sD ^ 2) * ha1sq + (4 * s) * hsDsq
  have hab : a ≤ b := by
    rw [ha, hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg D) ha1n]
  have hXc : c ^ 2 ≤ X := by
    rw [hXab, sq]
    exact mul_le_mul hac (hac.trans hab) hcpos.le (hcpos.le.trans hac)
  set r := Real.sqrt X with hr
  have hrc : c ≤ r := Real.le_sqrt_of_sq_le hXc
  have hD2 : 0 < D - 2 := by
    have : 0 ≤ sD * a1 := mul_nonneg (Real.sqrt_nonneg D) ha1n
    linarith
  have hXlt : X < (D - 2) ^ 2 := by
    rw [hX]
    nlinarith [mul_pos hD hs]
  have hrlt : r < D - 2 := by
    rw [hr]
    calc Real.sqrt X < Real.sqrt ((D - 2) ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith [hcpos, hXc]) hXlt
      _ = D - 2 := Real.sqrt_sq hD2.le
  have h2D : 0 < 2 * D := by positivity
  set qlo := (D - 2 - r) / (2 * D) with hqlo
  set qhi := (D - 2 + r) / (2 * D) with hqhi
  have hqlo0 : 0 ≤ qlo := div_nonneg (by linarith) h2D.le
  have hqlt : qlo < qhi := div_lt_div_of_pos_right (by linarith) h2D
  have hqhi1 : qhi ≤ 1 := by
    rw [hqhi, div_le_one h2D]
    linarith
  have hwidth : qhi - qlo = r / D := by
    rw [hqhi, hqlo]
    field_simp
    ring
  refine ⟨hqlo0, hqlt, ?_⟩
  -- In wavenumbers the band is at least `(q₊ - q₋) / 2 ≥ c / (2 D)` wide.
  have hlo := Real.sqrt_nonneg qlo
  have hhi1 : Real.sqrt qhi ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hqhi1
  have hlo1 : Real.sqrt qlo ≤ Real.sqrt qhi := Real.sqrt_le_sqrt hqlt.le
  have hsq : (Real.sqrt qhi - Real.sqrt qlo) * (Real.sqrt qhi + Real.sqrt qlo) = qhi - qlo := by
    have e1 := Real.sq_sqrt hqlo0
    have e2 := Real.sq_sqrt (hqlo0.trans hqlt.le)
    linear_combination e2 - e1
  have hcD : c / (2 * D) ≤ (qhi - qlo) / 2 := by
    rw [hwidth, div_div, mul_comm D 2]
    exact div_le_div_of_nonneg_right hrc h2D.le
  have hsum : Real.sqrt qhi + Real.sqrt qlo ≤ 2 := by linarith
  have hdiff : 0 ≤ Real.sqrt qhi - Real.sqrt qlo := by linarith
  have h := mul_le_mul_of_nonneg_left hsum hdiff
  linarith

/-- **Kinetics with a prescribed Turing parameter region (polynomial for $\alpha=2$).** Let
$S : \mathbb R^n \to \mathbb R$ and $\Omega = \{p : S(p) > 0\}$. For real $\alpha \ge 2$ and real
$F$ and $G$, the kinetics $f(u, v) = (\alpha - 2) + (1 - \alpha) u + u^\alpha v$ and
$g(u, v) = G + (F - G) v - F u v$ have the steady state $(1, 1)$, $f(1, 1) = g(1, 1) = 0$, with
$f_u = f_v = 1$, $g_u = -F$ and $g_v = -G$ there. Taking $\alpha = 2$, $F = S(p) + 2$ and $G = 2$
gives the reaction terms $-u + u^2 v$ and $2 + S(p) v - (S(p) + 2) u v$ of the system
$u_t = u_{xx} - u + u^2 v$, $v_t = D v_{xx} + 2 + S(p) v - (S(p) + 2) u v$. Let
$J_p = \begin{pmatrix} 1 & 1 \\ -(S(p) + 2) & -2 \end{pmatrix}$ be the matrix of these partial
derivatives at $(1, 1)$ for $\alpha = 2$, $F = S(p) + 2$ and $G = 2$.

Suppose $D > \sup_{p \in \Omega} \bigl(\sqrt{S(p)} + \sqrt{S(p) + 2}\bigr)^2$, the supremum taken in
the extended reals. Then the steady state $(1, 1)$ is Turing unstable for every $p \in \Omega$:
every eigenvalue of $J_p$ has negative real part, and for some real wavenumber $k$ the matrix
$J_p - k^2 \operatorname{diag}(1, D)$ has an eigenvalue with positive real part. Moreover some
$L_0 > 0$ serves every $p \in \Omega$: for every $L \ge L_0$ and every $p \in \Omega$, some Neumann
wavenumber $k = m \pi / L$ of $[0, L]$ with $m \ge 1$ has this property.

The proof does not use the bound $\alpha \ge 2$: the source imposes it to keep the constant term
$\alpha - 2$ of $f$ nonnegative, so $f(0,v) \ge 0$.

Source: derived here, for the bound (29) on the system (27)–(28) of T. E. Woolley, A. L. Krause and
E. A. Gaffney, *Bespoke Turing systems*, Bull. Math. Biol. 83 (2021), 41,
https://doi.org/10.1007/s11538-021-00870-y, Section 2.2 (with the kinetics (23)–(24), and (22) with
$\eta = 1$ for the region of Section 2.1 bounded by the level set $S = 0$), which is stated there
with the supremum over the bounded closure of $\Omega$ (identified in that example with
$\{p : S(p) \ge 0\}$) and with a domain length (30) for each fixed parameter. -/
theorem bespokeKinetics_turingUnstable {n : ℕ} (α F G : ℝ) (_hα : 2 ≤ α)
    (S : EuclideanSpace ℝ (Fin n) → ℝ) (D : ℝ) :
    bespokeF α 1 1 = 0 ∧ bespokeG F G 1 1 = 0 ∧
      HasDerivAt (fun u => bespokeF α u 1) 1 1 ∧ HasDerivAt (fun v => bespokeF α 1 v) 1 1 ∧
      HasDerivAt (fun u => bespokeG F G u 1) (-F) 1 ∧
      HasDerivAt (fun v => bespokeG F G 1 v) (-G) 1 ∧
      (∀ p u v, bespokeF 2 u v = -u + u ^ 2 * v ∧
        bespokeG (S p + 2) 2 u v = 2 + S p * v - (S p + 2) * u * v) ∧
      ((⨆ p ∈ {p | 0 < S p},
          (((Real.sqrt (S p) + Real.sqrt (S p + 2)) ^ 2 : ℝ) : EReal)) < (D : EReal) →
        (∀ p, 0 < S p →
          (!![1, 1; -(S p + 2), -2] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz ∧
            ∃ k : ℝ, IsUnstableMode !![1, 1; -(S p + 2), -2] 1 D k) ∧
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ p, 0 < S p → ∃ m : ℕ, 1 ≤ m ∧
          IsUnstableMode !![1, 1; -(S p + 2), -2] 1 D (neumannWavenumber L m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bespokeF, Real.one_rpow, mul_one]
    ring
  · simp only [bespokeG]
    ring
  · -- `f(u, 1) = (α - 2) + (1 - α) u + u ^ α` has derivative `(1 - α) + α = 1` at `1`.
    have h1 : HasDerivAt (fun u : ℝ => u ^ α) (α * (1 : ℝ) ^ (α - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have h2 := (((hasDerivAt_id (1 : ℝ)).const_mul (1 - α)).const_add (α - 2)).add
      (h1.mul_const 1)
    convert h2 using 1
    · funext u
      simp [bespokeF]
    · rw [Real.one_rpow]
      ring
  · -- `f(1, v) = -1 + v`.
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul ((1 : ℝ) ^ α)).const_add
      ((α - 2) + (1 - α) * 1)
    convert h using 1
    · funext v
      simp [bespokeF]
    · rw [Real.one_rpow, mul_one]
  · -- `g(u, 1) = G + (F - G) - F u`.
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul (-F)).const_add (G + (F - G) * 1)
    convert h using 1
    · funext u
      simp only [bespokeG, id]
      ring
    · ring
  · -- `g(1, v) = G + (F - G) v - F v`.
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul (-G)).const_add G
    convert h using 1
    · funext v
      simp only [bespokeG, id]
      ring
    · ring
  · intro p u v
    constructor
    · simp only [bespokeF, Real.rpow_two]
      ring
    · simp only [bespokeG]
      ring
  · intro hsup
    -- The pointwise bound below the supremum.
    have hpt : ∀ p, 0 < S p → (Real.sqrt (S p) + Real.sqrt (S p + 2)) ^ 2 < D := fun p hp =>
      EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt
        (le_iSup₂ (f := fun p (_ : p ∈ {p | 0 < S p}) =>
          (((Real.sqrt (S p) + Real.sqrt (S p + 2)) ^ 2 : ℝ) : EReal)) p hp) hsup)
    -- The conditions of `nondimensional_turing_conditions` with `F = S p + 2`, `G = 2`.
    have hcond : ∀ p, 0 < S p → 0 < D ∧ 2 * Real.sqrt (D * (S p + 2 - 2)) < D - 2 := by
      intro p hp
      have hlt := hpt p hp
      have h2 : 0 < Real.sqrt (S p + 2) := Real.sqrt_pos.2 (by linarith)
      have hD : 0 < D := lt_of_le_of_lt (by positivity) hlt
      have h6 := (nondimensional_turing_conditions (F := S p + 2) (G := 2) (D := D)
        (by linarith) two_pos hD).2.2.2.2.2.1 (by linarith) one_lt_two
      have e : S p + 2 - 2 = S p := by ring
      rw [e] at h6 ⊢
      exact ⟨hD, h6.2 hlt⟩
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hD, hcrit⟩ := hcond p hp
      have h1 := (nondimensional_turing_conditions (F := S p + 2) (G := 2) (D := D)
        (by linarith) two_pos hD).1
      exact h1.2 ⟨by linarith, one_lt_two, hcrit⟩
    · by_cases hΩ : ∃ p, 0 < S p
      · obtain ⟨p₀, hp₀⟩ := hΩ
        obtain ⟨M, hM, hMD⟩ := EReal.lt_iff_exists_real_btwn.mp hsup
        have hMD' : M < D := EReal.coe_lt_coe_iff.mp hMD
        have hpM : ∀ p, 0 < S p → Real.sqrt (S p) + Real.sqrt (S p + 2) < Real.sqrt M := by
          intro p hp
          have hle := lt_of_le_of_lt
            (le_iSup₂ (f := fun p (_ : p ∈ {p | 0 < S p}) =>
              (((Real.sqrt (S p) + Real.sqrt (S p + 2)) ^ 2 : ℝ) : EReal)) p hp) hM
          have hle' := EReal.coe_lt_coe_iff.mp hle
          have h0 : 0 ≤ Real.sqrt (S p) + Real.sqrt (S p + 2) := by positivity
          calc Real.sqrt (S p) + Real.sqrt (S p + 2)
              = Real.sqrt ((Real.sqrt (S p) + Real.sqrt (S p + 2)) ^ 2) := (Real.sqrt_sq h0).symm
            _ < Real.sqrt M := Real.sqrt_lt_sqrt (sq_nonneg _) hle'
        have hD : 0 < D := (hcond p₀ hp₀).1
        have hc : 0 < Real.sqrt D - Real.sqrt M := by
          have h0 := hpM p₀ hp₀
          have hs0 : 0 < Real.sqrt (S p₀ + 2) := Real.sqrt_pos.2 (by linarith)
          have hMpos : 0 < M := by
            by_contra hneg
            rw [not_lt] at hneg
            rw [Real.sqrt_eq_zero'.mpr hneg] at h0
            linarith [Real.sqrt_nonneg (S p₀)]
          linarith [Real.sqrt_lt_sqrt hMpos.le hMD']
        refine ⟨4 * Real.pi * D / (Real.sqrt D - Real.sqrt M), by positivity,
          fun L hL p hp => ?_⟩
        have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
        obtain ⟨-, hcrit⟩ := hcond p hp
        obtain ⟨hqlo0, hqlt, hkw⟩ := band_bound hp (hpM p hp) hMD'
        have hroom : 2 * Real.pi ≤
            (Real.sqrt ((D - 2 + Real.sqrt ((D - 2) ^ 2 - 4 * D * S p)) / (2 * D)) -
              Real.sqrt ((D - 2 - Real.sqrt ((D - 2) ^ 2 - 4 * D * S p)) / (2 * D))) * L := by
          have hL' := (div_le_iff₀ hc).mp hL
          have h := mul_le_mul_of_nonneg_right hkw hLpos.le
          have e : (Real.sqrt D - Real.sqrt M) / (2 * D) * L =
              (Real.sqrt D - Real.sqrt M) * L / (2 * D) := by ring
          rw [e, div_le_iff₀ (by positivity)] at h
          nlinarith [Real.pi_pos]
        obtain ⟨m, hm1, hmlo, hmhi⟩ := exists_neumann_mem_band_of_le hqlo0 hqlt hLpos hroom
        refine ⟨m, hm1, ?_⟩
        -- The band characterization of `nondimensional_turing_conditions`.
        have h3 := (nondimensional_turing_conditions (F := S p + 2) (G := 2) (D := D)
          (by linarith) two_pos hD).2.2.1 (by linarith) one_lt_two hcrit (neumannWavenumber L m)
        have e : S p + 2 - 2 = S p := by ring
        rw [e] at h3
        exact h3.2 ⟨hmlo, hmhi⟩
      · exact ⟨1, one_pos, fun L _ p hp => absurd ⟨p, hp⟩ hΩ⟩

end Domains.Biology.Dynamics.BespokeTuring
