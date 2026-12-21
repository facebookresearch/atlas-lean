/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nondimensional Turing conditions and the critical diffusion ratio

The linearization of a two-species reaction-diffusion system with Jacobian sign structure
`f_u, f_v > 0`, `g_u, g_v < 0`, rescaled to `u_t = u_xx + u + v`, `v_t = D v_xx - F u - G v`
with `F, G, D > 0`: Turing's conditions `F > G > 1`, `D - G > 2 √(D (F - G))`, the unstable
band of squared wavenumbers, Neumann modes on a finite interval, and the critical diffusion
ratio `D_c = (√(F - G) + √F)²`.

## Main definitions

* `nondimJacobian`: the Jacobian `[[1, 1], [-F, -G]]` of the rescaled kinetics.

## Main results

* `nondimensional_turing_conditions`: Turing's conditions, the dispersion polynomial, the band of
  unstable wavenumbers, Neumann modes on short and long intervals, and the critical diffusion
  ratio.

## Implementation notes

* The declarations keep the names, the statement and the docstrings they had as wanted
  statements.
* Woolley, Krause and Gaffney state the usual Turing conditions for the dimensional system on
  `[0, L]` with zero-flux boundary conditions and the modes `cos(k x)`, `k = n π / L`: stability
  without diffusion, the diffusion condition, the band `k₋² < (n π / L)² < k₊²`, and that a large
  enough domain contains an unstable mode. After rescaling they state `F > G > 1`,
  `D - G > 2 √(D (F - G))` and the critical ratio `D_c`. Here the band and the finite-domain
  clauses are stated for the rescaled system, `d_u = 1` and `d_v = D`.
* The proofs are derived here; the source quotes the conditions as the usual ones. They come
  from the two-species results of `TuringPatterns` with `d_u = 1` and `d_v = D` (Turing's
  criterion `exists_isUnstableMode_iff`, the unstable band `dispersionDet_neg_iff` and the Neumann
  modes) and the planar Routh–Hurwitz criterion
  `PlanarStability.isHurwitz_iff_trace_neg_and_det_pos`.
* On a short interval every Neumann mode `n ≥ 1` has a large squared wavenumber `q`, at which
  the mode matrix has negative trace `1 - G - q (1 + D)` and positive determinant
  `D q² - (D - G) q + (F - G)`, whatever `F, G, D > 0`. The critical ratio comes from
  `D - G - 2 √D √(F - G) = (√D - √(F - G))² - F`.
* The proof uses neither `0 < F` nor `0 < G`, which Turing's conditions imply where they are
  needed.

## References

* T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*, Bull. Math. Biol. 83
  (2021), 41, doi:10.1007/s11538-021-00870-y, PMC7979634: Section 2.1, "Linear Analysis",
  Equations (1)–(19) (the system with zero-flux boundary conditions (1)–(2), the modes on
  `[0, L]`, the conditions (4)–(7), the rescaling (10)–(16), and (17)–(19)).
-/

@[expose] public section

namespace WantedExt.Biology.NondimensionalTuringWanted

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns

/-- The Jacobian $J = \begin{pmatrix} 1 & 1 \\ -F & -G \end{pmatrix}$ of the
nondimensionalized kinetics $(u + v, -F u - G v)$ at the homogeneous steady state, with the
convention of `MathlibExt.Biology.Dynamics.TuringPatterns.modeMatrix` ($J_{ij}$ is the partial
derivative of the $i$-th reaction term in the $j$-th species). -/
def nondimJacobian (F G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; -F, -G]

/-! ### The rescaled Jacobian -/

section Helpers

variable {F G D : ℝ}

private theorem nondimJacobian_zero_zero : nondimJacobian F G 0 0 = 1 := by
  simp [nondimJacobian]

private theorem nondimJacobian_one_one : nondimJacobian F G 1 1 = -G := by
  simp [nondimJacobian]

private theorem trace_nondimJacobian : (nondimJacobian F G).trace = 1 - G := by
  simp [nondimJacobian, Matrix.trace_fin_two]
  ring

private theorem det_nondimJacobian : (nondimJacobian F G).det = F - G := by
  simp [nondimJacobian, Matrix.det_fin_two_of]
  ring

private theorem isHurwitz_nondimJacobian_iff : (nondimJacobian F G).IsHurwitz ↔ 1 < G ∧ G < F := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    trace_nondimJacobian, det_nondimJacobian]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

-- Turing's sum `d_v f_u + d_u g_v` and radicand `d_u d_v det J` with `d_u = 1`, `d_v = D`.
private theorem turingSum_eq :
    D * nondimJacobian F G 0 0 + 1 * nondimJacobian F G 1 1 = D - G := by
  rw [nondimJacobian_zero_zero, nondimJacobian_one_one]
  ring

private theorem turingRadicand_eq : 1 * D * (nondimJacobian F G).det = D * (F - G) := by
  rw [det_nondimJacobian]
  ring

private theorem bandDiscriminant_eq :
    bandDiscriminant (nondimJacobian F G) 1 D = (D - G) ^ 2 - 4 * D * (F - G) := by
  unfold bandDiscriminant
  rw [nondimJacobian_zero_zero, nondimJacobian_one_one, det_nondimJacobian]
  ring

private theorem bandLower_eq : bandLower (nondimJacobian F G) 1 D =
    (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) := by
  unfold bandLower
  rw [bandDiscriminant_eq, nondimJacobian_zero_zero, nondimJacobian_one_one]
  ring

private theorem bandUpper_eq : bandUpper (nondimJacobian F G) 1 D =
    (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) := by
  unfold bandUpper
  rw [bandDiscriminant_eq, nondimJacobian_zero_zero, nondimJacobian_one_one]
  ring

private theorem turing_iff_general :
    2 * Real.sqrt (D * (F - G)) < D - G ↔
      2 * Real.sqrt (1 * D * (nondimJacobian F G).det) <
        D * nondimJacobian F G 0 0 + 1 * nondimJacobian F G 1 1 := by
  rw [turingRadicand_eq, turingSum_eq]

private theorem bandDiscriminant_pos (h : 2 * Real.sqrt (D * (F - G)) < D - G) :
    0 < bandDiscriminant (nondimJacobian F G) 1 D := by
  obtain ⟨-, hsq⟩ := two_mul_sqrt_lt_iff.1 (turing_iff_general.1 h)
  unfold bandDiscriminant
  linarith

-- A mode with a large squared wavenumber is stable, whatever `F, G, D > 0`.
private theorem not_isUnstableMode_of_sq_ge (hD : 0 < D) {k : ℝ}
    (hk : (|1 - G| + 1) / (1 + D) + (|D - G| + |F - G| + 1) / D + 1 ≤ k ^ 2) :
    ¬ IsUnstableMode (nondimJacobian F G) 1 D k := by
  rw [isUnstableMode_iff, trace_modeMatrix, det_modeMatrix, trace_nondimJacobian]
  unfold dispersionDet
  rw [nondimJacobian_zero_zero, nondimJacobian_one_one, det_nondimJacobian]
  set q := k ^ 2 with hq
  have h1 : 0 ≤ (|1 - G| + 1) / (1 + D) := by positivity
  have h2 : 0 ≤ (|D - G| + |F - G| + 1) / D := by positivity
  have hq1 : 1 ≤ q := by linarith
  have hA : |1 - G| + 1 ≤ q * (1 + D) := by
    have : (|1 - G| + 1) / (1 + D) ≤ q := by linarith
    rwa [div_le_iff₀ (by linarith)] at this
  have hB : |D - G| + |F - G| + 1 ≤ q * D := by
    have : (|D - G| + |F - G| + 1) / D ≤ q := by linarith
    rwa [div_le_iff₀ hD] at this
  rw [not_or, not_lt, not_lt]
  constructor
  · linarith [le_abs_self (1 - G)]
  · have hq0 : 0 ≤ q := by linarith
    have e1 := mul_le_mul_of_nonneg_left hB hq0
    have e2 := mul_le_mul_of_nonneg_left hq1 (abs_nonneg (F - G))
    have e3 := mul_le_mul_of_nonneg_right (le_abs_self (D - G)) hq0
    have e4 := neg_abs_le (F - G)
    nlinarith

-- The critical diffusion ratio: `(√D - √(F - G))² > F` is `D > (√(F - G) + √F)²`.
private theorem two_mul_sqrt_lt_iff_critical (hD : 0 < D) (hGF : G < F) (hG1 : 1 < G) :
    2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D := by
  have hprod : Real.sqrt (D * (F - G)) = Real.sqrt D * Real.sqrt (F - G) :=
    Real.sqrt_mul hD.le _
  rw [hprod]
  set a := Real.sqrt (F - G) with ha
  set b := Real.sqrt F with hb
  set s := Real.sqrt D with hs
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = F - G := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = F := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD.le
  have hab : a < b := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hG' : G = b ^ 2 - a ^ 2 := by rw [ha2, hb2]; ring
  have hfac : (s - a - b) * (s - a + b) = s ^ 2 - 2 * (s * a) + a ^ 2 - b ^ 2 := by ring
  constructor
  · intro h
    have h1 : 0 < (s - a - b) * (s - a + b) := by rw [hfac]; linarith
    have h2 : 0 < s - a + b := by linarith
    have h3 : 0 < s - a - b := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h2.le
      linarith
    have h4 : (a + b) ^ 2 < s ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    rwa [hs2] at h4
  · intro h
    rw [← hs2] at h
    have h1 : a + b < s := lt_of_pow_lt_pow_left₀ 2 hs0 h
    have h2 : 0 < (s - a - b) * (s - a + b) := mul_pos (by linarith) (by linarith)
    rw [hfac] at h2
    linarith

end Helpers


-- The statement keeps the hypotheses `0 < F` and `0 < G` of the wanted statement; the proof does
-- not use them (see the implementation notes).
set_option linter.unusedVariables false in
/-- **Nondimensional Turing conditions and the critical diffusion ratio.** Let $F, G, D > 0$
and $J = \begin{pmatrix} 1 & 1 \\ -F & -G \end{pmatrix}$, so that the Fourier mode of
wavenumber $k$ of $u_t = u_{xx} + u + v$, $v_t = D v_{xx} - F u - G v$ evolves under
$J - k^2 \operatorname{diag}(1, D)$ (`modeMatrix J 1 D k`); a mode is unstable when this
matrix has an eigenvalue with positive real part (`IsUnstableMode`), and stability without
diffusion means $J$ is Hurwitz (every eigenvalue of $J$ has negative real part).

1. *Continuous wavenumbers.* $J$ is Hurwitz and some real $k$ gives an unstable mode iff
   $F > G > 1$ and $D - G > 2\sqrt{D(F - G)}$.
2. $h(k^2) = \det\bigl(J - k^2 \operatorname{diag}(1, D)\bigr) = D k^4 - (D - G) k^2 + (F - G)$.
3. Under these conditions the unstable wavenumbers are exactly those with
   $k_-^2 < k^2 < k_+^2$, $k_\pm^2 = \bigl(D - G \pm \sqrt{(D - G)^2 - 4 D (F - G)}\bigr) / (2 D)$.
4. *Finite domain.* For $L > 0$, $J$ is Hurwitz and some Neumann mode $k = n \pi / L$,
   $n \ge 1$, of $[0, L]$ is unstable iff $F > G > 1$, $D - G > 2\sqrt{D(F - G)}$ and
   $k_-^2 < (n \pi / L)^2 < k_+^2$ for some $n \ge 1$.
5. On every short enough interval no Neumann mode $n \ge 1$ is unstable.
6. Given $F > G > 1$, $D - G > 2\sqrt{D(F - G)}$ iff
   $D > D_c = \bigl(\sqrt{F - G} + \sqrt{F}\bigr)^2$.
7. Given $F > G > 1$ ($F' = F - 1 > G' = G - 1 > 0$) and $D > D_c$, the band is nonempty
   ($k_-^2 < k_+^2$) and every long enough interval has an unstable Neumann mode $n \ge 1$.

Source: T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*,
Bull. Math. Biol. 83 (2021), 41, Section 2.1: the rescaling (12)–(16), the conditions
(17)–(18) (part 1) and the critical ratio (19) (part 6). Parts 3 and 4 are the rescaled form
of its conditions (4)–(7) for the dimensional system; it gives part 7 in words, and it states
neither part 2 nor part 5. -/
theorem nondimensional_turing_conditions {F G D : ℝ} (hF : 0 < F) (hG : 0 < G)
    (hD : 0 < D) :
    (((nondimJacobian F G).IsHurwitz ∧ ∃ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G) ∧
    (∀ k : ℝ, (modeMatrix (nondimJacobian F G) 1 D k).det =
        D * k ^ 4 - (D - G) * k ^ 2 + (F - G)) ∧
    (G < F → 1 < G → 2 * Real.sqrt (D * (F - G)) < D - G →
      ∀ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k ↔
        (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) < k ^ 2 ∧
          k ^ 2 < (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D)) ∧
    (∀ L : ℝ, 0 < L →
      (((nondimJacobian F G).IsHurwitz ∧ ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G ∧
          ∃ n : ℕ, 1 ≤ n ∧
            (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
              (n * Real.pi / L) ^ 2 ∧
            (n * Real.pi / L) ^ 2 <
              (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D))) ∧
    (∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ → ∀ n : ℕ, 1 ≤ n →
      ¬ IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ∧
    (G < F → 1 < G →
      (2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D)) ∧
    (G < F → 1 < G → (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D →
      (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
          (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) ∧
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) := by
  have hJ := isHurwitz_nondimJacobian_iff (F := F) (G := G)
  -- Turing's criterion for the rescaled system.
  have hcrit : G < F → 1 < G →
      ((∃ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k) ↔
        2 * Real.sqrt (D * (F - G)) < D - G) := fun hGF hG1 => by
    rw [turing_iff_general]
    exact exists_isUnstableMode_iff one_pos hD (by rw [trace_nondimJacobian]; linarith)
      (by rw [det_nondimJacobian]; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Continuous wavenumbers.
    constructor
    · rintro ⟨hH, hk⟩
      obtain ⟨hG1, hGF⟩ := hJ.1 hH
      exact ⟨hGF, hG1, (hcrit hGF hG1).1 hk⟩
    · rintro ⟨hGF, hG1, h⟩
      exact ⟨hJ.2 ⟨hG1, hGF⟩, (hcrit hGF hG1).2 h⟩
  · -- 2. The dispersion polynomial.
    intro k
    rw [det_modeMatrix]
    unfold dispersionDet
    rw [nondimJacobian_zero_zero, nondimJacobian_one_one, det_nondimJacobian]
    ring
  · -- 3. The band of unstable wavenumbers.
    intro hGF hG1 h k
    have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
    rw [isUnstableMode_iff_dispersionDet_neg htr zero_le_one hD.le k,
      dispersionDet_neg_iff one_pos hD (k ^ 2), bandLower_eq, bandUpper_eq]
    exact ⟨fun h' => h'.2, fun h' => ⟨bandDiscriminant_pos h, h'⟩⟩
  · -- 4. Finite domain.
    intro L hL
    constructor
    · rintro ⟨hH, n, hn, hu⟩
      obtain ⟨hG1, hGF⟩ := hJ.1 hH
      have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
      refine ⟨hGF, hG1, (hcrit hGF hG1).1 ⟨_, hu⟩, n, hn, ?_⟩
      have := (isUnstableMode_neumannWavenumber_iff one_pos hD htr hL n).1 hu
      rw [bandLower_eq, bandUpper_eq] at this
      exact this.2
    · rintro ⟨hGF, hG1, h, n, hn, hlo, hhi⟩
      have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
      refine ⟨hJ.2 ⟨hG1, hGF⟩, n, hn, ?_⟩
      rw [isUnstableMode_neumannWavenumber_iff one_pos hD htr hL n, bandLower_eq, bandUpper_eq]
      exact ⟨bandDiscriminant_pos h, hlo, hhi⟩
  · -- 5. Short intervals.
    set q₀ : ℝ := (|1 - G| + 1) / (1 + D) + (|D - G| + |F - G| + 1) / D + 1 with hq₀
    have hq₀pos : 0 < q₀ := by positivity
    have hsq₀ : 0 < Real.sqrt q₀ := Real.sqrt_pos.2 hq₀pos
    refine ⟨Real.pi / Real.sqrt q₀, by positivity, fun L hL hLle n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpiL : Real.pi / (Real.pi / Real.sqrt q₀) ≤ Real.pi / L :=
      div_le_div_of_nonneg_left Real.pi_pos.le hL hLle
    have hcancel : Real.pi / (Real.pi / Real.sqrt q₀) = Real.sqrt q₀ := by
      field_simp
    have hk : Real.sqrt q₀ ≤ neumannWavenumber L n := by
      unfold neumannWavenumber
      calc Real.sqrt q₀ = Real.pi / (Real.pi / Real.sqrt q₀) := hcancel.symm
        _ ≤ Real.pi / L := hpiL
        _ ≤ n * Real.pi / L := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (by positivity) hn1
    have hk2 := pow_le_pow_left₀ (Real.sqrt_nonneg q₀) hk 2
    rw [Real.sq_sqrt hq₀pos.le] at hk2
    exact not_isUnstableMode_of_sq_ge hD hk2
  · -- 6. The critical diffusion ratio.
    intro hGF hG1
    exact two_mul_sqrt_lt_iff_critical hD hGF hG1
  · -- 7. A nonempty band and long intervals.
    intro hGF hG1 hDc
    have h := (two_mul_sqrt_lt_iff_critical hD hGF hG1).2 hDc
    have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
    have hdet : 0 < (nondimJacobian F G).det := by rw [det_nondimJacobian]; linarith
    refine ⟨?_, ?_⟩
    · have hX : 0 < (D - G) ^ 2 - 4 * D * (F - G) := by
        have := bandDiscriminant_pos h
        rwa [bandDiscriminant_eq] at this
      have := Real.sqrt_pos.2 hX
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    · obtain ⟨L₀, hL₀, hL⟩ :=
        exists_isUnstableMode_neumannWavenumber one_pos hD htr hdet (turing_iff_general.1 h)
      refine ⟨L₀, hL₀, fun L hL₀L => ?_⟩
      obtain ⟨n, hn⟩ := hL L hL₀L
      refine ⟨n, ?_, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp only [neumannWavenumber, Nat.cast_zero, zero_mul, zero_div] at hn
        exact absurd hn (not_isUnstableMode_zero htr hdet 1 D)
      · exact hpos

end WantedExt.Biology.NondimensionalTuringWanted
