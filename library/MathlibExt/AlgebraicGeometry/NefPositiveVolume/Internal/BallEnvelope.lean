/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallTaylor
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingLocal

/-!
# The envelope of subsolutions on the unit ball

For a background form `X`, a logarithmic density `G` and boundary values `φ` on the closed unit ball
of `ℂⁿ`, the envelope of a local problem `P : BallProblem n` is the supremum of the functions `h`
which are continuous on the closed ball, smooth inside, at most `φ` on the sphere, and for which
`X + d dᶜ h` is nonnegative with `formDet (X + d dᶜ h) ≥ exp G` inside. On smaller balls
sufficiently small increments give a one-sided linear bound on first differences and a quadratic
upper bound on symmetric second differences (`BallProblem.envelope_regular`).

The bound on second differences is obtained by composing members of the family with automorphisms of
the ball and averaging. This is the method of E. Bedford and B. A. Taylor, *The Dirichlet problem
for a complex Monge–Ampère equation*, Invent. Math. 37 (1976).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set
open scoped ContDiff Topology

variable {n : ℕ}

-- The family of a local problem on the unit ball of `ℂⁿ`: the functions `h` which are continuous on
-- the closed ball, smooth at every point of the open ball, at most `φ` on the unit sphere, and for
-- which on the open ball `X + d dᶜ h` is nonnegative of type (1,1) with
-- `formDet (X + d dᶜ h) ≥ exp G`.
def LocalFamily (X : En n → TwoForm n) (G φ : En n → ℝ) : Set (En n → ℝ) :=
  {h | ContinuousOn h (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.ball (0 : En n) 1, ContDiffAt ℝ ∞ h z ∧
      (X z + ddcEuclid h z, G z) ∈ mongeAmpereSet n) ∧
    ∀ z ∈ Metric.sphere (0 : En n) 1, h z ≤ φ z}

-- A local problem on the closed unit ball of `ℂⁿ`. The data are a background form `X` of type
-- (1,1), a logarithmic density `G`, boundary values `φ`, a function `h₀` and a number `B`; the
-- first four are smooth near the closed ball. The function `h₀` is at most `φ` on the sphere, it
-- satisfies the Monge-Ampère lower bound on the open ball with `X` replaced by `X - stdForm n` and
-- `G` by `G + 1`, and `|h₀| ≤ B`. Every member of the family `LocalFamily X G φ` is at most `B`.
structure BallProblem (n : ℕ) where
  -- The background form.
  X : En n → TwoForm n
  -- The logarithm of the density.
  G : En n → ℝ
  -- The boundary values.
  φ : En n → ℝ
  -- A strict subsolution.
  h₀ : En n → ℝ
  -- A bound.
  B : ℝ
  X_smooth : ∀ z ∈ Metric.closedBall (0 : En n) 1, ContDiffAt ℝ ∞ X z
  X_type : ∀ z ∈ Metric.closedBall (0 : En n) 1, OneOne (X z)
  G_smooth : ∀ z ∈ Metric.closedBall (0 : En n) 1, ContDiffAt ℝ ∞ G z
  φ_smooth : ∀ z ∈ Metric.closedBall (0 : En n) 1, ContDiffAt ℝ ∞ φ z
  h₀_smooth : ∀ z ∈ Metric.closedBall (0 : En n) 1, ContDiffAt ℝ ∞ h₀ z
  h₀_le : ∀ z ∈ Metric.sphere (0 : En n) 1, h₀ z ≤ φ z
  h₀_sub : ∀ z ∈ Metric.ball (0 : En n) 1, (X z + ddcEuclid h₀ z - stdForm n, G z + 1)
    ∈ mongeAmpereSet n
  h₀_bd : ∀ z ∈ Metric.closedBall (0 : En n) 1, |h₀ z| ≤ B
  bdd : ∀ h ∈ LocalFamily X G φ, ∀ z ∈ Metric.closedBall (0 : En n) 1, h z ≤ B

namespace BallProblem

variable (P : BallProblem n)

-- The envelope of a local problem: the supremum at `z` of the members of its family.
def envelope (z : En n) : ℝ := sSup ((fun h : En n → ℝ ↦ h z) '' LocalFamily P.X P.G P.φ)

theorem B_nonneg : 0 ≤ P.B :=
  (abs_nonneg _).trans (P.h₀_bd 0 (Metric.mem_closedBall_self zero_le_one))

theorem h₀_mem : P.h₀ ∈ LocalFamily P.X P.G P.φ := by
  refine ⟨fun z hz ↦ (P.h₀_smooth z hz).continuousAt.continuousWithinAt, fun z hz ↦
    ⟨P.h₀_smooth z (Metric.ball_subset_closedBall hz), ?_⟩, P.h₀_le⟩
  have h1 := mongeAmpereSet_add_psd (P.h₀_sub z hz) stdForm_pos.psd
  rw [sub_add_cancel] at h1
  exact mongeAmpereSet_mono h1 (by linarith)

theorem le_envelope {h : En n → ℝ} (hh : h ∈ LocalFamily P.X P.G P.φ) {z : En n}
    (hz : z ∈ Metric.closedBall (0 : En n) 1) : h z ≤ P.envelope z :=
  le_csSup ⟨P.B, by rintro t ⟨g, hg, rfl⟩; exact P.bdd g hg z hz⟩ ⟨h, hh, rfl⟩

theorem envelope_le {z : En n} {b : ℝ} (hb : ∀ h ∈ LocalFamily P.X P.G P.φ, h z ≤ b) :
    P.envelope z ≤ b :=
  csSup_le ⟨_, _, P.h₀_mem, rfl⟩ (by rintro t ⟨g, hg, rfl⟩; exact hb g hg)

theorem abs_envelope_le {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    |P.envelope z| ≤ P.B := by
  rw [abs_le]
  exact ⟨(abs_le.mp (P.h₀_bd z hz)).1.trans (P.le_envelope P.h₀_mem hz),
    P.envelope_le fun h hh ↦ P.bdd h hh z hz⟩

-- The error functions which measure the change of the data under the automorphisms.
private def H1 (y : (En n × En n × En n) × En n) : ℝ := P.φ (moebiusShift y.1.1 y.2 y.1.2.1)

-- The pulled back form on a complex line.
private def H2 (y : (En n × En n × En n) × En n) : ℝ :=
  P.X (moebiusShift y.1.1 y.2 y.1.2.1) ![fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1 y.1.2.2,
    fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1 (I • y.1.2.2)]

-- The pulled back logarithmic density.
private def H3 (y : (En n × En n × En n) × En n) : ℝ :=
  P.G (moebiusShift y.1.1 y.2 y.1.2.1) +
    Real.log (Complex.normSq (realLinMat (fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1)).det)

section Estimates

variable {r₀ t₀ : ℝ} (hr₀ : 0 ≤ r₀) (ht₀ : 0 < t₀) (hrt : r₀ + t₀ < 1)

include ht₀ hrt in
private theorem adm_param {z₀ t : En n} (hz₀ : ‖z₀‖ ≤ r₀) (ht : ‖t‖ ≤ t₀) :
    ‖z₀‖ < 1 ∧ ‖z₀ + t‖ < 1 :=
  ⟨by linarith, (norm_add_le _ _).trans_lt (by linarith)⟩

private theorem moebiusShift_fderiv {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1)
    (hz : ‖z‖ ≤ 1) :
    fderiv ℝ (moebiusShift z₀ t) z = (fderiv ℂ (moebiusShift z₀ t) z).restrictScalars ℝ :=
  ((moebiusShift_holo hz₀ ht hz).differentiableAt (by simp)).fderiv_restrictScalars ℝ

private theorem moebiusShift_ball {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1)
    (hz : ‖z‖ < 1) :
    ‖moebiusShift z₀ t z‖ < 1 := moebius_ball ht (moebius_ball hz₀ hz)

private theorem moebiusShift_closedBall {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1)
    (hz : ‖z‖ ≤ 1) : ‖moebiusShift z₀ t z‖ ≤ 1 := moebius_closedBall ht (moebius_closedBall hz₀ hz)

private theorem moebiusShift_sphere {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1)
    (hz : ‖z‖ = 1) :
    ‖moebiusShift z₀ t z‖ = 1 := moebius_sphere ht (moebius_sphere hz₀ hz)

include ht₀ hrt in
private theorem exists_taylor :
    ∃ C, 0 ≤ C ∧ ∀ z₀ t : En n, ‖z₀‖ ≤ r₀ → ‖t‖ ≤ t₀ → ∀ z : En n, ‖z‖ ≤ 1 →
      (|P.H1 ((z₀, z, 0), t) - P.φ z| ≤ C * ‖t‖ ∧
        |P.H1 ((z₀, z, 0), t) + P.H1 ((z₀, z, 0), -t) - 2 * P.φ z| ≤ C * ‖t‖ ^ 2) ∧
      (∀ u, |P.H2 ((z₀, z, u), t) - P.X z ![u, I • u]| ≤ C * ‖t‖ * ‖u‖ ^ 2 ∧
        |P.H2 ((z₀, z, u), t) + P.H2 ((z₀, z, u), -t) - 2 * P.X z ![u, I • u]| ≤
          C * ‖t‖ ^ 2 * ‖u‖ ^ 2) ∧
      (|P.H3 ((z₀, z, 0), t) - P.G z| ≤ C * ‖t‖ ∧
        |P.H3 ((z₀, z, 0), t) + P.H3 ((z₀, z, 0), -t) - 2 * P.G z| ≤ C * ‖t‖ ^ 2) := by
  let K : Set (En n × En n × En n) := Metric.closedBall 0 r₀ ×ˢ
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKe : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀,
      ‖p.1‖ < 1 ∧ ‖p.1 + t‖ < 1 ∧ ‖p.2.1‖ ≤ 1 := fun p hp t ht ↦ by
    have h1 : ‖p.1‖ ≤ r₀ := by simpa using hp.1
    have h2 : ‖t‖ ≤ t₀ := by simpa using ht
    have h3 := adm_param ht₀ hrt h1 h2
    exact ⟨h3.1, h3.2, by simpa using hp.2.1⟩
  let re : (En n × En n × En n) × En n → (En n × En n) × En n := fun y ↦ ((y.1.1, y.2), y.1.2.1)
  have hre : ContDiff ℝ ∞ re := by fun_prop
  have s0 : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ ∞
      (fun y : (En n × En n × En n) × En n ↦ moebiusShift y.1.1 y.2 y.1.2.1) (p, t) :=
        fun p hp t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hKe p hp t ht
    exact ContDiffAt.comp (g := fun y : (En n × En n) × En n ↦ moebiusShift y.1.1 y.1.2 y.2)
      (f := re) (p, t) (moebiusShift_smooth h1 h2 h3) hre.contDiffAt
  have s1 : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ ∞
      (fun y : (En n × En n × En n) × En n ↦ fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1) (p, t) :=
    fun p hp t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hKe p hp t ht
      exact ContDiffAt.comp
        (g := fun y : (En n × En n) × En n ↦ fderiv ℝ (moebiusShift y.1.1 y.1.2) y.2) (f := re)
        (p, t) (moebiusShift_deriv_smooth h1 h2 h3) hre.contDiffAt
  have hin : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀,
      moebiusShift p.1 t p.2.1 ∈ Metric.closedBall (0 : En n) 1 := fun p hp t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hKe p hp t ht
    simpa using moebiusShift_closedBall h1 h2 h3
  have c1 : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ 2 P.H1 (p, t) :=
    fun p hp t ht ↦ (ContDiffAt.comp (g := P.φ)
      (f := fun y : (En n × En n × En n) × En n ↦ moebiusShift y.1.1 y.2 y.1.2.1) (p, t)
      (P.φ_smooth _ (hin p hp t ht)) (s0 p hp t ht)).of_le (by simp)
  have c2 : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ 2 P.H2 (p, t) :=
    fun p hp t ht ↦ by
      have e1 : ContDiffAt ℝ ∞ (fun y : (En n × En n × En n) × En n ↦
          P.X (moebiusShift y.1.1 y.2 y.1.2.1)) (p, t) := ContDiffAt.comp (g := P.X)
        (f := fun y : (En n × En n × En n) × En n ↦ moebiusShift y.1.1 y.2 y.1.2.1) (p, t)
        (P.X_smooth _ (hin p hp t ht)) (s0 p hp t ht)
      have e2 : ContDiffAt ℝ ∞ (fun y : (En n × En n × En n) × En n ↦
          fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1 y.1.2.2) (p, t) :=
        (s1 p hp t ht).clm_apply (by fun_prop)
      have e3 : ContDiffAt ℝ ∞ (fun y : (En n × En n × En n) × En n ↦
          fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1 (I • y.1.2.2)) (p, t) :=
        (s1 p hp t ht).clm_apply (((mulI n).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffAt)
      exact (contDiffAt_two_apply (m := ⊤) e1 e2 e3).of_le (by simp)
  have c3 : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ 2 P.H3 (p, t) :=
    fun p hp t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hKe p hp t ht
      have e1 : ContDiffAt ℝ ∞ (fun y : (En n × En n × En n) × En n ↦
          P.G (moebiusShift y.1.1 y.2 y.1.2.1)) (p, t) := ContDiffAt.comp (g := P.G)
        (f := fun y : (En n × En n × En n) × En n ↦ moebiusShift y.1.1 y.2 y.1.2.1) (p, t)
        (P.G_smooth _ (hin p hp t ht)) (s0 p hp t ht)
      have e2 := contDiffAt_realLinMat_det (m := ⊤) (s1 p hp t ht)
      have e3 : ContDiffAt ℝ ∞ (fun y : (En n × En n × En n) × En n ↦ Complex.normSq
          (realLinMat (fderiv ℝ (moebiusShift y.1.1 y.2) y.1.2.1)).det) (p, t) := by
        simp only [Complex.normSq_eq_norm_sq]
        exact e2.norm_sq ℂ
      have e4 : Complex.normSq (realLinMat (fderiv ℝ (moebiusShift p.1 t) p.2.1)).det ≠ 0 := by
        rw [moebiusShift_fderiv h1 h2 h3, realLinMat_restrict]
        exact (Complex.normSq_pos.mpr (moebiusShift_det h1 h2 h3)).ne'
      exact (e1.add (e3.log e4)).of_le (by simp)
  obtain ⟨C1, hC1, k1⟩ := exists_uniform_taylor hK ht₀.le c1
  obtain ⟨C2, hC2, k2⟩ := exists_uniform_taylor hK ht₀.le c2
  obtain ⟨C3, hC3, k3⟩ := exists_uniform_taylor hK ht₀.le c3
  have z1 : ∀ z₀ z u : En n, ‖z₀‖ ≤ r₀ → ‖z‖ ≤ 1 → P.H1 ((z₀, z, u), 0) = P.φ z := by
    intro z₀ z u h1 h2
    have := (moebiusShift_zero (by linarith : ‖z₀‖ < 1) h2).self_of_nhds
    simp only [H1]; rw [this]; rfl
  have zd : ∀ z₀ z : En n, ‖z₀‖ ≤ r₀ → ‖z‖ ≤ 1 →
      fderiv ℝ (moebiusShift z₀ 0) z = ContinuousLinearMap.id ℝ (En n) := by
    intro z₀ z h1 h2
    rw [(moebiusShift_zero (by linarith : ‖z₀‖ < 1) h2).fderiv_eq]
    exact fderiv_id
  have z2 : ∀ z₀ z u : En n, ‖z₀‖ ≤ r₀ → ‖z‖ ≤ 1 → P.H2 ((z₀, z, u), 0) = P.X z ![u, I • u] := by
    intro z₀ z u h1 h2
    have := (moebiusShift_zero (by linarith : ‖z₀‖ < 1) h2).self_of_nhds
    simp only [H2]; rw [this, zd z₀ z h1 h2]; rfl
  have z3 : ∀ z₀ z u : En n, ‖z₀‖ ≤ r₀ → ‖z‖ ≤ 1 → P.H3 ((z₀, z, u), 0) = P.G z := by
    intro z₀ z u h1 h2
    have := (moebiusShift_zero (by linarith : ‖z₀‖ < 1) h2).self_of_nhds
    have e : realLinMat (ContinuousLinearMap.id ℝ (En n)) = 1 := linMat_id
    simp only [H3]; rw [this, zd z₀ z h1 h2, e]; simp
  have hscale : ∀ z₀ t z u : En n, ∀ c : ℝ,
      P.H2 ((z₀, z, c • u), t) = c ^ 2 * P.H2 ((z₀, z, u), t) := by
    intro z₀ t z u c
    simp only [H2]
    rw [smul_comm I c u, map_smul, map_smul, ContinuousAlternatingMap.vecCons_smul,
      two_smul_right, smul_eq_mul]; ring
  have hscaleX : ∀ z u : En n, ∀ c : ℝ,
      P.X z ![c • u, I • (c • u)] = c ^ 2 * P.X z ![u, I • u] := by
    intro z u c
    rw [smul_comm I c u, ContinuousAlternatingMap.vecCons_smul, two_smul_right, smul_eq_mul]; ring
  refine ⟨C1 + C2 + C3, by positivity, fun z₀ t hz₀ ht z hz ↦ ⟨?_, fun u ↦ ?_, ?_⟩⟩
  · have hp : (z₀, z, (0 : En n)) ∈ K := ⟨by simpa using hz₀, by simpa using hz, by simp⟩
    obtain ⟨a1, a2⟩ := k1 _ hp t (by simpa using ht)
    rw [z1 z₀ z 0 hz₀ hz] at a1 a2
    refine ⟨a1.trans ?_, a2.trans ?_⟩ <;> gcongr <;> linarith
  · by_cases hu : u = 0
    · subst hu
      simp [H2, ContinuousAlternatingMap.map_coord_zero (m := ![(0 : En n), 0]) _ 0 rfl]
    · have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set v := ‖u‖⁻¹ • u with hv
      have huv : u = ‖u‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      have hv1 : ‖v‖ ≤ 1 := by
        rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
      have hp : (z₀, z, v) ∈ K := ⟨by simpa using hz₀, by simpa using hz, by simpa using hv1⟩
      obtain ⟨a1, a2⟩ := k2 _ hp t (by simpa using ht)
      rw [z2 z₀ z v hz₀ hz] at a1 a2
      have s1 := hscale z₀ t z v ‖u‖
      have s2 := hscale z₀ (-t) z v ‖u‖
      have s3 := hscaleX z v ‖u‖
      rw [← huv] at s1 s2 s3
      have e1 : P.H2 ((z₀, z, u), t) - P.X z ![u, I • u] =
          ‖u‖ ^ 2 * (P.H2 ((z₀, z, v), t) - P.X z ![v, I • v]) := by
        rw [s1, s3]; ring
      have e2 : P.H2 ((z₀, z, u), t) + P.H2 ((z₀, z, u), -t) - 2 * P.X z ![u, I • u] =
          ‖u‖ ^ 2 * (P.H2 ((z₀, z, v), t) + P.H2 ((z₀, z, v), -t) - 2 * P.X z ![v, I • v]) := by
        rw [s1, s2, s3]; ring
      have hu2 : 0 ≤ ‖u‖ ^ 2 := by positivity
      constructor
      · rw [e1, abs_mul, abs_of_nonneg hu2, mul_comm]
        refine mul_le_mul_of_nonneg_right (a1.trans ?_) hu2
        gcongr; linarith
      · rw [e2, abs_mul, abs_of_nonneg hu2, mul_comm]
        refine mul_le_mul_of_nonneg_right (a2.trans ?_) hu2
        gcongr; linarith
  · have hp : (z₀, z, (0 : En n)) ∈ K := ⟨by simpa using hz₀, by simpa using hz, by simp⟩
    obtain ⟨a1, a2⟩ := k3 _ hp t (by simpa using ht)
    rw [z3 z₀ z 0 hz₀ hz] at a1 a2
    refine ⟨a1.trans ?_, a2.trans ?_⟩ <;> gcongr <;> linarith

end Estimates

private theorem competitor {z₀ s t : En n} (hz₀ : ‖z₀‖ < 1) (hs : ‖z₀ + s‖ < 1) (ht : ‖z₀ + t‖ < 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (e1 : ∀ z : En n, ‖z‖ ≤ 1 → P.H1 ((z₀, z, 0), s) + P.H1 ((z₀, z, 0), t) - 2 * P.φ z ≤ 2 * σ)
    (e2 : ∀ z : En n, ‖z‖ ≤ 1 → ∀ u,
      P.H2 ((z₀, z, u), s) + P.H2 ((z₀, z, u), t) - 2 * P.X z ![u, I • u] ≤ 2 * σ * ‖u‖ ^ 2)
    (e3 : ∀ z : En n, ‖z‖ ≤ 1 → -(2 * σ) ≤ P.H3 ((z₀, z, 0), s) + P.H3 ((z₀, z, 0), t) - 2 * P.G z)
    {h₁ h₂ : En n → ℝ} (h1 : h₁ ∈ LocalFamily P.X P.G P.φ) (h2 : h₂ ∈ LocalFamily P.X P.G P.φ) :
    (fun z ↦ (1 - σ) / 2 * h₁ (moebiusShift z₀ s z) +
        (1 - σ) / 2 * h₂ (moebiusShift z₀ t z) + σ * P.h₀ z - σ) ∈ LocalFamily P.X P.G P.φ := by
  have hσ' : 0 ≤ (1 - σ) / 2 := by linarith
  have cont : ∀ {q : En n}, ‖z₀ + q‖ < 1 → ∀ {f : En n → ℝ},
      ContinuousOn f (Metric.closedBall 0 1) →
      ContinuousOn (fun z ↦ f (moebiusShift z₀ q z)) (Metric.closedBall 0 1) := by
    intro q hq f hf
    refine hf.comp (fun z hz ↦ ?_) fun z hz ↦ ?_
    · exact (moebiusShift_holo hz₀ hq (by simpa using hz)).continuousAt.continuousWithinAt
    · simpa using moebiusShift_closedBall hz₀ hq (by simpa using hz)
  refine ⟨?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((continuousOn_const.mul (cont hs h1.1)).add (continuousOn_const.mul (cont ht h2.1))).add
      (continuousOn_const.mul P.h₀_mem.1)).sub continuousOn_const
  · have hz1 : ‖z‖ < 1 := by simpa using hz
    have key : ∀ {q : En n}, ‖z₀ + q‖ < 1 → ∀ {f : En n → ℝ}, f ∈ LocalFamily P.X P.G P.φ →
        ContDiffAt ℝ ∞ (fun z ↦ f (moebiusShift z₀ q z)) z ∧
        (pull (fderiv ℂ (moebiusShift z₀ q) z) (P.X (moebiusShift z₀ q z)) +
          ddcEuclid (fun z ↦ f (moebiusShift z₀ q z)) z,
          P.H3 ((z₀, z, 0), q)) ∈ mongeAmpereSet n ∧
        ∀ u, pull (fderiv ℂ (moebiusShift z₀ q) z) (P.X (moebiusShift z₀ q z)) ![u, I • u] =
          P.H2 ((z₀, z, u), q) := by
      intro q hq f hf
      have hw : moebiusShift z₀ q z ∈ Metric.ball (0 : En n) 1 :=
        by simpa using moebiusShift_ball hz₀ hq hz1
      obtain ⟨f1, f2⟩ := hf.2.1 _ hw
      have hol := moebiusShift_holo hz₀ hq hz1.le
      have hfd := moebiusShift_fderiv hz₀ hq hz1.le
      refine ⟨ContDiffAt.comp (g := f) (f := moebiusShift z₀ q) z f1 (hol.restrict_scalars ℝ), ?_,
        fun u ↦ ?_⟩
      · have h3 := mongeAmpereSet_pull (moebiusShift_det hz₀ hq hz1.le) f2
        rw [pull_add, ← ddcEuclid_comp hol f1] at h3
        simp only [H3]
        rw [hfd, realLinMat_restrict]
        exact h3
      · rw [pull_apply]
        simp only [H2]
        rw [hfd]; rfl
    obtain ⟨a1, a2, a3⟩ := key hs h1
    obtain ⟨b1, b2, b3⟩ := key ht h2
    have c0 := P.h₀_smooth z (Metric.ball_subset_closedBall hz)
    set a : En n → ℝ := fun z ↦ h₁ (moebiusShift z₀ s z) with ha
    set b : En n → ℝ := fun z ↦ h₂ (moebiusShift z₀ t z) with hb
    have hsm : ContDiffAt ℝ ∞ (fun z ↦ (1 - σ) / 2 * a z + (1 - σ) / 2 * b z + σ * P.h₀ z - σ) z :=
      (((contDiffAt_const.mul a1).add (contDiffAt_const.mul b1)).add
        (contDiffAt_const.mul c0)).sub contDiffAt_const
    refine ⟨hsm, ?_⟩
    have a1' : ContDiffAt ℝ 2 a z := a1.of_le (by simp)
    have b1' : ContDiffAt ℝ 2 b z := b1.of_le (by simp)
    have c0' : ContDiffAt ℝ 2 P.h₀ z := c0.of_le (by simp)
    have hdd : ddcEuclid (fun z ↦ (1 - σ) / 2 * a z + (1 - σ) / 2 * b z + σ * P.h₀ z - σ) z =
        ((1 - σ) / 2) • ddcEuclid a z + ((1 - σ) / 2) • ddcEuclid b z + σ • ddcEuclid P.h₀ z := by
      have d1 : ContDiffAt ℝ 2 (((1 - σ) / 2) • a) z := contDiffAt_const.smul a1'
      have secondDeriv : ContDiffAt ℝ 2 (((1 - σ) / 2) • b) z := contDiffAt_const.smul b1'
      have d3 : ContDiffAt ℝ 2 (σ • P.h₀) z := contDiffAt_const.smul c0'
      have d4 : (fun z ↦ (1 - σ) / 2 * a z + (1 - σ) / 2 * b z + σ * P.h₀ z - σ) =
          fun z ↦ (((1 - σ) / 2) • a + ((1 - σ) / 2) • b + σ • P.h₀) z - σ := by
        funext z; simp
      have d5 : ContDiffAt ℝ 2 (((1 - σ) / 2) • a + ((1 - σ) / 2) • b) z := d1.add secondDeriv
      have d6 : ContDiffAt ℝ 2 (((1 - σ) / 2) • a + ((1 - σ) / 2) • b + σ • P.h₀) z := d5.add d3
      rw [d4, ddcEuclid_sub_const d6, ddcEuclid_add d5 d3, ddcEuclid_add d1 secondDeriv,
        ddcEuclid_const_smul _ a1', ddcEuclid_const_smul _ b1', ddcEuclid_const_smul _ c0']
    have k1 := convex_mongeAmpereSet a2 b2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have k2 := convex_mongeAmpereSet k1 (P.h₀_sub z hz) (by linarith : 0 ≤ 1 - σ) hσ0 (by ring)
    have hzc : z ∈ Metric.closedBall (0 : En n) 1 := Metric.ball_subset_closedBall hz
    have t1 := (P.X_type _ (by simpa using moebiusShift_closedBall hz₀ hs hz1.le)).pull
      (fderiv ℂ (moebiusShift z₀ s) z)
    have t2 := (P.X_type _ (by simpa using moebiusShift_closedBall hz₀ ht hz1.le)).pull
      (fderiv ℂ (moebiusShift z₀ t) z)
    set Xs := pull (fderiv ℂ (moebiusShift z₀ s) z) (P.X (moebiusShift z₀ s z)) with hXs
    set Xt := pull (fderiv ℂ (moebiusShift z₀ t) z) (P.X (moebiusShift z₀ t z)) with hXt
    have hpsd : Psd ((1 - σ) • (P.X z - (1 / 2 : ℝ) • Xs - (1 / 2 : ℝ) • Xt) + σ • stdForm n) := by
      refine ⟨((((P.X_type z hzc).sub (t1.smul _)).sub (t2.smul _)).smul _).add
        (stdForm_oneOne.smul _), fun u ↦ ?_⟩
      have q1 : ((1 - σ) • (P.X z - (1 / 2 : ℝ) • Xs - (1 / 2 : ℝ) • Xt) + σ • stdForm n)
          ![u, I • u] = (1 - σ) * (P.X z ![u, I • u] - 1 / 2 * Xs ![u, I • u] -
            1 / 2 * Xt ![u, I • u]) + σ * stdForm n ![u, I • u] := rfl
      rw [q1, a3, b3, stdForm_quad]
      have q2 := e2 z hz1.le u
      have q3 : -(σ * ‖u‖ ^ 2) ≤ P.X z ![u, I • u] - 1 / 2 * P.H2 ((z₀, z, u), s) -
          1 / 2 * P.H2 ((z₀, z, u), t) := by linarith
      have q4 := mul_le_mul_of_nonneg_left q3 (by linarith : 0 ≤ 1 - σ)
      have q5 : 0 ≤ σ * (σ * ‖u‖ ^ 2) := by positivity
      linarith
    have k3 := mongeAmpereSet_add_psd k2 hpsd
    refine mongeAmpereSet_mono (s := (1 - σ) * (1 / 2 * P.H3 ((z₀, z, 0), s) +
      1 / 2 * P.H3 ((z₀, z, 0), t)) + σ * (P.G z + 1)) ?_ ?_
    · rw [hdd]
      convert k3 using 1
      refine Prod.ext ?_ rfl
      change _ =
        (1 - σ) • ((1 / 2 : ℝ) • (Xs + ddcEuclid a z) + (1 / 2 : ℝ) • (Xt + ddcEuclid b z)) +
        σ • (P.X z + ddcEuclid P.h₀ z - stdForm n) +
        ((1 - σ) • (P.X z - (1 / 2 : ℝ) • Xs - (1 / 2 : ℝ) • Xt) + σ • stdForm n)
      module
    · have q1 := e3 z hz1.le
      have q2 : P.G z - σ ≤ 1 / 2 * P.H3 ((z₀, z, 0), s) + 1 / 2 * P.H3 ((z₀, z, 0), t) := by
        linarith
      have q3 := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 1 - σ)
      nlinarith [mul_nonneg hσ0 hσ0]
  · have hz1 : ‖z‖ = 1 := by simpa using hz
    have b1 := h1.2.2 (moebiusShift z₀ s z) (by simpa using moebiusShift_sphere hz₀ hs hz1)
    have b2 := h2.2.2 (moebiusShift z₀ t z) (by simpa using moebiusShift_sphere hz₀ ht hz1)
    have b3 := P.h₀_le z hz
    have b4 := e1 z hz1.le
    simp only [H1] at b4
    have b5 : h₁ (moebiusShift z₀ s z) + h₂ (moebiusShift z₀ t z) ≤ 2 * P.φ z + 2 * σ := by linarith
    have b6 := mul_le_mul_of_nonneg_left b5 hσ'
    have b7 := mul_le_mul_of_nonneg_left b3 hσ0
    simp only
    nlinarith [mul_nonneg hσ0 hσ0]

theorem envelope_regular {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) : ∃ C t₁, 0 ≤ C ∧ 0 < t₁ ∧
    r₀ + t₁ < 1 ∧ ∀ z₀ t : En n, ‖z₀‖ ≤ r₀ → ‖t‖ ≤ t₁ →
      P.envelope (z₀ + t) ≤ P.envelope z₀ + C * ‖t‖ ∧
      P.envelope (z₀ + t) + P.envelope (z₀ - t) ≤ 2 * P.envelope z₀ + C * ‖t‖ ^ 2 := by
  have ht₀ : 0 < (1 - r₀) / 2 := by linarith
  have hrt : r₀ + (1 - r₀) / 2 < 1 := by linarith
  obtain ⟨C, hC, hT⟩ := P.exists_taylor ht₀ hrt
  set t₁ := min ((1 - r₀) / 2) (1 / (C + 1)) with ht₁
  have h1 : t₁ ≤ (1 - r₀) / 2 := min_le_left _ _
  have h2 : t₁ ≤ 1 / (C + 1) := min_le_right _ _
  have h3 : 0 < t₁ := by positivity
  have hB := P.B_nonneg
  refine ⟨2 * C * (1 + 2 * P.B), t₁, by positivity, h3, by linarith, fun z₀ t hz₀ ht ↦ ?_⟩
  have ht' : ‖t‖ ≤ (1 - r₀) / 2 := ht.trans h1
  have ht'' : ‖-t‖ ≤ (1 - r₀) / 2 := by rwa [norm_neg]
  obtain ⟨p1, p2⟩ := adm_param ht₀ hrt hz₀ ht'
  obtain ⟨-, p3⟩ := adm_param ht₀ hrt hz₀ ht''
  have hz₀c : z₀ ∈ Metric.closedBall (0 : En n) 1 := by simpa using p1.le
  have hC1 : C * ‖t‖ ≤ 1 := by
    have h4 : (C + 1) * ‖t‖ ≤ 1 := by
      calc (C + 1) * ‖t‖ ≤ (C + 1) * (1 / (C + 1)) :=
            mul_le_mul_of_nonneg_left (ht.trans h2) (by positivity)
        _ = 1 := by field_simp
    nlinarith [norm_nonneg t]
  have ht1 : ‖t‖ ≤ 1 := by
    have : (1 - r₀) / 2 ≤ 1 := by linarith
    exact ht'.trans this
  have hC2 : C * ‖t‖ ^ 2 ≤ 1 := by
    calc C * ‖t‖ ^ 2 = (C * ‖t‖) * ‖t‖ := by ring
      _ ≤ 1 * 1 := mul_le_mul hC1 ht1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb0 := abs_le.mp (P.h₀_bd z₀ hz₀c)
  constructor
  · set σ := C * ‖t‖ with hσ
    have hσ0 : 0 ≤ σ := by positivity
    refine P.envelope_le fun h hh ↦ ?_
    have hc := P.competitor p1 p2 p2 hσ0 hC1
      (fun z hz ↦ by have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).1.1)).2; linarith)
      (fun z hz u ↦ by have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).2.1 u).1).2; linarith)
      (fun z hz ↦ by have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).2.2.1)).1; linarith) hh hh
    have h4 := P.le_envelope hc hz₀c
    simp only [moebiusShift_base p1] at h4
    have h5 := P.bdd h hh (z₀ + t) (by simpa using p2.le)
    have h6 : σ * h (z₀ + t) ≤ σ * P.B := mul_le_mul_of_nonneg_left h5 hσ0
    have h7 : σ * (-P.B) ≤ σ * P.h₀ z₀ := mul_le_mul_of_nonneg_left hb0.1 hσ0
    have h8 : 2 * C * (1 + 2 * P.B) * ‖t‖ = 2 * (σ * (1 + 2 * P.B)) := by rw [hσ]; ring
    have h9 : 0 ≤ σ * (1 + 2 * P.B) := by positivity
    rw [h8]
    nlinarith
  · set σ := C * ‖t‖ ^ 2 with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have key : ∀ h₁ ∈ LocalFamily P.X P.G P.φ, ∀ h₂ ∈ LocalFamily P.X P.G P.φ,
        h₁ (z₀ + t) + h₂ (z₀ - t) ≤ 2 * P.envelope z₀ + 2 * C * (1 + 2 * P.B) * ‖t‖ ^ 2 := by
      intro h₁ hh₁ h₂ hh₂
      have hc := P.competitor p1 p2 p3 hσ0 hC2
        (fun z hz ↦ by have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).1.2)).2; linarith)
        (fun z hz u ↦ by
          have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).2.1 u).2).2
          have h0 : 0 ≤ σ * ‖u‖ ^ 2 := by positivity
          linarith)
        (fun z hz ↦ by have := (abs_le.mp ((hT z₀ t hz₀ ht' z hz).2.2.2)).1; linarith) hh₁ hh₂
      have h4 := P.le_envelope hc hz₀c
      simp only [moebiusShift_base p1] at h4
      rw [← sub_eq_add_neg] at h4 p3
      have h5 := P.bdd h₁ hh₁ (z₀ + t) (by simpa using p2.le)
      have h5' := P.bdd h₂ hh₂ (z₀ - t) (by simpa using p3.le)
      have h6 : σ * h₁ (z₀ + t) ≤ σ * P.B := mul_le_mul_of_nonneg_left h5 hσ0
      have h6' : σ * h₂ (z₀ - t) ≤ σ * P.B := mul_le_mul_of_nonneg_left h5' hσ0
      have h7 : σ * (-P.B) ≤ σ * P.h₀ z₀ := mul_le_mul_of_nonneg_left hb0.1 hσ0
      have h8 : 2 * C * (1 + 2 * P.B) * ‖t‖ ^ 2 = 2 * (σ * (1 + 2 * P.B)) := by rw [hσ]; ring
      rw [h8]
      nlinarith
    have k1 : ∀ h₂ ∈ LocalFamily P.X P.G P.φ, P.envelope (z₀ + t) ≤
        2 * P.envelope z₀ + 2 * C * (1 + 2 * P.B) * ‖t‖ ^ 2 - h₂ (z₀ - t) := fun h₂ hh₂ ↦
      P.envelope_le fun h₁ hh₁ ↦ by linarith [key h₁ hh₁ h₂ hh₂]
    have k2 : P.envelope (z₀ - t) ≤
        2 * P.envelope z₀ + 2 * C * (1 + 2 * P.B) * ‖t‖ ^ 2 - P.envelope (z₀ + t) :=
      P.envelope_le fun h₂ hh₂ ↦ by linarith [k1 h₂ hh₂]
    linarith

end BallProblem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
