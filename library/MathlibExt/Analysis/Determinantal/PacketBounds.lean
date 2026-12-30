/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Determinantal.LineSlices
public import MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-!
# Localized projections of a trilinear multiplier

At a fixed dyadic scale and time interval, tiles with the same frequency index in coordinate `i`
project to the same packet in that coordinate.
-/

open MeasureTheory Set
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Determinantal

open HarmonicAnalysis.DyadicMaximal

noncomputable section

@[expose] public section

/-- Three frequency indices at one dyadic scale. -/
structure Band where
  j : ℤ
  k : Fin 3 → ℤ
  deriving DecidableEq

/-- A frequency triple over a single dyadic time interval. -/
structure Tile where
  b : Band
  n : ℤ
  deriving DecidableEq

/-- A time interval together with one frequency index. -/
structure PacketIndex where
  j : ℤ
  n : ℤ
  k : ℤ
  deriving DecidableEq

/-- Forget the other two frequencies. -/
def Tile.proj (i : Fin 3) (z : Tile) : PacketIndex := ⟨z.b.j, z.n, z.b.k i⟩

/-- Time length at frequency scale `2^j`. -/
def width (j : ℤ) : ℝ := (2 ^ j : ℝ)⁻¹

/-- Midpoint of a dyadic time interval. -/
def center (j n : ℤ) : ℝ := (n + 1 / 2 : ℝ) * width j

/-- Frequency center of a packet. -/
def PacketIndex.freq (P : PacketIndex) : ℝ := P.k * (2 ^ P.j : ℝ)

/-- For each packet `P`, the Schwartz function `W P` is bounded in norm by
`K / √(width P.j) / (1 + d) ^ N`, where `d` is the distance to its time center in units of
its width. Its Fourier transform vanishes at distances greater than `2 ^ P.j` from `P.freq`. -/
def Adapted (N : ℕ) (K : ℝ) (W : PacketIndex → 𝓢(ℝ, ℂ)) : Prop :=
  ∀ P, (∀ x, ‖W P x‖ ≤ K / Real.sqrt (width P.j) /
    (1 + |x - center P.j P.n| / width P.j) ^ N) ∧
    ∀ ξ : ℝ, 2 ^ P.j < |ξ - P.freq| → 𝓕 (W P) ξ = 0

/-- The integral of `f` times the complex conjugate of the Schwartz packet `w`. -/
def pair (f : ℝ → ℂ) (w : 𝓢(ℝ, ℂ)) : ℂ := ∫ x, f x * conj (w x)

/-- Nonnegative packet coefficients. -/
def coeff (f : ℝ → ℂ) (W : PacketIndex → 𝓢(ℝ, ℂ)) (P : PacketIndex) : ℝ := ‖pair f (W P)‖

/-- Sum over tiles of the product of the three projected coefficients divided by the square root
of the time interval length. -/
def mass (a : Fin 3 → PacketIndex → ℝ) (T : Finset Tile) : ℝ :=
  ∑ z ∈ T, (∏ i, a i (z.proj i)) / Real.sqrt (width z.b.j)

/-- Contribution of a single triple to a smooth frequency decomposition. -/
def bandForm (χ ψ : 𝓢(ℝ, ℂ)) (δ : ℝ) (F : Fin 3 → 𝓢(ℝ, ℂ)) (b : Band) : ℂ :=
  ∫ w : ℝ × ℝ, spectrum (F 0) (F 1) (F 2) w * ψ ((δ * w.2 - w.1) * width b.j) *
    ∏ i : Fin 3, χ (![w.1, w.2, -(w.1 + w.2)] i * width b.j - b.k i)

end

private def project (χ f : 𝓢(ℝ, ℂ)) (j k : ℤ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : ℝ => χ (ξ * width j - k)) f

private theorem project_fourier (χ f : 𝓢(ℝ, ℂ)) (j k : ℤ) (ξ : ℝ) :
    𝓕 (project χ f j k) ξ = χ (ξ * width j - k) * 𝓕 f ξ := by
  have ht : Function.HasTemperateGrowth (fun η : ℝ => χ (η * width j - k)) :=
    χ.hasTemperateGrowth.comp ((Function.HasTemperateGrowth.id'.mul
      (Function.HasTemperateGrowth.const (width j))).sub
        (Function.HasTemperateGrowth.const (k : ℝ)))
  rw [project, SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

private theorem bandForm_eq (χ ψ : 𝓢(ℝ, ℂ)) (δ : ℝ) (F : Fin 3 → 𝓢(ℝ, ℂ)) (b : Band) :
    bandForm χ ψ δ F b = ∫ v : ℝ, 𝓕 ψ v * ∫ x : ℝ,
      project χ (F 0) b.j (b.k 0) (x - v * width b.j) *
      project χ (F 1) b.j (b.k 1) (x + δ * v * width b.j) * project χ (F 2) b.j (b.k 2) x := by
  let G (i) := project χ (F i) b.j (b.k i)
  let S := spectrum (G 0) (G 1) (G 2)
  let a (w : ℝ × ℝ) := (δ * w.2 - w.1) * width b.j
  let e (v : ℝ) (w : ℝ × ℝ) := Complex.exp ((2 * Real.pi * (a w * v) : ℝ) * Complex.I)
  let f (v : ℝ) (w : ℝ × ℝ) := 𝓕 ψ v * S w * e v w
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((𝓕 ψ).integrable.mul_prod (integrable_spectrum (G 0) (G 1) (G 2))).mul_bdd
      (g := Function.uncurry e) (c := 1) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry e a; fun_prop
    · exact Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have hψ (w) : (∫ v, e v w * 𝓕 ψ v) = ψ (a w) := by
    have hi' : 𝓕⁻ (𝓕 ψ : 𝓢(ℝ, ℂ)) = ψ := FourierTransform.fourierInv_fourier_eq ψ
    have he := congrArg (fun g : 𝓢(ℝ, ℂ) => g (a w)) hi'
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', RCLike.inner_apply, conj_trivial,
      smul_eq_mul, e] using he
  calc
    _ = ∫ w : ℝ × ℝ, ∫ v : ℝ, f v w := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun w => ?_
      dsimp only [bandForm]
      have he (v : ℝ) : f v w = S w * (e v w * 𝓕 ψ v) := by unfold f; ring
      simp_rw [he]
      rw [integral_const_mul, hψ, Fin.prod_univ_three]
      unfold S G spectrum a
      simp only [project_fourier]
      change _ * (χ (w.1 * width b.j - b.k 0) * χ (w.2 * width b.j - b.k 1) *
        χ (-(w.1 + w.2) * width b.j - b.k 2)) = _
      ring
    _ = ∫ v, ∫ w, f v w := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      dsimp only
      rw [show (∫ x : ℝ, G 0 (x - v * width b.j) * G 1 (x + δ * v * width b.j) * G 2 x) =
        ∫ w, S w * e v w from ?_, ← integral_const_mul]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun w => by unfold f; ring)
      simp_rw [sub_eq_add_neg]
      rw [integral_translate_triple]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      unfold e a S
      ring_nf

private def Dominates (N : ℕ) (χ f : 𝓢(ℝ, ℂ)) (W : PacketIndex → 𝓢(ℝ, ℂ)) : Prop :=
  ∀ (P : PacketIndex) (x : ℝ), Real.sqrt (width P.j) * ‖project χ f P.j P.k x‖ ≤
    coeff f W P * (1 + |x - center P.j P.n| / width P.j) ^ N

private theorem almost_peak (N : ℕ) (f : 𝓢(ℝ, ℂ)) (P : PacketIndex) :
    ∃ z : ℝ, ∀ x : ℝ, ‖f x‖ / (1 + |x - center P.j P.n| / width P.j) ^ N ≤
      2 * (‖f z‖ / (1 + |z - center P.j P.n| / width P.j) ^ N) := by
  let F (x : ℝ) := ‖f x‖ / (1 + |x - center P.j P.n| / width P.j) ^ N
  have hw : 0 < width P.j := by unfold width; positivity
  have hF : BddAbove (Set.range F) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 f, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
      (div_nonneg (abs_nonneg _) hw.le)))).trans (f.norm_le_seminorm ℝ _)
  by_cases he : 0 < ⨆ x, F x
  · obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (half_lt_self he)
    exact ⟨z, fun x => (le_ciSup hF x).trans (by linarith)⟩
  refine ⟨0, fun x => (le_ciSup hF x).trans ((not_lt.mp he).trans ?_)⟩
  positivity

private def oscillation (t : ℝ) := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private theorem packet (χ : 𝓢(ℝ, ℂ)) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) (P : PacketIndex)
    (z : ℝ) {r : ℝ} (hr : 0 ≤ r) : ∃ W : 𝓢(ℝ, ℂ),
    (∀ ξ : ℝ, 2 ^ P.j < |ξ - P.freq| → 𝓕 W ξ = 0) ∧
    (∀ f : 𝓢(ℝ, ℂ), pair f W = (r : ℂ) * project χ f P.j P.k z) ∧
    ∀ x : ℝ, ‖W x‖ = r * (width P.j)⁻¹ * ‖𝓕 χ ((x - z) / width P.j)‖ := by
  let w := width P.j
  have hw : 0 < w := by unfold w width; positivity
  let m (ξ : ℝ) := (r : ℂ) * conj (oscillation (z * ξ) * χ (ξ * w - P.k))
  have hs (ξ : ℝ) (hξ : 2 ^ P.j < |ξ - P.freq|) : m ξ = 0 := by
    have he : ξ * w - P.k = (ξ - P.freq) / (2 ^ P.j : ℝ) := by
      unfold w width PacketIndex.freq; field_simp
    have ht : 1 < |ξ * w - P.k| := by
      rw [he, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ P.j),
        lt_div_iff₀ (by positivity), one_mul]
      exact hξ
    simp [m, hχ _ ht]
  have hc : HasCompactSupport m := by
    refine HasCompactSupport.intro (isCompact_Icc (a := P.freq - 2 ^ P.j)
      (b := P.freq + 2 ^ P.j)) ?_
    intro ξ hξ
    exact hs ξ (lt_of_not_ge (fun hle => hξ (by rw [abs_le] at hle; constructor <;> linarith)))
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) m := by
    have h₁ := χ.smooth ⊤
    have h₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : ℂ => conj y) := Complex.conjCLE.contDiff
    have h₃ : ContDiff ℝ (↑(⊤ : ℕ∞)) Complex.ofReal := Complex.ofRealCLM.contDiff
    unfold m oscillation; fun_prop
  let M := hc.toSchwartzMap hd
  refine ⟨𝓕⁻ M, ?_, ?_, ?_⟩
  · rw [FourierInvPair.fourier_fourierInv_eq]
    exact hs
  · intro f
    have hp := (SchwartzMap.integral_inner_fourier_fourier (𝓕⁻ M) f).symm
    rw [FourierInvPair.fourier_fourierInv_eq] at hp
    simp only [RCLike.inner_apply] at hp
    have hi : 𝓕⁻ (𝓕 (project χ f P.j P.k) : 𝓢(ℝ, ℂ)) = project χ f P.j P.k :=
      FourierTransform.fourierInv_fourier_eq _
    unfold pair
    rw [hp]
    conv_rhs => rw [← hi, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change 𝓕 f ξ * conj (m ξ) = _
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, project_fourier, m, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply, oscillation, w]
    ring
  · intro x
    let g (t : ℝ) := oscillation (-((x - z) / w) * t) * χ t
    have hi : (∫ t, g t) = 𝓕 χ ((x - z) / w) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, g, oscillation]; ring_nf
    have hwave : conj (𝓕⁻ M x) = (r : ℂ) * oscillation (-((x - z) / w) * P.k) *
        ∫ ξ, g (ξ * w - P.k) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      change conj (oscillation (x * ξ) * m ξ) = _
      have he (s t : ℝ) : oscillation s * oscillation t = oscillation (s + t) := by
        unfold oscillation; rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hn (s : ℝ) : conj (oscillation s) = oscillation (-s) := by
        unfold oscillation
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
          mul_neg, Complex.ofReal_neg, neg_mul]
      simp only [map_mul, m, g, hn, Complex.conj_ofReal, starRingEnd_self_apply, neg_neg]
      have he' (s t : ℝ) : oscillation t * oscillation (s - t) = oscillation s := by
        rw [he, show t + (s - t) = s by ring]
      rw [show (-((x - z) / w) * (ξ * w - P.k)) =
        -(x * ξ) + z * ξ - (-((x - z) / w) * P.k) by field_simp; ring]
      rw [mul_assoc (r : ℂ), ← mul_assoc (oscillation (-((x - z) / w) * P.k)), he', ← he]
      ring
    rw [← RCLike.norm_conj, hwave, Measure.integral_comp_mul_right
      (fun ξ : ℝ => g (ξ - P.k)) w, integral_sub_right_eq_self, hi, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_smul, Real.norm_eq_abs,
      abs_abs, abs_of_pos (inv_pos.mpr hw)]
    simp only [oscillation, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc, w]

private theorem freeze (N : ℕ) (χ : 𝓢(ℝ, ℂ)) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ f : 𝓢(ℝ, ℂ), ∃ W, Adapted N K W ∧ Dominates N χ f W := by
  let B := (2 : ℝ) ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℝ ℝ ℂ) (𝓕 χ)
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨2 * C, by linarith, fun f => ?_⟩
  choose z hz using fun P : PacketIndex => almost_peak N (project χ f P.j P.k) P
  let R (P : PacketIndex) (x : ℝ) := 1 + |x - center P.j P.n| / width P.j
  let r (P : PacketIndex) := 2 * Real.sqrt (width P.j) / R P (z P) ^ N
  have hw (P : PacketIndex) : 0 < width P.j := by unfold width; positivity
  have hr (P) (x) : 0 < R P x := by unfold R; have := hw P; positivity
  have hp (P) : 0 ≤ r P := by unfold r; have := hr P (z P); positivity
  choose W hs he hd using fun P => packet χ hχ P (z P) (hp P)
  refine ⟨W, fun P => ⟨fun x => ?_, hs P⟩, fun P x => ?_⟩
  · let u := (x - z P) / width P.j
    have hu : R P x ≤ (1 + |u|) * R P (z P) := by
      have h := div_le_div_of_nonneg_right (abs_sub_le x (z P) (center P.j P.n)) (hw P).le
      rw [add_div] at h
      unfold u R
      rw [abs_div, abs_of_pos (hw P)]
      nlinarith [mul_nonneg (div_nonneg (abs_nonneg (x - z P)) (hw P).le)
        (div_nonneg (abs_nonneg (z P - center P.j P.n)) (hw P).le)]
    have hb := pow_le_pow_left₀ (hr P x).le hu N
    rw [mul_pow] at hb
    have h₁ : R P x ^ N * ‖𝓕 χ u‖ ≤ C * R P (z P) ^ N := by
      apply (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hr P _).le N)
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
        (k := N) (n := 0) le_rfl le_rfl (𝓕 χ) u
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.trans (le_max_right 1 B)
    rw [hd]
    change r P * _ * ‖𝓕 χ u‖ ≤ 2 * C / _ / R P x ^ N
    have hw' := hw P
    have hx := hr P x
    have hz' := hr P (z P)
    unfold r
    field_simp
    rw [Real.sq_sqrt hw'.le]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hw'.le]
  · unfold coeff
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp P)]
    have h := hz P x
    change ‖project χ f P.j P.k x‖ / (R P x) ^ N ≤
      2 * (‖project χ f P.j P.k (z P)‖ / R P (z P) ^ N) at h
    change _ ≤ r P * _ * R P x ^ N
    rw [div_le_iff₀ (pow_pos (hr P x) _)] at h
    apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    unfold r
    exact le_of_eq (by ring)

private def shifted (χ : 𝓢(ℝ, ℂ)) (δ : ℝ) (F : Fin 3 → 𝓢(ℝ, ℂ))
    (b : Band) (v x : ℝ) : ℂ :=
  project χ (F 0) b.j (b.k 0) (x - v * width b.j) *
    project χ (F 1) b.j (b.k 1) (x + δ * v * width b.j) * project χ (F 2) b.j (b.k 2) x

private theorem shifted_integrable (χ : 𝓢(ℝ, ℂ)) (δ : ℝ) (F : Fin 3 → 𝓢(ℝ, ℂ))
    (b : Band) (v : ℝ) : Integrable (shifted χ δ F b v) := by
  let G (i) := project χ (F i) b.j (b.k i)
  refine ((G 0).integrable.comp_sub_right (v * width b.j) |>.mul_bdd
    (g := fun x => G 1 (x + δ * v * width b.j))
    (c := SchwartzMap.seminorm ℝ 0 0 (G 1)) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (G 1).norm_le_seminorm ℝ _)).mul_bdd
    (g := G 2) (c := SchwartzMap.seminorm ℝ 0 0 (G 2)) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (G 2).norm_le_seminorm ℝ _)

private theorem shifted_bound {N : ℕ} {χ : 𝓢(ℝ, ℂ)} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {F : Fin 3 → 𝓢(ℝ, ℂ)} {W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ)}
    (h : ∀ i, Dominates N χ (F i) (W i)) (b : Band) (v : ℝ) (n : ℤ) :
    ‖∫ x in dyadicInterval b.j n, shifted χ δ F b v x‖ ≤ (2 + |v|) ^ (N * 3) *
      ((∏ i, coeff (F i) (W i) (Tile.proj i ⟨b, n⟩)) / Real.sqrt (width b.j)) := by
  have hw : 0 < width b.j := by unfold width; positivity
  let s := Real.sqrt (width b.j)
  let K := (2 + |v|) ^ N
  let a (i : Fin 3) := coeff (F i) (W i) (Tile.proj i ⟨b, n⟩)
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hk : 0 ≤ K := by unfold K; positivity
  have ha (i) : 0 ≤ a i := norm_nonneg _
  have hb (x) (hx : x ∈ dyadicInterval b.j n) (i : Fin 3) (t : ℝ) (ht : |t| ≤ |v|) :
      ‖project χ (F i) b.j (b.k i) (x + t * width b.j)‖ ≤ a i * K / s := by
    have hc : |x - center b.j n| ≤ width b.j := by
      simp only [dyadicInterval, mem_Ico, div_eq_mul_inv] at hx
      rw [abs_le]; unfold center width; constructor <;> linarith
    have he : |x + t * width b.j - center b.j n| ≤ (1 + |v|) * width b.j := by
      rw [add_sub_right_comm, add_mul, one_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos hw]
      exact add_le_add hc (mul_le_mul_of_nonneg_right ht hw.le)
    rw [le_div_iff₀ hs, mul_comm]
    apply (h i (Tile.proj i ⟨b, n⟩) (x + t * width b.j)).trans
    apply mul_le_mul_of_nonneg_left _ (ha i)
    exact pow_le_pow_left₀ (by simp only [Tile.proj]; positivity)
      (by simp only [Tile.proj]; linarith [(div_le_iff₀ hw).mpr he]) N
  have hc (x) (hx : x ∈ dyadicInterval b.j n) : ‖shifted χ δ F b v x‖ ≤
      a 0 * K / s * (a 1 * K / s) * (a 2 * K / s) := by
    have h₀ := hb x hx 0 (-v) (by simp)
    have h₁ := hb x hx 1 (δ * v) (by
      rw [abs_mul, abs_of_pos hδ.1]; exact mul_le_of_le_one_left (abs_nonneg _) hδ.2)
    have h₂ := hb x hx 2 0 (by simp)
    simp only [neg_mul, ← sub_eq_add_neg] at h₀
    simp only [zero_mul, add_zero] at h₂
    rw [shifted, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul h₀ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₀)) h₂
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h₀) ((norm_nonneg _).trans h₁))
  apply (norm_setIntegral_le_of_norm_le_const (volume_dyadicInterval_ne_top _ _).lt_top hc).trans
  rw [Measure.real, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity), pow_mul,
    Fin.prod_univ_three]
  change _ * width b.j ≤ K ^ 3 * (a 0 * a 1 * a 2 / s)
  have he : width b.j = s ^ 2 := (Real.sq_sqrt hw.le).symm
  rw [he]
  apply le_of_eq
  field_simp

private theorem sum_shifted {N : ℕ} {χ : 𝓢(ℝ, ℂ)} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {F : Fin 3 → 𝓢(ℝ, ℂ)} {W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ)}
    (h : ∀ i, Dominates N χ (F i) (W i)) (S : Finset Band) {B : ℝ}
    (hb : ∀ T : Finset Tile, (∀ z ∈ T, z.b ∈ S) → mass (fun i => coeff (F i) (W i)) T ≤ B)
    (v : ℝ) : ∑ b ∈ S, ‖∫ x, shifted χ δ F b v x‖ ≤ (2 + |v|) ^ (N * 3) * B := by
  let g (b : Band) (n : ℤ) := ∫ x in dyadicInterval b.j n, shifted χ δ F b v x
  have hg (b : Band) : HasSum (g b) (∫ x, shifted χ δ F b v x) := by
    have he : (⋃ n, dyadicInterval b.j n) = univ := by
      ext x; simp [mem_dyadicInterval_iff]
    have hd : Pairwise (Function.onFun Disjoint (dyadicInterval b.j)) := by
      intro m n hmn
      apply Set.disjoint_left.mpr
      intro x hm hn
      exact hmn ((mem_dyadicInterval_iff.mp hm).symm.trans (mem_dyadicInterval_iff.mp hn))
    simpa only [he, setIntegral_univ, g] using hasSum_integral_iUnion
      (measurableSet_dyadicInterval b.j) hd (shifted_integrable χ δ F b v).integrableOn
  apply le_of_tendsto (tendsto_finsetSum S (fun b _ => (hg b).norm))
  refine Filter.Eventually.of_forall fun U => ?_
  let T := (S ×ˢ U).image fun w => Tile.mk w.1 w.2
  have ht : ∀ z ∈ T, z.b ∈ S := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_product.mp hw).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb T ht) (by positivity : 0 ≤ (2 + |v|) ^ (N * 3)))
  have hi : Set.InjOn (fun w : Band × ℤ => Tile.mk w.1 w.2) ↑(S ×ˢ U : Finset (Band × ℤ)) := by
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he; simpa using he
  rw [mass, Finset.sum_image hi, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => shifted_bound hδ h b v n)

private theorem sum_bandForm_le (N : ℕ) (χ ψ : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (F : Fin 3 → 𝓢(ℝ, ℂ))
      (W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ)), (∀ i, Dominates N χ (F i) (W i)) →
      ∀ (S : Finset Band) (B : ℝ), (∀ T : Finset Tile, (∀ z ∈ T, z.b ∈ S) →
        mass (fun i => coeff (F i) (W i)) T ≤ B) → ‖∑ b ∈ S, bandForm χ ψ δ F b‖ ≤ K * B := by
  let g (v : ℝ) := ‖𝓕 ψ v‖ * (2 + |v|) ^ (N * 3)
  have hg : Integrable g := by
    have hi := ((𝓕 ψ).integrable.norm.add ((𝓕 ψ).integrable_pow_mul volume (N * 3))).const_mul
      ((3 : ℝ) ^ (N * 3))
    refine hi.mono' (by unfold g; fun_prop) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g v by unfold g; positivity)]
    simp only [Pi.add_apply, Real.norm_eq_abs]
    unfold g
    rcases le_total |v| 1 with hv | hv
    · rw [mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) (by positivity)
    · calc
        _ ≤ ‖𝓕 ψ v‖ * (3 * |v|) ^ (N * 3) := by gcongr; linarith
        _ ≤ _ := by
          rw [mul_pow]
          linarith [mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (N * 3)) (norm_nonneg (𝓕 ψ v))]
  refine ⟨max 1 (∫ v, g v), le_max_left _ _, ?_⟩
  intro δ hδ F W h S B hb
  have hB : 0 ≤ B := by simpa [mass] using hb ∅ (by simp)
  let G (b : Band) (v : ℝ) := 𝓕 ψ v * ∫ x, shifted χ δ F b v x
  have hsum (v : ℝ) : ∑ b ∈ S, ‖G b v‖ ≤ g v * B := by
    simp only [G, g, norm_mul, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_shifted hδ h S hb v) (norm_nonneg _)
  have hi (b : Band) (hbs : b ∈ S) : Integrable (G b) := by
    have hm : StronglyMeasurable (fun v => ∫ x, shifted χ δ F b v x) := by
      apply StronglyMeasurable.integral_prod_right
      apply Continuous.stronglyMeasurable
      unfold Function.uncurry shifted; fun_prop
    refine (hg.mul_const B).mono'
      (((𝓕 ψ).continuous.stronglyMeasurable.mul hm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => ?_)
    exact (Finset.single_le_sum (f := fun b => ‖G b v‖) (fun _ _ => norm_nonneg _) hbs).trans
      (hsum v)
  have he (b) : bandForm χ ψ δ F b = ∫ v, G b v := bandForm_eq χ ψ δ F b
  simp_rw [he]
  rw [← integral_finsetSum _ hi]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.mul_const B) (Filter.Eventually.of_forall fun v =>
    (norm_sum_le _ _).trans (hsum v))

/-- For any natural `N` and complex Schwartz functions `χ, ψ` on `ℝ` with `χ` zero outside
`[-1, 1]`, there exists `K ≥ 1` such that for each `0 < δ ≤ 1` and triple of Schwartz inputs `F`
there are packet families `W i` satisfying `Adapted N K (W i)`. For any finite band set `S`, if
`B` bounds the mass for coefficients `coeff (F i) (W i)` on every finite tile set with bands in
`S`, then the norm of the sum of `bandForm χ ψ δ F` over `S` is at most `K * B`. -/
public theorem packet_reduction (N : ℕ) (χ ψ : 𝓢(ℝ, ℂ)) (hχ : ∀ x : ℝ, 1 < |x| → χ x = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ F : Fin 3 → 𝓢(ℝ, ℂ),
      ∃ W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ), (∀ i, Adapted N K (W i)) ∧
      ∀ (S : Finset Band) (B : ℝ), (∀ T : Finset Tile, (∀ z ∈ T, z.b ∈ S) →
        mass (fun i => coeff (F i) (W i)) T ≤ B) → ‖∑ b ∈ S, bandForm χ ψ δ F b‖ ≤ K * B := by
  obtain ⟨L, hL, hl⟩ := freeze N χ hχ
  obtain ⟨D, hD, hd⟩ := sum_bandForm_le N χ ψ
  refine ⟨max L D, hL.trans (le_max_left _ _), ?_⟩
  intro δ hδ F
  choose W hw hdom using fun i => hl (F i)
  refine ⟨W, ?_, ?_⟩
  · intro i P
    refine ⟨fun x => ((hw i P).1 x).trans ?_, (hw i P).2⟩
    have hw' : 0 < width P.j := by unfold width; positivity
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left L D) (Real.sqrt_nonneg _)) (by positivity)
  · intro S B hb
    apply (hd δ hδ F W hdom S B hb).trans
    have hB : 0 ≤ B := by simpa [mass] using hb ∅ (by simp)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB

private theorem gram_zero {N : ℕ} {K : ℝ} {W : PacketIndex → 𝓢(ℝ, ℂ)} (hw : Adapted N K W)
    (P Q : PacketIndex) (h : 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq|) : pair (W P) (W Q) = 0 := by
  have hz (ξ : ℝ) : inner ℂ (𝓕 (W Q) ξ) (𝓕 (W P) ξ) = 0 := by
    by_cases hp : 2 ^ P.j < |ξ - P.freq|
    · rw [(hw P).2 ξ hp, inner_zero_right]
    have hq : 2 ^ Q.j < |ξ - Q.freq| := by
      have ht := abs_sub_le P.freq ξ Q.freq
      rw [abs_sub_comm P.freq ξ] at ht
      linarith
    rw [(hw Q).2 ξ hq, inner_zero_left]
  have he := SchwartzMap.integral_inner_fourier_fourier (W Q) (W P)
  simp_rw [hz, integral_zero] at he
  simpa only [RCLike.inner_apply, pair] using he.symm

private theorem gram_decay {N : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 1 ≤ K)
    {W : PacketIndex → 𝓢(ℝ, ℂ)} (hw : Adapted N K W) (P Q : PacketIndex) (h : Q.j ≤ P.j) :
    ‖pair (W P) (W Q)‖ ≤ Real.pi * K ^ 2 * Real.sqrt (width P.j / width Q.j) /
      (1 + |center P.j P.n - center Q.j Q.n| / width Q.j) ^ (N - 2) := by
  let a := width P.j
  let b := width Q.j
  let u := center P.j P.n
  let v := center Q.j Q.n
  let D := 1 + |u - v| / b
  have ha : 0 < a := by unfold a width; positivity
  have hb : 0 < b := by unfold b width; positivity
  have hab : a ≤ b := by
    unfold a b width
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) h
  have hd : 0 < D := by unfold D; positivity
  let C := K ^ 2 / (Real.sqrt a * Real.sqrt b * D ^ (N - 2))
  have hg := ((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right u).const_mul C
  refine (norm_integral_le_of_norm_le hg ?_).trans ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    let s := 1 + |x - u| / a
    let t := 1 + |x - v| / b
    have hs : 1 ≤ s := by unfold s; simp [div_nonneg (abs_nonneg _) ha.le]
    have ht : 1 ≤ t := by unfold t; simp [div_nonneg (abs_nonneg _) hb.le]
    have hx : D ≤ s * t := by
      have he := div_le_div_of_nonneg_right (abs_sub_le u x v) hb.le
      rw [abs_sub_comm u x, add_div] at he
      unfold D s t
      nlinarith [div_le_div_of_nonneg_left (abs_nonneg (x - u)) ha hab,
        mul_nonneg (div_nonneg (abs_nonneg (x - u)) ha.le) (div_nonneg (abs_nonneg (x - v)) hb.le)]
    have hy : 1 + ((x - u) / a) ^ 2 ≤ (s * t) ^ 2 := by
      apply le_trans _ (pow_le_pow_left₀ (by linarith : 0 ≤ s)
        (le_mul_of_one_le_right (by linarith : 0 ≤ s) ht) 2)
      rw [← sq_abs ((x - u) / a), abs_div, abs_of_pos ha]
      unfold s; nlinarith [div_nonneg (abs_nonneg (x - u)) ha.le]
    have hz : D ^ (N - 2) * (1 + ((x - u) / a) ^ 2) ≤ (s * t) ^ N := by
      apply le_trans (mul_le_mul (pow_le_pow_left₀ hd.le hx (N - 2)) hy
        (by positivity) (by positivity))
      rw [← pow_add, Nat.sub_add_cancel hN]
    rw [norm_mul, RCLike.norm_conj]
    apply (mul_le_mul ((hw P).1 x) ((hw Q).1 x) (norm_nonneg _)
      ((norm_nonneg _).trans ((hw P).1 x))).trans
    change K / Real.sqrt a / s ^ N * (K / Real.sqrt b / t ^ N) ≤ C * (1 + ((x - u) / a) ^ 2)⁻¹
    unfold C
    rw [div_mul_div_comm, div_mul_div_comm, ← pow_two, ← mul_pow, div_div,
      ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [mul_assoc (Real.sqrt a * Real.sqrt b)]; exact mul_le_mul_of_nonneg_left hz
            (by positivity))
  · simp only [integral_const_mul]
    rw [integral_sub_right_eq_self (fun x : ℝ => (1 + (x / a) ^ 2)⁻¹),
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      smul_eq_mul, abs_of_pos ha, Real.sqrt_div ha.le]
    change C * (a * Real.pi) ≤ Real.pi * K ^ 2 * (Real.sqrt a / Real.sqrt b) / D ^ (N - 2)
    unfold C
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt ha.le]

/-- For `N ≥ 8` and `K ≥ 1` there is a constant `C ≥ 1` for all `W` satisfying `Adapted N K W`
and every packet `P`. Its pairing with `Q` vanishes if `2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq|`.
If `Q.j ≤ P.j`, the norm of the pairing is at most
`C * √(width P.j / width Q.j) / (1 + d) ^ (N - 2)`, where `d` is the time center distance
divided by `width Q.j`. For any finite set of packets `Q` with `Q.j = P.j`, the sum of these
norms is at most `C`. -/
public theorem gram_bounds {N : ℕ} (hN : 8 ≤ N) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ W, Adapted N K W → ∀ P : PacketIndex,
      (∀ Q : PacketIndex, 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq| → pair (W P) (W Q) = 0) ∧
      (∀ Q : PacketIndex, Q.j ≤ P.j → ‖pair (W P) (W Q)‖ ≤
        C * Real.sqrt (width P.j / width Q.j) /
        (1 + |center P.j P.n - center Q.j Q.n| / width Q.j) ^ (N - 2)) ∧
      ∀ s : Finset PacketIndex, (∀ Q ∈ s, Q.j = P.j) → ∑ Q ∈ s, ‖pair (W P) (W Q)‖ ≤ C := by
  let a (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|) ^ 2
  have ha : Summable a := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    have hx (n : ℕ) : |(n : ℝ) + 1| = n + 1 := abs_of_nonneg (by positivity)
    simp only [hx, Real.rpow_two] at hs
    apply Summable.of_nat_of_neg <;> simpa [a, add_comm] using hs
  let A := Real.pi * K ^ 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max 1 (max A (5 * A * ∑' n, a n)), le_max_left _ _, ?_⟩
  intro W hw P
  refine ⟨gram_zero hw P, ?_, ?_⟩
  · intro Q hj
    apply (gram_decay (by omega) hK hw P Q hj).trans
    have hq : 0 < width Q.j := by unfold width; positivity
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  intro s hj
  let S := s.filter fun Q => |P.freq - Q.freq| ≤ 2 ^ P.j + 2 ^ Q.j
  have he : ∑ Q ∈ s, ‖pair (W P) (W Q)‖ = ∑ Q ∈ S, ‖pair (W P) (W Q)‖ := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro Q hQ hn
    have hlt := lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hQ, h⟩)
    rw [gram_zero hw P Q hlt, norm_zero]
  let f (Q : PacketIndex) := P.n - Q.n
  have hpow : 0 < width P.j := by unfold width; positivity
  have hb (Q : PacketIndex) (hQ : Q ∈ S) : ‖pair (W P) (W Q)‖ ≤ A * a (f Q) := by
    have h := hj _ (Finset.mem_filter.mp hQ).1
    have hd := gram_decay (by omega) hK hw P Q h.le
    have hc : center P.j P.n - center P.j Q.n = (f Q : ℝ) * width P.j := by
      unfold center f; push_cast; ring
    rw [h, hc, abs_mul, abs_of_pos hpow, mul_div_cancel_right₀ _ hpow.ne', div_self hpow.ne',
      Real.sqrt_one, mul_one] at hd
    apply hd.trans
    unfold a
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left hA.le (by positivity)
      (pow_le_pow_right₀ (by simp) (by omega))
  have hcount (n : ℤ) : (S.filter fun Q => f Q = n).card ≤ 5 := by
    let U := S.filter fun Q => f Q = n
    have hk (Q : PacketIndex) (hQ : Q ∈ U) : Q.k ∈ Finset.Icc (P.k - 2) (P.k + 2) := by
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1
      have hp : (0 : ℝ) < 2 ^ P.j := by positivity
      rw [PacketIndex.freq, PacketIndex.freq, hj Q hs, ← sub_mul, abs_mul, abs_of_pos hp,
        ← two_mul, mul_le_mul_iff_left₀ hp, abs_le] at hc
      have h₁ : -2 ≤ P.k - Q.k ∧ P.k - Q.k ≤ 2 := by exact_mod_cast hc
      exact Finset.mem_Icc.mpr (by omega)
    have hinj : Set.InjOn PacketIndex.k U := by
      intro Q hQ R hR hkr
      obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hr, hn'⟩ := Finset.mem_filter.mp hR
      have hqr := (hj _ (Finset.mem_filter.mp hq).1).trans (hj _ (Finset.mem_filter.mp hr).1).symm
      have heq : Q.n = R.n := by unfold f at hn hn'; omega
      cases Q; cases R; rw [PacketIndex.mk.injEq]; exact ⟨hqr, heq, hkr⟩
    refine (Finset.card_le_card_of_injOn PacketIndex.k hk hinj).trans ?_
    rw [Int.card_Icc]; omega
  rw [he]
  refine le_trans ?_ ((le_max_right A _).trans (le_max_right _ _))
  have hf : Set.MapsTo f S (S.image f) := fun _ h => Finset.mem_image_of_mem _ h
  apply le_trans _ (mul_le_mul_of_nonneg_left (ha.sum_le_tsum (S.image f)
    (fun n _ => by unfold a; positivity)) (by positivity : 0 ≤ 5 * A))
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  calc
    _ ≤ ∑ _Q ∈ S with f _Q = n, A * a n := by
      apply Finset.sum_le_sum
      intro Q hQ
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hQ
      simpa [hn] using hb Q hs
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc 5 A]
      have ht : ((S.filter fun Q => f Q = n).card : ℝ) ≤ 5 := by exact_mod_cast hcount n
      exact mul_le_mul_of_nonneg_right ht (by unfold a; positivity : 0 ≤ A * a n)

end

end MathlibExt.Analysis.Determinantal
