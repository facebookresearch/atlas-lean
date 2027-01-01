/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Level sets of phase differences

The spatial embedding and the energy estimates for positive parts enter separately. The
iteration uses the volume and duration of the full cylinder even on shorter time intervals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

namespace MathlibExt.Analysis.PDE.NeumannCylinder
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ

noncomputable section

/-- On the tissue domain `Ω`, every square integrable function with square integrable weak
partials belongs to `L⁴`, and its squared `L⁴` norm is at most `S` times its squared `H¹` norm. -/
@[expose] public def SpatialEstimate (Ω : Set Space) (S : ℝ) : Prop :=
  ∀ (v : Space → ℝ) (D : Fin 3 → Space → ℝ), MemLp v 2 (volume.restrict Ω) →
    (∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (D i)) →
    MemLp v 4 (volume.restrict Ω) ∧ lpNorm v 4 (volume.restrict Ω) ^ 2 ≤
      S * (lpNorm v 2 (volume.restrict Ω) ^ 2 + ∑ i, lpNorm (D i) 2 (volume.restrict Ω) ^ 2)

/-- Testing `β yₜ - Δy = f` almost everywhere on `Ω × (0,s)` with positive parts of both signs
of `y` above nonnegative levels, for every `0 < s ≤ T`. For zero initial data and homogeneous
Neumann data on the full cylinder, the integral of `|f|` times the truncation bounds its
integrated squared spatial gradient and, almost everywhere in time, `β/2` times its squared
spatial `L²` norm. The truncation has `H¹` slices almost everywhere in time. -/
@[expose] public def TruncationEnergy (Ω : Set Space) (β T : ℝ) : Prop :=
  ∀ (s : ℝ), 0 < s → s ≤ T → ∀ (y yt L f : SpaceTime → ℝ) (D : Fin 3 → SpaceTime → ℝ),
    HasWeakTimeDerivInitial Ω T y yt 0 → HasNeumannLaplacian Ω T y D L →
    (∀ᵐ z ∂volume.restrict (cylinder Ω s), β * yt z - L z = f z) →
    ∀ a : ℝ, (a = 1 ∨ a = -1) → ∀ k : ℝ, 0 ≤ k →
    let w := fun z => max (a * y z - k) 0
    let I := ∫ z in cylinder Ω s, ‖f z * w z‖
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 s) ∧ (∫ t in Ioo 0 s, g t) ≤ I ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 s),
        let v := fun x => w (x, t)
        MemLp v 2 (volume.restrict Ω) ∧ β / 2 * lpNorm v 2 (volume.restrict Ω) ^ 2 ≤ I ∧
          ∃ d : Fin 3 → Space → ℝ,
            (∀ i, MemLp (d i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (d i)) ∧
            g t = ∑ i, lpNorm (d i) 2 (volume.restrict Ω) ^ 2

private theorem slice_cube {ν : Measure Space} {v : Space → ℝ}
    (h₂ : MemLp v 2 ν) (h₄ : MemLp v 4 ν) :
    Integrable (fun x => ‖v x‖ ^ 3) ν ∧ (∫ x, ‖v x‖ ^ 3 ∂ν) ≤ lpNorm v 2 ν * lpNorm v 4 ν ^ 2 := by
  have hsq : MemLp (fun x => ‖v x‖ ^ 2) 2 ν := by
    apply (memLp_two_iff_integrable_sq (f := fun x => ‖v x‖ ^ 2)
      (h₂.aestronglyMeasurable.norm.pow 2)).2
    have hi : Integrable (fun x => ‖v x‖ ^ 4) ν :=
      MemLp.integrable_norm_pow (p := 4) (by norm_num; exact h₄) (by decide)
    simpa only [← pow_mul, Nat.reduceMul] using hi
  have hmul : Integrable (fun x => ‖v x‖ * ‖v x‖ ^ 2) ν := h₂.norm.integrable_mul hsq
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := v) (g := fun x => ‖v x‖ ^ 2) (μ := ν) (by norm_num; exact h₂) (by simpa using hsq)
  constructor
  · simpa only [← pow_succ'] using hmul
  · rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      h₂.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (p := 4) (by norm_num)
      (by norm_num) h₄.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_mul_natCast (integral_nonneg (fun x => pow_nonneg (norm_nonneg (v x)) 4)),
      show (4 : ℝ)⁻¹ * ↑(2 : ℕ) = 1 / 2 by norm_num]
    simpa only [Real.rpow_ofNat, norm_pow, norm_norm, ← pow_mul, ← pow_succ', one_div,
      Nat.reduceMul] using hc

private theorem cylinder_cube {Ω : Set Space} {s : ℝ} {w : SpaceTime → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (cylinder Ω s)))
    (hB : 0 ≤ B) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 s))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 s),
      let v := fun x => w (x, t)
      MemLp v 2 (volume.restrict Ω) ∧ MemLp v 4 (volume.restrict Ω) ∧
        lpNorm v 2 (volume.restrict Ω) ≤ B ∧ lpNorm v 4 (volume.restrict Ω) ^ 2 ≤ g t) :
    MemLp w 3 (volume.restrict (cylinder Ω s)) ∧
      lpNorm w 3 (volume.restrict (cylinder Ω s)) ^ 3 ≤ B * ∫ t in Ioo 0 s, g t := by
  have eq : volume.restrict (cylinder Ω s) =
      (volume.restrict Ω).prod (volume.restrict (Ioo 0 s)) := (Measure.prod_restrict Ω _).symm
  rw [eq] at hw ⊢
  let F := fun z : SpaceTime => ‖w z‖ ^ 3
  have hF : AEStronglyMeasurable F ((volume.restrict Ω).prod (volume.restrict (Ioo 0 s))) :=
    hw.norm.pow 3
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 s), IntegrableOn (fun x => F (x, t)) Ω ∧
      (∫ x in Ω, F (x, t)) ≤ B * g t := by
    filter_upwards [h] with t ht
    obtain ⟨h₂, h₄, h₂', h₄'⟩ := ht
    obtain ⟨hi, hle⟩ := slice_cube h₂ h₄
    exact ⟨hi, hle.trans (mul_le_mul h₂' h₄' (sq_nonneg _) hB)⟩
  have hpos (z : SpaceTime) : 0 ≤ F z := pow_nonneg (norm_nonneg _) _
  have hInt : Integrable F ((volume.restrict Ω).prod (volume.restrict (Ioo 0 s))) := by
    refine (integrable_prod_iff' hF).2 ⟨hslice.mono fun _ ht => ht.1, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    apply (hg.const_mul B).mono' hF.prod_swap.integral_prod_right'
    filter_upwards [hslice] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => hpos _)]
    exact ht.2
  constructor
  · apply (integrable_norm_rpow_iff hw (by norm_num) (by norm_num)).1
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hInt
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hw]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    have hnn := integral_nonneg (μ := (volume.restrict Ω).prod (volume.restrict (Ioo 0 s)))
      (f := F) hpos
    have hpow := Real.rpow_inv_natCast_pow (n := 3) hnn (by decide)
    simp only [Nat.cast_ofNat] at hpow
    change ((∫ z, F z ∂(volume.restrict Ω).prod (volume.restrict (Ioo 0 s))) ^
      (3 : ℝ)⁻¹) ^ 3 ≤ _
    rw [hpow, integral_prod_symm F hInt, ← integral_const_mul]
    exact integral_mono_ae hInt.integral_prod_right (hg.const_mul B) (hslice.mono fun _ ht => ht.2)

private theorem phase_energy {Ω : Set Space} {s β T S : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    (hβ : 0 < β) (hS : 1 ≤ S) (hSob : SpatialEstimate Ω S) (hTest : TruncationEnergy Ω β T)
    {y yt L f : SpaceTime → ℝ} {D : Fin 3 → SpaceTime → ℝ}
    (ht : HasWeakTimeDerivInitial Ω T y yt 0) (hL : HasNeumannLaplacian Ω T y D L)
    (he : ∀ᵐ z ∂volume.restrict (cylinder Ω s), β * yt z - L z = f z)
    {a : ℝ} (ha : a = 1 ∨ a = -1) {k : ℝ} (hk : 0 ≤ k) :
    let w := fun z => max (a * y z - k) 0
    MemLp w 3 (volume.restrict (cylinder Ω s)) ∧
      lpNorm w 3 (volume.restrict (cylinder Ω s)) ^ 2 ≤
        S ^ 2 * ((1 + 2 / β) * (1 + T)) * ∫ z in cylinder Ω s, ‖f z * w z‖ := by
  let w := fun z => max (a * y z - k) 0
  let I := ∫ z in cylinder Ω s, ‖f z * w z‖
  let E := (1 + 2 / β) * (1 + T) * I
  have hi : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hT := hs.trans_le hsT
  have hE : 0 ≤ E := by unfold E; positivity
  have hw : AEStronglyMeasurable w (volume.restrict (cylinder Ω s)) := by
    have hy := ht.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (show cylinder Ω s ⊆ cylinder Ω T from prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT))
      le_rfl)
    exact ((hy.const_mul a).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  obtain ⟨g, hg, hgI, hv⟩ := hTest s hs hsT y yt L f D ht hL he a ha k hk
  let G := fun t => S * (2 / β * I + g t)
  have hc : IntegrableOn (fun _ : ℝ => 2 / β * I) (Ioo 0 s) := integrable_const _
  have hG : IntegrableOn G (Ioo 0 s) := (hc.add hg).const_mul S
  have hGI : (∫ t in Ioo 0 s, G t) ≤ S * E := by
    unfold G
    rw [integral_const_mul, integral_add hc hg, setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left hs.le, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hS)
    calc
      _ ≤ T * (2 / β * I) + I := add_le_add (mul_le_mul_of_nonneg_right hsT (by positivity)) hgI
      _ ≤ E := by
        unfold E
        linarith [mul_nonneg hT.le hi, mul_nonneg (show 0 ≤ 2 / β by positivity) hi]
  have hsmall : 2 / β * I ≤ E := by
    unfold E
    exact mul_le_mul_of_nonneg_right (by nlinarith [div_pos zero_lt_two hβ]) hi
  obtain ⟨hw₃, hcube⟩ := cylinder_cube hw (Real.sqrt_nonneg E) hG (by
    filter_upwards [hv] with t ht'
    obtain ⟨h₂, hb, d, hd, hdt⟩ := ht'
    obtain ⟨h₄, h₄'⟩ := hSob _ d h₂ hd
    have h₂' : lpNorm (fun x => w (x, t)) 2 (volume.restrict Ω) ^ 2 ≤ 2 / β * I := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
      change β / 2 * lpNorm (fun x => w (x, t)) 2 (volume.restrict Ω) ^ 2 ≤ I at hb
      linarith
    refine ⟨h₂, h₄, Real.le_sqrt_of_sq_le (h₂'.trans hsmall), h₄'.trans ?_⟩
    unfold G
    rw [hdt]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h₂' _) (zero_le_one.trans hS))
  have hbound := hcube.trans (mul_le_mul_of_nonneg_left hGI (Real.sqrt_nonneg _))
  have hle : lpNorm w 3 (volume.restrict (cylinder Ω s)) ≤ S * Real.sqrt E := by
    apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by decide : 3 ≠ 0)).mp
    refine hbound.trans ?_
    rw [mul_pow, pow_succ (Real.sqrt E) 2, Real.sq_sqrt hE]
    calc
      _ = S * (E * Real.sqrt E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hS (by decide)) (by positivity)
  refine ⟨hw₃, (pow_le_pow_left₀ lpNorm_nonneg hle 2).trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt hE, mul_assoc (S ^ 2)]

private theorem load_bound {μ : Measure SpaceTime} [IsFiniteMeasure μ]
    {f w : SpaceTime → ℝ} (hf : MemLp f 4 μ) (hw : MemLp w 3 μ)
    {A : Set SpaceTime} (hs : ∀ z ∉ A, w z = 0) :
    (∫ z, ‖f z * w z‖ ∂μ) ≤ lpNorm f 4 μ * lpNorm w 3 μ * μ.real A ^ (5 / 12 : ℝ) := by
  let r : ℝ≥0∞ := 12 / 7
  have hr : 1 ≤ r := by
    apply (ENNReal.toReal_le_toReal (by simp) (by unfold r; finiteness)).mp
    norm_num [r, ENNReal.toReal_div]
  have : ENNReal.HolderTriple 4 3 r := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff, r, ENNReal.toReal_div]
  have hfw := (hf.restrict A).smul (r := r) (hw.restrict A)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr hfw.aestronglyMeasurable
  have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal = 5 / 12 := by
    norm_num [r, ENNReal.toReal_div]
  rw [hp, Measure.restrict_apply_univ] at he
  have hmul := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 3) (r := r)
    (hf.restrict A).aestronglyMeasurable (hw.restrict A).aestronglyMeasurable
  have hle : eLpNorm (f • w) 1 (μ.restrict A) ≤
      eLpNorm f 4 μ * eLpNorm w 3 μ * μ A ^ (5 / 12 : ℝ) := by
    refine he.trans ?_
    gcongr
    exact hmul.trans (by gcongr <;> exact Measure.restrict_le_self)
  have hfin : eLpNorm f 4 μ * eLpNorm w 3 μ * μ A ^ (5 / 12 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hw.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hreal := ENNReal.toReal_mono hfin hle
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hfw.aestronglyMeasurable,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_eLpNorm, toReal_eLpNorm, ← ENNReal.toReal_rpow] at hreal
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
    (f := fun z => ‖f z * w z‖) (fun z hz => by simp [hs z hz])]
  exact hreal

private theorem level_step {μ : Measure SpaceTime} [IsFiniteMeasure μ]
    {f y : SpaceTime → ℝ} {C k l : ℝ} (hC : 0 ≤ C) (hf : MemLp f 4 μ) (hkl : k < l)
    (hw : MemLp (fun z => max (y z - k) 0) 3 μ)
    (hen : lpNorm (fun z => max (y z - k) 0) 3 μ ^ 2 ≤ C * ∫ z, ‖f z * max (y z - k) 0‖ ∂μ) :
    (l - k) ^ 3 * μ.real {z | l < y z} ≤
      (C * lpNorm f 4 μ) ^ 3 * μ.real {z | k < y z} * μ.real {z | k < y z} ^ (1 / 4 : ℝ) := by
  let w := fun z => max (y z - k) 0
  let M := μ.real {z | k < y z}
  have hm : 0 ≤ M := measureReal_nonneg
  have hload := load_bound hf hw (A := {z | k < y z}) (by
    intro z hz
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp hz)))
  have hnorm : lpNorm w 3 μ ≤ C * lpNorm f 4 μ * M ^ (5 / 12 : ℝ) := by
    rcases lpNorm_nonneg (f := w) (p := 3) (μ := μ) |>.eq_or_lt with hz | hp
    · rw [← hz]
      exact mul_nonneg (mul_nonneg hC lpNorm_nonneg) (by positivity)
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = lpNorm w 3 μ ^ 2 := (sq _).symm
      _ ≤ _ := hen.trans (mul_le_mul_of_nonneg_left hload hC)
      _ = _ := by unfold M w; ring
  have hi : Integrable (fun z => ‖w z‖ ^ 3) μ :=
    MemLp.integrable_norm_pow (p := 3) (by norm_num; exact hw) (by decide)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _) hi ((l - k) ^ 3)
  have hsubset : {z | l < y z} ⊆ {z | (l - k) ^ 3 ≤ ‖w z‖ ^ 3} := by
    intro z hz
    apply pow_le_pow_left₀ (sub_nonneg.mpr hkl.le)
    exact (sub_le_sub (show l ≤ y z from le_of_lt hz) (le_refl k)).trans
      ((le_max_left _ _).trans (le_abs_self (w z)))
  calc
    _ ≤ _ := (mul_le_mul_of_nonneg_left (measureReal_mono hsubset)
      (pow_nonneg (sub_nonneg.mpr hkl.le) 3)).trans hmark
    _ = lpNorm w 3 μ ^ 3 := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hw.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      have hh := Real.rpow_inv_natCast_pow (n := 3) (integral_nonneg (μ := μ)
        (f := fun z => ‖w z‖ ^ 3) (fun _ => by dsimp; positivity)) (by decide)
      simpa only [Nat.cast_ofNat, w] using hh.symm
    _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg hnorm 3
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hm, show (5 / 12 : ℝ) * ↑(3 : ℕ) =
        1 + 1 / 4 by norm_num, Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num),
        Real.rpow_one, ← mul_assoc]

private theorem level_decay {m : ℝ → ℝ} {A R : ℝ} (hm : Antitone m) (hn : ∀ k, 0 ≤ m k)
    (hR : 0 < R) (hm₀ : m 0 ≤ R ^ 12) (hA : 0 ≤ A)
    (h : ∀ k l : ℝ, 0 ≤ k → k < l → (l - k) ^ 3 * m l ≤ A ^ 3 * m k * m k ^ (1 / 4 : ℝ)) :
    m (64 * A * R) = 0 ∨ A = 0 := by
  rcases hA.eq_or_lt with h0 | ha
  · exact .inr h0.symm
  left
  let B := 64 * A * R
  have hB : 0 < B := by unfold B; positivity
  have bound (n : ℕ) : m (B * (1 - (1 / 2 : ℝ) ^ n)) ≤ R ^ 12 * ((1 / 2 : ℝ) ^ n) ^ 15 := by
    induction n with
    | zero => simpa using hm₀
    | succ n ih =>
      rw [pow_succ]
      let u := (1 / 2 : ℝ) ^ n
      let k := B * (1 - u)
      let l := B * (1 - u * (1 / 2))
      have hu : 0 < u := by unfold u; positivity
      have hu₁ : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk : 0 ≤ k := mul_nonneg hB.le (sub_nonneg.mpr hu₁)
      have hgap : l - k = 32 * A * (R * u) := by unfold l k B; ring
      have hp : 0 < l - k := by rw [hgap]; positivity
      have hm' : m k ≤ (R * u) ^ 12 := by
        rw [mul_pow]
        exact ih.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.le hu₁ (by decide : 12 ≤ 15)) (by positivity))
      have hroot : m k ^ (1 / 4 : ℝ) ≤ (R * u) ^ 3 := by
        refine (Real.rpow_le_rpow (hn k) hm' (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
        rw [← Real.rpow_natCast_mul (by positivity),
          show (↑(12 : ℕ) : ℝ) * (1 / 4) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
      apply le_of_mul_le_mul_left _ (pow_pos hp 3)
      calc
        _ ≤ _ := h k l hk (sub_pos.mp hp)
        _ ≤ A ^ 3 * (R ^ 12 * u ^ 15) * (R * u) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ih (by positivity)) hroot
            (Real.rpow_nonneg (hn k) _) (by positivity)
        _ = _ := by rw [hgap]; unfold u; ring
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => R ^ 12 * ((1 / 2 : ℝ) ^ n) ^ 15) atTop (𝓝 0) := by
    simpa using (ht.pow 15).const_mul (R ^ 12)
  apply le_antisymm _ (hn _)
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun n => (hm ?_).trans (bound n)
  exact mul_le_of_le_one_right hB.le (sub_le_self _ (by positivity))

private theorem phase_upper {μ : Measure SpaceTime} [IsFiniteMeasure μ]
    {f y : SpaceTime → ℝ} {C R : ℝ} (hC : 0 ≤ C) (hf : MemLp f 4 μ) (hR : 0 < R)
    (hμ : μ.real univ ≤ R ^ 12)
    (h : ∀ k : ℝ, 0 ≤ k → let w := fun z => max (y z - k) 0
      MemLp w 3 μ ∧ lpNorm w 3 μ ^ 2 ≤ C * ∫ z, ‖f z * w z‖ ∂μ) :
    ∀ᵐ z ∂μ, y z ≤ 64 * (C * lpNorm f 4 μ) * R := by
  let m := fun k : ℝ => μ.real {z | k < y z}
  have hm : Antitone m := fun _ _ hkl => measureReal_mono (fun _ hz => lt_of_le_of_lt hkl hz)
  have hdec := level_decay hm (fun _ => measureReal_nonneg) hR
    ((measureReal_mono (subset_univ _)).trans hμ) (mul_nonneg hC (lpNorm_nonneg (f := f) (p := 4)
      (μ := μ))) (fun k l hk hkl => level_step hC hf hkl (h k hk).1 (h k hk).2)
  rcases hdec with hzero | hzero
  · rw [ae_iff]
    simp only [not_le]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hzero
  · obtain ⟨hw, hen⟩ := h 0 le_rfl
    have hu := load_bound hf hw (A := univ) (by simp)
    have hu' := hen.trans (mul_le_mul_of_nonneg_left hu hC)
    rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul] at hu'
    have he := (lpNorm_eq_zero hw (by norm_num)).mp (by nlinarith)
    filter_upwards [he] with z hz
    simp only [Pi.zero_apply, sub_zero] at hz
    simpa only [hzero, mul_zero, zero_mul] using (le_max_left (y z) 0).trans_eq hz

/-- Given the spatial `L⁴` estimate with `S ≥ 1` and the truncation energy bounds, a zero-initial
Neumann field on a bounded tissue domain with `β > 0` satisfying `β yₜ - Δy = f` almost everywhere
on `Ω × (0,s)`, `0 < s ≤ T`, with `f ∈ L⁴` there, is bounded there almost everywhere by a positive
constant times the `L⁴` norm of `f` there. The constant depends only on `Ω`, `T`, `S`, and `β`. -/
public theorem phase_sup_bound {Ω : Set Space} {β T S : ℝ} (hΩ : Bornology.IsBounded Ω)
    (hβ : 0 < β) (hS : 1 ≤ S) (hSob : SpatialEstimate Ω S) (hTest : TruncationEnergy Ω β T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ T →
      ∀ (y yt L f : SpaceTime → ℝ) (D : Fin 3 → SpaceTime → ℝ),
      HasWeakTimeDerivInitial Ω T y yt 0 → HasNeumannLaplacian Ω T y D L →
      MemLp f 4 (volume.restrict (cylinder Ω s)) →
      (∀ᵐ z ∂volume.restrict (cylinder Ω s), β * yt z - L z = f z) →
      ∀ᵐ z ∂volume.restrict (cylinder Ω s),
        |y z| ≤ C * lpNorm f 4 (volume.restrict (cylinder Ω s)) := by
  let R := 1 + volume.real (cylinder Ω T)
  have hR : 1 ≤ R := le_add_of_nonneg_right measureReal_nonneg
  let K := S ^ 2 * ((1 + 2 / β) * (1 + |T|))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨64 * K * R, by positivity, ?_⟩
  intro s hs hsT y yt L f D ht hL hf he
  let μ := volume.restrict (cylinder Ω s)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_cylinder_lt_top hΩ s).ne
  have hμ : μ.real univ ≤ R ^ 12 := by
    rw [show μ = volume.restrict (cylinder Ω s) from rfl, measureReal_restrict_apply_univ]
    calc
      _ ≤ volume.real (cylinder Ω T) := measureReal_mono
        (prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)) (volume_cylinder_lt_top hΩ T).ne
      _ ≤ R := le_add_of_nonneg_left one_pos.le
      _ ≤ R ^ 12 := le_self_pow₀ hR (by decide)
  have bound (a : ℝ) (ha : a = 1 ∨ a = -1) :
      ∀ᵐ z ∂μ, a * y z ≤ 64 * (K * lpNorm f 4 μ) * R := by
    apply phase_upper hK.le hf (by positivity) hμ
    intro k hk
    simpa only [K, abs_of_pos (hs.trans_le hsT)] using
      phase_energy hs hsT hβ hS hSob hTest ht hL he ha hk
  filter_upwards [bound 1 (.inl rfl), bound (-1) (.inr rfl)] with z hz hn
  rw [show 64 * K * R * lpNorm f 4 μ = 64 * (K * lpNorm f 4 μ) * R by ring]
  simpa only [abs_le, one_mul, neg_one_mul, neg_le] using And.intro hn hz

end

end MathlibExt.Analysis.PDE.NeumannCylinder
