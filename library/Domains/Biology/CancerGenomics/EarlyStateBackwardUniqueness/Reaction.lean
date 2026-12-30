/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Forcing
import Mathlib.Tactic.Linarith

/-! # Bounds on the reaction and treatment differences

Remove the term involving the chemical potential difference before estimating the
remaining proliferation terms in `L²`. Only the removed term needs the negative norm.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {d : Data n} {Ω : Set (E n)} {M A D B L : ℝ}
  {u v s t a b : E n → ℝ} {Du : Fin n → E n → ℝ}
local notation "ν" => volume.restrict Ω

/-- For two square-integrable phase fields taking values in `[-M,M]` almost everywhere,
the difference of the packed square-integrable treatment fields is bounded by `B A`
times the phase `L²` difference if the common intensity is essentially bounded by
`B ≥ 0` and the response has `C¹` control `A` on that range. -/
public lemma treatment_le {c : E n → ℝ} {F : ℝ → ℝ} (hf : Control F M A) (hb : 0 ≤ B)
    (hc : ∀ᵐ x ∂ν, |c x| ≤ B) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (hu' : ∀ᵐ x ∂ν, |u x| ≤ M) (hv' : ∀ᵐ x ∂ν, |v x| ≤ M)
    (h₁ : MemLp (fun x => c x * F (u x)) 2 ν) (h₂ : MemLp (fun x => c x * F (v x)) 2 ν) :
    ‖pack ν (fun x => c x * F (u x)) - pack ν (fun x => c x * F (v x))‖ ≤
      B * A * ‖pack ν u - pack ν v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_pack_sub h₁ h₂, coe_pack_sub hu hv, hu', hv', hc] with x hx hy hx' hy' hc'
  rw [hx, hy, ← mul_sub, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul hc' (hf.diff hx' hy') (abs_nonneg _) hb

private lemma reaction_scalar (hp : Control d.P M A) (hχ : 0 ≤ d.χ)
    {x y p q m k : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hq : |q| ≤ B) (hk : |k| ≤ L) :
    |proliferation d x p m - proliferation d y q k + d.P x * (m - k)| ≤
      A * (d.χ + (B + d.χ * (1 + M) + L)) * |x - y| + A * |p - q| := by
  have h₁ : |q + d.χ * (1 - y) - k| ≤ B + d.χ * (1 + M) + L := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hq ?_)) hk)
    rw [abs_mul, abs_of_nonneg hχ]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (by simp) hy)) hχ
  have h₂ : |p - q - d.χ * (x - y)| ≤ |p - q| + d.χ * |x - y| := by
    simpa only [abs_mul, abs_of_nonneg hχ] using abs_sub (p - q) (d.χ * (x - y))
  have ha := hp.nonneg
  rw [show proliferation d x p m - proliferation d y q k + d.P x * (m - k) =
    d.P x * (p - q - d.χ * (x - y)) + (d.P x - d.P y) * (q + d.χ * (1 - y) - k) by
      unfold proliferation; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ A * (|p - q| + d.χ * |x - y|) + A * |x - y| * (B + d.χ * (1 + M) + L) :=
          add_le_add (mul_le_mul (hp.value _ hx) h₂ (abs_nonneg _) ha)
            (mul_le_mul (hp.diff hx hy) h₁ (abs_nonneg _) (mul_nonneg ha (abs_nonneg _)))
    _ = _ := by ring

local notation "μ" => volume.restrict d.Ω

private lemma remainder_le (hp : Control d.P M A) (hχ : 0 ≤ d.χ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hs : MemLp s 2 μ) (ht : MemLp t 2 μ)
    (hu' : ∀ᵐ x ∂μ, |u x| ≤ M) (hv' : ∀ᵐ x ∂μ, |v x| ≤ M)
    (ht' : ∀ᵐ x ∂μ, |t x| ≤ B) (hb' : ∀ᵐ x ∂μ, |b x| ≤ L)
    (h₁ : MemLp (fun x => proliferation d (u x) (s x) (a x)) 2 μ)
    (h₂ : MemLp (fun x => proliferation d (v x) (t x) (b x)) 2 μ)
    (hf : MemLp (fun x => d.P (u x) * (a x - b x)) 2 μ) :
    ‖pack μ (fun x => proliferation d (u x) (s x) (a x)) -
      pack μ (fun x => proliferation d (v x) (t x) (b x)) +
      pack μ (fun x => d.P (u x) * (a x - b x))‖ ≤
      A * (d.χ + (B + d.χ * (1 + M) + L)) * ‖pack μ u - pack μ v‖ +
      A * ‖pack μ s - pack μ t‖ := by
  have ha := hp.nonneg
  apply norm_le_pair (by positivity) ha
  have he : ⇑(pack μ (fun x => d.P (u x) * (a x - b x))) =ᵐ[μ]
      (fun x => d.P (u x) * (a x - b x)) := by rw [pack_eq hf]; exact hf.coeFn_toLp
  filter_upwards [Lp.coeFn_add (pack μ (fun x => proliferation d (u x) (s x) (a x)) -
    pack μ (fun x => proliferation d (v x) (t x) (b x)))
      (pack μ (fun x => d.P (u x) * (a x - b x))), coe_pack_sub h₁ h₂, he,
    coe_pack_sub hu hv, coe_pack_sub hs ht, hu', hv', ht', hb'] with x h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0, Pi.add_apply, h1, h2, h3, h4]
  exact reaction_scalar hp hχ h5 h6 h7 h8

/-- On an open domain of finite measure with nonnegative chemotaxis, assume the two
square-integrable phases are bounded by `M ≥ 0`, the first has weak gradient bounded
componentwise by `D ≥ 0`, and proliferation has `C¹` coefficient control `A` on `[-M,M]`.
For square-integrable nutrient, potential and proliferation fields with the second
nutrient and potential bounded by `B,L ≥ 0`, respectively, the projected proliferation
difference is bounded by the two value differences and the projected potential difference.
All pointwise bounds are almost everywhere. -/
public theorem reaction_le [IsFiniteMeasure μ] (ho : IsOpen d.Ω)
    (hp : Control d.P M A) (hχ : 0 ≤ d.χ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hu : IsWeakGradient d.Ω u Du) (hv : MemLp v 2 μ) (hs : MemLp s 2 μ) (ht : MemLp t 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hD : 0 ≤ D) (hd : ∀ i, ∀ᵐ x ∂μ, |Du i x| ≤ D)
    (hu' : ∀ᵐ x ∂μ, |u x| ≤ M) (hv' : ∀ᵐ x ∂μ, |v x| ≤ M)
    (ht' : ∀ᵐ x ∂μ, |t x| ≤ B) (hb' : ∀ᵐ x ∂μ, |b x| ≤ L)
    (h₁ : MemLp (fun x => proliferation d (u x) (s x) (a x)) 2 μ)
    (h₂ : MemLp (fun x => proliferation d (v x) (t x) (b x)) 2 μ) :
    ‖J d.Ω (pack μ (fun x => proliferation d (u x) (s x) (a x)) -
      pack μ (fun x => proliferation d (v x) (t x) (b x)))‖ ≤
      A * (d.χ + (B + d.χ * (1 + M) + L)) * ‖pack μ u - pack μ v‖ +
      A * ‖pack μ s - pack μ t‖ +
      (n + 1 : ℝ) * (A + A * D) * ‖J d.Ω (pack μ a - pack μ b)‖ := by
  let p x := d.P (u x)
  let P := pack μ (fun x => p x * (a x - b x))
  let R := pack μ (fun x => proliferation d (u x) (s x) (a x)) -
    pack μ (fun x => proliferation d (v x) (t x) (b x))
  have hval : ∀ᵐ x ∂μ, |p x| ≤ A := hu'.mono fun _ hx => hp.value _ hx
  have hc := hp.chain ho hu hu' hD hd
  have hf : MemLp (fun x => p x * (a x - b x)) 2 μ :=
    (memLp_top_of_bound hc.1.1.aestronglyMeasurable A hval).mul (ha.sub hb)
  have hj := J_mul_le ho hc.1 hp.nonneg (mul_nonneg hp.nonneg hD) hval hc.2 (ha.sub hb)
  rw [pack_eq (ha.sub hb), MemLp.toLp_sub ha hb, ← pack_eq ha, ← pack_eq hb] at hj
  have hr := remainder_le hp hχ hM hB hL hu.1 hv hs ht hu' hv' ht' hb' h₁ h₂ hf
  calc ‖J d.Ω R‖ = ‖J d.Ω (R + P) - J d.Ω P‖ := by rw [map_add, add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((J_norm_le _).trans hr) hj)

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
