/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.LinearTerms

/-! # The three variational identities as graph equations -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ} {u v : E n → ℝ} {Du Dv : Fin n → E n → ℝ}
local notation "ν" => volume.restrict Ω
local notation "τ" => volume.restrict (Ioo 0 T)

private lemma grad_integrable (hd : ∀ i, MemLp (Du i) 2 ν) (w : V Ω) :
    Integrable (fun x => ∑ i, Du i x * w.snd i x) ν := by
  exact integrable_finsetSum _ (f := fun i x => Du i x * w.snd i x) fun i _ =>
    (hd i).integrable_mul (Lp.memLp (w.snd i))

private lemma grad_sub (hu : IsWeakGradient Ω u Du) (hv : IsWeakGradient Ω v Dv)
    (χ : ℝ) (w : V Ω) :
    ⟪(jet Ω u Du - χ • jet Ω v Dv).snd, w.snd⟫ =
      ∫ x in Ω, ∑ i, (Du i x - χ * Dv i x) * w.snd i x := by
  have h₁ i := (hu.2 i).1
  have h₂ i := (hv.2 i).1
  rw [WithLp.sub_snd, WithLp.smul_snd, inner_sub_left, real_inner_smul_left,
    inner_gradient h₁ u w, inner_gradient h₂ v w, ← integral_const_mul,
    ← integral_sub (grad_integrable h₁ w) ((grad_integrable h₂ w).const_mul χ)]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma chemical_pair (hu : IsWeakGradient Ω u Du) (hv : MemLp v 2 ν)
    {f : E n → ℝ} (hf : MemLp f 2 ν) (χ : ℝ) (w : V Ω) :
    ⟪pack ν f - χ • pack ν v, w.fst⟫ + ⟪(jet Ω u Du).snd, w.snd⟫ =
      ∫ x in Ω, ((∑ i, Du i x * w.snd i x) + f x * w.fst x - χ * v x * w.fst x) := by
  have hi : Integrable (fun x => f x * w.fst x) ν := hf.integrable_mul (Lp.memLp w.fst)
  have hj : Integrable (fun x => v x * w.fst x) ν := hv.integrable_mul (Lp.memLp w.fst)
  have hk := grad_integrable (fun i => (hu.2 i).1) w
  rw [inner_sub_left, real_inner_smul_left, inner_value hf, inner_value hv,
    inner_gradient (fun i => (hu.2 i).1)]
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul χ)]
  have hs : Integrable (fun x => f x * w.fst x - χ * (v x * w.fst x)) ν := hi.sub (hj.const_mul χ)
  rw [← integral_add hs hk]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

private lemma reaction_pair (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) (w : H Ω) :
    ⟪pack ν u - pack ν v, w⟫ = ∫ x in Ω, (u x - v x) * w x := by
  rw [pack_eq hu, pack_eq hv, ← MemLp.toLp_sub, ← pack_eq (hu.sub hv)]
  exact inner_value (hu.sub hv) w

private lemma nutrient_pair [IsFiniteMeasure ν] (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (w : H Ω) :
    ⟪-pack ν u + (pack ν (fun _ => 1) - pack ν v), w⟫ =
      ∫ x in Ω, (-u x + (1 - v x)) * w x := by
  have hi : Integrable (fun x => u x * w x) ν := hu.integrable_mul (Lp.memLp w)
  have hj : Integrable (fun x => (1 - v x) * w x) ν :=
    ((memLp_const (1 : ℝ)).sub hv).integrable_mul (Lp.memLp w)
  rw [inner_add_left, inner_neg_left, inner_value hu, reaction_pair (memLp_const _) hv]
  have hn : Integrable (fun x => -(u x * w x)) ν := hi.neg
  rw [← integral_neg, ← integral_add hn hj]
  simp only [add_mul, neg_mul]

private lemma time_value {φ : ℝ → E n → ℝ} {Y : ℝ → H Ω} (hT : 0 < T)
    (hc : IsL2Continuous Ω T φ) (hy : MemLp Y 2 τ)
    (hi : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, pack ν (φ t) - pack ν (φ s) = ∫ r in s..t, Y r)
    (w : H Ω) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) :
    (∫ t in Ioo 0 T, θ t * ⟪Y t, w⟫) = -∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, φ t x * w x := by
  rw [← time_parts (u := fun t => pack ν (φ t)) hT (hy.integrable (by norm_num)) hi w hθ]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [inner_value (hc t (Ioo_subset_Icc_self ht)).1]

variable {d : Data n} {φ₀ σ₀ : E n → ℝ} {φ μ σ : ℝ → E n → ℝ}

/-- The projected phase, chemical potential and nutrient equations at one time. `Z`,
`U`, `S` are the respective jets, `Y,W` are the two time derivatives, `R` is the
proliferation term, `C` the treatment term, and `G` the derivative of the potential. -/
@[expose] public def Equations (χ : ℝ) (Z U S : V Ω) (Y W R C G : H Ω) : Prop :=
  J Ω Y + U - J Ω U.fst = J Ω (R - C) ∧
  J Ω (G - χ • S.fst) + Z - J Ω Z.fst = J Ω U.fst ∧
  J Ω W + (S - χ • Z) - J Ω (S - χ • Z).fst =
    J Ω (-R + (pack ν (fun _ => 1) - S.fst))

/-- Under the standing assumptions a strong solution whose proliferation, treatment
and potential derivative are square-integrable on the cylinder admits square-integrable
gradients and time derivatives realizing the integrated increments on `[0,T]` and all
three projected equations simultaneously for almost every time in `(0,T)`. -/
public theorem graph_equations (h : StandingAssumptions d)
    (hs : IsStrongSolution d φ₀ σ₀ φ μ σ)
    (hr : MemL2Q d.Ω d.T (fun t x => proliferation d (φ t x) (σ t x) (μ t x)))
    (hc : MemL2Q d.Ω d.T (fun t x => d.c t x * d.h (φ t x)))
    (hf : MemL2Q d.Ω d.T (fun t x => deriv d.F (φ t x))) :
    ∃ (Dφ Dμ Dσ : Fin n → ℝ → E n → ℝ) (Y W : ℝ → H d.Ω),
      IsL2H1 d.Ω d.T φ Dφ ∧ IsL2H1 d.Ω d.T μ Dμ ∧ IsL2H1 d.Ω d.T σ Dσ ∧
      MemLp Y 2 (volume.restrict (Ioo 0 d.T)) ∧ MemLp W 2 (volume.restrict (Ioo 0 d.T)) ∧
      (∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T, pack (volume.restrict d.Ω) (φ t) -
        pack (volume.restrict d.Ω) (φ s) = ∫ r in s..t, Y r) ∧
      (∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T, pack (volume.restrict d.Ω) (σ t) -
        pack (volume.restrict d.Ω) (σ s) = ∫ r in s..t, W r) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 d.T), Equations d.χ
        (jet d.Ω (φ t) (fun i => Dφ i t)) (jet d.Ω (μ t) (fun i => Dμ i t))
        (jet d.Ω (σ t) (fun i => Dσ i t)) (Y t) (W t)
        (pack (volume.restrict d.Ω) (fun x => proliferation d (φ t x) (σ t x) (μ t x)))
        (pack (volume.restrict d.Ω) (fun x => d.c t x * d.h (φ t x)))
        (pack (volume.restrict d.Ω) (fun x => deriv d.F (φ t x))) := by
  obtain ⟨Dφ, Dμ, Dσ, hφc, hσc, _, _, hφ, hμ, hσ, _, _, he⟩ := hs.1
  obtain ⟨Y, hY, hY'⟩ := hs.2.1.exists_path h.isOpen h.T_pos hφc
  obtain ⟨W, hW, hW'⟩ := hs.2.2.2.2.1.exists_path h.isOpen h.T_pos hσc
  refine ⟨Dφ, Dμ, Dσ, Y, W, hφ, hμ, hσ, hY, hW, hY', hW', ?_⟩
  let : IsFiniteMeasure (volume.restrict d.Ω) := ⟨by simpa using h.isBounded.measure_lt_top⟩
  let m := volume.restrict (Ioo 0 d.T)
  let p := pack (volume.restrict d.Ω)
  let Z t := jet d.Ω (φ t) (fun i => Dφ i t)
  let U t := jet d.Ω (μ t) (fun i => Dμ i t)
  let S t := jet d.Ω (σ t) (fun i => Dσ i t)
  have hj {u : ℝ → E n → ℝ} {Du : Fin n → ℝ → E n → ℝ} (hu : IsL2H1 d.Ω d.T u Du) :
      ∀ᵐ t ∂m, jet d.Ω (u t) (fun i => Du i t) ∈ graph d.Ω := hu.2.2.mono fun t ht =>
    (jet_mem_iff ht.1 (fun i => (ht.2 i).1)).mpr ht
  have hZ : MemLp Z 2 m := jet_mem hφ.1 hφ.2.1
  have hU : MemLp U 2 m := jet_mem hμ.1 hμ.2.1
  have hS : MemLp S 2 m := jet_mem hσ.1 hσ.2.1
  have hR := mem_pack hr.prod
  have hC := mem_pack hc.prod
  have hG := mem_pack hf.prod
  have hV := mem_pack hσ.1.prod
  have hX := mem_pack hμ.1.prod
  have hL : MemLp (fun t => S t - d.χ • Z t) 2 m := hS.sub (hZ.const_smul d.χ)
  have hL' : ∀ᵐ t ∂m, S t - d.χ • Z t ∈ graph d.Ω := (hj hσ).and (hj hφ) |>.mono
    fun t ht => (graph d.Ω).sub_mem ht.1 ((graph d.Ω).smul_mem _ ht.2)
  have hone : MemLp (fun _ => p (fun _ => 1)) 2 m := memLp_const _
  refine (balance hY (hR.sub hC) hU (hj hμ) ?_).and
    ((balance (hG.sub (hV.const_smul d.χ)) hX hZ (hj hφ) ?_).and
      (balance hW (hR.neg.add (hone.sub hV)) hL hL' ?_))
  · intro w hw θ hθ
    rw [time_value h.T_pos hφc hY hY' w.fst hθ]
    have e := (he θ hθ w.fst (fun i => w.snd i) (weak_of_mem hw)).1
    refine Eq.trans (congrArg₂ (· + ·) rfl (integral_congr_ae ?_))
      (e.trans (integral_congr_ae ?_))
    · filter_upwards [hμ.2.2] with t ht
      exact congrArg (θ t * ·) (inner_gradient (fun i => (ht.2 i).1) (μ t) w)
    · filter_upwards [ae_mem hr.prod, ae_mem hc.prod] with t ht ht'
      exact congrArg (θ t * ·) (reaction_pair ht ht' w.fst).symm
  · intro w hw θ hθ
    have e := (he θ hθ w.fst (fun i => w.snd i) (weak_of_mem hw)).2.1
    have hi := integrable_pair (hG.sub (hV.const_smul d.χ)) w.fst hθ
    have hj' : Integrable (fun t => θ t * ⟪(Z t).snd, w.snd⟫) m :=
      integrable_pair (hZ.continuousLinearMap_comp (sndL 2 ℝ _ _)) w.snd hθ
    rw [← integral_add hi hj']
    refine Eq.trans (integral_congr_ae ?_) (e.symm.trans (integral_congr_ae ?_))
    · filter_upwards [hφ.2.2, ae_mem hσ.1.prod, ae_mem hf.prod] with t ht hs' hf'
      exact (mul_add _ _ _).symm.trans (congrArg (θ t * ·) (chemical_pair ht hs' hf' d.χ w))
    · filter_upwards [ae_mem hμ.1.prod] with t ht
      exact congrArg (θ t * ·) (inner_value ht w.fst).symm
  · intro w hw θ hθ
    rw [time_value h.T_pos hσc hW hW' w.fst hθ]
    have e := (he θ hθ w.fst (fun i => w.snd i) (weak_of_mem hw)).2.2
    refine Eq.trans (congrArg₂ (· + ·) rfl (integral_congr_ae ?_))
      (e.trans (integral_congr_ae ?_))
    · filter_upwards [hσ.2.2, hφ.2.2] with t ht ht'
      exact congrArg (θ t * ·) (grad_sub ht ht' d.χ w)
    · filter_upwards [ae_mem hr.prod, ae_mem hσ.1.prod] with t ht ht'
      exact congrArg (θ t * ·) (nutrient_pair ht ht' w.fst).symm

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
