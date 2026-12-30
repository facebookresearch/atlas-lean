/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Taylor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination

/-!
# The adjoint identity for finite state increments

Pair the three increment equations with the adjoint. The time derivative of the phase is
paired directly with `p + β q`, not with a separate time derivative of `q`. Compare the resulting
cost formula with the second variation in a possibly different direction.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
noncomputable section

local notation "Q[" M "]" => volume.restrict (Model.Q M)
private abbrev Field := SpaceTime → ℝ
variable {M : Model} {c : CostData} {ū u k l : Control}
  {μb φb σb p q r x y z η ξ θ : SpaceTime → ℝ}

private def Total (M : Model) (f : Field) (a : ℝ) :=
  Integrable f Q[M] ∧ (∫ w in M.Q, f w) = a

private theorem Total.add {f g : Field} {a b : ℝ} (hf : Total M f a) (hg : Total M g b) :
    Total M (fun w => f w + g w) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Total.sub {f g : Field} {a b : ℝ} (hf : Total M f a) (hg : Total M g b) :
    Total M (fun w => f w - g w) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem Total.scale {f : Field} {a : ℝ} (hf : Total M f a) (b : ℝ) :
    Total M (fun w => b * f w) (b * a) := ⟨hf.1.const_mul b, by rw [integral_const_mul, hf.2]⟩

private theorem Total.change {f g : Field} {a b : ℝ} (hf : Total M f a)
    (hg : f =ᵐ[Q[M]] g) (h : a = b) : Total M g b :=
  ⟨hf.1.congr hg, (integral_congr_ae hg.symm).trans (hf.2.trans h)⟩

private theorem pair {f g : Field} (hf : MemLp f 2 Q[M]) (hg : MemLp g 2 Q[M]) :
    Total M (fun w => f w * g w) (∫ w in M.Q, f w * g w) := ⟨hf.integrable_mul hg, rfl⟩

/-- The integrand of the first variation in direction `k` at `ū` for a reference phase
and the chemical and nutrient adjoints. -/
@[expose] public def marginal (M : Model) (c : CostData) (ū : Control) (φb p r : SpaceTime → ℝ)
    (k : Control) (w : SpaceTime) : ℝ :=
  (-M.h (φb w) * p w + c.b₀ * ū.1 w) * k.1 w + (r w + c.b₀ * ū.2 w) * k.2 w

private def coeff (M : Model) (ū : Control) (μb φb σb p q r : Field) (w : SpaceTime) :=
  iteratedDeriv 2 M.F (φb w) * q w + deriv M.h (φb w) * ū.1 w * p w -
    deriv M.P (φb w) * M.coupling (μb w) (φb w) (σb w) * (p w - r w) +
    M.χ * M.P (φb w) * (p w - r w)

private def higher (M : Model) (c : CostData) (ū : Control) (μb φb σb p q r : Field)
    (k : Control) (x y z : Field) (w : SpaceTime) :=
  (p w - r w) * residual M.P (φb w) (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w) -
    p w * residual M.h (φb w) (ū.1 w) (y w) (k.1 w) -
    q w * residual (deriv M.F) (φb w) 1 (y w) 0 + c.b₁ / 2 * y w ^ 2

private def bending (M : Model) (c : CostData) (ū : Control) (μb φb σb p q r : Field)
    (k : Control) (x y z : Field) (w : SpaceTime) :=
  (p w - r w) * quadratic M.P (φb w) (M.coupling (μb w) (φb w) (σb w)) (y w) (M.mix x y z w) -
    p w * quadratic M.h (φb w) (ū.1 w) (y w) (k.1 w) -
    q w * quadratic (deriv M.F) (φb w) 1 (y w) 0 + c.b₁ / 2 * y w ^ 2

private theorem coefficient_mem (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb)
    (hū : MemLp ū.1 ⊤ Q[M]) (hp : MemLp p ⊤ Q[M]) (hq : MemLp q 2 Q[M])
    (hr : MemLp r ⊤ Q[M]) : MemLp (coeff M ū μb φb σb p q r) 2 Q[M] := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have hc := hy.2.2.2.1
  have hP := phase_bounded hM (hM.P_contDiff.continuous.comp_continuousOn hc)
  have hdP := phase_bounded hM ((hM.P_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hdh := phase_bounded hM ((hM.h_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hF := phase_bounded hM ((potential_continuous hM).1.comp hc hy.2.2.2.2)
  have hC : MemLp (fun w => M.coupling (μb w) (φb w) (σb w)) ⊤ Q[M] :=
    (hy.2.2.1.add (((memLp_const (1 : ℝ)).sub (phase_bounded hM hc)).const_mul M.χ)).sub hy.2.1
  have hpr : MemLp (p - r) 2 Q[M] := (hp.sub hr).mono_exponent le_top
  have hp₂ : MemLp p 2 Q[M] := hp.mono_exponent le_top
  exact (((hF.mul (r := 2) hq).add ((hdh.mul (r := ⊤) hū).mul (r := 2) hp₂)).sub
    ((hdP.mul (r := ⊤) hC).mul (r := 2) hpr)).add
    ((hP.const_mul M.χ).mul (r := 2) hpr)

private theorem phase_identity (hM : M.Assumptions) (hc : c.Assumptions M) (hb : c.b₂ = 0)
    (hy : M.IsStateSolution ū μb φb σb) (hū : MemLp ū.1 ⊤ Q[M])
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) {v L : Field} (hf : M.ZeroField y v L) :
    Total M (fun w => (p w + M.β * q w) * v w +
      (coeff M ū μb φb σb p q r w - c.b₁ * (φb w - c.targetQ w)) * y w -
      L w * q w + M.χ * L w * r w) 0 := by
  obtain ⟨⟨pt, rt, Lp, Lr, Dp, Dq, Dr, hp, hr, hp', hr', hq, hw, _⟩, hpB, hrB, _⟩ := ha
  obtain ⟨ht, d, hd⟩ := hf
  let A := fun w => p w + M.β * q w
  let B := coeff M ū μb φb σb p q r
  let t := fun w => φb w - c.targetQ w
  let F := fun i w => Dq i w - M.χ * Dr i w
  have hA : MemLp A 2 Q[M] := hp.1.add (hq.1.const_mul _)
  have hB : MemLp B 2 Q[M] := coefficient_mem hM hy hū hpB hq.1 hrB
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have htarget : MemLp t 2 Q[M] :=
    ((phase_bounded hM hy.2.2.2.1).mono_exponent (p := 2) le_top).sub hc.targetQ_memLp
  have hF (i) : MemLp (F i) 2 Q[M] := (hq.2.1 i).sub ((hr'.1.2.1 i).const_mul _)
  have hC : MemLp (fun w => B w - c.b₁ * t w) 2 Q[M] := hB.sub (htarget.const_mul _)
  have he := adjoint_test hM.domain hM.T_pos ht hd hA hC hF (by
    intro ψ hψ
    have h := hw ψ hψ
    rw [hb, zero_mul, add_zero] at h
    let D := fun (i : Fin 3) w => fderiv ℝ ψ w (EuclideanSpace.single i 1, 0)
    have hd' (i) : MemLp (D i) 2 Q[M] :=
      ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_fderiv_apply_subset ℝ _))
    have hj : MemLp ψ 2 Q[M] := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
    have hq' (i) : Integrable (fun w => Dq i w * D i w) Q[M] :=
      (hq.2.1 i).integrable_mul (hd' i)
    have hr'' (i) : Integrable (fun w => Dr i w * D i w) Q[M] :=
      (hr'.1.2.1 i).integrable_mul (hd' i)
    have hcoeff := (pair (M := M) hB hj).sub ((pair (M := M) htarget hj).scale c.b₁)
    have hg (i) : (∫ w in M.Q, F i w * D i w) = (∫ w in M.Q, Dq i w * D i w) -
        M.χ * ∫ w in M.Q, Dr i w * D i w := by
      simp only [F, sub_mul, mul_assoc]
      rw [integral_sub (hq' i) ((hr'' i).const_mul M.χ), integral_const_mul]
    rw [integral_finsetSum _ (fun i _ => hq' i), integral_finsetSum _ (fun i _ => hr'' i)] at h
    change (∫ w in M.Q, A w * fderiv ℝ ψ w (0, 1)) +
      (∫ w in M.Q, (B w - c.b₁ * t w) * ψ w) + ∑ i, ∫ w in M.Q, F i w * D i w = 0
    simp_rw [hg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [sub_mul, mul_assoc c.b₁, hcoeff.2]
    change (∫ w in M.Q, A w * fderiv ℝ ψ w (0, 1)) +
      (∑ i, ∫ w in M.Q, Dq i w * D i w) - M.χ * (∑ i, ∫ w in M.Q, Dr i w * D i w) +
      (∫ w in M.Q, B w * ψ w) = c.b₁ * ∫ w in M.Q, t w * ψ w at h
    linarith only [h])
  have hrq (i) : (∫ w in M.Q, F i w * d i w) = (∫ w in M.Q, d i w * Dq i w) -
      M.χ * ∫ w in M.Q, d i w * Dr i w := by
    symm
    exact (Total.change ((pair (M := M) (hd.1.2.1 i) (hq.2.1 i)).sub
      ((pair (M := M) (hd.1.2.1 i) (hr'.1.2.1 i)).scale M.χ)) (g := fun w => F i w * d i w)
        (.of_forall fun w => by unfold F; ring) rfl).2.symm
  have hqL := neumann_pair hM.domain hd hq
  have hrL := neumann_pair hM.domain hd hr'.1
  have HA := (pair (M := M) hA ht.2.1).add (pair (M := M) hC ht.1)
  have HL := (HA.sub (pair (M := M) hd.2.1 hq.1)).add ((pair (M := M) hd.2.1 hr.1).scale M.χ)
  refine HL.change (.of_forall fun w => by unfold A B t; ring) ?_
  change (∫ w in M.Q, A w * v w) + (∫ w in M.Q, (B w - c.b₁ * t w) * y w) +
    (∑ i, ∫ w in M.Q, F i w * d i w) = 0 at he
  simp_rw [hrq] at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  unfold Q at *
  linarith only [he, hqL, congrArg (fun x => M.χ * x) hrL]

private theorem transfer (hM : M.Assumptions) {v L pt Lp : Field}
    {D : Fin 3 → SpaceTime → ℝ} (h : M.ZeroField x v L)
    (ht : HasWeakTimeDerivTerminal M.Ω M.T p pt 0) (hL : HasNeumannLaplacian M.Ω M.T p D Lp)
    (a : ℝ) : Total M (fun w => a * (v w * p w + x w * pt w) +
      (Lp w * x w - L w * p w)) 0 := by
  obtain ⟨hx, D', hX⟩ := h
  have htime := time_pair hM.domain.isBounded hM.T_pos hx ht
  have h1 := neumann_pair hM.domain hL hX.1
  have h2 := neumann_pair hM.domain hX hL.1
  have he : (∫ w in M.Q, Lp w * x w) = ∫ w in M.Q, L w * p w := by
    unfold Q
    have hc (i) : (∫ w in cylinder M.Ω M.T, D i w * D' i w) =
        ∫ w in cylinder M.Ω M.T, D' i w * D i w := by simp only [mul_comm]
    simp_rw [hc] at h1
    linarith
  have h0 := ((pair (M := M) hx.2.1 ht.1).add (pair (M := M) hx.1 ht.2.1)).scale a
  refine (h0.add ((pair (M := M) hL.2.1 hx.1).sub (pair (M := M) hX.2.1 ht.1))).change
    EventuallyEq.rfl ?_
  rw [he, sub_self, add_zero]
  unfold Q
  rw [htime, neg_add_cancel, mul_zero]

private theorem adjoint_cancellation (hM : M.Assumptions) (hc : c.Assumptions M) (hb : c.b₂ = 0)
    (hy : M.IsStateSolution ū μb φb σb) (hū : MemLp ū.1 ⊤ Q[M])
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) (he : M.Increment ū μb φb σb k x y z) :
    Total M (fun w => -M.h (φb w) * p w * k.1 w + r w * k.2 w +
      (higher M c ū μb φb σb p q r k x y z w - c.b₁ / 2 * y w ^ 2) -
      c.b₁ * (φb w - c.targetQ w) * y w) 0 := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, hx, hy', hz, hs⟩ := he
  have hphase := phase_identity hM hc hb hy hū ha hy'
  obtain ⟨⟨pt, rt, Lp, Lr, Dp, Dq, Dr, hp, hr, hp', hr', _, _, hadj⟩, _⟩ := ha
  have h1 := transfer hM hx hp hp' M.α
  have h2 := transfer hM hz hr hr' 1
  refine ((hphase.add h1).add h2).change ?_ (by ring)
  filter_upwards [hs, hadj] with w hw ha'
  obtain ⟨h₁, h₂, h₃⟩ := hw
  obtain ⟨hpw, hrw⟩ := ha'
  simp only [Pi.sub_apply, zero_mul, add_zero, coeff, prodLin, drugLin, higher] at h₁ h₂ h₃ ⊢
  linear_combination p w * h₁ + q w * h₂ + r w * h₃ - x w * hpw - z w * hrw

private theorem cost_identity (hM : M.Assumptions) (hc : c.Assumptions M) (hb : c.b₂ = 0)
    (hy : M.IsStateSolution ū μb φb σb) (hū : MemLp ū.1 ⊤ Q[M]) (hū₂ : MemLp ū.2 ⊤ Q[M])
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) (he : M.Increment ū μb φb σb k x y z)
    (h₁ : MemLp k.1 2 Q[M]) (h₂ : MemLp k.2 2 Q[M]) (hcont : ContinuousOn y (closure M.Q)) :
    Total M (fun w => M.marginal c ū φb p r k w + higher M c ū μb φb σb p q r k x y z w)
      (M.cost c (φb + y) (ū + k) - M.cost c φb ū - c.b₀ / 2 * M.l2NormSq k) := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have hΩ : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr hM.domain.isBounded.measure_lt_top.ne
  have htarget : MemLp (fun z => φb z - c.targetQ z) 2 Q[M] :=
    ((phase_bounded hM hy.2.2.2.1).mono_exponent (p := 2) le_top).sub hc.targetQ_memLp
  have hY : MemLp y 2 Q[M] := ((phase_bounded hM hcont).mono_exponent le_top)
  have hu₁ : MemLp ū.1 2 Q[M] := hū.mono_exponent le_top
  have hu₂ : MemLp ū.2 2 Q[M] := hū₂.mono_exponent le_top
  have hT {f : Field} (h : ContinuousOn f (closure M.Q)) :
      MemLp (fun x => f (x, M.T)) 2 (volume.restrict M.Ω) := by
    have ho : IsOpen M.Ω := by
      obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
      rw [eq]; exact isOpen_lt hρ.continuous continuous_const
    rw [Q, cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne] at h
    have hf : ContinuousOn (fun x => f (x, M.T)) (closure M.Ω) := h.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hM.T_pos.le, le_rfl⟩
    obtain ⟨B, hB⟩ := hM.domain.isBounded.isCompact_closure.exists_bound_of_continuousOn hf
    apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet) B
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hB x (subset_closure hx)
  have hcost := cost_add (M := M) c (φ := φb) (u := ū) (k := k) htarget hY
    ((hT hy.2.2.2.1).sub hc.targetΩ_memLp) (hT hcont) hu₁ hu₂ h₁ h₂
  rw [hb, zero_mul, zero_mul] at hcost
  have ha' := adjoint_cancellation hM hc hb hy hū ha he
  have htr := (pair (M := M) htarget hY).scale c.b₁
  have hcontrol : Total M (fun w => ū.1 w * k.1 w + ū.2 w * k.2 w)
      (∫ w in M.Q, ū.1 w * k.1 w + ū.2 w * k.2 w) :=
    ⟨(hu₁.integrable_mul h₁).add (hu₂.integrable_mul h₂), rfl⟩
  have hs : Total M (fun w => y w ^ 2) (∫ w in M.Q, y w ^ 2) := ⟨hY.integrable_sq, rfl⟩
  refine (((ha'.add htr).add (hcontrol.scale c.b₀)).add (hs.scale (c.b₁ / 2))).change ?_ ?_
  · filter_upwards with w
    unfold marginal
    ring
  · unfold l2NormSq
    rw [hcost]
    ring

private theorem variation_identity (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb)
    (hū : MemLp ū.1 ⊤ Q[M]) (ha : M.IsAdjointSolution c ū μb φb σb p q r)
    (h₁ : MemLp l.1 2 Q[M]) {C : ℝ} (hresp : M.Response M.T η ξ θ C) :
    Total M (bending M c ū μb φb σb p q r l η ξ θ)
      ((M.secondVariation c ū μb φb σb p q r l η ξ θ - c.b₀ * M.l2NormSq l) / 2) := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hq, _⟩, hp, hr, _⟩ := ha
  have hc := hy.2.2.2.1
  have hP := phase_bounded hM ((hM.P_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hP₂ := phase_bounded hM ((hM.P_contDiff.continuous_iteratedDeriv 2
    (by norm_num)).comp_continuousOn hc)
  have hh := phase_bounded hM ((hM.h_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hh₂ := phase_bounded hM ((hM.h_contDiff.continuous_iteratedDeriv 2
    (by norm_num)).comp_continuousOn hc)
  have hF := phase_bounded hM ((potential_continuous hM).2.comp hc hy.2.2.2.2)
  have hC : MemLp (fun w => M.coupling (μb w) (φb w) (σb w)) ⊤ Q[M] :=
    (hy.2.2.1.add (((memLp_const (1 : ℝ)).sub (phase_bounded hM hc)).const_mul M.χ)).sub hy.2.1
  have hpr : MemLp (p - r) 2 Q[M] := (hp.sub hr).mono_exponent le_top
  have hp' : MemLp p 2 Q[M] := hp.mono_exponent le_top
  obtain ⟨he, hx, ht, _, hξ⟩ := hresp
  have hξ' : MemLp ξ ⊤ Q[M] := MemLp.of_bound hx.aestronglyMeasurable C hξ
  have hsq : MemLp (fun w => ξ w ^ 2) 2 Q[M] := by
    simp only [sq]; exact hξ'.mul hx
  let a := fun w => 2 * deriv M.P (φb w) * ξ w * (θ w - η w) * (p w - r w)
  let b := fun w => 2 * deriv M.h (φb w) * ξ w * l.1 w * p w
  let f := fun w => c.b₁ + iteratedDeriv 2 M.P (φb w) *
      M.coupling (μb w) (φb w) (σb w) * (p w - r w) -
      2 * M.χ * deriv M.P (φb w) * (p w - r w) - iteratedDeriv 2 M.h (φb w) * ū.1 w * p w -
      iteratedDeriv 3 M.F (φb w) * q w
  have fa : MemLp f 2 Q[M] := ((((memLp_const c.b₁).add
    ((hP₂.mul (r := ⊤) hC).mul (r := 2) hpr)).sub
    ((hP.const_mul (2 * M.χ)).mul (r := 2) hpr)).sub
    ((hh₂.mul (r := ⊤) hū).mul (r := 2) hp')).sub (hF.mul (r := 2) hq.1)
  have ha : Total M a (∫ w in M.Q, a w) :=
    ⟨(((hP.const_mul 2).mul (r := ⊤) hξ').mul (r := 2) (ht.sub he)).integrable_mul hpr, rfl⟩
  have hb : Total M b (∫ w in M.Q, b w) :=
    ⟨(((hh.const_mul 2).mul (r := ⊤) hξ').mul (r := 2) h₁).integrable_mul hp', rfl⟩
  refine (((ha.sub hb).add (pair (M := M) fa hsq)).scale (1 / 2)).change ?_ ?_
  · filter_upwards with w
    unfold a b f bending quadratic mix
    rw [iteratedDeriv_succ' (n := 2) (f := M.F)]
    ring
  · unfold secondVariation a b f
    ring

private def weight (c : CostData) (p q r : Field) (w : SpaceTime) :=
  |p w - r w| + |p w| + |q w| + |c.b₁ / 2|

private theorem weight_mem (hM : M.Assumptions) (ha : M.IsAdjointSolution c ū μb φb σb p q r) :
    MemLp (weight c p q r) 2 Q[M] := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  obtain ⟨⟨_, _, _, _, _, _, _, hp, hr, _, _, hq, _⟩, _⟩ := ha
  have h : MemLp (fun _ : SpaceTime => |c.b₁ / 2|) 2 Q[M] := memLp_const _
  exact (((hp.1.sub hr.1).abs.add hp.1.abs).add hq.1.abs).add h

private theorem lower_point (w : SpaceTime) :
    bending M c ū μb φb σb p q r l η ξ θ w ≤ higher M c ū μb φb σb p q r k x y z w +
      weight c p q r w * M.deviation ū μb φb σb k l x y z η ξ θ w := by
  have algebra (a b c d x y z t u v s r : ℝ) :
      a * u - b * v - c * s + d * r ≤ a * x - b * y - c * z + d * t +
        (|a| + |b| + |c| + |d|) * (|x - u| + |y - v| + |z - s| + |t - r|) := by
    let L := |a| + |b| + |c| + |d|
    have hm (a x : ℝ) (ha : |a| ≤ L) : a * x ≤ L * |x| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
    have h1 := hm a (u - x) (by unfold L; linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d])
    have h2 := hm b (y - v) (by unfold L; linarith [abs_nonneg a, abs_nonneg c, abs_nonneg d])
    have h3 := hm c (z - s) (by unfold L; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg d])
    have h4 := hm d (r - t) (by unfold L; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
    rw [abs_sub_comm] at h1 h4
    unfold L at *
    linarith only [h1, h2, h3, h4]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _

private theorem cost_lower (hM : M.Assumptions) (hc : c.Assumptions M) (hb : c.b₂ = 0)
    (hy : M.IsStateSolution ū μb φb σb) (hū : MemLp ū.1 ⊤ Q[M]) (hū₂ : MemLp ū.2 ⊤ Q[M])
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) (he : M.Increment ū μb φb σb k x y z)
    (h₁ : MemLp k.1 2 Q[M]) (h₂ : MemLp k.2 2 Q[M]) (hcont : ContinuousOn y (closure M.Q))
    (hl : MemLp l.1 2 Q[M]) {C : ℝ} (hresp : M.Response M.T η ξ θ C)
    (hmarg : Integrable (M.marginal c ū φb p r k) Q[M]) {e : Field} (hE : MemLp e 2 Q[M])
    (herr : ∀ᵐ w ∂Q[M], M.deviation ū μb φb σb k l x y z η ξ θ w ≤ e w) :
    M.cost c φb ū + (∫ w in M.Q, M.marginal c ū φb p r k w) +
      M.secondVariation c ū μb φb σb p q r l η ξ θ / 2 +
      c.b₀ / 2 * (M.l2NormSq k - M.l2NormSq l) ≤ M.cost c (φb + y) (ū + k) +
      lpNorm (weight c p q r) 2 Q[M] * lpNorm e 2 Q[M] := by
  have hcost := cost_identity hM hc hb hy hū hū₂ ha he h₁ h₂ hcont
  have hvar := variation_identity hM hy hū ha hl hresp
  have hm : Total M (M.marginal c ū φb p r k) (∫ w in M.Q, M.marginal c ū φb p r k w) :=
    ⟨hmarg, rfl⟩
  have hw := weight_mem hM ha
  have hleft := hm.add hvar
  have hright := hcost.add (pair (M := M) hw hE)
  have hle := integral_mono_ae hleft.1 hright.1 (by
    filter_upwards [herr] with w hh
    have hw' : 0 ≤ weight c p q r w := by unfold weight; positivity
    have h := (lower_point (M := M) (c := c) (ū := ū) (μb := μb) (φb := φb) (σb := σb)
      (p := p) (q := q) (r := r) (k := k) (l := l) (x := x) (y := y) (z := z)
      (η := η) (ξ := ξ) (θ := θ) w).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hh hw') _)
    exact (add_le_add_right h _).trans_eq (add_assoc _ _ _).symm)
  rw [hleft.2, hright.2] at hle
  have hCS : (∫ w in M.Q, weight c p q r w * e w) ≤
      lpNorm (weight c p q r) 2 Q[M] * lpNorm e 2 Q[M] := by
    have h := real_inner_le_norm (hw.toLp _) (hE.toLp _)
    rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm, L2.inner_def] at h
    refine (le_of_eq (integral_congr_ae ?_)).trans h
    filter_upwards [hw.coeFn_toLp, hE.coeFn_toLp] with w h1 h2
    simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial, h1, h2]
  linarith only [hle, hCS]

/-- Under the model and cost assumptions with zero terminal tracking weight, fix a reference
state and adjoint for an essentially bounded control `ū`. There are `C ≥ 1` and `ε > 0` such
that for every competing state at `u` and direction `l` the following holds. Suppose `k = u - ū`
and `l` are square integrable, `supNorm k ≤ ε`, `size l ≤ size k`, and the marginal integrand
is integrable. Some linearized solution at `l` gives a cost increment lower bound: the first
variation at `k` plus half the second variation at `l` plus `b₀/2` times the difference of
squared control norms at `k` and `l`, minus `C * size k * (size k ^ 2 + size (k - l))`. -/
public theorem compare_cost (hM : M.Assumptions) (hc : c.Assumptions M) (hb : c.b₂ = 0)
    (hy : M.IsStateSolution ū μb φb σb) (hū : MemLp ū.1 ⊤ Q[M]) (hū₂ : MemLp ū.2 ⊤ Q[M])
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ (u l : Control) (μ φ σ : SpaceTime → ℝ),
      let k := u - ū
      M.IsStateSolution u μ φ σ → MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] →
      M.supNorm k ≤ ENNReal.ofReal ε → MemLp l.1 2 Q[M] → MemLp l.2 2 Q[M] →
      M.size l ≤ M.size k → Integrable (M.marginal c ū φb p r k) Q[M] →
      ∃ η ξ θ : SpaceTime → ℝ, M.IsLinearizedSolution ū μb φb σb l η ξ θ ∧
        M.cost c φb ū + (∫ w in M.Q, M.marginal c ū φb p r k w) +
        M.secondVariation c ū μb φb σb p q r l η ξ θ / 2 +
          c.b₀ / 2 * (M.l2NormSq k - M.l2NormSq l) ≤ M.cost c φ u +
          C * M.size k * (M.size k ^ 2 + M.size (k - l)) := by
  obtain ⟨A⟩ := exists_tube hM hū hy
  obtain ⟨B, ε, hB, hε, hsep⟩ := separated_response hM hy A
  obtain ⟨D, hD, hlin⟩ := linear_response hM hy hū
  obtain ⟨K, hK, herr⟩ := deviation_majorant hM A (hB.trans (le_max_left B D))
  let W := lpNorm (weight c p q r) 2 Q[M]
  have hW : 0 ≤ W := lpNorm_nonneg
  refine ⟨1 + W * K, ε, le_add_of_nonneg_right (by positivity), hε, ?_⟩
  intro u l μ φ σ k hu hk₁ hk₂ hsmall hl₁ hl₂ hl hmarg
  obtain ⟨hI, hres⟩ := hsep u μ φ σ hu hk₁ hk₂ hsmall
  obtain ⟨η, ξ, θ, hη, hξ⟩ := hlin l hl₁ hl₂
  have hn : 0 ≤ M.size k := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hm : 0 ≤ M.size (k - l) := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have h₁ : B * M.size k ≤ max B D * M.size k := mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  have h₂ : D * M.size l ≤ max B D * M.size k :=
    mul_le_mul (le_max_right _ _) hl (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)
  have he : M.Increment ū μb φb σb k (μ - μb) (φ - φb) (σ - σb) := driven_expansion hy hu
  obtain ⟨e, he₂, heq, hbound⟩ := herr k l _ _ _ _ _ _ hk₁ hk₂ hl₁ hl₂ he
    (fun w hw => by simpa only [Pi.sub_apply, add_sub_cancel] using hI w hw)
    ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1.trans h₁,
      hres.2.2.2.2.mono fun _ h => h.trans h₁⟩ hη
    ⟨hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2.1.trans h₂, hξ.2.2.2.2.mono fun _ h => h.trans h₂⟩
  have hh := cost_lower hM hc hb hy hū hū₂ ha he hk₁ hk₂ (hu.2.2.2.1.sub hy.2.2.2.1)
    hl₁ hξ hmarg he₂ heq
  rw [add_sub_cancel, show ū + k = u by unfold k; abel] at hh
  refine ⟨η, ξ, θ, hη, hh.trans (add_le_add_right ?_ _)⟩
  refine (mul_le_mul_of_nonneg_left hbound hW).trans ?_
  linarith only [mul_nonneg hn (add_nonneg (sq_nonneg (M.size k)) hm)]

end
end Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
