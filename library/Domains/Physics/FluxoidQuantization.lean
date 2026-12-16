/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.WindingNumber
public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fluxoid quantization along a current-free loop

Let `m, ℏ > 0` and `q ≠ 0`, let the wave function be continuously differentiable and nowhere zero on
an open set of `ℝᵈ` with `d ≥ 2`, and let the vector potential be continuous there. If the current
vanishes along a closed piecewise `C¹` loop in this set, then the vector potential along the loop
integrates to the change in a continuous lift of the phase, scaled by `ℏ / q`. For a spanning
surface of `C²` patches in three dimensions, with a `C¹` extension of the potential to an open
neighbourhood, Green's theorem gives the flux on each patch; opposite interior edges cancel in the
sum.

## References

- [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*
  (Vol. III, §21-5, Eq. (21.18); §21-7, Eqs. (21.26)–(21.29))][feynman2011lectures3].
-/

open Set Matrix MeasureTheory
open scoped BigOperators

namespace WantedExt.Physics

namespace FluxoidQuantization

@[expose] public def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

@[expose] public def edge (j : Fin 4) (s : ℝ) : ℝ × ℝ :=
  ![(s, 0), (1, s), (1 - s, 1), (0, 1 - s)] j

@[expose] public noncomputable def curl (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(fderiv ℝ A x (Pi.single 1 1)) 2 - (fderiv ℝ A x (Pi.single 2 1)) 1,
    (fderiv ℝ A x (Pi.single 2 1)) 0 - (fderiv ℝ A x (Pi.single 0 1)) 2,
    (fderiv ℝ A x (Pi.single 0 1)) 1 - (fderiv ℝ A x (Pi.single 1 1)) 0]

@[expose] public noncomputable def surfaceFlux (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∫ p in square,
    curl A (r i p) ⬝ᵥ
      (fderivWithin ℝ (r i) square p (1, 0) ⨯₃
        fderivWithin ℝ (r i) square p (0, 1))

@[expose] public def Spans (γ : ℝ → Fin 3 → ℝ) (V : Set (Fin 3 → ℝ))
    (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 2 (r i) square ∧ MapsTo (r i) square V) ∧
  InjOn γ (Ico 0 1) ∧
  ∃ σ : (Fin N × Fin 4) → Fin N × Fin 4,
    (∀ e, σ (σ e) = e) ∧
    (∀ e, σ e ≠ e → ∀ s ∈ Icc (0 : ℝ) 1,
      r e.1 (edge e.2 s) = r (σ e).1 (edge (σ e).2 (1 - s))) ∧
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∃ b : Fin n → Fin N × Fin 4, Function.Injective b ∧
        (∀ e, σ e = e ↔ e ∈ range b) ∧
        ∃ u : Fin n → ℝ → ℝ,
          (∀ i, ContDiffOn ℝ 1 (u i) (Icc 0 1) ∧
            StrictMonoOn (u i) (Icc 0 1) ∧ u i 0 = 0 ∧ u i 1 = 1) ∧
        ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
          r (b i).1 (edge (b i).2 (u i s)) =
            γ (t i.castSucc + (t i.succ - t i.castSucc) * s)

open Filter
open scoped Topology Real

-- Expand a linear map on a coordinate vector using the standard basis.
private theorem expand_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Fin d → ℝ) →L[ℝ] E) (v : Fin d → ℝ) : L v = ∑ j, v j • L (Pi.single j 1) := by
  calc
    L v = L (∑ j, v j • Pi.single j 1) := by
      apply congrArg L
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    _ = _ := by simp [map_sum]

private theorem curl_pair (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x u v : Fin 3 → ℝ) :
    curl A x ⬝ᵥ (u ⨯₃ v) = fderiv ℝ A x u ⬝ᵥ v - fderiv ℝ A x v ⬝ᵥ u := by
  rw [expand_apply (fderiv ℝ A x) u, expand_apply (fderiv ℝ A x) v]
  simp [curl, cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply]
  ring

private theorem square_unique : UniqueDiffOn ℝ square :=
  (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).prod (uniqueDiffOn_Icc zero_lt_one)

-- The directional derivative of a dot product, evaluated on a given tangent vector.
private theorem dot_deriv {s : Set (ℝ × ℝ)} {p z : ℝ × ℝ} (hs : UniqueDiffWithinAt ℝ s p)
    {f g : ℝ × ℝ → Fin 3 → ℝ} {F G : ℝ × ℝ →L[ℝ] (Fin 3 → ℝ)}
    (hf : HasFDerivWithinAt f F s p) (hg : HasFDerivWithinAt g G s p) :
    fderivWithin ℝ (fun y => f y ⬝ᵥ g y) s p z = F z ⬝ᵥ g p + f p ⬝ᵥ G z := by
  have h := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    ((hasFDerivWithinAt_pi'.mp hf i).mul (hasFDerivWithinAt_pi'.mp hg i))
  rw [show fderivWithin ℝ (fun y => f y ⬝ᵥ g y) s p = _ from h.fderivWithin hs]
  simp [dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]

-- The pullback of the line integrand evaluated on a constant coordinate direction.
private noncomputable def pull (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : ℝ × ℝ → Fin 3 → ℝ)
    (z p : ℝ × ℝ) : ℝ := A (r p) ⬝ᵥ fderivWithin ℝ r square p z

private theorem pull_smooth {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {r : ℝ × ℝ → Fin 3 → ℝ}
    {V : Set (Fin 3 → ℝ)} (hA : ContDiffOn ℝ 1 A V) (hr : ContDiffOn ℝ 2 r square)
    (hm : MapsTo r square V) (z : ℝ × ℝ) : ContDiffOn ℝ 1 (pull A r z) square := by
  have ha := hA.comp (hr.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) hm
  have hd : ContDiffOn ℝ 1 (fderivWithin ℝ r square) square := hr.fderivWithin square_unique le_rfl
  have hz := hd.clm_apply (g := fun _ => z) contDiffOn_const
  unfold pull
  exact ContDiffOn.sum fun i _ =>
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp_contDiffOn ha).mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp_contDiffOn hz)

private theorem pull_curl {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {r : ℝ × ℝ → Fin 3 → ℝ}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hr : ContDiffOn ℝ 2 r square)
    (hm : MapsTo r square V) {p : ℝ × ℝ} (hp : p ∈ square) :
    fderivWithin ℝ (pull A r (0, 1)) square p (1, 0) -
      fderivWithin ℝ (pull A r (1, 0)) square p (0, 1) =
      curl A (r p) ⬝ᵥ (fderivWithin ℝ r square p (1, 0) ⨯₃ fderivWithin ℝ r square p (0, 1)) := by
  let D := fderivWithin ℝ r square
  have hD : ContDiffOn ℝ 1 D square := hr.fderivWithin square_unique le_rfl
  have ha := ((hA.differentiableOn one_ne_zero _ (hm hp)).differentiableAt (hV.mem_nhds (hm hp))
    ).hasFDerivAt.comp_hasFDerivWithinAt p
      ((hr.differentiableOn (by decide) p hp).hasFDerivWithinAt)
  have hd := (hD.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have he (u v : ℝ × ℝ) : fderivWithin ℝ (pull A r v) square p u =
      fderiv ℝ A (r p) (D p u) ⬝ᵥ D p v + A (r p) ⬝ᵥ fderivWithin ℝ D square p u v := by
    have H := hd.clm_apply (hasFDerivWithinAt_const v (s := square) (x := p) (𝕜 := ℝ))
    unfold pull
    simpa [D, Function.comp_def] using dot_deriv (z := u) (square_unique p hp) ha H
  have hcl : p ∈ closure (interior square) := by
    simpa only [square, interior_prod_eq, interior_Icc, closure_prod_eq,
      closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] using hp
  have hsym := (hr p hp).isSymmSndFDerivWithinAt (by norm_num) square_unique hcl hp
  rw [he, he, curl_pair, hsym.eq (1, 0) (0, 1)]
  ring

-- Green's theorem for the pulled-back form on one square.
private theorem patch_green {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {r : ℝ × ℝ → Fin 3 → ℝ}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hr : ContDiffOn ℝ 2 r square)
    (hm : MapsTo r square V) :
    (∫ p in square, curl A (r p) ⬝ᵥ
      (fderivWithin ℝ r square p (1, 0) ⨯₃ fderivWithin ℝ r square p (0, 1))) =
      ((∫ s in (0 : ℝ)..1, pull A r (1, 0) (s, 0)) + ∫ s in (0 : ℝ)..1, pull A r (0, 1) (1, s)) -
      (∫ s in (0 : ℝ)..1, pull A r (1, 0) (s, 1)) - ∫ s in (0 : ℝ)..1, pull A r (0, 1) (0, s) := by
  let P := pull A r (1, 0)
  let Q := pull A r (0, 1)
  let D (f : ℝ × ℝ → ℝ) := fderivWithin ℝ f square
  have hP : ContDiffOn ℝ 1 P square := pull_smooth hA hr hm _
  have hQ : ContDiffOn ℝ 1 Q square := pull_smooth hA hr hm _
  have hsq : square = Icc ((0, 0) : ℝ × ℝ) (1, 1) := Icc_prod_Icc _ _ _ _
  have hnh {p : ℝ × ℝ} (h : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : square ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds h.1.1 h.1.2) (Icc_mem_nhds h.2.1 h.2.2)
  have hd {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f square) (z : ℝ × ℝ) :
      ContinuousOn (fun p => D f p z) square :=
    (hf.continuousOn_fderivWithin square_unique le_rfl).clm_apply continuousOn_const
  have hi : IntegrableOn (fun p => D Q p (1, 0) - D P p (0, 1)) square volume :=
    ((hd hQ (1, 0)).sub (hd hP (0, 1))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (fun p => -P p)
    (D Q) (fun p => -D P p) (0, 0) (1, 1) (by constructor <;> norm_num)
    (hsq ▸ hQ.continuousOn) (hsq ▸ hP.continuousOn.neg)
    (fun p hp => ((hQ.differentiableOn one_ne_zero p (mem_of_mem_nhds (hnh hp))).hasFDerivWithinAt
      ).hasFDerivAt (hnh hp))
    (fun p hp => (((hP.differentiableOn one_ne_zero p (mem_of_mem_nhds (hnh hp))).hasFDerivWithinAt
      ).hasFDerivAt (hnh hp)).neg) (by simpa only [← hsq, neg_apply,
        sub_eq_add_neg, Pi.sub_apply] using hi)
  rw [← hsq] at h
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  have hmeas : MeasurableSet square := (isClosed_Icc.prod isClosed_Icc).measurableSet
  rw [← setIntegral_congr_fun hmeas (fun p hp => pull_curl hV hA hr hm hp)]
  change (∫ p in square, D Q p (1, 0) - D P p (0, 1)) = _
  rw [h]
  dsimp only [P, Q]
  ring

private theorem edge_mem (j : Fin 4) : MapsTo (edge j) (Icc 0 1) square := by
  intro s hs
  fin_cases j <;> simp [edge, square, hs.1, hs.2]

private def tangent (j : Fin 4) : ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)] j

private theorem edge_deriv (j : Fin 4) (s : ℝ) : HasDerivAt (edge j) (tangent j) s := by
  fin_cases j
  · exact (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  · exact (hasDerivAt_const s (1 : ℝ)).prodMk (hasDerivAt_id s)
  · exact ((hasDerivAt_id s).const_sub 1).prodMk (hasDerivAt_const s (1 : ℝ))
  · exact (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_id s).const_sub 1)

private theorem patch_edges {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {r : ℝ × ℝ → Fin 3 → ℝ}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hr : ContDiffOn ℝ 2 r square)
    (hm : MapsTo r square V) :
    (∫ p in square, curl A (r p) ⬝ᵥ
      (fderivWithin ℝ r square p (1, 0) ⨯₃ fderivWithin ℝ r square p (0, 1))) =
      ∑ j, ∫ s in (0 : ℝ)..1, A (r (edge j s)) ⬝ᵥ derivWithin (r ∘ edge j) (Icc 0 1) s := by
  have he (j : Fin 4) : (∫ s in (0 : ℝ)..1, A (r (edge j s)) ⬝ᵥ
      derivWithin (r ∘ edge j) (Icc 0 1) s) =
        ∫ s in (0 : ℝ)..1, pull A r (tangent j) (edge j s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hd := (hr.differentiableOn (by decide) _ (edge_mem j hs)).hasFDerivWithinAt
    have h := (hd.comp_hasDerivWithinAt s (edge_deriv j s).hasDerivWithinAt
      (edge_mem j)).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    simp only [h, pull]
  rw [patch_green hV hA hr hm]
  simp_rw [he]
  rw [Fin.sum_univ_four]
  have hneg (z p : ℝ × ℝ) : pull A r (-z) p = -pull A r z p := by simp [pull]
  change _ = (∫ s in (0 : ℝ)..1, pull A r (1, 0) (s, 0)) +
    (∫ s in (0 : ℝ)..1, pull A r (0, 1) (1, s)) +
    (∫ s in (0 : ℝ)..1, pull A r (-1, 0) (1 - s, 1)) +
    ∫ s in (0 : ℝ)..1, pull A r (0, -1) (0, 1 - s)
  simp only [show ((-1, 0) : ℝ × ℝ) = -(1, 0) by simp,
    show ((0, -1) : ℝ × ℝ) = -(0, 1) by simp, hneg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => pull A r (1, 0) (t, 1)) 1,
    intervalIntegral.integral_comp_sub_left (fun t => pull A r (0, 1) (0, t)) 1]
  simp only [sub_zero, sub_self]
  ring

-- A C¹ coordinate change, including an orientation reversal, in a line integral.
private theorem change_line {d : ℕ} {a b : ℝ} (hab : a < b)
    {A : (Fin d → ℝ) → Fin d → ℝ} {c g : ℝ → Fin d → ℝ} {v : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hAc : ContinuousOn (A ∘ c) (Icc 0 1))
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hvmap : MapsTo v (Icc a b) (Icc 0 1))
    (hg : EqOn g (c ∘ v) (Icc a b)) :
    IntervalIntegrable (fun t => A (g t) ⬝ᵥ deriv g t) volume a b ∧
      (∫ t in a..b, A (g t) ⬝ᵥ deriv g t) =
        ∫ s in v a..v b, A (c s) ⬝ᵥ derivWithin c (Icc 0 1) s := by
  let f := fun s => A (c s) ⬝ᵥ derivWithin c (Icc 0 1) s
  let v' := derivWithin v (Icc a b)
  have hfc : ContinuousOn f (Icc 0 1) := by
    have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    exact continuousOn_finsetSum _ fun j _ => ((continuous_apply j).comp_continuousOn hAc).mul
      ((continuous_apply j).comp_continuousOn hd)
  have hvc : ContinuousOn v' (Icc a b) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hD : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t := fun t ht =>
    ((hv.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have heq : EqOn (fun t => A (g t) ⬝ᵥ deriv g t) (fun t => f (v t) * v' t) (Ioo a b) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hnh := Icc_mem_nhds ht.1 ht.2
    have hcv := ((hc.differentiableOn one_ne_zero _ (hvmap ht')).hasDerivWithinAt.scomp t
      ((hD t ht).hasDerivWithinAt) hvmap).hasDerivAt hnh
    have hgg := hcv.congr_of_eventuallyEq (hg.eventuallyEq_of_mem hnh)
    change A (g t) ⬝ᵥ deriv g t = f (v t) * v' t
    rw [hgg.deriv, hg ht']
    simp only [Function.comp_apply, dotProduct_smul, smul_eq_mul, f, mul_comm]
  have hcont := (hfc.comp hv.continuousOn hvmap).mul hvc
  constructor
  · exact (hcont.intervalIntegrable_of_Icc hab.le).congr_uIoo (by
      rw [uIoo_of_le hab.le]; exact heq.symm)
  · refine (intervalIntegral.integral_congr_Ioo_of_le hab.le heq).trans ?_
    apply intervalIntegral.integral_comp_mul_deriv'' (f := v) (g := f) (f' := v')
    · simpa only [uIcc_of_le hab.le] using hv.continuousOn
    · simpa only [min_eq_left hab.le, max_eq_right hab.le] using
        fun t ht => (hD t ht).hasDerivWithinAt (s := Ioi t)
    · simpa only [uIcc_of_le hab.le] using hvc
    · rw [uIcc_of_le hab.le]; exact hfc.mono hvmap.image_subset

-- The derivatives within the parameter interval agree with ordinary derivatives in its interior.
private theorem line_eq_within {d : ℕ} (A : (Fin d → ℝ) → Fin d → ℝ) (c : ℝ → Fin d → ℝ) :
    (∫ s in (0 : ℝ)..1, A (c s) ⬝ᵥ deriv c s) =
      ∫ s in (0 : ℝ)..1, A (c s) ⬝ᵥ derivWithin c (Icc 0 1) s := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private theorem edge_smooth (j : Fin 4) : ContDiff ℝ 1 (edge j) := by
  fin_cases j
  · exact (contDiff_id.prodMk contDiff_const : ContDiff ℝ 1 fun s : ℝ => (s, (0 : ℝ)))
  · exact (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 fun s : ℝ => ((1 : ℝ), s))
  · exact ((contDiff_const.sub contDiff_id).prodMk contDiff_const :
      ContDiff ℝ 1 fun s : ℝ => (1 - s, (1 : ℝ)))
  · exact (contDiff_const.prodMk (contDiff_const.sub contDiff_id) :
      ContDiff ℝ 1 fun s : ℝ => ((0 : ℝ), 1 - s))

-- Rescale a partition interval to the unit interval and then apply its edge parametrization.
private theorem boundary_piece {a b : ℝ} (hab : a < b)
    {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {c g : ℝ → Fin 3 → ℝ} {u : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hAc : ContinuousOn (A ∘ c) (Icc 0 1))
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hmono : StrictMonoOn u (Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hmatch : ∀ s ∈ Icc (0 : ℝ) 1, c (u s) = g (a + (b - a) * s)) :
    IntervalIntegrable (fun t => A (g t) ⬝ᵥ deriv g t) volume a b ∧
      (∫ t in a..b, A (g t) ⬝ᵥ deriv g t) =
        ∫ s in (0 : ℝ)..1, A (c s) ⬝ᵥ derivWithin c (Icc 0 1) s := by
  let v := fun t => (t - a) / (b - a)
  have hd := sub_pos.mpr hab
  have hv : MapsTo v (Icc a b) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (sub_le_sub_right ht.2 _)⟩
  have hu' : MapsTo u (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1,
     h1 ▸ hmono.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2⟩
  have hcv : ContDiff ℝ 1 v := by dsimp [v]; fun_prop
  have hm : EqOn g (c ∘ (u ∘ v)) (Icc a b) := by
    intro t ht
    have he : a + (b - a) * v t = t := by dsimp [v]; field_simp; ring
    simpa only [he, Function.comp_apply] using (hmatch (v t) (hv ht)).symm
  simpa only [Function.comp_apply, v, sub_self, zero_div, div_self hd.ne', h0, h1] using
    change_line hab hc hAc (hu.comp hcv.contDiffOn hv) (hu'.comp hv) hm

-- The sum over all oriented edges keeps precisely the unpaired edges.
private theorem sum_fixed_edges {E : Type*} [Fintype E] {n : ℕ} {σ : E → E} {b : Fin n → E}
    (hσ : Function.Involutive σ) (hb : Function.Injective b)
    (hf : ∀ e, σ e = e ↔ e ∈ range b) (L : E → ℝ) (hL : ∀ e, σ e ≠ e → L e = -L (σ e)) :
    ∑ e, L e = ∑ i, L (b i) := by
  classical
  have he (e : E) : L e + L (σ e) = if e ∈ Finset.univ.image b then L e + L e else 0 := by
    have hmem : e ∈ Finset.univ.image b ↔ e ∈ range b := by simp [Set.mem_range]
    by_cases h : σ e = e
    · rw [ite_eq_left (hmem.mpr ((hf e).mp h)), h]
    · rw [ite_eq_right (fun he => h ((hf e).mpr (hmem.mp he))), hL e h, neg_add_cancel]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => he e)
  have hi : Finset.univ.filter (· ∈ Finset.univ.image b) = Finset.univ.image b := by ext; simp
  rw [Finset.sum_add_distrib, hσ.bijective.sum_comp L, ← Finset.sum_filter, hi,
    Finset.sum_image hb.injOn, Finset.sum_add_distrib] at hs
  linarith

private theorem sum_intervals {f : ℝ → ℝ} {n : ℕ} (t : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, IntervalIntegrable f volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin n, ∫ x in t i.castSucc..t i.succ, f x) = ∫ x in t 0..t (Fin.last n), f x := by
  let p (k : ℕ) := t ⟨min k n, by omega⟩
  have hcast (i : Fin n) : p i.val = t i.castSucc := by
    apply congrArg t; apply Fin.ext; exact min_eq_left i.isLt.le
  have hsucc (i : Fin n) : p (i.val + 1) = t i.succ := by
    apply congrArg t; apply Fin.ext; exact min_eq_left (Nat.succ_le_of_lt i.isLt)
  have hzero : p 0 = t 0 := by apply congrArg t; apply Fin.ext; simp
  have hlast : p n = t (Fin.last n) := by apply congrArg t; apply Fin.ext; simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (f := f)
    (n := n) (fun k hk => by rw [hcast ⟨k, hk⟩, hsucc ⟨k, hk⟩]; exact h ⟨k, hk⟩)
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [hcast, hsucc, hzero, hlast] using hsum

-- Interior edges cancel in pairs; the unpaired edges traverse the partition of the boundary.
private theorem glue_edges {N : ℕ} {r : Fin N → ℝ × ℝ → Fin 3 → ℝ} {V : Set (Fin 3 → ℝ)}
    {g : ℝ → Fin 3 → ℝ} {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (hA : ContinuousOn A V)
    (hspan : Spans g V N r) :
    (∑ i, ∑ j, ∫ s in (0 : ℝ)..1, A (r i (edge j s)) ⬝ᵥ
      derivWithin (r i ∘ edge j) (Icc 0 1) s) = ∫ t in (0 : ℝ)..1, A (g t) ⬝ᵥ deriv g t := by
  obtain ⟨hr, _, σ, hσ, hm, n, _, t, ht, ht0, ht1, b, hb, hf, u, hu, hm'⟩ := hspan
  let c (e : Fin N × Fin 4) := r e.1 ∘ edge e.2
  let L (e : Fin N × Fin 4) := ∫ s in (0 : ℝ)..1, A (c e s) ⬝ᵥ derivWithin (c e) (Icc 0 1) s
  have hC (e) : ContDiffOn ℝ 1 (c e) (Icc 0 1) :=
    ((hr e.1).1.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp (edge_smooth _).contDiffOn
      (edge_mem _)
  have hAc (e) : ContinuousOn (A ∘ c e) (Icc 0 1) :=
    hA.comp (hC e).continuousOn ((hr e.1).2.comp (edge_mem _))
  have hrev (e) (hne : σ e ≠ e) : L e = -L (σ e) := by
    have hm1 : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have hv : ContDiff ℝ 1 (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
    have h := (change_line zero_lt_one (hC (σ e)) (hAc _) hv.contDiffOn hm1 (g := c e)
      (hm e hne)).2
    rw [line_eq_within, sub_zero, sub_self, intervalIntegral.integral_symm (0 : ℝ) 1] at h
    exact h
  have hp (i : Fin n) := boundary_piece (ht i.castSucc_lt_succ) (hC (b i)) (hAc (b i))
    (hu i).1 (hu i).2.1 (hu i).2.2.1 (hu i).2.2.2 (hm' i)
  calc
    _ = ∑ e, L e := (Fintype.sum_prod_type L).symm
    _ = ∑ i, L (b i) := sum_fixed_edges hσ hb hf L hrev
    _ = ∑ i : Fin n, ∫ x in t i.castSucc..t i.succ, A (g x) ⬝ᵥ deriv g x :=
      Finset.sum_congr rfl fun i _ => (hp i).2.symm
    _ = _ := by simpa only [ht0, ht1] using sum_intervals t fun i => (hp i).1

-- A continuous lift of the phase has logarithmic derivative away from zeros.
private theorem lift_deriv {z : ℝ → ℂ} {F : ℝ → ℝ} {t : ℝ} {v : ℂ}
    (hF : Continuous F) (hz : ∀ s, z s ≠ 0) (hlift : ∀ s, (F s : Real.Angle) = (z s).arg)
    (hd : HasDerivAt z v t) : HasDerivAt F (v / z t).im t := by
  have hsmall : ∀ᶠ s in 𝓝 t, F s - F t ∈ Ioo (-π) π :=
    (hF.continuousAt.sub_const (F t)).eventually
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  have heq : F =ᶠ[𝓝 t] fun s => (Complex.log (z s / z t)).im + F t := by
    filter_upwards [hsmall] with s hs
    have hcoe : (↑(F s - F t) : Real.Angle) = (Complex.arg (z s / z t) : Real.Angle) := by
      rw [Real.Angle.coe_sub, hlift, hlift, Complex.arg_div_coe_angle (hz s) (hz t)]
    have h := congrArg Real.Angle.toReal hcoe
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hs.1, hs.2.le⟩,
      Complex.arg_coe_angle_toReal_eq_arg] at h
    rw [Complex.log_im]; linarith
  have h1 : z t / z t ∈ Complex.slitPlane := by simp [hz t]
  have h := (hd.div_const (z t)).clog_real h1
  have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa [hz t, Function.comp_def] using h'.add_const (F t)

-- The zero-current equation is the phase-gradient identity in each coordinate.
private theorem current_coord {d : ℕ} {m ℏ q : ℝ} {ψ : (Fin d → ℝ) → ℂ}
    {A : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ} (hm : 0 < m) (hn : ψ x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) (h : ProbabilityCurrentContinuity.current m ℏ q
      (fun p => A p.2) (fun p => ψ p.2) (0, x) = 0) (j : Fin d) :
    ℏ * (fderiv ℝ ψ x (Pi.single j 1) / ψ x).im = q * A x j := by
  have hc := congrFun h j
  rw [ProbabilityCurrentContinuity.current_apply, hψ.lineDeriv_eq_fderiv] at hc
  have hnum := (div_eq_zero_iff.mp hc).resolve_right hm.ne'
  rw [Complex.div_im, ← sub_div, ← mul_div_assoc,
    div_eq_iff (by simpa using hn : Complex.normSq (ψ x) ≠ 0)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply] at hnum ⊢
  linarith only [hnum]

-- Integrate a primitive one smooth piece at a time; degenerate pieces contribute zero.
private theorem integrate_pieces {d : ℕ} {x : Fin d → ℝ} {γ : Path x x}
    {A : (Fin d → ℝ) → Fin d → ℝ} {F : ℝ → ℝ} (hγ : γ.IsPiecewiseC1) (hF : Continuous F)
    (hc : Continuous (A ∘ γ.extend)) (hd : ∀ t, DifferentiableAt ℝ γ.extend t →
      HasDerivAt F (A (γ.extend t) ⬝ᵥ deriv γ.extend t) t) :
    (∫ t in (0 : ℝ)..1, A (γ.extend t) ⬝ᵥ deriv γ.extend t) = F 1 - F 0 := by
  obtain ⟨n, p, hm, h0, h1, hC⟩ := hγ
  let J := fun t => A (γ.extend t) ⬝ᵥ deriv γ.extend t
  have he (k) (hk : k < n) : IntervalIntegrable J volume (p k) (p (k + 1)) ∧
      (∫ t in p k..p (k + 1), J t) = F (p (k + 1)) - F (p k) := by
    rcases (hm (Nat.le_succ k)).lt_or_eq with h | h
    · have hder := (hC k hk).continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl
      have hcont : ContinuousOn (fun t => A (γ.extend t) ⬝ᵥ
          derivWithin γ.extend (Icc (p k) (p (k + 1))) t) (Icc (p k) (p (k + 1))) :=
        continuousOn_finsetSum _ fun j _ => ((continuous_apply j).comp hc).continuousOn.mul
          ((continuous_apply j).comp_continuousOn hder)
      have hi : IntervalIntegrable J volume (p k) (p (k + 1)) :=
        (hcont.intervalIntegrable_of_Icc h.le).congr_uIoo (by
          rw [uIoo_of_le h.le]; intro t ht
          simp only [J, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)])
      exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hF.continuousOn
        (fun t ht => hd t (((hC k hk).differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)
          ).differentiableAt (Icc_mem_nhds ht.1 ht.2))) hi⟩
    · simp [h]
  have hi := intervalIntegral.sum_integral_adjacent_intervals fun k hk => (he k hk).1
  rw [← h0, ← h1, ← hi]
  calc
    _ = ∑ k ∈ Finset.range n, (F (p (k + 1)) - F (p k)) := Finset.sum_congr rfl fun k hk =>
      (he k (Finset.mem_range.mp hk)).2
    _ = _ := Finset.sum_range_sub (F ∘ p) n

-- Extend the coordinate identities linearly to any tangent vector of the loop.
private theorem current_direction {d : ℕ} {m ℏ q : ℝ} {ψ : (Fin d → ℝ) → ℂ}
    {A : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ} (hm : 0 < m) (hn : ψ x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ x) (h : ProbabilityCurrentContinuity.current m ℏ q
      (fun p => A p.2) (fun p => ψ p.2) (0, x) = 0) (v : Fin d → ℝ) :
    ℏ * (fderiv ℝ ψ x v / ψ x).im = q * (A x ⬝ᵥ v) := by
  let T := Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ) (ψ x)⁻¹).comp (fderiv ℝ ψ x))
  have he (y : Fin d → ℝ) : T y = (fderiv ℝ ψ x y / ψ x).im := by simp [T, div_eq_inv_mul]
  have hv := expand_apply T v
  simp only [he, smul_eq_mul] at hv
  rw [hv, Finset.mul_sum, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination v j * current_coord hm hn hψ h j

-- Integrate the derivative of the lifted phase to identify the winding number, not just an integer.
private theorem phase_integral {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {m ℏ q : ℝ} (hm : 0 < m) (hℏ : 0 < ℏ) (hq : q ≠ 0)
    {ψ : (Fin d → ℝ) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hn : ∀ x ∈ U, ψ x ≠ 0) {A : (Fin d → ℝ) → Fin d → ℝ} (hA : ContinuousOn A U)
    {x : Fin d → ℝ} (γ : Path x x) (hUγ : ∀ s, γ s ∈ U) (hγ : γ.IsPiecewiseC1)
    (hJ : ∀ s, ProbabilityCurrentContinuity.current m ℏ q (fun p => A p.2) (fun p => ψ p.2)
      (0, γ s) = 0) :
    letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    ∃ η : Path ((ψ x).arg : AddCircle (2 * π)) ((ψ x).arg : AddCircle (2 * π)),
      (∀ s, η s = ((ψ (γ s)).arg : Real.Angle)) ∧
      (∫ t in (0 : ℝ)..1, A (γ.extend t) ⬝ᵥ deriv γ.extend t) =
        (2 * π * ℏ / q) * (AddCircle.windingNumber (.of (.mk η)) : ℝ) := by
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let η : Path ((ψ x).arg : AddCircle (2 * π)) ((ψ x).arg : AddCircle (2 * π)) := {
    toFun := fun s => (Complex.arg (ψ (γ s)) : AddCircle (2 * π))
    continuous_toFun := by
      change Continuous (((↑) ∘ Complex.arg : ℂ → Real.Angle) ∘ (ψ ∘ γ))
      exact continuous_iff_continuousAt.mpr fun s =>
        (Complex.continuousAt_arg_coe_angle (hn _ (hUγ s))).comp (f := ψ ∘ γ)
          (hψ.continuousOn.comp_continuous γ.continuous hUγ).continuousAt
    source' := by simp
    target' := by simp }
  obtain ⟨f, hf, _⟩ := (AddCircle.isCoveringMap_coe (2 * π)).exists_path_lifts η.toContinuousMap
    (ψ x).arg η.source
  let F := IccExtend zero_le_one (f : unitInterval → ℝ)
  have hcF : Continuous F := f.continuous.Icc_extend'
  have hl (t : ℝ) : (F t : Real.Angle) = (ψ (γ.extend t)).arg :=
    congrFun hf (projIcc 0 1 zero_le_one t)
  have hmem (t : ℝ) : γ.extend t ∈ U := hUγ (projIcc 0 1 zero_le_one t)
  let B := fun x => (q / ℏ) • A x
  have H : ∀ t, DifferentiableAt ℝ γ.extend t →
      HasDerivAt F (B (γ.extend t) ⬝ᵥ deriv γ.extend t) t := by
    intro t ht
    have hψt := (hψ.differentiableOn one_ne_zero _ (hmem t)).differentiableAt
      (hU.mem_nhds (hmem t))
    have hz := hψt.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
    refine (lift_deriv hcF (fun s => hn _ (hmem s)) hl hz).congr_deriv ?_
    have hc := current_direction hm (hn _ (hmem t)) hψt (hJ (projIcc 0 1 zero_le_one t))
      (deriv γ.extend t)
    simp only [B, smul_dotProduct, smul_eq_mul]
    field_simp [hℏ.ne']; linear_combination hc
  have hi := integrate_pieces (A := B) hγ hcF
    ((hA.comp_continuous γ.continuous_extend hmem).const_smul (q / ℏ)) H
  have h0 : F 0 = f 0 := IccExtend_left _ _
  have h1 : F 1 = f 1 := IccExtend_right _ _
  simp only [B, smul_dotProduct, smul_eq_mul, intervalIntegral.integral_const_mul, h0, h1] at hi
  refine ⟨η, fun _ => rfl, ?_⟩
  have hw := AddCircle.windingNumber_eq_div (p := 2 * π) η f hf
  calc
    _ = (ℏ / q) * (f 1 - f 0) := by rw [← hi]; field_simp
    _ = (2 * π * ℏ / q) * ((f 1 - f 0) / (2 * π)) := by field_simp [Real.pi_ne_zero]
    _ = _ := congrArg ((2 * π * ℏ / q) * ·) hw.symm

end FluxoidQuantization

/-- **Fluxoid quantization along a current-free loop.**
Let `d ≥ 2`, let `U ⊆ ℝᵈ` be open, and let `m, ℏ > 0` and `q ≠ 0`.
Let `ψ` be continuously differentiable and nowhere zero on `U`, let `A` be continuous on `U`,
and let `γ : [0,1] → U` be a closed piecewise continuously differentiable curve.
Use the prerequisite's probability current with time-independent fields. If this current
vanishes everywhere on `γ`, then `∮γ A · dℓ = (2πℏ/q) w`, where `w : ℤ` is Mathlib's winding
number of the phase loop `s ↦ arg (ψ (γ s))` in `ℝ/(2πℤ)`.

In dimension three, suppose `A` extends to a continuously differentiable field `A'` on an
open set `V` containing `U` and a compact oriented surface. Then its magnetic flux is also
`(2πℏ/q) w`. Here a piecewise smooth surface is represented by finitely many `C²` patches
`rᵢ : [0,1]² → ℝ³`, with orientation `∂₁rᵢ × ∂₂rᵢ`. Interior edges are paired with reversed
parametrizations; the remaining edges, in order, are exactly one traversal of the simple
boundary `γ`, using increasing `C¹` reparametrizations fixing `0` and `1` on each interval
of a finite partition of `[0,1]`. Flux is the sum of the Lebesgue integrals of
`curl A' (rᵢ) · (∂₁rᵢ × ∂₂rᵢ)` over the squares. The surface need not lie in `U`.
Feynman, Leighton and Sands derive flux quantization for a current-free path inside a
superconducting ring. The source does not state the arbitrary-dimensional circulation result
or the finite-patch surface formulation in this generality.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-5 and 21-7,
https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S7. -/
public theorem fluxoid_quantization
    (d : ℕ) (hd : 2 ≤ d) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (hq : q ≠ 0)
    (ψ : (Fin d → ℝ) → ℂ) (hψ : ContDiffOn ℝ 1 ψ U)
    (hψne : ∀ x ∈ U, ψ x ≠ 0)
    (A : (Fin d → ℝ) → Fin d → ℝ) (hA : ContinuousOn A U)
    (x₀ : Fin d → ℝ) (γ : Path x₀ x₀)
    (hγU : ∀ s : unitInterval, γ s ∈ U)
    (hγ : γ.IsPiecewiseC1)
    (hJ : ∀ s : unitInterval,
      ProbabilityCurrentContinuity.current m ℏ q (fun p => A p.2) (fun p => ψ p.2)
        (0, γ s) = 0) :
    letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
    ∃ η : Path (Complex.arg (ψ x₀) : AddCircle (2 * Real.pi))
        (Complex.arg (ψ x₀) : AddCircle (2 * Real.pi)),
      (∀ s : unitInterval, η s = (Complex.arg (ψ (γ s)) : AddCircle (2 * Real.pi))) ∧
      let w : ℤ := AddCircle.windingNumber (.of (.mk η))
      curveIntegral (fun x => ∑ j, A x j •
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) γ =
        (2 * Real.pi * ℏ / q) * (w : ℝ) ∧
      ∀ hd₃ : d = 3,
        let toThree : (Fin d → ℝ) → Fin 3 → ℝ :=
          fun x j => x (Fin.cast hd₃.symm j)
        ∀ (V : Set (Fin 3 → ℝ)) (A' : (Fin 3 → ℝ) → Fin 3 → ℝ),
          IsOpen V → (∀ x ∈ U, toThree x ∈ V) → ContDiffOn ℝ 1 A' V →
          (∀ x ∈ U, ∀ j : Fin 3, A' (toThree x) j = A x (Fin.cast hd₃.symm j)) →
          ∀ (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ),
            FluxoidQuantization.Spans (fun s => toThree (γ.extend s)) V N r →
            FluxoidQuantization.surfaceFlux A' N r = (2 * Real.pi * ℏ / q) * (w : ℝ) := by
  -- Work in the physical dimensions `2 + k`; only `k = 1` has a surface-flux clause.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨η, hη, hi⟩ := FluxoidQuantization.phase_integral hU hm hℏ hq hψ hψne hA γ hγU hγ hJ
  refine ⟨η, hη, ?_, ?_⟩
  · rw [curveIntegral_eq_intervalIntegral_deriv]
    simpa only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
      using hi
  · intro hd₃
    have hk : k = 1 := by omega
    subst k
    dsimp only [Fin.cast_refl, id_eq]
    intro V A' hV _ hA' hAgree N r hspan
    calc
      FluxoidQuantization.surfaceFlux A' N r = ∑ i, ∑ j, ∫ s in (0 : ℝ)..1,
          A' (r i (FluxoidQuantization.edge j s)) ⬝ᵥ
            derivWithin (r i ∘ FluxoidQuantization.edge j) (Icc 0 1) s :=
        Finset.sum_congr rfl fun i _ => FluxoidQuantization.patch_edges hV hA' (hspan.1 i).1
          (hspan.1 i).2
      _ = ∫ t in (0 : ℝ)..1, A' (γ.extend t) ⬝ᵥ deriv γ.extend t :=
        FluxoidQuantization.glue_edges hA'.continuousOn hspan
      _ = ∫ t in (0 : ℝ)..1, A (γ.extend t) ⬝ᵥ deriv γ.extend t := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg (· ⬝ᵥ deriv γ.extend t) (funext (hAgree _ (hγU (projIcc 0 1 zero_le_one t))))
      _ = _ := hi

end WantedExt.Physics
