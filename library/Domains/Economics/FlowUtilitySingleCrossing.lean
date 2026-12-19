/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Domains.Economics.Envelope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


/-!
# Optimal flow utility

On open order-connected real domains, assume joint C² utility, a positive type derivative,
a negative second action derivative, nonnegative type–action, action–decision and type–decision
mixed partials, and attained action maxima. The theorem below gives a unique C¹ optimizing action,
a C² value, a positive type derivative of the value and a nonnegative type–decision mixed partial.
The proof uses the implicit function theorem and the envelope kernel for the value's derivative.

## Main results

* [`Domains.Economics.FlowUtilitySingleCrossing.flowUtility_optimalAction_increasing_singleCrossing`](https://github.com/facebookresearch/atlas-lean/blob/main/library/Domains/Economics/FlowUtilitySingleCrossing.lean).

Source: P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem",
_Theoretical Economics_ 12(1) (2017), 109–139, https://doi.org/10.3982/te2127,
Section 4.1, Assumption 3, Lemma 1 (p. 123) with proof in Appendix A.
-/

@[expose] public section

open scoped Set Topology
open Filter

namespace Domains.Economics.FlowUtilitySingleCrossing

private lemma partial_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × ℝ → ℝ) (p : E × ℝ) (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (fun q : E × ℝ => deriv (fun a => f (q.1, a)) q.2) p := by
  have hh : ContDiffAt ℝ 2
      (Function.uncurry (fun (q : E × ℝ) (a : ℝ) => f (q.1, a))) (p, p.2) :=
    hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  change ContDiffAt ℝ 1
    (fun q : E × ℝ => (fderiv ℝ (fun a => f (q.1, a)) q.2) 1) p
  exact (hh.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const

private lemma action_contDiffAt
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (θ a x : ℝ) (hθ : θ ∈ Theta) (ha : a ∈ A) (hx : x ∈ X) :
    ContDiffAt ℝ 2 (fun a' => u (θ, a', x)) a := by
  exact (hu.contDiffAt ((hTheta.prod (hA.prod hX)).mem_nhds ⟨hθ, ha, hx⟩)).comp a
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

private lemma maximizing_stationary
    (A : Set ℝ) (hA : IsOpen A) (f : ℝ → ℝ) (a : ℝ) (ha : a ∈ A)
    (hmax : ∀ a' ∈ A, f a' ≤ f a) : deriv f a = 0 := by
  have hlocal : IsLocalMax f a := by
    filter_upwards [hA.mem_nhds ha] with a' ha'
    exact hmax a' ha'
  exact hlocal.deriv_eq_zero

private lemma stationary_unique
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta)
    (hA : IsOpen A ∧ A.OrdConnected) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (hconc : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u (θ, a'', x)) a') a < 0)
    (θ x a b : ℝ) (hθ : θ ∈ Theta) (hx : x ∈ X) (ha : a ∈ A) (hb : b ∈ A)
    (hza : deriv (fun a' => u (θ, a', x)) a = 0)
    (hzb : deriv (fun a' => u (θ, a', x)) b = 0) : a = b := by
  have hc : ContinuousOn (deriv (fun a' => u (θ, a', x))) A := by
    intro c hc
    exact ((action_contDiffAt Theta A X hTheta hA.1 hX u hu θ c x hθ hc hx).derivWithin
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hanti := strictAntiOn_of_deriv_neg hA.2.convex hc
    (fun c hc => hconc θ hθ c (interior_subset hc) x hx)
  exact hanti.injOn ha hb (hza.trans hzb.symm)

private lemma optimal_contDiffAt
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta)
    (hA : IsOpen A ∧ A.OrdConnected) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (hconc : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u (θ, a'', x)) a') a < 0)
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (θ x : ℝ) (hθ : θ ∈ Theta) (hx : x ∈ X) :
    ContDiffAt ℝ 1 astar (θ, x) := by
  let p : ℝ × ℝ := (θ, x)
  let a := astar p
  let F : (ℝ × ℝ) × ℝ → ℝ :=
    fun q => deriv (fun a' => u (q.1.1, a', q.1.2)) q.2
  have ha : a ∈ A := (hopt θ hθ x hx).1
  have hU : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => u (q.1.1, q.2, q.1.2)) (p, a) :=
    (hu.contDiffAt ((hTheta.prod (hA.1.prod hX)).mem_nhds ⟨hθ, ha, hx⟩)).comp _
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hF : ContDiffAt ℝ 1 F (p, a) := partial_contDiffAt _ _ hU
  have hzero : F (p, a) = 0 :=
    maximizing_stationary A hA.1 _ a ha (hopt θ hθ x hx).2
  let d := deriv (fun a' => F (p, a')) a
  have hd : d ≠ 0 := (hconc θ hθ a ha x hx).ne
  have hderiv : HasDerivAt (fun a' => F (p, a')) d a :=
    ((hF.differentiableAt (by norm_num)).comp a
      (hasFDerivAt_prodMk_right p a).differentiableAt).hasDerivAt
  have hInv : (fderiv ℝ F (p, a) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), ?_⟩
    have heq := hderiv.hasFDerivAt.unique
      ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp a
        (hasFDerivAt_prodMk_right p a))
    rw [← heq]
    ext
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  let g := hF.implicitFunction (by norm_num) hInv
  have hg : ContDiffAt ℝ 1 g p := hF.contDiffAt_implicitFunction (by norm_num) hInv
  have hgp : g p = a := hF.implicitFunction_apply_self (by norm_num) hInv
  have hroots : ∀ᶠ q in 𝓝 p, F (q, g q) = 0 := by
    simpa only [hzero] using hF.eventually_apply_implicitFunction (by norm_num) hInv
  have hAnear : ∀ᶠ q in 𝓝 p, g q ∈ A :=
    hg.continuousAt (hA.1.mem_nhds (hgp ▸ ha))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hroots, hAnear, (hTheta.prod hX).mem_nhds ⟨hθ, hx⟩] with q hq hqa hqmem
  exact stationary_unique Theta A X hTheta hA hX u hu hconc q.1 q.2
    (astar q) (g q) hqmem.1 hqmem.2 (hopt q.1 hqmem.1 q.2 hqmem.2).1 hqa
    (maximizing_stationary A hA.1 _ _ (hopt q.1 hqmem.1 q.2 hqmem.2).1
      (hopt q.1 hqmem.1 q.2 hqmem.2).2) hq

private lemma value_hasFDerivAt
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x))
    (p : ℝ × ℝ) (hp : p ∈ Theta ×ˢ X) :
    HasFDerivAt (fun q : ℝ × ℝ => u (q.1, astar q, q.2))
      (fderiv ℝ (fun q : ℝ × ℝ => u (q.1, astar p, q.2)) p) p := by
  have hU := hu.contDiffAt (x := (p.1, astar p, p.2)) ((hTheta.prod (hA.prod hX)).mem_nhds
    ⟨hp.1, (hopt p.1 hp.1 p.2 hp.2).1, hp.2⟩)
  have hfixed : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u (q.1, astar p, q.2)) p :=
    hU.comp p (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hvalue : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => u (q.1, astar q, q.2)) p :=
    (hU.of_le (by norm_num)).comp p
      (contDiffAt_fst.prodMk ((hC p.1 hp.1 p.2 hp.2).prodMk contDiffAt_snd))
  have hle : ∀ᶠ q in 𝓝 p, u (q.1, astar p, q.2) ≤ u (q.1, astar q, q.2) := by
    filter_upwards [(hTheta.prod hX).mem_nhds hp] with q hq
    exact (hopt q.1 hq.1 q.2 hq.2).2 _ (hopt p.1 hp.1 p.2 hp.2).1
  have heq := Economics.hasFDerivAt_eq_of_eventually_le_of_eq hle rfl
    (hfixed.differentiableAt (by norm_num)).hasFDerivAt
    (hvalue.differentiableAt (by norm_num)).hasFDerivAt
  rw [heq]
  exact (hvalue.differentiableAt (by norm_num)).hasFDerivAt

private lemma value_contDiffAt
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x))
    (p : ℝ × ℝ) (hp : p ∈ Theta ×ˢ X) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => u (q.1, astar q, q.2)) p := by
  let L := fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => u (q.1, astar p, q.2)) p
  have hU := hu.contDiffAt (x := (p.1, astar p, p.2)) ((hTheta.prod (hA.prod hX)).mem_nhds
    ⟨hp.1, (hopt p.1 hp.1 p.2 hp.2).1, hp.2⟩)
  have hh : ContDiffAt ℝ 2
      (Function.uncurry (fun (q : (ℝ × ℝ) × ℝ) (b : ℝ × ℝ) => u (b.1, q.2, b.2)))
      ((p, astar p), p) := by
    change ContDiffAt ℝ 2
      (fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => u (q.2.1, q.1.2, q.2.2))
      ((p, astar p), p)
    exact hU.comp ((p, astar p), p)
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd.snd))
  have hH : ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × ℝ => fderiv ℝ (fun b : ℝ × ℝ => u (b.1, q.2, b.2)) q.1)
      (p, astar p) :=
    hh.fderiv (f := fun (q : (ℝ × ℝ) × ℝ) (b : ℝ × ℝ) => u (b.1, q.2, b.2))
      contDiffAt_fst (by norm_num)
  have hL : ContDiffAt ℝ 1 L p := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => fderiv ℝ (fun b : ℝ × ℝ => u (b.1, astar q, b.2)) q) p
    exact hH.comp (f := fun q : ℝ × ℝ => (q, astar q)) p
      (contDiffAt_id.prodMk (hC p.1 hp.1 p.2 hp.2))
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨L, ⟨Theta ×ˢ X, (hTheta.prod hX).mem_nhds hp, ?_⟩, hL⟩
  intro q hq
  exact value_hasFDerivAt Theta A X hTheta hA hX u hu astar hopt hC q hq

private lemma deriv_comp_pair
    (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f (g x, x)) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => f (g t, t)) x =
      deriv (fun a => f (a, x)) (g x) * deriv g x +
      deriv (fun t => f (g x, t)) x := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt (g x)
    ((hasDerivAt_id (g x)).prodMk (hasDerivAt_const (g x) x))
  have h2 := hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (g x)).prodMk (hasDerivAt_id x))
  have h3 := hf.hasFDerivAt.comp_hasDerivAt (f := fun t => (g t, t)) x
    (hg.hasDerivAt.prodMk (hasDerivAt_id x))
  simp only [Function.comp_def, id_eq] at h1 h2 h3
  rw [h3.deriv, h1.deriv, h2.deriv]
  have heq : (deriv g x, (1 : ℝ)) = deriv g x • ((1 : ℝ), (0 : ℝ)) + (0, 1) := by
    ext <;> simp
  rw [heq, map_add, map_smul]
  simp [mul_comm]

private lemma value_type_deriv
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x))
    (θ x : ℝ) (hθ : θ ∈ Theta) (hx : x ∈ X) :
    deriv (fun t => u (t, astar (t, x), x)) θ =
      deriv (fun t => u (t, astar (θ, x), x)) θ := by
  have hv := value_hasFDerivAt Theta A X hTheta hA hX u hu astar hopt hC (θ, x) ⟨hθ, hx⟩
  have huat := hu.contDiffAt (x := (θ, astar (θ, x), x))
    ((hTheta.prod (hA.prod hX)).mem_nhds ⟨hθ, (hopt θ hθ x hx).1, hx⟩)
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => u (q.1, astar (θ, x), q.2)) (θ, x) :=
    ((huat.comp (θ, x)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).differentiableAt
        (by norm_num))
  have hc := (hasDerivAt_id θ).prodMk (hasDerivAt_const θ x)
  exact (hv.comp_hasDerivAt θ hc).deriv.trans (hf.hasFDerivAt.comp_hasDerivAt θ hc).deriv.symm

private lemma optimal_decision_deriv_nonneg
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (hconc : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u (θ, a'', x)) a') a < 0)
    (ha_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun a' => u (θ, a', x')) a) x)
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x))
    (θ x : ℝ) (hθ : θ ∈ Theta) (hx : x ∈ X) :
    0 ≤ deriv (fun t => astar (θ, t)) x := by
  let a := astar (θ, x)
  let F : ℝ × ℝ → ℝ := fun q => deriv (fun b => u (θ, b, q.2)) q.1
  have ha : a ∈ A := (hopt θ hθ x hx).1
  have hU : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => u (q.1.1, q.2, q.1.2))
      ((θ, x), a) :=
    (hu.contDiffAt ((hTheta.prod (hA.prod hX)).mem_nhds ⟨hθ, ha, hx⟩)).comp _
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hF : ContDiffAt ℝ 1 F (a, x) :=
    (partial_contDiffAt _ _ hU).comp (a, x)
      ((contDiffAt_const.prodMk contDiffAt_snd).prodMk contDiffAt_fst)
  have hg : DifferentiableAt ℝ (fun t => astar (θ, t)) x :=
    ((hC θ hθ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  have heq : (fun t => F (astar (θ, t), t)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hX.mem_nhds hx] with t ht
    exact maximizing_stationary A hA _ _ (hopt θ hθ t ht).1 (hopt θ hθ t ht).2
  have hz : deriv (fun t => F (astar (θ, t), t)) x = 0 := by
    simpa using heq.deriv_eq
  have hchain := deriv_comp_pair F (fun t => astar (θ, t)) x
    (hF.differentiableAt (by norm_num)) hg
  rw [hz] at hchain
  have hn := hconc θ hθ a ha x hx
  have hp := ha_x θ hθ a ha x hx
  dsimp [F, a] at hchain hn hp
  nlinarith

private lemma value_cross_deriv_nonneg
    (Theta A X : Set ℝ) (hTheta : IsOpen Theta) (hA : IsOpen A) (hX : IsOpen X)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (htheta_a : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun a' => deriv (fun θ' => u (θ', a', x)) θ) a)
    (htheta_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun θ' => u (θ', a, x')) θ) x)
    (astar : ℝ × ℝ → ℝ)
    (hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x))
    (hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x))
    (θ x : ℝ) (hθ : θ ∈ Theta) (hx : x ∈ X)
    (hd : 0 ≤ deriv (fun t => astar (θ, t)) x) :
    0 ≤ deriv (fun t => deriv (fun s => u (s, astar (s, t), t)) θ) x := by
  let a := astar (θ, x)
  let W : ℝ × ℝ → ℝ := fun q => deriv (fun s => u (s, q.1, q.2)) θ
  have ha : a ∈ A := (hopt θ hθ x hx).1
  have hU : ContDiffAt ℝ 2 (fun q : (ℝ × ℝ) × ℝ => u (q.2, q.1.1, q.1.2))
      ((a, x), θ) :=
    (hu.contDiffAt ((hTheta.prod (hA.prod hX)).mem_nhds ⟨hθ, ha, hx⟩)).comp _
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hW : ContDiffAt ℝ 1 W (a, x) :=
    (partial_contDiffAt _ _ hU).comp (a, x) (contDiffAt_id.prodMk contDiffAt_const)
  have hg : DifferentiableAt ℝ (fun t => astar (θ, t)) x :=
    ((hC θ hθ x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  have heq : (fun t => deriv (fun s => u (s, astar (s, t), t)) θ) =ᶠ[𝓝 x]
      (fun t => W (astar (θ, t), t)) := by
    filter_upwards [hX.mem_nhds hx] with t ht
    exact value_type_deriv Theta A X hTheta hA hX u hu astar hopt hC θ t hθ ht
  rw [heq.deriv_eq, deriv_comp_pair W (fun t => astar (θ, t)) x
    (hW.differentiableAt (by norm_num)) hg]
  exact add_nonneg (mul_nonneg (htheta_a θ hθ a ha x hx) hd) (htheta_x θ hθ a ha x hx)

/-- **Flow utility under the agent-optimal action is increasing and single-crossing.**
Let `Θ`, `A`, `X` be open intervals and `ũ : Θ × A × X → ℝ` (flow utility of type `θ`,
hidden action `a` and decision `x`) be twice continuously differentiable with `ũ_θ > 0`,
`ũ_aa < 0`, `ũ_θa ≥ 0`, `ũ_ax ≥ 0` and `ũ_θx ≥ 0` on its domain. Suppose that for each
`(θ, x)` the map `a ↦ ũ(θ, a, x)` attains its maximum on `A`. Then the unique maximizer
`a^*(θ, x)` is continuously differentiable, the value `v(θ, x) = max_a ũ(θ, a, x)` is twice
continuously differentiable, `v_θ > 0`, and `v_θx ≥ 0` (single crossing in type and decision).

Open intervals are formalized as open order-connected sets (`IsOpen` together with
`Set.OrdConnected`), which cover bounded and unbounded intervals alike, including
half-lines and the whole real line. Mixed partials are iterated one-variable
derivatives, e.g. `ũ_θa` is the `a`-derivative of the `θ`-derivative.

Source: P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem",
_Theoretical Economics_ 12(1) (2017), 109–139, https://doi.org/10.3982/te2127,
Section 4.1, Assumption 3, Lemma 1 (p. 123) with proof in Appendix A. In the one-period,
scalar-decision interior case, Lemma 1 gives the two derivative signs. The source does not prove
joint C² regularity of the optimized value. -/
public theorem flowUtility_optimalAction_increasing_singleCrossing
    (Theta A X : Set ℝ)
    (hTheta : IsOpen Theta ∧ Theta.OrdConnected)
    (hA : IsOpen A ∧ A.OrdConnected)
    (hX : IsOpen X ∧ X.OrdConnected)
    (u : ℝ × ℝ × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (hpos : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 < deriv (fun θ' => u (θ', a, x)) θ)
    (hconc : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u (θ, a'', x)) a') a < 0)
    (htheta_a : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun a' => deriv (fun θ' => u (θ', a', x)) θ) a)
    (ha_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun a' => u (θ, a', x')) a) x)
    (htheta_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun θ' => u (θ', a, x')) θ) x)
    (hattain : ∀ θ ∈ Theta, ∀ x ∈ X, ∃ a ∈ A, ∀ a' ∈ A, u (θ, a', x) ≤ u (θ, a, x)) :
    ∃ (astar v : ℝ × ℝ → ℝ),
      (∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
        (∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x)) ∧
        v (θ, x) = u (θ, astar (θ, x), x)) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X, ∀ a ∈ A,
        (∀ a' ∈ A, u (θ, a', x) ≤ u (θ, a, x)) → a = astar (θ, x)) ∧
      ContDiffOn ℝ 1 astar (Theta ×ˢ X) ∧
      ContDiffOn ℝ 2 v (Theta ×ˢ X) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X, 0 < deriv (fun θ' => v (θ', x)) θ) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X,
        0 ≤ deriv (fun x' => deriv (fun θ' => v (θ', x')) θ) x)
    := by
  classical
  let astar : ℝ × ℝ → ℝ := fun p =>
    if h : p.1 ∈ Theta ∧ p.2 ∈ X then Classical.choose (hattain p.1 h.1 p.2 h.2) else 0
  let v : ℝ × ℝ → ℝ := fun p => u (p.1, astar p, p.2)
  have hopt : ∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
      ∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x) := by
    intro θ hθ x hx
    simpa only [astar, dite_eq_left (And.intro hθ hx)] using
      Classical.choose_spec (hattain θ hθ x hx)
  have hC : ∀ θ ∈ Theta, ∀ x ∈ X, ContDiffAt ℝ 1 astar (θ, x) :=
    fun θ hθ x hx => optimal_contDiffAt Theta A X hTheta.1 hA hX.1 u hu hconc
      astar hopt θ x hθ hx
  refine ⟨astar, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ x hx
    exact ⟨(hopt θ hθ x hx).1, (hopt θ hθ x hx).2, rfl⟩
  · intro θ hθ x hx a ha hmax
    exact stationary_unique Theta A X hTheta.1 hA hX.1 u hu hconc θ x a (astar (θ, x))
      hθ hx ha (hopt θ hθ x hx).1
      (maximizing_stationary A hA.1 _ a ha hmax)
      (maximizing_stationary A hA.1 _ _ (hopt θ hθ x hx).1 (hopt θ hθ x hx).2)
  · intro p hp
    exact (hC p.1 hp.1 p.2 hp.2).contDiffWithinAt
  · intro p hp
    exact (value_contDiffAt Theta A X hTheta.1 hA.1 hX.1 u hu astar hopt hC p hp).contDiffWithinAt
  · intro θ hθ x hx
    change 0 < deriv (fun t => u (t, astar (t, x), x)) θ
    rw [value_type_deriv Theta A X hTheta.1 hA.1 hX.1 u hu astar hopt hC θ x hθ hx]
    exact hpos θ hθ _ (hopt θ hθ x hx).1 x hx
  · intro θ hθ x hx
    exact value_cross_deriv_nonneg Theta A X hTheta.1 hA.1 hX.1 u hu htheta_a htheta_x
      astar hopt hC θ x hθ hx
      (optimal_decision_deriv_nonneg Theta A X hTheta.1 hA.1 hX.1 u hu hconc ha_x
        astar hopt hC θ x hθ hx)

end Domains.Economics.FlowUtilitySingleCrossing
