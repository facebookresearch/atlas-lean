/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.AlgebraicGeometry.ComplexPointsAffine

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import MathlibExt.Analysis.Calculus.MvPolynomial

/-!
# Holomorphic charts on the complex points of a smooth scheme

## Main definitions

* `IsHolomorphicChart φ`: the coordinates of the chart `φ` of the complex points of a scheme over
  `ℂ`, with values in `ℂ^d`, are locally given by regular functions, and all regular functions are
  strictly differentiable in the chart.

## Main results

* `exists_holomorphicChart`: if the scheme is smooth of relative dimension `d` over `ℂ`, there is a
  holomorphic chart with values in `ℂ^d` around every complex point.
* `IsHolomorphicChart.exists_transition_deriv`: the transition maps between holomorphic charts are
  strictly differentiable with invertible complex linear derivatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry
open scoped Topology

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {d : ℕ}

/-- The condition on a chart of the complex points of a scheme over `ℂ`, with values in `ℂ^d`, that
its coordinates are locally given by regular functions and that all regular functions are strictly
complex differentiable in the chart. -/
structure IsHolomorphicChart (φ : OpenPartialHomeomorph (ComplexPoints y) (Fin d → ℂ)) : Prop where
  /-- The coordinates are locally given by regular functions. -/
  coord : ∀ p ∈ φ.source, ∀ k, ∃ (U : Y.Opens) (t : Γ(Y, U)), p.Mem U ∧
    ∀ᶠ q in 𝓝 p, φ q k = ComplexPoints.evalExtend U t q
  /-- Regular functions are strictly differentiable in the chart. -/
  regular : ∀ p ∈ φ.source, ∀ (U : Y.Opens) (g : Γ(Y, U)), p.Mem U →
    ∃ g' : (Fin d → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun w => ComplexPoints.evalExtend U g (φ.symm w)) g' (φ p)

/-- The evaluation of a polynomial `q` in finitely many variables over `ℂ` is strictly
differentiable at every point `v`, with derivative `∑ i, (∂q/∂X_i)(v) dz_i`. -/
theorem hasStrictFDerivAt_eval {ι : Type*} [Fintype ι] (q : MvPolynomial ι ℂ) (v : ι → ℂ) :
    HasStrictFDerivAt (𝕜 := ℂ) (fun w => MvPolynomial.eval w q)
      (∑ i, MvPolynomial.eval v (MvPolynomial.pderiv i q) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i) v := by
  have h := (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) q v (Set.mem_univ v)).hasStrictFDerivAt
  rwa [(MvPolynomial.hasFDerivAt_eval q v).fderiv] at h

section Presentation

variable {S : Type} [CommRing S] [Algebra ℂ S] {ι σ : Type} [Fintype ι] [Fintype σ]
  (P : Algebra.SubmersivePresentation ℂ S ι σ) (e : {i // i ∉ Set.range P.map} ≃ Fin d)

/-- The map which sends a point of `ℂ^ι` to the values at it of the relations of a submersive
presentation, together with its coordinates at the variables not in the range of `P.map`. -/
def straighten (v : ι → ℂ) : (σ → ℂ) × (Fin d → ℂ) :=
  (fun j => MvPolynomial.eval v (P.relation j), fun k => v (e.symm k).1)

/-- The derivative of `straighten P e` at `v`. -/
def straightenDeriv (v : ι → ℂ) : (ι → ℂ) →L[ℂ] (σ → ℂ) × (Fin d → ℂ) :=
  (ContinuousLinearMap.pi fun j => ∑ i, MvPolynomial.eval v (MvPolynomial.pderiv i (P.relation j)) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).prod
  (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ)
    (e.symm k).1)

private theorem hasStrictFDerivAt_straighten (v : ι → ℂ) :
    HasStrictFDerivAt (straighten P e) (straightenDeriv P e v) v :=
  HasStrictFDerivAt.prodMk
    (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_eval (P.relation j) v)
    (hasStrictFDerivAt_pi.2 fun k => hasStrictFDerivAt_apply (𝕜 := ℂ) (e.symm k).1 v)

/-- The derivative of `straighten P e` is invertible at every point `v` of `ℂ^ι` at which evaluation
of polynomials factors through the presented algebra. -/
theorem exists_straightenDeriv_eq (l : S →+* ℂ) (v : ι → ℂ)
    (hl : ∀ q, l (algebraMap P.Ring S q) = MvPolynomial.eval v q) :
    ∃ L : (ι → ℂ) ≃L[ℂ] (σ → ℂ) × (Fin d → ℂ),
      (L : (ι → ℂ) →L[ℂ] (σ → ℂ) × (Fin d → ℂ)) = straightenDeriv P e v := by
  classical
  have hdet : MvPolynomial.eval v P.jacobiMatrix.det ≠ 0 := by
    rw [← hl, ← P.jacobian_eq_jacobiMatrix_det]
    exact (P.jacobian_isUnit.map l).ne_zero
  rw [RingHom.map_det] at hdet
  have hinj : Function.Injective (straightenDeriv P e v : (ι → ℂ) →ₗ[ℂ] (σ → ℂ) × (Fin d → ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h₁ : ∀ i, i ∉ Set.range P.map → u i = 0 := fun i hi => by
      have := congrFun (congrArg Prod.snd hu) (e ⟨i, hi⟩)
      change u (e.symm (e ⟨i, hi⟩)).1 = 0 at this
      rwa [Equiv.symm_apply_apply] at this
    have h₂ : ∀ j, ∑ i, MvPolynomial.eval v (MvPolynomial.pderiv i (P.relation j)) * u i = 0 :=
      fun j => by
        have := congrFun (congrArg Prod.fst hu) j
        change (∑ i, MvPolynomial.eval v (MvPolynomial.pderiv i (P.relation j)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i) u = 0 at this
        simpa using this
    have h₃ : Matrix.vecMul (u ∘ P.map)
        ((MvPolynomial.eval v).mapMatrix P.jacobiMatrix) = 0 := by
      funext j
      change ∑ s, u (P.map s) * MvPolynomial.eval v (P.jacobiMatrix s j) = 0
      rw [← h₂ j]
      refine Fintype.sum_of_injective P.map P.map_inj _ _ (fun i hi => ?_) fun s => ?_
      · rw [h₁ i hi, mul_zero]
      · rw [P.jacobiMatrix_apply, mul_comm]
    have h₄ := Matrix.eq_zero_of_vecMul_eq_zero hdet h₃
    funext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨s, rfl⟩ := hi
      exact congrFun h₄ s
    · exact h₁ i hi
  have hrank : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((σ → ℂ) × (Fin d → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, ← Fintype.card_congr e, Fintype.card_subtype_compl,
      ← Set.card_range_of_injective P.map_inj]
    exact (Nat.add_sub_cancel' (set_fintype_card_le_univ _)).symm
  let L := LinearEquiv.ofInjectiveOfFinrankEq _ hinj hrank
  refine ⟨L.toContinuousLinearEquiv, ?_⟩
  ext u
  · rfl
  · rfl

end Presentation

private theorem eval_algebraMap_generators {V : Y.Opens} [Algebra ℂ Γ(Y, V)]
    (halg : algebraMap ℂ Γ(Y, V) = ComplexPoints.constHom (y := y) V) {ι : Type}
    (P : Algebra.Generators ℂ Γ(Y, V) ι) {p : ComplexPoints y} (hp : p.Mem V) (q : P.Ring) :
    ComplexPoints.evalHom p hp (algebraMap P.Ring Γ(Y, V) q) =
      MvPolynomial.eval (fun i => ComplexPoints.evalExtend V (P.val i) p) q := by
  have h : (ComplexPoints.evalHom p hp).comp (algebraMap P.Ring Γ(Y, V)) =
      MvPolynomial.eval (fun i => ComplexPoints.evalExtend V (P.val i) p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval_C, RingHom.comp_apply, P.algebraMap_apply, MvPolynomial.aeval_C, halg]
      exact ComplexPoints.eval_constHom c p hp
    · intro i
      rw [MvPolynomial.eval_X, RingHom.comp_apply, P.algebraMap_apply, MvPolynomial.aeval_X,
        ComplexPoints.evalExtend_of_mem _ hp]
      rfl
  exact RingHom.congr_fun h q

/-- Let `V` be an affine open subscheme and `P` a presentation of its algebra of regular functions.
Every common zero `v` of the relations of `P` is given by the values of the generators at a complex
point of `V`. -/
theorem exists_complexPoint_of_relations {V : Y.Opens} (hV : IsAffineOpen V) [Algebra ℂ Γ(Y, V)]
    (halg : algebraMap ℂ Γ(Y, V) = ComplexPoints.constHom (y := y) V) {ι σ : Type}
    (P : Algebra.Presentation ℂ Γ(Y, V) ι σ) (v : ι → ℂ)
    (hv : ∀ j, MvPolynomial.eval v (P.relation j) = 0) :
    ∃ p : ComplexPoints y, p.Mem V ∧ ∀ i, ComplexPoints.evalExtend V (P.val i) p = v i := by
  have hker : ∀ a : P.Ring, a ∈ RingHom.ker (algebraMap P.Ring Γ(Y, V)) →
      MvPolynomial.eval v a = 0 := by
    intro a ha
    have h₁ : a ∈ P.ker := ha
    rw [← P.span_range_relation_eq_ker] at h₁
    have h₂ : Ideal.span (Set.range P.relation) ≤ RingHom.ker (MvPolynomial.eval v) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hv j
    exact h₂ h₁
  let l : Γ(Y, V) →+* ℂ :=
    (algebraMap P.Ring Γ(Y, V)).liftOfSurjective P.algebraMap_surjective ⟨MvPolynomial.eval v, hker⟩
  have hl : ∀ q : P.Ring, l (algebraMap P.Ring Γ(Y, V) q) = MvPolynomial.eval v q :=
    fun q => RingHom.liftOfSurjective_comp_apply _ P.algebraMap_surjective
      ⟨MvPolynomial.eval v, hker⟩ q
  obtain ⟨p, hp, hpl⟩ := ComplexPoints.exists_eval_eq (y := y) hV l fun c => by
    have h₁ := hl (MvPolynomial.C c)
    rwa [P.algebraMap_apply, MvPolynomial.aeval_C, halg, MvPolynomial.eval_C] at h₁
  refine ⟨p, hp, fun i => ?_⟩
  have h₁ := hl (MvPolynomial.X i)
  rw [P.algebraMap_apply, MvPolynomial.aeval_X, MvPolynomial.eval_X] at h₁
  rw [ComplexPoints.evalExtend_of_mem _ hp, hpl, h₁]

/-- If the algebra of regular functions on an affine open subscheme `V` has a submersive
presentation with `d` variables not in the range of `P.map`, there is a holomorphic chart with
values in `ℂ^d` around every complex point of `V`. -/
theorem exists_holomorphicChart_of_presentation {V : Y.Opens} (hV : IsAffineOpen V)
    [Algebra ℂ Γ(Y, V)] (halg : algebraMap ℂ Γ(Y, V) = ComplexPoints.constHom (y := y) V)
    {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation ℂ Γ(Y, V) ι σ)
    (e : {i // i ∉ Set.range P.map} ≃ Fin d) {x : ComplexPoints y} (hx : x.Mem V) :
    ∃ φ : OpenPartialHomeomorph (ComplexPoints y) (Fin d → ℂ),
      x ∈ φ.source ∧ IsHolomorphicChart φ := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  let z : ComplexPoints y → ι → ℂ := fun p i => ComplexPoints.evalExtend V (P.val i) p
  have hz : ∀ {p : ComplexPoints y} (hp : p.Mem V) (q : P.Ring),
      ComplexPoints.evalHom p hp (algebraMap P.Ring Γ(Y, V) q) = MvPolynomial.eval (z p) q :=
    fun hp q => eval_algebraMap_generators halg P.toGenerators hp q
  have hzr : ∀ {p : ComplexPoints y} (hp : p.Mem V) (r : Γ(Y, V)),
      ComplexPoints.eval r p hp = MvPolynomial.eval (z p) (P.σ r) := fun hp r => by
    have h := hz hp (P.σ r)
    rw [P.algebraMap_apply, P.aeval_val_σ] at h
    exact h
  have hinj : ∀ {p q : ComplexPoints y}, p.Mem V → q.Mem V → z p = z q → p = q :=
    fun hp hq h => ComplexPoints.eq_of_forall_eval_eq hV hp hq fun r => by
      rw [hzr hp, hzr hq, h]
  have hrel : ∀ {p : ComplexPoints y}, p.Mem V → straighten P e (z p) =
      (0, fun k => z p (e.symm k).1) := fun {p} hp => by
    refine Prod.ext (funext fun j => ?_) rfl
    change MvPolynomial.eval (z p) (P.relation j) = 0
    rw [← hz hp, P.algebraMap_apply, P.aeval_val_relation, map_zero]
  have : Nonempty (ComplexPoints y) := ⟨x⟩
  choose! ψ₀ hψ₀V hψ₀ using exists_complexPoint_of_relations hV halg P.toPresentation
  have hzc : ∀ {p : ComplexPoints y}, p.Mem V → ContinuousAt z p := fun hp =>
    continuousAt_pi.2 fun i => (ComplexPoints.continuousOn_evalExtend V (P.val i)).continuousAt
      ((ComplexPoints.isOpen_setOf_mem V).mem_nhds hp)
  obtain ⟨L₀, hL₀⟩ := exists_straightenDeriv_eq P e (ComplexPoints.evalHom x hx) (z x) (hz hx)
  have hF₀ : HasStrictFDerivAt (straighten P e) (L₀ : (ι → ℂ) →L[ℂ] (σ → ℂ) × (Fin d → ℂ)) (z x) :=
    hL₀ ▸ hasStrictFDerivAt_straighten P e (z x)
  let Φ : OpenPartialHomeomorph (ι → ℂ) ((σ → ℂ) × (Fin d → ℂ)) :=
    hF₀.toOpenPartialHomeomorph (straighten P e)
  have hΦ : ∀ v, Φ v = straighten P e v := fun v => rfl
  let pt : (Fin d → ℂ) → (σ → ℂ) × (Fin d → ℂ) := fun w => (0, w)
  have hpt : Continuous pt := by fun_prop
  -- the point of the zero locus with given free coordinates
  have hrel' : ∀ w, pt w ∈ Φ.target → ∀ j, MvPolynomial.eval (Φ.symm (pt w)) (P.relation j) = 0 :=
    fun w hw j => congrFun (congrArg Prod.fst (Φ.right_inv hw)) j
  let ψ : (Fin d → ℂ) → ComplexPoints y := fun w => ψ₀ (Φ.symm (pt w))
  have hψV : ∀ w, pt w ∈ Φ.target → (ψ w).Mem V := fun w hw => hψ₀V _ (hrel' w hw)
  have hzψ : ∀ w, pt w ∈ Φ.target → z (ψ w) = Φ.symm (pt w) := fun w hw =>
    funext (hψ₀ _ (hrel' w hw))
  let φ : OpenPartialHomeomorph (ComplexPoints y) (Fin d → ℂ) :=
    { toFun := fun p k => z p (e.symm k).1
      invFun := ψ
      source := {p | p.Mem V} ∩ z ⁻¹' Φ.source
      target := pt ⁻¹' Φ.target
      map_source' := by
        rintro p ⟨hp, hpΦ⟩
        have h := Φ.map_source hpΦ
        rw [hΦ, hrel hp] at h
        exact h
      map_target' := fun w hw => ⟨hψV w hw, by
        change z (ψ w) ∈ Φ.source
        rw [hzψ w hw]
        exact Φ.map_target hw⟩
      left_inv' := by
        rintro p ⟨hp, hpΦ⟩
        have h₁ : pt (fun k => z p (e.symm k).1) = Φ (z p) := by rw [hΦ, hrel hp]
        have h₂ : pt (fun k => z p (e.symm k).1) ∈ Φ.target := by
          rw [h₁]; exact Φ.map_source hpΦ
        refine hinj (hψV _ h₂) hp ?_
        rw [hzψ _ h₂, h₁, Φ.left_inv hpΦ]
      right_inv' := fun w hw => by
        funext k
        rw [hzψ w hw]
        exact congrFun (congrArg Prod.snd (Φ.right_inv hw)) k
      open_source := by
        refine ContinuousOn.isOpen_inter_preimage ?_ (ComplexPoints.isOpen_setOf_mem V)
          Φ.open_source
        exact fun p hp => (hzc hp).continuousWithinAt
      open_target := Φ.open_target.preimage hpt
      continuousOn_toFun := by
        rintro p ⟨hp, -⟩
        exact (continuousAt_pi.2 fun k =>
          continuousAt_pi.1 (hzc hp) (e.symm k).1).continuousWithinAt
      continuousOn_invFun := by
        intro w hw
        refine (ComplexPoints.continuousAt_of_affine hV
          (fun r w => MvPolynomial.eval (Φ.symm (pt w)) (P.σ r)) ?_ fun r => ?_).continuousWithinAt
        · filter_upwards [(Φ.open_target.preimage hpt).mem_nhds hw] with w' hw'
          exact ⟨hψV w' hw', fun r => by rw [hzr (hψV w' hw'), hzψ w' hw']⟩
        · refine ContinuousAt.comp (f := fun w => Φ.symm (pt w))
            (hasStrictFDerivAt_eval (P.σ r) _).continuousAt ?_
          exact ContinuousAt.comp (f := pt) (Φ.symm.continuousAt hw) hpt.continuousAt }
  have hxs : x ∈ φ.source := ⟨hx, hF₀.mem_toOpenPartialHomeomorph_source⟩
  refine ⟨φ, hxs, ⟨fun p hp k => ⟨V, P.val (e.symm k).1, hp.1, .of_forall fun q => rfl⟩, ?_⟩⟩
  intro p hp U g hpU
  obtain ⟨r, a, k, hr, h⟩ := ComplexPoints.exists_eval_eq_div hV g p hp.1 hpU
  have h₁ : pt (φ p) = Φ (z p) := by
    rw [hΦ, hrel hp.1]
    rfl
  have hT : pt (φ p) ∈ Φ.target := φ.map_source hp
  have h₂ : Φ.symm (pt (φ p)) = z p := by rw [h₁, Φ.left_inv hp.2]
  obtain ⟨L, hL⟩ := exists_straightenDeriv_eq P e (ComplexPoints.evalHom p hp.1) (z p) (hz hp.1)
  have h₃ : HasStrictFDerivAt Φ.symm (L.symm : (σ → ℂ) × (Fin d → ℂ) →L[ℂ] (ι → ℂ)) (pt (φ p)) :=
    Φ.hasStrictFDerivAt_symm hT (by
      rw [h₂, hL]
      exact hasStrictFDerivAt_straighten P e (z p))
  have h₄ : HasStrictFDerivAt (fun w => Φ.symm (pt w))
      ((L.symm : (σ → ℂ) × (Fin d → ℂ) →L[ℂ] (ι → ℂ)).comp
        (ContinuousLinearMap.inr ℂ (σ → ℂ) (Fin d → ℂ))) (φ p) :=
    HasStrictFDerivAt.comp (φ p) h₃
      (ContinuousLinearMap.inr ℂ (σ → ℂ) (Fin d → ℂ)).hasStrictFDerivAt
  have h₅ : ∀ q : MvPolynomial ι ℂ, ∃ D : (Fin d → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun w => MvPolynomial.eval (Φ.symm (pt w)) q) D (φ p) := fun q =>
    ⟨_, HasStrictFDerivAt.comp (g := fun v => MvPolynomial.eval v q) (φ p)
      (hasStrictFDerivAt_eval q _) h₄⟩
  obtain ⟨Da, ha⟩ := h₅ (P.σ a)
  obtain ⟨Dr, hr'⟩ := h₅ (P.σ r)
  have hr₀ : MvPolynomial.eval (Φ.symm (pt (φ p))) (P.σ r) ≠ 0 := by
    rw [h₂, ← hzr hp.1]
    exact hr
  have h₆ := ha.mul ((hasStrictDerivAt_inv (pow_ne_zero k hr₀)).comp_hasStrictFDerivAt (φ p)
    (hr'.pow k))
  refine ⟨_, h₆.congr_of_eventuallyEq ?_⟩
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hp), hr'.continuousAt.eventually_ne hr₀]
    with w hw hwr
  have hwV : (ψ w).Mem V := hψV w hw
  have h₇ : ComplexPoints.eval r (ψ w) hwV ≠ 0 := by
    rw [hzr hwV, hzψ w hw]
    exact hwr
  obtain ⟨hwU, h₈⟩ := h (ψ w) hwV h₇
  change _ = ComplexPoints.evalExtend U g (ψ w)
  rw [ComplexPoints.evalExtend_of_mem g hwU, h₈, hzr hwV, hzr hwV, hzψ w hw, div_eq_mul_inv]
  rfl

/-- If `Y` is smooth of relative dimension `d` over `ℂ`, there is a holomorphic chart with values in
`ℂ^d` around every complex point of `Y`. -/
theorem exists_holomorphicChart [SmoothOfRelativeDimension d y] (x : ComplexPoints y) :
    ∃ φ : OpenPartialHomeomorph (ComplexPoints y) (Fin d → ℂ),
      x ∈ φ.source ∧ IsHolomorphicChart φ := by
  obtain ⟨U, hU, V, hV, hxV, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := y)
      x.schemePoint
  obtain rfl : U = ⊤ := by
    refine eq_top_iff.2 fun u _ => ?_
    have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim u (y.base x.schemePoint)]
    exact e hxV
  let : Algebra ℂ Γ(Y, V) := (ComplexPoints.constHom (y := y) V).toAlgebra
  have hS : Algebra.IsStandardSmoothOfRelativeDimension d ℂ Γ(Y, V) :=
    RingHom.IsStandardSmoothOfRelativeDimension.toAlgebra d
      (hsm.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv))
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := hS.out
  have hcard : Nat.card {i // i ∉ Set.range P.map} = d := by
    classical
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite σ
    have h₁ : Fintype.card (Set.range P.map) = Fintype.card σ :=
      Set.card_range_of_injective P.map_inj
    have h₂ : Nat.card ι - Nat.card σ = d := hP
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h₂
    rw [← h₂, ← h₁]
  exact exists_holomorphicChart_of_presentation hV rfl P (Finite.equivFinOfCardEq hcard)
    ((x.schemePoint_mem_iff V).1 hxV)

namespace IsHolomorphicChart

variable {φ φ' : OpenPartialHomeomorph (ComplexPoints y) (Fin d → ℂ)}

private theorem exists_hasStrictFDerivAt (h : IsHolomorphicChart φ) (h' : IsHolomorphicChart φ')
    {p : ComplexPoints y} (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) :
    ∃ A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      HasStrictFDerivAt (fun w => φ' (φ.symm w)) A (φ p) := by
  have h₁ : ∀ k, ∃ A : (Fin d → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun w => φ' (φ.symm w) k) A (φ p) := by
    intro k
    obtain ⟨U, t, hpU, ht⟩ := h'.coord p hp' k
    obtain ⟨g', hg'⟩ := h.regular p hp U t hpU
    refine ⟨g', hg'.congr_of_eventuallyEq ?_⟩
    filter_upwards [(φ.tendsto_symm hp).eventually ht] with w hw
    exact hw.symm
  choose A hA using h₁
  exact ⟨ContinuousLinearMap.pi A, hasStrictFDerivAt_pi.2 hA⟩

private theorem comp_deriv_eq_id {p : ComplexPoints y} (hp : p ∈ φ.source) (hp' : p ∈ φ'.source)
    {A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : HasStrictFDerivAt (fun w => φ' (φ.symm w)) A (φ p))
    (hB : HasStrictFDerivAt (fun w => φ (φ'.symm w)) B (φ' p)) :
    B.comp A = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
  have h₁ : HasFDerivAt (fun w => φ (φ'.symm (φ' (φ.symm w)))) (B.comp A) (φ p) :=
    HasFDerivAt.comp (g := fun w => φ (φ'.symm w)) (φ p)
      (by rw [φ.left_inv hp]; exact hB.hasFDerivAt) hA.hasFDerivAt
  refine HasFDerivAt.unique (h₁.congr_of_eventuallyEq ?_) (hasFDerivAt_id (φ p))
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hp),
    (φ.tendsto_symm hp).eventually (φ'.open_source.mem_nhds hp')] with w hw hw'
  change w = φ (φ'.symm (φ' (φ.symm w)))
  rw [φ'.left_inv hw', φ.right_inv hw]

/-- The transition map between two holomorphic charts is strictly differentiable at the image of
every common point, with an invertible complex linear derivative. -/
theorem exists_transition_deriv (h : IsHolomorphicChart φ) (h' : IsHolomorphicChart φ')
    {p : ComplexPoints y} (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) :
    ∃ A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ),
      HasStrictFDerivAt (fun w => φ' (φ.symm w)) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (φ p) := by
  obtain ⟨A, hA⟩ := h.exists_hasStrictFDerivAt h' hp hp'
  obtain ⟨B, hB⟩ := h'.exists_hasStrictFDerivAt h hp' hp
  have h₁ := comp_deriv_eq_id hp hp' hA hB
  have h₂ := comp_deriv_eq_id hp' hp hB hA
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B (fun u => DFunLike.congr_fun h₁ u)
    fun u => DFunLike.congr_fun h₂ u, hA⟩

end IsHolomorphicChart

end MathlibExt.AlgebraicGeometry.ComplexAnalytification
