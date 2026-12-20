/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultigroupHIVPrEP
public import MathlibExt.Analysis.ODE.SmoothDependence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward sensitivities and the number needed to treat for PrEP spillover

For the multigroup HIV model of `Domains.Biology.Epidemiology.MultigroupHIVPrEP` without
disease-induced death, the forward sensitivities `σ^k_j = ∂S_j/∂ε_k` and `γ^k_j = ∂I_j/∂ε_k` of a
solution with respect to the PrEP fraction `ε_k` of group `k` measure the direct effect of PrEP in
group `k` (`γ^k_k`) and its spillover on a group `j ≠ k` (`γ^k_j`). Piazzola, Safdar, Viguerie and
Gumel derive linear equations for them and approximations of the number needed to treat.

## Main results

* `spillover_equations`: let `δ_j = 0`, and let `θ` be a family of solutions of the system
  augmented by the constant `ε_k`, defined on an open order-connected set of times containing `0`
  and indexed by initial pairs in an open set containing `(x₀, ε_k)`, starting at those pairs and
  keeping every group nonempty. Then the sensitivities start at `0`, are the derivatives of the
  solution in `ε_k`, satisfy `σ^k_j + γ^k_j = 0`, and solve the spillover equations
  (`spilloverRHS`).
* `tendsto_nnt`, `tendsto_nnt_firstOrder` (Proposition 2.3, first formula): the number needed to
  treat over `[0, T]`, `T ΔE / (C(E₀) - C(E₀ + ΔE))` for a cumulative incidence `C` with
  derivative `c ≠ 0` at `E₀`, tends to `-T / c` as `ΔE → 0`. For the incidence `I_j' + μ I_j`,
  where for every `E` the count `I_j` has an interval-integrable time derivative on `[0, T]` and
  the same initial value, `c = g(T) + μ ∫₀ᵀ g` when `g(T)` is the derivative of `I_j(T)` in `E` and
  `∫₀ᵀ g` that of `∫₀ᵀ I_j` (`g` plays the role of `∂I_j/∂E_k = γ^k_j / S_k`).
* `integral_add_mul_eq`, `hasDerivAt_exp_mul`: the integration by parts behind it,
  `∫₀ᵀ (g' + μ g) = g(T) + μ ∫₀ᵀ g` when `g(0) = 0`, with `g' + μ g = e^{-μ t} (e^{μ t} g)'`.
* `abs_nnt_sub_le` (Proposition 2.3, second formula): if `μ ≥ 0`, `T ≥ 0`, `|g| ≤ M` on `(0, T]`
  and `μ T M < |g(T)|`, then `-T / (g(T) + μ ∫₀ᵀ g)` differs from `-T / g(T)` by at most
  `μ T M / (|g(T)| - μ T M) · |T / g(T)|`.

## References

* C. Piazzola, S. Safdar, A. Viguerie and A. B. Gumel, *Analytical and numerical methods for
  spillover effects in prioritized PrEP for HIV prevention*, arXiv:2508.08035v3 (2026),
  Section 2 (derivation of the spillover equations, Proposition 2.3).
-/

@[expose] public section

open Filter Topology Set

namespace Domains.Biology.Epidemiology.PrEPSpilloverSensitivity

open Domains.Biology.Epidemiology.MultigroupHIVPrEP

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- **Changing one PrEP fraction.** For parameters `P`, a group `k` and a number `e`, the
parameters `P` with the PrEP fraction of group `k` replaced by `e`: the fraction of group `j` is
`P.prep j + (if j = k then 1 else 0) * (e - P.prep k)`. -/
def withPrep (P : Params G) (k : G) (e : ℝ) : Params G :=
  { P with prep := fun j => P.prep j + (if j = k then 1 else 0) * (e - P.prep k) }

omit [Fintype G] in
/-- **The changed fraction.** For parameters `P`, a group `k` and a number `e`,
`(withPrep P k e).prep k = e`. -/
theorem withPrep_prep_self (P : Params G) (k : G) (e : ℝ) : (withPrep P k e).prep k = e := by
  simp [withPrep]

omit [Fintype G] in
/-- **The other fractions.** For parameters `P`, groups `j ≠ k` and a number `e`,
`(withPrep P k e).prep j = P.prep j`. -/
theorem withPrep_prep_of_ne (P : Params G) {j k : G} (h : j ≠ k) (e : ℝ) :
    (withPrep P k e).prep j = P.prep j := by
  simp [withPrep, h]

omit [Fintype G] in
@[simp] private theorem withPrep_mu (P : Params G) (k : G) (e : ℝ) :
    (withPrep P k e).mu = P.mu := rfl

omit [Fintype G] in
@[simp] private theorem withPrep_delta (P : Params G) (k : G) (e : ℝ) :
    (withPrep P k e).delta = P.delta := rfl

omit [Fintype G] in
@[simp] private theorem withPrep_contact (P : Params G) (k : G) (e : ℝ) :
    (withPrep P k e).contact = P.contact := rfl

omit [Fintype G] in
@[simp] private theorem withPrep_recruit (P : Params G) (k : G) (e : ℝ) :
    (withPrep P k e).recruit = P.recruit := rfl

omit [Fintype G] in
/-- **No change.** For parameters `P` and a group `k`, `withPrep P k (P.prep k) = P`. -/
theorem withPrep_self (P : Params G) (k : G) : withPrep P k (P.prep k) = P := by
  simp [withPrep]

/-- **The field augmented by a PrEP fraction.** For parameters `P` and a group `k`, the field on
pairs `z = (x, e)` of a state `x` and a PrEP fraction `e` of group `k`: its first component is
`field (withPrep P k e) x` and its second component is `0`. -/
noncomputable def augField (P : Params G) (k : G) (z : (G ⊕ G → ℝ) × ℝ) :
    (G ⊕ G → ℝ) × ℝ :=
  (field (withPrep P k z.2) z.1, 0)

/-- **The right-hand side of the PrEP spillover equations.** For parameters `P`, a group `k`, a
state `X` (infected `I_j = X (Sum.inl j)`, susceptible `S_j = X (Sum.inr j)`, group sizes
`N_m = groupSize X m`) and a sensitivity `ϑ` (with `σ_j = ϑ (Sum.inr j)` and
`γ_j = ϑ (Sum.inl j)`), write `ε_j = P.prep j`, `B = P.contact`, `μ = P.mu`,
`λ_j = ∑_m B j m * I_m / N_m`, `Λ_j = ∑_m B j m * γ_m / N_m` and
`Q_j = (1 - ε_j) * (Λ_j * S_j + λ_j * σ_j)`, and let `D_j` be `λ_j * S_j` if `j = k` and `0`
otherwise. The entries are `Q_j - D_j - μ γ_j` at `Sum.inl j` and `D_j - Q_j - μ σ_j` at
`Sum.inr j`. -/
noncomputable def spilloverRHS (P : Params G) (k : G) (X ϑ : G ⊕ G → ℝ) : G ⊕ G → ℝ :=
  Sum.elim
    (fun j => (1 - P.prep j) * ((∑ m, P.contact j m * (ϑ (Sum.inl m) / groupSize X m)) *
        X (Sum.inr j) + (∑ m, P.contact j m * prevalence X m) * ϑ (Sum.inr j)) -
      (if j = k then (∑ m, P.contact j m * prevalence X m) * X (Sum.inr j) else 0) -
      P.mu * ϑ (Sum.inl j))
    (fun j => -((1 - P.prep j) * ((∑ m, P.contact j m * (ϑ (Sum.inl m) / groupSize X m)) *
        X (Sum.inr j) + (∑ m, P.contact j m * prevalence X m) * ϑ (Sum.inr j))) +
      (if j = k then (∑ m, P.contact j m * prevalence X m) * X (Sum.inr j) else 0) -
      P.mu * ϑ (Sum.inr j))

/-- **States with nonempty groups.** The set of pairs `z` of a state and a PrEP fraction with
`groupSize z.1 m ≠ 0` for every group `m`. -/
def nonemptyGroups : Set ((G ⊕ G → ℝ) × ℝ) := {z | ∀ m, groupSize z.1 m ≠ 0}

omit [Fintype G] [DecidableEq G] in
/-- **`nonemptyGroups` is open.** For a finite type `G` of groups, `nonemptyGroups` is an open
set. -/
theorem isOpen_nonemptyGroups [Finite G] : IsOpen (nonemptyGroups (G := G)) := by
  have : nonemptyGroups (G := G) = ⋂ m, {z | groupSize z.1 m ≠ 0} := by
    ext z
    simp [nonemptyGroups]
  rw [this]
  exact isOpen_iInter_of_finite fun m => isOpen_ne_fun (by unfold groupSize; fun_prop)
    continuous_const

omit [DecidableEq G] in
private theorem cdFst (i : G ⊕ G) : ContDiff ℝ 1 fun z : (G ⊕ G → ℝ) × ℝ => z.1 i :=
  (contDiff_pi.1 contDiff_id i).comp contDiff_fst

/-- **Smoothness of the augmented field.** For parameters `P` and a group `k`, `augField P k` is
`C¹` on `nonemptyGroups`. -/
theorem contDiffOn_augField (P : Params G) (k : G) :
    ContDiffOn ℝ 1 (augField P k) nonemptyGroups := by
  have hprev : ∀ m, ContDiffOn ℝ 1 (fun z : (G ⊕ G → ℝ) × ℝ => prevalence z.1 m)
      nonemptyGroups := fun m =>
    (cdFst (Sum.inl m)).contDiffOn.div ((cdFst (Sum.inr m)).add (cdFst (Sum.inl m))).contDiffOn
      fun z hz => hz m
  have hc : ∀ j, ContDiff ℝ 1 fun z : (G ⊕ G → ℝ) × ℝ => 1 - (withPrep P k z.2).prep j :=
    fun j => contDiff_const.sub (contDiff_const.add (contDiff_const.mul
      (contDiff_snd.sub contDiff_const)))
  refine ContDiffOn.prodMk ?_ contDiffOn_const
  rw [contDiffOn_pi]
  rintro (j | j)
  · simp only [field, fieldOf_inl, withPrep_mu, withPrep_delta, withPrep_contact]
    exact (((hc j).contDiffOn.mul (ContDiffOn.sum fun m _ => contDiffOn_const.mul (hprev m))).mul
      (cdFst (Sum.inr j)).contDiffOn).sub (contDiffOn_const.mul (cdFst (Sum.inl j)).contDiffOn)
  · simp only [field, fieldOf_inr, withPrep_mu, withPrep_recruit, withPrep_contact]
    exact (contDiffOn_const.sub (((hc j).contDiffOn.mul (ContDiffOn.sum fun m _ =>
      contDiffOn_const.mul (hprev m))).mul (cdFst (Sum.inr j)).contDiffOn)).sub
      (contDiffOn_const.mul (cdFst (Sum.inr j)).contDiffOn)

/-- **Derivative of a prevalence.** For a state `X`, a direction `v` and a group `m`, with
`N_m = groupSize X m`, the number
`v (Sum.inl m) / N_m - X (Sum.inl m) * (v (Sum.inr m) + v (Sum.inl m)) / N_m ^ 2`. -/
noncomputable def dPrevalence (X v : G ⊕ G → ℝ) (m : G) : ℝ :=
  v (Sum.inl m) / groupSize X m -
    X (Sum.inl m) * (v (Sum.inr m) + v (Sum.inl m)) / groupSize X m ^ 2

/-- **Derivative of the augmented field, infected entries.** For parameters `P`, a group `k`, a
point `p ∈ nonemptyGroups`, a direction `w` and a group `j`, write `S_j = p.1 (Sum.inr j)`,
`λ_j = ∑_m P.contact j m * prevalence p.1 m`, `dλ_j = ∑_m P.contact j m * dPrevalence p.1 w.1 m`
and `c_j = 1 - (withPrep P k p.2).prep j`. Then the entry at `Sum.inl j` of the first component
of the derivative of `augField P k` at `p` applied to `w` is
`c_j * (dλ_j * S_j + λ_j * w.1 (Sum.inr j)) - (if j = k then 1 else 0) * w.2 * (λ_j * S_j)`
minus `(P.mu + P.delta j) * w.1 (Sum.inl j)`. -/
theorem fderiv_augField_inl {P : Params G} {k : G} {p : (G ⊕ G → ℝ) × ℝ}
    (hp : p ∈ nonemptyGroups) (w : (G ⊕ G → ℝ) × ℝ) (j : G) :
    (fderiv ℝ (augField P k) p w).1 (Sum.inl j) =
      (1 - (withPrep P k p.2).prep j) * ((∑ m, P.contact j m * dPrevalence p.1 w.1 m) *
        p.1 (Sum.inr j) + (∑ m, P.contact j m * prevalence p.1 m) * w.1 (Sum.inr j)) -
      (if j = k then 1 else 0) * w.2 * ((∑ m, P.contact j m * prevalence p.1 m) *
        p.1 (Sum.inr j)) - (P.mu + P.delta j) * w.1 (Sum.inl j) := by
  have hD : HasFDerivAt (augField P k) (fderiv ℝ (augField P k) p) p :=
    ((contDiffOn_augField P k).differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_nonemptyGroups.mem_nhds hp) |>.hasFDerivAt
  have hcomp := (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl j) _).comp p (hasFDerivAt_fst.comp p hD)
  have hA : ∀ i : G ⊕ G, HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => z.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G ⊕ G => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ)) p := fun i =>
    (hasFDerivAt_apply (𝕜 := ℝ) i p.1).comp p hasFDerivAt_fst
  have hprev : ∀ m, ∃ L : ((G ⊕ G → ℝ) × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => prevalence z.1 m) L p ∧
      ∀ w, L w = dPrevalence p.1 w.1 m := by
    intro m
    have hinv := (hasFDerivAt_inv (hp m)).comp p ((hA (Sum.inr m)).add (hA (Sum.inl m)))
    refine ⟨_, (hA (Sum.inl m)).mul hinv, fun w => ?_⟩
    have := hp m
    simp [dPrevalence, groupSize]
    field_simp
    ring
  choose L hL hLw using hprev
  have hc : HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => 1 - (withPrep P k z.2).prep j)
      (-((if j = k then (1 : ℝ) else 0) • ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ)) p := by
    have hs2 : HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => z.2 - P.prep k)
        (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ) p := by
      have h0 := (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt (x := p)
      simpa using h0
    have := (hs2.const_mul
      (if j = k then (1 : ℝ) else 0)).const_add (P.prep j) |>.const_sub 1
    simpa [withPrep] using this
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ => (hL m).const_mul (P.contact j m)
  have h := ((hc.mul hsum).mul (hA (Sum.inr j))).sub ((hA (Sum.inl j)).const_mul (P.mu + P.delta j))
  have heq := hcomp.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp [augField, field, fieldOf_inl]))
  have := congrArg (fun T => T w) heq
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [show (fderiv ℝ (augField P k) p w).1 (Sum.inl j) = _ from this]
  simp [hLw]
  split_ifs <;> simp <;> ring

/-- **Derivative of the augmented field, susceptible entries.** For parameters `P`, a group `k`,
a point `p ∈ nonemptyGroups`, a direction `w` and a group `j`, write `S_j = p.1 (Sum.inr j)`,
`λ_j = ∑_m P.contact j m * prevalence p.1 m`, `dλ_j = ∑_m P.contact j m * dPrevalence p.1 w.1 m`
and `c_j = 1 - (withPrep P k p.2).prep j`. Then the entry at `Sum.inr j` of the first component
of the derivative of `augField P k` at `p` applied to `w` is
`(if j = k then 1 else 0) * w.2 * (λ_j * S_j) - c_j * (dλ_j * S_j + λ_j * w.1 (Sum.inr j))`
minus `P.mu * w.1 (Sum.inr j)`. -/
theorem fderiv_augField_inr {P : Params G} {k : G} {p : (G ⊕ G → ℝ) × ℝ}
    (hp : p ∈ nonemptyGroups) (w : (G ⊕ G → ℝ) × ℝ) (j : G) :
    (fderiv ℝ (augField P k) p w).1 (Sum.inr j) =
      -((1 - (withPrep P k p.2).prep j) * ((∑ m, P.contact j m * dPrevalence p.1 w.1 m) *
        p.1 (Sum.inr j) + (∑ m, P.contact j m * prevalence p.1 m) * w.1 (Sum.inr j))) +
      (if j = k then 1 else 0) * w.2 * ((∑ m, P.contact j m * prevalence p.1 m) *
        p.1 (Sum.inr j)) - P.mu * w.1 (Sum.inr j) := by
  have hD : HasFDerivAt (augField P k) (fderiv ℝ (augField P k) p) p :=
    ((contDiffOn_augField P k).differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_nonemptyGroups.mem_nhds hp) |>.hasFDerivAt
  have hcomp := (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) _).comp p (hasFDerivAt_fst.comp p hD)
  have hA : ∀ i : G ⊕ G, HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => z.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G ⊕ G => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ)) p := fun i =>
    (hasFDerivAt_apply (𝕜 := ℝ) i p.1).comp p hasFDerivAt_fst
  have hprev : ∀ m, ∃ L : ((G ⊕ G → ℝ) × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => prevalence z.1 m) L p ∧
      ∀ w, L w = dPrevalence p.1 w.1 m := by
    intro m
    have hinv := (hasFDerivAt_inv (hp m)).comp p ((hA (Sum.inr m)).add (hA (Sum.inl m)))
    refine ⟨_, (hA (Sum.inl m)).mul hinv, fun w => ?_⟩
    have := hp m
    simp [dPrevalence, groupSize]
    field_simp
    ring
  choose L hL hLw using hprev
  have hc : HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => 1 - (withPrep P k z.2).prep j)
      (-((if j = k then (1 : ℝ) else 0) • ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ)) p := by
    have hs2 : HasFDerivAt (fun z : (G ⊕ G → ℝ) × ℝ => z.2 - P.prep k)
        (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ) p := by
      have h0 := (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt (x := p)
      simpa using h0
    have := (hs2.const_mul (if j = k then (1 : ℝ) else 0)).const_add (P.prep j) |>.const_sub 1
    simpa [withPrep] using this
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ => (hL m).const_mul (P.contact j m)
  have h := (((hc.mul hsum).mul (hA (Sum.inr j))).const_sub (P.recruit j)).sub
    ((hA (Sum.inr j)).const_mul P.mu)
  have heq := hcomp.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp [augField, field, fieldOf_inr]))
  have := congrArg (fun T => T w) heq
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [show (fderiv ℝ (augField P k) p w).1 (Sum.inr j) = _ from this]
  simp [hLw]
  split_ifs <;> simp <;> ring

/-- **The PrEP coordinate of the derivative.** For parameters `P`, a group `k`, a point
`p ∈ nonemptyGroups` and a direction `w`, the second component of the derivative of
`augField P k` at `p` applied to `w` is `0`. -/
theorem fderiv_augField_snd {P : Params G} {k : G} {p : (G ⊕ G → ℝ) × ℝ}
    (hp : p ∈ nonemptyGroups) (w : (G ⊕ G → ℝ) × ℝ) : (fderiv ℝ (augField P k) p w).2 = 0 := by
  have hD : HasFDerivAt (augField P k) (fderiv ℝ (augField P k) p) p :=
    ((contDiffOn_augField P k).differentiableOn one_ne_zero p hp).differentiableAt
      (isOpen_nonemptyGroups.mem_nhds hp) |>.hasFDerivAt
  have hcomp := (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp p hD
  have h0 : HasFDerivAt (fun z => (augField P k z).2) (0 : ((G ⊕ G → ℝ) × ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  have := congrArg (fun T => T w) (hcomp.unique h0)
  simpa using this

omit [Fintype G] [DecidableEq G] in
/-- A function with zero derivative on an order-connected set is constant there. -/
private theorem eq_of_hasDerivAt_zero {J : Set ℝ} (hJc : J.OrdConnected) {f : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivAt f 0 t) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : f b = f a := by
  have key : ∀ {a b : ℝ}, a ∈ J → b ∈ J → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ J := hJc.out ha hb
    exact constant_of_has_deriv_right_zero
      (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) b
      (right_mem_Icc.2 hab)
  rcases le_total a b with hab | hab
  · exact key ha hb hab
  · exact (key hb ha hab).symm

/-- **Forward sensitivities.** For a map `θ` (read `θ (t, z)` as the state-and-fraction pair at
time `t` of the solution started from `z`), an initial state `x₀`, a PrEP fraction `e` and a time
`t`, the first component of the derivative of `z ↦ θ (t, z)` at `(x₀, e)` in the direction
`(0, 1)`. For parameters `P` and a group `k`, under the hypotheses of `spillover_equations`
(among them `P.delta j = 0` for every `j`, `θ` a family of integral curves of `augField P k`
on a time interval `J` with `θ (0, z) = z`, and `e = P.prep k`), for `t ∈ J` it is the derivative
in `e` of the state at time `t`: its entries are `σ_j = ∂S_j/∂ε_k` at `Sum.inr j` and
`γ_j = ∂I_j/∂ε_k` at `Sum.inl j`, where `ε_k` is the PrEP fraction of group `k`. -/
noncomputable def sensitivity (θ : ℝ × ((G ⊕ G → ℝ) × ℝ) → (G ⊕ G → ℝ) × ℝ)
    (x₀ : G ⊕ G → ℝ) (e t : ℝ) : G ⊕ G → ℝ :=
  (fderiv ℝ (fun z => θ (t, z)) (x₀, e) (0, 1)).1

/-- **The PrEP spillover equations (derived in Section 2 of the source).** Let `P` have no
disease-induced death (`P.delta j = 0` for every `j`) and let `k` be a group. Let `U₀` be an open
set of state-and-fraction pairs containing `(x₀, P.prep k)`, let `J` be an open order-connected
set of times containing `0`, and let `θ` map `J ×ˢ U₀` into `nonemptyGroups`, with
`θ (0, z) = z` and `t ↦ θ (t, z)` an integral curve of `augField P k` on `J` for every `z ∈ U₀`.
Write `ϑ t = sensitivity θ x₀ (P.prep k) t` and `X t = (θ (t, (x₀, P.prep k))).1`. Then
`ϑ 0 = 0`; for every `t ∈ J`, `e ↦ (θ (t, (x₀, e))).1` has derivative `ϑ t` at `P.prep k`;
for every `t ∈ J` and group `j`, `ϑ t (Sum.inr j) + ϑ t (Sum.inl j) = 0`; and for every
`t ∈ J`, `ϑ` has derivative `spilloverRHS P k (X t) (ϑ t)` at `t`. -/
theorem spillover_equations {P : Params G} (k : G) (hδ : ∀ j, P.delta j = 0)
    {U₀ : Set ((G ⊕ G → ℝ) × ℝ)} {J : Set ℝ}
    {θ : ℝ × ((G ⊕ G → ℝ) × ℝ) → (G ⊕ G → ℝ) × ℝ} (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) (hmaps : MapsTo θ (J ×ˢ U₀) nonemptyGroups)
    (hθ₀ : ∀ z ∈ U₀, θ (0, z) = z)
    (hθ : ∀ z ∈ U₀, IsIntegralCurveOn (fun t => θ (t, z)) (fun _ => augField P k) J)
    {x₀ : G ⊕ G → ℝ} (hx₀ : (x₀, P.prep k) ∈ U₀) :
    sensitivity θ x₀ (P.prep k) 0 = 0 ∧
    (∀ t ∈ J, HasDerivAt (fun e => (θ (t, (x₀, e))).1) (sensitivity θ x₀ (P.prep k) t)
      (P.prep k)) ∧
    (∀ t ∈ J, ∀ j, sensitivity θ x₀ (P.prep k) t (Sum.inr j) +
      sensitivity θ x₀ (P.prep k) t (Sum.inl j) = 0) ∧
    ∀ t ∈ J, HasDerivAt (sensitivity θ x₀ (P.prep k))
      (spilloverRHS P k (θ (t, (x₀, P.prep k))).1 (sensitivity θ x₀ (P.prep k) t)) t := by
  set z₀ : (G ⊕ G → ℝ) × ℝ := (x₀, P.prep k) with hz₀
  set W : ℝ → (G ⊕ G → ℝ) × ℝ := fun t => fderiv ℝ (fun y => θ (t, y)) z₀ (0, 1) with hWdef
  have hsens : ∀ t, sensitivity θ x₀ (P.prep k) t = (W t).1 := fun t => rfl
  have hvar : ∀ t ∈ J, HasDerivAt W (fderiv ℝ (augField P k) (θ (t, z₀)) (W t)) t :=
    fun t ht => ODE.hasDerivAt_fderiv_solutions_apply isOpen_nonemptyGroups hU₀ hJ hJc
      (contDiffOn_augField P k) hmaps hθ₀ hθ h0J ht hx₀ (0, 1)
  have hmem : ∀ t ∈ J, θ (t, z₀) ∈ nonemptyGroups := fun t ht => hmaps ⟨ht, hx₀⟩
  -- the PrEP coordinate of the trajectory stays at `ε_k`
  have hcurve : ∀ t ∈ J, HasDerivAt (fun s => θ (s, z₀)) (augField P k (θ (t, z₀))) t :=
    fun t ht => (hθ z₀ hx₀ t ht).hasDerivAt (hJ.mem_nhds ht)
  have hsnd : ∀ t ∈ J, (θ (t, z₀)).2 = P.prep k := by
    intro t ht
    have h := eq_of_hasDerivAt_zero hJc (f := fun s => (θ (s, z₀)).2) (fun s hs => by
      have := (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s
        (hcurve s hs)
      exact this) h0J ht
    simpa [hθ₀ z₀ hx₀] using h
  -- initial value of the sensitivity
  have hW0 : W 0 = (0, 1) := by
    have hloc : (fun y => θ (0, y)) =ᶠ[𝓝 z₀] id :=
      Filter.eventually_of_mem (hU₀.mem_nhds hx₀) fun y hy => hθ₀ y hy
    simp only [hWdef, hloc.fderiv_eq]
    rw [fderiv_id]
    rfl
  -- the PrEP component of the sensitivity stays at `1`
  have hW2 : ∀ t ∈ J, (W t).2 = 1 := by
    intro t ht
    have h := eq_of_hasDerivAt_zero hJc (f := fun s => (W s).2) (fun s hs => by
      have := (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s (hvar s hs)
      have e : (ContinuousLinearMap.snd ℝ (G ⊕ G → ℝ) ℝ)
          (fderiv ℝ (augField P k) (θ (s, z₀)) (W s)) = 0 := fderiv_augField_snd (hmem s hs) _
      rw [e] at this
      exact this) h0J ht
    simpa [hW0] using h
  -- the sensitivity of each group size vanishes
  have hsum0 : ∀ t ∈ J, ∀ j, (W t).1 (Sum.inr j) + (W t).1 (Sum.inl j) = 0 := by
    intro t ht j
    have hd : ∀ s ∈ J, HasDerivAt (fun s => ((W s).1 (Sum.inr j) + (W s).1 (Sum.inl j)) *
        Real.exp (P.mu * s)) 0 s := by
      intro s hs
      have h1 := (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s (hvar s hs)
      have hi := (hasDerivAt_pi.1 h1 (Sum.inr j)).add (hasDerivAt_pi.1 h1 (Sum.inl j))
      have hE : HasDerivAt (fun s => Real.exp (P.mu * s)) (Real.exp (P.mu * s) * P.mu) s := by
        simpa using ((hasDerivAt_id' s).const_mul P.mu).exp
      convert hi.mul hE using 1
      · rfl
      · simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', Pi.add_apply]
        rw [fderiv_augField_inr (hmem s hs), fderiv_augField_inl (hmem s hs), hδ j]
        ring
    have h := eq_of_hasDerivAt_zero hJc hd h0J ht
    simp only [hW0, Pi.zero_apply, add_zero, mul_zero, zero_mul] at h
    have hE := Real.exp_pos (P.mu * t)
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hE.ne'
  refine ⟨by simp [hsens, hW0], fun t ht => ?_, fun t ht j => hsum0 t ht j, fun t ht => ?_⟩
  · -- the sensitivity is the derivative in the PrEP fraction
    have hθt : HasFDerivAt (fun y => θ (t, y)) (fderiv ℝ (fun y => θ (t, y)) z₀) z₀ :=
      (ODE.hasFDerivAt_solutions_initial isOpen_nonemptyGroups hU₀ hJ hJc
        (contDiffOn_augField P k) hmaps hθ₀ hθ h0J ht hx₀).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun e : ℝ => ((x₀, e) : (G ⊕ G → ℝ) × ℝ)) (0, 1) (P.prep k) :=
      (hasDerivAt_const (P.prep k) x₀).prodMk (hasDerivAt_id (P.prep k))
    have h2 := hθt.comp_hasDerivAt (P.prep k) hline
    have h3 := (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt _ h2
    exact h3
  · -- the spillover equations
    have h1 := (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t (hvar t ht)
    have hp2 := hsnd t ht
    have hdp : ∀ m, dPrevalence (θ (t, z₀)).1 (W t).1 m =
        (W t).1 (Sum.inl m) / groupSize (θ (t, z₀)).1 m := by
      intro m
      simp [dPrevalence, hsum0 t ht m]
    have key : (ContinuousLinearMap.fst ℝ (G ⊕ G → ℝ) ℝ)
        (fderiv ℝ (augField P k) (θ (t, z₀)) (W t)) =
        spilloverRHS P k (θ (t, z₀)).1 (sensitivity θ x₀ (P.prep k) t) := by
      funext i
      rcases i with j | j
      · rw [ContinuousLinearMap.coe_fst', fderiv_augField_inl (hmem t ht), hp2, withPrep_self,
          hW2 t ht, hδ j]
        simp only [hdp, spilloverRHS, Sum.elim_inl, hsens]
        split_ifs <;> ring
      · rw [ContinuousLinearMap.coe_fst', fderiv_augField_inr (hmem t ht), hp2, withPrep_self,
          hW2 t ht]
        simp only [hdp, spilloverRHS, Sum.elim_inr, hsens]
        split_ifs <;> ring
    rw [← key]
    exact h1

/-! ### Proposition 2.3: the number needed to treat -/

/-- **Number needed to treat.** For a horizon `T`, a cumulative incidence `C` (a function of the
number of PrEP users), a baseline number `E₀` and an increment `ΔE`, the number
`T * ΔE / (C E₀ - C (E₀ + ΔE))` of additional person-years on PrEP per infection prevented. -/
noncomputable def nnt (T : ℝ) (C : ℝ → ℝ) (E₀ ΔE : ℝ) : ℝ := T * ΔE / (C E₀ - C (E₀ + ΔE))

omit [Fintype G] [DecidableEq G] in
/-- **First-order number needed to treat.** If `C` has derivative `c ≠ 0` at `E₀`, then
`nnt T C E₀ ΔE` tends to `-T / c` as `ΔE → 0` with `ΔE ≠ 0`. -/
theorem tendsto_nnt {T c E₀ : ℝ} {C : ℝ → ℝ} (hC : HasDerivAt C c E₀) (hc : c ≠ 0) :
    Tendsto (nnt T C E₀) (𝓝[≠] 0) (𝓝 (-T / c)) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hC
  have h2 : Tendsto (fun h : ℝ => -T / (h⁻¹ • (C (E₀ + h) - C E₀))) (𝓝[≠] 0) (𝓝 (-T / c)) :=
    tendsto_const_nhds.div hs hc
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : h ≠ 0 := hh
  simp only [nnt, smul_eq_mul]
  by_cases hd : C (E₀ + h) - C E₀ = 0
  · have : C E₀ - C (E₀ + h) = 0 := by linarith
    simp [hd, this]
  · have : C E₀ - C (E₀ + h) ≠ 0 := fun h' => hd (by linarith)
    field_simp
    ring

omit [Fintype G] [DecidableEq G] in
/-- **Cumulative incidence.** If `I` has derivative `I' t` at every `t` between `0` and `T` and
`I'` is interval integrable on `[0, T]`, then for every `μ`,
`∫ t in 0..T, (I' t + μ * I t) = I T - I 0 + μ * ∫ t in 0..T, I t`. -/
theorem integral_incidence_eq {I I' : ℝ → ℝ} {μ T : ℝ}
    (hI : ∀ t ∈ uIcc 0 T, HasDerivAt I (I' t) t)
    (hint : IntervalIntegrable I' MeasureTheory.volume 0 T) :
    ∫ t in (0 : ℝ)..T, (I' t + μ * I t) = I T - I 0 + μ * ∫ t in (0 : ℝ)..T, I t := by
  have hcont : ContinuousOn I (uIcc 0 T) := fun t ht => (hI t ht).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_add hint (hcont.intervalIntegrable.const_mul μ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hI hint, intervalIntegral.integral_const_mul]

omit [Fintype G] [DecidableEq G] in
/-- **Proposition 2.3, first formula.** Let `I E t` be the number of infected in a group at time
`t` when the number of PrEP users is `E`, with time derivative `I' E t`, so that the incidence is
`I' E t + μ * I E t`. Assume that for every `E`: `I E` has derivative `I' E t` at every `t`
between `0` and `T`, `I' E` is interval integrable on `[0, T]`, and `I E 0 = I E₀ 0`. Assume that
`E ↦ I E T` has derivative `g T` and `E ↦ ∫ t in 0..T, I E t` has derivative
`∫ t in 0..T, g t` at `E₀`, and that `g T + μ * ∫ t in 0..T, g t ≠ 0`. Then the number needed
to treat for the cumulative incidence `E ↦ ∫ t in 0..T, (I' E t + μ * I E t)` tends to
`-T / (g T + μ * ∫ t in 0..T, g t)` as the increment tends to `0` (increments `≠ 0`). Here `g`
plays the role of the source's `γ^k_j / S_k = ∂I_j/∂E_k`, the derivative of the infected number
`I_j` of group `j` in the number `E_k` of PrEP users of group `k`. -/
theorem tendsto_nnt_firstOrder {I I' : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {μ T E₀ : ℝ}
    (hI : ∀ E, ∀ t ∈ uIcc 0 T, HasDerivAt (I E) (I' E t) t)
    (hint : ∀ E, IntervalIntegrable (I' E) MeasureTheory.volume 0 T)
    (hI0 : ∀ E, I E 0 = I E₀ 0)
    (hgT : HasDerivAt (fun E => I E T) (g T) E₀)
    (hgint : HasDerivAt (fun E => ∫ t in (0 : ℝ)..T, I E t) (∫ t in (0 : ℝ)..T, g t) E₀)
    (hden : g T + μ * ∫ t in (0 : ℝ)..T, g t ≠ 0) :
    Tendsto (nnt T (fun E => ∫ t in (0 : ℝ)..T, (I' E t + μ * I E t)) E₀) (𝓝[≠] 0)
      (𝓝 (-T / (g T + μ * ∫ t in (0 : ℝ)..T, g t))) := by
  refine tendsto_nnt ?_ hden
  have e : (fun E => ∫ t in (0 : ℝ)..T, (I' E t + μ * I E t)) =
      fun E => I E T - I E₀ 0 + μ * ∫ t in (0 : ℝ)..T, I E t := by
    funext E
    rw [integral_incidence_eq (hI E) (hint E), hI0 E]
  rw [e]
  exact (hgT.sub_const (I E₀ 0)).add (hgint.const_mul μ)

omit [Fintype G] [DecidableEq G] in
/-- **Integration by parts in Proposition 2.3.** If `g` has derivative `g' t` at every `t` between
`0` and `T`, `g'` is interval integrable on `[0, T]` and `g 0 = 0`, then for every `μ`,
`∫ t in 0..T, (g' t + μ * g t) = g T + μ * ∫ t in 0..T, g t`. -/
theorem integral_add_mul_eq {g g' : ℝ → ℝ} {μ T : ℝ}
    (hg : ∀ t ∈ uIcc 0 T, HasDerivAt g (g' t) t)
    (hint : IntervalIntegrable g' MeasureTheory.volume 0 T) (hg0 : g 0 = 0) :
    ∫ t in (0 : ℝ)..T, (g' t + μ * g t) = g T + μ * ∫ t in (0 : ℝ)..T, g t := by
  rw [integral_incidence_eq hg hint, hg0, sub_zero]

omit [Fintype G] [DecidableEq G] in
/-- **The weighted derivative of Proposition 2.3.** If `g` has derivative `g'` at `t`, then for
every `μ`, `s ↦ exp (μ * s) * g s` has derivative `exp (μ * t) * (g' + μ * g t)` at `t`; that is,
`e^{-μ t} d/dt [e^{μ t} g(t)] = g'(t) + μ g(t)`. -/
theorem hasDerivAt_exp_mul {g : ℝ → ℝ} {g' μ t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => Real.exp (μ * s) * g s) (Real.exp (μ * t) * (g' + μ * g t)) t := by
  have hE : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
    simpa using ((hasDerivAt_id' t).const_mul μ).exp
  convert hE.mul hg using 1
  ring

omit [Fintype G] [DecidableEq G] in
/-- **Proposition 2.3, second formula, with an error bound.** Let `0 ≤ μ`, `0 ≤ T`,
`|g t| ≤ M` for every `t ∈ (0, T]`, and `μ * T * M < |g T|`. Then
`|-T / (g T + μ * ∫ t in 0..T, g t) - -T / g T| ≤ μ * T * M / (|g T| - μ * T * M) * |T / g T|`,
so the first-order number needed to treat equals `-T / g T` up to the relative error
`μ * T * M / (|g T| - μ * T * M)`. -/
theorem abs_nnt_sub_le {g : ℝ → ℝ} {μ T M : ℝ} (hμ : 0 ≤ μ) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Ioc 0 T, |g t| ≤ M) (hsmall : μ * T * M < |g T|) :
    |-T / (g T + μ * ∫ t in (0 : ℝ)..T, g t) - -T / g T| ≤
      μ * T * M / (|g T| - μ * T * M) * |T / g T| := by
  set a := g T
  set b := μ * ∫ t in (0 : ℝ)..T, g t
  set η := μ * T * M
  have hM : 0 ≤ M ∨ T = 0 := by
    rcases eq_or_lt_of_le hT with h | h
    · exact Or.inr h.symm
    · exact Or.inl ((abs_nonneg _).trans (hg T ⟨h, le_rfl⟩))
  have hb : |b| ≤ η := by
    have h1 : ‖∫ t in (0 : ℝ)..T, g t‖ ≤ M * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rw [uIoc_of_le hT] at ht
        simpa [Real.norm_eq_abs] using hg t ht
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at h1
    simp only [b, η, abs_mul, abs_of_nonneg hμ]
    nlinarith
  have hη0 : 0 ≤ η := (abs_nonneg b).trans hb
  have ha : 0 < |a| := lt_of_le_of_lt hη0 hsmall
  have ha0 : a ≠ 0 := abs_pos.1 ha
  have hab : |a| - η ≤ |a + b| := by
    have := abs_sub_abs_le_abs_sub a (-b)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have hab0 : a + b ≠ 0 := fun h => by
    rw [h, abs_zero] at hab
    linarith
  have key : -T / (a + b) - -T / a = T * b / (a * (a + b)) := by
    field_simp
    ring
  have hd : 0 < |a| - η := by linarith
  rw [key, abs_div, abs_mul T b, abs_mul a (a + b), abs_div T a, div_mul_div_comm, mul_comm η |T|]
  apply div_le_div₀ (mul_nonneg (abs_nonneg T) hη0) (mul_le_mul_of_nonneg_left hb (abs_nonneg T))
    (mul_pos hd ha)
  rw [mul_comm (|a| - η)]
  exact mul_le_mul_of_nonneg_left hab ha.le

end Domains.Biology.Epidemiology.PrEPSpilloverSensitivity
