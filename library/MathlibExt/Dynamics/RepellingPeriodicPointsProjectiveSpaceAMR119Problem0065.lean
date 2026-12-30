/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ProjectiveSpaceSelfMapLift
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Repelling periodic points of holomorphic self-maps of ℙᵏ (SCV problem list, Problem 68)

Every holomorphic self-map of `ℙᵏ`, `k ≥ 1`, of degree at least two has a repelling periodic point.
This answers the first question of Problem 68 (N. Sibony) of the Several Complex Variables Problem
List.

A holomorphic self-map of `ℙᵏ` of degree `d` is given by a homogeneous lift `P` of degree `d`
without common zeros other than `0`. All arguments take place on `ℂᵏ⁺¹`.

## Main definitions

The declarations of this module are in the namespace
`MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted`.

* `HasRepellingPeriodicPoint`: the map with lift `P` of degree `d` has a repelling periodic point.
* `everyEndomorphismHasRepellingPeriodicPoint`: the statement for all `k ≥ 1`, all `d ≥ 2` and all
  lifts of degree `d`.

## Main results

* `everyEndomorphismHasRepellingPeriodicPoint_holds`: that statement is true.

## Proof

The lift is integral over the ring of polynomials in its components, so the critical values lie in
the zero set of a nonzero homogeneous polynomial, and so do their images under iterates. Outside
these zero sets the fibres of the `n`-th iterate have `qⁿ` points. An entire function on a line,
the product of a polynomial over the fibres, shows that few inverse branches over a disc meet the
zero set of that polynomial. Hence most branches of a high iterate exist over discs and are nearly
constant there; averaging over directions and a two constants inequality for homogeneous parts
extend most of them to balls. For each radius `τ > 0` and all large `n` depending on `τ`, the mean
of `log |S|` over fibres stays bounded below somewhere in every `ball x τ` with `‖x‖ ≤ ρ`, so half
of a fibre lies in a fixed compact set. Covering this set by finitely many
balls gives a cycle of contracting inverse branches, whose fixed point is a repelling periodic
point.

Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problem 68 (not read; unverified). UnsolvedMath record
UM-00800269 (`AMR-119-0065`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. Resolution: J.-Y.
Briend, J. Duval, Exposants de Liapounoff et distribution des points périodiques d'un endomorphisme
de ℂℙᵏ, Acta Math. 182 (1999), 143-157 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

open Polynomial

/-- The map of `ℙᵏ` with lift `P` of degree `d` has a repelling periodic point: for some `n ≥ 1`
and `x ≠ 0`, `Pⁿ(x) = c x` with `c ≠ 0` (so `[x]` has period dividing `n`), and every eigenvalue of
the differential of the `n`-th iterate at `[x]` has modulus `> 1`. These eigenvalues are the roots
of `charpoly(c⁻¹ D(Pⁿ)(x)) / (X - dⁿ)`: by Euler's identity `c⁻¹ D(Pⁿ)(x)` has the eigenvalue `dⁿ`
on `ℂ x`, and the remaining factor is the characteristic polynomial of the induced map on
`ℂᵏ⁺¹ / ℂ x`, the tangent space of `ℙᵏ` at `[x]`. -/
def HasRepellingPeriodicPoint {k : ℕ} (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) (d : ℕ) :
    Prop :=
  ∃ (n : ℕ) (x : Fin (k + 1) → ℂ) (c : ℂ), 1 ≤ n ∧ x ≠ 0 ∧ c ≠ 0 ∧
    (liftMap P)^[n] x = c • x ∧
      ∀ μ : ℂ, (LinearMap.charpoly ((c⁻¹ • fderiv ℂ ((liftMap P)^[n]) x :
        (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ) /ₘ
          (X - C ((d : ℂ) ^ n))).IsRoot μ → 1 < ‖μ‖

/-- SCV Problem List, Problem 68 (first question, N. Sibony): every holomorphic self-map of `ℙᵏ`,
`k ≥ 1`, of degree at least two has a repelling periodic point. -/
def everyEndomorphismHasRepellingPeriodicPoint : Prop :=
  ∀ (k d : ℕ) (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ), 1 ≤ k → 2 ≤ d →
    IsHolomorphicSelfMapLift P d → HasRepellingPeriodicPoint P d

end MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

end

namespace MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

open Polynomial Topology MeasureTheory

section Final

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma differentiable_lift : Differentiable ℂ (liftMap P) := by
  refine differentiable_pi.2 fun i x ↦ ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) (P i)) x trivial).differentiableAt

private lemma lift_smul (h : IsHolomorphicSelfMapLift P d) (c : ℂ) (z : Fin (k + 1) → ℂ) :
    liftMap P (c • z) = c ^ d • liftMap P z := by
  funext j
  simp only [liftMap, Pi.smul_apply, smul_eq_mul]
  rw [(h.1 j).eval_smul]

private lemma iterate_smul (h : IsHolomorphicSelfMapLift P d) (n : ℕ) (c : ℂ)
    (z : Fin (k + 1) → ℂ) :
    (liftMap P)^[n] (c • z) = c ^ (d ^ n) • (liftMap P)^[n] z := by
  induction n generalizing c z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, lift_smul h, ih, Function.iterate_succ_apply, ← pow_mul,
      pow_succ']

/-- A contracting inverse branch of an iterate yields a repelling periodic point. -/
private lemma repelling_of_contracting (h : IsHolomorphicSelfMapLift P d)
    {a : Fin (k + 1) → ℂ} {s : ℝ} (hs : 0 < s) {G : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ}
    (hGd : DifferentiableOn ℂ G (ball a s)) (hGm : Set.MapsTo G (ball a s) (ball a (s / 4)))
    {n : ℕ} (hn : 1 ≤ n) (hG : ∀ x ∈ ball a s, (liftMap P)^[n] (G x) = x)
    (h0 : (0 : Fin (k + 1) → ℂ) ∉ ball a s) : HasRepellingPeriodicPoint P d := by
  have hsub : ∀ x ∈ closedBall a (s / 4), ball x (3 * s / 4) ⊆ ball a s := by
    intro x hx
    refine ball_subset_ball' ?_
    have : dist x a ≤ s / 4 := hx
    linarith
  have hmaps : ∀ x ∈ closedBall a (s / 4), Set.MapsTo G (ball x (3 * s / 4))
      (closedBall (G x) (s / 2)) := by
    intro x hx y hy
    have h1 := hGm (hsub x hx hy)
    have h2 := hGm (hsub x hx (mem_ball_self (by positivity)))
    rw [mem_ball] at h1 h2
    rw [mem_closedBall]
    linarith [dist_triangle_right (G y) (G x) a]
  have hself : Set.MapsTo G (closedBall a (s / 4)) (closedBall a (s / 4)) := by
    intro x hx
    exact ball_subset_closedBall (hGm (closedBall_subset_ball (by linarith) hx))
  have hcontr : ContractingWith (2 / 3) (hself.restrict G _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hGd.mono (hsub y y.2)) (hmaps y y.2)
      (z := (x : Fin (k + 1) → ℂ)) (by
        have hx : dist (x : Fin (k + 1) → ℂ) a ≤ s / 4 := x.2
        have hy : dist (y : Fin (k + 1) → ℂ) a ≤ s / 4 := y.2
        rw [mem_ball]
        linarith [dist_triangle_right (x : Fin (k + 1) → ℂ) y a])
    have h2 : s / 2 / (3 * s / 4) = 2 / 3 := by field_simp; norm_num
    rw [h2] at h1
    simpa [Subtype.dist_eq] using h1
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete
    hself (mem_closedBall_self (by positivity : (0 : ℝ) ≤ s / 4)) (edist_ne_top _ _)
  have hxs : x ∈ ball a s := closedBall_subset_ball (by linarith) hx
  have hGx : G x = x := hfix
  have hFx : (liftMap P)^[n] x = x := by
    have := hG x hxs
    rwa [hGx] at this
  have hx0 : x ≠ 0 := by
    rintro rfl; exact h0 hxs
  have hFd : Differentiable ℂ (liftMap P)^[n] := differentiable_lift.iterate n
  set A := fderiv ℂ (liftMap P)^[n] x with hA
  set B := fderiv ℂ G x with hB
  have hBn : ‖B‖ ≤ 2 / 3 := by
    have h1 := Complex.norm_fderiv_le_div_of_mapsTo_ball (hGd.mono (hsub x hx)) (hmaps x hx)
      (by positivity)
    have h2 : s / 2 / (3 * s / 4) = 2 / 3 := by field_simp; norm_num
    rwa [h2] at h1
  have hAB : A.comp B = ContinuousLinearMap.id ℂ _ := by
    have h1 : HasFDerivAt G B x := (hGd.differentiableAt (isOpen_ball.mem_nhds hxs)).hasFDerivAt
    have h2 : HasFDerivAt (liftMap P)^[n] A (G x) := by
      rw [hGx]; exact (hFd x).hasFDerivAt
    have h3 : HasFDerivAt ((liftMap P)^[n] ∘ G) (A.comp B) x := h2.comp x h1
    have h4 : HasFDerivAt ((liftMap P)^[n] ∘ G) (ContinuousLinearMap.id ℂ _) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hxs] with y hy
        exact hG y hy)
    exact h3.unique h4
  have hBA : ∀ e, B (A e) = e := by
    have h1 : (A : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ) * (B : _ →ₗ[ℂ] _) = 1 := by
      exact LinearMap.ext fun e ↦ DFunLike.congr_fun hAB e
    rw [mul_eq_one_comm] at h1
    intro e
    exact LinearMap.congr_fun h1 e
  have hEuler : A x = ((d : ℂ) ^ n) • x := by
    have h1 : HasDerivAt (fun t : ℂ ↦ (liftMap P)^[n] (t • x)) (A x) 1 := by
      have h2 : HasDerivAt (fun t : ℂ ↦ t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).smul_const x
      have h3 : HasFDerivAt (liftMap P)^[n] A ((1 : ℂ) • x) := by
        rw [one_smul]; exact (hFd x).hasFDerivAt
      exact h3.comp_hasDerivAt (1 : ℂ) h2
    have h4 : HasDerivAt (fun t : ℂ ↦ (liftMap P)^[n] (t • x)) (((d : ℂ) ^ n) • x) 1 := by
      have h5 : (fun t : ℂ ↦ (liftMap P)^[n] (t • x)) = fun t : ℂ ↦ t ^ (d ^ n) • x := by
        funext t
        rw [iterate_smul h, hFx]
      rw [h5]
      have h6 := (hasDerivAt_pow (d ^ n) (1 : ℂ)).smul_const x
      simpa using h6
    exact h1.unique h4
  refine ⟨n, x, 1, hn, hx0, one_ne_zero, by rw [one_smul, hFx], fun μ hμ ↦ ?_⟩
  rw [inv_one, one_smul] at hμ
  have hroot : (LinearMap.charpoly (A : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ)).IsRoot
      ((d : ℂ) ^ n) := by
    rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hEuler, hx0⟩)
  have hμ' : (LinearMap.charpoly (A : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ)).IsRoot μ := by
    rw [← Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot, Polynomial.IsRoot, Polynomial.eval_mul,
      hμ, mul_zero]
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hμ'
  obtain ⟨e, he⟩ := hμ'.exists_hasEigenvector
  have he0 : e ≠ 0 := he.2
  have hAe : A e = μ • e := he.apply_eq_smul
  have h7 := hBA e
  rw [hAe, map_smul] at h7
  have h8 : ‖e‖ ≤ ‖μ‖ * (2 / 3 * ‖e‖) := by
    calc ‖e‖ = ‖μ • B e‖ := by rw [h7]
      _ = ‖μ‖ * ‖B e‖ := norm_smul _ _
      _ ≤ _ := by gcongr; exact B.le_of_opNorm_le hBn e
  have he1 : 0 < ‖e‖ := norm_pos_iff.2 he0
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg μ]

/-- Finitely many balls, each sent deep into another one by an inverse branch. -/
private lemma repelling_of_chain (h : IsHolomorphicSelfMapLift P d) {ι : Type*} [Finite ι]
    [Nonempty ι] (a : ι → Fin (k + 1) → ℂ) {s : ℝ} (hs : 0 < s)
    (h0 : ∀ i, (0 : Fin (k + 1) → ℂ) ∉ ball (a i) s)
    (hstep : ∀ i, ∃ j, ∃ n, 1 ≤ n ∧ ∃ g : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ,
      DifferentiableOn ℂ g (ball (a i) s) ∧ Set.MapsTo g (ball (a i) s) (ball (a j) (s / 4)) ∧
        ∀ x ∈ ball (a i) s, (liftMap P)^[n] (g x) = x) : HasRepellingPeriodicPoint P d := by
  choose next n hn g hgd hgm hg using hstep
  have hsub : ∀ i, ball (a i) (s / 4) ⊆ ball (a i) s := fun i ↦ ball_subset_ball (by linarith)
  have hchain : ∀ m i, ∃ N, 1 ≤ N ∧ ∃ G : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ,
      DifferentiableOn ℂ G (ball (a i) s) ∧
      Set.MapsTo G (ball (a i) s) (ball (a (next^[m + 1] i)) (s / 4)) ∧
        ∀ x ∈ ball (a i) s, (liftMap P)^[N] (G x) = x := by
    intro m i
    induction m with
    | zero => exact ⟨n i, hn i, g i, hgd i, hgm i, hg i⟩
    | succ m ih =>
      obtain ⟨N, hN, G, hGd, hGm, hG⟩ := ih
      set j := next^[m + 1] i with hj
      have hj' : next^[m + 1 + 1] i = next j := by rw [Function.iterate_succ_apply']
      refine ⟨N + n j, by omega, g j ∘ G, (hgd j).comp hGd (hGm.mono_right (hsub j)), ?_, ?_⟩
      · rw [hj']
        exact (hgm j).comp (hGm.mono_right (hsub j))
      · intro x hx
        rw [Function.iterate_add_apply, Function.comp_apply, hg j _ (hsub j (hGm hx)), hG x hx]
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨m1, m2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ ↦ next^[m] i0
  wlog hlt : m1 < m2 generalizing m1 m2
  · exact this m2 m1 hne.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  obtain ⟨N, hN, G, hGd, hGm, hG⟩ := hchain (m2 - m1 - 1) (next^[m1] i0)
  have h1 : next^[m2 - m1 - 1 + 1] (next^[m1] i0) = next^[m1] i0 := by
    rw [← Function.iterate_add_apply]
    have : m2 - m1 - 1 + 1 + m1 = m2 := by omega
    rw [this]
    exact heq.symm
  rw [h1] at hGm
  exact repelling_of_contracting h hs hGd hGm hN hG (h0 _)

end Final

section Alg

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma homComp_mul {a b : ℕ} {p q : MvPolynomial (Fin (k + 1)) ℂ}
    (hp : p.IsHomogeneous a) :
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      p * MvPolynomial.homogeneousComponent b q := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
  rw [Finset.mul_sum, map_sum]
  have h1 : ∀ i, MvPolynomial.homogeneousComponent (a + b)
      (p * MvPolynomial.homogeneousComponent i q) =
      if i = b then p * MvPolynomial.homogeneousComponent b q else 0 := by
    intro i
    have h2 := hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous (n := i) (φ := q))
    rw [MvPolynomial.homogeneousComponent_of_mem h2]
    by_cases hi : i = b
    · subst hi; simp
    · rw [ite_eq_right hi, ite_eq_right]; omega
  simp only [h1]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, mul_zero]
    simpa using h

private lemma exists_monomials_mem (h : IsHolomorphicSelfMapLift P d) :
    ∃ D : ℕ, ∀ α : Fin (k + 1) →₀ ℕ, D ≤ α.degree → ∀ c : ℂ,
      MvPolynomial.monomial α c ∈ Ideal.span (Set.range P) := by
  have h1 : ∀ i, ∃ e : ℕ, (MvPolynomial.X i : MvPolynomial (Fin (k + 1)) ℂ) ^ e ∈
      Ideal.span (Set.range P) := by
    intro i
    have h2 : (MvPolynomial.X i : MvPolynomial (Fin (k + 1)) ℂ) ∈
        (Ideal.span (Set.range P)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.zeroLocus_span] at hx
      have hx0 : x = 0 := h.2 x (by
        funext j
        have := hx (P j) ⟨j, rfl⟩
        simpa [liftMap, MvPolynomial.aeval_eq_eval] using this)
      simp [hx0]
    exact h2
  choose e he using h1
  refine ⟨∑ i, e i + 1, fun α hα c ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, e i ≤ α i := by
    by_contra hcon
    push Not at hcon
    have : α.degree ≤ ∑ i, e i := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hcon i).le
    omega
  have h3 : MvPolynomial.monomial α c =
      MvPolynomial.monomial (α - Finsupp.single i (e i)) c * MvPolynomial.X i ^ e i := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
  rw [h3]
  exact Ideal.mul_mem_left _ _ (he i)

private lemma lift_isIntegral (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    (x : MvPolynomial (Fin (k + 1)) ℂ) :
    (MvPolynomial.aeval P : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (k + 1)) ℂ).toRingHom.IsIntegralElem x := by
  classical
  set φ : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (k + 1)) ℂ :=
    MvPolynomial.aeval P with hφ
  obtain ⟨D0, hD0⟩ := exists_monomials_mem h
  set D := max d D0
  set s : Set (MvPolynomial (Fin (k + 1)) ℂ) :=
    (fun α : Fin (k + 1) →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℂ)) '' {α | α.degree ≤ D} with hs
  have hsfin : s.Finite := (Finsupp.finite_of_degree_le D).image _
  set M : Submodule φ.range (MvPolynomial (Fin (k + 1)) ℂ) := Submodule.span φ.range s with hM
  have hPi : ∀ i, P i ∈ φ.range := fun i ↦ ⟨MvPolynomial.X i, by simp [hφ]⟩
  have key : ∀ m, ∀ q : MvPolynomial (Fin (k + 1)) ℂ, q.IsHomogeneous m → q ∈ M := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro q hq
      by_cases hmD : m ≤ D
      · rw [q.as_sum]
        refine Submodule.sum_mem _ fun α hα ↦ ?_
        have h1 : α.degree = m := (hq.degree_eq_sum_deg_support hα).symm ▸ by
          rw [Finsupp.degree_apply]
        have h2 : MvPolynomial.monomial α (q.coeff α) =
            (⟨MvPolynomial.C (q.coeff α), ⟨MvPolynomial.C (q.coeff α), by simp [hφ]⟩⟩ : φ.range) •
              MvPolynomial.monomial α (1 : ℂ) := by
          rw [Subalgebra.smul_def, smul_eq_mul, MvPolynomial.C_mul_monomial, mul_one]
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, by simp [h1, hmD], rfl⟩)
      · push Not at hmD
        have hmd : d ≤ m := (le_max_left _ _).trans hmD.le
        have hq1 : q ∈ Ideal.span (Set.range P) := by
          rw [q.as_sum]
          refine Ideal.sum_mem _ fun α hα ↦ hD0 α ?_ _
          have h1 : α.degree = m := (hq.degree_eq_sum_deg_support hα).symm ▸ by
            rw [Finsupp.degree_apply]
          rw [h1]
          exact (le_max_right _ _).trans hmD.le
        obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq1
        have h3 : q = ∑ i, P i * MvPolynomial.homogeneousComponent (m - d) (c i) := by
          conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hq, ← hc, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, ← homComp_mul (h.1 i), Nat.add_sub_cancel' hmd]
        rw [h3]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have h4 : P i * MvPolynomial.homogeneousComponent (m - d) (c i) =
            (⟨P i, hPi i⟩ : φ.range) • MvPolynomial.homogeneousComponent (m - d) (c i) := by
          rw [Subalgebra.smul_def, smul_eq_mul]
        rw [h4]
        exact Submodule.smul_mem _ _
          (ih (m - d) (by omega) _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _))
  have hMtop : M = ⊤ := by
    rw [eq_top_iff]
    intro q _
    rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
    exact Submodule.sum_mem _ fun i _ ↦
      key i _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
  have hfin : Module.Finite φ.range (MvPolynomial (Fin (k + 1)) ℂ) :=
    ⟨⟨hsfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hMtop⟩⟩
  obtain ⟨p, hp, hp0⟩ := (Algebra.IsIntegral.of_finite φ.range
    (MvPolynomial (Fin (k + 1)) ℂ)).isIntegral x
  have hsurj : Function.Surjective φ.rangeRestrict.toRingHom := φ.rangeRestrict_surjective
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := φ.rangeRestrict.toRingHom) (p := p)
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ hsurj p)) hp
  refine ⟨q, hqm, ?_⟩
  rw [← hq, Polynomial.eval₂_map] at hp0
  exact hp0

private lemma exists_min_monic {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} {x : B}
    (h : f.IsIntegralElem x) :
    ∃ p : A[X], p.Monic ∧ p.eval₂ f x = 0 ∧
      ∀ q : A[X], q.Monic → q.eval₂ f x = 0 → p.natDegree ≤ q.natDegree := by
  classical
  have hex : ∃ n, ∃ p : A[X], p.Monic ∧ p.eval₂ f x = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, hp0⟩ := h
    exact ⟨_, p, hp, hp0, rfl⟩
  obtain ⟨p, hp, hp0, hpn⟩ := Nat.find_spec hex
  exact ⟨p, hp, hp0, fun q hq hq0 ↦ hpn ▸ Nat.find_min' hex ⟨q, hq, hq0, rfl⟩⟩

private lemma eval_eval₂_aeval (z x : _) (p : (MvPolynomial (Fin (k + 1)) ℂ)[X]) :
    MvPolynomial.eval z (p.eval₂ (MvPolynomial.aeval P : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (k + 1)) ℂ).toRingHom x) =
      p.eval₂ (MvPolynomial.eval (liftMap P z)) (MvPolynomial.eval z x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ by simp [liftMap]

/-- The zero set of a nonzero conical polynomial is mapped into that of a nonzero homogeneous
one. -/
private lemma exists_push (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {Q : MvPolynomial (Fin (k + 1)) ℂ} (hQ : Q ≠ 0)
    (hcone : ∀ z, MvPolynomial.eval z Q = 0 → ∀ c : ℂ, MvPolynomial.eval (c • z) Q = 0) :
    ∃ S : MvPolynomial (Fin (k + 1)) ℂ, S ≠ 0 ∧ (∃ s, S.IsHomogeneous s) ∧
      ∀ z, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (liftMap P z) S = 0 := by
  obtain ⟨p, hp, hp0, hpmin⟩ := exists_min_monic (lift_isIntegral h hd Q)
  have hb : p.coeff 0 ≠ 0 := by
    intro hb
    have h1 : p = p.divX * X := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add p, hb]
      simp
    have hdeg : p.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hp h0] at hp0
      simp at hp0
    have hm : p.divX.Monic := by
      have := hp
      rw [h1] at this
      exact Monic.of_mul_monic_right (Polynomial.monic_X) this
    have h2 : p.divX.eval₂ (MvPolynomial.aeval P : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (k + 1)) ℂ).toRingHom Q = 0 := by
      rw [h1, Polynomial.eval₂_mul_X] at hp0
      exact (mul_eq_zero.1 hp0).resolve_right hQ
    have h3 := hpmin _ hm h2
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one] at h3
    omega
  have hb0 : ∀ z, MvPolynomial.eval z Q = 0 →
      MvPolynomial.eval (liftMap P z) (p.coeff 0) = 0 := by
    intro z hz
    have h1 := eval_eval₂_aeval (P := P) z Q p
    rw [hp0, hz, map_zero, Polynomial.eval₂_at_zero] at h1
    exact h1.symm
  obtain ⟨i, hi⟩ : ∃ i, MvPolynomial.homogeneousComponent i (p.coeff 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb (by rw [← MvPolynomial.sum_homogeneousComponent (φ := p.coeff 0)]; simp [hcon])
  refine ⟨_, hi, ⟨i, MvPolynomial.homogeneousComponent_isHomogeneous _ _⟩, fun z hz ↦ ?_⟩
  set b := p.coeff 0
  set w := liftMap P z with hw
  have h4 : ∀ t : ℂ, MvPolynomial.eval (t • w) b = 0 := by
    intro t
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < d)
    have h5 : liftMap P (c • z) = t • w := by
      funext j
      simp only [liftMap, Pi.smul_apply, smul_eq_mul, hw]
      rw [(h.1 j).eval_smul, hc]
    rw [← h5]
    exact hb0 _ (hcone z hz c)
  set g : ℂ[X] := ∑ j ∈ Finset.range (b.totalDegree + 1),
    Polynomial.monomial j (MvPolynomial.eval w (MvPolynomial.homogeneousComponent j b)) with hg
  have h6 : g = 0 := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Polynomial.eval_zero, ← h4 t, hg, Polynomial.eval_finsetSum]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := b), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_monomial,
      (MvPolynomial.homogeneousComponent_isHomogeneous j b).eval_smul, mul_comm]
  have h7 : ∑ j ∈ Finset.range (b.totalDegree + 1), (Polynomial.monomial j
      (MvPolynomial.eval w (MvPolynomial.homogeneousComponent j b))).coeff i = 0 := by
    rw [← Polynomial.finsetSum_coeff, ← hg, h6, Polynomial.coeff_zero]
  rw [Finset.sum_eq_single i] at h7
  · rwa [Polynomial.coeff_monomial_same] at h7
  · intro j _ hj
    exact Polynomial.coeff_monomial_of_ne _ hj.symm
  · intro hcon
    exact absurd (MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using hcon)) hi

/-- The Jacobian matrix of the lift. -/
private noncomputable def jacMat (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin (k + 1)) ℂ) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (P i)

private lemma eval_deriv_aux {φ : MvPolynomial (Fin (k + 1)) ℂ →+* MvPolynomial (Fin (k + 1)) ℂ}
    (D : Derivation ℂ (MvPolynomial (Fin (k + 1)) ℂ) (MvPolynomial (Fin (k + 1)) ℂ))
    (z : Fin (k + 1) → ℂ) (hD : ∀ b, MvPolynomial.eval z (D (φ b)) = 0)
    (x : MvPolynomial (Fin (k + 1)) ℂ) (p : (MvPolynomial (Fin (k + 1)) ℂ)[X]) :
    MvPolynomial.eval z (D (p.eval₂ φ x)) =
      MvPolynomial.eval z (p.derivative.eval₂ φ x) * MvPolynomial.eval z (D x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, map_add, map_mul, hD, mul_zero, add_zero, nsmul_eq_mul, map_natCast,
      map_pow]
    ring

private lemma jacMat_det_ne_zero (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) :
    (jacMat P).det ≠ 0 := by
  classical
  set φ : MvPolynomial (Fin (k + 1)) ℂ →+* MvPolynomial (Fin (k + 1)) ℂ :=
    (MvPolynomial.aeval P : MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (k + 1)) ℂ).toRingHom with hφ
  have h1 : ∀ j : Fin (k + 1), ∃ p : (MvPolynomial (Fin (k + 1)) ℂ)[X],
      p.eval₂ φ (MvPolynomial.X j) = 0 ∧ p.derivative.eval₂ φ (MvPolynomial.X j) ≠ 0 := by
    intro j
    obtain ⟨p, hp, hp0, hpmin⟩ := exists_min_monic (lift_isIntegral h hd (MvPolynomial.X j))
    refine ⟨p, hp0, fun hcon ↦ ?_⟩
    have hdeg : p.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_one_of_monic_natDegree_zero hp h0] at hp0
      simp at hp0
    set u : MvPolynomial (Fin (k + 1)) ℂ := MvPolynomial.C ((p.natDegree : ℂ)⁻¹) with hu
    have hne : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hdeg
    have hnat : p.derivative.natDegree = p.natDegree - 1 := by
      exact Polynomial.natDegree_derivative _
    have hm : (Polynomial.C u * p.derivative).Monic := by
      refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
      rw [Polynomial.leadingCoeff, hnat, Polynomial.coeff_derivative,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hdeg), hp.coeff_natDegree, one_mul, hu]
      have h5 : ((p.natDegree - 1 : ℕ) : MvPolynomial (Fin (k + 1)) ℂ) + 1 =
          MvPolynomial.C (p.natDegree : ℂ) := by
        rw [map_natCast, ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hdeg)]
      rw [h5, ← map_mul, inv_mul_cancel₀ hne, map_one]
    have h2 := hpmin _ hm (by rw [Polynomial.eval₂_mul, hcon, mul_zero])
    have h3 : (Polynomial.C u * p.derivative).natDegree ≤ p.natDegree - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hnat.le
    omega
  choose p hp0 hp1 using h1
  have hprod : (∏ j, (p j).derivative.eval₂ φ (MvPolynomial.X j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ hp1 j
  obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z
      (∏ j, (p j).derivative.eval₂ φ (MvPolynomial.X j)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hprod (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  rw [map_prod, Finset.prod_ne_zero_iff] at hz
  intro hdet
  have hdet' : ((jacMat P).map (MvPolynomial.eval z)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet'
  set D : Derivation ℂ (MvPolynomial (Fin (k + 1)) ℂ) (MvPolynomial (Fin (k + 1)) ℂ) :=
    ∑ i, v i • MvPolynomial.pderiv i with hD
  have hDq : ∀ q, D q = ∑ i, v i • MvPolynomial.pderiv i q := by
    intro q
    have h0 := congrArg (fun L : MvPolynomial (Fin (k + 1)) ℂ →ₗ[ℂ]
      MvPolynomial (Fin (k + 1)) ℂ ↦ L q)
      (Derivation.coe_sum_linearMap Finset.univ fun i ↦ v i • MvPolynomial.pderiv i)
    rw [LinearMap.sum_apply] at h0
    exact h0
  have hDP : ∀ i, MvPolynomial.eval z (D (P i)) = 0 := by
    intro i
    have := congrFun hMv i
    rw [hDq, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jacMat, Matrix.of_apply,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.smul_eval, mul_comm]
  have hDφ : ∀ b, MvPolynomial.eval z (D (φ b)) = 0 := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C a =>
      have : φ (MvPolynomial.C a) = MvPolynomial.C a := by simp [hφ]
      rw [this, MvPolynomial.derivation_C, map_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      have : φ (MvPolynomial.X i) = P i := by simp [hφ]
      rw [map_mul, this, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        hp, hDP, mul_zero, mul_zero, add_zero]
  apply hv
  funext j
  have h8 := eval_deriv_aux D z hDφ (MvPolynomial.X j) (p j)
  rw [hp0 j, map_zero, map_zero] at h8
  have h9 : MvPolynomial.eval z (D (MvPolynomial.X j)) = v j := by
    rw [hDq, map_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [MvPolynomial.pderiv_X_of_ne hij.symm]
    · simp
  rw [h9] at h8
  exact (mul_eq_zero.1 h8.symm).resolve_left (hz j (Finset.mem_univ j))

end Alg

section Fibres

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma fiber_one_finite (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    (y : Fin (k + 1) → ℂ) : {z | liftMap P z = y}.Finite := by
  classical
  have h1 := fun j ↦ lift_isIntegral h hd (MvPolynomial.X j)
  choose p hp hp0 using h1
  refine Set.Finite.subset (Set.Finite.pi fun j ↦
    ((p j).map (MvPolynomial.eval y)).roots.toFinset.finite_toSet) fun z hz j _ ↦ ?_
  have hz' : liftMap P z = y := hz
  have h2 := eval_eval₂_aeval (P := P) z (MvPolynomial.X j) (p j)
  rw [hp0 j, map_zero, hz', MvPolynomial.eval_X, Polynomial.eval₂_eq_eval_map] at h2
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots ((hp j).map _).ne_zero).2 h2.symm

private lemma fiber_finite (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ)
    (y : Fin (k + 1) → ℂ) : {z | (liftMap P)^[n] z = y}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Set.Finite.subset (ih.biUnion fun w _ ↦ fiber_one_finite h hd w) fun z hz ↦ ?_
    simp only [Set.mem_iUnion]
    exact ⟨liftMap P z, hz, rfl⟩

open scoped Classical in
/-- The fibre of the `n`-th iterate over `y` as a `Finset` when finite (and `∅` if infinite). -/
private noncomputable def fib (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) (n : ℕ)
    (y : Fin (k + 1) → ℂ) : Finset (Fin (k + 1) → ℂ) :=
  if h : {z | (liftMap P)^[n] z = y}.Finite then h.toFinset else ∅

private lemma mem_fib (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) {n : ℕ}
    {y z : Fin (k + 1) → ℂ} : z ∈ fib P n y ↔ (liftMap P)^[n] z = y := by
  rw [fib, dite_eq_left (fiber_finite h hd n y)]
  simp

private lemma sum_fib_succ (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) {M : Type*}
    [AddCommMonoid M] (n : ℕ) (y : Fin (k + 1) → ℂ) (f : (Fin (k + 1) → ℂ) → M) :
    ∑ z ∈ fib P (n + 1) y, f z = ∑ w ∈ fib P 1 y, ∑ z ∈ fib P n w, f z := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp only [Finset.mem_biUnion, mem_fib h hd, Function.iterate_succ_apply']
    exact ⟨fun hz ↦ ⟨_, hz, rfl⟩, fun ⟨w, hw, hz⟩ ↦ hz ▸ hw⟩
  · intro w1 _ w2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_fib h hd] at hz1 hz2
    exact hne (hz1.symm.trans hz2)

private lemma exists_growth (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ z, c * ‖z‖ ^ d ≤ ‖liftMap P z‖ := by
  have hcont : Continuous (liftMap P) := differentiable_lift.continuous
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.norm.continuousOn
  have hz0n : ‖z0‖ = 1 := by simpa using hz0
  have hz00 : z0 ≠ 0 := by rintro rfl; simp at hz0n
  refine ⟨‖liftMap P z0‖, norm_pos_iff.2 fun hc ↦ hz00 (h.2 z0 hc), fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, zero_pow (by omega), mul_zero]; exact norm_nonneg _
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
  have h1 : z = ((‖z‖ : ℝ) : ℂ) • (((‖z‖ : ℝ) : ℂ)⁻¹ • z) := by
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have h2 : ‖((‖z‖ : ℝ) : ℂ)⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hzn.ne']
  conv_rhs => rw [h1, lift_smul h, norm_smul, norm_pow, Complex.norm_real, norm_norm]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (hmin (by simpa using h2)) (by positivity)

private lemma exists_growth_iterate (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ) :
    ∃ c > 0, ∀ z, c * ‖z‖ ^ (d ^ n) ≤ ‖(liftMap P)^[n] z‖ := by
  induction n with
  | zero => exact ⟨1, one_pos, fun z ↦ by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hcz⟩ := exists_growth h hd
    obtain ⟨c', hc', hcz'⟩ := ih
    refine ⟨c' * c ^ (d ^ n), by positivity, fun z ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (hcz' _)
    calc c' * c ^ (d ^ n) * ‖z‖ ^ (d ^ (n + 1)) = c' * (c * ‖z‖ ^ d) ^ (d ^ n) := by
          rw [mul_pow, ← pow_mul, pow_succ']; ring
      _ ≤ _ := by gcongr; exact hcz z

private lemma exists_radius (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ z, ‖liftMap P z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ := by
  obtain ⟨c, hc, hcz⟩ := exists_growth h (by omega)
  refine ⟨max 1 (2 / c), le_max_left _ _, fun z hz ↦ ?_⟩
  set ρ := max 1 (2 / c)
  by_contra hcon
  push Not at hcon
  have h1 : 1 ≤ ρ := le_max_left _ _
  have h2 : 2 ≤ c * ρ := by
    have : 2 / c ≤ ρ := le_max_right _ _
    rw [div_le_iff₀ hc] at this
    linarith
  have h3 : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith) hd
  have h4 : c * ‖z‖ ^ 2 ≤ 2 * ρ := (mul_le_mul_of_nonneg_left h3 hc.le).trans ((hcz z).trans hz)
  have h5 : c * ρ * ‖z‖ ≤ c * ‖z‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcon.le (by positivity : 0 ≤ c * ‖z‖)
    nlinarith
  nlinarith

private lemma isProperMap_lift (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) :
    IsProperMap (liftMap P) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨differentiable_lift.continuous, ?_⟩
  obtain ⟨c, hc, hcz⟩ := exists_growth h hd
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono hcz ?_
  exact ((Filter.tendsto_pow_atTop (by omega)).comp tendsto_norm_cobounded_atTop).const_mul_atTop hc

private lemma isProperMap_iterate (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ) :
    IsProperMap (liftMap P)^[n] := by
  induction n with
  | zero => exact isProperMap_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp (isProperMap_lift h hd)

private lemma hasStrictFDerivAt_eval (p : MvPolynomial (Fin (k + 1)) ℂ) (z : Fin (k + 1) → ℂ) :
    HasStrictFDerivAt (fun x ↦ MvPolynomial.eval x p)
      (∑ j, MvPolynomial.eval z (MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (Fin (k + 1) → ℂ) →L[ℂ] ℂ)) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    refine (hasStrictFDerivAt_const (𝕜 := ℂ) (E := Fin (k + 1) → ℂ) a z).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h1 := hp.mul (hasStrictFDerivAt_apply (𝕜 := ℂ) i z)
    simp only [map_mul, MvPolynomial.eval_X]
    refine h1.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply,
      sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
    rw [Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [MvPolynomial.pderiv_X_of_ne hj.symm]
      · simp

private lemma exists_equiv_deriv {z : Fin (k + 1) → ℂ}
    (hz : MvPolynomial.eval z (jacMat P).det ≠ 0) :
    ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
      HasStrictFDerivAt (liftMap P) (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z := by
  set L : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ := ContinuousLinearMap.pi fun i ↦
    ∑ j, MvPolynomial.eval z (MvPolynomial.pderiv j (P i)) •
      (ContinuousLinearMap.proj j : (Fin (k + 1) → ℂ) →L[ℂ] ℂ) with hL
  have h1 : HasStrictFDerivAt (liftMap P) L z :=
    hasStrictFDerivAt_pi.2 fun i ↦ hasStrictFDerivAt_eval (P i) z
  have hdet : ((jacMat P).map (MvPolynomial.eval z)).det ≠ 0 := by
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hinj : Function.Injective (L : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    refine hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩)
    funext i
    have := congrFun hv i
    simpa [hL, jacMat, Matrix.mulVec, dotProduct] using this
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin (k + 1) → ℂ)
    hinj).toContinuousLinearEquiv, h1.congr_fderiv ?_⟩
  ext1 v
  rfl

private lemma exists_equiv_deriv_iterate {n : ℕ} {z : Fin (k + 1) → ℂ}
    (hz : ∀ j < n, MvPolynomial.eval ((liftMap P)^[j] z) (jacMat P).det ≠ 0) :
    ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
      HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z := by
  induction n with
  | zero => exact ⟨ContinuousLinearEquiv.refl ℂ _, hasStrictFDerivAt_id z⟩
  | succ n ih =>
    obtain ⟨f', hf'⟩ := ih fun j hj ↦ hz j (by omega)
    obtain ⟨g', hg'⟩ := exists_equiv_deriv (hz n (by omega))
    refine ⟨f'.trans g', ?_⟩
    rw [Function.iterate_succ']
    exact hg'.comp z hf'

end Fibres

section Tower

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- `S` vanishes at every critical value of the lift. -/
private def CritVal (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (S : MvPolynomial (Fin (k + 1)) ℂ) : Prop :=
  ∀ z, MvPolynomial.eval z (jacMat P).det = 0 → MvPolynomial.eval (liftMap P z) S = 0

/-- A sequence of nonzero homogeneous polynomials: outside the zero set of `Sg n`, no point of
the backward orbit up to time `n` is a zero of `S`. -/
private structure Tower (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (S : MvPolynomial (Fin (k + 1)) ℂ) (Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ) : Prop where
  ne : ∀ n, Sg n ≠ 0
  hom : ∀ n, ∃ s, (Sg n).IsHomogeneous s
  base : ∀ n y, MvPolynomial.eval y (Sg n) ≠ 0 → MvPolynomial.eval y S ≠ 0
  step : ∀ n y, MvPolynomial.eval y (Sg (n + 1)) ≠ 0 → ∀ z, liftMap P z = y →
    MvPolynomial.eval z (Sg n) ≠ 0

private lemma cone_of_hom {Q : MvPolynomial (Fin (k + 1)) ℂ} {s : ℕ} (hQ : Q.IsHomogeneous s)
    (z : Fin (k + 1) → ℂ) (hz : MvPolynomial.eval z Q = 0) (c : ℂ) :
    MvPolynomial.eval (c • z) Q = 0 := by
  have := hQ.eval_smul c z
  rw [this, hz, mul_zero]

private lemma exists_tower (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} (hS : S ≠ 0) (hSh : ∃ s, S.IsHomogeneous s) :
    ∃ Sg, Tower P S Sg := by
  have h1 : ∀ Q : {Q : MvPolynomial (Fin (k + 1)) ℂ // Q ≠ 0 ∧ ∃ s, Q.IsHomogeneous s},
      ∃ Q' : {Q : MvPolynomial (Fin (k + 1)) ℂ // Q ≠ 0 ∧ ∃ s, Q.IsHomogeneous s},
        ∀ z, MvPolynomial.eval z Q.1 = 0 → MvPolynomial.eval (liftMap P z) Q'.1 = 0 := by
    intro Q
    obtain ⟨s, hs⟩ := Q.2.2
    obtain ⟨S', h1, h2, h3⟩ := exists_push h hd Q.2.1 (cone_of_hom hs)
    exact ⟨⟨S', h1, h2⟩, h3⟩
  choose push hpush using h1
  let Sg : ℕ → {Q : MvPolynomial (Fin (k + 1)) ℂ // Q ≠ 0 ∧ ∃ s, Q.IsHomogeneous s} := fun n ↦
    Nat.rec ⟨S, hS, hSh⟩ (fun _ Q ↦ ⟨S * (push Q).1, mul_ne_zero hS (push Q).2.1, by
      obtain ⟨s, hs⟩ := hSh
      obtain ⟨t, ht⟩ := (push Q).2.2
      exact ⟨s + t, hs.mul ht⟩⟩) n
  have hsucc : ∀ n, (Sg (n + 1)).1 = S * (push (Sg n)).1 := fun n ↦ rfl
  refine ⟨fun n ↦ (Sg n).1, fun n ↦ (Sg n).2.1, fun n ↦ (Sg n).2.2, fun n y hy ↦ ?_,
    fun n y hy z hz hz0 ↦ ?_⟩
  · cases n with
    | zero => exact hy
    | succ n =>
      rw [hsucc, map_mul] at hy
      exact left_ne_zero_of_mul hy
  · rw [hsucc, map_mul] at hy
    refine right_ne_zero_of_mul hy ?_
    rw [← hz]
    exact hpush _ z hz0

private lemma Tower.descend {S : MvPolynomial (Fin (k + 1)) ℂ}
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ} (hT : Tower P S Sg) (n m : ℕ)
    {y z : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg (n + m)) ≠ 0)
    (hz : (liftMap P)^[m] z = y) : MvPolynomial.eval z (Sg n) ≠ 0 := by
  induction m generalizing y with
  | zero =>
    have hz' : z = y := hz
    rw [hz']; exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hz
    exact ih (hT.step (n + m) y hy _ hz) rfl

private lemma Tower.ne_iterate {S : MvPolynomial (Fin (k + 1)) ℂ}
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ} (hT : Tower P S Sg) {n j : ℕ} (hj : j ≤ n)
    {y z : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0)
    (hz : (liftMap P)^[n] z = y) : MvPolynomial.eval ((liftMap P)^[j] z) S ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine hT.base j _ (hT.descend j m hy ?_)
  rw [← Function.iterate_add_apply, Nat.add_comm m j, hz]

private lemma Tower.regular {S : MvPolynomial (Fin (k + 1)) ℂ}
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ} (hT : Tower P S Sg) (hS : CritVal P S) {n : ℕ}
    {y z : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0)
    (hz : (liftMap P)^[n] z = y) :
    ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
      HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z := by
  refine exists_equiv_deriv_iterate fun j hj hj0 ↦ ?_
  refine hT.ne_iterate (j := j + 1) hj hy hz ?_
  rw [Function.iterate_succ_apply']
  exact hS _ hj0

private lemma isOpen_ne (Q : MvPolynomial (Fin (k + 1)) ℂ) :
    IsOpen {y | MvPolynomial.eval y Q ≠ 0} :=
  isOpen_ne_fun (MvPolynomial.continuous_eval Q) continuous_const

private lemma covering_iterate (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ)
    {U : Set (Fin (k + 1) → ℂ)} (hU : ∀ z, (liftMap P)^[n] z ∈ U →
      ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
        HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z) :
    IsCoveringMapOn (liftMap P)^[n] U := by
  refine (isProperMap_iterate h hd n).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ ↦ fiber_finite h hd n y) fun z hz ↦ ?_
  obtain ⟨f', hf'⟩ := hU z hz
  exact ⟨hf'.toOpenPartialHomeomorph _, hf'.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- Near a regular value the fibres of an iterate are given by finitely many holomorphic
branches. -/
private lemma exists_branches (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ)
    {U : Set (Fin (k + 1) → ℂ)} (hU : ∀ z, (liftMap P)^[n] z ∈ U →
      ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
        HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z)
    (hUo : IsOpen U) {y0 : Fin (k + 1) → ℂ} (hy0 : y0 ∈ U) :
    ∃ W ∈ 𝓝 y0, ∃ (ι : Type) (_ : Fintype ι) (g : ι → (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ),
      (∀ i, ∀ y ∈ W, DifferentiableAt ℂ (g i) y) ∧
      ∀ y ∈ W, Function.Injective (fun i ↦ g i y) ∧ ∀ z, z ∈ fib P n y ↔ ∃ i, g i y = z := by
  obtain ⟨-, W0, hy0W, hW0, -, H, hH⟩ := covering_iterate h hd n hU y0 hy0
  have hfin : Finite ((liftMap P)^[n] ⁻¹' {y0}) := fiber_finite h hd n y0
  have instLocalAuto1 : Fintype ((liftMap P)^[n] ⁻¹' {y0}) := Fintype.ofFinite _
  classical
  set W := W0 ∩ U with hW
  have hWo : IsOpen W := hW0.inter hUo
  let g : ((liftMap P)^[n] ⁻¹' {y0}) → (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ := fun i y ↦
    if hy : y ∈ W0 then (H.symm (⟨y, hy⟩, i) : Fin (k + 1) → ℂ) else 0
  have hg : ∀ i y (hy : y ∈ W0), g i y = H.symm (⟨y, hy⟩, i) := fun i y hy ↦ dite_eq_left hy
  have hGg : ∀ i, ∀ y ∈ W0, (liftMap P)^[n] (g i y) = y := by
    intro i y hy
    rw [hg i y hy, ← hH, Homeomorph.apply_symm_apply]
  have hgc : ∀ i, ContinuousOn (g i) W0 := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : W0.domRestrict (g i) = fun y : W0 ↦ (H.symm (y, i) : Fin (k + 1) → ℂ) := by
      funext y
      exact hg i y y.2
    rw [h1]
    exact continuous_subtype_val.comp (H.symm.continuous.comp (by fun_prop))
  let e := Fintype.equivFin ((liftMap P)^[n] ⁻¹' {y0})
  refine ⟨W, hWo.mem_nhds ⟨hy0W, hy0⟩, Fin (Fintype.card ((liftMap P)^[n] ⁻¹' {y0})),
    inferInstance, fun i ↦ g (e.symm i), fun i y hy ↦ ?_, fun y hy ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · obtain ⟨f', hf'⟩ := hU (g (e.symm i) y) (by rw [hGg _ y hy.1]; exact hy.2)
    exact (HasFDerivAt.of_local_left_inverse
      ((hgc (e.symm i)).continuousAt (hW0.mem_nhds hy.1)) hf'.hasFDerivAt
      (by filter_upwards [hW0.mem_nhds hy.1] with y' hy' using hGg _ y' hy')).differentiableAt
  · intro i j hij
    simp only [hg _ y hy.1] at hij
    have h1 := H.symm.injective (Subtype.ext hij)
    exact e.symm.injective (Prod.ext_iff.1 h1).2
  · rw [mem_fib h hd]
    constructor
    · intro hz
      have hzW : z ∈ (liftMap P)^[n] ⁻¹' W0 := by
        rw [Set.mem_preimage, hz]; exact hy.1
      refine ⟨e (H ⟨z, hzW⟩).2, ?_⟩
      change g (e.symm (e (H ⟨z, hzW⟩).2)) y = z
      rw [Equiv.symm_apply_apply, hg _ y hy.1]
      have h1 : ((⟨y, hy.1⟩ : W0), (H ⟨z, hzW⟩).2) = H ⟨z, hzW⟩ := by
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [hH]; exact hz.symm
      rw [h1, Homeomorph.symm_apply_apply]
    · rintro ⟨i, rfl⟩
      exact hGg _ y hy.1

private lemma branch_image {n : ℕ}
    {ι : Type} [Fintype ι] {g : ι → (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ}
    {y : Fin (k + 1) → ℂ} (hg : Function.Injective (fun i ↦ g i y) ∧
      ∀ z, z ∈ fib P n y ↔ ∃ i, g i y = z) :
    fib P n y = Finset.univ.map ⟨fun i ↦ g i y, hg.1⟩ := by
  ext z
  rw [hg.2 z]
  simp

private lemma line_finite {Q : MvPolynomial (Fin (k + 1)) ℂ} {x0 : Fin (k + 1) → ℂ}
    (h0 : MvPolynomial.eval x0 Q ≠ 0) (v : Fin (k + 1) → ℂ) :
    {t : ℂ | MvPolynomial.eval (x0 + t • v) Q = 0}.Finite := by
  set p : ℂ[X] := MvPolynomial.aeval (fun i ↦ C (x0 i) + X * C (v i)) Q with hp
  have h1 : ∀ t, p.eval t = MvPolynomial.eval (x0 + t • v) Q := by
    intro t
    have h2 : (Polynomial.evalRingHom t).comp
        (MvPolynomial.aeval (fun i ↦ C (x0 i) + X * C (v i)) :
          MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] ℂ[X]).toRingHom = MvPolynomial.eval (x0 + t • v) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp)
        fun i ↦ by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, MvPolynomial.eval_X,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact RingHom.congr_fun h2 Q
  have hp0 : p ≠ 0 := by
    intro hp0
    have := h1 0
    rw [hp0, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact h0 this.symm
  refine (p.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hp0).2 ((h1 t).trans ht)

private lemma const_of_locally_const {Q : MvPolynomial (Fin (k + 1)) ℂ}
    {f : (Fin (k + 1) → ℂ) → ℕ}
    (hf : ∀ y, MvPolynomial.eval y Q ≠ 0 → ∀ᶠ y' in 𝓝 y, f y' = f y)
    {y0 y1 : Fin (k + 1) → ℂ} (h0 : MvPolynomial.eval y0 Q ≠ 0)
    (h1 : MvPolynomial.eval y1 Q ≠ 0) : f y0 = f y1 := by
  set T := {t : ℂ | MvPolynomial.eval (y0 + t • (y1 - y0)) Q = 0} with hT
  have hTf : T.Finite := line_finite h0 _
  have hconn : IsConnected Tᶜ := hTf.countable.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have hcont : ContinuousOn (fun t : ℂ ↦ f (y0 + t • (y1 - y0))) Tᶜ := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h2 : Filter.Tendsto (fun t : ℂ ↦ y0 + t • (y1 - y0)) (𝓝 t)
        (𝓝 (y0 + t • (y1 - y0))) := by
      have : Continuous fun t : ℂ ↦ y0 + t • (y1 - y0) := by fun_prop
      exact this.tendsto t
    have h3 := h2.eventually (hf _ ht)
    exact continuousAt_const.congr (h3.mono fun _ h ↦ h.symm)
  have h4 := hconn.isPreconnected.constant hcont (x := 0) (y := 1)
    (by simpa [hT] using h0) (by simpa [hT] using h1)
  simpa using h4

private lemma eq_zero_of_eventually {Q : MvPolynomial (Fin (k + 1)) ℂ} {y : Fin (k + 1) → ℂ}
    (hy : ∀ᶠ y' in 𝓝 y, MvPolynomial.eval y' Q = 0) : Q = 0 := by
  by_contra hQ
  obtain ⟨y1, hy1⟩ : ∃ y1, MvPolynomial.eval y1 Q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  have h1 := line_finite hy1 (y - y1)
  have h2 : Filter.Tendsto (fun t : ℂ ↦ y1 + t • (y - y1)) (𝓝 1) (𝓝 y) := by
    have : Continuous fun t : ℂ ↦ y1 + t • (y - y1) := by fun_prop
    simpa using this.tendsto 1
  exact infinite_of_mem_nhds (1 : ℂ) (h2.eventually hy) h1

/-- Over the complement `{y | eval y S ≠ 0}`, the fibres of the lift have constant positive size. -/
private lemma exists_card (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} (hS : S ≠ 0) (hSc : CritVal P S) :
    ∃ q, 1 ≤ q ∧ ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q := by
  have hU : ∀ z, (liftMap P)^[1] z ∈ {y | MvPolynomial.eval y S ≠ 0} →
      ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
        HasStrictFDerivAt (liftMap P)^[1] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z := by
    intro z hz
    refine exists_equiv_deriv_iterate fun j hj hj0 ↦ ?_
    obtain rfl : j = 0 := by omega
    exact hz (hSc z hj0)
  have hloc : ∀ y, MvPolynomial.eval y S ≠ 0 → ∀ᶠ y' in 𝓝 y,
      (fib P 1 y').card = (fib P 1 y).card := by
    intro y hy
    obtain ⟨W, hW, ι, _, g, -, hg⟩ := exists_branches h hd 1 hU (isOpen_ne S) hy
    filter_upwards [hW] with y' hy'
    rw [branch_image (hg y' hy'), branch_image (hg y (mem_of_mem_nhds hW)),
      Finset.card_map, Finset.card_map]
  obtain ⟨z0, hz0⟩ : ∃ z0, MvPolynomial.eval z0 (jacMat P).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact jacMat_det_ne_zero h hd (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  obtain ⟨f', hf'⟩ := exists_equiv_deriv hz0
  obtain ⟨z1, hz1⟩ : ∃ z1, MvPolynomial.eval (liftMap P z1) S ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hS (eq_zero_of_eventually (y := liftMap P z0) ?_)
    rw [← hf'.map_nhds_eq_of_equiv, Filter.eventually_map]
    exact Filter.Eventually.of_forall hcon
  refine ⟨(fib P 1 (liftMap P z1)).card, ?_, fun y hy ↦ const_of_locally_const hloc hy hz1⟩
  exact Finset.card_pos.2 ⟨z1, (mem_fib h hd).2 rfl⟩

private lemma Tower.card_fib (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) {q : ℕ}
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ)
    {y : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0) : (fib P n y).card = q ^ n := by
  induction n generalizing y with
  | zero =>
    have : fib P 0 y = {y} := by
      ext z; rw [mem_fib h hd, Function.iterate_zero, id, Finset.mem_singleton]
    rw [this]; simp
  | succ n ih =>
    have h1 : ∀ w ∈ fib P 1 y, ∑ z ∈ fib P n w, 1 = q ^ n := by
      intro w hw
      rw [← Finset.card_eq_sum_ones]
      exact ih (hT.step n y hy w (by simpa using (mem_fib h hd).1 hw))
    rw [Finset.card_eq_sum_ones, sum_fib_succ h hd, Finset.sum_congr rfl h1, Finset.sum_const,
      hq y (hT.base _ y hy), smul_eq_mul, pow_succ']

end Tower

section Lines

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma prod_le_pow_real {ι : Type*} {s : Finset ι} {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ C) : ∏ i ∈ s, f i ≤ C ^ s.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i hi ↦ (hf i hi).1) fun i hi ↦ (hf i hi).2

/-- Removable singularities at finitely many points. -/
private lemma exists_entire {T : Set ℂ} (hT : T.Finite) : ∀ {f : ℂ → ℂ},
    (∀ t ∉ T, DifferentiableAt ℂ f t) → (∀ τ ∈ T, ∃ C, ∀ᶠ t in 𝓝[≠] τ, ‖f t‖ ≤ C) →
      ∃ p, Differentiable ℂ p ∧ ∀ t ∉ T, p t = f t := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun {f} hf _ ↦ ⟨f, fun t ↦ hf t (by simp), fun _ _ ↦ rfl⟩
  | @insert a T haT hT ih =>
    intro f hf hb
    obtain ⟨C, hC⟩ := hb a (Set.mem_insert _ _)
    set f' := Function.update f a (Filter.limUnder (𝓝[≠] a) f) with hf'
    have hTn : ∀ᶠ t in 𝓝 a, t ∉ T := hT.isClosed.isOpen_compl.mem_nhds haT
    obtain ⟨s, hs, hso, has⟩ := _root_.eventually_nhds_iff.1
      (hTn.and (eventually_nhdsWithin_iff.1 hC))
    have hd1 : DifferentiableOn ℂ f' s := by
      refine Complex.differentiableOn_update_limUnder_of_bddAbove (hso.mem_nhds has) ?_ ?_
      · intro t ht
        refine (hf t ?_).differentiableWithinAt
        rintro (rfl | h1)
        · exact ht.2 rfl
        · exact (hs t ht.1).1 h1
      · refine ⟨C, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact (hs t ht.1).2 ht.2
    have hne : ∀ t, t ≠ a → f' =ᶠ[𝓝 t] f := by
      intro t ht
      filter_upwards [_root_.isOpen_ne.mem_nhds ht] with u hu
      exact Function.update_of_ne hu _ _
    obtain ⟨p, hp, hpf⟩ := ih (f := f') (fun t ht ↦ by
        rcases eq_or_ne t a with rfl | hta
        · exact hd1.differentiableAt (hso.mem_nhds has)
        · exact (hf t (by rintro (h1 | h1); exacts [hta h1, ht h1])).congr_of_eventuallyEq
            (hne t hta))
      (fun τ hτ ↦ by
        obtain ⟨C', hC'⟩ := hb τ (Set.mem_insert_of_mem _ hτ)
        have hτa : τ ≠ a := by rintro rfl; exact haT hτ
        refine ⟨C', ?_⟩
        filter_upwards [hC', nhdsWithin_le_nhds (hne τ hτa)] with t h1 h2
        rw [h2]; exact h1)
    refine ⟨p, hp, fun t ht ↦ ?_⟩
    rw [hpf t fun h1 ↦ ht (Set.mem_insert_of_mem _ h1)]
    exact Function.update_of_ne (by rintro rfl; exact ht (Set.mem_insert _ _)) _ _

private lemma prod_differentiableAt (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) (n : ℕ) (Q : MvPolynomial (Fin (k + 1)) ℂ)
    {y0 : Fin (k + 1) → ℂ} (hy0 : MvPolynomial.eval y0 (Sg n) ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ ∏ z ∈ fib P n y, MvPolynomial.eval z Q) y0 := by
  obtain ⟨W, hW, ι, _, g, hgd, hg⟩ := exists_branches h hd n
    (U := {y | MvPolynomial.eval y (Sg n) ≠ 0})
    (fun z hz ↦ hT.regular hS hz rfl) (isOpen_ne _) hy0
  have h1 : (fun y ↦ ∏ z ∈ fib P n y, MvPolynomial.eval z Q) =ᶠ[𝓝 y0]
      fun y ↦ ∏ i, MvPolynomial.eval (g i y) Q := by
    filter_upwards [hW] with y hy
    rw [branch_image (hg y hy), Finset.prod_map]
    rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
  have h2 : ∀ i, HasFDerivAt (fun y ↦ MvPolynomial.eval (g i y) Q)
      (fderiv ℂ (fun y ↦ MvPolynomial.eval (g i y) Q) y0) y0 := fun i ↦
    ((hasStrictFDerivAt_eval Q (g i y0)).hasFDerivAt.differentiableAt.comp y0
      (hgd i y0 (mem_of_mem_nhds hW))).hasFDerivAt
  classical
  exact (HasFDerivAt.finsetProd fun i _ ↦ h2 i).differentiableAt

/-- `β` is a holomorphic branch of the inverse of the `n`-th iterate over the unit disc of the
line `t ↦ a + t v`, starting at `z`. -/
private def IsBranch (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) (n : ℕ)
    (a v z : Fin (k + 1) → ℂ) (β : ℂ → Fin (k + 1) → ℂ) : Prop :=
  DifferentiableOn ℂ β (ball 0 1) ∧ β 0 = z ∧
    ∀ t ∈ ball (0 : ℂ) 1, (liftMap P)^[n] (β t) = a + t • v

private lemma branch_unique {n : ℕ} {a v z1 z2 : Fin (k + 1) → ℂ}
    {β1 β2 : ℂ → Fin (k + 1) → ℂ} (h1 : IsBranch P n a v z1 β1) (h2 : IsBranch P n a v z2 β2)
    {t0 : ℂ} (ht0 : t0 ∈ ball (0 : ℂ) 1) (heq : β1 t0 = β2 t0)
    (hreg : ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
      HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) (β1 t0)) :
    Set.EqOn β1 β2 (ball 0 1) := by
  obtain ⟨f', hf'⟩ := hreg
  set e := hf'.toOpenPartialHomeomorph _ with he
  have hsrc : e.source ∈ 𝓝 (β1 t0) :=
    e.open_source.mem_nhds hf'.mem_toOpenPartialHomeomorph_source
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 t0 := isOpen_ball.mem_nhds ht0
  have hev : β1 =ᶠ[𝓝 t0] β2 := by
    have c1 := (h1.1.differentiableAt hnb).continuousAt.eventually hsrc
    have c2 := (h2.1.differentiableAt hnb).continuousAt.eventually (heq ▸ hsrc)
    filter_upwards [c1, c2, hnb] with t e1 e2 e3
    refine e.injOn e1 e2 ?_
    change (liftMap P)^[n] (β1 t) = (liftMap P)^[n] (β2 t)
    rw [h1.2.2 t e3, h2.2.2 t e3]
  exact (h1.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h2.1.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected ht0 hev

private lemma eval_bound (Q : MvPolynomial (Fin (k + 1)) ℂ) (B : ℝ) :
    ∃ C ≥ 1, ∀ z : Fin (k + 1) → ℂ, ‖z‖ ≤ B → ‖MvPolynomial.eval z Q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin (k + 1) → ℂ) B).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval Q).continuousOn
  exact ⟨max C 1, le_max_right _ _, fun z hz ↦ (hC z (by simpa using hz)).trans (le_max_left _ _)⟩

private lemma fib_bound (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, ∀ y : Fin (k + 1) → ℂ, ‖y‖ ≤ R → ∀ z ∈ fib P n y, ‖z‖ ≤ B := by
  obtain ⟨c, hc, hcz⟩ := exists_growth_iterate h hd n
  refine ⟨max 1 (R / c), fun y hy z hz ↦ ?_⟩
  rw [mem_fib h hd] at hz
  by_contra hcon
  push Not at hcon
  have h1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hcon
  have h2 : R / c < ‖z‖ := (le_max_right _ _).trans_lt hcon
  have h3 : ‖z‖ ≤ ‖z‖ ^ (d ^ n) := le_self_pow₀ h1.le (pow_pos (by omega) n).ne'
  have h4 := hcz z
  rw [hz] at h4
  rw [div_lt_iff₀ hc] at h2
  nlinarith

/-- The product of `Q` over the fibres along a line, divided by a finite product of linear
factors that belong to zeros on branches, extends to an entire function. -/
private lemma exists_line_ext (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ}
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ)
    (Q : MvPolynomial (Fin (k + 1)) ℂ) {a : Fin (k + 1) → ℂ}
    (ha : MvPolynomial.eval a (Sg n) ≠ 0) (v : Fin (k + 1) → ℂ) (B : Finset (Fin (k + 1) → ℂ))
    (β : (Fin (k + 1) → ℂ) → ℂ → Fin (k + 1) → ℂ) (τ : (Fin (k + 1) → ℂ) → ℂ)
    (hβ : ∀ z ∈ B, IsBranch P n a v z (β z)) (hτ : ∀ z ∈ B, τ z ∈ ball (0 : ℂ) 1)
    (hτ0 : ∀ z ∈ B, MvPolynomial.eval (β z (τ z)) Q = 0) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ t : ℂ,
      MvPolynomial.eval (a + t • v) (Sg n) ≠ 0 → (∀ z ∈ B, t ≠ τ z) →
      p t = (∏ z ∈ fib P n (a + t • v), MvPolynomial.eval z Q) * ∏ z ∈ B, (t - τ z)⁻¹ := by
  classical
  set T0 := {t : ℂ | MvPolynomial.eval (a + t • v) (Sg n) = 0} with hT0
  have hT0f : T0.Finite := line_finite ha v
  set T : Set ℂ := T0 ∪ τ '' (B : Set (Fin (k + 1) → ℂ)) with hTdef
  have hTf : T.Finite := hT0f.union (B.finite_toSet.image τ)
  set f : ℂ → ℂ := fun t ↦
    (∏ z ∈ fib P n (a + t • v), MvPolynomial.eval z Q) * ∏ z ∈ B, (t - τ z)⁻¹ with hf
  have hTt : ∀ t ∉ T, MvPolynomial.eval (a + t • v) (Sg n) ≠ 0 ∧ ∀ z ∈ B, t ≠ τ z := by
    intro t ht
    refine ⟨fun h0 ↦ ht (Or.inl h0), fun z hz h0 ↦ ht (Or.inr ⟨z, hz, h0.symm⟩)⟩
  have hdiff : ∀ t ∉ T, DifferentiableAt ℂ f t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hTt t ht
    refine DifferentiableAt.mul ?_
      (DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (𝔸' := ℂ) fun z hz ↦ ?_)
    · have hl : DifferentiableAt ℂ (fun t : ℂ ↦ a + t • v) t := by fun_prop
      exact DifferentiableAt.comp (g := fun y ↦ ∏ z ∈ fib P n y, MvPolynomial.eval z Q) t
        (prod_differentiableAt h hd hT hS n Q h1) hl
    · exact (differentiableAt_id.sub_const _).inv (sub_ne_zero.2 (h2 z hz))
  have hbdd : ∀ σ ∈ T, ∃ C, ∀ᶠ t in 𝓝[≠] σ, ‖f t‖ ≤ C := by
    intro σ _
    obtain ⟨B0, hB0⟩ := fib_bound h hd n (‖a‖ + (‖σ‖ + 1) * ‖v‖)
    obtain ⟨C0, hC0, hC0Q⟩ := eval_bound Q B0
    have hnear : ∀ᶠ t in 𝓝[≠] σ, t ∉ T ∧ ‖t‖ ≤ ‖σ‖ + 1 := by
      have e1 : ∀ᶠ t in 𝓝[≠] σ, t ∉ T := by
        have : ∀ᶠ t in 𝓝 σ, t ∉ T \ {σ} :=
          (hTf.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t h1 h2 h3
        exact h1 ⟨h3, h2⟩
      have e2 : ∀ᶠ t in 𝓝 σ, ‖t‖ ≤ ‖σ‖ + 1 := by
        filter_upwards [ball_mem_nhds σ one_pos] with t ht
        have : ‖t - σ‖ < 1 := by rwa [mem_ball, dist_eq_norm] at ht
        linarith [norm_sub_norm_le t σ]
      exact e1.and (nhdsWithin_le_nhds e2)
    have hyb : ∀ t : ℂ, ‖t‖ ≤ ‖σ‖ + 1 → ∀ z ∈ fib P n (a + t • v),
        ‖MvPolynomial.eval z Q‖ ≤ C0 := by
      intro t ht z hz
      refine hC0Q z (hB0 _ ?_ z hz)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      gcongr
    by_cases hσ : σ ∈ ball (0 : ℂ) 1
    · -- the factors at the branches absorb the poles
      have hsl : ∀ z ∈ B, ∃ Cz ≥ 0, ∀ᶠ t in 𝓝 σ, t ≠ τ z →
          ‖MvPolynomial.eval (β z t) Q * (t - τ z)⁻¹‖ ≤ Cz := by
        intro z hz
        set u : ℂ → ℂ := fun t ↦ MvPolynomial.eval (β z t) Q with hu
        have hud : DifferentiableOn ℂ u (ball 0 1) := by
          intro t ht
          refine DifferentiableAt.differentiableWithinAt ?_
          exact (hasStrictFDerivAt_eval Q (β z t)).hasFDerivAt.differentiableAt.comp t
            ((hβ z hz).1.differentiableAt (isOpen_ball.mem_nhds ht))
        have hsd := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (hτ z hz))).2 hud
        have hsc := (hsd.differentiableAt (isOpen_ball.mem_nhds hσ)).continuousAt.norm
        refine ⟨‖dslope u (τ z) σ‖ + 1, by positivity, ?_⟩
        filter_upwards [hsc.eventually (gt_mem_nhds (lt_add_one _))] with t ht htne
        have h1 : u t * (t - τ z)⁻¹ = dslope u (τ z) t := by
          rw [dslope_of_ne _ htne, slope_def_field, show u (τ z) = 0 from hτ0 z hz, sub_zero,
            div_eq_mul_inv]
        rw [h1]
        exact ht.le
      choose! Cz hCz0 hCz using hsl
      refine ⟨(∏ z ∈ B, Cz z) * C0 ^ (q ^ n), ?_⟩
      have hall : ∀ᶠ t in 𝓝 σ, ∀ z ∈ B, t ≠ τ z →
          ‖MvPolynomial.eval (β z t) Q * (t - τ z)⁻¹‖ ≤ Cz z :=
        (Filter.eventually_all_finset B).2 fun z hz ↦ hCz z hz
      filter_upwards [hnear, nhdsWithin_le_nhds hall,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hσ)] with t ht1 ht2 ht3
      obtain ⟨g1, g2⟩ := hTt t ht1.1
      have hinj : Set.InjOn (fun z ↦ β z t) (B : Set (Fin (k + 1) → ℂ)) := by
        intro z1 hz1 z2 hz2 hzz
        have := branch_unique (hβ z1 hz1) (hβ z2 hz2) ht3 hzz
          (hT.regular hS g1 ((hβ z1 hz1).2.2 t ht3)) (mem_ball_self one_pos)
        rw [(hβ z1 hz1).2.1, (hβ z2 hz2).2.1] at this
        exact this
      have himg : B.image (fun z ↦ β z t) ⊆ fib P n (a + t • v) := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        exact (mem_fib h hd).2 ((hβ z hz).2.2 t ht3)
      have hsplit : f t = (∏ w ∈ fib P n (a + t • v) \ B.image (fun z ↦ β z t),
          MvPolynomial.eval w Q) * ∏ z ∈ B, (MvPolynomial.eval (β z t) Q * (t - τ z)⁻¹) := by
        rw [hf]
        simp only
        rw [← Finset.prod_sdiff himg, Finset.prod_image hinj, Finset.prod_mul_distrib, mul_assoc]
      rw [hsplit, norm_mul, mul_comm]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun z hz ↦ hCz0 z hz)
      · rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun z hz ↦ ht2 z hz (g2 z hz)
      · rw [norm_prod]
        refine (prod_le_pow_real fun w hw ↦
          ⟨norm_nonneg _, hyb t ht1.2 w (Finset.sdiff_subset hw)⟩).trans ?_
        refine pow_le_pow_right₀ hC0 ?_
        rw [← hT.card_fib h hd hq n g1]
        exact Finset.card_le_card Finset.sdiff_subset
    · have hne : ∀ z ∈ B, σ ≠ τ z := by
        rintro z hz rfl
        exact hσ (hτ z hz)
      have hc : ContinuousAt (fun t ↦ ‖∏ z ∈ B, (t - τ z)⁻¹‖) σ := by
        refine ContinuousAt.norm (tendsto_finsetProd _ fun z hz ↦ ?_)
        exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 (hne z hz))
      refine ⟨C0 ^ (q ^ n) * (‖∏ z ∈ B, (σ - τ z)⁻¹‖ + 1), ?_⟩
      filter_upwards [hnear, nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (lt_add_one _)))]
        with t ht1 ht2
      rw [hf]
      simp only [norm_mul]
      refine mul_le_mul ?_ ht2.le (norm_nonneg _) (by positivity)
      rw [norm_prod, ← hT.card_fib h hd hq n (hTt t ht1.1).1]
      exact prod_le_pow_real fun w hw ↦ ⟨norm_nonneg _, hyb t ht1.2 w hw⟩
  obtain ⟨p, hp, hpf⟩ := exists_entire hTf hdiff hbdd
  refine ⟨p, hp, fun t ht1 ht2 ↦ hpf t ?_⟩
  rintro (h1 | ⟨z, hz, h1⟩)
  exacts [ht1 h1, ht2 z hz h1.symm]

end Lines

section Count

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- Polynomial growth of a polynomial of given total degree. -/
private lemma eval_growth (Q : MvPolynomial (Fin (k + 1)) ℂ) :
    ∃ C > 0, ∀ z : Fin (k + 1) → ℂ,
      ‖MvPolynomial.eval z Q‖ ≤ C * (max 1 ‖z‖) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖ + 1, by positivity, fun z ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
  rw [MvPolynomial.eval_eq', add_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_))
    (by positivity)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  calc ∏ i, ‖z i ^ m i‖ ≤ ∏ i, (max 1 ‖z‖) ^ m i := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans (le_max_right _ _)) _
    _ = (max 1 ‖z‖) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at this

/-- Branches in `B` meeting `{Q = 0}` satisfy `B.card * d ^ n ≤ Q.totalDegree * q ^ n`. -/
private lemma count_le (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ}
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ)
    (Q : MvPolynomial (Fin (k + 1)) ℂ) {a : Fin (k + 1) → ℂ}
    (ha : MvPolynomial.eval a (Sg n) ≠ 0) (hQ : ∀ z ∈ fib P n a, MvPolynomial.eval z Q ≠ 0)
    (v : Fin (k + 1) → ℂ) (B : Finset (Fin (k + 1) → ℂ)) (hBf : B ⊆ fib P n a)
    (hB : ∀ z ∈ B, ∃ β, IsBranch P n a v z β ∧ ∃ τ ∈ ball (0 : ℂ) 1,
      MvPolynomial.eval (β τ) Q = 0) :
    B.card * d ^ n ≤ Q.totalDegree * q ^ n := by
  by_contra hlt
  push Not at hlt
  choose! β hβ τ hτ hτ0 using hB
  obtain ⟨p, hp, hpf⟩ := exists_line_ext h hd hT hS hq n Q ha v B β τ hβ hτ hτ0
  obtain ⟨C, hC, hCQ⟩ := eval_growth Q
  obtain ⟨c, hc, hcz⟩ := exists_growth_iterate h hd n
  set m := d ^ n with hm
  have hm0 : m ≠ 0 := (pow_pos (by omega) n).ne'
  set D := Q.totalDegree with hD
  set H : ℝ := max 1 ((‖a‖ + ‖v‖) / c) with hH
  have hH1 : 1 ≤ H := le_max_left _ _
  set C1 : ℝ := (C ^ m * H ^ D) ^ (q ^ n) * 2 ^ (B.card * m) with hC1
  have hC1p : 0 < C1 := by positivity
  have hgen : ∀ t : ℂ, 2 < ‖t‖ → MvPolynomial.eval (a + t • v) (Sg n) ≠ 0 →
      ‖p t‖ ^ m * ‖t‖ ≤ C1 := by
    intro t ht hta
    have ht0 : 0 < ‖t‖ := by linarith
    have htτ : ∀ z ∈ B, t ≠ τ z := by
      rintro z hz rfl
      have := hτ z hz
      rw [mem_ball_zero_iff] at this
      linarith
    have h1 : ‖∏ z ∈ B, (t - τ z)⁻¹‖ ≤ (2 / ‖t‖) ^ B.card := by
      rw [norm_prod]
      refine prod_le_pow_real fun z hz ↦ ⟨norm_nonneg _, ?_⟩
      have h2 : ‖τ z‖ < 1 := by simpa using hτ z hz
      have h3 : ‖t‖ / 2 ≤ ‖t - τ z‖ := by linarith [norm_sub_norm_le t (τ z)]
      rw [norm_inv, ← inv_div]
      exact inv_anti₀ (by positivity) h3
    have h2 : ‖∏ z ∈ fib P n (a + t • v), MvPolynomial.eval z Q‖ ^ m ≤
        (C ^ m * (H * ‖t‖) ^ D) ^ (q ^ n) := by
      rw [norm_prod, ← Finset.prod_pow, ← hT.card_fib h hd hq n hta]
      refine prod_le_pow_real fun z hz ↦ ⟨by positivity, ?_⟩
      have h3 : c * ‖z‖ ^ m ≤ (‖a‖ + ‖v‖) * ‖t‖ := by
        refine (hcz z).trans ?_
        rw [(mem_fib h hd).1 hz]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, add_mul, mul_comm ‖t‖]
        nlinarith [norm_nonneg a]
      have h4 : (max 1 ‖z‖) ^ m ≤ H * ‖t‖ := by
        rcases max_cases 1 ‖z‖ with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e, one_pow]; nlinarith
        · rw [e]
          have h5 : ‖z‖ ^ m ≤ (‖a‖ + ‖v‖) / c * ‖t‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
          exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)
      calc ‖MvPolynomial.eval z Q‖ ^ m ≤ (C * (max 1 ‖z‖) ^ D) ^ m := by
            gcongr; exact hCQ z
        _ = C ^ m * ((max 1 ‖z‖) ^ m) ^ D := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D m]
        _ ≤ _ := by gcongr
    have h6 : ‖t‖ ^ (D * q ^ n + 1) ≤ ‖t‖ ^ (B.card * m) :=
      pow_le_pow_right₀ (by linarith) hlt
    rw [hpf t hta htτ, norm_mul, mul_pow]
    calc ‖∏ z ∈ fib P n (a + t • v), MvPolynomial.eval z Q‖ ^ m *
          ‖∏ z ∈ B, (t - τ z)⁻¹‖ ^ m * ‖t‖
        ≤ (C ^ m * (H * ‖t‖) ^ D) ^ (q ^ n) * ((2 / ‖t‖) ^ B.card) ^ m * ‖t‖ := by gcongr
      _ = C1 * (‖t‖ ^ (D * q ^ n + 1) / ‖t‖ ^ (B.card * m)) := by
          rw [hC1, mul_pow H, ← pow_mul, div_pow, ← mul_assoc, mul_pow _ (‖t‖ ^ D), ← pow_mul,
            pow_succ]
          ring
      _ ≤ C1 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 h6
      _ = C1 := mul_one _
  have hall : ∀ t : ℂ, 2 < ‖t‖ → ‖p t‖ ^ m * ‖t‖ ≤ C1 := by
    intro t ht
    have hfin := line_finite ha v
    have hcl : IsClosed {t : ℂ | ‖p t‖ ^ m * ‖t‖ ≤ C1} :=
      isClosed_le ((hp.continuous.norm.pow m).mul continuous_norm) continuous_const
    have hfr : ∃ᶠ u in 𝓝[≠] t, ‖p u‖ ^ m * ‖u‖ ≤ C1 := by
      refine Filter.Eventually.frequently ?_
      have e1 : ∀ᶠ u in 𝓝 t, 2 < ‖u‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds ht)
      have e2 : ∀ᶠ u in 𝓝 t, u ∉ {t : ℂ | MvPolynomial.eval (a + t • v) (Sg n) = 0} \ {t} :=
        (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
        with u h1 h2 h3
      exact hgen u h1 fun h4 ↦ h2 ⟨h4, h3⟩
    exact hcl.mem_of_frequently_of_tendsto hfr nhdsWithin_le_nhds
  have hlim : Filter.Tendsto p (Filter.cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h1 : Filter.Tendsto (fun t : ℂ ↦ C1 / ‖t‖) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop
    have h2 : Filter.Tendsto (fun t : ℂ ↦ ‖p t‖ ^ m) (Bornology.cobounded ℂ) (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ by positivity) ?_ h1
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 2] with t ht
      rw [le_div_iff₀ (by linarith)]
      exact hall t ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (Real.continuousAt_rpow_const 0 ((m : ℝ)⁻¹) (Or.inr (by positivity))).tendsto.comp h2
    rw [Real.zero_rpow (by positivity)] at h3
    refine h3.congr fun t ↦ ?_
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) hm0
  have h0 : p 0 = 0 := hp.apply_eq_of_tendsto_cocompact 0 hlim
  have hτ00 : ∀ z ∈ B, (0 : ℂ) ≠ τ z := by
    intro z hz h1
    have h2 := hτ0 z hz
    rw [← h1, (hβ z hz).2.1] at h2
    exact hQ z (hBf hz) h2
  rw [hpf 0 (by simpa using ha) hτ00, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · obtain ⟨z, hz, hz0⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [zero_smul, add_zero] at hz
    exact hQ z hz hz0
  · obtain ⟨z, hz, hz0⟩ := Finset.prod_eq_zero_iff.1 h0
    exact inv_ne_zero (sub_ne_zero.2 (hτ00 z hz)) hz0

end Count

section Disc

open Metric

/-- A bounded holomorphic function on the unit disc that is not almost constant on the disc of
radius `1/2` covers a disc of definite radius. -/
private lemma image_contains_ball {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, ‖f t‖ ≤ ρ) →
      (∃ t ∈ closedBall (0 : ℂ) (1 / 2), δ < ‖f t - f 0‖) →
        ∃ t ∈ ball (0 : ℂ) 1, ball (f t) η ⊆ f '' ball 0 1 := by
  set R2 : ℝ := 2 * ρ + 1 with hR2
  have hR2pos : 0 < R2 := by positivity
  set σ : ℝ := min (1 / 4) (δ / (2 * (4 * R2 + 1))) with hσ
  have hσpos : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 4 := min_le_left _ _
  have hσ2 : 2 * (4 * R2 + 1) * σ ≤ δ := by
    have : σ ≤ δ / (2 * (4 * R2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ * σ / 2, by positivity, fun f hf hfb ⟨t1, ht1, ht1'⟩ ↦ ?_⟩
  have hhalf : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdat : ∀ t ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f t := fun t ht ↦
    hf.differentiableAt (isOpen_ball.mem_nhds ht)
  obtain ⟨t2, ht2, hd2⟩ : ∃ t2 ∈ closedBall (0 : ℂ) (1 / 2), 2 * δ ≤ ‖deriv f t2‖ := by
    by_contra hcon
    push Not at hcon
    have := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ hdat x (hhalf hx)) (fun x hx ↦ (hcon x hx).le)
      (mem_closedBall_self (by norm_num)) ht1
    have h3 : ‖t1 - 0‖ ≤ 1 / 2 := by simpa using ht1
    nlinarith
  have ht2n : ‖t2‖ ≤ 1 / 2 := by simpa using ht2
  have hsub : ball t2 (1 / 2) ⊆ ball (0 : ℂ) 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]; linarith
  have hfd : DifferentiableOn ℂ f (ball t2 (1 / 2)) := hf.mono hsub
  have hmaps : Set.MapsTo f (ball t2 (1 / 2)) (ball (f t2) R2) := by
    intro t ht
    rw [mem_ball, dist_eq_norm]
    have h1 := hfb t (hsub ht)
    have h2 := hfb t2 (hhalf ht2)
    linarith [norm_sub_le (f t) (f t2)]
  set g := dslope f t2 with hg
  have hgd : DifferentiableOn ℂ g (ball t2 (1 / 2)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num))).2 hfd
  have hgb : ∀ t ∈ ball t2 (1 / 2), ‖g t‖ ≤ 2 * R2 := by
    intro t ht
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hfd
      (hmaps.mono_right ball_subset_closedBall) ht
    calc ‖g t‖ ≤ R2 / (1 / 2) := this
      _ = 2 * R2 := by ring
  have ht2m : t2 ∈ ball t2 (1 / 2 : ℝ) := mem_ball_self (by norm_num)
  have hgmaps : Set.MapsTo g (ball t2 (1 / 2)) (ball (g t2) (4 * R2 + 1)) := by
    intro t ht
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le (g t) (g t2), hgb t ht, hgb t2 ht2m]
  have hσball : closedBall t2 σ ⊆ ball t2 (1 / 2) := closedBall_subset_ball (by linarith)
  have hlow : ∀ t ∈ sphere t2 σ, δ * σ ≤ ‖f t - f t2‖ := by
    intro t ht
    have ht' : t ∈ ball t2 (1 / 2) := hσball (sphere_subset_closedBall ht)
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd
      (hgmaps.mono_right ball_subset_closedBall) ht'
    have hdt : dist t t2 = σ := ht
    rw [hdt] at h1
    have h2 : dist (g t) (g t2) ≤ δ := h1.trans (by
      calc (4 * R2 + 1) / (1 / 2) * σ = 2 * (4 * R2 + 1) * σ := by ring
        _ ≤ δ := hσ2)
    have h3 : g t2 = deriv f t2 := by rw [hg, dslope_same]
    have h4 : δ ≤ ‖g t‖ := by
      have h5 : ‖g t2‖ ≤ ‖g t‖ + dist (g t) (g t2) := by
        rw [dist_eq_norm]
        calc ‖g t2‖ = ‖g t - (g t - g t2)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have hd3 := hd2
      rw [← h3] at hd3
      linarith
    have hne : t ≠ t2 := by
      rintro rfl; rw [dist_self] at hdt; linarith
    have h6 : f t - f t2 = (t - t2) * g t := by
      rw [hg]
      have := sub_smul_dslope f t2 t
      rw [smul_eq_mul] at this
      exact this.symm
    rw [h6, norm_mul, ← dist_eq_norm, hdt, mul_comm]
    exact mul_le_mul_of_nonneg_left h4 hσpos.le
  have hdc : DiffContOnCl ℂ f (ball t2 σ) :=
    (hfd.mono (by rw [closure_ball _ hσpos.ne']; exact hσball)).diffContOnCl
  have hfin := hdc.ball_subset_image_closedBall hσpos hlow (by
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    have h1 : f =ᶠ[𝓝 t2] fun _ ↦ f t2 := hcon.mono fun z hz ↦ by simpa using hz
    have h2 := h1.deriv_eq
    rw [deriv_const] at h2
    rw [h2, norm_zero] at hd2
    linarith)
  exact ⟨t2, hhalf ht2, hfin.trans (Set.image_mono (hσball.trans hsub))⟩

/-- Finite nets of bounded size that avoid a given finite set. -/
private lemma exists_net (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ bad : Set ℂ, bad.Finite → ∃ W : Finset ℂ, W.card ≤ K ∧ (∀ w ∈ W, w ∉ bad) ∧
      ∀ c ∈ closedBall (0 : ℂ) ρ, ∃ w ∈ W, w ∈ ball c η := by
  classical
  obtain ⟨T, hTs, hT⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_nhds_subcover
    (fun c ↦ ball c (η / 2)) (fun c _ ↦ ball_mem_nhds c (by positivity))
  refine ⟨T.card, fun bad hbad ↦ ?_⟩
  have hex : ∀ c : ℂ, ∃ w ∈ ball c (η / 2), w ∉ bad := by
    intro c
    have hinf : (ball c (η / 2)).Infinite :=
      infinite_of_mem_nhds c (ball_mem_nhds c (by positivity))
    obtain ⟨w, hw, hw2⟩ := hinf.exists_notMem_finite hbad
    exact ⟨w, hw, hw2⟩
  choose w hw hwb using hex
  refine ⟨T.image w, Finset.card_image_le, ?_, fun c hc ↦ ?_⟩
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact hwb c
  · obtain ⟨c', hc', hcc⟩ := Set.mem_iUnion₂.1 (hT hc)
    refine ⟨w c', Finset.mem_image_of_mem _ hc', ?_⟩
    have h1 := hw c'
    rw [mem_ball] at h1 hcc ⊢
    linarith [dist_triangle_right (w c') c c', dist_comm c c']

end Disc

section Good

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- A branch whose image stays in `{y | eval y R ≠ 0}` lifts through `liftMap P`. -/
private lemma lift_branch (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {R : MvPolynomial (Fin (k + 1)) ℂ} (hR : CritVal P R) {n : ℕ} {a v z : Fin (k + 1) → ℂ}
    {β : ℂ → Fin (k + 1) → ℂ} (hβ : IsBranch P n a v z β)
    (hav : ∀ t ∈ ball (0 : ℂ) 1, MvPolynomial.eval (β t) R ≠ 0) {w : Fin (k + 1) → ℂ}
    (hw : liftMap P w = z) : ∃ β', IsBranch P (n + 1) a v w β' := by
  classical
  have hcov : IsCoveringMapOn (liftMap P) {y | MvPolynomial.eval y R ≠ 0} := by
    refine covering_iterate h hd 1 fun u hu ↦ exists_equiv_deriv_iterate fun j hj hj0 ↦ ?_
    obtain rfl : j = 0 := by omega
    exact hu (hR u hj0)
  have hne : (ball (0 : ℂ) 1).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace (ball (0 : ℂ) 1) := (convex_ball _ _).contractibleSpace hne
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  let f : C(ball (0 : ℂ) 1, Fin (k + 1) → ℂ) :=
    ⟨fun t ↦ β t, continuousOn_iff_continuous_domRestrict.1 hβ.1.continuousOn⟩
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f
    (a₀ := ⟨0, mem_ball_self one_pos⟩) (e₀ := w) (by rw [hw]; exact hβ.2.1.symm)
    fun t ↦ hav t t.2
  let β' : ℂ → Fin (k + 1) → ℂ := fun t ↦ if ht : t ∈ ball (0 : ℂ) 1 then G ⟨t, ht⟩ else 0
  have hβ' : ∀ t (ht : t ∈ ball (0 : ℂ) 1), β' t = G ⟨t, ht⟩ := fun t ht ↦ dite_eq_left ht
  have hFβ : ∀ t ∈ ball (0 : ℂ) 1, liftMap P (β' t) = β t := by
    intro t ht
    rw [hβ' t ht]
    exact congrFun hG ⟨t, ht⟩
  have hc : ContinuousOn β' (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine G.continuous.congr fun t ↦ ?_
    exact (hβ' t t.2).symm
  refine ⟨β', fun t ht ↦ ?_, by rw [hβ' 0 (mem_ball_self one_pos)]; exact hG0, fun t ht ↦ ?_⟩
  · have hnb : ball (0 : ℂ) 1 ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    obtain ⟨f', hf'⟩ : ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ, HasStrictFDerivAt
        (liftMap P) (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) (β' t) := by
      refine exists_equiv_deriv fun h0 ↦ hav t ht ?_
      rw [← hFβ t ht]
      exact hR _ h0
    set e := hf'.toOpenPartialHomeomorph _ with he
    have hsrc : e.source ∈ 𝓝 (β' t) :=
      e.open_source.mem_nhds hf'.mem_toOpenPartialHomeomorph_source
    have h1 : β' =ᶠ[𝓝 t] fun u ↦ hf'.localInverse _ _ _ (β u) := by
      filter_upwards [(hc.continuousAt hnb).eventually hsrc, hnb] with u h1 h2
      rw [← hFβ u h2]
      exact (e.left_inv h1).symm
    have h2 : HasFDerivAt (hf'.localInverse _ _ _)
        (f'.symm : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) (β t) := by
      have := hf'.to_localInverse.hasFDerivAt
      rwa [hFβ t ht] at this
    exact ((h2.differentiableAt.comp t (hβ.1.differentiableAt hnb)).congr_of_eventuallyEq
      h1).differentiableWithinAt
  · rw [Function.iterate_succ_apply, hFβ t ht]
    exact hβ.2.2 t ht

/-- Bound on fibre points without a disc branch (small fraction for large `l`). -/
private lemma bad_count (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d)
    {R S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hR : CritVal P R) (hT : Tower P S Sg) (hS : CritVal P S) {l : ℕ}
    (hRS : ∀ j ≤ l, ∀ y z, MvPolynomial.eval y S ≠ 0 → (liftMap P)^[j] z = y →
      MvPolynomial.eval z R ≠ 0) {q : ℕ}
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) {a v : Fin (k + 1) → ℂ}
    (ha : ∀ n, MvPolynomial.eval a (Sg n) ≠ 0)
    (hav : ∀ t ∈ ball (0 : ℂ) 1, MvPolynomial.eval (a + t • v) S ≠ 0) (n : ℕ) :
    ∃ B ⊆ fib P n a, (∀ z ∈ fib P n a, z ∉ B → ∃ β, IsBranch P n a v z β) ∧
      (B.card : ℝ) ≤ q ^ n * (R.totalDegree * (2 / d ^ l - 2 / d ^ (max n l))) := by
  classical
  have hdp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  induction n with
  | zero =>
    refine ⟨∅, by simp, fun z hz _ ↦ ⟨fun t ↦ a + t • v, by fun_prop, ?_, fun _ _ ↦ rfl⟩, by simp⟩
    have : z = a := (mem_fib h (by omega)).1 hz
    simp [this]
  | succ n ih =>
    obtain ⟨B, hBf, hB, hBc⟩ := ih
    set H := (fib P n a).filter fun z ↦ ∃ β, IsBranch P n a v z β ∧
      ∃ τ ∈ ball (0 : ℂ) 1, MvPolynomial.eval (β τ) R = 0 with hH
    have hHc : (H.card : ℝ) ≤ q ^ n * (R.totalDegree * (2 / d ^ (max n l) -
        2 / d ^ (max (n + 1) l))) := by
      rcases lt_or_ge n l with hnl | hnl
      · have : H = ∅ := by
          refine Finset.filter_eq_empty_iff.2 ?_
          rintro z - ⟨β, hβ, τ, hτ, h0⟩
          exact hRS n hnl.le _ _ (hav τ hτ) (hβ.2.2 τ hτ) h0
        rw [this, max_eq_right hnl.le, max_eq_right (by omega)]
        simp
      · have h1 := count_le h (by omega) hT hS hq n R (ha n)
          (fun z hz ↦ hRS 0 (by omega) z z
            (hT.ne_iterate (j := 0) (by omega) (ha n) ((mem_fib h (by omega)).1 hz)) rfl) v H
          (Finset.filter_subset _ _) (fun z hz ↦ (Finset.mem_filter.1 hz).2)
        have h2 : (H.card : ℝ) * d ^ n ≤ R.totalDegree * q ^ n := by exact_mod_cast h1
        rw [max_eq_left hnl, max_eq_left (by omega)]
        have h3 : (2 : ℝ) / d ^ (n + 1) ≤ 1 / d ^ n := by
          rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos (by linarith : (0 : ℝ) < d) n]
        have h4 : (H.card : ℝ) ≤ R.totalDegree * q ^ n / d ^ n := by
          rw [le_div_iff₀ (by positivity)]; exact h2
        refine h4.trans ?_
        have h5 : (1 : ℝ) / d ^ n ≤ 2 / d ^ n - 2 / d ^ (n + 1) := by
          have : (2 : ℝ) / d ^ n = 1 / d ^ n + 1 / d ^ n := by ring
          linarith
        calc (R.totalDegree : ℝ) * q ^ n / d ^ n = q ^ n * (R.totalDegree * (1 / d ^ n)) := by ring
          _ ≤ _ := by gcongr
    refine ⟨(fib P (n + 1) a).filter fun z ↦ liftMap P z ∈ B ∪ H, Finset.filter_subset _ _,
      fun z hz hzB ↦ ?_, ?_⟩
    · have hz' : liftMap P z ∈ fib P n a := by
        rw [mem_fib h (by omega)] at hz ⊢
        exact hz
      have h1 : liftMap P z ∉ B ∪ H := fun h1 ↦ hzB (Finset.mem_filter.2 ⟨hz, h1⟩)
      rw [Finset.mem_union, not_or] at h1
      obtain ⟨β, hβ⟩ := hB _ hz' h1.1
      refine lift_branch h (by omega) hR hβ (fun t ht h0 ↦ h1.2 ?_) rfl
      exact Finset.mem_filter.2 ⟨hz', β, hβ, t, ht, h0⟩
    · have h1 : ((fib P (n + 1) a).filter fun z ↦ liftMap P z ∈ B ∪ H).card ≤
          q * (B ∪ H).card := by
        refine Finset.card_le_mul_card_image_of_maps_to (f := liftMap P)
          (fun z hz ↦ (Finset.mem_filter.1 hz).2) q fun w hw ↦ ?_
        have hwf : w ∈ fib P n a := by
          rcases Finset.mem_union.1 hw with h1 | h1
          exacts [hBf h1, Finset.filter_subset _ _ h1]
        have hwS : MvPolynomial.eval w S ≠ 0 :=
          hT.ne_iterate (j := 0) (by omega) (ha n) ((mem_fib h (by omega)).1 hwf)
        rw [← hq w hwS]
        refine Finset.card_le_card fun z hz ↦ ?_
        exact (mem_fib h (by omega)).2 (Finset.mem_filter.1 hz).2
      have h2 : (((fib P (n + 1) a).filter fun z ↦ liftMap P z ∈ B ∪ H).card : ℝ) ≤
          q * (B.card + H.card) := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_left q (Finset.card_union_le B H))
      refine h2.trans ?_
      calc (q : ℝ) * (B.card + H.card) ≤ q * (q ^ n * (R.totalDegree * (2 / d ^ l -
            2 / d ^ (max n l))) + q ^ n * (R.totalDegree * (2 / d ^ (max n l) -
              2 / d ^ (max (n + 1) l)))) := by gcongr
        _ = _ := by ring

/-- Outside a fraction `≤ K / d ^ n` of the fibre, branches stay within `≤ δ` on the half-disc. -/
private lemma small_count (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hρF : ∀ n, 1 ≤ n → ∀ z, ‖(liftMap P)^[n] z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (S : MvPolynomial (Fin (k + 1)) ℂ) (Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ)
      (q : ℕ), Tower P S Sg → CritVal P S →
      (∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) → ∀ (n : ℕ)
      (a v : Fin (k + 1) → ℂ), 1 ≤ n → MvPolynomial.eval a (Sg n) ≠ 0 →
      (∀ t ∈ ball (0 : ℂ) 1, ‖a + t • v‖ ≤ 2 * ρ) →
      ∃ B ⊆ fib P n a, B.card * d ^ n ≤ K * q ^ n ∧ ∀ z ∈ fib P n a, z ∉ B →
        ∀ β, IsBranch P n a v z β → ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖β t - z‖ ≤ δ := by
  classical
  obtain ⟨η, hη, himg⟩ := image_contains_ball hρ hδ
  obtain ⟨K, hK⟩ := exists_net ρ hη
  refine ⟨(k + 1) * K, fun S Sg q hT hS hq n a v hn ha hav ↦ ?_⟩
  have hnet := fun j : Fin (k + 1) ↦ hK ((fun z : Fin (k + 1) → ℂ ↦ z j) '' (fib P n a))
    ((fib P n a).finite_toSet.image _)
  choose W hWK hWb hWn using hnet
  set Bj : Fin (k + 1) → ℂ → Finset (Fin (k + 1) → ℂ) := fun j w ↦ (fib P n a).filter fun z ↦
    ∃ β, IsBranch P n a v z β ∧ ∃ τ ∈ ball (0 : ℂ) 1, β τ j = w with hBj
  have hBjc : ∀ j, ∀ w ∈ W j, (Bj j w).card * d ^ n ≤ 1 * q ^ n := by
    intro j w hw
    refine (count_le h (by omega) hT hS hq n (MvPolynomial.X j - MvPolynomial.C w) ha
      (fun z hz h0 ↦ ?_) v (Bj j w) (Finset.filter_subset _ _) fun z hz ↦ ?_).trans ?_
    · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0
      exact hWb j w hw ⟨z, hz, h0⟩
    · obtain ⟨β, hβ, τ, hτ, h0⟩ := (Finset.mem_filter.1 hz).2
      refine ⟨β, hβ, τ, hτ, ?_⟩
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, h0, sub_self]
    · gcongr
      refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
  refine ⟨Finset.univ.biUnion fun j ↦ (W j).biUnion fun w ↦ Bj j w, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_biUnion] at hz
    obtain ⟨j, -, w, -, hz⟩ := hz
    exact Finset.filter_subset _ _ hz
  · calc (Finset.univ.biUnion fun j ↦ (W j).biUnion fun w ↦ Bj j w).card * d ^ n
        ≤ (∑ j, ∑ w ∈ W j, (Bj j w).card) * d ^ n := by
          gcongr
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le)
      _ = ∑ j, ∑ w ∈ W j, (Bj j w).card * d ^ n := by simp only [Finset.sum_mul]
      _ ≤ ∑ j : Fin (k + 1), ∑ w ∈ W j, 1 * q ^ n :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun w hw ↦ hBjc j w hw
      _ ≤ ∑ j : Fin (k + 1), K * q ^ n := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, one_mul]
          exact Nat.mul_le_mul_right _ (hWK j)
      _ = (k + 1) * K * q ^ n := by simp [mul_assoc]
  · intro z hz hzB β hβ t ht
    rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro j
    by_contra hcon
    push Not at hcon
    have hβb : ∀ t ∈ ball (0 : ℂ) 1, ‖β t‖ ≤ ρ := fun t ht ↦
      hρF n hn _ (by rw [hβ.2.2 t ht]; exact hav t ht)
    have hjd : DifferentiableOn ℂ (fun t ↦ β t j) (ball 0 1) := differentiableOn_pi.1 hβ.1 j
    obtain ⟨t1, ht1, hsub⟩ := himg (fun t ↦ β t j) hjd
      (fun t ht ↦ (norm_le_pi_norm _ j).trans (hβb t ht)) ⟨t, ht, by simpa [hβ.2.1] using hcon⟩
    obtain ⟨w, hw, hwb⟩ := hWn j (β t1 j)
      (by simpa using (norm_le_pi_norm _ j).trans (hβb t1 ht1))
    obtain ⟨τ, hτ, hτw⟩ := hsub hwb
    refine hzB (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨w, hw, ?_⟩⟩)
    exact Finset.mem_filter.2 ⟨hz, β, hβ, τ, hτ, hτw⟩

end Good

section Remez

open Metric Real

private lemma jensen_one {p : ℂ → ℂ} (hp : Differentiable ℂ p) (h0 : p 0 ≠ 0) {M κ : ℝ}
    {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (hΘs : Θ ⊆ Set.Ioc 0 (2 * π))
    (hκ : ENNReal.ofReal (κ * (2 * π)) ≤ volume Θ)
    (hA : ∀ θ ∈ Θ, ‖p (circleMap 0 1 θ)‖ ≤ 1) (hM : ∀ θ, ‖p (circleMap 0 1 θ)‖ ≤ M)
    (hM1 : 1 ≤ M) : log ‖p 0‖ ≤ (1 - κ) * log M := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hlM : 0 ≤ log M := log_nonneg hM1
  have han : AnalyticOnNhd ℂ p (closedBall 0 |1|) := fun z _ ↦ hp.analyticAt z
  have h1 : log ‖p 0‖ ≤ circleAverage (fun z ↦ log ‖p z‖) 0 1 := by
    rw [han.circleAverage_log_norm h0]
    have : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor p (closedBall 0 |1|) u : ℝ) *
        log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |1|
      · refine mul_nonneg ?_ ?_
        · have := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han) u
          exact_mod_cast this
        · rw [one_mul, zero_sub, norm_neg, log_inv, neg_nonneg]
          exact log_nonpos (norm_nonneg _) (by simpa using hu)
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
    linarith
  have hint : IntervalIntegrable (fun θ ↦ log ‖p (circleMap 0 1 θ)‖) volume 0 (2 * π) := by
    have : CircleIntegrable (fun z ↦ log ‖p z‖) 0 1 :=
      MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hp.analyticAt z).meromorphicAt
    exact this
  have hvol : volume Θ ≠ ⊤ :=
    ((measure_mono hΘs).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  have h2 : ∫ θ in (0 : ℝ)..(2 * π), log ‖p (circleMap 0 1 θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * π), (log M - Θ.indicator (fun _ ↦ log M) θ) := by
    refine intervalIntegral.integral_mono_on hpi.le hint ?_ fun θ _ ↦ ?_
    · refine intervalIntegrable_const.sub ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
      exact (integrable_const _).indicator hΘ
    · by_cases hθ : θ ∈ Θ
      · rw [Set.indicator_of_mem hθ, sub_self]
        exact log_nonpos (norm_nonneg _) (hA θ hθ)
      · rw [Set.indicator_of_notMem hθ, sub_zero]
        rcases eq_or_ne ‖p (circleMap 0 1 θ)‖ 0 with h | h
        · rw [h, log_zero]; exact hlM
        · exact log_le_log (lt_of_le_of_ne (norm_nonneg _) h.symm) (hM θ)
  have h3 : ∫ θ in (0 : ℝ)..(2 * π), (log M - Θ.indicator (fun _ ↦ log M) θ) =
      2 * π * log M - (volume Θ).toReal * log M := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_of_le hpi.le, setIntegral_indicator hΘ, setIntegral_const,
      Set.inter_eq_self_of_subset_right hΘs]
    · simp [Measure.real]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
      exact (integrable_const _).indicator hΘ
  have h4 : κ * (2 * π) ≤ (volume Θ).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hvol]; exact hκ
  refine h1.trans ?_
  rw [circleAverage, smul_eq_mul, inv_mul_le_iff₀ hpi]
  refine h2.trans ?_
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h4 hlM]

/-- Two constants inequality on the unit circle. -/
private lemma jensen_two {p : ℂ → ℂ} (hp : Differentiable ℂ p) (h0 : p 0 ≠ 0) {A M κ : ℝ}
    {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (hΘs : Θ ⊆ Set.Ioc 0 (2 * π))
    (hκ : ENNReal.ofReal (κ * (2 * π)) ≤ volume Θ) (hA0 : 0 < A)
    (hA : ∀ θ ∈ Θ, ‖p (circleMap 0 1 θ)‖ ≤ A) (hM : ∀ θ, ‖p (circleMap 0 1 θ)‖ ≤ M)
    (hAM : A ≤ M) : log ‖p 0‖ ≤ κ * log A + (1 - κ) * log M := by
  have hAc : ‖((A⁻¹ : ℝ) : ℂ)‖ = A⁻¹ := by
    rw [Complex.norm_real, norm_of_nonneg (inv_nonneg.2 hA0.le)]
  have hne : ((A⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hAc]; positivity
  have h1 := jensen_one (p := fun z ↦ ((A⁻¹ : ℝ) : ℂ) * p z) (M := A⁻¹ * M) (κ := κ)
    (hp.const_mul _) (mul_ne_zero hne h0) hΘ hΘs hκ
    (fun θ hθ ↦ by
      rw [norm_mul, hAc, inv_mul_le_iff₀ hA0, mul_one]; exact hA θ hθ)
    (fun θ ↦ by
      rw [norm_mul, hAc]
      exact mul_le_mul_of_nonneg_left (hM θ) (inv_nonneg.2 hA0.le))
    (by rw [← div_eq_inv_mul, one_le_div hA0]; exact hAM)
  have hM0 : 0 < M := hA0.trans_le hAM
  rw [norm_mul, hAc, log_mul (by positivity) (norm_ne_zero_iff.2 h0),
    log_mul (by positivity) hM0.ne', log_inv] at h1
  linarith

private lemma measurePreserving_rot {N : ℕ} (x0 : Fin N → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun y : Fin N → ℂ ↦ x0 + u • y) volume volume := by
  have h1 : MeasurePreserving (fun z : ℂ ↦ u * z) volume volume := by
    have := (rotation ⟨u, by simpa [Submonoid.unitSphere] using hu⟩).measurePreserving
    convert this using 1
    rfl
  have h2 : MeasurePreserving (fun y : Fin N → ℂ ↦ u • y) volume volume :=
    volume_preserving_pi (f := fun _ : Fin N ↦ fun z : ℂ ↦ u * z) fun _ ↦ h1
  exact (measurePreserving_add_left volume x0).comp h2

/-- A set of positive proportion meets some circle about `x0` in positive proportion. -/
private lemma exists_good_circle {N : ℕ} {x0 : Fin N → ℂ} {ρ κ : ℝ} (hρ : 0 < ρ)
    (hx0 : ‖x0‖ ≤ ρ) {E : Set (Fin N → ℂ)} (hE : MeasurableSet E)
    (hEs : E ⊆ closedBall 0 (2 * ρ))
    (hκ : ENNReal.ofReal κ * volume (closedBall (0 : Fin N → ℂ) (3 * ρ)) ≤ volume E) :
    ∃ y ∈ closedBall (0 : Fin N → ℂ) (3 * ρ), ENNReal.ofReal (κ * (2 * π)) ≤
      volume {θ | θ ∈ Set.Ioc 0 (2 * π) ∧ x0 + circleMap 0 1 θ • y ∈ E} := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set B := closedBall (0 : Fin N → ℂ) (3 * ρ) with hB
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB0 : volume B ≠ 0 := (measure_closedBall_pos volume _ (by positivity)).ne'
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hmeas : Measurable fun q : (Fin N → ℂ) × ℝ ↦ x0 + circleMap 0 1 q.2 • q.1 := by
    have : Continuous fun q : (Fin N → ℂ) × ℝ ↦ x0 + circleMap 0 1 q.2 • q.1 := by
      have := continuous_circleMap 0 1
      fun_prop
    exact this.measurable
  have hE2 : MeasurableSet {q : (Fin N → ℂ) × ℝ | x0 + circleMap 0 1 q.2 • q.1 ∈ E} := hmeas hE
  set f : (Fin N → ℂ) → ENNReal := fun y ↦
    volume {θ | θ ∈ Set.Ioc 0 (2 * π) ∧ x0 + circleMap 0 1 θ • y ∈ E} with hf
  set g : (Fin N → ℂ) → ℝ → ENNReal := fun y θ ↦
    E.indicator 1 (x0 + circleMap 0 1 θ • y) with hg
  have hgm : Measurable (Function.uncurry g) :=
    (measurable_one.indicator hE).comp hmeas
  have hfg : ∀ y, f y = ∫⁻ θ in Set.Ioc 0 (2 * π), g y θ := by
    intro y
    have hm : MeasurableSet {θ | x0 + circleMap 0 1 θ • y ∈ E} :=
      (hmeas.comp (measurable_const.prodMk measurable_id)) hE
    have h1 : (fun θ ↦ g y θ) = {θ | x0 + circleMap 0 1 θ • y ∈ E}.indicator 1 := by
      funext θ
      rfl
    rw [h1, lintegral_indicator_one hm, Measure.restrict_apply hm]
    refine congrArg volume (Set.ext fun θ ↦ ?_)
    simp [and_comm]
  have h2 : ∫⁻ y in B, f y = ENNReal.ofReal (2 * π) * volume E := by
    simp only [hfg]
    rw [lintegral_lintegral_swap hgm.aemeasurable]
    have h3 : ∀ θ : ℝ, ∫⁻ y in B, g y θ = volume E := by
      intro θ
      have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
      have hmp := measurePreserving_rot x0 hu
      have h4 : (fun y ↦ g y θ) =
          Set.indicator ((fun y : Fin N → ℂ ↦ x0 + circleMap 0 1 θ • y) ⁻¹' E) 1 := by
        funext y
        rfl
      rw [h4, lintegral_indicator_one (hmp.measurable hE), Measure.restrict_apply
        (hmp.measurable hE), Set.inter_eq_self_of_subset_left, hmp.measure_preimage
        hE.nullMeasurableSet]
      intro y hy
      have h5 : ‖x0 + circleMap 0 1 θ • y‖ ≤ 2 * ρ := by simpa using hEs hy
      have h6 : ‖y‖ = ‖(x0 + circleMap 0 1 θ • y) - x0‖ := by
        rw [add_sub_cancel_left, norm_smul, hu, one_mul]
      rw [hB, mem_closedBall_zero_iff, h6]
      linarith [norm_sub_le (x0 + circleMap 0 1 θ • y) x0]
    simp only [h3]
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hEt : volume E ≠ ⊤ := ((measure_mono hEs).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨y, hy, hy2⟩ := exists_setLAverage_le (μ := volume) (s := B) (f := f) hB0
    hBm.nullMeasurableSet (by rw [h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt)
  refine ⟨y, hy, le_trans ?_ hy2⟩
  rw [setLAverage_eq, h2, ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBt),
    mul_comm κ, ENNReal.ofReal_mul hpi.le, mul_assoc]
  gcongr

/-- Remez-type inequality for functions that are holomorphic along the lines through `x0`. -/
private lemma remez {N : ℕ} {x0 : Fin N → ℂ} {ρ κ A M c : ℝ} (hρ : 0 < ρ)
    (hx0 : ‖x0‖ ≤ ρ) {E : Set (Fin N → ℂ)} (hE : MeasurableSet E)
    (hEs : E ⊆ closedBall 0 (2 * ρ))
    (hκ : ENNReal.ofReal κ * volume (closedBall (0 : Fin N → ℂ) (3 * ρ)) ≤ volume E)
    (hA0 : 0 < A) (hAM : A ≤ M)
    (hline : ∀ y ∈ closedBall (0 : Fin N → ℂ) (3 * ρ), ∃ p : ℂ → ℂ, Differentiable ℂ p ∧
      p 0 ≠ 0 ∧ log ‖p 0‖ = c ∧ (∀ θ, ‖p (circleMap 0 1 θ)‖ ≤ M) ∧
      ∀ θ, x0 + circleMap 0 1 θ • y ∈ E → ‖p (circleMap 0 1 θ)‖ ≤ A) :
    c ≤ κ * log A + (1 - κ) * log M := by
  obtain ⟨y, hy, hyκ⟩ := exists_good_circle hρ hx0 hE hEs hκ
  obtain ⟨p, hp, hp0, hpc, hpM, hpA⟩ := hline y hy
  rw [← hpc]
  refine jensen_two (Θ := {θ | θ ∈ Set.Ioc 0 (2 * π) ∧ x0 + circleMap 0 1 θ • y ∈ E})
    hp hp0 ?_ (fun θ hθ ↦ hθ.1) hyκ hA0 (fun θ hθ ↦ hpA θ hθ.2) hpM hAM
  have hm : Measurable fun θ : ℝ ↦ x0 + circleMap 0 1 θ • y := by
    have : Continuous fun θ : ℝ ↦ x0 + circleMap 0 1 θ • y := by
      have := continuous_circleMap 0 1
      fun_prop
    exact this.measurable
  exact measurableSet_Ioc.inter (hm hE)

end Remez

section Germ

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma analyticAt_iterate (n : ℕ) (x : Fin (k + 1) → ℂ) :
    AnalyticAt ℂ (liftMap P)^[n] x := by
  have h1 : ∀ x, AnalyticAt ℂ (liftMap P) x := fun x ↦
    AnalyticAt.pi fun i ↦ AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) (P i) x trivial
  induction n generalizing x with
  | zero => exact analyticAt_id
  | succ n ih => exact (ih (liftMap P x)).comp (h1 x)

/-- The germ of the inverse of an iterate, and the bounds on its homogeneous parts that follow
from the existence of a nearly constant branch over a disc. -/
private lemma exists_germ {n : ℕ} {a z : Fin (k + 1) → ℂ} (hz : (liftMap P)^[n] z = a)
    (hreg : ∃ f' : (Fin (k + 1) → ℂ) ≃L[ℂ] Fin (k + 1) → ℂ,
      HasStrictFDerivAt (liftMap P)^[n] (f' : (Fin (k + 1) → ℂ) →L[ℂ] Fin (k + 1) → ℂ) z) :
    ∃ p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ),
      (∃ g, HasFPowerSeriesAt g p a ∧ g a = z ∧ ∀ᶠ y in 𝓝 a, (liftMap P)^[n] (g y) = y) ∧
      ∀ v β δ, IsBranch P n a v z β → (∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖β t - z‖ ≤ δ) →
        ∀ m, 1 ≤ m → ‖p m fun _ ↦ v‖ ≤ δ * 2 ^ m := by
  obtain ⟨f', hf'⟩ := hreg
  set e := hf'.toOpenPartialHomeomorph _ with he
  have hzs : z ∈ e.source := hf'.mem_toOpenPartialHomeomorph_source
  have hez : e z = a := hz
  have hsym : AnalyticAt ℂ e.symm a := by
    rw [← hez]
    exact e.analyticAt_symm' hzs (analyticAt_iterate n z) hf'.hasFDerivAt.fderiv
  have hat : a ∈ e.target := by rw [← hez]; exact e.map_source hzs
  obtain ⟨p, hp⟩ := hsym
  refine ⟨p, ⟨e.symm, hp, by rw [← hez]; exact e.left_inv hzs, ?_⟩, ?_⟩
  · filter_upwards [e.open_target.mem_nhds hat] with y hy
    exact e.right_inv hy
  intro v β δ hβ hβδ m hm
  set u : ℂ →L[ℂ] Fin (k + 1) → ℂ := ContinuousLinearMap.toSpanSingleton ℂ v with hu
  have hut : ∀ t, u t = t • v := fun t ↦ ContinuousLinearMap.toSpanSingleton_apply ℂ v t
  have h1 : HasFPowerSeriesAt (fun y ↦ e.symm (y - -a)) p (u 0) := by
    have := hp.comp_sub (-a)
    rw [add_neg_cancel] at this
    rwa [map_zero]
  have h2 := h1.compContinuousLinearMap
  have hnb : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have h3 : ((fun y ↦ e.symm (y - -a)) ∘ u) =ᶠ[𝓝 0] β := by
    have hsrc : e.source ∈ 𝓝 (β 0) := by
      rw [hβ.2.1]; exact e.open_source.mem_nhds hzs
    filter_upwards [(hβ.1.differentiableAt hnb).continuousAt.eventually hsrc, hnb] with t e1 e2
    have e3 : u t - -a = e (β t) := by
      have : e (β t) = a + t • v := hβ.2.2 t e2
      rw [this, hut, sub_neg_eq_add]
      exact add_comm _ _
    rw [Function.comp_apply, e3]
    exact e.left_inv e1
  have h4 := (h2.congr h3).sub (hasFPowerSeriesAt_const (c := z) (e := (0 : ℂ)) (𝕜 := ℂ))
  obtain ⟨r, hr⟩ := h4
  have h5 := hr.factorial_smul (y := 1) m
  have h6 : (p.compContinuousLinearMap u - constFormalMultilinearSeries ℂ ℂ z) m (fun _ ↦ 1) =
      p m fun _ ↦ v := by
    change p.compContinuousLinearMap u m (fun _ ↦ 1) -
      constFormalMultilinearSeries ℂ ℂ z m (fun _ ↦ 1) = _
    have h0 : constFormalMultilinearSeries ℂ ℂ z m (fun _ ↦ 1) = 0 := by
      rw [constFormalMultilinearSeries_apply_of_ne_zero (by omega)]
      rfl
    rw [h0, sub_zero, FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    funext i
    rw [Function.comp_apply, hut, one_smul]
  rw [h6, ← iteratedDeriv_eq_iteratedFDeriv] at h5
  have h7 : ‖iteratedDeriv m (β - fun _ ↦ z) 0‖ ≤ m.factorial * δ / (1 / 2) ^ m := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num) ?_
      fun t ht ↦ hβδ t (sphere_subset_closedBall ht)
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by norm_num)]
    exact (hβ.1.sub (differentiableOn_const z)).mono (closedBall_subset_ball (by norm_num))
  rw [← h5, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast] at h7
  have h8 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h9 : (m.factorial : ℝ) * δ / (1 / 2) ^ m = m.factorial * (δ * 2 ^ m) := by
    rw [one_div, inv_pow, div_inv_eq_mul, mul_assoc]
  rw [h9] at h7
  exact le_of_mul_le_mul_left h7 h8

private lemma diag_smul (p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ))
    (m : ℕ) (c : ℂ) (x : Fin (k + 1) → ℂ) : p m (fun _ ↦ c • x) = c ^ m • p m fun _ ↦ x := by
  have := (p m).map_smul_univ (fun _ ↦ c) fun _ ↦ x
  simpa using this

private lemma differentiable_diag
    (p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ)) (m : ℕ) :
    Differentiable ℂ fun x : Fin (k + 1) → ℂ ↦ p m fun _ ↦ x :=
  ((p m).contDiff (n := 1)).differentiable (by simp) |>.comp
    (differentiable_pi.2 fun _ ↦ differentiable_id)

/-- Homogeneous parts that are small on half of a ball are small on a smaller ball. -/
private lemma hom_bound (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ r δ : ℝ, 0 < r → 0 < δ →
    ∀ (p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ))
      (E : Set (Fin (k + 1) → ℂ)), MeasurableSet E → E ⊆ closedBall 0 r →
      volume (closedBall (0 : Fin (k + 1) → ℂ) r) ≤ 2 * volume E → ∀ m,
      (∀ v ∈ E, ‖p m fun _ ↦ v‖ ≤ δ * 2 ^ m) → ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ r / 2 →
      ‖p m fun _ ↦ x‖ ≤ δ * C ^ m := by
  set M := Module.finrank ℝ (Fin (k + 1) → ℂ) with hM
  set κ : ℝ := 1 / 2 * ((3 / 2 : ℝ) ^ M)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have : ((3 / 2 : ℝ) ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.exp (Real.log 4 / κ), ?_, fun r δ hr hδ p E hE hEr hEv m hEm x hx ↦ ?_⟩
  · have : 1 ≤ Real.exp (Real.log 4 / κ) := Real.one_le_exp (by positivity)
    linarith
  set C := 2 * Real.exp (Real.log 4 / κ) with hC
  have hC2 : 2 ≤ C := by
    have : 1 ≤ Real.exp (Real.log 4 / κ) := Real.one_le_exp (by positivity)
    linarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hfd : Differentiable ℂ fun x : Fin (k + 1) → ℂ ↦ p m (fun _ ↦ x) j :=
    differentiable_pi.1 (differentiable_diag p m) j
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_closedBall (0 : Fin (k + 1) → ℂ) (r / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by positivity)⟩ hfd.continuous.norm.continuousOn
  refine (hmax (by simpa using hx)).trans ?_
  rw [mem_closedBall_zero_iff] at hx0
  set μ := ‖p m (fun _ ↦ x0) j‖ with hμ
  change μ ≤ _
  have hbig : ∀ y : Fin (k + 1) → ℂ, ‖y‖ ≤ 2 * r → ‖p m (fun _ ↦ y) j‖ ≤ 4 ^ m * μ := by
    intro y hy
    have h1 : y = (4 : ℂ) • ((4 : ℂ)⁻¹ • y) := by rw [smul_smul]; norm_num
    have h2 : ‖(4 : ℂ)⁻¹ • y‖ ≤ r / 2 := by
      rw [norm_smul, norm_inv]; norm_num; linarith
    have h3 : p m (fun _ ↦ y) = (4 : ℂ) ^ m • p m fun _ ↦ (4 : ℂ)⁻¹ • y := by
      rw [← diag_smul, ← h1]
    rw [h3, Pi.smul_apply, norm_smul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    gcongr
    exact hmax (by simpa using h2)
  have hpow : (2 : ℝ) ^ m ≤ C ^ m := pow_le_pow_left₀ (by norm_num) hC2 m
  rcases eq_or_ne μ 0 with h0 | h0
  · rw [h0]; positivity
  have hμ0 : 0 < μ := lt_of_le_of_ne (norm_nonneg _) h0.symm
  rcases lt_or_ge (4 ^ m * μ) (δ * 2 ^ m) with hlt | hge
  · have : μ ≤ 4 ^ m * μ := le_mul_of_one_le_left hμ0.le (one_le_pow₀ (by norm_num))
    exact (this.trans hlt.le).trans (by gcongr)
  have hvol : ENNReal.ofReal κ * volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * (r / 2))) ≤
      volume E := by
    have h1 : (3 * (r / 2) : ℝ) = 3 / 2 * r := by ring
    rw [h1, Measure.addHaar_closedBall_mul volume _ (by norm_num) hr.le, ← mul_assoc,
      ← ENNReal.ofReal_mul hκ0.le]
    have h2 : κ * (3 / 2 : ℝ) ^ Module.finrank ℝ (Fin (k + 1) → ℂ) = 1 / 2 := by
      rw [hκ, ← hM, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [h2]
    calc ENNReal.ofReal (1 / 2) * volume (closedBall (0 : Fin (k + 1) → ℂ) r)
        ≤ ENNReal.ofReal (1 / 2) * (2 * volume E) := by gcongr
      _ = volume E := by
          rw [← mul_assoc, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hrem := remez (x0 := x0) (ρ := r / 2) (κ := κ) (A := δ * 2 ^ m) (M := 4 ^ m * μ)
    (c := Real.log μ) (by positivity) hx0 hE (by rwa [mul_div_cancel₀ r two_ne_zero]) hvol
    (by positivity) hge fun y hy ↦ by
      rw [mem_closedBall_zero_iff] at hy
      refine ⟨fun t ↦ p m (fun _ ↦ x0 + t • y) j, ?_, ?_, ?_, fun θ ↦ hbig _ ?_, fun θ hθ ↦
        (norm_le_pi_norm _ j).trans (hEm _ hθ)⟩
      · have : Differentiable ℂ fun t : ℂ ↦ x0 + t • y := by fun_prop
        exact hfd.comp this
      · simpa [hμ] using h0
      · simp [hμ]
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        simp only [norm_circleMap_zero, abs_one, one_mul]
        linarith
  rw [Real.log_mul (by positivity) h0, Real.log_pow] at hrem
  have h1 : Real.log μ ≤ Real.log (δ * 2 ^ m) + m * (Real.log 4 / κ) := by
    have h2 : κ * Real.log μ ≤ κ * (Real.log (δ * 2 ^ m) + m * (Real.log 4 / κ)) := by
      have h3 : κ * (m * (Real.log 4 / κ)) = m * Real.log 4 := by field_simp
      rw [mul_add, h3]
      have h4 : 0 ≤ κ * (m * Real.log 4) := by positivity
      linarith
    exact le_of_mul_le_mul_left h2 hκ0
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_log hμ0, Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul] at h2
  rwa [hC, mul_pow, ← mul_assoc]

/-- A local right-inverse germ `g` with `g a = z` and rapidly decreasing homogeneous parts yields
a holomorphic right inverse `G` on `ball a s` mapping into `closedBall z δ`. -/
private lemma extend_germ {n : ℕ} {a z : Fin (k + 1) → ℂ} {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ)}
    {g : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ} (hp : HasFPowerSeriesAt g p a) (hga : g a = z)
    (hg : ∀ᶠ y in 𝓝 a, (liftMap P)^[n] (g y) = y)
    (hb : ∀ m, 1 ≤ m → ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ 2 * s →
      ‖p m fun _ ↦ x‖ ≤ δ * (1 / 4) ^ m) :
    ∃ G : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ, DifferentiableOn ℂ G (ball a s) ∧
      Set.MapsTo G (ball a s) (closedBall z δ) ∧ ∀ y ∈ ball a s, (liftMap P)^[n] (G y) = y := by
  have hp0 : ∀ x : Fin (k + 1) → ℂ, p 0 (fun _ ↦ x) = z := fun x ↦ by
    rw [hp.coeff_zero, hga]
  have hgeo : Summable fun m : ℕ ↦ (1 / 4 : ℝ) ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum1 : ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ 2 * s →
      Summable fun m ↦ p (m + 1) fun _ ↦ x := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ δ * (1 / 4) ^ (m + 1)) ?_ fun m ↦
      hb (m + 1) (by omega) x hx
    exact ((summable_nat_add_iff 1).2 hgeo).mul_left δ
  have hsum : ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ 2 * s → Summable fun m ↦ p m fun _ ↦ x :=
    fun x hx ↦ (summable_nat_add_iff 1).1 (hsum1 x hx)
  set G0 : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ := fun x ↦ ∑' m, p m fun _ ↦ x with hG0
  have hG0d : ∀ x ∈ ball (0 : Fin (k + 1) → ℂ) s, DifferentiableAt ℂ G0 x := by
    intro x hx
    refine (hasFDerivAt_tsum_of_isPreconnected (u := fun m : ℕ ↦ 2 * δ * (1 / 4) ^ m / s)
      (f := fun m (x : Fin (k + 1) → ℂ) ↦ p m fun _ ↦ x)
      (f' := fun m x ↦ fderiv ℂ (fun x : Fin (k + 1) → ℂ ↦ p m fun _ ↦ x) x)
      ((hgeo.mul_left _).div_const s) isOpen_ball
      (convex_ball (0 : Fin (k + 1) → ℂ) s).isPreconnected
      (fun m x _ ↦ (differentiable_diag p m x).hasFDerivAt) (fun m x hx ↦ ?_)
      (mem_ball_self hs) (hsum 0 (by simpa using by positivity)) hx).differentiableAt
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball (differentiable_diag p m).differentiableOn
      (fun y hy ↦ ?_) hs
    rw [mem_ball_zero_iff] at hx
    have hy2 : ‖y‖ ≤ 2 * s := by
      rw [mem_ball, dist_eq_norm] at hy
      linarith [norm_sub_norm_le y x]
    rw [mem_closedBall, dist_eq_norm]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hp0, hp0, sub_self, norm_zero]; positivity
    · have e1 := hb m hm y hy2
      have e2 := hb m hm x (by linarith)
      linarith [norm_sub_le (p m fun _ ↦ y) (p m fun _ ↦ x)]
  have hG0b : ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ 2 * s → ‖G0 x - z‖ ≤ δ := by
    intro x hx
    have h1 : G0 x - z = ∑' m, p (m + 1) fun _ ↦ x := by
      rw [hG0]
      simp only
      rw [(hsum x hx).tsum_eq_zero_add, hp0, add_sub_cancel_left]
    rw [h1]
    have h2 : HasSum (fun m : ℕ ↦ δ * (1 / 4) * (1 / 4 : ℝ) ^ m) (δ * (1 / 4) * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (tsum_of_norm_bounded h2 fun m ↦ ?_).trans ?_
    · refine (hb (m + 1) (by omega) x hx).trans (le_of_eq ?_)
      rw [pow_succ]; ring
    · norm_num; linarith
  have hnear : ∀ᶠ x in 𝓝 (0 : Fin (k + 1) → ℂ), (liftMap P)^[n] (G0 x) = a + x := by
    obtain ⟨r, hr⟩ := hp
    have h1 : ∀ᶠ x in 𝓝 (0 : Fin (k + 1) → ℂ), x ∈ Metric.eball (0 : Fin (k + 1) → ℂ) r :=
      Metric.eball_mem_nhds _ hr.r_pos
    have h2 : ∀ᶠ x in 𝓝 (0 : Fin (k + 1) → ℂ), (liftMap P)^[n] (g (a + x)) = a + x := by
      have h3 : Filter.Tendsto (fun x : Fin (k + 1) → ℂ ↦ a + x) (𝓝 0) (𝓝 a) := by
        have : Continuous fun x : Fin (k + 1) → ℂ ↦ a + x := by fun_prop
        simpa using this.tendsto 0
      exact h3.eventually hg
    filter_upwards [h1, h2] with x h3 h4
    rw [hG0]
    simp only
    rw [(hr.hasSum h3).tsum_eq, h4]
  have hinv : ∀ x : Fin (k + 1) → ℂ, ‖x‖ < s → (liftMap P)^[n] (G0 x) = a + x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact hnear.self_of_nhds
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hU : ∀ t ∈ ball (0 : ℂ) (s / ‖x‖), t • x ∈ ball (0 : Fin (k + 1) → ℂ) s := by
      intro t ht
      rw [mem_ball_zero_iff] at ht ⊢
      rw [norm_smul]
      rwa [lt_div_iff₀ hxn] at ht
    have hld : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ ↦ t • x) t := fun t ↦ by fun_prop
    have h1 : DifferentiableOn ℂ (fun t : ℂ ↦ (liftMap P)^[n] (G0 (t • x)))
        (ball 0 (s / ‖x‖)) := by
      intro t ht
      have h2 : DifferentiableAt ℂ (fun t : ℂ ↦ G0 (t • x)) t :=
        DifferentiableAt.comp (g := G0) t (hG0d _ (hU t ht)) (hld t)
      exact (DifferentiableAt.comp (g := (liftMap P)^[n]) t
        ((analyticAt_iterate n _).differentiableAt) h2).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun t : ℂ ↦ a + t • x) (ball 0 (s / ‖x‖)) := by fun_prop
    have h3 : (fun t : ℂ ↦ (liftMap P)^[n] (G0 (t • x))) =ᶠ[𝓝 0] fun t ↦ a + t • x := by
      have h4 : Filter.Tendsto (fun t : ℂ ↦ t • x) (𝓝 0) (𝓝 0) := by
        have : Continuous fun t : ℂ ↦ t • x := by fun_prop
        simpa using this.tendsto 0
      exact h4.eventually hnear
    have h4 := (h1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (h2.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self (by positivity)) h3
    have h5 := h4 (x := 1) (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hxn]; linarith)
    simpa using h5
  have hsub : ∀ y ∈ ball a s, ‖y - a‖ < s := fun y hy ↦ by rwa [mem_ball, dist_eq_norm] at hy
  refine ⟨fun y ↦ G0 (y - a), fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (DifferentiableAt.comp (g := G0) y (hG0d _ (by simpa using hsub y hy))
      (differentiableAt_id.sub_const a)).differentiableWithinAt
  · rw [mem_closedBall, dist_eq_norm]
    exact hG0b _ (by linarith [hsub y hy])
  · rw [hinv _ (hsub y hy), add_sub_cancel]

end Germ

section Average

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- If `ball a r` avoids `{S = 0}` with `‖y‖ ≤ 2 * ρ` and `a` avoids every `{Sg m = 0}`, then for
all large `n` (given `δ > 0`), all but `≤ q^n / 4` points `z ∈ fib P n a` admit a holomorphic
right inverse on `ball a (r / C)` mapping into `closedBall z δ`. -/
private lemma good_ball (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hρF : ∀ n, 1 ≤ n → ∀ z, ‖(liftMap P)^[n] z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ)
    {R S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hR : CritVal P R) (hT : Tower P S Sg) (hS : CritVal P S) {l : ℕ}
    (hRS : ∀ j ≤ l, ∀ y z, MvPolynomial.eval y S ≠ 0 → (liftMap P)^[j] z = y →
      MvPolynomial.eval z R ≠ 0) (hl : (R.totalDegree : ℝ) * (2 / d ^ l) ≤ 1 / 16) {q : ℕ}
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ n0, 1 ≤ n0 ∧ ∀ n, n0 ≤ n → ∀ (a : Fin (k + 1) → ℂ) (r : ℝ),
      0 < r → (∀ n, MvPolynomial.eval a (Sg n) ≠ 0) →
      (∀ y ∈ ball a r, MvPolynomial.eval y S ≠ 0 ∧ ‖y‖ ≤ 2 * ρ) →
      ∃ B ⊆ fib P n a, (B.card : ℝ) ≤ q ^ n / 4 ∧ ∀ z ∈ fib P n a, z ∉ B →
        ∃ G : (Fin (k + 1) → ℂ) → Fin (k + 1) → ℂ, DifferentiableOn ℂ G (ball a (r / C)) ∧
          Set.MapsTo G (ball a (r / C)) (closedBall z δ) ∧
          ∀ y ∈ ball a (r / C), (liftMap P)^[n] (G y) = y := by
  classical
  have hdp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC1, hC⟩ := hom_bound k
  refine ⟨16 * C, by linarith, fun δ hδ ↦ ?_⟩
  obtain ⟨K, hK⟩ := small_count h hd hρ hρF hδ
  obtain ⟨n1, hn1⟩ : ∃ n1 : ℕ, (16 * K : ℝ) ≤ 2 ^ n1 := by
    obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (16 * K : ℝ) (one_lt_two (α := ℝ))
    exact ⟨n1, hn1.le⟩
  refine ⟨n1 + 1, by omega, fun n hn a r hr ha hball ↦ ?_⟩
  have hmem : ∀ v ∈ closedBall (0 : Fin (k + 1) → ℂ) r, ∀ t ∈ ball (0 : ℂ) 1,
      a + t • v ∈ ball a r := by
    intro v hv t ht
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_ball_zero_iff] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg v]
  have hgerm : ∀ z ∈ fib P n a, ∃ p : FormalMultilinearSeries ℂ (Fin (k + 1) → ℂ)
      (Fin (k + 1) → ℂ),
      (∃ g, HasFPowerSeriesAt g p a ∧ g a = z ∧ ∀ᶠ y in 𝓝 a, (liftMap P)^[n] (g y) = y) ∧
      ∀ v β δ, IsBranch P n a v z β → (∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖β t - z‖ ≤ δ) →
        ∀ m, 1 ≤ m → ‖p m fun _ ↦ v‖ ≤ δ * 2 ^ m := by
    intro z hz
    have hz' := (mem_fib h (by omega)).1 hz
    exact exists_germ hz' (hT.regular hS (ha n) hz')
  choose! p hpg hpb using hgerm
  set Ball := closedBall (0 : Fin (k + 1) → ℂ) r with hBall
  set E : (Fin (k + 1) → ℂ) → Set (Fin (k + 1) → ℂ) := fun z ↦
    Ball ∩ {v | ∀ m, 1 ≤ m → ‖p z m fun _ ↦ v‖ ≤ δ * 2 ^ m} with hE
  have hBm : MeasurableSet Ball := isClosed_closedBall.measurableSet
  have hEm : ∀ z, MeasurableSet (E z) := by
    intro z
    refine (isClosed_closedBall.inter ?_).measurableSet
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (differentiable_diag (p z) m).continuous.norm continuous_const
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hdn : (2 : ℝ) ^ n1 ≤ d ^ n := calc
    (2 : ℝ) ^ n1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ d ^ n := pow_le_pow_left₀ (by norm_num) hdp n
  -- for every direction the exceptional set is small
  have hdir : ∀ v ∈ Ball, (((fib P n a).filter fun z ↦ v ∉ E z).card : ℝ) ≤ q ^ n / 8 := by
    intro v hv
    obtain ⟨B1, hB1f, hB1, hB1c⟩ := bad_count h hd hR hT hS hRS hq ha (v := v)
      (fun t ht ↦ (hball _ (hmem v hv t ht)).1) n
    obtain ⟨B2, hB2f, hB2c, hB2⟩ := hK S Sg q hT hS hq n a v (by omega) (ha n)
      fun t ht ↦ (hball _ (hmem v hv t ht)).2
    have h1 : ((fib P n a).filter fun z ↦ v ∉ E z) ⊆ B1 ∪ B2 := by
      intro z hz
      obtain ⟨hz, hzE⟩ := Finset.mem_filter.1 hz
      by_contra hcon
      rw [Finset.mem_union, not_or] at hcon
      obtain ⟨β, hβ⟩ := hB1 z hz hcon.1
      exact hzE ⟨hv, hpb z hz v β δ hβ (hB2 z hz hcon.2 β hβ)⟩
    have h2 : (B1.card : ℝ) ≤ q ^ n * (1 / 16) := by
      refine hB1c.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hl) (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ 2 / d ^ (max n l) := by positivity
      linarith
    have h3 : (B2.card : ℝ) ≤ q ^ n * (1 / 16) := by
      have h4 : (B2.card : ℝ) * d ^ n ≤ K * q ^ n := by exact_mod_cast hB2c
      have h5 : (0 : ℝ) < d ^ n := by positivity
      have h6 : (16 * K : ℝ) ≤ d ^ n := hn1.trans hdn
      refine le_of_mul_le_mul_right (h4.trans ?_) h5
      nlinarith [pow_nonneg hq0 n]
    have h7 : (((fib P n a).filter fun z ↦ v ∉ E z).card : ℝ) ≤ B1.card + B2.card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith
  set B := (fib P n a).filter fun z ↦ 2 * volume (E z) < volume Ball with hB
  have hV0 : volume Ball ≠ 0 := (measure_closedBall_pos volume _ hr).ne'
  have hVt : volume Ball ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨B, Finset.filter_subset _ _, ?_, fun z hz hzB ↦ ?_⟩
  · -- average over all directions
    have h1 : ∀ z ∈ B, volume Ball ≤ 2 * volume (Ball \ E z) := by
      intro z hz
      have h2 := (Finset.mem_filter.1 hz).2
      have h3 : volume Ball = volume (E z) + volume (Ball \ E z) := by
        rw [← measure_inter_add_sdiff Ball (hEm z),
          Set.inter_eq_self_of_subset_right (Set.inter_subset_left : E z ⊆ Ball)]
      have hEt : volume (E z) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt
        measure_closedBall_lt_top).ne
      have h4 : volume (E z) ≤ volume (Ball \ E z) := by
        rw [h3, two_mul] at h2
        exact ((ENNReal.add_lt_add_iff_left hEt).1 h2).le
      rw [h3, two_mul]
      gcongr
    have h5 : ∑ z ∈ fib P n a, volume (Ball \ E z) ≤
        ENNReal.ofReal (q ^ n / 8) * volume Ball := by
      calc ∑ z ∈ fib P n a, volume (Ball \ E z)
          = ∑ z ∈ fib P n a, ∫⁻ v in Ball, (E z)ᶜ.indicator 1 v := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [lintegral_indicator_one (hEm z).compl, Measure.restrict_apply (hEm z).compl,
              Set.inter_comm]
            rfl
        _ = ∫⁻ v in Ball, ∑ z ∈ fib P n a, (E z)ᶜ.indicator 1 v :=
            (lintegral_finsetSum _ fun z _ ↦ measurable_one.indicator (hEm z).compl).symm
        _ ≤ ∫⁻ _ in Ball, ENNReal.ofReal (q ^ n / 8) := by
            refine setLIntegral_mono measurable_const fun v hv ↦ ?_
            have h6 : ∑ z ∈ fib P n a, (E z)ᶜ.indicator (1 : (Fin (k + 1) → ℂ) → ENNReal) v =
                (((fib P n a).filter fun z ↦ v ∉ E z).card : ENNReal) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hvz : v ∈ E z <;> simp [hvz]
            rw [h6, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (hdir v hv)
        _ = _ := by rw [setLIntegral_const]
    have h7 : (B.card : ENNReal) * volume Ball ≤
        ENNReal.ofReal (q ^ n / 4) * volume Ball := by
      calc (B.card : ENNReal) * volume Ball = ∑ z ∈ B, volume Ball := by simp
        _ ≤ ∑ z ∈ B, 2 * volume (Ball \ E z) := Finset.sum_le_sum h1
        _ = 2 * ∑ z ∈ B, volume (Ball \ E z) := by rw [Finset.mul_sum]
        _ ≤ 2 * ∑ z ∈ fib P n a, volume (Ball \ E z) := by
            gcongr
            exact Finset.filter_subset _ _
        _ ≤ 2 * (ENNReal.ofReal (q ^ n / 8) * volume Ball) := by gcongr
        _ = _ := by
            rw [← mul_assoc, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2
            ring
    rw [ENNReal.mul_le_mul_iff_left hV0 hVt, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
    exact h7
  · have hEz : volume Ball ≤ 2 * volume (E z) := by
      by_contra hcon
      exact hzB (Finset.mem_filter.2 ⟨hz, not_le.1 hcon⟩)
    obtain ⟨g, hg1, hg2, hg3⟩ := hpg z hz
    have hs : 0 < r / (16 * C) := by positivity
    refine extend_germ hs hδ hg1 hg2 hg3 fun m hm x hx ↦ ?_
    have hc0 : ((4 * C : ℝ) : ℂ) ≠ 0 := by
      have : (4 * C : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have hcn : ‖((4 * C : ℝ) : ℂ)‖ = 4 * C := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : x = ((4 * C : ℝ) : ℂ)⁻¹ • (((4 * C : ℝ) : ℂ) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h2 : ‖((4 * C : ℝ) : ℂ) • x‖ ≤ r / 2 := by
      rw [norm_smul, hcn]
      calc 4 * C * ‖x‖ ≤ 4 * C * (2 * (r / (16 * C))) := by gcongr
        _ = r / 2 := by field_simp; norm_num
    have h3 := hC r δ hr hδ (p z) (E z) (hEm z) Set.inter_subset_left hEz m
      (fun v hv ↦ hv.2 m hm) _ h2
    rw [h1, diag_smul, norm_smul, norm_pow, norm_inv, hcn]
    calc (4 * C)⁻¹ ^ m * ‖p z m fun _ ↦ ((4 * C : ℝ) : ℂ) • x‖
        ≤ (4 * C)⁻¹ ^ m * (δ * C ^ m) := by gcongr
      _ = δ * (1 / 4) ^ m := by
          rw [mul_left_comm, ← mul_pow]
          congr 2
          field_simp

end Average

section Potential

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- Normalized sum `(∑ z ∈ fib P n y, log ‖eval z S‖) / q^n` (each summand has `log 0 = 0`). -/
private noncomputable def pot (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (S : MvPolynomial (Fin (k + 1)) ℂ) (q n : ℕ) (y : Fin (k + 1) → ℂ) : ℝ :=
  (∑ z ∈ fib P n y, Real.log ‖MvPolynomial.eval z S‖) / q ^ n

/-- The zero set of a nonzero polynomial is a null set. -/
private lemma volume_zero_set {Q : MvPolynomial (Fin (k + 1)) ℂ} (hQ : Q ≠ 0) :
    volume {y : Fin (k + 1) → ℂ | MvPolynomial.eval y Q = 0} = 0 := by
  obtain ⟨x0, hx0⟩ : ∃ x0, MvPolynomial.eval x0 Q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (MvPolynomial.funext fun z ↦ by rw [hcon z, map_zero])
  have hcl : IsClosed {y : Fin (k + 1) → ℂ | MvPolynomial.eval y Q = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval Q) continuous_const
  have hR : ∀ R : ℕ, volume ({y : Fin (k + 1) → ℂ | MvPolynomial.eval y Q = 0} ∩
      closedBall 0 (2 * (‖x0‖ + R + 1))) = 0 := by
    intro R
    set ρ : ℝ := ‖x0‖ + R + 1 with hρ
    have hρ0 : 0 < ρ := by positivity
    set E := {y : Fin (k + 1) → ℂ | MvPolynomial.eval y Q = 0} ∩ closedBall 0 (2 * ρ) with hE
    by_contra hne
    have hEm : MeasurableSet E := (hcl.inter isClosed_closedBall).measurableSet
    have hEt : volume E ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt
      measure_closedBall_lt_top).ne
    have hB0 : volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)) ≠ 0 :=
      (measure_closedBall_pos volume _ (by positivity)).ne'
    have hBt : volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    set κ := (volume E / volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ))).toReal with hκ
    have hdt : volume E / volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)) ≠ ⊤ :=
      ENNReal.div_ne_top hEt hB0
    have hκ0 : 0 < κ := ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hne, hBt⟩) hdt
    obtain ⟨y, -, hy⟩ := exists_good_circle (x0 := x0) (κ := κ) hρ0
      (by rw [hρ]; linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) hEm Set.inter_subset_right (by
        rw [hκ, ENNReal.ofReal_toReal hdt, ENNReal.div_mul_cancel hB0 hBt])
    have hfin : {θ | θ ∈ Set.Ioc 0 (2 * Real.pi) ∧ x0 + circleMap 0 1 θ • y ∈ E}.Finite := by
      refine Set.Finite.of_finite_image (f := circleMap 0 1)
        ((line_finite hx0 y).subset ?_) ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        exact hθ.2.1
      · intro θ1 h1 θ2 h2 h12
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        have h3 := injOn_circleMap_of_abs_sub_le (a := 0) (b := 2 * Real.pi) (c := 0) (R := 1)
          one_ne_zero (by rw [zero_sub, abs_neg, abs_of_pos hpi])
        rw [Set.uIoc_of_le hpi.le] at h3
        exact h3 h1.1 h2.1 h12
    rw [hfin.measure_zero] at hy
    have : 0 < ENNReal.ofReal (κ * (2 * Real.pi)) := ENNReal.ofReal_pos.2 (by positivity)
    exact absurd hy (not_le.2 this)
  refine measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null hR)
  obtain ⟨R, hR⟩ := exists_nat_ge ‖y‖
  refine Set.mem_iUnion.2 ⟨R, hy, ?_⟩
  rw [mem_closedBall_zero_iff]
  linarith [norm_nonneg x0]

/-- Every nonempty open set contains a point outside countably many zero sets. -/
private lemma exists_generic {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ} (hne : ∀ n, Sg n ≠ 0)
    {U : Set (Fin (k + 1) → ℂ)} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ a ∈ U, ∀ n, MvPolynomial.eval a (Sg n) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : U ⊆ ⋃ n, {y : Fin (k + 1) → ℂ | MvPolynomial.eval y (Sg n) = 0} := fun a ha ↦
    Set.mem_iUnion.2 (hcon a ha)
  exact (hU.measure_pos volume hUn).ne'
    (measure_mono_null h1 (measure_iUnion_null fun n ↦ volume_zero_set (hne n)))

/-- Along any line `x0 + t • y` with `Sg n x0 ≠ 0`, there is an entire `p` satisfying
`log ‖p t‖ = q^n * pot P S q n (x0 + t • y)` wherever `Sg n (x0 + t • y) ≠ 0`. -/
private lemma pot_line (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ)
    {x0 : Fin (k + 1) → ℂ} (hx0 : MvPolynomial.eval x0 (Sg n) ≠ 0) (y : Fin (k + 1) → ℂ) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ t : ℂ, MvPolynomial.eval (x0 + t • y) (Sg n) ≠ 0 →
      p t ≠ 0 ∧ Real.log ‖p t‖ = q ^ n * pot P S q n (x0 + t • y) := by
  obtain ⟨p, hp, hpf⟩ := exists_line_ext h hd hT hS hq n S hx0 y ∅ (fun _ _ ↦ 0) (fun _ ↦ 0)
    (by simp) (by simp) (by simp)
  refine ⟨p, hp, fun t ht ↦ ?_⟩
  have h1 := hpf t ht (by simp)
  rw [Finset.prod_empty, mul_one] at h1
  have hne : ∀ z ∈ fib P n (x0 + t • y), MvPolynomial.eval z S ≠ 0 := fun z hz ↦
    hT.ne_iterate (j := 0) (by omega) ht ((mem_fib h hd).1 hz)
  have hqn : (q : ℝ) ^ n ≠ 0 := by positivity
  refine ⟨by rw [h1]; exact Finset.prod_ne_zero_iff.2 hne, ?_⟩
  rw [h1, norm_prod, Real.log_prod fun z hz ↦ norm_ne_zero_iff.2 (hne z hz), pot,
    mul_div_cancel₀ _ hqn]

private lemma pot_continuousAt (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) (q n : ℕ)
    {y : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0) :
    ContinuousAt (pot P S q n) y := by
  have hne : ∀ y, MvPolynomial.eval y (Sg n) ≠ 0 → ∀ z ∈ fib P n y,
      MvPolynomial.eval z S ≠ 0 := fun y hy z hz ↦
    hT.ne_iterate (j := 0) (by omega) hy ((mem_fib h hd).1 hz)
  have h1 := (prod_differentiableAt h hd hT hS n S hy).continuousAt.norm.log
    (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 (hne y hy)))
  refine (h1.div_const ((q : ℝ) ^ n)).congr ?_
  filter_upwards [(isOpen_ne (Sg n)).mem_nhds hy] with y' hy'
  rw [norm_prod, Real.log_prod fun z hz ↦ norm_ne_zero_iff.2 (hne y' hy' z hz), pot]

private lemma pot_smul (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {s : ℕ} (hs : S.IsHomogeneous s)
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ)
    {y : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    pot P S q n (c • y) = pot P S q n y + s * (Real.log ‖c‖ / d ^ n) := by
  classical
  have hdn : 0 < d ^ n := pow_pos (by omega) n
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hdn
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hdn.ne'] at hb
    exact hc hb.symm
  have h1 : fib P n (c • y) = (fib P n y).image fun z ↦ b • z := by
    ext z
    rw [mem_fib h hd, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨b⁻¹ • z, (mem_fib h hd).2 ?_, by rw [smul_smul, mul_inv_cancel₀ hb0, one_smul]⟩
      rw [iterate_smul h, hz, inv_pow, hb, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro ⟨w, hw, rfl⟩
      rw [iterate_smul h, (mem_fib h hd).1 hw, hb]
  have hne : ∀ z ∈ fib P n y, MvPolynomial.eval z S ≠ 0 := fun z hz ↦
    hT.ne_iterate (j := 0) (by omega) hy ((mem_fib h hd).1 hz)
  have h2 : Real.log ‖c‖ = d ^ n * Real.log ‖b‖ := by
    rw [← hb, norm_pow, Real.log_pow]; push_cast; ring
  have h3 : ∑ z ∈ fib P n (c • y), Real.log ‖MvPolynomial.eval z S‖ =
      q ^ n * (s * Real.log ‖b‖) + ∑ z ∈ fib P n y, Real.log ‖MvPolynomial.eval z S‖ := by
    rw [h1, Finset.sum_image fun z _ w _ hzw ↦ smul_right_injective _ hb0 hzw]
    have h4 : ∀ z ∈ fib P n y, Real.log ‖MvPolynomial.eval (b • z) S‖ =
        s * Real.log ‖b‖ + Real.log ‖MvPolynomial.eval z S‖ := by
      intro z hz
      rw [hs.eval_smul b z, norm_mul, norm_pow, Real.log_mul
        (pow_ne_zero _ (norm_ne_zero_iff.2 hb0)) (norm_ne_zero_iff.2 (hne z hz)), Real.log_pow]
    rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, Finset.sum_const,
      hT.card_fib h hd hq n hy, nsmul_eq_mul]
    push_cast
    ring
  have hqn : (q : ℝ) ^ n ≠ 0 := by positivity
  have hdr : (d : ℝ) ^ n ≠ 0 := by exact_mod_cast hdn.ne'
  rw [pot, pot, h3, h2, add_div, mul_div_cancel_left₀ _ hqn, mul_div_cancel_left₀ _ hdr, add_comm]

/-- Supremum of `pot P S q n` over `{y | eval y (Sg n) ≠ 0 ∧ ‖y‖ ≤ 2 * ρ}`. -/
private noncomputable def potSup (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (S : MvPolynomial (Fin (k + 1)) ℂ) (Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ) (q : ℕ) (ρ : ℝ)
    (n : ℕ) : ℝ :=
  sSup (pot P S q n '' {y | MvPolynomial.eval y (Sg n) ≠ 0 ∧ ‖y‖ ≤ 2 * ρ})

private lemma pot_upper (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ) (ρ : ℝ) :
    ∃ L : ℝ, ∀ y, MvPolynomial.eval y (Sg n) ≠ 0 → ‖y‖ ≤ 2 * ρ → pot P S q n y ≤ L := by
  obtain ⟨B, hB⟩ := fib_bound h hd n (2 * ρ)
  obtain ⟨C, hC, hCQ⟩ := eval_bound S B
  refine ⟨Real.log C, fun y hy hyρ ↦ ?_⟩
  have hqn : (0 : ℝ) < q ^ n := by positivity
  rw [pot, div_le_iff₀ hqn]
  calc ∑ z ∈ fib P n y, Real.log ‖MvPolynomial.eval z S‖ ≤ ∑ z ∈ fib P n y, Real.log C := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        exact Real.log_le_log (norm_pos_iff.2 (hT.ne_iterate (j := 0) (by omega) hy
          ((mem_fib h hd).1 hz))) (hCQ z (hB y hyρ z hz))
    _ = Real.log C * q ^ n := by
        rw [Finset.sum_const, hT.card_fib h hd hq n hy, nsmul_eq_mul]; push_cast; ring

private lemma le_potSup (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ) (ρ : ℝ)
    {y : Fin (k + 1) → ℂ} (hy : MvPolynomial.eval y (Sg n) ≠ 0) (hyρ : ‖y‖ ≤ 2 * ρ) :
    pot P S q n y ≤ potSup P S Sg q ρ n := by
  obtain ⟨L, hL⟩ := pot_upper h hd hT hq1 hq n ρ
  refine le_csSup ⟨L, ?_⟩ ⟨y, ⟨hy, hyρ⟩, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hL y hy.1 hy.2

/-- The potential cannot be much smaller than its supremum on an open set of definite volume. -/
private lemma potSup_le (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {s : ℕ} (hs : S.IsHomogeneous s)
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) (n : ℕ) {ρ κ T : ℝ}
    (hρ : 0 < ρ) (hκ0 : 0 < κ) {E : Set (Fin (k + 1) → ℂ)} (hE : IsOpen E)
    (hEs : E ⊆ closedBall 0 (2 * ρ))
    (hκ : ENNReal.ofReal κ * volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)) ≤ volume E)
    (hET : ∀ y ∈ E, MvPolynomial.eval y (Sg n) ≠ 0 → pot P S q n y ≤ T) :
    potSup P S Sg q ρ n ≤ T + 4 * s / (κ * d ^ n) := by
  have hdr : (0 : ℝ) < d ^ n := by positivity
  have hqn : (0 : ℝ) < q ^ n := by positivity
  set U := potSup P S Sg q ρ n with hU
  have hUy : ∀ y, MvPolynomial.eval y (Sg n) ≠ 0 → ‖y‖ ≤ 2 * ρ → pot P S q n y ≤ U :=
    fun y hy hyρ ↦ le_potSup h hd hT hq1 hq n ρ hy hyρ
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hrhs : 0 ≤ 4 * s / (κ * d ^ n) := by positivity
  rcases le_total U T with hUT | hUT
  · linarith
  have hl4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hUs : ∀ y, MvPolynomial.eval y (Sg n) ≠ 0 → ‖y‖ ≤ 8 * ρ →
      pot P S q n y ≤ U + s * (Real.log 4 / d ^ n) := by
    intro y hy hyρ
    obtain ⟨sn, hsn⟩ := hT.hom n
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have h1 : y = (4 : ℂ) • ((4 : ℂ)⁻¹ • y) := by rw [smul_smul]; norm_num
    have h2 : MvPolynomial.eval ((4 : ℂ)⁻¹ • y) (Sg n) ≠ 0 := by
      intro h0
      have := cone_of_hom hsn _ h0 4
      rw [← h1] at this
      exact hy this
    have h3 := pot_smul h hd hs hT hq1 hq n h2 h4
    rw [← h1, show ‖(4 : ℂ)‖ = 4 by norm_num] at h3
    rw [h3]
    gcongr
    refine hUy _ h2 ?_
    rw [norm_smul, norm_inv, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith
  have hne : (pot P S q n '' {y | MvPolynomial.eval y (Sg n) ≠ 0 ∧ ‖y‖ ≤ 2 * ρ}).Nonempty := by
    obtain ⟨a, ha, hag⟩ := exists_generic hT.ne isOpen_ball
      (⟨0, mem_ball_self (by positivity)⟩ : (ball (0 : Fin (k + 1) → ℂ) (2 * ρ)).Nonempty)
    exact ⟨_, a, ⟨hag n, (mem_ball_zero_iff.1 ha).le⟩, rfl⟩
  have hkey : ∀ ε > 0, κ * (U - T) ≤ ε + 4 * s / d ^ n := by
    intro ε hε
    obtain ⟨_, ⟨y1, ⟨hy1, hy1ρ⟩, rfl⟩, hy1U⟩ := exists_lt_of_lt_csSup hne (sub_lt_self U hε)
    obtain ⟨sn, hsn⟩ := hT.hom n
    have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    set x0 := (2 : ℂ)⁻¹ • y1 with hx0
    have hx0g : MvPolynomial.eval x0 (Sg n) ≠ 0 := by
      intro h0
      have := cone_of_hom hsn _ h0 2
      rw [hx0, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at this
      exact hy1 this
    have hx0ρ : ‖x0‖ ≤ ρ := by
      rw [hx0, norm_smul, norm_inv, Complex.norm_ofNat]; linarith
    have hx0p : pot P S q n x0 = pot P S q n y1 - s * (Real.log 2 / d ^ n) := by
      rw [hx0, pot_smul h hd hs hT hq1 hq n hy1 h2, norm_inv, Complex.norm_ofNat, Real.log_inv]
      ring
    set M := U + s * (Real.log 4 / d ^ n) with hM
    have hMT : T ≤ M := by
      have : 0 ≤ s * (Real.log 4 / d ^ n) := by positivity
      linarith
    have hlim : ∀ (p : ℂ → ℂ) (y : Fin (k + 1) → ℂ), Differentiable ℂ p → ∀ (A : ℝ) (t : ℂ),
        (∀ᶠ u in 𝓝 t, MvPolynomial.eval (x0 + u • y) (Sg n) ≠ 0 → ‖p u‖ ≤ A) → ‖p t‖ ≤ A := by
      intro p y hp A t ht
      have hcl : IsClosed {t : ℂ | ‖p t‖ ≤ A} := isClosed_le hp.continuous.norm continuous_const
      refine hcl.mem_of_frequently_of_tendsto (b := 𝓝[≠] t) (f := id)
        (Filter.Eventually.frequently ?_) nhdsWithin_le_nhds
      have e2 : ∀ᶠ u in 𝓝 t,
          u ∉ {t : ℂ | MvPolynomial.eval (x0 + t • y) (Sg n) = 0} \ {t} :=
        ((line_finite hx0g y).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds ht, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
        with u h1 h2 h3
      exact h1 fun h4 ↦ h2 ⟨h4, h3⟩
    have hrem := remez (x0 := x0) (ρ := ρ) (κ := κ) (A := Real.exp (q ^ n * T))
      (M := Real.exp (q ^ n * M)) (c := q ^ n * pot P S q n x0) hρ hx0ρ hE.measurableSet hEs hκ
      (Real.exp_pos _) (Real.exp_le_exp.2 (by gcongr)) fun y hy ↦ by
        rw [mem_closedBall_zero_iff] at hy
        obtain ⟨p, hp, hpt⟩ := pot_line h hd hT hS hq1 hq n hx0g y
        have hp0 := hpt 0 (by simpa using hx0g)
        rw [zero_smul, add_zero] at hp0
        have hcont : Continuous fun u : ℂ ↦ x0 + u • y := by fun_prop
        refine ⟨p, hp, hp0.1, hp0.2, fun θ ↦ hlim p y hp _ _ ?_, fun θ hθ ↦ hlim p y hp _ _ ?_⟩
        · have h3 : ‖x0 + circleMap 0 1 θ • y‖ < 8 * ρ := by
            have h4 : ‖circleMap 0 1 θ‖ = 1 := by simp
            have h5 : ‖circleMap 0 1 θ • y‖ = ‖y‖ := by rw [norm_smul, h4, one_mul]
            linarith [norm_add_le x0 (circleMap 0 1 θ • y)]
          filter_upwards [hcont.norm.continuousAt.eventually (gt_mem_nhds h3)] with u hu hug
          obtain ⟨h5, h6⟩ := hpt u hug
          rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 h5), h6]
          gcongr
          exact hUs _ hug hu.le
        · filter_upwards [hcont.continuousAt.eventually (hE.mem_nhds hθ)] with u hu hug
          obtain ⟨h5, h6⟩ := hpt u hug
          rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 h5), h6]
          gcongr
          exact hET _ hu hug
    rw [Real.log_exp, Real.log_exp] at hrem
    have h3 : pot P S q n x0 ≤ κ * T + (1 - κ) * M := by
      refine le_of_mul_le_mul_left (hrem.trans (le_of_eq ?_)) hqn
      ring
    rw [hx0p] at h3
    have h4 : (1 - κ) * M ≤ (1 - κ) * U + s * (Real.log 4 / d ^ n) := by
      rw [hM, mul_add]
      have : 0 ≤ κ * (s * (Real.log 4 / d ^ n)) := by positivity
      linarith
    have h5 : s * (Real.log 2 / d ^ n) + s * (Real.log 4 / d ^ n) ≤ 4 * s / d ^ n := by
      rw [← mul_add, ← add_div, hl42, mul_div_assoc', mul_comm]
      gcongr
      linarith
    linarith
  have hfin : κ * (U - T) ≤ 4 * s / d ^ n := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [hkey ε hε]
  have h6 : U - T ≤ 4 * s / d ^ n / κ := by
    rw [le_div_iff₀ hκ0]; linarith
  have h7 : 4 * (s : ℝ) / d ^ n / κ = 4 * s / (κ * d ^ n) := by
    rw [div_div, mul_comm κ]
  linarith

end Potential

section Recursion

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

/-- The lift increases volumes in a bounded set by at most a constant factor. -/
private lemma exists_volume_bound (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) (R : ℝ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ E ⊆ closedBall (0 : Fin (k + 1) → ℂ) R, MeasurableSet E →
      volume (liftMap P '' E) ≤ ENNReal.ofReal Λ * volume E := by
  have hcd : ContDiff ℂ 1 (liftMap P) := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    exact (analyticAt_iterate (P := P) 1 x).contDiffAt
  have hcr : ContDiff ℝ 1 (liftMap P) := hcd.restrict_scalars ℝ
  have hcont : Continuous fun x ↦ (fderiv ℝ (liftMap P) x).det :=
    ContinuousLinearMap.continuous_det.comp (hcr.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin (k + 1) → ℂ) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun E hE hEm ↦ ?_⟩
  have h1 := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure _) hEm
    fun x _ ↦ ((hcr.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt
  refine h1.trans ?_
  calc ∫⁻ x in E, ENNReal.ofReal |(fderiv ℝ (liftMap P) x).det|
      ≤ ∫⁻ _ in E, ENNReal.ofReal (max C 1) :=
        setLIntegral_mono measurable_const fun x hx ↦
          ENNReal.ofReal_le_ofReal ((hC x (hE hx)).trans (le_max_left _ _))
    _ = _ := setLIntegral_const _ _

private lemma potSup_succ (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hρF : ∀ z, ‖liftMap P z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {s : ℕ} (hs : S.IsHomogeneous s)
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) :
    ∃ κ > 0, ∀ n, potSup P S Sg q ρ n - 4 * s / (κ * d ^ n) ≤ potSup P S Sg q ρ (n + 1) := by
  obtain ⟨Λ, hΛ1, hΛ⟩ := exists_volume_bound P (2 * ρ)
  have hΛ0 : 0 < Λ := by linarith
  set N := Module.finrank ℝ (Fin (k + 1) → ℂ) with hN
  set κ : ℝ := Λ⁻¹ * (2 / 3) ^ N with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, hκ0, fun n ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT1, hT2⟩ := exists_between hcon
  set E := {w : Fin (k + 1) → ℂ | ‖w‖ < 2 * ρ ∧ MvPolynomial.eval w (Sg n) ≠ 0 ∧
    pot P S q n w < T} with hE
  have hEo : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw1, hw2, hw3⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw1),
      (isOpen_ne (Sg n)).mem_nhds hw2,
      (pot_continuousAt h hd hT hS q n hw2).eventually (gt_mem_nhds hw3)] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEs : E ⊆ closedBall 0 (2 * ρ) := fun w hw ↦ mem_closedBall_zero_iff.2 hw.1.le
  have hcov : closedBall (0 : Fin (k + 1) → ℂ) (2 * ρ) ⊆
      liftMap P '' E ∪ {y | MvPolynomial.eval y (Sg (n + 1)) = 0} := by
    intro y hy
    by_cases hy0 : MvPolynomial.eval y (Sg (n + 1)) = 0
    · exact Or.inr hy0
    refine Or.inl ?_
    rw [mem_closedBall_zero_iff] at hy
    have h1 : pot P S q (n + 1) y < T :=
      (le_potSup h hd hT hq1 hq (n + 1) ρ hy0 hy).trans_lt hT1
    have hqn : (0 : ℝ) < q ^ n := by positivity
    have hq0 : (0 : ℝ) < q := by positivity
    obtain ⟨w, hw, hwT⟩ : ∃ w ∈ fib P 1 y, pot P S q n w < T := by
      by_contra hcon2
      push Not at hcon2
      have h2 : ∑ w ∈ fib P 1 y, T ≤ ∑ w ∈ fib P 1 y, pot P S q n w :=
        Finset.sum_le_sum hcon2
      rw [Finset.sum_const, hq y (hT.base _ y hy0), nsmul_eq_mul] at h2
      have h3 : pot P S q (n + 1) y = (∑ w ∈ fib P 1 y, pot P S q n w) / q := by
        simp only [pot]
        rw [sum_fib_succ h hd, ← Finset.sum_div, pow_succ, div_div]
      rw [h3, div_lt_iff₀ hq0] at h1
      linarith
    have hwy : liftMap P w = y := (mem_fib h hd).1 hw
    refine ⟨w, ⟨?_, hT.step n y hy0 w hwy, hwT⟩, hwy⟩
    have := hρF w (by rw [hwy]; exact hy)
    linarith
  have hvol : volume (closedBall (0 : Fin (k + 1) → ℂ) (2 * ρ)) ≤ ENNReal.ofReal Λ * volume E := by
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [volume_zero_set (hT.ne (n + 1)), add_zero]
    exact hΛ E hEs hEo.measurableSet
  have hκE : ENNReal.ofReal κ * volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)) ≤
      volume E := by
    have h1 : (2 * ρ : ℝ) = 2 / 3 * (3 * ρ) := by ring
    rw [h1, Measure.addHaar_closedBall_mul volume _ (by norm_num) (by positivity)] at hvol
    rw [hκ, ENNReal.ofReal_mul (by positivity), mul_assoc]
    calc ENNReal.ofReal Λ⁻¹ * (ENNReal.ofReal ((2 / 3) ^ N) *
          volume (closedBall (0 : Fin (k + 1) → ℂ) (3 * ρ)))
        ≤ ENNReal.ofReal Λ⁻¹ * (ENNReal.ofReal Λ * volume E) := by gcongr
      _ = volume E := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hΛ0.ne',
            ENNReal.ofReal_one, one_mul]
  have := potSup_le h hd hs hT hS hq1 hq n hρ hκ0 hEo hEs hκE fun y hy _ ↦ hy.2.2.le
  linarith

/-- For each `τ > 0` and large `n`, every `ball x τ` with `‖x‖ ≤ ρ` contains `a` off every
`{Sg m = 0}` with `-M0 ≤ pot P S q n a`. -/
private lemma exists_high_point (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) (hρF : ∀ z, ‖liftMap P z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {s : ℕ} (hs : S.IsHomogeneous s)
    {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) (hS : CritVal P S) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ τ > 0, ∃ n1, ∀ n, n1 ≤ n → ∀ x : Fin (k + 1) → ℂ, ‖x‖ ≤ ρ →
      ∃ a ∈ ball x τ, (∀ n, MvPolynomial.eval a (Sg n) ≠ 0) ∧ -M0 ≤ pot P S q n a := by
  have hdp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨κ, hκ0, hκ⟩ := potSup_succ h (by omega) hρ hρF hs hT hS hq1 hq
  set c : ℝ := 4 * s / κ with hc
  have hc0 : 0 ≤ c := by positivity
  set Φ := potSup P S Sg q ρ with hΦ
  have hlow : ∀ n, Φ 0 - c * (2 - 2 / d ^ n) ≤ Φ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hκ n
      have h2 : 4 * (s : ℝ) / (κ * d ^ n) = c * (1 / d ^ n) := by
        rw [hc]; field_simp
      rw [h2] at h1
      have h3 : (2 : ℝ) / d ^ (n + 1) ≤ 1 / d ^ n := by
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by linarith : (0 : ℝ) < d) n]
      have h4 : c * (2 - 2 / d ^ n) + c * (1 / d ^ n) ≤ c * (2 - 2 / d ^ (n + 1)) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have : (2 : ℝ) / d ^ n = 1 / d ^ n + 1 / d ^ n := by ring
        linarith
      linarith
  have hlow2 : ∀ n, Φ 0 - 2 * c ≤ Φ n := by
    intro n
    have h1 := hlow n
    have h2 : 0 ≤ c * (2 / d ^ n) := by positivity
    have h3 : c * (2 - 2 / d ^ n) = 2 * c - c * (2 / d ^ n) := by ring
    linarith
  set M0 : ℝ := max 0 (1 - (Φ 0 - 2 * c)) with hM0
  refine ⟨M0, le_max_left _ _, fun τ hτ ↦ ?_⟩
  set τ' := min τ ρ with hτ'
  have hτ'0 : 0 < τ' := lt_min hτ hρ
  set N := Module.finrank ℝ (Fin (k + 1) → ℂ) with hN
  set κ' : ℝ := (τ' / (3 * ρ)) ^ N with hκ'
  have hκ'0 : 0 < κ' := by positivity
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (8 * s / κ' : ℝ) (one_lt_two (α := ℝ))
  refine ⟨n1, fun n hn x hx ↦ ?_⟩
  have hdn : 8 * s / κ' < (d : ℝ) ^ n := calc
    8 * s / κ' < (2 : ℝ) ^ n1 := hn1
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ d ^ n := pow_le_pow_left₀ (by norm_num) hdp n
  have hsmall : 4 * s / (κ' * d ^ n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hκ'0] at hdn
    linarith
  obtain ⟨y, hyE, hyg, hyT⟩ : ∃ y ∈ ball x τ', MvPolynomial.eval y (Sg n) ≠ 0 ∧
      -M0 < pot P S q n y := by
    by_contra hcon
    push Not at hcon
    have h1 := potSup_le h (by omega) hs hT hS hq1 hq n hρ hκ'0
      (isOpen_ball (x := x) (ε := τ'))
      (fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_norm_le y x, min_le_right τ ρ]) (by
          have h2 : τ' = τ' / (3 * ρ) * (3 * ρ) := by field_simp
          have h5 := Measure.addHaar_ball_mul (volume : Measure (Fin (k + 1) → ℂ)) x
            (r := τ' / (3 * ρ)) (by positivity) (3 * ρ)
          rw [← h2] at h5
          refine le_of_eq ?_
          rw [Measure.addHaar_closedBall_eq_addHaar_ball]
          exact h5.symm) hcon
    have h3 := hlow2 n
    have h4 : 1 - (Φ 0 - 2 * c) ≤ M0 := le_max_right _ _
    linarith
  have hVo : IsOpen {y | y ∈ ball x τ' ∧ MvPolynomial.eval y (Sg n) ≠ 0 ∧
      -M0 < pot P S q n y} := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw1, hw2, hw3⟩
    filter_upwards [isOpen_ball.mem_nhds hw1, (isOpen_ne (Sg n)).mem_nhds hw2,
      (pot_continuousAt h (by omega) hT hS q n hw2).eventually (lt_mem_nhds hw3)] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨a, ha, hag⟩ := exists_generic hT.ne hVo ⟨y, hyE, hyg, hyT⟩
  exact ⟨a, ball_subset_ball (min_le_left _ _) ha.1, hag, ha.2.2.le⟩

end Recursion

section Assembly

open Metric

variable {k d : ℕ} {P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ}

private lemma jac_smul (h : IsHolomorphicSelfMapLift P d) (c : ℂ) (z : Fin (k + 1) → ℂ) :
    MvPolynomial.eval (c • z) (jacMat P).det =
      (c ^ (d - 1)) ^ (k + 1) * MvPolynomial.eval z (jacMat P).det := by
  rw [RingHom.map_det, RingHom.map_det]
  have h1 : (MvPolynomial.eval (c • z)).mapMatrix (jacMat P) =
      c ^ (d - 1) • (MvPolynomial.eval z).mapMatrix (jacMat P) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, jacMat,
      Matrix.of_apply, smul_eq_mul]
    exact ((h.1 i).pderiv (i := j)).eval_smul c z
  rw [h1, Matrix.det_smul, Fintype.card_fin]

/-- If the potential at `a` is not too small, half of the fibre lies where `S` is not small. -/
private lemma half_in (h : IsHolomorphicSelfMapLift P d) (hd : 1 ≤ d)
    {S : MvPolynomial (Fin (k + 1)) ℂ} {Sg : ℕ → MvPolynomial (Fin (k + 1)) ℂ}
    (hT : Tower P S Sg) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : ∀ y, MvPolynomial.eval y S ≠ 0 → (fib P 1 y).card = q) {n : ℕ} {L M0 : ℝ}
    (hL : 0 ≤ L) (hM0 : 0 ≤ M0) {a : Fin (k + 1) → ℂ} (ha : MvPolynomial.eval a (Sg n) ≠ 0)
    (hSL : ∀ z ∈ fib P n a, Real.log ‖MvPolynomial.eval z S‖ ≤ L)
    (hpot : -M0 ≤ pot P S q n a) :
    (((fib P n a).filter fun z ↦
      ¬Real.exp (-(2 * (L + M0) + 1)) ≤ ‖MvPolynomial.eval z S‖).card : ℝ) ≤ q ^ n / 2 := by
  classical
  set M' : ℝ := 2 * (L + M0) + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hqn : (0 : ℝ) < q ^ n := by positivity
  set B := (fib P n a).filter fun z ↦
    ¬Real.exp (-M') ≤ ‖MvPolynomial.eval z S‖ with hB
  have h1 : ∑ z ∈ fib P n a, Real.log ‖MvPolynomial.eval z S‖ ≤ L * q ^ n - M' * B.card := by
    calc ∑ z ∈ fib P n a, Real.log ‖MvPolynomial.eval z S‖
        ≤ ∑ z ∈ fib P n a, (L - if ¬Real.exp (-M') ≤ ‖MvPolynomial.eval z S‖ then M' else 0) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hne : 0 < ‖MvPolynomial.eval z S‖ :=
            norm_pos_iff.2 (hT.ne_iterate (j := 0) (by omega) ha ((mem_fib h hd).1 hz))
          by_cases h2 : Real.exp (-M') ≤ ‖MvPolynomial.eval z S‖
          · rw [ite_eq_right (not_not.2 h2), sub_zero]
            exact hSL z hz
          · rw [ite_eq_left h2]
            have : Real.log ‖MvPolynomial.eval z S‖ < -M' :=
              (Real.log_lt_iff_lt_exp hne).2 (not_le.1 h2)
            linarith
      _ = L * q ^ n - M' * B.card := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hT.card_fib h hd hq n ha, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
  rw [pot, le_div_iff₀ hqn] at hpot
  have h2 : M' * B.card ≤ M' * (q ^ n / 2) := by
    have h3 : M' * ((q : ℝ) ^ n / 2) = (L + M0) * q ^ n + q ^ n / 2 := by rw [hM']; ring
    rw [h3]
    linarith
  exact le_of_mul_le_mul_left h2 hM'0

private lemma hasRepellingPeriodicPoint (h : IsHolomorphicSelfMapLift P d) (hd : 2 ≤ d) :
    HasRepellingPeriodicPoint P d := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- the critical values
  obtain ⟨R, hR0, hRh, hRc⟩ := exists_push h hd1 (jacMat_det_ne_zero h hd1)
    fun z hz c ↦ by rw [jac_smul h, hz, mul_zero]
  have hR : CritVal P R := hRc
  obtain ⟨Rg, hRg⟩ := exists_tower h hd1 hR0 hRh
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (R.totalDegree : ℝ) * (2 / d ^ l) ≤ 1 / 16 := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (32 * R.totalDegree : ℝ) (one_lt_two (α := ℝ))
    refine ⟨l, ?_⟩
    have h1 : (2 : ℝ) ^ l ≤ d ^ l := pow_le_pow_left₀ (by norm_num) hdp l
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  set S := Rg l with hS
  have hSc : CritVal P S := by
    intro z hz
    by_contra hcon
    exact hRg.base l _ hcon (hR z hz)
  have hRS : ∀ j ≤ l, ∀ y z, MvPolynomial.eval y S ≠ 0 → (liftMap P)^[j] z = y →
      MvPolynomial.eval z R ≠ 0 := by
    intro j hj y z hy hz
    refine hRg.base (l - j) z (hRg.descend (l - j) j ?_ hz)
    rwa [Nat.sub_add_cancel hj]
  obtain ⟨s, hs⟩ := hRg.hom l
  obtain ⟨Sg, hT⟩ := exists_tower h hd1 (hRg.ne l) ⟨s, hs⟩
  obtain ⟨q, hq1, hq⟩ := exists_card h hd1 (hRg.ne l) hSc
  obtain ⟨ρ, hρ1, hρF1⟩ := exists_radius h hd
  have hρ : 0 < ρ := by linarith
  have hρF : ∀ n, 1 ≤ n → ∀ z, ‖(liftMap P)^[n] z‖ ≤ 2 * ρ → ‖z‖ ≤ ρ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hρF1
    | succ n hn ih =>
      intro z hz
      refine hρF1 z ?_
      linarith [ih (liftMap P z) hz]
  have hS0 : MvPolynomial.eval 0 S = 0 := by
    have h1 : liftMap P 0 = 0 := by
      have := lift_smul h 0 0
      rwa [zero_smul, zero_pow (by omega), zero_smul] at this
    have h2 := hSc 0 (by
      have := jac_smul h 0 0
      rwa [zero_smul, zero_pow (by omega), zero_pow (by omega), zero_mul] at this)
    rwa [h1] at h2
  obtain ⟨C, hC1, hC⟩ := good_ball h hd hρ hρF hR hT hSc hRS hl hq
  obtain ⟨M0, hM0, hhigh⟩ := exists_high_point h hd hρ hρF1 hs hT hSc hq1 hq
  obtain ⟨CL, hCL1, hCL⟩ := eval_bound S ρ
  have hL : 0 ≤ Real.log CL := Real.log_nonneg hCL1
  set K := closedBall (0 : Fin (k + 1) → ℂ) ρ ∩
    {z | Real.exp (-(2 * (Real.log CL + M0) + 1)) ≤ ‖MvPolynomial.eval z S‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (MvPolynomial.continuous_eval S).norm)
  have hhalf : ∀ n, 1 ≤ n → ∀ a, (∀ n, MvPolynomial.eval a (Sg n) ≠ 0) → ‖a‖ ≤ 2 * ρ →
      -M0 ≤ pot P S q n a →
      (((fib P n a).filter fun z ↦ z ∉ K).card : ℝ) ≤ q ^ n / 2 := by
    intro n hn a ha haρ hpot
    have hfρ : ∀ z ∈ fib P n a, ‖z‖ ≤ ρ := fun z hz ↦
      hρF n hn z (by rw [(mem_fib h hd1).1 hz]; exact haρ)
    refine le_trans ?_ (half_in h hd1 hT hq1 hq hL hM0 (ha n) (fun z hz ↦ ?_) hpot)
    · refine Nat.cast_le.2 (Finset.card_le_card fun z hz ↦ ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      refine Finset.mem_filter.2 ⟨h1, fun h3 ↦ h2 ⟨?_, h3⟩⟩
      exact mem_closedBall_zero_iff.2 (hfρ z h1)
    · exact Real.log_le_log (norm_pos_iff.2 (hT.ne_iterate (j := 0) (by omega) (ha n)
        ((mem_fib h hd1).1 hz))) (hCL z (hfρ z hz))
  have hpick : ∀ n, 1 ≤ n → ∀ a, (∀ n, MvPolynomial.eval a (Sg n) ≠ 0) → ‖a‖ ≤ 2 * ρ →
      -M0 ≤ pot P S q n a → ∀ B ⊆ fib P n a, (B.card : ℝ) ≤ q ^ n / 4 →
      ∃ z ∈ fib P n a, z ∈ K ∧ z ∉ B := by
    intro n hn a ha haρ hpot B hBf hB
    by_contra hcon
    push Not at hcon
    have h1 : fib P n a ⊆ ((fib P n a).filter fun z ↦ z ∉ K) ∪ B := by
      intro z hz
      by_cases hzK : z ∈ K
      · exact Finset.mem_union_right _ (hcon z hz hzK)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, hzK⟩)
    have h2 : ((fib P n a).card : ℝ) ≤ ((fib P n a).filter fun z ↦ z ∉ K).card + B.card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [hT.card_fib h hd1 hq n (ha n)] at h2
    push_cast at h2
    have h3 : (0 : ℝ) < q ^ n := by positivity
    linarith [hhalf n hn a ha haρ hpot]
  have hKn : K.Nonempty := by
    obtain ⟨n1, hn1⟩ := hhigh ρ hρ
    obtain ⟨a, ha, hag, hpot⟩ := hn1 (n1 + 1) (by omega) 0 (by simpa using hρ.le)
    rw [mem_ball_zero_iff] at ha
    obtain ⟨z, -, hz, -⟩ := hpick (n1 + 1) (by omega) a hag (by linarith) hpot ∅ (by simp)
      (by simp only [Finset.card_empty, Nat.cast_zero]; positivity)
    exact ⟨z, hz⟩
  have hKS : K ⊆ {y | MvPolynomial.eval y S ≠ 0} := by
    intro z hz h0
    have h1 := hz.2
    rw [Set.mem_ofPred_eq, h0, norm_zero] at h1
    exact absurd h1 (not_le.2 (Real.exp_pos _))
  obtain ⟨r0, hr0, hr0K⟩ := hKc.exists_thickening_subset_open (isOpen_ne S) hKS
  set r := min r0 ρ / 2 with hr
  have hr' : 0 < r := by positivity
  have hrr0 : 2 * r ≤ r0 := by rw [hr]; linarith [min_le_left r0 ρ]
  have hrρ : 2 * r ≤ ρ := by rw [hr]; linarith [min_le_right r0 ρ]
  have hball : ∀ x ∈ K, ∀ a ∈ ball x r, ∀ y ∈ ball a r,
      MvPolynomial.eval y S ≠ 0 ∧ ‖y‖ ≤ 2 * ρ := by
    intro x hx a ha y hy
    rw [mem_ball] at ha hy
    have h1 : dist y x < 2 * r := by linarith [dist_triangle y a x]
    refine ⟨hr0K (mem_thickening_iff.2 ⟨x, hx, by linarith⟩), ?_⟩
    have h2 : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.1 hx.1
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le y x]
  set σ := r / C with hσ
  have hσ0 : 0 < σ := by positivity
  have hσr : σ ≤ r := div_le_self hr'.le hC1
  obtain ⟨n0, hn01, hn0⟩ := hC (σ / 16) (by positivity)
  obtain ⟨n1, hn1⟩ := hhigh (σ / 16) (by positivity)
  set n := max n0 n1 with hn
  have hn1' : 1 ≤ n := hn01.trans (le_max_left _ _)
  have hcent : ∀ x ∈ K, ∃ a ∈ ball x (σ / 16), (∀ n, MvPolynomial.eval a (Sg n) ≠ 0) ∧
      -M0 ≤ pot P S q n a := fun x hx ↦
    hn1 n (le_max_right _ _) x (mem_closedBall_zero_iff.1 hx.1)
  choose! a ha hag hapot using hcent
  have har : ∀ x ∈ K, a x ∈ ball x r := fun x hx ↦
    ball_subset_ball (by linarith) (ha x hx)
  obtain ⟨t, htK, ht⟩ := hKc.elim_nhds_subcover (fun x ↦ ball (a x) (σ / 8)) fun x hx ↦ by
    refine isOpen_ball.mem_nhds ?_
    have := ha x hx
    rw [mem_ball, dist_comm] at this
    rw [mem_ball]
    linarith
  have htn : Nonempty t := by
    obtain ⟨z, hz⟩ := hKn
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (ht hz)
    exact ⟨⟨x, hx⟩⟩
  refine repelling_of_chain h (fun i : t ↦ a i) hσ0 (fun i h0 ↦ ?_) fun i ↦ ?_
  · exact (hball i (htK i i.2) _ (har i (htK i i.2)) 0 (ball_subset_ball hσr h0)).1 hS0
  · have hi := htK i i.2
    have hbi := hball i hi _ (har i hi)
    obtain ⟨B, hBf, hBc, hB⟩ := hn0 n (le_max_left _ _) (a i) r hr' (hag i hi) hbi
    obtain ⟨z, hz, hzK, hzB⟩ := hpick n hn1' (a i) (hag i hi)
      (hbi _ (mem_ball_self hr')).2 (hapot i hi) B hBf hBc
    obtain ⟨G, hGd, hGm, hG⟩ := hB z hz hzB
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.1 (ht hzK)
    refine ⟨⟨j, hj⟩, n, hn1', G, hGd, fun y hy ↦ ?_, hG⟩
    have h1 := hGm hy
    rw [mem_closedBall] at h1
    rw [mem_ball] at hzj ⊢
    linarith [dist_triangle (G y) z (a j)]

end Assembly

/--
Resolved true: Briend and Duval proved that the repelling periodic points of period n of a
holomorphic endomorphism of ℙᵏ of degree d ≥ 2 in the support of its equilibrium measure, weighted
by d^(-kn), converge to that measure; in particular such points exist. Source: G. Buzzard, J. E.
Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables Problem List,
arXiv:math/9509202 (1995), Problem 68; resolution: J.-Y. Briend, J. Duval, Exposants de Liapounoff
et distribution des points périodiques d'un endomorphisme de ℂℙᵏ, Acta Math. 182 (1999), 143-157,
main theorem (the repelling periodic points of period n on the support of the equilibrium measure μ,
weighted by d^{-kn}, converge to μ), as stated in T.-C. Dinh, N. Sibony, Dynamics in several complex
variables: endomorphisms of projective spaces and polynomial-like mappings, Lecture Notes in Math.
1998 (2010), 165-294, arXiv:0810.0811, theorem 'th_periodic_pk' of the section 'Equidistribution of
points' ('The following result due to Briend-Duval shows that repelling periodic points are
equidistributed on the support of the Green measure'); in particular repelling periodic points
exist, https://arxiv.org/abs/0810.0811.
-/
public theorem everyEndomorphismHasRepellingPeriodicPoint_holds :
    everyEndomorphismHasRepellingPeriodicPoint :=
  fun _ _ _ _ hd h ↦ hasRepellingPeriodicPoint h hd

end MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted
