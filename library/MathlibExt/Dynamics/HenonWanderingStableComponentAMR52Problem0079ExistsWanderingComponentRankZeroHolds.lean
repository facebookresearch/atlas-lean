/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A polynomial automorphism of `ℂ²` with a rank-zero wandering component

The module proves the rank-zero case of Milnor's question on wandering components: there is a
polynomial automorphism `f` of `ℂ²` and a wandering component `U` of the interior of `K⁺(f)` such
that the diameter of `f^[n] '' K` tends to `0` for every compact `K ⊆ U`. Here `ℂ²` is
`Fin 2 → ℂ`, a polynomial automorphism is a polynomial map with a polynomial inverse, `K⁺(f)` is
the set of points with bounded forward orbit, and a wandering component is a connected component of
the interior of `K⁺(f)` whose forward images are pairwise disjoint.

## Main definitions

All names below live in the namespace
`MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted`.

* `IsPolynomialMap`: polynomial maps of `ℂ²`.
* `IsPolynomialAutomorphism`: polynomial maps of `ℂ²` with a polynomial inverse.
* `boundedForwardOrbitSet`: the set `K⁺(f)`.
* `IsWanderingComponent`: wandering components of the interior of `K⁺(f)`.
* `existsWanderingComponentRankZero`: the statement of the rank-zero case.

## Main results

* `existsWanderingComponentRankZero_holds`: the rank-zero case holds.

## Proof outline

The map is `(z, w) ↦ (P z - b w, z)` with `b = 10⁻¹²`. This is not the family of the cited paper,
and the degree of `P` is not made explicit.

1. *The polynomial.* By the Weierstrass theorem, applied to second derivatives, there are real
   polynomials `P_t` (`t ∈ ℝ⁸⁰`, `‖t‖ ≤ 1 / 2`) that are `C²`-close to affine maps of large slope
   on many disjoint
   digit intervals, and `C²`-close to a quadratic map with critical value `t i` on the `i`-th of 80
   fold intervals.
2. *Itineraries.* For `‖t‖ ≤ 1 / 2`, every sequence of digits and folds is followed by a unique
   real sequence that satisfies the recurrence of the map away from the folds and whose stable and
   unstable slopes are tangent at the folds. A contraction gives it, and it depends in a Lipschitz
   way on the parameter and on the itinerary far away.
3. *Covering.* For `‖t‖ ≤ 1 / 4`, the digits before and after a fold can be chosen so that the
   error of the recurrence at the fold is at most a constant times `2⁻ⁿ`, for every `n`.
4. *Stages.* The 80 folds are visited in turn, and between consecutive folds stand blocks of
   digits whose lengths grow geometrically. At each stage the digits around the new fold are chosen,
   and then the critical values of the last 80 folds visited are solved for together, so that the
   recurrence is exact at these folds. In the limit the errors at the folds are tiny compared with
   the later domains.
5. *Domains.* A ball around the start of the sequence stays, under the iterates of the complex map,
   in shrinking neighbourhoods of the sequence. Hence its points have bounded forward orbits, and
   the iterates shrink the ball to diameter `0`.
6. *The component.* Orbits in `K⁺(f)` are bounded in terms of their first point. By the three lines
   theorem, the shrinking spreads from the ball to a neighbourhood of every point of its component
   `U`, and a finite subcover gives it on compact subsets of `U`. If two forward images of `U` met,
   then the sequence would be asymptotically periodic, but it returns to the folds only after
   longer and longer blocks of digits, so the images are pairwise disjoint.

Source: B. Bielefeld (ed.), Conformal Dynamics Problem List (Stony Brook, 1990), arXiv:math/9201271,
§4 Stable regions for complex Hénon type maps (J. Milnor), Question 1,
https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath record UM-05300079
(`AMR-052-0079`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
See also P. Berger and S. Biebler, Emergence of wandering stable components, J. Amer. Math. Soc.
36 (2023), 397–482; arXiv:2001.08649, Theorem A (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted

open Filter Topology

/-- `f : ℂ² → ℂ²` is a polynomial map: each coordinate of `f x` is a polynomial in `x 0, x 1`. -/
def IsPolynomialMap (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) : Prop :=
  ∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ, ∀ x i, f x i = MvPolynomial.eval x (F i)

/-- `f` is a polynomial diffeomorphism (polynomial automorphism) of `ℂ²`: a polynomial map with a
polynomial inverse. -/
def IsPolynomialAutomorphism (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) : Prop :=
  IsPolynomialMap f ∧ ∃ g, IsPolynomialMap g ∧ g ∘ f = id ∧ f ∘ g = id

/-- `K⁺(f)`, the set of points with bounded forward orbit. -/
def boundedForwardOrbitSet (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) : Set (Fin 2 → ℂ) :=
  {x | Bornology.IsBounded (Set.range fun n : ℕ => f^[n] x)}

/-- `U` is a connected component of the interior of `K⁺(f)` whose forward images are pairwise
disjoint, i.e. a wandering component. -/
def IsWanderingComponent (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (U : Set (Fin 2 → ℂ)) : Prop :=
  (∃ x ∈ interior (boundedForwardOrbitSet f),
      U = connectedComponentIn (interior (boundedForwardOrbitSet f)) x) ∧
    ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U)

/-- Milnor, Question 1, rank-zero case: some polynomial diffeomorphism of `ℂ²` has a wandering
component `U` of the interior of `K⁺` on which the iterates shrink every compact set to diameter
`0`, so that every limit `g` of a convergent subsequence of `(f^[n])` on `U` is constant (rank
zero). -/
def existsWanderingComponentRankZero : Prop :=
  ∃ f U, IsPolynomialAutomorphism f ∧ IsWanderingComponent f U ∧
    ∀ K ⊆ U, IsCompact K → Tendsto (fun n => Metric.diam (f^[n] '' K)) atTop (𝓝 0)

end MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted

end

namespace MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted

open Filter Topology

section Tools

private theorem spread_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℂ → E}
    (hg : Differentiable ℂ g) {M ε s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hM : ∀ z, ‖z‖ ≤ 2 → ‖g z‖ ≤ M) (hε : ∀ z, ‖z‖ ≤ s → ‖g z‖ ≤ ε) :
    ‖g 1‖ ≤ ε ^ (1 - (-Real.log s / (Real.log 2 - Real.log s))) *
      M ^ (-Real.log s / (Real.log 2 - Real.log s)) := by
  have hls : Real.log s < 0 := Real.log_neg hs0 hs1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : ∀ w : ℂ, w.re ≤ Real.log 2 → ‖Complex.exp w‖ ≤ 2 := by
    intro w hw
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.2 hw).trans_eq (Real.exp_log (by norm_num))
  have hls2 : Real.log s < Real.log 2 := by linarith
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := fun w => g (Complex.exp w)) (z := 0) (a := ε) (b := M) hls2
    (show (0 : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip (Real.log s) (Real.log 2) from
      ⟨by simpa using hls.le, by simpa using hl2.le⟩)
    (hg.comp Complex.differentiable_exp).diffContOnCl
    (by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hM _ (hle w hw.2))
    (by
      intro w hw
      have hw' : w.re = Real.log s := hw
      apply hε
      rw [Complex.norm_exp, hw', Real.exp_log hs0])
    (by
      intro w hw
      have hw' : w.re = Real.log 2 := hw
      exact hM _ (hle w hw'.le))
  simpa only [Complex.exp_zero, Complex.zero_re, zero_sub] using key

private theorem spread_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → E → E} (hF : ∀ n, Differentiable ℂ (F n)) {z : E} {ρ M δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hM : ∀ n, ∀ y ∈ Metric.ball z (2 * ρ), ‖F n y‖ ≤ M) {p : ℕ → E}
    (hp : ∀ n, ‖p n‖ ≤ M)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Metric.ball z δ, ‖F n y - p n‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Metric.ball z ρ, ‖F n y - p n‖ ≤ ε := by
  intro ε hε
  set s : ℝ := min (1 / 2) (δ / (2 * ρ)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsρ : s * ρ < δ := by
    calc s * ρ ≤ δ / (2 * ρ) * ρ := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  set θ : ℝ := -Real.log s / (Real.log 2 - Real.log s) with hθ
  have hls : Real.log s < 0 := Real.log_neg hs0 hs1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ1 : 0 < 1 - θ := by
    have : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hp 0)
  set A : ℝ := (2 * M) ^ θ with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by linarith) _
  have hq : 0 < ε / (A + 1) := by positivity
  have hε' : 0 < (ε / (A + 1)) ^ (1 / (1 - θ)) := Real.rpow_pos_of_pos hq _
  filter_upwards [h _ hε'] with n hn y hy
  have hy' : ‖y - z‖ < ρ := by simpa [dist_eq_norm] using hy
  have hg : Differentiable ℂ (fun ζ : ℂ => F n (z + ζ • (y - z)) - p n) := by
    refine Differentiable.sub_const ((hF n).comp ?_) _
    fun_prop
  have key := spread_one (g := fun ζ : ℂ => F n (z + ζ • (y - z)) - p n) hg
    (M := 2 * M) (ε := (ε / (A + 1)) ^ (1 / (1 - θ))) hs0 hs1
    (by
      intro ζ hζ
      have hin : z + ζ • (y - z) ∈ Metric.ball z (2 * ρ) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        calc ‖ζ‖ * ‖y - z‖ ≤ 2 * ‖y - z‖ := by gcongr
          _ < 2 * ρ := by linarith
      calc ‖F n (z + ζ • (y - z)) - p n‖ ≤ ‖F n (z + ζ • (y - z))‖ + ‖p n‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hM n _ hin, hp n])
    (by
      intro ζ hζ
      apply hn
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖ζ‖ * ‖y - z‖ ≤ s * ρ := by gcongr
        _ < δ := hsρ)
  rw [← hθ, ← hA, ← Real.rpow_mul hq.le, one_div_mul_cancel hθ1.ne', Real.rpow_one] at key
  simp only [one_smul, add_sub_cancel] at key
  calc ‖F n y - p n‖ ≤ ε / (A + 1) * A := key
    _ ≤ ε / (A + 1) * (A + 1) := by gcongr; linarith
    _ = ε := by field_simp

private theorem mapsTo_bounded (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) :
    Set.MapsTo f (boundedForwardOrbitSet f) (boundedForwardOrbitSet f) := by
  intro x hx
  have hx' : Bornology.IsBounded (Set.range fun n : ℕ => f^[n] x) := hx
  change Bornology.IsBounded (Set.range fun n : ℕ => f^[n] (f x))
  refine hx'.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, by simp only [Function.iterate_succ_apply]⟩

private theorem mapsTo_interior {f g : (Fin 2 → ℂ) → (Fin 2 → ℂ)} (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Set.MapsTo f (interior (boundedForwardOrbitSet f))
      (interior (boundedForwardOrbitSet f)) := by
  intro x hx
  have ho : IsOpen (g ⁻¹' interior (boundedForwardOrbitSet f)) := isOpen_interior.preimage hg
  refine mem_interior.2 ⟨g ⁻¹' interior (boundedForwardOrbitSet f), ?_, ho, ?_⟩
  · intro y hy
    have := mapsTo_bounded f (interior_subset hy)
    rwa [hfg] at this
  · change g (f x) ∈ interior (boundedForwardOrbitSet f)
    rwa [hgf]

/-- Iterates that approach one orbit uniformly near every point of a compact set shrink the set. -/
private theorem tendsto_diam_of_locally_shrinking {f : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    {x₀ : Fin 2 → ℂ} {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ z ∈ Metric.ball y δ, ‖f^[n] z - f^[n] x₀‖ ≤ ε) :
    Tendsto (fun n => Metric.diam (f^[n] '' K)) atTop (𝓝 0) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ‖f^[n] z - f^[n] x₀‖ ≤ ε := by
    refine hK.induction_on
      (p := fun s => ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ s, ‖f^[n] z - f^[n] x₀‖ ≤ ε)
      (fun ε _ => Eventually.of_forall fun n z hz => hz.elim)
      (fun s t hst ht ε hε => (ht ε hε).mono fun n hn z hz => hn z (hst hz))
      (fun s t hs ht ε hε => ?_) (fun y hy => ?_)
    · filter_upwards [hs ε hε, ht ε hε] with n h1 h2 z hz
      exact hz.elim (h1 z) (h2 z)
    · obtain ⟨δ, hδ, hy'⟩ := h y hy
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hδ), hy'⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key (ε / 4) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  refine (Metric.diam_le_of_forall_dist_le (C := ε / 2) (by positivity) ?_).trans_lt (by linarith)
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  have h1 := dist_triangle_right (f^[n] z) (f^[n] w) (f^[n] x₀)
  rw [dist_eq_norm (f^[n] z) (f^[n] x₀), dist_eq_norm (f^[n] w) (f^[n] x₀)] at h1
  linarith [hN n hn z hz, hN n hn w hw]

private theorem isWanderingComponent_of_shrinking {f g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hf : Differentiable ℂ f) (hg : Continuous g) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ x, f (g x) = x) {R : ℝ}
    (hK : ∀ x ∈ boundedForwardOrbitSet f, ∀ n, ‖f^[n] x‖ ≤ max R ‖x‖) {x₀ : Fin 2 → ℂ}
    (hx₀ : x₀ ∈ interior (boundedForwardOrbitSet f)) {r : ℝ} (hr : 0 < r)
    (hs : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Metric.ball x₀ r, ‖f^[n] y - f^[n] x₀‖ ≤ ε)
    (hper : ∀ k > 0, ¬ Tendsto (fun n => ‖f^[n] (f^[k] x₀) - f^[n] x₀‖) atTop (𝓝 0)) :
    IsWanderingComponent f (connectedComponentIn (interior (boundedForwardOrbitSet f)) x₀) ∧
      ∀ K ⊆ connectedComponentIn (interior (boundedForwardOrbitSet f)) x₀, IsCompact K →
        Tendsto (fun n => Metric.diam (f^[n] '' K)) atTop (𝓝 0) := by
  set W := interior (boundedForwardOrbitSet f) with hW
  set U := connectedComponentIn W x₀ with hU
  have hUW : U ⊆ W := connectedComponentIn_subset _ _
  have hxU : x₀ ∈ U := mem_connectedComponentIn hx₀
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hdiff : ∀ n, Differentiable ℂ (f^[n]) := fun n => hf.iterate n
  have hinj : Function.Injective f := fun a b hab => by
    rw [← hgf a, hab, hgf]
  let S : Set (Fin 2 → ℂ) := {y | ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ z ∈ Metric.ball y δ, ‖f^[n] z - f^[n] x₀‖ ≤ ε}
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun y' hy' => ⟨δ - dist y' y, sub_pos.2 hy', fun ε hε => ?_⟩⟩
    filter_upwards [h ε hε] with n hn z hz
    exact hn z (Metric.ball_subset_ball' (by linarith) hz)
  have hUS : U ⊆ S := by
    refine hUp.subset_of_closure_inter_subset hSo ⟨x₀, hxU, r, hr, hs⟩ ?_
    rintro y ⟨hyc, hyU⟩
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y (hUW hyU)
    obtain ⟨z, ⟨δ, hδ, hz⟩, hyz⟩ := Metric.mem_closure_iff.1 hyc (ρ₀ / 5) (by positivity)
    have hzb : ∀ n, ∀ y' ∈ Metric.ball z (2 * (2 * (ρ₀ / 5))),
        ‖f^[n] y'‖ ≤ |R| + ‖y‖ + ρ₀ + ‖x₀‖ := by
      intro n y' hy'
      have hy2 : dist y' y < ρ₀ := by
        have h1 : dist y' z < 2 * (2 * (ρ₀ / 5)) := hy'
        have h2 := dist_triangle y' z y
        rw [dist_comm z y] at h2
        linarith
      have h3 : ‖y'‖ ≤ ‖y‖ + ρ₀ := by
        have := norm_le_norm_add_norm_sub' y' y
        rw [dist_eq_norm] at hy2
        linarith
      refine (hK y' (interior_subset (hball hy2)) n).trans (max_le ?_ ?_)
      · linarith [le_abs_self R, norm_nonneg y, norm_nonneg x₀]
      · linarith [abs_nonneg R, norm_nonneg x₀]
    have hpb : ∀ n, ‖f^[n] x₀‖ ≤ |R| + ‖y‖ + ρ₀ + ‖x₀‖ := by
      intro n
      refine (hK x₀ (interior_subset hx₀) n).trans (max_le ?_ ?_)
      · linarith [le_abs_self R, norm_nonneg y, norm_nonneg x₀]
      · linarith [abs_nonneg R, norm_nonneg y]
    have hsp := spread_ball hdiff (ρ := 2 * (ρ₀ / 5)) (by positivity) hδ hzb hpb hz
    refine ⟨ρ₀ / 5, by positivity, fun ε hε => ?_⟩
    filter_upwards [hsp ε hε] with n hn w hw
    refine hn w (Metric.ball_subset_ball' ?_ hw)
    linarith
  refine ⟨⟨⟨x₀, hx₀, rfl⟩, ?_⟩, fun K hKU hKc => ?_⟩
  swap
  · exact tendsto_diam_of_locally_shrinking hKc fun y hy => hUS (hKU hy)
  have main : ∀ m k : ℕ, 0 < k → Disjoint (f^[m] '' U) (f^[m + k] '' U) := by
    intro m k hk
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rw [Function.iterate_add_apply] at hvu
    have huv : f^[k] v = u := hinj.iterate m hvu
    have hmaps : f^[k] '' U ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      exact (mapsTo_interior hg hgf hfg).iterate k (hUW hy)
    have hsub : f^[k] '' U ⊆ U := by
      have h1 := (hUp.image _ (hdiff k).continuous.continuousOn).subset_connectedComponentIn
        (x := u) ⟨v, hv, huv⟩ hmaps
      rwa [← connectedComponentIn_eq hu] at h1
    obtain ⟨δ, hδ, h⟩ := hUS (hsub ⟨x₀, hxU, rfl⟩)
    refine hper k hk ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn _ (Metric.mem_ball_self hδ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact main m (k + 1) (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact (main n (k + 1) (by omega)).symm

end Tools

section Henon

/-- The Hénon-type map `(z, w) ↦ (P z - b w, z)`. -/
private noncomputable def henon (P : Polynomial ℂ) (b : ℂ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![P.eval (x 0) - b * x 1, x 0]

/-- The inverse map `(z, w) ↦ (w, (P w - z) / b)`. -/
private noncomputable def henonInv (P : Polynomial ℂ) (b : ℂ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 1, b⁻¹ * (P.eval (x 1) - x 0)]

private theorem eval_lift (P : Polynomial ℂ) (i : Fin 2) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval (x i) := by
  have h : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by
    ext; simp
  rw [Polynomial.hom_eval₂, h, MvPolynomial.eval_X, Polynomial.eval₂_id]

private theorem henonInv_henon (P : Polynomial ℂ) {b : ℂ} (hb : b ≠ 0) (x : Fin 2 → ℂ) :
    henonInv P b (henon P b x) = x := by
  ext i
  fin_cases i <;> simp [henon, henonInv, hb]

private theorem henon_henonInv (P : Polynomial ℂ) {b : ℂ} (hb : b ≠ 0) (x : Fin 2 → ℂ) :
    henon P b (henonInv P b x) = x := by
  ext i
  fin_cases i <;> simp [henon, henonInv, hb]

private theorem isPolynomialAutomorphism_henon (P : Polynomial ℂ) {b : ℂ} (hb : b ≠ 0) :
    IsPolynomialAutomorphism (henon P b) := by
  refine ⟨⟨![P.eval₂ MvPolynomial.C (MvPolynomial.X 0) - MvPolynomial.C b * MvPolynomial.X 1,
    MvPolynomial.X 0], ?_⟩, henonInv P b, ⟨![MvPolynomial.X 1, MvPolynomial.C b⁻¹ *
      (P.eval₂ MvPolynomial.C (MvPolynomial.X 1) - MvPolynomial.X 0)], ?_⟩, ?_, ?_⟩
  · intro x i
    fin_cases i <;> simp [henon, eval_lift]
  · intro x i
    fin_cases i <;> simp [henonInv, eval_lift]
  · exact funext (henonInv_henon P hb)
  · exact funext (henon_henonInv P hb)

private theorem differentiable_henon (P : Polynomial ℂ) (b : ℂ) :
    Differentiable ℂ (henon P b) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · change Differentiable ℂ (fun x : Fin 2 → ℂ => P.eval (x 0) - b * x 1)
    exact (P.differentiable.comp (differentiable_apply 0)).sub
      ((differentiable_apply 1).const_mul b)
  · exact differentiable_apply 0

private theorem continuous_henonInv (P : Polynomial ℂ) (b : ℂ) : Continuous (henonInv P b) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 1
  · change Continuous (fun x : Fin 2 → ℂ => b⁻¹ * (P.eval (x 1) - x 0))
    exact continuous_const.mul
      ((P.differentiable.continuous.comp (continuous_apply 1)).sub (continuous_apply 0))

private theorem henon_escape {P : Polynomial ℂ} {b : ℂ} {R : ℝ} (hR : 0 < R)
    (hP : ∀ z, R ≤ ‖z‖ → (2 + ‖b‖) * ‖z‖ ≤ ‖P.eval z‖) {x : Fin 2 → ℂ} (h0 : R ≤ ‖x 0‖)
    (h1 : ‖x 1‖ ≤ ‖x 0‖) (n : ℕ) :
    2 ^ n * ‖x 0‖ ≤ ‖(henon P b)^[n] x 0‖ ∧ R ≤ ‖(henon P b)^[n] x 0‖ ∧
      ‖(henon P b)^[n] x 1‖ ≤ ‖(henon P b)^[n] x 0‖ := by
  induction n with
  | zero => simpa using ⟨h0, h1⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [Function.iterate_succ_apply']
    set y := (henon P b)^[n] x with hy
    have e0 : henon P b y 0 = P.eval (y 0) - b * y 1 := by simp [henon]
    have e1 : henon P b y 1 = y 0 := by simp [henon]
    have h2 : 2 * ‖y 0‖ ≤ ‖henon P b y 0‖ := by
      rw [e0]
      have h3 := norm_sub_norm_le (P.eval (y 0)) (b * y 1)
      rw [norm_mul] at h3
      have h4 : ‖b‖ * ‖y 1‖ ≤ ‖b‖ * ‖y 0‖ := by gcongr
      nlinarith [hP _ ih2]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      linarith
    · linarith [norm_nonneg (y 0)]
    · rw [e1]
      linarith [norm_nonneg (y 0)]

private theorem henon_bound {P : Polynomial ℂ} {b : ℂ} {R : ℝ} (hR : 0 < R)
    (hP : ∀ z, R ≤ ‖z‖ → (2 + ‖b‖) * ‖z‖ ≤ ‖P.eval z‖) :
    ∀ x ∈ boundedForwardOrbitSet (henon P b), ∀ n, ‖(henon P b)^[n] x‖ ≤ max R ‖x‖ := by
  have step : ∀ x ∈ boundedForwardOrbitSet (henon P b), ‖x 0‖ ≤ max R ‖x 1‖ := by
    intro x hx
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have hx' : Bornology.IsBounded (Set.range fun n : ℕ => (henon P b)^[n] x) := hx
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hx'
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x 0‖) (one_lt_two : (1 : ℝ) < 2)
    have h1 := (henon_escape hR hP hcon.1.le hcon.2.le n).1
    have h2 := (norm_le_pi_norm ((henon P b)^[n] x) 0).trans (hC _ ⟨n, rfl⟩)
    have h3 : 0 < ‖x 0‖ := hR.trans hcon.1
    rw [div_lt_iff₀ h3] at hn
    linarith
  intro x hx n
  induction n with
  | zero => exact le_max_right _ _
  | succ n ih =>
    have hmem : (henon P b)^[n + 1] x ∈ boundedForwardOrbitSet (henon P b) :=
      (mapsTo_bounded _).iterate (n + 1) hx
    have h0 := step _ hmem
    rw [Function.iterate_succ_apply'] at h0 ⊢
    set y := (henon P b)^[n] x with hy
    have e1 : henon P b y 1 = y 0 := by simp [henon]
    have hy0 : ‖y 0‖ ≤ max R ‖x‖ := (norm_le_pi_norm y 0).trans ih
    refine (pi_norm_le_iff_of_nonneg (hR.le.trans (le_max_left _ _))).2 fun i => ?_
    fin_cases i
    · exact h0.trans (max_le (le_max_left _ _) (by rw [e1]; exact hy0))
    · change ‖henon P b y 1‖ ≤ _
      rw [e1]
      exact hy0

end Henon

section Block

private theorem step_one {σ a G H T e x n₁ n₂ : ℝ} (hσ : 2 ≤ σ) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hT : T ≤ σ * a * (e / 2))
    (h₁ : n₁ ≤ σ * (a * (x + G * (1 - e) + H * a))) (h₂ : n₂ ≤ G * T + H * a ^ 2) :
    n₁ + n₂ ≤ σ * a * (x + G * (1 - e / 2) + H * (σ * a)) := by
  have g1 := mul_le_mul_of_nonneg_left hT hG
  have g2 : σ + 1 ≤ σ ^ 2 := by nlinarith
  have g3 := mul_le_mul_of_nonneg_left g2 (mul_nonneg hH (sq_nonneg a))
  linarith

private theorem step_two {σ a θ X w n₁ n₂ : ℝ} (hσ : 2 ≤ σ) (ha : 0 < a) (hX : 0 ≤ X)
    (hθ : θ ≤ 1 / 2) (h₁ : n₁ ≤ σ * a * X) (h₂ : n₂ ≤ θ * (w + 2 * a * X)) :
    n₁ + n₂ ≤ θ * w + 2 * (σ * a) * X := by
  have h0 : 0 ≤ a * X := mul_nonneg ha.le hX
  have g1 := mul_le_mul_of_nonneg_right hθ h0
  have g2 := mul_le_mul_of_nonneg_right hσ h0
  linarith

private theorem step_three {σ a H T C r k κ μ n₁ n₂ : ℝ} (hσ : 2 ≤ σ) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hμκ : 2 * μ ≤ κ) (hμ1 : μ ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ κ * k)
    (hCr : 2 * C * r ≤ 1) (h₁ : n₁ ≤ μ * (2 * r * k + H * a ^ 2))
    (h₂ : n₂ ≤ 2 * C * r ^ 2 * T + H * a ^ 2) :
    n₁ + n₂ ≤ 2 * r * (κ * k) + H * (σ * a) ^ 2 := by
  have g1 := mul_le_mul_of_nonneg_right hCr (mul_nonneg hr hT0)
  have g2 := mul_le_mul_of_nonneg_left hT hr
  have g3 := mul_le_mul_of_nonneg_right hμκ (mul_nonneg hr hk)
  have g4 : μ + 1 ≤ σ ^ 2 := by nlinarith
  have g5 := mul_le_mul_of_nonneg_left g4 (mul_nonneg hH (sq_nonneg a))
  linarith

private theorem quad_split {C t u z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (h : z ≤ t + u) :
    C * z ^ 2 ≤ 2 * C * t ^ 2 + 2 * C * u ^ 2 := by
  have h1 : z ^ 2 ≤ (t + u) ^ 2 := pow_le_pow_left₀ hz h 2
  have h2 : z ^ 2 ≤ 2 * t ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (t - u)]
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  linarith

private theorem coarse_bound {C r X x a A e : ℝ} (hC : 0 ≤ C) (hX0 : 0 ≤ X) (ha : 0 ≤ a)
    (haA : a ≤ A) (he : 0 ≤ e) (hX : X = 2 * (x + 2 * C * r ^ 2)) (hCX : 16 * C * X * A ≤ 1) :
    a * (x + 2 * C * r ^ 2 * (1 - e) + 8 * C * X ^ 2 * a) ≤ a * X := by
  refine mul_le_mul_of_nonneg_left ?_ ha
  have h0 : 0 ≤ C * X := mul_nonneg hC hX0
  have h1 : 16 * C * X * a ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left haA h0]
  have h2 := mul_le_mul_of_nonneg_right h1 hX0
  have h3 : 0 ≤ C * r ^ 2 * e := by positivity
  linarith

/-- Deviation estimate along one block between two consecutive folds. -/
private theorem block_estimate {C σ θ κ μ r X x : ℝ} {b : ℂ} {l : ℕ} {d s p δ q : ℕ → ℂ}
    (hC : 0 ≤ C) (hσ : 2 ≤ σ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμκ : 2 * μ ≤ κ)
    (hθκ : θ ^ 2 ≤ κ) (hμ1 : μ ≤ 1)
    (hrec : ∀ i, i + 1 < l → δ (i + 2) = d (i + 1) * δ (i + 1) - b * δ i + q (i + 1))
    (hq : ∀ i, i + 1 < l → ‖δ (i + 1)‖ ≤ 1 → ‖q (i + 1)‖ ≤ C * ‖δ (i + 1)‖ ^ 2)
    (hs : ∀ i, i + 1 < l → s (i + 1) * (d (i + 1) - s (i + 2)) = b)
    (hsθ : ∀ i, i < l → ‖s (i + 1)‖ ≤ θ)
    (hA : ∀ i, i + 1 < l → ‖d (i + 1) - s (i + 2)‖ ≤ σ)
    (hp1 : p 1 = 0)
    (hp : ∀ i, i + 1 < l → p (i + 2) * (d (i + 1) - b * p (i + 1)) = 1)
    (hpb : ∀ i, i + 1 < l → ‖p (i + 2)‖ ≤ 1 ∧ ‖p (i + 2) * b‖ ≤ μ)
    (h0 : ‖δ 0‖ ≤ r) (hξ : ‖δ 1 - s 1 * δ 0‖ ≤ x) (hx : 0 ≤ x)
    (hX : X = 2 * (x + 2 * C * r ^ 2)) (hr : r ≤ 1 / 2) (hCr : 2 * C * r ≤ 1)
    (hXs : 4 * X * σ ^ l ≤ 1) (hCX : 16 * C * X * σ ^ l ≤ 1) :
    ∀ i, i < l → ‖δ (i + 1) - s (i + 1) * δ i‖ ≤
        σ ^ i * (x + 2 * C * r ^ 2 * (1 - (1 / 2) ^ i) + 8 * C * X ^ 2 * σ ^ i) ∧
      ‖δ (i + 1)‖ ≤ θ ^ (i + 1) * r + 2 * σ ^ i * X ∧
      ‖δ i - p (i + 1) * δ (i + 1)‖ ≤ 2 * r * κ ^ i + 8 * C * X ^ 2 * (σ ^ i) ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h0
  have hσ1 : 1 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hH : 0 ≤ 8 * C * X ^ 2 := by positivity
  have hG : 0 ≤ 2 * C * r ^ 2 := by positivity
  have hle : ∀ i, i < l → σ ^ i ≤ σ ^ l := fun i hi => pow_le_pow_right₀ hσ1 hi.le
  intro i
  induction i with
  | zero =>
    intro hl
    refine ⟨?_, ?_, ?_⟩
    · simp only [pow_zero, sub_self, mul_zero, add_zero, one_mul, mul_one, zero_add]
      linarith
    · have h3 : ‖s 1 * δ 0‖ ≤ θ * r := by
        rw [norm_mul]
        exact mul_le_mul (hsθ 0 hl) h0 (norm_nonneg _) hθ0
      have h4 := norm_le_norm_add_norm_sub' (δ 1) (s 1 * δ 0)
      simp only [pow_zero, zero_add, pow_one, mul_one]
      linarith
    · simp only [zero_add, hp1, zero_mul, sub_zero, pow_zero, mul_one, one_pow]
      linarith
  | succ i ih =>
    intro hl
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have ha : 0 < σ ^ i := pow_pos hσ0 i
    have hθi : θ ^ (i + 1) ≤ 1 := pow_le_one₀ hθ0 (by linarith)
    have hsucc : σ ^ (i + 1) = σ * σ ^ i := pow_succ' σ i
    have hhalf : ((1 : ℝ) / 2) ^ (i + 1) = (1 / 2) ^ i / 2 := by rw [pow_succ]; ring
    have hd1 : ‖δ (i + 1)‖ ≤ 1 := by
      have h5 := mul_le_mul_of_nonneg_left (hle i (by omega)) hX0
      have h6 := mul_le_mul_of_nonneg_right hθi hr0
      linarith
    have hqi : ‖q (i + 1)‖ ≤ 2 * C * r ^ 2 * (θ ^ 2) ^ (i + 1) + 8 * C * X ^ 2 * (σ ^ i) ^ 2 := by
      have h7 := (hq i hl hd1).trans (quad_split hC (norm_nonneg _) ih2)
      have h9 : (θ ^ 2) ^ (i + 1) = (θ ^ (i + 1)) ^ 2 := pow_right_comm θ 2 (i + 1)
      rw [h9]
      linarith
    have hT : (θ ^ 2) ^ (i + 1) ≤ σ * σ ^ i * ((1 / 2) ^ i / 2) := by
      rw [← hsucc, ← hhalf, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg θ) (by nlinarith) _
    have e1 : δ (i + 2) - s (i + 2) * δ (i + 1) =
        (d (i + 1) - s (i + 2)) * (δ (i + 1) - s (i + 1) * δ i) + q (i + 1) := by
      rw [hrec i hl]
      linear_combination (δ i) * hs i hl
    have e2 : δ (i + 1) - p (i + 2) * δ (i + 2) =
        p (i + 2) * b * (δ i - p (i + 1) * δ (i + 1)) - p (i + 2) * q (i + 1) := by
      rw [hrec i hl]
      linear_combination (-δ (i + 1)) * hp i hl
    have b1 : ‖δ (i + 2) - s (i + 2) * δ (i + 1)‖ ≤ σ * σ ^ i *
        (x + 2 * C * r ^ 2 * (1 - (1 / 2) ^ i / 2) + 8 * C * X ^ 2 * (σ * σ ^ i)) := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact step_one hσ hG hH hT (mul_le_mul (hA i hl) ih1 (norm_nonneg _) hσ0.le) hqi
    rw [hsucc, hhalf]
    refine ⟨b1, ?_, ?_⟩
    · have hc := coarse_bound (e := (1 / 2) ^ i / 2) hC hX0 (mul_pos hσ0 ha).le
        (hsucc ▸ hle (i + 1) hl) (by positivity) hX hCX
      have h3 : ‖s (i + 2) * δ (i + 1)‖ ≤ θ * (θ ^ (i + 1) * r + 2 * σ ^ i * X) := by
        rw [norm_mul]
        exact mul_le_mul (hsθ (i + 1) hl) ih2 (norm_nonneg _) hθ0
      have h4 := norm_le_norm_add_norm_sub' (δ (i + 2)) (s (i + 2) * δ (i + 1))
      have h5 := step_two hσ ha hX0 hθ (b1.trans hc) h3
      have h6 : θ ^ (i + 1 + 1) * r = θ * (θ ^ (i + 1) * r) := by rw [pow_succ']; ring
      rw [h6]
      linarith
    · change ‖δ (i + 1) - p (i + 2) * δ (i + 2)‖ ≤ _
      rw [e2, pow_succ' κ i]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul (p (i + 2) * b), norm_mul (p (i + 2)) (q (i + 1))]
      have g2 : ‖p (i + 2)‖ * ‖q (i + 1)‖ ≤ ‖q (i + 1)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hpb i hl).1
      have g3 : (θ ^ 2) ^ (i + 1) ≤ κ * κ ^ i := by
        rw [← pow_succ']
        exact pow_le_pow_left₀ (sq_nonneg θ) hθκ _
      exact step_three hσ hH hr0 (pow_nonneg hκ0 i) hμκ hμ1 (by positivity) g3 hCr
        (mul_le_mul (hpb i hl).2 ih3 (norm_nonneg _) hμ0) (g2.trans hqi)

end Block

section Chain

/-- A pseudo-orbit `y` of `z ↦ P z - b w` passing through folds at the times `T k`, with stable
slopes `s`, unstable slopes `p`, defects `E` and domain sizes `r`, `x`. -/
private structure FoldChain (P : Polynomial ℂ) (b : ℂ) (C B σ θ κ μ : ℝ) where
  L : ℕ → ℕ
  T : ℕ → ℕ
  y : ℕ → ℂ
  s : ℕ → ℕ → ℂ
  p : ℕ → ℕ → ℂ
  E : ℕ → ℂ
  r : ℕ → ℝ
  x : ℕ → ℝ
  X : ℕ → ℝ
  T_zero : T 0 = 0
  T_succ : ∀ k, T (k + 1) = T k + L k + 1
  y_le : ∀ n, ‖y n‖ ≤ B
  y_rec : ∀ k i, i < L k →
    y (T k + i + 2) = P.eval (y (T k + i + 1)) - b * y (T k + i)
  y_fold : ∀ k, y (T (k + 1) + 1) = P.eval (y (T (k + 1))) - b * y (T k + L k) - E k
  s_rec : ∀ k i, i < L k →
    s k (i + 1) * (P.derivative.eval (y (T k + i + 1)) - s k (i + 2)) = b
  s_le : ∀ k i, i < L k + 1 → ‖s k (i + 1)‖ ≤ θ
  slope_le : ∀ k i, i < L k → ‖P.derivative.eval (y (T k + i + 1)) - s k (i + 2)‖ ≤ σ
  p_one : ∀ k, p k 1 = 0
  p_rec : ∀ k i, i < L k →
    p k (i + 2) * (P.derivative.eval (y (T k + i + 1)) - b * p k (i + 1)) = 1
  p_le : ∀ k i, i < L k → ‖p k (i + 2)‖ ≤ 1 ∧ ‖p k (i + 2) * b‖ ≤ μ
  tangency : ∀ k, P.derivative.eval (y (T (k + 1))) = s (k + 1) 1 + b * p k (L k + 1)
  r_pos : 0 < r 0
  x_pos : 0 < x 0
  x_nonneg : ∀ k, 0 ≤ x k
  X_eq : ∀ k, X k = 2 * (x k + 2 * C * r k ^ 2)
  r_half : ∀ k, r k ≤ 1 / 2
  r_small : ∀ k, 2 * C * r k ≤ 1
  X_small : ∀ k, 4 * X k * σ ^ (L k + 1) ≤ 1
  X_small' : ∀ k, 16 * C * X k * σ ^ (L k + 1) ≤ 1
  r_next : ∀ k, θ ^ (L k + 1) * r k + 2 * σ ^ L k * X k ≤ r (k + 1)
  x_next : ∀ k, ‖b‖ * (2 * r k * κ ^ L k + 8 * C * X k ^ 2 * (σ ^ L k) ^ 2) + ‖E k‖ +
    C * r (k + 1) ^ 2 ≤ x (k + 1)
  r_tendsto : Tendsto r atTop (𝓝 0)
  not_periodic : ∀ k > 0, ¬ Tendsto (fun n => ‖y (n + k) - y n‖) atTop (𝓝 0)

private theorem FoldChain.r_nonneg {P : Polynomial ℂ} {b : ℂ} {C B σ θ κ μ : ℝ}
    (F : FoldChain P b C B σ θ κ μ) (hC : 0 ≤ C) (hσ : 2 ≤ σ)
    (hθ0 : 0 ≤ θ) : ∀ k, 0 ≤ F.r k
  | 0 => F.r_pos.le
  | k + 1 => by
    have h1 := F.r_nonneg hC hσ hθ0 k
    have h2 := F.x_nonneg k
    have h3 : 0 ≤ F.X k := by rw [F.X_eq]; positivity
    exact le_trans (by positivity) (F.r_next k)

private theorem FoldChain.track {P : Polynomial ℂ} {b : ℂ} {C B σ θ κ μ : ℝ}
    (F : FoldChain P b C B σ θ κ μ) (hC : 0 ≤ C) (hσ : 2 ≤ σ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμκ : 2 * μ ≤ κ) (hθκ : θ ^ 2 ≤ κ)
    (hμ1 : μ ≤ 1)
    (hP : ∀ z h : ℂ, ‖z‖ ≤ B → ‖h‖ ≤ 1 →
      ‖P.eval (z + h) - P.eval z - P.derivative.eval z * h‖ ≤ C * ‖h‖ ^ 2)
    {Z : ℕ → ℂ} (hZ : ∀ n, Z (n + 2) = P.eval (Z (n + 1)) - b * Z n)
    (h0 : ‖Z 0 - F.y 0‖ ≤ F.r 0) (h1 : ‖Z 1 - F.y 1 - F.s 0 1 * (Z 0 - F.y 0)‖ ≤ F.x 0) :
    ∀ k, ‖Z (F.T k) - F.y (F.T k)‖ ≤ F.r k ∧
      ‖Z (F.T k + 1) - F.y (F.T k + 1) - F.s k 1 * (Z (F.T k) - F.y (F.T k))‖ ≤ F.x k ∧
      ∀ i, i < F.L k + 1 → ‖Z (F.T k + i + 1) - F.y (F.T k + i + 1)‖ ≤ F.r k + F.r (k + 1) := by
  have hq : ∀ n, ‖Z n - F.y n‖ ≤ 1 →
      ‖P.eval (Z n) - P.eval (F.y n) - P.derivative.eval (F.y n) * (Z n - F.y n)‖ ≤
        C * ‖Z n - F.y n‖ ^ 2 := by
    intro n hn
    have := hP (F.y n) (Z n - F.y n) (F.y_le n) hn
    rwa [add_sub_cancel] at this
  have blk : ∀ k, ‖Z (F.T k) - F.y (F.T k)‖ ≤ F.r k →
      ‖Z (F.T k + 1) - F.y (F.T k + 1) - F.s k 1 * (Z (F.T k) - F.y (F.T k))‖ ≤ F.x k →
      ∀ i, i < F.L k + 1 →
        ‖Z (F.T k + i + 1) - F.y (F.T k + i + 1)‖ ≤
          θ ^ (i + 1) * F.r k + 2 * σ ^ i * F.X k ∧
        ‖Z (F.T k + i) - F.y (F.T k + i) -
            F.p k (i + 1) * (Z (F.T k + i + 1) - F.y (F.T k + i + 1))‖ ≤
          2 * F.r k * κ ^ i + 8 * C * F.X k ^ 2 * (σ ^ i) ^ 2 := by
    intro k hk0 hk1 i hi
    exact (block_estimate (l := F.L k + 1) (b := b)
      (d := fun j => P.derivative.eval (F.y (F.T k + j))) (s := F.s k) (p := F.p k)
      (δ := fun j => Z (F.T k + j) - F.y (F.T k + j))
      (q := fun j => P.eval (Z (F.T k + j)) - P.eval (F.y (F.T k + j)) -
        P.derivative.eval (F.y (F.T k + j)) * (Z (F.T k + j) - F.y (F.T k + j)))
      hC hσ hθ0 hθ hμ0 hμκ hθκ hμ1
      (fun i hi => by
        have e1 := hZ (F.T k + i)
        have e2 := F.y_rec k i (by omega)
        change Z (F.T k + i + 2) - F.y (F.T k + i + 2) = _
        simp only [← Nat.add_assoc]
        rw [e1, e2]
        ring)
      (fun i _ hn => hq (F.T k + i + 1) hn)
      (fun i hi => F.s_rec k i (by omega)) (fun i hi => F.s_le k i hi)
      (fun i hi => F.slope_le k i (by omega)) (F.p_one k)
      (fun i hi => F.p_rec k i (by omega)) (fun i hi => F.p_le k i (by omega))
      hk0 hk1 (F.x_nonneg k) (F.X_eq k) (F.r_half k) (F.r_small k) (F.X_small k)
      (F.X_small' k) i hi).2
  have hX0 : ∀ k, 0 ≤ F.X k := by
    intro k
    have := F.x_nonneg k
    rw [F.X_eq]
    positivity
  have hr0 := F.r_nonneg hC hσ hθ0
  have inv : ∀ k, ‖Z (F.T k) - F.y (F.T k)‖ ≤ F.r k ∧
      ‖Z (F.T k + 1) - F.y (F.T k + 1) - F.s k 1 * (Z (F.T k) - F.y (F.T k))‖ ≤ F.x k := by
    intro k
    induction k with
    | zero =>
      rw [F.T_zero]
      exact ⟨h0, h1⟩
    | succ k ih =>
      obtain ⟨b1, b2⟩ := blk k ih.1 ih.2 (F.L k) (Nat.lt_succ_self _)
      rw [← F.T_succ] at b1 b2
      have c1 := b1.trans (F.r_next k)
      refine ⟨c1, ?_⟩
      have c2 := hq (F.T (k + 1)) (c1.trans ((F.r_half _).trans (by norm_num)))
      have c3 : C * ‖Z (F.T (k + 1)) - F.y (F.T (k + 1))‖ ^ 2 ≤ C * F.r (k + 1) ^ 2 := by gcongr
      have e1 : Z (F.T (k + 1) + 1) =
          P.eval (Z (F.T (k + 1))) - b * Z (F.T k + F.L k) := by
        rw [F.T_succ]
        exact hZ (F.T k + F.L k)
      have e2 : Z (F.T (k + 1) + 1) - F.y (F.T (k + 1) + 1) -
          F.s (k + 1) 1 * (Z (F.T (k + 1)) - F.y (F.T (k + 1))) =
          (P.eval (Z (F.T (k + 1))) - P.eval (F.y (F.T (k + 1))) -
            P.derivative.eval (F.y (F.T (k + 1))) * (Z (F.T (k + 1)) - F.y (F.T (k + 1)))) +
          F.E k - b * (Z (F.T k + F.L k) - F.y (F.T k + F.L k) -
            F.p k (F.L k + 1) * (Z (F.T (k + 1)) - F.y (F.T (k + 1)))) := by
        rw [e1, F.y_fold]
        linear_combination (Z (F.T (k + 1)) - F.y (F.T (k + 1))) * F.tangency k
      rw [e2]
      refine (norm_sub_le _ _).trans ?_
      have c4 := norm_add_le (P.eval (Z (F.T (k + 1))) - P.eval (F.y (F.T (k + 1))) -
            P.derivative.eval (F.y (F.T (k + 1))) * (Z (F.T (k + 1)) - F.y (F.T (k + 1)))) (F.E k)
      rw [norm_mul b]
      have c5 := mul_le_mul_of_nonneg_left b2 (norm_nonneg b)
      linarith [F.x_next k]
  intro k
  refine ⟨(inv k).1, (inv k).2, fun i hi => ?_⟩
  have b1 := (blk k (inv k).1 (inv k).2 i hi).1
  have hσi : σ ^ i ≤ σ ^ F.L k := pow_le_pow_right₀ (by linarith) (by omega)
  have g1 := mul_le_mul_of_nonneg_right hσi (hX0 k)
  have g2 : θ ^ (i + 1) * F.r k ≤ 1 * F.r k :=
    mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0 (by linarith)) (hr0 k)
  have g3 : 0 ≤ θ ^ (F.L k + 1) * F.r k := mul_nonneg (pow_nonneg hθ0 _) (hr0 k)
  linarith [F.r_next k]

private theorem FoldChain.eventually_close {P : Polynomial ℂ} {b : ℂ} {C B σ θ κ μ : ℝ}
    (F : FoldChain P b C B σ θ κ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ Z : ℕ → ℂ,
      (∀ k i, i < F.L k + 1 → ‖Z (F.T k + i + 1) - F.y (F.T k + i + 1)‖ ≤ F.r k + F.r (k + 1)) →
      ∀ n ≥ n₀, ‖Z n - F.y n‖ ≤ ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (F.r_tendsto.eventually (gt_mem_nhds (half_pos hε)))
  have loc : ∀ m, ∃ k ≥ K, ∃ i < F.L k + 1, F.T K + m = F.T k + i := by
    intro m
    induction m with
    | zero => exact ⟨K, le_rfl, 0, Nat.succ_pos _, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk, i, hi, h⟩ := ih
      rcases Nat.lt_or_ge (i + 1) (F.L k + 1) with h' | h'
      · exact ⟨k, hk, i + 1, h', by omega⟩
      · refine ⟨k + 1, by omega, 0, Nat.succ_pos _, ?_⟩
        rw [F.T_succ]
        omega
  refine ⟨F.T K + 1, fun Z h n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, hk, i, hi, hm⟩ := loc m
  have e : F.T K + 1 + m = F.T k + i + 1 := by omega
  rw [e]
  linarith [h k i hi, hK k hk, hK (k + 1) (by omega)]

end Chain

section Reduction

private theorem henon_iterate_zero (P : Polynomial ℂ) (b : ℂ) (v : Fin 2 → ℂ) (n : ℕ) :
    (henon P b)^[n] v 0 = (henon P b)^[n + 1] v 1 := by
  rw [Function.iterate_succ_apply']
  simp [henon]

private theorem henon_iterate_rec (P : Polynomial ℂ) (b : ℂ) (v : Fin 2 → ℂ) (n : ℕ) :
    (henon P b)^[n + 2] v 1 =
      P.eval ((henon P b)^[n + 1] v 1) - b * (henon P b)^[n] v 1 := by
  rw [← henon_iterate_zero P b v (n + 1), ← henon_iterate_zero P b v n,
    Function.iterate_succ_apply']
  simp [henon]

/-- A fold chain gives a wandering component of the Hénon-type map. -/
private theorem exists_of_foldChain {P : Polynomial ℂ} {b : ℂ} {C B σ θ κ μ R : ℝ} (hb : b ≠ 0)
    (F : FoldChain P b C B σ θ κ μ) (hC : 0 ≤ C) (hσ : 2 ≤ σ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμκ : 2 * μ ≤ κ) (hθκ : θ ^ 2 ≤ κ)
    (hμ1 : μ ≤ 1)
    (hP : ∀ z h : ℂ, ‖z‖ ≤ B → ‖h‖ ≤ 1 →
      ‖P.eval (z + h) - P.eval z - P.derivative.eval z * h‖ ≤ C * ‖h‖ ^ 2)
    (hR : 0 < R) (hesc : ∀ z, R ≤ ‖z‖ → (2 + ‖b‖) * ‖z‖ ≤ ‖P.eval z‖) :
    existsWanderingComponentRankZero := by
  set f := henon P b with hf
  let v₀ : Fin 2 → ℂ := ![F.y 1, F.y 0]
  set ρ : ℝ := min (F.r 0) (F.x 0 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min F.r_pos (half_pos F.x_pos)
  have hclose : ∀ v ∈ Metric.ball v₀ ρ, ∀ k i, i < F.L k + 1 →
      ‖f^[F.T k + i + 1] v 1 - F.y (F.T k + i + 1)‖ ≤ F.r k + F.r (k + 1) := by
    intro v hv
    have hv' : ‖v - v₀‖ < ρ := by simpa [dist_eq_norm] using hv
    have c0 : ‖v 1 - F.y 0‖ < ρ := (norm_le_pi_norm (v - v₀) 1).trans_lt hv'
    have c1 : ‖v 0 - F.y 1‖ < ρ := (norm_le_pi_norm (v - v₀) 0).trans_lt hv'
    have e1 : f^[1] v 1 = v 0 := (henon_iterate_zero P b v 0).symm
    have hs := F.s_le 0 0 (Nat.succ_pos _)
    have h1 : ‖f^[1] v 1 - F.y 1 - F.s 0 1 * (f^[0] v 1 - F.y 0)‖ ≤ F.x 0 := by
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h2 : ‖F.s 0 1‖ * ‖f^[0] v 1 - F.y 0‖ ≤ 1 * ρ :=
        mul_le_mul (hs.trans (by linarith)) c0.le (norm_nonneg _) zero_le_one
      linarith [min_le_right (F.r 0) (F.x 0 / 2)]
    exact fun k => (F.track hC hσ hθ0 hθ hμ0 hμκ hθκ hμ1 hP (Z := fun n => f^[n] v 1)
      (henon_iterate_rec P b v) (c0.le.trans (min_le_left _ _)) h1 k).2.2
  have hstate : ∀ ε > 0, ∃ n₀, ∀ v ∈ Metric.ball v₀ ρ, ∀ n ≥ n₀,
      ‖f^[n] v 1 - F.y n‖ ≤ ε ∧ ‖f^[n] v 0 - F.y (n + 1)‖ ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := F.eventually_close hε
    refine ⟨n₀, fun v hv n hn => ?_⟩
    have h := hn₀ (fun n => f^[n] v 1) (hclose v hv)
    refine ⟨h n hn, ?_⟩
    rw [hf, henon_iterate_zero P b v n]
    exact h (n + 1) (by omega)
  have hv₀ : v₀ ∈ Metric.ball v₀ ρ := Metric.mem_ball_self hρ0
  have hsub : Metric.ball v₀ ρ ⊆ boundedForwardOrbitSet f := by
    intro v hv
    obtain ⟨n₀, hn₀⟩ := hstate 1 one_pos
    change Bornology.IsBounded (Set.range fun n : ℕ => f^[n] v)
    have hB : 0 ≤ B := (norm_nonneg _).trans (F.y_le 0)
    have hsplit : Set.range (fun n : ℕ => f^[n] v) ⊆
        (fun n : ℕ => f^[n] v) '' Set.Iio n₀ ∪ Metric.closedBall 0 (B + 1) := by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n n₀ with h | h
      · exact Or.inl ⟨n, h, rfl⟩
      · right
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
        obtain ⟨g1, g2⟩ := hn₀ v hv n h
        intro i
        fin_cases i
        · have := norm_le_norm_add_norm_sub' (f^[n] v 0) (F.y (n + 1))
          exact this.trans (add_le_add (F.y_le _) g2)
        · have := norm_le_norm_add_norm_sub' (f^[n] v 1) (F.y n)
          exact this.trans (add_le_add (F.y_le _) g1)
    exact (((Set.finite_Iio n₀).image _).isBounded.union Metric.isBounded_closedBall).subset hsplit
  refine ⟨f, _, isPolynomialAutomorphism_henon P hb,
    isWanderingComponent_of_shrinking (g := henonInv P b) (differentiable_henon P b)
      (continuous_henonInv P b) (henonInv_henon P hb) (henon_henonInv P hb)
      (henon_bound hR hesc) (mem_interior.2 ⟨_, hsub, Metric.isOpen_ball, hv₀⟩) hρ0 ?_ ?_⟩
  · intro ε hε
    obtain ⟨n₀, hn₀⟩ := hstate (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop n₀] with n hn v hv
    obtain ⟨g1, g2⟩ := hn₀ v hv n hn
    obtain ⟨g3, g4⟩ := hn₀ v₀ hv₀ n hn
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro i
    fin_cases i
    · have := norm_sub_le_norm_sub_add_norm_sub (f^[n] v 0) (F.y (n + 1)) (f^[n] v₀ 0)
      rw [norm_sub_rev (F.y (n + 1))] at this
      exact this.trans (by linarith)
    · have := norm_sub_le_norm_sub_add_norm_sub (f^[n] v 1) (F.y n) (f^[n] v₀ 1)
      rw [norm_sub_rev (F.y n)] at this
      exact this.trans (by linarith)
  · intro k hk hlim
    refine F.not_periodic k hk ?_
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hlim (ε / 3) (by positivity)
    obtain ⟨n₀, hn₀⟩ := hstate (ε / 4) (by positivity)
    refine ⟨max n₀ n₁, fun n hn => ?_⟩
    have g1 := (hn₀ v₀ hv₀ n (le_of_max_le_left hn)).1
    have g2 := (hn₀ v₀ hv₀ (n + k) (by have := le_of_max_le_left hn; omega)).1
    have g3 := hn₁ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← Function.iterate_add_apply] at g3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have g4 : ‖f^[n + k] v₀ 1 - f^[n] v₀ 1‖ < ε / 3 :=
      (norm_le_pi_norm (f^[n + k] v₀ - f^[n] v₀) 1).trans_lt g3
    have e : F.y (n + k) - F.y n = (f^[n + k] v₀ 1 - f^[n] v₀ 1) -
        (f^[n + k] v₀ 1 - F.y (n + k)) + (f^[n] v₀ 1 - F.y n) := by ring
    rw [e]
    have g5 := norm_add_le ((f^[n + k] v₀ 1 - f^[n] v₀ 1) - (f^[n + k] v₀ 1 - F.y (n + k)))
      (f^[n] v₀ 1 - F.y n)
    have g6 := norm_sub_le (f^[n + k] v₀ 1 - f^[n] v₀ 1) (f^[n + k] v₀ 1 - F.y (n + k))
    linarith

end Reduction

section PolynomialTools

private theorem exists_escape_radius {P : Polynomial ℂ} (hP : 2 ≤ P.natDegree) (c : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ≤ ‖P.eval z‖ := by
  have hd : 0 < P.divX.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    omega
  have ht : Tendsto (fun z : ℂ => ‖P.divX.eval z‖) (Filter.comap norm atTop) atTop :=
    P.divX.tendsto_norm_atTop hd tendsto_comap
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.1 (ht.eventually_ge_atTop (c + ‖P.coeff 0‖))
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.1 hs
  refine ⟨max R 1, by positivity, fun z hz => ?_⟩
  have h1 : c + ‖P.coeff 0‖ ≤ ‖P.divX.eval z‖ := hsub (hR _ ((le_max_left _ _).trans hz))
  have h2 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have h3 : P.eval z = P.divX.eval z * z + P.coeff 0 := by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp
  have h4 := norm_sub_le_norm_add (P.divX.eval z * z) (P.coeff 0)
  rw [norm_mul] at h4
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg z), norm_nonneg (P.coeff 0)]

private theorem exists_eval_bound (P : Polynomial ℂ) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ B → ‖P.eval z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    P.differentiable.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun z hz =>
    (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)⟩

private theorem exists_quadratic_bound (P : Polynomial ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : ℂ, ‖z‖ ≤ B → ‖h‖ ≤ 1 →
      ‖P.eval (z + h) - P.eval z - P.derivative.eval z * h‖ ≤ C * ‖h‖ ^ 2 := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun z h _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, h₁, H₁⟩ := hp
    obtain ⟨C₂, h₂, H₂⟩ := hq
    refine ⟨C₁ + C₂, by positivity, fun z h hz hh => ?_⟩
    have e : (p + q).eval (z + h) - (p + q).eval z - (Polynomial.derivative (p + q)).eval z * h =
        (p.eval (z + h) - p.eval z - p.derivative.eval z * h) +
          (q.eval (z + h) - q.eval z - q.derivative.eval z * h) := by
      simp only [Polynomial.eval_add, Polynomial.derivative_add]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [H₁ z h hz hh, H₂ z h hz hh]
  | monomial n a ih =>
    obtain ⟨C₁, h₁, H₁⟩ := ih
    set p : Polynomial ℂ := Polynomial.C a * Polynomial.X ^ n with hp
    obtain ⟨M, hM0, hM⟩ := exists_eval_bound p.derivative B
    refine ⟨B * C₁ + (C₁ + M), by positivity, fun z h hz hh => ?_⟩
    have hpX : Polynomial.C a * Polynomial.X ^ (n + 1) = p * Polynomial.X := by
      rw [hp, pow_succ, mul_assoc]
    have e : (p * Polynomial.X).eval (z + h) - (p * Polynomial.X).eval z -
        (Polynomial.derivative (p * Polynomial.X)).eval z * h =
        z * (p.eval (z + h) - p.eval z - p.derivative.eval z * h) +
          h * ((p.eval (z + h) - p.eval z - p.derivative.eval z * h) +
            p.derivative.eval z * h) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add]
      ring
    rw [hpX, e]
    have k1 := H₁ z h hz hh
    have k2 := hM z hz
    have k3 : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul h]
    have k4 := norm_add_le (p.eval (z + h) - p.eval z - p.derivative.eval z * h)
      (p.derivative.eval z * h)
    rw [norm_mul (p.derivative.eval z)] at k4
    have k5 := mul_le_mul_of_nonneg_right k2 (norm_nonneg h)
    have k6 := mul_le_mul_of_nonneg_left k3 h₁
    have k7 : ‖h‖ * (C₁ * ‖h‖ ^ 2 + M * ‖h‖) ≤ (C₁ + M) * ‖h‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right k6 (norm_nonneg h)]
    have k8 := mul_le_mul_of_nonneg_left (k4.trans (add_le_add k1 k5)) (norm_nonneg h)
    have k9 := mul_le_mul hz k1 (norm_nonneg _) hB
    linarith

private theorem exists_antiderivative (q : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Polynomial.derivative Q = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P + Q, Polynomial.derivative_add⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

private theorem lift_approx {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {K ε : ℝ}
    (hK : 0 ≤ K) {q : Polynomial ℝ} (hq : ∀ x ∈ Set.Icc (-K) K, |q.eval x - g' x| ≤ ε) :
    ∃ Q : Polynomial ℝ, Polynomial.derivative Q = q ∧
      ∀ x ∈ Set.Icc (-K) K, |Q.eval x - g x| ≤ ε * K := by
  obtain ⟨Q₀, hQ₀⟩ := exists_antiderivative q
  refine ⟨Q₀ + Polynomial.C (g 0 - Q₀.eval 0), by simp [hQ₀], fun x hx => ?_⟩
  have hd : ∀ y ∈ Set.Icc (-K) K, HasDerivWithinAt (fun y => Q₀.eval y - g y)
      (q.eval y - g' y) (Set.Icc (-K) K) y := by
    intro y _
    have := Q₀.hasDerivAt y
    rw [hQ₀] at this
    exact (this.sub (hg y)).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Set.Icc (-K) K := ⟨by linarith, hK⟩
  have h := (convex_Icc (-K) K).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => hq y hy) h0 hx
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hq 0 h0)
  have hx' : |x| ≤ K := abs_le.2 hx
  simp only [Real.norm_eq_abs, sub_zero] at h
  have e : (Q₀ + Polynomial.C (g 0 - Q₀.eval 0)).eval x - g x =
      Q₀.eval x - g x - (Q₀.eval 0 - g 0) := by
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    ring
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hx' hε)

/-- Polynomials are dense in `C²` on a compact interval. -/
private theorem exists_polynomial_near {g g' g'' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (hc : Continuous g'') {K ε : ℝ} (hK : 1 ≤ K)
    (hε : 0 < ε) :
    ∃ Q : Polynomial ℝ, ∀ x ∈ Set.Icc (-K) K, |Q.eval x - g x| ≤ ε ∧
      |Q.derivative.eval x - g' x| ≤ ε ∧ |Q.derivative.derivative.eval x - g'' x| ≤ ε := by
  have hK0 : 0 < K := by linarith
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-K) K g'' hc.continuousOn
    (ε / K ^ 2) (by positivity)
  obtain ⟨Q₁, hQ₁, h₁⟩ := lift_approx hg' hK0.le (fun x hx => (hq x hx).le)
  obtain ⟨Q, hQ, h₂⟩ := lift_approx hg hK0.le h₁
  have e1 : ε / K ^ 2 * K * K = ε := by field_simp
  have e2 : ε / K ^ 2 * K ≤ ε := by
    have : ε / K ^ 2 * K = ε / K := by field_simp
    rw [this]
    exact div_le_self hε.le hK
  have e3 : ε / K ^ 2 ≤ ε := div_le_self hε.le (one_le_pow₀ hK)
  refine ⟨Q, fun x hx => ⟨(h₂ x hx).trans_eq e1, ?_, ?_⟩⟩
  · rw [hQ]
    exact (h₁ x hx).trans e2
  · rw [hQ, hQ₁]
    exact (hq x hx).le.trans e3

end PolynomialTools

section RealTools

private theorem lip_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {s : Set ℝ}
    (hs : Convex ℝ s) {K : ℝ} (h : ∀ x ∈ s, |f' x| ≤ K) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x| ≤ K * |y - x| :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _ => (hf z).hasDerivWithinAt) h hx hy

private theorem taylor_two {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {s : Set ℝ} (hs : Convex ℝ s) {k ε : ℝ}
    (h : ∀ x ∈ s, |f'' x - 2 * k| ≤ ε) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - f' x * (y - x) - k * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 := by
  have hsub : Set.uIcc x y ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs.segment_subset hx hy
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h x hx)
  have h1 : ∀ z ∈ Set.uIcc x y, |f' z - f' x - 2 * k * (z - x)| ≤ ε * |y - x| := by
    intro z hz
    have hd : ∀ w, HasDerivAt (fun w => f' w - 2 * k * w) (f'' w - 2 * k) w := fun w =>
      ((hf' w).fun_sub ((hasDerivAt_id' w).const_mul (2 * k))).congr_deriv (by ring)
    have := lip_of_deriv hd hs h hx (hsub hz)
    have e : f' z - f' x - 2 * k * (z - x) = f' z - 2 * k * z - (f' x - 2 * k * x) := by ring
    rw [e]
    exact this.trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hz) hε)
  have hd : ∀ w, HasDerivAt (fun w => f w - f' x * w - k * (w - x) ^ 2)
      (f' w - f' x - 2 * k * (w - x)) w := by
    intro w
    refine (((hf w).fun_sub ((hasDerivAt_id' w).const_mul (f' x))).fun_sub
      ((((hasDerivAt_id' w).sub_const x).fun_pow 2).const_mul k)).congr_deriv ?_
    norm_num
    ring
  have h3 := lip_of_deriv hd (convex_uIcc x y) h1 Set.left_mem_uIcc Set.right_mem_uIcc
  have e : f y - f x - f' x * (y - x) - k * (y - x) ^ 2 =
      f y - f' x * y - k * (y - x) ^ 2 - (f x - f' x * x - k * (x - x) ^ 2) := by ring
  rw [e]
  refine h3.trans_eq ?_
  rw [mul_assoc, abs_mul_abs_self, sq]

/-- Difference quotients of a nearly affine function on two pairs of points are close. -/
private theorem cross_diff {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {s : Set ℝ} (hs : Convex ℝ s) {ε : ℝ}
    (h : ∀ x ∈ s, |f'' x| ≤ ε) {x y u v : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hu : u ∈ s) (hv : v ∈ s) :
    |(f y - f x) * (v - u) - (f v - f u) * (y - x)| ≤
      ε * (|x - u| + |y - v|) * |y - x| * |v - u| := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h x hx)
  have hd : ∀ r, HasDerivAt
      (fun r => f (x + r * (y - x)) * (v - u) - f (u + r * (v - u)) * (y - x))
      ((f' (x + r * (y - x)) - f' (u + r * (v - u))) * ((y - x) * (v - u))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => x + r * (y - x)) (y - x) r := by
      simpa using ((hasDerivAt_id' r).mul_const (y - x)).const_add x
    have h2 : HasDerivAt (fun r : ℝ => u + r * (v - u)) (v - u) r := by
      simpa using ((hasDerivAt_id' r).mul_const (v - u)).const_add u
    have h3 : HasDerivAt (fun r : ℝ => f (x + r * (y - x))) _ r := (hf _).comp r h1
    have h4 : HasDerivAt (fun r : ℝ => f (u + r * (v - u))) _ r := (hf _).comp r h2
    exact ((h3.mul_const (v - u)).fun_sub (h4.mul_const (y - x))).congr_deriv (by ring)
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |(f' (x + r * (y - x)) - f' (u + r * (v - u))) * ((y - x) * (v - u))| ≤
        ε * (|x - u| + |y - v|) * |y - x| * |v - u| := by
    intro r hr
    have m1 : x + r * (y - x) ∈ s := by
      have := hs hx hy (sub_nonneg.2 hr.2) hr.1 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    have m2 : u + r * (v - u) ∈ s := by
      have := hs hu hv (sub_nonneg.2 hr.2) hr.1 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    have h1 := lip_of_deriv hf' hs h m2 m1
    have h2 : |x + r * (y - x) - (u + r * (v - u))| ≤ |x - u| + |y - v| := by
      have e : x + r * (y - x) - (u + r * (v - u)) = (1 - r) * (x - u) + r * (y - v) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1]
      nlinarith [abs_nonneg (x - u), abs_nonneg (y - v), hr.1, hr.2]
    rw [abs_mul, abs_mul, mul_assoc (ε * _)]
    exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hε)) (by positivity)
  have h3 := lip_of_deriv hd (convex_Icc 0 1) hb (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel, sub_zero, abs_one, mul_one] at h3
  have e : (f y - f x) * (v - u) - (f v - f u) * (y - x) =
      f y * (v - u) - f v * (y - x) - (f x * (v - u) - f u * (y - x)) := by ring
  rw [e]
  exact h3

/-- A bounded sequence with `a j ≤ (a (j + 1) + c) / 2` is bounded by `c`. -/
private theorem le_of_half_step {a : ℕ → ℝ} {c M : ℝ} (hM : ∀ j, a j ≤ M)
    (h : ∀ j, a j ≤ (a (j + 1) + c) / 2) (j : ℕ) : a j ≤ c := by
  have h1 : ∀ k : ℕ, ∀ j, a j ≤ c + (1 / 2) ^ k * |M - c| := by
    intro k
    induction k with
    | zero =>
      intro j
      have := hM j
      have := le_abs_self (M - c)
      simp only [pow_zero, one_mul]
      linarith
    | succ k ih =>
      intro j
      have h2 := h j
      have h3 := ih (j + 1)
      rw [pow_succ]
      linarith
  have h2 : Tendsto (fun k : ℕ => c + (1 / 2 : ℝ) ^ k * |M - c|) atTop (𝓝 (c + 0 * |M - c|)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _
  have h3 := ge_of_tendsto' h2 fun k => h1 k j
  simpa using h3

end RealTools

section Model

/-- Digits: a fine grid of slope `10 ^ 14`, and two digits of slopes `25 * 10 ^ 10` and
`2 * 10 ^ 12`. -/
private abbrev Dig : Type := Set.Icc (-28000000000000 : ℤ) 28000000000000 ⊕ Bool

/-- The centre of a digit interval. -/
private noncomputable def ctr : Dig → ℝ
  | .inl j => (j.1 : ℝ) / 40000000000000
  | .inr k => if k then 17 / 20 else 4 / 5

/-- The slope on a digit interval. -/
private noncomputable def slo : Dig → ℝ
  | .inl _ => 100000000000000
  | .inr k => if k then 2000000000000 else 250000000000

/-- The centre of a fold interval. -/
private noncomputable def fctr (i : Fin 80) : ℝ := -(4 / 5) - ((i.1 : ℝ) + 1) / 500

/-- Symbols of an itinerary: a digit, a fold, or a prescribed position. -/
private inductive Sym
  | dig (a : Dig)
  | fold (i : Fin 80)
  | pin (u : ℝ)

/-- A family of functions that is nearly affine on the digit intervals and nearly quadratic, with
critical value close to `t i`, on the `i`-th fold interval. -/
private structure Model where
  F : (Fin 80 → ℝ) → ℝ → ℝ
  F' : (Fin 80 → ℝ) → ℝ → ℝ
  F'' : (Fin 80 → ℝ) → ℝ → ℝ
  hF : ∀ t x, HasDerivAt (F t) (F' t x) x
  hF' : ∀ t x, HasDerivAt (F' t) (F'' t x) x
  dig_zero : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ a x, |x - ctr a| ≤ 11 / 10 / slo a →
    |F t x - slo a * (x - ctr a)| ≤ 1 / 10 ^ 40
  dig_one : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ a x, |x - ctr a| ≤ 11 / 10 / slo a →
    |F' t x - slo a| ≤ 1 / 10 ^ 40
  dig_two : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ a x, |x - ctr a| ≤ 11 / 10 / slo a → |F'' t x| ≤ 1 / 10 ^ 40
  fold_zero : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ i x, |x - fctr i| ≤ 1 / 2000 →
    |F t x - (t i + 2000 * (x - fctr i) ^ 2)| ≤ 1 / 10 ^ 40
  fold_one : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ i x, |x - fctr i| ≤ 1 / 2000 →
    |F' t x - 4000 * (x - fctr i)| ≤ 1 / 10 ^ 40
  fold_two : ∀ t, ‖t‖ ≤ 1 / 2 → ∀ i x, |x - fctr i| ≤ 1 / 2000 → |F'' t x - 4000| ≤ 1 / 10 ^ 40
  dig_zero_sub : ∀ t t', ∀ a x, |x - ctr a| ≤ 11 / 10 / slo a →
    |F t x - F t' x| ≤ 1 / 10 ^ 40 * ‖t - t'‖
  dig_one_sub : ∀ t t', ∀ a x, |x - ctr a| ≤ 11 / 10 / slo a →
    |F' t x - F' t' x| ≤ 1 / 10 ^ 40 * ‖t - t'‖
  fold_zero_sub : ∀ t t', ∀ i x, |x - fctr i| ≤ 1 / 2000 →
    |F t x - F t' x - (t i - t' i)| ≤ 1 / 10 ^ 40 * ‖t - t'‖
  fold_one_sub : ∀ t t', ∀ i x, |x - fctr i| ≤ 1 / 2000 →
    |F' t x - F' t' x| ≤ 1 / 10 ^ 40 * ‖t - t'‖
  poly : (Fin 80 → ℝ) → Polynomial ℝ
  poly_zero : ∀ t x, (poly t).eval x = F t x
  poly_one : ∀ t x, (poly t).derivative.eval x = F' t x
  poly_two : ∀ t x, (poly t).derivative.derivative.eval x = F'' t x
  quad : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖t‖ ≤ 1 / 2 → ∀ z h : ℂ, ‖z‖ ≤ 1 → ‖h‖ ≤ 1 →
    ‖((poly t).map Complex.ofRealHom).eval (z + h) - ((poly t).map Complex.ofRealHom).eval z -
      ((poly t).map Complex.ofRealHom).derivative.eval z * h‖ ≤ C * ‖h‖ ^ 2

private theorem slo_ge (a : Dig) : 250000000000 ≤ slo a := by
  rcases a with j | k
  · norm_num [slo]
  · cases k <;> norm_num [slo]

private theorem slo_le (a : Dig) : slo a ≤ 100000000000000 := by
  rcases a with j | k
  · norm_num [slo]
  · cases k <;> norm_num [slo]

private theorem rad_le (a : Dig) : 11 / 10 / slo a ≤ 11 / 1000000000 := by
  have := slo_ge a
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem ctr_mem (a : Dig) : -(7 / 10) ≤ ctr a ∧ ctr a ≤ 9 / 10 := by
  rcases a with ⟨j, hj⟩ | k
  · have h1 : (-28000000000000 : ℝ) ≤ j := by exact_mod_cast hj.1
    have h2 : (j : ℝ) ≤ 28000000000000 := by exact_mod_cast hj.2
    simp only [ctr]
    constructor <;> linarith
  · cases k <;> norm_num [ctr]

private theorem fctr_mem (i : Fin 80) : -(24 / 25) ≤ fctr i ∧ fctr i ≤ -(401 / 500) := by
  have h1 : (i.1 : ℝ) ≤ 79 := by exact_mod_cast Nat.le_of_lt_succ i.2
  have h2 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  simp only [fctr]
  constructor <;> linarith

/-- The admissible states at a symbol: position, stable slope, unstable slope. -/
private def Box : Sym → ℝ × ℝ × ℝ → Prop
  | .dig a, v => |v.1 - ctr a| ≤ 11 / 10 / slo a ∧ |v.2.1| ≤ 1 / 200000000000000000000000 ∧
      |v.2.2| ≤ 1 / 200000000000
  | .fold i, v => |v.1 - fctr i| ≤ 1 / 2000 ∧ v.2.1 = 0 ∧ v.2.2 = 0
  | .pin u, v => v.1 = u ∧ v.2.1 = 0 ∧ v.2.2 = 0

/-- Bounds that hold at every symbol. -/
private def Gen (v : ℝ × ℝ × ℝ) : Prop :=
  |v.1| ≤ 1 ∧ |v.2.1| ≤ 1 / 200000000000000000000000 ∧ |v.2.2| ≤ 1 / 200000000000

/-- Prescribed positions lie in `[-1, 1]`. -/
private def Adm (ω : ℤ → Sym) : Prop := ∀ n u, ω n = .pin u → |u| ≤ 1

private theorem Box.gen {σ : Sym} (hσ : ∀ u, σ = .pin u → |u| ≤ 1) {v : ℝ × ℝ × ℝ}
    (h : Box σ v) : Gen v := by
  cases σ with
  | dig a =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, h2, h3⟩
    have h4 := abs_le.1 (h1.trans (rad_le a))
    have h5 := ctr_mem a
    exact abs_le.2 ⟨by linarith, by linarith⟩
  | fold i =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, by rw [h2]; norm_num, by rw [h3]; norm_num⟩
    have h4 := abs_le.1 h1
    have h5 := fctr_mem i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  | pin u =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [h1]; exact hσ u rfl, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

private theorem isClosed_box (σ : Sym) : IsClosed {v | Box σ v} := by
  have c1 : Continuous fun v : ℝ × ℝ × ℝ => v.1 := continuous_fst
  have c2 : Continuous fun v : ℝ × ℝ × ℝ => v.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun v : ℝ × ℝ × ℝ => v.2.2 := continuous_snd.comp continuous_snd
  cases σ with
  | dig a =>
    exact (isClosed_le (c1.sub continuous_const).abs continuous_const).inter
      ((isClosed_le c2.abs continuous_const).inter (isClosed_le c3.abs continuous_const))
  | fold i =>
    exact (isClosed_le (c1.sub continuous_const).abs continuous_const).inter
      ((isClosed_eq c2 continuous_const).inter (isClosed_eq c3 continuous_const))
  | pin u =>
    exact (isClosed_eq c1 continuous_const).inter
      ((isClosed_eq c2 continuous_const).inter (isClosed_eq c3 continuous_const))

private theorem box_nonempty (σ : Sym) : ∃ v, Box σ v := by
  cases σ with
  | dig a =>
    have := slo_ge a
    refine ⟨(ctr a, 0, 0), ?_, ?_, ?_⟩
    · simp only [sub_self, abs_zero]
      positivity
    · norm_num
    · norm_num
  | fold i => exact ⟨(fctr i, 0, 0), by norm_num, rfl, rfl⟩
  | pin u => exact ⟨(u, 0, 0), rfl, rfl, rfl⟩

private theorem dist_le_iff {v w : ℝ × ℝ × ℝ} {D : ℝ} :
    dist v w ≤ D ↔ |v.1 - w.1| ≤ D ∧ |v.2.1 - w.2.1| ≤ D ∧ |v.2.2 - w.2.2| ≤ D := by
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]

private theorem Gen.dist_le {v w : ℝ × ℝ × ℝ} (hv : Gen v) (hw : Gen w) : dist v w ≤ 2 := by
  obtain ⟨a1, a2, a3⟩ := hv
  obtain ⟨b1, b2, b3⟩ := hw
  refine dist_le_iff.2 ⟨?_, ?_, ?_⟩
  · linarith [abs_sub v.1 w.1]
  · linarith [abs_sub v.2.1 w.2.1]
  · linarith [abs_sub v.2.2 w.2.2]

/-- One step of the iteration that solves for the state at a symbol from the two neighbours. -/
private noncomputable def Model.G (M : Model) (t : Fin 80 → ℝ) :
    Sym → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | .dig a, u, v, w =>
    (v.1 - (M.F t v.1 - w.1 - 1 / 1000000000000 * u.1) / slo a,
      (1 / 1000000000000 + v.2.1 * w.2.1 - v.2.1 * (M.F' t v.1 - slo a)) / slo a,
      (1 + 1 / 1000000000000 * (v.2.2 * u.2.2) - v.2.2 * (M.F' t v.1 - slo a)) / slo a)
  | .fold _, u, v, w => (v.1 - (M.F' t v.1 - w.2.1 - 1 / 1000000000000 * u.2.2) / 4000, 0, 0)
  | .pin x, _, _, _ => (x, 0, 0)

private theorem abs_div_slo {N X S : ℝ} (hS : 250000000000 ≤ S) (h : |N| ≤ X) :
    |N / S| ≤ X / 250000000000 := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < S)]
  exact div_le_div₀ hX h (by norm_num) hS

private theorem Model.G_mem (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {σ : Sym}
    {u v w : ℝ × ℝ × ℝ} (hu : Gen u) (hv : Box σ v) (hw : Gen w) :
    Box σ (M.G t σ u v w) := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨w1, w2, w3⟩ := hw
  cases σ with
  | dig a =>
    obtain ⟨v1, v2, v3⟩ := hv
    have hS := slo_ge a
    have hS0 : 0 < slo a := by linarith
    have e0 := M.dig_zero t ht a v.1 v1
    have e1 := M.dig_one t ht a v.1 v1
    refine ⟨?_, ?_, ?_⟩
    · have e : (M.G t (.dig a) u v w).1 - ctr a =
          (w.1 + 1 / 1000000000000 * u.1 - (M.F t v.1 - slo a * (v.1 - ctr a))) / slo a := by
        simp only [Model.G]
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le] at *
      constructor <;> linarith
    · have h1 : |v.2.1 * w.2.1| ≤
          1 / 200000000000000000000000 * (1 / 200000000000000000000000) := by
        rw [abs_mul]
        exact mul_le_mul v2 w2 (abs_nonneg _) (by norm_num)
      have h2 : |v.2.1 * (M.F' t v.1 - slo a)| ≤ 1 / 200000000000000000000000 * (1 / 10 ^ 40) := by
        rw [abs_mul]
        exact mul_le_mul v2 e1 (abs_nonneg _) (by norm_num)
      refine (abs_div_slo hS (X := 1 / 1000000000000 + 1 / 10 ^ 30) ?_).trans (by norm_num)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · have h1 : |v.2.2 * u.2.2| ≤ 1 / 200000000000 * (1 / 200000000000) := by
        rw [abs_mul]
        exact mul_le_mul v3 u3 (abs_nonneg _) (by norm_num)
      have h2 : |v.2.2 * (M.F' t v.1 - slo a)| ≤ 1 / 200000000000 * (1 / 10 ^ 40) := by
        rw [abs_mul]
        exact mul_le_mul v3 e1 (abs_nonneg _) (by norm_num)
      refine (abs_div_slo hS (X := 1 + 1 / 10 ^ 20) ?_).trans (by norm_num)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  | fold i =>
    obtain ⟨v1, v2, v3⟩ := hv
    have e1 := M.fold_one t ht i v.1 v1
    refine ⟨?_, rfl, rfl⟩
    have e : (M.G t (.fold i) u v w).1 - fctr i =
        (w.2.1 + 1 / 1000000000000 * u.2.2 - (M.F' t v.1 - 4000 * (v.1 - fctr i))) / 4000 := by
      simp only [Model.G]
      ring
    rw [e]
    rw [abs_le] at *
    constructor <;> linarith
  | pin x => exact ⟨rfl, rfl, rfl⟩

private theorem abs_mul_sub_le {a b a' b' A B Da Db : ℝ} (ha : |a| ≤ A) (hb : |b'| ≤ B)
    (hDa : |a - a'| ≤ Da) (hDb : |b - b'| ≤ Db) : |a * b - a' * b'| ≤ A * Db + Da * B := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hDb (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hDa hb (abs_nonneg _) ((abs_nonneg _).trans hDa))

private theorem convex_abs (c r : ℝ) : Convex ℝ {x | |x - c| ≤ r} := by
  have : {x | |x - c| ≤ r} = Metric.closedBall c r := by
    ext x
    simp [Real.dist_eq]
  rw [this]
  exact convex_closedBall c r

private theorem Model.dig_lip (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {a : Dig} {x y : ℝ}
    (hx : |x - ctr a| ≤ 11 / 10 / slo a) (hy : |y - ctr a| ≤ 11 / 10 / slo a) :
    |M.F t y - M.F t x - slo a * (y - x)| ≤ 1 / 10 ^ 40 * |y - x| := by
  have hd : ∀ w, HasDerivAt (fun w => M.F t w - slo a * w) (M.F' t w - slo a) w := fun w =>
    ((M.hF t w).fun_sub ((hasDerivAt_id' w).const_mul (slo a))).congr_deriv (by ring)
  have := lip_of_deriv hd (convex_abs _ _) (fun w hw => M.dig_one t ht a w hw) hx hy
  have e : M.F t y - M.F t x - slo a * (y - x) =
      M.F t y - slo a * y - (M.F t x - slo a * x) := by ring
  rwa [e]

private theorem Model.dig_lip' (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {a : Dig}
    {x y : ℝ} (hx : |x - ctr a| ≤ 11 / 10 / slo a) (hy : |y - ctr a| ≤ 11 / 10 / slo a) :
    |M.F' t y - M.F' t x| ≤ 1 / 10 ^ 40 * |y - x| :=
  lip_of_deriv (M.hF' t) (convex_abs _ _) (fun w hw => M.dig_two t ht a w hw) hx hy

private theorem Model.fold_lip' (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {i : Fin 80}
    {x y : ℝ} (hx : |x - fctr i| ≤ 1 / 2000) (hy : |y - fctr i| ≤ 1 / 2000) :
    |M.F' t y - M.F' t x - 4000 * (y - x)| ≤ 1 / 10 ^ 40 * |y - x| := by
  have hd : ∀ w, HasDerivAt (fun w => M.F' t w - 4000 * w) (M.F'' t w - 4000) w := fun w =>
    ((M.hF' t w).fun_sub ((hasDerivAt_id' w).const_mul 4000)).congr_deriv (by ring)
  have := lip_of_deriv hd (convex_abs _ _) (fun w hw => M.fold_two t ht i w hw) hx hy
  have e : M.F' t y - M.F' t x - 4000 * (y - x) =
      M.F' t y - 4000 * y - (M.F' t x - 4000 * x) := by ring
  rwa [e]

private theorem Model.G_lip (M : Model) {t t' : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) (ht' : ‖t'‖ ≤ 1 / 2)
    {σ : Sym} {u v w u' v' w' : ℝ × ℝ × ℝ} (hv : Box σ v) (hw : Gen w)
    (hu' : Gen u') (hv' : Box σ v') (hw' : Gen w') {D : ℝ}
    (du : dist u u' ≤ D) (dv : dist v v' ≤ D) (dw : dist w w' ≤ D) :
    dist (M.G t σ u v w) (M.G t' σ u' v' w') ≤ D / 2 + 1 / 10 ^ 40 * ‖t - t'‖ := by
  have hD : 0 ≤ D := dist_nonneg.trans dv
  have hT : 0 ≤ ‖t - t'‖ := norm_nonneg _
  rw [dist_le_iff] at du dv dw ⊢
  obtain ⟨du1, du2, du3⟩ := du
  obtain ⟨dv1, dv2, dv3⟩ := dv
  obtain ⟨dw1, dw2, dw3⟩ := dw
  obtain ⟨-, w2, w3⟩ := hw
  obtain ⟨u1', u2', u3'⟩ := hu'
  obtain ⟨w1', w2', w3'⟩ := hw'
  cases σ with
  | dig a =>
    obtain ⟨v1, v2, v3⟩ := hv
    obtain ⟨v1', v2', v3'⟩ := hv'
    have hS := slo_ge a
    have hS0 : 0 < slo a := by linarith
    have e0 := M.dig_lip ht v1' v1
    have e0' := M.dig_zero_sub t t' a v'.1 v1'
    have e1 := M.dig_lip' ht v1' v1
    have e1' := M.dig_one_sub t t' a v'.1 v1'
    have e2 := M.dig_one t' ht' a v'.1 v1'
    have e3 : |M.F' t v.1 - slo a - (M.F' t' v'.1 - slo a)| ≤
        1 / 10 ^ 40 * D + 1 / 10 ^ 40 * ‖t - t'‖ := by
      have e : M.F' t v.1 - slo a - (M.F' t' v'.1 - slo a) =
          M.F' t v.1 - M.F' t v'.1 + (M.F' t v'.1 - M.F' t' v'.1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (e1.trans ?_) e1')
      gcongr
    refine ⟨?_, ?_, ?_⟩
    · have e : (M.G t (.dig a) u v w).1 - (M.G t' (.dig a) u' v' w').1 =
          (w.1 - w'.1 + 1 / 1000000000000 * (u.1 - u'.1) -
            (M.F t v.1 - M.F t v'.1 - slo a * (v.1 - v'.1)) - (M.F t v'.1 - M.F t' v'.1)) /
            slo a := by
        simp only [Model.G]
        field_simp
        ring
      rw [e]
      refine (abs_div_slo hS (X := 2 * D + 1 / 10 ^ 40 * ‖t - t'‖) ?_).trans (by linarith)
      have e0'' : |M.F t v.1 - M.F t v'.1 - slo a * (v.1 - v'.1)| ≤ 1 / 10 ^ 40 * D :=
        e0.trans (by gcongr)
      rw [abs_le] at *
      constructor <;> linarith
    · have e : (M.G t (.dig a) u v w).2.1 - (M.G t' (.dig a) u' v' w').2.1 =
          (v.2.1 * w.2.1 - v'.2.1 * w'.2.1 - (v.2.1 * (M.F' t v.1 - slo a) -
            v'.2.1 * (M.F' t' v'.1 - slo a))) / slo a := by
        simp only [Model.G]
        ring
      rw [e]
      refine (abs_div_slo hS (X := 2 * D + 1 / 10 ^ 40 * ‖t - t'‖) ?_).trans (by linarith)
      have h1 := abs_mul_sub_le v2 w2' dv2 dw2
      have h2 := abs_mul_sub_le v2 e2 dv2 e3
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · have e : (M.G t (.dig a) u v w).2.2 - (M.G t' (.dig a) u' v' w').2.2 =
          (1 / 1000000000000 * (v.2.2 * u.2.2 - v'.2.2 * u'.2.2) - (v.2.2 * (M.F' t v.1 - slo a) -
            v'.2.2 * (M.F' t' v'.1 - slo a))) / slo a := by
        simp only [Model.G]
        ring
      rw [e]
      refine (abs_div_slo hS (X := 2 * D + 1 / 10 ^ 40 * ‖t - t'‖) ?_).trans (by linarith)
      have h1 := abs_mul_sub_le v3 u3' dv3 du3
      have h2 := abs_mul_sub_le v3 e2 dv3 e3
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  | fold i =>
    obtain ⟨v1, v2, v3⟩ := hv
    obtain ⟨v1', v2', v3'⟩ := hv'
    have e1 := M.fold_lip' ht v1' v1
    have e1' := M.fold_one_sub t t' i v'.1 v1'
    refine ⟨?_, ?_, ?_⟩
    · have e : (M.G t (.fold i) u v w).1 - (M.G t' (.fold i) u' v' w').1 =
          (w.2.1 - w'.2.1 + 1 / 1000000000000 * (u.2.2 - u'.2.2) -
            (M.F' t v.1 - M.F' t v'.1 - 4000 * (v.1 - v'.1)) - (M.F' t v'.1 - M.F' t' v'.1)) /
            4000 := by
        simp only [Model.G]
        ring
      have e1'' : |M.F' t v.1 - M.F' t v'.1 - 4000 * (v.1 - v'.1)| ≤ 1 / 10 ^ 40 * D :=
        e1.trans (by gcongr)
      rw [e]
      rw [abs_le] at *
      constructor <;> linarith
    · simp only [Model.G, sub_self, abs_zero]
      positivity
    · simp only [Model.G, sub_self, abs_zero]
      positivity
  | pin x =>
    simp only [Model.G, sub_self, abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩

/-- A sequence of states that solves the equations of the itinerary `ω` at the parameter `t`. -/
private def Model.Sol (M : Model) (t : Fin 80 → ℝ) (ω : ℤ → Sym) (v : ℤ → ℝ × ℝ × ℝ) : Prop :=
  (∀ n, Box (ω n) (v n)) ∧ ∀ n, M.G t (ω n) (v (n - 1)) (v n) (v (n + 1)) = v n

private theorem Model.Sol.gen {M : Model} {t : Fin 80 → ℝ} {ω : ℤ → Sym} {v : ℤ → ℝ × ℝ × ℝ}
    (h : M.Sol t ω v) (hω : Adm ω) (n : ℤ) : Gen (v n) :=
  (h.1 n).gen (hω n)

private theorem Model.exists_sol (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {ω : ℤ → Sym}
    (hω : Adm ω) : ∃ v, M.Sol t ω v := by
  choose y₀ hy₀ using fun n => box_nonempty (ω n)
  let Y : ℕ → ℤ → ℝ × ℝ × ℝ :=
    fun j => Nat.rec y₀ (fun _ y n => M.G t (ω n) (y (n - 1)) (y n) (y (n + 1))) j
  have hY : ∀ j n, Y (j + 1) n = M.G t (ω n) (Y j (n - 1)) (Y j n) (Y j (n + 1)) :=
    fun _ _ => rfl
  have hYS : ∀ j n, Box (ω n) (Y j n) := by
    intro j
    induction j with
    | zero => exact hy₀
    | succ j ih =>
      intro n
      rw [hY]
      exact M.G_mem ht ((ih _).gen (hω _)) (ih n) ((ih _).gen (hω _))
  have hYG : ∀ j n, Gen (Y j n) := fun j n => (hYS j n).gen (hω n)
  have hstep : ∀ j n, dist (Y j n) (Y (j + 1) n) ≤ 2 * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => exact fun n => by simpa using (hYG 0 n).dist_le (hYG 1 n)
    | succ j ih =>
      intro n
      rw [hY j n, hY (j + 1) n]
      refine (M.G_lip ht ht (hYS j n) (hYG j (n + 1)) (hYG (j + 1) (n - 1)) (hYS (j + 1) n)
        (hYG (j + 1) (n + 1)) (ih _) (ih _) (ih _)).trans_eq ?_
      rw [sub_self, norm_zero, pow_succ]
      ring
  have hcau : ∀ n, CauchySeq fun j => Y j n :=
    fun n => cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun j => hstep j n
  choose y hy using fun n => cauchySeq_tendsto_of_complete (hcau n)
  have hyS : ∀ n, Box (ω n) (y n) := fun n =>
    (isClosed_box (ω n)).mem_of_tendsto (hy n) (Eventually.of_forall fun j => hYS j n)
  have hyG : ∀ n, Gen (y n) := fun n => (hyS n).gen (hω n)
  have hrate : ∀ j n, dist (Y j n) (y n) ≤ 4 * (1 / 2) ^ j := fun j n =>
    (dist_le_of_le_geometric_of_tendsto (1 / 2) 2 (by norm_num) (fun j => hstep j n) (hy n)
      j).trans_eq (by ring)
  refine ⟨y, hyS, fun n => ?_⟩
  refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 (hy n))
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ => 4 * (1 / 2 : ℝ) ^ j / 2 + 1 / 10 ^ 40 * ‖t - t‖) atTop
      (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4).div_const 2
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [hY]
  exact M.G_lip ht ht (hYS _ _) (hYG _ _) (hyG _) (hyS _) (hyG _) (hrate j _) (hrate j _)
    (hrate j _)

private theorem Model.sol_dist (M : Model) {t t' : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2)
    (ht' : ‖t'‖ ≤ 1 / 2) {ω ω' : ℤ → Sym} (hω : Adm ω) (hω' : Adm ω')
    {v v' : ℤ → ℝ × ℝ × ℝ} (h : M.Sol t ω v) (h' : M.Sol t' ω' v') (k : ℕ) :
    ∀ n : ℤ, (∀ m : ℤ, |m - n| ≤ (k : ℤ) → ω m = ω' m) →
      dist (v n) (v' n) ≤ 2 * (1 / 2) ^ k + 2 / 10 ^ 40 * ‖t - t'‖ := by
  have hT : 0 ≤ ‖t - t'‖ := norm_nonneg _
  induction k with
  | zero =>
    intro n _
    have := (h.gen hω n).dist_le (h'.gen hω' n)
    simp only [pow_zero, mul_one]
    have : 0 ≤ 2 / 10 ^ 40 * ‖t - t'‖ := by positivity
    linarith
  | succ k ih =>
    intro n hn
    have hn' : ∀ i : ℤ, |i - n| ≤ 1 → dist (v i) (v' i) ≤
        2 * (1 / 2) ^ k + 2 / 10 ^ 40 * ‖t - t'‖ := by
      intro i hi
      refine ih i fun m hm => hn m ?_
      rw [abs_le] at *
      push_cast
      constructor <;> linarith [hi.1, hi.2, hm.1, hm.2]
    have h0 : ω n = ω' n := hn n (by rw [sub_self, abs_zero]; positivity)
    have hB := h'.1 n
    rw [← h0] at hB
    rw [← h.2 n, ← h'.2 n, ← h0]
    refine (M.G_lip ht ht' (h.1 n) (h.gen hω _) (h'.gen hω' _) hB (h'.gen hω' _)
      (hn' _ (by simp)) (hn' _ (by simp)) (hn' _ (by simp))).trans_eq ?_
    rw [pow_succ]
    ring

private theorem Model.Sol.eq_dig {M : Model} {t : Fin 80 → ℝ} {ω : ℤ → Sym} {v : ℤ → ℝ × ℝ × ℝ}
    (h : M.Sol t ω v) {n : ℤ} {a : Dig} (hn : ω n = .dig a) :
    (v (n + 1)).1 + 1 / 1000000000000 * (v (n - 1)).1 = M.F t (v n).1 ∧
      (v n).2.1 * (M.F' t (v n).1 - (v (n + 1)).2.1) = 1 / 1000000000000 ∧
      (v n).2.2 * (M.F' t (v n).1 - 1 / 1000000000000 * (v (n - 1)).2.2) = 1 := by
  have hS := slo_ge a
  have hS0 : slo a ≠ 0 := by linarith
  have h1 := h.2 n
  rw [hn] at h1
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg (fun z => z.2.1) h1
  have e3 := congrArg (fun z => z.2.2) h1
  simp only [Model.G] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · have : (M.F t (v n).1 - (v (n + 1)).1 - 1 / 1000000000000 * (v (n - 1)).1) / slo a = 0 := by
      linarith
    rcases div_eq_zero_iff.1 this with h2 | h2
    · linarith
    · exact absurd h2 hS0
  · rw [div_eq_iff hS0] at e2
    linarith
  · rw [div_eq_iff hS0] at e3
    linarith

private theorem Model.Sol.eq_fold {M : Model} {t : Fin 80 → ℝ} {ω : ℤ → Sym} {v : ℤ → ℝ × ℝ × ℝ}
    (h : M.Sol t ω v) {n : ℤ} {i : Fin 80} (hn : ω n = .fold i) :
    M.F' t (v n).1 = (v (n + 1)).2.1 + 1 / 1000000000000 * (v (n - 1)).2.2 := by
  have h1 := h.2 n
  rw [hn] at h1
  have e1 := congrArg Prod.fst h1
  simp only [Model.G] at e1
  linarith

end Model

section HalfOrbits

/-- A solution of `A x (j + 2) + B x j = F (x (j + 1))` along the digits `a 1, …, a N`. -/
private structure Model.HO (M : Model) (t : Fin 80 → ℝ) (A B : ℝ) (a : ℕ → Dig) (N : ℕ)
    (x : ℕ → ℝ) : Prop where
  bd : ∀ j, |x j| ≤ 1
  mem : ∀ j < N, |x (j + 1) - ctr (a (j + 1))| ≤ 11 / 10 / slo (a (j + 1))
  eq : ∀ j < N, A * x (j + 2) + B * x j = M.F t (x (j + 1))

variable {M : Model} {t : Fin 80 → ℝ} {A B : ℝ} {a : ℕ → Dig} {N : ℕ} {x x' w w' : ℕ → ℝ}

private theorem Model.HO.mono (h : M.HO t A B a N x) {k : ℕ} (hk : k ≤ N) {a' : ℕ → Dig}
    (ha : ∀ j < k, a' (j + 1) = a (j + 1)) : M.HO t A B a' k x where
  bd := h.bd
  mem j hj := by
    rw [ha j hj]
    exact h.mem j (by omega)
  eq j hj := h.eq j (by omega)

private theorem Model.HO.step (ht : ‖t‖ ≤ 1 / 2) (h : M.HO t A B a N x) (h' : M.HO t A B a N x')
    {j : ℕ} (hj : j < N) :
    |A * (x' (j + 2) - x (j + 2)) + B * (x' j - x j) -
        slo (a (j + 1)) * (x' (j + 1) - x (j + 1))| ≤ 1 / 10 ^ 40 * |x' (j + 1) - x (j + 1)| := by
  have h1 := M.dig_lip ht (h.mem j hj) (h'.mem j hj)
  rw [← h.eq j hj, ← h'.eq j hj] at h1
  have e : A * (x' (j + 2) - x (j + 2)) + B * (x' j - x j) -
      slo (a (j + 1)) * (x' (j + 1) - x (j + 1)) =
      A * x' (j + 2) + B * x' j - (A * x (j + 2) + B * x j) -
      slo (a (j + 1)) * (x' (j + 1) - x (j + 1)) := by ring
  rwa [e]

private theorem step_abs (hA : 0 ≤ A) (hB : 0 ≤ B) {S p q r : ℝ} (hS : 250000000000 ≤ S)
    (h : |A * r + B * p - S * q| ≤ 1 / 10 ^ 40 * |q|) :
    99999999 * |q| ≤ A * |r| + B * |p| := by
  have h1 : |S * q| ≤ |A * r + B * p| + 1 / 10 ^ 40 * |q| := by
    have := abs_sub_abs_le_abs_sub (S * q) (A * r + B * p)
    rw [abs_sub_comm (S * q)] at this
    linarith
  have h2 := abs_add_le (A * r) (B * p)
  rw [abs_mul A, abs_mul B, abs_of_nonneg hA, abs_of_nonneg hB] at h2
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ S)] at h1
  have h3 := mul_le_mul_of_nonneg_right hS (abs_nonneg q)
  linarith [abs_nonneg q]

private theorem Model.HO.decay (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (h0 : x 0 = x' 0) :
    ∀ j ≤ N, |x' j - x j| ≤ A / 50000000 * |x' (j + 1) - x (j + 1)| := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0, sub_self, abs_zero]
    positivity
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := step_abs hA.le hB.le (slo_ge _) (h.step ht h' (j := j) (by omega))
    have h3 : B * |x' j - x j| ≤ |x' (j + 1) - x (j + 1)| := by
      have h4 : A / 50000000 * |x' (j + 1) - x (j + 1)| ≤ 1 * |x' (j + 1) - x (j + 1)| := by
        gcongr
        linarith
      have h5 : B * |x' j - x j| ≤ 1 * |x' j - x j| := by gcongr
      linarith
    change _ ≤ A / 50000000 * |x' (j + 2) - x (j + 2)|
    have h6 : 0 ≤ A * |x' (j + 2) - x (j + 2)| := by positivity
    have h7 := abs_nonneg (x' (j + 1) - x (j + 1))
    linarith

private theorem Model.HO.two_ends (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (k : ℕ) :
    ∀ j, k ≤ j → j + k ≤ N + 1 → |x' j - x j| ≤ 2 * (1 / 2) ^ k := by
  induction k with
  | zero =>
    intro j _ _
    have := h.bd j
    have := h'.bd j
    simp only [pow_zero, mul_one]
    linarith [abs_sub (x' j) (x j)]
  | succ k ih =>
    intro j hj hj'
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := ih i (by omega) (by omega)
    have h2 := ih (i + 2) (by omega) (by omega)
    have h3 := step_abs hA.le hB.le (slo_ge _) (h.step ht h' (j := i) (by omega))
    have h4 : A * |x' (i + 2) - x (i + 2)| ≤ 1 * |x' (i + 2) - x (i + 2)| := by gcongr
    have h5 : B * |x' i - x i| ≤ 1 * |x' i - x i| := by gcongr
    have h6 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [pow_succ]
    linarith

private theorem Model.HO.two_ends' (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') {j : ℕ} (hj : j ≤ N) :
    |x' (j + 1) - x (j + 1)| ≤ 2 * ((1 / 2) ^ (j + 1) + (1 / 2) ^ (N - j)) := by
  have p1 : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
  have p2 : (0 : ℝ) < (1 / 2) ^ (N - j) := by positivity
  rcases le_total (j + 1) (N - j) with hk | hk
  · have := h.two_ends ht hA hA1 hB hB1 h' (j + 1) (j + 1) le_rfl (by omega)
    linarith
  · have := h.two_ends ht hA hA1 hB hB1 h' (N - j) (j + 1) hk (by omega)
    linarith

/-- The Casoratian of two difference sequences is small. -/
private theorem Model.HO.casoratian (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (h0 : x 0 = x' 0)
    (g : M.HO t A B a N w) (g' : M.HO t A B a N w') (g0 : w 0 = w' 0) :
    ∀ j ≤ N, |(x' j - x j) * (w' (j + 1) - w (j + 1)) - (w' j - w j) * (x' (j + 1) - x (j + 1))| ≤
      1 / 10 ^ 40 * ((1 / 2) ^ j + (1 / 2) ^ (N + 1 - j)) *
        (|x' j - x j| * |w' (j + 1) - w (j + 1)|) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0, g0, sub_self, sub_self, zero_mul, zero_mul, sub_self, abs_zero]
    positivity
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hjN : j < N := by omega
    have c := cross_diff (M.hF t) (M.hF' t) (convex_abs _ _)
      (fun z hz => M.dig_two t ht (a (j + 1)) z hz) (h.mem j hjN) (h'.mem j hjN) (g.mem j hjN)
      (g'.mem j hjN)
    rw [← h.eq j hjN, ← h'.eq j hjN, ← g.eq j hjN, ← g'.eq j hjN] at c
    have d1 := g.two_ends' ht hA hA1 hB hB1 h (j := j) hjN.le
    have d2 := g'.two_ends' ht hA hA1 hB hB1 h' (j := j) hjN.le
    have s1 := h.decay ht hA hA1 hB hB1 h' h0 j hjN.le
    have s2 := g.decay ht hA hA1 hB hB1 g' g0 (j + 1) hj
    change _ ≤ A / 50000000 * |w' (j + 2) - w (j + 2)| at s2
    have e1 : N + 1 - (j + 1) = N - j := by omega
    have e2 : N + 1 - j = N - j + 1 := by omega
    rw [e2] at h1
    rw [e1]
    change |(x' (j + 1) - x (j + 1)) * (w' (j + 2) - w (j + 2)) -
      (w' (j + 1) - w (j + 1)) * (x' (j + 2) - x (j + 2))| ≤ _ * (_ * |w' (j + 2) - w (j + 2)|)
    set X := x' (j + 1) - x (j + 1) with hX
    set W := w' (j + 1) - w (j + 1) with hW
    set u : ℝ := (1 / 2) ^ (j + 1) with hu
    set v : ℝ := (1 / 2) ^ (N - j) with hv
    have hu0 : 0 < u := by positivity
    have hv0 : 0 < v := by positivity
    have e3 : ((1 : ℝ) / 2) ^ j = 2 * u := by rw [hu, pow_succ]; ring
    have e4 : ((1 : ℝ) / 2) ^ (N - j + 1) = v / 2 := by rw [hv, pow_succ]; ring
    rw [e3, e4] at h1
    have key : A * (X * (w' (j + 2) - w (j + 2)) - W * (x' (j + 2) - x (j + 2))) =
        -((A * x' (j + 2) + B * x' j - (A * x (j + 2) + B * x j)) * W -
          (A * w' (j + 2) + B * w' j - (A * w (j + 2) + B * w j)) * X) +
        B * ((x' j - x j) * W - (w' j - w j) * X) := by ring
    have b0 : 0 ≤ |X| * |W| := by positivity
    have b1 : |(A * x' (j + 2) + B * x' j - (A * x (j + 2) + B * x j)) * W -
        (A * w' (j + 2) + B * w' j - (A * w (j + 2) + B * w j)) * X| ≤
        4 / 10 ^ 40 * (u + v) * (|X| * |W|) := by
      refine c.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ b0
      linarith
    have b2 : |B * ((x' j - x j) * W - (w' j - w j) * X)| ≤
        2 / 10 ^ 40 * (u + v) * (|X| * |W|) := by
      rw [abs_mul, abs_of_pos hB]
      have b3 : |x' j - x j| * |W| ≤ |X| * |W| := by
        refine mul_le_mul_of_nonneg_right (s1.trans ?_) (abs_nonneg _)
        nlinarith [abs_nonneg X]
      have b4 : 1 / 10 ^ 40 * (2 * u + v / 2) * (|x' j - x j| * |W|) ≤
          2 / 10 ^ 40 * (u + v) * (|X| * |W|) := by
        refine mul_le_mul (by linarith) b3 (by positivity) (by positivity)
      have b5 := h1.trans b4
      have b6 := mul_le_mul hB1 b5 (abs_nonneg _) zero_le_one
      rwa [one_mul] at b6
    have b7 : A * |X * (w' (j + 2) - w (j + 2)) - W * (x' (j + 2) - x (j + 2))| ≤
        6 / 10 ^ 40 * (u + v) * (|X| * |W|) := by
      have b11 : A * |X * (w' (j + 2) - w (j + 2)) - W * (x' (j + 2) - x (j + 2))| =
          |A * (X * (w' (j + 2) - w (j + 2)) - W * (x' (j + 2) - x (j + 2)))| := by
        rw [abs_mul A, abs_of_pos hA]
      rw [b11, key]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    have b8 : |X| * |W| ≤ A / 50000000 * (|X| * |w' (j + 2) - w (j + 2)|) := by
      have := mul_le_mul_of_nonneg_left s2 (abs_nonneg X)
      linarith
    have b9 : 6 / 10 ^ 40 * (u + v) * (|X| * |W|) ≤
        6 / 10 ^ 40 * (u + v) * (A / 50000000 * (|X| * |w' (j + 2) - w (j + 2)|)) :=
      mul_le_mul_of_nonneg_left b8 (by positivity)
    refine le_of_mul_le_mul_left (b7.trans (b9.trans ?_)) hA
    have b10 : 0 ≤ A * ((u + v) * (|X| * |w' (j + 2) - w (j + 2)|)) := by positivity
    linarith

private theorem Model.HO.diff_ne_zero (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (h0 : x 0 = x' 0)
    (hN : x' (N + 1) - x (N + 1) ≠ 0) (d : ℕ) :
    ∀ j, j + d = N → x' (j + 1) - x (j + 1) ≠ 0 := by
  induction d with
  | zero =>
    rintro j rfl
    exact hN
  | succ d ih =>
    intro j hj h1
    refine ih (j + 1) (by omega) ?_
    have h2 := h.decay ht hA hA1 hB hB1 h' h0 j (by omega)
    have h3 := h.step ht h' (j := j) (by omega)
    rw [h1, abs_zero, mul_zero] at h2
    have h4 : x' j - x j = 0 := abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
    rw [h1, h4, abs_zero, mul_zero, mul_zero, mul_zero, add_zero, sub_zero] at h3
    have h5 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
    exact (mul_eq_zero.1 h5).resolve_left hA.ne'

private theorem add_mul_le {k e : ℝ} (he : 0 ≤ e) (h : k + e ≤ 1 / 2) :
    (k + e) * (1 + 2 * e) ≤ k + 2 * e := by
  have := mul_le_mul_of_nonneg_right h he
  linarith

/-- The ratio of the first and the last difference is almost the same for all pairs. -/
private theorem Model.HO.ratio (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (h0 : x 0 = x' 0)
    (g : M.HO t A B a N w) (g' : M.HO t A B a N w') (g0 : w 0 = w' 0)
    (gN : w' (N + 1) - w (N + 1) ≠ 0) :
    ∀ j ≤ N, |(x' 1 - x 1) * (w' (j + 1) - w (j + 1)) - (w' 1 - w 1) * (x' (j + 1) - x (j + 1))| ≤
      2 / 10 ^ 40 * (1 - (1 / 2) ^ j + (1 / 2) ^ (N - j)) *
        (|w' 1 - w 1| * |x' (j + 1) - x (j + 1)|) := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : (x' 1 - x 1) * (w' (0 + 1) - w (0 + 1)) -
        (w' 1 - w 1) * (x' (0 + 1) - x (0 + 1)) = 0 := by
      rw [zero_add]
      ring
    rw [e, abs_zero, pow_zero, sub_self, zero_add]
    positivity
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h.casoratian ht hA hA1 hB hB1 h' h0 g g' g0 (j + 1) hj
    have h3 := g.diff_ne_zero ht hA hA1 hB hB1 g' g0 gN (N - j) j (by omega)
    change |_ * (w' (j + 2) - w (j + 2)) - _ * (x' (j + 2) - x (j + 2))| ≤ _ * (_ *
      |x' (j + 2) - x (j + 2)|)
    change |_ * (w' (j + 2) - w (j + 2)) - _ * (x' (j + 2) - x (j + 2))| ≤ _ * (_ *
      |w' (j + 2) - w (j + 2)|) at h2
    have e1 : N + 1 - (j + 1) = N - j := by omega
    have e2 : N - j = N - (j + 1) + 1 := by omega
    rw [e1, e2] at h2
    rw [e2] at h1
    set X := x' (j + 1) - x (j + 1)
    set W := w' (j + 1) - w (j + 1)
    set X₂ := x' (j + 2) - x (j + 2)
    set W₂ := w' (j + 2) - w (j + 2)
    set u : ℝ := (1 / 2) ^ (j + 1) with hu
    set v : ℝ := (1 / 2) ^ (N - (j + 1)) with hv
    have hu0 : 0 < u := by positivity
    have hv0 : 0 < v := by positivity
    have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hv1 : v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e3 : ((1 : ℝ) / 2) ^ j = 2 * u := by rw [hu, pow_succ]; ring
    have e4 : ((1 : ℝ) / 2) ^ (N - (j + 1) + 1) = v / 2 := by rw [hv, pow_succ]; ring
    rw [e3, e4] at h1
    rw [e4] at h2
    have hW : 0 < |W| := abs_pos.2 h3
    set e : ℝ := 1 / 10 ^ 40 * (u + v / 2) with he
    have he0 : 0 ≤ e := by positivity
    have he1 : e ≤ 1 / 4 := by rw [he]; linarith
    set k : ℝ := 2 / 10 ^ 40 * (1 - 2 * u + v / 2) with hk
    have hu2 : 2 * u ≤ 1 := by
      rw [← e3]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hk0 : 0 ≤ k := by
      rw [hk]
      have : 0 ≤ 1 - 2 * u + v / 2 := by linarith
      positivity
    have hk1 : k ≤ 1 / 4 := by rw [hk]; linarith
    have hkk : 2 / 10 ^ 40 * (1 - u + v) = k + 2 * e := by rw [hk, he]; ring
    rw [hkk]
    set c := |w' 1 - w 1|
    have hc : 0 ≤ c := abs_nonneg _
    have i1 : ((x' 1 - x 1) * W₂ - (w' 1 - w 1) * X₂) * W =
        W₂ * ((x' 1 - x 1) * W - (w' 1 - w 1) * X) + (w' 1 - w 1) * (X * W₂ - W * X₂) := by ring
    have i2 : |(x' 1 - x 1) * W₂ - (w' 1 - w 1) * X₂| * |W| ≤ (k + e) * c * (|X| * |W₂|) := by
      rw [← abs_mul, i1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (w' 1 - w 1)]
      have j1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg W₂)
      have j2 := mul_le_mul_of_nonneg_left h2 hc
      linarith
    have i3 : |X| * |W₂| ≤ (1 + 2 * e) * (|W| * |X₂|) := by
      have j1 := abs_sub_abs_le_abs_sub (X * W₂) (W * X₂)
      rw [abs_mul, abs_mul] at j1
      have j2 : 0 ≤ |X| * |W₂| := by positivity
      have j3 : (1 - e) * (|X| * |W₂|) ≤ |W| * |X₂| := by linarith
      have j4 := mul_le_mul_of_nonneg_left j3 (by linarith : 0 ≤ 1 + 2 * e)
      nlinarith [mul_nonneg (mul_nonneg he0 (by linarith : 0 ≤ 1 - 2 * e)) j2]
    have i4 : |(x' 1 - x 1) * W₂ - (w' 1 - w 1) * X₂| * |W| ≤
        ((k + e) * (1 + 2 * e)) * (c * |X₂|) * |W| := by
      refine i2.trans ((mul_le_mul_of_nonneg_left i3 (by positivity)).trans_eq (by ring))
    refine (le_of_mul_le_mul_right i4 hW).trans ?_
    exact mul_le_mul_of_nonneg_right (add_mul_le he0 (by linarith)) (by positivity)

/-- The first difference of two solutions with equal start is approximately `α` times the last
one, within relative error at most `4 × 10⁻⁴⁰`. -/
private def Model.Scale (M : Model) (t : Fin 80 → ℝ) (A B : ℝ) (a : ℕ → Dig) (N : ℕ) (α : ℝ) :
    Prop :=
  ∀ x x' : ℕ → ℝ, M.HO t A B a N x → M.HO t A B a N x' → x 0 = x' 0 →
    |x' 1 - x 1 - α * (x' (N + 1) - x (N + 1))| ≤
      4 / 10 ^ 40 * (|α| * |x' (N + 1) - x (N + 1)|)

private theorem Model.HO.scale (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (g : M.HO t A B a N w) (g' : M.HO t A B a N w') (g0 : w 0 = w' 0)
    (gN : w' (N + 1) - w (N + 1) = 1) : M.Scale t A B a N (w' 1 - w 1) := by
  intro x x' h h' h0
  have h1 := h.ratio ht hA hA1 hB hB1 h' h0 g g' g0 (by rw [gN]; exact one_ne_zero) N le_rfl
  rw [gN, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : (0 : ℝ) < (1 / 2) ^ N := by positivity
  rw [Nat.sub_self, pow_zero]
  linarith

private theorem Model.scale_zero (M : Model) (t : Fin 80 → ℝ) (A B : ℝ) (a : ℕ → Dig) :
    M.Scale t A B a 0 1 := by
  intro x x' _ _ _
  rw [zero_add, one_mul, sub_self, abs_zero]
  positivity

private theorem Model.HO.step_ratio (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : M.HO t A B a N x) (h' : M.HO t A B a N x') (h0 : x 0 = x' 0) {j : ℕ}
    (hj : j < N) :
    |A * (x' (j + 2) - x (j + 2)) - slo (a (j + 1)) * (x' (j + 1) - x (j + 1))| ≤
      (1 / 10 ^ 40 + A * B / 50000000) * |x' (j + 1) - x (j + 1)| := by
  have h1 := h.step ht h' hj
  have h2 := h.decay ht hA hA1 hB hB1 h' h0 j hj.le
  have e : A * (x' (j + 2) - x (j + 2)) - slo (a (j + 1)) * (x' (j + 1) - x (j + 1)) =
      A * (x' (j + 2) - x (j + 2)) + B * (x' j - x j) -
        slo (a (j + 1)) * (x' (j + 1) - x (j + 1)) - B * (x' j - x j) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul B, abs_of_pos hB]
  have h3 := mul_le_mul_of_nonneg_left h2 hB.le
  linarith

private theorem Model.HO.le_start (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : ∀ N, M.HO t A B a N x) (h' : ∀ N, M.HO t A B a N x') (j : ℕ) :
    |x' j - x j| ≤ |x' 0 - x 0| := by
  have h1 : ∀ k : ℕ, ∀ j, |x' j - x j| ≤ |x' 0 - x 0| + 2 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      intro j
      have := (h 0).bd j
      have := (h' 0).bd j
      simp only [pow_zero, mul_one]
      linarith [abs_sub (x' j) (x j), abs_nonneg (x' 0 - x 0)]
    | succ k ih =>
      intro j
      have p : (0 : ℝ) < (1 / 2) ^ k := by positivity
      rw [pow_succ]
      cases j with
      | zero => linarith
      | succ j =>
        have h2 := step_abs hA.le hB.le (slo_ge _) ((h (j + 1)).step ht (h' (j + 1)) (j := j)
          (Nat.lt_succ_self j))
        have h3 := ih j
        have h4 := ih (j + 2)
        have h5 : A * |x' (j + 2) - x (j + 2)| ≤ 1 * |x' (j + 2) - x (j + 2)| := by gcongr
        have h6 : B * |x' j - x j| ≤ 1 * |x' j - x j| := by gcongr
        linarith [abs_nonneg (x' 0 - x 0)]
  have h2 : Tendsto (fun k : ℕ => |x' 0 - x 0| + 2 * (1 / 2 : ℝ) ^ k) atTop
      (𝓝 (|x' 0 - x 0| + 2 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _
  have h3 := ge_of_tendsto' h2 fun k => h1 k j
  simpa using h3

/-- The first position depends on the start through the slope `τ 1`, up to a quadratic error. -/
private theorem Model.HO.second_order (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (h : ∀ N, M.HO t A B a N x) (h' : ∀ N, M.HO t A B a N x') {τ : ℕ → ℝ}
    (hτ : ∀ j, |τ j| ≤ 1) (hτ' : ∀ j, τ (j + 1) * (M.F' t (x (j + 1)) - A * τ (j + 2)) = B) :
    |x' 1 - x 1 - τ 1 * (x' 0 - x 0)| ≤ 1 / 10 ^ 40 * (x' 0 - x 0) ^ 2 := by
  have hs := Model.HO.le_start ht hA hA1 hB hB1 h h'
  refine le_of_half_step (a := fun j => |x' (j + 1) - x (j + 1) - τ (j + 1) * (x' j - x j)|)
    (M := 4) ?_ ?_ 0
  · intro j
    have b1 := (h 0).bd j
    have b2 := (h' 0).bd j
    have b3 := (h 0).bd (j + 1)
    have b4 := (h' 0).bd (j + 1)
    have b5 := abs_sub (x' j) (x j)
    have b6 := abs_sub (x' (j + 1)) (x (j + 1))
    have b7 := abs_sub (x' (j + 1) - x (j + 1)) (τ (j + 1) * (x' j - x j))
    rw [abs_mul] at b7
    have b8 := mul_le_mul (hτ (j + 1)) b5 (abs_nonneg _) zero_le_one
    change |x' (j + 1) - x (j + 1) - τ (j + 1) * (x' j - x j)| ≤ 4
    linarith
  · intro j
    change |x' (j + 1) - x (j + 1) - τ (j + 1) * (x' j - x j)| ≤
      (|x' (j + 2) - x (j + 2) - τ (j + 2) * (x' (j + 1) - x (j + 1))| + _) / 2
    have m := (h (j + 1)).mem j (Nat.lt_succ_self j)
    have m' := (h' (j + 1)).mem j (Nat.lt_succ_self j)
    have q := taylor_two (M.hF t) (M.hF' t) (k := 0) (ε := 1 / 10 ^ 40) (convex_abs _ _)
      (fun z hz => by
        rw [mul_zero, sub_zero]
        exact M.dig_two t ht (a (j + 1)) z hz) m m'
    rw [← (h (j + 1)).eq j (Nat.lt_succ_self j), ← (h' (j + 1)).eq j (Nat.lt_succ_self j)] at q
    have e1 := M.dig_one t ht _ _ m
    have hS := slo_ge (a (j + 1))
    set D := M.F' t (x (j + 1)) - A * τ (j + 2) with hD
    set Y := x' (j + 1) - x (j + 1) with hY
    set Q := A * x' (j + 2) + B * x' j - (A * x (j + 2) + B * x j) -
      M.F' t (x (j + 1)) * Y - 0 * Y ^ 2 with hQ
    have hAτ : |A * τ (j + 2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hA]
      exact (mul_le_of_le_one_left (abs_nonneg _) hA1).trans (hτ _)
    have hD2 : 2 ≤ D := by
      rw [abs_le] at e1 hAτ
      linarith
    have e2 : D * (Y - τ (j + 1) * (x' j - x j)) =
        A * (x' (j + 2) - x (j + 2) - τ (j + 2) * Y) - Q := by
      rw [hQ, hD]
      linear_combination (-(x' j - x j)) * hτ' j
    have hYs : Y ^ 2 ≤ (x' 0 - x 0) ^ 2 := sq_le_sq.2 (hs (j + 1))
    have e3 : D * |Y - τ (j + 1) * (x' j - x j)| ≤
        |x' (j + 2) - x (j + 2) - τ (j + 2) * Y| + 1 / 10 ^ 40 * (x' 0 - x 0) ^ 2 := by
      have e4 : D * |Y - τ (j + 1) * (x' j - x j)| = |D * (Y - τ (j + 1) * (x' j - x j))| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ D)]
      rw [e4, e2]
      refine (abs_sub _ _).trans (add_le_add ?_ (q.trans (by gcongr)))
      rw [abs_mul, abs_of_pos hA]
      exact mul_le_of_le_one_left (abs_nonneg _) hA1
    have e5 := mul_le_mul_of_nonneg_right hD2 (abs_nonneg (Y - τ (j + 1) * (x' j - x j)))
    linarith

end HalfOrbits

section Construct

open scoped ContDiff in
private theorem exists_glue {ι : Type*} [Finite ι] (c ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hc : ∀ i j, i ≠ j → 11 / 10 * (ρ i + ρ j) < |c i - c j|) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ i x, |x - c i| ≤ ρ i → g =ᶠ[𝓝 x] φ i := by
  have := Fintype.ofFinite ι
  let η : ∀ i, ContDiffBump (c i) := fun i =>
    ⟨21 / 20 * ρ i, 11 / 10 * ρ i, by have := hρ i; positivity, by have := hρ i; linarith⟩
  refine ⟨fun x => ∑ i, η i x * φ i x, ContDiff.sum fun i _ => (η i).contDiff.mul (hφ i),
    fun i x hx => ?_⟩
  have hi := hρ i
  have hball : Metric.ball (c i) (21 / 20 * ρ i) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  filter_upwards [hball] with z hz
  have hz' : |z - c i| < 21 / 20 * ρ i := by simpa [Real.dist_eq] using hz
  have h1 : η i z = 1 := (η i).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have h0 : ∀ j ≠ i, η j z = 0 := fun j hj => (η j).zero_of_le_dist (by
    change 11 / 10 * ρ j ≤ dist z (c j)
    rw [Real.dist_eq]
    have h2 := hc i j hj.symm
    have h3 := abs_sub_le (c i) z (c j)
    rw [abs_sub_comm (c i) z] at h3
    linarith)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h0 j hj, zero_mul]) (by simp), h1, one_mul]

/-- The value and the first two derivatives of `Q` at `x` are close to the given numbers. -/
private def Near (Q : Polynomial ℝ) (x v₀ v₁ v₂ : ℝ) : Prop :=
  |Q.eval x - v₀| ≤ 1 / 10 ^ 43 ∧ |Q.derivative.eval x - v₁| ≤ 1 / 10 ^ 43 ∧
    |Q.derivative.derivative.eval x - v₂| ≤ 1 / 10 ^ 43

open scoped ContDiff in
private theorem exists_near {ι : Type*} [Finite ι] (c ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hc : ∀ i j, i ≠ j → 11 / 10 * (ρ i + ρ j) < |c i - c j|) (h1 : ∀ i, |c i| + ρ i ≤ 1)
    (φ φ' φ'' : ι → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hd : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hd' : ∀ i x, HasDerivAt (φ' i) (φ'' i x) x) :
    ∃ Q : Polynomial ℝ, ∀ i x, |x - c i| ≤ ρ i → Near Q x (φ i x) (φ' i x) (φ'' i x) := by
  obtain ⟨g, hg, hgφ⟩ := exists_glue c ρ hρ hc φ hφ
  obtain ⟨g1, g2⟩ := contDiff_infty_iff_deriv.1 hg
  obtain ⟨g3, g4⟩ := contDiff_infty_iff_deriv.1 g2
  obtain ⟨Q, hQ⟩ := exists_polynomial_near (g := g) (g' := deriv g) (g'' := deriv (deriv g))
    (fun x => (g1 x).hasDerivAt) (fun x => (g3 x).hasDerivAt) g4.continuous (K := 1)
    (ε := 1 / 10 ^ 43) le_rfl (by norm_num)
  refine ⟨Q, fun i x hx => ?_⟩
  have e := hgφ i x hx
  have f1 : deriv (φ i) = φ' i := funext fun y => (hd i y).deriv
  have f2 : deriv (φ' i) = φ'' i := funext fun y => (hd' i y).deriv
  have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]
    have := abs_sub_abs_le_abs_sub x (c i)
    linarith [h1 i]
  have := hQ x hx1
  rwa [e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq, f1, f2] at this

private theorem sum_near {q δ s : Fin 80 → ℝ} (h : ∀ i, |q i - δ i| ≤ 1 / 10 ^ 43) :
    |∑ i, s i * q i - ∑ i, s i * δ i| ≤ 8 / 10 ^ 42 * ‖s‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ, |s i * q i - s i * δ i| ≤ ‖s‖ * (1 / 10 ^ 43) := by
    intro i _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (norm_le_pi_norm s i) (h i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Centres of all intervals: digits and folds. -/
private noncomputable def cen : Dig ⊕ Fin 80 → ℝ := Sum.elim ctr fctr

private noncomputable def rad : Dig ⊕ Fin 80 → ℝ :=
  Sum.elim (fun a => 11 / 10 / slo a) fun _ => 1 / 2000

private theorem rad_pos (i : Dig ⊕ Fin 80) : 0 < rad i := by
  rcases i with a | i
  · have := slo_ge a
    exact div_pos (by norm_num) (by linarith)
  · norm_num [rad]

private theorem cen_rad (i : Dig ⊕ Fin 80) : |cen i| + rad i ≤ 1 := by
  rcases i with a | i
  · have h1 := ctr_mem a
    have h2 := rad_le a
    have h3 : |ctr a| ≤ 9 / 10 := abs_le.2 ⟨by linarith, h1.2⟩
    change |ctr a| + 11 / 10 / slo a ≤ 1
    linarith
  · have h1 := fctr_mem i
    have h3 : |fctr i| ≤ 24 / 25 := abs_le.2 ⟨h1.1, by linarith⟩
    change |fctr i| + 1 / 2000 ≤ 1
    linarith

private theorem cen_sep_dig (a a' : Dig) (h : a ≠ a') :
    11 / 10 * (11 / 10 / slo a + 11 / 10 / slo a') < |ctr a - ctr a'| := by
  rcases a with ⟨j, hj⟩ | k <;> rcases a' with ⟨j', hj'⟩ | k'
  · have hne : j ≠ j' := fun e => h (by subst e; rfl)
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      have : (1 : ℤ) ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    have e : ctr (.inl ⟨j, hj⟩) - ctr (.inl ⟨j', hj'⟩) = ((j : ℝ) - j') / 40000000000000 := by
      simp only [ctr]
      ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40000000000000)]
    simp only [slo]
    linarith
  · have h1 := (abs_le.1 (le_refl |(ctr (.inl ⟨j, hj⟩) : ℝ)|))
    have h2 : (j : ℝ) ≤ 28000000000000 := by exact_mod_cast hj.2
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    cases k' <;> norm_num [ctr, slo] <;> linarith
  · have h2 : (j' : ℝ) ≤ 28000000000000 := by exact_mod_cast hj'.2
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    cases k <;> norm_num [ctr, slo] <;> linarith
  · cases k <;> cases k'
    · exact absurd rfl h
    · norm_num [ctr, slo, abs_of_neg]
    · norm_num [ctr, slo, abs_of_pos]
    · exact absurd rfl h

private theorem cen_sep (i j : Dig ⊕ Fin 80) (h : i ≠ j) :
    11 / 10 * (rad i + rad j) < |cen i - cen j| := by
  rcases i with a | i <;> rcases j with a' | j
  · exact cen_sep_dig a a' fun e => h (by rw [e])
  · have h1 := ctr_mem a
    have h2 := fctr_mem j
    have h3 := rad_le a
    change 11 / 10 * (11 / 10 / slo a + 1 / 2000) < |ctr a - fctr j|
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  · have h1 := ctr_mem a'
    have h2 := fctr_mem i
    have h3 := rad_le a'
    change 11 / 10 * (1 / 2000 + 11 / 10 / slo a') < |fctr i - ctr a'|
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  · have hne : (i.1 : ℤ) ≠ j.1 := fun e =>
      h (congrArg Sum.inr (Fin.ext (by exact_mod_cast e)))
    have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - j.1| := by
      have : (1 : ℤ) ≤ |(i.1 : ℤ) - j.1| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    change 11 / 10 * (1 / 2000 + 1 / 2000) < |fctr i - fctr j|
    have e : fctr i - fctr j = -(((i.1 : ℝ) - j.1) / 500) := by
      simp only [fctr]
      ring
    rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 500)]
    linarith

private theorem exists_base : ∃ Q : Polynomial ℝ,
    (∀ a x, |x - ctr a| ≤ 11 / 10 / slo a → Near Q x (slo a * (x - ctr a)) (slo a) 0) ∧
    ∀ i x, |x - fctr i| ≤ 1 / 2000 →
      Near Q x (2000 * (x - fctr i) ^ 2) (4000 * (x - fctr i)) 4000 := by
  obtain ⟨Q, hQ⟩ := exists_near cen rad rad_pos cen_sep cen_rad
    (Sum.elim (fun a x => slo a * (x - ctr a)) fun i x => 2000 * (x - fctr i) ^ 2)
    (Sum.elim (fun a _ => slo a) fun i x => 4000 * (x - fctr i))
    (Sum.elim (fun _ _ => 0) fun _ _ => 4000)
    (by
      rintro (a | i)
      · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
      · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    (by
      rintro (a | i) x
      · exact (((hasDerivAt_id' x).sub_const (ctr a)).const_mul (slo a)).congr_deriv (mul_one _)
      · exact ((((hasDerivAt_id' x).sub_const (fctr i)).fun_pow 2).const_mul 2000).congr_deriv (by
          norm_num
          ring))
    (by
      rintro (a | i) x
      · exact hasDerivAt_const x (slo a)
      · exact (((hasDerivAt_id' x).sub_const (fctr i)).const_mul 4000).congr_deriv (mul_one _))
  exact ⟨Q, fun a x hx => hQ (.inl a) x hx, fun i x hx => hQ (.inr i) x hx⟩

private theorem exists_bumps (j : Fin 80) : ∃ Q : Polynomial ℝ,
    (∀ a x, |x - ctr a| ≤ 11 / 10 / slo a → Near Q x 0 0 0) ∧
    ∀ i x, |x - fctr i| ≤ 1 / 2000 → Near Q x (if j = i then 1 else 0) 0 0 := by
  obtain ⟨Q, hQ⟩ := exists_near cen rad rad_pos cen_sep cen_rad
    (Sum.elim (fun _ _ => 0) fun i _ => if j = i then 1 else 0)
    (fun _ _ => 0) (fun _ _ => 0)
    (by rintro (a | i) <;> exact contDiff_const)
    (by rintro (a | i) x <;> exact hasDerivAt_const x _)
    (fun _ x => hasDerivAt_const x _)
  exact ⟨Q, fun a x hx => hQ (.inl a) x hx, fun i x hx => hQ (.inr i) x hx⟩

private theorem eval_sum_fin {R : Type*} [CommSemiring R] (x : R) (p : Fin 80 → Polynomial R) :
    (∑ i, p i).eval x = ∑ i, (p i).eval x :=
  map_sum (Polynomial.evalRingHom x) p Finset.univ

private theorem derivative_sum_fin {R : Type*} [CommSemiring R] (p : Fin 80 → Polynomial R) :
    Polynomial.derivative (∑ i, p i) = ∑ i, Polynomial.derivative (p i) :=
  map_sum Polynomial.derivative p Finset.univ

private theorem map_sum_fin (p : Fin 80 → Polynomial ℝ) :
    (∑ i, p i).map Complex.ofRealHom = ∑ i, (p i).map Complex.ofRealHom :=
  map_sum (Polynomial.mapRingHom Complex.ofRealHom) p Finset.univ

private theorem exists_model : Nonempty Model := by
  obtain ⟨Q₀, hd₀, hf₀⟩ := exists_base
  choose Q hd hf using exists_bumps
  let p : (Fin 80 → ℝ) → Polynomial ℝ := fun t => Q₀ + ∑ i, Polynomial.C (t i) * Q i
  have e0 : ∀ t x, (p t).eval x = Q₀.eval x + ∑ i, t i * (Q i).eval x := fun t x => by
    simp [p, eval_sum_fin]
  have e1 : ∀ t x, (p t).derivative.eval x =
      Q₀.derivative.eval x + ∑ i, t i * (Q i).derivative.eval x := fun t x => by
    simp [p, eval_sum_fin]
  have e2 : ∀ t x, (p t).derivative.derivative.eval x =
      Q₀.derivative.derivative.eval x + ∑ i, t i * (Q i).derivative.derivative.eval x :=
    fun t x => by simp [p, eval_sum_fin]
  have z : ∀ s : Fin 80 → ℝ, ∑ i, s i * (0 : ℝ) = 0 := fun s => by simp
  have one : ∀ (s : Fin 80 → ℝ) (j : Fin 80), ∑ i, s i * (if i = j then (1 : ℝ) else 0) = s j :=
    fun s j => by simp
  have sub : ∀ (t t' q : Fin 80 → ℝ), ∑ i, (t - t') i * q i = ∑ i, t i * q i - ∑ i, t' i * q i :=
    fun t t' q => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sub_mul]
  refine ⟨⟨fun t x => (p t).eval x, fun t x => (p t).derivative.eval x,
    fun t x => (p t).derivative.derivative.eval x, fun t x => (p t).hasDerivAt x,
    fun t x => (p t).derivative.hasDerivAt x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
  · intro t ht a x hx
    have h1 := (hd₀ a x hx).1
    have h2 := sum_near (s := t) fun i => (hd i a x hx).1
    rw [z] at h2
    rw [e0]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t ht a x hx
    have h1 := (hd₀ a x hx).2.1
    have h2 := sum_near (s := t) fun i => (hd i a x hx).2.1
    rw [z] at h2
    rw [e1]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t ht a x hx
    have h1 := (hd₀ a x hx).2.2
    have h2 := sum_near (s := t) fun i => (hd i a x hx).2.2
    rw [z] at h2
    rw [e2]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t ht j x hx
    have h1 := (hf₀ j x hx).1
    have h2 := sum_near (s := t) fun i => (hf i j x hx).1
    rw [one] at h2
    rw [e0]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t ht j x hx
    have h1 := (hf₀ j x hx).2.1
    have h2 := sum_near (s := t) fun i => (hf i j x hx).2.1
    rw [z] at h2
    rw [e1]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t ht j x hx
    have h1 := (hf₀ j x hx).2.2
    have h2 := sum_near (s := t) fun i => (hf i j x hx).2.2
    rw [z] at h2
    rw [e2]
    rw [abs_le] at *
    constructor <;> linarith
  · intro t t' a x hx
    have h2 := sum_near (s := t - t') fun i => (hd i a x hx).1
    rw [z, sub, sub_zero] at h2
    have h3 := norm_nonneg (t - t')
    rw [e0, e0, add_sub_add_left_eq_sub]
    linarith
  · intro t t' a x hx
    have h2 := sum_near (s := t - t') fun i => (hd i a x hx).2.1
    rw [z, sub, sub_zero] at h2
    have h3 := norm_nonneg (t - t')
    rw [e1, e1, add_sub_add_left_eq_sub]
    linarith
  · intro t t' j x hx
    have h2 := sum_near (s := t - t') fun i => (hf i j x hx).1
    rw [one, sub] at h2
    have h3 := norm_nonneg (t - t')
    rw [e0, e0, add_sub_add_left_eq_sub]
    rw [Pi.sub_apply] at h2
    linarith
  · intro t t' j x hx
    have h2 := sum_near (s := t - t') fun i => (hf i j x hx).2.1
    rw [z, sub, sub_zero] at h2
    have h3 := norm_nonneg (t - t')
    rw [e1, e1, add_sub_add_left_eq_sub]
    linarith
  · obtain ⟨C₀, hC₀, H₀⟩ := exists_quadratic_bound (Q₀.map Complex.ofRealHom) 1 zero_le_one
    choose C hC H using fun i =>
      exists_quadratic_bound ((Q i).map Complex.ofRealHom) 1 zero_le_one
    refine ⟨C₀ + ∑ i, C i, add_nonneg hC₀ (Finset.sum_nonneg fun i _ => hC i),
      fun t ht z h hz hh => ?_⟩
    have e : ((p t).map Complex.ofRealHom).eval (z + h) - ((p t).map Complex.ofRealHom).eval z -
        ((p t).map Complex.ofRealHom).derivative.eval z * h =
        ((Q₀.map Complex.ofRealHom).eval (z + h) - (Q₀.map Complex.ofRealHom).eval z -
          (Q₀.map Complex.ofRealHom).derivative.eval z * h) +
        ∑ i, (t i : ℂ) * (((Q i).map Complex.ofRealHom).eval (z + h) -
          ((Q i).map Complex.ofRealHom).eval z -
          ((Q i).map Complex.ofRealHom).derivative.eval z * h) := by
      simp only [p, Polynomial.map_add, map_sum_fin, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.derivative_add, derivative_sum_fin, Polynomial.derivative_C_mul,
        Polynomial.eval_add, eval_sum_fin, Polynomial.eval_mul, Polynomial.eval_C,
        mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_mul, Complex.ofRealHom_eq_coe,
        mul_assoc]
      ring
    rw [e, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (H₀ z h hz hh) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [norm_mul]
    have h1 : ‖(t i : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      exact (norm_le_pi_norm t i).trans (ht.trans (by norm_num))
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (H i z h hz hh)

end Construct

section Cover

variable {M : Model} {t : Fin 80 → ℝ} {A B : ℝ}

/-- The centre digit of the grid. -/
private def zdig : Dig := .inl ⟨0, by norm_num, by norm_num⟩

private theorem ctr_zdig : ctr zdig = 0 := by simp [ctr, zdig]

private theorem slo_zdig : slo zdig = 100000000000000 := rfl

private theorem exists_grid {x : ℝ} (hx : |x| ≤ 69 / 100) :
    ∃ a : Dig, slo a = 100000000000000 ∧ |x - ctr a| ≤ 1 / 80000000000000 := by
  have h2 := abs_le.1 hx
  have h3 := abs_le.1 (abs_sub_round (40000000000000 * x))
  refine ⟨.inl ⟨round (40000000000000 * x), ?_, ?_⟩, rfl, ?_⟩
  · have : (-28000000000000 : ℝ) ≤ round (40000000000000 * x) := by linarith
    exact_mod_cast this
  · have : (round (40000000000000 * x) : ℝ) ≤ 28000000000000 := by linarith
    exact_mod_cast this
  · simp only [ctr]
    rw [abs_le]
    constructor <;> linarith

/-- A half-orbit from `y` along an infinite digit sequence. -/
private def Model.Half (M : Model) (t : Fin 80 → ℝ) (A B : ℝ) (a : ℕ → Dig) (y : ℝ)
    (x : ℕ → ℝ) : Prop :=
  x 0 = y ∧ ∀ N, M.HO t A B a N x

private theorem Model.Sol.ho_fwd {ω : ℤ → Sym} {v : ℤ → ℝ × ℝ × ℝ} (h : M.Sol t ω v)
    (hω : Adm ω) {T : ℤ} {a : ℕ → Dig} {N : ℕ}
    (hd : ∀ j : ℕ, j < N → ω (T + ((j + 1 : ℕ) : ℤ)) = .dig (a (j + 1))) :
    M.HO t 1 (1 / 1000000000000) a N (fun j => (v (T + (j : ℤ))).1) where
  bd j := (h.gen hω _).1
  mem j hj := by
    have := h.1 (T + ((j + 1 : ℕ) : ℤ))
    rw [hd j hj] at this
    exact this.1
  eq j hj := by
    have h1 := (h.eq_dig (hd j hj)).1
    have e1 : T + ((j + 1 : ℕ) : ℤ) + 1 = T + ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : T + ((j + 1 : ℕ) : ℤ) - 1 = T + (j : ℤ) := by push_cast; ring
    rw [e1, e2] at h1
    rw [one_mul]
    exact h1

private theorem Model.Sol.ho_bwd {ω : ℤ → Sym} {v : ℤ → ℝ × ℝ × ℝ} (h : M.Sol t ω v)
    (hω : Adm ω) {T : ℤ} {a : ℕ → Dig} {N : ℕ}
    (hd : ∀ j : ℕ, j < N → ω (T - ((j + 1 : ℕ) : ℤ)) = .dig (a (j + 1))) :
    M.HO t (1 / 1000000000000) 1 a N (fun j => (v (T - (j : ℤ))).1) where
  bd j := (h.gen hω _).1
  mem j hj := by
    have := h.1 (T - ((j + 1 : ℕ) : ℤ))
    rw [hd j hj] at this
    exact this.1
  eq j hj := by
    have h1 := (h.eq_dig (hd j hj)).1
    have e1 : T - ((j + 1 : ℕ) : ℤ) + 1 = T - (j : ℤ) := by push_cast; ring
    have e2 : T - ((j + 1 : ℕ) : ℤ) - 1 = T - ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2] at h1
    rw [one_mul, add_comm]
    exact h1

/-- Half-orbits exist along all digit sequences, with a given start or with given ends. -/
private def Model.Dir (M : Model) (t : Fin 80 → ℝ) (A B : ℝ) : Prop :=
  (∀ a y, |y| ≤ 1 → ∃ x, M.Half t A B a y x) ∧
    ∀ a N, ∀ e : ℝ, |e| ≤ 1 → ∃ x, M.HO t A B a N x ∧ x 0 = 0 ∧ x (N + 1) = e

private def itStart (a : ℕ → Dig) (y : ℝ) (n : ℤ) : Sym :=
  if 0 < n then .dig (a n.toNat) else .pin y

private def itEnds (a : ℕ → Dig) (N : ℕ) (e : ℝ) (n : ℤ) : Sym :=
  if 0 < n ∧ n ≤ N then .dig (a n.toNat) else if n = 0 then .pin 0 else .pin e

private theorem adm_itStart {a : ℕ → Dig} {y : ℝ} (hy : |y| ≤ 1) : Adm (itStart a y) := by
  intro n u h
  unfold itStart at h
  split_ifs at h
  cases h
  exact hy

private theorem adm_itEnds {a : ℕ → Dig} {N : ℕ} {e : ℝ} (he : |e| ≤ 1) :
    Adm (itEnds a N e) := by
  intro n u h
  unfold itEnds at h
  split_ifs at h
  · cases h
    norm_num
  · cases h
    exact he

private theorem itStart_succ (a : ℕ → Dig) (y : ℝ) (j : ℕ) :
    itStart a y ((j + 1 : ℕ) : ℤ) = .dig (a (j + 1)) := by
  rw [itStart, ite_eq_left (by positivity), Int.toNat_natCast]

private theorem itEnds_succ (a : ℕ → Dig) {N : ℕ} (e : ℝ) {j : ℕ} (hj : j < N) :
    itEnds a N e ((j + 1 : ℕ) : ℤ) = .dig (a (j + 1)) := by
  rw [itEnds, ite_eq_left ⟨by positivity, by exact_mod_cast hj⟩, Int.toNat_natCast]

private theorem itEnds_last (a : ℕ → Dig) (N : ℕ) (e : ℝ) :
    itEnds a N e ((N + 1 : ℕ) : ℤ) = .pin e := by
  rw [itEnds, ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega)]

private theorem Model.dir_fwd (M : Model) (ht : ‖t‖ ≤ 1 / 2) :
    M.Dir t 1 (1 / 1000000000000) := by
  constructor
  · intro a y hy
    obtain ⟨v, hv⟩ := M.exists_sol ht (adm_itStart (a := a) hy)
    refine ⟨_, ?_, fun N => hv.ho_fwd (adm_itStart hy) (T := 0) fun j _ => ?_⟩
    · have := hv.1 0
      rw [itStart, ite_eq_right (by norm_num)] at this
      simpa using this.1
    · rw [zero_add]
      exact itStart_succ a y j
  · intro a N e he
    obtain ⟨v, hv⟩ := M.exists_sol ht (adm_itEnds (a := a) (N := N) he)
    refine ⟨_, hv.ho_fwd (adm_itEnds he) (T := 0) fun j hj => ?_, ?_, ?_⟩
    · rw [zero_add]
      exact itEnds_succ a e hj
    · have := hv.1 0
      rw [itEnds, ite_eq_right (by norm_num), ite_eq_left rfl] at this
      simpa using this.1
    · have := hv.1 ((N + 1 : ℕ) : ℤ)
      rw [itEnds_last] at this
      simpa using this.1

private theorem Adm.neg {ω : ℤ → Sym} (h : Adm ω) : Adm fun n => ω (-n) :=
  fun n u hu => h (-n) u hu

private theorem Model.dir_bwd (M : Model) (ht : ‖t‖ ≤ 1 / 2) :
    M.Dir t (1 / 1000000000000) 1 := by
  constructor
  · intro a y hy
    have hA := (adm_itStart (a := a) hy).neg
    obtain ⟨v, hv⟩ := M.exists_sol ht hA
    refine ⟨_, ?_, fun N => hv.ho_bwd hA (T := 0) fun j _ => ?_⟩
    · have := hv.1 0
      beta_reduce at this
      rw [neg_zero, itStart, ite_eq_right (by norm_num)] at this
      simpa using this.1
    · rw [zero_sub, neg_neg]
      exact itStart_succ a y j
  · intro a N e he
    have hA := (adm_itEnds (a := a) (N := N) he).neg
    obtain ⟨v, hv⟩ := M.exists_sol ht hA
    refine ⟨_, hv.ho_bwd hA (T := 0) fun j hj => ?_, ?_, ?_⟩
    · rw [zero_sub, neg_neg]
      exact itEnds_succ a e hj
    · have := hv.1 0
      beta_reduce at this
      rw [neg_zero, itEnds, ite_eq_right (by norm_num), ite_eq_left rfl] at this
      simpa using this.1
    · have := hv.1 (0 - ((N + 1 : ℕ) : ℤ))
      beta_reduce at this
      rw [zero_sub, neg_neg, itEnds_last] at this
      rw [zero_sub]
      exact this.1

private theorem Model.Scale.congr {a a' : ℕ → Dig} {N : ℕ} {α : ℝ} (h : M.Scale t A B a N α)
    (ha : ∀ j < N, a (j + 1) = a' (j + 1)) : M.Scale t A B a' N α :=
  fun x x' hx hx' h0 => h x x' (hx.mono le_rfl ha) (hx'.mono le_rfl ha) h0

/-- The scale after one more digit. -/
private theorem Model.Scale.succ (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) (hD : M.Dir t A B) {a : ℕ → Dig} {N : ℕ} {α : ℝ} (hα : 0 < α)
    (h : M.Scale t A B a N α) :
    ∃ α', 0 < α' ∧ M.Scale t A B a (N + 1) α' ∧ 99 / 100 * (α * A) ≤ α' * slo (a (N + 1)) ∧
      α' * slo (a (N + 1)) ≤ 101 / 100 * (α * A) := by
  obtain ⟨w, hw, w0, wN⟩ := hD.2 a (N + 1) 0 (by norm_num)
  obtain ⟨w', hw', w0', wN'⟩ := hD.2 a (N + 1) 1 (by norm_num)
  have h0 : w 0 = w' 0 := by rw [w0, w0']
  have hS := slo_ge (a (N + 1))
  have h1 := hw.step_ratio ht hA hA1 hB hB1 hw' h0 (j := N) (Nat.lt_succ_self N)
  have h2 := h w w' (hw.mono (Nat.le_succ N) fun _ _ => rfl)
    (hw'.mono (Nat.le_succ N) fun _ _ => rfl) h0
  change |A * (w' (N + 1 + 1) - w (N + 1 + 1)) - _| ≤ _ at h1
  have hsc := hw.scale ht hA hA1 hB hB1 hw' h0 (by rw [wN, wN', sub_zero])
  rw [wN, wN', sub_zero, mul_one] at h1
  set D := w' (N + 1) - w (N + 1)
  set S := slo (a (N + 1))
  have hAB : 1 / 10 ^ 40 + A * B / 50000000 ≤ 1 := by nlinarith
  have h3 : |A - S * D| ≤ 1 * |D| := h1.trans (mul_le_mul_of_nonneg_right hAB (abs_nonneg _))
  have hDpos : 0 < D := by
    by_contra hneg
    rw [not_lt] at hneg
    rw [abs_of_nonpos hneg] at h3
    have := (abs_le.1 h3).2
    nlinarith
  rw [abs_of_pos hDpos, one_mul] at h3
  rw [abs_of_pos hα, abs_of_pos hDpos] at h2
  obtain ⟨i1, i2⟩ := abs_le.1 h3
  obtain ⟨i3, i4⟩ := abs_le.1 h2
  have hαD : 0 < α * D := mul_pos hα hDpos
  have j1 : α * D * S ≤ 1001 / 1000 * (α * A) := by nlinarith
  have j2 : 999 / 1000 * (α * A) ≤ α * D * S := by nlinarith
  have j3 : 999 / 1000 * (α * D) ≤ w' 1 - w 1 := by linarith
  have j4 : w' 1 - w 1 ≤ 1001 / 1000 * (α * D) := by linarith
  have hS0 : 0 ≤ S := by linarith
  have j5 := mul_le_mul_of_nonneg_right j3 hS0
  have j6 := mul_le_mul_of_nonneg_right j4 hS0
  have hαA : 0 < α * A := mul_pos hα hA
  exact ⟨w' 1 - w 1, by linarith, hsc, by linarith, by linarith⟩

/-- The effect on the first position of appending a grid digit. -/
private theorem Model.Half.incr (ht : ‖t‖ ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B)
    (hB1 : B ≤ 1) {a a' : ℕ → Dig} {N : ℕ} (haN : ∀ j < N, a (j + 1) = a' (j + 1))
    (hz1 : a (N + 1) = zdig) (hz2 : a (N + 2) = zdig)
    (hg : slo (a' (N + 1)) = 100000000000000) {α : ℝ} (hα : 0 < α) (hS : M.Scale t A B a N α)
    {y : ℝ} {x x' : ℕ → ℝ} (h : M.Half t A B a y x) (h' : M.Half t A B a' y x') :
    |x' 1 - x 1 - α * (ctr (a' (N + 1)) + A * x' (N + 2) / 100000000000000)| ≤
      α * ((A * (12 / 10 ^ 15 + B / 10 ^ 7) + 1 / 10 ^ 24) / 100000000000000) := by
  have h0 : x 0 = x' 0 := by rw [h.1, h'.1]
  have hN := h.2 N
  have hN' : M.HO t A B a N x' := (h'.2 N).mono le_rfl haN
  have h1 := hS x x' hN hN' h0
  have h2 := hN.decay ht hA hA1 hB hB1 hN' h0 N le_rfl
  have e1 := (h.2 (N + 1)).eq N (Nat.lt_succ_self N)
  have e2 := (h'.2 (N + 1)).eq N (Nat.lt_succ_self N)
  have m1 := (h.2 (N + 1)).mem N (Nat.lt_succ_self N)
  have m2 := (h'.2 (N + 1)).mem N (Nat.lt_succ_self N)
  have m3 := (h.2 (N + 2)).mem (N + 1) (Nat.lt_succ_self _)
  change |x (N + 2) - ctr (a (N + 2))| ≤ 11 / 10 / slo (a (N + 2)) at m3
  have d1 := M.dig_zero t ht _ _ m1
  have d2 := M.dig_zero t ht _ _ m2
  rw [hz2, ctr_zdig, slo_zdig, sub_zero] at m3
  rw [← e1, hz1, ctr_zdig, slo_zdig, sub_zero] at d1
  rw [← e2, hg] at d2
  have b1 := (h.2 0).bd (N + 1)
  have b2 := (h'.2 0).bd (N + 1)
  set D := x' (N + 1) - x (N + 1) with hD
  have hD2 : |D| ≤ 2 := by linarith [abs_sub (x' (N + 1)) (x (N + 1))]
  have k1 : |B * (x' N - x N)| ≤ A * (B / 10 ^ 7) := by
    rw [abs_mul, abs_of_pos hB]
    have : A / 50000000 * |D| ≤ A / 50000000 * 2 := by gcongr
    have := mul_le_mul_of_nonneg_left (h2.trans this) hB.le
    have hAB : 0 < A * B := mul_pos hA hB
    linarith
  have k2 : |A * x (N + 2)| ≤ A * (12 / 10 ^ 15) := by
    rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (m3.trans (by norm_num)) hA.le
  have k3 : |100000000000000 * (D - ctr (a' (N + 1))) - A * x' (N + 2)| ≤
      A * (12 / 10 ^ 15 + B / 10 ^ 7) + 1 / 10 ^ 30 := by
    rw [abs_le] at *
    constructor <;> linarith
  have k4 : |D - (ctr (a' (N + 1)) + A * x' (N + 2) / 100000000000000)| ≤
      (A * (12 / 10 ^ 15 + B / 10 ^ 7) + 1 / 10 ^ 30) / 100000000000000 := by
    rw [abs_le] at *
    constructor <;> linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hα.le
  rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα] at k5
  rw [abs_of_pos hα] at h1
  have k6 := mul_le_mul_of_nonneg_left hD2 hα.le
  rw [abs_le] at h1 k5 ⊢
  constructor <;> linarith

end Cover

section Codes

variable {M : Model} {t : Fin 80 → ℝ} {i : Fin 80} {u w u' w' : ℕ → Dig}

/-- `E` is the landing defect at the `i`-th fold along the digits `u` and `w`: the value at the
tangency position, which is the minimum over all positions in the fold interval. -/
private def Model.Val (M : Model) (t : Fin 80 → ℝ) (i : Fin 80) (u w : ℕ → Dig) (E : ℝ) : Prop :=
  (∃ y x z, |y - fctr i| ≤ 1 / 2000 ∧ M.Half t 1 (1 / 1000000000000) u y x ∧
    M.Half t (1 / 1000000000000) 1 w y z ∧
    E = M.F t y - x 1 - 1 / 1000000000000 * z 1) ∧
  ∀ y x z, |y - fctr i| ≤ 1 / 2000 → M.Half t 1 (1 / 1000000000000) u y x →
    M.Half t (1 / 1000000000000) 1 w y z → E ≤ M.F t y - x 1 - 1 / 1000000000000 * z 1

/-- The itinerary with one fold at the time `T`. -/
private def foldIt (T : ℤ) (i : Fin 80) (u w : ℕ → Dig) (n : ℤ) : Sym :=
  if n = T then .fold i else if T < n then .dig (u (n - T).toNat) else .dig (w (T - n).toNat)

/-- The landing defect at the time `T`. -/
private noncomputable def Model.defect (M : Model) (t : Fin 80 → ℝ) (v : ℤ → ℝ × ℝ × ℝ)
    (T : ℤ) : ℝ :=
  M.F t (v T).1 - (v (T + 1)).1 - 1 / 1000000000000 * (v (T - 1)).1

private theorem foldIt_self (T : ℤ) (i : Fin 80) (u w : ℕ → Dig) : foldIt T i u w T = .fold i :=
  ite_eq_left rfl

private theorem foldIt_add (T : ℤ) (i : Fin 80) (u w : ℕ → Dig) (j : ℕ) :
    foldIt T i u w (T + ((j + 1 : ℕ) : ℤ)) = .dig (u (j + 1)) := by
  rw [foldIt, ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega),
    add_sub_cancel_left, Int.toNat_natCast]

private theorem foldIt_sub (T : ℤ) (i : Fin 80) (u w : ℕ → Dig) (j : ℕ) :
    foldIt T i u w (T - ((j + 1 : ℕ) : ℤ)) = .dig (w (j + 1)) := by
  rw [foldIt, ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega),
    sub_sub_cancel, Int.toNat_natCast]

private theorem adm_foldIt (T : ℤ) (i : Fin 80) (u w : ℕ → Dig) : Adm (foldIt T i u w) := by
  intro n x h
  unfold foldIt at h
  split_ifs at h

private theorem Model.Sol.val (ht : ‖t‖ ≤ 1 / 2) {T : ℤ} {v : ℤ → ℝ × ℝ × ℝ}
    (h : M.Sol t (foldIt T i u w) v) : M.Val t i u w (M.defect t v T) := by
  have hω := adm_foldIt T i u w
  have hx : M.Half t 1 (1 / 1000000000000) u (v T).1 fun j : ℕ => (v (T + (j : ℤ))).1 :=
    ⟨by simp, fun N => h.ho_fwd hω fun j _ => foldIt_add T i u w j⟩
  have hz : M.Half t (1 / 1000000000000) 1 w (v T).1 fun j : ℕ => (v (T - (j : ℤ))).1 :=
    ⟨by simp, fun N => h.ho_bwd hω fun j _ => foldIt_sub T i u w j⟩
  have hT := h.1 T
  rw [foldIt_self] at hT
  refine ⟨⟨_, _, _, hT.1, hx, hz, by simp [Model.defect]⟩, fun y x z hy hx' hz' => ?_⟩
  have g1 := Model.HO.second_order ht one_pos le_rfl (by norm_num) (by norm_num) hx.2 hx'.2
    (τ := fun j : ℕ => (v (T + (j : ℤ))).2.1)
    (fun j => (h.gen hω _).2.1.trans (by norm_num)) fun j => by
      have h1 := (h.eq_dig (foldIt_add T i u w j)).2.1
      have e1 : T + ((j + 1 : ℕ) : ℤ) + 1 = T + ((j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      rw [one_mul]
      exact h1
  have g2 := Model.HO.second_order ht (by norm_num) (by norm_num) one_pos le_rfl hz.2 hz'.2
    (τ := fun j : ℕ => (v (T - (j : ℤ))).2.2)
    (fun j => (h.gen hω _).2.2.trans (by norm_num)) fun j => by
      have h1 := (h.eq_dig (foldIt_sub T i u w j)).2.2
      have e1 : T - ((j + 1 : ℕ) : ℤ) - 1 = T - ((j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      exact h1
  have g3 := h.eq_fold (foldIt_self T i u w)
  have g4 := taylor_two (M.hF t) (M.hF' t) (convex_abs (fctr i) (1 / 2000)) (k := 2000)
    (ε := 1 / 10 ^ 40) (fun z hz => by
      have := M.fold_two t ht i z hz
      norm_num at this ⊢
      exact this) hT.1 hy
  rw [hx'.1] at g1
  rw [hz'.1] at g2
  simp only [Nat.cast_one, Nat.cast_zero, add_zero, sub_zero] at g1 g2
  rw [g3] at g4
  change M.F t (v T).1 - (v (T + 1)).1 - 1 / 1000000000000 * (v (T - 1)).1 ≤ _
  have g5 := sq_nonneg (y - (v T).1)
  have g6 := (abs_le.1 g1).2
  have g7 := (abs_le.1 g2).2
  have g8 := (abs_le.1 g4).1
  linarith

private theorem Model.exists_val (M : Model) (ht : ‖t‖ ≤ 1 / 2) (i : Fin 80) (u w : ℕ → Dig) :
    ∃ E, M.Val t i u w E := by
  obtain ⟨v, hv⟩ := M.exists_sol ht (adm_foldIt 0 i u w)
  exact ⟨_, hv.val ht⟩

private theorem abs_le_one_of_fold {y : ℝ} (hy : |y - fctr i| ≤ 1 / 2000) : |y| ≤ 1 := by
  have h1 := fctr_mem i
  rw [abs_le] at *
  constructor <;> linarith

private theorem Model.Val.shift (ht : ‖t‖ ≤ 1 / 2) {E E' G e : ℝ} (h : M.Val t i u w E)
    (h' : M.Val t i u' w' E')
    (hG : ∀ y x z x' z', |y - fctr i| ≤ 1 / 2000 → M.Half t 1 (1 / 1000000000000) u y x →
      M.Half t (1 / 1000000000000) 1 w y z → M.Half t 1 (1 / 1000000000000) u' y x' →
      M.Half t (1 / 1000000000000) 1 w' y z' →
      |x' 1 - x 1 + 1 / 1000000000000 * (z' 1 - z 1) - G| ≤ e) :
    |E' - (E - G)| ≤ e := by
  obtain ⟨⟨y, x, z, hy, hx, hz, hE⟩, hmin⟩ := h
  obtain ⟨⟨y', x', z', hy', hx', hz', hE'⟩, hmin'⟩ := h'
  obtain ⟨x₁, hx₁⟩ := (M.dir_fwd ht).1 u' y (abs_le_one_of_fold hy)
  obtain ⟨z₁, hz₁⟩ := (M.dir_bwd ht).1 w' y (abs_le_one_of_fold hy)
  obtain ⟨x₂, hx₂⟩ := (M.dir_fwd ht).1 u y' (abs_le_one_of_fold hy')
  obtain ⟨z₂, hz₂⟩ := (M.dir_bwd ht).1 w y' (abs_le_one_of_fold hy')
  have h1 := hmin' y x₁ z₁ hy hx₁ hz₁
  have h2 := hmin y' x₂ z₂ hy' hx₂ hz₂
  have h3 := abs_le.1 (hG y x z x₁ z₁ hy hx hz hx₁ hz₁)
  have h4 := abs_le.1 (hG y' x₂ z₂ x' z' hy' hx₂ hz₂ hx' hz')
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The state of the choice of digits after `n` stages. -/
private structure Model.Stage (M : Model) (t : Fin 80 → ℝ) (i : Fin 80) (n : ℕ) (u w : ℕ → Dig)
    (α β E : ℝ) : Prop where
  hu : ∀ j, 2 * n < j → u j = zdig
  hw : ∀ j, n < j → w j = zdig
  α_pos : 0 < α
  β_pos : 0 < β
  su : M.Scale t 1 (1 / 1000000000000) u (2 * n) α
  sw : M.Scale t (1 / 1000000000000) 1 w n β
  lo : 22 / 10 ^ 15 * α ≤ 1 / 1000000000000 * β
  hi : 1 / 1000000000000 * β ≤ 1 / 10 ^ 12 * α
  val : M.Val t i u w E
  small : |E| ≤ α / 2
  α_le : α ≤ (1 / 2) ^ n

private theorem Model.stage_zero (M : Model) (ht : ‖t‖ ≤ 1 / 4) (i : Fin 80) :
    ∃ u w α β E, M.Stage t i 0 u w α β E := by
  have ht' : ‖t‖ ≤ 1 / 2 := ht.trans (by norm_num)
  obtain ⟨E, hE⟩ := M.exists_val ht' i (fun _ => zdig) fun _ => zdig
  refine ⟨fun _ => zdig, fun _ => zdig, 1, 1, E, fun _ _ => rfl, fun _ _ => rfl, one_pos, one_pos,
    M.scale_zero t _ _ _, M.scale_zero t _ _ _, by norm_num, by norm_num, hE, ?_, by norm_num⟩
  obtain ⟨⟨y, x, z, hy, hx, hz, rfl⟩, -⟩ := hE
  have h1 := M.fold_zero t ht' i y hy
  have h2 := (hx.2 1).mem 0 one_pos
  have h3 := (hz.2 0).bd 1
  have h4 : |t i| ≤ 1 / 4 := (norm_le_pi_norm t i).trans ht
  rw [ctr_zdig, slo_zdig, sub_zero, zero_add] at h2
  have h5 : (y - fctr i) ^ 2 ≤ (1 / 2000) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h6 := sq_nonneg (y - fctr i)
  rw [abs_le] at *
  constructor <;> linarith

private theorem Model.Stage.next (ht : ‖t‖ ≤ 1 / 2) {n : ℕ} {α β E : ℝ}
    (h : M.Stage t i n u w α β E) : ∃ u' w' α' β' E', M.Stage t i (n + 1) u' w' α' β' E' := by
  obtain ⟨hu, hw, hα, hβ, su, sw, lo, hi, val, small, α_le⟩ := h
  -- the tuning digit
  obtain ⟨f, S, hf, hfS, hSf⟩ : ∃ (f : Dig) (S : ℝ), slo f = S ∧ |ctr f| ≤ 9 / 10 ∧
      (S = 2000000000000 ∧ 1 / 1000000000000 * β ≤ 1 / 10 ^ 13 * α ∨
        S = 250000000000 ∧ 1 / 10 ^ 13 * α ≤ 1 / 1000000000000 * β) := by
    have hc : ∀ a, |ctr a| ≤ 9 / 10 := fun a => by
      have := ctr_mem a
      rw [abs_le]
      constructor <;> linarith
    rcases le_total (1 / 1000000000000 * β) (1 / 10 ^ 13 * α) with hr | hr
    · exact ⟨.inr true, _, rfl, hc _, Or.inl ⟨by simp [slo], hr⟩⟩
    · exact ⟨.inr false, _, rfl, hc _, Or.inr ⟨by simp [slo], hr⟩⟩
  have hfS' := abs_le.1 hfS
  have hE := abs_le.1 small
  -- the forward grid digit
  obtain ⟨g, hg, hg'⟩ := exists_grid (x := E / α - ctr f / 100000000000000) (by
    have h1 : |E / α| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hα, div_le_iff₀ hα]
      linarith
    rw [abs_le] at *
    constructor <;> linarith)
  have hG1 : |E - α * (ctr g + ctr f / 100000000000000)| ≤ α * (1 / 80000000000000) := by
    have h1 := mul_le_mul_of_nonneg_left hg' hα.le
    rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα] at h1
    have e : α * (E / α - ctr f / 100000000000000 - ctr g) =
        E - α * (ctr g + ctr f / 100000000000000) := by
      field_simp
      ring
    rwa [e] at h1
  -- the backward grid digit
  have hβ' : 0 < 1 / 1000000000000 * β := by positivity
  set γ := 1 / 1000000000000 * β with hγ
  set r := E - α * (ctr g + ctr f / 100000000000000) with hr
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_grid (x := r / γ) (by
    rw [abs_div, abs_of_pos hβ', div_le_iff₀ hβ']
    linarith)
  have hG2 : |r - γ * ctr g₂| ≤ γ * (1 / 80000000000000) := by
    have h1 := mul_le_mul_of_nonneg_left hg₂' hβ'.le
    rw [← abs_of_pos hβ', ← abs_mul, abs_of_pos hβ'] at h1
    have e : γ * (r / γ - ctr g₂) = r - γ * ctr g₂ := by
      field_simp
    rwa [e] at h1
  let u' : ℕ → Dig := fun j => if j = 2 * n + 1 then g else if j = 2 * n + 2 then f else u j
  let w' : ℕ → Dig := fun j => if j = n + 1 then g₂ else w j
  have hu1 : u' (2 * n + 1) = g := ite_eq_left rfl
  have hu2 : u' (2 * n + 2) = f := by
    change (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hu3 : ∀ j < 2 * n, u (j + 1) = u' (j + 1) := fun j hj => by
    change _ = (if _ then _ else _)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hu4 : ∀ j, 2 * (n + 1) < j → u' j = zdig := fun j hj => by
    change (if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hu j (by omega)
  have hw1 : w' (n + 1) = g₂ := ite_eq_left rfl
  have hw3 : ∀ j < n, w (j + 1) = w' (j + 1) := fun j hj => by
    change _ = (if _ then _ else _)
    rw [ite_eq_right (by omega)]
  have hw4 : ∀ j, n + 1 < j → w' j = zdig := fun j hj => by
    change (if _ then _ else _) = _
    rw [ite_eq_right (by omega)]
    exact hw j (by omega)
  obtain ⟨α₁, hα₁, sα₁, a1, a2⟩ := (su.congr hu3).succ ht one_pos le_rfl (by norm_num)
    (by norm_num) (M.dir_fwd ht) hα
  obtain ⟨α₂, hα₂, sα₂, a3, a4⟩ := sα₁.succ ht one_pos le_rfl (by norm_num)
    (by norm_num) (M.dir_fwd ht) hα₁
  obtain ⟨β₁, hβ₁, sβ₁, b1, b2⟩ := (sw.congr hw3).succ ht (by norm_num) (by norm_num) one_pos
    le_rfl (M.dir_bwd ht) hβ
  rw [hu1, hg] at a1 a2
  change _ ≤ α₂ * slo (u' (2 * n + 2)) at a3
  change α₂ * slo (u' (2 * n + 2)) ≤ _ at a4
  rw [hu2, hf] at a3 a4
  rw [hw1, hg₂] at b1 b2
  obtain ⟨E', hE'⟩ := M.exists_val ht i u' w'
  have key : |E' - (E - (α * (ctr g + ctr f / 100000000000000) + γ * ctr g₂))| ≤
      α * (13 / 10 ^ 29) := by
    refine val.shift ht hE' fun y x z x' z' hy hx hz hx' hz' => ?_
    have c1 := hx.incr ht one_pos le_rfl (by norm_num) (by norm_num) hu3 (hu _ (by omega))
      (hu _ (by omega)) (by rw [hu1, hg]) hα su hx'
    have c2 := hz.incr ht (by norm_num) (by norm_num) one_pos le_rfl hw3 (hw _ (by omega))
      (hw _ (by omega)) (by rw [hw1, hg₂]) hβ sw hz'
    have m1 := (hx'.2 (2 * n + 2)).mem (2 * n + 1) (by omega)
    have m2 := (hx'.2 (2 * n + 3)).mem (2 * n + 2) (by omega)
    have m3 := (hz'.2 (n + 2)).mem (n + 1) (by omega)
    have m4 := (hx'.2 0).bd (2 * n + 1)
    have m5 := (hx'.2 (2 * n + 2)).eq (2 * n + 1) (by omega)
    have m6 := M.dig_zero t ht _ _ m1
    change |x' (2 * n + 2) - ctr (u' (2 * n + 2))| ≤ _ at m1
    change |x' (2 * n + 3) - ctr (u' (2 * n + 3))| ≤ 11 / 10 / slo (u' (2 * n + 3)) at m2
    change |z' (n + 2) - ctr (w' (n + 2))| ≤ 11 / 10 / slo (w' (n + 2)) at m3
    rw [← m5] at m6
    change |1 * x' (2 * n + 3) + 1 / 1000000000000 * x' (2 * n + 1) -
      slo (u' (2 * n + 2)) * (x' (2 * n + 2) - ctr (u' (2 * n + 2)))| ≤ _ at m6
    rw [hu4 _ (by omega), ctr_zdig, slo_zdig, sub_zero] at m2
    rw [hw4 _ (by omega), ctr_zdig, slo_zdig, sub_zero] at m3
    rw [hu2, hf] at m6
    rw [hu1] at c1
    rw [hw1] at c2
    have m7 : |x' (2 * n + 2) - ctr f| ≤ 1 / 10 ^ 20 := by
      have hS : 250000000000 ≤ S := by rcases hSf with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
      have h1 : |S * (x' (2 * n + 2) - ctr f)| ≤ 12 / 10 ^ 13 := by
        rw [abs_le] at *
        constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ S)] at h1
      have h2 := mul_le_mul_of_nonneg_right hS (abs_nonneg (x' (2 * n + 2) - ctr f))
      linarith
    have m8 : |α * (x' (2 * n + 2) - ctr f)| ≤ α * (1 / 10 ^ 20) := by
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left m7 hα.le
    have m9 : |γ * z' (n + 2)| ≤ γ * (12 / 10 ^ 15) := by
      rw [abs_mul, abs_of_pos hβ']
      exact mul_le_mul_of_nonneg_left (m3.trans (by norm_num)) hβ'.le
    have c1' := abs_le.1 c1
    have c2' := abs_le.1 c2
    have m8' := abs_le.1 m8
    have m9' := abs_le.1 m9
    have hγ' : β = 1000000000000 * γ := by rw [hγ]; ring
    rw [hγ'] at c2'
    rw [abs_le]
    constructor <;> linarith [c1'.1, c1'.2, c2'.1, c2'.2, m8'.1, m8'.2, m9'.1, m9'.2]
  have key' := abs_le.1 key
  have hG2' := abs_le.1 hG2
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine ⟨u', w', α₂, β₁, E', hu4, hw4, hα₂, hβ₁, sα₂, sβ₁, ?_, ?_, hE', ?_, ?_⟩
  · rcases hSf with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> linarith
  · rcases hSf with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> linarith
  · rw [abs_le]
    rcases hSf with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> constructor <;> linarith
  · rw [pow_succ]
    rcases hSf with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> linarith

private theorem Model.exists_stage (M : Model) (ht : ‖t‖ ≤ 1 / 4) (i : Fin 80) (n : ℕ) :
    ∃ u w α β E, M.Stage t i n u w α β E := by
  induction n with
  | zero => exact M.stage_zero ht i
  | succ n ih =>
    obtain ⟨u, w, α, β, E, h⟩ := ih
    exact h.next (ht.trans (by norm_num))

private theorem Model.fold_lip (M : Model) {t : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2) {i : Fin 80}
    {x y : ℝ} (hx : |x - fctr i| ≤ 1 / 2000) (hy : |y - fctr i| ≤ 1 / 2000) :
    |M.F t y - M.F t x| ≤ 3 * |y - x| :=
  lip_of_deriv (M.hF t) (convex_abs _ _) (fun w hw => by
    have h1 := M.fold_one t ht i w hw
    change |w - fctr i| ≤ 1 / 2000 at hw
    rw [abs_le] at *
    constructor <;> linarith) hx hy

/-- Dependence of the defect at a fold on the itinerary far away and on the parameter. -/
private theorem Model.defect_sub (M : Model) {t t' : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2)
    (ht' : ‖t'‖ ≤ 1 / 2) {ω ω' : ℤ → Sym} (hω : Adm ω) (hω' : Adm ω')
    {v v' : ℤ → ℝ × ℝ × ℝ} (h : M.Sol t ω v) (h' : M.Sol t' ω' v') {T : ℤ} {i : Fin 80}
    (hT : ω T = .fold i) {k : ℕ} (hk : ∀ m : ℤ, |m - T| ≤ (k : ℤ) + 1 → ω m = ω' m) :
    |M.defect t v T - t i - (M.defect t' v' T - t' i)| ≤ 10 * (1 / 2) ^ k + 1 / 10 * ‖t - t'‖ := by
  have hd : ∀ n : ℤ, |n - T| ≤ 1 →
      |(v n).1 - (v' n).1| ≤ 2 * (1 / 2) ^ k + 2 / 10 ^ 40 * ‖t - t'‖ := by
    intro n hn
    have := M.sol_dist ht ht' hω hω' h h' k n fun m hm => hk m (by
      have := abs_sub_le m n T
      omega)
    exact (dist_le_iff.1 this).1
  have h0 := hd T (by simp)
  have h1 := hd (T + 1) (by simp)
  have h2 := hd (T - 1) (by simp)
  have b1 := h.1 T
  have b2 := h'.1 T
  rw [← hk T (by rw [sub_self, abs_zero]; positivity), hT] at b2
  rw [hT] at b1
  have f1 := M.fold_lip ht b2.1 b1.1
  have f2 := M.fold_zero_sub t t' i _ b2.1
  have hT0 := norm_nonneg (t - t')
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  simp only [Model.defect]
  have f3 := f1.trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
  rw [abs_le] at *
  constructor <;> linarith

/-- For every parameter `t` with `‖t‖ ≤ 1 / 4`, there are digits that make the landing defect at
most `11 * (1 / 2) ^ n`. -/
private theorem Model.exists_codes (M : Model) (ht : ‖t‖ ≤ 1 / 4) (i : Fin 80) (n : ℕ) :
    ∃ u w : ℕ → Dig, ∀ (ω : ℤ → Sym) (v : ℤ → ℝ × ℝ × ℝ) (T : ℤ), Adm ω → M.Sol t ω v →
      (∀ m : ℤ, |m - T| ≤ (n : ℤ) + 1 → ω m = foldIt T i u w m) →
      |M.defect t v T| ≤ 11 * (1 / 2) ^ n := by
  have ht' : ‖t‖ ≤ 1 / 2 := ht.trans (by norm_num)
  obtain ⟨u, w, α, β, E, h⟩ := M.exists_stage ht i n
  refine ⟨u, w, fun ω v T hω hv hωT => ?_⟩
  obtain ⟨v', hv'⟩ := M.exists_sol ht' (adm_foldIt T i u w)
  have h1 := hv'.val ht'
  have h2 := h.val
  have h3 : M.defect t v' T = E := by
    obtain ⟨⟨y, x, z, hy, hx, hz, e⟩, hmin⟩ := h1
    obtain ⟨⟨y', x', z', hy', hx', hz', e'⟩, hmin'⟩ := h2
    exact le_antisymm (e' ▸ hmin _ _ _ hy' hx' hz') (e ▸ hmin' _ _ _ hy hx hz)
  have h4 := M.defect_sub ht' ht' hω (adm_foldIt T i u w) hv hv' (T := T) (i := i)
    (by rw [hωT T (by rw [sub_self, abs_zero]; positivity), foldIt_self]) hωT
  rw [h3, sub_self, norm_zero] at h4
  have h5 := h.small
  have h6 := h.α_le
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [abs_le] at *
  constructor <;> linarith

end Codes

section Stages

variable {M : Model}

private theorem exists_fixed {V : Type*} [MetricSpace V] [CompleteSpace V] {S : Set V} {K : ℝ}
    {H : V → V} (hK0 : 0 ≤ K) (hK : K < 1) (hS : IsClosed S)
    (hH : ∀ v ∈ S, ∀ w ∈ S, dist (H v) (H w) ≤ K * dist v w) (hmap : ∀ v ∈ S, H v ∈ S) {v₀ : V}
    (hv₀ : v₀ ∈ S) : ∃ v ∈ S, H v = v := by
  let Y : ℕ → V := fun j => H^[j] v₀
  have hY : ∀ j, Y (j + 1) = H (Y j) := fun j => Function.iterate_succ_apply' H j v₀
  have hYS : ∀ j, Y j ∈ S := by
    intro j
    induction j with
    | zero => exact hv₀
    | succ j ih =>
      rw [hY]
      exact hmap _ ih
  have hstep : ∀ j, dist (Y j) (Y (j + 1)) ≤ dist (Y 0) (Y 1) * K ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hY j, hY (j + 1), pow_succ]
      refine (hH _ (hYS j) _ (hYS (j + 1))).trans ?_
      calc K * dist (Y j) (Y (j + 1)) ≤ K * (dist (Y 0) (Y 1) * K ^ j) := by gcongr
        _ = _ := by ring
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric K _ hK hstep)
  have hvS : v ∈ S := hS.mem_of_tendsto hv (Eventually.of_forall hYS)
  refine ⟨v, hvS, tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 hv)⟩
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have hlim : Tendsto (fun j => K * dist (Y j) v) atTop (𝓝 0) := by
    simpa using hv.const_mul K
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [hY]
  exact hH _ (hYS j) _ hvS

/-- The fold used at the `k`-th passage. -/
private def fol (k : ℕ) : Fin 80 := ⟨k % 80, Nat.mod_lt _ (by norm_num)⟩

private theorem fol_inj {K j j' : ℕ} (h1 : j < K) (h2 : K ≤ j + 80) (h1' : j' < K)
    (h2' : K ≤ j' + 80) (h : fol j = fol j') : j = j' := by
  have : j % 80 = j' % 80 := congrArg Fin.val h
  omega

/-- The itinerary with folds at the times `T k`, with the digits `c k` in a window of radius
`W k` around the `k`-th fold. -/
private noncomputable def chainIt (T W : ℕ → ℕ) (c : ℕ → (ℕ → Dig) × (ℕ → Dig)) (z : ℤ) : Sym :=
  open scoped Classical in
  if h : ∃ k : ℕ, |z - (T k : ℤ)| ≤ (W k : ℤ) then
    foldIt (T h.choose) (fol h.choose) (c h.choose).1 (c h.choose).2 z
  else .dig zdig

section Itinerary

variable {T W : ℕ → ℕ} {c c' : ℕ → (ℕ → Dig) × (ℕ → Dig)}

private theorem window_lt (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) {j k : ℕ}
    (h : j < k) : T j + W j + W k < T k := by
  induction k, h using Nat.le_induction with
  | base =>
    have := hT j
    change T j + W j + W (j + 1) < T (j + 1)
    omega
  | succ k hk ih =>
    have := hT k
    omega

private theorem fold_mono (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) {j k : ℕ}
    (h : j ≤ k) : T j ≤ T k := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := window_lt hT h
    omega

private theorem chainIt_eq (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) {z : ℤ} {k : ℕ}
    (hz : |z - (T k : ℤ)| ≤ (W k : ℤ)) :
    chainIt T W c z = foldIt (T k) (fol k) (c k).1 (c k).2 z := by
  have h : ∃ k : ℕ, |z - (T k : ℤ)| ≤ (W k : ℤ) := ⟨k, hz⟩
  have hk : h.choose = k := by
    have h1 := abs_le.1 h.choose_spec
    have h2 := abs_le.1 hz
    rcases lt_trichotomy h.choose k with h3 | h3 | h3
    · have := window_lt hT h3
      omega
    · exact h3
    · have := window_lt hT h3
      omega
  rw [chainIt, dite_eq_left h, hk]

private theorem chainIt_fold (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) (k : ℕ) :
    chainIt T W c (T k) = .fold (fol k) := by
  rw [chainIt_eq hT (k := k) (by simp), foldIt_self]

private theorem chainIt_dig (c : ℕ → (ℕ → Dig) × (ℕ → Dig)) {z : ℤ}
    (hz : ∀ k : ℕ, z ≠ T k) : ∃ a, chainIt T W c z = .dig a := by
  rw [chainIt]
  split_ifs with h
  · rw [foldIt, ite_eq_right (hz _)]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem adm_chainIt (c : ℕ → (ℕ → Dig) × (ℕ → Dig)) : Adm (chainIt T W c) := by
  intro n x h
  rw [chainIt] at h
  split_ifs at h
  exact adm_foldIt _ _ _ _ n x h

private theorem chainIt_congr (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) {K j : ℕ}
    (hc : ∀ k ≤ K, c k = c' k) (hj : j ≤ K) {m : ℤ} (hm : |m - (T j : ℤ)| ≤ (W K : ℤ)) :
    chainIt T W c m = chainIt T W c' m := by
  by_cases h : ∃ k : ℕ, |m - (T k : ℤ)| ≤ (W k : ℤ)
  · obtain ⟨k, hk⟩ := h
    rw [chainIt_eq hT hk, chainIt_eq hT hk]
    have hkK : k ≤ K := by
      by_contra hlt
      have h1 := window_lt hT (not_le.1 hlt)
      have h2 := fold_mono hT hj
      have h3 := abs_le.1 hm
      have h4 := abs_le.1 hk
      omega
    rw [hc k hkK]
  · rw [chainIt, chainIt, dite_eq_right h, dite_eq_right h]

end Itinerary

/-- For a fixed itinerary the defect is the critical value plus a contraction. -/
private theorem Model.defect_lip (M : Model) {t t' : Fin 80 → ℝ} (ht : ‖t‖ ≤ 1 / 2)
    (ht' : ‖t'‖ ≤ 1 / 2) {ω : ℤ → Sym} (hω : Adm ω) {v v' : ℤ → ℝ × ℝ × ℝ} (h : M.Sol t ω v)
    (h' : M.Sol t' ω v') {T : ℤ} {i : Fin 80} (hT : ω T = .fold i) :
    |M.defect t v T - t i - (M.defect t' v' T - t' i)| ≤ 1 / 10 * ‖t - t'‖ := by
  have h2 : Tendsto (fun k : ℕ => 10 * (1 / 2 : ℝ) ^ k + 1 / 10 * ‖t - t'‖) atTop
      (𝓝 (10 * 0 + 1 / 10 * ‖t - t'‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).add_const _
  have h3 := ge_of_tendsto' h2 fun k =>
    M.defect_sub ht ht' hω hω h h' hT (k := k) fun _ _ => rfl
  simpa using h3

/-- The parameter and the digits after `K` stages. -/
private def Model.Good (M : Model) (T W n : ℕ → ℕ) (K : ℕ)
    (s : (Fin 80 → ℝ) × (ℕ → (ℕ → Dig) × (ℕ → Dig))) : Prop :=
  ‖s.1‖ + 26 * (1 / 2) ^ n K ≤ 1 / 4 ∧ ∀ j < K, K ≤ j + 80 → ∀ v,
    M.Sol s.1 (chainIt T W s.2) v → M.defect s.1 v (T j) = 0

private theorem Model.Good.next {T W n : ℕ → ℕ} (hn : StrictMono n)
    (hW : ∀ k, W k = n (k + 1) + 1) (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) {K : ℕ}
    {s : (Fin 80 → ℝ) × (ℕ → (ℕ → Dig) × (ℕ → Dig))} (h : M.Good T W n K s) :
    ∃ s', M.Good T W n (K + 1) s' ∧ ‖s'.1 - s.1‖ ≤ 13 * (1 / 2) ^ n K ∧
      ∀ j ≠ K, s'.2 j = s.2 j := by
  obtain ⟨t, c⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have hp : (0 : ℝ) < (1 / 2) ^ n K := by positivity
  have ht : ‖t‖ ≤ 1 / 4 := by linarith
  have ht' : ‖t‖ ≤ 1 / 2 := by linarith
  have hnK : ((1 : ℝ) / 2) ^ n (K + 1) ≤ (1 / 2) ^ n K / 2 := by
    have h3 : n K + 1 ≤ n (K + 1) := hn (Nat.lt_succ_self K)
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3).trans_eq ?_
    rw [pow_succ]
    ring
  obtain ⟨u, w, huw⟩ := M.exists_codes ht (fol K) (n (K + 1))
  set c' : ℕ → (ℕ → Dig) × (ℕ → Dig) := fun j => if j = K then (u, w) else c j with hc'
  have hcK : c' K = (u, w) := ite_eq_left rfl
  have hcj : ∀ j ≠ K, c' j = c j := fun j hj => ite_eq_right hj
  have hω := adm_chainIt (T := T) (W := W) c'
  have hdef : ∀ j < K + 1, K + 1 ≤ j + 80 → ∀ v, M.Sol t (chainIt T W c') v →
      |M.defect t v (T j)| ≤ 11 * (1 / 2) ^ n K := by
    intro j hj hj' v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjK | rfl
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      obtain ⟨v₀, hv₀⟩ := M.exists_sol ht' (adm_chainIt (T := T) (W := W) c)
      have h3 := M.defect_sub ht' ht' hω (adm_chainIt (T := T) (W := W) c) hv hv₀ (T := T j)
        (chainIt_fold hT j) (k := n (K' + 1)) fun m hm =>
          chainIt_congr hT (K := K') (j := j) (fun k hk => hcj k (by omega)) (by omega)
            (by rw [hW]; push_cast; exact hm)
      rw [h2 j hjK (by omega) v₀ hv₀, sub_self, norm_zero] at h3
      have h4 : M.defect t v (T j) - t (fol j) - (0 - t (fol j)) = M.defect t v (T j) := by ring
      rw [h4] at h3
      linarith
    · have h3 := huw _ v (T j) hω hv fun m hm => by
        rw [chainIt_eq hT (k := j) (by rw [hW]; push_cast; exact hm), hcK]
      linarith
  choose! sol hsol using fun (t' : Fin 80 → ℝ) (ht' : ‖t'‖ ≤ 1 / 2) => M.exists_sol ht' hω
  classical
  let H : (Fin 80 → ℝ) → (Fin 80 → ℝ) := fun t' i =>
    if h : ∃ j, j < K + 1 ∧ K + 1 ≤ j + 80 ∧ fol j = i then
      t' i - M.defect t' (sol t') (T h.choose) else t i
  have hball : ∀ t' ∈ Metric.closedBall t (13 * (1 / 2) ^ n K), ‖t'‖ ≤ 1 / 2 := by
    intro t' h3
    rw [mem_closedBall_iff_norm] at h3
    have := norm_le_norm_add_norm_sub' t' t
    linarith
  have hlip : ∀ t₁ t₂, ‖t₁‖ ≤ 1 / 2 → ‖t₂‖ ≤ 1 / 2 → dist (H t₁) (H t₂) ≤ 1 / 10 * dist t₁ t₂ := by
    intro t₁ t₂ g₁ g₂
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    by_cases h : ∃ j, j < K + 1 ∧ K + 1 ≤ j + 80 ∧ fol j = i
    · have h3 := M.defect_lip g₁ g₂ hω (hsol _ g₁) (hsol _ g₂) (chainIt_fold hT h.choose)
      rw [h.choose_spec.2.2] at h3
      have e : (H t₁ - H t₂) i = -(M.defect t₁ (sol t₁) (T h.choose) - t₁ i -
          (M.defect t₂ (sol t₂) (T h.choose) - t₂ i)) := by
        simp only [H, Pi.sub_apply, dite_eq_left h]
        ring
      rw [e, norm_neg]
      exact h3
    · have e : (H t₁ - H t₂) i = 0 := by simp only [H, Pi.sub_apply, dite_eq_right h, sub_self]
      rw [e, norm_zero]
      positivity
  have hstart : ‖H t - t‖ ≤ 11 * (1 / 2) ^ n K := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    by_cases h : ∃ j, j < K + 1 ∧ K + 1 ≤ j + 80 ∧ fol j = i
    · have h3 := hdef _ h.choose_spec.1 h.choose_spec.2.1 _ (hsol t ht')
      have e : (H t - t) i = -M.defect t (sol t) (T h.choose) := by
        simp only [H, Pi.sub_apply, dite_eq_left h]
        ring
      rw [e, norm_neg]
      exact h3
    · have e : (H t - t) i = 0 := by simp only [H, Pi.sub_apply, dite_eq_right h, sub_self]
      rw [e, norm_zero]
      positivity
  obtain ⟨t', hS, hfix⟩ := exists_fixed (S := Metric.closedBall t (13 * (1 / 2) ^ n K))
    (H := H) (K := 1 / 10) (by norm_num) (by norm_num) Metric.isClosed_closedBall
    (fun a ha b hb => hlip a b (hball a ha) (hball b hb))
    (fun a ha => by
      have h3 := hlip a t (hball a ha) ht'
      have h4 := norm_sub_le_norm_sub_add_norm_sub (H a) (H t) t
      rw [mem_closedBall_iff_norm] at ha ⊢
      rw [dist_eq_norm, dist_eq_norm] at h3
      linarith) (Metric.mem_closedBall_self (by positivity))
  have g' := hball t' hS
  rw [mem_closedBall_iff_norm] at hS
  refine ⟨(t', c'), ⟨?_, fun j hj hj' v hv => ?_⟩, hS, hcj⟩
  · have := norm_le_norm_add_norm_sub' t' t
    change ‖t'‖ + _ ≤ _
    linarith
  · have h : ∃ j', j' < K + 1 ∧ K + 1 ≤ j' + 80 ∧ fol j' = fol j := ⟨j, hj, hj', rfl⟩
    have e : h.choose = j := fol_inj h.choose_spec.1 h.choose_spec.2.1 hj hj' h.choose_spec.2.2
    have h3 : H t' (fol j) = t' (fol j) := by rw [hfix]
    simp only [H, dite_eq_left h] at h3
    rw [e] at h3
    have h4 := M.defect_lip g' g' hω hv (hsol t' g') (chainIt_fold hT j)
    rw [sub_self, norm_zero, mul_zero] at h4
    have h5 := abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _))
    change M.defect t' v (T j) = 0
    linarith

/-- A parameter and an itinerary with a fold at each `T k`, landing with tiny defects. -/
private theorem Model.exists_chain (M : Model) {T W n : ℕ → ℕ} (hn : StrictMono n)
    (hn0 : 7 ≤ n 0) (hW : ∀ k, W k = n (k + 1) + 1)
    (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) :
    ∃ t c v, ‖t‖ ≤ 1 / 2 ∧ M.Sol t (chainIt T W c) v ∧
      ∀ k, |M.defect t v (T k)| ≤ 40 * (1 / 2) ^ n (k + 80) := by
  have h0 : M.Good T W n 0 (0, fun _ => (fun _ => zdig, fun _ => zdig)) := by
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    have : ((1 : ℝ) / 2) ^ n 0 ≤ (1 / 2) ^ 7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn0
    change ‖(0 : Fin 80 → ℝ)‖ + _ ≤ _
    rw [norm_zero]
    norm_num at this ⊢
    linarith
  choose! f hf1 hf2 hf3 using fun K s (h : M.Good T W n K s) => h.next hn hW hT
  let s : ℕ → (Fin 80 → ℝ) × (ℕ → (ℕ → Dig) × (ℕ → Dig)) :=
    fun K => Nat.rec (0, fun _ => (fun _ => zdig, fun _ => zdig)) (fun K s => f K s) K
  have hs : ∀ K, M.Good T W n K (s K) := by
    intro K
    induction K with
    | zero => exact h0
    | succ K ih => exact hf1 K _ ih
  have hstep : ∀ K, ‖(s (K + 1)).1 - (s K).1‖ ≤ 13 * (1 / 2) ^ n K := fun K => hf2 K _ (hs K)
  have hcodes : ∀ K, ∀ j ≠ K, (s (K + 1)).2 j = (s K).2 j := fun K => hf3 K _ (hs K)
  have hnadd : ∀ K j, n K + j ≤ n (K + j) := by
    intro K j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have := hn (Nat.lt_succ_self (K + j))
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih this)
  have hgeo : ∀ K j, dist (s (K + j)).1 (s (K + (j + 1))).1 ≤
      13 * (1 / 2) ^ n K * (1 / 2) ^ j := by
    intro K j
    rw [dist_comm, dist_eq_norm, mul_assoc, ← pow_add]
    refine (hstep (K + j)).trans ?_
    gcongr 13 * ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hnadd K j)
  have hcau : CauchySeq fun K => (s K).1 := by
    refine cauchySeq_of_le_geometric (1 / 2) (13 * (1 / 2) ^ n 0) (by norm_num) fun j => ?_
    simpa using hgeo 0 j
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete hcau
  have hdist : ∀ K, ‖t - (s K).1‖ ≤ 26 * (1 / 2) ^ n K := by
    intro K
    have h1 : Tendsto (fun j => (s (K + j)).1) atTop (𝓝 t) := by
      have := (tendsto_add_atTop_iff_nat K).2 ht
      simpa [Nat.add_comm] using this
    have h2 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) _ (by norm_num) (hgeo K) h1
    rw [dist_comm, dist_eq_norm] at h2
    refine h2.trans_eq ?_
    norm_num
    ring
  have ht' : ‖t‖ ≤ 1 / 2 := by
    have h1 := hdist 0
    have h2 := (hs 0).1
    have h3 := norm_le_norm_add_norm_sub' t (s 0).1
    linarith
  let c : ℕ → (ℕ → Dig) × (ℕ → Dig) := fun j => (s (j + 1)).2 j
  have hc : ∀ K, ∀ j < K, c j = (s K).2 j := by
    intro K
    induction K with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ K ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [hcodes K j h.ne]
        exact ih j h
      · rfl
  obtain ⟨v, hv⟩ := M.exists_sol ht' (adm_chainIt (T := T) (W := W) c)
  refine ⟨t, c, v, ht', hv, fun k => ?_⟩
  have h1 := hs (k + 80)
  have hp : (0 : ℝ) < (1 / 2) ^ n (k + 80) := by positivity
  have g1 : ‖(s (k + 80)).1‖ ≤ 1 / 2 := by linarith [h1.1]
  obtain ⟨v', hv'⟩ := M.exists_sol g1 (adm_chainIt (T := T) (W := W) (s (k + 80)).2)
  have h2 := h1.2 k (by omega) le_rfl v' hv'
  have h3 := M.defect_sub ht' g1 (adm_chainIt _) (adm_chainIt _) hv hv' (T := T k)
    (chainIt_fold hT k) (k := n (k + 80)) fun m hm =>
      chainIt_congr hT (K := k + 79) (j := k) (fun j hj => hc (k + 80) j (by omega)) (by omega)
        (by rw [hW]; push_cast; exact hm)
  have h4 := hdist (k + 80)
  have h5 : |t (fol k) - (s (k + 80)).1 (fol k)| ≤ ‖t - (s (k + 80)).1‖ :=
    norm_le_pi_norm (t - (s (k + 80)).1) (fol k)
  rw [h2] at h3
  rw [abs_le] at *
  constructor <;> linarith

end Stages

section Sizes

/-- Block sizes that grow by a factor of about `11 / 10`. -/
private def gro (H : ℕ) : ℕ → ℕ
  | 0 => H
  | k + 1 => gro H k + gro H k / 10 + 1

private theorem gro_succ (H k : ℕ) : gro H (k + 1) = gro H k + gro H k / 10 + 1 := rfl

private theorem gro_mono (H : ℕ) : StrictMono (gro H) :=
  strictMono_nat_of_lt_succ fun k => by rw [gro_succ]; omega

private theorem gro_ge (H k : ℕ) : H + k ≤ gro H k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [gro_succ]; omega

private theorem gro_pow (H k j : ℕ) : 11 ^ j * gro H k ≤ 10 ^ j * gro H (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 11 * gro H (k + j) ≤ 10 * gro H (k + (j + 1)) := by
      rw [← Nat.add_assoc, gro_succ]
      omega
    calc 11 ^ (j + 1) * gro H k = 11 * (11 ^ j * gro H k) := by ring
      _ ≤ 11 * (10 ^ j * gro H (k + j)) := Nat.mul_le_mul_left _ ih
      _ = 10 ^ j * (11 * gro H (k + j)) := by ring
      _ ≤ 10 ^ j * (10 * gro H (k + (j + 1))) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring

private theorem gro_far (H k : ℕ) : 1000 * gro H k ≤ gro H (k + 79) := by
  have h1 := gro_pow H k 79
  have h2 : 1000 * 10 ^ 79 ≤ 11 ^ 79 := by norm_num
  refine Nat.le_of_mul_le_mul_left (c := 10 ^ 79) ?_ (by positivity)
  calc 10 ^ 79 * (1000 * gro H k) = 1000 * 10 ^ 79 * gro H k := by ring
    _ ≤ 11 ^ 79 * gro H k := Nat.mul_le_mul_right _ h2
    _ ≤ _ := h1

/-- Domain sizes for the fold chain: `r` for the stable direction and a multiple of `r ^ 2` for the
unstable direction. -/
private theorem exists_sizes (C : ℝ) : ∃ (n : ℕ → ℕ) (r : ℕ → ℝ), StrictMono n ∧
    7 ≤ n 0 ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ k, r k * (200000000000000 * (16 + 40 * C)) ≤ 1) ∧
    (∀ k, 2 * 200000000000000 ^ (n (k + 1) + n (k + 2) + 2) * ((4 + 10 * C) * r k ^ 2) ≤
      r (k + 1) / 2) ∧
    (∀ k, 2 * r k * (1 / 10 ^ 23) ^ (n (k + 1) + n (k + 2) + 2) ≤ r (k + 1) ^ 2) ∧
    ∀ k, 40 * (1 / 2) ^ n (k + 81) ≤ r (k + 1) ^ 2 := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (16 + 40 * C) (by norm_num : (1 : ℝ) < 200000000000000)
  set σ : ℝ := 200000000000000 with hσ
  have hσ0 : 0 < σ := by norm_num [hσ]
  have hσ1 : 1 ≤ σ := by norm_num [hσ]
  set H : ℕ := 10 * s + 100 with hH
  have hge : ∀ k, H ≤ gro H k := fun k => by have := gro_ge H k; omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → σ ^ a ≤ σ ^ b := fun h => pow_le_pow_right₀ hσ1 h
  have hr : ∀ k, 0 < σ ^ (5 * gro H (k + 1)) := fun k => by positivity
  refine ⟨fun k => 2 * gro H k, fun k => (σ ^ (5 * gro H (k + 1)))⁻¹, ?_, ?_,
    fun k => inv_pos.2 (hr k), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b h => by have := gro_mono H h; change 2 * _ < 2 * _; omega
  · have := hge 0
    change 7 ≤ 2 * gro H 0
    omega
  · refine squeeze_zero (fun k => (inv_pos.2 (hr k)).le) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have h1 : k ≤ 5 * gro H (k + 1) := by have := gro_ge H (k + 1); omega
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num [hσ]) k).trans (hpow h1)
  · intro k
    rw [inv_mul_le_iff₀ (hr k), mul_one]
    calc σ * (16 + 40 * C) ≤ σ * σ ^ s := by gcongr
      _ = σ ^ (s + 1) := by ring
      _ ≤ _ := hpow (by have := hge (k + 1); omega)
  · intro k
    change 2 * σ ^ (2 * gro H (k + 1) + 2 * gro H (k + 2) + 2) * _ ≤ (σ ^ (5 * gro H (k + 2)))⁻¹ / 2
    have e1 : gro H (k + 2) = gro H (k + 1) + gro H (k + 1) / 10 + 1 := rfl
    have h1 := hge (k + 1)
    set p := gro H (k + 1)
    set q := gro H (k + 2)
    have h2 : σ ^ (2 * p + 2 * q + 2) * σ ^ s * σ ^ (5 * q) ≤ σ ^ (5 * p) * σ ^ (5 * p) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact hpow (by omega)
    have hp : 0 < σ ^ (5 * p) := by positivity
    have hq : 0 < σ ^ (5 * q) := by positivity
    have h3 : σ ^ (2 * p + 2 * q + 2) * (16 + 40 * C) * σ ^ (5 * q) ≤
        σ ^ (5 * p) * σ ^ (5 * p) := le_trans (by gcongr) h2
    change 2 * σ ^ (2 * p + 2 * q + 2) * ((4 + 10 * C) * ((σ ^ (5 * p))⁻¹) ^ 2) ≤ _
    have e2 : 2 * σ ^ (2 * p + 2 * q + 2) * ((4 + 10 * C) * ((σ ^ (5 * p))⁻¹) ^ 2) =
        σ ^ (2 * p + 2 * q + 2) * (16 + 40 * C) * σ ^ (5 * q) /
          (σ ^ (5 * p) * σ ^ (5 * p)) * ((σ ^ (5 * q))⁻¹ / 2) := by
      field_simp
      ring
    rw [e2]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact h3
  · intro k
    change 2 * (σ ^ (5 * gro H (k + 1)))⁻¹ * (1 / 10 ^ 23) ^ (2 * gro H (k + 1) +
      2 * gro H (k + 2) + 2) ≤ ((σ ^ (5 * gro H (k + 2)))⁻¹) ^ 2
    have e1 : gro H (k + 2) = gro H (k + 1) + gro H (k + 1) / 10 + 1 := rfl
    have h1 := hge (k + 1)
    set p := gro H (k + 1)
    set q := gro H (k + 2)
    have e3 : 2 * p + 2 * q + 2 = 2 * (p + q + 1) := by ring
    have h2 : ((1 : ℝ) / 10 ^ 23) ^ (2 * p + 2 * q + 2) ≤ (σ ^ (3 * (p + q + 1)))⁻¹ := by
      rw [e3, pow_mul, pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num [hσ]) _
    have h3 : 2 * σ ^ (5 * q + 5 * q) ≤ σ ^ (5 * p + 3 * (p + q + 1)) := by
      calc 2 * σ ^ (5 * q + 5 * q) ≤ σ * σ ^ (5 * q + 5 * q) := by
            gcongr
            norm_num [hσ]
        _ = σ ^ (5 * q + 5 * q + 1) := by ring
        _ ≤ _ := hpow (by omega)
    calc 2 * (σ ^ (5 * p))⁻¹ * (1 / 10 ^ 23) ^ (2 * p + 2 * q + 2) ≤
          2 * (σ ^ (5 * p))⁻¹ * (σ ^ (3 * (p + q + 1)))⁻¹ := by gcongr
      _ = 2 / σ ^ (5 * p + 3 * (p + q + 1)) := by
          rw [pow_add, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ 1 / σ ^ (5 * q + 5 * q) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact h3
      _ = _ := by
          rw [pow_add, one_div, mul_inv, sq]
  · intro k
    change 40 * (1 / 2) ^ (2 * gro H (k + 81)) ≤ ((σ ^ (5 * gro H (k + 2)))⁻¹) ^ 2
    have h1 := hge (k + 2)
    have h2 : 1000 * gro H (k + 2) ≤ gro H (k + 81) := gro_far H (k + 2)
    set q := gro H (k + 2)
    set m := gro H (k + 81)
    have h3 : 40 * (σ ^ (5 * q)) ^ 2 ≤ 2 ^ (2 * m) := by
      have h4 : σ ≤ 2 ^ 48 := by norm_num [hσ]
      calc 40 * (σ ^ (5 * q)) ^ 2 ≤ 2 ^ 6 * ((2 ^ 48) ^ (5 * q)) ^ 2 :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ hσ0.le h4 _) 2) (by positivity) (by positivity)
        _ = 2 ^ (6 + 480 * q) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, show 6 + 48 * (5 * q * 2) = 6 + 480 * q by omega]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : 0 < (σ ^ (5 * q)) ^ 2 := by positivity
    rw [inv_pow, le_inv_comm₀ (by positivity) hq, one_div, inv_pow, mul_inv, inv_inv]
    rw [inv_mul_eq_div, le_div_iff₀ (by norm_num), mul_comm]
    exact h3

end Sizes

section Assembly

variable {M : Model} {t : Fin 80 → ℝ}

private theorem eval_map_real (p : Polynomial ℝ) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom Complex.ofRealHom x

private theorem Model.eval_poly (M : Model) (t : Fin 80 → ℝ) (x : ℝ) :
    ((M.poly t).map Complex.ofRealHom).eval (x : ℂ) = (M.F t x : ℂ) := by
  rw [eval_map_real, M.poly_zero]

private theorem Model.eval_deriv (M : Model) (t : Fin 80 → ℝ) (x : ℝ) :
    ((M.poly t).map Complex.ofRealHom).derivative.eval (x : ℂ) = (M.F' t x : ℂ) := by
  rw [Polynomial.derivative_map, eval_map_real, M.poly_one]

private theorem Model.two_le_natDegree (M : Model) (ht : ‖t‖ ≤ 1 / 2) :
    2 ≤ ((M.poly t).map Complex.ofRealHom).natDegree := by
  rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  by_contra h
  have h1 := Polynomial.iterate_derivative_eq_zero (p := M.poly t) (x := 2) (by omega)
  have h2 : (M.poly t).derivative.derivative = 0 := h1
  have h3 := M.fold_two t ht 0 (fctr 0) (by norm_num)
  rw [← M.poly_two, h2, Polynomial.eval_zero] at h3
  norm_num at h3

private theorem norm_coe (x : ℝ) : ‖(x : ℂ)‖ = |x| := Complex.norm_real x

/-- The positions between two folds are given by digits. -/
private theorem between {T W : ℕ → ℕ} (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1)
    (c : ℕ → (ℕ → Dig) × (ℕ → Dig)) {k i : ℕ} (hi : i < W k + W (k + 1)) :
    ∃ a, chainIt T W c ((T k + i + 1 : ℕ) : ℤ) = .dig a := by
  refine chainIt_dig c fun j hj => ?_
  have hj' : T k + i + 1 = T j := by exact_mod_cast hj
  have h1 := hT k
  rcases lt_or_ge k j with h | h
  · have := fold_mono hT (Nat.succ_le_of_lt h)
    change T (k + 1) ≤ T j at this
    omega
  · have := fold_mono hT h
    omega

/-- The equations and bounds at the digit positions of a block. -/
private theorem Model.dig_block (M : Model) (ht : ‖t‖ ≤ 1 / 2) {T W : ℕ → ℕ}
    (hT : ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1) (c : ℕ → (ℕ → Dig) × (ℕ → Dig))
    {v : ℤ → ℝ × ℝ × ℝ} (hv : M.Sol t (chainIt T W c) v) (k i : ℕ) (hi : i < W k + W (k + 1)) :
    (v ((T k + i + 2 : ℕ) : ℤ)).1 + 1 / 1000000000000 * (v ((T k + i : ℕ) : ℤ)).1 =
      M.F t (v ((T k + i + 1 : ℕ) : ℤ)).1 ∧
    (v ((T k + i + 1 : ℕ) : ℤ)).2.1 * (M.F' t (v ((T k + i + 1 : ℕ) : ℤ)).1 -
      (v ((T k + i + 2 : ℕ) : ℤ)).2.1) = 1 / 1000000000000 ∧
    (v ((T k + i + 1 : ℕ) : ℤ)).2.2 * (M.F' t (v ((T k + i + 1 : ℕ) : ℤ)).1 -
      1 / 1000000000000 * (v ((T k + i : ℕ) : ℤ)).2.2) = 1 ∧
    |M.F' t (v ((T k + i + 1 : ℕ) : ℤ)).1| ≤ 100000000000001 ∧
    -(3 / 4) ≤ (v ((T k + i + 1 : ℕ) : ℤ)).1 := by
  obtain ⟨a, ha⟩ := between hT c hi
  have h1 := hv.eq_dig ha
  have e1 : ((T k + i + 1 : ℕ) : ℤ) + 1 = ((T k + i + 2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((T k + i + 1 : ℕ) : ℤ) - 1 = ((T k + i : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2] at h1
  have h2 := hv.1 ((T k + i + 1 : ℕ) : ℤ)
  rw [ha] at h2
  have h3 := M.dig_one t ht a _ h2.1
  have h4 := slo_le a
  have h5 := slo_ge a
  have h6 := h2.1.trans (rad_le a)
  have h7 := ctr_mem a
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, ?_⟩
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_le] at h6
    linarith

/-- The solution along the itinerary is a fold chain. -/
private theorem Model.nonempty_chain (M : Model) {C : ℝ} (hC : 0 ≤ C) : ∃ t, ‖t‖ ≤ 1 / 2 ∧
    Nonempty (FoldChain ((M.poly t).map Complex.ofRealHom) ((1 / 1000000000000 : ℝ) : ℂ) C 1
      200000000000000 (1 / 200000000000000000000000) (1 / 10 ^ 23)
      (1 / 200000000000000000000000)) := by
  obtain ⟨n, r, hn, hn0, hr0, hrt, hr1, hr2, hr3, hr4⟩ := exists_sizes C
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, ∀ k, W k = n (k + 1) + 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℕ → ℕ, T 0 = 0 ∧ ∀ k, T (k + 1) = T k + W k + W (k + 1) + 1 :=
    ⟨fun k => Nat.rec 0 (fun k T => T + W k + W (k + 1) + 1) k, rfl, fun _ => rfl⟩
  obtain ⟨t, c, v, ht, hv, hd⟩ := M.exists_chain hn hn0 hW hT
  have hω := adm_chainIt (T := T) (W := W) c
  have hgen := fun n => hv.gen hω n
  have hL : ∀ k, W k + W (k + 1) = n (k + 1) + n (k + 2) + 2 := fun k => by
    have h1 : W (k + 1) = n (k + 2) + 1 := hW (k + 1)
    rw [hW, h1]
    omega
  have hdig := M.dig_block ht hT c hv
  have hfold : ∀ k, chainIt T W c ((T k : ℕ) : ℤ) = .fold (fol k) := chainIt_fold hT
  have hbox : ∀ k, |(v ((T k : ℕ) : ℤ)).1 - fctr (fol k)| ≤ 1 / 2000 ∧
      (v ((T k : ℕ) : ℤ)).2.1 = 0 ∧ (v ((T k : ℕ) : ℤ)).2.2 = 0 := fun k => by
    have := hv.1 ((T k : ℕ) : ℤ)
    rw [hfold] at this
    exact this
  have hTL : ∀ k, T k + (W k + W (k + 1)) + 1 = T (k + 1) := fun k => by rw [hT]; ring
  have hTm : ∀ k, ((T (k + 1) : ℕ) : ℤ) - 1 = ((T k + (W k + W (k + 1)) : ℕ) : ℤ) := fun k => by
    rw [← hTL]
    push_cast
    ring
  have hTp : ∀ k, ((T k : ℕ) : ℤ) + 1 = ((T k + 1 : ℕ) : ℤ) := fun k => by push_cast; ring
  have hTk : ∀ k, k ≤ T k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => rw [hT]; omega
  have hb : ‖((1 / 1000000000000 : ℝ) : ℂ)‖ = 1 / 1000000000000 := by
    rw [norm_coe]
    exact abs_of_pos (by norm_num)
  have hr1' : ∀ k, r k ≤ 1 / 3200000000000000 ∧ C * r k ≤ 1 / 8000000000000000 := fun k => by
    have h1 := hr1 k
    have h2 := mul_nonneg hC (hr0 k).le
    have h3 := hr0 k
    constructor <;> linarith
  have hX : ∀ k, 0 ≤ (4 + 10 * C) * r k ^ 2 := fun k => by positivity
  have hXs : ∀ k, (4 + 10 * C) * r k ^ 2 * 200000000000000 ^ (n (k + 1) + n (k + 2) + 2) ≤
      r (k + 1) / 4 := fun k => by linarith [hr2 k]
  refine ⟨t, ht, ⟨{
    L := fun k => W k + W (k + 1)
    T := T
    y := fun n => ((v (n : ℤ)).1 : ℂ)
    s := fun k i => ((v ((T k + i : ℕ) : ℤ)).2.1 : ℂ)
    p := fun k i => ((v ((T k + (i - 1) : ℕ) : ℤ)).2.2 : ℂ)
    E := fun k => (M.defect t v (T (k + 1)) : ℂ)
    r := r
    x := fun k => (2 + 3 * C) * r k ^ 2
    X := fun k => (4 + 10 * C) * r k ^ 2
    T_zero := hT0
    T_succ := fun k => by rw [hT]; ring
    y_le := fun n => by
      rw [norm_coe]
      exact (hgen _).1
    y_rec := fun k i hi => by
      rw [M.eval_poly, ← (hdig k i hi).1]
      push_cast
      ring
    y_fold := fun k => by
      rw [M.eval_poly]
      have h1 : M.defect t v (T (k + 1)) = M.F t (v ((T (k + 1) : ℕ) : ℤ)).1 -
          (v ((T (k + 1) + 1 : ℕ) : ℤ)).1 -
          1 / 1000000000000 * (v ((T k + (W k + W (k + 1)) : ℕ) : ℤ)).1 := by
        rw [Model.defect, hTm, hTp]
      rw [h1]
      push_cast
      ring
    s_rec := fun k i hi => by
      rw [M.eval_deriv]
      have h1 := (hdig k i hi).2.1
      exact_mod_cast h1
    s_le := fun k i hi => by
      rw [norm_coe]
      exact (hgen _).2.1
    slope_le := fun k i hi => by
      rw [M.eval_deriv, ← Complex.ofReal_sub, norm_coe]
      have h1 := (hdig k i hi).2.2.2.1
      have h2 := (hgen ((T k + (i + 2) : ℕ) : ℤ)).2.1
      refine (abs_sub _ _).trans ?_
      linarith
    p_one := fun k => by
      have := (hbox k).2.2
      simpa using this
    p_rec := fun k i hi => by
      rw [M.eval_deriv]
      have h1 := (hdig k i hi).2.2.1
      exact_mod_cast h1
    p_le := fun k i hi => by
      have h1 := (hgen ((T k + (i + 2 - 1) : ℕ) : ℤ)).2.2
      rw [norm_mul, hb, norm_coe]
      constructor
      · exact h1.trans (by norm_num)
      · refine (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans (by norm_num)
    tangency := fun k => by
      rw [M.eval_deriv, hv.eq_fold (hfold (k + 1)), hTm, hTp, Nat.add_sub_cancel]
      push_cast
      ring
    r_pos := hr0 0
    x_pos := by
      have := hr0 0
      positivity
    x_nonneg := fun k => by positivity
    X_eq := fun k => by ring
    r_half := fun k => (hr1' k).1.trans (by norm_num)
    r_small := fun k => by linarith [(hr1' k).2]
    X_small := fun k => by
      have h1 := hXs k
      have h2 := (hr1' (k + 1)).1
      simp only [hL]
      rw [pow_succ (200000000000000 : ℝ)]
      linarith
    X_small' := fun k => by
      have h1 := mul_le_mul_of_nonneg_left (hXs k) hC
      have h2 := (hr1' (k + 1)).2
      simp only [hL]
      rw [pow_succ (200000000000000 : ℝ)]
      linarith
    r_next := fun k => by
      have h1 := hr2 k
      have h2 := hr3 k
      have h3 := hr0 k
      have h4 := hr0 (k + 1)
      have h5 := (hr1' (k + 1)).1
      simp only [hL]
      have h6 : ((1 : ℝ) / 200000000000000000000000) ^ (n (k + 1) + n (k + 2) + 2 + 1) ≤
          (1 / 10 ^ 23) ^ (n (k + 1) + n (k + 2) + 2) :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      have h7 := mul_le_mul_of_nonneg_right h6 h3.le
      have h8 : r (k + 1) ^ 2 ≤ r (k + 1) := by nlinarith
      linarith
    x_next := fun k => by
      have h1 := hr2 k
      have h2 := hr3 k
      have h3 : |M.defect t v (T (k + 1))| ≤ r (k + 1) ^ 2 := (hd (k + 1)).trans (hr4 k)
      have h4 := hX k
      rw [hb, norm_coe]
      simp only [hL]
      set N := n (k + 1) + n (k + 2) + 2
      have h5 : (4 + 10 * C) * r k ^ 2 * 200000000000000 ^ N ≤ r (k + 1) := by
        linarith [hXs k, hr0 (k + 1)]
      have h6 : ((4 + 10 * C) * r k ^ 2) ^ 2 * (200000000000000 ^ N) ^ 2 ≤ (r (k + 1) / 4) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hXs k) 2
      have h7 := mul_le_mul_of_nonneg_left h6 hC
      have h8 := sq_nonneg (r (k + 1))
      have h9 := mul_nonneg hC h8
      have h10 : 0 ≤ C * (((4 + 10 * C) * r k ^ 2) ^ 2 * (200000000000000 ^ N) ^ 2) := by
        positivity
      linarith
    r_tendsto := hrt
    not_periodic := fun d hd0 hlim => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 100) (by norm_num)
      have h1 := hN (T (N + d)) (by have := hTk (N + d); omega)
      rw [Real.dist_eq, sub_zero, abs_norm, ← Complex.ofReal_sub, norm_coe] at h1
      have h2 : d ≤ n (N + d + 1) := by
        have := hn.le_apply (x := N + d + 1)
        omega
      have h3 := (hdig (N + d) (d - 1) (by rw [hL]; omega)).2.2.2.2
      have e : T (N + d) + (d - 1) + 1 = T (N + d) + d := by omega
      rw [e] at h3
      have h4 := (hbox (N + d)).1
      have h5 := fctr_mem (fol (N + d))
      rw [abs_lt] at h1
      rw [abs_le] at h4
      linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2] }⟩⟩

private theorem existsWanderingComponentRankZero_aux :
    existsWanderingComponentRankZero := by
  obtain ⟨M⟩ := exists_model
  obtain ⟨C, hC, hCP⟩ := M.quad
  obtain ⟨t, ht, ⟨F⟩⟩ := M.nonempty_chain hC
  obtain ⟨R, hR, hesc⟩ := exists_escape_radius (M.two_le_natDegree ht)
    (2 + ‖((1 / 1000000000000 : ℝ) : ℂ)‖)
  exact exists_of_foldChain (by norm_num) F hC (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hCP t ht) hR hesc

end Assembly

/--
Resolved true: in Berger and Biebler's examples (Theorem A, property (2)) the iterates shrink every
compact subset of the wandering component to diameter `0`, so every limit map has rank zero. Source:
B. Bielefeld (ed.), Conformal Dynamics Problem List (Stony Brook, 1990), arXiv:math/9201271, §4
Stable regions for complex Hénon type maps (J. Milnor), Question 1,
https://www.math.stonybrook.edu/open-problems-dynamical-systems; resolution: P. Berger and S.
Biebler, Emergence of wandering stable components, J. Amer. Math. Soc. 36 (2023), 397-482;
arXiv:2001.08649, Theorem A: for every sufficiently small real b ≠ 0 there is a nonempty open P_b ⊂
ℝ⁵ such that for a dense set of p ∈ P_b the polynomial automorphism f_p(z, w) = (z⁶ + Σ_{i≤4} p_i
z^i - w, b z) of ℂ² has a wandering Fatou component C, and (2) diam f_p^n(C') → 0 for every compact
C' ⋐ C; §0.1 notes that such a Fatou component is a component of the interior of K⁺ and that Theorem
A answers the existence problem of Bedford and Smillie (1991), https://doi.org/10.1090/jams/1005.
-/
public theorem existsWanderingComponentRankZero_holds : existsWanderingComponentRankZero :=
  existsWanderingComponentRankZero_aux

end MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted
