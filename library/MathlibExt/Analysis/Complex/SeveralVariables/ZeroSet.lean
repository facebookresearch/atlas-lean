/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
public import MathlibExt.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Analytic.IsolatedZeros
import MathlibExt.Analysis.Complex.HartogsExtension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# Zero sets of holomorphic functions of several variables

Let `E` be a finite-dimensional complex normed space, `U ⊆ E` a connected open set and
`f : E → ℂ` complex differentiable on `U` and not identically zero there.

* The complement `{z ∈ U | f z ≠ 0}` of the zero set is dense in `U`
  (`subset_closure_setOf_ne_zero`) and path-connected (`isPathConnected_setOf_ne_zero`).

For any open `U`, if `E` has dimension at least `2` and `f` is complex differentiable on `U`, no
zero of `f` in `U` is isolated (`frequently_eq_zero_nhdsNE`); so the zero set in `U` is never a
single point (`setOf_eq_zero_ne_singleton`). Likewise, in dimension at least `2` every
nonempty fibre of an entire function `E → ℂ` is unbounded (`exists_eq_and_lt_norm`).

Connectedness of the complement of the zero set is proved along complex lines. Two points `x` and
`y` of a small ball in `U` with `f x ≠ 0` and `f y ≠ 0` are joined inside the complex line through
them, `t ↦ x + t (y - x)`. The restriction of `f` to that line is a holomorphic function of one
variable that is not identically zero on the parameter disc, since it does not vanish at `t = 0`
(the point `x`); this witness matters, as `f` may vanish identically on other lines (for instance
`f (z₁, z₂) = z₁` on `z₁ = 0`). Its zeros are therefore countable, and the complement of a
countable set in a disc is path-connected. The statements in dimension `≥ 2` follow
from the Hartogs extension theorem of this library
(`MathlibExt.Analysis.Complex.HartogsWanted.hartogs_extension`), applied to the inverse of `f`
around the zero set, using that a punctured ball of positive radius and the complement of a closed
ball are connected in real dimension `≥ 2`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.subset_closure_setOf_ne_zero`.
* `MathlibExt.SeveralComplexVariables.isPathConnected_setOf_ne_zero`.
* `MathlibExt.SeveralComplexVariables.frequently_eq_zero_nhdsNE` and
  `MathlibExt.SeveralComplexVariables.setOf_eq_zero_ne_singleton`.
* `MathlibExt.SeveralComplexVariables.exists_eq_and_lt_norm` and
  `MathlibExt.SeveralComplexVariables.not_isBounded_preimage_singleton`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

public section

open Filter Topology Metric Set

namespace MathlibExt.SeveralComplexVariables

/-! ### One variable -/

/-- The zeros of a function analytic on a preconnected open subset of `ℂ` and not identically zero
there form a countable set. -/
private theorem countable_setOf_eq_zero {D : Set ℂ} (hD : IsPreconnected D) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g D) {t₀ : ℂ} (ht₀ : t₀ ∈ D) (hgt₀ : g t₀ ≠ 0) :
    {t | t ∈ D ∧ g t = 0}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable ?_
  rw [discreteTopology_subtype_iff]
  intro t ht
  rcases (hg t ht.1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD ht.1 h ht₀) hgt₀
  · rw [inf_principal_eq_bot]
    filter_upwards [h] with s hs hsZ
    exact hs hsZ.2

/-- A disc in `ℂ` minus a countable set is path-connected. -/
private theorem isPathConnected_ball_diff_countable {c : ℂ} {r : ℝ} (hr : 0 < r) {s : Set ℂ}
    (hs : s.Countable) : IsPathConnected (ball c r \ s) := by
  set h := OpenPartialHomeomorph.univBall c r
  have hsrc : h.source = univ := OpenPartialHomeomorph.univBall_source c r
  have htgt : h.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hcont : Continuous h := continuousOn_univ.1 (hsrc ▸ h.continuousOn)
  have hinj : InjOn h (h ⁻¹' s) := h.injOn.mono (by rw [hsrc]; exact subset_univ _)
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have heq : h '' (h ⁻¹' s)ᶜ = ball c r \ s := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨htgt ▸ h.map_source (hsrc ▸ mem_univ v), hv⟩
    · rintro ⟨hw, hws⟩
      refine ⟨h.symm w, ?_, h.right_inv (htgt ▸ hw)⟩
      change h (h.symm w) ∉ s
      rwa [h.right_inv (htgt ▸ hw)]
  rw [← heq]
  exact ((hs.preimage_of_injOn hinj).isPathConnected_compl_of_one_lt_rank hrank).image hcont

/-! ### Density and connectedness of the complement of the zero set -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ}

/-- **The complement of the zero set is dense.** If `f` is holomorphic on a connected open set `U`
and not identically zero there, then every point of `U` is a limit of points of `U` where `f` does
not vanish. -/
theorem subset_closure_setOf_ne_zero (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hnt : ∃ z ∈ U, f z ≠ 0) :
    U ⊆ closure {z | z ∈ U ∧ f z ≠ 0} := by
  intro z₀ hz₀
  rw [mem_closure_iff_nhds]
  intro o ho
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hzero : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [ho, hU.mem_nhds hz₀] with z hzo hzU
    by_contra hz
    have : z ∈ o ∩ {z | z ∈ U ∧ f z ≠ 0} := ⟨hzo, hzU, hz⟩
    rw [hempty] at this
    exact this
  obtain ⟨z, hzU, hz⟩ := hnt
  exact hz ((analyticOnNhd_of_differentiableOn hU hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc hz₀ hzero hzU)

omit [FiniteDimensional ℂ E] in
/-- Two points of a ball where `f` does not vanish, in the ball of a quarter of the radius, can be
joined by a path avoiding the zeros of `f` in the larger ball. On the complex line
`t ↦ x + t (y - x)` through the two points, the parameters `t` of the disc `|t| < 3 / 2` at which
`f` vanishes form a countable set, since the restriction of `f` is holomorphic on that disc and
nonzero at `t = 0` (the point `x`). -/
private theorem joinedIn_setOf_ne_zero_of_mem_ball (hf : DifferentiableOn ℂ f U) {z : E} {R : ℝ}
    (hR : ball z R ⊆ U) {x y : E} (hx : x ∈ ball z (R / 4)) (hy : y ∈ ball z (R / 4))
    (hfx : f x ≠ 0) (hfy : f y ≠ 0) : JoinedIn {w | w ∈ U ∧ f w ≠ 0} x y := by
  set ℓ : ℂ → E := fun t => x + t • (y - x)
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hℓd : Differentiable ℂ ℓ := (differentiable_id.smul_const _).const_add _
  have hRpos : 0 < R := by
    have := mem_ball.1 hx
    linarith [dist_nonneg (x := x) (y := z)]
  set D := ball (0 : ℂ) (3 / 2)
  have hmaps : MapsTo ℓ D U := by
    intro t ht
    apply hR
    rw [mem_ball, dist_eq_norm]
    have hxz : ‖x - z‖ < R / 4 := by rw [← dist_eq_norm]; exact mem_ball.1 hx
    have hyx : ‖y - x‖ < R / 2 := by
      calc ‖y - x‖ = ‖(y - z) - (x - z)‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖x - z‖ := norm_sub_le _ _
        _ < R / 4 + R / 4 := by
          gcongr
          · rw [← dist_eq_norm]; exact mem_ball.1 hy
        _ = R / 2 := by ring
    have ht' : ‖t‖ < 3 / 2 := mem_ball_zero_iff.1 ht
    calc ‖ℓ t - z‖ = ‖(x - z) + t • (y - x)‖ := by simp only [ℓ]; congr 1; abel
      _ ≤ ‖x - z‖ + ‖t‖ * ‖y - x‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + 3 / 2 * (R / 2) := by
          have := mul_le_mul ht'.le hyx.le (norm_nonneg _) (by norm_num)
          nlinarith [norm_nonneg t, norm_nonneg (y - x)]
      _ = R := by ring
  have hg : AnalyticOnNhd ℂ (f ∘ ℓ) D :=
    (hf.comp hℓd.differentiableOn hmaps).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have h1 : (1 : ℂ) ∈ D := by rw [mem_ball, dist_zero_right, norm_one]; norm_num
  have hg0 : (f ∘ ℓ) 0 ≠ 0 := by simpa [ℓ] using hfx
  have hg1 : (f ∘ ℓ) 1 ≠ 0 := by simpa [ℓ] using hfy
  set Z := {t | t ∈ D ∧ (f ∘ ℓ) t = 0}
  have hZ : Z.Countable :=
    countable_setOf_eq_zero (convex_ball _ _).isPreconnected hg h0 hg0
  have hconn := isPathConnected_ball_diff_countable (c := 0) (by norm_num : (0 : ℝ) < 3 / 2) hZ
  have hjoin : JoinedIn (D \ Z) 0 1 :=
    hconn.joinedIn 0 ⟨h0, fun h => hg0 h.2⟩ 1 ⟨h1, fun h => hg1 h.2⟩
  have := hjoin.map hℓ.continuousOn
  simp only [ℓ, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine this.mono ?_
  rintro _ ⟨t, ⟨htD, htZ⟩, rfl⟩
  exact ⟨hmaps htD, fun h => htZ ⟨htD, h⟩⟩

/-- **The complement of the zero set is connected.** If `f` is holomorphic on a connected open set
`U` and not identically zero there, then `{z ∈ U | f z ≠ 0}` is path-connected. -/
theorem isPathConnected_setOf_ne_zero (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hnt : ∃ z ∈ U, f z ≠ 0) :
    IsPathConnected {z | z ∈ U ∧ f z ≠ 0} := by
  set S := {z | z ∈ U ∧ f z ≠ 0}
  have hdense := subset_closure_setOf_ne_zero hU hUc hf hnt
  obtain ⟨x₀, hx₀U, hx₀⟩ := hnt
  -- every ball in `U` meets `S`
  have hmeet : ∀ z ∈ U, ∀ r > 0, (ball z r ∩ S).Nonempty := fun z hz r hr =>
    mem_closure_iff_nhds.1 (hdense hz) _ (ball_mem_nhds z hr)
  set T := {p | JoinedIn S x₀ p}
  set A := {z | z ∈ U ∧ ∃ r > 0, ball z r ⊆ U ∧ ball z r ∩ S ⊆ T}
  set B := {z | z ∈ U ∧ ∃ r > 0, ball z r ⊆ U ∧ Disjoint (ball z r ∩ S) T}
  have hopen : ∀ (P : Set E → Prop), (∀ s t, s ⊆ t → P t → P s) →
      IsOpen {z | z ∈ U ∧ ∃ r > 0, ball z r ⊆ U ∧ P (ball z r ∩ S)} := by
    intro P hP
    refine isOpen_iff_forall_mem_open.2 fun z ⟨hzU, r, hr, hrU, hrP⟩ => ?_
    refine ⟨ball z r, fun w hw => ?_, isOpen_ball, mem_ball_self hr⟩
    obtain ⟨ε, hε, hεr⟩ := exists_ball_subset_ball hw
    exact ⟨hrU hw, ε, hε, hεr.trans hrU, hP _ _ (inter_subset_inter_left _ hεr) hrP⟩
  have hAo : IsOpen A := hopen (fun s => s ⊆ T) fun s t hst ht => hst.trans ht
  have hBo : IsOpen B := hopen (fun s => Disjoint s T) fun s t hst ht => ht.mono_left hst
  -- the local dichotomy
  have hcover : ∀ z ∈ U, z ∈ A ∪ B := by
    intro z hz
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hz
    have hjoin : ∀ p ∈ ball z (R / 4) ∩ S, ∀ q ∈ ball z (R / 4) ∩ S, JoinedIn S p q :=
      fun p hp q hq => joinedIn_setOf_ne_zero_of_mem_ball hf hRU hp.1 hq.1 hp.2.2 hq.2.2
    have hR4 : 0 < R / 4 := by linarith
    have hsub : ball z (R / 4) ⊆ U := (ball_subset_ball (by linarith)).trans hRU
    by_cases hT : ∃ p ∈ ball z (R / 4) ∩ S, p ∈ T
    · obtain ⟨p, hp, hpT⟩ := hT
      exact Or.inl ⟨hz, R / 4, hR4, hsub, fun q hq => JoinedIn.trans hpT (hjoin p hp q hq)⟩
    · simp only [not_exists, not_and] at hT
      exact Or.inr ⟨hz, R / 4, hR4, hsub, Set.disjoint_left.2 hT⟩
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun z ⟨hzU, r, hr, _, hrT⟩ ⟨_, r', hr', _, hr'T⟩ => ?_
    obtain ⟨p, hp⟩ := hmeet z hzU (min r r') (lt_min hr hr')
    have hp1 : p ∈ ball z r ∩ S := ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
    have hp2 : p ∈ ball z r' ∩ S := ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
    exact Set.disjoint_left.1 hr'T hp2 (hrT hp1)
  have hx₀A : x₀ ∈ A := by
    rcases hcover x₀ hx₀U with h | ⟨-, r, hr, -, hrT⟩
    · exact h
    · exact absurd (JoinedIn.refl (F := S) (show x₀ ∈ S from ⟨hx₀U, hx₀⟩)) (Set.disjoint_left.1 hrT
        ⟨mem_ball_self hr, hx₀U, hx₀⟩)
  have hUA : U ⊆ A := hUc.subset_left_of_subset_union hAo hBo hdisj hcover
    ⟨x₀, hx₀U, hx₀A⟩
  refine ⟨x₀, ⟨hx₀U, hx₀⟩, fun p hp => ?_⟩
  obtain ⟨-, r, hr, -, hrT⟩ := hUA hp.1
  exact hrT ⟨mem_ball_self hr, hp⟩

/-- The complement of the zero set of a holomorphic function, not identically zero on a connected
open set, is connected. -/
theorem isConnected_setOf_ne_zero (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hnt : ∃ z ∈ U, f z ≠ 0) :
    IsConnected {z | z ∈ U ∧ f z ≠ 0} :=
  (isPathConnected_setOf_ne_zero hU hUc hf hnt).isConnected

/-! ### Zeros in dimension at least two -/

section Euclidean

variable {m : ℕ}

private theorem one_lt_rank_euclideanSpace (hm : 1 ≤ m) :
    1 < Module.rank ℝ (EuclideanSpace ℂ (Fin m)) := by
  rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < 2 * m)

/-- If `g` is holomorphic on an open subset `V` of `EuclideanSpace ℂ (Fin m)`, `m ≥ 2`, and `g` is
nonzero on `V \ K`, then `g` does not vanish on `V`, provided `V` is connected, `K ⊆ V` compact
and `V \ K` connected. (The inverse of `g`, holomorphic on `V \ K`, extends across `K`.) -/
private theorem ne_zero_of_hartogs (hm : 2 ≤ m) {V K : Set (EuclideanSpace ℂ (Fin m))}
    (hV : IsOpen V) (hVc : IsConnected V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hVK : IsConnected (V \ K)) {g : EuclideanSpace ℂ (Fin m) → ℂ} (hg : DifferentiableOn ℂ g V)
    (hgK : ∀ z ∈ V \ K, g z ≠ 0) {z₀ : EuclideanSpace ℂ (Fin m)} (hz₀ : z₀ ∈ V) : g z₀ ≠ 0 := by
  have hinv : DifferentiableOn ℂ (fun z => (g z)⁻¹) (V \ K) :=
    (hg.mono sdiff_subset).inv hgK
  obtain ⟨F, hF, hFeq⟩ :=
    MathlibExt.Analysis.Complex.HartogsWanted.hartogs_extension hm hV hVc hK hKV hVK hinv
  have han : AnalyticOnNhd ℂ (g * F) V := analyticOnNhd_of_differentiableOn hV (hg.mul hF)
  obtain ⟨p, hp⟩ := hVK.nonempty
  have hev : g * F =ᶠ[𝓝 p] 1 := by
    filter_upwards [(hV.sdiff hK.isClosed).mem_nhds hp] with z hz
    rw [Pi.mul_apply, hFeq hz, mul_inv_cancel₀ (hgK z hz), Pi.one_apply]
  have h1 := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hVc.isPreconnected
    hp.1 hev hz₀
  intro h0
  rw [Pi.mul_apply, h0, zero_mul] at h1
  exact zero_ne_one h1

end Euclidean

variable (E) in
/-- A continuous linear equivalence with a Euclidean space of the same dimension. -/
private noncomputable def toEuclidean :
    EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])

/-- **The zero set is never a single point in dimension `≥ 2`.** If `E` has dimension at least `2`
and `f` is holomorphic on an open set `U`, then the zero set of `f` in `U` is not a single
point. -/
theorem setOf_eq_zero_ne_singleton (hE : 2 ≤ Module.finrank ℂ E) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (z₀ : E) : {z | z ∈ U ∧ f z = 0} ≠ {z₀} := by
  intro hset
  set e := toEuclidean E
  have hz₀ : z₀ ∈ U ∧ f z₀ = 0 := by
    have : z₀ ∈ {z | z ∈ U ∧ f z = 0} := hset ▸ mem_singleton z₀
    exact this
  set V := e ⁻¹' U
  have hV : IsOpen V := hU.preimage e.continuous
  have hw₀ : e.symm z₀ ∈ V := by simp [V, hz₀.1]
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV _ hw₀
  have hg : DifferentiableOn ℂ (f ∘ e) (ball (e.symm z₀) δ) :=
    hf.comp e.differentiable.differentiableOn fun z hz => hδV hz
  have hne : ∀ z ∈ ball (e.symm z₀) δ \ {e.symm z₀}, (f ∘ e) z ≠ 0 := by
    rintro z ⟨hzB, hz⟩ h0
    have : e z ∈ {z | z ∈ U ∧ f z = 0} := ⟨hδV hzB, h0⟩
    rw [hset, mem_singleton_iff] at this
    exact hz (mem_singleton_iff.2 (by rw [← this, ContinuousLinearEquiv.symm_apply_apply]))
  refine ne_zero_of_hartogs hE isOpen_ball (isConnected_ball hδ) isCompact_singleton
    (singleton_subset_iff.2 (mem_ball_self hδ))
    (isConnected_ball_diff_singleton (one_lt_rank_euclideanSpace (by omega)) _ hδ) hg hne
    (mem_ball_self hδ) ?_
  simpa using hz₀.2

/-- **Zeros are not isolated in dimension `≥ 2`.** If `E` has dimension at least `2` and `f` is
holomorphic on an open set `U`, then every zero `z₀ ∈ U` of `f` is a limit of other zeros. -/
theorem frequently_eq_zero_nhdsNE (hE : 2 ≤ Module.finrank ℂ E) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z₀ : E} (hz₀ : z₀ ∈ U) (h0 : f z₀ = 0) :
    ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
  intro hne
  obtain ⟨V, hV, hVo, hz₀V⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  refine setOf_eq_zero_ne_singleton hE (hU.inter hVo) (hf.mono inter_subset_left) z₀ ?_
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, hzV⟩, hz⟩
    by_contra hzz
    exact hV hzV hzz hz
  · rintro rfl
    exact ⟨⟨hz₀, hz₀V⟩, h0⟩

/-- **Fibres of entire functions are unbounded in dimension `≥ 2`.** If `E` has dimension at least
`2`, `f : E → ℂ` is holomorphic everywhere and `w` is a value of `f`, then `f` takes the value `w`
at points of arbitrarily large norm. -/
theorem exists_eq_and_lt_norm (hE : 2 ≤ Module.finrank ℂ E) (hf : Differentiable ℂ f) {w : ℂ}
    (hw : w ∈ range f) (R : ℝ) : ∃ z, f z = w ∧ R < ‖z‖ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  obtain ⟨z₀, rfl⟩ := hw
  set e := toEuclidean E
  set L : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := e.symm.toContinuousLinearMap
  set r := max (‖L‖ * R) 0
  have hfar : ∀ z ∈ (univ : Set _) \ closedBall (0 : EuclideanSpace ℂ (Fin _)) r,
      (fun z => f (e z) - f z₀) z ≠ 0 := by
    rintro z ⟨-, hz⟩ h0
    apply hz
    rw [mem_closedBall, dist_zero_right]
    have hle : ‖e z‖ ≤ R := hcon (e z) (sub_eq_zero.1 h0)
    calc ‖z‖ = ‖L (e z)‖ := by simp [L]
      _ ≤ ‖L‖ * ‖e z‖ := L.le_opNorm _
      _ ≤ ‖L‖ * R := by gcongr
      _ ≤ r := le_max_left _ _
  have hconn : IsConnected ((univ : Set (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))) \
      closedBall 0 r) := by
    rw [← compl_eq_univ_sdiff]
    exact isConnected_compl_closedBall (one_lt_rank_euclideanSpace (by omega)) 0 _
  refine ne_zero_of_hartogs hE isOpen_univ isConnected_univ (isCompact_closedBall 0 r)
    (subset_univ _) hconn ((hf.comp e.differentiable).sub_const _).differentiableOn hfar
    (mem_univ (e.symm z₀)) ?_
  simp

/-- In dimension `≥ 2`, a nonempty fibre of an entire function is not bounded. -/
theorem not_isBounded_preimage_singleton (hE : 2 ≤ Module.finrank ℂ E) (hf : Differentiable ℂ f)
    {w : ℂ} (hw : w ∈ range f) : ¬Bornology.IsBounded (f ⁻¹' {w}) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨z, hz, hzR⟩ := exists_eq_and_lt_norm hE hf hw R
  have := hR (mem_preimage.2 (mem_singleton_iff.2 hz))
  rw [mem_closedBall, dist_zero_right] at this
  linarith

end MathlibExt.SeveralComplexVariables
