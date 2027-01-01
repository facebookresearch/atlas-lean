/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Frames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Cutoffs
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.LocalFrames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SplittingOnConvex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Logarithmic frames over discs

A rank-`r` local system on `ℂ \ S` has a logarithmic frame over each disc about `0`
(`exists_logFrame_ball`). The points of `S` are added one at a time, in the order of a real-linear
coordinate `ℓ` that separates them: a frame over `ℓ < ℓ a` and one near `a` differ on a strip
without points of `S` by a holomorphic invertible matrix, which Cartan's lemma splits.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.Analysis.Complex.HartogsWanted

variable {S : Finset ℂ} {r : ℕ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}
variable {ψ₁ ψ₂ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)}

/-- Logarithmic frames over `W₁` and `W₂` with a convex open `O ⊆ W₁ ∩ W₂` free of points of `S`
give one over `U₁ ∪ U₂`, for open `Uᵢ ⊆ Wᵢ` whose overlap lies in a convex compact subset of `O`. -/
private theorem exists_logFrame_of_convex_overlap
    (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r)
    {O K U₁ U₂ W₁ W₂ : Set ℂ} (h₁ : LogFrame W₁ ψ₁) (h₂ : LogFrame W₂ ψ₂)
    (hO : IsOpen O) (hOc : Convex ℝ O) (hO₁ : O ⊆ W₁) (hO₂ : O ⊆ W₂) (hOS : ∀ z ∈ O, z ∉ S)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKO : K ⊆ O) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hUW₁ : U₁ ⊆ W₁) (hUW₂ : U₂ ⊆ W₂) (hUK : U₁ ∩ U₂ ⊆ K) {χ κ : ℂ → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hκ : ContDiff ℝ 1 κ) {M : ℝ} (hκK : tsupport κ ⊆ K)
    (hχM : ∀ z, ‖χ z‖ ≤ M) (hdχM : ∀ z, ‖barDeriv χ z‖ ≤ M) (hκM : ∀ z, ‖κ z‖ ≤ 1)
    (hκ1 : ∀ z ∈ U₁ ∩ U₂, κ z = 1) (hχ0 : ∀ z ∈ U₁, z ∈ U₂ ∨ χ =ᶠ[𝓝 z] fun _ => 0)
    (hχ1 : ∀ z ∈ U₂, z ∈ U₁ ∨ χ =ᶠ[𝓝 z] fun _ => 1) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ), LogFrame (U₁ ∪ U₂) ψ := by
  obtain ⟨G, hGrel, hGdet, hGd⟩ :=
    LogFrame.exists_transition hL hrank (h₁.mono hO₁) (h₂.mono hO₂) hO
  obtain ⟨F₁, F₂, hF₁, hF₂, hd₁, hd₂, hF⟩ :=
    exists_splitting hO hOc hK hKc hKO hU₁ hU₂ hUK hχ hκ hκK hχM hdχM hκM hκ1 hχ0 hχ1 (G := G)
      (fun i j z hz => (hGd (⟨z, hOS z hz⟩ : {z : ℂ | z ∉ S}) hz i j).differentiableWithinAt)
      (fun z hz => hGdet (⟨z, hOS z hz⟩ : {z : ℂ | z ∉ S}) hz)
  obtain ⟨ψ, hψ, -⟩ := LogFrame.glue hU₁ hU₂
    ((h₁.mono hUW₁).gauge (ψ' := fun x => (F₁ x.1).mulVecLin.comp (ψ₁ x)) hU₁ hF₁ hd₁
      fun _ _ => rfl)
    ((h₂.mono hUW₂).gauge (ψ' := fun x => (F₂ x.1).mulVecLin.comp (ψ₂ x)) hU₂ hF₂ hd₂
      fun _ _ => rfl) fun x hx => by
    refine LinearMap.ext fun g => ?_
    change F₁ x.1 *ᵥ ψ₁ x g = F₂ x.1 *ᵥ ψ₂ x g
    rw [hGrel x (hKO (hUK hx)), hF x.1 hx]
    change _ = F₂ x.1 *ᵥ (G x.1 *ᵥ ψ₁ x g)
    rw [Matrix.mulVec_mulVec]
  exact ⟨ψ, hψ⟩

/-- Logarithmic frames over the parts `ℓ < d` and `ℓ > c` of a disc, the second one cut by an open
set `T ⊇ {ℓ < d}`, with no point of `S` in the strip `c < ℓ < d`, give one over any smaller disc cut
by `T`. -/
private theorem exists_logFrame_of_strip (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) (ℓ : ℂ →L[ℝ] ℝ)
    {ρ ρ' c d : ℝ} (hρ : ρ' < ρ) (hcd : c < d) {T : Set ℂ} (hT : IsOpen T)
    (hdT : ∀ z, ℓ z < d → z ∈ T)
    (h₁ : LogFrame (Metric.ball 0 ρ ∩ {z | ℓ z < d}) ψ₁)
    (h₂ : LogFrame (Metric.ball 0 ρ ∩ ({z | c < ℓ z} ∩ T)) ψ₂)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) ρ, c < ℓ z → ℓ z < d → z ∉ S) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ),
      LogFrame (Metric.ball 0 ρ' ∩ T) ψ := by
  -- seven equally spaced levels between `c` and `d`
  let e : ℝ := (d - c) / 7
  have he : 0 < e := div_pos (sub_pos.2 hcd) (by norm_num)
  have hd : d = c + 7 * e := by
    simp only [e]
    ring
  obtain ⟨ρ₁, hρ₁, hρ₂⟩ := exists_between hρ
  have hℓ : Continuous ℓ := ℓ.continuous
  have hlt : ∀ a : ℝ, IsOpen {z | ℓ z < a} := fun a => isOpen_lt hℓ continuous_const
  have hgt : ∀ a : ℝ, IsOpen {z | a < ℓ z} := fun a => isOpen_lt continuous_const hℓ
  have clt : ∀ a : ℝ, Convex ℝ {z | ℓ z < a} := fun a =>
    convex_halfSpace_lt ℓ.toLinearMap.isLinear a
  have cgt : ∀ a : ℝ, Convex ℝ {z | a < ℓ z} := fun a =>
    convex_halfSpace_gt ℓ.toLinearMap.isLinear a
  have cle : ∀ a : ℝ, Convex ℝ {z | ℓ z ≤ a} := fun a =>
    convex_halfSpace_le ℓ.toLinearMap.isLinear a
  have cge : ∀ a : ℝ, Convex ℝ {z | a ≤ ℓ z} := fun a =>
    convex_halfSpace_ge ℓ.toLinearMap.isLinear a
  let O : Set ℂ := Metric.ball 0 ρ ∩ ({z | c < ℓ z} ∩ {z | ℓ z < d})
  let K : Set ℂ := Metric.closedBall 0 ρ₁ ∩ ({z | c + e ≤ ℓ z} ∩ {z | ℓ z ≤ c + 6 * e})
  let U₁ : Set ℂ := Metric.ball 0 ρ' ∩ {z | ℓ z < c + 5 * e}
  let U₂ : Set ℂ := Metric.ball 0 ρ' ∩ ({z | c + 2 * e < ℓ z} ∩ T)
  have hKcomp : IsCompact K := (isCompact_closedBall (0 : ℂ) ρ₁).inter_right
    ((isClosed_le continuous_const hℓ).inter (isClosed_le hℓ continuous_const))
  let s : Set ℂ := Metric.closedBall 0 ρ' ∩ ({z | c + 2 * e ≤ ℓ z} ∩ {z | ℓ z ≤ c + 5 * e})
  have hsc : IsClosed s := Metric.isClosed_closedBall.inter
    ((isClosed_le continuous_const hℓ).inter (isClosed_le hℓ continuous_const))
  have hsK : s ⊆ interior K := by
    refine Set.Subset.trans ?_ (interior_maximal (s := K)
      (t := Metric.ball 0 ρ₁ ∩ ({z | c + e < ℓ z} ∩ {z | ℓ z < c + 6 * e})) ?_
      (Metric.isOpen_ball.inter ((hgt _).inter (hlt _))))
    · rintro z ⟨hz1, hz2, hz3⟩
      refine ⟨Metric.closedBall_subset_ball hρ₁ hz1, ?_, ?_⟩
      · change c + e < ℓ z
        linarith [show c + 2 * e ≤ ℓ z from hz2]
      · change ℓ z < c + 6 * e
        linarith [show ℓ z ≤ c + 5 * e from hz3]
    · rintro z ⟨hz1, hz2, hz3⟩
      exact ⟨Metric.ball_subset_closedBall hz1, (show c + e < ℓ z from hz2).le,
        (show ℓ z < c + 6 * e from hz3).le⟩
  obtain ⟨κ, -, hκ, hκK, hκM, hκ1, -⟩ := exists_compact_cutoff hKcomp hsc hsK
  obtain ⟨χ, M, hχ, hχ0, hχ1, hχM, hdχ⟩ :=
    exists_linear_cutoff ℓ (c := c + 3 * e) (d := c + 4 * e) (by linarith)
  have hsub : U₁ ∩ U₂ ⊆ s := fun z hz =>
    ⟨Metric.ball_subset_closedBall hz.1.1, (show c + 2 * e < ℓ z from hz.2.2.1).le,
      (show ℓ z < c + 5 * e from hz.1.2).le⟩
  obtain ⟨ψ, hψ⟩ :=
    exists_logFrame_of_convex_overlap hL hrank (O := O) (K := K) (U₁ := U₁) (U₂ := U₂) h₁ h₂
      (Metric.isOpen_ball.inter ((hgt c).inter (hlt d)))
      ((convex_ball 0 ρ).inter ((cgt c).inter (clt d)))
      (fun z hz => ⟨hz.1, hz.2.2⟩) (fun z hz => ⟨hz.1, hz.2.1, hdT z hz.2.2⟩)
      (fun z hz => hS z hz.1 hz.2.1 hz.2.2) hKcomp
      ((convex_closedBall 0 ρ₁).inter ((cge _).inter (cle _)))
      (fun z hz => ⟨Metric.closedBall_subset_ball hρ₂ hz.1, by
        change c < ℓ z
        linarith [show c + e ≤ ℓ z from hz.2.1], by
        change ℓ z < d
        linarith [show ℓ z ≤ c + 6 * e from hz.2.2]⟩)
      (Metric.isOpen_ball.inter (hlt _)) (Metric.isOpen_ball.inter ((hgt _).inter hT))
      (fun z hz => ⟨Metric.ball_subset_ball hρ.le hz.1, by
        change ℓ z < d
        linarith [show ℓ z < c + 5 * e from hz.2]⟩)
      (fun z hz => ⟨Metric.ball_subset_ball hρ.le hz.1, by
        change c < ℓ z
        linarith [show c + 2 * e < ℓ z from hz.2.1], hz.2.2⟩)
      (fun z hz => interior_subset (hsK (hsub hz))) (χ := χ) (κ := κ) (hχ 2)
      (hκ.of_le (by norm_num)) (M := max 1 M)
      hκK (fun z => (hχM z).trans (le_max_left _ _)) (fun z => (hdχ z).trans (le_max_right _ _))
      hκM (fun z hz => hκ1 z (hsub hz))
      (fun z hz => by
        by_cases h : c + 2 * e < ℓ z
        · exact Or.inl ⟨hz.1, h, hdT z (by linarith [show ℓ z < c + 5 * e from hz.2])⟩
        · refine Or.inr ?_
          filter_upwards [(hlt (c + 3 * e)).mem_nhds (by
            change ℓ z < c + 3 * e
            linarith)] with w hw
          exact hχ0 w (le_of_lt hw))
      (fun z hz => by
        by_cases h : ℓ z < c + 5 * e
        · exact Or.inl ⟨hz.1, h⟩
        · refine Or.inr ?_
          filter_upwards [(hgt (c + 4 * e)).mem_nhds (by
            change c + 4 * e < ℓ z
            linarith)] with w hw
          exact hχ1 w (le_of_lt hw))
  refine ⟨ψ, hψ.mono fun z hz => ?_⟩
  by_cases h : ℓ z < c + 5 * e
  · exact Or.inl ⟨hz.1, h⟩
  · refine Or.inr ⟨hz.1, ?_, hz.2⟩
    change c + 2 * e < ℓ z
    linarith

/-- A real linear coordinate separating the points of a finite set. -/
private theorem exists_separating_coordinate (S : Finset ℂ) :
    ∃ ℓ : ℂ →L[ℝ] ℝ, Set.InjOn ℓ S := by
  let bad : Set ℝ := ⋃ p ∈ S, ⋃ q ∈ S, {s : ℝ | p ≠ q ∧ (p - q).re + s * (p - q).im = 0}
  have hbad : bad.Finite := by
    refine S.finite_toSet.biUnion fun p _ => S.finite_toSet.biUnion fun q _ => ?_
    refine Set.Subsingleton.finite ?_
    rintro s ⟨hpq, hs⟩ s' ⟨-, hs'⟩
    have him : (p - q).im ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at hs
      exact hpq (sub_eq_zero.1 (Complex.ext hs h))
    exact mul_right_cancel₀ him (add_left_cancel (hs.trans hs'.symm))
  obtain ⟨s, hs⟩ := hbad.exists_notMem
  refine ⟨Complex.reCLM + s • Complex.imCLM, fun p hp q hq hpq => ?_⟩
  by_contra hne
  refine hs (Set.mem_biUnion hp (Set.mem_biUnion hq ⟨hne, ?_⟩))
  have h : p.re + s * p.im = q.re + s * q.im := hpq
  rw [Complex.sub_re, Complex.sub_im]
  linarith

/-- Logarithmic frames over the part `ℓ < t` of each disc, by induction on the number of points of
`S` there. -/
private theorem exists_logFrame_halfDisc (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) {ℓ : ℂ →L[ℝ] ℝ}
    (hℓ : Set.InjOn ℓ S) (n : ℕ) : ∀ t : ℝ, (S.filter fun a => ℓ a < t).card = n → ∀ ρ : ℝ,
      ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ),
        LogFrame (Metric.ball 0 ρ ∩ {z | ℓ z < t}) ψ := by
  have hlt : ∀ a : ℝ, IsOpen {z | ℓ z < a} := fun a => isOpen_lt ℓ.continuous continuous_const
  have hgt : ∀ a : ℝ, IsOpen {z | a < ℓ z} := fun a => isOpen_lt continuous_const ℓ.continuous
  have clt : ∀ a : ℝ, Convex ℝ {z | ℓ z < a} := fun a =>
    convex_halfSpace_lt ℓ.toLinearMap.isLinear a
  have cgt : ∀ a : ℝ, Convex ℝ {z | a < ℓ z} := fun a =>
    convex_halfSpace_gt ℓ.toLinearMap.isLinear a
  induction n with
  | zero =>
    intro t ht ρ
    refine exists_logFrame_of_disjoint hL hrank (Metric.isOpen_ball.inter (hlt t))
      ((convex_ball 0 ρ).inter (clt t)) fun z hz hzS => ?_
    have h : z ∈ S.filter fun a => ℓ a < t := Finset.mem_filter.2 ⟨hzS, hz.2⟩
    rw [Finset.card_eq_zero.1 ht] at h
    exact absurd h (Finset.notMem_empty z)
  | succ n ih =>
    intro t ht ρ
    have hne : (S.filter fun a => ℓ a < t).Nonempty := by
      rw [← Finset.card_pos, ht]
      exact n.succ_pos
    obtain ⟨a, haS', hamax⟩ := Finset.exists_max_image _ ℓ hne
    obtain ⟨haS, hat⟩ := Finset.mem_filter.1 haS'
    have hcard : (S.filter fun b => ℓ b < ℓ a).card = n := by
      have e : (S.filter fun b => ℓ b < ℓ a) = (S.filter fun b => ℓ b < t).erase a := by
        ext b
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hb, hba⟩
          exact ⟨fun h => (lt_irrefl _ (h ▸ hba)), hb, hba.trans hat⟩
        · rintro ⟨hne', hb, hbt⟩
          exact ⟨hb, lt_of_le_of_ne (hamax b (Finset.mem_filter.2 ⟨hb, hbt⟩))
            fun h => hne' (hℓ hb haS h)⟩
      rw [e, Finset.card_erase_of_mem haS', ht, Nat.add_sub_cancel]
    obtain ⟨c, hca, hc⟩ : ∃ c < ℓ a, ∀ b ∈ S, ℓ b < ℓ a → ℓ b ≤ c := by
      rcases (S.filter fun b => ℓ b < ℓ a).eq_empty_or_nonempty with h | h
      · refine ⟨ℓ a - 1, sub_one_lt _, fun b hb hba => ?_⟩
        have hb' : b ∈ S.filter fun b => ℓ b < ℓ a := Finset.mem_filter.2 ⟨hb, hba⟩
        rw [h] at hb'
        exact absurd hb' (Finset.notMem_empty b)
      · obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image _ ℓ h
        exact ⟨ℓ b₀, (Finset.mem_filter.1 hb₀).2,
          fun b hb hba => hmax b (Finset.mem_filter.2 ⟨hb, hba⟩)⟩
    obtain ⟨ψ₁, h₁⟩ := ih (ℓ a) hcard (ρ + 1)
    let W : Set ℂ := Metric.ball 0 (ρ + 1) ∩ ({z | c < ℓ z} ∩ {z | ℓ z < t})
    have hWo : IsOpen W := Metric.isOpen_ball.inter ((hgt c).inter (hlt t))
    have hWc : Convex ℝ W := (convex_ball 0 (ρ + 1)).inter ((cgt c).inter (clt t))
    have hWS : ∀ z ∈ W, z ∈ S → z = a := fun z hz hzS => by
      have h1 : ℓ z ≤ ℓ a := hamax z (Finset.mem_filter.2 ⟨hzS, hz.2.2⟩)
      refine hℓ hzS haS (le_antisymm h1 (not_lt.1 fun h => ?_))
      exact absurd (show c < ℓ z from hz.2.1) (not_lt.2 (hc z hzS h))
    obtain ⟨ψ₂, h₂⟩ : ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ),
        LogFrame W ψ := by
      by_cases haW : a ∈ W
      · exact exists_logFrame_of_mem hL hrank hWo hWc haW haS hWS
      · exact exists_logFrame_of_disjoint hL hrank hWo hWc fun z hz hzS =>
          haW (hWS z hz hzS ▸ hz)
    exact exists_logFrame_of_strip hL hrank ℓ (lt_add_one ρ) hca (hlt t)
      (fun z hz => (show ℓ z < ℓ a from hz).trans hat) h₁ h₂
      fun z _ hcz hza hzS => absurd hcz (not_lt.2 (hc z hzS hza))

/-- A rank-`r` local system on `ℂ \ S` has a logarithmic frame over each disc about `0`. -/
theorem exists_logFrame_ball (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) (ρ : ℝ) :
    ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ),
      LogFrame (Metric.ball 0 ρ) ψ := by
  obtain ⟨ℓ, hℓ⟩ := exists_separating_coordinate S
  obtain ⟨ψ, hψ⟩ := exists_logFrame_halfDisc hL hrank hℓ _ (‖ℓ‖ * |ρ| + 1) rfl ρ
  refine ⟨ψ, hψ.mono fun z hz => ⟨hz, ?_⟩⟩
  have h1 : ‖z‖ ≤ |ρ| := (mem_ball_zero_iff.1 hz).le.trans (le_abs_self ρ)
  have h2 : ℓ z ≤ ‖ℓ‖ * |ρ| :=
    ((le_abs_self _).trans (ℓ.le_opNorm z)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  change ℓ z < _
  linarith

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
