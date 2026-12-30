/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Cluster sets and continuous boundary extensions
-/

@[expose] public section

/-!
## Cluster sets at the boundary of the unit disc
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The cluster set at `ζ` of a map on the open unit disc. -/
noncomputable def clusterAt (Ψ : ℂ → ℂ) (ζ : ℂ) : Set ℂ :=
  ⋂ n : ℕ, closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1))))

variable {Ψ : ℂ → ℂ} {ζ : ℂ}

theorem isClosed_clusterAt : IsClosed (clusterAt Ψ ζ) := isClosed_iInter fun _ => isClosed_closure

private theorem antitone_pieces :
    Antitone fun n : ℕ => closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1)))) := by
  intro m n hmn
  refine closure_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball ?_)))
  exact Nat.one_div_le_one_div hmn

theorem tendsto_of_clusterAt_subset (hb : Bornology.IsBounded (Ψ '' ball 0 1)) {w : ℂ}
    (h : clusterAt Ψ ζ ⊆ {w}) : Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 w) := by
  have hcomp : ∀ n : ℕ, IsCompact (closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1))))) :=
    fun n => (hb.subset (image_mono inter_subset_left)).isCompact_closure
  rw [_root_.tendsto_nhds]
  intro O hO hw
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (antitone_pieces (Ψ := Ψ) (ζ := ζ)).directed_ge
    hcomp (fun n => isClosed_closure) (U := O) (hO.mem_nhdsSet.2 fun x hx => by
      have : x ∈ clusterAt Ψ ζ := hx
      rw [h this]; exact hw)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds ζ (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))] with x hx hx'
  exact hn (subset_closure (mem_image_of_mem _ ⟨hx, hx'⟩))

theorem isPreconnected_clusterAt (hc : ContinuousOn Ψ (ball 0 1))
    (hb : Bornology.IsBounded (Ψ '' ball 0 1)) : IsPreconnected (clusterAt Ψ ζ) := by
  have hcomp : ∀ n : ℕ, IsCompact (closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1))))) :=
    fun n => (hb.subset (image_mono inter_subset_left)).isCompact_closure
  have hconn : ∀ n : ℕ,
      IsPreconnected (closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1))))) := fun n =>
    ((((convex_ball _ _).inter (convex_ball _ _)).isPreconnected).image _
      (hc.mono inter_subset_left)).closure
  -- separate a disconnection of the intersection by disjoint open sets
  have hK : IsCompact (clusterAt Ψ ζ) := (hcomp 0).of_isClosed_subset isClosed_clusterAt
    (iInter_subset _ 0)
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hAB hdisj
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.inter_right hA) (hK.inter_right hB) (by
      rw [Set.disjoint_left]
      intro x hx hx'
      have : x ∈ clusterAt Ψ ζ ∩ (A ∩ B) := ⟨hx.1, hx.2, hx'.2⟩
      rw [hdisj] at this; exact this)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (antitone_pieces (Ψ := Ψ) (ζ := ζ)).directed_ge
    hcomp (fun n => isClosed_closure) (U := V ∪ W) ((hV.union hW).mem_nhdsSet.2 fun x hx => by
      have hx' : x ∈ clusterAt Ψ ζ := hx
      rcases hAB hx' with h | h
      · exact Or.inl (hAV ⟨hx', h⟩)
      · exact Or.inr (hBW ⟨hx', h⟩))
  have hsub : clusterAt Ψ ζ ⊆ closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1)))) :=
    iInter_subset _ n
  rcases isPreconnected_iff_subset_of_disjoint.1 (hconn n) V W hV hW hn (by
    rw [hVW.inter_eq, inter_empty]) with h | h
  · left; intro x hx
    rcases hAB hx with h' | h'
    · exact h'
    · exact absurd (hBW ⟨hx, h'⟩) (Set.disjoint_left.1 hVW (h (hsub hx)))
  · right; intro x hx
    rcases hAB hx with h' | h'
    · exact absurd (h (hsub hx)) (Set.disjoint_left.1 hVW (hAV ⟨hx, h'⟩))
    · exact h'

/- If `F ∘ Ψ` has the limit `y` at `ζ`, then `F` is equal to `y` on the cluster set at `ζ`. -/
theorem eq_of_mem_clusterAt {F : ℂ → ℂ} {y w : ℂ} (hw : w ∈ clusterAt Ψ ζ) (hF : ContinuousAt F w)
    (h : Tendsto (fun x => F (Ψ x)) (𝓝[ball 0 1] ζ) (𝓝 y)) : F w = y := by
  by_contra hne
  obtain ⟨V, W, hV, hW, hVm, hWm, hd⟩ := t2_separation hne
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually (hW.mem_nhds hWm))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 : w ∈ closure (Ψ '' (ball 0 1 ∩ ball ζ (1 / ((n : ℝ) + 1)))) := mem_iInter.1 hw n
  obtain ⟨_, hx, x, ⟨hx1, hx2⟩, rfl⟩ := mem_closure_iff_nhds.1 h1 _ (hF.preimage_mem_nhds
    (hV.mem_nhds hVm))
  exact Set.disjoint_left.1 hd hx (hs ⟨ball_subset_ball hn.le hx2, hx1⟩)

theorem clusterAt_nonempty (hb : Bornology.IsBounded (Ψ '' ball 0 1)) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (clusterAt Ψ ζ).Nonempty := by
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (antitone_pieces (Ψ := Ψ) (ζ := ζ)).directed_ge (fun n => ?_)
    (fun n => (hb.subset (image_mono inter_subset_left)).isCompact_closure)
    fun n => isClosed_closure
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hζ
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hcl _ Nat.one_div_pos_of_nat
  exact ⟨Ψ x, subset_closure ⟨x, ⟨hx, by rwa [mem_ball, dist_comm]⟩, rfl⟩⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Jordan boundary from a boundary extension of a parametrization

If a homeomorphism from the open unit disc onto a bounded open set has a limit at each point of the
unit circle, and these limits are pairwise distinct, then the boundary of the set is the image of
the circle under a continuous injective map.
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- Boundary of a parametrized domain. `Ψ` maps the open unit disc onto `U` with a continuous
inverse `Θ`; at each point `ζ` of the unit circle it has the limit `g ζ`, and `g` is injective. -/
theorem exists_circle_param_frontier {U : Set ℂ} (hUo : IsOpen U) {Ψ Θ : ℂ → ℂ} {g : ℂ → ℂ}
    (hΨ : ContinuousOn Ψ (ball 0 1)) (hΨU : MapsTo Ψ (ball 0 1) U)
    (hΘ : ContinuousOn Θ U) (hΘU : MapsTo Θ U (ball 0 1))
    (hΨΘ : ∀ z ∈ U, Ψ (Θ z) = z) (hΘΨ : ∀ ζ ∈ ball (0 : ℂ) 1, Θ (Ψ ζ) = ζ)
    (hlim : ∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto Ψ (𝓝[ball 0 1] ζ) (𝓝 (g ζ)))
    (hinj : InjOn g (sphere (0 : ℂ) 1)) :
    ∃ f : ↥(sphere (0 : ℂ) 1) → ℂ, Continuous f ∧ Function.Injective f ∧ range f = frontier U := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hgc : ContinuousOn g (sphere (0 : ℂ) 1) := by
    have h1 : ContinuousOn (extendFrom (ball 0 1) Ψ) (closedBall (0 : ℂ) 1) := by
      refine continuousOn_extendFrom hcl.ge fun x hx => ?_
      by_cases hxb : x ∈ ball (0 : ℂ) 1
      · exact ⟨Ψ x, hΨ x hxb⟩
      · refine ⟨g x, hlim x ?_⟩
        rw [mem_ball, not_lt] at hxb
        exact le_antisymm hx hxb
    refine (h1.mono sphere_subset_closedBall).congr fun x hx => ?_
    exact (extendFrom_eq (hcl.ge (sphere_subset_closedBall hx)) (hlim x hx)).symm
  refine ⟨fun ζ => g ζ, hgc.domRestrict, fun a b hab => Subtype.ext (hinj a.2 b.2 hab), ?_⟩
  ext z
  constructor
  · rintro ⟨ζ, rfl⟩
    have hne : (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hcl.ge (sphere_subset_closedBall ζ.2))
    have hcz : g ζ ∈ closure U :=
      mem_closure_of_tendsto (hlim ζ ζ.2)
        (eventually_nhdsWithin_of_forall fun x hx => hΨU hx)
    refine ⟨hcz, fun hint => ?_⟩
    rw [hUo.interior_eq] at hint
    -- if the limit is in `U`, apply the continuous inverse
    have h2 : Tendsto (fun x => Θ (Ψ x)) (𝓝[ball 0 1] (ζ : ℂ)) (𝓝 (Θ (g ζ))) :=
      ((hΘ.continuousAt (hUo.mem_nhds hint)).tendsto).comp (hlim ζ ζ.2)
    have h3 : Tendsto (fun x => Θ (Ψ x)) (𝓝[ball 0 1] (ζ : ℂ)) (𝓝 (ζ : ℂ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (hΘΨ x hx).symm)
    have h4 := tendsto_nhds_unique h2 h3
    have h5 := hΘU hint
    rw [h4, mem_ball, dist_zero_right] at h5
    have h6 := ζ.2
    rw [mem_sphere, dist_zero_right] at h6
    exact absurd h5 (by rw [h6]; exact lt_irrefl _)
  · rintro ⟨hzc, hzi⟩
    rw [hUo.interior_eq] at hzi
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hzc
    obtain ⟨ζ, hζ, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      fun n => ball_subset_closedBall (hΘU (hu n))
    have hnb : ζ ∉ ball (0 : ℂ) 1 := by
      intro hb
      have h1 : Tendsto (fun n => Ψ (Θ (u (φ n)))) atTop (𝓝 (Ψ ζ)) :=
        ((hΨ.continuousAt (isOpen_ball.mem_nhds hb)).tendsto).comp hφt
      have h2 : Tendsto (fun n => Ψ (Θ (u (φ n)))) atTop (𝓝 z) :=
        (hut.comp hφ.tendsto_atTop).congr fun n => (hΨΘ _ (hu _)).symm
      exact hzi (tendsto_nhds_unique h2 h1 ▸ hΨU hb)
    have hs : ζ ∈ sphere (0 : ℂ) 1 := by
      rw [mem_ball, not_lt] at hnb
      exact le_antisymm hζ hnb
    refine ⟨⟨ζ, hs⟩, ?_⟩
    have h1 : Tendsto (fun n => Ψ (Θ (u (φ n)))) atTop (𝓝 (g ζ)) :=
      (hlim ζ hs).comp (tendsto_nhdsWithin_iff.2 ⟨hφt, Eventually.of_forall fun n => hΘU (hu _)⟩)
    have h2 : Tendsto (fun n => Ψ (Θ (u (φ n)))) atTop (𝓝 z) :=
      (hut.comp hφ.tendsto_atTop).congr fun n => (hΨΘ _ (hu _)).symm
    exact tendsto_nhds_unique h1 h2

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
