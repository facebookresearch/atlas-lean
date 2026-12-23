/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.InfiniteSphere
import Mathlib.GroupTheory.OrderOfElement

open InfiniteCoordinateSphere Metric Set Function FundamentalGroup

noncomputable section

-- The weights need not be bounded: on every Euclidean stage this functional is a finite sum.
example (w : ℕ → ℝ) : Continuous (fun x : InfiniteCoordinateSphere ℝ ↦ ∑' j, w j * x.val j) := by
  apply (continuous_iff_stages _).mpr
  intro n
  have he (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (∑' j, w j * (stage n v).val j) = ∑ j : Fin n, w j * v.val j := by
    rw [tsum_eq_sum (s := Finset.range n) (fun i hi ↦ by
      rw [stage_apply, dite_eq_right (by simpa using hi), mul_zero]), ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [stage_apply, dite_eq_left i.isLt]
  exact (continuous_finsetSum _ (fun i _ ↦ continuous_const.mul
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val))).congr fun x ↦ (he x).symm

-- A single chart is not the whole sphere. The next coordinate axis is excluded from its image.
example (n : ℕ) : ¬Surjective (stage (K := ℝ) n) := by
  let x : InfiniteCoordinateSphere ℝ := ⟨lp.single 2 n 1, by
    rw [lp.norm_single (by norm_num), norm_one], n + 1,
    fun i hi ↦ lp.single_apply_ne _ _ _ (by omega)⟩
  intro hs
  have h := ((stage_closedEmbedding_and_range (K := ℝ) n).2 x).mp (hs x) n le_rfl
  change (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) n = 0 at h
  simp only [lp.single_apply_self, one_ne_zero] at h

-- A path to the second translate projects to a loop of order six on the twelve-sheeted lens space.
example (v : InfiniteCoordinateSphere ℂ) :
    ∃ γ : Path (lensProjection 12 v) (lensProjection 12 v), orderOf (fromPath (.mk γ)) = 6 := by
  let g := Multiplicative.ofAdd (2 : ZMod 12)
  let c := PathConnectedSpace.somePath v (g • v)
  have hp := (lens_cover 12).1
  have ht := hp.map_smul g (e := v)
  let γ := (c.map (lensProjection 12).continuous).cast rfl ht.symm
  refine ⟨γ, ?_⟩
  let e : lensProjection 12 ⁻¹' {lensProjection 12 v} := ⟨v, rfl⟩
  have h := hp.fundamentalGroupToMulOpposite_apply_mk_eq (e := e) (g := g)
    (γ := γ) (Γ := c.toContinuousMap) (by rfl) c.source c.target
  let F := (hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm
  have hf : F (fromPath (.mk γ)) = g := congrArg MulOpposite.unop h
  rw [← F.orderOf_eq, hf]
  change addOrderOf (2 : ZMod 12) = 6
  exact ZMod.addOrderOf_coe 2 (n := 12) (by decide)

-- The real quotient identifies precisely equality and pointwise negation, not other rescalings.
example (x y : InfiniteCoordinateSphere ℝ) : realProjection x = realProjection y ↔
    x = y ∨ x.val = -y.val := by
  rw [realProjective_cover.1.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨r, rfl⟩
    have hr := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp (mem_sphere_zero_iff_norm.mp r.2)
    rcases hr with h | h
    · left
      rw [show r = 1 from Subtype.ext h]
      exact one_smul (sphere (0 : ℝ) 1) y
    · right
      change r.val • y.val = -y.val
      rw [h, neg_one_smul]
  · rintro (rfl | h)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨(-1 : sphere (0 : ℝ) 1), InfiniteCoordinateSphere.ext ?_⟩
      change (-1 : ℝ) • y.val = x.val
      rw [neg_one_smul, h]

-- Every map from a simply connected, locally path-connected space to infinite projective
-- space lifts to the contractible real sphere. In particular the map itself is nullhomotopic.
example {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, RealProjective)) : f.Nullhomotopic := by
  let p := realProjection
  let a := Classical.arbitrary A
  obtain ⟨x, hx⟩ := realProjective_cover.1.surjective (f a)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := realProjective_cover.1.isCoveringMap.existsUnique_continuousMap_lifts
    f a x hx
  have he : p.comp F = f := ContinuousMap.coe_injective hF
  rw [← he]
  have hf : F.Nullhomotopic := (id_nullhomotopic (InfiniteCoordinateSphere ℝ)).comp_left F
  exact hf.comp_right p

end
