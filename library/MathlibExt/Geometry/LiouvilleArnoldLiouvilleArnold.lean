/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Liouville–Arnold theorem on integrable systems

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.LiouvilleArnold` —
liouville_arnold (manifest `manifests/problems/liouville_arnold.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.LiouvilleArnoldWanted` namespace.
Mathematical statements are unchanged. Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics* (2nd ed., 1989), Theorem 49.A.1 (the standard modern reference). The result is due to Liouville (1855) for the local existence of action-angle coordinates and Arnold (1963) for the compact-connected-component topology. Listed as §45 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import MathlibExt.Geometry.LiouvilleArnold

import MathlibExt.Analysis.ODE.SmoothDependence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Liouville–Arnold theorem

* `MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold.liouville_arnold`
-/

@[expose] public section

set_option linter.dupNamespace false

namespace MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

open Set Filter Function Metric
open scoped ContDiff Topology

section Helpers

variable {n : ℕ}

/-- The standard symplectic identification from covectors to Hamiltonian velocities. -/
private noncomputable def hamiltonianMap : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
  ∑ i : Fin n,
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (idxQ i) 1)).smulRight
      (EuclideanSpace.single (idxP i) 1) -
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (idxP i) 1)).smulRight
      (EuclideanSpace.single (idxQ i) 1))

private lemma eval_hamiltonianMap (a b : E n →L[ℝ] ℝ) :
    a (hamiltonianMap b) =
      ∑ i : Fin n, (a (EuclideanSpace.single (idxP i) 1) *
        b (EuclideanSpace.single (idxQ i) 1) -
        a (EuclideanSpace.single (idxQ i) 1) * b (EuclideanSpace.single (idxP i) 1)) := by
  simp only [hamiltonianMap, sum_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, map_sum, map_sub,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma eval_hamiltonianMap_skew (a b : E n →L[ℝ] ℝ) :
    a (hamiltonianMap b) = -b (hamiltonianMap a) := by
  rw [eval_hamiltonianMap, eval_hamiltonianMap, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hamiltonianMap_injective : Injective (hamiltonianMap (n := n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d h
  have p_inj : Injective (idxP (n := n)) := fun {_ _} hij ↦
    Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) hij)
  have q_inj : Injective (idxQ (n := n)) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    change i.val + n = j.val + n at hval
    omega
  have pq_ne (i j : Fin n) : idxP i ≠ idxQ j := by
    intro hij
    have hval := congrArg Fin.val hij
    change i.val = j.val + n at hval
    exact (Nat.not_le_of_lt i.isLt) (by omega)
  have hp (i : Fin n) : d (EuclideanSpace.single (idxP i) 1) = 0 := by
    have he := congrArg (fun v : E n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (idxQ i) v) h
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) _) (hamiltonianMap d) = 0 at he
    rw [eval_hamiltonianMap] at he
    simpa [PiLp.proj_apply, EuclideanSpace.single, pq_ne, q_inj.eq_iff,
      Pi.single_apply, Finset.sum_neg_distrib] using he
  have hq (i : Fin n) : d (EuclideanSpace.single (idxQ i) 1) = 0 := by
    have he := congrArg (fun v : E n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (idxP i) v) h
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) _) (hamiltonianMap d) = 0 at he
    rw [eval_hamiltonianMap] at he
    simpa [PiLp.proj_apply, EuclideanSpace.single, Ne.symm (pq_ne _ _), p_inj.eq_iff,
      Pi.single_apply] using he
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.ext
  intro j
  simp only [ContinuousLinearMap.coe_coe, zero_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  by_cases hj : j.val < n
  · exact hp ⟨j.val, hj⟩
  · let i : Fin n := ⟨j.val - n, by have := j.isLt; omega⟩
    have hi : idxQ i = j := Fin.ext (by change j.val - n + n = j.val; omega)
    simpa only [hi] using hq i

private lemma hamiltonian_commutes {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hbr : (fun y ↦ poissonBracket f g y) =ᶠ[𝓝 x] 0) :
    fderiv ℝ (fun y ↦ hamiltonianMap (fderiv ℝ f y)) x
        (hamiltonianMap (fderiv ℝ g x)) =
      fderiv ℝ (fun y ↦ hamiltonianMap (fderiv ℝ g y)) x
        (hamiltonianMap (fderiv ℝ f x)) := by
  have hf' := (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsF := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; simp)
  have hsG := hg.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; simp)
  have dF : HasFDerivAt (fun y ↦ hamiltonianMap (fderiv ℝ f y))
      (hamiltonianMap.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    hamiltonianMap.hasFDerivAt.comp x hf'.hasFDerivAt
  have dG : HasFDerivAt (fun y ↦ hamiltonianMap (fderiv ℝ g y))
      (hamiltonianMap.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    hamiltonianMap.hasFDerivAt.comp x hg'.hasFDerivAt
  have hbr' := hf'.hasFDerivAt.clm_apply dG
  have hzero : HasFDerivAt (fun y ↦ fderiv ℝ f y (hamiltonianMap (fderiv ℝ g y)))
      (0 : E n →L[ℝ] ℝ) x := by
    apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [hbr] with y hy
    exact (eval_hamiltonianMap _ _).trans hy
  rw [dF.fderiv, dG.fderiv]
  apply congrArg hamiltonianMap
  ext v
  have hv := congrArg (fun l : E n →L[ℝ] ℝ ↦ l v) (hbr'.unique hzero)
  change fderiv ℝ f x (hamiltonianMap (fderiv ℝ (fderiv ℝ g) x v)) +
    fderiv ℝ (fderiv ℝ f) x v (hamiltonianMap (fderiv ℝ g x)) = 0 at hv
  rw [eval_hamiltonianMap_skew (fderiv ℝ f x),
    hsF v (hamiltonianMap (fderiv ℝ g x)),
    hsG v (hamiltonianMap (fderiv ℝ f x))] at hv
  change fderiv ℝ (fderiv ℝ f) x (hamiltonianMap (fderiv ℝ g x)) v =
    fderiv ℝ (fderiv ℝ g) x (hamiltonianMap (fderiv ℝ f x)) v
  linarith only [hv]

private lemma curve_unique {f g : ℝ → E n} {V : ℝ → E n → E n}
    (hf : ∀ t, HasDerivAt f (V t (f t)) t)
    (hg : ∀ t, HasDerivAt g (V t (g t)) t)
    (hL : ∀ a b, ∃ (L : NNReal) (S : Set (E n)),
      (∀ t ∈ Ioo a b, LipschitzOnWith L (V t) S) ∧
      (∀ t ∈ Ioo a b, f t ∈ S ∧ g t ∈ S))
    (h0 : f 0 = g 0) : f = g := by
  funext t
  let a := min 0 t - 1
  let b := max 0 t + 1
  have hz : (0 : ℝ) ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_left (0 : ℝ) t],
    by dsimp [b]; linarith [le_max_left (0 : ℝ) t]⟩
  have ht : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right (0 : ℝ) t],
    by dsimp [b]; linarith [le_max_right (0 : ℝ) t]⟩
  obtain ⟨L, S, hLip, hmem⟩ := hL a b
  exact ODE_solution_unique_of_mem_Ioo (K := L) (s := fun _ ↦ S)
    hLip hz (fun u hu ↦ ⟨hf u, (hmem u hu).1⟩)
    (fun u hu ↦ ⟨hg u, (hmem u hu).2⟩) h0 ht

private lemma autonomous_unique {V : E n → E n} (hV : LocallyLipschitz V)
    {f g : ℝ → E n} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) (h0 : f 0 = g 0) : f = g := by
  refine curve_unique (V := fun _ ↦ V) hf hg (fun a b ↦ ?_) h0
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S :=
    (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt)).union
      (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hV.locallyLipschitzOn
  exact ⟨L, S, fun _ _ ↦ hL, fun t ht ↦
    ⟨Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩, Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩⟩

private lemma bounded_field_solution {V : E n → E n} (hV : LocallyLipschitz V)
    {B : ℝ} (hB : ∀ x, ‖V x‖ ≤ B) (x : E n) :
    ∃ f : ℝ → E n, f 0 = x ∧ ∀ t, HasDerivAt f (V (f t)) t := by
  -- Solve on growing symmetric intervals and use uniqueness on their overlaps.
  let C : NNReal := ⟨B, (norm_nonneg _).trans (hB x)⟩
  let I (r : NNReal) := Icc (-(r : ℝ) - 1) ((r : ℝ) + 1)
  let J (r : NNReal) := Ioo (-(r : ℝ) - 1) ((r : ℝ) + 1)
  have hJ (r : NNReal) (t : ℝ) : t ∈ J r ↔ |t| < (r : ℝ) + 1 := by
    rw [abs_lt, neg_add']
    rfl
  have hJ0 (r : NNReal) : 0 ∈ J r := by
    rw [hJ, abs_zero]
    positivity
  have hsol (r : NNReal) : ∃ f : ℝ → E n, f 0 = x ∧
      ∀ t ∈ I r, HasDerivWithinAt f (V (f t)) (I r) t := by
    let A := C * (r + 1)
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x (A : ℝ)) hV.locallyLipschitzOn
    let t₀ : I r := ⟨0, Ioo_subset_Icc_self (hJ0 r)⟩
    have hPic : IsPicardLindelof (fun _ ↦ V) t₀ x A 0 C K := by
      refine ⟨fun _ _ ↦ hK, fun _ _ ↦ continuousOn_const, fun _ _ y _ ↦ hB y, ?_⟩
      change (C : ℝ) * max ((r : ℝ) + 1 - 0) (0 - (-(r : ℝ) - 1)) ≤ (A : ℝ) - 0
      rw [show (0 : ℝ) - (-(r : ℝ) - 1) = (r : ℝ) + 1 by ring]
      simp [A]
    exact hPic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose γ h0 hd using hsol
  have hderiv (r : NNReal) (t : ℝ) (ht : t ∈ J r) :
      HasDerivAt (γ r) (V (γ r t)) t :=
    (hd r t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree (r q : NNReal) (t : ℝ) (hr : t ∈ J r) (hq : t ∈ J q) : γ r t = γ q t := by
    let m := min r q
    have hIr : I m ⊆ I r := Icc_subset_Icc (by dsimp [m]; gcongr; exact min_le_left _ _)
      (by dsimp [m]; gcongr; exact min_le_left _ _)
    have hIq : I m ⊆ I q := Icc_subset_Icc (by dsimp [m]; gcongr; exact min_le_right _ _)
      (by dsimp [m]; gcongr; exact min_le_right _ _)
    have hJr : J m ⊆ J r := Ioo_subset_Ioo (by dsimp [m]; gcongr; exact min_le_left _ _)
      (by dsimp [m]; gcongr; exact min_le_left _ _)
    have hJq : J m ⊆ J q := Ioo_subset_Ioo (by dsimp [m]; gcongr; exact min_le_right _ _)
      (by dsimp [m]; gcongr; exact min_le_right _ _)
    let D := γ r '' I m ∪ γ q '' I m
    have hc : IsCompact D :=
      (isCompact_Icc.image_of_continuousOn ((HasDerivWithinAt.continuousOn (hd r)).mono hIr)).union
        (isCompact_Icc.image_of_continuousOn ((HasDerivWithinAt.continuousOn (hd q)).mono hIq))
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hV.locallyLipschitzOn
    have ht : t ∈ J m := by
      rcases min_cases r q with ⟨hm, -⟩ | ⟨hm, -⟩
      · simpa only [m, hm] using hr
      · simpa only [m, hm] using hq
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ V) (s := fun _ ↦ D)
      (fun _ _ ↦ hK) (hJ0 m)
      (fun u hu ↦ ⟨hderiv r u (hJr hu), Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩)
      (fun u hu ↦ ⟨hderiv q u (hJq hu), Or.inr ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩)
      ((h0 r).trans (h0 q).symm) ht
  let R (t : ℝ) : NNReal := ⟨|t|, abs_nonneg _⟩
  have hR (t : ℝ) : t ∈ J (R t) := (hJ _ _).mpr (lt_add_one _)
  refine ⟨fun t ↦ γ (R t) t, h0 _, fun t ↦ ?_⟩
  refine (hderiv (R t) t (hR t)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (hR t)] with u hu
  exact hagree (R u) (R t) u (hR u) hu

private lemma curve_preserves_level {F : Fin n → E n → ℝ} {c : Fin n → ℝ}
    {W : Set (E n)} (hW : IsOpen W) (hsub : levelSet F c ⊆ W)
    (hclosed : IsClosed (levelSet F c)) {V : E n → E n}
    (hF : ∀ i, DifferentiableOn ℝ (F i) W)
    (hV : ∀ x ∈ W, ∀ i, fderiv ℝ (F i) x (V x) = 0)
    {f : ℝ → E n} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (h0 : f 0 ∈ levelSet F c) (t : ℝ) : f t ∈ levelSet F c := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  have hopen : IsOpen (f ⁻¹' levelSet F c) := by
    refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hfc.continuousAt.preimage_mem_nhds (hW.mem_nhds (hsub hs)))
    refine mem_of_superset (Metric.ball_mem_nhds s hε) fun r hr i ↦ ?_
    have hd (u) (hu : u ∈ Metric.ball s ε) : HasDerivAt (F i ∘ f) 0 u := by
      have h := (hF i).differentiableAt (hW.mem_nhds (hball hu))
      simpa [hV _ (hball hu) i] using h.hasFDerivAt.comp_hasDerivAt u (hf u)
    have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) hr (Metric.mem_ball_self hε)
    exact he.trans (hs i)
  have hall : f ⁻¹' levelSet F c = univ :=
    (show IsClopen (f ⁻¹' levelSet F c) from ⟨hclosed.preimage hfc, hopen⟩).eq_univ ⟨0, h0⟩
  exact show t ∈ f ⁻¹' levelSet F c from hall ▸ trivial

private lemma flow_pushes {V W : E n → E n} (hV : ContDiff ℝ 1 V) (hW : Differentiable ℝ W)
    {φ : ℝ → E n → E n} (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s ↦ φ s x) (V (φ t x)) t)
    (x : E n) (hcomm : ∀ t, fderiv ℝ W (φ t x) (V (φ t x)) =
      fderiv ℝ V (φ t x) (W (φ t x))) (t : ℝ) :
    fderiv ℝ (φ t) x (W x) = W (φ t x) := by
  let A (s : ℝ) := fderiv ℝ V (φ s x)
  have hA : Continuous A := (hV.continuous_fderiv one_ne_zero).comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hd x s).continuousAt)
  have hsol (y : E n) (_ : y ∈ (univ : Set (E n))) :
      IsIntegralCurveOn (fun s ↦ φ s y) (fun _ ↦ V) univ :=
    fun s _ ↦ (hd y s).hasDerivWithinAt
  have h₁ (s : ℝ) : HasDerivAt (fun r ↦ fderiv ℝ (φ r) x (W x))
      (A s (fderiv ℝ (φ s) x (W x))) s :=
    ODE.hasDerivAt_fderiv_solutions_apply (θ := fun z ↦ φ z.1 z.2)
      isOpen_univ isOpen_univ isOpen_univ (show (univ : Set ℝ).OrdConnected by infer_instance)
      hV.contDiffOn (by intro; simp) (fun y _ ↦ h0 y) hsol (mem_univ (0 : ℝ))
      (mem_univ s) (mem_univ x) (W x)
  have h₂ (s : ℝ) : HasDerivAt (fun r ↦ W (φ r x)) (A s (W (φ s x))) s := by
    rw [← hcomm s]
    exact (hW _).hasFDerivAt.comp_hasDerivAt s (hd x s)
  have he := curve_unique (V := fun s ↦ A s) h₁ h₂ (fun a b ↦ ?_) (by
    have h : φ 0 = id := funext h0
    simp [h])
  · exact congrFun he t
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn (s := Icc a b)
    refine ⟨⟨max C 0, le_max_right _ _⟩, univ, fun s hs ↦ ?_, by simp⟩
    exact ((A s).lipschitzWith.weaken ((hC s (Ioo_subset_Icc_self hs)).trans
      (le_max_left _ _))).lipschitzOnWith

private lemma integrable_action {S : Set (E n)}
    (X : E n → (Fin n → ℝ) →L[ℝ] E n) (hX : ContDiff ℝ 1 X)
    (hB : ∃ C, ∀ x, ‖X x‖ ≤ C)
    (hcomm : ∀ x ∈ S, ∀ a b, fderiv ℝ (fun y ↦ X y a) x (X x b) =
      fderiv ℝ (fun y ↦ X y b) x (X x a))
    (hinv : ∀ a (f : ℝ → E n),
      (∀ t, HasDerivAt f (X (f t) a) t) → f 0 ∈ S → ∀ t, f t ∈ S) :
    ∃ act : (Fin n → ℝ) → S → S,
      (∀ x, act 0 x = x) ∧ (∀ a b x, act (a + b) x = act a (act b x)) ∧
      (∀ x, ContDiff ℝ 1 (fun a ↦ (act a x : E n))) ∧
      (∀ x, HasFDerivAt (fun a ↦ (act a x : E n)) (X x) 0) := by
  obtain ⟨C, hC⟩ := hB
  have hV (a : Fin n → ℝ) : ContDiff ℝ 1 (fun x ↦ X x a) := hX.clm_apply contDiff_const
  have hflow (a : Fin n → ℝ) (y : E n) := bounded_field_solution (hV a).locallyLipschitz
    (B := C * ‖a‖)
    (fun x ↦ ((X x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg a))) y
  choose γ hγ0 hγd using hflow
  let φ (a : Fin n → ℝ) (t : ℝ) (x : E n) := γ a x t
  have hφ0 (a x) : φ a 0 x = x := hγ0 a x
  have hφd (a x t) : HasDerivAt (fun s ↦ φ a s x) (X (φ a t x) a) t := hγd a x t
  have hφS (a) (x : S) (t) : φ a t x ∈ S :=
    hinv a _ (hφd a x) (by simp [hφ0]) t
  let act (a : Fin n → ℝ) (x : S) : S := ⟨φ a 1 x, hφS a x 1⟩
  have hscale (a : Fin n → ℝ) (r : ℝ) (x : E n) :
      (fun t ↦ φ (r • a) t x) = fun t ↦ φ a (r * t) x := by
    apply autonomous_unique (hV (r • a)).locallyLipschitz (hφd _ x)
    · intro t
      have h := (hφd a x (r * t)).scomp t ((hasDerivAt_id t).const_mul r)
      simpa only [id_eq, one_mul, mul_one, map_smul, Function.comp_def] using h
    · simp [hφ0]
  have hadd (a b : Fin n → ℝ) (x : S) :
      (fun t ↦ φ (a + b) t x) = fun t ↦ φ a t (φ b t x) := by
    apply autonomous_unique (hV (a + b)).locallyLipschitz (hφd _ x)
    · intro t
      let z := φ b t x
      let θ : ℝ × E n → E n := fun p ↦ φ a p.1 p.2
      have hsol (y : E n) (_ : y ∈ (univ : Set (E n))) :
          IsIntegralCurveOn (fun r ↦ θ (r, y)) (fun _ y ↦ X y a) univ :=
        fun r _ ↦ (hφd a y r).hasDerivWithinAt
      have hord : (univ : Set ℝ).OrdConnected := by infer_instance
      have hj := ODE.hasFDerivAt_solutions (θ := θ) isOpen_univ isOpen_univ isOpen_univ hord
        (hV a).contDiffOn (by simp) (fun y _ ↦ hφ0 a y) hsol (mem_univ (0 : ℝ))
        (mem_univ t) (mem_univ z)
      have hi := ODE.hasFDerivAt_solutions_initial (θ := θ) isOpen_univ isOpen_univ
        isOpen_univ hord (hV a).contDiffOn (by simp) (fun y _ ↦ hφ0 a y) hsol
        (mem_univ (0 : ℝ)) (mem_univ t) (mem_univ z)
      have hp := flow_pushes (hV a) ((hV b).differentiable one_ne_zero)
        (hφ0 a) (hφd a) z (fun r ↦ hcomm _ (hφS a ⟨z, hφS b x t⟩ r) b a) t
      rw [hi.fderiv] at hp
      have hd := hj.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hφd b x t))
      simpa [θ, z, hp, Function.comp_def] using hd
    · simp [hφ0]
  have hsmooth : ContDiff ℝ 1 (fun z : ℝ × ((Fin n → ℝ) × E n) ↦
      (z.2.1, φ z.2.1 z.1 z.2.2)) := by
    let V : (Fin n → ℝ) × E n → (Fin n → ℝ) × E n := fun z ↦ (0, X z.2 z.1)
    have hV' : ContDiff ℝ 1 V :=
      contDiff_const.prodMk ((hX.comp contDiff_snd).clm_apply contDiff_fst)
    apply contDiffOn_univ.mp
    rw [← univ_prod_univ]
    refine ODE.contDiffOn_one_solutions isOpen_univ isOpen_univ isOpen_univ
      (by infer_instance) hV'.contDiffOn (by simp) (t₀ := 0) ?_ ?_ (mem_univ _)
    · rintro ⟨a, x⟩ _
      simp [hφ0]
    · rintro ⟨a, x⟩ _ t _
      exact ((hasDerivAt_const t a).prodMk (hφd a x t)).hasDerivWithinAt
  have hact (x : S) : ContDiff ℝ 1 (fun a ↦ (act a x : E n)) :=
    contDiff_snd.comp (hsmooth.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  have hzero (x : S) : act 0 x = x := by
    apply Subtype.ext
    have he := congrFun (hscale 0 0 x) 1
    simpa [act, hφ0] using he
  refine ⟨act, hzero, fun a b x ↦ Subtype.ext (congrFun (hadd a b x) 1), hact, fun x ↦ ?_⟩
  have hd := ((hact x).differentiable one_ne_zero 0).hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro a
  have hrad (t : ℝ) : (act (t • a) x : E n) = φ a t x := by
    simpa [act] using congrFun (hscale a t x) 1
  have he := hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).smul_const a)
    (zero_smul ℝ a).symm
  have he' := (hφd a x 0).congr_of_eventuallyEq (.of_forall hrad)
  rw [hφ0] at he'
  simpa only [one_smul] using he'.unique he

private lemma stack_surjective (d : Fin n → E n →L[ℝ] ℝ) (hd : LinearIndependent ℝ d) :
    Surjective (ContinuousLinearMap.pi d) := by
  classical
  let D := (ContinuousLinearMap.pi d).toLinearMap
  change Surjective D
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  let b := Pi.basisFun ℝ (Fin n)
  have hsum : ∑ i, l (b i) • d i = 0 := by
    ext v
    have hrepr := b.sum_repr (D v)
    have he := congrArg l hrepr
    have hz : l (D v) = 0 := DFunLike.congr_fun hl v
    rw [hz] at he
    simpa [b, D, smul_eq_mul, mul_comm] using he
  have hz := Fintype.linearIndependent_iff.mp hd (fun i ↦ l (b i)) hsum
  exact b.ext fun i ↦ hz i

private lemma level_orbit_chart {F : Fin n → E n → ℝ} {c : Fin n → ℝ} {x : levelSet F c}
    (φ : (Fin n → ℝ) → levelSet F c) (hφ0 : φ 0 = x)
    (hφ : ContDiff ℝ 1 (fun a ↦ (φ a : E n)))
    (X : (Fin n → ℝ) →L[ℝ] E n) (hX : Injective X)
    (hφ' : HasFDerivAt (fun a ↦ (φ a : E n)) X 0)
    (hF : ∀ i, ContDiffAt ℝ 1 (F i) (x : E n))
    (hli : LinearIndependent ℝ (fun i ↦ fderiv ℝ (F i) x))
    (htan : ∀ a i, fderiv ℝ (F i) x (X a) = 0) :
    (∀ s ∈ 𝓝 0, φ '' s ∈ 𝓝 x) ∧ ∃ s ∈ 𝓝 0, InjOn φ s := by
  classical
  obtain ⟨R₀, hR₀⟩ := X.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hX)
  let R := LinearMap.toContinuousLinearMap R₀
  have hR (a) : R (X a) = a := DFunLike.congr_fun hR₀ a
  let d := fun i ↦ fderiv ℝ (F i) x
  let D := ContinuousLinearMap.pi d
  have hsurj : Surjective D := stack_surjective d hli
  have hrange : LinearMap.range X.toLinearMap = LinearMap.ker D.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a, rfl⟩
      exact LinearMap.mem_ker.mpr (funext (htan a))
    · have hdim := D.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        finrank_euclideanSpace_fin, Module.finrank_pi,
        Fintype.card_fin] at hdim
      rw [LinearMap.finrank_range_of_inj hX, Module.finrank_pi, Fintype.card_fin]
      omega
  let B := R.prod D
  have hBinj : Injective B := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hvD : D v = 0 := congrArg Prod.snd hv
    have hvR : R v = 0 := congrArg Prod.fst hv
    have hmem : v ∈ LinearMap.range X.toLinearMap := hrange.symm ▸
      (LinearMap.mem_ker.mpr hvD : v ∈ LinearMap.ker D.toLinearMap)
    obtain ⟨a, rfl⟩ := hmem
    change R (X a) = 0 at hvR
    rw [hR] at hvR
    change X a = 0
    simp [hvR]
  let B' := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hBinj (by
    simp [Module.finrank_prod, two_mul])).toContinuousLinearEquiv
  -- The first coordinates parametrize the level set and the second give its defining values.
  let F' : E n → (Fin n → ℝ) × (Fin n → ℝ) := fun y ↦ (R y, fun i ↦ F i y)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun a ↦ R (φ a : E n)
  have hF' : ContDiffAt ℝ 1 F' x :=
    R.contDiff.contDiffAt.prodMk (contDiffAt_pi.mpr hF)
  have hF'd : HasFDerivAt F' (B' : E n →L[ℝ] _) x :=
    R.hasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦
      ((hF i).differentiableAt one_ne_zero).hasFDerivAt)
  have hg : ContDiffAt ℝ 1 g 0 := (R.contDiff.comp hφ).contDiffAt
  have hgd : HasFDerivAt g
      ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) : (Fin n → ℝ) →L[ℝ] _) 0 := by
    have hR' : R.comp X = ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
      ContinuousLinearMap.ext hR
    have h := R.hasFDerivAt.comp 0 hφ'
    rw [hR'] at h
    exact h
  let A := hF'.toOpenPartialHomeomorph F' hF'd one_ne_zero
  let G := hg.toOpenPartialHomeomorph g hgd one_ne_zero
  have hxA : (x : E n) ∈ A.source := hF'.mem_toOpenPartialHomeomorph_source hF'd one_ne_zero
  have h0G : 0 ∈ G.source := hg.mem_toOpenPartialHomeomorph_source hgd one_ne_zero
  have hrestrict : (fun a ↦ (φ a : E n)) ⁻¹' A.source ∈ 𝓝 (0 : Fin n → ℝ) := by
    apply hφ.continuous.continuousAt.preimage_mem_nhds
    simpa [hφ0] using A.open_source.mem_nhds hxA
  constructor
  · intro s hs
    let t := s ∩ (fun a ↦ (φ a : E n)) ⁻¹' A.source
    have ht : t ∈ 𝓝 0 := inter_mem hs hrestrict
    have hgt : G '' t ∈ 𝓝 (R (x : E n)) := by
      have h := G.image_mem_nhds h0G ht
      change G '' t ∈ 𝓝 (R (φ 0 : E n)) at h
      simpa only [hφ0] using h
    have hsub : (Subtype.val : levelSet F c → E n) ⁻¹' A.source ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (A.open_source.mem_nhds hxA)
    refine mem_of_superset (inter_mem hsub
      ((R.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hgt)) ?_
    rintro y ⟨hy, a, ha, hay⟩
    refine ⟨a, ha.1, Subtype.ext (A.injOn ha.2 hy ?_)⟩
    change F' (φ a : E n) = F' y
    exact Prod.ext hay (funext fun i ↦ ((φ a).property i).trans (y.property i).symm)
  · refine ⟨G.source, G.open_source.mem_nhds h0G, ?_⟩
    intro a ha b hb he
    exact G.injOn ha hb (congrArg (fun y : levelSet F c ↦ R (y : E n)) he)

private lemma torus_of_orbits {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (act : (Fin n → ℝ) → M → M)
    (hzero : ∀ x, act 0 x = x)
    (hadd : ∀ a b x, act (a + b) x = act a (act b x))
    (hcont : ∀ x, Continuous fun a ↦ act a x)
    (himage : ∀ x, ∀ s ∈ 𝓝 0, (fun a ↦ act a x) '' s ∈ 𝓝 x)
    (hinj : ∀ x, ∃ s ∈ 𝓝 0, Set.InjOn (fun a ↦ act a x) s) :
    Nonempty (M ≃ₜ (Fin n → AddCircle (1 : ℝ))) := by
  classical
  have hopen (x : M) : IsOpenMap (fun a ↦ act a x) := by
    intro s hs
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    have hn : (fun b ↦ b + a) ⁻¹' s ∈ 𝓝 0 := by
      apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      simpa using hs.mem_nhds ha
    exact mem_of_superset (himage (act a x) _ hn) (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨b + a, hb, hadd b a x⟩)
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let orbit : (Fin n → ℝ) → M := fun a ↦ act a x
  have hsurj : Surjective orbit := by
    have ho : IsOpen (range orbit) := by simpa [orbit] using hopen x univ isOpen_univ
    have hc : IsOpen (range orbit)ᶜ := by
      refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
      refine mem_of_superset (himage y univ univ_mem) ?_
      rintro _ ⟨a, -, rfl⟩ ⟨b, hb⟩
      apply hy
      refine ⟨-a + b, ?_⟩
      change act (-a + b) x = y
      change act b x = act a y at hb
      rw [hadd, hb, ← hadd, neg_add_cancel, hzero]
    have hall := (show IsClopen (range orbit) from ⟨isOpen_compl_iff.mp hc, ho⟩).eq_univ
      ⟨orbit 0, mem_range_self 0⟩
    exact range_eq_univ.mp hall
  have hquot : IsOpenQuotientMap orbit := ⟨hsurj, hcont x, hopen x⟩
  let L : AddSubgroup (Fin n → ℝ) :=
    { carrier := {a | act a x = x}
      zero_mem' := hzero x
      add_mem' := fun {a b} ha hb ↦ by change act (a + b) x = x; rw [hadd, hb, ha]
      neg_mem' := fun {a} ha ↦ by
        change act a x = x at ha
        change act (-a) x = x
        calc
          act (-a) x = act (-a) (act a x) := congrArg _ ha.symm
          _ = x := by rw [← hadd, neg_add_cancel, hzero] }
  have hfiber (a b : Fin n → ℝ) : orbit a = orbit b ↔ a - b ∈ L := by
    change act a x = act b x ↔ act (a - b) x = x
    constructor
    · intro h
      rw [sub_eq_neg_add, hadd, h, ← hadd, neg_add_cancel, hzero]
    · intro h
      simpa only [← hadd, add_sub_cancel] using congrArg (act b) (
        show act (a - b) x = x from h)
  have : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds]
    intro z hz
    have hz0 : z = 0 := hz
    subst z
    obtain ⟨s, hs, hi⟩ := hinj x
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hs) ?_
    intro a ha
    have ha0 : (a : Fin n → ℝ) = 0 := hi ha (mem_of_mem_nhds hs)
      (a.property.trans (hzero x).symm)
    exact Set.mem_singleton_iff.mpr (Subtype.ext ha0)
  let LZ : Submodule ℤ (Fin n → ℝ) := L.toIntSubmodule
  have : DiscreteTopology LZ := inferInstanceAs (DiscreteTopology L)
  -- A linear functional annihilating the periods would descend to the compact orbit.
  have hspan : Submodule.span ℝ (LZ : Set (Fin n → ℝ)) = ⊤ := by
    by_contra h
    obtain ⟨l, hne, hker⟩ := (Submodule.span ℝ (LZ : Set (Fin n → ℝ))).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
    have hl (a b : Fin n → ℝ) (hab : orbit a = orbit b) : l a = l b := by
      have hmem : a - b ∈ LZ := (hfiber a b).mp hab
      have hz := LinearMap.mem_ker.mp (hker (Submodule.subset_span hmem))
      exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
    let s := hsurj.hasRightInverse.choose
    let v : M → ℝ := l ∘ s
    have hcomp : v ∘ orbit = l := funext fun a ↦ hl _ _ (hsurj.hasRightInverse.choose_spec _)
    have hcontV : Continuous v := by
      apply hquot.isQuotientMap.continuous_iff.mpr
      rw [hcomp]
      exact l.continuous_of_finiteDimensional
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hne
    have hz' : l z ≠ 0 := hz
    have hsurjL : Surjective l := fun r ↦
      ⟨(r / l z) • z, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz']⟩
    obtain ⟨r, hr⟩ := (isCompact_univ.image hcontV).bddAbove
    obtain ⟨a, ha⟩ := hsurjL (r + 1)
    exact (not_le_of_gt (lt_add_one r)) (hr ⟨orbit a, trivial, (congrFun hcomp a).trans ha⟩)
  have : IsZLattice ℝ LZ := ⟨hspan⟩
  let b := IsZLattice.basis LZ
  let B := b.ofZLatticeBasis ℝ LZ
  let T := B.equivFun.symm.toContinuousLinearEquiv
  have hcoord (x : LZ) (i : Fin n) : B.equivFun x i = (b.equivFun x i : ℝ) := by
    simp only [Module.Basis.equivFun_apply, B, Module.Basis.ofZLatticeBasis_repr_apply]
  have hT (z : Fin n → ℝ) : T z ∈ L ↔ ∃ k : Fin n → ℤ, ∀ i, (k i : ℝ) = z i := by
    constructor
    · intro hz
      let x : LZ := ⟨T z, hz⟩
      refine ⟨b.equivFun x, fun i ↦ ?_⟩
      rw [← hcoord]
      exact congrFun (B.equivFun.apply_symm_apply z) i
    · rintro ⟨k, hk⟩
      let x : LZ := b.equivFun.symm k
      have he : T z = (x : Fin n → ℝ) := by
        apply B.equivFun.injective
        have hz : B.equivFun (T z) = z := B.equivFun.apply_symm_apply z
        rw [hz]
        funext i
        rw [hcoord, show b.equivFun x = k from b.equivFun.apply_symm_apply k]
        exact (hk i).symm
      exact he.symm ▸ x.property
  let q : (Fin n → ℝ) → (Fin n → AddCircle (1 : ℝ)) :=
    fun z i ↦ (z i : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ : Fin n ↦ @QuotientAddGroup.isOpenQuotientMap_mk ℝ _ _
      _ (AddSubgroup.zmultiples (1 : ℝ))
  have hqfiber (u v : Fin n → ℝ) : q u = q v ↔ orbit (T u) = orbit (T v) := by
    rw [hfiber, ← map_sub, hT]
    constructor
    · intro h
      have h' (i : Fin n) : ∃ k : ℤ, (k : ℝ) = u i - v i := by
        have hz : ((u i - v i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_sub, show (u i : AddCircle (1 : ℝ)) = v i from congrFun h i, sub_self]
        simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
      choose k hk using h'
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      funext i
      have hz : ((u i - v i : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k i, by simpa using hk i⟩
      rwa [AddCircle.coe_sub, sub_eq_zero] at hz
  let g := orbit ∘ T
  have hg : IsOpenQuotientMap g :=
    hquot.comp ⟨T.surjective, T.continuous, T.toHomeomorph.isOpenMap⟩
  let lift := fun y ↦ g (hq.surjective.hasRightInverse.choose y)
  have hlift (z) : lift (q z) = g z := by
    apply (hqfiber _ _).mp
    exact hq.surjective.hasRightInverse.choose_spec (q z)
  have he : Bijective lift := by
    constructor
    · intro y₁ y₂ hh
      obtain ⟨z₁, rfl⟩ := hq.surjective y₁
      obtain ⟨z₂, rfl⟩ := hq.surjective y₂
      exact (hqfiber _ _).mpr (by simpa only [hlift, g, Function.comp_def] using hh)
    · intro y
      obtain ⟨z, rfl⟩ := hg.surjective y
      exact ⟨q z, hlift z⟩
  have hcomp : lift ∘ q = g := funext hlift
  refine ⟨((Equiv.ofBijective lift he).toHomeomorphOfContinuousOpen
    (hq.isQuotientMap.continuous_iff.mpr (hcomp ▸ hg.continuous)) ?_).symm⟩
  intro s hs
  change IsOpen (lift '' s)
  have hset : lift '' s = g '' (q ⁻¹' s) := by
    rw [← hcomp, image_comp, hq.surjective.image_preimage]
  rw [hset]
  exact hg.isOpenMap _ (hq.continuous.isOpen_preimage _ hs)

end Helpers

/-- **Liouville–Arnold theorem.** Let $U \subseteq \mathbb{R}^{2n}$ be open and let
$F_0, \dots, F_{n-1} \colon \mathbb{R}^{2n} \to \mathbb{R}$ be Liouville integrable on $U$. For
$c = (c_0, \dots, c_{n-1}) \in \mathbb{R}^n$, let
$M_c = \{x \in \mathbb{R}^{2n} : F_i(x) = c_i \text{ for all } i\}$ be the common level set. If
$M_c \subseteq U$ and $M_c$ is compact and connected (in particular nonempty), then $M_c$ is
homeomorphic to the $n$-torus $(\mathbb{R}/\mathbb{Z})^n$.

The hypotheses *compact* and *connected* on the level set, and its
containment in the open set where the derivatives are independent,
restore standard regularity assumptions that Knill elides; without them
the conclusion fails.

Source: V. I. Arnold, *Mathematical Methods of Classical Mechanics* (2nd ed., 1989), Theorem 49.A.1
(the standard modern reference). The result is due to Liouville (1855) for the local existence of
action-angle coordinates and Arnold (1963) for the compact-connected-component topology. Listed as
§45 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `liouville_arnold`. -/
public theorem liouville_arnold
    {n : ℕ} (F : Fin n → E n → ℝ) (U : Set (E n)) (_hU : IsOpen U)
    (_hLI : IsLiouvilleIntegrable F U)
    (c : Fin n → ℝ)
    (_hMc_sub : levelSet F c ⊆ U)
    (_hMc_compact : IsCompact (levelSet F c))
    (_hMc_connected : IsConnected (levelSet F c)) :
    Nonempty ((levelSet F c) ≃ₜ (Fin n → AddCircle (1 : ℝ)))
    := by
  classical
  let S := levelSet F c
  obtain ⟨δ, hδ, hδU⟩ := _hMc_compact.exists_cthickening_subset_open _hU _hMc_sub
  let W := thickening (δ / 2) S
  have hW : IsOpen W := isOpen_thickening
  have hSW : S ⊆ W := self_subset_thickening (half_pos hδ) S
  have hWV : cthickening (δ / 2) S ⊆ thickening δ S :=
    cthickening_subset_thickening' hδ (half_lt_self hδ) _
  have hVU : thickening δ S ⊆ U := (thickening_subset_cthickening _ _).trans hδU
  have hWU : W ⊆ U := (thickening_subset_cthickening _ _).trans (hWV.trans hVU)
  -- Extend the integrals by a cutoff that is one on a neighborhood of the level set.
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening hWV
  let G (i : Fin n) (x : E n) := χ x * F i x
  have hχK : tsupport χ ⊆ cthickening δ S := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening _ _
  have hG (i : Fin n) : ContDiff ℝ ∞ (G i) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul ((_hLI.1 i x hx).contDiffAt (_hU.mem_nhds hx))
    · have hn : x ∉ tsupport χ := fun h ↦ hx (hδU (hχK h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      have hχy : χ y = 0 := notMem_support.mp (fun h ↦ hy (subset_closure h))
      simp [G, hχy]
  have hD (i : Fin n) (x : E n) (hx : x ∈ W) :
      fderiv ℝ (G i) x = fderiv ℝ (F i) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hW.mem_nhds hx] with y hy
    simp [G, (hχ1 y).mp (thickening_subset_cthickening _ _ hy)]
  let X (x : E n) : (Fin n → ℝ) →L[ℝ] E n :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (hamiltonianMap (fderiv ℝ (G i) x))
  have hX : ContDiff ℝ 1 X := by
    apply ContDiff.sum
    intro i _
    exact ((StrongDual.smulRightL ℝ (Fin n → ℝ) (E n)
      (ContinuousLinearMap.proj i)).contDiff.comp
        (hamiltonianMap.contDiff.comp ((hG i).fderiv_right (by simp))))
  have hXB : ∃ C, ∀ x, ‖X x‖ ≤ C := by
    have hc : HasCompactSupport X := by
      refine (_hMc_compact.cthickening (r := δ)).of_isClosed_subset isClosed_closure ?_
      apply isClosed_cthickening.closure_subset_iff.mpr
      intro x hx
      by_contra hn
      apply hx
      have heq (i : Fin n) : G i =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hn] with y hy
        have hz : χ y = 0 := notMem_support.mp
          (fun h ↦ hy (hχK (subset_closure h)))
        simp [G, hz]
      simp [X, fun i ↦ (heq i).fderiv_eq (𝕜 := ℝ)]
    exact hc.exists_bound_of_continuous hX.continuous
  have htan (x : E n) (hx : x ∈ W) (a : Fin n → ℝ) (i : Fin n) :
      fderiv ℝ (F i) x (X x a) = 0 := by
    simp only [X, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      map_sum, map_smul, fun j ↦ hD j x hx]
    apply Finset.sum_eq_zero
    intro j _
    rw [show (fderiv ℝ (F i) x) (hamiltonianMap (fderiv ℝ (F j) x)) =
      poissonBracket (F i) (F j) x from eval_hamiltonianMap _ _,
      _hLI.2.1 i j x (hWU hx), smul_zero]
  let H (a : Fin n → ℝ) (x : E n) := ∑ i, a i • G i x
  have hH (a : Fin n → ℝ) : ContDiff ℝ ∞ (H a) :=
    ContDiff.sum fun i _ ↦ (hG i).const_smul (a i)
  have hHd (a : Fin n → ℝ) (x : E n) :
      fderiv ℝ (H a) x = ∑ i, a i • fderiv ℝ (G i) x := by
    unfold H
    rw [fderiv_fun_sum]
    · exact Finset.sum_congr rfl fun i _ ↦
        fderiv_fun_const_smul ((hG i).differentiable (by simp) x) _
    · intro i _
      change DifferentiableAt ℝ (a i • G i) x
      exact ((hG i).differentiable (by simp) x).const_smul _
  have hV (a : Fin n → ℝ) (x : E n) :
      hamiltonianMap (fderiv ℝ (H a) x) = X x a := by
    simp [hHd, X, map_sum, map_smul, sum_apply]
  have hcomm (x : E n) (hx : x ∈ S) (a b : Fin n → ℝ) :
      fderiv ℝ (fun y ↦ X y a) x (X x b) = fderiv ℝ (fun y ↦ X y b) x (X x a) := by
    simp_rw [← hV]
    apply hamiltonian_commutes (hH a).contDiffAt (hH b).contDiffAt
    filter_upwards [hW.mem_nhds (hSW hx)] with y hy
    change poissonBracket (H a) (H b) y = 0
    unfold poissonBracket
    rw [← eval_hamiltonianMap, hV, hHd]
    simp [sum_apply, fun i ↦ hD i y hy, htan y hy]
  have hF (i : Fin n) : DifferentiableOn ℝ (F i) W :=
    ((_hLI.1 i).differentiableOn (by simp)).mono hWU
  obtain ⟨act, h0, hadd, hsmooth, hderiv⟩ := integrable_action X hX hXB hcomm
    (fun a f hf hzero ↦ curve_preserves_level hW hSW _hMc_compact.isClosed hF
      (fun x hx i ↦ htan x hx a i) hf hzero)
  have : CompactSpace S := isCompact_iff_compactSpace.mp _hMc_compact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp _hMc_connected
  have hchart (x : S) :=
    level_orbit_chart (act · x) (h0 x) (hsmooth x) (X x) (by
      apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      have hlin : (∑ i, a i • fderiv ℝ (F i) x) = 0 := by
        apply hamiltonianMap_injective
        simpa [hHd, fun i ↦ hD i x (hSW x.property), map_sum, map_smul] using
          (hV a x).trans ha
      exact funext (Fintype.linearIndependent_iff.mp (_hLI.2.2 x (_hMc_sub x.property)) a hlin))
    (hderiv x) (fun i ↦ ((_hLI.1 i x (_hMc_sub x.property)).contDiffAt
      (_hU.mem_nhds (_hMc_sub x.property))).of_le (by simp))
    (_hLI.2.2 x (_hMc_sub x.property)) (fun a i ↦ htan x (hSW x.property) a i)
  exact torus_of_orbits act h0 hadd (fun x ↦ (hsmooth x).continuous.subtype_mk _)
    (fun x ↦ (hchart x).1) (fun x ↦ (hchart x).2)

end LiouvilleArnold
end Geometry

end MathlibExt.Geometry.LiouvilleArnoldWanted
