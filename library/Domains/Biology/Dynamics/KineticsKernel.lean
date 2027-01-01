/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.DeficiencyOneTheorem
public import Mathlib.LinearAlgebra.Basis.Defs
import Domains.Biology.Dynamics.DeficiencyZero.Integration
import MathlibExt.Dynamics.PolynomialNetworks.DeficiencyZero

/-!
# Weak reversibility and the kinetics kernel

For a finite set of reactions with positive rates, weak reversibility is equivalent to the
existence of a basis of the kinetics kernel with one vector per linkage class, positive on
that class and zero off it. We also define linear conjugacy of flows and compare deficiencies
at fixed complex count and stoichiometric dimension.
-/

open Finset SimpleGraph
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted (lap pos_of_lap_eq_zero)

namespace MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

variable {S ρ : Type*}

/-- Two evolution maps `Φ` and `Ψ`, taking an initial state and a real time to a state,
are linearly conjugate if some linear map bijective on the strictly positive orthant
intertwines them for every positive initial state and every time. The identity map gives
dynamical equivalence.

Source: ATLAS, *Minimal-deficiency weakly reversible linearly conjugate networks*, Definitions,
credited there to Johnston, Siegel and Szederkényi (not read; unverified). -/
public inductive LinearlyConjugateFlows (Φ Ψ : (S → ℝ) → ℝ → S → ℝ) : Prop where
  | intro (h : (S → ℝ) →ₗ[ℝ] (S → ℝ))
      (bij : Set.BijOn h {x | ∀ i, 0 < x i} {x | ∀ i, 0 < x i})
      (comm : ∀ x, (∀ i, 0 < x i) → ∀ t, h (Φ x t) = Ψ (h x) t)

variable (N : ReactionNetwork S ρ)

/-- For two networks with the same finite number of complexes and the same stoichiometric
dimension, the first has no larger deficiency exactly when it has at least as many linkage
classes.

Source: ATLAS, *Minimal-deficiency weakly reversible linearly conjugate networks*, mixed-integer
linear program, comparison of objectives, credited there to Johnston, Siegel and Szederkényi
(not read; unverified). -/
public theorem deficiency_le_iff_numLinkageClasses_ge {ρ' : Type*} (N' : ReactionNetwork S ρ')
    [Finite N.complexes] [Finite N'.complexes] (hm : Nat.card N.complexes = Nat.card N'.complexes)
    (hs : Module.finrank ℝ N.stoichiometricSubspace = Module.finrank ℝ N'.stoichiometricSubspace) :
    N.deficiency ≤ N'.deficiency ↔ N'.numLinkageClasses ≤ N.numLinkageClasses := by
  rw [deficiency, deficiency, hm, hs]
  omega

variable [Fintype ρ]

open Classical in
/-- The column kinetics operator on the complexes of a network with finitely many reactions.
Each reaction from `s` to `t` contributes `k r * x s` times the difference `e_t - e_s` of
unit vectors. Parallel reactions contribute separately and self-reactions contribute zero. -/
public noncomputable def kineticsMap (k : ρ → ℝ) : (N.complexes → ℝ) →ₗ[ℝ] (N.complexes → ℝ) where
  toFun := lap (fun r => ⟨N.src r, src_mem_complexes r⟩)
    (fun r => ⟨N.prod r, prod_mem_complexes r⟩) k
  map_add' x y := by
    funext c
    simp [lap, mul_add, add_mul, sum_add_distrib]
  map_smul' a x := by
    funext c
    simp only [lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun r _ => by ring

open Classical in
/-- The kinetics operator at a complex is the incoming weighted sum minus the outgoing
weighted sum, with each reaction weighted by its rate times the source coordinate. -/
public theorem kineticsMap_apply (k : ρ → ℝ) (x : N.complexes → ℝ) (c : N.complexes) :
    N.kineticsMap k x c = ∑ r, k r * x ⟨N.src r, src_mem_complexes r⟩ *
      ((if N.prod r = c.val then 1 else 0) - (if N.src r = c.val then 1 else 0)) := by
  simp [kineticsMap, lap, Subtype.ext_iff]

variable {N} {k : ρ → ℝ}

-- Regard each complex as a separate species, with a unit vector as its new composition.
-- The lifted network has deficiency zero regardless of the original deficiency.
private theorem kinetics_pos_iff (hk : ∀ r, 0 < k r) :
    N.IsWeaklyReversible ↔ ∃ p : LinearMap.ker (N.kineticsMap k), ∀ c, 0 < p.val c := by
  classical
  let := Fintype.ofFinite N.complexes
  let e (y : S → ℕ) (c : N.complexes) : ℕ := if y = c.val then 1 else 0
  let M : ReactionNetwork N.complexes ρ := ⟨e ∘ N.src, e ∘ N.prod⟩
  let s (r : ρ) : N.complexes := ⟨N.src r, src_mem_complexes r⟩
  let t (r : ρ) : N.complexes := ⟨N.prod r, prod_mem_complexes r⟩
  have he (c d : N.complexes) : e c.val d = if c = d then 1 else 0 := by
    simp [e, Subtype.ext_iff]
  have hs (r : ρ) : M.src r = e (s r).val := rfl
  have ht (r : ρ) : M.prod r = e (t r).val := rfl
  have hδ : M.deficiency = 0 := by
    refine M.deficiency_eq_zero_iff.mpr fun a ha η => ?_
    have h := congrArg (fun z : N.complexes → ℝ => ∑ c, z c * η (e c.val)) ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero, Finset.sum_mul] at h
    rw [sum_comm] at h
    rw [← h]
    refine sum_congr rfl fun r _ => ?_
    simp [hs, ht, he, mul_sub, sub_mul, sum_sub_distrib]
  have hfield (x : N.complexes → ℝ) : M.massActionField k x = N.kineticsMap k x := by
    funext c
    change (∑ r, k r * (∏ d, x d ^ M.src r d) * ((M.prod r c : ℝ) - M.src r c)) =
      lap s t k x c
    simp [ht, hs, he, lap]
  constructor
  · intro hwr
    have hM : M.IsWeaklyReversible := by
      intro r
      apply Relation.ReflTransGen.lift (r := N.Reacts) (p := M.Reacts) e _ _ _ (hwr r)
      rintro _ _ ⟨q, rfl, rfl⟩
      exact reacts_src_prod q
    obtain ⟨p, ⟨hp, _, heq⟩, _⟩ := M.existsUnique_equilibrium hδ hM hk
      (x₀ := fun _ => 1) (fun _ => one_pos)
    exact ⟨⟨p, LinearMap.mem_ker.mpr ((hfield p).symm.trans heq)⟩, hp⟩
  · rintro ⟨p, hp⟩
    have hM : M.IsWeaklyReversible := by
      by_contra h
      exact M.not_exists_positive_equilibrium hδ h hk
        ⟨p.val, hp, (hfield _).trans (LinearMap.mem_ker.mp p.property)⟩
    -- Project the return paths back to the original complexes.
    let Y (z : N.complexes → ℕ) (i : S) := ∑ c, z c * c.val i
    have hY (c : N.complexes) : Y (e c.val) = c.val := by
      funext i
      simp [Y, he]
    have hstep : ∀ a b, M.Reacts a b → N.Reacts (Y a) (Y b) := by
      rintro _ _ ⟨r, rfl, rfl⟩
      rw [hs, ht, hY, hY]
      exact reacts_src_prod r
    intro r
    have h := Relation.ReflTransGen.lift (p := N.Reacts) Y hstep _ _ (hM r)
    change Relation.ReflTransGen N.Reacts (Y (M.prod r)) (Y (M.src r)) at h
    rw [hs, ht, hY, hY] at h
    exact h

-- A zero of a kernel vector propagates backwards, by applying positivity propagation
-- to the vector and to its negative.
private theorem kinetics_zero_src (hk : ∀ r, 0 < k r) (r : ρ)
    (z : LinearMap.ker (N.kineticsMap k))
    (hz : z.val ⟨N.prod r, prod_mem_complexes r⟩ = 0) :
    z.val ⟨N.src r, src_mem_complexes r⟩ = 0 := by
  classical
  have nonpos (v : LinearMap.ker (N.kineticsMap k))
      (hv : v.val ⟨N.prod r, prod_mem_complexes r⟩ = 0) :
      v.val ⟨N.src r, src_mem_complexes r⟩ ≤ 0 := by
    exact le_of_not_gt fun h => (pos_of_lap_eq_zero
      (s := fun q => (⟨N.src q, src_mem_complexes q⟩ : N.complexes))
      (t := fun q => ⟨N.prod q, prod_mem_complexes q⟩) (w := v.val) hk
      (LinearMap.mem_ker.mp v.property) r h).ne' hv
  exact le_antisymm (nonpos z hz) (neg_nonpos.mp (nonpos (-z) (by simpa using hz)))

-- On a linkage class, subtract the multiple of p which vanishes at the destination.
private theorem kineticsRatio_constant (hk : ∀ r, 0 < k r) (hwr : N.IsWeaklyReversible)
    (p : LinearMap.ker (N.kineticsMap k)) (hp : ∀ c, 0 < p.val c)
    (x : LinearMap.ker (N.kineticsMap k)) {c d : N.complexes} (h : N.linkageGraph.Reachable c d) :
    x.val c / p.val c = x.val d / p.val d := by
  let z := x - (x.val d / p.val d) • p
  have hd : z.val d = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp d).ne').symm
  have hc : z.val c = 0 := N.prop_of_reaches
    (p := fun y => ∀ hy : y ∈ N.complexes, z.val ⟨y, hy⟩ = 0)
    (isWeaklyReversible_iff_reachable.mp hwr c d h)
    (fun r hr _ => kinetics_zero_src hk r z (hr (prod_mem_complexes r))) (fun _ => hd) c.property
  exact (div_eq_iff (hp c).ne').mpr (sub_eq_zero.mp hc)

-- Each summand of the Laplacian uses two vertices of the same class.
private theorem kinetics_scale (p : LinearMap.ker (N.kineticsMap k))
    (f : N.linkageGraph.ConnectedComponent → ℝ) :
    (fun c => f (N.linkageGraph.connectedComponentMk c) * p.val c) ∈
      LinearMap.ker (N.kineticsMap k) := by
  classical
  let s (r : ρ) : N.complexes := ⟨N.src r, src_mem_complexes r⟩
  let t (r : ρ) : N.complexes := ⟨N.prod r, prod_mem_complexes r⟩
  let C := N.linkageGraph.connectedComponentMk
  apply LinearMap.mem_ker.mpr
  funext c
  change lap s t k (fun d => f (C d) * p.val d) c = 0
  calc
    _ = f (C c) * lap s t k p.val c := by
      rw [lap, lap, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : C (s r) = C c
      · rw [h]
        ring
      · have hs : s r ≠ c := fun e => h (congrArg C e)
        have ht : t r ≠ c := fun e => h ((ConnectedComponent.sound
          (src_reachable_prod r)).trans (congrArg C e))
        simp [hs, ht]
    _ = 0 := by rw [show lap s t k p.val = 0 from p.property]; simp

/-- **Kernel characterization of weak reversibility.** For a network with finitely many
reactions of strictly positive rates, every reaction has a directed return path if and only if
its kinetics operator has a real kernel basis indexed by the connected components of the
undirected reaction graph. Each basis vector is strictly positive on its own component and
zero elsewhere. The empty network has the empty basis.

Source: ATLAS, *Minimal-deficiency weakly reversible linearly conjugate networks*, kernel
characterization, credited there to Johnston, Siegel and Szederkényi (not read; unverified). -/
public theorem isWeaklyReversible_iff_exists_kineticsBasis (hk : ∀ r, 0 < k r) :
    N.IsWeaklyReversible ↔
      ∃ b : Module.Basis N.linkageGraph.ConnectedComponent ℝ (LinearMap.ker (N.kineticsMap k)),
        ∀ C c, (c ∈ C.supp → 0 < (b C).val c) ∧ (c ∉ C.supp → (b C).val c = 0) := by
  classical
  constructor
  · intro hwr
    obtain ⟨p, hp⟩ := (kinetics_pos_iff hk).mp hwr
    let L : (N.linkageGraph.ConnectedComponent → ℝ) →ₗ[ℝ] LinearMap.ker (N.kineticsMap k) :=
      { toFun := fun f => ⟨_, kinetics_scale p f⟩
        map_add' := fun f g => Subtype.ext (funext fun c => add_mul _ _ _)
        map_smul' := fun a f => Subtype.ext (funext fun c => mul_assoc _ _ _) }
    have hinj : Function.Injective L := by
      intro f g h
      funext C
      induction C using ConnectedComponent.ind with
      | h c => exact mul_right_cancel₀ (hp c).ne' (congrArg (fun v => v.val c) h)
    have hsurj : Function.Surjective L := by
      intro x
      let f := ConnectedComponent.lift (G := N.linkageGraph) (fun c => x.val c / p.val c)
        (fun _ _ w _ => kineticsRatio_constant hk hwr p hp x ⟨w⟩)
      exact ⟨f, Subtype.ext (funext fun c => div_mul_cancel₀ _ (hp c).ne')⟩
    let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
    refine ⟨Module.Basis.ofEquivFun E.symm, fun C c => ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    let v : N.linkageGraph.ConnectedComponent → ℝ := Pi.single C 1
    change (c ∈ C.supp → 0 < v (N.linkageGraph.connectedComponentMk c) * p.val c) ∧
      (c ∉ C.supp → v (N.linkageGraph.connectedComponentMk c) * p.val c = 0)
    simp only [ConnectedComponent.mem_supp_iff, v, Pi.single_apply]
    constructor <;> intro h <;> simp [h, hp]
  · rintro ⟨b, hb⟩
    let := Fintype.ofFinite N.linkageGraph.ConnectedComponent
    refine (kinetics_pos_iff hk).mpr ⟨∑ C, b C, fun c => ?_⟩
    rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_eq_single
      (N.linkageGraph.connectedComponentMk c) (fun C h => (hb C c).2 fun hc => h hc.symm)]
    exact (hb _ c).1 rfl

end MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
