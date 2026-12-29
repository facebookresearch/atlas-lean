/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Scene
import MathlibExt.GroupTheory.FreeGroupHyperbolic
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.GroupGrowthGenerators
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! # Initial point in the free tree action -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

private theorem avoid {G : Type} [Group G] [Group.ResiduallyFinite G] (S : Set G)
    (hs : S.Finite) : ∃ N : Subgroup G, N.FiniteIndex ∧ N.Normal ∧ ∀ g ∈ N, g ∈ S → g = 1 := by
  classical
  let T := {g : G | g ∈ S ∧ g ≠ 1}
  have ht : T.Finite := hs.subset fun _ h => h.1
  let _ : Finite T := ht
  choose H hh using fun g : T => Group.exists_finiteIndexNormalSubgroup_notMem g.val g.property.2
  let N := fun g : T => (H g).toSubgroup
  refine ⟨⨅ i, N i, Subgroup.finiteIndex_iInf (fun i => by unfold N; infer_instance),
    Subgroup.normal_iInf_normal (fun i => by unfold N; infer_instance), ?_⟩
  intro g hg hS
  by_contra hn
  exact hh ⟨g, hS, hn⟩ (Subgroup.mem_iInf.mp hg ⟨g, hS, hn⟩)

section Word

variable {G ι : Type} [Group G] (P : Group.Generators G ι)

private theorem word_cuts [MetricSpace G]
    (hd : ∀ x y : G, dist x y = P.wordLength (x⁻¹ * y)) : VertexMetric G := by
  refine ⟨fun x y => ⟨_, hd x y⟩, fun x y n hn => ?_⟩
  obtain ⟨w, hw, he⟩ := P.exists_isGeodesic (x⁻¹ * y)
  have hdist : dist x y = w.length := by rw [hd, ← he, hw.eq]
  rw [hdist] at hn
  have hle : n ≤ w.length := by exact_mod_cast hn
  let z := x * P.wordProd (w.take n)
  have hx : dist x z ≤ n := by
    rw [hd, show x⁻¹ * z = P.wordProd (w.take n) from inv_mul_cancel_left _ _]
    exact_mod_cast (P.wordLength_wordProd_le _).trans (List.length_take_le n w)
  have hy : dist z y ≤ (w.length : ℝ) - n := by
    have e : z * P.wordProd (w.drop n) = y := by
      unfold z
      rw [mul_assoc, ← P.wordProd_append, List.take_append_drop, he, mul_inv_cancel_left]
    rw [hd, ← e, inv_mul_cancel_left, ← Nat.cast_sub hle]
    have h₀ := P.wordLength_wordProd_le (w.drop n)
    rw [List.length_drop] at h₀
    exact_mod_cast h₀
  exact ⟨z, by linarith [dist_triangle x z y], by linarith [dist_triangle x z y]⟩

private theorem word_balls [Finite ι] [MetricSpace G]
    (hd : ∀ x y : G, dist x y = P.wordLength (x⁻¹ * y)) (x : G) (r : ℝ) :
    {y : G | dist x y ≤ r}.Finite := by
  have H : {g : G | P.wordLength g ≤ ⌈r⌉₊}.Finite :=
    Set.finite_coe_iff.mp (P.finite_wordLength_le _)
  apply (H.image (fun a => x * a)).subset
  intro y hy
  change dist x y ≤ r at hy
  rw [hd] at hy
  exact ⟨x⁻¹ * y, by exact_mod_cast hy.trans (Nat.le_ceil r), mul_inv_cancel_left _ _⟩

end Word

private abbrev F := FreeGroup (Fin 2)

private theorem independent (N : Subgroup F) [N.Normal] [N.FiniteIndex] :
    ∃ x y : N, ¬ Commute x y := by
  let x : F := FreeGroup.of 0
  let y : F := FreeGroup.of 1
  have hx : x ≠ 1 := FreeGroup.of_ne_one _
  have hy : y ≠ 1 := FreeGroup.of_ne_one _
  have hn : N.index ≠ 0 := Subgroup.index_pos.ne'
  have h₁ : x ^ N.index ≠ 1 := fun e => hx ((pow_eq_one_iff_left hn).mp e)
  have h₂ : y ^ N.index ≠ 1 := fun e => hy ((pow_eq_one_iff_left hn).mp e)
  refine ⟨⟨_, N.pow_index_mem x⟩, ⟨_, N.pow_index_mem y⟩, fun he => ?_⟩
  have H : Commute (x ^ N.index) (y ^ N.index) := he.map N.subtype
  have H' := IsFreeGroup.commute_trans ((Commute.refl x).pow_right _) H h₁
  have H'' := IsFreeGroup.commute_trans H' ((Commute.refl y).pow_left _) h₂
  exact zero_ne_one (FreeGroup.eq_of_commute_of_of H'')

private theorem start_of_tree (k : Scale) (M : MetricSpace F) :
    let _ := M
    ∀ [IsIsometricSMul F F], VertexMetric F → IsDeltaHyperbolic F 0 →
      (∀ x : F, ∀ r, {y : F | dist x y ≤ r}.Finite) → ∃ s : Scene, Start k s := by
  intro _ _ v hyp fin
  let R := max (cutoff k.δ k.A) (101 * k.δ)
  obtain ⟨N, hfi, hn, hav⟩ := avoid _ (fin 1 R)
  have hmin (a : N) (ha : a ≠ 1) (x : F) : R < mv a x := by
    by_contra! H
    have hmem : x⁻¹ * (a : F) * x ∈ N := by
      simpa using Subgroup.Normal.conj_mem (H := N) (a : F) a.property x⁻¹
    have he := hav _ hmem (by
      change dist 1 (x⁻¹ * (a : F) * x) ≤ R
      rw [mul_assoc, ← dist_mul_left x, mul_one, mul_inv_cancel_left]
      exact H)
    apply ha
    apply Subtype.ext
    simpa [mul_assoc] using congrArg (fun z => x * (z * x⁻¹)) he
  have hproper : ProperOrbit N F := by
    intro x r
    have hi : Function.Injective (fun a : N => a • x) := by
      intro a b e
      exact Subtype.ext (mul_right_cancel (show (a : F) * x = (b : F) * x from e))
    exact (fin x r).preimage hi.injOn
  have triv (u : N) (hu : u ≠ 1) (hf : IsOfFinOrder u) : False := by
    obtain ⟨i, hi, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact hu (Subtype.ext ((pow_eq_one_iff_left hi.ne').mp
      (show (u : F) ^ i = 1 from congrArg Subtype.val he)))
  have pk : PrimeKernel N := ⟨fun u h hf => (triv u h hf).elim,
    fun u _ h hf => (triv u h hf).elim⟩
  obtain ⟨a, b, hnc⟩ := independent N
  let _ : IsIsometricSMul N F := ⟨fun g => isometry_mul_left (g : F)⟩
  let s : Scene := {
    G := N, X := F, o := 1, a := a, b := b, nc := hnc
    vertex := v, balls := fin, proper := hproper, prime := pk }
  have h₁ := le_max_left (cutoff k.δ k.A) (101 * k.δ)
  have h₂ := le_max_right (cutoff k.δ k.A) (101 * k.δ)
  have hdr : Drift N F k.δ k.m := by
    intro g hg
    obtain ⟨z, hz⟩ := min_vertex v (g ^ k.m)
    have hne : g ^ k.m ≠ 1 := fun e => hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, k.hm, e⟩)
    rw [← hz]
    exact lt_of_le_of_lt (by unfold R; linarith [k.hd]) (hmin _ hne _)
  have hshort : ShortMovers N F k.A (100 * k.δ) := by
    intro g h x y _ hx _ _ _
    by_cases hg : g = 1
    · rw [hg]; exact Commute.one_left _
    · exact False.elim ((not_le.mpr (hmin g hg x)) (hx.trans (by unfold R; linarith [k.hd])))
  refine ⟨s, ⟨hyp.mono (by linarith [k.hd]), hdr, hshort⟩, ?_⟩
  intro e x E hE
  have hne : e.x ≠ 1 := by
    intro he; apply e.nc; rw [he]; exact Commute.one_left _
  exact le_trans h₁ ((hmin _ hne x).le.trans hE.left)

/-- Every scale admits a starting scene. -/
public theorem exists_start (k : Scale) : ∃ s : Scene, Start k s := by
  let P : Group.Generators F (Fin 2) := ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩
  let _ := P.normedGroup
  have hd (x y : F) : dist x y = P.wordLength (x⁻¹ * y) := by rw [dist_eq_norm_inv_mul]; rfl
  let _ : IsIsometricSMul F F := ⟨fun g => isometry_iff_dist_eq.mpr (by
    intro x y
    change dist (g * x) (g * y) = _
    rw [hd, hd, mul_inv_rev, mul_assoc, inv_mul_cancel_left])⟩
  exact start_of_tree k (inferInstance : MetricSpace F) (word_cuts P hd)
    (MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero (Fin 2))
    (word_balls P hd)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
