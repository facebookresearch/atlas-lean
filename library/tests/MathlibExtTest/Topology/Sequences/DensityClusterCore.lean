/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.DensityClusterCore
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.NormNum

/-! # Order of extremal limits and examples of simultaneous density-one thinning -/

open Filter Set Topology

namespace DensityClusterCoreTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.3, Exercise 2.3.6, p. 81, https://www.jirka.org/ra/.
-- Each comparison only needs a lower bound on x and an upper bound on y.
example (x y : ℕ → ℝ) (hx : BddBelow (range x)) (hy : BddAbove (range y)) (h : ∀ n, x n ≤ y n) :
    limsup x atTop ≤ limsup y atTop ∧ liminf x atTop ≤ liminf y atTop :=
  ⟨limsup_le_limsup (.of_forall h) hx.isBoundedUnder_of_range.isCoboundedUnder_le
    hy.isBoundedUnder_of_range,
    liminf_le_liminf (.of_forall h) hx.isBoundedUnder_of_range
      hy.isBoundedUnder_of_range.isCoboundedUnder_ge⟩

-- The diagonal cover cannot in general contain every member literally: singletons
-- have density zero but their union is all of ℕ.
example : (∃ E : Set ℕ, E.HasDensity 0 ∧ ∀ k : ℕ, ({k} \ E).Finite) ∧
    ¬ ∃ E : Set ℕ, E.HasDensity 0 ∧ ∀ k : ℕ, {k} ⊆ E := by
  refine ⟨exists_hasDensity_zero_almost_superset _ (fun k ↦ Nat.hasDensity_zero_of_finite
    (finite_singleton k)),?_⟩
  rintro ⟨E,hE,hh⟩; have he : E = univ := eq_univ_of_forall fun k ↦ hh k (mem_singleton k)
  rw [he] at hE
  exact zero_ne_one (tendsto_nhds_unique hE HasDensity.univ_nat_hasDensity_one)

-- Countability really matters: every candidate A fails on some infinite null subset of A.
example : ¬ ∃ A : Set ℕ, A.HasDensity 1 ∧ ∀ S : Set ℕ, (A ∩ S).Infinite ↔ ¬ S.HasDensity 0 := by
  rintro ⟨A,hA,H⟩
  have hinf := Nat.infinite_of_hasDensity_pos hA one_ne_zero
  obtain ⟨S,hs,hi,hn⟩ := hinf.exists_infinite_subset_hasDensity_zero
  exact (H S).mp (by rw [inter_eq_right.mpr hs]; exact hi) hn

-- Both directions of the countable-hit test: even times survive infinitely often,
-- while within the kept indices the visits to a chosen null set become finite.
example {S : Set ℕ} (hs : S.HasDensity 0) : ∃ A : Set ℕ, A.HasDensity 1 ∧
    (A ∩ {n : ℕ | Even n}).Infinite ∧ (A ∩ S).Finite := by
  let B := {n : ℕ | Even n}
  have hp : ¬ B.HasDensity 0 := fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (tendsto_nhds_unique Nat.hasDensity_even h)
  obtain ⟨A,hA,H⟩ := exists_hasDensity_one_realizing_hits ({B,S} : Set (Set ℕ)) (by simp)
  refine ⟨A,hA,(H B (by simp)).mpr hp,?_⟩; by_contra! hi
  exact (H S (by simp)).mp hi hs

private noncomputable def flag (S : Set ℕ) (n : ℕ) : ℕ := by classical exact if n ∈ S then 1 else 0

private lemma pre_one (S : Set ℕ) : flag S ⁻¹' {1} = S := by
  classical ext n; by_cases hn : n ∈ S <;> simp [flag,hn]

-- A sparse binary spike produces a genuine cluster point at one. A density-one
-- restriction chosen by the theorem removes it without altering statistical cluster points.
example : ∃ (u : ℕ → ℕ) (A : Set ℕ), A.HasDensity 1 ∧ MapClusterPt 1 atTop u ∧
    1 ∉ statisticalClusterSet u ∧ ¬ MapClusterPt 1 (atTop ⊓ 𝓟 A) u := by
  have hu : (univ : Set ℕ).Infinite := infinite_univ
  obtain ⟨S,_,hi,hn⟩ := hu.exists_infinite_subset_hasDensity_zero
  obtain ⟨A,hA,h⟩ := exists_hasDensity_one_cluster_core (fun _ ↦ flag S)
  have H : 1 ∉ statisticalClusterSet (flag S) := by
    intro hh; apply hh {1} ((isOpen_discrete _).mem_nhds (mem_singleton _))
    rw [pre_one]; exact hn
  refine ⟨flag S,A,hA,?_,H,?_⟩
  · apply mapClusterPt_iff_frequently.mpr; intro V hV
    apply Nat.frequently_atTop_iff_infinite.mpr; apply hi.mono; intro n hN
    simpa [flag,hN] using mem_of_mem_nhds hV
  · intro hc; apply H; rw [← (h 0).1]; exact hc

-- A single choice tests an arbitrary countable family of flags. It does not turn a
-- non-null exception set into a sequence converging to zero.
example (S : ℕ → Set ℕ) : ∃ A : Set ℕ, A.HasDensity 1 ∧ ∀ j,
    Tendsto (flag (S j)) (atTop ⊓ 𝓟 A) (𝓝 0) ↔ (S j).HasDensity 0 := by
  obtain ⟨A,hA,h⟩ := exists_hasDensity_one_cluster_core (fun j ↦ flag (S j))
  refine ⟨A,hA,fun j ↦ ?_⟩; rw [(h j).2]; constructor
  · intro hz
    have hh := hz {0} ((isOpen_discrete _).mem_nhds (mem_singleton _))
    have he : (flag (S j) ⁻¹' {0})ᶜ = S j := by
      classical ext n; by_cases hn : n ∈ S j <;> simp [flag,hn]
    rwa [he] at hh
  intro hS V hV; have hz := mem_of_mem_nhds hV; by_cases h1 : 1 ∈ V
  · have he : (flag (S j) ⁻¹' V)ᶜ = ∅ := by
      classical ext n; by_cases hn : n ∈ S j <;> simp [flag,hn,h1,hz]
    rw [he]; exact HasDensity.empty _
  · have he : (flag (S j) ⁻¹' V)ᶜ = S j := by
      classical ext n; by_cases hn : n ∈ S j <;> simp [flag,hn,h1,hz]
    rw [he]; exact hS

-- Compactness is not implicit: the discrete sequence 0,1,2,… has empty least cluster set.
example : IsLeast {K : Set ℕ | ∃ A : Set ℕ, A.HasDensity 1 ∧
    K = {x | MapClusterPt x (atTop ⊓ 𝓟 A) (id : ℕ → ℕ)}} ∅ := by
  have he : statisticalClusterSet (id : ℕ → ℕ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro n h
    exact h {n} ((isOpen_discrete _).mem_nhds (mem_singleton n))
      (Nat.hasDensity_zero_of_finite (finite_singleton n))
  exact he ▸ isLeast_density_one_cluster_set (id : ℕ → ℕ)

-- A positive-frequency spike cannot be removed. The least-cluster-set inequality applies to
-- every density-one restriction, not just the particular set chosen in the existence theorem.
example (A : Set ℕ) (hA : A.HasDensity 1) :
    MapClusterPt 1 (atTop ⊓ 𝓟 A) (flag {n : ℕ | Even n}) := by
  let E := {n : ℕ | Even n}
  have hstat : 1 ∈ statisticalClusterSet (flag E) := by
    intro V hV hz; have h1 := mem_of_mem_nhds hV; by_cases h0 : 0 ∈ V
    · have he : flag E ⁻¹' V = univ := by
        classical ext n; by_cases hn : n ∈ E <;> simp [flag,hn,h0,h1]
      rw [he] at hz; exact zero_ne_one (tendsto_nhds_unique hz HasDensity.univ_nat_hasDensity_one)
    · have he : flag E ⁻¹' V = E := by
        classical ext n; by_cases hn : n ∈ E <;> simp [flag,hn,h0,h1]
      rw [he] at hz; have h := tendsto_nhds_unique Nat.hasDensity_even hz; norm_num at h
  exact (isLeast_density_one_cluster_set (flag E)).2 ⟨A,hA,rfl⟩ hstat

end DensityClusterCoreTest
