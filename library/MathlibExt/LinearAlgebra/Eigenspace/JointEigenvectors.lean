/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Joint eigenvectors with distinct eigenvalue systems

* `MetaMathlibExt.JointEigenvectors.exists_eq_of_sum`: a nonzero joint eigenvector of a family of
  linear maps that is a combination of joint eigenvectors has the eigenvalue system of one of them.
* `MetaMathlibExt.JointEigenvectors.eq_zero_of_sum_eq_zero`: joint eigenvectors with pairwise
  distinct eigenvalue systems are linearly independent.
-/

@[expose] public section
namespace MetaMathlibExt.JointEigenvectors

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]

-- Joint eigenvectors with pairwise distinct eigenvalue systems are linearly independent: if
-- `∑_{μ ∈ M} w μ = 0` with `T p (w μ) = μ p • w μ` for all `p`, then every `w μ` is `0`.
theorem eq_zero_of_sum_eq_zero (T : P → V →ₗ[K] V) (M : Finset (P → K)) (w : (P → K) → V)
    (hw : ∀ μ ∈ M, ∀ p, T p (w μ) = μ p • w μ) (hsum : ∑ μ ∈ M, w μ = 0) :
    ∀ μ ∈ M, w μ = 0 := by
  classical
  induction M using Finset.induction_on generalizing w with
  | empty => simp
  | @insert μ₀ M hμ₀ ih =>
    rw [Finset.sum_insert hμ₀] at hsum
    -- every `w μ`, `μ ∈ M`, vanishes
    have hM : ∀ μ₁ ∈ M, w μ₁ = 0 := by
      intro μ₁ hμ₁
      have hne : μ₁ ≠ μ₀ := fun h => hμ₀ (h ▸ hμ₁)
      obtain ⟨p, hp⟩ : ∃ p, μ₁ p ≠ μ₀ p := by
        by_contra h
        push Not at h
        exact hne (funext h)
      have h := congrArg (fun v => T p v - μ₀ p • v) hsum
      simp only [map_add, map_sum, map_zero, smul_zero, sub_zero, smul_add, Finset.smul_sum,
        hw μ₀ (Finset.mem_insert_self _ _) p] at h
      rw [Finset.sum_congr rfl fun μ hμ => hw μ (Finset.mem_insert_of_mem hμ) p] at h
      have h' : ∑ μ ∈ M, (μ p - μ₀ p) • w μ = 0 := by
        rw [← h]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have := ih (fun μ => (μ p - μ₀ p) • w μ)
        (fun μ hμ q => by rw [map_smul, hw μ (Finset.mem_insert_of_mem hμ) q, smul_comm]) h'
        μ₁ hμ₁
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hp)
    intro μ hμ
    rcases Finset.mem_insert.1 hμ with rfl | hμ
    · rwa [Finset.sum_eq_zero hM, add_zero] at hsum
    · exact hM μ hμ

/-- **Eigenvectors of a family of operators with distinct eigenvalue systems.** Let `T p`, `p ∈ P`,
be linear maps of a vector space `V`, let `v i`, `i ∈ s`, be joint eigenvectors with eigenvalue
systems `λ i : P → K`, and let `w = ∑_{i ∈ s} x i • v i` be a nonzero joint eigenvector with
eigenvalue system `a`. Then `a = λ i` for some `i ∈ s` with `x i ≠ 0`.

This is the linear independence of eigenvectors with distinct systems of eigenvalues, used by
Deligne–Serre (§1.9, and the opening of §8) to read off the eigenvalues of an Eisenstein series
from a basis of eigenvectors.

Source: standard linear algebra; see W. Stein, *Modular Forms, a Computational Approach*, Graduate
Studies in Mathematics 79, AMS (2007), §5.3, for its use with Eisenstein series. -/
theorem exists_eq_of_sum (T : P → V →ₗ[K] V) {ι : Type*} (s : Finset ι) (v : ι → V)
    (lam : ι → P → K) (hv : ∀ i ∈ s, ∀ p, T p (v i) = lam i p • v i) (x : ι → K) (a : P → K)
    (ha : ∀ p, T p (∑ i ∈ s, x i • v i) = a p • ∑ i ∈ s, x i • v i)
    (hne : ∑ i ∈ s, x i • v i ≠ 0) : ∃ i ∈ s, x i ≠ 0 ∧ lam i = a := by
  classical
  set w := ∑ i ∈ s, x i • v i
  set M : Finset (P → K) := insert a (s.image lam)
  -- the part of `w` with eigenvalue system `μ`
  set part : (P → K) → V := fun μ => ∑ i ∈ s.filter (fun i => lam i = μ), x i • v i
  have hpart : ∀ μ p, T p (part μ) = μ p • part μ := fun μ p => by
    simp only [part, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [hv i hi.1 p, hi.2, smul_comm]
  have hsumpart : ∑ μ ∈ M, part μ = w := by
    simp only [part]
    rw [Finset.sum_fiberwise_of_maps_to (g := lam) (fun i hi =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem lam hi))]
  set w' : (P → K) → V := fun μ => if μ = a then part μ - w else part μ
  have hw' : ∀ μ ∈ M, ∀ p, T p (w' μ) = μ p • w' μ := fun μ _ p => by
    simp only [w']
    split_ifs with h
    · subst h; rw [map_sub, hpart, ha, smul_sub]
    · exact hpart μ p
  have hsum' : ∑ μ ∈ M, w' μ = 0 := by
    have : ∑ μ ∈ M, w' μ = ∑ μ ∈ M, part μ - w := by
      simp only [w']
      rw [Finset.sum_ite, Finset.filter_eq' M a,
        ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_insert_self _ _)),
        Finset.sum_singleton]
      rw [← Finset.sum_filter_add_sum_filter_not M (fun μ => μ = a), Finset.filter_eq' M a,
        ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_insert_self _ _)), Finset.sum_singleton]
      abel
    rw [this, hsumpart, sub_self]
  have h0 := eq_zero_of_sum_eq_zero T M w' hw' hsum' a (Finset.mem_insert_self _ _)
  simp only [w', ↓reduceIte, sub_eq_zero] at h0
  by_contra hcon
  push Not at hcon
  apply hne
  rw [← h0]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_filter] at hi
  by_cases hx : x i = 0
  · rw [hx, zero_smul]
  · exact absurd hi.2 (hcon i hi.1 hx)

end MetaMathlibExt.JointEigenvectors
