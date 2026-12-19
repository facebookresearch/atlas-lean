/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Abel

/-!
# Jordan's lemma for two orthogonal projections

Inside a nonzero common invariant subspace, take an eigenvector $x$ of the sum of the projections.
The span of $x$ and its first projection is invariant for both. Self-adjointness allows the
construction to continue in its orthogonal complement.
-/

public section

open Module Submodule
open scoped InnerProductSpace

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private def IsProjectionBlock (p q : V →ₗ[ℂ] V) (W : Submodule ℂ V) : Prop :=
  (finrank ℂ W = 1 ∨ finrank ℂ W = 2) ∧ W.map p ≤ W ∧ W.map q ≤ W ∧
    (finrank ℂ W = 2 → finrank ℂ (W.map p) = 1 ∧ finrank ℂ (W.map q) = 1)

private theorem exists_projection_block (p q : V →ₗ[ℂ] V) (hp : ∀ x, p (p x) = p x)
    (hq : ∀ x, q (q x) = q x) {U : Submodule ℂ V} (hU : U ≠ ⊥)
    (hpU : U.map p ≤ U) (hqU : U.map q ≤ U) : ∃ W ≤ U, IsProjectionBlock p q W := by
  classical
  let : Nontrivial U := U.nontrivial_iff_ne_bot.mpr hU
  let f := (p + q).restrict (fun x (hx : x ∈ U) => U.add_mem (hpU ⟨x, hx, rfl⟩) (hqU ⟨x, hx, rfl⟩))
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  let x := (u : V)
  have hx : x ≠ 0 := fun hz => hu.2 (Subtype.ext hz)
  have he : p x + q x = μ • x := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu.1)
  let W := span ℂ ({x, p x} : Set V)
  have hxW : x ∈ W := subset_span (by simp)
  have hpW : p x ∈ W := subset_span (by simp)
  have hqx : q x = μ • x - p x := by rw [← he]; abel
  have hqpx : q (p x) = (μ - 1) • q x := by
    have h := congrArg q he
    rw [map_add, hq, map_smul] at h
    rw [sub_smul, one_smul, ← h]; abel
  have ht : q x ∈ W := hqx ▸ W.sub_mem (W.smul_mem _ hxW) hpW
  -- Each projection sends the entire block onto the span of its value at x.
  have hwp : W.map p = ℂ ∙ p x := by simp [W, Submodule.map_span, hp]
  have hwq : W.map q = ℂ ∙ q x := by
    simp only [W, Submodule.map_span, Set.image_insert_eq, Set.image_singleton, hqpx]
    rw [Set.pair_comm, span_insert_eq_span]; exact smul_mem _ _ (mem_span_singleton_self _)
  have hdim : finrank ℂ W ≤ 2 := by
    refine (finrank_span_le_ncard (R := ℂ) {x, p x} (by simp)).trans ?_
    by_cases heq : x = p x
    · simp [← heq]
    · exact (Set.ncard_pair heq).le
  have hpos : 0 < finrank ℂ W := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x, hxW⟩, fun h => hx (congrArg Subtype.val h)⟩
  refine ⟨W, span_le.mpr ?_, (by omega), ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · exact u.property
    · exact hpU ⟨x, u.property, rfl⟩
  · rwa [hwp, span_singleton_le_iff_mem]
  · rwa [hwq, span_singleton_le_iff_mem]
  · intro h2
    have not_line (hpx : p x ∈ ℂ ∙ x) : False := by
      have hw : W = ℂ ∙ x := by dsimp only [W]; rw [Set.pair_comm, span_insert_eq_span hpx]
      rw [hw, finrank_span_singleton hx] at h2; omega
    rw [hwp, hwq]
    constructor
    · apply finrank_span_singleton; intro h; exact not_line (h ▸ zero_mem _)
    · apply finrank_span_singleton; intro h; rw [h, add_zero] at he
      exact not_line (he ▸ smul_mem _ _ (mem_span_singleton_self x))

omit [FiniteDimensional ℂ V] in
private theorem ortho_invariant {p : V →ₗ[ℂ] V} (h : p.IsSymmetric) {W : Submodule ℂ V}
    (hW : W.map p ≤ W) : Wᗮ.map p ≤ Wᗮ := by
  rintro _ ⟨x, hx, rfl⟩ y hy
  rw [← h]; exact hx _ (hW ⟨y, hy, rfl⟩)

private theorem decompose_projection_blocks (p q : V →ₗ[ℂ] V) (ps : p.IsSymmetric)
    (qs : q.IsSymmetric) (hp : ∀ x, p (p x) = p x) (hq : ∀ x, q (q x) = q x)
    (U : Submodule ℂ V) (pu : U.map p ≤ U) (qu : U.map q ≤ U) :
    ∃ s : Finset (Submodule ℂ V), sSup (s : Set (Submodule ℂ V)) = U ∧
      (s : Set (Submodule ℂ V)).Pairwise (· ⟂ ·) ∧ ∀ W ∈ s, IsProjectionBlock p q W := by
  classical
  generalize hd : finrank ℂ U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hu : U = ⊥
    · subst U; exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨W, hw, hB⟩ := exists_projection_block p q hp hq hu pu qu
    let K := Wᗮ ⊓ U
    have hr := finrank_add_inf_finrank_orthogonal hw
    have hlt : finrank ℂ K < n := by dsimp [K]; rcases hB.1 with h | h <;> omega
    have inv {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (hTU : U.map T ≤ U) (hTW : W.map T ≤ W) :
        K.map T ≤ K := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨ortho_invariant hT hTW ⟨x, hx.1, rfl⟩, hTU ⟨x, hx.2, rfl⟩⟩
    obtain ⟨s, hs, ho, hblocks⟩ := ih _ hlt K (inv ps pu hB.2.1) (inv qs qu hB.2.2.1) rfl
    refine ⟨insert W s, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, sSup_insert, hs]
      exact sup_orthogonal_inf_of_hasOrthogonalProjection hw
    · rw [Finset.coe_insert]; apply ho.insert; intro T hT _
      have ht : T ≤ Wᗮ := (le_sSup hT).trans (hs.le.trans inf_le_left)
      exact ⟨(isOrtho_iff_le.mpr ht).symm, isOrtho_iff_le.mpr ht⟩
    · intro T h; rcases Finset.mem_insert.mp h with rfl | h
      · exact hB
      · exact hblocks _ h

/-- **Jordan's lemma for two orthogonal projections.** A finite-dimensional complex inner product
space is the orthogonal direct sum of lines and planes invariant under both projections onto $P$
and $Q$. On each plane both projections have rank one. No commutation hypothesis is needed.

Source: D. Nagaj, P. Wocjan and Y. Zhang, *Fast amplification of QMA*, Quantum Information
and Computation 9 (2009), 1053–1068 (https://doi.org/10.26421/QIC9.11-12-8), read in Appendix A,
Lemma 2, p. 13 (https://arxiv.org/pdf/0904.1549v1#page=13). -/
theorem exists_orthogonal_blocks_two_starProjections (P Q : Submodule ℂ V) :
    ∃ s : Finset (Submodule ℂ V), sSup (s : Set (Submodule ℂ V)) = ⊤ ∧
      (s : Set (Submodule ℂ V)).Pairwise (· ⟂ ·) ∧ ∀ W ∈ s,
      (finrank ℂ W = 1 ∨ finrank ℂ W = 2) ∧
      W.map P.starProjection.toLinearMap ≤ W ∧ W.map Q.starProjection.toLinearMap ≤ W ∧
      (finrank ℂ W = 2 → finrank ℂ (W.map P.starProjection.toLinearMap) = 1 ∧
        finrank ℂ (W.map Q.starProjection.toLinearMap) = 1) := by
  apply decompose_projection_blocks _ _ P.starProjection_isSymmetric Q.starProjection_isSymmetric
  · intro x; exact P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)
  · intro x; exact Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem x)
  · exact le_top
  · exact le_top

end Submodule
