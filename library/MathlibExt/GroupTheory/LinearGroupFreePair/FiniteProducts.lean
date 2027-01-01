/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Traces
public import MathlibExt.GroupTheory.LinearGroupFreePair.Embeddings
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic

/-!
# Finite products of matrices with roots of unity as eigenvalues

Consider a multiplicative monoid spanning the matrix space over a
countable algebraically closed field of characteristic zero. Suppose
all characteristic roots of all its elements are roots of unity.
For each finite set of generators, take a number field containing
the finitely many traces needed to compute trace coordinates of words.
Each coordinate is integral and bounded under every complex embedding.
Finiteness of the possible tuples then gives finiteness of the generated
submonoid.
-/

open Matrix Module IntermediateField

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {K : Type} [Field K] {n : ℕ}

private theorem sum_roots (s : Multiset K) (h : ∀ z ∈ s, IsOfFinOrder z) :
    IsIntegral ℤ s.sum ∧ ∀ σ : K →+* ℂ, ‖σ s.sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [isIntegral_zero]
  | cons z s ih =>
    obtain ⟨m, hm, he⟩ := (h z (Multiset.mem_cons_self _ _)).exists_pow_eq_one
    obtain ⟨hi, hn⟩ := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.sum_cons]
    refine ⟨(IsIntegral.of_pow hm (by rw [he]; exact isIntegral_one)).add hi, fun σ ↦ ?_⟩
    have hz : IsOfFinOrder (σ z) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m, hm, by rw [← map_pow, he, map_one]⟩
    rw [map_add, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ)]
    exact (norm_add_le _ _).trans (add_le_add hz.norm_eq_one.le (hn σ))

variable [IsAlgClosed K]

private theorem bounded_trace (X : Mat n K)
    (hr : ∀ z ∈ X.charpoly.roots, IsOfFinOrder z) :
    IsIntegral ℤ X.trace ∧ ∀ σ : K →+* ℂ, ‖σ X.trace‖ ≤ n := by
  have h := sum_roots X.charpoly.roots hr
  rwa [← trace_eq_sum_roots_charpoly,
    ← (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim, Fintype.card_fin] at h

variable [CharZero K] {D : Submonoid (Mat n K)} {s : Set (Mat n K)}

private theorem trace_field {ι : Type} (B : Basis ι K (Mat n K)) (hb : ∀ i, B i ∈ D)
    (hr : ∀ X ∈ D, ∀ z ∈ X.charpoly.roots, IsOfFinOrder z)
    (hs : s.Finite) (hd : s ⊆ D) :
    ∃ L : IntermediateField ℚ K, FiniteDimensional ℚ L ∧
      ∀ X ∈ Submonoid.closure s, ∀ i, (X * B i).trace ∈ L := by
  have := B.linearIndependent.finite
  have := hs.to_subtype
  let u : Set (Mat n K) := Set.range B ∪ Set.range (fun p : ι × ι ↦ B p.1 * B p.2) ∪
    Set.range (fun p : ι × s × ι ↦ B p.1 * p.2.1.val * B p.2.2)
  have hu : u.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  have hud : u ⊆ D := by
    rintro _ ((⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, a, j⟩, rfl⟩)
    · exact hb _
    · exact D.mul_mem (hb i) (hb j)
    · exact D.mul_mem (D.mul_mem (hb i) (hd a.property)) (hb j)
  let L := adjoin ℚ (Matrix.trace '' u)
  have hl (X : Mat n K) (hx : X ∈ u) : X.trace ∈ L :=
    subset_adjoin ℚ _ ⟨X, hx, rfl⟩
  refine ⟨L, ?_, fun _ hx ↦ trace_mem_of_generators B L.toSubfield ?_ ?_ ?_ hx⟩
  · have := (hu.image Matrix.trace).to_subtype
    apply finiteDimensional_adjoin
    rintro _ ⟨X, hx, rfl⟩
    exact (bounded_trace X (hr X (hud hx))).1.tower_top
  · exact fun i ↦ hl _ (.inl (.inl ⟨i, rfl⟩))
  · exact fun i j ↦ hl _ (.inl (.inr ⟨(i, j), rfl⟩))
  · exact fun i A ha j ↦ hl _ (.inr ⟨(i, ⟨A, ha⟩, j), rfl⟩)

variable [Countable K]

private theorem finite_traces (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (hr : ∀ X ∈ D, ∀ z ∈ X.charpoly.roots, IsOfFinOrder z) :
    {t : K | t ∈ L ∧ ∃ X ∈ D, X.trace = t}.Finite := by
  have : NumberField L := NumberField.mk
  have hc : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp
    (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum)
  refine ((NumberField.Embeddings.finite_of_norm_le L ℂ n).image
    (algebraMap L K)).subset ?_
  rintro _ ⟨ht, X, hx, rfl⟩
  obtain ⟨hi, hn⟩ := bounded_trace X (hr _ hx)
  let t : L := ⟨X.trace, ht⟩
  refine ⟨t, ⟨(isIntegral_algebraMap_iff (B := K)).mp hi, fun σ ↦ ?_⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := extend_embedding K hc σ
  rw [← hτ]
  exact hn τ

/-- In a matrix monoid spanning the full matrix space over a countable
algebraically closed field of characteristic zero, if all characteristic
roots of all elements are roots of unity, each finite subset generates
a finite submonoid. -/
public theorem finite_products (h : Submodule.span K (D : Set (Mat n K)) = ⊤)
    (hr : ∀ X ∈ D, ∀ z ∈ X.charpoly.roots, IsOfFinOrder z)
    (hs : s.Finite) (hd : s ⊆ D) : Finite (Submonoid.closure s) := by
  obtain ⟨b, hb, hsp, hi⟩ := exists_linearIndependent K (D : Set (Mat n K))
  let B := Basis.mk hi (by rw [Subtype.range_coe, hsp, h])
  have hB (i : b) : B i ∈ D := by simpa [B] using hb i.property
  obtain ⟨L, hf, hl⟩ := trace_field B hB hr hs hd
  let T := {t : K | t ∈ L ∧ ∃ X ∈ D, X.trace = t}
  have : Finite T := (finite_traces L hr).to_subtype
  have := hi.finite
  let f : Submonoid.closure s → b → T := fun X i ↦
    ⟨_, hl X X.property i, _, D.mul_mem (Submonoid.closure_le.mpr hd X.property) (hB i), rfl⟩
  apply Finite.of_injective f
  exact fun _ _ he ↦ Subtype.ext (trace_injective B
    (funext fun i ↦ congrArg Subtype.val (congrFun he i)))

end MathlibExt.GroupTheory.LinearGroupFreePair
