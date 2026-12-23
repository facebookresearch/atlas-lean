/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.DerivedImages
public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Tactic

/-! # Finite Cantor–Bendixson layers of tuples -/

public noncomputable section

open Set Filter Function Topology
open scoped CantorBendixson

namespace FiniteSubsetRank

variable {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]

private lemma rectangle (s : ∀ i, Set (X i)) (hs : ∀ i, IsClosed (s i)) (x : ∀ i, X i) :
    x ∈ derivedSet (univ.pi s) ↔ x ∈ univ.pi s ∧ ∃ i, x i ∈ derivedSet (s i) := by
  classical
  constructor
  · intro h; refine ⟨(isClosed_iff_derivedSet_subset _).mp (isClosed_set_pi fun i _ ↦ hs i) h,?_⟩
    by_contra! hn
    have iso (i) : ∃ U ∈ 𝓝 (x i), ∀ z ∈ U ∩ s i, z = x i := by
      have hh := hn i; rw [mem_derivedSet, accPt_iff_nhds] at hh; push Not at hh; exact hh
    choose U hU he using iso
    obtain ⟨z,⟨hz,hm⟩,ne⟩ := accPt_iff_nhds.mp h _ (set_pi_mem_nhds finite_univ fun i _ ↦ hU i)
    exact ne (funext fun i ↦ he i _ ⟨mem_univ_pi.mp hz i,mem_univ_pi.mp hm i⟩)
  · rintro ⟨hx,i,hi⟩
    have hc : Continuous (update x i) := continuous_const.update i continuous_id
    have hu := hc.image_derivedSet (update_injective x i) (mem_image_of_mem _ hi)
    rw [update_eq_self] at hu
    apply derivedSet_mono _ _ _ hu; rintro _ ⟨v,hv,rfl⟩; apply mem_univ_pi.mpr; intro j
    by_cases e : j = i
    · subst j; simpa using hv
    · simpa [update_of_ne e] using mem_univ_pi.mp hx j

private lemma deriv_union {A I : Type*} [TopologicalSpace A] (J : Finset I) (s : I → Set A) :
    derivedSet (⋃ i ∈ J, s i) = ⋃ i ∈ J, derivedSet (s i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact subset_empty_iff.mp (by simpa using derivedSet_subset_closure (∅ : Set A))
  | @insert i J hi ih => simp only [Finset.set_biUnion_insert,derivedSet_union,ih]

private lemma sum_update {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (b : ℕ) :
    (∑ j, update d i b j) + d i = (∑ j, d j) + b := by
  have h := Finset.sum_update_of_mem (Finset.mem_univ i) d (d i)
  rw [update_eq_self] at h; rw [Finset.sum_update_of_mem (Finset.mem_univ i),h]; omega

private lemma up {A : Type*} [TopologicalSpace A] (k : ℕ) :
    (univ : Set A)ᵈ[(↑(k+1) : Ordinal)] = derivedSet ((univ : Set A)ᵈ[(k : Ordinal)]) := by
  rw [Nat.cast_succ,iteratedDerivedSet_succ,
    (isClosed_iteratedDerivedSet isClosed_univ _).relDerivedSet_eq]

/-- **Finite derivative layers of a Cartesian tuple space.**

A tuple survives $k$ Cantor–Bendixson derivatives if and only if $k$ can be distributed as
nonnegative integer budgets among its finitely many coordinates so that each entry survives
its own budget of derivatives. No separation, scatteredness, or compactness hypothesis is needed.

Source: Classical product rule: C. Milliet, [*A remark on Cantor derivative*](https://arxiv.org/pdf/1104.0287), arXiv:1104.0287v1 (2011),
Proposition 3 and its proof on pp. 3–4. Its ordinal formula uses the natural sum. This is the
finite-stage formula, with ordinary sums; outside $T_1$ spaces we use the usual punctured
neighborhood definition rather than Milliet’s finite-neighborhood convention. -/
theorem tuple_layers (k : ℕ) (x : ∀ i, X i) :
    x ∈ (univ : Set ((i : Fin n) → X i))ᵈ[(k : Ordinal)] ↔
      ∃ d : Fin n → ℕ, (∑ i, d i) = k ∧ ∀ i, x i ∈ (univ : Set (X i))ᵈ[(d i : Ordinal)] := by
  classical
  induction k generalizing x with
  | zero => simp only [Nat.cast_zero,iteratedDerivedSet_zero,mem_univ,true_iff]; exact ⟨0,by simp⟩
  | succ k ih =>
    let S (d : Fin n → ℕ) (i : Fin n) := (univ : Set (X i))ᵈ[(d i : Ordinal)]
    have layer : (univ : Set ((i : Fin n) → X i))ᵈ[(k : Ordinal)] =
        ⋃ d ∈ Finset.finAntidiagonal n k, univ.pi (S d) := by
      ext z; simp only [mem_iUnion₂,Finset.mem_finAntidiagonal,mem_univ_pi,exists_prop]; exact ih z
    rw [up,layer,deriv_union]; simp only [mem_iUnion₂,Finset.mem_finAntidiagonal]; constructor
    · rintro ⟨d,hd,hh⟩
      obtain ⟨hx,i,hi⟩ :=
        (rectangle (S d) (fun j ↦ isClosed_iteratedDerivedSet isClosed_univ _) x).mp hh
      refine ⟨update d i (d i+1),by have := sum_update d i (d i+1); omega,?_⟩; intro j
      by_cases e : j = i
      · subst j; simpa only [update_self,up] using hi
      · simpa only [update_of_ne e] using mem_univ_pi.mp hx j
    · rintro ⟨v,hv,hx⟩
      obtain ⟨i,hi⟩ : ∃ i, 0 < v i := by
        by_contra! hn; simp [fun i ↦ Nat.eq_zero_of_le_zero (hn i)] at hv
      let d := update v i (v i - 1)
      have di : d i + 1 = v i := by simp [d]; omega
      refine ⟨d,by have := sum_update v i (v i-1); dsimp [d]; omega,?_⟩
      apply (rectangle (S d) (fun j ↦ isClosed_iteratedDerivedSet isClosed_univ _) x).mpr
      have htop := hx i; rw [← di,up] at htop
      refine ⟨mem_univ_pi.mpr fun j ↦ ?_,i,htop⟩; by_cases e : j = i
      · subst j; exact (isClosed_iff_derivedSet_subset _).mp
          (isClosed_iteratedDerivedSet isClosed_univ _) htop
      · simpa only [S,d,update_of_ne e] using hx j

end FiniteSubsetRank
