/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.PixleyRoyAnchor
public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
public import Mathlib.Topology.CantorBendixson
import Mathlib.Tactic

/-! # The first Schreier family's layers in the Pixley–Roy slice -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace Ordinal
open scoped CantorBendixson OnePoint
open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted (IsSchreier)

namespace PixleyRoy

attribute [local instance] topology
local notation "P" => Finset (OnePoint ℕ)
local notation "liftS" => (id (α := Finset ℕ → P) Finset.insertNone)
private lemma step (k : ℕ) : @relDerivedSet P (topology (OnePoint ℕ))
    (liftS '' {s | ∀ i ∈ s, s.card + k ≤ i}) = (liftS '' {s | ∀ i ∈ s, s.card + (k+1) ≤ i}) := by
  classical
  ext p; constructor
  · rintro ⟨hp,⟨s,hs,rfl⟩⟩
    let U := {q : P | liftS s ⊆ q}
    have hu : U ∈ 𝓝 (liftS s) := (neighborhood (X := OnePoint ℕ) _ _).mpr
      ⟨univ,isOpen_univ,subset_univ _,fun _ h ↦ h.1⟩
    obtain ⟨_,⟨hU,⟨t,ht,rfl⟩⟩,ne⟩ := accPt_iff_nhds.mp hp U hu
    have le : s ≤ t := Finset.insertNone.le_iff_le.mp hU
    have lt : s < t := le.lt_of_ne fun e ↦ ne (congrArg liftS e.symm)
    exact ⟨s,fun i hi ↦ by have h := ht i (le hi); have sz := Finset.card_lt_card lt; omega,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨accPt_iff_nhds.mpr (fun U hU ↦ ?_),⟨s,fun i hi ↦ by have h := hs i hi; omega,rfl⟩⟩
    obtain ⟨V,op,incl,sub⟩ := (neighborhood (X := OnePoint ℕ) _ _).mp hU
    let B := ((↑) ⁻¹' V : Set ℕ)ᶜ
    have fin : B.Finite :=
      ((OnePoint.isOpen_iff_of_mem (incl Finset.none_mem_insertNone)).mp op).2.finite_of_discrete
    obtain ⟨b,hb⟩ := (((finite_Iic (s.card+k)).union fin).union s.finite_toSet).exists_notMem
    have large : s.card + k < b := lt_of_not_ge fun h ↦ hb (Or.inl (Or.inl h))
    have inside : (b : OnePoint ℕ) ∈ V := not_not.mp fun h ↦ hb (Or.inl (Or.inr h))
    have fresh : b ∉ s := fun h ↦ hb (Or.inr h)
    let t := insert b s
    have hst : s ≤ t := Finset.subset_insert ..
    have ht : ∀ i ∈ t, t.card + k ≤ i := by
      intro i hi; rw [Finset.card_insert_of_notMem fresh]
      rcases Finset.mem_insert.mp hi with rfl | h
      · omega
      · have h' := hs i h; omega
    refine ⟨liftS t,⟨sub ⟨Finset.insertNone.monotone hst,?_⟩,⟨t,ht,rfl⟩⟩,?_⟩
    · intro x hx; induction x using OnePoint.rec with
      | infty => exact incl Finset.none_mem_insertNone
      | coe i =>
        rcases Finset.mem_insert.mp (Finset.some_mem_insertNone.mp hx) with rfl | h
        · exact inside
        · exact incl (Finset.some_mem_insertNone.mpr h)
    · intro eq; have he := Finset.insertNone.injective eq
      exact fresh (he ▸ Finset.mem_insert_self b s)

/-- **All derivative layers of the anchored first Schreier family.**

In the Pixley–Roy space over the one-point compactification of the discrete naturals, take
$\{\infty\}\cup s$ for the first Schreier family: $s$ is empty or $|s|\le\min s$. This is a
compact family. At finite derivative $k$ precisely the anchored sets with
$|s|+k\le i$ for every $i\in s$ remain. At $\omega$ only $\{\infty\}$ remains; the next
derivative is empty. Thus nonempty support $s$ has point rank $\min s-|s|$.

Source: The first Schreier family and its height are classical. C. Brech and C. Piña,
[*Banach-Stone-like results for combinatorial Banach spaces*](https://arxiv.org/pdf/2007.11071v1),
arXiv:2007.11071v1 (2020), §1, Definition 1, p. 3 and §4.1, p. 10, give the cube topology and the
classical singleton ranks in the zero-based convention. Relabeling $n$ as $n+1$ gives the positive
labels used here. The anchored realization and formula for every finite stage are derived here. -/
theorem schreier_layers : let S : Set P := liftS '' {s | IsSchreier s}
    IsCompact S ∧ (∀ k : ℕ, Sᵈ[(k : Ordinal)] = (liftS '' {s | ∀ i ∈ s, s.card + k ≤ i})) ∧
      Sᵈ[ω] = {liftS ∅} ∧ Sᵈ[ω + 1] = ∅ := by
  classical
  let S : Set P := liftS '' {s | IsSchreier s}
  have finiteStages (k : ℕ) : Sᵈ[(k : Ordinal)] =
      (liftS '' {s | ∀ i ∈ s, s.card + k ≤ i}) := by
    induction k with
    | zero => simp [S,IsSchreier]
    | succ k ih => rw [Nat.cast_succ,iteratedDerivedSet_succ,ih]; exact step k
  have omegaStage : Sᵈ[ω] = {liftS ∅} := by
    rw [iteratedDerivedSet_limit isSuccLimit_omega0]; ext x; constructor
    · intro all; have layers (n : ℕ) := finiteStages n ▸ mem_iInter₂.mp all n (natCast_lt_omega0 n)
      obtain ⟨s,_,rfl⟩ := layers 0
      have empty : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
        obtain ⟨t,ht,eq⟩ := layers (i+1); have he := Finset.insertNone.injective eq; subst t
        have h := ht i hi; omega
      rw [empty]; rfl
    · rintro rfl; apply mem_iInter₂.mpr; intro o ho; obtain ⟨n,rfl⟩ := lt_omega0.mp ho
      rw [finiteStages]; exact ⟨∅,fun _ h ↦ (Finset.notMem_empty _ h).elim,rfl⟩
  refine ⟨?_,finiteStages,omegaStage,?_⟩
  · apply (hereditary_compact {s | IsSchreier s} (fun h ht i hi ↦
      (Finset.card_le_card h).trans (ht i (h hi)))).mpr
    intro B inf; obtain ⟨a,ha⟩ := inf.nonempty; obtain ⟨t,sub,sz⟩ := inf.exists_subset_card_eq (a+1)
    refine ⟨insert a t,?_,?_⟩
    · simpa using insert_subset ha sub
    · intro h; have le := h a (Finset.mem_insert_self ..)
      have lower := Finset.card_le_card (Finset.subset_insert a t); omega
  · rw [iteratedDerivedSet_succ,omegaStage]; apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,rfl⟩; obtain ⟨y,⟨_,rfl⟩,ne⟩ := accPt_iff_nhds.mp hx univ univ_mem; exact ne rfl

end PixleyRoy
