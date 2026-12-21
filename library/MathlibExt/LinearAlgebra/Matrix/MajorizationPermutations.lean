/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The statement of `majorize_iff_exists_sum_perm` is restated from
`AxQM/ToMathlib/Analysis/Convex/Majorization.lean` (Axiomatic-AI/AxQM,
commit 2ccf167efca86eb5164f1df8cedb72b84626b479).
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors of the AxQM source: Winston Yin, Frank Koppens.
The restatement writes AxQM's `Majorize` in terms of subset sums and uses Mathlib's
`Equiv.Perm.permMatrix`. See `WantedExt/Sources/AxQM.md` for the recorded AxQM NOTICE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Majorization and mixtures of permutations

Subset-sum majorization describes the convex hull of the permutation orbit of a real vector.
The forward implication uses rearrangement, summation by parts, and convex separation.
-/

open Finset Matrix

namespace MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

universe u

variable {n : Type u} [Fintype n]

private def initial (m k : ℕ) : Finset (Fin m) := univ.filter fun i ↦ i.val < k

-- Among subsets of a fixed size, the initial segment maximizes the sum of an antitone vector.
private theorem sum_le_sum_initial {m k : ℕ} {z : Fin m → ℝ} (hz : Antitone z)
    {s : Finset (Fin m)} (hs : s.card = (initial m k).card) :
    ∑ i ∈ s, z i ≤ ∑ i ∈ initial m k, z i := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hs.symm
  let a : Fin m → ℝ := fun i ↦ if i.val < k then 1 else 0
  have ha : Antitone a := by
    intro i j hij
    by_cases hj : j.val < k
    · have hi : i.val < k := lt_of_le_of_lt hij hj
      simp [a, hi, hj]
    · simp only [a, ite_eq_right hj]
      split <;> simp [zero_le_one]
  calc
    ∑ i ∈ s, z i = ∑ i ∈ initial m k, z (σ i) := by
      rw [← hσ, Finset.sum_map, Equiv.coe_toEmbedding]
    _ ≤ ∑ i ∈ initial m k, z i := by
      simpa only [a, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, initial] using
        (ha.monovary hz).sum_mul_comp_perm_le_sum_mul (σ := σ)

private def extendToNat {m : ℕ} (z : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : i < m then z ⟨i, hi⟩ else 0

private theorem sum_range_extendToNat {m k : ℕ} (z : Fin m → ℝ) (hk : k ≤ m) :
    ∑ i ∈ range k, extendToNat z i = ∑ i ∈ initial m k, z i := by
  have hmap : (initial m k).map Fin.valEmbedding = range k := by
    ext j
    simp only [mem_map, mem_range, initial, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hj ↦ ⟨⟨j, hj.trans_le hk⟩, hj, rfl⟩⟩
  rw [← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt

-- The possibly signed endpoint coefficient in Abel summation drops out by equality of totals.
private theorem sum_mul_le_of_initial {m : ℕ} {a x y : Fin m → ℝ} (ha : Antitone a)
    (htotal : ∑ i, x i = ∑ i, y i)
    (hinitial : ∀ k, ∑ i ∈ initial m k, x i ≤ ∑ i ∈ initial m k, y i) :
    ∑ i, a i * x i ≤ ∑ i, a i * y i := by
  let d : Fin m → ℝ := fun i ↦ y i - x i
  have hp (k : ℕ) (hk : k ≤ m) : 0 ≤ ∑ i ∈ range k, extendToNat d i := by
    rw [sum_range_extendToNat d hk]
    simpa only [d, Finset.sum_sub_distrib] using sub_nonneg.mpr (hinitial k)
  have ht : ∑ i ∈ range m, extendToNat d i = 0 := by
    rw [sum_range_extendToNat d le_rfl]
    simp [initial, d, Finset.sum_sub_distrib, htotal]
  have hmul : 0 ≤ ∑ i ∈ range m, extendToNat a i • extendToNat d i := by
    rw [Finset.sum_range_by_parts, ht, smul_zero, zero_sub]
    refine neg_nonneg.mpr (Finset.sum_nonpos fun i hi ↦ ?_)
    have hi' : i + 1 < m := by
      have := mem_range.mp hi
      omega
    have had : extendToNat a (i + 1) ≤ extendToNat a i := by
      simpa only [extendToNat, dite_eq_left hi', dite_eq_left (Nat.lt_of_succ_lt hi')] using
        ha (show (⟨i, Nat.lt_of_succ_lt hi'⟩ : Fin m) ≤ ⟨i + 1, hi'⟩ from Nat.le_succ i)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr had) (hp _ hi'.le)
  have heq : (∑ i ∈ range m, extendToNat a i • extendToNat d i) = ∑ i, a i * d i := by
    calc
      _ = ∑ i ∈ range m, extendToNat (fun j ↦ a j * d j) i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [extendToNat, dite_eq_left (mem_range.mp hi), smul_eq_mul]
      _ = _ := by simp [sum_range_extendToNat _ le_rfl, initial]
  rw [heq] at hmul
  exact sub_nonneg.mp (by simpa only [d, mul_sub, Finset.sum_sub_distrib] using hmul)

private theorem exists_perm_sum_mul_ge (a : n → ℝ) {x y : n → ℝ}
    (htotal : ∑ i, x i = ∑ i, y i)
    (hsub : ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧ ∑ i ∈ s, x i ≤ ∑ i ∈ t, y i) :
    ∃ σ : Equiv.Perm n, ∑ i, a i * x i ≤ ∑ i, a i * y (σ i) := by
  let e := (Fintype.equivFin n).symm
  let ea := (Tuple.sortDesc (a ∘ e)).trans e
  let ey := (Tuple.sortDesc (y ∘ e)).trans e
  let σ : Equiv.Perm n := ea.symm.trans ey
  have ha : Antitone (a ∘ ea) := Tuple.antitone_sortDesc (a ∘ e)
  have hy : Antitone (y ∘ ey) := Tuple.antitone_sortDesc (y ∘ e)
  have hinitial (k : ℕ) :
      ∑ i ∈ initial (Fintype.card n) k, (x ∘ ea) i ≤
        ∑ i ∈ initial (Fintype.card n) k, (y ∘ ey) i := by
    let p := initial (Fintype.card n) k
    obtain ⟨t, ht, hle⟩ := hsub (p.map ea.toEmbedding)
    let t' := t.map ey.symm.toEmbedding
    have ht' : t'.card = p.card := by simpa only [t', Finset.card_map] using ht
    calc
      ∑ i ∈ p, (x ∘ ea) i ≤ ∑ i ∈ t, y i := by
        simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply] using hle
      _ = ∑ i ∈ t', (y ∘ ey) i := by simp [t', Finset.sum_map]
      _ ≤ ∑ i ∈ p, (y ∘ ey) i := sum_le_sum_initial hy ht'
  have htotal' : ∑ i, (x ∘ ea) i = ∑ i, (y ∘ ey) i := by
    simpa only [Function.comp_apply, Equiv.sum_comp] using htotal
  refine ⟨σ, ?_⟩
  have hmatch (i : Fin (Fintype.card n)) : σ (ea i) = ey i := by simp [σ]
  calc
    ∑ i, a i * x i = ∑ i, (a ∘ ea) i * (x ∘ ea) i :=
      (ea.sum_comp (fun i ↦ a i * x i)).symm
    _ ≤ ∑ i, (a ∘ ea) i * (y ∘ ey) i := sum_mul_le_of_initial ha htotal' hinitial
    _ = ∑ i, a i * y (σ i) := by
      simpa only [Function.comp_apply, hmatch] using ea.sum_comp (fun i ↦ a i * y (σ i))

variable [DecidableEq n]

/-- **Majorization is mixing of permutations** (Nielsen and Chuang, Proposition 12.11). A real
vector `x` is majorized by `y` iff `x` is a convex combination of the vectors obtained from `y` by
permuting its entries, `x = ∑_π w_π P_π y`.

Lean variant: majorization is written out as equal sums together with: every sum of `k` entries of
`x` is at most some sum of `k` entries of `y`. This is AxQM's `Majorize`, which bounds each such sum
by the largest sum of `k` entries of `y`.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Proposition 12.11;
restated from Axiomatic AI's AxQM `majorize_iff_exists_sum_perm`
(`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`, Axiomatic-AI/AxQM@2ccf167, Apache-2.0). -/
public theorem majorize_iff_exists_sum_perm {x y : n → ℝ} :
    ((∑ i, x i = ∑ i, y i) ∧ ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧
        ∑ i ∈ s, x i ≤ ∑ i ∈ t, y i) ↔
      ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
        x = ∑ σ : Equiv.Perm n, w σ • (σ.permMatrix ℝ *ᵥ y) := by
  classical
  constructor
  · rintro ⟨htotal, hsub⟩
    let orbit (σ : Equiv.Perm n) : n → ℝ := σ.permMatrix ℝ *ᵥ y
    have horbit : x ∈ convexHull ℝ (Set.range orbit) := by
      by_contra hx
      obtain ⟨f, c, hlow, hhigh⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _) ((Set.finite_range orbit).isClosed_convexHull ℝ) hx
      let a (i : n) : ℝ := f (Pi.single i 1)
      have hf (z : n → ℝ) : f z = ∑ i, a i * z i := by
        have hz : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
          ext i
          simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        calc
          f z = f (∑ i, z i • Pi.single i (1 : ℝ)) := congrArg f hz
          _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
      obtain ⟨σ, hσ⟩ := exists_perm_sum_mul_ge a htotal hsub
      have hfx : f x ≤ f (orbit σ) := by
        simpa only [hf, orbit, permMatrix_mulVec, Function.comp_apply] using hσ
      exact (not_lt_of_ge hfx) ((hlow _ (subset_convexHull ℝ _ ⟨σ, rfl⟩)).trans hhigh)
    rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at horbit
    obtain ⟨s, v, hv₀, hv₁, hv⟩ := horbit
    let w (σ : Equiv.Perm n) : ℝ := if σ ∈ s then v σ else 0
    refine ⟨w, fun σ ↦ ?_, ?_, ?_⟩
    · by_cases hσ : σ ∈ s <;> simp [w, hσ, hv₀]
    · simpa only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hv₁
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hv₁] at hv
      simpa only [w, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, orbit] using hv.symm
  · rintro ⟨w, hw₀, hw₁, hx⟩
    have hcoord (i : n) : x i = ∑ σ : Equiv.Perm n, w σ * y (σ i) := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec,
        Function.comp_apply] using congrFun hx i
    have hsum (s : Finset n) :
        ∑ i ∈ s, x i = ∑ σ : Equiv.Perm n, w σ * ∑ i ∈ s, y (σ i) := by
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    constructor
    · rw [hsum]
      have hperm (σ : Equiv.Perm n) : (∑ i, y (σ i)) = ∑ i, y i := Equiv.sum_comp σ y
      simp only [hperm, ← Finset.sum_mul, hw₁, one_mul]
    · intro s
      let family : Finset (Finset n) := univ.filter fun t ↦ t.card = s.card
      obtain ⟨t, ht, hmax⟩ := family.exists_max_image (fun t ↦ ∑ i ∈ t, y i)
        ⟨s, by simp [family]⟩
      refine ⟨t, (mem_filter.mp ht).2, ?_⟩
      rw [hsum]
      calc
        _ ≤ ∑ σ : Equiv.Perm n, w σ * (∑ i ∈ t, y i) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (hw₀ σ)
          have hm : s.map σ.toEmbedding ∈ family :=
            mem_filter.mpr ⟨mem_univ _, Finset.card_map _⟩
          simpa only [Finset.sum_map, Equiv.coe_toEmbedding] using hmax _ hm
        _ = _ := by rw [← Finset.sum_mul, hw₁, one_mul]

end MathlibExt.LinearAlgebra.Matrix.MajorizationWanted
