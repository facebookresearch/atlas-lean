/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # Riesz's theorem on the mesh of a real-rooted polynomial -/

public noncomputable section
namespace Polynomial
open Finset

/-- **Mesh of the real roots of a polynomial.** For a nonzero polynomial, use only its real roots,
counted with multiplicity. A repeated real root gives mesh zero; fewer than two real roots gives
$+\infty$. Otherwise the mesh is the minimum gap between consecutive real roots in increasing
order. For the zero polynomial the mesh is $+\infty$ by convention.

Source: O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite–Poulain theorems for linear finite
difference operators*, Constr. Approx. 52 (2020), 357–393,
[DOI](https://doi.org/10.1007/s00365-020-09507-0), read in
[arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1), §1, Definition 1.8, p. 4, for
nonzero real-rooted polynomials, including the convention $+\infty$ in degrees zero and one. -/
@[expose] def realRootMesh (p : ℝ[X]) : WithTop ℝ := if p.roots.Nodup then
  ((p.roots.toFinset ×ˢ p.roots.toFinset).filter (fun v ↦ v.1 < v.2)).inf
    (fun v ↦ ((v.2 - v.1 : ℝ) : WithTop ℝ)) else 0

namespace RieszMesh
private lemma mesh_nonneg (p : ℝ[X]) : 0 ≤ p.realRootMesh := by
  rw [realRootMesh]; split_ifs
  · apply Finset.le_inf_iff.mpr; intro v hv
    exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (mem_filter.mp hv).2.le)
  · rfl

private lemma mesh_le {p : ℝ[X]} (simple : p.roots.Nodup) {a b : ℝ} (ha : a ∈ p.roots)
    (hb : b ∈ p.roots) (ab : a < b) : p.realRootMesh ≤ ((b - a : ℝ) : WithTop ℝ) := by
  rw [realRootMesh, ite_eq_left simple]
  apply inf_le (b := (a, b)); exact mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using ha,
    by simpa using hb⟩, ab⟩

-- Pair each term except the first in the second sum with its predecessor in the first sum.
-- The unmatched endpoints give strict improvement even when all input gaps are equal.
private lemma successive_gap {n : ℕ} (x : Fin (n + 2 + 1) → ℝ) (y : Fin (n + 2) → ℝ)
    (ordered : StrictMono x) (inter : ∀ i, x i.castSucc < y i ∧ y i < x i.succ)
    (crit : ∀ i, ∑ k, 1 / (y i - x k) = 0) (δ : ℝ)
    (sep : ∀ k : Fin (n + 2), δ ≤ x k.succ - x k.castSucc) (i : Fin (n + 1)) :
    δ < y i.succ - y i.castSucc := by
  by_contra! close
  let a := y i.castSucc
  let b := y i.succ
  have terms (k : Fin (n + 2)) : 1 / (a - x k.castSucc) ≤ 1 / (b - x k.succ) := by
    have le : b - x k.succ ≤ a - x k.castSucc := by dsimp [a, b]; linarith [sep k]
    by_cases left : k ≤ i.castSucc
    · apply one_div_le_one_div_of_le _ le
      have order : k.succ ≤ i.succ.castSucc := by
        change k.val + 1 ≤ i.val + 1; exact Nat.succ_le_succ left
      exact sub_pos.mpr ((ordered.monotone order).trans_lt (inter i.succ).1)
    · apply one_div_le_one_div_of_neg_of_le _ le
      have order : i.castSucc.succ ≤ k.castSucc := by
        change i.val + 1 ≤ k.val; exact lt_of_not_ge left
      exact sub_neg.mpr ((inter i.castSucc).2.trans_le (ordered.monotone order))
  have pos : 0 < 1 / (b - x 0) := one_div_pos.mpr (sub_pos.mpr
    ((ordered.monotone (Fin.zero_le _)).trans_lt (inter i.succ).1))
  have neg : 1 / (a - x (Fin.last (n + 2))) < 0 := one_div_neg.mpr (sub_neg.mpr
    ((inter i.castSucc).2.trans_le (ordered.monotone (Fin.le_last _))))
  have h₁ := crit i.castSucc; have h₂ := crit i.succ
  rw [Fin.sum_univ_castSucc] at h₁; rw [Fin.sum_univ_succ] at h₂
  change (∑ k : Fin (n + 2), 1 / (a - x k.castSucc)) + _ = 0 at h₁
  change 1 / (b - x 0) + (∑ k : Fin (n + 2), 1 / (b - x k.succ)) = 0 at h₂
  linarith [sum_le_sum (s := univ) fun k _ ↦ terms k]

private lemma strict {p : ℝ[X]} {n : ℕ} (deg : p.natDegree = n + 2 + 1) (sp : p.Splits)
    (simple : p.roots.Nodup) : p.realRootMesh < p.derivative.realRootMesh := by
  classical
  have pn := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have dn := derivative_ne_zero.mpr (show p.natDegree ≠ 0 by omega)
  have card : p.roots.toFinset.card = n + 2 + 1 := by
    rw [Multiset.toFinset_card_of_nodup simple, ← sp.natDegree_eq_card_roots, deg]
  let emb := p.roots.toFinset.orderEmbOfFin card
  let x : Fin (n + 2 + 1) → ℝ := emb
  have mono : StrictMono x := emb.strictMono
  have xm (k) : x k ∈ p.roots := Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ _ _)
  have xe : univ.val.map x = p.roots := by
    have h := congrArg Finset.val (map_orderEmbOfFin_univ _ card)
    rw [map_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr simple] at h
    exact h
  have rolle (i : Fin (n + 2)) :
      ∃ v, (x i.castSucc < v ∧ v < x i.succ) ∧ v ∈ p.derivative.roots := by
    obtain ⟨v, hv, h⟩ := exists_deriv_eq_zero (mono (Fin.castSucc_lt_succ)) p.continuousOn
      ((isRoot_of_mem_roots (xm i.castSucc)).eq_zero.trans
        (isRoot_of_mem_roots (xm i.succ)).eq_zero.symm)
    refine ⟨v, hv,(mem_roots dn).mpr ?_⟩; rwa [p.deriv] at h
  choose y inter dy using rolle
  have ym : StrictMono y := by
    intro i j ij; have le : i.succ ≤ j.castSucc := by exact ij
    exact (inter i).2.trans_le (mono.monotone le) |>.trans (inter j).1
  have nd : (univ.val.map y).Nodup := Multiset.Nodup.map ym.injective univ.nodup
  have ye : univ.val.map y = p.derivative.roots := by
    apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd).mpr ?_)
    · simpa [natDegree_derivative, deg] using p.derivative.card_roots'
    · intro v hv; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv; exact dy i
  have notroot (i) : p.eval (y i) ≠ 0 := by
    intro zero; have mem := (mem_roots pn).mpr zero; rw [← xe] at mem
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp mem
    by_cases le : k ≤ i.castSucc
    · exact (not_lt_of_ge (hk ▸ mono.monotone le)) (inter i).1
    · have ge : i.succ ≤ k := by exact lt_of_not_ge le
      exact (not_lt_of_ge (hk ▸ mono.monotone ge)) (inter i).2
  have crit (i) : ∑ k, 1 / (y i - x k) = 0 := by
    have h := sp.eval_derivative_div_eval_of_ne_zero (notroot i)
    rw [(isRoot_of_mem_roots (dy i)).eq_zero, zero_div, ← xe, Multiset.map_map] at h
    exact h.symm
  have first := mesh_le simple (xm (0 : Fin (n + 2)).castSucc)
    (xm (0 : Fin (n + 2)).succ) (mono Fin.castSucc_lt_succ)
  obtain ⟨δ, dmesh⟩ := WithTop.ne_top_iff_exists.mp (first.trans_lt (WithTop.coe_lt_top _)).ne
  have sep (k : Fin (n + 2)) : δ ≤ x k.succ - x k.castSucc := by
    apply WithTop.coe_le_coe.mp; rw [dmesh]
    exact mesh_le simple (xm _) (xm _) (mono (Fin.castSucc_lt_succ))
  rw [← dmesh, realRootMesh, ite_eq_left (ye ▸ nd)]
  apply (Finset.lt_inf_iff (WithTop.coe_lt_top δ)).mpr; intro v hv
  obtain ⟨⟨ha, hb⟩, ab⟩ := (mem_filter.mp hv).imp_left mem_product.mp
  rw [Multiset.mem_toFinset, ← ye] at ha hb
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp ha; obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hb
  have ij : i < j := ym.lt_iff_lt.mp (hi ▸ hj ▸ ab)
  let k : Fin (n + 1) := ⟨i.val, by omega⟩
  have ik : k.castSucc = i := Fin.ext rfl
  have kj : k.succ ≤ j := by exact ij
  apply WithTop.coe_lt_coe.mpr
  have gap := successive_gap x y mono inter crit δ sep k
  rw [ik] at gap; change δ < v.2 - v.1; rw [← hi, ← hj]; linarith [ym.monotone kj]

end RieszMesh

open RieszMesh in
/-- **M. Riesz's mesh theorem.** If $p$ is real-rooted of degree at least three, then $p'$ is
real-rooted and its mesh is at least that of $p$. If all roots of $p$ are simple, the inequality
is strict.

Source: O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite–Poulain theorems for linear finite
difference operators*, Constr. Approx. 52 (2020), 357–393,
[DOI](https://doi.org/10.1007/s00365-020-09507-0), read in
[arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1), §4, Theorem 4.7, p. 17. They credit
the theorem to M. Riesz (1925) and an elementary proof to A. Stoyanoff [29] (not read). -/
theorem riesz_realRootMesh_derivative (p : ℝ[X]) (hd : 3 ≤ p.natDegree) (sp : p.Splits) :
    p.derivative.Splits ∧ p.realRootMesh ≤ p.derivative.realRootMesh ∧
      (p.roots.Nodup → p.realRootMesh < p.derivative.realRootMesh) := by
  have ds : p.derivative.Splits := by
    apply splits_iff_card_roots.mpr (le_antisymm p.derivative.card_roots' ?_)
    have h := p.card_roots_le_derivative
    rw [← sp.natDegree_eq_card_roots] at h; rw [natDegree_derivative]; omega
  have st : p.roots.Nodup → _ := fun simple ↦ strict (n := p.natDegree - 3) (by omega) sp simple
  refine ⟨ds, ?_, st⟩; by_cases simple : p.roots.Nodup
  · exact (st simple).le
  · simpa [realRootMesh, simple] using mesh_nonneg p.derivative

end Polynomial
