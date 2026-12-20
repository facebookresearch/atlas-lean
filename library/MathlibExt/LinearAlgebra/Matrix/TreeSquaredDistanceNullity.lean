/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-two vertices and the kernel of the squared-distance matrix

For every degree-two vertex $v$ of a tree, the squared-distance matrix sends the Laplacian
column $Le_v$ to the same constant vector. Subtracting the column at one fixed degree-two vertex
therefore gives kernel vectors. These differences are independent because the Laplacian of a
connected graph is injective on rational vectors whose coordinates sum to zero.
-/

open Matrix SimpleGraph Finset LinearMap Module

namespace SquareTree

private noncomputable abbrev delta {V : Type*} (G : SimpleGraph V) : Matrix V V ℚ :=
  Matrix.of fun i j ↦ (G.dist i j : ℚ) ^ 2

private abbrev e {V : Type*} [DecidableEq V] (v : V) : V → ℚ := Pi.single v 1

private lemma path_length {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u i : V} {p : G.Walk u i} (hp : p.IsPath) : p.length = G.dist i u := by
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  have heq : p = q := Subtype.mk.inj <|
    (hT.isAcyclic.subsingleton_path u i).elim ⟨p, hp⟩ ⟨q, hq⟩
  exact (congrArg Walk.length heq).trans (hlen.trans G.dist_comm)

/- The first step toward the root decreases the distance; every other step increases it. -/
private lemma neighbor_steps {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {i v : V} (hne : i ≠ v) : ∃ a, G.Adj v a ∧ G.dist i v = G.dist i a + 1 ∧
      ∀ b, G.Adj v b → b ≠ a → G.dist i b = G.dist i v + 1 := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v i
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ a _ hva q =>
    have hq := (Walk.cons_isPath_iff hva q).mp hp |>.1
    have hlen := path_length hT hp
    refine ⟨a, hva, ?_, ?_⟩
    · rw [← hlen, Walk.length_cons, path_length hT hq]
    · intro b hvb hba
      have hnot : b ∉ (q.cons hva).support := fun hb ↦
        hba ((hT.isAcyclic.eq_snd_of_adj_start hp hvb hb).trans (Walk.snd_cons q hva))
      have hext := (Walk.cons_isPath_iff hvb.symm (q.cons hva)).mpr ⟨hp, hnot⟩
      rw [← path_length hT hext, Walk.length_cons, hlen]

/- The column at a degree-two vertex of the squared-distance matrix times the Laplacian. -/
private theorem column_const {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hT : G.IsTree) (v : V) (hv : G.degree v = 2) :
    delta G *ᵥ ((G.lapMatrix ℚ) *ᵥ e v) = fun _ ↦ (-2 : ℚ) := by
  rw [Matrix.mulVec_mulVec, e, Matrix.mulVec_single_one]
  funext i
  change ((delta G i) ᵥ* G.lapMatrix ℚ) v = -2
  rw [← G.isSymm_lapMatrix ℚ, Matrix.vecMul_transpose, G.lapMatrix_mulVec_apply']
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp
    ((G.card_neighborFinset_eq_degree v).trans hv)
  have hx : G.Adj v x := (G.mem_neighborFinset v x).mp (by simp [hpair])
  have hy : G.Adj v y := (G.mem_neighborFinset v y).mp (by simp [hpair])
  rw [hpair, Finset.sum_pair hxy]
  change (G.dist i v : ℚ) ^ 2 - (G.dist i x : ℚ) ^ 2 +
    ((G.dist i v : ℚ) ^ 2 - (G.dist i y : ℚ) ^ 2) = -2
  by_cases hi : i = v
  · subst i
    norm_num [dist_eq_one_iff_adj.mpr hx, dist_eq_one_iff_adj.mpr hy]
  · obtain ⟨a, ha, hnear, hfar⟩ := neighbor_steps hT hi
    have ha' := (G.mem_neighborFinset v a).mpr ha
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl
    · rw [hfar y hy hxy.symm, hnear]
      push_cast
      ring
    · rw [hfar x hx hxy, hnear]
      push_cast
      ring

private theorem lap_injective_on_zero_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (b : V) (y : V → ℚ)
    (hL : G.lapMatrix ℚ *ᵥ y = 0) (hs : ∑ v, y v = 0) : y = 0 := by
  classical
  have he : (G.lapMatrix ℚ).toLinearMap₂' ℚ y y = 0 := by
    rw [Matrix.toLinearMap₂'_apply', hL, dotProduct_zero]
  have hc (v : V) : y v = y b :=
    (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℚ y).mp he v b (hG v b)
  have hn : (Fintype.card V : ℚ) ≠ 0 := by
    have : Nonempty V := ⟨b⟩
    exact_mod_cast Fintype.card_ne_zero
  have hz : (Fintype.card V : ℚ) * y b = 0 := by
    simpa only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  funext v
  exact (hc v).trans ((mul_eq_zero.mp hz).resolve_left hn)

private theorem bound_from_columns {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (S : Finset V) (b : V) (hb : b ∈ S)
    (hcol : ∀ v ∈ S, delta G *ᵥ ((G.lapMatrix ℚ) *ᵥ e v) = fun _ ↦ (-2 : ℚ)) :
    S.card - 1 ≤ Module.finrank ℚ (LinearMap.ker (delta G).mulVecLin) := by
  classical
  let T := S.erase b
  let diff (v : T) : V → ℚ := e v.val - e b
  let U : (T → ℚ) →ₗ[ℚ] (V → ℚ) := ∑ v : T, (LinearMap.proj v).smulRight (diff v)
  have hu (c : T → ℚ) : U c = ∑ v : T, c v • diff v := by
    simp only [U, LinearMap.sum_apply, smulRight_apply, proj_apply]
  have hzeroSum (c : T → ℚ) : ∑ j : V, U c j = 0 := by
    simp only [hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    rw [← Finset.mul_sum]
    simp [diff, e, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  have hread (c : T → ℚ) (j : T) : U c j.val = c j := by
    have hj := (Finset.mem_erase.mp j.property).1
    simp only [hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diff, Pi.sub_apply]
    rw [Finset.sum_eq_single j]
    · simp [e, hj]
    · intro v _ hv
      have hne : j.val ≠ v.val := fun he ↦ hv (Subtype.ext he.symm)
      simp [e, hne, hj]
    · simp
  let L := (G.lapMatrix ℚ).mulVecLin
  let D := (delta G).mulVecLin
  have hdiff (v : T) : D (L (diff v)) = 0 := by
    change delta G *ᵥ (G.lapMatrix ℚ *ᵥ (e v.val - e b)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hcol _ (Finset.mem_of_mem_erase v.property),
      hcol b hb, sub_self]
  let f : (T → ℚ) →ₗ[ℚ] D.ker := (L.comp U).codRestrict D.ker (by
    intro c
    change D (L (U c)) = 0
    simp [hu, map_sum, hdiff])
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro c hc
    have hy : G.lapMatrix ℚ *ᵥ U c = 0 := congrArg Subtype.val hc
    have hz := lap_injective_on_zero_sum G hG b (U c) hy (hzeroSum c)
    funext j
    exact (hread c j).symm.trans (congrFun hz j.val)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, T,
    Finset.card_erase_of_mem hb] using LinearMap.finrank_le_finrank_of_injective hf

end SquareTree

open SquareTree in
/-- **Nullity from degree-two vertices of a tree.** Let $G$ be a finite unweighted tree with
$k\ge2$ vertices of degree two. The rational matrix with entries $\operatorname{dist}_G(i,j)^2$
has kernel of dimension at least $k-1$.

Sources: R. B. Bapat, *Squared distance matrix of a weighted tree*, Electronic Journal of Graph
Theory and Applications 7 (2019), no. 2, 301–313 ([DOI](https://doi.org/10.5614/ejgta.2019.7.2.8)),
read in [arXiv:1810.06182v1, Corollary 10, p. 10](https://arxiv.org/pdf/1810.06182v1#page=10),
states singularity when a weighted tree has at least two degree-two vertices. R. B. Bapat and
S. Sivasubramanian, *Squared distance matrix of a tree: inverse and inertia*, Linear Algebra Appl.
491 (2016), 328–342, Theorem 20 (not read; unverified), gives the multiplicity of the eigenvalue $0$
as $k-1$ when $k\ge1$; this declaration states the lower bound. -/
public theorem SimpleGraph.IsTree.degreeTwoCard_sub_one_le_finrank_ker_sqDist {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hk : 2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = 2).card) :
    (Finset.univ.filter fun v : V ↦ G.degree v = 2).card - 1 ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.of fun i j ↦ (G.dist i j : ℚ) ^ 2).mulVecLin) := by
  classical
  let S := Finset.univ.filter fun v : V ↦ G.degree v = 2
  have hpos : 0 < S.card := lt_of_lt_of_le (by norm_num : 0 < 2) hk
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact bound_from_columns G hT.connected S b hb fun v hv ↦ column_const G hT v (mem_filter.mp hv).2
