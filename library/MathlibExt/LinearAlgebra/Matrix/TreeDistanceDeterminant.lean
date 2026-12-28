/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The determinant of the distance matrix of a tree

Adding a scalar to every entry makes the leaf-deletion recurrence close: deleting a leaf from
a tree with at least two vertices multiplies the shifted determinant of the remaining tree by
$-2$ and increases its shift by $1/2$. The resulting determinant depends only on the vertex count.
-/

open SimpleGraph Matrix Finset

namespace TreeDet

private noncomputable def shifted {V : Type*} (G : SimpleGraph V) (t : ℚ) : Matrix V V ℚ :=
  Matrix.of fun i j ↦ (G.dist i j : ℚ) + t

private noncomputable def splitLeaf {V : Type*} (u : V) : Unit ⊕ {v : V // v ≠ u} ≃ V := by
  classical
  exact
    { toFun := Sum.elim (fun _ ↦ u) Subtype.val
      invFun := fun v ↦ if h : v = u then Sum.inl () else Sum.inr ⟨v, h⟩
      left_inv := by
        rintro (a | b)
        · cases a; simp
        · simp [b.property]
      right_inv := by
        intro v
        by_cases h : v = u <;> simp [h] }

private abbrev augment {α : Type*} (D : Matrix α α ℚ) (v : α) (t : ℚ) :
    Matrix (Unit ⊕ α) (Unit ⊕ α) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ t) (Matrix.of fun _ j ↦ D v j + 1)
    (Matrix.of fun i _ ↦ D i v + 1) D

private abbrev border {α : Type*} (D : Matrix α α ℚ) : Matrix (Unit ⊕ α) (Unit ⊕ α) ℚ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ -2) (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ 1) D

private theorem prune_leaf {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) (hT : G.IsTree) :
    ∃ (u : V) (v : {x : V // x ≠ u}), (G.induce ({u}ᶜ : Set V)).IsTree ∧
      (∀ a b : {x : V // x ≠ u}, G.dist a.val b.val = (G.induce ({u}ᶜ : Set V)).dist a b) ∧
      (∀ a : {x : V // x ≠ u}, G.dist u a.val = G.dist v.val a.val + 1) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨v, huv, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  have hc := hT.connected.induce_compl_singleton_of_degree_eq_one hu
  refine ⟨u, ⟨v, huv.ne.symm⟩, ⟨hc, hT.isAcyclic.induce _⟩, ?_, ?_⟩
  · intro a b
    obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist a.val b.val
    obtain ⟨q, hq, hqlen⟩ := hc.exists_path_of_dist a b
    let e : G.induce ({u}ᶜ : Set V) ↪g G := .induce _
    have heq : p = q.map e.toHom := Subtype.mk.inj <|
      (hT.isAcyclic.subsingleton_path a.val b.val).elim ⟨p, hp⟩ ⟨_, hq.map e.injective⟩
    exact hplen.symm.trans <| (congrArg Walk.length heq).trans <|
      (Walk.length_map e.toHom q).trans hqlen
  · intro a
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u a.val
    have hn : ¬p.Nil := Walk.not_nil_of_ne a.property.symm
    have hs : p.snd = v := huniq _ (p.adj_snd hn)
    have ht : p.tail.length = G.dist p.snd a.val :=
      length_eq_dist_of_subwalk hp (Walk.isSubwalk_drop p 1)
    calc G.dist u a.val = p.tail.length + 1 := hp.symm.trans (Walk.length_tail_add_one hn).symm
      _ = G.dist v a.val + 1 := by rw [ht, hs]

private theorem det_augment_eq_border {α : Type*} [Fintype α] [DecidableEq α]
    (D : Matrix α α ℚ) (v : α) (t : ℚ) (h : D v v = t) :
    (augment D v t).det = (border D).det := by
  let leaf : Unit ⊕ α := .inl ()
  let parent : Unit ⊕ α := .inr v
  have hne : leaf ≠ parent := Sum.inl_ne_inr
  let A := augment D v t
  let B := A.updateRow leaf (A leaf + (-1 : ℚ) • A parent)
  let C := B.updateCol leaf (fun k ↦ B k leaf + (-1 : ℚ) • B k parent)
  calc
    A.det = B.det := (Matrix.det_updateRow_add_smul_self A hne (-1)).symm
    _ = C.det := (Matrix.det_updateCol_add_smul_self B hne (-1)).symm
    _ = (border D).det := by
      congr 1
      apply Matrix.ext
      rintro (⟨⟩ | i) (⟨⟩ | j)
      · change t + -1 * (D v v + 1) + -1 * (D v v + 1 + -1 * D v v) = -2
        rw [h]
        ring
      · change D v j + 1 + -1 * D v j = 1
        ring
      · change D i v + 1 + -1 * D i v = 1
        ring
      · rfl

private theorem det_border {α : Type*} [Fintype α] [DecidableEq α] (D : Matrix α α ℚ) :
    (border D).det = (-2 : ℚ) * (Matrix.of fun i j ↦ D i j + 1 / 2).det := by
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ ↦ -2
  let E : Matrix Unit Unit ℚ := Matrix.of fun _ _ ↦ -(1 / 2)
  let B : Matrix Unit α ℚ := Matrix.of fun _ _ ↦ 1
  let C : Matrix α Unit ℚ := Matrix.of fun _ _ ↦ 1
  let : Invertible A :=
    { invOf := E
      invOf_mul_self := by ext ⟨⟩ ⟨⟩; norm_num [Matrix.mul_apply, E, A]
      mul_invOf_self := by ext ⟨⟩ ⟨⟩; norm_num [Matrix.mul_apply, E, A] }
  have hSchur : D - C * E * B = Matrix.of fun i j ↦ D i j + 1 / 2 := by
    ext i j
    simp [Matrix.mul_apply, E, B, C]
  change (Matrix.fromBlocks A B C D).det = _
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique]
  change (-2 : ℚ) * (D - C * E * B).det = _
  rw [hSchur]

universe u

private lemma split_shifted {V : Type u} (G : SimpleGraph V) (u : V) (v : {a : V // a ≠ u})
    (hs : ∀ a b : {i : V // i ≠ u}, G.dist a.val b.val = (G.induce {u}ᶜ).dist a b)
    (hd : ∀ a : {i : V // i ≠ u}, G.dist u a.val = G.dist v.val a.val + 1) (t : ℚ) :
    (shifted G t).submatrix (splitLeaf u) (splitLeaf u) =
      augment (shifted (G.induce {u}ᶜ) t) v t := by
  ext (a | a) (b | b)
  · change (G.dist u u : ℚ) + t = t
    simp
  · change (G.dist u b.val : ℚ) + t = ((G.induce {u}ᶜ).dist v b : ℚ) + t + 1
    rw [hd, hs v b, Nat.cast_add, Nat.cast_one]
    ring
  · change (G.dist a.val u : ℚ) + t = ((G.induce {u}ᶜ).dist a v : ℚ) + t + 1
    rw [G.dist_comm (u := a.val) (v := u), hd, G.dist_comm (u := v.val) (v := a.val), hs a v,
      Nat.cast_add, Nat.cast_one]
    ring
  · change (G.dist a.val b.val : ℚ) + t = ((G.induce {u}ᶜ).dist a b : ℚ) + t
    rw [hs a b]

private lemma det_shift_card (k : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
      Fintype.card V = k + 1 → ∀ t : ℚ, (shifted G t).det = (-2 : ℚ) ^ k * (t + (k : ℚ) / 2) := by
  classical
  induction k with
  | zero =>
    intro V _ _ G hG hcard t
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ := hG.connected.nonempty
    rw [Matrix.det_eq_elem_of_subsingleton _ v]
    simp [shifted]
  | succ k ih =>
    intro V _ _ G hG hcard t
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, hH, hs, hd⟩ := prune_leaf G hG
    let H : SimpleGraph {x : V // x ≠ u} := G.induce ({u}ᶜ : Set V)
    have hsize : Fintype.card {x : V // x ≠ u} = k + 1 := by
      have h := Fintype.card_congr (splitLeaf u)
      rw [Fintype.card_sum, Fintype.card_unit] at h
      omega
    have hmat : (Matrix.of fun i j ↦ (shifted H t) i j + 1 / 2) = shifted H (t + 1 / 2) := by
      ext i j
      simp [shifted, add_assoc]
    calc
      (shifted G t).det = (augment (shifted H t) v t).det := by
        exact (Matrix.det_submatrix_equiv_self (splitLeaf u) (shifted G t)).symm.trans
          (congrArg Matrix.det (split_shifted G u v hs hd t))
      _ = (border (shifted H t)).det := det_augment_eq_border _ _ _ (by
        change (H.dist v v : ℚ) + t = t
        simp)
      _ = _ := by
        rw [det_border, hmat, ih H hH hsize, pow_succ, Nat.cast_succ]
        ring

end TreeDet

open TreeDet in
/-- **Graham–Pollak determinant of a tree distance matrix.** For an unweighted tree $G$ on
$n\ge 2$ vertices, let $D_{ij}$ be the ordinary graph distance between $i$ and $j$. The integer
determinant of $D$ is $-(n-1)(-2)^{n-2}$, independently of the shape of the tree.

Source: J. Cooper and G. Tauscheck, *A generalization of the Graham-Pollak tree theorem to
Steiner distance*, Discrete Mathematics 347 (2024), no. 4, article 113849
([DOI](https://doi.org/10.1016/j.disc.2023.113849)), read in
[arXiv:2306.00243v1, §1, p. 1](https://arxiv.org/pdf/2306.00243v1#page=1), recall this formula
and attribute it to Graham and Pollak. -/
public theorem SimpleGraph.IsTree.det_distMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (Matrix.of fun i j ↦ (G.dist i j : ℤ)).det =
      -((Fintype.card V : ℤ) - 1) * (-2 : ℤ) ^ (Fintype.card V - 2) := by
  let M : Matrix V V ℤ := Matrix.of fun i j ↦ (G.dist i j : ℤ)
  change M.det = _
  have hcast : (M.det : ℚ) = (shifted G 0).det := by
    rw [Int.cast_det]
    apply congrArg Matrix.det
    ext i j
    simp [M, shifted, Matrix.map_apply]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 2 := ⟨Fintype.card V - 2, by omega⟩
  apply (Int.cast_inj (α := ℚ)).mp
  rw [hcast, det_shift_card (k + 1) G hT hk 0, hk, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring
