/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! # Distinct eigenvalues forced by a unique shortest path

Only paths of minimal length contribute to the first possibly nonzero power entry, even
with signed edge weights and arbitrary diagonal entries. A unique such path rules out
cancellation. The square-free product of the spectral factors then bounds the distance.
-/

public section

open SimpleGraph Finset Polynomial

namespace Matrix
namespace UniquePathSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ}

-- A diagonal factor may leave the current vertex unchanged, so this is an upper bound
-- on the length of an actual graph walk, not an equality.
private lemma walk_of_nonzero (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0)
    {u v : V} {j : ℕ} (ne : (A ^ j) u v ≠ 0) : ∃ q : G.Walk u v, q.length ≤ j := by
  induction j generalizing u with
  | zero =>
    have eq : u = v := by by_contra h; simp [h] at ne
    subst v; exact ⟨.nil, le_rfl⟩
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply] at ne
    obtain ⟨w, _, prod⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp prod
    obtain ⟨q, len⟩ := ih b
    by_cases stay : u = w
    · subst w; exact ⟨q, len.trans (Nat.le_succ _)⟩
    · exact ⟨.cons ((graph ..).mpr ⟨stay, a⟩) q, Nat.succ_le_succ len⟩

private lemma nonzero_shortest (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0)
    {u v : V} (p : G.Walk u v) (short : p.length = G.dist u v)
    (one : ∀ q : G.Walk u v, q.length = p.length → q = p) : (A ^ p.length) u v ≠ 0 := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have least (q : G.Walk u v) : p.length + 1 ≤ q.length := short.trans_le (G.dist_le q)
    have tailDist : p.length = G.dist w v := by
      obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
      have len := least (.cons e q); simp only [Walk.length_cons] at len
      exact le_antisymm (hq ▸ Nat.le_of_succ_le_succ len) (G.dist_le p)
    have tailOne (q : G.Walk w v) (hq : q.length = p.length) : q = p := by
      have eq := one (.cons e q) (by simp [hq])
      simpa only [Walk.cons.injEq, heq_eq_eq, true_and] using eq
    rw [Walk.length_cons, pow_succ', Matrix.mul_apply, sum_eq_single w]
    · exact mul_ne_zero ((graph ..).mp e).2 (ih tailDist tailOne)
    · intro z _ zw; by_contra nz
      obtain ⟨a, b⟩ := mul_ne_zero_iff.mp nz
      obtain ⟨q, len⟩ := walk_of_nonzero graph b
      by_cases stay : u = z
      · subst z; have := least q; omega
      · let q' := Walk.cons ((graph ..).mpr ⟨stay, a⟩) q
        have hq' : q'.length = (Walk.cons e p).length :=
          le_antisymm (Nat.succ_le_succ len) (least q')
        have first := congrArg Walk.snd (one q' hq')
        exact zw ((Walk.snd_cons q _).symm.trans (first.trans (Walk.snd_cons p e)))
    · simp

private lemma degree_lower {u v : V} (d : ℕ) (hd : (A ^ d) u v ≠ 0)
    (hzero : ∀ j < d, (A ^ j) u v = 0) (p : ℝ[X]) (mon : p.Monic) (ann : aeval A p = 0) :
    d + 1 ≤ p.natDegree := by
  by_contra! lt
  let q := p * X ^ (d - p.natDegree)
  have degree : q.natDegree = d := by dsimp only [q]; rw [natDegree_mul_X_pow _ mon.ne_zero]; omega
  have lc : q.coeff d = 1 := degree ▸ (mon.mul (monic_X_pow _)).coeff_natDegree
  have zero : aeval A q = 0 := by simp [q, ann]
  rw [aeval_eq_sum_range, degree, sum_range_succ] at zero
  have entry := congrArg (fun B : Matrix V V ℝ ↦ B u v) zero
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lc,
    one_mul, Matrix.zero_apply] at entry
  have small : (∑ j ∈ range d, q.coeff j * (A ^ j) u v) = 0 :=
    sum_eq_zero fun j hj ↦ by rw [hzero _ (mem_range.mp hj), mul_zero]
  rw [small, zero_add] at entry; exact hd entry

private lemma spectral_polynomial (sym : A.IsSymm) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = A.charpoly.roots.toFinset.card ∧ aeval A p = 0 := by
  classical
  have herm : A.IsHermitian := by ext i j; exact sym.apply i j
  let s := A.charpoly.roots.toFinset
  let p := ∏ a ∈ s, (X - C a)
  have ev (i : V) : herm.eigenvalues i ∈ s := by
    change _ ∈ A.charpoly.roots.toFinset; rw [herm.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  refine ⟨p, monic_prod_X_sub_C id s, natDegree_finsetProd_X_sub_C_eq_card s id, ?_⟩
  let D := Matrix.diagonalAlgHom (n := V) (α := ℝ) ℝ
  let U := Unitary.conjStarAlgAut ℝ _ herm.eigenvectorUnitary
  have diag : A = U (D herm.eigenvalues) := herm.spectral_theorem
  have vanish : aeval herm.eigenvalues p = 0 := by
    funext i; rw [aeval_fn_apply]; change (aeval (herm.eigenvalues i)) (∏ a ∈ s, (X - C a)) = 0
    rw [map_prod]; exact prod_eq_zero (ev i) (by simp)
  rw [diag, aeval_algHom_apply, aeval_algHom_apply, vanish, map_zero, map_zero]

end UniquePathSpectrum

open UniquePathSpectrum in
/-- **A unique shortest path forces distinct eigenvalues.**
Let $A$ be a real symmetric matrix and let $G$ join distinct vertices exactly when their
matrix entry is nonzero. If $u,v$ are at distance $d$ and their shortest path is unique,
then $A$ has at least $d+1$ distinct eigenvalues. The diagonal entries and edge signs are free.

Source: B. Ahmadi, F. Alinaghipour, M. S. Cavers, S. Fallat, K. Meagher and S. Nasserasr,
*Minimum number of distinct eigenvalues of graphs*, Electronic Journal of Linear Algebra 26
(2013), 673–691, doi:10.13001/1081-3810.1679, §3, Theorem 3.2, pp. 676–677
(https://journals.uwyo.edu/index.php/ela/article/download/1293/1293). The source states the
bound for connected graphs as a minimum over compatible matrices. For an individual matrix,
the proof here needs only reachability of the specified pair; the case $u=v$ is included. -/
theorem dist_add_one_le_card_eigenvalues_of_unique_shortest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Matrix V V ℝ) (sym : A.IsSymm)
    (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0) (u v : V)
    (unique : ∃! p : G.Walk u v, p.length = G.dist u v) :
    G.dist u v + 1 ≤ A.charpoly.roots.toFinset.card := by
  obtain ⟨p, short, one⟩ := unique
  obtain ⟨f, mon, deg, ann⟩ := spectral_polynomial sym
  rw [← deg]; refine degree_lower (u := u) (v := v) _ ?_ ?_ f mon ann
  · rw [← short]; exact nonzero_shortest graph p short fun q hq ↦ one q (hq.trans short)
  · intro j hj; by_contra ne; obtain ⟨q, hq⟩ := walk_of_nonzero graph ne
    exact (not_le_of_gt hj) ((G.dist_le q).trans hq)

/-- **Tree diameter bounds the number of distinct eigenvalues from below.**
Every real symmetric matrix whose nonzero off-diagonal graph is a tree $G$ has at least
$\operatorname{diam}(G)+1$ distinct eigenvalues, with no restriction on its diagonal.

Source: B. Ahmadi, F. Alinaghipour, M. S. Cavers, S. Fallat, K. Meagher and S. Nasserasr,
*Minimum number of distinct eigenvalues of graphs*, Electronic Journal of Linear Algebra 26
(2013), 673–691, doi:10.13001/1081-3810.1679, §3, Corollary 3.5, p. 677
(https://journals.uwyo.edu/index.php/ela/article/download/1293/1293). The authors also point
to work of Leal Duarte and Johnson and of Kim and Shader for other proofs of the tree bound. -/
theorem diam_add_one_le_card_eigenvalues_of_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (tree : G.IsTree) (A : Matrix V V ℝ) (sym : A.IsSymm)
    (graph : ∀ i j, G.Adj i j ↔ i ≠ j ∧ A i j ≠ 0) :
    G.diam + 1 ≤ A.charpoly.roots.toFinset.card := by
  let _ := tree.connected.nonempty
  obtain ⟨u, v, uv⟩ := G.exists_dist_eq_diam
  rw [← uv]; apply dist_add_one_le_card_eigenvalues_of_unique_shortest G A sym graph
  obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist u v
  refine ⟨p, len, fun q hq ↦ ?_⟩
  exact Subtype.mk.inj (tree.isAcyclic.subsingleton_path u v |>.elim
    (⟨q, q.isPath_of_length_eq_dist hq⟩ : G.Path u v) ⟨p, hp⟩)

end Matrix
