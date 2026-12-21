/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The exact Laplacian spectrum of threshold graphs

In a creation order the later endpoint decides adjacency. The constant vector and one
prefix contrast per subsequent vertex form a common eigenbasis. Sorting the resulting
integer eigenvalues gives exactly the conjugate degrees, not just their majorization.
-/
namespace SimpleGraph.ThresholdLaplacian
open Finset Matrix Polynomial Module
open scoped BigOperators

/-- **Graph from a threshold creation word.** Vertex `j` joins all earlier vertices when
its bit is true and none when false. Bit zero and bits beyond the vertex set are ignored.

Source: Ke, Haemers and Van Mieghem, [*The Laplacian matrix of weighted threshold graphs*, §1, pp. 1–2](https://arxiv.org/pdf/2506.16839v1#page=1), unweighted specialization. -/
@[expose] public def graph (b : ℕ → Bool) (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ b (max i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, max_comm i.val j.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Decidable creation-word adjacency.** Checking distinctness and the later bit suffices.

Source: Ke et al., [§1, equation (1), p. 2](https://arxiv.org/pdf/2506.16839v1#page=2). -/
public instance graphDecidable (b : ℕ → Bool) (n : ℕ) : DecidableRel (graph b n).Adj :=
    fun i j => inferInstanceAs (Decidable (i ≠ j ∧ b (max i.val j.val) = true))

/-- **Prefix contrast eigenvectors.** Index zero gives the all-ones vector. At index
`j>0`, the entries before `j` are one, the diagonal entry is `−j`, and all later entries
are zero. These are unnormalized and independent of the creation word.

Source: Ke et al., [Lemma 3, equation (11), p. 5](https://arxiv.org/pdf/2506.16839v1#page=5), with zero-based vertex indices. -/
@[expose] public def contrast {n : ℕ} (j i : Fin n) : ℝ :=
    if j.val = 0 ∨ i.val < j.val then 1 else if i = j then -(j.val : ℝ) else 0

/-- **Eigenvalue in creation order.** At index `0` the value is `0`. At an index `j>0` it is
`j+1` if bit `j` is true and `0` otherwise, plus the number of later indices `i<n` whose bit is
true.

Source: Ke et al., [Theorem 2, equation (13), p. 6](https://arxiv.org/pdf/2506.16839v1#page=6), weights specialized to zero or one. -/
@[expose] public def value (b : ℕ → Bool) {n : ℕ} (j : Fin n) : ℕ := if j.val = 0 then 0 else
    (if b j.val then j.val + 1 else 0) + (∑ i : Fin n, if j < i ∧ b i.val = true then 1 else 0)

private lemma old {n : ℕ} (b : ℕ → Bool) (i j : Fin n) : (graph b
    (n + 1)).Adj i.castSucc j.castSucc ↔ (graph b n).Adj i j := by
  simp [graph]

private lemma new {n : ℕ} (b : ℕ → Bool) (i : Fin n) : (graph b (n + 1)).Adj i.castSucc
    (Fin.last n) ↔ b n = true := by
  simp [graph, Fin.castSucc_ne_last]

private lemma degree_old {n : ℕ} (b : ℕ → Bool) (i : Fin n) : (graph b
    (n + 1)).degree i.castSucc = (graph b n).degree i + (if b n then 1 else 0) := by
  have sumdeg {m} (v : Fin m) : (graph b m).degree v =
    ∑ j : Fin m, if (graph b m).Adj v j then 1 else 0 := (graph b m).degree_eq_sum_if_adj v
  rw [sumdeg, Fin.sum_univ_castSucc, sumdeg]; simp only [old, new]

private lemma degree_new (n : ℕ) (b : ℕ → Bool) : (graph b (n + 1)).degree
    (Fin.last n) = if b n then n else 0 := by
  have eq := (graph b (n + 1)).degree_eq_sum_if_adj (R := ℕ) (Fin.last n)
  rw [Fin.sum_univ_castSucc] at eq
  simpa [adj_comm (G := graph b (n + 1)) (u := Fin.last n), new] using eq

private lemma value_old {n : ℕ} (b : ℕ → Bool) (j : Fin n) (nz : j.val ≠ 0) :
    value b j.castSucc = value b j + (if b n then 1 else 0) := by
  simp only [value, Fin.val_castSucc, nz, ite_false, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last, add_assoc]

private lemma value_new (n : ℕ) (b : ℕ → Bool) (nz : n ≠ 0) : value b
    (Fin.last n) = if b n then n + 1 else 0 := by
  simp [value, nz, not_lt_of_ge (Fin.le_last _)]

private lemma contrast_old {n : ℕ} (i j : Fin n) :
    contrast j.castSucc i.castSucc = contrast j i := by
  simp [contrast]

private lemma contrast_end {n : ℕ} (j : Fin n) (nz : j.val ≠ 0) : contrast j.castSucc
    (Fin.last n) = 0 := by
  simp [contrast, nz, (Fin.castSucc_ne_last j).symm, not_lt_of_ge j.isLt.le]

private lemma contrast_last_old {n : ℕ} (i : Fin n) : contrast (Fin.last n) i.castSucc = 1 := by
  simp [contrast, i.isLt]

private lemma contrast_last_diag (n : ℕ) (nz : n ≠ 0) : contrast (Fin.last n) (Fin.last n)=-(n :
    ℝ) := by
  simp [contrast, nz]

private lemma sum_contrast {n : ℕ} (j : Fin n) (nz : j.val ≠ 0) : ∑ i : Fin n, contrast j i = 0 :=
    by
  have e (i : Fin n) : contrast j i = (if i.val < j.val then 1 else 0) + (if i =
    j then -(j.val : ℝ) else 0) := by
    by_cases h : i = j <;> simp [contrast, nz, h]
  have card : (univ.filter (fun i : Fin n => i < j)).card = j.val := by
    change (univ.filter (fun i : Fin n => i.val < j.val)).card = _
    rw [Fin.card_filter_val_lt]; omega
  simp_rw [e]; rw [sum_add_distrib]; simp [sum_boole, card]

private lemma lap_row {n : ℕ} (b : ℕ → Bool) (v : Fin n → ℝ) (i : Fin n) :
    ((graph b n).lapMatrix ℝ *ᵥ v) i = ∑ t, if (graph b n).Adj i t then v i - v t else 0 := by
  rw [lapMatrix_mulVec_apply', neighborFinset_eq_filter, sum_filter]

/-- **Creation-order Laplacian eigenpairs.** For every `j`, the real Laplacian of `graph b n`
maps `contrast j` to `value b j` times `contrast j`. This includes the zero eigenvalue on the
all-ones vector even for disconnected graphs.

Source: Ke et al., [Lemma 3 and Theorem 2, pp. 5–6](https://arxiv.org/pdf/2506.16839v1#page=5), unweighted case. -/
public theorem eigenpair (b : ℕ → Bool) {n : ℕ} (j : Fin n) :
    (graph b n).lapMatrix ℝ *ᵥ contrast j = (value b j : ℝ) • contrast j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    by_cases z : j.val = 0
    · have cj : contrast j = (1 : Fin (n + 1) → ℝ) := by ext i; simp [contrast, z]
      simp [cj, value, z, lapMatrix_mulVec_one_eq_zero]
    revert z; refine Fin.lastCases ?_ (fun k => ?_) j
    · intro nz
      change n ≠ 0 at nz
      ext i
      rw [lap_row, Fin.sum_univ_castSucc, Pi.smul_apply, value_new n b nz]
      refine Fin.lastCases ?_ (fun t => ?_) i
      · simp only [contrast_last_diag n nz, contrast_last_old, smul_eq_mul]
        have rev (k : Fin n) : (graph b (n + 1)).Adj (Fin.last n) k.castSucc ↔ b n = true :=
          (graph b (n + 1)).adj_comm .. |>.trans (new b k)
        cases hb : b n <;> simp [rev, hb]; ring
      · simp only [contrast_last_old, contrast_last_diag n nz, sub_self, ite_self, sum_const_zero,
          zero_add, new]
        cases b n <;> simp; ring
    · intro nz; change k.val ≠ 0 at nz; have prev (i : Fin n) := congrFun (ih k) i
      ext i
      rw [lap_row, Fin.sum_univ_castSucc, Pi.smul_apply, value_old b k nz]
      refine Fin.lastCases ?_ (fun t => ?_) i
      · have rev (a : Fin n) : (graph b (n + 1)).Adj (Fin.last n) a.castSucc ↔ b n = true :=
          (graph b (n + 1)).adj_comm .. |>.trans (new b a)
        cases hb : b n <;> simp [rev, hb, contrast_end k nz, contrast_old, sum_contrast k nz]
      · have h := prev t; rw [lap_row, Pi.smul_apply] at h
        simp only [old, new, contrast_old, contrast_end k nz, sub_zero, h, Nat.cast_add,
          smul_eq_mul]
        cases b n <;> simp; ring

private lemma norm_pos {n : ℕ} (j : Fin n) : 0 < ∑ i : Fin n, (contrast j i) ^ 2 := by
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨j, mem_univ _, sq_pos_of_ne_zero ?_⟩; by_cases h : j.val = 0 <;> simp [contrast, h]

private lemma orth_lt {n : ℕ} {j k : Fin n} (lt : j < k) : ∑ i, contrast j i * contrast k i = 0 :=
    by
  have nz : k.val ≠ 0 := by have : j.val < k.val := lt; omega
  by_cases z : j.val = 0
  · simpa [contrast, z] using sum_contrast k nz
  · rw [← sum_contrast j z]; apply sum_congr rfl; intro i _; by_cases h : i.val < k.val
    · simp only [contrast, nz, h, or_true, ite_true, mul_one]
    · have ne : i ≠ j := by intro eq; subst i; exact h lt
      have l : ¬i.val < j.val := fun l => h (lt_trans l lt); simp [contrast, z, l, ne]

-- The later contrast is constant on the support of the earlier nonconstant one, and every
-- nonconstant contrast has coordinate sum zero.
/-- **Orthogonality of distinct threshold contrasts.** For $j\ne k$, the ordinary coordinate dot
product of `contrast j` and `contrast k` is zero.

Source: Ke et al., [Lemma 3, equation (11), p. 5](https://arxiv.org/pdf/2506.16839v1#page=5). -/
public theorem orthogonal {n : ℕ} {j k : Fin n} (ne : j ≠ k) :
    ∑ i, contrast j i * contrast k i = 0 := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact orth_lt h
  · simpa only [mul_comm] using orth_lt h

private lemma independent (n : ℕ) : LinearIndependent ℝ (@contrast n) := by
  apply Fintype.linearIndependent_iff.mpr; intro c rel j
  have dot (i : Fin n) := congrFun rel i
  have zero : ∑ k : Fin n, c k * (∑ i, contrast k i * contrast j i) = 0 := by
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro i _
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    have q := dot i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at q; rw [q, zero_mul]
  rw [sum_eq_single j] at zero
  · exact (mul_eq_zero.mp zero).resolve_right (by simpa only [sq] using (norm_pos j).ne')
  · intro k _ diff; rw [orthogonal diff, mul_zero]
  · simp

/-- **A full eigenbasis, not merely a list of roots.** In creation coordinates the basis
is precisely the all-ones vector followed by the unnormalized prefix contrasts. It remains
a basis when eigenvalues coincide.

Source: Ke et al., [Lemma 3, p. 5](https://arxiv.org/pdf/2506.16839v1#page=5). -/
public noncomputable def basis (n : ℕ) : Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' _ (independent n)
      (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- **Coordinates of the threshold eigenbasis.** This identifies the basis with the
explicit contrast formulas on the vertex set.

Source: Ke et al., [Lemma 3, equation (11), p. 5](https://arxiv.org/pdf/2506.16839v1#page=5). -/
public theorem basis_apply {n : ℕ} (j : Fin n) : basis n j = contrast j := by
  simp [basis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- **Characteristic polynomial from the creation order.** The characteristic polynomial of
the real Laplacian of `graph b n` is the product, over the creation indices `j`, of
`X - value b j`, so each creation-order eigenvalue is a root with its full multiplicity.

Source: Ke et al., [Theorem 2, equation (13), p. 6](https://arxiv.org/pdf/2506.16839v1#page=6). -/
public theorem charpoly (b : ℕ → Bool) (n : ℕ) : ((graph b n).lapMatrix ℝ).charpoly = ∏ j :
    Fin n, (X - C (value b j : ℝ)) := by
  let A := (graph b n).lapMatrix ℝ
  let B := basis n
  have diag : LinearMap.toMatrix B B A.toLin'=Matrix.diagonal (fun j => (value b j : ℝ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change B.repr (A *ᵥ basis n j) i = _
    rw [basis_apply, eigenpair, ← basis_apply]
    change B.repr ((value b j : ℝ) • B j) i = _; by_cases eq : i = j <;> simp [eq]
  change A.charpoly = _
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ B, diag, Matrix.charpoly_diagonal]

private def count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
    (univ.filter fun v => k ≤ G.degree v).card

private lemma count_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k :
    ℕ) : count G k = ∑ v, if k ≤ G.degree v then 1 else 0 := by
  simp [count, sum_boole]

private lemma count_zero (b : ℕ → Bool) (n : ℕ) : count (graph b n) n = 0 := by
  have h (v : Fin n) : ¬ n ≤ (graph b n).degree v := by
    have := (graph b n).degree_lt_card_verts v; simpa using this
  simp [count, h]

private lemma count_iso {n : ℕ} {b : ℕ → Bool} (bit : b n = false) (k : ℕ) : count (graph b
    (n + 1)) (k + 1) = count (graph b n) (k + 1) := by
  rw [count_sum, Fin.sum_univ_castSucc, count_sum]; simp [degree_old, degree_new, bit]

private lemma count_dom {n : ℕ} {b : ℕ → Bool} (bit : b n = true) {k : ℕ} (hk : k < n) : count
    (graph b (n + 1)) (k + 1) = count (graph b n) k + 1 := by
  rw [count_sum, Fin.sum_univ_castSucc, count_sum]; simp [degree_old, degree_new, bit, hk]

-- Omit the constant eigenvalue and the final conjugate degree; both are zero.

private def unsorted (b : ℕ → Bool) (n : ℕ) := List.ofFn (fun i : Fin n => value b i.succ)

private def degrees (b : ℕ → Bool) (n : ℕ) := List.ofFn (fun i : Fin n => count (graph b
    (n + 1)) (i.val + 1))

private lemma unsorted_step (b : ℕ → Bool) (n : ℕ) : unsorted b (n + 1) = (unsorted b n).map
    (fun t => t + (if b (n + 1) then 1 else 0)) ++ [if b (n + 1) then n + 2 else 0] := by
  unfold unsorted; rw [List.ofFn_succ', List.concat_eq_append, List.map_ofFn]; congr 1
  · apply congrArg List.ofFn; funext i; exact value_old b i.succ (by simp)
  · exact congrArg (fun t => [t]) (value_new (n + 1) b (by omega))

private lemma degrees_iso {b : ℕ → Bool} {n : ℕ} (bit : b (n + 1) = false) : degrees b
    (n + 1) = degrees b n ++ [0] := by
  unfold degrees; rw [List.ofFn_succ', List.concat_eq_append]; congr 1
  · apply congrArg List.ofFn; funext i; exact count_iso bit i.val
  · simp [count_iso bit, count_zero]

private lemma degrees_dom {b : ℕ → Bool} {n : ℕ} (bit : b (n + 1) = true) : degrees b (n + 1) =
    (n + 2) :: (degrees b n).map (· + 1) := by
  unfold degrees; rw [List.ofFn_succ, List.map_ofFn]; congr 1
  · change count (graph b (n + 1 + 1)) (0 + 1) = _
    rw [count_dom bit (by omega : 0 < n + 1)]; simp [count]
  · apply congrArg List.ofFn
    funext i; exact count_dom bit (k := i.val + 1) (by have := i.isLt; omega)

private lemma perm_trunc (b : ℕ → Bool) (n : ℕ) : (unsorted b n).Perm (degrees b n) := by
  induction n with
  | zero => simp [unsorted, degrees]
  | succ n ih =>
    rw [unsorted_step]; cases bit : b (n + 1) with
    | false => simpa [degrees_iso bit] using ih.append_right [0]
    | true =>
      rw [degrees_dom bit]; simp only [ite_true]
      exact ((ih.map (· + 1)).append_right [_]).trans (by simp)

-- Appending an isolated vertex adds a zero; appending a dominating vertex adds one to every old
-- conjugate degree and to every old nonconstant contrast's value, and prepends the new order.
/-- **The creation-order eigenvalues are the conjugate degrees up to permutation.** The list of
`value b j` over the creation indices `j` is a permutation of the list whose entry at zero-based
position `i` is the number of vertices of `graph b n` of degree at least `i+1`, counting every
occurrence.

Source: Ke et al., [Theorem 2, p. 6](https://arxiv.org/pdf/2506.16839v1#page=6), for the
eigenvalues in creation order, and Cai et al., [§1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2),
for the conjugate degrees. Their identification is derived here. -/
public theorem multiplicities (b : ℕ → Bool) (n : ℕ) : (List.ofFn (value b (n := n))).Perm
    (List.ofFn (fun i : Fin n => (univ.filter fun v => i.val + 1 ≤ (graph b n).degree v).card)) :=
      by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ, List.ofFn_succ' (f := fun i : Fin (n + 1) => _), List.concat_eq_append]
    change (value b (0 : Fin (n + 1)) :: unsorted b n).Perm (degrees b n ++ [count (graph b
      (n + 1)) (n + 1)])
    rw [count_zero]
    simp only [value, Fin.val_zero, ite_true]
    exact ((perm_trunc b n).cons 0).trans (by simpa using (List.perm_append_comm (l₁ :=
      [0]) (l₂ := degrees b n)))

section OriginalLabels
variable {V : Type*} {G : SimpleGraph V}

/-- **A creation order on the original graph.** A bijection `e` from the vertices onto
`0, …, n − 1` such that whenever `e x < e y`, the vertices `x` and `y` are adjacent exactly when
`b (e y)` is true. This is the isolated-or-dominating definition; it imposes no condition on
the first bit.

Source: Cai, Chen, Yang and Zhang, [*The Equality Cases for the Grone–Merris-Bai Theorem*, Definition 2.1, p. 4](https://arxiv.org/pdf/2607.23583v1#page=4). -/
@[expose] public def CreationOrder {n : ℕ} (G : SimpleGraph V) (b : ℕ → Bool) (e : V ≃ Fin n) :
    Prop := ∀ x y, e x < e y → (G.Adj x y ↔ b (e y).val = true)

/-- **Realizing a creation word on any labels.** Pulling the word graph back along a
bijection gives precisely the corresponding creation order on its new labels.

Source: Cai et al., [Definition 2.1, p. 4](https://arxiv.org/pdf/2607.23583v1#page=4), labeled construction. -/
public theorem creationOrder_comap {n} (b : ℕ → Bool) (e : V ≃ Fin n) : CreationOrder
    ((graph b n).comap e) b e := by
  intro x y lt; change (e x ≠ e y ∧ b (max (e x).val (e y).val) = true) ↔ _
  simp [lt.ne, max_eq_right (show (e x).val ≤ (e y).val from lt.le)]

private def creationIso {n} {b} {e : V ≃ Fin n} (h : CreationOrder G b e) : G ≃g graph b n where
  toEquiv := e
  map_rel_iff' := by
    intro x y; change (e x ≠ e y ∧ b (max (e x).val (e y).val) = true) ↔ G.Adj x y
    rcases lt_trichotomy (e x) (e y) with lt | eq | gt
    · simp [lt.ne, max_eq_right (show (e x).val ≤ (e y).val from lt.le), h x y lt]
    · have := e.injective eq; subst y; simp
    · rw [adj_comm, h y x gt]
      simp [gt.ne.symm, max_eq_left (show (e y).val ≤ (e x).val from gt.le)]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma lap_relabel {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) :
    G.lapMatrix ℝ = Matrix.reindex e.symm e.symm ((graph b n).lapMatrix ℝ) := by
  let iso := creationIso h
  ext i j; change (G.lapMatrix ℝ) i j = ((graph b n).lapMatrix ℝ) (e i) (e j)
  have deg : (graph b n).degree (e i) = G.degree i := iso.degree_eq i
  have edge : (graph b n).Adj (e i) (e j) ↔ G.Adj i j := iso.map_rel_iff
  simp [lapMatrix, degMatrix, Matrix.diagonal_apply, adjMatrix_apply, edge, deg]

omit [DecidableEq V] in
private lemma count_relabel {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) (k : ℕ) :
    count G k = count (graph b n) k := by
  rw [count_sum, count_sum]
  apply Fintype.sum_equiv e
  intro v; have eq : (graph b n).degree (e v) = G.degree v := (creationIso h).degree_eq v; rw [eq]

private def pull {n} (e : V ≃ Fin n) : (Fin n → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun f x := f (e x)
  invFun f i := f (e.symm i)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Eigenbasis on the original vertex labels.** Transport the contrasts back through
the creation ordering; column `j` at vertex `v` is the contrast at position `e v`.

Source: Ke et al., [Lemma 3, p. 5](https://arxiv.org/pdf/2506.16839v1#page=5), in arbitrary vertex labels. -/
public noncomputable def orderedBasis {n} (e : V ≃ Fin n) : Basis (Fin n) ℝ (V → ℝ) :=
    (basis n).map (pull e)

omit [Fintype V] [DecidableEq V] in
/-- **Basis columns on the given labels.** At an original vertex `v`, column `j` has
the explicit contrast value at the position of `v` in the creation order.

Source: Ke et al., [Lemma 3, equation (11), p. 5](https://arxiv.org/pdf/2506.16839v1#page=5). -/
public theorem orderedBasis_apply {n} (e : V ≃ Fin n) (j : Fin n) (v : V) :
    orderedBasis e j v = contrast j (e v) := by
  change (basis n j) (e v) = _; rw [basis_apply]

/-- **The transported basis diagonalizes the graph Laplacian.** If `e` is a creation order
of `G` with bits `b`, then column `j` of `orderedBasis e` is an eigenvector of the real
Laplacian of `G` with eigenvalue `value b j`.

Source: Ke et al., [Theorem 2, p. 6](https://arxiv.org/pdf/2506.16839v1#page=6). -/
public theorem ordered_eigenpair {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) (j : Fin n) :
    G.lapMatrix ℝ *ᵥ orderedBasis e j = (value b j : ℝ) • orderedBasis e j := by
  ext v
  rw [lap_relabel h, Matrix.mulVec, dotProduct, Pi.smul_apply, orderedBasis_apply]
  have eq := congrFun (eigenpair b j) (e v)
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply] at eq
  rw [← eq]; apply Fintype.sum_equiv e; intro w; rw [orderedBasis_apply]; rfl

/-- **Exact sorted Laplacian spectrum of a threshold graph.** If `G` has a creation order,
then at every zero-based position `i` the decreasing real Laplacian eigenvalue of `G` is the
number of vertices of degree at least `i+1`.

Source: Ke et al., [Theorem 2 and Corollary 2, pp. 6–7](https://arxiv.org/pdf/2506.16839v1#page=6),
unweighted, for the eigenvalues in creation order, and Cai et al.,
[§1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2), for the conjugate degrees.
The identification of the sorted spectrum with the conjugate degrees is derived here. -/
public theorem sorted_spectrum {m b} {e : V ≃ Fin m} (h : CreationOrder G b e)
    (i : Fin (Fintype.card V)) : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i =
      ((univ.filter fun v => i.val + 1 ≤ G.degree v).card : ℝ) := by
  have size : Fintype.card V = m := (Fintype.card_congr e).trans (Fintype.card_fin _)
  subst m
  let n := Fintype.card V; let d (k : Fin n) : ℝ := count G (k.val + 1)
  have anti : Antitone d := by
    intro x y le; apply Nat.cast_le.mpr; apply Finset.card_le_card; intro v hv
    exact mem_filter.mpr ⟨mem_univ _, le_trans (Nat.succ_le_succ le) (mem_filter.mp hv).2⟩
  have cp : (G.lapMatrix ℝ).charpoly = ((graph b n).lapMatrix ℝ).charpoly := by
    rw [lap_relabel h, Matrix.charpoly_reindex]
  have roots : (G.lapMatrix ℝ).charpoly.roots = (List.ofFn d : Multiset ℝ) := by
    rw [cp, charpoly, Polynomial.roots_prod]
    swap
    · apply Finset.prod_ne_zero_iff.mpr; intro a _; exact Polynomial.X_sub_C_ne_zero _
    have perm := (multiplicities b n).map (fun x : ℕ => (x : ℝ))
    simp only [List.map_ofFn, Function.comp_def] at perm
    change _ = (List.ofFn (fun k : Fin n => (count G (k.val + 1) : ℝ)) : Multiset ℝ)
    simp_rw [count_relabel h]
    apply Eq.trans _ (Multiset.coe_eq_coe.mpr perm)
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map]
  have sorts := (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀
  rw [roots] at sorts
  have ord : (List.ofFn d).mergeSort (fun a b => decide (a ≥ b)) = List.ofFn d := by
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using anti.sortedGE_ofFn
  simp only [Multiset.map_coe, List.map_ofFn, RCLike.re_to_real, Function.comp_def,
    Multiset.coe_sort, ord] at sorts
  exact congrFun (List.ofFn_inj.mp sorts.symm) i

omit [DecidableEq V] in
/-- **Degree and eigenvalue at a creation step.** If `e` is a creation order of `G` with bits
`b` and the vertex `v` is not in position `0`, then `value b (e v)` is the degree of `v`, plus one
when the bit at its position is true.

Source: Ke et al., [Corollary 2, p. 7](https://arxiv.org/pdf/2506.16839v1#page=7), unweighted case. -/
public theorem value_eq_degree {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) (v : V) (hv :
    (e v).val ≠ 0) : value b (e v) = G.degree v + (if b (e v).val then 1 else 0) := by
  have model : ∀ (m : ℕ) (j : Fin m), j.val ≠ 0 → value b j =
    (graph b m).degree j + (if b j.val then 1 else 0) := by
    intro m; induction m with
    | zero => exact fun j => j.elim0
    | succ m ih =>
      intro j; refine Fin.lastCases ?_ (fun i nz => ?_) j
      · intro nz; rw [value_new m b nz, degree_new]; cases hb : b m <;> simp [hb]
      · rw [value_old b i nz, degree_old, ih i nz]; simp [Nat.add_right_comm]
  have dg : (graph b n).degree (e v) = G.degree v := (creationIso h).degree_eq v
  rw [model n (e v) hv, dg]

omit [DecidableEq V] in
/-- **Degree of the last vertex in a creation order.** If `e` is a creation order of `G` on
`n + 1` vertices with bits `b`, the vertex in the last position has degree `n` when `b n` is
true and `0` otherwise.

Source: Ke et al., [equation (2), p. 2](https://arxiv.org/pdf/2506.16839v1#page=2), at the final vertex. -/
public theorem last_degree {n b} {e : V ≃ Fin (n + 1)} (h : CreationOrder G b e) :
    G.degree (e.symm (Fin.last n)) = if b n then n else 0 := by
  have eq := (creationIso h).degree_eq (e.symm (Fin.last n))
  change (graph b (n + 1)).degree (e (e.symm (Fin.last n))) = _ at eq
  rw [e.apply_symm_apply, degree_new] at eq; exact eq.symm

/-- **The exact spectrum from creation bits.** `spectrumList b 0` is empty and
`spectrumList b 1` is `[0]`. For `n ≥ 1`, `spectrumList b (n + 1)` is obtained from
`spectrumList b n` by appending `0` when bit `n` is false; when it is true, by dropping the
last entry, adding one to the others, prepending `n + 1` and appending `0`.

Source: derived unweighted computation from Ke et al., [Theorem 2, p. 6](https://arxiv.org/pdf/2506.16839v1#page=6), with the conjugate sequence of Cai et al., [§1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2). -/
@[expose] public def spectrumList (b : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if n = 0 then [0]
    else if b n then (n + 1) :: ((spectrumList b n).dropLast.map (· + 1) ++ [0])
    else spectrumList b n ++ [0]

private lemma spectrum_succ (b : ℕ → Bool) (n : ℕ) : spectrumList b
    (n + 1) = degrees b n ++ [0] := by
  induction n with
  | zero => simp [spectrumList, degrees]
  | succ n ih =>
    cases bit : b (n + 1) with
    | false => rw [spectrumList, degrees_iso bit, ih]; simp [bit]
    | true => rw [spectrumList, degrees_dom bit, ih]; simp [bit]

/-- **Computing the conjugate degree sequence from the bits.** For every `b` and `n`,
`spectrumList b n` is the list of length `n` whose entry at zero-based position `i` is the number of
vertices of `graph b n` of degree at least `i + 1`.

Source: consequence of Ke et al., [equation (2), p. 2](https://arxiv.org/pdf/2506.16839v1#page=2), with the one-based conjugate degrees in Cai et al., [§1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2). -/
public theorem spectrumList_eq_counts (b : ℕ → Bool) (n : ℕ) : spectrumList b n = List.ofFn
    (fun i : Fin n => (univ.filter fun v => i.val + 1 ≤ (graph b n).degree v).card) := by
  cases n with
  | zero => simp [spectrumList]
  | succ n =>
    rw [spectrum_succ, List.ofFn_succ', List.concat_eq_append]
    change degrees b n ++ [0] = degrees b n ++ [count (graph b (n + 1)) (n + 1)]; rw [count_zero]

-- The creation order can be any bijection onto `Fin n`; no definitional identification of the
-- original vertex type or its cardinality with `Fin n` is needed.
/-- **The integer computation lists the actual ordered real eigenvalues.** If `e` is a creation
order of `G` on `n` vertices with bits `b`, then the real Laplacian eigenvalues of `G`, in
decreasing order and with multiplicity, are the entries of `spectrumList b n` read as real
numbers.

Source: consequence of Ke et al., [Theorem 2, p. 6](https://arxiv.org/pdf/2506.16839v1#page=6), and the conjugate-degree recurrence. -/
public theorem spectrumList_correct {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) : List.ofFn
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ = (spectrumList b n).map (fun t : ℕ => (t : ℝ)) := by
  have card : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin _); subst n
  simp only [spectrumList_eq_counts, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn; funext i
  rw [sorted_spectrum h]; exact_mod_cast count_relabel h (i.val + 1)

/-- **Every Grone–Merris prefix is tight on a threshold graph.** If `G` has a creation order,
then for every `k` the sum of the first `k` decreasing Laplacian eigenvalues of `G` equals the
sum, over the first `k` positions `i`, of the number of vertices of degree at least `i+1`.

Source: Cai et al., [Theorem 1.1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2), for the
prefix bounds on connected graphs. This equality, which also covers disconnected threshold
graphs, is derived here from the termwise spectral formula. -/
public theorem prefix_equality {n b} {e : V ≃ Fin n} (h : CreationOrder G b e) (k :
    ℕ) : (∑ i : Fin (Fintype.card V) with i.val < k, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card V) with i.val < k, ((univ.filter fun v => i.val + 1 ≤
        G.degree v).card : ℝ) := by
  simp_rw [sorted_spectrum h]

/-- **Degree frequencies of a threshold graph from adjacent eigenvalues.** If `G` has a
creation order, then for consecutive zero-based positions `i` and `j = i + 1` of its decreasing
Laplacian spectrum, the eigenvalue at `i` minus the eigenvalue at `j` is the number of vertices
of degree exactly `j`.

Source: derived here from the conjugate degrees defined in Cai et al., [§1, p. 2](https://arxiv.org/pdf/2607.23583v1#page=2), and the threshold eigenvalue formula. -/
public theorem degree_frequency {n b} {e : V ≃ Fin n} (h : CreationOrder G b e)
    {i j : Fin (Fintype.card V)} (next : j.val = i.val + 1) :
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ j =
        ((univ.filter fun v => G.degree v = j.val).card : ℝ) := by
  rw [sorted_spectrum h, sorted_spectrum h, ← next, sub_eq_iff_eq_add]
  exact_mod_cast (show (univ.filter fun v => j.val ≤ G.degree v).card =
    (univ.filter fun v => G.degree v = j.val).card + (univ.filter fun v => j.val + 1 ≤
      G.degree v).card from by
    have id (q : V → Prop) [DecidablePred q] : (univ.filter q).card =
      ∑ v, if q v then (1 : ℕ) else 0 := by
      simp [sum_boole]
    rw [id, id (fun v => G.degree v = j.val), id (fun v => j.val + 1 ≤
      G.degree v), ← sum_add_distrib]
    apply sum_congr rfl; intro v _; split_ifs <;> omega)

end OriginalLabels
end SimpleGraph.ThresholdLaplacian
