/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Steiner distance cubic of a finite tree

The union of the unique paths from the first terminal to the other two is their spanning
subtree. Deleting each edge records which terminals lie on opposite sides. Counting these
cuts gives the cubic factorization and the criterion for all partial derivatives to vanish.
-/

open Finset MvPolynomial

namespace SimpleGraph.TreeSteiner

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- **Steiner distance of three vertices of a tree.**

Count the edges in the union of the unique paths $i$ to $j$ and $i$ to $k$. This is the
smallest subtree containing the three terminals. They need not be distinct.

Source: J. Cooper and G. Tauscheck, *A Generalization of the Graham-Pollak Tree Theorem to
Steiner Distance*, Discrete Mathematics 347 (2024), no. 4, article 113849,
[DOI](https://doi.org/10.1016/j.disc.2023.113849), read in
[arXiv:2306.00243v1](https://arxiv.org/pdf/2306.00243v1#page=2), Definition 1.3, p. 2. -/
@[expose] public noncomputable def tripleDistance (h : T.IsTree) (i j k : V) : ℕ := by
  classical
  let p := (h.connected.exists_path_of_dist i j).choose
  let q := (h.connected.exists_path_of_dist i k).choose
  exact (p.edges.toFinset ∪ q.edges.toFinset).card

/-- **The tree Steiner cubic.**

Sum $d_T(i,j,k)X_iX_jX_k$ over all ordered triples, retaining the terms with repeated indices.

Source: J. Cooper and G. Tauscheck, *A Generalization of the Graham-Pollak Tree Theorem to
Steiner Distance*, Discrete Mathematics 347 (2024), no. 4, article 113849,
[DOI](https://doi.org/10.1016/j.disc.2023.113849), read in
[arXiv:2306.00243v1](https://arxiv.org/pdf/2306.00243v1#page=2), Definitions 1.3 and 1.4, p. 2,
and Proposition 2.3, p. 4. -/
@[expose] public noncomputable def cubic (h : T.IsTree) : MvPolynomial V ℂ :=
  ∑ i, ∑ j, ∑ k, (tripleDistance h i j k : MvPolynomial V ℂ) * X i * X j * X k

private noncomputable def pool (T : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact T.edgeFinset
private def joined (T : SimpleGraph V) (e : Sym2 V) := (T.deleteEdges {e}).Reachable
-- A tree path uses exactly the edges whose deletion separates its endpoints.
private noncomputable def pathEdges (T : SimpleGraph V) (i j : V) := by
  classical exact (pool T).filter (fun e ↦ ¬joined T e i j)
private noncomputable def steiner (T : SimpleGraph V) (i j k : V) : ℕ := by
  classical exact ((pathEdges T i j) ∪ (pathEdges T i k)).card

private theorem mem_pool {e : Sym2 V} : e ∈ pool T ↔ e ∈ T.edgeSet := by classical simp [pool]

open scoped Classical in
private theorem pathEdges_eq (h : T.IsTree) {i j : V} (p : T.Walk i j) (hp : p.IsPath) :
    pathEdges T i j = p.edges.toFinset := by
  classical
  ext e
  simp only [pathEdges, Finset.mem_filter, mem_pool, List.mem_toFinset]
  refine ⟨fun he ↦ p.mem_edges_of_not_reachable_deleteEdges he.2,
    fun he ↦ ⟨p.edges_subset_edgeSet he, ?_⟩⟩
  intro hr
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
    have eqp : (q.toPath : T.Walk i j) = p :=
      congrArg Subtype.val ((h.isAcyclic.subsingleton_path i j).elim q.toPath ⟨p, hp⟩)
    exact hq (q.edges_toPath_subset_edges (eqp ▸ he))

private theorem card_path (h : T.IsTree) (i j : V) : (pathEdges T i j).card = T.dist i j := by
  classical
  obtain ⟨p, hp, hd⟩ := h.connected.exists_path_of_dist i j
  rw [pathEdges_eq h p hp, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges, hd]

omit [Fintype V] in
private theorem sides (h : T.Connected) (a b i : V) :
    joined T s(a, b) a i ∨ joined T s(a, b) b i := by
  have hw := (T.reachable_iff_reflTransGen a i).mp (h a i)
  induction hw with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail u w _ huw ih =>
    by_cases eq : s(u, w) = s(a, b)
    · rcases Sym2.eq_iff.mp eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have adj : (T.deleteEdges {s(a, b)}).Adj u w := deleteEdges_adj.mpr ⟨huw, by simpa using eq⟩
      exact ih.imp (fun x ↦ x.trans adj.reachable) (fun x ↦ x.trans adj.reachable)

omit [Fintype V] in
private theorem same_side (h : T.Connected) (a b i j : V) :
    joined T s(a, b) i j ↔ (joined T s(a, b) a i ↔ joined T s(a, b) a j) := by
  constructor
  · intro e; exact ⟨fun t ↦ t.trans e, fun t ↦ t.trans e.symm⟩
  · intro e
    by_cases hi : joined T s(a, b) a i
    · exact hi.symm.trans (e.mp hi)
    · exact ((sides h a b i).resolve_left hi).symm.trans
        ((sides h a b j).resolve_left (fun hj ↦ hi (e.mpr hj)))

private theorem perimeter (h : T.IsTree) (i j k : V) :
    2 * steiner T i j k = T.dist i j + T.dist i k + T.dist j k := by
  classical
  have htr : steiner T i j k =
      ∑ e ∈ pool T, if ¬joined T e i j ∨ ¬joined T e i k then 1 else 0 := by
    simp [steiner, pathEdges, Finset.filter_or, Finset.sum_boole]
  have hd (a b : V) : T.dist a b = ∑ e ∈ pool T, if ¬joined T e a b then 1 else 0 := by
    rw [← card_path h]; simp only [pathEdges, Finset.sum_boole, Nat.cast_id]
  rw [htr, hd, hd, hd, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl; intro e _
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [same_side h.connected a b i j, same_side h.connected a b i k, same_side h.connected a b j k]
    by_cases hi : joined T s(a, b) a i <;> by_cases hj : joined T s(a, b) a j <;>
      by_cases hk : joined T s(a, b) a k <;> simp [hi, hj, hk]

private theorem triple_eq (h : T.IsTree) (i j k : V) :
    tripleDistance h i j k = steiner T i j k := by
  classical
  unfold steiner tripleDistance
  rw [pathEdges_eq h _ (h.connected.exists_path_of_dist i j).choose_spec.1,
    pathEdges_eq h _ (h.connected.exists_path_of_dist i k).choose_spec.1]

private noncomputable def cutSum (T : SimpleGraph V) (x : V → ℂ) (e : Sym2 V) (u : V) : ℂ := by
  classical exact ∑ i, if joined T e u i then 0 else x i
private noncomputable def row (T : SimpleGraph V) (x : V → ℂ) (u : V) : ℂ := ∑ i, T.dist u i * x i

private theorem row_sum (h : T.IsTree) (x : V → ℂ) (u : V) :
    row T x u = ∑ e ∈ pool T, cutSum T x e u := by
  classical
  have hd (i : V) : (T.dist u i : ℂ) = ∑ e ∈ pool T, if joined T e u i then 0 else 1 := by
    calc
      _ = ∑ e ∈ pool T, if ¬joined T e u i then (1 : ℂ) else 0 := by
        rw [← card_path h]; simp only [pathEdges, Finset.sum_boole]
      _ = _ := by simp only [ite_not]
  unfold row; simp_rw [hd, Finset.sum_mul]; rw [sum_comm]; simp [cutSum, ite_mul]

private theorem cut_eq_of_joined (x : V → ℂ) {e : Sym2 V} {a b : V} (hab : joined T e a b) :
    cutSum T x e a = cutSum T x e b := by
  classical
  unfold cutSum
  apply sum_congr rfl; intro i _
  rw [show joined T e a i ↔ joined T e b i from ⟨(hab.symm.trans ·), (hab.trans ·)⟩]

-- Equal distance rows after multiplication by x force the two cut sums to agree.
private theorem cut_twice (h : T.IsTree) (x : V → ℂ) (hz : ∀ i, row T x i = 0)
    (e : Sym2 V) (he : e ∈ pool T) (i : V) : 2 * cutSum T x e i = ∑ j, x j := by
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : T.Adj a b := mem_pool.mp he
    have hn : ¬joined T s(a, b) a b := isBridge_iff.mp
      (isAcyclic_iff_forall_isBridge.mp h.isAcyclic (mem_pool.mp he))
    have hd : cutSum T x s(a, b) a = cutSum T x s(a, b) b := by
      have ht : row T x a - row T x b = cutSum T x s(a, b) a - cutSum T x s(a, b) b := by
        rw [row_sum h, row_sum h, ← sum_sub_distrib]
        apply Finset.sum_eq_single_of_mem _ he
        intro f hf hne
        apply sub_eq_zero.mpr
        exact cut_eq_of_joined x (SimpleGraph.Adj.reachable (G := T.deleteEdges {f})
          (deleteEdges_adj.mpr ⟨hab, by simpa using Ne.symm hne⟩))
      rw [hz, hz, sub_self] at ht
      exact sub_eq_zero.mp ht.symm
    have ht : cutSum T x s(a, b) a + cutSum T x s(a, b) b = ∑ j, x j := by
      unfold cutSum; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
      rcases sides h.connected a b j with ha | hb
      · have hb : ¬joined T s(a, b) b j := fun t ↦ hn (ha.trans t.symm)
        simp [ha, hb]
      · have ha : ¬joined T s(a, b) a j := fun t ↦ hn (t.trans hb.symm)
        simp [ha, hb]
    rcases sides h.connected a b i with ha | hb
    · rw [← cut_eq_of_joined x ha, two_mul]; linear_combination ht + hd
    · rw [← cut_eq_of_joined x hb, two_mul]; linear_combination ht - hd

private theorem sum_zero_of_rows (h : T.IsTree) (hn : 2 ≤ Fintype.card V) (x : V → ℂ)
    (hz : ∀ i, row T x i = 0) : ∑ i, x i = 0 := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have H := congrArg (fun z : ℂ ↦ 2 * z) (hz r)
  change 2 * row T x r = 2 * 0 at H
  rw [row_sum h, Finset.mul_sum, mul_zero] at H
  simp only [Finset.sum_congr rfl (fun e he ↦ cut_twice h x hz e he r), Finset.sum_const,
    nsmul_eq_mul] at H
  have ecard : (pool T).card + 1 = Fintype.card V := by simpa [pool] using h.card_edgeFinset
  exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast (by omega : (pool T).card ≠ 0))

private def sf {R : Type*} [CommRing R] (x : V → R) : R := ∑ i, x i
private noncomputable def qf {R : Type*} [CommRing R] (T : SimpleGraph V) (x : V → R) : R :=
  ∑ i, ∑ j, (T.dist i j : R) * x i * x j
private noncomputable def pf {R : Type*} [CommRing R] (T : SimpleGraph V) (x : V → R) : R :=
  ∑ i, ∑ j, ∑ k, (steiner T i j k : R) * x i * x j * x k

private theorem twice_form {R : Type*} [CommRing R] (h : T.IsTree) (x : V → R) :
    2 * pf T x = 3 * sf x * qf T x := by
  classical
  let B := fun i j ↦ (T.dist i j : R) * x i * x j
  have hterm (i j k : V) : 2 * ((steiner T i j k : R) * x i * x j * x k) =
      B i j * x k + B i k * x j + B j k * x i := by
    have e := congrArg (Nat.cast : ℕ → R) (perimeter h i j k)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at e
    dsimp only [B]; linear_combination (x i * x j * x k) * e
  have h₁ : (∑ i, ∑ j, ∑ k, B i j * x k) = qf T x * sf x := by
    calc
      _ = ∑ i, ∑ j, B i j * sf x := by simp only [sf, Finset.mul_sum]
      _ = _ := by simp only [qf, Finset.sum_mul, B]
  have h₂ : (∑ i, ∑ j, ∑ k, B i k * x j) = qf T x * sf x := by
    rw [← h₁]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  have h₃ : (∑ i, ∑ j, ∑ k, B j k * x i) = qf T x * sf x := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sf, qf, B]
  simp only [pf, Finset.mul_sum, hterm, Finset.sum_add_distrib]
  rw [h₁, h₂, h₃]; ring

private theorem deriv_s (r : V) : pderiv r (sf (X : V → MvPolynomial V ℂ)) = 1 := by
  classical simp [sf, map_sum, pderiv_X]

private theorem deriv_q (r : V) : pderiv r (qf T (X : V → MvPolynomial V ℂ)) =
    2 * ∑ j, (T.dist r j : MvPolynomial V ℂ) * X j := by
  classical
  have hz (i j : V) : pderiv r ((T.dist i j : MvPolynomial V ℂ) * X i * X j) =
      (if r = i then (T.dist i j : MvPolynomial V ℂ) * X j else 0) +
      (if r = j then (T.dist i j : MvPolynomial V ℂ) * X i else 0) := by
    have hconst : pderiv r (T.dist i j : MvPolynomial V ℂ) = 0 := by
      rw [← map_natCast (C : ℂ →+* MvPolynomial V ℂ), pderiv_C]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, hconst, zero_mul, zero_add]
    split_ifs <;> grind
  simp only [qf, map_sum, hz, Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, if r = i then (T.dist i j : MvPolynomial V ℂ) * X j else 0) =
      ∑ j, (T.dist r j : MvPolynomial V ℂ) * X j := by rw [Finset.sum_comm]; simp
  rw [h₁]
  simp only [sum_ite_eq, mem_univ, ite_true, two_mul, add_right_inj]
  exact sum_congr rfl fun j _ ↦ by rw [SimpleGraph.dist_comm (u := j) (v := r)]

private theorem eval_q (x : V → ℂ) : MvPolynomial.eval x (qf T (X : V → MvPolynomial V ℂ)) =
    qf T x := by simp [qf]

private theorem gradient_formula (x : V → ℂ) (r : V) :
    MvPolynomial.eval x (pderiv r (C (3 / 2 : ℂ) * sf X * qf T X)) =
      3 / 2 * (qf T x + 2 * sf x * row T x r) := by
  classical
  rw [pderiv_mul, pderiv_C_mul, deriv_s, mul_one, deriv_q]
  simp only [map_add, map_mul, eval_C, eval_q, sf, map_sum, eval_X, map_natCast, map_ofNat, row]
  ring

private theorem null_iff (h : T.IsTree) (hn : 2 ≤ Fintype.card V) (x : V → ℂ) :
    (∀ r, MvPolynomial.eval x (pderiv r (C (3 / 2 : ℂ) * sf X * qf T X)) = 0) ↔
      sf x = 0 ∧ qf T x = 0 := by
  classical
  simp only [gradient_formula, mul_eq_zero, show (3 / 2 : ℂ) ≠ 0 by norm_num, false_or]
  refine ⟨fun H ↦ ?_, fun ⟨hs, hq⟩ r ↦ by rw [hs, hq]; ring⟩
  have euler : ∑ i, x i * row T x i = qf T x := by
    simp only [row, qf, Finset.mul_sum]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have hc : 3 * (sf x * qf T x) = 0 := calc
    _ = (∑ i, x i) * qf T x + (2 * sf x) * ∑ i, x i * row T x i := by
      rw [euler]; unfold sf; ring
    _ = ∑ i, x i * (qf T x + 2 * sf x * row T x i) := by
      rw [sum_mul, mul_sum, ← Finset.sum_add_distrib]; apply sum_congr rfl; intro i _; ring
    _ = 0 := by simp [H]
  have hprod := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  by_cases hs : sf x = 0
  · exact ⟨hs, by simpa only [hs, mul_zero, zero_mul, add_zero] using H i⟩
  · have hq := (mul_eq_zero.mp hprod).resolve_left hs
    have hz (j : V) : row T x j = 0 := by
      have he := H j
      rw [hq, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hs)
    exact (hs (sum_zero_of_rows h hn x hz)).elim


/-- **Factorization and critical points of the tree Steiner cubic.**

Let $D$ be the ordinary distance matrix of a finite tree $T$, $s=\sum_i X_i$, and
$q=X^\top D X$. The Steiner cubic satisfies the polynomial identity $p_T=\tfrac32 s q$.
For a tree with at least two vertices, all partial derivatives of $p_T$ vanish at a complex
vector $x$ exactly when $\sum_i x_i=0$ and $x^\top D x=0$. This is a bilinear quadratic
form: the transpose does not conjugate the coordinates.

Source: J. Cooper and G. Tauscheck, *A Generalization of the Graham-Pollak Tree Theorem to
Steiner Distance*, Discrete Mathematics 347 (2024), no. 4, article 113849,
[DOI](https://doi.org/10.1016/j.disc.2023.113849), read in
[arXiv:2306.00243v1](https://arxiv.org/pdf/2306.00243v1#page=4), Lemma 2.2 and
Proposition 2.3, p. 4, Corollary 2.5, p. 5, and the proof of Theorem 2.10, p. 6. The
critical-point statement describes the common zero set, not a polynomial ideal identity. -/
public theorem cubic_factor_and_critical (h : T.IsTree) :
    let s := ∑ i : V, (X i : MvPolynomial V ℂ)
    let q := ∑ i : V, ∑ j : V, (T.dist i j : MvPolynomial V ℂ) * X i * X j
    cubic h = C (3 / 2 : ℂ) * s * q ∧
      (2 ≤ Fintype.card V → ∀ x : V → ℂ,
        (∀ i, MvPolynomial.eval x (pderiv i (cubic h)) = 0) ↔
          ∑ i, x i = 0 ∧ ∑ i, ∑ j, (T.dist i j : ℂ) * x i * x j = 0) := by
  have hc : cubic h = pf T (X : V → MvPolynomial V ℂ) := by simp only [cubic, pf, triple_eq]
  have hf : cubic h = C (3 / 2 : ℂ) * sf X * qf T X := by
    have he := twice_form h (X : V → MvPolynomial V ℂ)
    have h23 : (2 : MvPolynomial V ℂ) * C (3 / 2 : ℂ) = 3 := calc
      _ = C (2 * (3 / 2) : ℂ) := by rw [map_mul, map_ofNat]
      _ = _ := by rw [show (2 : ℂ) * (3 / 2) = 3 by norm_num, map_ofNat]
    have htwo : (2 : MvPolynomial V ℂ) ≠ 0 := by
      intro hz
      have he := congrArg (MvPolynomial.eval (fun _ : V ↦ (0 : ℂ))) hz
      norm_num only [map_ofNat, map_zero] at he
    apply mul_left_cancel₀ htwo
    rw [hc, he, ← mul_assoc (2 : MvPolynomial V ℂ), ← mul_assoc, h23]
  refine ⟨hf, ?_⟩
  intro hn x
  rw [hf]
  exact null_iff h hn x

end SimpleGraph.TreeSteiner
