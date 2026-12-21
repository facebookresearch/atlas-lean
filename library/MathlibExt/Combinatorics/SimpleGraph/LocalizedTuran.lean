/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turán's inequality with edge-local clique orders

The key inequality is homogeneous in nonnegative vertex masses. On a nonedge, transferring
mass between the two vertices changes the quadratic objective linearly; only clique supports
need to be estimated. A perturbation supported on an edge and a common nonneighbor detects
strictness outside complete multipartite graphs.
-/

namespace SimpleGraph

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Clique order of an edge.** For an edge $e$ of a finite simple graph, $c(e)$ is the
largest number of vertices in a clique containing both ends of $e$. On a pair of distinct
nonadjacent vertices the value is zero; on a repeated vertex it is the largest order of a
clique containing that vertex.

Source: D. Malec and C. Tompkins, *Localized versions of extremal problems*,
[§1, definition preceding Theorem 1, p. 1](https://arxiv.org/pdf/2205.12246#page=1),
for actual edges; the extension to all unordered pairs is made here. -/
@[expose] public def edgeCliqueOrder (e : Sym2 V) : ℕ :=
  (univ.filter fun s : Finset V => G.IsClique s ∧ e.toFinset ⊆ s).sup card

private lemma clique_le {s : Finset V} (hc : G.IsClique s) {i j : V} (hi : i ∈ s) (hj : j ∈ s) :
    s.card ≤ G.edgeCliqueOrder s(i, j) := by
  apply le_sup (f := card); simp [hc, Sym2.toFinset_mk_eq]; grind

private lemma two_le {i j : V} (adj : G.Adj i j) : 2 ≤ G.edgeCliqueOrder s(i, j) := by
  have hc : G.IsClique ({i, j} : Finset V) := by simpa [adj.ne] using adj
  simpa [adj.ne] using
    G.clique_le hc (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self j))

private noncomputable abbrev ratio (k : ℕ) : ℝ := k / ((k : ℝ) - 1)

private lemma ratio_anti {k m : ℕ} (hk : 2 ≤ k) (le : k ≤ m) : ratio m ≤ ratio k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have l : (k : ℝ) ≤ m := by exact_mod_cast le
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith

private noncomputable def weights : Matrix V V ℝ := fun i j =>
  if G.Adj i j then ratio (G.edgeCliqueOrder s(i, j)) else 0

private lemma symm_weights : G.weights.IsSymm := by
  ext i j; change G.weights j i = G.weights i j
  simp only [weights, G.adj_comm j i, show s(j, i) = s(i, j) from Sym2.eq_swap]

private lemma expansion (x d : V → ℝ) (t : ℝ) :
    (x + t • d) ⬝ᵥ G.weights *ᵥ (x + t • d) = x ⬝ᵥ G.weights *ᵥ x +
      2 * t * (d ⬝ᵥ G.weights *ᵥ x) + t ^ 2 * (d ⬝ᵥ G.weights *ᵥ d) := by
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, G.symm_weights.dotProduct_mulVec_comm (x := x) (y := d)]; ring

private lemma clique_estimate (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) (s : Finset V)
    (hc : G.IsClique s) (outside : ∀ i ∉ s, x i = 0) :
    x ⬝ᵥ G.weights *ᵥ x ≤ (∑ i, x i) ^ 2 := by
  classical
  let k := s.card
  let m := ∑ i ∈ s, x i
  have mass : ∑ i, x i = m := (sum_subset (subset_univ s) (fun i _ hi => outside i hi)).symm
  rw [mass]; change (∑ i, x i * (G.weights *ᵥ x) i) ≤ _
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [outside i hi, zero_mul])]
  by_cases enough : 2 ≤ k
  · have r (i) (hi : i ∈ s) : (G.weights *ᵥ x) i ≤ ratio k * (m - x i) := by
      change (∑ j, G.weights i j * x j) ≤ _
      rw [← sum_subset (subset_univ s) (fun j _ hj => by rw [outside j hj, mul_zero])]
      have remove := sum_erase_add s x hi
      have terms : ∑ j ∈ s, G.weights i j * x j = ∑ j ∈ s.erase i, G.weights i j * x j := by
        simpa [weights] using (sum_erase_add s (fun j => G.weights i j * x j) hi).symm
      rw [terms, show m - x i = ∑ j ∈ s.erase i, x j by dsimp [m]; linarith, mul_sum]
      apply sum_le_sum; intro j hj; apply mul_le_mul_of_nonneg_right _ (nn j)
      have hj' := mem_erase.mp hj
      rw [weights, ite_eq_left (hc hi hj'.2 hj'.1.symm)]
      exact ratio_anti enough (G.clique_le hc hi hj'.2)
    have le := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (r i hi) (nn i))
    apply le.trans
    have eq : ∑ i ∈ s, x i * (ratio k * (m - x i)) = ratio k * (m ^ 2 - ∑ i ∈ s, x i ^ 2) := by
      simp only [mul_sub, mul_left_comm (x _) (ratio k), sum_sub_distrib, ← mul_sum,
        ← sum_mul, ← sq]; dsimp [m]; ring
    rw [eq]; have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := x)
    have pos : 0 < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast enough
      linarith
    change m ^ 2 ≤ k * (∑ i ∈ s, x i ^ 2) at cs
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]; nlinarith
  · have sm : (s : Set V).Subsingleton := by
      have h : s.card ≤ 1 := by omega
      exact fun _ hi _ hj => card_le_one.mp h _ hi _ hj
    have zero (i) (hi : i ∈ s) : (G.weights *ᵥ x) i = 0 := by
      apply sum_eq_zero; intro j _
      by_cases hj : j ∈ s
      · rw [sm hi hj]; simp [weights]
      · simp [outside j hj]
    exact (sum_eq_zero (fun i hi => by rw [zero i hi, mul_zero])).le.trans (sq_nonneg m)

private lemma mass_bound (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) :
    x ⬝ᵥ G.weights *ᵥ x ≤ (∑ i, x i) ^ 2 := by
  classical
  let S (v : V → ℝ) := univ.filter fun i => v i ≠ 0
  induction n : (S x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hc : G.IsClique (S x)
    · exact G.clique_estimate x nn _ hc (by simp [S])
    obtain ⟨a, b, ne, miss⟩ := G.not_isClique_iff.mp hc
    have move {i j : V} (hi : i ∈ S x) (hj : j ∈ S x) (ne : i ≠ j) (miss : ¬G.Adj i j)
        (dir : (G.weights *ᵥ x) j ≤ (G.weights *ᵥ x) i) : x ⬝ᵥ G.weights *ᵥ x ≤ (∑ i, x i) ^ 2 := by
      let d : V → ℝ := Pi.single i 1 - Pi.single j 1
      let y := x + x j • d
      have yi : y i = x i + x j := by simp [y, d, ne, Pi.single_eq_of_ne]
      have yj : y j = 0 := by simp [y, d, ne.symm, Pi.single_eq_of_ne]
      have other {k} (hki : k ≠ i) (hkj : k ≠ j) : y k = x k := by
        simp [y, d, hki, hkj, Pi.single_eq_of_ne]
      have nonneg (k) : 0 ≤ y k := by
        by_cases a : k = i; · subst k; rw [yi]; exact add_nonneg (nn _) (nn _)
        by_cases b : k = j; · subst k; rw [yj]
        rw [other a b]; exact nn _
      have smaller : S y ⊂ S x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        have drop : j ∉ S y := by simp [S, yj]
        refine ⟨?_, fun eq => drop (eq ▸ hj)⟩
        intro k hk; by_cases a : k = i; · exact a ▸ hi
        by_cases b : k = j; · exact (drop (b ▸ hk)).elim
        simpa only [S, mem_filter, mem_univ, true_and, other a b] using hk
      have total : ∑ k, y k = ∑ k, x k := by simp [y, d, mul_sub, Pi.smul_apply, sum_add_distrib,
        sum_sub_distrib, ← mul_sum]
      have zero : d ⬝ᵥ G.weights *ᵥ d = 0 := by
        simp [d, mulVec_sub, sub_dotProduct, single_dotProduct, mulVec_single, col_apply, weights,
          miss, show ¬G.Adj j i from fun h => miss h.symm]
      have slope : 0 ≤ d ⬝ᵥ G.weights *ᵥ x := by simpa [d, sub_dotProduct] using sub_nonneg.mpr dir
      have le := ih _ (n ▸ card_lt_card smaller) y nonneg rfl
      rw [total, show y = x + x j • d from rfl, G.expansion, zero, mul_zero, add_zero] at le
      linarith [mul_nonneg (nn j) slope]
    rcases le_total ((G.weights *ᵥ x) b) ((G.weights *ᵥ x) a) with h | h
    · exact move a.property b.property (Subtype.coe_ne_coe.mpr ne) miss h
    · exact move b.property a.property (Subtype.coe_ne_coe.mpr ne.symm) (fun e => miss e.symm) h

/-- **Localized Turán bound with vertex masses.** Give each vertex $u$ of a finite simple graph
a nonnegative real mass $x_u$, and let $c(uv)$ be the largest clique order through $uv$.
Then $\sum_u\sum_{v\sim u} x_u x_v c(uv)/(c(uv)-1)\le(\sum_u x_u)^2$.
The double sum counts each edge twice.

Source: D. Bradač, *A generalization of Turán’s theorem*,
[proof of Theorem 1, pp. 1–2](https://arxiv.org/pdf/2205.08923#page=2), for vertex masses on
the unit simplex, with unordered edges weighted by $c/(2(c-1))$ and bound $1/4$. The form
with doubled coefficients and both edge orientations, and its homogeneous extension to arbitrary
total mass (including zero), are derived here. -/
public theorem localized_turan_vertex_masses (x : V → ℝ) (nn : ∀ v, 0 ≤ x v) :
    (∑ u, ∑ v ∈ G.neighborFinset u,
      ((G.edgeCliqueOrder s(u, v) : ℝ) / (G.edgeCliqueOrder s(u, v) - 1 : ℝ)) * x u * x v) ≤
      (∑ i, x i) ^ 2 := by
  classical
  convert G.mass_bound x nn using 1
  apply sum_congr rfl; intro i _
  simp only [mulVec, dotProduct, mul_sum, neighborFinset_eq_filter, sum_filter]; apply sum_congr rfl
  intro j _; by_cases adj : G.Adj i j <;> simp [weights, adj]; ring

private lemma double_sum : (1 : V → ℝ) ⬝ᵥ G.weights *ᵥ 1 =
    2 * ∑ e ∈ G.edgeFinset, ratio (G.edgeCliqueOrder e) := by
  classical
  let F (e : Sym2 V) := ratio (G.edgeCliqueOrder e)
  calc
    _ = ∑ d : G.Dart, F d.edge := by
      simp only [dotProduct, Pi.one_apply, one_mul, mulVec, mul_one, weights]
      rw [← Fintype.sum_prod_type' (f := fun i j ↦ if G.Adj i j then F s(i,j) else 0),
        ← sum_filter]
      symm
      exact sum_bij (fun d _ ↦ d.toProd) (fun d _ ↦ by simp) (fun _ _ _ _ h ↦ Dart.ext _ _ h)
        (fun p hp ↦ ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' (s := univ) (t := G.edgeFinset) (g := Dart.edge)
        (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem) F, mul_sum]
      apply sum_congr rfl; intro e he
      rw [sum_const, G.dart_edge_fiber_card e (mem_edgeFinset.mp he), two_nsmul]; ring

/-- **Localized Turán inequality.** In an $n$-vertex finite simple graph, let $c(e)$ be the
largest order of a clique containing the edge $e$. Summing over unordered edges gives
$\sum_e c(e)/(c(e)-1)\le n^2/2$.

Source: D. Malec and C. Tompkins, *Localized versions of extremal problems*,
[Theorem 1, p. 2](https://arxiv.org/pdf/2205.12246#page=2), also crediting an independent proof
to D. Bradač. -/
public theorem localized_turan : (∑ e ∈ G.edgeFinset,
    (G.edgeCliqueOrder e : ℝ) / (G.edgeCliqueOrder e - 1 : ℝ)) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  have h := G.mass_bound (1 : V → ℝ) (fun _ => zero_le_one)
  rw [G.double_sum] at h; simp only [Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  change (∑ e ∈ G.edgeFinset, ratio (G.edgeCliqueOrder e)) ≤ _; linarith

-- If a maximizer is positive at every vertex, every zero - sum perturbation in both
-- directions has nonpositive quadratic term. This excludes an edge with a common nonneighbor.
private lemma equality_multipartite
    (eq : (1 : V → ℝ) ⬝ᵥ G.weights *ᵥ 1 = (Fintype.card V : ℝ) ^ 2) : G.IsCompleteMultipartite := by
  classical
  by_contra no
  obtain ⟨b, a, c, h⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite no
  let d : V → ℝ := Pi.single a 1 + Pi.single c 1 - Pi.single b 2
  have hd : ∑ i, d i = 0 := by simp [d, sum_add_distrib, sum_sub_distrib]; norm_num
  have dlim (i) : -2 ≤ d i ∧ d i ≤ 2 := by
    by_cases ia : i = a <;> by_cases ic : i = c <;> by_cases ib : i = b <;>
      simp_all [d, Pi.single_eq_of_ne, h.ne_fst, h.ne_snd, h.fst_ne_snd] <;> norm_num
  have est (t : ℝ) (ht : t = 1 / 2 ∨ t = -(1 / 2)) :=
    G.mass_bound ((1 : V → ℝ) + t • d) (fun i => by
      change 0 ≤ 1 + t * d i; rcases ht with rfl | rfl <;> linarith [dlim i])
  have total (t : ℝ) : ∑ i, ((1 : V → ℝ) + t • d) i = Fintype.card V := by
    simp [sum_add_distrib, ← mul_sum, hd]
  have plus := est _ (Or.inl rfl); have minus := est _ (Or.inr rfl)
  rw [G.expansion, eq, total] at plus minus
  have positive : 0 < d ⬝ᵥ G.weights *ᵥ d := by
    have A := h.adj
    have ba := h.not_adj_fst; have bc := h.not_adj_snd
    have ab : ¬G.Adj a b := fun e => ba e.symm
    have cb : ¬G.Adj c b := fun e => bc e.symm
    have big := G.two_le A
    have pos : 0 < ratio (G.edgeCliqueOrder s(a, c)) := by
      have le : (2 : ℝ) ≤ G.edgeCliqueOrder s(a, c) := by exact_mod_cast big
      exact div_pos (by linarith) (by linarith)
    simp [d, mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct, mulVec_single, col_apply,
      weights, A, A.symm, ba, bc, ab, cb, show s(c, a) = s(a, c) from Sym2.eq_swap]; linarith
  linarith

private lemma order_of_parts {I : Type*} [Fintype I] (f : V → I) (onto : Function.Surjective f)
    (parts : ∀ i j, G.Adj i j ↔ f i ≠ f j) {u v : V} (edge : G.Adj u v) :
    G.edgeCliqueOrder s(u, v) = Fintype.card I := by
  classical
  apply le_antisymm
  · apply Finset.sup_le; intro S hS; obtain ⟨cl, _⟩ := (mem_filter.mp hS).2
    have inj : Set.InjOn f S := fun x hx y hy eq => by
      by_contra ne; exact (parts x y).mp (cl hx hy ne) eq
    rw [← card_image_of_injOn inj]; exact card_le_univ _
  · -- Choose one representative per part, forcing the two endpoints into the transversal.
    let g (c : I) : V := if c = f u then u else if c = f v then v else (onto c).choose
    have right (i) : f (g i) = i := by
      dsimp [g]; split <;> grind
    let S := univ.image g
    have cl : G.IsClique S := by
      intro a ha b hb ne; obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact (parts _ _).mpr (by rw [right, right]; exact fun eq => ne (congrArg g eq))
    have hu : u ∈ S := mem_image.mpr ⟨f u, mem_univ _, by simp [g]⟩
    have hv : v ∈ S := mem_image.mpr ⟨f v, mem_univ _, by simp [g, ((parts u v).mp edge).symm]⟩
    simpa [S, card_image_of_injective _ (show Function.LeftInverse f g from right).injective] using
      G.clique_le cl hu hv

-- For a complete multipartite graph every edge extends to a transversal. The only slack
-- left is Cauchy–Schwarz for the part sizes, so equality requires them to be identical.
private lemma parts_eq_iff {I : Type*} (f : V → I) (onto : Function.Surjective f)
    (parts : ∀ i j, G.Adj i j ↔ f i ≠ f j) (edge : G ≠ ⊥) :
    (1 : V → ℝ) ⬝ᵥ G.weights *ᵥ 1 = (Fintype.card V : ℝ) ^ 2 ↔
      ∀ u v, #{i | ¬G.Adj u i} = #{i | ¬G.Adj v i} := by
  classical
  let := Fintype.ofSurjective f onto
  obtain ⟨u, v, uv⟩ := ne_bot_iff_exists_adj.mp edge
  let r : ℝ := Fintype.card I
  let n : ℝ := Fintype.card V
  let b (c : I) : ℝ := #{i | f i = c}
  have hr : 1 < r := by
    have : Nontrivial I := ⟨f u, f v, (parts _ _).mp uv⟩
    dsimp [r]; exact_mod_cast Fintype.one_lt_card
  have fiber (g : I → ℝ) : ∑ i, g (f i) = ∑ c, b c * g c := by
    simpa only [b, sum_const, nsmul_eq_mul] using (sum_fiberwise' univ f g).symm
  have sumB : ∑ c, b c = n := by simpa [n] using (fiber (fun _ => 1)).symm
  have row (i : V) : (G.weights *ᵥ 1) i = ratio (Fintype.card I) * (n - b (f i)) := by
    have entry (j) : G.weights i j = if f j = f i then 0 else ratio (Fintype.card I) := by
      by_cases h : G.Adj i j
      · simp [weights, h, ((parts _ _).mp h).symm, G.order_of_parts f onto parts h]
      · have eq : f i = f j := by simpa only [parts, not_not] using h
        simp [weights, h, eq]
    change (∑ j, G.weights i j * 1) = _
    simp only [mul_one, entry, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    have card := card_filter_add_card_filter_not (s := univ) (fun j => f j = f i)
    rw [card_univ] at card
    have eq : (#{j | ¬f j = f i} : ℝ) = n - b (f i) := by
      apply eq_sub_of_add_eq'; dsimp [n, b]; exact_mod_cast card
    rw [eq, mul_comm]
  have mass : (1 : V → ℝ) ⬝ᵥ G.weights *ᵥ 1 = ratio (Fintype.card I) * (n ^ 2 - ∑ c, b c ^ 2) := by
    simp only [dotProduct, Pi.one_apply, one_mul, row, ← mul_sum, sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_univ, fiber b, ← sq, n]
  have variance : ∑ c, (r * b c - n) ^ 2 = r * (r * (∑ c, b c ^ 2) - n ^ 2) := by
    have expand (c : I) : (r * b c - n) ^ 2 = r ^ 2 * b c ^ 2 - (2 * r * n) * b c + n ^ 2 := by ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sumB, sum_const,
      nsmul_eq_mul, card_univ, show (Fintype.card I : ℝ) = r from rfl]; ring
  have side (x) : (#{j | ¬G.Adj x j} : ℝ) = b (f x) := by simp [b, parts, eq_comm]
  rw [mass]; change r / (r - 1) * (n ^ 2 - _) = n ^ 2 ↔ _
  rw [div_mul_eq_mul_div, div_eq_iff (by linarith : r - 1 ≠ 0)]
  constructor
  · intro eq x y
    have t : r * (∑ c, b c ^ 2) - n ^ 2 = 0 := by linarith only [eq]
    rw [t, mul_zero, sum_sq_eq_zero_iff] at variance
    have same (c) : r * b c = n := sub_eq_zero.mp (variance c (mem_univ _))
    have e := (mul_left_cancel₀ (by linarith : r ≠ 0) ((same (f x)).trans (same (f y)).symm))
    exact_mod_cast (side x |>.trans (e.trans (side y).symm))
  · intro equal
    have constant (c : I) : b c = b (f u) := by
      obtain ⟨x, rfl⟩ := onto c
      rw [← side x, ← side u, equal x u]
    have nsize : r * b (f u) = n := by
      simpa only [constant, sum_const, card_univ, nsmul_eq_mul] using sumB
    have tot : ∑ c, b c ^ 2 = r * b (f u) ^ 2 := by
      simp only [constant, sum_const, card_univ, nsmul_eq_mul]; rfl
    rw [tot, ← nsize]; ring

/-- **Equality in the edge-local Turán bound.** The weighted edge sum equals $n^2/2$ exactly
when the vertex set is empty or the graph is complete multipartite with at least two nonempty
parts, all of equal size. In a complete multipartite graph the part of $u$ consists of the
vertices not adjacent to $u$, including $u$ itself.

Source: D. Malec and C. Tompkins, *Localized versions of extremal problems*,
[Theorem 1, p. 2; proof, §2, p. 5](https://arxiv.org/pdf/2205.12246#page=5), for equality in
the case with edges. The explicit distinction between empty and nonempty edgeless graphs is
not stated there and is proved here. -/
public theorem localized_turan_eq_iff :
    (∑ e ∈ G.edgeFinset, (G.edgeCliqueOrder e : ℝ) / (G.edgeCliqueOrder e - 1 : ℝ)) =
      (Fintype.card V : ℝ) ^ 2 / 2 ↔ IsEmpty V ∨ (G ≠ ⊥ ∧ G.IsCompleteMultipartite ∧
        ∀ u v, #{i | ¬G.Adj u i} = #{i | ¬G.Adj v i}) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl empty =>
    have emp : G.edgeFinset = ∅ := edgeFinset_eq_empty.mpr (Subsingleton.elim _ _)
    simp [emp, empty, Fintype.card_eq_zero]
  | inr nonempty =>
    simp only [not_isEmpty_of_nonempty V, false_or]
    by_cases edge : G = ⊥
    · have emp : G.edgeFinset = ∅ := edgeFinset_eq_empty.mpr edge
      have pos : 0 < (Fintype.card V : ℝ) ^ 2 / 2 := by positivity
      simp [emp, edge, pos.ne]
    rw [and_iff_right edge]
    have trans (h : G.IsCompleteMultipartite) := G.parts_eq_iff (Quotient.mk h.setoid)
      Quotient.mk_surjective (fun i j => by
        change G.Adj i j ↔ ¬_ = _; rw [Quotient.eq]; exact not_not.symm) edge
    have eqv : (∑ e ∈ G.edgeFinset, ratio (G.edgeCliqueOrder e)) = (Fintype.card V : ℝ) ^ 2 / 2 ↔
        (1 : V → ℝ) ⬝ᵥ G.weights *ᵥ 1 = (Fintype.card V : ℝ) ^ 2 := by
      rw [G.double_sum]; constructor <;> intro h <;> linarith
    rw [eqv]; constructor
    · intro hit; have h := G.equality_multipartite hit; exact ⟨h, (trans h).mp hit⟩
    · rintro ⟨h, sizes⟩; exact (trans h).mpr sizes

end SimpleGraph
