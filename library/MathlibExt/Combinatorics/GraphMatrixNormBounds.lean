/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

/-!
# Graph matrices and their norm bounds

For a shape `α` on `Fin t` with ordered boundary tuples `U` and `V`, the graph matrix
`graphMatrix α U V n G` sums, over the injective labellings `σ` of `α` in `Fin n` sending `U` to
the row tuple and `V` to the column tuple, the product of the signs `±1` of the image edges in
`G`.

## Main results

* `graphMatrix_norm_bound`: under `G(n, 1/2)`, with probability tending to one, the Euclidean
  operator norm of the graph matrix is at most a constant times a power of `log n` times
  `n ^ ((t - s + i) / 2)`, where `s` is the minimum size of a boundary separator and `i` the
  number of isolated vertices outside the boundary. The proof takes the power `(log n) ^ t`.

## Proof outline

The proof is the trace method, with `L = 2 ^ (m + 1)` between `log₂ n` and `2 log₂ n`:

* `‖M‖ ^ (2 * L) ≤ tr ((Mᴴ * M) ^ L)`, by the C⋆-identity and the Frobenius bound
  (`norm_pow_le_trace`);
* the trace is a sum over closed chains of `2 * L` labellings glued along the boundary tuples
  (`trace_pow_graphMatrix_eq_sum`); summed over all graphs, a chain contributes `0` unless both
  ends of every edge of every copy are labels of one other copy, since toggling an edge that lies
  in no other copy flips the sign (`sum_prod_edgeSign_eq_zero`);
* in such a chain, the copies except the first and last have at least `s` vertices that occur
  both in an earlier and in a later copy, because these vertices separate `U` from `V`, and a
  vertex occurring in a single copy is an isolated vertex outside the boundary; counting first
  and last occurrences then shows that the chain has at most `L * (t + i - s) + s` distinct
  vertices (`two_mul_card_add_le`);
* the resulting count of chains, Markov's inequality for the uniform measure `G(n, 1/2)`, and
  the choice of `L` give the bound.

No Menger-type theorem is needed: only the lower bound by the separator size is used.
-/

namespace MathlibExt.Logic.GraphMatricesNormBoundsWanted

open scoped Matrix.Norms.L2Operator

@[expose] public section

open Classical in
/-- The sign of an unordered ambient edge: present edges have sign `1`, absent edges `-1`. -/
noncomputable def edgeSign {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ G.edgeSet then 1 else -1

open Classical in
/-- For a finite simple graph α with ordered boundary tuples U and V and an ambient simple graph G
on n vertices, the rows I and columns J are ordered tuples of distinct ambient vertices of the
lengths of U and V, respectively. The (I, J) entry sums over all injective vertex labelings σ of α
that send U to I and V to J in order. Each labeling contributes the product, over all edges of α, of
+1 if the image edge is present in G and −1 if it is absent. -/
noncomputable def graphMatrix {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin u ↪ Fin n) (Fin v ↪ Fin n) ℝ :=
  fun I J ↦ ∑ σ : Fin t ↪ Fin n,
    if (∀ i, σ (U i) = I i) ∧ (∀ j, σ (V j) = J j) then
      ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map σ e)
    else 0

/-- Removing a separator disconnects the two boundary tuples. Boundary vertices may belong
to the separator; a vertex common to both tuples must therefore be removed. -/
def IsSeparator {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (S : Finset (Fin t)) : Prop :=
  ∀ (i : Fin u) (j : Fin v) (hU : U i ∉ S) (hV : V j ∉ S),
    ¬ (α.induce {w | w ∉ S}).Reachable ⟨U i, hU⟩ ⟨V j, hV⟩

/-- The minimum cardinality of a boundary separator. The full vertex set is a separator. -/
noncomputable def minimumSeparatorSize {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) : ℕ :=
  sInf {k | ∃ S : Finset (Fin t), IsSeparator α U V S ∧ S.card = k}

open Classical in
/-- Isolated vertices of the shape outside both distinguished tuples. -/
noncomputable def isolatedVertices {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) : Finset (Fin t) :=
  Finset.univ.filter fun w ↦ α.IsIsolated w ∧ (∀ i, U i ≠ w) ∧ (∀ j, V j ≠ w)

end

/-! ### Counting the vertices of a family of copies -/

open Classical in
/-- Let `φ k` be injective labellings of the shape, indexed by a finite type ranked by an
injective `r`. Suppose that both ends of every edge of each copy are labels of one other copy,
that every boundary vertex of each copy is a label of another copy, and that for each `k ∈ K` the
labels of one boundary tuple of copy `k` occur in earlier copies and those of the other one in
later copies. Then twice the number of labels used plus `K.card` times the minimum separator size
is at most `Fintype.card ι * (t + (isolatedVertices α U V).card)`. -/
private theorem two_mul_card_add_le {t u v n : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (hr : Function.Injective r) (φ : ι → Fin t ↪ Fin n) (K : Finset ι)
    (hedge : ∀ k a b, α.Adj a b →
      ∃ j ≠ k, φ k a ∈ Set.range (φ j) ∧ φ k b ∈ Set.range (φ j))
    (hU : ∀ k i, ∃ j ≠ k, φ k (U i) ∈ Set.range (φ j))
    (hV : ∀ k i, ∃ j ≠ k, φ k (V i) ∈ Set.range (φ j))
    (hK : ∀ k ∈ K,
      ((∀ i, ∃ j, r j < r k ∧ φ k (U i) ∈ Set.range (φ j)) ∧
        (∀ i, ∃ j, r k < r j ∧ φ k (V i) ∈ Set.range (φ j))) ∨
      ((∀ i, ∃ j, r k < r j ∧ φ k (U i) ∈ Set.range (φ j)) ∧
        (∀ i, ∃ j, r j < r k ∧ φ k (V i) ∈ Set.range (φ j)))) :
    2 * (Finset.univ.biUnion fun k ↦ Finset.univ.map (φ k)).card +
        K.card * minimumSeparatorSize α U V ≤
      Fintype.card ι * (t + (isolatedVertices α U V).card) := by
  set old : ι → Fin t → Prop := fun k a ↦ ∃ j, r j < r k ∧ φ k a ∈ Set.range (φ j)
  set fut : ι → Fin t → Prop := fun k a ↦ ∃ j, r k < r j ∧ φ k a ∈ Set.range (φ j)
  set W := Finset.univ.biUnion fun k ↦ Finset.univ.map (φ k)
  have hfirst : W.card ≤ ∑ k, (Finset.univ.filter fun a ↦ ¬ old k a).card := by
    calc W.card ≤ (Finset.univ.biUnion fun k ↦
          (Finset.univ.filter fun a ↦ ¬ old k a).map (φ k)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [W, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and] at hx
          obtain ⟨k₀, a₀, -, rfl⟩ := hx
          obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image
            (Finset.univ.filter fun k ↦ φ k₀ a₀ ∈ Set.range (φ k)) r ⟨k₀, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmin
          obtain ⟨a, ha⟩ := hk
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
            true_and]
          refine ⟨k, a, ?_, ha⟩
          rintro ⟨j, hj, hmem⟩
          rw [ha] at hmem
          exact absurd (hmin j hmem) (not_le.mpr hj)
      _ ≤ ∑ k, ((Finset.univ.filter fun a ↦ ¬ old k a).map (φ k)).card :=
          Finset.card_biUnion_le
      _ = _ := by simp
  have hlast : W.card ≤ ∑ k, (Finset.univ.filter fun a ↦ ¬ fut k a).card := by
    calc W.card ≤ (Finset.univ.biUnion fun k ↦
          (Finset.univ.filter fun a ↦ ¬ fut k a).map (φ k)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [W, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and] at hx
          obtain ⟨k₀, a₀, -, rfl⟩ := hx
          obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image
            (Finset.univ.filter fun k ↦ φ k₀ a₀ ∈ Set.range (φ k)) r ⟨k₀, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
          obtain ⟨a, ha⟩ := hk
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
            true_and]
          refine ⟨k, a, ?_, ha⟩
          rintro ⟨j, hj, hmem⟩
          rw [ha] at hmem
          exact absurd (hmax j hmem) (not_le.mpr hj)
      _ ≤ ∑ k, ((Finset.univ.filter fun a ↦ ¬ fut k a).map (φ k)).card :=
          Finset.card_biUnion_le
      _ = _ := by simp
  have hsplit : ∀ k, (Finset.univ.filter fun a ↦ ¬ old k a).card +
      (Finset.univ.filter fun a ↦ ¬ fut k a).card +
      (Finset.univ.filter fun a ↦ old k a ∧ fut k a).card =
      t + (Finset.univ.filter fun a ↦ ¬ old k a ∧ ¬ fut k a).card := by
    intro k
    have h1 : ∀ a, ((if ¬ old k a then 1 else 0) + (if ¬ fut k a then 1 else 0) +
        (if old k a ∧ fut k a then 1 else 0) : ℕ) =
        1 + (if ¬ old k a ∧ ¬ fut k a then 1 else 0) := by
      intro a
      by_cases h1 : old k a <;> by_cases h2 : fut k a <;> simp [h1, h2]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib, h1]
    rw [Finset.sum_add_distrib]
    simp
  have hiso : ∀ k, (Finset.univ.filter fun a ↦ ¬ old k a ∧ ¬ fut k a).card ≤
      (isolatedVertices α U V).card := by
    intro k
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨hno, hnf⟩ := ha
    have honly : ∀ j ≠ k, φ k a ∉ Set.range (φ j) := by
      intro j hj hmem
      rcases lt_or_gt_of_ne (hr.ne hj) with h | h
      · exact hno ⟨j, h, hmem⟩
      · exact hnf ⟨j, h, hmem⟩
    simp only [isolatedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun b hab ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨j, hj, hm, -⟩ := hedge k a b hab
      exact honly j hj hm
    · obtain ⟨j, hj, hm⟩ := hU k i
      rw [hi] at hm
      exact honly j hj hm
    · obtain ⟨j, hj, hm⟩ := hV k i
      rw [hi] at hm
      exact honly j hj hm
  have hsep : ∀ k ∈ K, minimumSeparatorSize α U V ≤
      (Finset.univ.filter fun a ↦ old k a ∧ fut k a).card := by
    intro k hk
    apply Nat.sInf_le
    refine ⟨_, ?_, rfl⟩
    set S := Finset.univ.filter fun a ↦ old k a ∧ fut k a
    have hprop : ∀ x y : Fin t, y ∉ S → α.Adj x y → ¬ old k x → ¬ old k y := by
      intro x y hy hxy hnx hoy
      obtain ⟨j, hjk, hxj, hyj⟩ := hedge k x y hxy
      rcases lt_or_gt_of_ne (hr.ne hjk) with h | h
      · exact hnx ⟨j, h, hxj⟩
      · refine hy ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hoy, j, h, hyj⟩
    have hreach : ∀ x y : {w | w ∉ S}, (α.induce {w | w ∉ S}).Reachable x y →
        ¬ old k x → ¬ old k y := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact id
      | @cons x y z h _ ih =>
        exact fun hx ↦ ih (hprop _ _ y.2 (SimpleGraph.comap_adj.mp h) hx)
    intro i j hUi hVj hr'
    rcases hK k hk with ⟨hUo, hVf⟩ | ⟨hUf, hVo⟩
    · have hVnew : ¬ old k (V j) := fun ho ↦ hVj (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ho, hVf j⟩)
      exact hreach _ _ hr'.symm hVnew (hUo i)
    · have hUnew : ¬ old k (U i) := fun ho ↦ hUi (by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ho, hUf i⟩)
      exact hreach _ _ hr' hUnew (hVo j)
  calc 2 * W.card + K.card * minimumSeparatorSize α U V
      ≤ (∑ k, (Finset.univ.filter fun a ↦ ¬ old k a).card) +
          (∑ k, (Finset.univ.filter fun a ↦ ¬ fut k a).card) +
          ∑ k ∈ K, (Finset.univ.filter fun a ↦ old k a ∧ fut k a).card := by
        have := Finset.card_nsmul_le_sum K _ _ hsep
        rw [smul_eq_mul] at this
        omega
    _ ≤ (∑ k, (Finset.univ.filter fun a ↦ ¬ old k a).card) +
          (∑ k, (Finset.univ.filter fun a ↦ ¬ fut k a).card) +
          ∑ k, (Finset.univ.filter fun a ↦ old k a ∧ fut k a).card := by
        gcongr
        exact Finset.subset_univ K
    _ = ∑ k, (t + (Finset.univ.filter fun a ↦ ¬ old k a ∧ ¬ fut k a).card) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hsplit k
    _ ≤ ∑ _k : ι, (t + (isolatedVertices α U V).card) :=
        Finset.sum_le_sum fun k _ ↦ Nat.add_le_add_left (hiso k) t
    _ = Fintype.card ι * (t + (isolatedVertices α U V).card) := by
        simp [Finset.sum_const, Finset.card_univ]

/-- There are at most `D ^ Fintype.card X * n ^ D` maps `X → Fin n` with at most `D` values:
each one factors through `Fin D`. -/
private theorem card_filter_card_image_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (D : ℕ) :
    (Finset.univ.filter fun f : X → Fin n ↦ (Finset.univ.image f).card ≤ D).card ≤
      D ^ Fintype.card X * n ^ D := by
  calc _ ≤ (Finset.univ.image fun p : (X → Fin D) × (Fin D → Fin n) ↦ p.2 ∘ p.1).card := by
        apply Finset.card_le_card
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        set T := Finset.univ.image f
        let e : T ↪ Fin D := T.equivFin.toEmbedding.trans (Fin.castLEEmb hf)
        refine ⟨fun x ↦ e ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩,
          Function.extend e (fun y ↦ y.1) (fun _ ↦ ⟨0, hn⟩), ?_⟩
        funext x
        exact e.injective.extend_apply _ _ _
    _ ≤ (Finset.univ : Finset ((X → Fin D) × (Fin D → Fin n))).card := Finset.card_image_le
    _ = D ^ Fintype.card X * n ^ D := by simp [Finset.card_univ]

/-! ### Averaging the signs over all graphs -/

open Classical in
/-- Toggling the edge `s(x, y)` flips its sign and keeps all other signs. -/
private theorem edgeSign_symmDiff_edge {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n}
    (hxy : x ≠ y) (e : Sym2 (Fin n)) :
    edgeSign (symmDiff G (SimpleGraph.edge x y)) e =
      (if e = s(x, y) then -1 else 1) * edgeSign G e := by
  have hmem : e ∈ (symmDiff G (SimpleGraph.edge x y)).edgeSet ↔
      (e ∈ G.edgeSet ↔ e ≠ s(x, y)) := by
    rw [symmDiff_def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
      SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_edge_of_ne hxy]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  unfold edgeSign
  by_cases hef : e = s(x, y) <;> by_cases heG : e ∈ G.edgeSet <;> simp_all

open Classical in
/-- If no copy other than `k` has both ends of the image of the edge `s(a, b)` in copy `k` among
its labels, the product of the signs of all image edges sums to zero over all graphs. -/
private theorem sum_prod_edgeSign_eq_zero {t n : ℕ} (α : SimpleGraph (Fin t)) {ι : Type*}
    [Fintype ι] (φ : ι → Fin t ↪ Fin n) (k : ι) (a b : Fin t) (hab : α.Adj a b)
    (huniq : ∀ j ≠ k, ¬ (φ k a ∈ Set.range (φ j) ∧ φ k b ∈ Set.range (φ j))) :
    ∑ G : SimpleGraph (Fin n), ∏ j, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (φ j) e) = 0 := by
  have hne : φ k a ≠ φ k b := (φ k).injective.ne hab.ne
  set H : SimpleGraph (Fin n) := SimpleGraph.edge (φ k a) (φ k b)
  set F : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ ∏ j, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (φ j) e) with hF
  have hsigns : ∏ j, ∏ e ∈ α.edgeFinset,
      (if Sym2.map (φ j) e = s(φ k a, φ k b) then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_eq_single k]
    · rw [Finset.prod_eq_single s(a, b)]
      · simp
      · intro e _ hne'
        refine ite_eq_right fun heq ↦ hne' ?_
        apply Sym2.map.injective (φ k).injective
        simpa using heq
      · intro h
        exact absurd (SimpleGraph.mem_edgeFinset.mpr hab) h
    · intro j _ hjk
      apply Finset.prod_eq_one
      intro e _
      refine ite_eq_right fun heq ↦ huniq j hjk ?_
      induction e using Sym2.ind with
      | mk x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
        · exact ⟨⟨y, h2⟩, ⟨x, h1⟩⟩
    · simp
  have hflip : ∀ G, F (symmDiff G H) = - F G := by
    intro G
    simp only [hF, H, edgeSign_symmDiff_edge G hne, Finset.prod_mul_distrib, hsigns]
    ring
  have hinv : Function.Involutive fun G : SimpleGraph (Fin n) ↦ symmDiff G H :=
    fun G ↦ symmDiff_symmDiff_cancel_right H G
  have hsum := Equiv.sum_comp (hinv.toPerm _) F
  simp only [Function.Involutive.coe_toPerm, hflip, Finset.sum_neg_distrib] at hsum
  change ∑ G, F G = 0
  linarith

open Classical in
/-- A product of edge signs is at most `1`. -/
private theorem prod_edgeSign_le_one {t n : ℕ} (α : SimpleGraph (Fin t)) {ι : Type*}
    [Fintype ι] (φ : ι → Fin t ↪ Fin n) (G : SimpleGraph (Fin n)) :
    ∏ j, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (φ j) e) ≤ 1 := by
  have h : ∀ e, |edgeSign G e| = 1 := by
    intro e
    unfold edgeSign
    split_ifs <;> simp
  calc _ ≤ |∏ j, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (φ j) e)| := le_abs_self _
    _ = 1 := by simp [Finset.abs_prod, h]

/-! ### The trace bound -/

/-- The square of the Euclidean operator norm is at most the sum of the squares of the entries,
the square of the Frobenius norm. -/
private theorem l2_opNorm_sq_le_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have hS : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := by positivity
  have h : ‖A‖ ≤ √(∑ i, ∑ j, A i j ^ 2) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hS]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    gcongr with i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ‖A‖ ^ 2 ≤ (√(∑ i, ∑ j, A i j ^ 2)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hS

/-- For `L = 2 ^ (r + 1)`, the `2 * L`-th power of the Euclidean operator norm of `A` is at most
the trace of `(Aᴴ * A) ^ L`. -/
private theorem norm_pow_le_trace {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (r : ℕ) :
    ‖A‖ ^ (2 * 2 ^ (r + 1)) ≤ Matrix.trace ((A.conjTranspose * A) ^ 2 ^ (r + 1)) := by
  set B := A.conjTranspose * A with hB
  have hsa : IsSelfAdjoint B := (Matrix.isHermitian_conjTranspose_mul_self A).isSelfAdjoint
  have hnB : ‖B‖ = ‖A‖ ^ 2 := by rw [hB, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  set C := B ^ 2 ^ r with hC
  have hsaC : IsSelfAdjoint C := hsa.pow _
  have hsymm : ∀ i j, C j i = C i j := by
    intro i j
    have := congrFun (congrFun hsaC i) j
    simpa [Matrix.star_apply] using this
  have hnC : ‖C‖ = ‖A‖ ^ 2 ^ (r + 1) := by
    rw [hC, hsa.norm_pow_two_pow, hnB, ← pow_mul, pow_succ, mul_comm]
  have htr : Matrix.trace (B ^ 2 ^ (r + 1)) = ∑ i, ∑ j, C i j ^ 2 := by
    rw [pow_succ, pow_mul, sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, ← hC, hsymm i j]
  calc ‖A‖ ^ (2 * 2 ^ (r + 1)) = ‖C‖ ^ 2 := by rw [hnC, ← pow_mul, mul_comm]
    _ ≤ ∑ i, ∑ j, C i j ^ 2 := l2_opNorm_sq_le_sum_sq C
    _ = _ := htr.symm

/-- The entries of a matrix power are sums over paths. -/
private theorem pow_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (r : ℕ) (i j : ι) :
    (B ^ r) i j = ∑ p : Fin (r + 1) → ι,
      if p 0 = i ∧ p (Fin.last r) = j then ∏ k : Fin r, B (p k.castSucc) (p k.succ) else 0 := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Fin.last, ite_and, Finset.sum_ite_eq']
  | succ r ih =>
    have hR : ∑ p : Fin (r + 2) → ι, (if p 0 = i ∧ p (Fin.last (r + 1)) = j then
        ∏ k : Fin (r + 1), B (p k.castSucc) (p k.succ) else 0) =
        ∑ q : Fin (r + 1) → ι, if q 0 = i then
          (∏ k : Fin r, B (q k.castSucc) (q k.succ)) * B (q (Fin.last r)) j else 0 := by
      rw [← (Fin.snocEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Fin.succ_last, Fin.succ_castSucc, Fin.snoc_apply_zero]
      by_cases hq : q 0 = i <;> simp [hq, Finset.sum_ite_eq']
    rw [hR, pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q 0 = i <;> simp [hq, Finset.sum_ite_eq]

/-- The trace of a matrix power is a sum over closed paths. -/
private theorem trace_pow_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (r : ℕ) :
    Matrix.trace (B ^ r) = ∑ p : Fin (r + 1) → ι,
      if p 0 = p (Fin.last r) then ∏ k : Fin r, B (p k.castSucc) (p k.succ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, pow_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [eq_comm]

/-! ### Chains of labellings -/

/-- The labelling of copy `x` in a chain of labellings. -/
private def chainCopy {t u n L : ℕ}
    (c : Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) (x : Fin L × Bool) :
    Fin t ↪ Fin n :=
  if x.2 then (c x.1).2.2 else (c x.1).2.1

/-- The gluing constraints of the closed chains in the expansion of `tr ((Mᴴ * M) ^ L)`. -/
private def IsChain {t u v n L : ℕ} (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t)
    (p : Fin (L + 1) → (Fin v ↪ Fin n))
    (c : Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) : Prop :=
  p 0 = p (Fin.last L) ∧ ∀ k, ((∀ i, (c k).2.1 (U i) = (c k).1 i) ∧
    (∀ j, (c k).2.1 (V j) = p k.castSucc j)) ∧ ((∀ i, (c k).2.2 (U i) = (c k).1 i) ∧
    (∀ j, (c k).2.2 (V j) = p k.succ j))

/-- Both ends of every edge of every copy are labels of one other copy. -/
private def IsPaired {t n : ℕ} (α : SimpleGraph (Fin t)) {ι : Type*}
    (φ : ι → Fin t ↪ Fin n) : Prop :=
  ∀ x a b, α.Adj a b → ∃ y ≠ x, φ x a ∈ Set.range (φ y) ∧ φ x b ∈ Set.range (φ y)

open Classical in
/-- The trace of `(Mᴴ * M) ^ L` for a graph matrix `M` is a sum over the closed chains of
labellings, each weighted by the product of the signs of all its image edges. -/
private theorem trace_pow_graphMatrix_eq_sum {t u v n : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (G : SimpleGraph (Fin n)) (L : ℕ) :
    Matrix.trace (((graphMatrix α U V n G).conjTranspose * graphMatrix α U V n G) ^ L) =
      ∑ p : Fin (L + 1) → (Fin v ↪ Fin n),
        ∑ c : Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n),
          if IsChain U V p c then
            ∏ x, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (chainCopy c x) e)
          else 0 := by
  rw [trace_pow_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hB : ∀ x y, ((graphMatrix α U V n G).conjTranspose * graphMatrix α U V n G) x y =
      ∑ c : (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n),
        if ((∀ i, c.2.1 (U i) = c.1 i) ∧ (∀ j, c.2.1 (V j) = x j)) ∧
            ((∀ i, c.2.2 (U i) = c.1 i) ∧ (∀ j, c.2.2 (V j) = y j)) then
          (∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map c.2.1 e)) *
            ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map c.2.2 e)
        else 0 := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, graphMatrix,
      Finset.sum_mul_sum, Fintype.sum_prod_type, ite_zero_mul_ite_zero]
  simp only [hB, Fintype.prod_sum, Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  split_ifs with h
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [IsChain, h, true_and]
    split_ifs
    · simp only [Fintype.prod_prod_type, Fintype.prod_bool, chainCopy, ite_true]
      exact Finset.prod_congr rfl fun k _ ↦ mul_comm _ _
    · rfl
  · symm
    exact Finset.sum_eq_zero fun c _ ↦ by simp [IsChain, h]

open Classical in
/-- Summed over all graphs, the product of the edge signs of a family of copies is at most the
number of graphs, and at most `0` unless the family is paired. -/
private theorem sum_prod_edgeSign_le {t n : ℕ} (α : SimpleGraph (Fin t)) {ι : Type*}
    [Fintype ι] (φ : ι → Fin t ↪ Fin n) :
    ∑ G : SimpleGraph (Fin n), ∏ x, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (φ x) e) ≤
      if IsPaired α φ then (Fintype.card (SimpleGraph (Fin n)) : ℝ) else 0 := by
  split_ifs with h
  · calc _ ≤ ∑ _G : SimpleGraph (Fin n), (1 : ℝ) :=
          Finset.sum_le_sum fun G _ ↦ prod_edgeSign_le_one α φ G
      _ = _ := by simp
  · simp only [IsPaired, not_forall, exists_prop] at h
    obtain ⟨x, a, b, hab, hx⟩ := h
    refine (sum_prod_edgeSign_eq_zero α φ x a b hab fun y hy ⟨h1, h2⟩ ↦ hx ?_).le
    exact ⟨y, hy, h1, h2⟩

open Classical in
/-- Summed over all graphs, the trace of `(Mᴴ * M) ^ L` is at most the number of graphs times
the number of paired closed chains. -/
private theorem sum_trace_pow_le {t u v n : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) (L : ℕ) :
    ∑ G : SimpleGraph (Fin n),
        Matrix.trace (((graphMatrix α U V n G).conjTranspose * graphMatrix α U V n G) ^ L) ≤
      Fintype.card (SimpleGraph (Fin n)) *
        ((Finset.univ.filter fun pc : (Fin (L + 1) → (Fin v ↪ Fin n)) ×
            (Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) ↦
          IsChain U V pc.1 pc.2 ∧ IsPaired α (chainCopy pc.2)).card : ℝ) := by
  simp_rw [trace_pow_graphMatrix_eq_sum]
  calc _ = ∑ pc : (Fin (L + 1) → (Fin v ↪ Fin n)) ×
          (Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)),
        if IsChain U V pc.1 pc.2 then ∑ G : SimpleGraph (Fin n),
          ∏ x, ∏ e ∈ α.edgeFinset, edgeSign G (Sym2.map (chainCopy pc.2 x) e) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> simp
    _ ≤ ∑ pc : (Fin (L + 1) → (Fin v ↪ Fin n)) ×
          (Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)),
        if IsChain U V pc.1 pc.2 ∧ IsPaired α (chainCopy pc.2) then
          (Fintype.card (SimpleGraph (Fin n)) : ℝ) else 0 := by
        refine Finset.sum_le_sum fun pc _ ↦ ?_
        by_cases h1 : IsChain U V pc.1 pc.2
        · simp only [h1, true_and, ite_true]
          exact sum_prod_edgeSign_le α _
        · simp [h1]
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]

/-- The full vertex set is a separator, so the minimum separator size is at most `t`. -/
private theorem minimumSeparatorSize_le {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) : minimumSeparatorSize α U V ≤ t := by
  have h : IsSeparator α U V Finset.univ := fun i _ hU ↦ absurd (Finset.mem_univ _) hU
  calc minimumSeparatorSize α U V ≤ (Finset.univ : Finset (Fin t)).card :=
        Nat.sInf_le ⟨_, h, rfl⟩
    _ = t := by simp

open Classical in
/-- The paired closed chains of `2 * L` copies number at most `D ^ (2 * L * t) * n ^ D`, where
`D = L * (t + i - s) + s` bounds the number of labels of each of them. -/
private theorem card_isChain_isPaired_le {t u v n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (α : SimpleGraph (Fin t)) (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) :
    (Finset.univ.filter fun pc : (Fin (L + 1) → (Fin v ↪ Fin n)) ×
        (Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) ↦
      IsChain U V pc.1 pc.2 ∧ IsPaired α (chainCopy pc.2)).card ≤
    (L * (t + (isolatedVertices α U V).card - minimumSeparatorSize α U V) +
        minimumSeparatorSize α U V) ^ (2 * L * t) *
      n ^ (L * (t + (isolatedVertices α U V).card - minimumSeparatorSize α U V) +
        minimumSeparatorSize α U V) := by
  set s := minimumSeparatorSize α U V
  set i := (isolatedVertices α U V).card
  have hs : s ≤ t := minimumSeparatorSize_le α U V
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  set D := (L' + 1) * (t + i - s) + s with hD
  calc _ ≤ (Finset.univ.filter fun f : (Fin (L' + 1) × Bool) × Fin t → Fin n ↦
          (Finset.univ.image f).card ≤ D).card := by
        refine Finset.card_le_card_of_injOn (fun pc x ↦ chainCopy pc.2 x.1 x.2) ?_ ?_
        · rintro ⟨p, c⟩ hpc
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hpc ⊢
          obtain ⟨⟨hp0, hc⟩, hpair⟩ := hpc
          set W := Finset.univ.biUnion fun x ↦ Finset.univ.map (chainCopy c x)
          have hsub : (Finset.univ.image fun x : (Fin (L' + 1) × Bool) × Fin t ↦
              chainCopy c x.1 x.2) ⊆ W := by
            intro y hy
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
            obtain ⟨⟨x, a⟩, rfl⟩ := hy
            simp only [W, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
            exact ⟨x, a, rfl⟩
          let r : Fin (L' + 1) × Bool → ℕ := fun x ↦ 2 * x.1.val + if x.2 then 1 else 0
          have hr : Function.Injective r := by
            rintro ⟨k, b⟩ ⟨k', b'⟩ h
            simp only [r] at h
            cases b <;> cases b' <;>
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_eq_mul_left_iff,
                OfNat.ofNat_ne_zero, or_false, Nat.add_right_cancel_iff] at h
            all_goals first | omega | exact Prod.ext (Fin.ext h) rfl
          have hprev : ∀ k : Fin (L' + 1), ∃ k' : Fin (L' + 1),
              p k.castSucc = p k'.succ ∧ (k.val ≠ 0 → k'.val + 1 = k.val) := by
            intro k
            by_cases hk : k.val = 0
            · refine ⟨Fin.last L', ?_, fun h ↦ absurd hk h⟩
              have : k = 0 := Fin.ext hk
              rw [this, Fin.castSucc_zero, Fin.succ_last, hp0]
            · refine ⟨⟨k.val - 1, by omega⟩, ?_, fun _ ↦ Nat.sub_add_cancel (by omega)⟩
              congr 1
              ext
              simp only [Fin.val_castSucc, Fin.val_succ]
              omega
          have hnext : ∀ k : Fin (L' + 1), ∃ k' : Fin (L' + 1),
              p k.succ = p k'.castSucc ∧ (k.val + 1 < L' + 1 → k'.val = k.val + 1) := by
            intro k
            by_cases hk : k.val + 1 < L' + 1
            · exact ⟨⟨k.val + 1, hk⟩, by congr 1, fun _ ↦ rfl⟩
            · refine ⟨0, ?_, fun h ↦ absurd h hk⟩
              have : k = Fin.last L' := Fin.ext (by simp only [Fin.val_last]; omega)
              rw [this, Fin.succ_last, Fin.castSucc_zero, hp0]
          have hmain := two_mul_card_add_le α U V r hr (chainCopy c)
            (Finset.univ \ {(0, false), (Fin.last L', true)}) hpair ?_ ?_ ?_
          · have hK : (Finset.univ \ ({(0, false), (Fin.last L', true)} :
                Finset (Fin (L' + 1) × Bool))).card = (L' + 1) * 2 - 2 := by
              rw [Finset.card_univ_sdiff, Finset.card_pair (by simp)]
              simp
            rw [hK] at hmain
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hmain
            refine (Finset.card_le_card hsub).trans ?_
            have h2 : (L' + 1) * 2 - 2 = L' * 2 := by omega
            rw [h2] at hmain
            obtain ⟨a, ha⟩ : ∃ a, t + i = a + s := ⟨t + i - s, by omega⟩
            have hsub' : t + i - s = a := by omega
            rw [hD, hsub']
            rw [ha] at hmain
            nlinarith
          · rintro ⟨k, b⟩ j
            refine ⟨(k, !b), by simp, ?_⟩
            cases b
            · exact ⟨U j, by simp [chainCopy, (hc k).1.1 j, (hc k).2.1 j]⟩
            · exact ⟨U j, by simp [chainCopy, (hc k).1.1 j, (hc k).2.1 j]⟩
          · rintro ⟨k, b⟩ j
            cases b
            · obtain ⟨k', hk', -⟩ := hprev k
              refine ⟨(k', true), by simp, V j, ?_⟩
              simp [chainCopy, (hc k).1.2 j, (hc k').2.2 j, hk']
            · obtain ⟨k', hk', -⟩ := hnext k
              refine ⟨(k', false), by simp, V j, ?_⟩
              simp [chainCopy, (hc k).2.2 j, (hc k').1.2 j, hk']
          · rintro ⟨k, b⟩ hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hx
            cases b
            · have hk : k.val ≠ 0 := fun h ↦ hx.1 (by simp [Fin.ext_iff, h])
              obtain ⟨k', hk', hk'v⟩ := hprev k
              right
              refine ⟨fun j ↦ ⟨(k, true), by simp [r], U j, ?_⟩, fun j ↦ ⟨(k', true), ?_, V j, ?_⟩⟩
              · simp [chainCopy, (hc k).1.1 j, (hc k).2.1 j]
              · simp only [↓reduceIte, Bool.false_eq_true, add_zero, r]
                omega
              · simp [chainCopy, (hc k).1.2 j, (hc k').2.2 j, hk']
            · have hk : k.val + 1 < L' + 1 := by
                have h1 : k ≠ Fin.last L' := fun h ↦ hx.2 (by simp [h])
                have h2 := k.isLt
                have h3 : k.val ≠ L' := fun h ↦ h1 (Fin.ext (by simp [h]))
                omega
              obtain ⟨k', hk', hk'v⟩ := hnext k
              left
              refine ⟨fun j ↦ ⟨(k, false), by simp [r], U j, ?_⟩,
                fun j ↦ ⟨(k', false), ?_, V j, ?_⟩⟩
              · simp [chainCopy, (hc k).1.1 j, (hc k).2.1 j]
              · simp only [↓reduceIte, Bool.false_eq_true, add_zero, r]
                omega
              · simp [chainCopy, (hc k).2.2 j, (hc k').1.2 j, hk']
        · rintro ⟨p, c⟩ hpc ⟨p', c'⟩ hpc' heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hpc hpc'
          obtain ⟨⟨hp0, hc⟩, -⟩ := hpc
          obtain ⟨⟨hp0', hc'⟩, -⟩ := hpc'
          have h1 : ∀ k, (c k).2.1 = (c' k).2.1 := fun k ↦ Function.Embedding.ext fun a ↦ by
            simpa [chainCopy] using congrFun heq ((k, false), a)
          have h2 : ∀ k, (c k).2.2 = (c' k).2.2 := fun k ↦ Function.Embedding.ext fun a ↦ by
            simpa [chainCopy] using congrFun heq ((k, true), a)
          have h0 : ∀ k, (c k).1 = (c' k).1 := fun k ↦ Function.Embedding.ext fun j ↦ by
            rw [← (hc k).1.1 j, ← (hc' k).1.1 j, h1 k]
          have hcs : ∀ k : Fin (L' + 1), p k.castSucc = p' k.castSucc := fun k ↦
            Function.Embedding.ext fun j ↦ by rw [← (hc k).1.2 j, ← (hc' k).1.2 j, h1 k]
          have hpp : p = p' := by
            funext m
            rcases Fin.eq_castSucc_or_eq_last m with ⟨k, rfl⟩ | rfl
            · exact hcs k
            · have := hcs 0
              rw [Fin.castSucc_zero] at this
              rw [← hp0, ← hp0', this]
          have hcc : c = c' := funext fun k ↦ Prod.ext (h0 k) (Prod.ext (h1 k) (h2 k))
          rw [hpp, hcc]
    _ ≤ D ^ Fintype.card ((Fin (L' + 1) × Bool) × Fin t) * n ^ D :=
        card_filter_card_image_le hn D
    _ = _ := by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring

/-! ### The binomial random graph with `p = 1 / 2` -/

/-- Singletons of simple graphs on `Fin n` are measurable. -/
private theorem measurableSet_singleton_simpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have h : ({G} : Set (SimpleGraph (Fin n))) = SimpleGraph.Adj ⁻¹' {G.Adj} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ SimpleGraph.ext h⟩
  rw [h]
  exact SimpleGraph.measurable_adj (measurableSet_singleton _)

/-- Under `G(n, 1/2)`, every graph has probability `(1 / 2) ^ (n.choose 2)`. -/
private theorem binomialRandom_half_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G} =
      ((1 / 2 : NNReal) : ENNReal) ^ n.choose 2 := by
  classical
  have hq1 : unitInterval.toNNReal (⟨1 / 2, by norm_num⟩ : unitInterval) = 1 / 2 := by
    apply NNReal.eq
    rw [show ((unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : NNReal) : ℝ) = 1 / 2 from rfl]
    norm_num
  have hq2 : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = 1 / 2 := by
    apply NNReal.eq
    rw [show ((unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : NNReal) : ℝ) =
      1 - 1 / 2 from unitInterval.coe_symm_eq _]
    norm_num
  have hle : G.edgeSet.ncard ≤ (Nat.card (Fin n)).choose 2 := by
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  rw [SimpleGraph.binomialRandom_singleton, hq1, hq2, ← pow_add, Nat.add_sub_cancel' hle,
    Nat.card_eq_fintype_card, Fintype.card_fin]

open Classical in
/-- Under `G(n, 1/2)`, the probability of an event is its number of graphs over the number of
all graphs. -/
private theorem binomialRandom_half_le {n : ℕ} (P : SimpleGraph (Fin n) → Prop) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ ε * Fintype.card (SimpleGraph (Fin n))) :
    SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G | P G} ≤ ENNReal.ofReal ε := by
  set μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  set w : ENNReal := ((1 / 2 : NNReal) : ENNReal) ^ n.choose 2
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    ⟨measurableSet_singleton_simpleGraph⟩
  have hS : μ {G | P G} = (Finset.univ.filter P).card * w := by
    have : {G | P G} = ↑(Finset.univ.filter P) := by ext; simp
    rw [this, ← MeasureTheory.sum_measure_singleton]
    simp only [μ, binomialRandom_half_singleton, Finset.sum_const, nsmul_eq_mul, w]
  have h1 : (Fintype.card (SimpleGraph (Fin n)) : ENNReal) * w = 1 := by
    rw [← MeasureTheory.measure_univ (μ := μ), ← Finset.coe_univ,
      ← MeasureTheory.sum_measure_singleton]
    simp only [μ, binomialRandom_half_singleton, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, w]
  calc μ {G | P G} = (Finset.univ.filter P).card * w := hS
    _ ≤ ENNReal.ofReal (ε * Fintype.card (SimpleGraph (Fin n))) * w := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal ε * ((Fintype.card (SimpleGraph (Fin n)) : ENNReal) * w) := by
        rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_natCast, mul_assoc]
    _ = ENNReal.ofReal ε := by rw [h1, mul_one]

/-! ### The norm bound -/

/-- For each fixed finite shape, the Euclidean operator norm of its graph matrix under
`G(n, 1/2)` is at most a constant times a power of `log n` times
`n ^ ((t - minimumSeparatorSize + isolatedVertices.card) / 2)` with high probability.
Here high probability means that for every positive error tolerance, this bound fails with
probability at most that tolerance for all sufficiently large `n`; the constant and logarithmic
power depend only on the shape and its ordered boundary tuples. Separators may contain endpoints.

Sources: C. Jones, A. Potechin, G. Rajendran, M. Tulsiani, J. Xu, “Sum-of-Squares Lower Bounds for
Sparse Independent Set”, arXiv:2111.09250, §6.10, Theorem 6.60 for ordered tuples at `p = 1/2`;
Corollary 6.64 gives the related set-indexed bound with the isolated-vertex term, not this
ordered-tuple statement; K. Ahn, D. Medarametla, A. Potechin, “Graph matrices: norm bounds and
applications”, arXiv:1604.03423, Theorem 2.24; B. Barak, S. B. Hopkins, J. Kelner, P. K. Kothari, A.
Moitra, A. Potechin, “A nearly tight sum-of-squares lower bound for the planted clique problem”,
arXiv:1604.03084. -/
public theorem graphMatrix_norm_bound {t u v : ℕ} (α : SimpleGraph (Fin t))
    (U : Fin u ↪ Fin t) (V : Fin v ↪ Fin t) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
          {G | C * (Real.log (n : ℝ)) ^ k *
            (n : ℝ) ^ (((t : ℝ) - (minimumSeparatorSize α U V : ℝ) +
              ((isolatedVertices α U V).card : ℝ)) / 2) < ‖graphMatrix α U V n G‖} ≤
          ENNReal.ofReal ε := by
  classical
  have hs : minimumSeparatorSize α U V ≤ t := minimumSeparatorSize_le α U V
  have hi : (isolatedVertices α U V).card ≤ t := by
    simpa using Finset.card_le_univ (isolatedVertices α U V)
  refine ⟨2 * (12 * ((t : ℝ) + 1)) ^ t, t, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have h2N : 2 ≤ 2 ^ (N + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨2 ^ (N + 1), h2N, fun n hn ↦ ?_⟩
  set s := minimumSeparatorSize α U V
  set i := (isolatedVertices α U V).card
  have hn2 : 2 ≤ n := h2N.trans hn
  set ℓ := Nat.log 2 n
  have hℓN : N + 1 ≤ ℓ := by
    calc N + 1 = Nat.log 2 (2 ^ (N + 1)) := (Nat.log_pow (by norm_num) _).symm
      _ ≤ ℓ := Nat.log_mono_right hn
  have hℓ0 : ℓ ≠ 0 := by omega
  set m := Nat.log 2 ℓ
  set L := 2 ^ (m + 1) with hL
  have hLℓ : ℓ < L := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hL2ℓ : L ≤ 2 * ℓ := by
    have : 2 ^ m ≤ ℓ := Nat.pow_log_le_self 2 hℓ0
    rw [hL, pow_succ]
    omega
  have hL0 : 0 < L := by positivity
  have hnL : n < 2 ^ L := by
    calc n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLℓ
  have h2ℓ : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 (by omega)
  set D := L * (t + i - s) + s with hD
  set y : ℝ := (n : ℝ) ^ (((t : ℝ) - s + i) / 2)
  set lam : ℝ := 2 * (12 * ((t : ℝ) + 1)) ^ t * Real.log n ^ t * y with hlam
  have hn0 : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlam0 : 0 < lam := by positivity
  have hDle : (D : ℝ) ≤ 6 * ((t : ℝ) + 1) * Real.log n := by
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num at this ⊢
      linarith
    have hℓlog : (ℓ : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2ℓ)
    have h1 : D ≤ 2 * L * t := by
      have h3 : s ≤ L * s := Nat.le_mul_of_pos_left s hL0
      have h4 : L * (t + i - s) + L * s = L * (t + i) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have h5 : L * (t + i) ≤ L * (2 * t) := Nat.mul_le_mul_left L (by omega)
      calc D = L * (t + i - s) + s := hD
        _ ≤ L * (2 * t) := by omega
        _ = 2 * L * t := by ring
    have h2 : (L : ℝ) ≤ 2 * ℓ := by exact_mod_cast hL2ℓ
    have h3 : (ℓ : ℝ) ≤ 3 / 2 * Real.log n := by nlinarith
    calc (D : ℝ) ≤ 2 * L * t := by exact_mod_cast h1
      _ ≤ 2 * (2 * ℓ) * t := by gcongr
      _ ≤ 2 * (2 * (3 / 2 * Real.log n)) * ((t : ℝ) + 1) := by
          gcongr
          linarith
      _ = 6 * ((t : ℝ) + 1) * Real.log n := by ring
  have hns : (n : ℝ) ^ s ≤ 2 ^ (2 * L * t) := by
    have : n ^ s ≤ 2 ^ (2 * L * t) := by
      calc n ^ s ≤ n ^ t := Nat.pow_le_pow_right (by omega) hs
        _ ≤ (2 ^ L) ^ t := Nat.pow_le_pow_left hnL.le t
        _ = 2 ^ (L * t) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * L * t) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast this
  have hnD : (n : ℝ) ^ D = y ^ (2 * L) * (n : ℝ) ^ s := by
    have hDr : (D : ℝ) = ((t : ℝ) - s + i) / 2 * ((2 * L : ℕ) : ℝ) + s := by
      rw [hD]
      push_cast [Nat.cast_sub (by omega : s ≤ t + i)]
      ring
    rw [← Real.rpow_natCast (n : ℝ) D, hDr, Real.rpow_add hn0, Real.rpow_mul hn0.le,
      Real.rpow_natCast, Real.rpow_natCast]
  have hεL : 1 ≤ ε * 2 ^ (2 * L) := by
    have h1 : (1 / 2 : ℝ) ^ (2 * L) ≤ (1 / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (2 * L) * 2 ^ (2 * L) = 1 := by
      rw [← mul_pow]
      norm_num
    have h3 : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    nlinarith
  have hcount : (D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ D ≤ ε * lam ^ (2 * L) := by
    set K : ℝ := 12 * ((t : ℝ) + 1) * Real.log n with hK
    have hlamK : lam = 2 * K ^ t * y := by
      rw [hlam, hK, mul_pow (12 * ((t : ℝ) + 1)) (Real.log n) t]
      ring
    have hD' : (D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ s ≤ K ^ (2 * L * t) := by
      calc (D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ s ≤
            (6 * ((t : ℝ) + 1) * Real.log n) ^ (2 * L * t) * 2 ^ (2 * L * t) := by
            gcongr
        _ = K ^ (2 * L * t) := by
            rw [← mul_pow, hK]
            ring
    calc (D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ D =
          ((D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ s) * y ^ (2 * L) := by
          rw [hnD]
          ring
      _ ≤ K ^ (2 * L * t) * y ^ (2 * L) := by gcongr
      _ ≤ (ε * 2 ^ (2 * L)) * (K ^ (2 * L * t) * y ^ (2 * L)) :=
          le_mul_of_one_le_left (by positivity) hεL
      _ = ε * lam ^ (2 * L) := by
          rw [hlamK]
          ring
  refine binomialRandom_half_le (fun G ↦ lam < ‖graphMatrix α U V n G‖) hε.le ?_
  set S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ lam < ‖graphMatrix α U V n G‖
  have key : (S.card : ℝ) * lam ^ (2 * L) ≤
      (ε * Fintype.card (SimpleGraph (Fin n))) * lam ^ (2 * L) := by
    calc (S.card : ℝ) * lam ^ (2 * L) = ∑ G ∈ S, lam ^ (2 * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ G ∈ S, ‖graphMatrix α U V n G‖ ^ (2 * L) := by
          refine Finset.sum_le_sum fun G hG ↦ ?_
          have hG' : lam < ‖graphMatrix α U V n G‖ := (Finset.mem_filter.mp hG).2
          exact (pow_lt_pow_left₀ hG' hlam0.le (by positivity)).le
      _ ≤ ∑ G : SimpleGraph (Fin n), ‖graphMatrix α U V n G‖ ^ (2 * L) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ ≤ ∑ G : SimpleGraph (Fin n), Matrix.trace
            (((graphMatrix α U V n G).conjTranspose * graphMatrix α U V n G) ^ L) :=
          Finset.sum_le_sum fun G _ ↦ norm_pow_le_trace _ m
      _ ≤ Fintype.card (SimpleGraph (Fin n)) *
            ((Finset.univ.filter fun pc : (Fin (L + 1) → (Fin v ↪ Fin n)) ×
              (Fin L → (Fin u ↪ Fin n) × (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) ↦
              IsChain U V pc.1 pc.2 ∧ IsPaired α (chainCopy pc.2)).card : ℝ) :=
          sum_trace_pow_le α U V L
      _ ≤ Fintype.card (SimpleGraph (Fin n)) * ((D : ℝ) ^ (2 * L * t) * (n : ℝ) ^ D) := by
          gcongr
          exact_mod_cast card_isChain_isPaired_le (by omega) hL0 α U V
      _ ≤ Fintype.card (SimpleGraph (Fin n)) * (ε * lam ^ (2 * L)) := by gcongr
      _ = (ε * Fintype.card (SimpleGraph (Fin n))) * lam ^ (2 * L) := by ring
  exact le_of_mul_le_mul_right key (pow_pos hlam0 _)

end MathlibExt.Logic.GraphMatricesNormBoundsWanted
