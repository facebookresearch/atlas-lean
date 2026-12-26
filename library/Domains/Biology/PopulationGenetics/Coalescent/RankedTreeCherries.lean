/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.FMatrix
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The cherry count of an unordered ranked binary tree

An internal vertex is a cherry if its two children are leaves. In a ranked history it creates
exactly one block of size two. The block may persist for several ranks: we count distinct
blocks, not the number of partitions in which they occur. Relabeling leaves preserves the
count, so it descends to the existing quotient of histories by leaf permutations.

Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under the
coalescent model*, §2.1 and Proposition 2, [arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

open scoped Pointwise

/-- All distinct blocks with `k` leaves occurring at any rank, counted once across ranks. -/
def blocksOfCard (k : ℕ) {n : ℕ} (L : List (Finset (Finset (Fin n)))) : Finset (Finset (Fin n)) :=
  (L.toFinset.biUnion id).filter fun B => B.card = k

/-- Relabeling the leaves permutes the selected blocks and preserves their cardinality. -/
theorem blocksOfCard_relabel (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L : List (Finset (Finset (Fin n)))) :
    blocksOfCard k (L.map (σ • ·)) = σ • blocksOfCard k L := by
  ext B
  simp only [blocksOfCard, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
    id_eq, Finset.mem_smul_finset]
  constructor
  · rintro ⟨⟨_, ⟨S, hS, rfl⟩, hB⟩, hc⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_smul_finset.mp hB
    exact ⟨A, ⟨⟨S, hS, hA⟩, (Finset.card_smul_finset σ A).symm.trans hc⟩, rfl⟩
  · rintro ⟨A, ⟨⟨S, hS, hA⟩, hc⟩, rfl⟩
    exact ⟨⟨σ • S, ⟨S, hS, rfl⟩, Finset.smul_mem_smul_finset_iff σ |>.mpr hA⟩,
      (Finset.card_smul_finset σ A).trans hc⟩

/-- The number of distinct `k`-leaf blocks of a ranked shape with one sampling event. -/
def shapeBlockCount (k : ℕ) {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  Quotient.lift (fun h : LabeledRankedHistory n 1 => (blocksOfCard k h.lineages).card)
    (by
      rintro h h' ⟨σ, e⟩
      rw [← e, blocksOfCard_relabel, Finset.card_smul_finset]) t

/-- The number of distinct `k`-leaf blocks in the partitions of a labeled ranked history. -/
def historyBlockCount (k : ℕ) {n : ℕ} (h : RankedHistory n) : ℕ :=
  (blocksOfCard k (partitionsOf h)).card

/-- Projecting a labeled history to its shape preserves the count of `k`-leaf blocks. -/
theorem shapeBlockCount_rankedTreeShape (k : ℕ) {m : ℕ} (h : RankedHistory (m + 1)) :
    shapeBlockCount k h.rankedTreeShape = historyBlockCount k h := rfl

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

namespace MathlibExt.Biology.PopulationGenetics.Coalescent

open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- For an unordered ranked shape $t$, let $U$ be the union of the partitions of any labeled
representative: its elements are the distinct leaf blocks seen at some rank. The cherry count is
$c(t)=|\{B\in U: |B|=2\}|$. -/
def RankedTreeShape.cherries {n : ℕ} (t : RankedTreeShape n 1) : ℕ :=
  shapeBlockCount 2 t

/-- For a labeled history $h$, let $U$ be the union of its ancestral partitions. Its cherry count
is $c(h)=|\{B\in U: |B|=2\}|$: each two-leaf block is counted once, even if it persists for
several ranks. -/
def RankedHistory.cherries {n : ℕ} (h : RankedHistory n) : ℕ :=
  historyBlockCount 2 h

@[simp] theorem RankedHistory.cherries_rankedTreeShape {m : ℕ} (h : RankedHistory (m + 1)) :
    h.rankedTreeShape.cherries = h.cherries := shapeBlockCount_rankedTreeShape 2 h

end MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- Let $H_n$ be the set of ranked labeled histories on $n$ leaves, and let $c(h)$ be the
cherry count. Under random joining, the mass at $k$ is $|\{h\in H_n:c(h)=k\}|/|H_n|$.
The denominator counts histories, not unlabeled shapes. -/
def mass (n k : ℕ) : ℚ :=
  ((Finset.univ.filter (fun h : RankedHistory n => h.cherries = k)).card : ℚ) /
    Fintype.card (RankedHistory n)

/-- Each fiber has exactly its counted mass under the random-joining measure. -/
theorem randomJoining_cherries (n k : ℕ) :
    ((randomJoining n) {h | RankedHistory.cherries h = k}).toReal = (mass n k : ℝ) := by
  let s := Finset.univ.filter (fun h : RankedHistory n => h.cherries = k)
  have hs : (s : Set (RankedHistory n)) = {h | RankedHistory.cherries h = k} := by
    ext h
    simp [s]
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
  simp [mass, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The cherry probability generating polynomial at leaf size $n$ is

$$
G_n(x)=\frac{1}{|H_n|}\sum_{h\in H_n}x^{c(h)}.
$$

Here $H_n$ is the set of equiprobable ranked labeled histories under random joining and $c(h)$
is the cherry count of $h$. -/
noncomputable def pgf (n : ℕ) : Polynomial ℚ :=
  ∑ h : RankedHistory n, Polynomial.monomial h.cherries (1 / (Fintype.card (RankedHistory n) : ℚ))

/-- Coefficient extraction from the fixed-size polynomial recovers the cherry-count marginal. -/
theorem coeff_pgf (n k : ℕ) : (pgf n).coeff k = mass n k := by
  simp only [pgf, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp [mass, Finset.sum_ite, div_eq_mul_inv, eq_comm]

/-- Substituting one for the cherry marker gives total mass one at each leaf size. -/
theorem pgf_eval_one (n : ℕ) : (pgf n).eval 1 = 1 := by
  classical
  let : Nonempty (RankedHistory n) := ⟨fun _ => Classical.ofNonempty⟩
  have hc : (Fintype.card (RankedHistory n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pgf, Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hc

/-- The weighted ordinary generating function for cherries and leaf size is
$F(x,z)=\sum_{n\ge 2}G_n(x)z^n$, where $G_n$ is the cherry probability generating polynomial
under random joining on $n$ leaves. The coefficients of $z^0$ and $z^1$ are zero. -/
noncomputable def series : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => if 2 ≤ n then pgf n else 0

/-- For `n ≥ 2`, the coefficient of $x^kz^n$ is the probability of $k$ cherries under random
joining on $n$ leaves. -/
theorem coeff_series (n k : ℕ) (hn : 2 ≤ n) :
    ((PowerSeries.coeff n series).coeff k : ℝ) =
      ((randomJoining n) {h | RankedHistory.cherries h = k}).toReal := by
  rw [series, PowerSeries.coeff_mk, ite_eq_left hn, coeff_pgf, randomJoining_cherries]

/-- Let $H_n$ be the set of ranked labeled histories on $n$ leaves and $M(h)$ the full F matrix
of $h$. The coincidence probability is

$$
p_n=\frac{|\{(h,g)\in H_n^2:M(h)=M(g)\}|}{|H_n|^2}.
$$ -/
def coincidence (n : ℕ) : ℚ :=
  let pairs := Finset.univ.filter (fun p : RankedHistory n × RankedHistory n =>
    p.1.fMatrix = p.2.fMatrix)
  (pairs.card : ℚ) / (Fintype.card (RankedHistory n) : ℚ) ^ 2

/-- The finite pair count for positive sizes is the probability that the two quotient shapes
coincide under independent random joining. -/
theorem randomJoining_coincidence (m : ℕ) :
    (((randomJoining (m + 1)).prod (randomJoining (m + 1)))
      {p : RankedHistory (m + 1) × RankedHistory (m + 1) |
        p.1.rankedTreeShape = p.2.rankedTreeShape}).toReal = (coincidence (m + 1) : ℝ) := by
  let s := Finset.univ.filter (fun p : RankedHistory (m + 1) × RankedHistory (m + 1) =>
    p.1.fMatrix = p.2.fMatrix)
  have hs : (s : Set (RankedHistory (m + 1) × RankedHistory (m + 1))) =
      {p | p.1.rankedTreeShape = p.2.rankedTreeShape} := by
    ext p
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (RankedHistory.fMatrix_eq_fMatrix_iff p.1 p.2).trans
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  have hpair (p : RankedHistory (m + 1) × RankedHistory (m + 1)) :
      ((randomJoining (m + 1)).prod (randomJoining (m + 1))) {p} =
        ((Fintype.card (RankedHistory (m + 1)) : ENNReal)⁻¹) ^ 2 := by
    obtain ⟨a, b⟩ := p
    rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
      randomJoining_singleton_eq_inv, randomJoining_singleton_eq_inv, ← card_rankedHistory, pow_two]
  simp_rw [hpair]
  simp [coincidence, s, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

open Classical in
/-- The probability of identical independent draws is the sum of **squared shape masses**
(Disanto and Wiehe, proof of Proposition 1). The finite image removes duplicate representatives
before summing. -/
theorem coincidence_eq_sum_sq (m : ℕ) :
    ENNReal.ofReal (coincidence (m + 1) : ℝ) =
      ∑ t ∈ (Finset.univ.image fun h : RankedHistory (m + 1) => h.rankedTreeShape :
        Finset (RankedTreeShape (m + 1) 1)),
        ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}) ^ 2 := by
  classical
  let S := Finset.univ.image (fun h : RankedHistory (m + 1) => h.rankedTreeShape)
  let fiber (t : RankedTreeShape (m + 1) 1) := {h : RankedHistory (m + 1) | h.rankedTreeShape = t}
  have he : {p : RankedHistory (m + 1) × RankedHistory (m + 1) |
      p.1.rankedTreeShape = p.2.rankedTreeShape} = ⋃ t ∈ S, fiber t ×ˢ fiber t := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop, fiber]
    constructor
    · intro h
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p.1), rfl, h.symm⟩
    · rintro ⟨t, -, ht, ht'⟩
      exact ht.trans ht'.symm
  have hd : (S : Set _).PairwiseDisjoint (fun t => fiber t ×ˢ fiber t) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun p ha hb => hab ?_
    exact ha.1.symm.trans hb.1
  rw [← randomJoining_coincidence, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _),
    he, MeasureTheory.measure_biUnion_finset hd (fun _ _ => (Set.toFinite _).measurableSet)]
  simp only [MeasureTheory.Measure.prod_prod, pow_two, fiber, S]

/-! ### Splitting off the most recent coalescence

Private helpers for fast proofs at small sizes, used through `import all`. A history is read
through the positions of its merged pairs (`stepPairs`). On `m + 2` leaves it is its first pair
followed by a history on `m + 1` leaves (`consH`). After the first step, its partitions are the
tail's partitions with each tail lineage replaced by its leaf set (`lift`). The F matrix is then
determined by the tail's F matrix and by the number of partitions in which the first merged
lineage of the tail is still a single leaf (`leafDepth`); a block of the tail gains one leaf when
it contains that lineage (`card_lift`). -/

private def pairPos {k : ℕ} (p : LineagePair k) : ℕ × ℕ :=
  let s : Finset ℕ := p.1.map Fin.valEmbedding
  (s.min.getD 0, s.max.getD 0)

private def stepPairs {n : ℕ} (h : RankedHistory n) : List (ℕ × ℕ) :=
  (List.finRange (n - 1)).map fun i => pairPos (h i)

private def blocksFrom (n : ℕ) (ps : List (ℕ × ℕ)) : List (Finset (Fin n)) :=
  ps.foldl (fun bs p => mergeBlocks bs p.1 p.2) ((List.finRange n).map fun j => {j})

private def partsFrom (n : ℕ) (ps : List (ℕ × ℕ)) : List (Finset (Finset (Fin n))) :=
  (List.range n).map fun t => (blocksFrom n (ps.take t)).toFinset

private theorem blocksAfter_eq {n : ℕ} (h : RankedHistory n) (t : ℕ) :
    blocksAfter h t = blocksFrom n ((stepPairs h).take t) := by
  rw [blocksAfter, blocksFrom, stepPairs, ← List.map_take, List.foldl_map]
  rfl

private theorem partitionsOf_eq {n : ℕ} (h : RankedHistory n) :
    partitionsOf h = partsFrom n (stepPairs h) := by
  simp only [partitionsOf, blocksOf, partsFrom, List.map_map, Function.comp_def, blocksAfter_eq]

private def leafBlocks (n : ℕ) : List (Finset (Fin n)) := (List.finRange n).map fun j => {j}

private def merged0 (m x y : ℕ) : List (Finset (Fin (m + 1))) :=
  mergeBlocks (leafBlocks (m + 1)) x y

private def shift (y a : ℕ) : ℕ := if a < y then a else a - 1

private theorem length_merged0 {m x y : ℕ} (hy : y < m + 1) : (merged0 m x y).length = m := by
  simp [merged0, mergeBlocks, leafBlocks, List.length_eraseIdx, hy]

private theorem getD_leafBlocks {n j : ℕ} (hj : j < n) : (leafBlocks n).getD j ∅ = {⟨j, hj⟩} := by
  rw [leafBlocks, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

private theorem mem_merged0 {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) {j : ℕ} (hj : j < m)
    (a : Fin (m + 1)) :
    a ∈ (merged0 m x y).getD j ∅ ↔ (a.val ≠ y ∧ j = shift y a) ∨ (a.val = y ∧ j = x) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_merged0 (by omega)]; exact hj)]
  simp only [merged0, mergeBlocks, List.getElem_eraseIdx, List.getElem_set,
    getD_leafBlocks (show x < m + 1 by omega),
    getD_leafBlocks (show y < m + 1 by omega)]
  simp only [leafBlocks, List.getElem_map, List.getElem_finRange, shift]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private def lift (m x y : ℕ) (B : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  B.biUnion fun j => (merged0 m x y).getD j ∅

private theorem mem_lift {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) (B : Finset (Fin m))
    (a : Fin (m + 1)) :
    a ∈ lift m x y B ↔
      (a.val ≠ y ∧ ∃ j ∈ B, j.val = shift y a) ∨ (a.val = y ∧ ∃ j ∈ B, j.val = x) := by
  simp only [lift, mem_biUnion]
  constructor
  · rintro ⟨j, hj, ha⟩
    rw [mem_merged0 hxy hy j.2] at ha
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h1, j, hj, h2⟩, Or.inr ⟨h1, j, hj, h2⟩]
  · rintro (⟨h1, j, hj, h2⟩ | ⟨h1, j, hj, h2⟩)
    · exact ⟨j, hj, (mem_merged0 hxy hy j.2 a).2 (Or.inl ⟨h1, h2⟩)⟩
    · exact ⟨j, hj, (mem_merged0 hxy hy j.2 a).2 (Or.inr ⟨h1, h2⟩)⟩

private theorem lift_empty (m x y : ℕ) : lift m x y ∅ = ∅ := biUnion_empty

private theorem lift_union (m x y : ℕ) (A B : Finset (Fin m)) :
    lift m x y (A ∪ B) = lift m x y A ∪ lift m x y B := union_biUnion

private theorem mergeBlocks_map {k l : ℕ} (f : Finset (Fin k) → Finset (Fin l))
    (h0 : f ∅ = ∅) (hu : ∀ A B, f (A ∪ B) = f A ∪ f B) (bs : List (Finset (Fin k))) (a b : ℕ) :
    (mergeBlocks bs a b).map f = mergeBlocks (bs.map f) a b := by
  have hg (i : ℕ) : (bs.map f).getD i ∅ = f (bs.getD i ∅) := by
    rw [← h0, List.getD_map]
  simp only [mergeBlocks, ← List.eraseIdx_map, List.map_set, hu, hg]

private theorem foldl_map_natural {k l : ℕ} (f : Finset (Fin k) → Finset (Fin l))
    (h0 : f ∅ = ∅) (hu : ∀ A B, f (A ∪ B) = f A ∪ f B) (ps : List (ℕ × ℕ))
    (L : List (Finset (Fin k))) :
    ps.foldl (fun bs p => mergeBlocks bs p.1 p.2) (L.map f) =
      (ps.foldl (fun bs p => mergeBlocks bs p.1 p.2) L).map f := by
  induction ps generalizing L with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [← mergeBlocks_map f h0 hu, ih]

private theorem leafBlocks_map_lift {m x y : ℕ} (hy : y < m + 1) :
    (leafBlocks m).map (lift m x y) = merged0 m x y := by
  apply List.ext_getElem (by simp [leafBlocks, length_merged0 hy])
  intro j h1 h2
  simp only [leafBlocks, List.getElem_map, List.getElem_finRange, lift, singleton_biUnion]
  rw [List.getD_eq_getElem]
  rfl

private theorem blocksFrom_cons {m x y : ℕ} (hy : y < m + 1) (ps : List (ℕ × ℕ)) :
    blocksFrom (m + 1) ((x, y) :: ps) = (blocksFrom m ps).map (lift m x y) := by
  rw [blocksFrom, List.foldl_cons]
  change ps.foldl _ (merged0 m x y) = _
  rw [← leafBlocks_map_lift hy, foldl_map_natural _ (lift_empty m x y) (lift_union m x y)]
  rfl

private theorem toFinset_map_list {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext; simp

private def leafPart (n : ℕ) : Finset (Finset (Fin n)) := (leafBlocks n).toFinset

private theorem mem_leafPart {n : ℕ} (C : Finset (Fin n)) : C ∈ leafPart n ↔ ∃ a, C = {a} := by
  simp [leafPart, leafBlocks, eq_comm]

private theorem partsFrom_cons {m x y : ℕ} (hy : y < m + 1) (ps : List (ℕ × ℕ)) :
    partsFrom (m + 1) ((x, y) :: ps) =
      leafPart (m + 1) :: (partsFrom m ps).map (Finset.image (lift m x y)) := by
  rw [partsFrom, List.range_succ_eq_map, List.map_cons, partsFrom]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, List.take_succ_cons, blocksFrom_cons hy, toFinset_map_list]

private def unshift (y j : ℕ) : ℕ := if j < y then j else j + 1

private theorem shift_unshift (y j : ℕ) : shift y (unshift y j) = j := by
  unfold shift unshift; split_ifs <;> omega

private theorem unshift_ne (y j : ℕ) : unshift y j ≠ y := by
  unfold unshift; split_ifs <;> omega

private theorem shift_inj {y a c : ℕ} (ha : a ≠ y) (hc : c ≠ y) (h : shift y c = shift y a) :
    c = a := by
  unfold shift at h; split_ifs at h <;> omega

private theorem mem_lift_unshift {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) (B : Finset (Fin m))
    (j : Fin m) :
    (⟨unshift y j, by unfold unshift; split_ifs <;> omega⟩ : Fin (m + 1)) ∈ lift m x y B ↔
      j ∈ B := by
  rw [mem_lift hxy hy]
  simp only [unshift_ne, ne_eq, not_false_eq_true, true_and, shift_unshift, false_and, or_false]
  constructor
  · rintro ⟨j', hj', e⟩
    rwa [show j = j' from Fin.ext e.symm]
  · exact fun hj => ⟨j, hj, rfl⟩

private theorem lift_injective {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) :
    Function.Injective (lift m x y) := by
  intro A B h
  ext j
  rw [← mem_lift_unshift hxy hy A j, ← mem_lift_unshift hxy hy B j, h]

private theorem lift_eq_singleton {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) (B : Finset (Fin m))
    (a : Fin (m + 1)) :
    lift m x y B = {a} ↔ a.val ≠ x ∧ a.val ≠ y ∧ ∃ j : Fin m, j.val = shift y a ∧ B = {j} := by
  constructor
  · intro h
    have ha : a ∈ lift m x y B := by rw [h]; exact mem_singleton_self a
    have hmem (c : Fin (m + 1)) (hc : c ∈ lift m x y B) : c = a := by
      rw [h] at hc; exact mem_singleton.1 hc
    rw [mem_lift hxy hy] at ha
    rcases ha with ⟨hay, j, hj, hja⟩ | ⟨hay, j, hj, hjx⟩
    · have hB : B = {j} := by
        ext j'
        simp only [mem_singleton]
        constructor
        · intro hj'
          have := hmem _ ((mem_lift_unshift hxy hy B j').2 hj')
          apply Fin.ext
          rw [hja, ← this, shift_unshift]
        · rintro rfl; exact hj
      refine ⟨fun hax => ?_, hay, j, hja, hB⟩
      have hy' : (⟨y, by omega⟩ : Fin (m + 1)) ∈ lift m x y B := by
        rw [mem_lift hxy hy]
        refine Or.inr ⟨rfl, j, hj, ?_⟩
        rw [hja, shift]; split_ifs <;> omega
      exact hay (congrArg Fin.val (hmem _ hy')).symm
    · exfalso
      have hx := hmem _ ((mem_lift_unshift hxy hy B j).2 hj)
      have := congrArg Fin.val hx
      dsimp only at this
      unfold unshift at this
      rw [hjx] at this
      simp only [hxy, ↓reduceIte] at this
      omega
  · rintro ⟨hax, hay, j, hj, rfl⟩
    ext c
    rw [mem_lift hxy hy, mem_singleton]
    simp only [mem_singleton, exists_eq_left]
    constructor
    · rintro (⟨hcy, e⟩ | ⟨hcy, e⟩)
      · exact Fin.ext (shift_inj hay hcy (by rw [← e, hj]))
      · exfalso
        rw [hj, shift] at e
        split_ifs at e <;> omega
    · rintro rfl
      exact Or.inl ⟨hay, hj⟩

private theorem lift_mem_leafPart {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) (B : Finset (Fin m)) :
    lift m x y B ∈ leafPart (m + 1) ↔ ∃ j : Fin m, B = {j} ∧ j.val ≠ x := by
  rw [mem_leafPart]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hax, hay, j, hj, hB⟩ := (lift_eq_singleton hxy hy B a).1 ha
    refine ⟨j, hB, fun hjx => ?_⟩
    rw [hj, shift] at hjx
    split_ifs at hjx <;> omega
  · rintro ⟨j, hB, hjx⟩
    refine ⟨⟨unshift y j, by unfold unshift; split_ifs <;> omega⟩, (lift_eq_singleton hxy hy B _).2
      ⟨?_, unshift_ne y j, j, (shift_unshift y j).symm, hB⟩⟩
    dsimp only
    unfold unshift
    split_ifs <;> omega

private theorem singleton_mem_image_lift {m x y : ℕ} (hxy : x < y) (hy : y ≤ m)
    (Q : Finset (Finset (Fin m))) (a : Fin (m + 1)) :
    {a} ∈ Q.image (lift m x y) ↔
      a.val ≠ x ∧ a.val ≠ y ∧ ∃ j : Fin m, j.val = shift y a ∧ {j} ∈ Q := by
  rw [mem_image]
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨hax, hay, j, hj, rfl⟩ := (lift_eq_singleton hxy hy B a).1 h
    exact ⟨hax, hay, j, hj, hB⟩
  · rintro ⟨hax, hay, j, hj, hQ⟩
    exact ⟨{j}, hQ, (lift_eq_singleton hxy hy {j} a).2 ⟨hax, hay, j, hj, rfl⟩⟩

private theorem card_leafPart_inter_image {m x y : ℕ} (hxy : x < y) (hy : y ≤ m)
    (Q : Finset (Finset (Fin m))) :
    (leafPart (m + 1) ∩ Q.image (lift m x y)).card +
        (if {(⟨x, by omega⟩ : Fin m)} ∈ Q then 1 else 0) =
      (leafPart m ∩ Q).card := by
  have h1 : leafPart (m + 1) ∩ Q.image (lift m x y) =
      (Q.filter fun B => ∃ j : Fin m, B = {j} ∧ j.val ≠ x).image (lift m x y) := by
    ext C
    simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨hC, B, hB, rfl⟩
      exact ⟨B, ⟨hB, (lift_mem_leafPart hxy hy B).1 hC⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hj⟩, rfl⟩
      exact ⟨(lift_mem_leafPart hxy hy B).2 hj, B, hB, rfl⟩
  have h2 : leafPart m ∩ Q = Q.filter fun B => ∃ j : Fin m, B = {j} := by
    ext C; simp only [mem_inter, mem_filter, mem_leafPart]; tauto
  rw [h1, card_image_of_injective _ (lift_injective hxy hy), h2,
    ← card_filter_add_card_filter_not (s := Q.filter fun B => ∃ j : Fin m, B = {j})
      (fun B => B ≠ {(⟨x, by omega⟩ : Fin m)}),
    filter_filter, filter_filter]
  congr 1
  · congr 1
    apply filter_congr
    intro B _
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact ⟨⟨j, rfl⟩, fun h => hj (by rw [singleton_inj.1 h])⟩
    · rintro ⟨⟨j, rfl⟩, hne⟩
      exact ⟨j, rfl, fun h => hne (by rw [show j = ⟨x, by omega⟩ from Fin.ext h])⟩
  · split_ifs with hx
    · symm
      rw [card_eq_one]
      refine ⟨{(⟨x, by omega⟩ : Fin m)}, ?_⟩
      ext B
      simp only [mem_filter, mem_singleton, not_not]
      constructor
      · exact fun h => h.2.2
      · rintro rfl; exact ⟨hx, ⟨_, rfl⟩, rfl⟩
    · symm
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro B hB ⟨-, h⟩
      rw [not_not] at h
      exact hx (h ▸ hB)

private def SameMeets {k : ℕ} (r : ℕ) (L L' : List (Finset (Finset (Fin k)))) : Prop :=
  ∀ a < r, ∀ b < r, (L.getD a ∅ ∩ L.getD b ∅).card = (L'.getD a ∅ ∩ L'.getD b ∅).card

private theorem lineageFMatrix_eq_iff {k : ℕ} (r : ℕ) (L L' : List (Finset (Finset (Fin k)))) :
    lineageFMatrix L r = lineageFMatrix L' r ↔ SameMeets r L L' := by
  constructor
  · intro h a ha b hb
    rcases le_total a b with hab | hab
    · have := congrFun (congrFun h ⟨r - 1 - a, by omega⟩) ⟨r - 1 - b, by omega⟩
      simp only [lineageFMatrix_apply, Fin.mk_le_mk, show r - 1 - b ≤ r - 1 - a by omega,
        ↓reduceIte, show r - 1 - (r - 1 - a) = a by omega, show r - 1 - (r - 1 - b) = b by omega]
        at this
      exact this
    · have := congrFun (congrFun h ⟨r - 1 - b, by omega⟩) ⟨r - 1 - a, by omega⟩
      simp only [lineageFMatrix_apply, Fin.mk_le_mk, show r - 1 - a ≤ r - 1 - b by omega,
        ↓reduceIte, show r - 1 - (r - 1 - a) = a by omega, show r - 1 - (r - 1 - b) = b by omega]
        at this
      rw [inter_comm, this, inter_comm]
  · intro h
    ext i j
    simp only [lineageFMatrix_apply]
    split_ifs
    · exact h _ (by omega) _ (by omega)
    · rfl

private theorem getD_cons_map_image {k l : ℕ} (f : Finset (Fin k) → Finset (Fin l))
    (P : Finset (Finset (Fin l)))
    (L : List (Finset (Finset (Fin k)))) (i : ℕ) :
    (P :: L.map (Finset.image f)).getD (i + 1) ∅ = (L.getD i ∅).image f := by
  rw [List.getD_cons_succ, ← Finset.image_empty f, List.getD_map]

private theorem sameMeets_cons {m x y x' y' : ℕ} (hxy : x < y) (hy : y ≤ m + 1) (hxy' : x' < y')
    (hy' : y' ≤ m + 1) (Lt Lt' : List (Finset (Finset (Fin (m + 1)))))
    (h0 : Lt.getD 0 ∅ = leafPart (m + 1)) (h0' : Lt'.getD 0 ∅ = leafPart (m + 1)) :
    SameMeets (m + 1) (leafPart (m + 2) :: Lt.map (Finset.image (lift (m + 1) x y)))
        (leafPart (m + 2) :: Lt'.map (Finset.image (lift (m + 1) x' y'))) ↔
      SameMeets m Lt Lt' ∧ ∀ k < m, ({(⟨x, by omega⟩ : Fin (m + 1))} ∈ Lt.getD k ∅ ↔
        {(⟨x', by omega⟩ : Fin (m + 1))} ∈ Lt'.getD k ∅) := by
  have hii (L : List (Finset (Finset (Fin (m + 1))))) (u v : ℕ) :
      ((L.getD u ∅).image (lift (m + 1) x y) ∩ (L.getD v ∅).image (lift (m + 1) x y)).card =
        (L.getD u ∅ ∩ L.getD v ∅).card := by
    rw [← image_inter _ _ (lift_injective hxy hy),
      card_image_of_injective _ (lift_injective hxy hy)]
  have hii' (L : List (Finset (Finset (Fin (m + 1))))) (u v : ℕ) :
      ((L.getD u ∅).image (lift (m + 1) x' y') ∩ (L.getD v ∅).image (lift (m + 1) x' y')).card =
        (L.getD u ∅ ∩ L.getD v ∅).card := by
    rw [← image_inter _ _ (lift_injective hxy' hy'),
      card_image_of_injective _ (lift_injective hxy' hy')]
  have hrow (k : ℕ) : (leafPart (m + 2) ∩ (Lt.getD k ∅).image (lift (m + 1) x y)).card +
      (if {(⟨x, by omega⟩ : Fin (m + 1))} ∈ Lt.getD k ∅ then 1 else 0) =
        (leafPart (m + 1) ∩ Lt.getD k ∅).card := card_leafPart_inter_image hxy hy _
  have hrow' (k : ℕ) : (leafPart (m + 2) ∩ (Lt'.getD k ∅).image (lift (m + 1) x' y')).card +
      (if {(⟨x', by omega⟩ : Fin (m + 1))} ∈ Lt'.getD k ∅ then 1 else 0) =
        (leafPart (m + 1) ∩ Lt'.getD k ∅).card := card_leafPart_inter_image hxy' hy' _
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, fun k hk => ?_⟩
    · have := h (a + 1) (by omega) (b + 1) (by omega)
      rwa [getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, hii,
        hii'] at this
    · have e1 := h 0 (by omega) (k + 1) (by omega)
      rw [List.getD_cons_zero, List.getD_cons_zero, getD_cons_map_image, getD_cons_map_image] at e1
      have e2 := hrow k
      have e3 := hrow' k
      have ht := h (1) (by omega) (k + 1) (by omega)
      rw [getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, hii,
        hii', h0, h0'] at ht
      rw [← ht, ← e2, e1] at e3
      have e4 := Nat.add_left_cancel e3
      constructor <;> intro hm
      · by_contra hn; simp only [hm, hn, ↓reduceIte] at e4; omega
      · by_contra hn; simp only [hm, hn, ↓reduceIte] at e4; omega
  · rintro ⟨h, hb⟩
    have row (k : ℕ) (hk : k < m) :
        (leafPart (m + 2) ∩ (Lt.getD k ∅).image (lift (m + 1) x y)).card =
          (leafPart (m + 2) ∩ (Lt'.getD k ∅).image (lift (m + 1) x' y')).card := by
      have e2 := hrow k
      have e3 := hrow' k
      have ht := h 0 (by omega) k hk
      rw [h0, h0'] at ht
      by_cases hm : {(⟨x, by omega⟩ : Fin (m + 1))} ∈ Lt.getD k ∅
      · have hm' := (hb k hk).1 hm
        simp only [hm, hm', ↓reduceIte] at e2 e3
        omega
      · have hm' : {(⟨x', by omega⟩ : Fin (m + 1))} ∉ Lt'.getD k ∅ := fun h' => hm ((hb k hk).2 h')
        simp only [hm, hm', ↓reduceIte] at e2 e3
        omega
    intro a ha b hb'
    rcases a with _ | a <;> rcases b with _ | b
    · rw [List.getD_cons_zero, List.getD_cons_zero]
    · rw [List.getD_cons_zero, List.getD_cons_zero, getD_cons_map_image, getD_cons_map_image]
      exact row b (by omega)
    · rw [List.getD_cons_zero, List.getD_cons_zero, getD_cons_map_image, getD_cons_map_image,
        inter_comm,
        row a (by omega), inter_comm]
    · rw [getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, getD_cons_map_image, hii,
        hii']
      exact h a (by omega) b (by omega)

private def leafDepth : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | p :: ps, a => if a = p.1 ∨ a = p.2 then 1 else leafDepth ps (shift p.2 a) + 1

private def depthKey : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => leafDepth ps p.1 :: depthKey ps

private def ValidSteps : ℕ → List (ℕ × ℕ) → Prop
  | n, [] => n = 1
  | n, p :: ps => p.1 < p.2 ∧ p.2 < n ∧ ValidSteps (n - 1) ps

private theorem leafDepth_pos (ps : List (ℕ × ℕ)) (a : ℕ) : 0 < leafDepth ps a := by
  cases ps with
  | nil => simp [leafDepth]
  | cons p ps => unfold leafDepth; split_ifs <;> omega

private theorem validSteps_one {ps : List (ℕ × ℕ)} (h : ValidSteps 1 ps) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => exact absurd h.2.1 (by have := h.1; omega)

private theorem partsFrom_getD_zero {n : ℕ} (hn : 0 < n) (ps : List (ℕ × ℕ)) :
    (partsFrom n ps).getD 0 ∅ = leafPart n := by
  rw [partsFrom, List.getD_eq_getElem _ _ (by simpa using hn)]
  simp [blocksFrom, leafPart, leafBlocks]

private theorem leafDepth_spec : ∀ (ps : List (ℕ × ℕ)) (n : ℕ), ValidSteps n ps →
    ∀ a (ha : a < n), ∀ k < n,
    ({(⟨a, ha⟩ : Fin n)} ∈ (partsFrom n ps).getD k ∅ ↔ k < leafDepth ps a)
  | [], n, hv, a, ha, k, hk => by
    obtain rfl : n = 1 := hv
    obtain rfl : a = 0 := by omega
    obtain rfl : k = 0 := by omega
    rw [partsFrom_getD_zero (by omega), mem_leafPart]
    simp [leafDepth]
  | (x, y) :: ps, n, hv, a, ha, k, hk => by
    obtain ⟨hxy, hyn, hv'⟩ := hv
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only at hxy hyn; omega⟩
    simp only at hxy hyn
    rw [partsFrom_cons hyn]
    rcases k with _ | k
    · rw [List.getD_cons_zero, mem_leafPart]
      exact iff_of_true ⟨_, rfl⟩ (leafDepth_pos _ _)
    · rw [getD_cons_map_image, singleton_mem_image_lift hxy (by omega)]
      simp only [leafDepth]
      by_cases hxa : a = x ∨ a = y
      · simp only [hxa, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2, -⟩; omega
        · intro h; omega
      · simp only [hxa, ↓reduceIte]
        have hr : shift y a < m + 1 := by unfold shift; split_ifs <;> omega
        have ih := leafDepth_spec ps (m + 1) hv' (shift y a) hr k (by omega)
        constructor
        · rintro ⟨-, -, j, hj, hmem⟩
          rw [show j = ⟨shift y a, hr⟩ from Fin.ext hj] at hmem
          have := ih.1 hmem
          omega
        · intro h
          exact ⟨fun e => hxa (Or.inl e), fun e => hxa (Or.inr e), ⟨shift y a, hr⟩, rfl,
            ih.2 (by omega)⟩

private theorem leafDepth_le : ∀ (ps : List (ℕ × ℕ)) (n : ℕ), ValidSteps n ps → 2 ≤ n →
    ∀ a < n, leafDepth ps a ≤ n - 1
  | [], n, hv, hn, a, ha => by obtain rfl : n = 1 := hv; omega
  | (x, y) :: ps, n, hv, hn, a, ha => by
    obtain ⟨hxy, hyn, hv'⟩ := hv
    simp only at hxy hyn
    simp only [leafDepth]
    by_cases hxa : a = x ∨ a = y
    · simp only [hxa, ↓reduceIte]; omega
    · simp only [hxa, ↓reduceIte]
      have hr : shift y a < n - 1 := by unfold shift; split_ifs <;> omega
      by_cases hn2 : 2 ≤ n - 1
      · have := leafDepth_le ps (n - 1) hv' hn2 _ hr; omega
      · exfalso; unfold shift at hr; split_ifs at hr <;> omega

private theorem sameMeets_iff : ∀ (ps ps' : List (ℕ × ℕ)) (n : ℕ), ValidSteps n ps →
    ValidSteps n ps' →
    (SameMeets (n - 1) (partsFrom n ps) (partsFrom n ps') ↔ depthKey ps = depthKey ps')
  | [], ps', n, hv, hv' => by
    obtain rfl : n = 1 := hv
    obtain rfl := validSteps_one hv'
    exact iff_of_true (fun a ha => absurd ha (by omega)) rfl
  | (x, y) :: qs, ps', n, hv, hv' => by
    obtain ⟨hxy, hyn, hq⟩ := hv
    simp only at hxy hyn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases ps' with _ | ⟨⟨x', y'⟩, qs'⟩
    · exact absurd (show m + 2 = 1 from hv') (by omega)
    obtain ⟨hxy', hyn', hq'⟩ := hv'
    simp only at hxy' hyn'
    rw [partsFrom_cons hyn, partsFrom_cons hyn', show m + 2 - 1 = m + 1 by omega,
      sameMeets_cons hxy (by omega) hxy' (by omega) _ _ (partsFrom_getD_zero (by omega) _)
        (partsFrom_getD_zero (by omega) _)]
    have ih := sameMeets_iff qs qs' (m + 1) hq hq'
    rw [show m + 1 - 1 = m by omega] at ih
    rw [ih, depthKey, depthKey, List.cons.injEq, and_comm]
    dsimp only
    apply and_congr_left
    intro _
    have hD (k : ℕ) (hk : k < m) := leafDepth_spec qs (m + 1) hq x (by omega) k (by omega)
    have hD' (k : ℕ) (hk : k < m) := leafDepth_spec qs' (m + 1) hq' x' (by omega) k (by omega)
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [validSteps_one hq, validSteps_one hq']
        rfl
      · have b1 := leafDepth_le qs (m + 1) hq (by omega) x (by omega)
        have b2 := leafDepth_le qs' (m + 1) hq' (by omega) x' (by omega)
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := (h (leafDepth qs x) (by omega)).2 ((hD' _ (by omega)).2 hlt)
          have := (hD _ (by omega)).1 this
          omega
        · have := (h (leafDepth qs' x') (by omega)).1 ((hD _ (by omega)).2 hlt)
          have := (hD' _ (by omega)).1 this
          omega
    · intro h k hk
      rw [hD k hk, hD' k hk, h]

private theorem validSteps_of {n : ℕ} : ∀ (ps : List (ℕ × ℕ)), n = ps.length + 1 →
    (∀ i (hi : i < ps.length), ps[i].1 < ps[i].2 ∧ ps[i].2 < n - i) → ValidSteps n ps
  | [], hn, _ => hn
  | p :: ps, hn, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine ⟨h0.1, by omega, ?_⟩
    refine validSteps_of ps (by simp at hn; omega) fun i hi => ?_
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    exact ⟨this.1, by omega⟩

private theorem pairPos_lt {k : ℕ} (p : LineagePair k) :
    (pairPos p).1 < (pairPos p).2 ∧ (pairPos p).2 < k := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 p.2
  have hs : p.1.map Fin.valEmbedding = {a.val, b.val} := by
    rw [he]; simp [Finset.map_insert, Finset.map_singleton]
  have hne : a.val ≠ b.val := Fin.val_injective.ne hab
  simp only [pairPos, hs, Finset.min_insert, Finset.min_singleton, Finset.max_insert,
    Finset.max_singleton]
  rw [← WithTop.coe_min, ← WithBot.coe_max]
  change min a.val b.val < max a.val b.val ∧ max a.val b.val < k
  have := a.2
  have := b.2
  constructor <;> omega

private theorem validSteps_stepPairs {n : ℕ} (hn : 0 < n) (h : RankedHistory n) :
    ValidSteps n (stepPairs h) := by
  refine validSteps_of _ (by simp [stepPairs]; omega) fun i hi => ?_
  have hi' : i < (List.finRange (n - 1)).length := by simpa [stepPairs] using hi
  simp only [stepPairs, List.getElem_map]
  have := pairPos_lt (h (List.finRange (n - 1))[i])
  have he : ((List.finRange (n - 1))[i] : ℕ) = i := by simp
  exact ⟨this.1, by omega⟩

private theorem fMatrix_eq_iff_depthKey {n : ℕ} (hn : 0 < n) (h h' : RankedHistory n) :
    h.fMatrix = h'.fMatrix ↔ depthKey (stepPairs h) = depthKey (stepPairs h') := by
  rw [RankedHistory.fMatrix, RankedHistory.fMatrix, partitionsOf_eq, partitionsOf_eq,
    lineageFMatrix_eq_iff]
  exact sameMeets_iff _ _ n (validSteps_stepPairs hn h) (validSteps_stepPairs hn h')

private theorem pairPos_pair {k : ℕ} (p : LineagePair k) (a b : Fin k) (hab : a.val < b.val)
    (he : p.1 = {a, b}) : pairPos p = (a.val, b.val) := by
  have hs : p.1.map Fin.valEmbedding = {a.val, b.val} := by
    rw [he]; simp [Finset.map_insert, Finset.map_singleton]
  simp only [pairPos, hs, Finset.min_insert, Finset.min_singleton, Finset.max_insert,
    Finset.max_singleton]
  rw [← WithTop.coe_min, ← WithBot.coe_max]
  change (min a.val b.val, max a.val b.val) = _
  rw [min_eq_left hab.le, max_eq_right hab.le]

private theorem exists_pair {k : ℕ} (p : LineagePair k) :
    ∃ a b : Fin k, a.val < b.val ∧ p.1 = {a, b} := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 p.2
  rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
  · exact ⟨a, b, h, he⟩
  · exact ⟨b, a, h, by rw [he, Finset.pair_comm]⟩

private theorem pairPos_injective {k : ℕ} : Function.Injective (pairPos (k := k)) := by
  intro p q h
  obtain ⟨a, b, hab, ha⟩ := exists_pair p
  obtain ⟨c, d, hcd, hc⟩ := exists_pair q
  rw [pairPos_pair p a b hab ha, pairPos_pair q c d hcd hc, Prod.mk.injEq] at h
  apply Subtype.ext
  rw [ha, hc, Fin.ext h.1, Fin.ext h.2]

private theorem card_pairPos_fst {k x : ℕ} (hx : x < k) :
    (univ.filter fun p : LineagePair k => (pairPos p).1 = x).card = k - 1 - x := by
  have : (univ.filter fun p : LineagePair k => (pairPos p).1 = x).card = (Finset.Ioo x k).card := by
    apply Finset.card_bij (fun p _ => (pairPos p).2)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      have := pairPos_lt p
      simp only [mem_Ioo]
      omega
    · intro p hp q hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact pairPos_injective (Prod.ext (hp.trans hq.symm) h)
    · intro y hy
      simp only [mem_Ioo] at hy
      refine ⟨⟨{⟨x, hx⟩, ⟨y, hy.2⟩}, Finset.card_pair (by simp [Fin.ext_iff]; omega)⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [pairPos_pair _ ⟨x, hx⟩ ⟨y, hy.2⟩ hy.1 rfl]
      · rw [pairPos_pair _ ⟨x, hx⟩ ⟨y, hy.2⟩ hy.1 rfl]
  rw [this, Nat.card_Ioo]
  omega

private def castPair {a b : ℕ} (e : a = b) (p : LineagePair a) : LineagePair b := e ▸ p

private theorem pairPos_castPair {a b : ℕ} (e : a = b) (p : LineagePair a) :
    pairPos (castPair e p) = pairPos p := by
  subst e; rfl

private theorem castPair_injective {a b : ℕ} (e : a = b) : Function.Injective (castPair e) := by
  subst e; exact fun _ _ h => h

private def consH (m : ℕ) (q : LineagePair (m + 2) × RankedHistory (m + 1)) :
    RankedHistory (m + 2) :=
  fun i => if h0 : (i : ℕ) = 0 then castPair (by omega) q.1
    else castPair (by have := i.2; dsimp only; omega) (q.2 ⟨i - 1, by omega⟩)

private theorem stepPairs_consH (m : ℕ) (q : LineagePair (m + 2) × RankedHistory (m + 1)) :
    stepPairs (consH m q) = pairPos q.1 :: stepPairs q.2 := by
  change (List.finRange (m + 1)).map (fun i => pairPos (consH m q i)) = _
  rw [List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  change _ = (List.finRange m).map fun i => pairPos (q.2 i)
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, consH, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte,
    pairPos_castPair]
  congr 2

private theorem consH_injective (m : ℕ) : Function.Injective (consH m) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [consH, ↓reduceDIte] at h0
  refine Prod.ext (castPair_injective _ h0) (funext fun i => ?_)
  have hi := congrFun h ⟨i + 1, by have := i.2; omega⟩
  simp only [consH, Nat.add_one_ne_zero, ↓reduceDIte] at hi
  exact castPair_injective _ hi

private theorem consH_bijective (m : ℕ) : Function.Bijective (consH m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨consH_injective m, ?_⟩
  rw [Fintype.card_prod, card_lineagePair, card_rankedHistory, card_rankedHistory,
    Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 2), mul_comm]

private theorem card_matching_eq_sum_sq {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :
    (univ.filter fun p : α × α => f p.1 = f p.2).card =
      ∑ b ∈ univ.image f, (univ.filter fun a => f a = b).card ^ 2 := by
  let pairs := univ.filter (fun p : α × α => f p.1 = f p.2)
  let fiber (b : β) := univ.filter (fun a : α => f a = b)
  have he (b : β) : pairs.filter (fun p => f p.1 = b) = fiber b ×ˢ fiber b := by
    ext p
    simp only [pairs, fiber, mem_filter, mem_univ, true_and, mem_product]
    exact ⟨fun ⟨e, h⟩ => ⟨h, e.symm.trans h⟩, fun ⟨h, h'⟩ => ⟨h.trans h'.symm, h⟩⟩
  rw [card_eq_sum_card_fiberwise (s := pairs) (t := univ.image f) (f := fun p => f p.1)
    (fun p _ => mem_image_of_mem f (mem_univ p.1))]
  exact sum_congr rfl fun b _ => by rw [he, card_product, pow_two]

private def hKey {n : ℕ} (t : RankedHistory n) : List ℕ := depthKey (stepPairs t)

private def depthWeight (m : ℕ) (t : RankedHistory (m + 1)) (d : ℕ) : ℕ :=
  ∑ x ∈ range (m + 1), if leafDepth (stepPairs t) x = d then m + 1 - x else 0

private def matchCount (m : ℕ) : ℕ :=
  ∑ K ∈ univ.image (hKey (n := m + 1)), ∑ d ∈ range (m + 2),
    (∑ t ∈ univ.filter (fun t => hKey t = K), depthWeight m t d) ^ 2

private def consKey (m : ℕ) (q : LineagePair (m + 2) × RankedHistory (m + 1)) : ℕ × List ℕ :=
  (leafDepth (stepPairs q.2) (pairPos q.1).1, hKey q.2)

private theorem hKey_consH (m : ℕ) (q : LineagePair (m + 2) × RankedHistory (m + 1)) :
    hKey (consH m q) = (consKey m q).1 :: (consKey m q).2 := by
  rw [hKey, stepPairs_consH, depthKey]; rfl

private theorem card_pairPos_fst_pred (m : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    (univ.filter fun p : LineagePair (m + 2) => G (pairPos p).1).card =
      ∑ x ∈ range (m + 1), if G x then m + 1 - x else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun p : LineagePair (m + 2) => (pairPos p).1)
    (t := range (m + 1))
    (fun p _ => mem_range.2 (by have := pairPos_lt p; dsimp only; omega))]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  rw [filter_filter]
  split_ifs with h
  · rw [show m + 1 - x = m + 2 - 1 - x by omega,
      ← card_pairPos_fst (k := m + 2) (x := x) (by omega)]
    congr 1
    apply filter_congr
    intro p _
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨h' ▸ h, h'⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

private theorem card_depth (m : ℕ) (T : List (ℕ × ℕ)) (d : ℕ) :
    (univ.filter fun p : LineagePair (m + 2) => leafDepth T (pairPos p).1 = d).card =
      ∑ x ∈ range (m + 1), if leafDepth T x = d then m + 1 - x else 0 :=
  card_pairPos_fst_pred m (fun x => leafDepth T x = d)

private theorem consKey_card (m : ℕ) (d : ℕ) (K : List ℕ) :
    (univ.filter fun q => consKey m q = (d, K)).card =
      ∑ t ∈ univ.filter (fun t : RankedHistory (m + 1) => hKey t = K), depthWeight m t d := by
  rw [card_filter, Fintype.sum_prod_type, sum_comm, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with hK
  · rw [depthWeight, ← card_depth, card_filter]
    refine sum_congr rfl fun p _ => ?_
    simp [consKey, hK]
  · refine sum_eq_zero fun p _ => ?_
    simp [consKey, hK]

private theorem card_matching_pairs (m : ℕ) :
    (univ.filter fun p : RankedHistory (m + 2) × RankedHistory (m + 2) =>
      p.1.fMatrix = p.2.fMatrix).card = matchCount m := by
  have h1 : (univ.filter fun p : RankedHistory (m + 2) × RankedHistory (m + 2) =>
      p.1.fMatrix = p.2.fMatrix) = univ.filter fun p => hKey p.1 = hKey p.2 :=
    filter_congr fun p _ => fMatrix_eq_iff_depthKey (by omega) p.1 p.2
  have h2 : (univ.filter fun p : RankedHistory (m + 2) × RankedHistory (m + 2) =>
      hKey p.1 = hKey p.2).card =
      (univ.filter fun q : (LineagePair (m + 2) × RankedHistory (m + 1)) ×
        (LineagePair (m + 2) × RankedHistory (m + 1)) => consKey m q.1 = consKey m q.2).card := by
    symm
    apply card_nbij (fun q => (consH m q.1, consH m q.2))
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      rw [hKey_consH, hKey_consH, hq]
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (consH_injective m h.1) (consH_injective m h.2)
    · intro p hp
      obtain ⟨a, ha⟩ := (consH_bijective m).2 p.1
      obtain ⟨b, hb⟩ := (consH_bijective m).2 p.2
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      refine ⟨(a, b), ?_, by simp [ha, hb]⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← ha, ← hb, hKey_consH, hKey_consH, List.cons.injEq] at hp
      exact Prod.ext hp.1 hp.2
  rw [h1, h2, card_matching_eq_sum_sq, matchCount]
  have hsub : univ.image (consKey m) ⊆ range (m + 2) ×ˢ univ.image (hKey (n := m + 1)) := by
    intro b hb
    obtain ⟨q, -, rfl⟩ := mem_image.1 hb
    refine mem_product.2 ⟨mem_range.2 ?_, mem_image_of_mem _ (mem_univ _)⟩
    have hl := pairPos_lt q.1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [consKey, validSteps_one (validSteps_stepPairs (by omega) q.2)]; simp [leafDepth]
    · have := leafDepth_le (stepPairs q.2) (m + 1) (validSteps_stepPairs (by omega) q.2)
        (by omega) _
        (show (pairPos q.1).1 < m + 1 by omega)
      simp only [consKey]; omega
  rw [sum_subset hsub, sum_product, sum_comm]
  · refine sum_congr rfl fun K _ => sum_congr rfl fun d _ => ?_
    rw [consKey_card]
  · intro b _ hb
    rw [card_eq_zero.2, zero_pow two_ne_zero]
    rw [filter_eq_empty_iff]
    intro q _ hq
    exact hb (hq ▸ mem_image_of_mem _ (mem_univ q))

private theorem coincidence_eq_matchCount (m : ℕ) :
    coincidence (m + 2) = (matchCount m : ℚ) / (Fintype.card (RankedHistory (m + 2)) : ℚ) ^ 2 := by
  rw [coincidence, ← card_matching_pairs]

private def blockUnion {n : ℕ} (L : List (Finset (Finset (Fin n)))) : Finset (Finset (Fin n)) :=
  L.toFinset.biUnion id

private theorem unshift_injective {m y : ℕ} {j j' : Fin m} (h : unshift y j = unshift y j') :
    j = j' := by
  apply Fin.ext
  rw [← shift_unshift y j, h, shift_unshift]

private theorem card_lift {m x y : ℕ} (hxy : x < y) (hy : y ≤ m) (B : Finset (Fin m)) :
    (lift m x y B).card = B.card + if ∃ j ∈ B, j.val = x then 1 else 0 := by
  let e : Fin m → Fin (m + 1) := fun j => ⟨unshift y j, by unfold unshift; split_ifs <;> omega⟩
  have hsplit : lift m x y B = B.image e ∪
      (if ∃ j ∈ B, j.val = x then {(⟨y, by omega⟩ : Fin (m + 1))} else ∅) := by
    ext a
    rw [mem_lift hxy hy, mem_union, mem_image]
    constructor
    · rintro (⟨hay, j, hj, hja⟩ | ⟨hay, hx⟩)
      · refine Or.inl ⟨j, hj, Fin.ext ?_⟩
        change unshift y j = a
        rw [hja]; unfold shift unshift; split_ifs <;> omega
      · right; simp only [hx, ↓reduceIte, mem_singleton]; exact Fin.ext hay
    · rintro (⟨j, hj, rfl⟩ | h)
      · exact Or.inl ⟨unshift_ne y j, j, hj, (shift_unshift y j).symm⟩
      · split_ifs at h with hx
        · rw [mem_singleton] at h; subst h; exact Or.inr ⟨rfl, hx⟩
        · exact absurd h (notMem_empty _)
  rw [hsplit, card_union_of_disjoint, card_image_of_injective _ fun j j' h => unshift_injective
    (congrArg Fin.val h)]
  · split_ifs <;> simp
  · rw [disjoint_left]
    intro a ha hb
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    split_ifs at hb
    · rw [mem_singleton, Fin.ext_iff] at hb; exact unshift_ne y j hb
    · simp at hb

private theorem blockUnion_cons {m x y : ℕ} (Lt : List (Finset (Finset (Fin m)))) :
    blockUnion (leafPart (m + 1) :: Lt.map (Finset.image (lift m x y))) =
      leafPart (m + 1) ∪ (blockUnion Lt).image (lift m x y) := by
  ext B
  simp only [blockUnion, mem_biUnion, List.mem_toFinset, List.mem_cons, List.mem_map, id, mem_union,
    mem_image]
  constructor
  · rintro ⟨Q, rfl | ⟨Q', hQ', rfl⟩, hB⟩
    · exact Or.inl hB
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hB
      exact Or.inr ⟨C, ⟨Q', hQ', hC⟩, rfl⟩
  · rintro (hB | ⟨C, ⟨Q', hQ', hC⟩, rfl⟩)
    · exact ⟨_, Or.inl rfl, hB⟩
    · exact ⟨_, Or.inr ⟨Q', hQ', rfl⟩, mem_image_of_mem _ hC⟩

private theorem card_leafPart_mem {n : ℕ} {B : Finset (Fin n)} (h : B ∈ leafPart n) :
    B.card = 1 := by
  obtain ⟨a, rfl⟩ := (mem_leafPart B).1 h; exact card_singleton a

private theorem blockCount_cons {m x y k : ℕ} (hxy : x < y) (hy : y ≤ m) (hk : 2 ≤ k)
    (Lt : List (Finset (Finset (Fin m)))) :
    ((blockUnion (leafPart (m + 1) :: Lt.map (Finset.image (lift m x y)))).filter
        fun B => B.card = k).card =
      ((blockUnion Lt).filter
        fun B => B.card + (if ∃ j ∈ B, j.val = x then 1 else 0) = k).card := by
  rw [blockUnion_cons, filter_union, filter_image]
  rw [card_union_of_disjoint, card_image_of_injective _ (lift_injective hxy hy)]
  · rw [card_eq_zero.2, zero_add]
    · congr 1; apply filter_congr; intro B _; rw [card_lift hxy hy]
    · rw [filter_eq_empty_iff]; intro B hB h; rw [card_leafPart_mem hB] at h; omega
  · rw [disjoint_left]
    intro B h1 h2
    rw [mem_filter] at h1
    rw [card_leafPart_mem h1.1] at h1
    omega

private def liftCount {n : ℕ} (k : ℕ) (t : RankedHistory n) (x : ℕ) : ℕ :=
  ((blockUnion (partitionsOf t)).filter
    fun B => B.card + (if ∃ j ∈ B, j.val = x then 1 else 0) = k).card

private theorem historyBlockCount_consH (m k : ℕ) (hk : 2 ≤ k)
    (q : LineagePair (m + 2) × RankedHistory (m + 1)) :
    historyBlockCount k (consH m q) = liftCount k q.2 (pairPos q.1).1 := by
  have hl := pairPos_lt q.1
  rw [historyBlockCount, blocksOfCard, partitionsOf_eq, stepPairs_consH,
    show pairPos q.1 = ((pairPos q.1).1, (pairPos q.1).2) from rfl, partsFrom_cons hl.2,
    ← partitionsOf_eq]
  exact blockCount_cons hl.1 (by omega) hk _

private theorem card_filter_consH (m : ℕ) (P : RankedHistory (m + 2) → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun q => P (consH m q)).card := by
  symm
  apply card_nbij (consH m)
  · intro q hq; simpa using hq
  · intro q _ q' _ h; exact consH_injective m h
  · intro h hh
    obtain ⟨q, rfl⟩ := (consH_bijective m).2 h
    exact ⟨q, by simpa using hh, rfl⟩

private theorem card_cons_pred (m : ℕ) (G : ℕ → RankedHistory (m + 1) → Prop)
    [∀ x t, Decidable (G x t)] :
    (univ.filter fun q : LineagePair (m + 2) × RankedHistory (m + 1) =>
      G (pairPos q.1).1 q.2).card =
      ∑ t : RankedHistory (m + 1), ∑ x ∈ range (m + 1), if G x t then m + 1 - x else 0 := by
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_pairPos_fst_pred m (fun x => G x t), card_filter]

private def massNum (m k : ℕ) : ℕ :=
  ∑ t : RankedHistory (m + 1), ∑ x ∈ range (m + 1), if liftCount 2 t x = k then m + 1 - x else 0

private theorem mass_fast (m k : ℕ) :
    mass (m + 2) k = (massNum m k : ℚ) / Fintype.card (RankedHistory (m + 2)) := by
  rw [mass, card_filter_consH m, massNum]
  congr 2
  simp only [RankedHistory.cherries, historyBlockCount_consH m 2 le_rfl]
  exact card_cons_pred m (fun x t => liftCount 2 t x = k)

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
