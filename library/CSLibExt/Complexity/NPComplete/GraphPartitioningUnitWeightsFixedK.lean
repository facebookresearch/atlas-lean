/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# GRAPH PARTITIONING with unit weights and fixed `K ≥ 3` is NP-complete

* `graphPartitioningUnitWeightsFixedK_npComplete`: for every fixed `K ≥ 3`, GRAPH PARTITIONING with
  unit vertex weights, unit edge lengths and block bound `K` is NP-complete.

A certificate lists one block label for each vertex. NP-hardness is carried from PARTITION INTO
CLIQUES on graphs with no four pairwise adjacent vertices. The proof is derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK

open Finset
open GraphPartitioning (GraphPartitioningFeasible)
open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)

/-! ### Partitions into cliques -/

-- `E` lists the edge between `a` and `b`, in one of the two orientations.
private def Joined (E : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private theorem Joined.symm {E : List (ℕ × ℕ)} {a b : ℕ} (h : Joined E a b) : Joined E b a :=
  Or.symm h

-- The labels `c` split the vertices in `A` into blocks that are cliques.
private def Cover (E : List (ℕ × ℕ)) (A : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u = c v → Joined E u v

-- If the vertices of `A` outside `B` are isolated, a partition of `A` into cliques gives one of `B`
-- for which the number of blocks less the number of vertices is no larger.
private theorem Cover.transfer {E : List (ℕ × ℕ)} {A B : Finset ℕ} {c : ℕ → ℕ} (hc : Cover E A c)
    (hA : ∀ u ∈ A \ B, ∀ v, ¬ Joined E u v) :
    ∃ d, Cover E B d ∧ #(B.image d) + #A ≤ #(A.image c) + #B := by
  let d : ℕ → ℕ := fun v => if v ∈ A then 2 * c v else 2 * v + 1
  refine ⟨d, fun u hu v hv hne he => ?_, ?_⟩
  · by_cases h₁ : u ∈ A <;> by_cases h₂ : v ∈ A <;>
      simp only [d, h₁, h₂, ite_true, ite_false] at he
    · exact hc u h₁ v h₂ hne (by omega)
    all_goals omega
  have h₁ : #(B.image d) ≤ #((A ∩ B).image c) + #(B \ A) := by
    have hsub : B.image d ⊆ ((A ∩ B).image c).image (2 * ·) ∪ (B \ A).image (2 * · + 1) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      by_cases h : v ∈ A
      · exact mem_union_left _ (mem_image.mpr
          ⟨c v, mem_image_of_mem c (mem_inter.mpr ⟨h, hv⟩), by simp [d, h]⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hv, h⟩, by simp [d, h]⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have h₂ : #((A ∩ B).image c) + #(A \ B) ≤ #(A.image c) := by
    have key : ∀ u ∈ A \ B, ∀ v ∈ A, c u = c v → u = v := fun u hu v hv he => by
      by_contra hne
      exact hA u hu v (hc u (mem_sdiff.mp hu).1 v hv hne he)
    rw [← card_image_of_injOn (s := A \ B) (f := c)
      fun u hu v hv he => key u hu v (mem_sdiff.mp hv).1 he, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (image_subset_image inter_subset_left)
        (image_subset_image sdiff_subset))
    · refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨u, hu, he⟩ := mem_image.mp hy
      have := key u hu v (mem_inter.mp hv).1 he
      exact (mem_sdiff.mp hu).2 (this ▸ (mem_inter.mp hv).2)
  have h₃ := card_sdiff_add_card_inter A B
  have h₄ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₄
  omega

/-! ### Counting pairs of vertices in one block -/

-- The block sizes, summed over the vertices, count every vertex once and every pair of vertices
-- with one label twice.
private theorem two_mul_pairs (M : ℕ) (c : ℕ → ℕ) :
    2 * #{p ∈ range M ×ˢ range M | p.1 < p.2 ∧ c p.1 = c p.2} + M =
      ∑ u ∈ range M, #{v ∈ range M | c v = c u} := by
  have h : ∀ u v, (if c v = c u then 1 else 0) = (if u < v ∧ c u = c v then 1 else 0) +
      (if v < u ∧ c v = c u then 1 else 0) + if v = u then 1 else 0 := fun u v => by
    rcases lt_trichotomy u v with hlt | rfl | hlt
    · simp [hlt, hlt.not_gt, hlt.ne', eq_comm]
    · simp
    · simp [hlt, hlt.not_gt, hlt.ne]
  simp only [card_filter, sum_product, h, sum_add_distrib]
  rw [sum_comm (f := fun u v => if v < u ∧ c v = c u then 1 else 0)]
  have hdiag : ∑ u ∈ range M, ∑ v ∈ range M, (if v = u then 1 else 0) = M := by
    rw [sum_congr rfl fun u hu => (sum_ite_eq' (range M) u _).trans (ite_eq_left hu)]
    simp
  omega

-- Every quotient by `K` occurs `K` times below `K * q`.
private theorem card_filter_div {K q j : ℕ} (hj : j < q) :
    #{w ∈ range (K * q) | w / K = j} = K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have : {w ∈ range (K * q) | w / K = j} = Ico (K * j) (K * j + K) := by
    ext w
    have := Nat.mul_le_mul_left K (show j + 1 ≤ q from hj)
    rw [Nat.mul_add_one] at this
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hK]
    rw [Nat.mul_comm j K]
    omega
  rw [this, Nat.card_Ico, Nat.add_sub_cancel_left]

-- A partition into at most `q` blocks of at most `K` vertices extends to `K * q` vertices with
-- exactly `K` of them in every block.
private theorem exists_full_blocks {N q K : ℕ} {d : ℕ → ℕ} (hq : #((range N).image d) ≤ q)
    (hK : ∀ b, #{i ∈ range N | d i = b} ≤ K) :
    N ≤ K * q ∧ ∃ c : ℕ → ℕ, (∀ u < K * q, #{v ∈ range (K * q) | c v = c u} = K) ∧
      ∀ u < N, ∀ v < N, c u = c v → d u = d v := by
  classical
  obtain ⟨e⟩ : Nonempty ((range N).image d ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have g : ∀ b, {i ∈ range N | d i = b} ↪ Fin K := fun b =>
    (Function.Embedding.nonempty_of_card_le (by simpa using hK b)).some
  let f : ℕ → ℕ := fun i => if h : i ∈ range N then
    K * (e ⟨d i, mem_image_of_mem d h⟩).val + (g (d i) ⟨i, mem_filter.mpr ⟨h, rfl⟩⟩).val else 0
  have hf : ∀ i (h : i ∈ range N), f i < K * q ∧
      f i / K = (e ⟨d i, mem_image_of_mem d h⟩).val ∧
        f i % K = (g (d i) ⟨i, mem_filter.mpr ⟨h, rfl⟩⟩).val := fun i h => by
    have h₁ := (g (d i) ⟨i, mem_filter.mpr ⟨h, rfl⟩⟩).isLt
    have h₂ := Nat.mul_le_mul_left K (e ⟨d i, mem_image_of_mem d h⟩).isLt
    rw [Nat.mul_succ] at h₂
    simp only [f, h, dite_true]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h₁, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h₁]
  have hdiv : ∀ i ∈ range N, ∀ j ∈ range N, f i / K = f j / K → d i = d j :=
    fun i hi j hj he => by
      rw [(hf i hi).2.1, (hf j hj).2.1] at he
      exact congrArg Subtype.val (e.injective (Fin.ext he))
  have hinj : Set.InjOn f (range N) := fun i hi j hj he => by
    have hd := hdiv i hi j hj (by rw [he])
    have hm : f i % K = f j % K := by rw [he]
    rw [(hf i hi).2.2, (hf j hj).2.2] at hm
    have hg : ∀ b (h : d i = b), g (d i) ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩ =
        g b ⟨i, mem_filter.mpr ⟨hi, h⟩⟩ := by
      rintro _ rfl
      rfl
    rw [hg _ hd] at hm
    exact congrArg Subtype.val ((g (d j)).injective (Fin.ext hm))
  have hN : N ≤ K * q := by
    simpa using card_le_card_of_injOn f (t := range (K * q))
      (fun i hi => mem_coe.mpr (mem_range.mpr (hf i hi).1)) hinj
  refine ⟨hN, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_extend_of_card_eq (α := Fin (K * q)) (t := range (K * q))
    (s := univ.filter fun u => u.val ∈ range N) (f := fun u => f u) (by simp)
    (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hf u (mem_filter.mp hu).2).1)
    (fun u hu v hv he => Fin.ext (hinj (mem_filter.mp hu).2 (mem_filter.mp hv).2 he))
  let c : ℕ → ℕ := fun v => if h : v < K * q then (σ ⟨v, h⟩).val / K else 0
  have hc : ∀ u : Fin (K * q), c u = (σ u).val / K := fun u => by simp [c]
  refine ⟨c, fun u hu => ?_, fun u hu v hv he => ?_⟩
  · have hu' : c u < q := by
      rw [hc ⟨u, hu⟩]
      exact Nat.div_lt_of_lt_mul (mem_range.mp (σ ⟨u, hu⟩).2)
    refine Eq.trans ?_ (card_filter_div (K := K) hu')
    simp only [card_filter, sum_range fun v => if c v = c u then 1 else 0, hc]
    rw [Equiv.sum_comp σ fun w => if w.val / K = c u then 1 else 0,
      sum_coe_sort (range (K * q)) fun w => if w / K = c u then 1 else 0]
  · have h : ∀ w (h : w < N), c w = f w / K := fun w hw => by
      rw [hc ⟨w, hw.trans_le hN⟩, hσ _ (by simpa using hw)]
    rw [h u hu, h v hv] at he
    exact hdiv u (mem_range.mpr hu) v (mem_range.mpr hv) he

-- Every block of `c` on the vertices below `M` has `K` vertices, and `r` holds inside the blocks.
private def Full (M K : ℕ) (r : ℕ → ℕ → Prop) (c : ℕ → ℕ) : Prop :=
  (∀ u < M, #{v ∈ range M | c v = c u} = K) ∧
    ∀ u v, u < v → v < M → c u = c v → r u v

open Classical in
-- The pairs `u < v < M` with `r u v`.
private noncomputable def edges (M : ℕ) (r : ℕ → ℕ → Prop) : List (ℕ × ℕ) :=
  (List.range M ×ˢ List.range M).filter fun p => p.1 < p.2 ∧ r p.1 p.2

private theorem nodup_edges (M : ℕ) (r : ℕ → ℕ → Prop) : (edges M r).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private theorem mem_edges {M : ℕ} {r : ℕ → ℕ → Prop} {p : ℕ × ℕ} :
    p ∈ edges M r ↔ p.1 < p.2 ∧ p.2 < M ∧ r p.1 p.2 := by
  grind [edges, List.mem_product]

open Classical in
-- The edges inside blocks, as a subset of the pairs of vertices with one label.
private theorem inner_eq (M : ℕ) (r : ℕ → ℕ → Prop) (c : ℕ → ℕ) :
    ((edges M r).filter fun p => c p.1 = c p.2).length =
      #{p ∈ {p ∈ range M ×ˢ range M | p.1 < p.2 ∧ c p.1 = c p.2} | r p.1 p.2} := by
  rw [← List.toFinset_card_of_nodup ((nodup_edges M r).filter _)]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, mem_edges, decide_eq_true_eq, mem_filter,
    mem_product, mem_range]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    exact ⟨⟨⟨h₁.trans h₂, h₂⟩, h₁, h₄⟩, h₃⟩
  · rintro ⟨⟨⟨-, h₂⟩, h₁, h₄⟩, h₃⟩
    exact ⟨⟨h₁, h₂, h₃⟩, h₄⟩

private theorem two_mul_choose (K q : ℕ) : 2 * (q * K.choose 2) + K * q = K * q * K := by
  rcases K with _ | K
  · simp
  have h : (K + 1) * K = (K + 1).choose 2 * 2 := by simpa using Nat.add_one_mul_choose_eq K 1
  linear_combination q * h.symm

private theorem inner_of_full {K q : ℕ} {r : ℕ → ℕ → Prop} {c : ℕ → ℕ}
    (h : Full (K * q) K r c) :
    ((edges (K * q) r).filter fun p => c p.1 = c p.2).length = q * K.choose 2 := by
  have h₁ := two_mul_pairs (K * q) c
  rw [sum_congr rfl fun u hu => h.1 u (mem_range.mp hu), sum_const, card_range, smul_eq_mul] at h₁
  have h₂ := two_mul_choose K q
  classical
  rw [inner_eq, filter_true_of_mem]
  · omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    exact h.2 _ _ hp.2.1 hp.1.2 hp.2.2

private theorem full_of_inner {K q : ℕ} {r : ℕ → ℕ → Prop} {c : ℕ → ℕ}
    (hK : ∀ b, #{v ∈ range (K * q) | c v = b} ≤ K)
    (h : q * K.choose 2 ≤ ((edges (K * q) r).filter fun p => c p.1 = c p.2).length) :
    Full (K * q) K r c := by
  classical
  have h₁ := two_mul_pairs (K * q) c
  have h₂ := two_mul_choose K q
  have h₃ : ∑ u ∈ range (K * q), #{v ∈ range (K * q) | c v = c u} ≤ ∑ _u ∈ range (K * q), K :=
    sum_le_sum fun u _ => hK (c u)
  have h₄ : ∑ _u ∈ range (K * q), K = K * q * K := by simp
  rw [inner_eq] at h
  have h₅ := card_filter_le {p ∈ range (K * q) ×ˢ range (K * q) | p.1 < p.2 ∧ c p.1 = c p.2}
    fun p => r p.1 p.2
  refine ⟨fun u hu => (sum_eq_sum_iff_of_le fun u _ => hK (c u)).mp (by omega) u
    (mem_range.mpr hu), fun u v huv hv he => ?_⟩
  have h₆ := (card_filter_eq_iff (s := {p ∈ range (K * q) ×ˢ range (K * q) |
    p.1 < p.2 ∧ c p.1 = c p.2}) (p := fun p => r p.1 p.2)).mp (by omega)
  exact h₆ (u, v) (by simp [huv, hv, he, huv.trans hv])

private theorem inner_add_cut (M : ℕ) (r : ℕ → ℕ → Prop) (c : ℕ → ℕ) :
    (edges M r).length = ((edges M r).filter fun p => c p.1 = c p.2).length +
      ((edges M r).filter fun p => c p.1 ≠ c p.2).length := by
  rw [List.length_eq_length_filter_add fun p => decide (c p.1 = c p.2)]
  simp only [decide_not]

/-! ### The padded graph -/

-- The endpoints of the edges of `E` and the two vertices `n` and `n + 1`, each listed once.
private def support (n : ℕ) (E : List (ℕ × ℕ)) : List ℕ :=
  E.foldl (fun s e => (s.insert e.1).insert e.2) [n, n + 1]

private theorem support_spec (n : ℕ) (E : List (ℕ × ℕ)) :
    (support n E).Nodup ∧ ∀ x, x ∈ support n E ↔
      (∃ e ∈ E, x = e.1 ∨ x = e.2) ∨ x = n ∨ x = n + 1 := by
  have h : ∀ s : List ℕ, s.Nodup →
      (E.foldl (fun s e => (s.insert e.1).insert e.2) s).Nodup ∧
        ∀ x, x ∈ E.foldl (fun s e => (s.insert e.1).insert e.2) s ↔
          (∃ e ∈ E, x = e.1 ∨ x = e.2) ∨ x ∈ s := by
    induction E with
    | nil => simp
    | cons e E ih =>
      intro s hs
      obtain ⟨h₁, h₂⟩ := ih _ ((hs.insert (a := e.1)).insert (a := e.2))
      refine ⟨h₁, fun x => ?_⟩
      rw [List.foldl_cons, h₂]
      simp only [List.mem_insert_iff, List.exists_mem_cons_iff]
      generalize (∃ e ∈ E, x = e.1 ∨ x = e.2) = P
      tauto
  simpa [support] using h [n, n + 1] (by simp)

-- The edges `u < v` of the padded graph: `v` is not a position in the list `S`, or both `u` and `v`
-- are, and `E` joins the vertices there.
private def Linked (S : List ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  S.length ≤ v ∨ ∃ p ∈ S.zipIdx, ∃ q ∈ S.zipIdx, p.2 = u ∧ q.2 = v ∧ Joined E p.1 q.1

private theorem mem_zipIdx_at {S : List ℕ} {u : ℕ} (hu : u < S.length) {p : ℕ × ℕ} :
    p ∈ S.zipIdx ∧ p.2 = u ↔ p = (S.getD u 0, u) := by
  obtain ⟨a, j⟩ := p
  simp only [List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩
    simp [h]
  · rintro ⟨rfl, rfl⟩
    simp [hu]

private theorem exists_at {S : List ℕ} {u v : ℕ} (hu : u < S.length) (hv : v < S.length)
    {P : ℕ → ℕ → Prop} : (∃ p ∈ S.zipIdx, ∃ q ∈ S.zipIdx, p.2 = u ∧ q.2 = v ∧ P p.1 q.1) ↔
      P (S.getD u 0) (S.getD v 0) := by
  constructor
  · rintro ⟨p, hp, q, hq, h₁, h₂, h₃⟩
    rwa [(mem_zipIdx_at hu).mp ⟨hp, h₁⟩, (mem_zipIdx_at hv).mp ⟨hq, h₂⟩] at h₃
  · exact fun h =>
      ⟨_, ((mem_zipIdx_at hu).mpr rfl).1, _, ((mem_zipIdx_at hv).mpr rfl).1, rfl, rfl, h⟩

private theorem linked_iff {S : List ℕ} {E : List (ℕ × ℕ)} {u v : ℕ} (hu : u < S.length)
    (hv : v < S.length) : Linked S E u v ↔ Joined E (S.getD u 0) (S.getD v 0) :=
  (or_iff_right (by omega)).trans (exists_at hu hv)

-- The number of blocks of the padded graph for the bound `k` on the number of cliques.
private def blocks (n k : ℕ) (E : List (ℕ × ℕ)) : ℕ := (support n E).length - (n - k)

section Padded

variable {n k K : ℕ} {E : List (ℕ × ℕ)}

-- The edges lie below `n`, and no four vertices are pairwise joined.
private structure Good (n : ℕ) (E : List (ℕ × ℕ)) : Prop where
  lt : ∀ e ∈ E, e.1 < n ∧ e.2 < n
  free : ∀ t : Finset ℕ, (∀ u ∈ t, ∀ v ∈ t, u ≠ v → Joined E u v) → #t ≤ 3

private theorem Good.joined (h : Good n E) {a b : ℕ} (hab : Joined E a b) :
    a < n ∧ a ∈ support n E := by
  have hm := (support_spec n E).2 a
  rcases hab with hab | hab
  · exact ⟨(h.lt _ hab).1, hm.mpr (Or.inl ⟨_, hab, Or.inl rfl⟩)⟩
  · exact ⟨(h.lt _ hab).2, hm.mpr (Or.inl ⟨_, hab, Or.inr rfl⟩)⟩

-- A partition of the vertices below `n` into at most `k` cliques gives full blocks of the padded
-- graph, which has more edges than lie inside them.
private theorem full_of_cover (h : Good n E) (hK : 3 ≤ K) (hk : k ≤ n) {c : ℕ → ℕ}
    (hc : Cover E (range n) c) (hck : #((range n).image c) ≤ k) :
    (support n E).length ≤ K * blocks n k E ∧
      ∃ d, Full (K * blocks n k E) K (Linked (support n E) E) d ∧
        blocks n k E * K.choose 2 <
          (edges (K * blocks n k E) (Linked (support n E) E)).length := by
  unfold blocks
  obtain ⟨hnd, hmem⟩ := support_spec n E
  have hJ := fun {a b} => h.joined (a := a) (b := b)
  set S := support n E with hS
  obtain ⟨d, hd, hcard⟩ := Cover.transfer (B := S.toFinset) hc fun u hu v huv =>
    (mem_sdiff.mp hu).2 (List.mem_toFinset.mpr (hJ huv).2)
  rw [card_range, List.toFinset_card_of_nodup hnd] at hcard
  have hget : ∀ {i}, i < S.length → S.getD i 0 ∈ S := fun {i} hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hinj : ∀ {i j}, i < S.length → j < S.length → S.getD i 0 = S.getD j 0 → i = j :=
    fun {i j} hi hj he => by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
      exact (hnd.getElem_inj_iff).mp he
  have hjoin : ∀ {i j}, i < S.length → j < S.length → i ≠ j →
      d (S.getD i 0) = d (S.getD j 0) → Joined E (S.getD i 0) (S.getD j 0) :=
    fun {i j} hi hj hne he => hd _ (List.mem_toFinset.mpr (hget hi)) _
      (List.mem_toFinset.mpr (hget hj)) (fun h => hne (hinj hi hj h)) he
  obtain ⟨hN, c', hc', hcd⟩ := exists_full_blocks (N := S.length) (q := S.length - (n - k)) (K := K)
    (d := fun i => d (S.getD i 0)) (by
      have : (range S.length).image (fun i => d (S.getD i 0)) ⊆ S.toFinset.image d := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem d (List.mem_toFinset.mpr (hget (mem_range.mp hi)))
      have := card_le_card this
      omega) (fun b => by
      refine le_trans ?_ hK
      rw [← card_image_of_injOn (f := fun i => S.getD i 0) fun i hi j hj he =>
        hinj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) he]
      refine h.free _ fun u hu v hv hne => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      rw [mem_filter, mem_range] at hi hj
      exact hjoin hi.1 hj.1 (fun h => hne (by rw [h])) (hi.2.trans hj.2.symm))
  set M := K * (S.length - (n - k)) with hM
  have hex : Full M K (Linked S E) c' := ⟨hc', fun u v huv hv he => by
    rcases Nat.lt_or_ge v S.length with hvS | hvS
    · exact (linked_iff (huv.trans hvS) hvS).mpr
        (hjoin (huv.trans hvS) hvS huv.ne (hcd u (huv.trans hvS) v hvS he))
    · exact Or.inl hvS⟩
  refine ⟨hN, c', hex, ?_⟩
  rw [inner_add_cut M _ c', inner_of_full hex, Nat.lt_add_right_iff_pos,
    List.length_pos_iff_exists_mem]
  -- the two isolated vertices lie in different blocks, and the block of the first holds a new one
  obtain ⟨i, hi, hin⟩ := List.mem_iff_getElem.mp ((hmem n).mpr (Or.inr (Or.inl rfl)))
  obtain ⟨j, hj, hjn⟩ := List.mem_iff_getElem.mp ((hmem (n + 1)).mpr (Or.inr (Or.inr rfl)))
  have hiso : ∀ {u}, u < S.length → u ≠ i → c' u ≠ c' i := fun {u} hu hne he => by
    have := (hJ (hjoin hi hu hne.symm (hcd i hi u hu he.symm))).1
    rw [List.getD_eq_getElem _ _ hi, hin] at this
    omega
  obtain ⟨u, hu, hne⟩ := exists_mem_ne (a := i)
    (show 1 < #{v ∈ range M | c' v = c' i} by rw [hc' i (hi.trans_le hN)]; omega)
  rw [mem_filter, mem_range] at hu
  have huS : S.length ≤ u := Nat.le_of_not_lt fun h => hiso h hne hu.2
  refine ⟨(j, u), List.mem_filter.mpr ⟨mem_edges.mpr ⟨hj.trans_le huS, hu.1, Or.inl huS⟩, ?_⟩⟩
  rw [decide_eq_true_eq, hu.2]
  refine hiso hj fun h => ?_
  subst h
  rw [hin] at hjn
  omega

-- Full blocks of the padded graph give a partition of the vertices below `n` into at most `k`
-- cliques.
private theorem cover_of_full (h : Good n E) (hK : 3 ≤ K) (hk : k ≤ n) {c' : ℕ → ℕ}
    (hN : (support n E).length ≤ K * blocks n k E)
    (hc : Full (K * blocks n k E) K (Linked (support n E) E) c') :
    ∃ c, Cover E (range n) c ∧ #((range n).image c) ≤ k := by
  unfold blocks at hN hc
  obtain ⟨hnd, hmem⟩ := support_spec n E
  have hJ := fun {a b} => h.joined (a := a) (b := b)
  set S := support n E with hS
  set M := K * (S.length - (n - k)) with hM
  have hidx : ∀ x ∈ S.toFinset, S.idxOf x < S.length ∧ S.getD (S.idxOf x) 0 = x := fun x hx => by
    have := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx)
    exact ⟨this, by rw [List.getD_eq_getElem _ _ this, List.getElem_idxOf]⟩
  have hcov : Cover E S.toFinset fun x => c' (S.idxOf x) := by
    have key : ∀ x ∈ S.toFinset, ∀ y ∈ S.toFinset, S.idxOf x < S.idxOf y →
        c' (S.idxOf x) = c' (S.idxOf y) → Joined E x y := fun x hx y hy hlt he => by
      have := hc.2 _ _ hlt ((hidx y hy).1.trans_le hN) he
      rwa [linked_iff (hidx x hx).1 (hidx y hy).1, (hidx x hx).2, (hidx y hy).2] at this
    intro x hx y hy hne he
    rcases lt_trichotomy (S.idxOf x) (S.idxOf y) with hlt | heq | hlt
    · exact key x hx y hy hlt he
    · exact absurd (by rw [← (hidx x hx).2, heq, (hidx y hy).2]) hne
    · exact (key y hy x hx hlt he.symm).symm
  obtain ⟨d, hd, hcard⟩ := Cover.transfer (B := range n) hcov fun u hu v huv =>
    (mem_sdiff.mp hu).2 (mem_range.mpr (hJ huv).1)
  refine ⟨d, hd, ?_⟩
  rw [card_range, List.toFinset_card_of_nodup hnd] at hcard
  have h₁ : #(S.toFinset.image fun x => c' (S.idxOf x)) ≤ #((range M).image c') :=
    card_le_card fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem c' (mem_range.mpr ((hidx y hy).1.trans_le hN))
  have h₂ : #((range M).image c') = S.length - (n - k) := by
    have hb : ∀ b ∈ (range M).image c', #{a ∈ range M | c' a = b} = K := fun b hb => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
      exact hc.1 u (mem_range.mp hu)
    have := card_eq_sum_card_image c' (range M)
    rw [sum_congr rfl hb, sum_const, card_range, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left (show 0 < K by omega)
      (by rw [← hM, Nat.mul_comm K, ← this])
  have h₃ : 0 < S.length := List.length_pos_of_mem ((hmem n).mpr (Or.inr (Or.inl rfl)))
  have h₄ : 0 < S.length - (n - k) := Nat.pos_of_mul_pos_left (h₃.trans_le hN)
  omega

end Padded

/-! ### Correctness of the padded instance -/

-- With unit weights and lengths, the two sums of the question count vertices and cut edges.
private theorem feasible_iff {K : ℕ} {i : FixedBoundInstance} (hw : WellFormed K i) :
    GraphPartitioningFeasible (withBound i K) ↔ ∃ c : ℕ → ℕ,
      (∀ b, #{v ∈ range i.1 | c v = b} ≤ K) ∧
        (i.2.2.1.filter fun e => c e.1 ≠ c e.2.1).length ≤ i.2.2.2 := by
  obtain ⟨⟨hlen, -⟩, hone, hunit⟩ := hw
  refine exists_congr fun c => and_congr (forall_congr' fun b => ?_) ?_
  · rw [sum_congr rfl fun v hv => ?_, sum_const, smul_eq_mul, Nat.mul_one]
    have hv' : v < i.2.1.length := by
      rw [show i.2.1.length = i.1 from hlen]
      exact mem_range.mp (mem_filter.mp hv).1
    exact (List.getD_eq_getElem _ _ hv').trans (hone _ (List.getElem_mem hv'))
  · rw [List.sum_eq_length_nsmul _ 1 fun x hx => ?_, List.length_map, smul_eq_mul, Nat.mul_one]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hunit e (List.mem_of_mem_filter he)

-- The question of PARTITION INTO CLIQUES, with labels in the natural numbers.
private theorem feasible_iff_cover {n k : ℕ} {E : List (ℕ × ℕ)} :
    PartitionIntoCliquesFeasible (n, E, k) ↔
      ∃ c, Cover E (range n) c ∧ #((range n).image c) ≤ k := by
  constructor
  · rintro ⟨m, hm, c, hc⟩
    refine ⟨fun v => if h : v < n then (c ⟨v, h⟩).val else 0, fun u hu v hv hne he => ?_, ?_⟩
    · rw [mem_range] at hu hv
      simp only [hu, hv, dite_true] at he
      exact (hc (c ⟨v, hv⟩) (x := ⟨u, hu⟩) (Fin.ext he) (y := ⟨v, hv⟩) rfl
        fun h => hne (congrArg Fin.val h)).2
    · refine (card_le_card fun x hx => ?_).trans ((card_range m).trans_le hm)
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      simp [mem_range.mp hv]
  · rintro ⟨c, hc, hk⟩
    refine ⟨_, hk, fun v => ((range n).image c).equivFin
      ⟨c v, mem_image_of_mem c (mem_range.mpr v.isLt)⟩, fun j u hu v hv hne => ⟨hne, ?_⟩⟩
    exact hc u (mem_range.mpr u.isLt) v (mem_range.mpr v.isLt) (fun h => hne (Fin.ext h))
      (congrArg Subtype.val (((range n).image c).equivFin.injective (hu.trans hv.symm)))

-- No two edges have all four cross pairs joined.
private def NoCross (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ (Joined E e.1 f.1 ∧ Joined E e.1 f.2 ∧ Joined E e.2 f.1 ∧ Joined E e.2 f.2)

private theorem free_of_noCross {E : List (ℕ × ℕ)} (h : NoCross E) {t : Finset ℕ}
    (ht : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → Joined E u v) : #t ≤ 3 := by
  by_contra hlt
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (show 4 ≤ #t by omega)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp hcard
  have ha := hs (show a ∈ _ by simp)
  have hb := hs (show b ∈ _ by simp)
  have hc := hs (show c ∈ _ by simp)
  have hd := hs (show d ∈ _ by simp)
  have h₁ := ht a ha c hc hac
  have h₂ := ht a ha d hd had
  have h₃ := ht b hb c hc hbc
  have h₄ := ht b hb d hd hbd
  rcases ht a ha b hb hab with e | e <;> rcases ht c hc d hd hcd with f | f
  · exact h _ e _ f ⟨h₁, h₂, h₃, h₄⟩
  · exact h _ e _ f ⟨h₂, h₁, h₄, h₃⟩
  · exact h _ e _ f ⟨h₃, h₄, h₁, h₂⟩
  · exact h _ e _ f ⟨h₄, h₃, h₂, h₁⟩

private theorem wellFormed_iff {n k : ℕ} {E : List (ℕ × ℕ)} :
    PartitionIntoCliquesK4Free.WellFormed (n, E, k) ↔
      PartitionIntoCliques.WellFormed (n, E, k) ∧ NoCross E := by
  refine and_congr_right fun hw => ⟨fun h e he f hf ⟨h₁, h₂, h₃, h₄⟩ => ?_, fun h t ht => ?_⟩
  · have hne : ∀ {a b}, Joined E a b → a ≠ b := fun {a b} hab =>
      hab.elim (fun h => (hw.1.2 _ h).2.2.1) fun h => (hw.1.2 _ h).2.2.1.symm
    have hlt : ∀ x ∈ ({e.1, e.2, f.1, f.2} : Finset ℕ), x < n := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [(hw.1.2 _ he).1, (hw.1.2 _ he).2.1, (hw.1.2 _ hf).1, (hw.1.2 _ hf).2.1]
    refine h (attachFin _ hlt) ⟨fun u hu v hv huv => ⟨huv, ?_⟩, ?_⟩
    · have h₅ : Joined E e.1 e.2 := Or.inl he
      have h₆ : Joined E f.1 f.2 := Or.inl hf
      have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      simp only [mem_coe, mem_attachFin, mem_insert, mem_singleton] at hu hv
      change Joined E u.val v.val
      generalize u.val = x at hu huv' ⊢
      generalize v.val = y at hv huv' ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl huv' | assumption | exact Joined.symm ‹_›
    · rw [card_attachFin, card_eq_four]
      exact ⟨_, _, _, _, (hw.1.2 _ he).2.2.1, hne h₁, hne h₂, hne h₃, hne h₄,
        (hw.1.2 _ hf).2.2.1, rfl⟩
  · have := free_of_noCross h (t := t.map Fin.valEmbedding) fun u hu v hv huv => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
      exact (ht.1 ha hb fun h => huv (by rw [h])).2
    rw [card_map, ht.2] at this
    omega

-- The padded instance, with `K` vertices for each block. Its cut bound is the number of edges that
-- remain when every block holds `K` pairwise joined vertices.
private noncomputable def padded (K : ℕ) (i : PartitionIntoCliquesInstance) : FixedBoundInstance :=
  let q := blocks i.1 i.2.2 i.2.1
  let L := edges (K * q) (Linked (support i.1 i.2.1) i.2.1)
  (K * q, List.replicate (K * q) 1, L.map fun p => (p.1, p.2, 1), L.length - q * K.choose 2)

private theorem wellFormed_padded {K : ℕ} (hK : 3 ≤ K) {i : PartitionIntoCliquesInstance}
    (hJ : 0 < (padded K i).2.2.2) : WellFormed K (padded K i) := by
  have hmap : ∀ L : List (ℕ × ℕ), (L.map fun p => (p.1, p.2, 1)).map
      (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) = L := fun L => by simp [Function.comp_def]
  refine ⟨⟨List.length_replicate, fun x hx => ?_, ?_, fun e he => ?_,
    show 0 < K by omega, hJ⟩,
    fun x hx => List.eq_of_mem_replicate hx, fun e he => ?_⟩
  · rw [List.eq_of_mem_replicate hx]
    exact Nat.one_pos
  · change (List.map _ (List.map _ _)).Nodup
    rw [hmap]
    exact nodup_edges _ _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂, -⟩ := mem_edges.mp hp
    refine ⟨h₁.trans h₂, h₂, h₁.ne, Nat.one_pos, fun h => ?_⟩
    change _ ∈ List.map _ (List.map _ _) at h
    rw [hmap] at h
    exact h₁.not_gt (mem_edges.mp h).1
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    rfl

-- A well-formed source instance is a yes-instance exactly when its padded instance is one that
-- holds the whole support.
private theorem correct {K : ℕ} (hK : 3 ≤ K) {i : PartitionIntoCliquesInstance}
    (hi : PartitionIntoCliquesK4Free.WellFormed i) :
    PartitionIntoCliquesFeasible i ↔ (support i.1 i.2.1).length ≤ (padded K i).1 ∧
      WellFormed K (padded K i) ∧ GraphPartitioningFeasible (withBound (padded K i) K) := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨⟨⟨hnd, hE⟩, hk0, hkn⟩, hcross⟩ := wellFormed_iff.mp hi
  have hgood : Good n E :=
    ⟨fun e he => ⟨(hE e he).1, (hE e he).2.1⟩, fun t => free_of_noCross hcross⟩
  have hwf := wellFormed_padded hK (i := (n, E, k))
  have hfwd := fun c (hc : Cover E (range n) c) => full_of_cover hgood hK hkn hc
  have hbwd := fun c => cover_of_full hgood hK hkn (c' := c)
  rw [feasible_iff_cover]
  unfold padded at hwf ⊢
  dsimp only at hkn hwf hfwd hbwd ⊢
  generalize blocks n k E = q at hwf hfwd hbwd ⊢
  generalize Linked (support n E) E = r at hwf hfwd hbwd ⊢
  have hcount := inner_add_cut (K * q) r
  -- the cut edges of the padded instance are those of its list of pairs
  have hcut : ∀ c : ℕ → ℕ, (((edges (K * q) r).map fun p => (p.1, p.2, 1)).filter
      fun e : ℕ × ℕ × ℕ => c e.1 ≠ c e.2.1).length =
        ((edges (K * q) r).filter fun p => c p.1 ≠ c p.2).length := fun c => by
    simp only [List.filter_map, List.length_map, Function.comp_def]
  constructor
  · rintro ⟨c, hc, hck⟩
    obtain ⟨h₁, d, hd, hlt⟩ := hfwd c hc hck
    have hw := hwf (Nat.sub_pos_of_lt hlt)
    refine ⟨h₁, hw, (feasible_iff hw).mpr ⟨d, fun b => ?_, ?_⟩⟩
    · rcases ({v ∈ range (K * q) | d v = b}).eq_empty_or_nonempty with h | ⟨u, hu⟩
      · simp [h]
      · rw [mem_filter, mem_range] at hu
        rw [← hu.2]
        exact (hd.1 u hu.1).le
    · have h₂ := hcount d
      rw [inner_of_full hd] at h₂
      rw [hcut]
      dsimp only
      omega
  · rintro ⟨h₁, hw, hf⟩
    obtain ⟨d, hd, hle⟩ := (feasible_iff hw).mp hf
    refine hbwd d h₁ (full_of_inner hd ?_)
    have h₂ := hcount d
    have h₃ : 0 < (edges (K * q) r).length - q * K.choose 2 := hw.1.2.2.2.2.2
    rw [hcut] at hle
    dsimp only at hle
    omega

/-! ### Tests on encodings in polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

open Classical in
-- Some polynomial-time map decides `p` on encodings.
private def Test {α : Type} [BitstringEncoding α] (p : α → Prop) : Prop :=
  PolyRaw fun a => decide (p a)

namespace Test

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p q : α → Prop}

private theorem congr (hp : Test p) (h : ∀ a, p a ↔ q a) : Test q := by
  rwa [show q = p from funext fun a => propext (h a).symm]

private theorem ite {_ : DecidablePred p} {f g : α → β} (hp : Test p) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem not (hp : Test p) : Test fun a => ¬ p a :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun a => by simp

private theorem and (hp : Test p) (hq : Test q) : Test fun a => p a ∧ q a :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem or (hp : Test p) (hq : Test q) : Test fun a => p a ∨ q a :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem const (P : Prop) : Test fun _ : α => P := PolyRaw.const _

private theorem eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a = g a :=
  ((hf.pair hg).comp .natEq).congr fun a => by simp

private theorem lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a < g a :=
  ((hf.pair hg).comp .natLt).congr fun a => by simp

private theorem le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a ≤ g a :=
  (lt hg hf).not.congr fun _ => Nat.not_lt

variable {l : α → List β} {r : α → β → Prop}

private theorem filter {_ : ∀ a b, Decidable (r a b)} (hl : PolyRaw l)
    (hr : Test fun x : α × β => r x.1 x.2) : PolyRaw fun a => (l a).filter fun b => r a b :=
  (PolyRaw.listFlatMap (f := fun a b => if r a b then [b] else []) hl
    (hr.ite (.singleton .snd) .nil)).congr fun a => by induction l a <;> grind

open Classical in
private theorem ex (hl : PolyRaw l) (hr : Test fun x : α × β => r x.1 x.2) :
    Test fun a => ∃ b ∈ l a, r a b := by
  have h : PolyRaw fun a => (l a).filter fun b => r a b := filter hl hr
  exact (lt (.const 0) (h.comp .length)).congr fun a => by simp [List.length_pos_iff_exists_mem]

private theorem all (hl : PolyRaw l) (hr : Test fun x : α × β => r x.1 x.2) :
    Test fun a => ∀ b ∈ l a, r a b :=
  (ex (r := fun a b => ¬ r a b) hl hr.not).not.congr fun a => by simp

private theorem mem_pair {E : α → List (ℕ × ℕ)} {a b : α → ℕ} (hE : PolyRaw E) (ha : PolyRaw a)
    (hb : PolyRaw b) : Test fun x => (a x, b x) ∈ E x :=
  (ex (r := fun x e => e.1 = a x ∧ e.2 = b x) hE
    ((eq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp ha)).and
      (eq (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hb)))).congr fun x => by
        simp [← Prod.mk.injEq]

private theorem joined {E : α → List (ℕ × ℕ)} {a b : α → ℕ} (hE : PolyRaw E) (ha : PolyRaw a)
    (hb : PolyRaw b) : Test fun x => Joined (E x) (a x) (b x) :=
  (mem_pair hE ha hb).or (mem_pair hE hb ha)

private theorem nodup {E : α → List (ℕ × ℕ)} (hE : PolyRaw E) : Test fun x => (E x).Nodup := by
  have hz := hE.comp .zipIdx
  have hp : PolyRaw fun y : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => y.1.2 := PolyRaw.fst.comp .snd
  have hq : PolyRaw fun y : (α × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => y.2 := .snd
  refine (all (r := fun x p => ∀ q ∈ (E x).zipIdx, ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) ∨ p.2 = q.2)
    hz (all (PolyRaw.fst.comp hz)
      (((eq ((hp.comp .fst).comp .fst) ((hq.comp .fst).comp .fst)).and
        (eq ((hp.comp .fst).comp .snd) ((hq.comp .fst).comp .snd))).not.or
          (eq (hp.comp .snd) (hq.comp .snd))))).congr fun x => ?_
  simp only [← Prod.ext_iff, List.mem_zipIdx_iff_getElem?]
  refine ⟨fun h => List.nodup_iff_injective_getElem.mpr fun i j he => ?_, fun h p hp q hq => ?_⟩
  · exact Fin.ext ((h (_, i) (List.getElem?_eq_getElem i.isLt) (_, j)
      (List.getElem?_eq_getElem j.isLt)).resolve_left (not_not_intro he))
  · refine Classical.or_iff_not_imp_left.mpr fun he => ?_
    rw [not_not] at he
    exact (h.getElem?_inj (List.getElem?_eq_some_iff.mp hp).1).mp (by rw [hp, hq, he])

end Test

/-! ### The reduction in polynomial time -/

-- `E` lists the edges of a simple graph on the vertices `0, …, n - 1`.
private def Simple (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private theorem Test.simple {α : Type} [BitstringEncoding α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    (hn : PolyRaw n) (hE : PolyRaw E) : Test fun x => Simple (n x) (E x) := by
  have h₁ : PolyRaw fun y : α × (ℕ × ℕ) => y.2.1 := PolyRaw.snd.comp .fst
  have h₂ : PolyRaw fun y : α × (ℕ × ℕ) => y.2.2 := PolyRaw.snd.comp .snd
  have hn' : PolyRaw fun y : α × (ℕ × ℕ) => n y.1 := PolyRaw.fst.comp hn
  exact (Test.nodup hE).and (Test.all hE ((Test.lt h₁ hn').and ((Test.lt h₂ hn').and
    ((Test.eq h₁ h₂).not.and (Test.mem_pair (PolyRaw.fst.comp hE) h₂ h₁).not))))

private theorem test_source : Test PartitionIntoCliquesK4Free.WellFormed := by
  let I := PartitionIntoCliquesInstance
  have hn : PolyRaw fun i : I => i.1 := .fst
  have hE : PolyRaw fun i : I => i.2.1 := PolyRaw.snd.comp .fst
  have hk : PolyRaw fun i : I => i.2.2 := PolyRaw.snd.comp .snd
  let J := (I × (ℕ × ℕ)) × (ℕ × ℕ)
  have hE' : PolyRaw fun y : J => y.1.1.2.1 := (PolyRaw.fst.comp .fst).comp hE
  have a : PolyRaw fun y : J => y.1.2.1 := (PolyRaw.fst.comp .snd).comp .fst
  have b : PolyRaw fun y : J => y.1.2.2 := (PolyRaw.fst.comp .snd).comp .snd
  have c : PolyRaw fun y : J => y.2.1 := PolyRaw.snd.comp .fst
  have d : PolyRaw fun y : J => y.2.2 := PolyRaw.snd.comp .snd
  have hcross : Test fun i : I => NoCross i.2.1 :=
    Test.all hE (Test.all (PolyRaw.fst.comp hE) ((Test.joined hE' a c).and
      ((Test.joined hE' a d).and ((Test.joined hE' b c).and (Test.joined hE' b d)))).not)
  exact (((Test.simple hn hE).and ((Test.lt (.const 0) hk).and (Test.le hk hn))).and
    hcross).congr fun ⟨_, _, _⟩ => wellFormed_iff.symm

private theorem raw_support :
    PolyRaw fun i : PartitionIntoCliquesInstance => support i.1 i.2.1 := by
  have hins : PolyRaw fun x : List ℕ × ℕ => x.1.insert x.2 := by
    have hmem : Test fun x : List ℕ × ℕ => x.2 ∈ x.1 :=
      (Test.ex (r := fun x a => a = x.2) .fst (Test.eq .snd (PolyRaw.fst.comp .snd))).congr
        fun x => by simp
    have hite : PolyRaw fun x : List ℕ × ℕ => if x.2 ∈ x.1 then x.1 else x.2 :: x.1 :=
      hmem.ite .fst (.cons .snd .fst)
    exact hite.congr fun x => by by_cases h : x.2 ∈ x.1 <;> simp [h]
  have hstep : PolyRaw fun x : List ℕ × (ℕ × ℕ) => (x.1.insert x.2.1).insert x.2.2 :=
    (((PolyRaw.fst.pair (PolyRaw.snd.comp .fst)).comp hins).pair (PolyRaw.snd.comp .snd)).comp hins
  have hlen : ∀ (s : List ℕ) (a : ℕ),
      (bitEncode (s.insert a)).length ≤ (bitEncode s).length + 2 * (bitEncode a).length + 1 :=
    fun s a => by
      by_cases h : a ∈ s
      · rw [List.insert_of_mem h]
        omega
      · rw [List.insert_of_not_mem h, PolyRaw.encode_cons, List.length_append, length_delimit]
        omega
  have hfold := PolyRaw.foldl hstep Polynomial.X fun s E => by
    dsimp only
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    refine le_trans (b := (bitEncode s).length + (bitEncode E).length) ?_ (by omega)
    induction E generalizing s with
    | nil => simp
    | cons e E ih =>
      have h₁ := ih ((s.insert e.1).insert e.2)
      have h₂ := hlen (s.insert e.1) e.2
      have h₃ := hlen s e.1
      rw [List.foldl_cons]
      simp only [PolyRaw.encode_cons, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
  exact ((PolyRaw.cons .fst (.singleton (PolyRaw.fst.comp .succ))).pair
    (PolyRaw.snd.comp .fst)).comp hfold

private theorem length_support_le (n : ℕ) (E : List (ℕ × ℕ)) :
    (support n E).length ≤ 2 * E.length + 2 := by
  have h : ∀ s : List ℕ, (E.foldl (fun s e => (s.insert e.1).insert e.2) s).length ≤
      2 * E.length + s.length := by
    have hins : ∀ (s : List ℕ) (a : ℕ), (s.insert a).length ≤ s.length + 1 := fun s a => by
      by_cases h : a ∈ s <;> simp [h]
    induction E with
    | nil => simp
    | cons e E ih =>
      intro s
      have h₁ := ih ((s.insert e.1).insert e.2)
      have h₂ := hins (s.insert e.1) e.2
      have h₃ := hins s e.1
      rw [List.foldl_cons, List.length_cons]
      omega
  exact h [n, n + 1]

private theorem raw_padded (K : ℕ) : PolyRaw (padded K) := by
  let I := PartitionIntoCliquesInstance
  have hsub : ∀ {f g : I → ℕ}, PolyRaw f → PolyRaw g → PolyRaw fun i => f i - g i :=
    fun hf hg => (hf.pair hg).comp BinaryNatArith.natSub_raw
  have hmul : ∀ {f g : I → ℕ}, PolyRaw f → PolyRaw g → PolyRaw fun i => f i * g i :=
    fun hf hg => (hf.pair hg).comp BinaryNatArith.natMul_raw
  have hE : PolyRaw fun i : I => i.2.1 := PolyRaw.snd.comp .fst
  have hS := raw_support
  let q : I → ℕ := fun i => blocks i.1 i.2.2 i.2.1
  have hq : PolyRaw q := hsub (hS.comp .length) (hsub .fst (PolyRaw.snd.comp .snd))
  have hM : PolyRaw fun i => K * q i := hmul (.const K) hq
  have hR : PolyRaw fun i => List.range (K * q i) :=
    PolyRaw.range hM (Polynomial.C K * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)) fun i => by
      have h₁ := length_support_le i.1 i.2.1
      have h₂ := PolyRaw.length_le_encode_list i.2.1
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      refine Nat.mul_le_mul_left K ?_
      rw [PolyRaw.encode_prod i, PolyRaw.encode_prod i.2]
      simp only [q, blocks, List.length_append, length_delimit]
      omega
  have hw : PolyRaw fun i => List.replicate (K * q i) 1 :=
    (PolyRaw.listMap (f := fun _ _ => 1) hR (.const 1)).congr fun i => by simp
  have hprod : PolyRaw fun i => List.range (K * q i) ×ˢ List.range (K * q i) :=
    PolyRaw.listFlatMap (f := fun i u => (List.range (K * q i)).map fun v => (u, v)) hR
      (PolyRaw.listMap (f := fun x v => (x.2, v)) (PolyRaw.fst.comp hR)
        ((PolyRaw.fst.comp .snd).pair .snd))
  have hL : PolyRaw fun i => edges (K * q i) (Linked (support i.1 i.2.1) i.2.1) := by
    have hSP : PolyRaw fun y : I × (ℕ × ℕ) => support y.1.1 y.1.2.1 := PolyRaw.fst.comp hS
    have hu : PolyRaw fun y : I × (ℕ × ℕ) => y.2.1 := PolyRaw.snd.comp .fst
    have hv : PolyRaw fun y : I × (ℕ × ℕ) => y.2.2 := PolyRaw.snd.comp .snd
    let Z := ((I × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)
    have hy : PolyRaw fun z : Z => z.1.1 := PolyRaw.fst.comp .fst
    have ha : PolyRaw fun z : Z => z.1.2 := PolyRaw.fst.comp .snd
    have hb : PolyRaw fun z : Z => z.2 := .snd
    have hlink : Test fun y : I × (ℕ × ℕ) =>
        Linked (support y.1.1 y.1.2.1) y.1.2.1 y.2.1 y.2.2 :=
      (Test.le (hSP.comp .length) hv).or (Test.ex (hSP.comp .zipIdx)
        (Test.ex (r := fun (x : (I × (ℕ × ℕ)) × (ℕ × ℕ)) (b : ℕ × ℕ) =>
            x.2.2 = x.1.2.1 ∧ b.2 = x.1.2.2 ∧ Joined x.1.1.2.1 x.2.1 b.1)
          (PolyRaw.fst.comp (hSP.comp .zipIdx))
          ((Test.eq (ha.comp .snd) (hy.comp hu)).and ((Test.eq (hb.comp .snd) (hy.comp hv)).and
            (Test.joined ((hy.comp .fst).comp hE) (ha.comp .fst) (hb.comp .fst))))))
    exact Test.filter (r := fun i p => p.1 < p.2 ∧ Linked (support i.1 i.2.1) i.2.1 p.1 p.2) hprod
      ((Test.lt hu hv).and hlink)
  have hL' : PolyRaw fun i => (edges (K * q i) (Linked (support i.1 i.2.1) i.2.1)).map
      fun p => (p.1, p.2, 1) :=
    PolyRaw.listMap (f := fun _ p => (p.1, p.2, 1)) hL
      ((PolyRaw.snd.comp .fst).pair ((PolyRaw.snd.comp .snd).pair (.const 1)))
  have hJ : PolyRaw fun i => (edges (K * q i) (Linked (support i.1 i.2.1) i.2.1)).length -
      q i * K.choose 2 := hsub (hL.comp .length) (hmul hq (.const (K.choose 2)))
  exact (hM.pair (hw.pair (hL'.pair hJ))).congr fun i => rfl

open Classical in
-- The reduction on decoded instances. A malformed instance, and one with more vertices than its
-- blocks can hold, go to an instance whose cut bound is `0`, which is malformed.
private noncomputable def reduce (K : ℕ) (i : PartitionIntoCliquesInstance) : FixedBoundInstance :=
  if PartitionIntoCliquesK4Free.WellFormed i ∧ (support i.1 i.2.1).length ≤ (padded K i).1 then
    padded K i
  else (0, [], [], 0)

private theorem raw_reduce (K : ℕ) : PolyRaw (reduce K) :=
  (test_source.and (Test.le (raw_support.comp .length) ((raw_padded K).comp .fst))).ite
    (raw_padded K) (.const (0, [], [], 0))

private theorem partitionIntoCliquesK4Free_polyManyOneRed {K : ℕ} (hK : 3 ≤ K) :
    Cslib.Complexity.PolyManyOneRed PartitionIntoCliquesK4Free.partitionIntoCliquesK4FreeDec
      (graphPartitioningUnitWeightsDec K) := by
  have hc : PolyCanonical PartitionIntoCliquesInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        polyCanonical_nat)
  have hd : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
  have hbad : ¬ WellFormed K (0, [], [], 0) := fun h => absurd h.1.2.2.2.2.2 (lt_irrefl 0)
  refine ⟨fun x => bitEncode ((bitDecode (α := PartitionIntoCliquesInstance) x).elim (0, [], [], 0)
    (reduce K)), (PolyRaw.decodeElim hc hd (raw_reduce K) _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [PartitionIntoCliquesK4Free.partitionIntoCliquesK4FreeDec,
    graphPartitioningUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  cases bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [hbad]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq, reduce]
    split_ifs with h
    · exact (and_iff_right h.1).trans ((correct hK h.1).trans (and_iff_right h.2))
    · exact iff_of_false (fun hi => h ⟨hi.1, ((correct hK hi.1).mp hi.2).1⟩) fun hi => hbad hi.1

/-! ### Membership in NP -/

-- The positions `u` and `v` of `t` hold the same label.
private def SameLabel (t : List ℕ) (u v : ℕ) : Prop :=
  ∃ p ∈ t.zipIdx, ∃ q ∈ t.zipIdx, p.2 = u ∧ q.2 = v ∧ p.1 = q.1

open Classical in
-- The check of a list `t` of block labels, one for each vertex, against an instance.
private def Accepts (K : ℕ) (i : FixedBoundInstance) (t : List ℕ) : Prop :=
  WellFormed K i ∧ t.length = i.1 ∧ (∀ b ∈ t, (t.filter fun a => a = b).length ≤ K) ∧
    (i.2.2.1.filter fun e => ¬ SameLabel t e.1 e.2.1).length ≤ i.2.2.2

private theorem accepts_map {K : ℕ} {i : FixedBoundInstance} {c : ℕ → ℕ} (hi : WellFormed K i) :
    Accepts K i ((List.range i.1).map c) ↔ (∀ b, #{v ∈ range i.1 | c v = b} ≤ K) ∧
      (i.2.2.1.filter fun e => c e.1 ≠ c e.2.1).length ≤ i.2.2.2 := by
  have hlen : ((List.range i.1).map c).length = i.1 := by simp
  have hblock : ∀ b, (((List.range i.1).map c).filter fun a => a = b).length =
      #{v ∈ range i.1 | c v = b} := fun b => by
    rw [List.filter_map, List.length_map]
    rfl
  have hget : ∀ {u}, u < i.1 → ((List.range i.1).map c).getD u 0 = c u := fun hu => by
    simp [hu]
  refine (and_iff_right hi).trans ((and_iff_right hlen).trans (and_congr ⟨fun h b => ?_,
    fun h b _ => (hblock b).trans_le (h b)⟩ ?_))
  · rcases ({v ∈ range i.1 | c v = b}).eq_empty_or_nonempty with he | ⟨u, hu⟩
    · simp [he]
    · rw [mem_filter, mem_range] at hu
      exact (hblock b).symm.trans_le
        (h b (List.mem_map.mpr ⟨u, List.mem_range.mpr hu.1, hu.2⟩))
  · rw [List.filter_congr fun e he => ?_]
    have h := hi.1.2.2.2.1 e he
    rw [decide_eq_decide, SameLabel, exists_at (h.1.trans_eq hlen.symm) (h.2.1.trans_eq hlen.symm)
      (P := fun a b => a = b), hget h.1, hget h.2.1]

private theorem test_wellFormed (K : ℕ) : Test (WellFormed K) := by
  let I := FixedBoundInstance
  have hn : PolyRaw fun i : I => i.1 := .fst
  have hw : PolyRaw fun i : I => i.2.1 := PolyRaw.snd.comp .fst
  have hE : PolyRaw fun i : I => i.2.2.1 := (PolyRaw.snd.comp .snd).comp .fst
  have hJ : PolyRaw fun i : I => i.2.2.2 := (PolyRaw.snd.comp .snd).comp .snd
  have hp : PolyRaw fun i : I => i.2.2.1.map fun e => (e.1, e.2.1) :=
    PolyRaw.listMap (f := fun _ e => (e.1, e.2.1)) hE
      ((PolyRaw.snd.comp .fst).pair ((PolyRaw.snd.comp .snd).comp .fst))
  have hw₁ : Test fun i : I => ∀ a ∈ i.2.1, a = 1 := Test.all hw (Test.eq .snd (.const 1))
  have hE₁ : Test fun i : I => ∀ e ∈ i.2.2.1, e.2.2 = 1 :=
    Test.all hE (Test.eq ((PolyRaw.snd.comp .snd).comp .snd) (.const 1))
  refine ((Test.eq (hw.comp .length) hn).and ((Test.simple hn hp).and ((Test.const (0 < K)).and
    ((Test.lt (.const 0) hJ).and (hw₁.and hE₁))))).congr fun i => ?_
  simp only [WellFormed, GraphPartitioning.WellFormed, Simple, List.forall_mem_map]
  constructor
  · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅, h₆, h₇⟩
    exact ⟨⟨h₁, fun a ha => (h₆ a ha).symm ▸ Nat.one_pos, h₂, fun e he => ⟨(h₃ e he).1,
      (h₃ e he).2.1, (h₃ e he).2.2.1, (h₇ e he).symm ▸ Nat.one_pos, (h₃ e he).2.2.2⟩, h₄, h₅⟩,
        h₆, h₇⟩
  · rintro ⟨⟨h₁, -, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩
    exact ⟨h₁, ⟨h₂, fun e he => ⟨(h₃ e he).1, (h₃ e he).2.1, (h₃ e he).2.2.1,
      (h₃ e he).2.2.2.2⟩⟩, h₄, h₅, h₆, h₇⟩

private theorem test_accepts (K : ℕ) :
    Test fun x : FixedBoundInstance × List ℕ => Accepts K x.1 x.2 := by
  let X := FixedBoundInstance × List ℕ
  have ht : PolyRaw fun x : X => x.2 := .snd
  have hE : PolyRaw fun x : X => x.1.2.2.1 := ((PolyRaw.fst.comp .snd).comp .snd).comp .fst
  have hJ : PolyRaw fun x : X => x.1.2.2.2 := ((PolyRaw.fst.comp .snd).comp .snd).comp .snd
  have hblock : PolyRaw fun y : X × ℕ => y.1.2.filter fun a => a = y.2 :=
    Test.filter (r := fun (y : X × ℕ) a => a = y.2) (PolyRaw.fst.comp ht)
      (Test.eq .snd (PolyRaw.fst.comp .snd))
  have hsame : Test fun y : X × (ℕ × ℕ × ℕ) => ¬ SameLabel y.1.2 y.2.1 y.2.2.1 := by
    let Z := ((X × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)
    have hy : PolyRaw fun z : Z => z.1.1.2 := (PolyRaw.fst.comp .fst).comp .snd
    have ha : PolyRaw fun z : Z => z.1.2 := PolyRaw.fst.comp .snd
    have hb : PolyRaw fun z : Z => z.2 := .snd
    have hz := (PolyRaw.fst (α := X) (β := ℕ × ℕ × ℕ)).comp (ht.comp .zipIdx)
    exact (Test.ex hz (Test.ex (r := fun (x : (X × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (b : ℕ × ℕ) =>
      x.2.2 = x.1.2.1 ∧ b.2 = x.1.2.2.1 ∧ x.2.1 = b.1) (PolyRaw.fst.comp hz)
        ((Test.eq (ha.comp .snd) (hy.comp .fst)).and ((Test.eq (hb.comp .snd)
          ((hy.comp .snd).comp .fst)).and (Test.eq (ha.comp .fst) (hb.comp .fst)))))).not
  have hw : Test fun x : X => WellFormed K x.1 := PolyRaw.fst.comp (test_wellFormed K)
  exact hw.and ((Test.eq (ht.comp .length) (PolyRaw.fst.comp .fst)).and
    ((Test.all ht (Test.le (hblock.comp .length) (.const K))).and
      (Test.le ((Test.filter (r := fun (x : X) e => ¬ SameLabel x.2 e.1 e.2.1) hE hsame).comp
        .length) hJ)))

private theorem mem_NP (K : ℕ) : graphPartitioningUnitWeightsDec K ∈ Cslib.Complexity.NP := by
  classical
  have hci : PolyCanonical FixedBoundInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat))
  have hdi : PolyDecodable FixedBoundInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat))
  obtain ⟨C, hC, hCe⟩ := hci
  obtain ⟨D, hD, hDe⟩ := polyCanonical_list polyCanonical_nat
  obtain ⟨F, hF, hFe⟩ := test_accepts K
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (α := FixedBoundInstance)
    (β := List ℕ) (P := fun i => WellFormed K i ∧ GraphPartitioningFeasible (withBound i K))
    (check := fun i t => decide (Accepts K i t))
    (R := fun x w => (F (delimit (C x) ++ D w)).headD false) (fun x => ?_)
    (fun {x w i t} hx hw => ?_) hdi (polyDecodable_list polyDecodable_nat)
    (fun hX hW => polyHead ((polyPack (hX.comp hC) (hW.comp hD)).comp hF))
    (Polynomial.X * (2 * Polynomial.X + 1)) (fun i t h => ?_) fun x i hx ⟨hi, hf⟩ => ?_
  · unfold graphPartitioningUnitWeightsDec
    cases bitDecode (α := FixedBoundInstance) x <;> simp
  · rw [hCe x i hx, hDe w t hw, ← PolyRaw.encode_pair, hFe]
    simp [PolyRaw.encode_bool]
  · have h := of_decide_eq_true h
    have ht : (List.range i.1).map (fun v => t.getD v 0) = t := by
      rw [← h.2.1]
      exact List.ext_getElem (by simp) fun v _ hv => by simp [hv]
    exact ⟨h.1, (feasible_iff h.1).mpr ⟨_, (accepts_map h.1).mp (by rwa [ht])⟩⟩
  · obtain ⟨c, hc, hcut⟩ := (feasible_iff hi).mp hf
    -- the least vertex with the label of `v`
    let d : ℕ → ℕ := fun v => Nat.find (p := fun u => c u = c v) ⟨v, rfl⟩
    have hd : ∀ v, d v ≤ v ∧ c (d v) = c v := fun v =>
      ⟨Nat.find_min' _ rfl, Nat.find_spec (p := fun u => c u = c v) ⟨v, rfl⟩⟩
    have hdc : ∀ u v, d u = d v ↔ c u = c v := fun u v =>
      ⟨fun h => by rw [← (hd u).2, h, (hd v).2], fun h => by simp only [d, h]⟩
    refine ⟨(List.range i.1).map d, decide_eq_true ((accepts_map hi).mpr ⟨fun b => ?_, ?_⟩), ?_⟩
    · rcases ({v ∈ range i.1 | d v = b}).eq_empty_or_nonempty with he | ⟨u, hu⟩
      · simp [he]
      · rw [← (mem_filter.mp hu).2]
        simpa only [hdc] using hc (c u)
    · simpa only [ne_eq, hdc] using hcut
    · have hn : i.1 ≤ x.length := by
        rw [← show i.2.1.length = i.1 from hi.1.1]
        exact decoded_middle_list_length_le hx
      refine (bounded_nat_list_encode_length_le _ i.1 (by simp) fun a ha => ?_).trans ?_
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
        exact (hd v).1.trans_lt (List.mem_range.mp hv)
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact Nat.mul_le_mul hn (by omega)

/-- **GRAPH PARTITIONING with unit weights is NP-complete for every fixed `K ≥ 3`.** Source:
Garey and Johnson (1979), [ND14], comment; Hyafil and Rivest (1973). -/
public theorem graphPartitioningUnitWeightsFixedK_npComplete (K : ℕ) (hK : 3 ≤ K) :
    graphPartitioningUnitWeightsDec K ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L (graphPartitioningUnitWeightsDec K) :=
  ⟨mem_NP K, fun L hL => ((cook_levin_SAT_np_complete.2 L hL).trans
    PartitionIntoCliquesK4Free.satDec_polyManyOneRed_partitionIntoCliquesK4Free).trans
      (partitionIntoCliquesK4Free_polyManyOneRed hK)⟩

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK
