/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to SIMPLE MAX CUT on co-bipartite graphs

The reduction starts from CLIQUE and is derived here. It has two steps.

* **Negative weights from a second clique** (`gadget`). Let `A` be a list of `m` pairs of vertices
  of a clique on `0, ..., c - 1`. Add a second clique on `2 * (m + 1)` new vertices, and join the
  `t`-th of them to both ends of the `t`-th pair of `A`. A cut contains at most two edges of the
  triangle on a pair and its new vertex, and two if the new vertex is opposite to an end of the
  pair. So the two new edges contribute at most `2`, or `1` when the cut separates the pair. The
  other `m + 2` new vertices can balance the second clique, which then contributes its maximum
  `(m + 1) ^ 2`. Hence the maximum cut is `2 * m + (m + 1) ^ 2` plus the maximum, over the cuts of
  the first clique, of the number of its separated pairs minus the number of separated entries
  of `A`.
* **Cliques as such a difference** (`charges`). Let the first clique consist of the `n` vertices of
  the input graph and an anchor `n`. For a cut, let `S` be the set of input vertices separated from
  the anchor. List in `A` each edge `(u, v)` of the input graph, which cancels its contribution to
  the first clique, and the pairs `(u, n)` and `(v, n)` for each pair `(u, v)` of nonadjacent
  vertices. The difference is then the size of `S` minus twice the number of nonadjacent pairs in
  `S`. Deleting one end of each such pair from `S` leaves a clique, so the maximum of the
  difference is the clique number of the input graph.

The list `A` has at most two entries for each pair of input vertices, so the graph has polynomially
many vertices. References for the underlying NP-hardness result are in
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

private abbrev Edge := ℕ × ℕ

/-! ### Cuts as two-valued functions -/

-- The number of listed pairs that the cut `a` separates.
private def score (a : ℕ → Bool) (es : List Edge) : ℕ := es.countP fun e => a e.1 != a e.2

private theorem score_append (a : ℕ → Bool) (es fs : List Edge) :
    score a (es ++ fs) = score a es + score a fs := List.countP_append

private theorem score_congr {a b : ℕ → Bool} {c : ℕ} (hab : ∀ v < c, a v = b v) {es : List Edge}
    (h : ∀ e ∈ es, e.1 < c ∧ e.2 < c) : score a es = score b es :=
  List.countP_congr fun e he => by rw [hab _ (h e he).1, hab _ (h e he).2]

private theorem feasible_iff {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    MaxCutFeasible i ↔ ∃ a : ℕ → Bool, i.2.2 ≤ score a i.2.1 := by
  constructor
  · rintro ⟨S, -, cut, hsub, hlen, hc⟩
    refine ⟨fun v => decide (v ∈ S), hlen.trans ?_⟩
    have h : score (fun v => decide (v ∈ S)) cut = cut.length :=
      List.countP_eq_length.mpr fun e he => by rcases hc e he with h | h <;> simp [h.1, h.2]
    exact h ▸ hsub.countP_le
  · rintro ⟨a, h⟩
    refine ⟨(Finset.range i.1).filter fun v => a v, by simp +contextual,
      i.2.1.filter fun e => a e.1 != a e.2, List.filter_sublist,
      by rwa [← List.countP_eq_length_filter], fun e he => ?_⟩
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -⟩ := hw.2 e he
    cases h₁ : a e.1 <;> cases h₂ : a e.2 <;> simp_all

/-! ### Cuts of a clique -/

-- All pairs `u < v < n`.
private def below (n : ℕ) : List Edge :=
  (List.range n).flatMap fun v => (List.range v).map (·, v)

private theorem below_succ (n : ℕ) : below (n + 1) = below n ++ (List.range n).map (·, n) := by
  simp [below, List.range_succ]

private theorem mem_below {n : ℕ} {e : Edge} : e ∈ below n ↔ e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨u, v⟩ := e
  simp [below]
  omega

private theorem below_nodup (n : ℕ) : (below n).Nodup := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below_succ]
    refine List.nodup_append.mpr
      ⟨ih, List.nodup_range.map fun _ _ h => congrArg Prod.fst h, ?_⟩
    rintro e he _ hf rfl
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hf
    exact lt_irrefl _ (mem_below.mp he).2

-- A cut of a clique separates each vertex of one side from each vertex of the other side.
private theorem score_below (a : ℕ → Bool) (n : ℕ) :
    score a (below n) = (List.range n).countP a * (List.range n).countP fun v => !a v := by
  induction n with
  | zero => simp [below, score]
  | succ n ih =>
    rw [below_succ, score_append, ih, List.range_succ, List.countP_append, List.countP_append]
    cases h : a n <;>
      simp [score, List.countP_map, Function.comp_def, h, Nat.succ_mul, Nat.mul_succ]

/-! ### Negative weights from a second clique -/

-- Vertex `c + s + t` is joined to both ends of the `t`-th pair of `A`.
private def links (c s : ℕ) (A : List Edge) : List Edge :=
  (A.zipIdx s).flatMap fun p => [(p.1.1, c + p.2), (p.1.2, c + p.2)]

private theorem links_cons (c s : ℕ) (e : Edge) (A : List Edge) :
    links c s (e :: A) = (e.1, c + s) :: (e.2, c + s) :: links c (s + 1) A := by
  simp [links, List.zipIdx_cons]

private theorem links_spec {c : ℕ} {A : List Edge} (hA : ∀ e ∈ A, e.1 < e.2 ∧ e.2 < c) (s : ℕ) :
    (links c s A).Nodup ∧
      ∀ e ∈ links c s A, e.1 < c ∧ c + s ≤ e.2 ∧ e.2 < c + s + A.length := by
  induction A generalizing s with
  | nil => simp [links]
  | cons f A ih =>
    obtain ⟨hn, hm⟩ := ih (fun e he => hA e (List.mem_cons_of_mem _ he)) (s + 1)
    have hf := hA f List.mem_cons_self
    have out (u : ℕ) : (u, c + s) ∉ links c (s + 1) A := fun h => by
      have := (hm _ h).2.1
      dsimp only at this
      omega
    rw [links_cons]
    refine ⟨by simp [hn, out, hf.1.ne], fun e he => ?_⟩
    simp only [List.mem_cons, List.length_cons] at he ⊢
    rcases he with rfl | rfl | he
    · dsimp only; omega
    · dsimp only; omega
    · have := hm e he; omega

private theorem links_score_le (a : ℕ → Bool) (c s : ℕ) (A : List Edge) :
    score a (links c s A) + score a A ≤ 2 * A.length := by
  induction A generalizing s with
  | nil => simp [links, score]
  | cons e A ih =>
    have h := ih (s + 1)
    rw [links_cons]
    simp only [score, List.countP_cons, List.length_cons] at h ⊢
    cases a e.1 <;> cases a e.2 <;> cases a (c + s) <;> simp <;> omega

private theorem links_score_eq {a : ℕ → Bool} {c s : ℕ} {A : List Edge}
    (h : ∀ t (ht : t < A.length), a (c + (s + t)) = !a A[t].1) :
    score a (links c s A) + score a A = 2 * A.length := by
  induction A generalizing s with
  | nil => simp [links, score]
  | cons e A ih =>
    have h₀ : a (c + s) = !a e.1 := h 0 (by simp)
    have h' := ih (s := s + 1) fun t ht => by
      have := h (t + 1) (by simpa using ht)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    rw [links_cons]
    simp only [score, List.countP_cons, List.length_cons] at h' ⊢
    rw [h₀]
    cases a e.1 <;> cases a e.2 <;> simp <;> omega

-- The vertices below `c` and the `2 * (A.length + 1)` vertices from `c` on form two cliques.
private def gadget (c : ℕ) (A : List Edge) (k : ℕ) : MaxCutInstance :=
  (c + 2 * (A.length + 1),
    below c ++ links c 0 A ++ (below (2 * (A.length + 1))).map fun e => (c + e.1, c + e.2),
    k + 2 * A.length + (A.length + 1) * (A.length + 1))

private theorem gadget_wellFormed {c : ℕ} {A : List Edge} (hA : ∀ e ∈ A, e.1 < e.2 ∧ e.2 < c)
    (k : ℕ) : WellFormed (gadget c A k) := by
  obtain ⟨hn, hl⟩ := links_spec hA 0
  have hs : ∀ e ∈ (below (2 * (A.length + 1))).map fun e => (c + e.1, c + e.2),
      c ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < c + 2 * (A.length + 1) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have := mem_below.mp hf
    dsimp only
    omega
  have hb : ∀ e ∈ (gadget c A k).2.1, e.1 < e.2 ∧ e.2 < c + 2 * (A.length + 1) := by
    intro e he
    simp only [gadget, List.mem_append] at he
    rcases he with (he | he) | he
    · have := mem_below.mp he; omega
    · have := hl e he; omega
    · exact (hs e he).2
  refine ⟨⟨?_, fun e he => ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨below_nodup c, hn, ?_⟩,
      (below_nodup _).map fun e f h => ?_, ?_⟩
    · rintro e he _ hf rfl
      have := mem_below.mp he
      have := hl e hf
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · rintro e he _ hf rfl
      have := hs e hf
      rcases List.mem_append.mp he with he | he
      · have := mem_below.mp he; omega
      · have := hl e he; omega
  · have h := hb e he
    exact ⟨h.1.trans h.2, h.2, h.1.ne, fun hr => h.1.not_gt (hb _ hr).1⟩
  · -- Two vertices on the same side are adjacent.
    have side {u v : ℕ} (huv : u < v) (hv : v < c + 2 * (A.length + 1)) (h : u < c ↔ v < c) :
        (u, v) ∈ (gadget c A k).2.1 := by
      by_cases hc : v < c
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_below.mpr ⟨huv, hc⟩))
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨(u - c, v - c), mem_below.mpr ?_, ?_⟩)
        · dsimp only; omega
        · simp only [Prod.mk.injEq]; omega
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < c then (0 : Fin 2) else 1) ?_⟩
    intro u v h huv
    have hs : u.val < c ↔ v.val < c := by
      by_cases hu : u.val < c <;> by_cases hv : v.val < c <;> simp [hu, hv] at huv ⊢
    refine h.2 ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.1, ?_⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.1) with hlt | hlt
    · exact Or.inl (side hlt v.isLt hs)
    · exact Or.inr (side hlt u.isLt hs.symm)
  · change 0 < k + 2 * A.length + (A.length + 1) * (A.length + 1)
    positivity

-- Up to the constant in the threshold, the second clique subtracts the separated entries of `A`.
private theorem gadget_cut {c : ℕ} {A : List Edge} (hA : ∀ e ∈ A, e.1 < e.2 ∧ e.2 < c) (k : ℕ) :
    (∃ a, (gadget c A k).2.2 ≤ score a (gadget c A k).2.1) ↔
      ∃ a, k + score a A ≤ score a (below c) := by
  have split (a : ℕ → Bool) : score a (gadget c A k).2.1 =
      score a (below c) + score a (links c 0 A) +
        (List.range (2 * (A.length + 1))).countP (fun v => a (c + v)) *
          (List.range (2 * (A.length + 1))).countP fun v => !a (c + v) := by
    simp only [gadget, score_append, ← score_below fun v => a (c + v)]
    simp [score, List.countP_map, Function.comp_def]
  have total (p : ℕ → Bool) (l : List ℕ) : l.countP p + l.countP (fun v => !p v) = l.length := by
    rw [List.length_eq_countP_add_countP p]
    simp
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    have hl := links_score_le a c 0 A
    have ht := total (fun v => a (c + v)) (List.range (2 * (A.length + 1)))
    rw [split] at h
    simp only [gadget, List.length_range] at h ht
    generalize (List.range (2 * (A.length + 1))).countP (fun v => a (c + v)) = x at h ht
    generalize (List.range (2 * (A.length + 1))).countP (fun v => !a (c + v)) = y at h ht
    have : x * y ≤ (A.length + 1) * (A.length + 1) := by
      nlinarith [sq_nonneg ((x : ℤ) - y)]
    omega
  · rintro ⟨a, h⟩
    let b (t : ℕ) : Bool := !a (A.getD t (0, 0)).1
    let a' (v : ℕ) : Bool := if v < c then a v else if v < c + (A.length + 1) then b (v - c)
      else !b (v - (c + (A.length + 1)))
    have old : ∀ v < c, a' v = a v := fun v hv => by simp [a', hv]
    have low : ∀ t < A.length + 1, a' (c + t) = b t := fun t ht => by simp [a', ht]
    have high (t : ℕ) : a' (c + (A.length + 1 + t)) = !b t := by
      simp only [a', show ¬c + (A.length + 1 + t) < c by omega,
        show ¬c + (A.length + 1 + t) < c + (A.length + 1) by omega,
        show c + (A.length + 1 + t) - (c + (A.length + 1)) = t by omega, ↓reduceIte]
    have hD : score a' (below c) = score a (below c) := score_congr old fun e he => by
      have := mem_below.mp he
      omega
    have hA' : score a' A = score a A := score_congr old fun e he => by
      have := hA e he
      omega
    have hl : score a' (links c 0 A) + score a' A = 2 * A.length := links_score_eq fun t ht => by
      have := hA _ (List.getElem_mem ht)
      rw [Nat.zero_add, low t (by omega), old _ (by omega)]
      simp [b, ht]
    have half : (List.range (2 * (A.length + 1))).countP (fun v => a' (c + v)) = A.length + 1 := by
      rw [two_mul, List.range_add, List.countP_append, List.countP_map]
      refine Eq.trans ?_ ((total b (List.range (A.length + 1))).trans List.length_range)
      congr 1
      · exact List.countP_congr fun t ht => by rw [low t (List.mem_range.mp ht)]
      · exact List.countP_congr fun t _ => by rw [Function.comp_apply, high]
    have ht := total (fun v => a' (c + v)) (List.range (2 * (A.length + 1)))
    rw [half, List.length_range] at ht
    refine ⟨a', ?_⟩
    rw [split, half, show (List.range (2 * (A.length + 1))).countP (fun v => !a' (c + v)) =
      A.length + 1 by omega]
    simp only [gadget]
    omega

/-! ### Cliques as a difference -/

-- The charged pairs for a graph with edges `P` and nonadjacent pairs `Q`, with anchor `n`.
private def charges (n : ℕ) (P Q : List Edge) : List Edge :=
  P ++ Q.flatMap fun e => [(e.1, n), (e.2, n)]

-- Both ends of the pair are separated from the anchor.
private def inside (a : ℕ → Bool) (n : ℕ) (e : Edge) : Bool := (a e.1 != a n) && (a e.2 != a n)

private theorem score_charges (a : ℕ → Bool) (n : ℕ) (P Q : List Edge) :
    score a (charges n P Q) = score a (P ++ Q) + 2 * Q.countP (inside a n) := by
  rw [charges, score_append, score_append, Nat.add_assoc]
  congr 1
  induction Q with
  | nil => simp [score]
  | cons e Q ih =>
    simp only [score] at ih
    simp only [List.flatMap_cons, score, List.countP_append, ih, List.countP_cons, inside,
      List.countP_nil]
    rcases Bool.eq_false_or_eq_true (a e.1) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (a e.2) with h₂ | h₂ <;>
      rcases Bool.eq_false_or_eq_true (a n) with h₃ | h₃ <;> simp [h₁, h₂, h₃] <;> omega

private theorem clique_iff {n k : ℕ} {P Q : List Edge} (h : (below n).Perm (P ++ Q)) :
    (∃ a, k + score a (charges n P Q) ≤ score a (below (n + 1))) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ P := by
  have key (a : ℕ → Bool) : k + score a (charges n P Q) ≤ score a (below (n + 1)) ↔
      k + 2 * Q.countP (inside a n) ≤ ((Finset.range n).filter fun v => a v != a n).card := by
    have hc : ((Finset.range n).filter fun v => a v != a n).card =
        score a ((List.range n).map (·, n)) := by
      rw [score, List.countP_map, List.countP_eq_length_filter]
      rfl
    rw [below_succ, score_append, score_charges, hc,
      show score a (below n) = score a (P ++ Q) from h.countP_eq _]
    omega
  have mem {e : Edge} : e ∈ P ++ Q ↔ e.1 < e.2 ∧ e.2 < n := h.mem_iff.symm.trans mem_below
  simp only [key]
  constructor
  · rintro ⟨a, ha⟩
    let T := (Finset.range n).filter fun v => a v != a n
    let R := ((Q.filter (inside a n)).map Prod.fst).toFinset
    have hR : R.card ≤ Q.countP (inside a n) := by
      simpa [R, List.countP_eq_length_filter] using
        List.toFinset_card_le ((Q.filter (inside a n)).map Prod.fst)
    have hTR := Finset.le_card_sdiff R T
    change _ ≤ T.card at ha
    obtain ⟨S, hS, hk⟩ := Finset.exists_subset_card_eq (show k ≤ (T \ R).card by omega)
    have hS' {v : ℕ} (hv : v ∈ S) : (v < n ∧ (a v != a n) = true) ∧ v ∉ R := by
      simpa [T] using hS hv
    refine ⟨S, fun v hv => (hS' hv).1.1, hk, fun u hu v hv huv => ?_⟩
    refine (List.mem_append.mp (mem.mpr ⟨huv, (hS' hv).1.1⟩)).resolve_right fun hQ => ?_
    refine (hS' hu).2 (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(u, v), List.mem_filter.mpr ⟨hQ, ?_⟩, rfl⟩))
    exact Bool.and_eq_true_iff.mpr ⟨(hS' hu).1.2, (hS' hv).1.2⟩
  · rintro ⟨S, hS, hk, hP⟩
    have hn : n ∉ S := fun hn => lt_irrefl n (hS n hn)
    have hd := List.disjoint_of_nodup_append (h.nodup_iff.mp (below_nodup n))
    refine ⟨fun v => decide (v ∈ S), ?_⟩
    have h₀ : Q.countP (inside (fun v => decide (v ∈ S)) n) = 0 := by
      refine List.countP_eq_zero.mpr fun e he hi => ?_
      have hi : e.1 ∈ S ∧ e.2 ∈ S := by simpa [inside, hn] using hi
      exact hd (hP _ hi.1 _ hi.2 (mem.mp (List.mem_append_right _ he)).1) he
    have h₁ : ((Finset.range n).filter fun v => decide (v ∈ S) != decide (n ∈ S)) = S := by
      ext v
      simpa [hn] using hS v
    rw [h₀, h₁, hk]
    omega

/-! ### Correctness on encoded graphs -/

-- The edges and the nonadjacent pairs of the input graph together are all pairs of its vertices.
private theorem below_perm {n : ℕ} {bs : List Bool} (hl : bs.length = (pairs n).length) :
    (below n).Perm (edgesOfBits n bs ++ edgesOfBits n (bs.map not)) := by
  have hl' : (bs.map not).length = (pairs n).length := by simpa using hl
  have nodup (w : List Bool) : (edgesOfBits n w).Nodup :=
    (pairs_nodup n).sublist (edges_sublist n w)
  have flip {u v : ℕ} (h : u < v ∧ v < n) :
      (u, v) ∈ edgesOfBits n (bs.map not) ↔ (u, v) ∉ edgesOfBits n bs := by
    rw [mem_edges hl' h.1 h.2, mem_edges hl h.1 h.2,
      adjBits_map_not hl h.1.ne (h.1.trans h.2) h.2]
    simp
  refine (List.perm_ext_iff_of_nodup (below_nodup n)
    (List.nodup_append.mpr ⟨nodup _, nodup _, ?_⟩)).mpr fun e => ?_
  · rintro e he _ hf rfl
    exact (flip (edge_increasing he)).mp hf he
  · rw [mem_below, List.mem_append]
    constructor
    · intro h
      rw [flip h]
      exact em _
    · rintro (h | h) <;> exact edge_increasing h

private theorem target_correct {k n : ℕ} {bs : List Bool} (hl : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) = simpleMaxCutCoBipartiteDec (bitEncode
      (gadget (n + 1) (charges n (edgesOfBits n bs) (edgesOfBits n (bs.map not))) k)) := by
  classical
  have hA : ∀ e ∈ charges n (edgesOfBits n bs) (edgesOfBits n (bs.map not)),
      e.1 < e.2 ∧ e.2 < n + 1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · have := edge_increasing he
      omega
    · obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp he
      have := edge_increasing hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> dsimp only <;> omega
  have hw := gadget_wellFormed hA k
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hl, exists_natClique_iff,
    simpleMaxCutCoBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right hw,
    SimpleMaxCutCoBipartiteFeasible, feasible_iff hw.1, gadget_cut hA, clique_iff (below_perm hl)]
  refine exists_congr fun S => and_congr_right fun hS => and_congr_right fun _ => ?_
  exact forall₄_congr fun u _ v hv => forall_congr' fun h => (mem_edges hl h (hS v hv)).symm

/-! ### Polynomial time -/

section PolynomialTime

open PolyRaw (fst snd snd_fst snd_snd pair const singleton cons append natAdd natMul)

variable {α : Type} [BitstringEncoding α]

private theorem polyMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => min (f a) (g a) :=
  (PolyRaw.ite ((pair hf hg).comp PolyRaw.natLt) hf hg).congr fun a => by
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem polyBelow {g : α → ℕ} (hg : PolyRaw g) (r : Polynomial ℕ)
    (hr : ∀ a, g a ≤ r.eval (bitEncode a).length) : PolyRaw fun a => below (g a) := by
  -- Cutting off the inner range at the outer bound keeps it short on every input.
  have hi : PolyRaw fun p : α × ℕ => (List.range (min p.2 (g p.1))).map (·, p.2) := by
    refine PolyRaw.listMap (f := fun p u => (u, p.2))
      (PolyRaw.range (polyMin snd (fst.comp hg)) r fun p => ?_) (pair snd (fst.comp snd))
    refine ((min_le_right _ _).trans (hr p.1)).trans (TM2Composition.eval_mono r ?_)
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  refine (PolyRaw.listFlatMap (f := fun a v => (List.range (min v (g a))).map (·, v))
    (PolyRaw.range hg r hr) hi).congr fun a => ?_
  exact List.flatMap_congr fun v hv => by rw [min_eq_left (List.mem_range.mp hv).le]

private theorem polyGadget {c k : α → ℕ} {A : α → List Edge} (hc : PolyRaw c) (r : Polynomial ℕ)
    (hr : ∀ a, c a ≤ r.eval (bitEncode a).length) (hA : PolyRaw A) (hk : PolyRaw k) :
    PolyRaw fun a => gadget (c a) (A a) (k a) := by
  have hl : PolyRaw fun a => (A a).length := hA.comp PolyRaw.length
  have hm : PolyRaw fun a => (A a).length + 1 := hl.comp PolyRaw.succ
  have hv : PolyRaw fun a => 2 * ((A a).length + 1) := natMul (const 2) hm
  have he : PolyRaw fun p : α × Edge × ℕ => p.2.1 := snd_fst
  have hu : PolyRaw fun p : α × Edge × ℕ => p.2.1.1 := he.comp fst
  have hu' : PolyRaw fun p : α × Edge × ℕ => p.2.1.2 := he.comp snd
  have hw : PolyRaw fun p : α × Edge × ℕ => c p.1 + p.2.2 := natAdd (fst.comp hc) snd_snd
  have links : PolyRaw fun a => links (c a) 0 (A a) :=
    PolyRaw.listFlatMapIdx
      (f := fun a (p : Edge × ℕ) => [(p.1.1, c a + p.2), (p.1.2, c a + p.2)]) hA
      (cons (pair hu hw) (singleton (pair hu' hw)))
  obtain ⟨F, hF, hFA⟩ := hA
  obtain ⟨q, hq⟩ := hF.length_bound
  have second : PolyRaw fun a =>
      (below (2 * ((A a).length + 1))).map fun e => (c a + e.1, c a + e.2) := by
    refine PolyRaw.listMap (f := fun a e => (c a + e.1, c a + e.2))
      (polyBelow hv (Polynomial.C 2 * (q + 1)) fun a => ?_)
      (pair (natAdd (fst.comp hc) snd_fst) (natAdd (fst.comp hc) snd_snd))
    have h₁ := PolyRaw.length_le_encode_list (A a)
    have h₂ := hq (bitEncode a)
    rw [hFA] at h₂
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
    omega
  exact pair (natAdd hc hv) (pair (append (append (polyBelow hc r hr) links) second)
    (natAdd (natAdd hk (natMul (const 2) hl)) (natMul hm hm)))

-- The encoded graph, then its vertex count, edges and clique size, then the same data for its
-- complement. The encoding of a graph is longer than its vertex count, so the minimum below is the
-- vertex count. On all other inputs it keeps the lists short.
private abbrev Input := List Bool × (ℕ × List Edge × ℕ × ℕ) × (ℕ × List Edge × ℕ × ℕ)

private def program (z : Input) : MaxCutInstance :=
  gadget (min z.1.length z.2.1.1 + 1) (charges z.2.1.1 z.2.1.2.1 z.2.2.2.1) z.2.1.2.2.1

private theorem polyProgram : PolyRaw program := by
  have h₁ : PolyRaw fun z : Input => z.2.1 := snd_fst
  have h₂ : PolyRaw fun z : Input => z.2.2 := snd_snd
  have hn : PolyRaw fun z : Input => z.2.1.1 := h₁.comp fst
  have hn' : PolyRaw fun p : Input × Edge => p.1.2.1.1 := fst.comp hn
  refine polyGadget ((polyMin (fst.comp PolyRaw.length) hn).comp PolyRaw.succ) (Polynomial.X + 1)
    (fun z => ?_) (append (h₁.comp snd_fst) (PolyRaw.listFlatMap
      (f := fun (z : Input) (e : Edge) => [(e.1, z.2.1.1), (e.2, z.2.1.1)]) (h₂.comp snd_fst)
      (cons (pair snd_fst hn') (singleton (pair snd_snd hn')))))
    (h₁.comp (snd_snd.comp fst))
  have h := PolyRaw.length_le_encode_list z.1
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega

end PolynomialTime

/-- **SAT reduces to SIMPLE MAX CUT on co-bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender and Jansen (2000); ISGCI (gc_486). -/
public theorem satDec_polyManyOneRed_simpleMaxCutCoBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutCoBipartiteDec := by
  obtain ⟨F, hF, hFz⟩ := polyProgram
  let source (x : List Bool) :=
    delimit (bitEncode x) ++ (delimit (cliqueToDensest x) ++ cliqueToDensest (flipKG x))
  have hs : IsPolyTime source := FrameLoop.polyPack
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    (FrameLoop.polyPack isPolyTime_cliqueToDensest
      (isPolyTime_flipKG.comp isPolyTime_cliqueToDensest))
  refine ⟨fun y => F (source (reduceClique y)), (isPolyTime_reduceClique.comp hs).comp hF,
    fun y => ?_⟩
  obtain ⟨k, n, bs, he, hl⟩ : ∃ k n bs, reduceClique y = encodeKG k n bs ∧
      bs.length = (pairs n).length := by
    unfold reduceClique
    cases Cslib.CookLevin.decodeCNF y with
    | none => exact ⟨1, 0, [], rfl, rfl⟩
    | some φ => exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩
  have hx : source (encodeKG k n bs) = bitEncode (encodeKG k n bs,
      (n, edgesOfBits n bs, k, k.choose 2), (n, edgesOfBits n (bs.map not), k, k.choose 2)) := by
    simp only [source, cliqueToDensest, flipKG, decodeKG_encodeKG, List.length_map, hl, ↓reduceIte]
    rfl
  have hn : n ≤ (encodeKG k n bs).length := by
    simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons]
    omega
  change _ = simpleMaxCutCoBipartiteDec (F (source (reduceClique y)))
  rw [satDec_eq_cliqueDec_reduceClique, he, target_correct hl, hx, hFz, program,
    min_eq_right hn]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
