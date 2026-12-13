/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
public import Mathlib.Combinatorics.SimpleGraph.Metric
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import MathlibExt.Analysis.Series.TanneryFiniteSums
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distances between connected pairs below the phase transition

An oriented simple path between two fixed, distinct labels is determined by its
ordered internal vertices. For a bounded set of lengths, counting the witnesses
instead of taking their union introduces a second-order error: two different
paths with the same endpoints on $v$ internal labels require at least $v+2$ edges.
Group the pairs by their internal labels and apply finite inclusion–exclusion.
Subtracting successive bounds gives the leading term for the *shortest* distance.

Let $G(N,p_N)$ contain all unordered edges independently, each with probability $p_N$. When
$Np_N\to c<1$, a geometric majorant controls all positive distance shells, even after weighting by
their lengths. Their sum gives the two-point connection probability, and dividing by it gives a
geometric conditional distance law when $c>0$. Relabeling vertices relates this same sum to the
expected root-component size, without assuming uniform integrability of the component-size
distribution.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §2.1, proof of
Theorem 2.2, p. 28 (path first moment); §24.2, discussion of (24.3), p. 557
(enumeration of internal labels only, in a weighted problem); §18.1, (18.2), p. 393
(susceptibility). The overlap bound, conditional law and subcritical limit below
are derived here for the unweighted graph.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Combinatorics.SubcriticalPairDistance
variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n

private abbrev Ω (n : ℕ) := Pair n → Bool

private abbrev G (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private def seqs {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ) :=
    (univ : Finset (Fin k ↪ U)).image fun f ↦ List.ofFn (fun i ↦ (f i).val)

private lemma seq_card {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ) :
    (seqs U k).card = U.card.descFactorial k := by
  rw [seqs, card_image_of_injective]
  · simp [Fintype.card_embedding_eq]
  · intro f g h
    apply DFunLike.ext
    intro i
    exact Subtype.ext (congrFun (List.ofFn_injective h) i)

private lemma seq_mem {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ} {l : List α} :
    l ∈ seqs U k ↔ l.Nodup ∧ l.length = k ∧ l.toFinset ⊆ U := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := mem_image.mp h
    refine ⟨List.nodup_ofFn_ofInjective (Subtype.val_injective.comp f.injective), by simp, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    exact (f i).2
  · rintro ⟨nd, rfl, sub⟩
    let f : Fin l.length ↪ U := ⟨fun i ↦ ⟨l.get i, sub (List.mem_toFinset.mpr (l.get_mem i))⟩,
        fun i j h ↦ (List.nodup_iff_injective_get.mp nd) (congrArg Subtype.val h)⟩
    exact mem_image.mpr ⟨f, mem_univ _, List.ofFn_get l⟩

private def avail (u v : V n) := (univ.erase u).erase v

private lemma avail_card {u v : V n} (ne : u ≠ v) : (avail u v).card = n - 2 := by
  rw [avail, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩),
    card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, Nat.sub_sub]

private def Valid (u v : V n) (l : List (V n)) := (u :: (l ++ [v])).Nodup

private lemma valid_iff {u v : V n} {l : List (V n)} :
    Valid u v l ↔ u ≠ v ∧ l.Nodup ∧ l.toFinset ⊆ avail u v := by
  simp only [Valid, List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append]
  constructor
  · rintro ⟨⟨nu, ne⟩, nd, dis⟩
    refine ⟨ne, nd, ?_⟩
    intro x hx
    have h := List.mem_toFinset.mp hx
    have xv : x ≠ v := fun e ↦ dis.2 x h v rfl e
    exact mem_erase.mpr ⟨xv, mem_erase.mpr ⟨fun e ↦ nu (e ▸ h), mem_univ _⟩⟩
  · rintro ⟨ne, nd, sub⟩
    refine ⟨⟨fun hu ↦ ?_, ne⟩, nd, ?_⟩
    · exact (mem_erase.mp (mem_erase.mp (sub (List.mem_toFinset.mpr hu))).2).1 rfl
    · refine ⟨by simp, ?_⟩
      intro x hx y hy e
      have xv := (mem_erase.mp (sub (List.mem_toFinset.mpr hx))).1
      exact xv (e.trans hy)

private def edge (x y : V n) (h : x ≠ y) : Pair n := ⟨{x, y}, card_pair h⟩

private def link (x y : V n) : Finset (Pair n) := if h : x = y then ∅ else {edge x y h}

private def bonds (x y : V n) : List (V n) → Finset (Pair n)
  | [] =>
    link x y
  | z :: l =>
    link x z ∪ bonds z y l

private lemma used {x y : V n} {l : List (V n)} {e : Pair n} (h : e ∈ bonds x y l) :
    ∀ i ∈ e.val, i ∈ x :: (l ++ [y]) := by
  induction l generalizing x with
  | nil =>
    change e ∈ link x y at h
    unfold link at h
    split_ifs at h with eq
    · simp at h
    · have eq := mem_singleton.mp h
      subst e
      simp [edge]
  | cons z l ih =>
    rcases mem_union.mp h with leg | rest
    · unfold link at leg
      split_ifs at leg with ne
      · simp at leg
      · have eq := mem_singleton.mp leg
        subst e
        simp [edge]
    · exact fun i hi ↦ List.mem_cons_of_mem x (ih rest i hi)

private lemma bond_rec {x y z : V n} {l : List (V n)} (h : Valid x y (z :: l)) :
    ∃ ne : x ≠ z, bonds x y (z :: l) = insert (edge x z ne) (bonds z y l) ∧
        edge x z ne ∉ bonds z y l ∧ Valid z y l := by
  have m := List.nodup_cons.mp h
  have ne : x ≠ z := fun e ↦ m.1 (by simp [e])
  refine ⟨ne, by simp [bonds, link, ne], fun b ↦ m.1 (used b _ (mem_insert_self ..)), m.2⟩

private lemma bonds_card {x y : V n} {l : List (V n)} (h : Valid x y l) :
    (bonds x y l).card = l.length + 1 := by
  induction l generalizing x with
  | nil =>
    have ne := (valid_iff.mp h).1
    simp [bonds, link, ne]
  | cons z l ih =>
    obtain ⟨ne, e, no, ok⟩ := bond_rec h
    rw [e, card_insert_of_notMem no, ih ok, List.length_cons]

private def nextVertex (v : V n) (l : List (V n)) := l.headD v

private lemma head_edge {x y : V n} {l : List (V n)} (h : Valid x y l) : ∃ ne :
    x ≠ nextVertex y l, edge x (nextVertex y l) ne ∈ bonds x y l ∧ ∀ e ∈ bonds x y l, x ∈ e.val →
    e = edge x (nextVertex y l) ne := by
  cases l with
  | nil =>
    have ne := (valid_iff.mp h).1
    exact ⟨ne, by simp [bonds, link, ne, nextVertex], by simp [bonds, link, ne, nextVertex]⟩
  | cons z l =>
    obtain ⟨ne, eq, no, ok⟩ := bond_rec h
    refine ⟨ne, eq ▸ mem_insert_self .., ?_⟩
    intro e he xe
    rw [eq] at he
    rcases mem_insert.mp he with same | rest
    · exact same
    · exact ((List.nodup_cons.mp h).1 (used rest _ xe)).elim

private lemma edge_inj {x y z : V n} {h : x ≠ y} {g : x ≠ z} (eq : edge x y h = edge x z g) :
    y = z := by
  have p : ({x, y} : Finset (V n)) = {x, z} := congrArg Subtype.val eq
  have m : y ∈ ({x, z} : Finset (V n)) := p ▸ mem_insert_of_mem (mem_singleton_self _)
  simpa [Ne.symm h] using m

-- Containment of one simple path in another between the same endpoints forces
-- equality, since the endpoints determine the unique first and successive edges.
private lemma rigid {u v : V n} {a b : List (V n)} (ha : Valid u v a) (hb : Valid u v b)
    (sub : bonds u v a ⊆ bonds u v b) : a = b := by
  induction a generalizing u b with
  | nil =>
    obtain ⟨ne, m, _⟩ := head_edge ha
    obtain ⟨_, _, only⟩ := head_edge hb
    have same := edge_inj (only _ (sub m) (mem_insert_self ..))
    cases b with
    | nil =>
      rfl
    | cons z b =>
      have e : v = z := same
      exact ((valid_iff.mp hb).2.2 (List.mem_toFinset.mpr
          (List.mem_cons_self ..)) |> mem_erase.mp |>.1) e.symm |>.elim
  | cons x a ih =>
    obtain ⟨ne, m, _⟩ := head_edge ha
    obtain ⟨_, _, only⟩ := head_edge hb
    have same := edge_inj (only _ (sub m) (mem_insert_self ..))
    cases b with
    | nil =>
      have e : x = v := same
      exact ((mem_erase.mp ((valid_iff.mp ha).2.2 (List.mem_toFinset.mpr
          (List.mem_cons_self ..)))).1 e).elim
    | cons z b =>
      have eq : x = z := same
      subst z
      obtain ⟨_, ea, na, oa⟩ := bond_rec ha
      obtain ⟨_, eb, nb, ob⟩ := bond_rec hb
      rw [ea, eb] at sub
      congr 1
      apply ih oa ob
      intro e he
      exact (mem_insert.mp (sub (mem_insert_of_mem he))).resolve_left (fun eq ↦ na (eq ▸ he))

private def Live (w : Ω n) (x y : V n) (l : List (V n)) := w ∈ containsEvent (bonds x y l)

private lemma live_link (w : Ω n) {x y : V n} (ne : x ≠ y) :
    w ∈ containsEvent (link x y) ↔ (pairGraph w).Adj x y := by
  simp [containsEvent, link, ne, pairGraph, edge]

private lemma live_nil (w : Ω n) {x y : V n} (ne : x ≠ y) : Live w x y [] ↔ (pairGraph w).Adj x y :=
    live_link w ne

private lemma live_cons {x z y : V n} {l : List (V n)} (ne : x ≠ z) (w : Ω n) :
    Live w x y (z :: l) ↔ (pairGraph w).Adj x z ∧ Live w z y l := by
  change (∀ e ∈ link x z ∪ bonds z y l, w e = true) ↔ _
  rw [forall_mem_union, ← live_link w ne]
  rfl

private lemma toWalk {x y : V n} {l : List (V n)} {w : Ω n} (h : Valid x y l)
    (live : Live w x y l) : ∃ q : (pairGraph w).Walk x y, q.length = l.length + 1 := by
  induction l generalizing x with
  | nil =>
    exact ⟨((live_nil w (valid_iff.mp h).1).mp live).toWalk, rfl⟩
  | cons z l ih =>
    obtain ⟨ne, _, _, tail⟩ := bond_rec h
    obtain ⟨a, b⟩ := (live_cons ne w).mp live
    obtain ⟨q, sz⟩ := ih tail b
    exact ⟨.cons a q, by simp [sz]⟩

private lemma fromWalk {x y : V n} {w : Ω n} (q : (pairGraph w).Walk x y) (h : q.IsPath)
    (ne : x ≠ y) : ∃ l : List (V n), q.support = x :: (l ++ [y]) ∧ l.length + 1 = q.length ∧
    Valid x y l ∧ Live w x y l := by
  induction q with
  | nil =>
    exact (ne rfl).elim
  | @cons x z y adj q ih =>
    have nd := List.nodup_cons.mp h.support_nodup
    have hp := SimpleGraph.Walk.IsPath.mk' nd.2
    by_cases zy : z = y
    · subst z
      have eq := ((q.isPath_iff_nil.mp hp).eq_nil)
      subst q
      exact ⟨[], rfl, rfl, by simpa [Valid] using h.support_nodup, (live_nil w ne).mpr adj⟩
    · obtain ⟨l, supp, sz, ok, live⟩ := ih hp zy
      refine ⟨z :: l, by simp [supp], by simp [← sz], ?_, (live_cons adj.ne w).mpr ⟨adj, live⟩⟩
      change (x :: z :: (l ++ [y])).Nodup
      simpa only [SimpleGraph.Walk.support_cons, supp] using h.support_nodup

private def candidates (x y : V n) (d : ℕ) := (range d).biUnion fun j ↦ seqs (avail x y) j

private lemma cand_mem {x y : V n} {l : List (V n)} {d : ℕ} (ne : x ≠ y) :
    l ∈ candidates x y d ↔ Valid x y l ∧ l.length < d := by
  simp [candidates, seq_mem, valid_iff, ne, and_left_comm, and_comm]

private def Within (w : Ω n) (x y : V n) (d : ℕ) :=
    (pairGraph w).Reachable x y ∧ (pairGraph w).dist x y ≤ d

private lemma within_iff (w : Ω n) {x y : V n} (ne : x ≠ y) (d : ℕ) :
    Within w x y d ↔ ∃ l ∈ candidates x y d, Live w x y l := by
  constructor
  · rintro ⟨r, le⟩
    obtain ⟨q, hp, sz⟩ := r.exists_path_of_dist
    obtain ⟨l, _, len, v, live⟩ := fromWalk q hp ne
    exact ⟨l, (cand_mem ne).mpr ⟨v, by omega⟩, live⟩
  · rintro ⟨l, hl, live⟩
    obtain ⟨v, len⟩ := (cand_mem ne).mp hl
    obtain ⟨q, size⟩ := toWalk v live
    exact ⟨⟨q⟩, ((pairGraph w).dist_le q).trans (by omega)⟩

-- Count missing edges by walking along the second path. Each fresh vertex

-- needs an outgoing edge, and entering its first fresh vertex needs one more.
private lemma missing {K : Finset (Pair n)} {S : Finset (V n)} (inS : ∀ e ∈ K,
    e.val ⊆ S) {x y : V n} {l : List (V n)} (h : Valid x y l) :
    ((x :: l).toFinset \ S).card + (if x ∈ S ∧ ¬ l.toFinset ⊆ S then 1 else 0) ≤
        (bonds x y l \ K).card := by
  classical
  have out {u v : V n} (ne : u ≠ v) (bad : u ∉ S ∨ v ∉ S) : edge u v ne ∉ K := by
    intro m
    rcases bad with a | a
    · exact a (inS _ m (mem_insert_self ..))
    · exact a (inS _ m (mem_insert_of_mem (mem_singleton_self _)))
  induction l generalizing x with
  | nil =>
    have ne := (valid_iff.mp h).1
    by_cases s : x ∈ S
    · simp [s, sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr s)]
    · simp [bonds, link, ne, s, sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr s),
          sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr (out ne (Or.inl s)))]
  | cons z l ih =>
    obtain ⟨ne, eq, no, ok⟩ := bond_rec h
    have b := ih ok
    let T := (z :: l).toFinset \ S
    have nx : x ∉ (z :: l).toFinset := by
      intro hx
      have m := List.mem_toFinset.mp hx
      exact (List.nodup_cons.mp h).1 (List.mem_append_left [y] m)
    have one (a : edge x z ne ∉ K) :
        (bonds x y (z :: l) \ K).card = (bonds z y l \ K).card + 1 := by
      rw [eq, insert_sdiff_of_notMem _ a, card_insert_of_notMem (fun he ↦
        no (Finset.mem_sdiff.mp he).1)]
    have mono : (bonds z y l \ K).card ≤ (bonds x y (z :: l) \ K).card :=
      card_le_card (by
        intro b hb; rw [eq]; obtain ⟨old, outside⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_sdiff.mpr ⟨mem_insert_of_mem old, outside⟩)
    by_cases xs : x ∈ S
    · have e : (x :: z :: l).toFinset \ S = T := by
        ext
        simp [T]
        grind
      rw [e]
      by_cases zs : z ∈ S
      · simpa only [T, List.toFinset_cons, insert_subset_iff, zs, true_and, xs] using b.trans mono
      · rw [one (out ne (Or.inr zs))]
        simp only [T, List.toFinset_cons, insert_subset_iff, zs, false_and, not_false_eq_true, xs,
          true_and, ite_true, ite_false, Nat.add_zero] at b ⊢
        omega
    · have e : (x :: z :: l).toFinset \ S = insert x T := by
        ext
        simp [T]
        grind
      rw [e, card_insert_of_notMem (fun he ↦ nx (Finset.mem_sdiff.mp he).1),
        one (out ne (Or.inl xs))]
      simp only [xs, false_and, ite_false, Nat.add_zero]
      change ((z :: l).toFinset \ S).card + 1 ≤ _
      omega

private lemma excess {x y : V n} {a b : List (V n)} (ha : Valid x y a) (hb : Valid x y b)
    (ne : a ≠ b) : (a.toFinset∪b.toFinset).card + 2 ≤ (bonds x y a∪bonds x y b).card := by
  let A := bonds x y a
  let B := bonds x y b
  let S := insert x (insert y a.toFinset)
  have no {e} (h : e ∈ A) : e.val ⊆ S := by
    intro i hi
    simpa [S, or_assoc, or_comm, or_left_comm] using used h i hi
  have v := missing (K := A) (fun _ ↦ no) hb
  have e : (x :: b).toFinset \ S = b.toFinset \ a.toFinset := by
    ext i
    have hi (m : i ∈ b) : i ≠ x ∧ i ≠ y := by
      have h := (valid_iff.mp hb).2.2 (List.mem_toFinset.mpr m)
      exact ⟨(mem_erase.mp (mem_erase.mp h).2).1, (mem_erase.mp h).1⟩
    simp only [S, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, mem_insert]
    tauto
  rw [e] at v
  rw [union_comm a.toFinset b.toFinset, ← card_sdiff_add_card,
    union_comm (bonds x y a) (bonds x y b), ← card_sdiff_add_card, bonds_card ha]
  have sz : a.toFinset.card = a.length := List.toFinset_card_of_nodup (valid_iff.mp ha).2.1
  by_cases sub : b.toFinset ⊆ S
  · have z : b.toFinset \ a.toFinset = ∅ := by
      rw [← e]
      apply sdiff_eq_empty_iff_subset.mpr
      simpa [S] using insert_subset (show x ∈ S by simp [S]) sub
    have pos : 0 < (B \ A).card := card_pos.mpr
        (by by_contra! t; apply ne; apply Eq.symm; apply rigid hb ha; exact
        sdiff_eq_empty_iff_subset.mp t)
    dsimp only [A, B] at pos
    rw [z, card_empty, sz]
    omega
  · have xx : x ∈ S := mem_insert_self ..
    simp only [xx, sub, not_false_eq_true, and_self, ite_true, A] at v
    rw [sz]
    omega

private def mark {α : Type*} (S : Set α) (x : α) : ℝ := S.indicator 1 x

private lemma int_mark {α : Type*} [Fintype α] (p : I) (S : Set (α → Bool)) :
    (∫ w, mark S w ∂randomSubsetLaw (fun _ ↦ p)) = (randomSubsetLaw (fun _ ↦ p)).real S :=
    integral_indicator_one (Set.toFinite _).measurableSet

private abbrev Ls (n) := List (V n)

private def pool (u v : V n) (d : ℕ) := candidates u v d

private def pairs (u v : V n) (d : ℕ) := ((pool u v d) ×ˢ (pool u v d)).filter fun ab ↦ ab.1 ≠ ab.2

private def mask (ab : Ls n × Ls n) := ab.1.toFinset∪ab.2.toFinset

private def mean (n d : ℕ) (p : I) :=
    ∑ j ∈ range d, ((n - 2).descFactorial j : ℝ) * (p : ℝ) ^ (j + 1)

private def weight (x y : V n) (p : I) (ab : Ls n × Ls n) :=
    (p : ℝ) ^ (bonds x y ab.1∪bonds x y ab.2).card

private def sumPairs (x y : V n) (d : ℕ) (p : I) := ∑ ab ∈ pairs x y d, weight x y p ab

private lemma mean_eq {x y : V n} (ne : x ≠ y) (d : ℕ) (p : I) :
    (∑ l ∈ pool x y d, (G n p).real {w | Live w x y l}) = mean n d p := by
  unfold pool candidates
  rw [sum_biUnion (fun i _ j _ ne ↦ disjoint_left.mpr (fun l hi hj ↦
    ne ((seq_mem.mp hi).2.1.symm.trans (seq_mem.mp hj).2.1)))]
  apply sum_congr rfl
  intro j hj
  have mass (l) (hl : l ∈ seqs (avail x y) j) :
      (G n p).real {w | Live w x y l} = (p : ℝ) ^ (j + 1) := by
    change (G n p).real (containsEvent _) = _
    obtain ⟨nd, len, sub⟩ := seq_mem.mp hl
    rw [randomSubsetLaw_real_containsEvent, prod_const, bonds_card (valid_iff.mpr ⟨ne, nd, sub⟩),
      len]
  rw [sum_congr rfl mass, sum_const, nsmul_eq_mul, seq_card, avail_card ne]

private lemma union_bounds {x y : V n} (ne : x ≠ y) (d : ℕ) (p : I) :
    mean n d p - sumPairs x y d p ≤ (G n p).real {w | Within w x y d} ∧
        (G n p).real {w | Within w x y d} ≤ mean n d p := by
  classical
  let S := pool x y d
  let A (l : Ls n) := {w | Live w x y l}
  let U := {w | Within w x y d}
  let D (w) := S.filter (fun l ↦ w ∈ A l)
  let J (ab : Ls n × Ls n) := A ab.1 ∩ A ab.2
  have s1 (w : Ω n) : (∑ l ∈ S, mark (A l) w) = (D w).card := by
    simp [D, mark, Set.indicator_apply]
  have e (w : Ω n) : w ∈ U ↔ (D w).Nonempty := by
    rw [show w ∈ U ↔ _ from within_iff w ne d]
    simp [D, S, A, pool, Finset.Nonempty, Live]
  have dist (w) : ((pairs x y d).filter fun ab ↦ w ∈ J ab) = ((D w ×ˢ D w).filter fun ab ↦
      ab.1 ≠ ab.2) := by
    ext ab
    simp [pairs, D, S, J]
    tauto
  have s2 (w) : (∑ ab ∈ pairs x y d, mark (J ab) w) = (D w).card * ((D w).card - 1 : ℕ) := by
    simp only [mark, Set.indicator_apply, Pi.one_apply, sum_boole, dist]
    norm_cast
    rw [show ((D w ×ˢ D w).filter (fun ab ↦ ab.1 ≠ ab.2)) = (D w).offDiag by ext; simp [and_assoc],
      offDiag_card, Nat.mul_sub, Nat.mul_one]
  have point (w) : (∑ l ∈ S, mark (A l) w) - (∑ ab ∈ pairs x y d, mark (J ab) w) ≤ mark U w ∧
      mark U w ≤ ∑ l ∈ S, mark (A l) w := by
    rw [s1, s2]
    by_cases b : (D w).Nonempty
    · have h := card_pos.mpr b
      have z := Nat.le_mul_of_pos_left ((D w).card - 1) h
      rw [mark, Set.indicator_of_mem ((e w).mpr b), Pi.one_apply]
      have t : (((D w).card - 1 : ℕ) : ℝ) ≤ ((D w).card : ℝ) * (((D w).card - 1 : ℕ) : ℝ) := by
        exact_mod_cast z
      have u : (((D w).card - 1 : ℕ) : ℝ) = ((D w).card : ℝ) - 1 := by
        push_cast [Nat.cast_sub h]
        rfl
      constructor <;> linarith only [t, u]
    · have z := not_nonempty_iff_eq_empty.mp b
      simp [z, mark, Set.indicator_of_notMem (mt (e w).mp b)]
  have j (ab) : (G n p).real (J ab) = weight x y p ab := by
    have eq : J ab = containsEvent (bonds x y ab.1 ∪ bonds x y ab.2) := by
      ext w
      exact forall_mem_union.symm
    rw [eq, randomSubsetLaw_real_containsEvent, prod_const]
    rfl
  have l := integral_mono (μ := G n p) Integrable.of_finite Integrable.of_finite (fun w ↦
      (point w).1)
  have r := integral_mono (μ := G n p) Integrable.of_finite Integrable.of_finite (fun w ↦
      (point w).2)
  rw [integral_sub Integrable.of_finite Integrable.of_finite] at l
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), int_mark, j] at l r
  rw [← mean_eq ne d p]
  exact ⟨l, r⟩

private def mult (s d : ℕ) := (∑ j ∈ range d, s ^ j) ^ 2

-- Encode an overlapping pair by its internal label set and two ordered lists
-- on that set. The length cap makes the number of encodings uniformly bounded.
private lemma fiber_le {x y : V n} (d : ℕ) (S : Finset (V n)) (H : Finset (Ls n × Ls n))
    (sub : H ⊆ pairs x y d) : (H.filter (fun ab ↦ mask ab = S)).card ≤ mult S.card d := by
  let T := (range d).biUnion fun j ↦ seqs S j
  have inc : (H.filter (fun ab ↦ mask ab = S)) ⊆ T ×ˢ T := by
    intro ab h
    obtain ⟨h, eq⟩ := mem_filter.mp h
    obtain ⟨a, b⟩ := mem_product.mp (mem_filter.mp (sub h)).1
    have inside (l : Ls n) (c : l ∈ pool x y d) (lS : l.toFinset ⊆ S) : l ∈ T := by
      obtain ⟨j, hj, z⟩ := mem_biUnion.mp c
      obtain ⟨nd, sz, _⟩ := seq_mem.mp z
      exact mem_biUnion.mpr ⟨j, hj, seq_mem.mpr ⟨nd, sz, lS⟩⟩
    exact mem_product.mpr ⟨inside _ a (eq ▸ subset_union_left),
        inside _ b (eq ▸ subset_union_right)⟩
  have sz : T.card ≤ ∑ j ∈ range d, S.card ^ j :=
      card_biUnion_le.trans (sum_le_sum fun i _ ↦ by rw [seq_card]; apply Nat.descFactorial_le_pow)
  exact (card_le_card inc).trans (by rw [card_product, mult, pow_two]; exact Nat.mul_le_mul sz sz)

private def err (n d : ℕ) (p : I) :=
    ∑ v ∈ range (2 * d + 1), ((n - 2).choose v : ℝ) * mult v d * (p : ℝ) ^ (v + 2)

private lemma overlap {x y : V n} (ne : x ≠ y) (d : ℕ) (p : I) : sumPairs x y d p ≤ err n d p := by
  let H := pairs x y d
  let T (s) := (avail x y).powersetCard s
  have info (ab) (h : ab ∈ H) : mask ab ⊆ avail x y ∧ (mask ab).card ≤ 2 * d ∧ weight x y p ab ≤
      (p : ℝ) ^ ((mask ab).card + 2) := by
    obtain ⟨m, diff⟩ := mem_filter.mp h
    obtain ⟨f, g⟩ := mem_product.mp m
    obtain ⟨a, al⟩ := (cand_mem ne).mp f
    obtain ⟨b, bl⟩ := (cand_mem ne).mp g
    have sz := card_union_le ab.1.toFinset ab.2.toFinset
    rw [List.toFinset_card_of_nodup (valid_iff.mp a).2.1,
      List.toFinset_card_of_nodup (valid_iff.mp b).2.1] at sz
    exact ⟨union_subset (valid_iff.mp a).2.2 (valid_iff.mp b).2.2, by unfold mask; omega,
        pow_le_pow_of_le_one p.2.1 p.2.2 (excess a b diff)⟩
  change (∑ ab ∈ H, _) ≤ _
  rw [← sum_fiberwise_of_maps_to (t := range (2 * d + 1)) (g := fun ab ↦ (mask ab).card) (fun ab h ↦
    mem_range.mpr (Nat.lt_succ_of_le (info ab h).2.1))]
  apply sum_le_sum
  intro s _
  let F := H.filter fun ab ↦ (mask ab).card = s
  have m (ab) (h : ab ∈ F) : mask ab ∈ T s :=
      mem_powersetCard.mpr ⟨(info ab (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to m (weight x y p)]
  calc
    _ ≤ ∑ _S ∈ T s, (mult s d : ℝ) * (p : ℝ) ^ (s + 2) := by
      apply sum_le_sum
      intro S hs
      have sz := (mem_powersetCard.mp hs).2
      have bound (ab) (h : ab ∈ F.filter (fun t ↦ mask t = S)) :
          weight x y p ab ≤ (p : ℝ) ^ (s + 2) := by
        have v := (info _ (mem_filter.mp (mem_filter.mp h).1).1).2.2
        simpa only [(mem_filter.mp h).2, sz] using v
      apply (sum_le_sum bound).trans
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.2.1 _)
      exact_mod_cast sz ▸ fiber_le d S F (filter_subset ..)
    _ = _ := by
      simp [T, avail_card ne, mul_assoc]

/-- **Finite distance mass.** The probability that two labels are reachable and
that their graph distance is $d$. Keeping reachability in the event prevents
Mathlib's natural distance for an unreachable pair from contributing at zero.

Source: endpoint path counting in Frieze–Karoński,
[§24.2, discussion of (24.3), p. 557](https://www.math.cmu.edu/~af1p/Book.pdf#page=567),
for the enumeration of internal labels only; the distance law here is unweighted. -/
@[expose] public def shell (x y : Fin n) (p : I) (d : ℕ) :=
  (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | (pairGraph w).Reachable x y ∧
    (pairGraph w).dist x y = d}

/-- **Two-point connection probability.** The event is reachability in the actual
sampled graph, not adjacency or existence of a walk of a prescribed length.

Source: pair representation of component size from Frieze–Karoński,
[§18.1, (18.2), p. 393](https://www.math.cmu.edu/~af1p/Book.pdf#page=403). -/
@[expose] public def connection (x y : Fin n) (p : I) :=
  (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | (pairGraph w).Reachable x y}

/-- **Internal vertex lists for fixed endpoints.** Choose an injection from $j$
positions into the labels other than the two endpoints and read it in order.

Source: internal labels in Frieze–Karoński,
[§24.2, p. 557](https://www.math.cmu.edu/~af1p/Book.pdf#page=567). -/
@[expose] public def pathLists (x y : Fin n) (j : ℕ) : Finset (List (Fin n)) :=
  (univ : Finset (Fin j ↪ ((univ.erase x).erase y))).image fun f ↦ List.ofFn (fun i ↦ (f i).val)

open scoped Classical in
/-- **Expected number of fixed-length paths between distinct endpoints.** The list
in the sum consists of the internal vertices in order, sampled without repetition
from the $n-2$ other labels. Only paths oriented from $x$ to $y$ are counted.

Source: fixed-endpoint enumeration of internal labels as in Frieze–Karoński,
[§24.2, discussion of (24.3), p. 557](https://www.math.cmu.edu/~af1p/Book.pdf#page=567).
The edges here are unweighted independent Bernoulli variables. -/
public theorem path_mean (x y : Fin n) (ne : x ≠ y) (p : I) (j : ℕ) :
    let P := pathLists x y j
    P.card = (n - 2).descFactorial j ∧
      (∀ l, l ∈ P ↔ (x :: (l ++ [y])).Nodup ∧ l.length = j) ∧
      (∫ w, ((P.filter (fun l ↦ (x :: (l ++ [y])).IsChain (pairGraph w).Adj)).card : ℝ)
        ∂randomSubsetLaw (fun _ : Pair n ↦ p)) = (n - 2).descFactorial j * (p : ℝ) ^ (j + 1) := by
  classical
  intro P
  have eqP : P = seqs (avail x y) j := rfl
  refine ⟨by rw [eqP, seq_card, avail_card ne], ?_, ?_⟩
  · intro l
    rw [eqP, seq_mem]
    change _ ↔ Valid x y l ∧ _
    rw [valid_iff]
    tauto
  · have chain (u v : V n) (l : List (V n)) (ok : Valid u v l) (w : Ω n) :
        (u :: (l ++ [v])).IsChain (pairGraph w).Adj ↔ Live w u v l := by
      induction l generalizing u with
      | nil =>
        simpa using (live_nil w (valid_iff.mp ok).1).symm
      | cons a l ih =>
        obtain ⟨h, _, _, sub⟩ := bond_rec ok
        rw [live_cons h, List.cons_append, List.isChain_cons_cons, ih _ sub]
    have expansion (w : Ω n) : ((P.filter (fun l ↦ (x :: (l ++ [y])).IsChain
        (pairGraph w).Adj)).card : ℝ) = ∑ l ∈ P, mark (containsEvent (bonds x y l)) w := by
      simp only [mark, Set.indicator_apply, Pi.one_apply, sum_boole]
      congr 1
      congr 1
      apply filter_congr
      intro l hl
      obtain ⟨nd, _, sub⟩ := seq_mem.mp (eqP ▸ hl)
      exact chain _ _ l (valid_iff.mpr ⟨ne, nd, sub⟩) w
    simp_rw [expansion]
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [int_mark, randomSubsetLaw_real_containsEvent, prod_const]
    rw [sum_congr rfl (g := fun _ ↦ (p : ℝ) ^ (j + 1)) (fun l hl ↦ by
      obtain ⟨nd, sz, sub⟩ := seq_mem.mp (eqP ▸ hl)
      rw [bonds_card (valid_iff.mpr ⟨ne, nd, sub⟩), sz]), sum_const, nsmul_eq_mul]
    rw [eqP, seq_card, avail_card ne]

/-- **Fixed-endpoint shortest-shell bound.** There are
$(n-2)_j$ oriented simple paths with $j$ internal vertices between two distinct
endpoints in the complete graph. Each needs exactly $j+1$ independent edges.
The distance mass is at most this first moment, not necessarily equal to it.

Source: internal-label enumeration as in Frieze–Karoński,
[§24.2, discussion of (24.3)](https://www.math.cmu.edu/~af1p/Book.pdf#page=567); see also the
first moment for two-edge paths in
[§2.1, Theorem 2.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem shell_bound (x y : Fin n) (ne : x ≠ y) (p : I) (j : ℕ) :
    shell x y p (j + 1) ≤ ((n - 2).descFactorial j : ℝ) * (p : ℝ) ^ (j + 1) := by
  classical
  let T := seqs (avail x y) j
  have sub : {w : Ω n | (pairGraph w).Reachable x y ∧ (pairGraph w).dist x y = j + 1} ⊆ ⋃ l ∈ T,
      {w | Live w x y l} := by
    rintro w ⟨r, sz⟩
    obtain ⟨q, path, len⟩ := r.exists_path_of_dist
    obtain ⟨l, _, m, v, on⟩ := fromWalk q path ne
    obtain ⟨_, nd, s⟩ := valid_iff.mp v
    exact Set.mem_iUnion₂.mpr ⟨l, seq_mem.mpr ⟨nd, by omega, s⟩, on⟩
  apply (measureReal_mono sub (measure_ne_top (G n p) _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans_eq
  have z (l) (h : l ∈ T) : (G n p).real {w | Live w x y l} = (p : ℝ) ^ (j + 1) := by
    obtain ⟨nd, len, s⟩ := seq_mem.mp h
    change (G n p).real (containsEvent _) = _
    rw [randomSubsetLaw_real_containsEvent, prod_const, bonds_card (valid_iff.mpr ⟨ne, nd, s⟩), len]
  rw [sum_congr rfl z, sum_const, nsmul_eq_mul]
  change ((seqs (avail x y) j).card : ℝ) * _ = _
  rw [seq_card, avail_card ne]

/-- **Finite error for bounded distances.** For fixed distinct endpoints in $G(n,p)$ with
independent edges, approximate the probability of a path of length at most $d$ by the sum of its
individual path probabilities $M$. The error comes from pairs of distinct witnesses. On $v$
internal labels their union needs at least $v+2$ edges, giving the explicit upper bound on the
error below.

Source: overlap bound derived here for fixed endpoints; compare the path count in
Frieze–Karoński, [§2.1, proof of Theorem 2.2](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem short_path_bounds (x y : Fin n) (ne : x ≠ y) (p : I) (d : ℕ) :
    let M := ∑ j ∈ range d, ((n - 2).descFactorial j : ℝ) * (p : ℝ) ^ (j + 1)
    let e := ∑ v ∈ range (2 * d + 1), ((n - 2).choose v : ℝ) * (∑ i ∈ range d, v ^ i : ℕ) ^ 2 *
        (p : ℝ) ^ (v + 2)
    let a := (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | (pairGraph w).Reachable x y ∧
        (pairGraph w).dist x y ≤ d}
    M - e ≤ a ∧ a ≤ M := by
  intro M e a
  have z := union_bounds ne d p
  have v : sumPairs x y d p ≤ e := by
    simpa only [err, mult, Nat.cast_pow, e] using overlap ne d p
  exact ⟨(sub_le_sub_left v M).trans z.1, z.2⟩

private def scaled (p : ℕ → I) (n : ℕ) := (n + 2 : ℝ) * (p (n + 2) : ℝ)

private lemma shifted {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (scaled p) atTop (𝓝 c) := by
  unfold scaled
  simpa [Function.comp_def] using h.comp (tendsto_add_atTop_nat 2)

private lemma pzero {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (p (n + 2) : ℝ)) atTop (𝓝 0) :=
    (ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop h).comp (tendsto_add_atTop_nat 2)

private lemma choose_lim {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (k : ℕ) : Tendsto (fun n ↦ n.choose k * (p (n + 2) : ℝ) ^ k) atTop (𝓝 (c ^ k /
    k.factorial)) := by
  apply ProbabilityTheory.tendsto_choose_mul_pow_atTop
  have a := (shifted h).sub ((pzero h).const_mul 2)
  rw [mul_zero, sub_zero] at a
  apply a.congr
  intro n
  unfold scaled
  ring

private lemma err_lim {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (d : ℕ) : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * err (n + 2) d (p (n + 2))) atTop (𝓝 0) := by
  simp only [err, mul_sum, Nat.add_sub_cancel]
  rw [← sum_const_zero (s := range (2 * d + 1)) (M := ℝ)]
  apply tendsto_finsetSum
  intro v _
  have e := ((((choose_lim h v).mul (shifted h)).mul (pzero h)).mul_const (mult v d : ℝ))
  rw [mul_zero, zero_mul] at e
  apply e.congr
  intro n
  unfold scaled
  rw [pow_add]
  ring

private lemma mean_lim {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (d : ℕ) : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * mean (n + 2) d (p (n + 2))) atTop
    (𝓝 (∑ j ∈ range d, c ^ (j + 1))) := by
  simp only [mean, mul_sum, Nat.add_sub_cancel]
  apply tendsto_finsetSum
  intro j _
  have t := ((choose_lim h j).mul (shifted h)).mul_const (j.factorial : ℝ)
  have nz : (j.factorial : ℝ) ≠ 0 := by
    positivity
  rw [show c ^ j / j.factorial * c * j.factorial = c ^ (j + 1) by rw [pow_succ]; field_simp] at t
  apply t.congr
  intro n
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_succ]
  unfold scaled
  ring

private abbrev Labels := (n : ℕ) → Fin (n + 2)

private lemma prefix_lim {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (x y : Labels) (ne : ∀ n, x n ≠ y n) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * (G (n + 2) (p (n +
        2))).real {w | Within w (x n) (y n) d}) atTop (𝓝 (∑ j ∈ range d, c ^ (j + 1))) := by
  have a := (mean_lim h d).sub (err_lim h d)
  rw [sub_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a (mean_lim h d) (.of_forall fun n ↦
      ?_) (.of_forall fun n ↦ ?_) <;> have b := union_bounds (ne n) d (p (n + 2)) <;> have q :=
      overlap (ne n) d (p (n + 2)) <;> have pos : 0 ≤ (n + 2 : ℝ) := by
    positivity
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [b.1, q]) pos
  · exact mul_le_mul_of_nonneg_left b.2 pos

/-- **First-order shortest-distance mass.** In $G(N,p_N)$, with all unordered edges independently
present with probability $p_N$, let $Np_N\to c$. Then for each fixed positive distance $j+1$,
$N\Pr(u\leftrightarrow v,\operatorname{dist}(u,v)=j+1)$ tends to $c^{j+1}$. The labels may vary
with $N$ but must be distinct. Indexing by $N=n+2$ makes such a pair available at every index.
This fixed shell does not require $c<1$.

Source: derived here by subtracting bounded-distance probabilities and controlling
overlapping paths; compare Frieze–Karoński,
[§2.1, pp. 28–29](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem shell_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * shell (x n) (y n) (p (n + 2)) (j + 1))
      atTop (𝓝 (c ^ (j + 1))) := by
  have t := (prefix_lim h x y ne (j + 1)).sub (prefix_lim h x y ne j)
  rw [sum_range_succ, add_sub_cancel_left] at t
  apply t.congr
  intro n
  rw [← mul_sub]
  congr 1
  let A (s) := {w | Within w (x n) (y n) s}
  have sub : A j ⊆ A (j + 1) := fun w a ↦ ⟨a.1, a.2.trans (Nat.le_succ _)⟩
  rw [← measureReal_sdiff sub (Set.toFinite _).measurableSet]
  unfold shell
  congr 1
  ext w
  change ((pairGraph w).Reachable _ _ ∧ (pairGraph w).dist _ _ ≤ j + 1) ∧ ¬ Within w _ _ j ↔ _
  change ((pairGraph w).Reachable (x n) (y n) ∧ (pairGraph w).dist (x n) (y n) ≤ j + 1) ∧
      ¬((pairGraph w).Reachable (x n) (y n) ∧ (pairGraph w).dist (x n) (y n) ≤ j) ↔
      (pairGraph w).Reachable (x n) (y n) ∧ (pairGraph w).dist (x n) (y n) = j + 1
  by_cases r : (pairGraph w).Reachable (x n) (y n) <;> simp [r]
  omega

open scoped Classical in
private lemma sum_shell {x y : V n} (ne : x ≠ y) (p : I) (g : ℕ → ℝ) :
    (∫ w, if (pairGraph w).Reachable x y then g ((pairGraph w).dist x y - 1) else 0 ∂G n p) =
        ∑ j ∈ range n, g j * shell x y p (j + 1) := by
  classical
  let A (j : ℕ) := {w : Ω n | (pairGraph w).Reachable x y ∧ (pairGraph w).dist x y = j + 1}
  have e (w : Ω n) : (if (pairGraph w).Reachable x y then g ((pairGraph w).dist x y - 1) else 0) =
      ∑ j ∈ range n, g j * mark (A j) w := by
    by_cases r : (pairGraph w).Reachable x y
    · obtain ⟨q, hp, sz⟩ := r.exists_path_of_dist
      have l := hp.length_lt
      rw [Fintype.card_fin, sz] at l
      let d := (pairGraph w).dist x y
      have pos : 0 < d := Nat.pos_of_ne_zero (mt r.dist_eq_zero_iff.mp ne)
      have id : d - 1 + 1 = d := by
        omega
      rw [ite_eq_left r, sum_eq_single (d - 1)]
      · simp [mark, A, r, ← show d = (pairGraph w).dist x y from rfl, id]
      · intro j _ no
        have bad : d ≠ j + 1 := by
          omega
        simp [mark, A, ← show d = (pairGraph w).dist x y from rfl, bad]
      · intro no
        exact (no (mem_range.mpr (by change d < n at l; omega))).elim
    · simp [r, mark, A]
  simp_rw [e]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_const_mul, int_mark]
  rfl

private lemma mass_sum {x y : V n} (ne : x ≠ y) (p : I) :
    connection x y p = ∑ j ∈ range n, shell x y p (j + 1) := by
  let U := {w : Ω n | (pairGraph w).Reachable x y}
  have e := sum_shell ne p (fun _ ↦ 1)
  simp only [one_mul] at e
  rw [← e, connection, ← integral_indicator_one (Set.toFinite _).measurableSet]
  apply integral_congr_ae
  exact .of_forall (fun w ↦ by by_cases r : (pairGraph w).Reachable x y <;> simp [Set.indicator, r])

private lemma dist_sum {x y : V n} (ne : x ≠ y) (p : I) :
    (∫ w, ((pairGraph w).dist x y : ℝ) ∂G n p) = ∑ j ∈ range n, (j + 1 : ℝ) * shell x y p (j +
    1) := by
  rw [← sum_shell ne p (fun j ↦ (j + 1 : ℝ))]
  apply integral_congr_ae
  refine .of_forall fun w ↦ ?_
  dsimp only
  by_cases r : (pairGraph w).Reachable x y
  · rw [ite_eq_left r]
    have pos := Nat.pos_of_ne_zero (mt r.dist_eq_zero_iff.mp ne)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel pos]
  · simp [r, (pairGraph w).dist_eq_zero_of_not_reachable r]

/-- **Finite shell decomposition.** The positive distance shells partition the
connection event for distinct roots. Their distance-weighted sum equals the
unconditional distance integral, with unreachable outcomes contributing zero.

Source: derived here by partitioning by actual distance in the independent-edge
model of Frieze–Karoński, [§2.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem distance_sums (x y : Fin n) (ne : x ≠ y) (p : I) :
    connection x y p = ∑ j ∈ range n, shell x y p (j + 1) ∧
      (∫ w, ((pairGraph w).dist x y : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
        ∑ j ∈ range n, (j + 1 : ℝ) * shell x y p (j + 1) := ⟨mass_sum ne p, dist_sum ne p⟩

private def scaledShell (x y : Labels) (p : ℕ → I) (n j : ℕ) :=
    (n + 2 : ℝ) * shell (x n) (y n) (p (n + 2)) (j + 1)

private lemma scaled_nonneg (x y : Labels) (p : ℕ → I) (n j : ℕ) : 0 ≤ scaledShell x y p n j :=
    mul_nonneg (by positivity) measureReal_nonneg

private lemma dom {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) {r : ℝ}
    (cr : c < r) (x y : Labels) (ne : ∀ n, x n ≠ y n) : ∀ᶠ n :
    ℕ in atTop, ∀ j, scaledShell x y p n j ≤ r ^ (j + 1) := by
  filter_upwards [(shifted h).eventually (gt_mem_nhds cr)] with n hn
  intro j
  let N : ℝ := n + 2
  let q : ℝ := p (n + 2)
  have p0 : 0 ≤ N := by
    dsimp [N]
    positivity
  have e : ((n + 2 - 2).descFactorial j : ℝ) ≤ N ^ j := by
    rw [Nat.add_sub_cancel]
    apply (show (n.descFactorial j : ℝ) ≤
        (n : ℝ) ^ j by exact_mod_cast Nat.descFactorial_le_pow n j).trans
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [N]; linarith) _
  apply (mul_le_mul_of_nonneg_left (shell_bound _ _ (ne n) (p (n + 2)) j) p0).trans
  calc
    _ ≤ N * (N ^ j * q ^ (j + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e
        (pow_nonneg (p _).2.1 _)) p0
    _ = (N * q) ^ (j + 1) := by
      rw [mul_pow, pow_succ N]
      ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg p0 (p _).2.1) hn.le _

private lemma weighted_geom {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    HasSum (fun j : ℕ ↦ (j + 1 : ℝ) * r ^ (j + 1)) (r / (1 - r) ^ 2) := by
  have norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using h
  have z := (hasSum_choose_mul_geometric_of_norm_lt_one 1 norm).mul_right r
  simpa [pow_succ r, Nat.choose_one_right, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using
      z

/-- **Connection probability below the phase transition.** In $G(N,p_N)$, with all unordered edges
independently present with probability $p_N$, let $Np_N\to c<1$. Then for distinct labels
$N\Pr(u\leftrightarrow v)\to c/(1-c)$. Unlike a fixed-shell limit, this conclusion requires
summable control on arbitrarily long paths.

Source: derived here by summing the fixed-endpoint shells using the path first
moment; compare Frieze–Karoński,
[§2.1, pp. 28–29](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem connection_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (sub : c < 1)
    (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) :
    Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 (c / (1 - c))) := by
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n ↦
      mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
  obtain ⟨r, cr, hr⟩ := exists_between sub
  have s (a : ℝ) (ha : 0 ≤ a) (hb : a < 1) : HasSum (fun j : ℕ ↦ a ^ (j + 1)) (a / (1 - a)) := by
    simpa [pow_succ, div_eq_mul_inv, mul_comm] using (hasSum_geometric_of_lt_one ha hb).mul_right a
  have t := MathlibExt.Analysis.Series.tendsto_sum_range_of_dominated_convergence (n := fun n : ℕ ↦
      n + 2) (F := scaledShell x y p) (s r (hc.trans cr.le) hr).summable
      (tendsto_add_atTop_nat 2) (shell_limit p c h x y ne)
      (by filter_upwards [dom h cr x y ne] with n hn; intro j _; rw [Real.norm_eq_abs,
      abs_of_nonneg (scaled_nonneg x y p n j)]; exact hn j)
  rw [(s c hc sub).tsum_eq] at t
  apply t.congr
  intro n
  rw [mass_sum (ne n), mul_sum]
  rfl

private lemma distance_moment_limit (p : ℕ → I) (c : ℝ) (h : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ)) atTop (𝓝 c)) (sub : c < 1) (x y : Labels) (ne : ∀ n, x n ≠ y n) :
    Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * (∫ w, ((pairGraph w).dist (x n) (y n) : ℝ) ∂G (n + 2) (p (n +
        2)))) atTop (𝓝 (c / (1 - c) ^ 2)) := by
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n ↦
      mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
  obtain ⟨r, cr, hr⟩ := exists_between sub
  have t := MathlibExt.Analysis.Series.tendsto_sum_range_of_dominated_convergence (n := fun n : ℕ ↦
      n + 2) (F := fun n j ↦ (j + 1 : ℝ) * scaledShell x y p n j) (weighted_geom
      (hc.trans cr.le) hr).summable (tendsto_add_atTop_nat 2) (fun j ↦
      (shell_limit p c h x y ne j).const_mul (j +
      1 : ℝ)) (by filter_upwards [dom h cr x y ne] with n hn; intro j _; rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity)
      (scaled_nonneg x y p n j))]; exact mul_le_mul_of_nonneg_left (hn j) (by positivity))
  rw [(weighted_geom hc sub).tsum_eq] at t
  apply t.congr
  intro n
  rw [dist_sum (ne n), mul_sum]
  apply sum_congr rfl
  intro j _
  unfold scaledShell
  ring

/-- **Geometric conditional distance law.** In $G(N,p_N)$, with all unordered edges independently
present with probability $p_N$, let $Np_N\to c$ with $0<c<1$. Then among connected pairs of fixed
distinct labels the limiting distance has mass $(1-c)c^j$ at $j+1$, and the conditional mean tends
to $1/(1-c)$. Both ratios use the actual connection probability; the unconditional natural
distance is zero on unreachable outcomes. The mean conclusion uses a first-moment tail bound.

Source: the unweighted conditional profile is derived here. Frieze–Karoński,
[§24.2, p. 557](https://www.math.cmu.edu/~af1p/Book.pdf#page=567), supplies only
the fixed-endpoint enumeration, not this conditional law. -/
public theorem conditional_distance (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hc : 0 < c) (sub : c < 1)
    (x y : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, x n ≠ y n) (j : ℕ) :
    Tendsto (fun n ↦ shell (x n) (y n) (p (n + 2)) (j + 1) / connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 ((1 - c) * c ^ j)) ∧
    Tendsto (fun n ↦ (∫ w, ((pairGraph w).dist (x n) (y n) : ℝ)
      ∂randomSubsetLaw (fun _ : Pair (n + 2) ↦ p (n + 2))) / connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 (1 / (1 - c))) := by
  have den := connection_limit p c h sub x y ne
  have nz : c / (1 - c) ≠ 0 := div_ne_zero hc.ne' (sub_ne_zero.mpr sub.ne')
  have a := (shell_limit p c h x y ne j).div den nz
  have b := (distance_moment_limit p c h sub x y ne).div den nz
  have eq : c ^ (j + 1) / (c / (1 - c)) = (1 - c) * c ^ j := by
    rw [pow_succ]
    field_simp
  have inv : (c / (1 - c) ^ 2) / (c / (1 - c)) = 1 / (1 - c) := by
    field_simp
  rw [eq] at a
  rw [inv] at b
  constructor
  · apply a.congr
    intro n
    apply mul_div_mul_left
    positivity
  · apply b.congr
    intro n
    apply mul_div_mul_left
    positivity

private def mapEdge (π : Equiv.Perm (V n)) : Pair n ↪ Pair n :=
    ⟨fun e ↦ ⟨e.val.map π.toEmbedding, by simp [e.2]⟩, fun a b eq ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq))⟩

private lemma perm_law (π : Equiv.Perm (V n)) (p : I) (A : Set (Ω n)) :
    (G n p).real {w | w ∘ mapEdge π ∈ A} = (G n p).real A := by
  let f := mapEdge π
  have h := (iIndepFun_randomSubsetLaw (fun _ : Pair n ↦ p)).precomp f.injective
  have m := h.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (f i)).aemeasurable)
  have eq (i : Pair n) : (G n p).map (fun w : Ω n ↦ w (f i)) = bernoulliMeasure true false p :=
      (measurePreserving_eval (fun _ : Pair n ↦ bernoulliMeasure true false p) (f i)).map_eq
  simp_rw [eq] at m
  rw [measureReal_def, measureReal_def]
  congr 1
  change G n p ((fun w : Ω n ↦ w ∘ f) ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  exact congrArg (fun μ : Measure (Ω n) ↦ μ A) m

private def iso (π : Equiv.Perm (V n)) (w : Ω n) :
    SimpleGraph.Iso (pairGraph (w ∘ mapEdge π)) (pairGraph w) := {
  toEquiv := π
  map_rel_iff' := by
    intro x y
    by_cases ne : x = y
    · subst y
      simp
    · have ij := π.injective.ne ne
      have e : mapEdge π (edge x y ne) = edge (π x) (π y) ij :=
          Subtype.ext (by change ({x, y} : Finset _).map π.toEmbedding = _; simp [edge])
      constructor
      · rintro ⟨_, on⟩
        refine ⟨ne, ?_⟩
        change w (mapEdge π (edge x y ne)) = true
        rw [e]
        exact on
      · rintro ⟨_, on⟩
        refine ⟨ij, ?_⟩
        change w (edge (π x) (π y) ij) = true
        rw [← e]
        exact on }

private lemma sym_conn (x y z : V n) (xy : x ≠ y) (xz : x ≠ z) (p : I) :
    connection x y p = connection x z p := by
  classical
  let π := Equiv.swap y z
  let A := {w : Ω n | (pairGraph w).Reachable x y}
  have h := perm_law π p A
  change (G n p).real _ = (G n p).real A at h
  change (G n p).real A = (G n p).real _
  rw [← h]
  congr 1
  ext w
  change (pairGraph (w ∘ mapEdge π)).Reachable x y ↔ (pairGraph w).Reachable x z
  have eq := (iso π w).reachable_iff (u := x) (v := y)
  simpa [iso, π, Equiv.swap_apply_of_ne_of_ne xy xz] using eq.symm

/-- **Susceptibility from one pair.** The expected root-component size is one
plus $n-1$ times the connection probability of any specified other vertex. All
off-diagonal terms have the same probability by vertex relabeling.

Source: finite two-point interpretation of Frieze–Karoński,
[§18.1, (18.2), p. 393](https://www.math.cmu.edu/~af1p/Book.pdf#page=403). -/
public theorem rooted_mean (x y : Fin n) (ne : x ≠ y) (p : I) :
    (∫ w, (({z | (pairGraph w).Reachable x z} : Set (Fin n)).ncard : ℝ) ∂randomSubsetLaw
    (fun _ : Pair n ↦ p)) = 1 + ((n : ℝ) - 1) * connection x y p := by
  classical
  have eq (w : Ω n) : (({z | (pairGraph w).Reachable x z} : Set (Fin n)).ncard : ℝ) = ∑ z,
      mark {v : Ω n | (pairGraph v).Reachable x z} w := by
    simp [Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype, mark,
      Set.indicator_apply]
  simp_rw [eq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), int_mark]
  change (∑ z, connection x z p) = _
  have hn : 1 ≤ n := by have := x.isLt; omega
  rw [← sum_erase_add _ _ (mem_univ x), sum_congr rfl (g := fun _ ↦ connection x y p) (fun z hz ↦
    sym_conn _ _ _ (Ne.symm (mem_erase.mp hz).1) ne p), sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hn]
  have self : connection x x p = 1 := by
    unfold connection
    simp
  rw [self, Nat.cast_one, add_comm]

/-- **Subcritical susceptibility limit.** In $G(N,p_N)$, with all unordered edges independently
present with probability $p_N$, let $Np_N\to c<1$. Then the expected size of the component of any
named vertex tends to $1/(1-c)$. Long distances are controlled in the proof; pointwise limits for
component sizes alone would not justify convergence of their mean.

Source: limit derived here by summing pair-distance probabilities, with
susceptibility as in Frieze–Karoński,
[§18.1, (18.2)](https://www.math.cmu.edu/~af1p/Book.pdf#page=403). -/
public theorem susceptibility_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (sub : c < 1)
    (x : (n : ℕ) → Fin (n + 2)) :
    Tendsto (fun n ↦ ∫ w, (({z | (pairGraph w).Reachable (x n) z} : Set (Fin (n + 2))).ncard : ℝ)
      ∂randomSubsetLaw (fun _ : Pair (n + 2) ↦ p (n + 2))) atTop (𝓝 (1 / (1 - c))) := by
  let y (n : ℕ) : Fin (n + 2) := if x n = 0 then 1 else 0
  have ne (n) : x n ≠ y n := by
    dsimp [y]
    split_ifs with e <;> simp_all
  have ratio : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) - 1) / (n + 2)) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 2))
    rw [sub_zero] at z
    apply z.congr
    intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    field_simp
  have t := (tendsto_const_nhds (x := (1 : ℝ))).add (ratio.mul (connection_limit p c h sub x y ne))
  rw [one_mul, show 1 + c / (1 - c) = 1 /
    (1 - c) by field_simp [sub_ne_zero.mpr sub.ne']; ring] at t
  apply t.congr
  intro n
  rw [rooted_mean _ _ (ne n)]
  push_cast
  field_simp

end MathlibExt.Combinatorics.SubcriticalPairDistance
