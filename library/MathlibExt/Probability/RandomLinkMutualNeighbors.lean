/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomLinkMutualNeighbors.EdgeOrders
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.List.Permutation
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Mutual nearest neighbors in the random-link model

Give the undirected edges of the complete graph a uniform strict order, as induced
by iid continuous edge costs. Each label chooses its cheapest incident edge. Choices
at adjacent labels share a cost; these are not independent outgoing choices. Along a
forward path the rank of the chosen edge strictly decreases until the same edge is
traversed backward. This yields one reciprocal pair per component of the resulting forest.

For $h$ disjoint prescribed edges, the inclusion probability is the reciprocal of
$(2n-3)(2n-5)\cdots(2n-2h-1)$. Indeed, the set of still relevant competitors at the
$h$ pairs has $h(2n-2h-1)$ edges, of which just the $h$ prescribed edges are successful
first choices. Exposing an edge outside that set leaves the problem unchanged. These
inclusion probabilities agree with those of the real–real pairs in a uniform perfect
matching of $n$ real and $n-2$ dummy labels. Subtracting strict supersets gives equality
of the whole **labeled pair** laws, not an identification of the entire forests.

The matching representation counts all component atoms. For one component the count is
$n!/2$ in a sample of $(2n-3)!!$ perfect matchings. For fixed $c>0$, the ratio of the
$c$-component mass to this one-component mass is a falling factorial in $n-2$ divided
by $4^{c-1}c!(c-1)!$. The first two binomial moments instead describe the typical
regime: the component density tends to $1/4$ in mean square.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF dated
14 December 2026, [§22.4, printed p. 510, Theorem 22.18](https://www.math.cmu.edu/~af1p/Book.pdf),
for the symmetric random-link model and the qualitative connectivity limit for one
nearest neighbor. The labeled matching identity, exact probabilities, moments and
asymptotic equivalents are derived here. No claim is made for two or more choices.
-/

noncomputable section
open Finset Equiv Function Filter Topology SimpleGraph
namespace MathlibExt.Probability.RandomLinkMutualNeighbors

private abbrev E := Finset ℕ

private abbrev F := Finset E

private def edges (s : E) := s.powersetCard 2

private def verts (m : F) := m.biUnion id

private def Good (s : E) (m : F) := m ⊆ edges s ∧ (m : Set E).PairwiseDisjoint id
open scoped Classical in
private def choices (s : E) := (edges s).powerset.filter (Good s)

private lemma mem_edges {e s : E} : e ∈ edges s ↔ e ⊆ s ∧ e.card = 2 := mem_powersetCard

private lemma mem_choices {s m} : m ∈ choices s ↔ Good s m := by
  classical
  simp only [choices, mem_filter, mem_powerset, and_iff_right_of_imp (fun h : Good s m ↦ h.1)]

private lemma smaller {s m u} (h : Good s m) (sub : u ⊆ m) : Good s u :=
    ⟨sub.trans h.1, h.2.subset sub⟩

private lemma endpoint {m : F} {e : E} (h : e ∈ m) : e ⊆ verts m :=
    fun _ hx ↦ mem_biUnion.mpr ⟨e, h, hx⟩

private lemma contained {m s} (g : Good s m) : verts m ⊆ s := by
  intro x h
  obtain ⟨e, he, mem⟩ := mem_biUnion.mp h
  exact (mem_edges.mp (g.1 he)).1 mem

private lemma used {m s} (g : Good s m) : (verts m).card = 2 * m.card := by
  rw [verts, card_biUnion g.2]
  simp only [id_eq]
  rw [sum_congr rfl (g := fun _ ↦ 2) (fun e h ↦ (mem_edges.mp (g.1 h)).2), sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

private lemma good_erase {s m e} (g : Good s m) (h : e ∈ m) : Good (s \ e) (m.erase e) := by
  refine ⟨?_, g.2.subset (erase_subset ..)⟩
  intro f hf
  obtain ⟨ne, hf⟩ := mem_erase.mp hf
  have a := mem_edges.mp (g.1 hf)
  exact mem_edges.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨a.1 hx, Finset.disjoint_left.mp (g.2 hf h ne) hx⟩,
      a.2⟩

private lemma good_insert {s m e} (ed : e ∈ edges s) (g : Good (s \ e) m) :
    Good s (insert e m) := by
  have sub (p) (hp : p ∈ m) := mem_edges.mp (g.1 hp)
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | v
    · exact ed
    · exact mem_edges.mpr ⟨(sub p v).1.trans sdiff_subset, (sub p v).2⟩
  · intro p hp q hq ne
    rcases mem_insert.mp hp with rfl | b <;> rcases mem_insert.mp hq with rfl | c
    · exact (ne rfl).elim
    · exact Finset.disjoint_right.mpr (fun x hq ↦ (mem_sdiff.mp ((sub q c).1 hq)).2)
    · exact Finset.disjoint_left.mpr (fun x hp ↦ (mem_sdiff.mp ((sub p b).1 hp)).2)
    · exact g.2 b c ne

private def touch (s : E) (m : F) := (edges s).filter (fun e ↦ ¬ Disjoint e (verts m))

private lemma incident {s m} (g : Good s m) : m ⊆ touch s m := by
  intro e h
  have ed := mem_edges.mp (g.1 h)
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < e.card)
  exact mem_filter.mpr ⟨g.1 h, fun no ↦ Finset.disjoint_left.mp no hx (endpoint h hx)⟩

private lemma touch_card {s m} (g : Good s m) :
    (touch s m).card = m.card * (2 * s.card - 2 * m.card - 1) := by
  have dif : edges s \ touch s m = edges (s \ verts m) := by
    ext e
    simp only [Finset.mem_sdiff, mem_filter, mem_edges, touch]
    constructor
    · rintro ⟨⟨sub, sz⟩, no⟩
      push Not at no
      have d := no ⟨sub, sz⟩
      exact ⟨fun x hx ↦ mem_sdiff.mpr ⟨sub hx, Finset.disjoint_left.mp d hx⟩, sz⟩
    · rintro ⟨sub, sz⟩
      exact ⟨⟨sub.trans sdiff_subset, sz⟩, fun h ↦ h.2 (Finset.disjoint_left.mpr (fun x hx ↦
          (mem_sdiff.mp (sub hx)).2))⟩
  have z := card_sdiff_add_card_eq_card (filter_subset (s := edges s) (fun e ↦
      ¬ Disjoint e (verts m)))
  change (edges s \ touch s m).card + (touch s m).card = (edges s).card at z
  rw [dif, edges, edges, card_powersetCard, card_powersetCard, card_sdiff_of_subset (contained g),
    used g] at z
  have le := card_le_card (contained g)
  rw [used g] at le
  by_cases zero : m.card = 0
  · simp only [zero, Nat.mul_zero, Nat.zero_mul, Nat.sub_zero] at z ⊢
    omega
  have pair (n : ℕ) : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have Z := congrArg (Nat.cast (R := ℝ)) z
  push_cast [Nat.cast_sub le] at Z
  rw [pair, pair, Nat.cast_sub le] at Z
  apply Nat.cast_injective (R := ℝ)
  push_cast [Nat.cast_sub (by omega : 2 * m.card ≤ 2 * s.card), Nat.cast_sub (by omega : 1 ≤ 2 *
      s.card - 2 * m.card)]
  push_cast at Z ⊢
  linarith only [Z]


private lemma good_list {s} (l : List E) (sub : ∀ e ∈ l, e ∈ edges s) : Good s (reciprocal l) := by
  induction l with
  | nil =>
    simp [reciprocal, Good]
  | cons e l ih =>
    have m := ih (fun f h ↦ sub f (List.mem_cons_of_mem _ h))
    apply good_insert (sub e (by simp))
    refine ⟨?_, m.2.subset (filter_subset ..)⟩
    intro f h
    obtain ⟨hf, d⟩ := mem_filter.mp h
    have a := mem_edges.mp (m.1 hf)
    exact mem_edges.mpr ⟨fun x b ↦ mem_sdiff.mpr ⟨a.1 b, Finset.disjoint_right.mp d b⟩, a.2⟩

private def orders (s : F) := s.toList.permutations.toFinset

private lemma mem_order {s : F} {l : List E} : l ∈ orders s ↔ l.Nodup ∧ l.toFinset = s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by ext x; simpa only [List.mem_toFinset,
        Finset.mem_toList] using (h.mem_iff (a := x))⟩
  · rintro ⟨a, b⟩
    exact List.perm_of_nodup_nodup_toFinset_eq a s.nodup_toList (by simpa using b)

private lemma num_orders (s : F) : (orders s).card = s.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]

private lemma cons_order {s : F} {e : E} (he : e ∈ s) (l) :
    e :: l ∈ orders s ↔ l ∈ orders (s.erase e) := by
  rw [mem_order, mem_order, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨out, nd⟩, eq⟩
    refine ⟨nd, ?_⟩
    rw [← eq, erase_insert]
    simpa using out
  · rintro ⟨nd, eq⟩
    refine ⟨⟨?_, nd⟩, ?_⟩
    · intro hin
      have z := List.mem_toFinset.mpr hin
      rw [eq] at z
      exact notMem_erase _ _ z
    · rw [eq, insert_erase he]

private def cnt (s m : F) := ((orders s).filter (fun l ↦ m ⊆ reciprocal l)).card

private def P (s m : F) : ℝ := (cnt s m : ℝ) / s.card.factorial

private def w (n : ℕ) : ℕ → ℝ
  | 0 =>
    1
  | k + 1 =>
    w n k / (2 * (n : ℝ) - 2 * k - 3)

private lemma count_rec {A : F} (pos : 0 < A.card) (f : List E → Prop) [DecidablePred f] :
    ((orders A).filter f).card = ∑ e ∈ A, ((orders (A.erase e)).filter (fun l ↦
    f (e :: l))).card := by
  classical
  let T (e : E) := ((orders (A.erase e)).filter fun l ↦ f (e :: l)).image (List.cons e)
  have eq : (orders A).filter f = A.biUnion T := by
    ext l
    constructor
    · intro h
      obtain ⟨o, h⟩ := mem_filter.mp h
      cases l with
      | nil =>
        have w := (mem_order.mp o).2
        have h0 : A = ∅ := w.symm
        rw [h0] at pos
        contradiction
      | cons e l =>
        have he : e ∈ A := by
          rw [←(mem_order.mp o).2]
          simp
        exact mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨l, mem_filter.mpr ⟨(cons_order he l).mp o, h⟩,
            rfl⟩⟩
    · intro h
      obtain ⟨e, he, h⟩ := mem_biUnion.mp h
      obtain ⟨l, hl, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(cons_order he l).mpr (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  rw [eq, card_biUnion]
  · apply sum_congr rfl
    intro e _
    exact card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)
  · intro e _ d _ ne
    apply Finset.disjoint_left.mpr
    intro l a b
    obtain ⟨x, _, rfl⟩ := mem_image.mp a
    obtain ⟨y, _, h⟩ := mem_image.mp b
    exact ne (List.cons.inj h).1.symm

private lemma touch_dis {s m e} (edge : e ∈ edges s) : e ∉ touch s m ↔ ∀ f ∈ m, Disjoint e f := by
  simp only [touch, mem_filter, edge, true_and, not_not]
  constructor
  · intro d f hf
    exact d.mono_right (endpoint hf)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨f, hf, inF⟩ := mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (h f hf) hx inF

private lemma dec_touch {s m e} (g : Good s m) (he : e ∈ m) :
    touch s (m.erase e) ⊆ (touch s m).erase e := by
  intro f hf
  obtain ⟨inE, nd⟩ := mem_filter.mp hf
  have sub : verts (m.erase e) ⊆ verts m := by
    intro x hx
    obtain ⟨f, hf, xf⟩ := mem_biUnion.mp hx
    exact endpoint (mem_erase.mp hf).2 xf
  refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨inE, fun d ↦ nd (d.mono_right sub)⟩⟩
  rintro rfl
  apply nd
  apply Finset.disjoint_left.mpr
  intro x hx h
  obtain ⟨a, ha, xa⟩ := mem_biUnion.mp h
  exact Finset.disjoint_left.mp (g.2 he (mem_erase.mp ha).2 (Ne.symm (mem_erase.mp ha).1)) hx xa

private lemma classify {s m} (g : Good s m) (e : E) (l : List E) (he : e ∈ edges s) :
    m ⊆ reciprocal (e :: l) ↔ (if e ∈ m then m.erase e ⊆ reciprocal l else e ∉ touch s m ∧
    m ⊆ reciprocal l) := by
  rw [reciprocal]
  by_cases member : e ∈ m
  · rw [ite_eq_left member]
    constructor
    · intro h a ha
      exact (mem_filter.mp ((mem_insert.mp (h (mem_erase.mp ha).2)).resolve_left
          (mem_erase.mp ha).1)).1
    · intro h a ha
      by_cases eq : a = e
      · exact eq ▸ mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.mpr ⟨h (mem_erase.mpr ⟨eq, ha⟩),
            g.2 member ha (Ne.symm eq)⟩)
  · rw [ite_eq_right member, touch_dis he]
    have ne (a) (ha : a ∈ m) : a ≠ e := fun h ↦ member (h ▸ ha)
    constructor
    · intro h
      have w (a) (ha : a ∈ m) := mem_filter.mp ((mem_insert.mp (h ha)).resolve_left (ne a ha))
      exact ⟨fun a ha ↦ (w a ha).2, fun a ha ↦ (w a ha).1⟩
    · rintro ⟨d, h⟩ a ha
      exact mem_insert_of_mem (mem_filter.mpr ⟨h ha, d a ha⟩)
-- Expose the first edge. A prescribed pair reduces the specification, an incident
-- competitor kills it, and any other edge changes neither its size nor its competitor set.

private lemma survive {s m A} (g : Good s m) (full : touch s m ⊆ A) (allowed : A ⊆ edges s) :
    P A m = w s.card m.card := by
  classical
  generalize eq : A.card = k
  induction k using Nat.strong_induction_on generalizing A m with
  | ind k ih =>
    by_cases em : m = ∅
    · subst m
      simp [P, cnt, num_orders, w, Nat.factorial_ne_zero]
    have ms := (incident g).trans full
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr em)
    have pa : 0 < A.card := pos.trans_le (card_le_card ms)
    let T := touch s m
    let z := w s.card (m.card - 1)
    let f := w s.card m.card
    have row (e : E) (he : e ∈ A) : (((orders (A.erase e)).filter (fun l ↦
        m ⊆ reciprocal (e :: l))).card : ℝ) = ((A.card - 1).factorial : ℝ) *
        ((if e ∈ m then z else 0) + (if e ∉ T then f else 0)) := by
      have er := card_erase_of_mem he
      have lt : (A.erase e).card < k := by
        omega
      by_cases hm : e ∈ m
      · have v := ih _ lt (smaller g (erase_subset e m)) (fun a ha ↦
            mem_erase.mpr ⟨(mem_erase.mp (dec_touch g hm ha)).1,
            full (mem_erase.mp (dec_touch g hm ha)).2⟩) (erase_subset e A |>.trans allowed) rfl
        have ev := filter_congr (p := fun l ↦ m ⊆ reciprocal (e :: l)) (q := fun l ↦
            m.erase e ⊆ reciprocal l) (s := orders (A.erase e)) (fun l _ ↦
            (classify g e l (allowed he)).trans (by simp [hm]))
        unfold P at v
        rw [er, card_erase_of_mem hm, div_eq_iff (by positivity)] at v
        rw [ev]
        simp only [hm, show e ∈ T from incident g hm, not_true_eq_false, ite_false, ite_true,
          add_zero]
        exact v.trans (mul_comm ..)
      · by_cases ht : e ∈ T
        · have bad (l) : ¬ m ⊆ reciprocal (e :: l) := by
            rw [classify g e l (allowed he), ite_eq_right hm]
            tauto
          simp [bad, hm, ht]
        · have v := ih _ lt (A := A.erase e) g (fun a ha ↦ mem_erase.mpr ⟨fun eqa ↦ ht (eqa ▸ ha),
              full ha⟩) ((erase_subset e A).trans allowed) rfl
          have ev := filter_congr (p := fun l ↦ m ⊆ reciprocal (e :: l)) (q := fun l ↦
              m ⊆ reciprocal l) (s := orders (A.erase e)) (fun l _ ↦
              (classify g e l (allowed he)).trans (by simp [hm, show e ∉ touch s m from ht]))
          unfold P at v
          rw [er, div_eq_iff (by positivity)] at v
          rw [ev]
          simp only [hm, ht, not_false_eq_true, ite_false, ite_true, zero_add]
          exact v.trans (mul_comm ..)
    have sum := count_rec pa (fun l ↦ m ⊆ reciprocal l)
    change cnt A m = _ at sum
    have mass := congrArg (Nat.cast (R := ℝ)) sum
    rw [Nat.cast_sum, sum_congr rfl row, ← mul_sum, sum_add_distrib] at mass
    have yes : A.filter (fun e ↦ e ∈ m) = m := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun h ↦ ms h))
    have no : A.filter (fun e ↦ e ∉ T) = A \ T := by
      ext
      simp
    rw [← sum_filter, ← sum_filter, yes, no, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_sdiff_of_subset full] at mass
    obtain ⟨k, sz⟩ : ∃ k, m.card = k + 1 := ⟨m.card - 1, by omega⟩
    have le := card_le_card (contained g)
    rw [used g, sz] at le
    have wrec : z = ((2 * s.card - 2 * m.card - 1 : ℕ) : ℝ) * f := by
      dsimp [z, f]
      rw [sz, w, Nat.succ_sub_one, Nat.cast_sub (by omega : 1 ≤ 2 * s.card - 2 * (k + 1)),
        Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * s.card)]
      push_cast
      have nz : 0 < 2 * (s.card : ℝ) - 2 * k - 3 := by
        have h : (2 : ℝ) * k + 3 < 2 * s.card := by
          exact_mod_cast (show 2 * k + 3 < 2 * s.card by omega)
        linarith
      rw [show 2 * (s.card : ℝ) - 2 * ((k : ℝ) + 1) - 1 = 2 * s.card - 2 * k - 3 by ring]
      exact (mul_div_cancel₀ _ nz.ne').symm.trans (by ring)
    have frac := card_le_card full
    change T.card ≤ A.card at frac
    rw [Nat.cast_sub frac, wrec, ← mul_assoc, ← Nat.cast_mul, ← touch_card g] at mass
    change _ = (_ : ℝ) * ((T.card : ℝ) * f + ((A.card : ℝ) - T.card) * f) at mass
    unfold P
    rw [div_eq_iff (by positivity), ← Nat.mul_factorial_pred pa.ne']
    push_cast
    change _ = f * (_ * _)
    linear_combination mass

private def perfect (s : E) := (choices s).filter (fun p ↦ verts p = s)

private lemma mem_perf {p s} : p ∈ perfect s ↔ Good s p ∧ verts p = s := by
  simp only [perfect, mem_filter, mem_choices]

private lemma uniq_hit {p s e f} (g : Good s p) (he : e ∈ p) (hf : f ∈ p) {x} (a : x ∈ e)
    (b : x ∈ f) : e = f := by
  by_contra ne
  exact Finset.disjoint_left.mp (g.2 he hf ne) a b

private lemma verts_sub {m p s} (g : Good s p) (sub : m ⊆ p) :
    verts (p \ m) = verts p \ verts m := by
  ext x
  simp only [verts, Finset.mem_sdiff, mem_biUnion, id_eq]
  constructor
  · rintro ⟨e, ⟨hp, no⟩, hx⟩
    refine ⟨⟨e, hp, hx⟩, ?_⟩
    rintro ⟨f, hf, hh⟩
    exact no ((uniq_hit g hp (sub hf) hx hh).symm ▸ hf)
  · rintro ⟨⟨e, hp, hx⟩, no⟩
    exact ⟨e, ⟨hp, fun h ↦ no ⟨e, h, hx⟩⟩, hx⟩

private lemma rest_perf {s m p} (h : p ∈ perfect s) (sub : m ⊆ p) :
    p \ m ∈ perfect (s \ verts m) := by
  obtain ⟨g, v⟩ := mem_perf.mp h
  apply mem_perf.mpr
  refine ⟨⟨?_, g.2.subset sdiff_subset⟩, by rw [verts_sub g sub, v]⟩
  intro e he
  obtain ⟨ep, en⟩ := mem_sdiff.mp he
  have z := mem_edges.mp (g.1 ep)
  refine mem_edges.mpr ⟨?_, z.2⟩
  intro x hx
  have y := endpoint he hx
  rw [verts_sub g sub, v] at y
  exact y

private lemma extend_perf {s m p} (g : Good s m) (h : p ∈ perfect (s \ verts m)) :
    m ∪ p ∈ perfect s := by
  obtain ⟨gp, v⟩ := mem_perf.mp h
  have cross (e) (he : e ∈ m) (f) (hf : f ∈ p) : Disjoint e f :=
      Finset.disjoint_left.mpr (fun x hx hy ↦ (mem_sdiff.mp ((mem_edges.mp (gp.1 hf)).1 hy)).2
      (endpoint he hx))
  apply mem_perf.mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_union.mp he with a | b
    · exact g.1 a
    · exact mem_edges.mpr ⟨(mem_edges.mp (gp.1 b)).1.trans sdiff_subset, (mem_edges.mp (gp.1 b)).2⟩
  · intro e he f hf ne
    rcases mem_union.mp he with a | a <;> rcases mem_union.mp hf with b | b
    · exact g.2 a b ne
    · exact cross _ a _ b
    · exact (cross _ b _ a).symm
    · exact gp.2 a b ne
  · change (m ∪ p).biUnion id = s
    rw [union_biUnion]
    change verts m ∪ verts p = s
    rw [v, union_sdiff_of_subset (contained g)]

private lemma edge_dis {s m p} (g : Good s m) (h : p ∈ perfect (s \ verts m)) : Disjoint m p := by
  apply Finset.disjoint_left.mpr
  intro e he hp
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.card by rw [(mem_edges.mp (g.1 he)).2]; decide)
  exact (mem_sdiff.mp ((mem_edges.mp ((mem_perf.mp h).1.1 hp)).1 hx)).2 (endpoint he hx)

private lemma comp_count {s m} (g : Good s m) (H : F → Prop) [DecidablePred H] :
    ((perfect s).filter (fun p ↦ m ⊆ p ∧ H (p \ m))).card =
    (((perfect (s \ verts m)).filter H).card) := by
  apply card_bij (fun p _ ↦ p \ m)
  · intro p hp
    obtain ⟨p, a, b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨rest_perf p a, b⟩
  · intro p hp q hq eq
    have a := (mem_filter.mp hp).2.1
    have b := (mem_filter.mp hq).2.1
    rw [← union_sdiff_of_subset a, eq, union_sdiff_of_subset b]
  · intro p hp
    obtain ⟨b, z⟩ := mem_filter.mp hp
    have e : (m ∪ p) \ m = p := by
      ext x
      simp only [Finset.mem_sdiff, mem_union]
      have no : x ∈ p → x ∉ m := fun h ↦ Finset.disjoint_right.mp (edge_dis g b) h
      tauto
    exact ⟨m ∪ p, mem_filter.mpr ⟨extend_perf g b, subset_union_left, by simpa only [e] using z⟩, e⟩

private lemma forced_count {s m} (g : Good s m) :
    ((perfect s).filter (fun p ↦ m ⊆ p)).card = (perfect (s \ verts m)).card := by
  simpa only [and_true, filter_true_of_mem (fun _ _ ↦ trivial)] using comp_count g (fun _ ↦ True)

private lemma sole {s : E} {x y : ℕ} (xS : x ∈ s) (yS : y ∈ s) (ne : x ≠ y) : Good s {{x, y}} := by
  refine ⟨singleton_subset_iff.mpr (mem_edges.mpr ⟨insert_subset xS (singleton_subset_iff.mpr yS),
      card_pair ne⟩), ?_⟩
  simp

private lemma partner {s : E} {x} (hx : x ∈ s) (p : ↥(perfect s)) :
    ∃! y, y ∈ s.erase x ∧ {x, y} ∈ p.val := by
  obtain ⟨g, v⟩ := mem_perf.mp p.2
  have xv : x ∈ verts p.val := by
    rw [v]
    exact hx
  obtain ⟨e, ep, xe⟩ := mem_biUnion.mp (show x ∈ verts p.val from xv)
  obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp (mem_edges.mp (g.1 ep)).2
  subst e
  have ex : ∃ y, y ∈ s.erase x ∧ {x, y} ∈ p.val := by
    rcases mem_insert.mp xe with rfl | h
    · exact ⟨b, mem_erase.mpr ⟨ne.symm, (mem_edges.mp (g.1 ep)).1 (by simp)⟩, ep⟩
    · obtain rfl := mem_singleton.mp h
      exact ⟨a, mem_erase.mpr ⟨ne, (mem_edges.mp (g.1 ep)).1 (by simp)⟩, by rwa [pair_comm]⟩
  obtain ⟨y, hy⟩ := ex
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  have e := uniq_hit g hz.2 hy.2 (mem_insert_self ..) (mem_insert_self ..)
  have zmem : z ∈ ({x, y} : E) := e ▸ (show z ∈ ({x, z} : E) by simp)
  exact mem_singleton.mp ((mem_insert.mp zmem).resolve_left (mem_erase.mp hz.1).1)

private def oddProd : ℕ → ℕ
  | 0 =>
    1
  | k + 1 =>
    (2 * k + 1) * oddProd k

private lemma odd_pos (k : ℕ) : 0 < oddProd k := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    exact Nat.mul_pos (by omega) ih

private lemma partner_sum {s x} (hx : x ∈ s) (H : F → Prop) [DecidablePred H] :
    ((perfect s).filter H).card = ∑ y ∈ s.erase x, ((perfect s).filter (fun p ↦ H p ∧ {x,
    y} ∈ p)).card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  by_cases h : H p
  · simp only [h, true_and, ite_true]
    obtain ⟨y, ⟨hy, w⟩, uniq⟩ := partner hx ⟨p, hp⟩
    rw [sum_eq_single_of_mem y hy]
    · simp [w]
    · intro z hz ne
      exact ite_eq_right (fun ze ↦ ne (uniq z ⟨hz, ze⟩))
  · simp [h]

private lemma perfect_count {s : E} {k} (sz : s.card = 2 * k) : (perfect s).card = oddProd k := by
  induction k generalizing s with
  | zero =>
    have z : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    have r : perfect ∅={∅} := by
      ext p
      rw [mem_perf, mem_singleton]
      constructor
      · rintro ⟨g, _⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨sub, sz⟩ := mem_edges.mp (g.1 he)
        rw [subset_empty.mp sub, card_empty] at sz
        omega
      · rintro rfl
        simp [Good, verts]
    rw [r, card_singleton]
    rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < s.card)
    have z := partner_sum hx (fun _ ↦ True)
    simp only [filter_true_of_mem (fun _ _ ↦ trivial), true_and] at z
    rw [z]
    have row (y) (hy : y ∈ s.erase x) :
        ((perfect s).filter (fun p ↦ {x, y} ∈ p)).card = oddProd k := by
      have ne := Ne.symm (mem_erase.mp hy).1
      have g := sole hx (mem_erase.mp hy).2 ne
      have e := forced_count g
      simp only [singleton_subset_iff, verts] at e
      rw [e]
      apply ih
      have v : Finset.biUnion {{x, y}} id = ({x, y} : E) := by
        ext
        simp
      rw [v, card_sdiff_of_subset (mem_edges.mp (g.1 (mem_singleton_self _))).1, card_pair ne]
      omega
    rw [sum_congr rfl row, sum_const, nsmul_eq_mul, card_erase_of_mem hx, oddProd]
    rw [show s.card - 1 = 2 * k + 1 by omega]
    rfl

private lemma force_mass {s m} (g : Good s m) {k} (sz : s.card = 2 * k) :
    (((perfect s).filter (fun p ↦ m ⊆ p)).card : ℝ) / (perfect s).card =
    (oddProd (k - m.card) : ℝ) / oddProd k := by
  rw [forced_count g, perfect_count sz, perfect_count (s := s \ verts m) (k :=
    k - m.card) (by rw [card_sdiff_of_subset (contained g), sz, used g]; omega)]

private lemma w_eq {n h : ℕ} (hn : 2 ≤ n) (fit : 2 * h ≤ n) :
    w n h = (oddProd (n - 1 - h) : ℝ) / oddProd (n - 1) := by
  induction h with
  | zero =>
    simp [w, (Nat.cast_pos.mpr (odd_pos (n - 1)) : (0 : ℝ) < _).ne']
  | succ h ih =>
    rw [w, ih (by omega)]
    let t := n - 1 - (h + 1)
    have e : n - 1 - h = t + 1 := by
      unfold t
      omega
    rw [e, oddProd, Nat.cast_mul]
    have pos : (0 : ℝ) < oddProd (n - 1) := Nat.cast_pos.mpr (odd_pos _)
    change _ = (oddProd t : ℝ) / _
    have b : (2 * (n : ℝ) - 2 * h - 3) = ((2 * t + 1 : ℕ) : ℝ) := by
      dsimp [t]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : h + 1 ≤ n - 1)]
      ring
    rw [b]
    field_simp

private def red (s : E) (p : F) := p.filter (· ⊆ s)

private def labels (n : ℕ) := range n

private def pool (n : ℕ) := range (2 * (n - 1))

private lemma within {n : ℕ} (hn : 2 ≤ n) : labels n ⊆ pool n := range_mono (by omega)

private lemma bigger {s t : E} {m : F} (sub : s ⊆ t) (g : Good s m) : Good t m :=
    ⟨fun _ hx ↦ mem_edges.mpr ⟨(mem_edges.mp (g.1 hx)).1.trans sub, (mem_edges.mp (g.1 hx)).2⟩, g.2⟩

private lemma red_good {s t : E} {p : F} (g : Good t p) : Good s (red s p) :=
    ⟨fun _ h ↦ mem_edges.mpr ⟨(mem_filter.mp h).2, (mem_edges.mp (g.1 (mem_filter.mp h).1)).2⟩,
    g.2.subset (filter_subset ..)⟩

private lemma red_keep {s m} (g : Good s m) (p : F) : m ⊆ red s p ↔ m ⊆ p :=
    ⟨fun h ↦ h.trans (filter_subset ..), fun h _ he ↦ mem_filter.mpr ⟨h he,
    (mem_edges.mp (g.1 he)).1⟩⟩

private def prob {α} (S : Finset α) (Q : α → Prop) [DecidablePred Q] : ℝ :=
    ((S.filter Q).card : ℝ) / S.card

private def A (n : ℕ) := orders (edges (labels n))

private def B (n : ℕ) := perfect (pool n)

private lemma inclusion {n} (hn : 2 ≤ n) (m : F) :
    prob (A n) (fun l ↦ m ⊆ reciprocal l) = prob (B n) (fun p ↦ m ⊆ red (labels n) p) := by
  classical
  let s := labels n
  have sz : s.card = n := card_range n
  by_cases g : Good s m
  · have a := survive g (filter_subset ..) (Subset.rfl : edges s ⊆ edges s)
    have fit := card_le_card (contained g)
    rw [used g, sz] at fit
    rw [sz, w_eq hn fit] at a
    have b := force_mass (bigger (within hn) g) (show (pool n).card = 2 * (n - 1) from card_range _)
    unfold P cnt at a
    rw [← num_orders (edges s)] at a
    change prob (orders (edges s)) _ = prob (perfect (pool n)) _
    rw [prob, prob]
    have same := filter_congr (s := perfect (pool n)) (fun p _ ↦ red_keep g p)
    rw [same]
    exact a.trans b.symm
  · have emptyA : ((A n).filter (fun l ↦ m ⊆ reciprocal l)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro l h
      obtain ⟨o, sub⟩ := mem_filter.mp h
      have list := (mem_order.mp o).2
      apply g (smaller (good_list l (fun e he ↦ list ▸ List.mem_toFinset.mpr he)) sub)
    have emptyB : ((B n).filter (fun p ↦ m ⊆ red s p)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨v, sub⟩ := mem_filter.mp h
      exact g (smaller (red_good (mem_perf.mp v).1) sub)
    unfold prob
    rw [emptyA, emptyB]
    simp

private lemma sum_event {X} (S : Finset X) (Y : X → F) (U : Finset F) (h : ∀ x ∈ S,
    Y x ∈ U) (P : F → Prop) [DecidablePred P] : prob S (fun x ↦ P (Y x)) = ∑ m ∈ U.filter P,
    prob S (fun x ↦ Y x = m) := by
  classical
  unfold prob
  rw [← sum_div]
  congr 1
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  congr 1
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  simp [h x hx]
-- Recover exact labeled atoms from inclusion probabilities by subtracting strict supersets.

private lemma atom_eq {n} (hn : 2 ≤ n) (m : F) :
    prob (A n) (fun l ↦ reciprocal l = m) = prob (B n) (fun p ↦ red (labels n) p = m) := by
  let s := labels n
  let U := choices s
  let Y := red s
  have ha (l) (o : l ∈ A n) : reciprocal l ∈ U :=
      mem_choices.mpr (good_list l (fun e he ↦ (mem_order.mp o).2 ▸ List.mem_toFinset.mpr he))
  have hb (p) (o : p ∈ B n) : Y p ∈ U := mem_choices.mpr (red_good (mem_perf.mp o).1)
  classical
  by_cases inU : m ∈ U
  · generalize eq : (edges s).card - m.card = k
    induction k using Nat.strong_induction_on generalizing m with
    | ind k ih =>
      have z := inclusion hn m
      rw [sum_event (A n) reciprocal U ha (fun y ↦ m ⊆ y), sum_event (B n) Y U hb (fun y ↦
        m ⊆ y)] at z
      let T := U.filter (fun y ↦ m ⊆ y)
      have mm : m ∈ T := mem_filter.mpr ⟨inU, Subset.rfl⟩
      rw [← add_sum_erase T _ mm, ← add_sum_erase T _ mm] at z
      have same (y) (hy : y ∈ T.erase m) :
          prob (A n) (fun l ↦ reciprocal l = y) = prob (B n) (fun p ↦ Y p = y) := by
        obtain ⟨ne, h⟩ := mem_erase.mp hy
        obtain ⟨inT, sub⟩ := mem_filter.mp h
        have strict := card_lt_card (ssubset_of_subset_of_ne sub (Ne.symm ne))
        have bd := card_le_card (mem_choices.mp inT).1
        exact ih _ (by omega) y inT rfl
      rw [sum_congr rfl same] at z
      exact add_right_cancel z
  · have za (l) (hl : l ∈ A n) : reciprocal l ≠ m := fun e ↦ inU (e ▸ ha l hl)
    have zb (p) (hp : p ∈ B n) : Y p ≠ m := fun e ↦ inU (e ▸ hb p hp)
    change prob _ _ = prob _ (fun p ↦ Y p = m)
    unfold prob
    rw [filter_false_of_mem za, filter_false_of_mem zb]
    simp

private lemma property_law {n} (hn : 2 ≤ n) (Q : F → Prop) [DecidablePred Q] :
    prob (A n) (fun l ↦ Q (reciprocal l)) = prob (B n) (fun p ↦ Q (red (labels n) p)) := by
  let U := choices (labels n)
  have ha (l) (o : l ∈ A n) : reciprocal l ∈ U :=
      mem_choices.mpr (good_list l (fun e he ↦ (mem_order.mp o).2 ▸ List.mem_toFinset.mpr he))
  have hb (p) (o : p ∈ B n) : red (labels n) p ∈ U := mem_choices.mpr (red_good (mem_perf.mp o).1)
  rw [sum_event _ _ U ha Q, sum_event _ _ U hb Q]
  apply sum_congr rfl
  intro m _
  exact atom_eq hn m


private lemma valid {n} (o : ↥(edgeOrders n)) : o.val.Nodup ∧ o.val.toFinset = edges (labels n) :=
    mem_order.mp (show o.val ∈ orders (edges (labels n)) from o.2)


private lemma hit_mem {l x e} (h : firstEdge l x = some e) : e ∈ l ∧ x ∈ e := by
  induction l with
  | nil =>
    cases h
  | cons a l ih =>
    by_cases b : x ∈ a
    · simp only [firstEdge, ite_eq_left b, Option.some.injEq] at h
      subst a
      exact ⟨by simp, b⟩
    · rw [firstEdge, ite_eq_right b] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private lemma hit_exists {l : List E} {x e} (he : e ∈ l) (hx : x ∈ e) :
    ∃ a, firstEdge l x = some a := by
  induction l with
  | nil =>
    contradiction
  | cons b l ih =>
    by_cases h : x ∈ b
    · exact ⟨b, by simp [firstEdge, h]⟩
    · have ne : e ≠ b := fun q ↦ h (q ▸ hx)
      obtain ⟨a, z⟩ := ih ((List.mem_cons.mp he).resolve_left ne)
      exact ⟨a, by simp [firstEdge, h, z]⟩

private lemma rec_iff (l : List E) (e : E) (nd : l.Nodup) :
    e ∈ reciprocal l ↔ e ∈ l ∧ ∀ x ∈ e, firstEdge l x = some e := by
  induction l with
  | nil =>
    simp [reciprocal]
  | cons f l ih =>
    rw [reciprocal, mem_insert, mem_filter, ih (List.nodup_cons.mp nd).2, List.mem_cons]
    by_cases b : e = f
    · subst e
      simp [firstEdge]
      tauto
    · simp only [b, false_or]
      constructor
      · rintro ⟨⟨el, h⟩, d⟩
        exact ⟨el, fun x hx ↦ by simp [firstEdge, Finset.disjoint_right.mp d hx, h x hx]⟩
      · rintro ⟨el, h⟩
        have no (x) (hx : x ∈ e) : x ∉ f := by
          intro p
          have z := h x hx
          simp [firstEdge, p] at z
          exact b z.symm
        exact ⟨⟨el, fun x hx ↦ by simpa [firstEdge, no x hx] using h x hx⟩,
            Finset.disjoint_right.mpr (fun x hx ↦ no x hx)⟩

private def rank : List E → ℕ → ℕ
  | [], _ =>
    0
  | f :: l, x =>
    if x ∈ f then 0 else rank l x + 1

private lemma descent (l : List E) (x y : ℕ) {e} (h : firstEdge l x = some e) (hy : y ∈ e)
    (alt : firstEdge l y ≠ some e) : rank l y < rank l x := by
  induction l with
  | nil =>
    cases h
  | cons a l ih =>
    by_cases ax : x ∈ a
    · simp only [firstEdge, ite_eq_left ax, Option.some.injEq] at h
      subst a
      exact (alt (by simp [firstEdge, hy])).elim
    · rw [firstEdge, ite_eq_right ax] at h
      by_cases ay : y ∈ a
      · simp [rank, ax, ay]
      · rw [firstEdge, ite_eq_right ay] at alt
        simpa [rank, ax, ay] using ih h alt

private lemma chosen {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) : ∃ y :
    Fin n, x ≠ y ∧ firstEdge o.val x.val = some {x.val, y.val} := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have z : ∃ v : Fin n, v ≠ x := by
    by_cases h : a = x
    · exact ⟨b, by rw [← h]; exact Fin.ne_of_val_ne (by decide : 1 ≠ 0)⟩
    · exact ⟨a, h⟩
  obtain ⟨v, hv⟩ := z
  have eg : {x.val, v.val} ∈ edges (labels n) :=
      mem_edges.mpr ⟨insert_subset (mem_range.mpr x.isLt) (singleton_subset_iff.mpr
      (mem_range.mpr v.isLt)), card_pair (fun h ↦ hv (Fin.ext h.symm))⟩
  have ord := (valid o).2
  obtain ⟨e, h⟩ := hit_exists (l := o.val) (e := ({x.val,
      v.val} : E)) (List.mem_toFinset.mp (ord.symm ▸ eg)) (mem_insert_self ..)
  have m := hit_mem h
  have ed := mem_edges.mp (ord ▸ List.mem_toFinset.mpr m.1)
  obtain ⟨u, w, ne, eq⟩ := card_eq_two.mp ed.2
  subst e
  rcases mem_insert.mp m.2 with q | q
  · refine ⟨⟨w, mem_range.mp (ed.1 (by simp))⟩, ?_, ?_⟩
    · intro e
      apply ne
      exact q ▸ congrArg Fin.val e
    · simpa [q] using h
  · obtain rfl := mem_singleton.mp q
    exact ⟨⟨u, mem_range.mp (ed.1 (by simp))⟩, fun e ↦ ne (congrArg Fin.val e).symm,
        by simpa only [pair_comm x.val u] using h⟩

/-- **Nearest-neighbor map.** Every label chooses the other endpoint of its
cheapest incident edge. Both endpoints see the same costs.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public def neighbor {n : ℕ} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) := (chosen hn o x).choose

private lemma pick {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    x ≠ neighbor hn o x ∧ firstEdge o.val x.val = some {x.val, (neighbor hn o x).val} :=
    (chosen hn o x).choose_spec

/-- **Undirected nearest-neighbor graph.** Join each label to its chosen neighbor;
a mutual pair contributes a single undirected edge.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
@[expose] public def graph {n : ℕ} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) :=
    SimpleGraph.fromRel (fun x y ↦ neighbor hn o x = y)

private def coreEdge {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) : E :=
    {x.val, (neighbor hn o x).val}

private lemma return_iff {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    coreEdge hn o x ∈ reciprocal o.val ↔ neighbor hn o (neighbor hn o x) = x := by
  let f := neighbor hn o
  have ax := (pick hn o x).2
  have ay := (pick hn o (f x)).2
  change firstEdge o.val x.val = some (coreEdge hn o x) at ax
  rw [rec_iff _ _ (valid o).1]
  constructor
  · rintro ⟨_, h⟩
    have eq := (Option.some.inj (ay.symm.trans (h (f x).val (by simp [coreEdge, f]))))
    have inside : x.val ∈ ({(f x).val, (f (f x)).val} : E) := by
      rw [show ({(f x).val, (f (f x)).val} : E) = coreEdge hn o x from eq]
      exact mem_insert_self ..
    exact Fin.ext ((mem_singleton.mp ((mem_insert.mp inside).resolve_left (fun e ↦
        (pick hn o x).1 (Fin.ext e)))).symm)
  · intro ret
    refine ⟨(hit_mem ax).1, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ax
    · obtain rfl := mem_singleton.mp hy
      change _ = some {x.val, (f x).val}
      change f (f x) = x at ret
      change firstEdge o.val (f x).val = some {(f x).val, (f (f x)).val} at ay
      rw [ret, pair_comm] at ay
      exact ay

private lemma ends {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    ∃ k, (neighbor hn o)^[k] x ∈ Set.preimage (coreEdge hn o) (↑(reciprocal o.val) : Set E) := by
  let f := neighbor hn o
  let p := coreEdge hn o
  generalize eq : rank o.val x.val = r
  induction r using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    by_cases yes : p x ∈ reciprocal o.val
    · exact ⟨0, yes⟩
    · have bad : firstEdge o.val (f x).val ≠ some (p x) := by
        intro same
        apply yes
        apply (rec_iff _ _ (valid o).1).mpr
        refine ⟨(hit_mem (pick hn o x).2).1, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with h | h
        · exact h ▸ (pick hn o x).2
        · exact (mem_singleton.mp h) ▸ same
      have lt := descent o.val x.val (f x).val (pick hn o x).2 (by simp [f]) bad
      obtain ⟨k, b⟩ := ih _ (eq ▸ lt) (f x) rfl
      exact ⟨k + 1, by rw [iterate_succ_apply]; exact b⟩

private def stopAt {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) := (ends hn o x).choose

private def sink {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :=
    coreEdge hn o ((neighbor hn o)^[stopAt hn o x] x)

private lemma sink_mem {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    sink hn o x ∈ reciprocal o.val := (ends hn o x).choose_spec

private lemma stable {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n)
    (h : coreEdge hn o x ∈ reciprocal o.val) (k : ℕ) :
    coreEdge hn o ((neighbor hn o)^[k] x) = coreEdge hn o x := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    let y := (neighbor hn o)^[k] x
    have inside : coreEdge hn o y ∈ reciprocal o.val := ih ▸ h
    have ret := (return_iff hn o y).mp inside
    rw [iterate_succ_apply']
    apply Eq.trans _ ih
    change ({(neighbor hn o y).val, (neighbor hn o (neighbor hn o y)).val} : E) = _
    rw [ret, pair_comm]
    rfl

private lemma fixed_sink {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) {k : ℕ}
    (h : coreEdge hn o ((neighbor hn o)^[k] x) ∈ reciprocal o.val) :
    sink hn o x = coreEdge hn o ((neighbor hn o)^[k] x) := by
  let a := stopAt hn o x
  let f := neighbor hn o
  have s := stable hn o (f^[a] x) (sink_mem hn o x) k
  have t := stable hn o (f^[k] x) h a
  change coreEdge hn o (f^[k] (f^[a] x)) = sink hn o x at s
  change coreEdge hn o (f^[a] (f^[k] x)) = _ at t
  rw [← iterate_add_apply, add_comm, iterate_add_apply] at s
  exact s.symm.trans t

private lemma sink_step {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    sink hn o x = sink hn o (neighbor hn o x) := by
  let f := neighbor hn o
  let k := stopAt hn o (f x)
  exact fixed_sink hn o x (k := k + 1) (by rw [iterate_succ_apply]; exact sink_mem hn o (f x))

private lemma walk_to {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) (k : ℕ) :
    (graph hn o).Reachable x ((neighbor hn o)^[k] x) := by
  induction k with
  | zero =>
    exact .refl _
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (show (graph hn o).Adj _ _ from ⟨(pick ..).1, Or.inl rfl⟩).reachable

private lemma reach_sink {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x y : Fin n) :
    (graph hn o).Reachable x y ↔ sink hn o x = sink hn o y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil =>
      rfl
    | cons e _ ih =>
      rcases e.2 with h | h
      · exact (h ▸ sink_step hn o _).trans ih
      · exact (h ▸ (sink_step hn o _).symm).trans ih
  · intro eq
    let f := neighbor hn o
    let a := f^[stopAt hn o x] x
    let b := f^[stopAt hn o y] y
    change coreEdge hn o a = coreEdge hn o b at eq
    have mem : b.val ∈ coreEdge hn o a := eq.symm ▸ mem_insert_self ..
    have path : (graph hn o).Reachable a b := by
      rcases mem_insert.mp mem with v | v
      · exact (Fin.ext v : b = a) ▸ .refl _
      · have h : b = f a := Fin.ext (mem_singleton.mp v)
        exact h.symm ▸ walk_to hn o a 1
    exact (walk_to hn o x _).trans (path.trans (walk_to hn o y _).symm)

private lemma components {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) :
    Nat.card (graph hn o).ConnectedComponent = (reciprocal o.val).card := by
  let f (x : Fin n) : ↥(reciprocal o.val) := ⟨sink hn o x, sink_mem ..⟩
  let q : (graph hn o).ConnectedComponent → ↥(reciprocal o.val) :=
      Quot.lift f (fun x y h ↦ Subtype.ext ((reach_sink ..).mp h))
  have inj : Injective q := by
    intro a b
    induction a using Quot.inductionOn with
    | h x =>
      induction b using Quot.inductionOn with
      | h y =>
        intro e
        exact ConnectedComponent.sound ((reach_sink ..).mpr (congrArg Subtype.val e))
  have onto : Surjective q := by
    intro e
    have prop := (rec_iff o.val e.val (valid o).1).mp e.2
    have ed := mem_edges.mp ((valid o).2 ▸ List.mem_toFinset.mpr prop.1)
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < e.val.card)
    let x : Fin n := ⟨v, mem_range.mp (ed.1 hv)⟩
    have eq : coreEdge hn o x = e.val := Option.some.inj ((pick hn o x).2.symm.trans (prop.2 v hv))
    refine ⟨(graph hn o).connectedComponentMk x, Subtype.ext ?_⟩
    change sink hn o x = e.val
    exact (fixed_sink hn o x (k := 0) (eq.symm ▸ e.2)).trans eq
  rw [Nat.card_congr (Equiv.ofBijective q ⟨inj, onto⟩), Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma connected {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) :
    (graph hn o).Connected ↔ (reciprocal o.val).card = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← components hn o, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  constructor
  · intro c
    refine ⟨(graph hn o).connectedComponentMk ⟨0, by omega⟩, fun v ↦ ?_⟩
    induction v using Quot.inductionOn with | h x =>
        exact ConnectedComponent.sound (c.preconnected ..)
  · rintro ⟨v, h⟩
    exact ⟨fun x y ↦ ConnectedComponent.exact ((h _).trans (h _).symm)⟩

private def avoid (r : E) (p : F) := ∀ e ∈ p, ¬ e ⊆ r

private instance instDecidableAvoid (r p) : Decidable (avoid r p) := by
  unfold avoid
  infer_instance

private lemma avoid_remove {s r m p} (hp : p ∈ perfect s) (sub : m ⊆ p) :
    avoid r p ↔ avoid r m ∧ avoid (r \ verts m) (p \ m) := by
  have rest := rest_perf hp sub
  have safe {e} (he : e ∈ p \ m) : e ⊆ r ↔ e ⊆ r \ verts m :=
      ⟨fun h x hx ↦ mem_sdiff.mpr ⟨h hx,
      (mem_sdiff.mp ((mem_edges.mp ((mem_perf.mp rest).1.1 he)).1 hx)).2⟩, fun h ↦
      h.trans sdiff_subset⟩
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (sub he), fun e he small ↦ h e (mem_sdiff.mp he).1 ((safe he).mpr small)⟩
  · rintro ⟨a, b⟩ e he
    by_cases hm : e ∈ m
    · exact a e hm
    · exact fun er ↦ b e (mem_sdiff.mpr ⟨he, hm⟩) ((safe (mem_sdiff.mpr ⟨he, hm⟩)).mp er)

private def emptyCount (s r : E) := ((perfect s).filter (avoid r)).card

private lemma singleton_verts (e : E) : verts {e} = e := by
  ext
  simp [verts]
-- With no real–real pairs left, every real label needs a distinct dummy partner.

private lemma blank_law {s r : E} (sub : r ⊆ s) {k} (eq : (s \ r).card = r.card + 2 * k) :
    emptyCount s r = (s \ r).card.descFactorial r.card * oddProd k := by
  classical
  generalize sz : r.card = a
  induction a generalizing s r with
  | zero =>
    have h := card_eq_zero.mp sz
    subst r
    have ok (p : F) (hp : p ∈ perfect s) : avoid ∅ p := by
      intro e he empty
      have c := (mem_edges.mp ((mem_perf.mp hp).1.1 he)).2
      rw [subset_empty.mp empty, card_empty] at c
      omega
    unfold emptyCount
    rw [filter_true_of_mem ok, perfect_count (by simpa using eq)]
    simp
  | succ a ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < r.card)
    let D := s \ r
    let R := r.erase x
    have row (y : ℕ) (hy : y ∈ s.erase x) :
        ((perfect s).filter (fun p ↦ avoid r p ∧ {x, y} ∈ p)).card =
        (if y ∈ D then (D.card - 1).descFactorial a * oddProd k else 0) := by
      obtain ⟨ne, ys⟩ := mem_erase.mp hy
      let e : E := {x, y}
      have g := sole (sub hx) ys (Ne.symm ne)
      by_cases d : y ∈ D
      · rw [ite_eq_left d]
        have yr := (mem_sdiff.mp d).2
        have good : avoid r {e} := by
          intro z hz
          obtain rfl := mem_singleton.mp hz
          exact fun small ↦ yr (small (by simp [e]))
        have id : (perfect s).filter (fun p ↦ avoid r p ∧ e ∈ p) = (perfect s).filter (fun p ↦
            {e} ⊆ p ∧ avoid (r \ e) (p \ {e})) := by
          apply filter_congr
          intro p hp
          by_cases inE : e ∈ p
          · have iff := avoid_remove (r := r) hp (singleton_subset_iff.mpr inE)
            rw [singleton_verts] at iff
            simp [singleton_subset_iff, inE, iff, good]
          · simp [inE]
        rw [id]
        have count := comp_count g (avoid (r \ e))
        rw [singleton_verts] at count
        rw [count]
        change emptyCount (s \ e) (r \ e) = _
        have red' : r \ e = R := by
          ext z
          by_cases h : z = y <;> simp [e, R, h, yr, and_comm]
        have pool' : (s \ e) \ (r \ e) = D.erase y := by
          ext z
          by_cases zx : z = x <;> by_cases zy : z = y <;> simp [e, D, zx, zy, hx, yr, ne]
        have bsize : (r \ e).card = a := by
          rw [red', card_erase_of_mem hx]
          omega
        have bsub : r \ e ⊆ s \ e := fun z hz ↦ mem_sdiff.mpr ⟨sub (mem_sdiff.mp hz).1,
            (mem_sdiff.mp hz).2⟩
        have u := ih bsub (by rw [pool', card_erase_of_mem d, bsize]; dsimp [D]; omega) bsize
        rw [u, pool', card_erase_of_mem d]
      · rw [ite_eq_right d, card_eq_zero]
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_, av, he⟩ := mem_filter.mp hp
        have yr : y ∈ r := by
          by_contra no
          exact d (mem_sdiff.mpr ⟨ys, no⟩)
        exact av _ he (insert_subset hx (singleton_subset_iff.mpr yr))
    rw [emptyCount, partner_sum (sub hx), sum_congr rfl row, ← sum_filter, sum_const, nsmul_eq_mul]
    have same : (s.erase x).filter (fun y ↦ y ∈ D) = D := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · exact And.right
      · intro h
        exact ⟨⟨fun e ↦ (mem_sdiff.mp h).2 (e ▸ hx), (mem_sdiff.mp h).1⟩, h⟩
    rw [same]
    change D.card * ((D.card - 1).descFactorial a * oddProd k) = D.card.descFactorial (a + 1) *
        oddProd k
    have bpos : 0 < D.card := by
      dsimp [D]
      omega
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero bpos.ne'
    rw [hb, Nat.succ_sub_one, Nat.succ_descFactorial_succ]
    simp only [Nat.succ_eq_add_one]
    ring

private lemma exact_set {n m} (hn : 2 ≤ n) (g : Good (labels n) m) (c1 : 1 ≤ m.card) :
    ((B n).filter (fun p ↦ red (labels n) p = m)).card = (n - 2).descFactorial (n - 2 * m.card) *
    oddProd (m.card - 1) := by
  classical
  let s := pool n
  let r := labels n
  let v := verts m
  have sub : v ⊆ r := contained g
  have good := bigger (within hn) g
  have eq : ((perfect s).filter (fun p ↦ red r p = m)) = ((perfect s).filter (fun p ↦ m ⊆ p ∧
      avoid (r \ v) (p \ m))) := by
    apply filter_congr
    intro p hp
    constructor
    · intro e
      have inc : m ⊆ p := e ▸ filter_subset ..
      refine ⟨inc, fun a ha ar ↦ (mem_sdiff.mp ha).2 (e ▸ mem_filter.mpr ⟨(mem_sdiff.mp ha).1,
          ar.trans sdiff_subset⟩)⟩
    · rintro ⟨inc, av⟩
      apply Subset.antisymm _ ((red_keep g p).mpr inc)
      intro a ha
      by_contra no
      have out := mem_sdiff.mpr ⟨(mem_filter.mp ha).1, no⟩
      have rs := rest_perf hp inc
      exact av a out (fun x hx ↦ mem_sdiff.mpr ⟨(mem_filter.mp ha).2 hx,
          (mem_sdiff.mp ((mem_edges.mp ((mem_perf.mp rs).1.1 out)).1 hx)).2⟩)
  change ((perfect s).filter _).card = _
  rw [eq, comp_count good]
  change emptyCount (s \ v) (r \ v) = _
  have rs : r \ v ⊆ s \ v := fun x hx ↦ mem_sdiff.mpr ⟨within hn (mem_sdiff.mp hx).1,
      (mem_sdiff.mp hx).2⟩
  have dd : (s \ v) \ (r \ v) = s \ r := by
    ext x
    simp only [Finset.mem_sdiff]
    have h : x ∈ v → x ∈ r := fun w ↦ sub w
    tauto
  have dsz : (s \ r).card = n - 2 := by
    rw [card_sdiff_of_subset (within hn)]
    dsimp [s, r, pool, labels]
    simp
    omega
  have rsz : (r \ v).card = n - 2 * m.card := by
    rw [card_sdiff_of_subset sub, used g]
    exact congrArg (·-2 * m.card) (card_range n)
  have le := card_le_card sub
  change (verts m).card ≤ (range n).card at le
  rw [used g, card_range] at le
  rw [blank_law rs (k := m.card - 1) (by rw [dd, dsz, rsz]; omega), rsz, dd, dsz]

private lemma match_count (s : E) (c : ℕ) :
    ((choices s).filter (fun m ↦ m.card = c)).card = s.card.choose (2 * c) * oddProd c := by
  classical
  let U := s.powersetCard (2 * c)
  have eq : (choices s).filter (fun m ↦ m.card = c) = U.biUnion perfect := by
    ext m
    constructor
    · intro h
      obtain ⟨g, e⟩ := mem_filter.mp h
      have a := mem_choices.mp g
      exact mem_biUnion.mpr ⟨verts m, mem_powersetCard.mpr ⟨contained a, by rw [used a, e]⟩,
          mem_perf.mpr ⟨⟨fun f p ↦ mem_edges.mpr ⟨endpoint p, (mem_edges.mp (a.1 p)).2⟩, a.2⟩, rfl⟩⟩
    · intro h
      obtain ⟨v, hv, p⟩ := mem_biUnion.mp h
      obtain ⟨g, e⟩ := mem_perf.mp p
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hv
      have u := used g
      rw [e, sz] at u
      exact mem_filter.mpr ⟨mem_choices.mpr (bigger sub g), by omega⟩
  rw [eq, card_biUnion]
  · rw [sum_congr rfl (g := fun _ ↦ oddProd c) (fun v h ↦ perfect_count (mem_powersetCard.mp h).2),
        sum_const, nsmul_eq_mul]
    dsimp [U]
    rw [card_powersetCard]
  · intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro m a b
    exact ne ((mem_perf.mp a).2.symm.trans (mem_perf.mp b).2)

private def mass (n c : ℕ) : ℝ := ((n.choose (2 * c) : ℝ) * oddProd c *
    (n - 2).descFactorial (n - 2 * c) * oddProd (c - 1)) / oddProd (n - 1)

private lemma counts {n c} (hn : 2 ≤ n) (hc : 1 ≤ c) :
    prob (A n) (fun l ↦ (reciprocal l).card = c) = mass n c := by
  let s := labels n
  let U := choices s
  have ha (l) (o : l ∈ A n) : reciprocal l ∈ U :=
      mem_choices.mpr (good_list l (fun e he ↦ (mem_order.mp o).2 ▸ List.mem_toFinset.mpr he))
  rw [sum_event _ _ U ha (fun m ↦ m.card = c)]
  have row (m) (hm : m ∈ U.filter (fun m ↦ m.card = c)) :
      prob (A n) (fun l ↦ reciprocal l = m) = ((n - 2).descFactorial (n - 2 * c) : ℝ) *
      oddProd (c - 1) / oddProd (n - 1) := by
    obtain ⟨v, e⟩ := mem_filter.mp hm
    rw [atom_eq hn, prob, exact_set hn (mem_choices.mp v) (by omega), e, B,
      perfect_count (show (pool n).card = 2 * (n - 1) from card_range _), Nat.cast_mul]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, match_count]
  dsimp [s, labels, mass]
  simp
  ring

private def avg (n : ℕ) (f : List E → ℝ) := (∑ l ∈ A n, f l) / ((A n).card : ℝ)

private def C (l : List E) := (reciprocal l).card

private lemma inside_law {n m} (g : Good (labels n) m) :
    prob (A n) (fun l ↦ m ⊆ reciprocal l) = w n m.card := by
  have v := survive g (filter_subset ..) (Subset.rfl : edges (labels n) ⊆ edges (labels n))
  rw [P, ← num_orders] at v
  simpa only [prob, A, cnt, labels, card_range] using v

private lemma binom_moment (n h : ℕ) :
    avg n (fun l ↦ ((C l).choose h : ℝ)) = (n.choose (2 * h) : ℝ) * oddProd h * w n h := by
  classical
  let s := labels n
  let U := (choices s).filter (fun m ↦ m.card = h)
  have row (l : List E) (hl : l ∈ A n) :
      ((C l).choose h : ℝ) = ∑ m ∈ U, if m ⊆ reciprocal l then 1 else 0 := by
    have g := good_list l (fun e he ↦ (mem_order.mp hl).2 ▸ List.mem_toFinset.mpr he)
    have eq : U.filter (fun m ↦ m ⊆ reciprocal l) = (reciprocal l).powersetCard h := by
      ext m
      simp only [U, mem_filter, mem_choices, mem_powersetCard]
      constructor
      · tauto
      · rintro ⟨sub, e⟩
        exact ⟨⟨smaller g sub, e⟩, sub⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, eq, card_powersetCard, mul_one]
    rfl
  unfold avg
  rw [sum_congr rfl row, sum_comm, sum_div]
  have col (m) (hm : m ∈ U) : (∑ l ∈ A n, if m ⊆ reciprocal l then (1 : ℝ) else 0) /
      ((A n).card : ℝ) = w n h := by
    obtain ⟨v, e⟩ := mem_filter.mp hm
    have z := inside_law (mem_choices.mp v)
    rw [prob, e] at z
    simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using z
  rw [sum_congr rfl col, sum_const, nsmul_eq_mul]
  dsimp [U, s]
  rw [match_count, Nat.cast_mul, labels, card_range]

private def mu (n : ℕ) : ℝ := (n : ℝ) * (n - 1) / (2 * (2 * n - 3))

private def var (n : ℕ) : ℝ := (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / (2 * (2 * n - 3) ^ 2 * (2 *
    n - 5))

private lemma mean (n : ℕ) : avg n (fun l ↦ (C l : ℝ)) = mu n := by
  have h := binom_moment n 1
  simp only [Nat.choose_one_right, Nat.reduceMul, w, oddProd, Nat.cast_zero, mul_zero,
    sub_zero] at h
  rw [h, Nat.cast_choose_two]
  unfold mu
  simp only [mul_inv_rev, div_eq_mul_inv]
  norm_num
  ring

private lemma choose4 (n : ℕ) : (n.choose 4 : ℝ) = (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / 24 := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num [Nat.choose]
  · have z := Nat.descFactorial_eq_factorial_mul_choose n 4
    have e := congrArg (Nat.cast (R := ℝ)) z
    norm_num [Nat.descFactorial_succ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤
        n), Nat.cast_sub (by omega : 3 ≤ n)] at e
    linarith only [e]

private lemma moment2 (n : ℕ) : avg n (fun l ↦ ((C l).choose 2 : ℝ)) = (n : ℝ) * (n - 1) * (n - 2) *
    (n - 3) / (8 * (2 * n - 3) * (2 * n - 5)) := by
  rw [binom_moment]
  norm_num [w, oddProd, choose4]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma avg_add (n : ℕ) (f g : List E → ℝ) :
    avg n (fun l ↦ f l + g l) = avg n f + avg n g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_mul (n : ℕ) (a : ℝ) (f : List E → ℝ) : avg n (fun l ↦ a * f l) = a * avg n f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

private lemma avg_const (n : ℕ) (a : ℝ) : avg n (fun _ ↦ a) = a := by
  have p : 0 < (A n).card := by
    rw [A, num_orders]
    exact Nat.factorial_pos _
  simp [avg, p.ne']

private lemma spread {n : ℕ} (hn : 4 ≤ n) : avg n (fun l ↦ ((C l : ℝ) - mu n) ^ 2) = var n := by
  have row (l : List E) : ((C l : ℝ) - mu n) ^ 2 = 2 * ((C l).choose 2 : ℝ) + ((1 - 2 * mu n) *
      (C l : ℝ) + (mu n) ^ 2) := by
    rw [Nat.cast_choose_two]
    ring
  simp_rw [row]
  rw [avg_add, avg_mul, avg_add, avg_mul, avg_const, mean, moment2 n]
  unfold var mu
  have z : (4 : ℝ) ≤ n := by
    exact_mod_cast hn
  have p : (2 * (n : ℝ) - 3) ≠ 0 := by
    linarith
  have q : (2 * (n : ℝ) - 5) ≠ 0 := by
    linarith
  field_simp
  ring

private lemma odd_factorial (c : ℕ) : oddProd c * (2 ^ c * c.factorial) = (2 * c).factorial := by
  induction c with
  | zero =>
    simp [oddProd]
  | succ c ih =>
    rw [oddProd, pow_succ, Nat.factorial_succ, show 2 * (c + 1) = 2 * c + 1 + 1 by omega,
      Nat.factorial_succ (2 * c + 1), Nat.factorial_succ (2 * c), ← ih]
    ring

private lemma one_mass {n} (hn : 2 ≤ n) : mass n 1 = (n.factorial : ℝ) / (2 * oddProd (n - 1)) := by
  have z := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) hn
  have e := congrArg (Nat.cast (R := ℝ)) z
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at e
  unfold mass
  norm_num only [Nat.reduceMul, Nat.reduceSub, oddProd, Nat.descFactorial_self, Nat.cast_one,
      mul_one]
  have nz : (0 : ℝ) < oddProd (n - 1) := Nat.cast_pos.mpr (odd_pos _)
  field_simp
  linear_combination e

private lemma rare_ratio {n c} (lo : 1 ≤ c) (fit : 2 * c ≤ n) :
    mass n c = mass n 1 * ((n - 2).descFactorial (2 * (c - 1)) : ℝ) / ((4 : ℝ) ^ (c - 1) *
    c.factorial * (c - 1).factorial) := by
  have a := Nat.choose_mul_factorial_mul_factorial fit
  have b := Nat.factorial_mul_descFactorial (show n - 2 * c ≤ n - 2 by omega)
  rw [show n - 2 - (n - 2 * c) = 2 * (c - 1) by omega] at b
  have d := Nat.factorial_mul_descFactorial (show 2 * (c - 1) ≤ n - 2 by omega)
  rw [show n - 2 - 2 * (c - 1) = n - 2 * c by omega] at d
  have A : (n.choose (2 * c) : ℝ) * (2 * c).factorial * (n - 2 * c).factorial = n.factorial := by
    exact_mod_cast a
  have B : ((2 * (c - 1)).factorial : ℝ) * (n - 2).descFactorial (n - 2 * c) =
      (n - 2).factorial := by
    exact_mod_cast b
  have D : ((n - 2 * c).factorial : ℝ) * (n - 2).descFactorial (2 * (c - 1)) =
      (n - 2).factorial := by
    exact_mod_cast d
  have odd (c : ℕ) : (oddProd c : ℝ) * (2 ^ c * (c.factorial : ℝ)) = (2 * c).factorial := by
    exact_mod_cast odd_factorial c
  rw [one_mass (by omega)]
  unfold mass
  rw [← A, ← odd c]
  rw [← odd (c - 1)] at B
  have power : (2 : ℝ) ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ', show c - 1 + 1 = c by omega]
  have four : (4 : ℝ) ^ (c - 1) = 2 ^ (c - 1) * 2 ^ (c - 1) := by
    rw [← mul_pow]
    norm_num
  have df : ((n - 2).descFactorial (n - 2 * c) : ℝ) * oddProd (c - 1) * (2 ^ (c - 1) *
      (c - 1).factorial) = ((n - 2 * c).factorial : ℝ) * (n - 2).descFactorial (2 * (c - 1)) := by
    rw [← D] at B
    linear_combination B
  have nz : (0 : ℝ) < oddProd (n - 1) := Nat.cast_pos.mpr (odd_pos _)
  rw [power, four]
  field_simp
  linear_combination (norm := ring_nf) (n.choose (2 * c) : ℝ) * oddProd c * df

private def deviation (n : ℕ) := avg n (fun l ↦ ((C l : ℝ) / n - 1 / 4) ^ 2)

private lemma square_id {n : ℕ} (hn : 4 ≤ n) :
    deviation n = var n / (n : ℝ) ^ 2 + (mu n / n - 1 / 4) ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a := ((n : ℝ) ^ 2)⁻¹
  let b := 2 * (mu n / n - 1 / 4) / n
  let c := (mu n / n - 1 / 4) ^ 2
  have row (l : List E) : ((C l : ℝ) / n - 1 / 4) ^ 2 = a * ((C l : ℝ) - mu n) ^ 2 + (b *
      (C l : ℝ) + (c - b * mu n)) := by
    dsimp [a, b, c]
    field_simp
    ring
  unfold deviation
  simp_rw [row]
  rw [avg_add, avg_mul, avg_add, avg_mul, avg_const, mean, spread hn]
  unfold a c
  ring

private lemma mu_lim : Tendsto (fun n : ℕ ↦ mu n / n) atTop (𝓝 (1 / 4 : ℝ)) := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have a := (tendsto_const_nhds (x := (1 : ℝ))).sub inv
  have b := ((tendsto_const_nhds (x := (2 : ℝ))).sub (inv.const_mul 3)).const_mul 2
  norm_num at a b
  have z := a.div b (by norm_num)
  apply z.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  change (1 - (n : ℝ)⁻¹) / (2 * (2 - 3 * (n : ℝ)⁻¹)) = _
  unfold mu
  have h : (4 : ℝ) ≤ n := by
    exact_mod_cast hn
  field_simp

private lemma var_lim : Tendsto (fun n : ℕ ↦ var n / n ^ 2) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  all_goals filter_upwards [eventually_ge_atTop 5] with n hn
  all_goals have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  · have a : 0 ≤ (n : ℝ) - 1 := by
      linarith
    have b : 0 ≤ (n : ℝ) - 2 := by
      linarith
    have c : 0 ≤ (n : ℝ) - 3 := by
      linarith
    have d : 0 ≤ 2 * (n : ℝ) - 5 := by
      linarith
    unfold var
    positivity
  · unfold var
    have a : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
      linarith
    have b : (0 : ℝ) < 2 * (n : ℝ) - 5 := by
      linarith
    have N : (0 : ℝ) < n := by
      linarith
    have bd : (n : ℝ) * (n - 1) * (n - 2) * (n - 3) ≤ (n : ℝ) * n * n * n := by
      gcongr <;> linarith
    have lo : (n : ℝ) * n * n ≤ (2 * (n : ℝ) - 3) * (2 * n - 3) * (2 * n - 5) := by
      gcongr <;> linarith
    rw [div_div, div_le_div_iff₀ (by positivity) N]
    apply le_trans (mul_le_mul_of_nonneg_right bd N.le) _
    nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg (n : ℝ)),
        mul_nonneg (mul_nonneg (mul_nonneg a.le a.le) b.le) (sq_nonneg (n : ℝ))]

private lemma concentration : Tendsto deviation atTop (𝓝 0) := by
  have z := var_lim.add ((mu_lim.sub_const (1 / 4 : ℝ)).pow 2)
  norm_num at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (square_id hn).symm

private lemma stir_identity {m : ℕ} (hm : 0 < m) :
    Stirling.stirlingSeq m ^ 2 / Stirling.stirlingSeq (2 * m) = (4 : ℝ) ^ m *
    (m.factorial : ℝ) ^ 2 / (((2 * m).factorial : ℝ) * Real.sqrt m) := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
  unfold Stirling.stirlingSeq
  push_cast
  rw [show 2 * (2 * (m : ℝ)) = 4 * m by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [show 2 * (m : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring, pow_mul, pow_two (2 *
    ((m : ℝ) / Real.exp 1)), mul_pow, mul_pow]
  rw [div_pow, mul_pow, sq, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
  field_simp [Real.exp_ne_zero, pos.ne', (Real.sqrt_pos.mpr pos).ne']
  have z := Real.sq_sqrt pos.le
  exact z

private lemma shift1 {n : ℕ} (hn : 2 ≤ n) :
    mass n 1 * (2 : ℝ) ^ n / ((n : ℝ) * Real.sqrt (n - 1 : ℕ)) = Stirling.stirlingSeq (n - 1) ^ 2 /
    Stirling.stirlingSeq (2 * (n - 1)) := by
  obtain ⟨m, h⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  subst n
  rw [Nat.succ_sub_one, stir_identity (by omega), one_mass hn, Nat.factorial_succ, show m + 1 - 1 =
    m by omega, pow_succ]
  push_cast
  have e : (oddProd m : ℝ) * (2 ^ m * (m.factorial : ℝ)) = (2 * m).factorial := by
    exact_mod_cast odd_factorial m
  rw [← e, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
  have p : (0 : ℝ) < oddProd m := Nat.cast_pos.mpr (odd_pos m)
  field_simp

private lemma rare_lim : Tendsto (fun n : ℕ ↦ mass n 1 * (2 : ℝ) ^ n / ((n : ℝ) *
    Real.sqrt n)) atTop (𝓝 (Real.sqrt Real.pi)) := by
  let f (n : ℕ) := n - 1
  have ft : Tendsto f atTop atTop := tendsto_sub_atTop_nat 1
  have dbl : Tendsto (fun n ↦ 2 * f n) atTop atTop :=
      tendsto_atTop.mpr (fun b ↦ (ft.eventually_ge_atTop b).mono (fun i hi ↦ by omega))
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have p := Real.sqrt_pos.mpr Real.pi_pos
  have z := ((h.comp ft).pow 2).div (h.comp dbl) p.ne'
  rw [pow_two, mul_div_cancel_right₀ _ p.ne'] at z
  have rat : Tendsto (fun n : ℕ ↦ ((f n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have q := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at q
    apply q.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [f]
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  have sq := Real.continuous_sqrt.continuousAt.tendsto.comp rat
  change Tendsto (fun n : ℕ ↦ Real.sqrt ((f n : ℝ) / n)) _ (𝓝 (Real.sqrt 1)) at sq
  rw [Real.sqrt_one] at sq
  have u := z.mul sq
  rw [mul_one] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (Stirling.stirlingSeq (n - 1) ^ 2 / Stirling.stirlingSeq (2 * (n - 1))) *
      Real.sqrt (((n - 1 : ℕ) : ℝ) / n) = _
  rw [← shift1 hn, Real.sqrt_div (Nat.cast_nonneg _)]
  have hp : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  field_simp

private lemma fixed_lim (c : ℕ) (lo : 1 ≤ c) :
    Tendsto (fun n : ℕ ↦ mass n c * (2 : ℝ) ^ n / ((n : ℝ) ^ (2 * (c - 1)) * n * Real.sqrt n)) atTop
    (𝓝 (Real.sqrt Real.pi / ((4 : ℝ) ^ (c - 1) * c.factorial * (c - 1).factorial))) := by
  have fall (k : ℕ) : Tendsto (fun n : ℕ ↦ ((n - 2).descFactorial k : ℝ) /
      (n : ℝ) ^ k) atTop (𝓝 1) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have fac := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat
          (k + 2 : ℝ))
      rw [sub_zero] at fac
      have z := ih.mul fac
      rw [mul_one] at z
      apply z.congr'
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      rw [Nat.descFactorial_succ, pow_succ, show n - 2 - k = n - (k + 2) by omega, Nat.cast_mul,
        Nat.cast_sub hn]
      push_cast
      have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
  have z := (rare_lim.mul (fall (2 * (c - 1)))).div_const ((4 : ℝ) ^ (c - 1) * c.factorial *
      (c - 1).factorial)
  rw [mul_one] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop (2 * c)] with n hn
  rw [rare_ratio lo hn]
  ring

private lemma covered {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    x.val ∈ verts (reciprocal o.val) ↔ neighbor hn o (neighbor hn o x) = x := by
  rw [← return_iff hn o x]
  constructor
  · intro h
    obtain ⟨e, hm, xe⟩ := mem_biUnion.mp h
    have f := ((rec_iff o.val e (valid o).1).mp hm).2 x.val xe
    have eq := Option.some.inj ((pick hn o x).2.symm.trans f)
    change ({x.val, (neighbor hn o x).val} : E) ∈ _
    rw [eq]
    exact hm
  · intro h
    exact endpoint h (mem_insert_self ..)
-- A vertex supplies one edge incidence in its chosen direction. The only duplicate
-- undirected edges are the reciprocal pairs, exactly once per component.

private lemma forest_proof {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) : (graph hn o).IsAcyclic := by
  classical
  let G := graph hn o
  let f := neighbor hn o
  let M := reciprocal o.val
  have g : Good (labels n) M := good_list o.val (fun e he ↦ (valid o).2 ▸ List.mem_toFinset.mpr he)
  have nod (x) : f x ≠ x := (pick hn o x).1.symm
  let D := fun x y : Fin n ↦ if f x = y then (1 : ℤ) else 0
  have row (x y : Fin n) : (if G.Adj x y then (1 : ℤ) else 0) = D x y + D y x - (if f x = y ∧ f y =
      x then 1 else 0) := by
    have adj : G.Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := Iff.rfl
    simp only [adj]
    by_cases eq : x = y <;> by_cases a : f x = y <;> by_cases b : f y = x <;> simp_all [D]
  have both (x) : (∑ y, if f x = y ∧ f y = x then (1 : ℤ) else 0) = if f (f x) =
      x then 1 else 0 := by
    rw [sum_eq_single (f x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have darts : (∑ x, ∑ y, if G.Adj x y then (1 : ℤ) else 0) = 2 * (Nat.card G.edgeSet : ℤ) := by
    let e : {p : Fin n × Fin n // G.Adj p.1 p.2} ≃ G.Dart :=
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.toProd, p.adj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have z := Fintype.card_congr e
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, G.dart_card_eq_twice_card_edges,
      ← card_edgeSet] at z
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast z
  have total : (∑ x, ∑ y, D x y) = (n : ℤ) := by
    simp [D]
  let V := verts M
  let e : {x : Fin n // f (f x) = x} ≃ ↥V :=
      ⟨fun x ↦ ⟨x.val.val, (covered hn o x).mpr x.2⟩, fun x ↦ ⟨⟨x.val,
      mem_range.mp (contained g x.2)⟩, (covered hn o _).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have c := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_subtype, card_filter] at c
  have c' : (∑ x, if f (f x) = x then (1 : ℤ) else 0) = 2 * (M.card : ℤ) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← used g]
    exact_mod_cast c
  simp_rw [row, sum_sub_distrib, sum_add_distrib, both] at darts
  rw [total, sum_comm (f := fun x y ↦ D y x), total, c'] at darts
  obtain ⟨F, le, ac, r⟩ := G.exists_isAcyclic_reachable_eq_le
  have comp : Nat.card F.ConnectedComponent = M.card := by
    change Nat.card (Quot F.Reachable) = _
    rw [r]
    exact components hn o
  have z := ac.ncard_edgeSet_add_card_connectedComponent
  have countF : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [← card_edgeSet, ← Nat.card_eq_fintype_card]; rfl
  rw [comp, Nat.card_fin, countF] at z
  rw [Nat.card_eq_fintype_card, card_edgeSet] at darts
  have sub : F.edgeFinset ⊆ G.edgeFinset := by
    intro a ha
    exact mem_edgeFinset.mpr (edgeSet_mono le (mem_edgeFinset.mp ha))
  have eq := eq_of_subset_of_card_le sub (by omega)
  have same : F = G := by
    apply le_antisymm le
    intro x y h
    exact mem_edgeFinset.mp (eq.symm ▸ mem_edgeFinset.mpr h : s(x, y) ∈ F.edgeFinset)
  change G.IsAcyclic
  rw [← same]
  exact ac

/-- **Auxiliary perfect matchings.** For $n\ge 2$, the first $n$ labels are real and the
last $n-2$ are dummy labels. For $n<2$ the formal pool is empty. Each outcome partitions
its pool into unordered pairs.

Source: comparison constructed here for the model of Frieze–Karoński (authors' PDF dated
14 December 2026) [§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public def auxiliary (n : ℕ) : Finset (Finset (Finset ℕ)) := B n

/-- **Perfect matching criterion.** All edges have two endpoints, are pairwise
disjoint, and cover the full auxiliary pool. No orientation or pair ordering is sampled.

Source: derived here for the [§22.4 model](https://www.math.cmu.edu/~af1p/Book.pdf) of
Frieze–Karoński (authors' PDF dated 14 December 2026). -/
public theorem mem_auxiliary (n : ℕ) (m : Finset (Finset ℕ)) :
    m ∈ auxiliary n ↔ (∀ e ∈ m, e ⊆ range (2 * (n - 1)) ∧ e.card = 2) ∧
    (m : Set (Finset ℕ)).PairwiseDisjoint id ∧ m.biUnion id = range (2 * (n - 1)) := by
  change m ∈ perfect _ ↔ _
  rw [mem_perf]
  constructor
  · rintro ⟨⟨g, d⟩, v⟩
    exact ⟨fun e he ↦ mem_edges.mp (g he), d, v⟩
  · rintro ⟨g, d, v⟩
    exact ⟨⟨fun e he ↦ mem_edges.mpr (g e he), d⟩, v⟩

/-- **Reciprocal edges test.** Both endpoints of a reciprocal edge choose it first;
conversely this condition on an edge is enough for membership.

Source: derived for the Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4 model](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem reciprocal_iff {n} (o : ↥(edgeOrders n)) (e : Finset ℕ) :
    e ∈ reciprocal o.val ↔ e ∈ o.val ∧ ∀ x ∈ e, firstEdge o.val x = some e :=
    rec_iff o.val e (valid o).1

/-- **Structure of the chosen graph.** It is a forest; its components are counted
by reciprocal pairs, not by their endpoints. Iterating the chosen neighbor from any label
reaches a two-cycle; the whole forest is not itself an auxiliary matching.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem component_structure {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) :
    (graph hn o).IsAcyclic ∧ Nat.card (graph hn o).ConnectedComponent = (reciprocal o.val).card ∧
      ∀ x : Fin n, ∃ j : ℕ,
        let u := (neighbor hn o)^[j] x
        neighbor hn o (neighbor hn o u) = u := by
  refine ⟨forest_proof hn o, components hn o, fun x ↦ ?_⟩
  obtain ⟨j, h⟩ := ends hn o x
  exact ⟨j, (return_iff hn o _).mp h⟩


private lemma card_test {X} (s : Finset X) (P : X → Prop) [DecidablePred P] :
    Nat.card {x : s // P x.val} = (s.filter P).card := by
  let e : {x : s // P x.val} ≃ ↥(s.filter P) :=
      ⟨fun x ↦ ⟨x.1.1, mem_filter.mpr ⟨x.1.2, x.2⟩⟩, fun x ↦ ⟨⟨x.1, (mem_filter.mp x.2).1⟩,
      (mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma law_pr (n : ℕ) (P : List E → Prop) [DecidablePred P] :
    probability (fun o : ↥(edgeOrders n) ↦ P o.val) = prob (A n) P := by
  unfold probability
  rw [card_test (edgeOrders n) P]
  rfl

private lemma law_avg (n : ℕ) (f : List E → ℝ) :
    expectation (fun o : ↥(edgeOrders n) ↦ f o.val) = avg n f := by
  unfold expectation avg
  rw [Finset.sum_coe_sort]
  rfl

private lemma prob_eq {n} {P Q : ↥(edgeOrders n) → Prop} (e : ∀ x, P x ↔ Q x) :
    probability P = probability Q := congrArg probability (funext fun x ↦ propext (e x))

/-- **Law of the entire labeled mutual-pair set.** Any test of the mutual pairs has
the same probability as the identical test on the real–real edges of the auxiliary
uniform perfect matching. The comparison concerns pairs, not the rest of the forest.

Source: the matching identity is derived here for the
[§22.4 random-link model](https://www.math.cmu.edu/~af1p/Book.pdf) of Frieze–Karoński (authors'
PDF dated 14 December 2026). -/
public theorem matching_law {n} (hn : 2 ≤ n) (Q : Finset (Finset ℕ) → Prop) :
    probability (fun o : ↥(edgeOrders n) ↦ Q (reciprocal o.val)) = (Nat.card {p : ↥(auxiliary n) //
    Q (p.val.filter (· ⊆ range n))} : ℝ) / (auxiliary n).card := by
  classical
  rw [law_pr n (fun l ↦ Q (reciprocal l)), property_law hn Q, card_test (auxiliary n) (fun p ↦
    Q (p.filter (· ⊆ range n)))]
  rfl

private lemma odd_product (k : ℕ) : (oddProd k : ℝ) = ∏ i ∈ range k, (2 * i + 1 : ℝ) := by
  induction k with
  | zero =>
    simp [oddProd]
  | succ k ih =>
    rw [oddProd, Nat.cast_mul, ih, prod_range_succ]
    push_cast
    ring

/-- **Prescribed disjoint pairs.** The inclusion probability for $h$ specified
pairs is the ratio of two odd products, i.e. the reciprocal of
$(2n-3)(2n-5)\cdots(2n-2h-1)$. This includes the empty specification.

Source: derived for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem prescribed_pairs {n} (hn : 2 ≤ n) (m : Finset (Finset ℕ))
    (valid : ∀ e ∈ m, e ⊆ range n ∧ e.card = 2)
    (dis : (m : Set (Finset ℕ)).PairwiseDisjoint id) :
    probability (fun o : ↥(edgeOrders n) ↦ m ⊆ reciprocal o.val) =
      (∏ i ∈ range (n - 1 - m.card), (2 * i + 1 : ℝ)) / ∏ i ∈ range (n - 1), (2 * i + 1 : ℝ) := by
  have g : Good (labels n) m := ⟨fun e h ↦ mem_edges.mpr (valid e h), dis⟩
  have le := card_le_card (contained g)
  rw [used g, labels, card_range] at le
  rw [law_pr n (fun l ↦ m ⊆ reciprocal l), inside_law g, w_eq hn le, odd_product, odd_product]

/-- **Component-count atoms.** Give $k$ real disjoint pairs, send every other real
label to a different dummy label, and pair the remaining $2k-2$ dummies. This counts
all matchings giving the atom without an independence assumption on the vertices.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem component_mass {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    probability (fun o : ↥(edgeOrders n) ↦ Nat.card (graph hn o).ConnectedComponent = k) =
    ((n.choose (2 * k) : ℝ) * (∏ i ∈ range k, (2 * i + 1 : ℝ)) * (n - 2).descFactorial (n - 2 * k) *
        (∏ i ∈ range (k - 1), (2 * i + 1 : ℝ))) / (∏ i ∈ range (n - 1), (2 * i + 1 : ℝ)) := by
  simp_rw [components]
  rw [law_pr n (fun l ↦ (reciprocal l).card = k), counts hn hk]
  unfold mass
  rw [odd_product, odd_product, odd_product]

/-- **Mean number of components.** A particular edge is cheapest at both endpoints
with probability $1/(2n-3)$.

Source: derived for the Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4 model](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem component_mean {n : ℕ} (hn : 2 ≤ n) :
    expectation (fun o : ↥(edgeOrders n) ↦ (Nat.card (graph hn o).ConnectedComponent : ℝ)) =
    (n : ℝ) * (n - 1) / (2 * (2 * n - 3)) := by
  simp_rw [components]
  exact (law_avg n _).trans (mean n)

/-- **Variance of the component count.** Disjoint prescribed pairs have a joint
inclusion probability different from the product of the individual probabilities.

Source: derived for the [§22.4 model](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem component_variance {n : ℕ} (hn : 4 ≤ n) :
    expectation (fun o : ↥(edgeOrders n) ↦
      ((Nat.card (graph (by omega : 2 ≤ n) o).ConnectedComponent : ℝ) -
        (n : ℝ) * (n - 1) / (2 * (2 * n - 3))) ^ 2) =
      (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / (2 * (2 * n - 3) ^ 2 * (2 * n - 5)) := by
  simp_rw [components]
  exact (law_avg n _).trans (spread hn)

/-- **Component density in mean square.** The number of weak components divided by
the number of labels converges to one quarter in mean square.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem component_density :
    Tendsto (fun n : ℕ ↦ expectation (fun o : ↥(edgeOrders (n + 2)) ↦
      ((Nat.card (graph (by omega : 2 ≤ n + 2) o).ConnectedComponent : ℝ) / (n + 2 : ℝ) -
        1 / 4) ^ 2)) atTop (𝓝 0) := by
  have z := concentration.comp (tendsto_add_atTop_nat 2)
  apply z.congr
  intro n
  simp_rw [components]
  rw [law_avg (n + 2) (fun l ↦ (((reciprocal l).card : ℝ) / (n + 2 : ℝ) - 1 / 4) ^ 2)]
  simp [deviation, C]

private lemma conn_mass {n} (hn : 2 ≤ n) :
    probability (fun o ↦ (graph hn o).Connected) = mass n 1 := by
  rw [prob_eq (P := fun o ↦ (graph hn o).Connected) (Q := fun o ↦ (reciprocal o.val).card =
    1) (connected hn), law_pr n (fun l ↦ (reciprocal l).card = 1), counts hn (by decide)]

/-- **Sharp connectivity probability.** Among the auxiliary pairings exactly $n!/2$
have one real–real edge; the denominator is $(2n-3)!!$. In particular this refines
the qualitative nonconnectivity with high probability for one nearest neighbor.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[Theorem 22.18](https://www.math.cmu.edu/~af1p/Book.pdf) for the qualitative conclusion; the exact
probability and rate are derived here. -/
public theorem connectivity {n} (hn : 2 ≤ n) :
    probability (fun o ↦ (graph hn o).Connected) =
      (n.factorial : ℝ) / (2 * (2 * n - 3).doubleFactorial) := by
  have e (k : ℕ) : oddProd (k + 1) = (2 * k + 1).doubleFactorial := by
    induction k with
    | zero =>
      rfl
    | succ k ih =>
      rw [oddProd, ih, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two]
  rw [conn_mass hn, one_mass hn, show n - 1 = n - 2 + 1 by omega, e, show 2 * (n - 2) + 1 = 2 *
    n - 3 by omega]

/-- **Connectivity equivalent.** The probability of one connected component is
asymptotic to $\sqrt\pi\,n^{3/2}2^{-n}$, with no claim here for two or more choices per label.

Source: the equivalent is derived for the Frieze–Karoński (authors' PDF dated 14 December 2026)
[Theorem 22.18 model](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem connectivity_limit :
    Tendsto (fun n : ℕ ↦ probability (fun o ↦ (graph (by omega : 2 ≤ n + 2) o).Connected) *
      2 ^ (n + 2) / ((n + 2 : ℝ) * Real.sqrt (n + 2 : ℝ))) atTop (𝓝 (Real.sqrt Real.pi)) := by
  have z := rare_lim.comp (tendsto_add_atTop_nat 2)
  apply z.congr
  intro n
  rw [conn_mass]
  simp

/-- **Each fixed positive component count.** Distinguish the exponentially rare
fixed-count regime from the typical linear number of components. The leading constants
for different fixed counts need the extra falling-factorial ratio, not just an exponential rate.

Source: derived here from the [§22.4 random-link model](https://www.math.cmu.edu/~af1p/Book.pdf) of
Frieze–Karoński (authors' PDF dated 14 December 2026). -/
public theorem fixed_count_limit {c} (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ ↦ probability (fun o : ↥(edgeOrders (n + 2)) ↦
        Nat.card (graph (by omega : 2 ≤ n + 2) o).ConnectedComponent = c) * 2 ^ (n + 2) /
      ((n + 2 : ℝ) ^ (2 * (c - 1)) * (n + 2 : ℝ) * Real.sqrt (n + 2 : ℝ))) atTop
      (𝓝 (Real.sqrt Real.pi / (4 ^ (c - 1) * c.factorial * (c - 1).factorial : ℝ))) := by
  have z := (fixed_lim c hc).comp (tendsto_add_atTop_nat 2)
  apply z.congr
  intro n
  simp_rw [components]
  rw [law_pr (n + 2) (fun l ↦ (reciprocal l).card = c), counts (by omega) hc]
  simp

/-- **Recognizing a valid order.** It lists all two-element subsets of the label set
once, permitting direct enumeration without evaluating an abstract probability.

Source: finite edge-order model of Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem mem_edgeOrders {n} (l : List (Finset ℕ)) :
    l ∈ edgeOrders n ↔ l.Nodup ∧ l.toFinset = (range n).powersetCard 2 := mem_order

/-- **Chosen endpoint realizes the lowest incident cost.** Its label differs from
the source; a mutual pair is exactly a double application returning to the source.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem neighbor_spec {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x : Fin n) :
    x ≠ neighbor hn o x ∧ firstEdge o.val x.val = some {x.val, (neighbor hn o x).val} ∧ (({x.val,
    (neighbor hn o x).val} : Finset ℕ) ∈ reciprocal o.val ↔ neighbor hn o (neighbor hn o x) = x) :=
    ⟨(pick hn o x).1, (pick hn o x).2, return_iff ..⟩

/-- **One mutual pair in each component.** Two labels are weakly connected exactly
when their forward paths reach endpoints of the same mutual edge. Equality here is
of unordered pairs, so the two endpoints do not describe different components.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem reachable_iff {n} (hn : 2 ≤ n) (o : ↥(edgeOrders n)) (x y : Fin n) :
    (graph hn o).Reachable x y ↔ ∃ (e : Finset ℕ), e ∈ reciprocal o.val ∧ ∃ i j : ℕ,
    let u := (neighbor hn o)^[i] x
    let v := (neighbor hn o)^[j] y
    {u.val, (neighbor hn o u).val} = e ∧ {v.val, (neighbor hn o v).val} = e := by
  rw [reach_sink]
  constructor
  · intro h
    exact ⟨sink hn o x, sink_mem .., stopAt hn o x, stopAt hn o y, rfl, h.symm⟩
  · rintro ⟨e, mem, i, j, a, b⟩
    change coreEdge hn o (_^[i] x) = e at a
    change coreEdge hn o (_^[j] y) = e at b
    exact ((fixed_sink hn o x (k := i) (a.symm ▸ mem)).trans a).trans (((fixed_sink hn o y (k :=
        j) (b.symm ▸ mem)).trans b).symm)

/-- **Overlapping specifications.** A request for two touching
distinct mutual edges has probability zero because a vertex has only one first choice.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem overlapping_pairs {n} (e f : Finset ℕ) (ne : e ≠ f) (meet : ¬ Disjoint e f) :
    probability (fun o : ↥(edgeOrders n) ↦ e ∈ reciprocal o.val ∧ f ∈ reciprocal o.val) = 0 := by
  classical
  rw [law_pr n (fun l ↦ e ∈ reciprocal l ∧ f ∈ reciprocal l)]
  unfold prob
  rw [filter_false_of_mem]
  · simp
  · intro l hl h
    have g := good_list l (fun a ha ↦ (mem_order.mp hl).2 ▸ List.mem_toFinset.mpr ha)
    exact meet (g.2 h.1 h.2 ne)

/-- **Finite ratio to connectivity for a fixed count.** Each additional component
changes both the power and the constant in the rare tail. Only feasible counts enter
this ratio.

Source: derived here for Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public theorem mass_relative_to_connected {n c} (lo : 1 ≤ c) (fit : 2 * c ≤ n) :
    probability (fun o : ↥(edgeOrders n) ↦
      Nat.card (graph (by omega : 2 ≤ n) o).ConnectedComponent = c) =
      probability (fun o ↦ (graph (by omega : 2 ≤ n) o).Connected) * (n - 2).descFactorial (2 *
          (c - 1)) / ((4 : ℝ) ^ (c - 1) * c.factorial * (c - 1).factorial) := by
  simp_rw [components]
  rw [law_pr n (fun l ↦ (reciprocal l).card = c), counts (by omega) lo, conn_mass]
  exact rare_ratio lo fit

end MathlibExt.Probability.RandomLinkMutualNeighbors
