/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max

/-!
# Shortest partner-switch paths in bipartite matching spaces

A board is a relation between named left and right vertices. Hold this board fixed and
switch two matched partners only if the two new edges are on the board. This does not
rewire the underlying graph. If there are finitely many rows, a Γ-free ordering allows the first
disagreement to be corrected from one end or the other while splitting a cycle of the relative
permutation.

For finitely many rows, the certified word uses the endpoint bijections and vertex orders alone. Its
validity on a fixed host follows from the Gamma-free hypothesis; without that hypothesis the answer
can be too short or the states may even lie in different components. -/

namespace SimpleGraph.MatchingSwitch

open Equiv MetaMathlibExt Finset
variable {I J : Type*} (B : I → J → Prop)

/-- **Perfect matching in a bipartite board.** A state assigns each left vertex an allowed
right partner, bijectively. The two vertex types may have different names.

Source: M. Dyer, M. Jerrum and H. Müller, [*On the switch Markov chain for perfect matchings*, §1.3, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4),
for the permutation model. -/
public abbrev State := {p : I ≃ J // ∀ i, B i (p i)}

/-- **Partner-switch graph on perfect matchings.** Two feasible matchings are adjacent
when they differ by exchanging the partners of two distinct left vertices. Holds are not
edges; both the old and new assignments must be feasible in the same board.

Source: Dyer, Jerrum and Müller, [§1.3, switch moves, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4). -/
@[expose] public def switchGraph [DecidableEq I] : SimpleGraph (State B) where
  Adj p q := ∃ a b : I, a ≠ b ∧ q.val = (swap a b).trans p.val
  symm := ⟨by
    rintro p q ⟨a, b, ne, eq⟩; refine ⟨a, b, ne, ?_⟩; ext i; rw [eq]; simp⟩
  loopless := ⟨by
    rintro p ⟨a, b, ne, h⟩; have e := congrArg (fun f : I ≃ J => f a) h
    exact ne (p.val.injective (by simpa using e))⟩

/-- **Gamma-free ordering of a bipartite board.** Whenever two increasing rows and two
increasing columns have their northwest, northeast and southwest entries present, their
southeast entry is present as well. This is a hypothesis on the given orders.

Source: Lubiw's presentation criterion as stated in Dyer, Jerrum and Müller,
[Theorem 1, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6). -/
@[expose] public def GammaFree [LT I] [LT J] : Prop := ∀ ⦃a b : I⦄ ⦃u v : J⦄, a < b → u < v →
  B a u → B a v → B b u → B b v

variable {B}
private abbrev rel (p q : State B) : Perm I := p.val.trans q.val.symm

/-- **Cycle deficit between two matchings.** Subtract from the number of left vertices
the number of cycles of $q^{-1}p$, including every fixed vertex as a one-cycle.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for switches on feasible permutations. The cycle deficit here sharpens their distance bound. -/
@[expose] public noncomputable def deficit [Fintype I] (p q : State B) : ℕ :=
  Fintype.card I - cycleQuotientCount (p.val.trans q.val.symm)

private lemma rel_symm (p q : State B) : rel q p = (rel p q)⁻¹ := rfl
private lemma deficit_symm [Fintype I] (p q : State B) : deficit p q = deficit q p := by
  unfold deficit; rw [show q.val.trans p.val.symm = _ from rel_symm p q, cycleQuotientCount_inv]
private lemma deficit_self [Fintype I] (p : State B) : deficit p p = 0 := by
  have e : rel p p = 1 := Equiv.ext (fun i => p.val.symm_apply_apply i)
  change _ - cycleQuotientCount (rel p p) = _; rw [e, cycleQuotientCount_one, Nat.sub_self]

private lemma step_count [Fintype I] [DecidableEq I] {p s : State B} (q : State B)
    {a b : I} (ne : a ≠ b) (eq : s.val = (swap a b).trans p.val) :
    if (rel p q).SameCycle a b then deficit s q + 1 = deficit p q
    else deficit p q + 1 = deficit s q := by
  classical
  have e : rel s q = rel p q * swap a b := by ext i; simp [rel, eq, Equiv.Perm.mul_apply]
  have n := cycleQuotientCount_le_card (rel p q); have m := cycleQuotientCount_le_card (rel s q)
  change ite _ (_ - cycleQuotientCount (rel s q) + 1 = _ - cycleQuotientCount (rel p q)) _
  rw [e] at m; split_ifs with same
  · have count := cycleQuotientCount_mul_swap_of_sameCycle ne same; rw [e, count]; omega
  · have count := cycleQuotientCount_swap_mul_of_not_sameCycle (σ := (rel p q)⁻¹) (x := a) (y := b)
      (fun h => same (Equiv.Perm.sameCycle_inv.mp h))
    rw [← Equiv.swap_inv, ← mul_inv_rev, cycleQuotientCount_inv] at count
    change _ - cycleQuotientCount (rel p q) + 1 = _ - cycleQuotientCount (rel s q)
    rw [e]; simp only [cycleQuotientCount_inv] at count; omega

private lemma dichotomy [Fintype I] [DecidableEq I] {p s : State B}
    (adj : (switchGraph B).Adj p s) (q : State B) :
    deficit s q + 1 = deficit p q ∨ deficit p q + 1 = deficit s q := by
  classical
  obtain ⟨a, b, ne, eq⟩ := adj; have h := step_count q ne eq
  split_ifs at h <;> simp [h]

/-- **Cycle lower bound and parity of every legal switch walk.** Its length is the
endpoint cycle deficit plus an even nonnegative number. This holds on every bipartite
board with a finite row set, without a forbidden-submatrix or connectivity assumption.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the switch graph. For unrestricted bipartite degree realizations see Erdős, Király and Miklós,
[Theorem 3.6 and §4, pp. 10, 13](https://arxiv.org/pdf/1205.2842v3#page=13);
The specialization to perfect matchings on a restricted board, and the parity statement, are not
stated there and are proved here. -/
public theorem length_eq_deficit_add_twice [Fintype I] [DecidableEq I] {p q : State B}
    (w : (switchGraph B).Walk p q) : ∃ k : ℕ, w.length = deficit p q + 2 * k := by
  induction w with
  | nil => exact ⟨0, by simp [deficit_self]⟩
  | @cons p s q edge w ih =>
    obtain ⟨k, h⟩ := ih; rcases dichotomy edge q with down | up
    · exact ⟨k, by rw [Walk.length_cons, h]; omega⟩
    · exact ⟨k + 1, by rw [Walk.length_cons, h]; omega⟩

private lemma improve [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    (p q : State B) (i : I) (low : q.val i < p.val i) (first : ∀ j < i, p.val j = q.val j) :
    ∃ s : State B, i ≠ p.val.symm (q.val i) ∧ s.val = (swap i (p.val.symm (q.val i))).trans p.val ∧
      deficit s q + 1 = deficit p q := by
  let j := p.val.symm (q.val i)
  have forward : p.val j = q.val i := p.val.apply_symm_apply _
  have ij : i < j := by
    by_contra! le; rcases le.eq_or_lt with e | e
    · exact low.ne (e ▸ forward).symm
    · exact e.ne (q.val.injective ((first j e).symm.trans forward))
  have switchable : B j (p.val i) := free ij low (q.prop i) (p.prop i) (forward ▸ p.prop j)
  let t := (swap i j).trans p.val
  have ok (k : I) : B k (t k) := by
    by_cases a : k = i
    · subst k; simpa [t, forward] using q.prop i
    by_cases b : k = j
    · subst k; simpa [t] using switchable
    · simpa [t, swap_apply_of_ne_of_ne a b] using p.prop k
  let s : State B := ⟨t, ok⟩
  have eq : (rel p q) j = i := by
    change q.val.symm (p.val j) = i; rw [forward, q.val.symm_apply_apply]
  have same : (rel p q).SameCycle i j := by
    rw [← eq]; exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have down := step_count (p := p) (s := s) q ij.ne rfl
  exact ⟨s, ij.ne, rfl, by simpa only [ite_eq_left same] using down⟩

private lemma zero_deficit [Fintype I] (p q : State B) (h : deficit p q = 0) : p = q := by
  classical
  apply Subtype.ext; ext i; by_contra ne
  let r := rel p q
  have moved : i ≠ r i := by
    intro eq; apply ne; have h := congrArg q.val eq.symm; simpa [r, rel] using h
  have same : r.SameCycle i (r i) :=
    Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  have up := cycleQuotientCount_mul_swap_of_sameCycle moved same
  have cap := cycleQuotientCount_le_card (r * swap i (r i))
  change Fintype.card I - cycleQuotientCount r = 0 at h; omega

/-- **Trace of a word of legal partner exchanges.** Each named pair consists of distinct
rows; applying their transposition to the current matching produces the next feasible
state. An empty word certifies equality. The word records which four-cycle flip occurs
at every step, not just the sequence length.

Source: Dyer, Jerrum and Müller, [§1.3 and Lemma 2, pp. 4–6](https://arxiv.org/pdf/1501.07725v2#page=6),
for feasible transposition sequences between matchings. -/
public inductive Trace [DecidableEq I] : State B → State B → List (I × I) → Prop
  | nil (p) : Trace p p []
  | cons {p s q} {a b : I} {l} (ne : a ≠ b) (step : s.val = (swap a b).trans p.val)
      (tail : Trace s q l) : Trace p q ((a, b) :: l)

private lemma snoc [DecidableEq I] {p s q : State B} {a b : I} {l : List (I × I)}
    (h : Trace p s l) (ne : a ≠ b) (step : q.val = (swap a b).trans s.val) :
    Trace p q (l ++ [(a, b)]) := by
  induction h with
  | nil => exact .cons ne step (.nil _)
  | cons diff eq _ ih => exact .cons diff eq (ih step)

/-- **Bounded first-disagreement recursion.** The board has finitely many rows. Each recursive call
spends one unit of fuel; the initial row count suffices. With less fuel the output need not reach
the target.

Source: Dyer, Jerrum and Müller, [proof of Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the switch choice, not the fuel convention. -/
@[expose] public def switchWord.loop [LinearOrder I] [LinearOrder J] [Fintype I] :
    ℕ → (I ≃ J) → (I ≃ J) → List (I × I)
  | 0, _, _ => []
  | n + 1, p, q =>
    let D := univ.filter (fun i => p i ≠ q i)
    if h : D.Nonempty then
      let i := D.min' h
      if q i < p i then
        let j := p.symm (q i)
        (i, j) :: switchWord.loop n ((swap i j).trans p) q
      else
        let j := q.symm (p i)
        switchWord.loop n p ((swap i j).trans q) ++ [(i, j)]
    else []

/-- **Deterministic shortest-switch word.** Starting from two bijections on finitely many rows,
compare the partners of the least differing row. Exchange two partners at the endpoint with the
larger partner there, and continue. Reading the recorded exchanges from left to right transforms the
first endpoint into the second. The calculation uses only the orders and endpoint assignments: it
does not search the board or enumerate matchings.

Source: Dyer, Jerrum and Müller, [proof of Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the two-ended first-disagreement rule. Exact length and trace certification are given here. -/
@[expose] public def switchWord [LinearOrder I] [LinearOrder J] [Fintype I]
    (p q : I ≃ J) : List (I × I) :=
  switchWord.loop (Fintype.card I) p q

private lemma word_spec [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    (n : ℕ) (p q : State B) (fuel : deficit p q ≤ n) :
    let l := switchWord.loop n p.val q.val; Trace p q l ∧ l.length = deficit p q := by
  classical
  induction n generalizing p q with
  | zero =>
    have eq : p = q := zero_deficit p q (by omega)
    subst q; exact ⟨.nil p, (deficit_self p).symm⟩
  | succ n ih =>
    simp only [switchWord.loop]; split
    next h =>
      let S := univ.filter (fun k => p.val k ≠ q.val k)
      let i := S.min' h
      have diff : p.val i ≠ q.val i := (mem_filter.mp (S.min'_mem h)).2
      have before (k : I) (lt : k < i) : p.val k = q.val k := by
        by_contra no; exact lt.not_ge (S.min'_le k (mem_filter.mpr ⟨mem_univ _, no⟩))
      split
      next low =>
        obtain ⟨s, ne, eq, d⟩ := improve free p q i low before
        obtain ⟨tr, sz⟩ := ih s q (by omega); rw [← eq]
        exact ⟨.cons ne eq tr, by rw [List.length_cons, sz, d]⟩
      next other =>
        have low : p.val i < q.val i := lt_of_le_of_ne (le_of_not_gt other) diff
        obtain ⟨s, ne, eq, d⟩ := improve free q p i low (fun k hk => (before k hk).symm)
        rw [deficit_symm s p, deficit_symm q p] at d
        obtain ⟨tr, sz⟩ := ih p s (by omega); rw [← eq]
        have back : q.val = (swap i (q.val.symm (p.val i))).trans s.val := by ext; simp [eq]
        exact ⟨snoc tr ne back, by simpa [sz] using d⟩
    next no =>
      have eq : p = q := by
        apply Subtype.ext; ext i; by_contra h; exact no ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      subst q; exact ⟨.nil p, (deficit_self p).symm⟩

private lemma walk_of_trace [DecidableEq I] {p q : State B} {l : List (I × I)} (h : Trace p q l) :
    ∃ w : (switchGraph B).Walk p q, w.length = l.length := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons ne eq _ ih => obtain ⟨w, sz⟩ := ih; exact ⟨w.cons ⟨_, _, ne, eq⟩, congrArg Nat.succ sz⟩

/-- **Exact switch distance on a Gamma-free board with finitely many rows.** If the board has
finitely many rows and the given row and column orders are Gamma-free, there is a legal walk of
length exactly the cycle deficit. No shorter walk exists. Thus the ordinary graph distance is the
row count minus the number of cycles of the relative matching, with fixed points included.

Source: Dyer, Jerrum and Müller, [Lemma 2 and proof, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for connectivity and the first-disagreement switch. The exact distance formula is not stated
there and is proved here. -/
public theorem gammaFree_distance [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    (p q : State B) : (∃ w : (switchGraph B).Walk p q, w.length = deficit p q) ∧
      (switchGraph B).dist p q = deficit p q := by
  classical
  obtain ⟨trace, sz⟩ := word_spec free (Fintype.card I) p q (Nat.sub_le ..)
  obtain ⟨w, len⟩ := walk_of_trace trace
  have len' := len.trans sz
  refine ⟨⟨w, len'⟩, le_antisymm (len' ▸ SimpleGraph.dist_le w) ?_⟩
  obtain ⟨v, len⟩ := (show (switchGraph B).Reachable p q from ⟨w⟩).exists_walk_length_eq_dist
  obtain ⟨k, h⟩ := length_eq_deficit_add_twice v; omega

/-- **A shortest first move splits a relative cycle.** Under a Gamma-free ordering of a board with
a finite row set, an available exchange of two rows is a shortest-path first step toward $q$
exactly when those rows belonged to the same cycle of $q^{-1}p$. A move joining two different
cycles instead increases the distance by one. This distinguishes legality from optimality.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the switch walk. The shortest-step criterion is not stated there and is proved here from
the cycle metric. -/
public theorem distance_drop_iff [LinearOrder I] [LinearOrder J] [Finite I] (free : GammaFree B)
    (p s q : State B) {a b : I} (ne : a ≠ b) (eq : s.val = (swap a b).trans p.val) :
    (switchGraph B).dist s q + 1 = (switchGraph B).dist p q ↔
      Equiv.Perm.SameCycle (p.val.trans q.val.symm) a b := by
  classical
  let := Fintype.ofFinite I
  rw [(gammaFree_distance free s q).2, (gammaFree_distance free p q).2]
  have step := step_count (p := p) (s := s) q ne eq
  split_ifs at step with h
  · exact iff_of_true step h
  · exact iff_of_false (by omega) h

/-- **A shortest route only refines the initial alternating cycles.** On any switch walk
attaining the cycle lower bound, each cycle of the intermediate matching relative to the
target lies inside an original relative cycle. Thus distinct initial alternating components
never merge along any shortest walk in a Gamma-free presentation.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the legal switch construction. Refinement for every deficit-length walk is not stated
there and is proved here using the cycle split/join law. -/
public theorem cycles_refine [Fintype I] [DecidableEq I] {p q : State B}
    (w : (switchGraph B).Walk p q)
    (sz : w.length = deficit p q) : ∀ s ∈ w.support,
      Equiv.Perm.SameCycle.setoid (s.val.trans q.val.symm) ≤
        Equiv.Perm.SameCycle.setoid (p.val.trans q.val.symm) := by
  classical
  induction w with
  | nil => simp
  | @cons p t q edge w ih =>
    obtain ⟨a, b, ne, eq⟩ := edge; have step := step_count (p := p) (s := t) q ne eq
    obtain ⟨k, bound⟩ := length_eq_deficit_add_twice w
    change w.length + 1 = deficit p q at sz
    have same : (rel p q).SameCycle a b := by by_contra no; rw [ite_eq_right no] at step; omega
    rw [ite_eq_left same] at step
    have split : Equiv.Perm.SameCycle.setoid (rel t q) ≤ Equiv.Perm.SameCycle.setoid (rel p q) := by
      have inv : (rel t q)⁻¹ = swap a b * (rel p q)⁻¹ := by
        ext; simp [rel, eq, Equiv.Perm.mul_apply]
      rw [← sameCycle_setoid_inv (rel t q), inv, ← sameCycle_setoid_inv (rel p q)]
      exact (le_sup_left : _ ≤ _ ⊔ Equiv.Perm.SameCycle.setoid (swap a b)).trans
        (sameCycle_setoid_eq_swap_mul_sup same.inv).symm.le
    intro s mem; rcases List.mem_cons.mp mem with e | e
    · rw [e]
    · exact (ih (by omega) s e).trans split

/-- **Every deficit-length switch walk preserves common matching edges.** On an arbitrary
board, if a walk realizes the cycle lower bound, then at every intermediate matching,
each row on which the endpoints agree still has that same partner. On a Gamma-free
board this holds for every shortest walk, not just for a specially chosen one.

Source: Dyer, Jerrum and Müller, [proof of Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for an agreement-preserving construction. The assertion about all lower-bound walks is not
stated there and is proved here from the relative-cycle criterion. -/
public theorem fixed_on_geodesic [Fintype I] [DecidableEq I] {p q : State B}
    (w : (switchGraph B).Walk p q) (len : w.length = deficit p q)
    {i : I} (agree : p.val i = q.val i) :
    ∀ s ∈ w.support, s.val i = p.val i := by
  intro s mem
  have h := cycles_refine w len s mem
  let r := rel s q; have sc : r.SameCycle i (r i) := Equiv.Perm.sameCycle_apply_right.mpr
    (Equiv.Perm.SameCycle.refl _ _)
  have same : (rel p q).SameCycle i (r i) := h sc
  have fixed : (rel p q) i = i := by
    change q.val.symm (p.val i) = i; rw [agree, q.val.symm_apply_apply]
  have eq := same.eq_of_left fixed
  exact (show s.val i = q.val i by simpa [r, rel] using congrArg q.val eq.symm).trans agree.symm

/-- **All possible legal walk lengths between distinct states.** On a Gamma-free board with a
finite row set, a nonnegative length is feasible exactly when it is the cycle distance plus twice
a nonnegative integer. The statement is for nontrivial switches, without artificial holds.

Source: Dyer, Jerrum and Müller, [§1.3 and Lemma 2, pp. 4–6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the switch graph. The exact set of walk lengths is not stated there and is proved here
from a shortest route, parity and backtracking. -/
public theorem length_spectrum [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    {p q : State B} (ne : p ≠ q) (m : ℕ) : (∃ w : (switchGraph B).Walk p q, w.length = m) ↔
      ∃ k, m = deficit p q + 2 * k := by
  constructor
  · rintro ⟨w, rfl⟩; exact length_eq_deficit_add_twice w
  · rintro ⟨k, rfl⟩; obtain ⟨w, sz⟩ := (gammaFree_distance free p q).1
    obtain ⟨s, adj⟩ := (show (switchGraph B).Reachable p q from ⟨w⟩).nonempty_neighborSet_left ne
    change (switchGraph B).Adj p s at adj
    induction k with
    | zero => exact ⟨w, by simpa using sz⟩
    | succ k ih => obtain ⟨u, hu⟩ := ih; exact ⟨(u.cons adj.symm).cons adj, by simp [hu]; omega⟩

private lemma lift_perm {K L : Type*} [DecidableEq K] [DecidableEq I] (e : I ≃ K) (f : J ≃ L)
    (p : I ≃ J) (a b : I) : (e.symm.trans ((swap a b).trans p)).trans f =
    (swap (e a) (e b)).trans ((e.symm.trans p).trans f) := by
  ext k; obtain ⟨i, rfl⟩ := e.surjective k; by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp_all [swap_apply_def]

/-- **Relabeling the two sides preserves the entire switch graph.** The rows and columns
can be renamed independently. A pair of bijections preserving allowed cells gives a graph
isomorphism on the corresponding matching spaces, including boards with no feasible state.

Source: Dyer, Jerrum and Müller, [Theorem 1 and Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
where a presentation of the biadjacency is chosen up to row and column permutations. -/
public def relabelIso [DecidableEq I] {K L : Type*} [DecidableEq K] (C : K → L → Prop)
    (e : I ≃ K) (f : J ≃ L) (ok : ∀ i j, B i j ↔ C (e i) (f j)) :
    switchGraph B ≃g switchGraph C where
  toFun p := ⟨(e.symm.trans p.val).trans f,
    fun k => by simpa using (ok (e.symm k) _).mp (p.prop (e.symm k))⟩
  invFun q := ⟨(e.trans q.val).trans f.symm, fun i => (ok i _).mpr (by simpa using q.prop (e i))⟩
  left_inv p := by apply Subtype.ext; ext i; simp
  right_inv q := by apply Subtype.ext; ext k; simp
  map_rel_iff' := by
    intro p q; constructor
    · rintro ⟨a, b, ne, h⟩; obtain ⟨i, rfl⟩ := e.surjective a; obtain ⟨j, rfl⟩ := e.surjective b
      refine ⟨i, j, fun eq => ne (congrArg e eq), ?_⟩
      have eq := h.trans (lift_perm e f p.val i j).symm
      apply Equiv.ext; intro z
      exact f.injective (by simpa using congrArg (fun g : K ≃ L => g (e z)) eq)
    · rintro ⟨a, b, ne, h⟩; refine ⟨e a, e b, e.injective.ne ne, ?_⟩
      change (e.symm.trans q.val).trans f = _; rw [h]; apply lift_perm

/-- **Induced matching-space embedding for a subboard.** Adding allowed cells can admit
more matchings, but cannot change which pairs of old states differ by one partner switch.

Source: Dyer, Jerrum and Müller, [§1.3, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4),
for the four-edge switch. This is its restriction to feasible states of a subboard. -/
public def enlarge [DecidableEq I] {C : I → J → Prop} (inc : ∀ i j, B i j → C i j) :
    switchGraph B ↪g switchGraph C where
  toFun p := ⟨p.val, fun i => inc i _ (p.prop i)⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg (fun s : State C => s.val) eq)
  map_rel_iff' := Iff.rfl

/-- **Isometry inside every larger board.** Between two feasible states of a Gamma-free board with
a finite row set, allowing more edges cannot shorten the switch distance, even if the larger board
has no Gamma-free order. The states on the smaller board form an isometric subgraph, not
necessarily a convex one.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the restricted-board walk construction. Isometry is not stated there and is proved here
from the unrestricted cycle bound. -/
public theorem dist_enlarge [LinearOrder I] [LinearOrder J] [Finite I] (free : GammaFree B)
    {C : I → J → Prop} (inc : ∀ i j, B i j → C i j) (p q : State B) :
    (switchGraph C).dist (enlarge inc p) (enlarge inc q) = (switchGraph B).dist p q := by
  let := Fintype.ofFinite I
  obtain ⟨⟨w, sz⟩, dist⟩ := gammaFree_distance free p q
  let v := w.map (enlarge inc).toHom
  have len : v.length = deficit p q := by simpa [v] using sz
  have reach : (switchGraph C).Reachable (enlarge inc p) (enlarge inc q) := ⟨v⟩
  obtain ⟨u, eq⟩ := reach.exists_walk_length_eq_dist
  have ⟨k, h⟩ := length_eq_deficit_add_twice u
  change u.length = deficit p q + 2 * k at h
  exact dist ▸ len ▸ le_antisymm (SimpleGraph.dist_le v) (by omega)

/-- **Interval rows with monotone right endpoints give a Gamma-free board.** Row $i$
permits exactly the columns from $l_i$ to $u_i$. Ordering the rows by nondecreasing
$u_i$ suffices; left endpoints need not be monotone and empty rows are allowed.

Source: Dyer, Jerrum and Müller, [Lemma 3, p. 7](https://arxiv.org/pdf/1501.07725v2#page=7),
for ordering the intervals of a convex bipartite graph by their right endpoints. -/
public theorem gammaFree_intervals [LinearOrder I] [LinearOrder J] (lo hi : I → J)
    (mono : Monotone hi) :
    GammaFree (fun i j => lo i ≤ j ∧ j ≤ hi i) := by
  intro a b u v ab uv _ top left; exact ⟨left.1.trans uv.le, top.2.trans (mono ab.le)⟩

/-- **Cycle distance for interval restrictions in any row order.** Assume the row set is finite
and the allowed columns of each row form the interval from $l_i$ to $u_i$ in a common column
order. Then the switch distance is the cycle deficit even if the row labels have no specified
order. The existence of the two endpoint matchings rules out empty intervals used by them.

Source: Dyer, Jerrum and Müller, [Lemma 3, p. 7](https://arxiv.org/pdf/1501.07725v2#page=7),
for sorting rows by their right endpoints, combined with the sharp Gamma-free distance. -/
public theorem interval_distance [Fintype I] [di : DecidableEq I] [LinearOrder J] (lo hi : I → J)
    (p q : State (fun i j => lo i ≤ j ∧ j ≤ hi i)) :
    (switchGraph (fun i j => lo i ≤ j ∧ j ≤ hi i)).dist p q = deficit p q := by
  classical
  let tag := Fintype.equivFin I
  let key (i : I) := toLex (hi i, tag i)
  let order := LinearOrder.lift' key (fun x y e =>
    tag.injective (congrArg Prod.snd (toLex.injective e)))
  let : LinearOrder I := order
  have mono : Monotone hi := fun _ _ le => (Prod.Lex.toLex_le_toLex'.mp le).1
  have free := gammaFree_intervals lo hi mono
  have eq := (gammaFree_distance free p q).2
  convert eq using 3

/-- **Sharp uniform diameter bound.** With $n$ rows, the distance of any two feasible
matchings of a Gamma-free presentation is at most $n-1$ (truncated at zero). The
one-cycle pair on the complete board attains this bound for every $n\ge2$.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for their bound of $n$. The sharper bound $n-1$ is not stated there and is proved here from
the cycle count, including fixed points. -/
public theorem dist_le_card_sub_one [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    (p q : State B) : (switchGraph B).dist p q ≤ Fintype.card I - 1 := by
  rw [(gammaFree_distance free p q).2, deficit]; cases isEmpty_or_nonempty I with
  | inl empty => simp
  | inr ne =>
    let _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (rel p q))) := ⟨Quotient.mk _ ne.some⟩
    have : 0 < cycleQuotientCount (rel p q) := Nat.card_pos
    change _ - cycleQuotientCount (rel p q) ≤ _; omega

/-- **A maximally distant pair on the complete board.** On $n + 2$ rows the identity
assignment and the full cyclic rotation have switch distance $n + 1$. Thus a single
alternating component can require a number of legal switches linear in the part size.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the diameter question. This equality is not stated there and is proved here from the
complete board's cycle metric. -/
public theorem dist_full_rotation (n : ℕ) :
    let B := fun _ _ : Fin (n + 2) => True
    let p : State B := ⟨finRotate (n + 2), fun _ => trivial⟩
    let q : State B := ⟨Equiv.refl _, fun _ => trivial⟩
    (switchGraph B).dist p q = n + 1 := by
  intro B p q
  have free : GammaFree B := fun _ _ _ _ _ _ _ _ _ => trivial
  rw [(gammaFree_distance free p q).2, deficit]
  change _ - cycleQuotientCount (finRotate (n + 2)) = _
  rw [cycleQuotientCount_eq, cycleType_finRotate, Multiset.card_singleton,
    Equiv.Perm.card_fixedPoints, cycleType_finRotate]; simp

/-- **The alternating-cycle board.** Each row $i$ permits only its diagonal partner
and the successor in the cyclic order on $n + 3$ labels. As a bipartite board these are
exactly the edges of the chordless even cycle of length $2(n + 3)$.

Source: Dyer, Jerrum and Müller, [§2.1, pp. 5–6](https://arxiv.org/pdf/1501.07725v2#page=5),
including the six-cycle example attributed there to Diaconis, Graham and Holmes. -/
@[expose] public def ringBoard (n : ℕ) (i j : Fin (n + 3)) : Prop := j = i ∨ j = finRotate (n + 3) i

/-- **Chordless even cycles are genuine obstructions.** The alternating-cycle board
has exactly two perfect matchings, the diagonal and the rotation. There is no legal
switch at all, hence the two states are disconnected (they are not at finite walk distance).
This applies to every even cycle of length at least six.

Source: Dyer, Jerrum and Müller, [Lemma 2 and preceding example, pp. 5–6](https://arxiv.org/pdf/1501.07725v2#page=5),
for the obstruction to hereditary switch connectivity. The general case of every even cycle
of length at least six, with exactly two matchings and no legal switch, is not stated there and
is proved here. -/
public theorem ringBoard_obstruction (n : ℕ) :
    Nat.card (State (ringBoard n)) = 2 ∧ switchGraph (ringBoard n) = ⊥ := by
  classical
  let r := finRotate (n + 3)
  have moves (i : Fin (n + 3)) : r i ≠ i := Equiv.Perm.mem_support.mp (by
    change i ∈ (finRotate (n + 3)).support; rw [support_finRotate]; apply mem_univ)
  have states (p : State (ringBoard n)) : p.val = Equiv.refl _ ∨ p.val = r := by
    by_cases id : ∀ i, p.val i = i
    · exact .inl (Equiv.ext id)
    push Not at id; obtain ⟨i, hi⟩ := id
    have start : p.val i = r i := (p.prop i).resolve_left hi
    have next (j : Fin (n + 3)) (step : p.val j = r j) : p.val (r j) = r (r j) := by
      apply (p.prop (r j)).resolve_left; intro fix
      exact moves j (p.val.injective (fix.trans step.symm))
    right; apply Equiv.ext; intro j
    have cyc := isCycle_finRotate (n := n + 1)
    obtain ⟨m, _, hm⟩ := (cyc.sameCycle (moves i) (moves j)).exists_pow_eq'
    have carry (m : ℕ) : p.val ((r^m) i) = r ((r^m) i) := by
      induction m with
      | zero => simpa using start
      | succ k ih => simpa [pow_succ', Equiv.Perm.mul_apply] using next _ ih
    exact hm ▸ carry m
  let p : State (ringBoard n) := ⟨Equiv.refl _, fun _ => .inl rfl⟩
  let q : State (ringBoard n) := ⟨r, fun _ => .inr rfl⟩
  have diff : p ≠ q := fun eq => moves 0 (congrArg (fun s : State (ringBoard n) => s.val 0) eq).symm
  have all (s : State (ringBoard n)) : s = p ∨ s = q := (states s).imp Subtype.ext Subtype.ext
  have card : Nat.card (State (ringBoard n)) = 2 := by
    let f (b : Bool) := if b then q else p
    have bij : Function.Bijective f := by
      constructor
      · rintro (_ | _) (_ | _) <;> simp [f, diff, diff.symm]
      · intro s; rcases all s with rfl | rfl <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
    simpa using (Nat.card_congr (Equiv.ofBijective f bij)).symm
  refine ⟨card, ?_⟩; apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
  intro u v adj; obtain ⟨a, b, ne, eq⟩ := adj
  have outside : ∃ k : Fin (n + 3), k ≠ a ∧ k ≠ b := by
    by_contra! none
    have sub : (univ : Finset (Fin (n + 3))) ⊆ {a, b} := by
      intro i _
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun h => mem_singleton.mpr (none i h)))
    have h := card_le_card sub; rw [card_univ, Fintype.card_fin, card_pair ne] at h; omega
  obtain ⟨k, ka, kb⟩ := outside
  have agree : v.val k = u.val k := by rw [eq]; exact congrArg u.val (swap_apply_of_ne_of_ne ka kb)
  have neq : u ≠ v := (show (switchGraph (ringBoard n)).Adj u v from ⟨a, b, ne, eq⟩).ne
  rcases all u with rfl | rfl <;> rcases all v with rfl | rfl
  · exact neq rfl
  · exact moves k agree
  · exact moves k agree.symm
  · exact neq rfl

/-- **The computed word is legal and shortest.** For any Gamma-free board with finitely
many rows accepting both endpoints, the same order-based word consists only of legal switches and
has length equal to their graph distance. Its legality is certified at every intermediate state.

Source: Dyer, Jerrum and Müller, [Lemma 2, p. 6](https://arxiv.org/pdf/1501.07725v2#page=6),
for the choice of switches; the sharp certificate uses the relative cycle count. -/
public theorem switchWord_spec [LinearOrder I] [LinearOrder J] [Fintype I] (free : GammaFree B)
    (p q : State B) : Trace p q (switchWord p.val q.val) ∧
    (switchWord p.val q.val).length = (switchGraph B).dist p q := by
  rw [(gammaFree_distance free p q).2]; apply word_spec free; exact Nat.sub_le ..

private lemma change_two [DecidableEq I] {p q : I ≃ J} {a b : I} (ne : a ≠ b)
    (ha : p a ≠ q a) (outside : ∀ i, i ≠ a → i ≠ b → q i = p i) : q = (swap a b).trans p := by
  have mate (i : I) (hi : p i = q a) : i = b := by
    by_contra ib; have ia : i ≠ a := fun e => ha (e ▸ hi)
    exact ia (q.injective ((outside i ia ib).trans hi))
  have qa : q a = p b := by
    have h := p.apply_symm_apply (q a); exact h.symm.trans (congrArg p (mate _ h))
  have qb : q b = p a := by
    let i := p.symm (q b); have h : p i = q b := p.apply_symm_apply _
    by_cases ia : i = a
    · exact h.symm.trans (congrArg p ia)
    by_cases ib : i = b
    · exact (ne (q.injective (qa.trans (ib ▸ h)))).elim
    · exact (ib (q.injective ((outside i ia ib).trans h))).elim
  ext i; by_cases ia : i = a <;> by_cases ib : i = b <;> simp_all [swap_apply_def]

/-- **Exactly two changed rows characterize one switch.** For feasible bijections, two
and only two disagreeing rows force the partner values there to be exchanged. This test
does not require the board to be ordered or Gamma-free.

Source: Dyer, Jerrum and Müller, [§1.3, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4),
for the move proposed by Diaconis, Graham and Holmes. -/
public theorem adj_iff_two_disagreements [Fintype I] [DecidableEq I] [DecidableEq J]
    (p q : State B) :
    (switchGraph B).Adj p q ↔ (univ.filter (fun i => p.val i ≠ q.val i)).card = 2 := by
  constructor
  · rintro ⟨a, b, ne, eq⟩; have setEq : univ.filter (fun i => p.val i ≠ q.val i) = {a, b} := by
      ext i; by_cases ia : i = a <;> by_cases ib : i = b <;> simp_all [swap_apply_def]
    rw [setEq, card_pair ne]
  · intro two; obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp two
    have mem (i : I) : p.val i ≠ q.val i ↔ i = a ∨ i = b := by
      simpa using (Finset.ext_iff.mp eq i)
    exact ⟨a, b, ne, change_two ne ((mem a).mpr (.inl rfl)) (fun i ia ib => Eq.symm
      (not_not.mp (fun no => ((mem i).mp no).elim ia ib)))⟩

/-- **Restriction to ordered subboards.** Restricting to any sets of rows and columns of
a Gamma-free board gives a Gamma-free presentation with the inherited orders. Thus each
finite balanced induced subproblem with two feasible matchings again has the exact cycle metric.

Source: Dyer, Jerrum and Müller, [§2.1, Lemma 2, pp. 5–6](https://arxiv.org/pdf/1501.07725v2#page=6),
for hereditary connectivity under induced subgraphs. -/
public theorem gammaFree_subboard [LinearOrder I] [LinearOrder J] (free : GammaFree B)
    (S : Set I) (T : Set J) :
    GammaFree (fun i : S => fun j : T => B i.val j.val) := fun _ _ _ _ ab uv => free ab uv

section Host
variable {V : Type*} (G : SimpleGraph V) (L : Set V)
private abbrev board (i : L) (j : ↥Lᶜ) := G.Adj i.val j.val
open Classical in
private noncomputable def partner (p : State (board G L)) (v : V) : V :=
  if hv : v ∈ L then (p.val ⟨v, hv⟩).val else (p.val.symm ⟨v, hv⟩).val

private noncomputable def realize (p : State (board G L)) : G.Subgraph where
  verts := Set.univ
  Adj v w := partner G L p v = w
  adj_sub := by
    intro v w eq; subst w; by_cases hv : v ∈ L
    · simpa [partner, hv] using p.prop ⟨v, hv⟩
    · simpa [partner, hv] using (p.prop (p.val.symm ⟨v, hv⟩)).symm
  edge_vert := by simp
  symm := ⟨by
    intro v w eq; subst w; by_cases hv : v ∈ L
    · have off : (p.val ⟨v, hv⟩).val ∉ L := (p.val ⟨v, hv⟩).prop
      simp [partner, hv, off]
    · have on : (p.val.symm ⟨v, hv⟩).val ∈ L := (p.val.symm ⟨v, hv⟩).prop
      simp [partner, hv, on]⟩

private lemma realize_perfect (p : State (board G L)) : (realize G L p).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; intro v; exact ⟨_, rfl, fun _ eq => Eq.symm eq⟩

/-- **Perfect matching coordinates for a bipartite host graph.** In a specified bipartition
$L, L^c$, feasible bijections from $L$ to $L^c$ are in bijection with the graph's actual
perfect matching subgraphs. A selected edge is encoded by its left endpoint and partner;
the construction does not require an existing identification between the two sides.

Source: Dyer, Jerrum and Müller, [§1.3, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4),
for the bijective encoding of a perfect matching on a balanced bipartite graph. -/
public noncomputable def hostEquiv (bip : G.IsBipartiteWith L Lᶜ) :
    State (fun i : L => fun j : ↥Lᶜ => G.Adj i.val j.val) ≃
      {M : G.Subgraph // M.IsPerfectMatching} := by
  classical
  let f (p : State (board G L)) :=
    (⟨realize G L p, realize_perfect G L p⟩ : {M : G.Subgraph // M.IsPerfectMatching})
  apply Equiv.ofBijective f; constructor
  · intro p q eq; apply Subtype.ext; ext i
    have inc : (f p).val.Adj i.val (p.val i).val := by
      change partner G L p i.val = _; simp [partner, i.prop]
    rw [eq] at inc; change partner G L q i.val = _ at inc; simpa [partner, i.prop] using inc.symm
  · rintro ⟨M, hm⟩; have all := Subgraph.isPerfectMatching_iff.mp hm
    let m (v : V) := (all v).exists.choose
    have adj v : M.Adj v (m v) := (all v).exists.choose_spec
    have inv (v : V) : m (m v) = v := (all (m v)).unique (adj _) (adj v).symm
    let p : L ≃ ↥Lᶜ := {
      toFun i := ⟨m i, bip.mem_of_mem_adj i.prop (M.adj_sub (adj _))⟩
      invFun j := ⟨m j, bip.symm.mem_of_mem_adj j.prop (M.adj_sub (adj _))⟩
      left_inv i := Subtype.ext (inv _)
      right_inv j := Subtype.ext (inv _) }
    let q : State (board G L) := ⟨p, fun i => M.adj_sub (adj _)⟩
    refine ⟨q, Subtype.ext (Subgraph.ext hm.2.verts_eq_univ.symm ?_)⟩
    funext v w; apply propext; change partner G L q v = w ↔ _
    have eq : partner G L q v = m v := by by_cases h : v ∈ L <;> simp [partner, q, p, h]
    exact eq ▸ ⟨fun h => h ▸ adj v, fun h => (all v).unique (adj _) h⟩

/-- **Two removed host edges characterize a rectangle flip.** Two perfect matchings are
one switch apart exactly when the old partner edge is absent from the new matching at
exactly two left vertices. These vertices have distinct partners, so the move uses four
distinct vertices and fixes every other edge of the matching.

Source: Diaconis, Graham and Holmes's move as described by Dyer, Jerrum and Müller,
[§1.3, p. 4](https://arxiv.org/pdf/1501.07725v2#page=4). -/
public theorem host_adj_iff [Finite L] [DecidableEq L] (bip : G.IsBipartiteWith L Lᶜ)
    (p q : State (fun i : L => fun j : ↥Lᶜ => G.Adj i.val j.val)) :
    (switchGraph (fun i : L => fun j : ↥Lᶜ => G.Adj i.val j.val)).Adj p q ↔
    Nat.card {i : L // ¬(hostEquiv G L bip q).val.Adj i.val (p.val i).val} = 2 := by
  classical
  let := Fintype.ofFinite L
  have same (i : L) : ¬(hostEquiv G L bip q).val.Adj i.val (p.val i).val ↔ p.val i ≠ q.val i := by
    change (¬partner G L q i.val = (p.val i).val) ↔ _
    simp [partner, i.prop, Subtype.ext_iff, ne_comm]
  rw [adj_iff_two_disagreements, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp only [same]

end Host

end SimpleGraph.MatchingSwitch
