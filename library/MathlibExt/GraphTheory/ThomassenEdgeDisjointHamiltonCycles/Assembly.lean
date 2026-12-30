/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Spacers

/-!
# Expanding the auxiliary cycle

Replace each auxiliary arc by the required part of its arm. A body vertex belongs to
just one arm, whose terminal has only one incoming and only one outgoing edge in the
cycle. This keeps the expansion simple. Use the locked pairs to absorb the remaining
vertices. The last section bounds the cost of setting aside all arcs for a future round.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset List

variable {V : Type*} {R : V → V → Prop} {u v x y : V} {l : List V}
  {n k r d H D : ℕ} {T F : Fin n → Fin n → Prop} {A : Fans T k r d H}

private theorem suffix_to_tip {a : Arm V} (hn : a.full.Nodup) (hc : a.full.IsChain R)
    (h : ∃ w ∈ a.full, R v w) :
    ∃ q : List V, q.Nodup ∧ (v :: (q ++ [a.tip])).IsChain R ∧ q ⊆ a.body := by
  obtain ⟨w, hw, h⟩ := h
  rcases mem_append.mp hw with he | he
  · obtain ⟨p, q, e⟩ := List.mem_iff_append.mp he
    have h₁ : (p ++ w :: q).Nodup := e ▸ (show a.body.Nodup from
      Nodup.of_append_left (l₂ := [a.tip]) hn)
    have h₂ : (p ++ w :: (q ++ [a.tip])).IsChain R := by
      simpa only [Arm.full, e, List.append_assoc, cons_append] using hc
    refine ⟨w :: q, h₁.of_append_right, isChain_cons_cons.mpr ⟨h, h₂.right_of_append⟩, ?_⟩
    rw [e]
    exact fun _ h => mem_append_right _ h
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨[], by simp, by simp [h], by simp⟩

private theorem insert_at_pair (hr : CyclicChain R l)
    (h : [x, y] <:+: l) (hx : R x v) (hy : R v y) :
    ∃ q, CyclicChain R q ∧ q.Perm (v :: l) ∧
      ∀ a b, [a, b] <:+: l → [x, y].Disjoint [a, b] → [a, b] <:+: q := by
  obtain ⟨p, t, rfl⟩ := h
  simp only [List.append_assoc, cons_append, nil_append] at hr ⊢
  obtain ⟨h₁, _, h₂⟩ := isChain_append_cons_cons.mp hr.2.1
  refine ⟨p ++ x :: v :: y :: t, ⟨by simp, ?_, ?_⟩, ?_, ?_⟩
  · exact isChain_append_cons_cons.mpr ⟨h₁, hx, isChain_cons_cons.mpr ⟨hy, h₂⟩⟩
  · have he := hr.2.2
    rw [getLast?_append_of_ne_nil p (cons_ne_nil _ _), head?_append] at he ⊢
    simpa only [getLast?_cons_of_ne_nil (cons_ne_nil _ _), head?_cons] using he
  · simpa using (perm_middle (l₁ := p ++ [x]) (a := v) (l₂ := y :: t))
  · intro a b hab hd
    have hax : a ≠ x := fun e => hd (by simp [e] : a ∈ [x, y]) (by simp)
    have hbx : b ≠ x := fun e => hd (by simp [e] : b ∈ [x, y]) (by simp)
    rcases pair_split hax hbx hab with h | h
    · exact h.trans infix_append_left
    · exact (h.trans ((suffix_cons v _).trans (suffix_cons x _)).isInfix).trans infix_append_right

namespace Reservations

variable (B : Reservations A) (j : Fin k)

private theorem arm_chain (ha : ∀ x y, B.needs j x y → ¬ F x y) (i : Bool × Fin r) :
    (A.arm j i).full.IsChain (orient (free T F) i.1) := by
  refine isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
  intro u v p q e
  have h := isChain_iff_forall_rel_of_append_cons_cons.mp (A.chain j i) e
  have h' : [u, v] <:+: (A.arm j i).full := ⟨p, q, by simp [e]⟩
  obtain ⟨b, i⟩ := i
  cases b
  · exact ⟨h, ha u v (Or.inr (Or.inl ⟨i, h'⟩))⟩
  · exact ⟨h, ha v u (Or.inr (Or.inr (Or.inl ⟨i, h'⟩)))⟩

private theorem expand_step (ha : ∀ x y, B.needs j x y → ¬ F x y)
    (u v : Fin n) (h : via A j (free T F) u v) :
    ∃ q : List (Fin n), q.Nodup ∧ (u :: (q ++ [v])).IsChain (free T F) ∧
      (free T F u v → q = []) ∧ ∀ x ∈ q, ∃ i, x ∈ (A.arm j i).body ∧
        (A.arm j i).tip = if i.1 then u else v := by
  by_cases he : free T F u v
  · exact ⟨[], by simp, by simp [he], fun _ => rfl, by simp⟩
  rcases h with h | ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩
  · contradiction
  · obtain ⟨q, hn, hc, hs⟩ := suffix_to_tip (A.simple j (false, i))
      (B.arm_chain j ha _) h
    exact ⟨q, hn, hc, fun e => (he e).elim, fun _ h => ⟨(false, i), hs h, rfl⟩⟩
  · obtain ⟨q, hn, hc, hs⟩ := suffix_to_tip (A.simple j (true, i))
      (B.arm_chain j ha _) (v := v) h
    refine ⟨q.reverse, nodup_reverse.mpr hn, ?_, fun e => (he e).elim, fun _ h =>
      ⟨(true, i), hs (List.mem_reverse.mp h), rfl⟩⟩
    simpa using (isChain_reverse.mpr hc :
      (v :: (q ++ [(A.arm j (true, i)).tip])).reverse.IsChain (free T F))

private theorem expand_chain (ha : ∀ x y, B.needs j x y → ¬ F x y)
    (a : Fin n) (l : List (Fin n)) (hn : l.Nodup) (ht : (l ++ [a]).tail.Nodup)
    (ho : ∀ v ∈ l, v ∉ A.bodies j) (hc : (l ++ [a]).IsChain (via A j (free T F))) :
    ∃ w : List (Fin n), w.Nodup ∧ (w ++ [a]).IsChain (free T F) ∧ w.head? = l.head? ∧
      l ⊆ w ∧ (∀ x ∈ w, x ∈ l ∨ ∃ i, x ∈ (A.arm j i).body ∧
        (A.arm j i).tip ∈ (if i.1 then l else (l ++ [a]).tail)) ∧
      ∀ x y, [x, y] <:+: l → free T F x y → [x, y] <:+: w := by
  induction l with
  | nil =>
    refine ⟨[], by simp, .singleton _, rfl, by simp, by simp, ?_⟩
    intro x y he
    have := he.length_le
    simp at this
  | cons u l ih =>
    have ht' : (l ++ [a]).Nodup := ht
    have hlo : ∀ x ∈ l, x ∉ A.bodies j := fun x hx => ho x (mem_cons_of_mem _ hx)
    obtain ⟨w, hw, hR, hh, sub, inside, keep⟩ := ih hn.of_cons ht'.tail hlo hc.tail
    have ne : l ++ [a] ≠ [] := by simp
    let v := (l ++ [a]).head ne
    have hv : (l ++ [a]).head? = some v := head?_eq_some_head ne
    have e := (isChain_cons.mp hc).1 v hv
    obtain ⟨q, hq, hq', empty, extra⟩ := B.expand_step j ha _ _ e
    have hw' : (w ++ [a]).head? = some v := by rw [head?_append, hh, ← head?_append, hv]
    have hnot : v ∉ (l ++ [a]).tail := by
      have h : (v :: (l ++ [a]).tail).Nodup := by
        rw [show v :: _ = _ from cons_head_tail ne]
        exact ht'
      exact h.notMem
    have dis : q.Disjoint w := by
      intro x hx hx'
      obtain ⟨i, hi, ht⟩ := extra _ hx
      rcases inside _ hx' with h | ⟨i', hi', htip⟩
      · exact hlo x h (A.mem_bodies.mpr ⟨i, hi⟩)
      have eq := (A.unique _ _ _ _ _ (A.body_full hi) (A.body_full hi')).1
      subst i'
      rw [ht] at htip
      split at htip <;> first | exact hn.notMem htip | exact hnot htip
    have out : u ∉ q ++ w := by
      intro h
      apply ho u mem_cons_self
      rcases mem_append.mp h with h | h
      · obtain ⟨i, hi, _⟩ := extra _ h
        exact A.mem_bodies.mpr ⟨i, hi⟩
      · rcases inside _ h with h | ⟨i, hi, _⟩
        · exact (hn.notMem h).elim
        · exact A.mem_bodies.mpr ⟨i, hi⟩
    refine ⟨u :: (q ++ w), nodup_cons.mpr ⟨out, hq.append hw dis⟩, ?_, rfl, ?_, ?_, ?_⟩
    · have h : ((u :: q) ++ [v]).IsChain (free T F) := hq'
      have he := h.left_of_append.append hR (by rw [hw']; exact (isChain_append.mp h).2.2)
      simpa only [cons_append, List.append_assoc] using he
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact mem_cons_self
      · exact mem_cons_of_mem _ (mem_append_right _ (sub hx))
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact Or.inl mem_cons_self
      rcases mem_append.mp hx with hx | hx
      · obtain ⟨i, hi, htip⟩ := extra _ hx
        refine Or.inr ⟨i, hi, ?_⟩
        rw [htip]
        split
        · exact mem_cons_self
        · exact mem_of_head? hv
      · rcases inside _ hx with h | ⟨i, hi, htip⟩
        · exact Or.inl (mem_cons_of_mem _ h)
        refine Or.inr ⟨i, hi, ?_⟩
        split at htip
        · rename_i e
          rw [ite_eq_left e]
          exact mem_cons_of_mem _ htip
        · rename_i e
          rw [ite_eq_right e]
          exact (tail_sublist _).subset htip
    · intro x y hxy e
      rcases infix_cons_iff.mp hxy with h | h
      · obtain ⟨hx, hy⟩ := cons_prefix_cons.mp h
        obtain ⟨p, he, _⟩ := cons_prefix_iff.mp hy
        have hyv : y = v := Option.some.inj (by simpa only [he, cons_append, head?_cons] using hv)
        subst x
        subst y
        rw [empty e, nil_append]
        have hh' : w.head? = some v := hh.trans (by rw [he]; rfl)
        obtain ⟨z, rfl⟩ := head?_eq_some_iff.mp hh'
        exact ⟨[], z, rfl⟩
      · exact (keep x y h e).trans (infix_append_right.trans (suffix_cons u _).isInfix)

private theorem absorb (ha : ∀ x y, B.needs j x y → ¬ F x y)
    (S : Finset (Fin n)) (hs : S ⊆ A.bodies j) (l : List (Fin n))
    (hr : CyclicChain (free T F) l) (hn : l.Nodup) (hm : ∀ v, v ∈ l ↔ v ∉ S)
    (hk : ∀ v ∈ S, [B.x j v, B.y j v] <:+: l) :
    ∃ q, CyclicChain (free T F) q ∧ q.Nodup ∧ ∀ v, v ∈ q := by
  induction S using Finset.induction_on generalizing l with
  | empty => exact ⟨l, hr, hn, fun v => (hm v).mpr (by simp)⟩
  | @insert v S hv ih =>
    have h := hs (mem_insert_self _ _)
    obtain ⟨h₁, h₂⟩ := B.arcs j v h
    have hx : free T F (B.x j v) v :=
      ⟨h₁, ha _ _ (.inr (.inr (.inr ⟨v, h, .inl ⟨rfl, rfl⟩⟩)))⟩
    have hy : free T F v (B.y j v) :=
      ⟨h₂, ha _ _ (.inr (.inr (.inr ⟨v, h, .inr ⟨rfl, rfl⟩⟩)))⟩
    obtain ⟨q, hq, hp, keep⟩ := insert_at_pair hr (hk v (mem_insert_self _ _)) hx hy
    have hn' := nodup_cons.mpr ⟨fun e => (hm v).mp e (mem_insert_self _ _), hn⟩
    apply ih (fun _ h => hs (Finset.mem_insert_of_mem h)) q hq (hp.nodup_iff.mpr hn')
    · intro x
      rw [hp.mem_iff, List.mem_cons, hm, Finset.mem_insert]
      by_cases e : x = v
      · simp [e, hv]
      · simp [e]
    · intro w hw
      have hw' : w ∈ insert v S := Finset.mem_insert_of_mem hw
      exact keep _ _ (hk _ hw') (B.distinct _ _ h _ (hs hw') fun e => hv (e.symm ▸ hw))

/-- In a tournament with `k` rounds of `r` arms in each direction, assume that
`k * (2 * r) * (d + 1) ≤ H`, `2 * r ≤ H`, and
`4 * (D + 1) + 4 * (D * (d + 1)) + D + 1 < r`. If the forbidden relation has incidence
at most `D` and misses the arcs reserved for the chosen round, the free arcs form a
digraph admitting a simple cyclic ordering of all vertices. -/
theorem round_cycle (ht : IsTournament T) (hf : Sparse F D)
    (ha : ∀ x y, B.needs j x y → ¬ F x y) (hs : k * (2 * r) * (d + 1) ≤ H)
    (hr : 2 * r ≤ H) (hD : 4 * (D + 1) + 4 * (D * (d + 1)) + D + 1 < r) :
    ∃ l, CyclicChain (free T F) l ∧ l.Nodup ∧ ∀ v, v ∈ l := by
  obtain ⟨l, hR, hn, hm, hk⟩ := B.close_round j ht hf ha hs hr hD
  obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil hR.1
  have htail : ((a :: t) ++ [a]).tail.Nodup := by
    rw [cons_append, tail_cons, nodup_append_comm]
    exact hn
  have hC : ((a :: t) ++ [a]).IsChain (via A j (free T F)) :=
    hR.2.1.append (.singleton _) hR.2.2
  obtain ⟨w, hw, hc, hh, hem, _, keep⟩ := B.expand_chain j ha a _ hn htail
    (fun x h => (hm x).mp h) hC
  have ring : CyclicChain (free T F) w := by
    refine ⟨?_, hc.left_of_append, ?_⟩
    · intro e
      rw [e] at hh
      cases hh
    rw [hh]
    exact (isChain_append.mp hc).2.2
  let S := univ \ w.toFinset
  have sub : S ⊆ A.bodies j := by
    intro v hv
    by_contra he
    exact (mem_sdiff.mp hv).2 (mem_toFinset.mpr (hem ((hm v).mpr he)))
  apply B.absorb j ha S sub w ring hw (by simp [S])
  intro v hv
  obtain ⟨i, e⟩ := B.pair _ _ (sub hv)
  refine keep _ _ (hk _ (sub hv)) ⟨(isChain_cons_cons.mp ((B.chain _ _).infix e)).1, ?_⟩
  exact ha _ _ (Or.inl ⟨_, List.mem_map.mpr ⟨i, mem_finRange _, rfl⟩, e⟩)

private def active (v : Fin n) := v ∈ A.bodies j ∨ v ∈ (B.paths j).flatten

private theorem arm_active (i : Bool × Fin r) {v : Fin n} (hv : v ∈ (A.arm j i).full) :
    B.active j v := by
  rcases mem_append.mp hv with h | h
  · exact Or.inl (A.mem_bodies.mpr ⟨i, h⟩)
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨b, i⟩ := i
  refine Or.inr (mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, mem_finRange _, rfl⟩, ?_⟩)
  cases b
  · exact mem_of_head? (B.head j i)
  · exact mem_of_getLast? (B.last j i)

private theorem active_shared {j j' : Fin k} (ne : j ≠ j') {v : Fin n}
    (h : B.active j v) (h' : B.active j' v) : v ∈ A.seeds := by
  have path {j} (h : v ∈ (B.paths j).flatten) : ∃ i, v ∈ B.path j i := by
    obtain ⟨l, hl, hv⟩ := mem_flatten.mp h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨i, hv⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨i, hi⟩ := A.mem_bodies.mp h
    obtain ⟨i', hi'⟩ := A.mem_bodies.mp h'
    exact (A.unique _ _ _ _ _ (A.body_full hi) (A.body_full hi')).2.resolve_left ne
  · obtain ⟨i, hi⟩ := path h'
    exact ((B.avoid _ _ _ hi).2 j h).elim
  · obtain ⟨i, hi⟩ := path h
    exact ((B.avoid _ _ _ hi).2 j' h').elim
  · obtain ⟨i, hi⟩ := path h
    obtain ⟨i', hi'⟩ := path h'
    exact (ne (B.unique _ _ _ _ _ hi hi').1).elim

private theorem support {u v : Fin n} (h : B.needs j u v) :
    B.active j u ∧ B.active j v ∧ ¬(u ∈ A.seeds ∧ v ∈ A.seeds) := by
  have path {x y} (h : Uses (B.paths j) x y) :
      B.active j x ∧ B.active j y ∧ x ∉ A.seeds ∧ y ∉ A.seeds := by
    obtain ⟨l, hl, h⟩ := h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    have aux {w} (hw : w ∈ [x, y]) : B.active j w ∧ w ∉ A.seeds :=
      ⟨Or.inr (mem_flatten.mpr ⟨_, hl, h.subset hw⟩),
        fun hs => (B.avoid _ _ _ (h.subset hw)).2 j (A.seed_body j hs)⟩
    obtain ⟨hx, hx'⟩ := aux (show x ∈ [x, y] by simp)
    obtain ⟨hy, hy'⟩ := aux (show y ∈ [x, y] by simp)
    exact ⟨hx, hy, hx', hy'⟩
  have arm {x y} (i : Bool × Fin r) (h : [x, y] <:+: (A.arm j i).full) :
      B.active j x ∧ B.active j y ∧ ¬(x ∈ A.seeds ∧ y ∈ A.seeds) := by
    have hx := h.subset (show x ∈ [x, y] by simp)
    have hy := h.subset (show y ∈ [x, y] by simp)
    refine ⟨B.arm_active _ _ hx, B.arm_active _ _ hy, ?_⟩
    rintro ⟨hs, ht⟩
    have e := Option.some.inj ((A.first j i x hx hs).symm.trans (A.first j i y hy ht))
    exact ((A.simple j i).sublist h.sublist).notMem (by simp [e])
  rcases h with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨w, hw, h⟩
  · obtain ⟨h₁, h₂, h₃, _⟩ := path h
    exact ⟨h₁, h₂, fun he => h₃ he.1⟩
  · exact arm (false, i) h
  · obtain ⟨h₁, h₂, h₃⟩ := arm (true, i) h
    exact ⟨h₂, h₁, fun he => h₃ he.symm⟩
  · obtain ⟨i, hi⟩ := B.pair j w hw
    obtain ⟨h₁, h₂, h₃, h₄⟩ := path (x := B.x j w) (y := B.y j w)
      ⟨_, List.mem_map.mpr ⟨i, mem_finRange _, rfl⟩, hi⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₁, Or.inl hw, fun he => h₃ he.1⟩
    · exact ⟨Or.inl hw, h₂, fun he => h₄ he.2⟩

/-- Different rounds need disjoint sets of directed arcs, though they share seeds. -/
theorem separate {j j' : Fin k} (ne : j ≠ j') {u v : Fin n} (h : B.needs j u v) :
    ¬ B.needs j' u v := by
  intro h'
  obtain ⟨hu, hv, hn⟩ := B.support _ h
  obtain ⟨hu', hv', _⟩ := B.support _ h'
  exact hn ⟨B.active_shared ne hu hu', B.active_shared ne hv hv'⟩

end Reservations

/-- The union of two relations with bounded incidence has incidence at most the sum. -/
private theorem Sparse.union {F G : V → V → Prop} {a b : ℕ} (h : Sparse F a) (h' : Sparse G b) :
    Sparse (fun u v => F u v ∨ G u v) (a + b) := by
  classical
  intro x
  obtain ⟨N, hn, he⟩ := h x
  obtain ⟨M, hm, he'⟩ := h' x
  refine ⟨N ∪ M, (card_union_le _ _).trans (Nat.add_le_add hn hm), ?_⟩
  intro y e
  rcases e with (e | e) | (e | e)
  · exact mem_union_left _ (he y (Or.inl e))
  · exact mem_union_right _ (he' y (Or.inl e))
  · exact mem_union_left _ (he y (Or.inr e))
  · exact mem_union_right _ (he' y (Or.inr e))

private theorem sparse_family {ι : Type*} (p : ι → List V)
    (hn : ∀ i, (p i).Nodup) (hd : Pairwise fun i j => (p i).Disjoint (p j)) :
    Sparse (fun u v => ∃ i, [u, v] <:+: p i) 2 := by
  classical
  intro u
  by_cases h : ∃ i, u ∈ p i
  · obtain ⟨i, hi⟩ := h
    have eq {j} (h : u ∈ p j) : j = i := of_not_not fun ne => hd ne h hi
    let next (l : List V) := l[l.idxOf u + 1]?.getD u
    have succ {v} {l : List V} (h : [u, v] <:+: l) (hnd : l.Nodup) : v = next l := by
      obtain ⟨s, t, rfl⟩ := h
      simp only [List.append_assoc, cons_append, nil_append] at hnd ⊢
      have hnot : u ∉ s := fun e => hnd.disjoint e (by simp)
      simp only [next, idxOf_append_of_notMem hnot, idxOf_cons_self, Nat.add_zero]
      rw [getElem?_append_right (by omega)]
      simp
    refine ⟨{next (p i), next (p i).reverse}, (card_insert_le _ _).trans (by simp), ?_⟩
    rintro v (⟨j, he⟩ | ⟨j, he⟩)
    · obtain rfl := eq (j := j) (he.subset (by simp))
      exact Finset.mem_insert.mpr (Or.inl (succ he (hn _)))
    · obtain rfl := eq (j := j) (he.subset (by simp))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (succ (by simpa using he.reverse) (nodup_reverse.mpr (hn _)))))
  · refine ⟨∅, by simp, ?_⟩
    rintro v (⟨i, he⟩ | ⟨i, he⟩) <;> exact (h ⟨i, he.subset (by simp)⟩).elim

namespace Reservations

variable (B : Reservations A) (j : Fin k)

private theorem sparse_locks : Sparse (fun u v => ∃ w ∈ A.bodies j,
    (u = B.x j w ∧ v = w) ∨ (u = w ∧ v = B.y j w)) 2 := by
  let p (w : ↥(A.bodies j)) := [B.x j w, w.val, B.y j w]
  have out {w} (hw : w ∈ A.bodies j) {u} (hu : u ∈ [B.x j w, B.y j w]) : u ∉ A.bodies j := by
    obtain ⟨i, h⟩ := B.pair j w hw
    exact (B.avoid _ _ _ (h.subset hu)).2 j
  have hn (w) : (p w).Nodup := by
    obtain ⟨i, h⟩ := B.pair j w w.property
    have hxy : B.x j w ≠ B.y j w := by simpa using (B.simple _ _).sublist h.sublist
    have hx : B.x j w ≠ w.val := fun e => out w.property (by simp [e]) w.property
    have hy : w.val ≠ B.y j w := fun e => out w.property (by simp [← e]) w.property
    simp [p, hx, hy, hxy]
  have split (w) {u} (h : u ∈ p w) : u = w.val ∨ u ∈ [B.x j w, B.y j w] := by
    simp only [p, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hd : Pairwise fun v w => (p v).Disjoint (p w) := by
    intro v w ne u hu hu'
    rcases split v hu with e | e <;> rcases split w hu' with e' | e'
    · exact ne (Subtype.ext (e.symm.trans e'))
    · exact out w.property e' (e.symm ▸ v.property)
    · exact out v.property e (e'.symm ▸ w.property)
    · exact B.distinct _ _ v.property _ w.property (fun h => ne (Subtype.ext h)) e e'
  have sub {u v} (h : ∃ w ∈ A.bodies j,
      (u = B.x j w ∧ v = w) ∨ (u = w ∧ v = B.y j w)) : ∃ i, [u, v] <:+: p i := by
    obtain ⟨w, hw, he⟩ := h
    refine ⟨⟨w, hw⟩, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨[], [_], rfl⟩
    · exact ⟨[_], [], rfl⟩
  intro x
  obtain ⟨N, hn, he⟩ := sparse_family p hn hd x
  exact ⟨N, hn, fun _ h => he _ (h.imp sub sub)⟩

/-- The arcs reserved by any round have at most eight incident neighbors per vertex. -/
theorem sparse_needs : Sparse (B.needs j) 8 := by
  have hp := sparse_family (B.path j) (B.simple j)
    (fun i i' ne _ h h' => ne (B.unique _ _ _ _ _ h h').2)
  have hs (b) := sparse_family (fun i => (A.arm j (b, i)).full)
    (fun i => A.simple _ _) (fun i i' ne x h h' =>
      ne (Prod.mk.inj (A.unique j (b, i) j (b, i') x h h').1).2)
  have he : Sparse (fun u v => ∃ i, [v, u] <:+: (A.arm j (true, i)).full) 2 := by
    intro x
    obtain ⟨N, hn, hg⟩ := hs true x
    exact ⟨N, hn, fun _ h => hg _ h.symm⟩
  have hpath : Sparse (Uses (B.paths j)) 2 := by
    intro x
    obtain ⟨N, hn, hg⟩ := hp x
    have sub {a b} (h : Uses (B.paths j) a b) : ∃ i, [a, b] <:+: B.path j i := by
      obtain ⟨l, hl, h⟩ := h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨i, h⟩
    exact ⟨N, hn, fun _ h => hg _ (h.imp sub sub)⟩
  exact hpath.union ((hs false).union (he.union (B.sparse_locks j)))

end Reservations

end MathlibExt.GraphTheory.TournamentPaths
