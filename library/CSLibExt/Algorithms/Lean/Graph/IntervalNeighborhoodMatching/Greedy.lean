/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
import Mathlib.Data.List.MinMax
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Earliest deadlines for matching interval neighborhoods

Each left vertex is a job with an inclusive window of right vertices. Scanning the slots in
increasing order, assign an available job whose right endpoint is smallest. The output is a
matching in the existing bipartite graph API. The exchange argument works even if not every job
can be served and allows arbitrary ties and windows containing no available slot.
-/

public section

namespace Cslib.Algorithms.Lean.IntervalNeighborhoodMatching

open Finset BipartiteMatching

variable {a b : ℕ} (lo hi : Fin a → ℕ)

/-- **A job is eligible at a slot.** Its release index is no later than the slot and
its deadline is no earlier. The endpoints are inclusive; out-of-range or reversed
endpoints may leave a job with no eligible slot.

Source: Feng, Tang, Wang and Wu, [§2](https://arxiv.org/pdf/2609.05057v1#page=7), for
consecutive neighborhoods. The windows here need not have a common length. -/
abbrev Eligible (i : Fin a) (s : Fin b) : Prop := lo i ≤ s.val ∧ s.val ≤ hi i


/-- **The bipartite adjacency lists of the windows.** The neighbors of a job are exactly
the available slot indices lying in its window, in increasing order.

Source: Feng et al., [§2](https://arxiv.org/pdf/2609.05057v1#page=7), for the interval
representation; the graph adapter is given here. -/
@[expose] def neighbors (b : ℕ) (i : Fin a) : List (Fin b) :=
  (List.finRange b).filter fun s => decide (Eligible lo hi i s)

private lemma edge {i : Fin a} {s : Fin b} : s ∈ neighbors lo hi b i ↔ Eligible lo hi i s := by
  simp [neighbors]

private def pick (jobs : List (Fin a)) (s : Fin b) :=
  (jobs.filter fun i => decide (Eligible lo hi i s)).minOn? hi

private lemma pick_spec (jobs : List (Fin a)) (s : Fin b) :
    match pick lo hi jobs s with
    | none => ∀ i ∈ jobs, ¬ Eligible lo hi i s
    | some x => x ∈ jobs ∧ Eligible lo hi x s ∧
        ∀ y ∈ jobs, Eligible lo hi y s → hi x ≤ hi y := by
  let L := jobs.filter fun i => decide (Eligible lo hi i s)
  by_cases h : L = []
  · simp only [pick,show jobs.filter (fun i => decide (Eligible lo hi i s)) = [] from h,
      List.minOn?_nil]
    intro i hi he; have m : i ∈ L := List.mem_filter.mpr ⟨hi,decide_eq_true he⟩; simp [h] at m
  · change match L.minOn? hi with | none => _ | some _ => _
    rw [List.minOn?_eq_some_minOn h]
    obtain ⟨m,e⟩ := List.mem_filter.mp (show L.minOn hi h ∈ L from List.minOn_mem ..)
    exact ⟨m,of_decide_eq_true e,fun y h₁ h₂ => List.apply_minOn_le_of_mem
      (f := hi) (show y ∈ L from List.mem_filter.mpr ⟨h₁,decide_eq_true h₂⟩)⟩

/-- **Scan the remaining slots.** At the current slot choose an eligible remaining job
of earliest deadline, removing that label from further consideration. If none is
eligible, leave the slot idle. Equal deadlines are resolved by the given job order.

Sources:
- F. Glover, *Maximum matching in a convex bipartite graph* (1967) (not read; unverified).
- Feng et al., [Lemma 3.2 and proof](https://arxiv.org/pdf/2609.05057v1#page=9), for a greedy
  exchange on equal-length windows. The slot-first form with unequal lengths is proved here. -/
def scan (jobs : List (Fin a)) : List (Fin b) → Finset (Fin a × Fin b)
  | [] => ∅
  | s :: rest => match pick lo hi jobs s with
    | none => scan jobs rest
    | some x => insert (x,s) (scan (jobs.filter (· != x)) rest)

private def Supported (jobs : List (Fin a)) (slots : List (Fin b)) (M : Finset (Fin a × Fin b)) :
    Prop := IsMatching (neighbors lo hi b) M ∧ ∀ p ∈ M, p.1 ∈ jobs ∧ p.2 ∈ slots

private lemma add_first {jobs : List (Fin a)} {slots : List (Fin b)} {x : Fin a} {s : Fin b}
    {M : Finset (Fin a × Fin b)} (feas : Supported lo hi (jobs.filter (· != x)) slots M)
    (notSlot : s ∉ slots) (job : x ∈ jobs) (elig : Eligible lo hi x s) :
    Supported lo hi jobs (s::slots) (insert (x,s) M) ∧ (x,s) ∉ M := by
  have diff {p} (hp : p ∈ M) : p.1 ≠ x ∧ p.2 ≠ s := by
    obtain ⟨j,t⟩ := feas.2 _ hp
    exact ⟨by simpa using (List.mem_filter.mp j).2,fun e => notSlot (e ▸ t)⟩
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,fun m => (diff m).1 rfl⟩
  · intro p hp; rcases mem_insert.mp hp with rfl | old
    · exact (edge lo hi).mpr elig
    · exact feas.1.edge _ old
  · intro p hp q hq eq
    rcases mem_insert.mp hp with rfl | m <;> rcases mem_insert.mp hq with rfl | k
    · rfl
    · exact ((diff k).1 eq.symm).elim
    · exact ((diff m).1 eq).elim
    · exact feas.1.left _ m _ k eq
  · intro p hp q hq eq
    rcases mem_insert.mp hp with rfl | m <;> rcases mem_insert.mp hq with rfl | k
    · rfl
    · exact ((diff k).2 eq.symm).elim
    · exact ((diff m).2 eq).elim
    · exact feas.1.right _ m _ k eq
  · intro p hp; rcases mem_insert.mp hp with rfl | m
    · exact ⟨job,List.mem_cons_self⟩
    · obtain ⟨i,t⟩ := feas.2 _ m; exact ⟨(List.mem_filter.mp i).1,List.mem_cons_of_mem _ t⟩

-- Remove the old occupant of the first slot. Swapping the two job labels elsewhere
-- replaces an occurrence of x later by y, at a slot still in y's window.
private lemma occupied {jobs : List (Fin a)} {slots : List (Fin b)} {M : Finset (Fin a × Fin b)}
    {x y : Fin a} {s : Fin b} (ok : Supported lo hi jobs (s::slots) M) (ys : (y, s) ∈ M)
    (order : ∀ u ∈ slots, s < u) (deadline : hi x ≤ hi y) :
    ∃ N, Supported lo hi (jobs.filter (· != x)) slots N ∧ M.card ≤ N.card + 1 := by
  let R := M.erase (y, s); let sw := Equiv.swap x y
  let f (p : Fin a × Fin b) := (sw p.1,p.2)
  have inj : Function.Injective f := fun p q h => Prod.ext (sw.injective (congrArg Prod.fst h))
    (show (f p).2 = (f q).2 from congrArg Prod.snd h)
  have info {p} (h : p ∈ R) : p ∈ M ∧ p.1 ≠ y ∧ p.2 ≠ s ∧ p.2 ∈ slots := by
    obtain ⟨ne,m⟩ := mem_erase.mp h
    have l : p.1 ≠ y := fun e => ne (ok.1.left _ m _ ys e)
    have r : p.2 ≠ s := fun e => ne (ok.1.right _ m _ ys e)
    exact ⟨m,l,r,(List.mem_cons.mp (ok.2 _ m).2).resolve_left r⟩
  have yJob := (ok.2 _ ys).1; have yEdge := (edge lo hi).mp (ok.1.edge _ ys)
  refine ⟨R.image f,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro q h; obtain ⟨p,m,rfl⟩ := mem_image.mp h
    obtain ⟨pm,ne,_,later⟩ := info m; have old := (edge lo hi).mp (ok.1.edge p pm)
    apply (edge lo hi).mpr; change Eligible lo hi (sw p.1) p.2; by_cases hit : p.1 = x
    · have hupper := old.2; rw [hit] at hupper; simp only [hit,sw,Equiv.swap_apply_left]
      exact ⟨yEdge.1.trans (order _ later).le,hupper.trans deadline⟩
    · simpa [sw,Equiv.swap_apply_of_ne_of_ne hit ne] using old
  · intro p hp q hq eq; obtain ⟨p,pm,rfl⟩ := mem_image.mp hp; obtain ⟨q,qm,rfl⟩ := mem_image.mp hq
    exact congrArg f (ok.1.left _ (info pm).1 _ (info qm).1 (sw.injective eq))
  · intro p hp q hq eq; obtain ⟨p,pm,rfl⟩ := mem_image.mp hp; obtain ⟨q,qm,rfl⟩ := mem_image.mp hq
    exact congrArg f (ok.1.right _ (info pm).1 _ (info qm).1 eq)
  · intro q h; obtain ⟨p,m,rfl⟩ := mem_image.mp h; obtain ⟨pm,ne,_,later⟩ := info m
    refine ⟨List.mem_filter.mpr ⟨?_,?_⟩,later⟩
    · change sw p.1 ∈ jobs; by_cases hit : p.1 = x
      · simpa [sw,hit] using yJob
      · simpa [sw,Equiv.swap_apply_of_ne_of_ne hit ne] using (ok.2 p pm).1
    · change (sw p.1 != x) = true; have same : sw y = x := Equiv.swap_apply_right ..
      exact bne_iff_ne.mpr (fun e => ne (sw.injective (e.trans same.symm)))
  · rw [card_image_of_injective _ inj]; exact (card_erase_add_one ys).symm.le

private lemma dropJob {jobs : List (Fin a)} {slots : List (Fin b)} {M : Finset (Fin a × Fin b)}
    (ok : Supported lo hi jobs slots M) (x : Fin a) :
    ∃ N, Supported lo hi (jobs.filter (· != x)) slots N ∧ M.card ≤ N.card + 1 := by
  let N := M.filter (fun p => p.1 ≠ x)
  refine ⟨N,⟨⟨fun p h => ok.1.edge _ (mem_filter.mp h).1,
    fun p h q k => ok.1.left _ (mem_filter.mp h).1 _ (mem_filter.mp k).1,
    fun p h q k => ok.1.right _ (mem_filter.mp h).1 _ (mem_filter.mp k).1⟩,?_⟩,?_⟩
  · intro p h; obtain ⟨m,ne⟩ := mem_filter.mp h
    exact ⟨List.mem_filter.mpr ⟨(ok.2 _ m).1,bne_iff_ne.mpr ne⟩,(ok.2 _ m).2⟩
  · by_cases used : ∃ q ∈ M, q.1 = x
    · obtain ⟨q,m,e⟩ := used
      have sub : M.erase q ⊆ N := by
        intro p hp; obtain ⟨ne,old⟩ := mem_erase.mp hp
        exact mem_filter.mpr ⟨old,fun h => ne (ok.1.left _ old _ m (h.trans e.symm))⟩
      have := card_le_card sub; have := card_erase_add_one m; omega
    · have eq : N = M := filter_true_of_mem (fun p h e => used ⟨p,h,e⟩)
      rw [eq]; omega

private lemma skipSlot {jobs : List (Fin a)} {slots : List (Fin b)} {M : Finset (Fin a × Fin b)}
    {s : Fin b} (ok : Supported lo hi jobs (s::slots) M) (free : ∀ y, (y, s) ∉ M) :
    Supported lo hi jobs slots M := by
  refine ⟨ok.1,fun p h => ⟨(ok.2 _ h).1,(List.mem_cons.mp (ok.2 _ h).2).resolve_left ?_⟩⟩
  intro e; exact free p.1 (e ▸ h)

private theorem scan_best (jobs : List (Fin a)) (slots : List (Fin b))
    (ord : slots.Pairwise (· < ·)) :
    Supported lo hi jobs slots (scan lo hi jobs slots) ∧ ∀ M, Supported lo hi jobs slots M →
      M.card ≤ (scan lo hi jobs slots).card := by
  induction slots generalizing jobs with
  | nil =>
    refine ⟨⟨⟨by simp [scan],by simp [scan],by simp [scan]⟩,by simp [scan]⟩,?_⟩
    intro M ok; have e : M = ∅ := eq_empty_iff_forall_notMem.mpr fun p m =>
      List.not_mem_nil (ok.2 _ m).2
    simp [e,scan]
  | cons s rest ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp ord
    have info := pick_spec lo hi jobs s; rw [scan]; cases eq : pick lo hi jobs s with
    | none =>
      rw [eq] at info; obtain ⟨old,best⟩ := ih jobs tail
      refine ⟨⟨old.1,fun p m => ⟨(old.2 _ m).1,List.mem_cons_of_mem _ (old.2 _ m).2⟩⟩,?_⟩
      intro M ok; apply best M; apply skipSlot lo hi ok
      intro y mem; exact info y (ok.2 _ mem).1 ((edge lo hi).mp (ok.1.edge _ mem))
    | some x =>
      rw [eq] at info; obtain ⟨mx,eligible,early⟩ := info
      obtain ⟨old,best⟩ := ih (jobs.filter (· != x)) tail
      obtain ⟨ok,fresh⟩ := add_first lo hi old (fun m => (lt_irrefl _ (order _ m))) mx eligible
      refine ⟨ok,?_⟩; intro M input; rw [card_insert_of_notMem fresh]
      have residual : ∃ N, Supported lo hi (jobs.filter (· != x)) rest N ∧ M.card ≤ N.card + 1 := by
        by_cases used : ∃ y, (y, s) ∈ M
        · obtain ⟨y,h⟩ := used; exact occupied lo hi input h order
            (early y (input.2 _ h).1 ((edge lo hi).mp (input.1.edge _ h)))
        · exact dropJob lo hi (skipSlot lo hi input (fun y m => used ⟨y,m⟩)) x
      obtain ⟨N,valid,le⟩ := residual; exact le.trans (Nat.add_le_add_right (best _ valid) 1)

/-- **Glover matching for interval neighborhoods.** Process each right vertex once from
left to right, assigning it to the first eligible unused job of smallest deadline. Return
the matched pairs rather than only their number.

Sources:
- F. Glover, *Maximum matching in a convex bipartite graph* (1967) (not read; unverified).
- Feng et al., [Lemma 3.2](https://arxiv.org/pdf/2609.05057v1#page=9), for their equal-length
  ordered greedy matching. The variable-window slot scan is proved here. -/
@[expose] def matching (b : ℕ) := scan lo hi (List.finRange a) (List.finRange b)

/-- **Maximum cardinality among all feasible assignments.** The scan assigns no job or
slot twice, uses only legal pairs, and no other matching in the same interval graph has
more pairs. The statement includes empty windows, unmatched jobs and idle slots.

Sources:
- F. Glover, *Maximum matching in a convex bipartite graph* (1967) (not read; unverified).
- Feng et al., [Lemma 3.2](https://arxiv.org/pdf/2609.05057v1#page=9), for an exchange proof
  with equal-length windows. Arbitrary release indices and deadlines are treated here. -/
theorem matching_spec (b : ℕ) : IsMatching (neighbors lo hi b) (matching lo hi b) ∧
    ∀ M, IsMatching (neighbors lo hi b) M → M.card ≤ (matching lo hi b).card := by
  have h := scan_best lo hi (List.finRange a) (List.finRange b) (List.sortedLT_finRange _).pairwise
  exact ⟨h.1.1,fun M ok => h.2 M ⟨ok,by simp⟩⟩

/-- **Agreement with general bipartite matching.** The specialized scan and the
augmenting-path solver on the same adjacency lists produce the same number of edges;
their tied witnesses need not agree.

Source: the greedy cardinality result of Glover (1967) (not read; unverified); see also Feng et al.,
[Lemma 3.2](https://arxiv.org/pdf/2609.05057v1#page=9). The algorithm comparison is proved here. -/
theorem card_eq_general (b : ℕ) : (matching lo hi b).card =
    (pairs (maxMatching (neighbors lo hi b))).card := by
  have h := matching_spec lo hi b
  exact le_antisymm (card_le_maxMatching h.1) (h.2 _ isMatching_maxMatching)

end Cslib.Algorithms.Lean.IntervalNeighborhoodMatching
