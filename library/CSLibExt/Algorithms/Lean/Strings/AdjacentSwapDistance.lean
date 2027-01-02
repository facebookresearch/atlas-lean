/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.AdjacentInversion
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Minimum adjacent swaps between words with repeated letters

Tag each letter by the number of earlier equal letters. The target positions of these
stable tags, read in source order, turn the problem into inversion counting. A shortest
script moves each next target tag to the front of the still-unfixed suffix. Positions
and occurrence numbers are zero-based. Equal adjacent letters may be exchanged but this
unit-cost operation makes no progress.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.WordSwap

variable {α β : Type*}

/-- **Occurrence tags from initial counters.** The next `a` receives its current counter,
then only the counter for `a` increases. Zero initial counters label the occurrences of
each letter successively from left to right.

Source: Vincent A. Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for
matching the kth copies of equal symbols. -/
def tagFrom [DecidableEq α] (c : α → ℕ) : List α → List (α × ℕ)
  | [] => []
  | x :: l => (x, c x) :: tagFrom (Function.update c x (c x + 1)) l

private abbrev tags [DecidableEq α] (l : List α) := tagFrom (fun _ => 0) l

private theorem fst_tag [DecidableEq α] (c : α → ℕ) (l : List α) :
    (tagFrom c l).map Prod.fst = l := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => simp [tagFrom, ih]

private theorem tag_mem [DecidableEq α] {a : α} {k : ℕ} (c : α → ℕ) (l : List α) :
    (a,k) ∈ tagFrom c l ↔ c a ≤ k ∧ k < c a + l.count a := by
  induction l generalizing c with
  | nil => simp [tagFrom]
  | cons x l ih =>
    by_cases eq : x = a
    · subst x; simp only [tagFrom, List.mem_cons, Prod.mk.injEq, true_and, ih, Function.update_self,
        List.count_cons_self]; omega
    · simp [tagFrom, Ne.symm eq, ih, eq]

private theorem tag_nodup [DecidableEq α] (c : α → ℕ) (l : List α) : (tagFrom c l).Nodup := by
  induction l generalizing c with
  | nil => exact .nil
  | cons x l ih =>
    rw [tagFrom, List.nodup_cons]; exact ⟨fun h => by simpa using (tag_mem _ _).mp h |>.1, ih _⟩

private theorem tag_perm [DecidableEq α] {s t : List α} (h : s.Perm t) :
    (tags s).Perm (tags t) := by
  apply (List.perm_ext_iff_of_nodup (tag_nodup _ _) (tag_nodup _ _)).mpr
  rintro ⟨a,k⟩; simp only [tag_mem, h.count_eq a]

private theorem tag_append [DecidableEq α] (c : α → ℕ) (p l : List α) :
    tagFrom c (p ++ l) = tagFrom c p ++ tagFrom (fun x => c x + p.count x) l := by
  induction p generalizing c with
  | nil => simp [tagFrom]
  | cons a p ih =>
    simp only [List.cons_append, tagFrom, ih, List.cons.injEq, true_and]
    congr 2; funext x; by_cases eq : x = a
    · subst x; simp [Nat.add_comm, Nat.add_left_comm]
    · simp [eq, Ne.symm eq]

/-- **Stable target positions.** Read the source from left to right and look up each
(letter, occurrence number) in the tagged target. For words of the same multiset these
are distinct valid target positions. `idxOf` returns target length for an absent tag;
the distance and script APIs reject such inputs rather than using this default.

Source: Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=8), for the
occurrence-to-position mapping. -/
def targetPositions [DecidableEq α] (s t : List α) : List ℕ :=
  (tagFrom (fun _ => 0) s).map (tagFrom (fun _ => 0) t).idxOf

private lemma tag_length [DecidableEq α] (c : α → ℕ) (p : List α) :
    (tagFrom c p).length = p.length := by simpa using congrArg List.length (fst_tag c p)

/-- **The kth occurrence maps to the kth target position for that letter.** Split both
words immediately before an `a`. If their prefixes contain the same number of copies of
`a`, the stable position at this source index is exactly the displayed target index.

Source: Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=8). -/
theorem targetPositions_at_occurrence [DecidableEq α] (a : α) (p q r u : List α)
    (same : p.count a = r.count a) :
    (targetPositions (p ++ a :: q) (r ++ a :: u))[p.length]? = some r.length := by
  let zero := fun _ : α => 0
  have fresh : (a, r.count a) ∉ tagFrom zero r := by
    rw [tag_mem]; simp [zero]
  have pos : (tagFrom zero (r ++ a :: u)).idxOf (a, r.count a) = r.length := by
    rw [tag_append, List.idxOf_append_of_notMem fresh]
    simp [zero, tagFrom, tag_length]
  change ((tagFrom zero (p ++ a :: q)).map (tagFrom zero (r ++ a :: u)).idxOf)[p.length]? = _
  rw [List.getElem?_map, tag_append zero p (a :: q)]
  rw [List.getElem?_append_right (by rw [tag_length])]
  simp [tag_length, tagFrom, zero, same, pos]

/-- **Inversion count of a keyed sequence.** Count all pairs of positions in increasing
order whose keys are strictly decreasing. The definition charges the smaller later keys
once to the current head; ties contribute zero.

Source: Cicirello, [§3.3, p. 8](https://arxiv.org/pdf/1905.02752v3#page=8), for inversions of
the target-position sequence. -/
private def inversions (key : β → ℕ) : List β → ℕ
  | [] => 0
  | x :: l => l.countP (fun y => decide (key y < key x)) + inversions key l

private lemma inv_map (key : β → ℕ) (l : List β) :
    List.inversionCount (l.map key) = inversions key l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.inversionCount, inversions, List.countP_map, ih, Function.comp_def]

/-- **Swap two neighboring positions.** Index `i` exchanges positions `i,i + 1`, returning
`none` if either is out of range. Even an exchange of two identical letters costs one.

Source: Cicirello, [§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for the
adjacent-swap edit operation. -/
def swapAt : ℕ → List α → Option (List α)
  | 0, a :: b :: l => some (b :: a :: l)
  | i + 1, x :: l => (swapAt i l).map (x :: ·)
  | _, _ => none

/-- **Replay a script of adjacent swaps.** Process indices against the current word in
order. A successful script of length `n` realizes exactly `n` adjacent swaps, and an
invalid index makes the whole replay fail.

Source: Cicirello, [§3.2, p. 7](https://arxiv.org/pdf/1905.02752v3#page=7), for distance by
unit-cost adjacent swaps; this executable replay semantics is given here. -/
def replay (l : List α) : List ℕ → Option (List α)
  | [] => some l
  | i :: is => (swapAt i l).bind (fun w => replay w is)

private lemma split_swap {i : ℕ} {l w : List α} (h : swapAt i l = some w) :
    ∃ p a b q, l = p ++ a :: b :: q ∧ w = p ++ b :: a :: q := by
  induction i generalizing l w with
  | zero => cases l with
    | nil => simp [swapAt] at h
    | cons a l => cases l with
      | nil => simp [swapAt] at h
      | cons b q => exact ⟨[],a,b,q,rfl,(Option.some.inj h).symm⟩
  | succ i ih => cases l with
    | nil => simp [swapAt] at h
    | cons x l =>
      cases eq : swapAt i l with
      | none => simp [swapAt,eq] at h
      | some v =>
        have hw : x :: v = w := by simpa [swapAt,eq] using h
        obtain ⟨p,a,b,q,hl,hv⟩ := ih eq
        exact ⟨x :: p,a,b,q,by simp [hl],by simp [← hw,hv]⟩

private theorem replay_perm {l w : List α} {s : List ℕ} (h : replay l s = some w) : l.Perm w := by
  induction s generalizing l with
  | nil => exact (Option.some.inj h) ▸ List.Perm.refl _
  | cons i s ih =>
    cases eq : swapAt i l with
    | none => simp [replay,eq] at h
    | some z =>
      obtain ⟨p,a,b,q,rfl,rfl⟩ := split_swap eq
      exact ((List.Perm.swap b a q).append_left p).trans (ih (by simpa [replay,eq] using h))

private lemma local_bound (key : β → ℕ) (p : List β) (a b : β) (q : List β) :
    inversions key (p ++ a :: b :: q) ≤ inversions key (p ++ b :: a :: q) + 1 := by
  induction p with
  | nil => simp only [List.nil_append,inversions,List.countP_cons]; split <;> split <;> omega
  | cons x p ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons]; omega

private theorem one_bound [DecidableEq α] (t : List α) {i : ℕ} {l w : List α}
    (h : swapAt i l = some w) :
    inversions (tags t).idxOf (tags l) ≤ inversions (tags t).idxOf (tags w) + 1 := by
  obtain ⟨p,a,b,q,rfl,rfl⟩ := split_swap h
  by_cases eq : a = b
  · subst b; omega
  let c := fun x => p.count x
  have commute : Function.update (Function.update c a (c a + 1)) b (c b + 1) =
      Function.update (Function.update c b (c b + 1)) a (c a + 1) := by
    funext x; by_cases h : x = a <;> by_cases h' : x = b <;> simp_all [Function.update]
  simp only [tags,tag_append,Nat.zero_add,tagFrom]
  change inversions _ (tagFrom _ p ++ (a,c a) :: (b,_) :: tagFrom _ q) ≤
    inversions _ (tagFrom _ p ++ (b,c b) :: (a,_) :: tagFrom _ q) + 1
  dsimp [c] at commute
  simp only [Function.update_of_ne eq, Function.update_of_ne (Ne.symm eq), commute]
  apply local_bound

private lemma sorted_keys [DecidableEq β] (l : List β) (nd : l.Nodup) :
    l.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij; simpa only [nd.idxOf_getElem] using hij

private lemma inv_zero (key : β → ℕ) {l : List β} (ord : l.Pairwise fun x y => key x < key y) :
    inversions key l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have none : l.countP (fun y => decide (key y < key x)) = 0 := by
      apply List.countP_eq_zero.mpr; intro y hy; simp [(List.pairwise_cons.mp ord).1 y hy |>.not_gt]
    simp [inversions,none,ih (List.pairwise_cons.mp ord).2]

private theorem lower [DecidableEq α] (t : List α) {s : List α} {moves : List ℕ}
    (ok : replay s moves = some t) : inversions (tags t).idxOf (tags s) ≤ moves.length := by
  induction moves generalizing s with
  | nil => obtain rfl : s = t := Option.some.inj ok
           rw [inv_zero _ (sorted_keys _ (tag_nodup _ _))]; rfl
  | cons i l ih =>
    cases eq : swapAt i s with
    | none => simp [replay,eq] at ok
    | some u =>
      have h := ih (by simpa [replay,eq] using ok)
      have step := one_bound t eq; simp only [List.length_cons]; omega

private lemma replay_append {l w : List α} {a : List ℕ} (h : replay l a = some w) (b : List ℕ) :
    replay l (a ++ b) = replay w b := by
  induction a generalizing l with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons i a ih =>
    cases e : swapAt i l with
    | none => simp [replay,e] at h
    | some v => simpa [replay,e] using ih (l := v) (by simpa [replay,e] using h)

private lemma replay_shift {l w : List α} {a : List ℕ} (h : replay l a = some w) (x : α) :
    replay (x :: l) (a.map Nat.succ) = some (x :: w) := by
  induction a generalizing l with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons i a ih =>
    cases e : swapAt i l with
    | none => simp [replay,e] at h
    | some v =>
      simpa [replay,swapAt,e] using ih (l := v) (by simpa [replay,e] using h)

private lemma swap_map (f : α → β) {l w : List α} {i : ℕ} (h : swapAt i l = some w) :
    swapAt i (l.map f) = some (w.map f) := by
  induction i generalizing l w with
  | zero => cases l with
    | nil => simp [swapAt] at h
    | cons a l => cases l with
      | nil => simp [swapAt] at h
      | cons b q => obtain rfl : b :: a :: q = w := Option.some.inj h; rfl
  | succ i ih => cases l with
    | nil => simp [swapAt] at h
    | cons x l =>
      cases e : swapAt i l with
      | none => simp [swapAt,e] at h
      | some u =>
        obtain rfl : x :: u = w := by simpa [swapAt,e] using h
        simp [swapAt,ih e]

private lemma replay_map (f : α → β) {l w : List α} {a : List ℕ} (h : replay l a = some w) :
    replay (l.map f) a = some (w.map f) := by
  induction a generalizing l with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons i a ih =>
    cases e : swapAt i l with
    | none => simp [replay,e] at h
    | some v => simpa [replay,swap_map f e] using ih (l := v) (by simpa [replay,e] using h)

/-- **Move a letter to the front by adjacent swaps.** For position `n`, emit the `n`
indices `n-1,…,0`, leaving all the other letters in their original relative order.

Source: Cicirello, [§3.2, p. 7](https://arxiv.org/pdf/1905.02752v3#page=7), for the edit model.
This move is used to return a replayable optimal script. -/
def frontMoves : ℕ → List ℕ
  | 0 => []
  | n + 1 => (frontMoves n).map Nat.succ ++ [0]

private theorem front_length (n : ℕ) : (frontMoves n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [frontMoves,ih]

private lemma front_replay (p : List β) (x : β) (q : List β) :
    replay (p ++ x :: q) (frontMoves p.length) = some (x :: (p ++ q)) := by
  induction p with
  | nil => rfl
  | cons y p ih =>
    simp only [List.cons_append, List.length_cons, frontMoves, replay_append (replay_shift ih y)]
    rfl

/-- **Alignment script on distinct occurrence labels.** Bring the next target label
to the start of the remaining source and shift all residual moves one position to the
right. The caller checks the multisets before invoking this worker.

Source: Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=8), for stable
occurrence alignment; the explicit indexed script and its proof are given here. -/
def align [DecidableEq β] (l : List β) : List β → List ℕ
  | [] => []
  | x :: t => frontMoves (l.idxOf x) ++ (align (l.erase x) t).map Nat.succ

private lemma inv_insert_min (key : β → ℕ) (p : List β) (x : β) (q : List β)
    (small : ∀ z ∈ p ++ q, key x < key z) :
    inversions key (p ++ x :: q) = inversions key (p ++ q) + p.length := by
  induction p with
  | nil =>
    have zero : q.countP (fun y => decide (key y < key x)) = 0 :=
      List.countP_eq_zero.mpr fun y hy => by simp [(small y hy).not_gt]
    simp [inversions,zero]
  | cons y p ih =>
    have lt := small y List.mem_cons_self
    have h := ih (fun z hz => small z (List.mem_cons_of_mem _ hz))
    simp only [List.cons_append,inversions,List.countP_append,List.countP_cons,lt,
      decide_true, ite_true,List.length_cons,h]; omega

private theorem align_spec [DecidableEq β] (key : β → ℕ) {l t : List β}
    (perm : l.Perm t) (sorted : t.Pairwise fun x y => key x < key y) :
    replay l (align l t) = some t ∧ (align l t).length = inversions key l := by
  induction t generalizing l with
  | nil => obtain rfl := perm.eq_nil; exact ⟨rfl,rfl⟩
  | cons x t ih =>
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (perm.mem_iff.mpr List.mem_cons_self)
    have rest : (p ++ q).Perm t := (List.perm_middle.symm.trans perm).cons_inv
    have small (y) (hy : y ∈ p ++ q) := (List.pairwise_cons.mp sorted).1 y (rest.mem_iff.mp hy)
    have fresh : x ∉ p := fun h => (Nat.lt_irrefl _) (small x (List.mem_append_left _ h))
    obtain ⟨steps,length⟩ := ih rest (List.pairwise_cons.mp sorted).2
    simp only [align, List.idxOf_append_of_notMem fresh, List.idxOf_cons_self, Nat.add_zero,
      List.erase_append_right _ fresh, List.erase_cons_head]
    refine ⟨?_, ?_⟩
    · rw [replay_append (front_replay p x q)]; exact replay_shift steps x
    · simp [front_length,length,inv_insert_min key p x q small,Nat.add_comm]

/-- **Stable target positions form a permutation.** For equal-multiset words each target
position occurs exactly once; source and target copies of the same letter match by
occurrence number, not by an arbitrary bijection between duplicates.

Source: Cicirello, [§3.3, p. 8](https://arxiv.org/pdf/1905.02752v3#page=8). -/
theorem targetPositions_perm_range [DecidableEq α] {s t : List α} (h : s.Perm t) :
    (targetPositions s t).Perm (List.range t.length) := by
  have perm := (tag_perm h).map (tags t).idxOf
  have len : (tags t).length = t.length := by
    simpa using congrArg List.length (fst_tag (fun _ => 0) t)
  have eq : (tags t).map (tags t).idxOf = List.range t.length := by
    apply List.ext_getElem (by simp [len]); intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_range,(tag_nodup (fun _ => 0) t).idxOf_getElem]
  rw [eq] at perm; exact perm

/-- **Shortest adjacent-swap script for words.** Reject unequal multiplicities. Otherwise
tag both words and align the tagged lists. The indices act on the original letters;
no relabeling is part of the edit script.

Source: Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for stable
occurrence matching. The executable witness is constructed here. -/
def shortestScript? [DecidableEq α] (s t : List α) : Option (List ℕ) :=
  if s.Perm t then some (align (tagFrom (fun _ => 0) s) (tagFrom (fun _ => 0) t)) else none

/-- **Adjacent-swap distance by stable inversions.** Return `none` for incompatible
multiplicities and otherwise the inversion count of the target positions in source order.
No total order on the alphabet is needed.

Source: Cicirello, [§3.3, p. 8](https://arxiv.org/pdf/1905.02752v3#page=8). The direct count
here does not assert the complexity of the paper's faster algorithms. -/
def distance? [DecidableEq α] (s t : List α) : Option ℕ :=
  if s.Perm t then some (List.inversionCount (targetPositions s t)) else none

/-- **A stable script attains the minimum possible number of adjacent swaps.** The
returned indices replay to the target, their number is exactly the stable inversion
count, and no successful script is shorter. Equal-letter swaps are included among the
competitors at unit cost, even though they do not change the word.

Source: Cicirello, [§§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7). -/
theorem shortestScript_spec [DecidableEq α] {s t : List α} (h : s.Perm t) :
    ∃ moves, shortestScript? s t = some moves ∧ replay s moves = some t ∧
      moves.length = List.inversionCount (targetPositions s t) ∧
      IsLeast {n : ℕ | ∃ steps, replay s steps = some t ∧ steps.length = n} moves.length := by
  let moves := align (tags s) (tags t)
  obtain ⟨tagged,sz⟩ := align_spec (tags t).idxOf (tag_perm h) (sorted_keys _ (tag_nodup _ _))
  have real : replay s moves = some t := by
    simpa only [tags, fst_tag] using replay_map Prod.fst tagged
  have size : moves.length = List.inversionCount (targetPositions s t) := by
    rw [targetPositions,inv_map]; exact sz
  refine ⟨moves,by simp [shortestScript?,h,moves,tags],real,size,⟨⟨moves,real,rfl⟩,?_⟩⟩
  rintro _ ⟨steps,ok,rfl⟩; exact sz.trans_le (lower t ok)

/-- **Stable matching minimizes inversions among occurrence assignments.** Arbitrarily
label identical letters by distinct identities. If the two lists of identities are
permutations and erasing labels gives the input words, that assignment's inversions
are at least the inversion count obtained by matching equal letters in occurrence order.

Source: Cicirello, [§3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=8), for the
stable assignment and the extra crossings caused by mismatching repeated copies. -/
theorem stable_le_of_labeling [DecidableEq α] [DecidableEq β] (letter : β → α)
    {l r : List β} (ids : l.Perm r) (unique : r.Nodup) :
    List.inversionCount (targetPositions (l.map letter) (r.map letter)) ≤
      List.inversionCount (l.map r.idxOf) := by
  obtain ⟨steps,size⟩ := align_spec r.idxOf ids (sorted_keys r unique)
  have bound := lower (r.map letter) (replay_map letter steps)
  rw [targetPositions,inv_map,inv_map]; exact bound.trans_eq size

/-- **Impossible transformations are exactly the multiplicity mismatches.** `none`
means there is no legal adjacent-swap script, equivalently some letter occurs a
different number of times in the two words. In particular equal lengths alone do not
ensure that the distance exists.

Source: Cicirello, [§3.2, p. 7](https://arxiv.org/pdf/1905.02752v3#page=7), for compatibility
of words under adjacent swaps. -/
theorem distance_none_iff [DecidableEq α] (s t : List α) :
    (distance? s t = none ↔ ¬ ∃ steps, replay s steps = some t) ∧
      (distance? s t = none ↔ ∃ x, s.count x ≠ t.count x) := by
  by_cases h : s.Perm t
  · obtain ⟨m,_,hm,_,_⟩ := shortestScript_spec h
    simp [distance?,h,show ∃ m, replay s m = some t from ⟨m,hm⟩,h.count_eq]
  · have no : ¬ ∃ m, replay s m = some t := fun ⟨_,hm⟩ => h (replay_perm hm)
    have different : ∃ x, s.count x ≠ t.count x := by simpa [List.perm_iff_count] using h
    simp [distance?,h,no,different]

/-- **Numerical distance is the minimum length among successful scripts.** In particular
the minimum is attained, not just a lower bound. This characterization also rules out
any finite output on inputs of unequal multiplicities.

Source: Cicirello, [§§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7). -/
theorem distance_eq_some_iff [DecidableEq α] (s t : List α) (n : ℕ) : distance? s t = some n ↔
    IsLeast {k : ℕ | ∃ steps, replay s steps = some t ∧ steps.length = k} n := by
  by_cases h : s.Perm t
  · obtain ⟨m,_,_,len,least⟩ := shortestScript_spec h
    simp only [distance?, h, ↓reduceIte, Option.some.injEq, ← len]
    exact ⟨fun eq => eq ▸ least, fun least' => least.unique least'⟩
  · simp only [distance?, h, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨⟨m,ok,_⟩,_⟩; exact h (replay_perm ok)

end Cslib.Algorithms.Lean.WordSwap
