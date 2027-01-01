/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.AdjacentInversion
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Optimal contiguous blocks by adjacent swaps

The input fixes symbol multiplicities but not their block order. A crossing cost belongs
to each ordered pair of distinct symbols: if `a` is placed before `b`, occurrences
of `b` that originally preceded `a` must cross it. A subset table minimizes these
pair costs, and an indexed adjacent-swap script realizes the chosen ordering.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BlockGrouping

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Ordered occurrence-pair count.** Count position pairs in the source word where
an occurrence of `b` comes before an occurrence of `a`. Multiplicities are retained:
two symbols need not occur equally often. For a duplicate-free block order, only pairs
of different symbols contribute to its score.

Source: Cicirello, [§§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for
occurrence-based inversion costs for a fixed target. The block-order objective is proved here. -/
def before (b a : α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x = b then xs.count a else 0) + before b a xs

/-- **Occurrence-pair score for a block order.** For a duplicate-free order, placing
`a` first charges each occurrence of a later symbol that precedes an occurrence of `a`
in the input. If the order contains every input symbol, the score is the swap distance
to the resulting grouped word.

Source: Cicirello, [§§3.2–3.3](https://arxiv.org/pdf/1905.02752v3#page=7), for adjacent-swap
distance via inversions at a fixed target. The pair-count formula for blocks is proved here. -/
def score (word : List α) : List α → ℕ
  | [] => 0
  | a :: rest => (∑ b ∈ rest.toFinset, before b a word) + score word rest

private def earlier (o : List α) (y x : α) : Bool := decide
  (y ∈ o ∧ x ∈ o ∧ o.idxOf y < o.idxOf x)

private lemma earlier_add {o : List α} {a : α} (notin : a ∉ o) (y x : α) :
    earlier (a :: o) y x = (decide (y = a ∧ x ∈ o) || earlier o y x) := by
  by_cases ey : y = a <;> by_cases ex : x = a <;>
    simp [earlier,List.idxOf_cons,ey,ex,notin,beq_iff_eq] <;> grind

private lemma count_earlier {o : List α} {a : α} (notin : a ∉ o) (x : α) (xs : List α) :
    xs.countP (fun y => earlier (a :: o) y x) = (if x ∈ o then xs.count a else 0) +
      xs.countP (fun y => earlier o y x) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.countP_cons,earlier_add notin,ih,List.countP_cons,List.count_cons]
    by_cases h : x ∈ o <;> by_cases eq : y = a
    <;> simp [h,eq,earlier,notin,beq_iff_eq] <;> omega

private lemma score_nil_word (o : List α) : score ([] : List α) o = 0 := by
  induction o with
  | nil => rfl
  | cons a o ih => simp [score,before,ih]

private lemma score_cons_word {o : List α} (nd : o.Nodup) (x : α) (xs : List α) :
    score (x :: xs) o = score xs o + xs.countP (fun y => earlier o y x) := by
  induction o with
  | nil => simp [score,earlier]
  | cons a o ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    simp only [score,before,sum_add_distrib,sum_ite_eq, List.mem_toFinset,ih tail,count_earlier out]
    omega

/-- **The fixed-order block score equals the inversion count of ranks.** For a
duplicate-free order containing all source symbols, the score counts precisely the
inversions in the source mapped to block ranks. Equal occurrences contribute zero.

Source: Cicirello, [§§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for the
fixed-target inversion principle. The identification with block ranks is proved here. -/
theorem score_eq_inversions (word o : List α) (nd : o.Nodup) (covers : ∀ x ∈ word, x ∈ o) :
    score word o = (word.map o.idxOf).inversionCount := by
  induction word with
  | nil => exact score_nil_word _
  | cons x xs ih =>
    have hx := covers x List.mem_cons_self
    have hs (y) (hy : y ∈ xs) := covers y (List.mem_cons_of_mem _ hy)
    rw [score_cons_word nd,ih hs,List.map_cons,List.inversionCount,List.countP_map,add_comm]
    congr 1; apply List.countP_congr; intro y hy; simp [earlier,hs y hy,hx]

/-- **One legal indexed adjacent swap.** Index `i` interchanges positions `i` and
`i+1`. An out-of-bounds request fails, including a request at the final position.

Source: Cicirello, [§3.2, Eq. (10)](https://arxiv.org/pdf/1905.02752v3#page=7), for the elementary
move. This operation gives a replayable certificate for the optimized block target. -/
def exchange : ℕ → List α → Option (List α)
  | 0, a :: b :: xs => some (b :: a :: xs)
  | i+1, a :: xs => (exchange i xs).map (a :: ·)
  | _, _ => none

/-- **Replay a block-grouping swap script.** Apply zero-based adjacent swap indices in
order, rejecting invalid moves. The cost is the number of indices, not a distance to
a target supplied independently of the script.

Source: Cicirello, [§3.2, Eq. (10)](https://arxiv.org/pdf/1905.02752v3#page=7). -/
def replay (xs : List α) : List ℕ → Option (List α)
  | [] => some xs
  | i :: is => (exchange i xs).bind (fun ys => replay ys is)

omit [DecidableEq α] in
private lemma exchange_prefix (p : List α) (a b : α) (s : List α) :
    exchange p.length (p ++ a :: b :: s) = some (p ++ b :: a :: s) := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.length_cons,List.cons_append,exchange,ih,Option.map_some]

omit [DecidableEq α] in
private lemma exchange_decomp {xs ys : List α} {i : ℕ} (ok : exchange i xs = some ys) :
    ∃ p a b s, xs = p ++ a :: b :: s ∧ ys = p ++ b :: a :: s := by
  induction i generalizing xs ys with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a xs => cases xs with
      | nil => contradiction
      | cons b s => exact ⟨[],a,b,s,rfl,(Option.some.inj ok).symm⟩
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases h : exchange i xs with
      | none => simp [exchange,h] at ok
      | some z =>
        have eq : x :: z = ys := by simpa [exchange,h] using ok
        obtain ⟨p,a,b,s,rfl,rfl⟩ := ih h
        exact ⟨x :: p,a,b,s,rfl,eq.symm⟩

omit [DecidableEq α] in
private lemma replay_perm {xs ys : List α} {steps : List ℕ} (ok : replay xs steps = some ys) :
    xs.Perm ys := by
  induction steps generalizing xs with
  | nil => obtain rfl : xs = ys := Option.some.inj ok; exact .refl _
  | cons i is ih =>
    cases h : exchange i xs with
    | none => simp [replay,h] at ok
    | some z =>
      have rest : replay z is = some ys := by simpa [replay,h] using ok
      obtain ⟨p,a,b,s,rfl,rfl⟩ := exchange_decomp h
      exact ((List.Perm.swap ..).append_left p).trans (ih rest)

omit [DecidableEq α] in
private lemma inv_bound (rank : α → ℕ) {xs ys : List α} {steps : List ℕ}
    (ok : replay xs steps = some ys) :
    (xs.map rank).inversionCount ≤ steps.length + (ys.map rank).inversionCount := by
  induction steps generalizing xs with
  | nil => obtain rfl : xs = ys := Option.some.inj ok; simp
  | cons i is ih =>
    cases h : exchange i xs with
    | none => simp [replay,h] at ok
    | some z =>
      have rest := ih (xs := z) (by simpa [replay,h] using ok)
      obtain ⟨p,a,b,s,rfl,rfl⟩ := exchange_decomp h
      have one : ((p ++ a :: b :: s).map rank).inversionCount ≤
          ((p ++ b :: a :: s).map rank).inversionCount + 1 := by
        simp only [List.map_append,List.map_cons]
        rcases lt_trichotomy (rank b) (rank a) with lt|eq|gt
        · exact (List.inversionCount_adjacent_swap _ _ _ _ lt).symm.le
        · rw [eq]; omega
        · have rev := List.inversionCount_adjacent_swap (p.map rank) _ _ (s.map rank) gt; omega
      simp only [List.length_cons]; omega

private lemma sorted_zero {rs : List ℕ} (h : rs.Pairwise (· ≤ ·)) : rs.inversionCount = 0 := by
  induction rs with
  | nil => rfl
  | cons a l ih =>
    have pair := List.pairwise_cons.mp h
    have no : l.countP (fun b => decide (b < a)) = 0 := by
      apply List.countP_eq_zero.mpr; intro b hb; simp [not_lt.mpr (pair.1 b hb)]
    simp [List.inversionCount,no,ih pair.2]

/-- **Bubble script on block ranks.** Repeatedly swap the leftmost adjacent inversion,
recording its prefix length. Fuel can be taken to be the initial inversion count:
each actual move removes exactly one rank inversion, even with repeated ranks.

Source: Cicirello, [§§3.2–3.3](https://arxiv.org/pdf/1905.02752v3#page=7), for the inversion/adjacent-swap
correspondence. The script uses the existing `List.adjacentInversion` search. -/
def unwind (rs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => match rs.adjacentInversion with
    | none => []
    | some (p,a,b,s) => p.length :: unwind (p ++ b :: a :: s) k

private lemma unwind_spec (rs : List ℕ) (k : ℕ) (fuel : rs.inversionCount ≤ k) :
    ∃ zs, replay rs (unwind rs k) = some zs ∧ zs.Pairwise (· ≤ ·) ∧
      (unwind rs k).length = rs.inversionCount := by
  induction k generalizing rs with
  | zero =>
    have no : rs.adjacentInversion = none := by
      cases h : rs.adjacentInversion with
      | none => rfl
      | some t =>
        obtain ⟨p,a,b,s⟩ := t; obtain ⟨rfl,lt⟩ := List.adjacentInversion_spec _ _ _ _ _ h
        have drop := List.inversionCount_adjacent_swap p a b s lt; omega
    exact ⟨rs,rfl,List.pairwise_le_of_adjacentInversion_eq_none _ no,by
      simpa [unwind] using (Nat.eq_zero_of_le_zero fuel).symm⟩
  | succ k ih =>
    cases found : rs.adjacentInversion with
    | none =>
      have sorted := List.pairwise_le_of_adjacentInversion_eq_none _ found
      exact ⟨rs,by simp [unwind,found,replay],sorted,by simp [unwind,found,sorted_zero sorted]⟩
    | some t =>
      obtain ⟨p,a,b,s⟩ := t; obtain ⟨rfl,lt⟩ := List.adjacentInversion_spec _ _ _ _ _ found
      have drop := List.inversionCount_adjacent_swap p a b s lt
      obtain ⟨zs,reached,ord,len⟩ := ih (p ++ b :: a :: s) (by omega)
      exact ⟨zs,by simpa [unwind,found,replay,exchange_prefix] using reached,ord,by
        simp only [unwind,found,List.length_cons,len,drop]⟩

omit [DecidableEq α] in
private lemma exchange_map {β : Type*} (f : α → β) (i : ℕ) (xs : List α) :
    exchange i (xs.map f) = (exchange i xs).map (List.map f) := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ i ih => cases xs with
    | nil => rfl
    | cons a xs => simp only [List.map_cons,exchange,ih,Option.map_map]; rfl

omit [DecidableEq α] in
private lemma replay_map {β : Type*} (f : α → β) (steps : List ℕ) (xs : List α) :
    replay (xs.map f) steps = (replay xs steps).map (List.map f) := by
  induction steps generalizing xs with
  | nil => rfl
  | cons i is ih =>
    simp only [replay,exchange_map]; cases exchange i xs with
    | none => rfl
    | some z => exact ih z

/-- **Word spelled by an order of its symbol blocks.** For each symbol in `order`,
write a whole block with its multiplicity in `word`. If the order lists each occurring
symbol once, this concatenation uses every occurrence exactly once.

Source: Cicirello, [§3.1–3.2](https://arxiv.org/pdf/1905.02752v3#page=7), for equal multiplicities
of permuted words. The target family of contiguous blocks is defined here. -/
def blocks (word order : List α) : List α :=
  order.flatMap (fun a => List.replicate (word.count a) a)

private lemma block_count (word o : List α) (nd : o.Nodup) (x : α) :
    (blocks word o).count x = if x ∈ o then word.count x else 0 := by
  induction o with
  | nil => simp [blocks]
  | cons a o ih =>
    have sub := List.nodup_cons.mp nd
    change (List.replicate _ a ++ blocks word o).count x = _
    rw [List.count_append,List.count_replicate,ih sub.2]; by_cases eq : a = x
    · subst x; simp [sub.1]
    · simp [eq,Ne.symm eq]

private lemma blocks_perm (word o : List α) (nd : o.Nodup) (cover : ∀ x ∈ word, x ∈ o) :
    word.Perm (blocks word o) := by
  apply List.perm_iff_count.mpr; intro x; rw [block_count _ _ nd]; split <;> rename_i h
  · rfl
  · exact List.count_eq_zero.mpr (fun hx => h (cover _ hx))

private lemma order_sorted (o : List α) (nd : o.Nodup) :
    o.Pairwise (fun a b => o.idxOf a ≤ o.idxOf b) := by
  induction o with
  | nil => exact .nil
  | cons a o ih =>
    have sub := List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr; refine ⟨fun b _ => by simp,?_⟩
    apply (ih sub.2).imp_of_mem
    intro x y hx hy le
    have ax : a ≠ x := fun eq => sub.1 (eq ▸ hx)
    have ay : a ≠ y := fun eq => sub.1 (eq ▸ hy)
    rw [List.idxOf_cons_ne _ ax,List.idxOf_cons_ne _ ay]
    omega

private lemma blocks_sorted (word o : List α) (nd : o.Nodup) :
    (blocks word o).Pairwise (fun a b => o.idxOf a ≤ o.idxOf b) := by
  apply List.pairwise_flatMap.mpr; refine ⟨?_,?_⟩
  · intro a _; exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · apply (order_sorted o nd).imp; intro a b le x hx y hy
    obtain rfl := List.eq_of_mem_replicate hx; obtain rfl := List.eq_of_mem_replicate hy; exact le

/-- **Construct a swap script for a prescribed order.** Sort the input’s block ranks
by legal adjacent swaps and replay the same moves on the original symbols. If the order
has no duplicates and includes every input symbol, the script is shortest to that
block concatenation. Equal occurrences never have to cross.

Source: Cicirello, [§§3.2–3.3](https://arxiv.org/pdf/1905.02752v3#page=7), for adjacent swaps and
inversions to a fixed target. -/
def script (word o : List α) : List ℕ :=
  let rs := word.map o.idxOf
  unwind rs rs.inversionCount

/-- **Shortest script to the prescribed blocks.** Suppose the order has no duplicates
and includes every input symbol. Replaying the script produces the full concatenation
on the original alphabet. Its length equals the occurrence-pair score, and no legal
script to the same target is shorter.

Source: Cicirello, [§§3.2–3.3](https://arxiv.org/pdf/1905.02752v3#page=7), for the fixed-target
inversion bound. This specialization provides the certificate used by the subset optimization. -/
theorem script_spec (word o : List α) (nd : o.Nodup) (cover : ∀ x ∈ word, x ∈ o) :
    replay word (script word o) = some (blocks word o) ∧ (script word o).length = score word o ∧
      ∀ s, replay word s = some (blocks word o) → score word o ≤ s.length := by
  let r := o.idxOf
  have eq := score_eq_inversions word o nd cover
  obtain ⟨zs,reached,sorted,len⟩ := unwind_spec (word.map r) _ le_rfl
  change replay (word.map r) (script word o) = some zs at reached
  rw [replay_map] at reached
  cases ok : replay word (script word o) with
  | none => simp [ok] at reached
  | some y =>
    have yz : y.map r = zs := by simpa [ok] using reached
    have perm := (replay_perm ok).symm.trans (blocks_perm word o nd cover)
    have ord : y.Pairwise (fun a b => r a ≤ r b) := List.pairwise_map.mp (yz ▸ sorted)
    have equal : y = blocks word o := perm.eq_of_pairwise (fun a b ha _ ab ba =>
      (List.idxOf_inj (cover a ((replay_perm ok).mem_iff.mpr ha))).mp (le_antisymm ab ba))
      ord (blocks_sorted word o nd)
    refine ⟨congrArg some equal,len.trans eq.symm,?_⟩
    intro s hs; have bound := inv_bound r hs
    have zero := sorted_zero (List.pairwise_map.mpr (blocks_sorted word o nd))
    simpa only [r,zero,add_zero,← eq] using bound

private def Best (word : List α) (S : Finset α) (v : ℕ × List α) : Prop :=
  v.2.Nodup ∧ v.2.toFinset = S ∧ v.1 = score word v.2 ∧
    ∀ q : List α, q.Nodup → q.toFinset = S → v.1 ≤ score word q

/-- **One subset update for block ordering.** Try each supplied symbol `a` first. Add
the charge for occurrences of other symbols before `a` to the supplied value for the
remaining subset. If those predecessor values and orders are optimal, the least
candidate gives an optimal order for this subset. On ties choose the first minimizer;
for an empty symbol list return zero and the empty order.

Source: Cicirello, [§3.3](https://arxiv.org/pdf/1905.02752v3#page=8), for occurrence inversions.
The subset recurrence optimizing the previously unspecified block order is proved here. -/
def chooseFirst (word letters : List α) (get : Finset α → ℕ × List α) : ℕ × List α :=
  let S := letters.toFinset
  let candidates := letters.map fun a =>
    let rest := S.erase a
    let v := get rest
    ((∑ b ∈ rest, before b a word) + v.1, a :: v.2)
  (candidates.minOn? Prod.fst).getD (0,[])

private lemma choose_spec (word letters : List α) (non : letters ≠ [])
    (get : Finset α → ℕ × List α) (prev : ∀ a ∈ letters,
      Best word (letters.toFinset.erase a) (get (letters.toFinset.erase a))) :
    Best word letters.toFinset (chooseFirst word letters get) := by
  let S := letters.toFinset
  let attempt (a : α) : ℕ × List α :=
    let R := S.erase a
    ((∑ b ∈ R, before b a word) + (get R).1, a :: (get R).2)
  let cs := letters.map attempt
  have nc : cs ≠ [] := by simpa [cs] using non
  let v := cs.minOn Prod.fst nc
  have chosen : chooseFirst word letters get = v := by
    change (cs.minOn? Prod.fst).getD (0,[]) = v; rw [List.minOn?_eq_some_minOn nc]; rfl
  rw [chosen]
  obtain ⟨a,ha,eqa⟩ := List.mem_map.mp (show v ∈ cs from List.minOn_mem)
  obtain ⟨nd,seteq,price,_⟩ := prev a ha
  have fresh : a ∉ (get (S.erase a)).2 := by
    intro mem; have h := List.mem_toFinset.mpr mem; rw [seteq] at h; exact notMem_erase _ _ h
  have items : v.2.toFinset = S := by rw [← eqa]; simp [attempt,seteq,S,ha]
  have total : v.1 = score word v.2 := by rw [← eqa]; simp [attempt,score,S,seteq,price]
  refine ⟨eqa ▸ List.nodup_cons.mpr ⟨fresh,nd⟩,items,total,?_⟩
  intro q qnd qset
  cases q with
  | nil => simpa [List.toFinset_eq_empty_iff] using (non (by simpa using qset.symm)) |>.elim
  | cons x xs =>
    have tail := List.nodup_cons.mp qnd
    have hx : x ∈ letters := List.mem_toFinset.mp (qset ▸ List.mem_toFinset.mpr List.mem_cons_self)
    have er : S.erase x = xs.toFinset := by
      change letters.toFinset.erase x = _
      rw [← qset,List.toFinset_cons,erase_insert (by simpa using tail.1)]
    have hbest := (prev x hx).2.2.2 xs tail.2 er.symm
    have candidate : v.1 ≤ (attempt x).1 := List.apply_minOn_le_of_mem (f := Prod.fst)
      (List.mem_map_of_mem (f := attempt) hx)
    apply candidate.trans
    change (∑ b ∈ S.erase x, before b x word) + (get (S.erase x)).1 ≤ _
    rw [score,← er]; exact Nat.add_le_add_left hbest _

/-- **Materialized subset layer.** On a duplicate-free alphabet, one entry per subset
of size `k` stores its minimum cost and a block order. All predecessors are read from
the preceding stored layer. The empty subset has cost zero and empty order.

Source: Cicirello, [§§3.2–3.3](https://arxiv.org/pdf/1905.02752v3#page=7), for the fixed-target
cost. The finite subset table and its correctness are supplied here. -/
def layer (word alphabet : List α) : ℕ → List (Finset α × (ℕ × List α))
  | 0 => [(∅,(0,[]))]
  | k+1 =>
    let prev := layer word alphabet k
    let get (S : Finset α) := (prev.lookup S).getD (0,[])
    (alphabet.sublistsLen (k+1)).map (fun xs => (xs.toFinset,chooseFirst word xs get))

private lemma lookup_map {κ β γ : Type*} [DecidableEq κ] (key : β → κ) (val : β → γ)
    (xs : List β) (S : κ) (ex : ∃ a ∈ xs, key a = S) :
    ∃ a ∈ xs, key a = S ∧ (xs.map fun x => (key x,val x)).lookup S = some (val a) := by
  induction xs with
  | nil => simp at ex
  | cons a xs ih =>
    by_cases eq : key a = S
    · exact ⟨a,List.mem_cons_self,eq,by simp [eq]⟩
    · obtain ⟨b,hb,he⟩ := ex
      have mem := (List.mem_cons.mp hb).resolve_left (fun e => eq (e ▸ he))
      obtain ⟨z,hz,hzS,found⟩ := ih ⟨b,mem,he⟩
      have skip : (S == key a) = false := by simpa using Ne.symm eq
      exact ⟨z,List.mem_cons_of_mem _ hz,hzS,by simpa [List.lookup,skip] using found⟩

private lemma layer_best (word alphabet : List α) (nd : alphabet.Nodup) (k : ℕ)
    (S : Finset α) (sub : S ⊆ alphabet.toFinset) (size : S.card = k) :
    Best word S (((layer word alphabet k).lookup S).getD (0,[])) := by
  induction k generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp size
    refine ⟨by simp [layer],by simp [layer],by rfl,?_⟩
    intro q _ _; exact Nat.zero_le _
  | succ k ih =>
    let ls := alphabet.sublistsLen (k+1)
    let get (R : Finset α) := ((layer word alphabet k).lookup R).getD (0,[])
    let v (xs : List α) := chooseFirst word xs get
    let rep := alphabet.filter (fun x => decide (x ∈ S))
    have seteq : rep.toFinset = S := by
      ext x; simp only [rep,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩
    have repnd : rep.Nodup := nd.filter _
    have len : rep.length = k+1 := by rw [← List.toFinset_card_of_nodup repnd,seteq,size]
    have repIn : rep ∈ ls := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
    obtain ⟨xs,hxs,key,found⟩ := lookup_map List.toFinset v ls S ⟨rep,repIn,seteq⟩
    change Best word S (((ls.map fun x => (x.toFinset,v x)).lookup S).getD (0,[]))
    rw [found]; change Best word S (chooseFirst word xs get); rw [← key]
    have non : xs ≠ [] := fun eq => by have := (List.mem_sublistsLen.mp hxs).2; simp [eq] at this
    apply choose_spec word xs non
    intro x hx
    apply ih
    · rw [key]; exact (erase_subset ..).trans sub
    · rw [card_erase_of_mem (List.mem_toFinset.mpr hx),key,size]; omega

/-- **Size and optimality of every subset layer.** At layer `k` there are exactly
`choose d k` entries for an alphabet of `d` distinct symbols. Each subset of that size
has a lookup returning an order of precisely that subset and its least pair score.
The entry count is not a time bound for list lookups or computing pair counts.

Source: Cicirello, [§3.3](https://arxiv.org/pdf/1905.02752v3#page=8), for occurrence-based fixed-target
costs; the block-order subset optimization is proved here. -/
theorem layer_spec (word alphabet : List α) (nd : alphabet.Nodup) (k : ℕ) :
    (layer word alphabet k).length = alphabet.length.choose k ∧
    ∀ S ⊆ alphabet.toFinset, S.card = k →
      let z := ((layer word alphabet k).lookup S).getD (0,[])
      z.2.Nodup ∧ z.2.toFinset = S ∧ z.1 = score word z.2 ∧
        ∀ q : List α, q.Nodup → q.toFinset = S → z.1 ≤ score word q := by
  refine ⟨?_,fun S sub sz => layer_best word alphabet nd k S sub sz⟩
  cases k <;> simp [layer,List.length_sublistsLen]

/-- **A word whose equal symbols each form one block.** List each occurring symbol
once and concatenate its full run of copies in that order. The order is existential:
a candidate final word is not required to match the solver's preferred tie-breaking.

Source: Cicirello, [§3.2](https://arxiv.org/pdf/1905.02752v3#page=7), for the underlying adjacent
swap operation. The family of admissible grouped targets is defined here. -/
def Grouped (xs : List α) : Prop :=
  ∃ o : List α, o.Nodup ∧ o.toFinset = xs.toFinset ∧ xs = blocks xs o

/-- **An optimal order of the occurring symbols.** Read the full-set entry after
running the subset recurrence on the deduplicated input alphabet. Return the minimum
swap count and an actual order attaining it; the empty input has the empty order.

Source: Cicirello, [§3.3](https://arxiv.org/pdf/1905.02752v3#page=8), for occurrence inversions.
The choice of a best target order rather than a given target is proved here. -/
def bestOrder (xs : List α) : ℕ × List α :=
  let alphabet := xs.dedup
  ((layer xs alphabet alphabet.length).lookup xs.toFinset).getD (0,[])

private lemma best_spec (xs : List α) : Best xs xs.toFinset (bestOrder xs) := by
  apply layer_best xs xs.dedup (List.nodup_dedup _)
  · intro x hx; simpa using hx
  · simpa using List.toFinset_card_of_nodup (List.nodup_dedup xs)

private lemma perm_set {xs ys : List α} (p : xs.Perm ys) : xs.toFinset = ys.toFinset := by
  ext x; simpa only [List.mem_toFinset] using p.mem_iff (a := x)

/-- **The chosen order minimizes pair cost among all block orders.** It lists exactly the
occurring symbols without repetition; every other permutation of them has at least its
score, including permutations with different tie-breaking.

Source: Cicirello, [§3.3](https://arxiv.org/pdf/1905.02752v3#page=8), for fixed-target inversion
costs. The optimal ordering certificate is proved here by the subset recurrence. -/
theorem bestOrder_spec (xs : List α) :
    let (n,o) := bestOrder xs
    o.Perm xs.dedup ∧ n = score xs o ∧ ∀ q : List α, q.Perm xs.dedup → n ≤ score xs q := by
  obtain ⟨nd,eq,price,least⟩ := best_spec xs
  have p : (bestOrder xs).2.Perm xs.dedup := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_dedup _)).mpr
    intro x; rw [← List.mem_toFinset,eq]; simp
  exact ⟨p,price,fun q h => least q (h.nodup_iff.mpr (List.nodup_dedup _))
    (by simpa using perm_set h)⟩

private lemma blocks_of_perm {xs ys : List α} (p : xs.Perm ys) (o : List α) :
    blocks xs o = blocks ys o := by
  unfold blocks; simp only [p.count_eq]

/-- **Executable grouping result.** Report the count, chosen block order, resulting
word and zero-based swap indices in that order. The script is not charged for choosing
the block order: its only operations on the word are the listed adjacent swaps.

Source: Cicirello, [§3.2, Eq. (10)](https://arxiv.org/pdf/1905.02752v3#page=7), for legal move
cost. This joint order and script optimizer is constructed here. -/
def solve (xs : List α) : ℕ × List α × List α × List ℕ :=
  let (n,o) := bestOrder xs
  (n,o,blocks xs o,script xs o)

/-- **Fewest adjacent swaps to any grouped permutation.** The returned script is
legal, reaches the stated word, and has exactly the reported length. Every other
legal script ending with equal symbols contiguous has at least this length, even if
it uses another block order. No ordering on the symbol type is assumed.

Source: Cicirello, [§§3.2–3.3, pp. 7–8](https://arxiv.org/pdf/1905.02752v3#page=7), for fixed-target
adjacent-swap distance. Optimization over all grouped targets is proved here. -/
theorem solve_spec (xs : List α) :
    let (n,o,y,s) := solve xs
    o.Nodup ∧ o.toFinset = xs.toFinset ∧ y = blocks xs o ∧ Grouped y ∧
      replay xs s = some y ∧ s.length = n ∧
      IsLeast {k | ∃ t : List ℕ, ∃ z : List α,
        replay xs t = some z ∧ Grouped z ∧ t.length = k} n := by
  let n := (bestOrder xs).1
  let o := (bestOrder xs).2
  obtain ⟨nd,same,price,minimal⟩ := best_spec xs
  have cover (a) (ha : a ∈ xs) : a ∈ o := List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr ha)
  obtain ⟨reached,len,_⟩ := script_spec xs o nd cover
  have perm := blocks_perm xs o nd cover
  have grouped : Grouped (blocks xs o) := ⟨o,nd,same.trans (perm_set perm),blocks_of_perm perm o⟩
  refine ⟨nd,same,rfl,grouped,reached,len.trans price.symm,
    ⟨_,_,reached,grouped,len.trans price.symm⟩,?_⟩
  rintro _ ⟨t,z,ok,⟨q,qn,qs,zeq⟩,rfl⟩
  have perm' := replay_perm ok
  have seteq := qs.trans (perm_set perm').symm
  have cov (a) (ha : a ∈ xs) : a ∈ q := List.mem_toFinset.mp (seteq ▸ List.mem_toFinset.mpr ha)
  have fix : replay xs t = some (blocks xs q) :=
    ok.trans (congrArg some (zeq.trans (blocks_of_perm perm' q).symm))
  exact (minimal q qn seteq).trans ((script_spec xs q qn cov).2.2 t fix)

/-- **Zero swaps exactly for already grouped input.** This includes the empty word,
a single repeated symbol, and any input in blocks, even when their order is not the
alphabet order one might have prescribed in advance.

Source: Cicirello, [§3.2](https://arxiv.org/pdf/1905.02752v3#page=7), for identity at zero swap
distance. The optimized-target form follows from the script certificate. -/
theorem zero_iff_grouped (xs : List α) : (solve xs).1 = 0 ↔ Grouped xs := by
  obtain ⟨_,_,_,grouped,reached,len,best⟩ := solve_spec xs
  constructor
  · intro zero
    obtain nil := List.length_eq_zero_iff.mp (len.trans zero)
    rw [nil] at reached
    exact (Option.some.inj reached) ▸ grouped
  · intro grouped; exact Nat.eq_zero_of_le_zero (best.2 ⟨[],xs,rfl,grouped,rfl⟩)

end Cslib.Algorithms.Lean.BlockGrouping
