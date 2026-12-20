/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostHardness

/-!
# SAT reduces to iterated shuffle membership

Encode a table of natural numbers as a single word. A row starts with `2`, then each
entry `d` is written as `d + 1` zeros and a one. A batch of `k` rows starts with `k`
twos and uses the sum of the zero counts, followed by `k` ones, in each column. Only the
copies that read a two can contribute, and each must supply a one at every column.

The output first lists the strict prefixes of the table, one per row. This lets us
advance a separate copy to each row. We request one batch for a solution, one for its
complement, then list the remaining suffixes. In the converse we need not identify
copies: even a multiset of rows realizing the first batch will certify a clique.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership

open ShuffleOfSeveralStrings (shuffleAll)
open Cslib.Language (IsShuffle isShuffle_cons_iff mem_shuffle)
open List (replicate)

private abbrev Word := List ℕ

private theorem cons_iff {w u : Word} {us : List Word} :
    w ∈ shuffleAll (u :: us) ↔ ∃ v ∈ shuffleAll us, IsShuffle u v w := by
  rw [shuffleAll, List.foldr_cons, mem_shuffle]
  change (∃ x, x = u ∧ ∃ v ∈ shuffleAll us, IsShuffle x v w) ↔ _
  simp

private theorem splitRun {a n : ℕ} {u v w : Word}
    (h : IsShuffle u v (replicate n a ++ w)) :
    ∃ i j s t, n = i + j ∧ u = replicate i a ++ s ∧ v = replicate j a ++ t ∧ IsShuffle s t w := by
  induction n generalizing u v with
  | zero => exact ⟨0, 0, u, v, rfl, rfl, rfl, h⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, isShuffle_cons_iff] at h
    rcases h with ⟨u, rfl, h⟩ | ⟨v, rfl, h⟩
    · obtain ⟨i, j, s, t, rfl, rfl, rfl, hs⟩ := ih h
      exact ⟨i + 1, j, s, t, by omega, by rw [List.replicate_succ]; rfl, rfl, hs⟩
    · obtain ⟨i, j, s, t, rfl, rfl, rfl, hs⟩ := ih h
      exact ⟨i, j + 1, s, t, by omega, rfl, by rw [List.replicate_succ]; rfl, hs⟩

section Table

variable {C : Type} (d : ℕ → C → ℕ) (cs : List C)

private def cells (cs : List C) (k : ℕ) (s : C → ℕ) : Word :=
  cs.flatMap fun c => replicate (s c + k) 0 ++ replicate k 1

private def batch (cs : List C) (k : ℕ) (s : C → ℕ) := replicate k 2 ++ cells cs k s

private def table (rows : List ℕ) := rows.flatMap fun r => batch cs 1 (d r)

private def total (rs : List ℕ) (c : C) := (rs.map fun r => d r c).sum

-- A copy either waits at a row boundary, or processes the remaining cells of a selected row.
private abbrev Lane := Option ℕ × List ℕ

private def pending (cols : List C) (l : Lane) : Word :=
  (match l.1 with | none => [] | some r => cells cols 1 (d r)) ++ table d cs l.2

private def chosen (ls : List Lane) := ls.filterMap Prod.fst

private theorem boundary (rs : List ℕ) (a : ℕ) (ha : a ≠ 2) (w : Word) :
    table d cs rs ≠ a :: w := by
  cases rs <;> simp [table, batch, List.replicate_succ, Ne.symm ha]

private theorem not_one (rs : List ℕ) (r : ℕ) (cols : List C) (w : Word) :
    pending d cs cols (some r, rs) ≠ 1 :: w := by
  cases cols with
  | nil => exact boundary d cs rs 1 (by decide) w
  | cons c cols => simp [pending, cells, List.replicate_succ]

private theorem activate (ne : cs ≠ []) (k : ℕ) (us : List (List ℕ)) (w : Word)
    (h : replicate k 2 ++ w ∈ shuffleAll (us.map (table d cs))) :
    ∃ ls : List Lane, (chosen ls).length = k ∧ w ∈ shuffleAll (ls.map (pending d cs cs)) := by
  induction us generalizing k w with
  | nil =>
    change replicate k 2 ++ w = [] at h
    obtain ⟨hk, hw⟩ := List.append_eq_nil_iff.mp h
    exact ⟨[], by simpa [chosen] using (congrArg List.length hk).symm, hw⟩
  | cons rs us ih =>
    rw [List.map_cons, cons_iff] at h
    obtain ⟨v, hv, hs⟩ := h
    obtain ⟨i, j, s, t, rfl, hu, rfl, ht⟩ := splitRun hs
    obtain ⟨ls, rfl, hw⟩ := ih j t hv
    cases i with
    | zero =>
      change table d cs rs = s at hu
      subst s
      exact ⟨(none, rs) :: ls, by simp [chosen], cons_iff.mpr ⟨t, hw, ht⟩⟩
    | succ i =>
      cases rs with
      | nil => simp [table, List.replicate_succ] at hu
      | cons r rs =>
        rw [List.replicate_succ] at hu
        change 2 :: (cells cs 1 (d r) ++ table d cs rs) = 2 :: (replicate i 2 ++ s) at hu
        replace hu := (List.cons.inj hu).2
        cases i with
        | zero =>
          change cells cs 1 (d r) ++ table d cs rs = s at hu
          subst s
          exact ⟨(some r, rs) :: ls, by simp [chosen, Nat.add_comm], cons_iff.mpr ⟨t, hw, ht⟩⟩
        | succ i =>
          cases cs with
          | nil => contradiction
          | cons c cs => simp [cells, List.replicate_succ] at hu

-- No lane can read two ones in one column. Equality forces it to read its whole cell.
private theorem oneCell (l : Lane) (c : C) (cols : List C) (i j : ℕ) (s : Word)
    (h : pending d cs (c :: cols) l = replicate i 0 ++ (replicate j 1 ++ s)) :
    j ≤ l.1.toList.length ∧ (j = l.1.toList.length →
      i = total d l.1.toList c + j ∧ s = pending d cs cols l) := by
  rcases l with ⟨_ | r, rs⟩
  · change table d cs rs = _ at h
    cases i with
    | succ i => rw [List.replicate_succ] at h; exact (boundary d cs rs 0 (by decide) _ h).elim
    | zero =>
      cases j with
      | succ j => rw [List.replicate_succ] at h; exact (boundary d cs rs 1 (by decide) _ h).elim
      | zero => exact ⟨le_rfl, fun _ => ⟨rfl, h.symm⟩⟩
  · simp only [pending, cells, List.flatMap_cons, List.append_assoc] at h
    change replicate (d r c + 1) 0 ++ 1 :: pending d cs cols (some r, rs) = _ at h
    cases j with
    | zero => exact ⟨Nat.zero_le _, by simp⟩
    | succ j =>
      rw [List.replicate_succ (n := j), List.cons_append] at h
      have cancel (a b : ℕ) (x y : Word)
          (e : replicate a 0 ++ 1 :: x = replicate b 0 ++ 1 :: y) : a = b ∧ x = y := by
        induction a generalizing b with
        | zero => cases b <;> simp_all only [List.replicate_zero, List.nil_append,
            List.replicate_succ, List.cons_append, List.cons.injEq, one_ne_zero,
            false_and, true_and]
        | succ a ih =>
          cases b with
          | zero => simp [List.replicate_succ] at e
          | succ b =>
            rw [List.replicate_succ, List.replicate_succ (n := b)] at e
            exact (ih b (List.cons.inj e).2).imp_left (congrArg Nat.succ)
      obtain ⟨rfl, he⟩ := cancel _ _ _ _ h
      cases j with
      | zero => exact ⟨le_rfl, fun _ => ⟨by simp [total], he.symm⟩⟩
      | succ j => rw [List.replicate_succ] at he; exact (not_one d cs rs r cols _ he).elim

private theorem readCell (ls : List Lane) (c : C) (cols : List C) (a b : ℕ) (w : Word)
    (h : replicate a 0 ++ (replicate b 1 ++ w) ∈ shuffleAll (ls.map (pending d cs (c :: cols)))) :
    b ≤ (chosen ls).length ∧ (b = (chosen ls).length → a = total d (chosen ls) c + b ∧
      w ∈ shuffleAll (ls.map (pending d cs cols))) := by
  induction ls generalizing a b w with
  | nil =>
    change replicate a 0 ++ (replicate b 1 ++ w) = [] at h
    simp only [List.append_eq_nil_iff, List.replicate_eq_nil_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | cons l ls ih =>
    rw [List.map_cons, cons_iff] at h
    obtain ⟨v, hv, hs⟩ := h
    obtain ⟨i, a, u, t, rfl, hu, rfl, ht⟩ := splitRun hs
    obtain ⟨j, b, x, y, rfl, rfl, rfl, hxy⟩ := splitRun ht
    obtain ⟨hj, hj'⟩ := oneCell d cs l c cols i j x hu
    obtain ⟨hb, hb'⟩ := ih a b y hv
    have he : chosen (l :: ls) = l.1.toList ++ chosen ls := by
      simp only [chosen, List.filterMap_cons]; cases l.1 <;> rfl
    rw [he, List.length_append]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨hi, rfl⟩ := hj' (by omega)
    obtain ⟨ha, hy⟩ := hb' (by omega)
    refine ⟨?_, cons_iff.mpr ⟨_, hy, hxy⟩⟩
    simp only [total, List.map_append, List.sum_append] at hi ha ⊢
    omega

private theorem readCells (ls : List Lane) (cols : List C) (s : C → ℕ) (w : Word)
    (h : cells cols (chosen ls).length s ++ w ∈ shuffleAll (ls.map (pending d cs cols))) :
    (∀ c ∈ cols, total d (chosen ls) c = s c) ∧
      w ∈ shuffleAll ((ls.map Prod.snd).map (table d cs)) := by
  induction cols with
  | nil =>
    refine ⟨by simp, ?_⟩
    rw [List.map_map]
    have he : pending d cs [] = table d cs ∘ Prod.snd := by
      funext l
      rcases l with ⟨_ | r, rs⟩ <;> rfl
    rw [he] at h
    exact h
  | cons c cols ih =>
    simp only [cells, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨he, ht⟩ := (readCell d cs ls c cols _ _ _ h).2 rfl
    obtain ⟨hc, hw⟩ := ih ht
    exact ⟨List.forall_mem_cons.mpr ⟨(Nat.add_right_cancel he).symm, hc⟩, hw⟩

private theorem readBatch (ne : cs ≠ []) (k : ℕ) (s : C → ℕ) (us : List (List ℕ)) (w : Word)
    (h : batch cs k s ++ w ∈ shuffleAll (us.map (table d cs))) :
    (∃ rs : List ℕ, ∀ c ∈ cs, total d rs c = s c) ∧
      ∃ vs : List (List ℕ), w ∈ shuffleAll (vs.map (table d cs)) := by
  rw [batch, List.append_assoc] at h
  obtain ⟨ls, rfl, hw⟩ := activate d cs ne k us _ h
  obtain ⟨hc, hv⟩ := readCells d cs ls cs s w hw
  exact ⟨⟨_, hc⟩, _, hv⟩

-- Each prefix is itself a sequence of singleton batches.
private theorem readAfter (ne : cs ≠ []) (rs : List ℕ) (us : List (List ℕ)) (w : Word)
    (h : table d cs rs ++ w ∈ shuffleAll (us.map (table d cs))) :
    ∃ vs : List (List ℕ), w ∈ shuffleAll (vs.map (table d cs)) := by
  induction rs generalizing us with
  | nil => exact ⟨us, h⟩
  | cons r rs ih =>
    rw [table, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨vs, hw⟩ := (readBatch d cs ne 1 (d r) us _ h).2
    exact ih vs hw

/-! ### Assigning one copy to each row -/

private theorem join {u v w a b c : Word} (h : IsShuffle u v w) (g : IsShuffle a b c) :
    IsShuffle (u ++ a) (v ++ b) (w ++ c) := by
  induction h with
  | nil => exact g
  | left x _ ih => exact .left x ih
  | right x _ ih => exact .right x ih

private theorem cat (u v : Word) : IsShuffle u v (u ++ v) := by
  induction u with
  | cons a u ih => exact .left a ih
  | nil =>
    induction v with
    | nil => exact .nil
    | cons a v ih => exact .right a ih

private theorem runs (a i j : ℕ) :
    IsShuffle (replicate i a) (replicate j a) (replicate (i + j) a) := by
  rw [List.replicate_add]
  exact cat _ _

private def together (rs : List ℕ) := batch cs rs.length (total d rs)

private theorem addRow (rs : List ℕ) (r : ℕ) :
    IsShuffle (batch cs 1 (d r)) (together d cs rs) (together d cs (r :: rs)) := by
  have hc (cols : List C) : IsShuffle (cells cols 1 (d r)) (cells cols rs.length (total d rs))
      (cells cols (r :: rs).length (total d (r :: rs))) := by
    induction cols with
    | nil => exact .nil
    | cons c cols ih =>
      have sum : total d (r :: rs) c = d r c + total d rs c := rfl
      simp only [cells, List.flatMap_cons, sum, List.length_cons]
      rw [show d r c + total d rs c + (rs.length + 1) =
        d r c + 1 + (total d rs c + rs.length) by omega]
      exact join (join (runs 0 _ _) (by simpa only [Nat.add_comm 1] using runs 1 1 rs.length)) ih
  exact join (by simpa only [List.length_cons, Nat.add_comm 1] using runs 2 1 rs.length) (hc cs)

private def later (n r : ℕ) := (List.range (n - (r + 1))).map fun i => r + 1 + i

private theorem assemble (n : ℕ) (p : ℕ → Bool) (rs : List ℕ) (bound : ∀ r ∈ rs, r < n) :
    table d cs (rs.flatMap List.range) ++ (together d cs (rs.filter p) ++
      (together d cs (rs.filter fun r => !p r) ++ table d cs (rs.flatMap (later n)))) ∈
        shuffleAll (replicate rs.length (table d cs (List.range n))) := by
  induction rs with
  | nil =>
    change _ = ([] : Word)
    simp [together, batch, cells, total, table]
  | cons r rs ih =>
    obtain ⟨hr, hb⟩ := List.forall_mem_cons.mp bound
    have e : List.range n = List.range r ++ r :: later n r := by
      unfold later
      rw [← List.singleton_append, ← List.append_assoc, ← List.range_succ, ← List.range_add,
        Nat.add_sub_of_le hr]
    rw [List.length_cons, List.replicate_succ, cons_iff]
    refine ⟨_, ih hb, ?_⟩
    have app (a b : List ℕ) : table d cs (a ++ b) = table d cs a ++ table d cs b :=
      List.flatMap_append
    have row : table d cs (List.range n) = table d cs (List.range r) ++
        (batch cs 1 (d r) ++ table d cs (later n r)) := by rw [e, app]; rfl
    rw [row, List.flatMap_cons, List.flatMap_cons, app, app]
    apply join (cat _ _)
    cases hp : p r with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact join (addRow d cs _ r) (join (cat [] _) (cat _ _))
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact join (u := []) (cat [] _) (join (addRow d cs _ r) (cat _ _))

private def instanceOf (n k : ℕ) (s : C → ℕ) : IteratedShuffleMembershipInstance :=
  let rows := List.range n
  (table d cs (rows.flatMap List.range) ++ (batch cs k s ++
    (batch cs (n - k) (fun c => total d rows c - s c) ++ table d cs (rows.flatMap (later n)))),
    table d cs rows)

private theorem feasible (n k : ℕ) (s : C → ℕ) (p : ℕ → Bool)
    (hk : ((List.range n).filter p).length = k)
    (hs : ∀ c ∈ cs, total d ((List.range n).filter p) c = s c) :
    IteratedShuffleMembershipFeasible (instanceOf d cs n k s) := by
  let a := (List.range n).filter p
  let b := (List.range n).filter fun r => !p r
  have h : (a ++ b).Perm (List.range n) := List.filter_append_perm _ _
  have hb : b.length = n - k := by
    have hl := h.length_eq
    rw [List.length_append, List.length_range] at hl
    change a.length = k at hk
    omega
  have eq (rs : List ℕ) (t : ℕ) (f : C → ℕ) (ht : rs.length = t)
      (hf : ∀ c ∈ cs, total d rs c = f c) : together d cs rs = batch cs t f := by
    unfold together batch cells
    rw [ht]
    exact congrArg (_ ++ ·) (List.flatMap_congr fun c hc => by rw [hf c hc])
  have h' : ∀ c ∈ cs, total d b c = total d (List.range n) c - s c := by
    intro c hc
    have he := (h.map fun i => d i c).sum_eq
    rw [List.map_append, List.sum_append] at he
    change total d a c + total d b c = total d (List.range n) c at he
    rw [hs c hc] at he
    omega
  have hsh := assemble d cs n p (List.range n) (fun _ => List.mem_range.mp)
  rw [eq a _ _ hk hs, eq b _ _ hb h'] at hsh
  exact ⟨_, hsh⟩

private theorem necessary (ne : cs ≠ []) (n k : ℕ) (s : C → ℕ)
    (h : IteratedShuffleMembershipFeasible (instanceOf d cs n k s)) :
    ∃ rs : List ℕ, ∀ c ∈ cs, total d rs c = s c := by
  obtain ⟨m, hm⟩ := h
  simp only [instanceOf, ← List.map_replicate (f := table d cs)] at hm
  obtain ⟨vs, hv⟩ := readAfter d cs ne _ _ _ hm
  exact (readBatch d cs ne k s vs _ hv).1

private theorem wellFormed (n k : ℕ) (s : C → ℕ) : WellFormed (instanceOf d cs n k s) := by
  have hb (j : ℕ) (f : C → ℕ) : ∀ a ∈ batch cs j f, a < 3 := by
    simp only [batch, cells, List.mem_append, List.mem_flatMap, List.mem_replicate]
    rintro a (⟨_, rfl⟩ | ⟨c, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩) <;> decide
  have ht (rs : List ℕ) : ∀ a ∈ table d cs rs, a < 3 := by
    intro a ha
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp ha
    exact hb _ _ a h
  simp only [WellFormed, instanceOf, List.forall_mem_append]
  exact ⟨⟨ht _, hb _ _, hb _ _, ht _⟩, ht _⟩

end Table

/-! ### The table for CLIQUE -/

open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
-- Reuse the unary loops and the test for an increasing non-edge from the sequencing reduction.
open SequencingToMinimizeMaximumCumulativeCost (full full_iff Unary indexPoly splitUnary
  splitUnary_eq polyFull num unaryLength polyBlocksRange tally)

private abbrev Col := Option (ℕ × ℕ)

private def columns (n : ℕ) : List Col := none :: (List.range n).flatMap fun i =>
  (List.range n).map fun j => some (i, j)

private def slack (n i j : ℕ) := n + (i + n * j)

-- A vertex row counts once in the size column. Column (i,j) counts i and, if i < j
-- is a non-edge, j as well. Each column has one slack row and one all-zero dummy.
private def entry (n : ℕ) (b : Bits) (r : ℕ) : Col → ℕ
  | none => if r < n then 1 else 0
  | some (i, j) => (if r = i then 1 else 0) +
      (if full n b i j then 0 else if r = j then 1 else 0) +
      (if r = slack n i j then 1 else 0)

private def demand (k : ℕ) : Col → ℕ
  | none => k
  | some _ => 1

private def graphInstance (k n : ℕ) (b : Bits) :=
  instanceOf (entry n b) (columns n) (n + n * n + n * n) (k + n * n) (demand k)

private theorem column_mem {n i j : ℕ} : some (i, j) ∈ columns n ↔ i < n ∧ j < n := by
  simp [columns]

private theorem sizeTotal (n : ℕ) (b : Bits) (rs : List ℕ) :
    total (entry n b) rs none = (rs.filter (· < n)).length := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq] at ih ⊢
    rw [ih]
    by_cases ha : a < n <;> simp [ha, entry, Nat.add_comm]

private theorem pairTotal (n : ℕ) (b : Bits) (rs : List ℕ) (i j : ℕ) :
    total (entry n b) rs (some (i, j)) = rs.count i +
      (if full n b i j then 0 else rs.count j) + rs.count (slack n i j) := by
  induction rs with
  | nil => simp [total]
  | cons a rs ih =>
    simp only [total, List.map_cons, List.sum_cons, entry, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih]
    split_ifs <;> omega

variable {k n : ℕ} {b : Bits}

private theorem toCliqueSet (hb : b.length = (pairs n).length)
    (h : IteratedShuffleMembershipFeasible (graphInstance k n b)) :
    ∃ S, (toGraph n b).IsNClique k S := by
  obtain ⟨rs, hs⟩ := necessary (entry n b) (columns n) (by simp [columns]) _ _ (demand k) h
  have size := hs none (by simp [columns])
  rw [sizeTotal, demand] at size
  have edge (i j : ℕ) (hi : i < n) (hj : j < n) := hs (some (i, j)) (column_mem.mpr ⟨hi, hj⟩)
  simp only [pairTotal, demand] at edge
  let vs := rs.filter (· < n)
  have nd : vs.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases hi : i < n
    · unfold vs
      rw [List.count_filter (p := fun x => decide (x < n)) (a := i) (by simpa using hi)]
      specialize edge i i hi hi
      omega
    · exact le_of_eq_of_le (List.count_eq_zero_of_not_mem (by simp [vs, hi])) (Nat.zero_le _)
  let S := Finset.univ.filter fun i : Fin n => i.val ∈ rs
  have mem (i : Fin n) : i ∈ S ↔ i.val ∈ rs := by simp [S]
  have image : S.map Fin.valEmbedding = vs.toFinset := by
    ext i
    simp only [Finset.mem_map, mem, Fin.valEmbedding_apply, List.mem_toFinset, vs,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ And.intro ha a.isLt, fun ⟨ha, hi⟩ => ⟨⟨i, hi⟩, ha, rfl⟩⟩
  have adj (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) :
      adjBits n b i j = true := by
    have hp := List.count_pos_iff.mpr ((mem i).mp hi)
    have hq := List.count_pos_iff.mpr ((mem j).mp hj)
    have e := edge i j i.isLt j.isLt
    split at e
    · rename_i hf
      exact ((full_iff hb _ _).mp hf).2 hlt j.isLt
    · omega
  refine ⟨S, ?_, by rw [← Finset.card_map Fin.valEmbedding, image,
    List.toFinset_card_of_nodup nd]; exact size⟩
  intro i hi j hj hne
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact adj i j hi hj hl
  · rw [adjBits_comm]; exact adj j i hj hi hl

-- Select a slack row exactly when its column has no selected endpoint. Pick the
-- corresponding dummy otherwise, so the size of the batch is independent of the clique.
private def pick (n : ℕ) (V : Finset ℕ) (fill : ℕ → Bool) (r : ℕ) : Bool :=
  if r < n then decide (r ∈ V) else if r < n + n * n then fill (r - n)
  else !fill (r - (n + n * n))

private def selection (n : ℕ) (V : Finset ℕ) (fill : ℕ → Bool) :=
  (List.range (n + n * n + n * n)).filter (pick n V fill)

private theorem selection_size (V : Finset ℕ) (fill : ℕ → Bool) (hv : ∀ i ∈ V, i < n) :
    (selection n V fill).length = V.card + n * n ∧
    ((selection n V fill).filter (· < n)).length = V.card := by
  let vs := (List.range n).filter (· ∈ V)
  have he : vs.toFinset = V := by
    ext i
    simp only [vs, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_iff_right_of_imp (hv i)
  have hl : vs.length = V.card := by
    rw [← he, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have f (m : ℕ) (p q : ℕ → Bool) (h : ∀ i < m, p i = q i) :
      (List.range m).filter p = (List.range m).filter q :=
    List.filter_congr fun i hi => h i (List.mem_range.mp hi)
  constructor
  · unfold selection
    rw [List.range_add, List.range_add (n := n) (m := n * n)]
    simp only [List.filter_append, List.filter_map, List.length_append, List.length_map]
    rw [f n _ (fun x => decide (x ∈ V)) (by intro i hi; simp [pick, hi]),
      f (n * n) (pick n V fill ∘ fun x => n + x) fill (by
        intro i hi; simp [pick, hi]),
      f (n * n) (pick n V fill ∘ fun x => n + n * n + x) (fun i => !fill i) (by
        intro i hi; simp [pick, show ¬n + n * n + i < n by omega])]
    have h := (List.filter_append_perm fill (List.range (n * n))).length_eq
    rw [List.length_append, List.length_range] at h
    rw [Nat.add_assoc, h, hl]
  · have eq : ((selection n V fill).filter (· < n)).toFinset = V := by
      ext i
      simp only [selection, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      by_cases hi : i < n
      · simp [pick, hi, show i < n + n * n + n * n by omega]
      · simp [hi, mt (hv i) hi]
    have nd : (selection n V fill).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup (nd.filter _), eq]

private theorem ofCliqueSet (hb : b.length = (pairs n).length) (S : Finset (Fin n))
    (hS : (toGraph n b).IsNClique k S) :
    IteratedShuffleMembershipFeasible (graphInstance k n b) := by
  let V := S.map Fin.valEmbedding
  have hv (i : ℕ) (hi : i ∈ V) : i < n := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  let fill := fun t => !(decide (t % n ∈ V) || (!full n b (t % n) (t / n) && decide (t / n ∈ V)))
  let rs := selection n V fill
  have hc : V.card = k := (Finset.card_map _).trans hS.card_eq
  obtain ⟨hlen, hsize⟩ := selection_size V fill hv
  rw [hc] at hlen hsize
  refine feasible _ _ _ _ _ (pick n V fill) hlen ?_
  rintro (_ | ⟨i, j⟩) h
  · rw [sizeTotal]; exact hsize
  obtain ⟨hi, hj⟩ := column_mem.mp h
  have cnt (a : ℕ) (ha : a < n + n * n + n * n) :
      rs.count a = if pick n V fill a then 1 else 0 := by
    have hm : a ∈ rs ↔ pick n V fill a = true := by simp [rs, selection, ha]
    split
    · exact List.count_eq_one_of_mem (List.nodup_range.filter _) (hm.mpr ‹_›)
    · exact List.count_eq_zero_of_not_mem (mt hm.mp ‹_›)
  have ht : i + n * j < n * n := by
    have h := Nat.mul_le_mul_left n hj
    rw [Nat.mul_succ] at h
    omega
  have hf : i ∈ V → j ∈ V → full n b i j = true := by
    intro h₁ h₂
    refine (full_iff hb _ _).mpr ⟨hi, fun hij _ => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h₂
    exact (hS.1 hu hv (ne_of_lt (show u < v from hij))).2
  change total (entry n b) rs (some (i, j)) = 1
  rw [pairTotal, cnt i (by omega), cnt j (by omega), cnt (slack n i j) (by unfold slack; omega)]
  simp only [pick, slack, hi, hj, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_lt_add_iff_left,
    ht, ↓reduceIte, Nat.add_sub_cancel_left, fill, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hi, zero_add]
  by_cases a : i ∈ V <;> by_cases b' : j ∈ V <;> cases hfull : full n b i j <;>
    simp only [a, b', decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Nat.add_zero]
  exact (Bool.false_ne_true (hfull.symm.trans (hf a b'))).elim

/-! ### Emitting the encoded instance -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def Writes (f : Bits → Word) := IsPolyTime fun x => bitEncode (f x)

private theorem appendWords {f g : Bits → Word} (hf : Writes f) (hg : Writes g) :
    Writes fun x => f x ++ g x := by
  simpa only [Writes, bitEncode_eq_flatMap, List.flatMap_append] using polyAppend hf hg

private theorem emit {n : Bits → ℕ} {f : Bits → ℕ → Word} (hn : Unary n)
    (hf : Writes fun x => f (afterFrame x) (firstFrame x).length) :
    Writes fun x => (List.range (n x)).flatMap (f x) := by
  simpa only [Writes, bitEncode_eq_flatMap, List.flatMap_assoc] using
    polyBlocksRange (f := fun x i => bitEncode (f x i)) hn hf

private theorem copies {n : Bits → ℕ} (hn : Unary n) (a : ℕ) :
    Writes fun x => replicate (n x) a := by
  have h := emit (f := fun _ _ => [a]) hn (polyConst (bitEncode [a]))
  simpa [List.flatMap_def, List.map_const'] using h

private theorem emitBatch {n m : Bits → ℕ} {s : Bits → Col → ℕ} (hn : Unary n) (hm : Unary m)
    (h₀ : Unary fun x => s x none)
    (h₂ : Unary fun x => s (afterFrame (afterFrame x))
      (some ((firstFrame (afterFrame x)).length, (firstFrame x).length))) :
    Writes fun x => batch (columns (n x)) (m x) (s x) := by
  apply appendWords (copies hm 2)
  simp only [columns, cells, List.flatMap_cons, List.flatMap_assoc, List.flatMap_map]
  apply appendWords (appendWords (copies (h₀.add hm) 0) (copies hm 1))
  apply emit hn
  apply emit hn.shift
  exact appendWords (copies (h₂.add hm.shift.shift) 0) (copies hm.shift.shift 1)

private theorem unaryIf {g : Bits → Bool} {a b : Bits → ℕ} (hg : IsPolyTime g) (ha : Unary a)
    (hb : Unary b) : Unary fun s => if g s then a s else b s := by
  simpa only [Unary, apply_ite tally] using polyIte hg ha hb

private theorem unarySum {m : Bits → ℕ} {f : Bits → ℕ → ℕ} (hm : Unary m)
    (hf : Unary fun x => f (afterFrame x) (firstFrame x).length) :
    Unary fun x => ((List.range (m x)).map (f x)).sum := by
  have eq (rs : List ℕ) (g : ℕ → ℕ) : tally (rs.map g).sum = rs.flatMap fun r => tally (g r) := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, ← ih]
      exact List.replicate_add _ _ _
  simp only [Unary, eq]
  exact polyBlocksRange hm hf

private theorem firstEntry {n r : Bits → ℕ} {b : Bits → Bits} (hn : Unary n) (hr : Unary r) :
    Unary fun x => entry (n x) (b x) (r x) none := by
  simpa only [entry, decide_eq_true_eq] using unaryIf (hr.lt hn) (num 1) (num 0)

private theorem pairEntry {n r i j : Bits → ℕ} {b : Bits → Bits} (hn : Unary n) (hb : IsPolyTime b)
    (hr : Unary r) (hi : Unary i) (hj : Unary j) :
    Unary fun x => entry (n x) (b x) (r x) (some (i x, j x)) := by
  have h (a : Bits → ℕ) (ha : Unary a) : Unary fun x => if r x = a x then 1 else 0 := by
    simpa only [decide_eq_true_eq] using unaryIf (hr.eq ha) (num 1) (num 0)
  exact ((h i hi).add (unaryIf (polyFull hn hb hi hj) (num 0) (h j hj))).add
    (h _ (hn.add (hi.add (hn.mul hj))))

private theorem emitRow {n r : Bits → ℕ} {b : Bits → Bits} (hn : Unary n) (hb : IsPolyTime b)
    (hr : Unary r) : Writes fun x => batch (columns (n x)) 1 (entry (n x) (b x) (r x)) := by
  apply emitBatch hn (num 1) (firstEntry hn hr)
  exact pairEntry hn.shift.shift (polyAfterFrame.comp (polyAfterFrame.comp hb)) hr.shift.shift
    indexPoly.shift indexPoly

private theorem emitInstance {k n : Bits → ℕ} {b : Bits → Bits} (hk : Unary k) (hn : Unary n)
    (hb : IsPolyTime b) : IsPolyTime fun x => bitEncode (graphInstance (k x) (n x) (b x)) := by
  have hm := (hn.add (hn.mul hn)).add (hn.mul hn)
  have ht := hk.add (hn.mul hn)
  have hw : Writes fun x => (graphInstance (k x) (n x) (b x)).1 := by
    simp only [graphInstance, instanceOf, table, List.flatMap_assoc, later, List.flatMap_map]
    apply appendWords
    · apply emit hm
      apply emit indexPoly
      exact emitRow hn.shift.shift (polyAfterFrame.comp (polyAfterFrame.comp hb)) indexPoly
    apply appendWords (emitBatch (s := fun x => demand (k x)) hn ht hk (num 1))
    apply appendWords
    · apply emitBatch hn (hm.sub ht)
      · apply Unary.sub _ hk
        apply unarySum hm
        exact firstEntry hn.shift indexPoly
      · apply Unary.sub _ (num 1)
        apply unarySum hm.shift.shift
        exact pairEntry hn.shift.shift.shift
          (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp hb))) indexPoly
          indexPoly.shift.shift indexPoly.shift
    · apply emit hm
      apply emit (hm.shift.sub (indexPoly.add (num 1)))
      exact emitRow hn.shift.shift (polyAfterFrame.comp (polyAfterFrame.comp hb))
        ((indexPoly.shift.add (num 1)).add indexPoly)
  have hu : Writes fun x => (graphInstance (k x) (n x) (b x)).2 := by
    simp only [graphInstance, instanceOf, table]
    apply emit hm
    exact emitRow hn.shift (polyAfterFrame.comp hb) indexPoly
  exact polyPack hw hu

private def convertClique (x : Bits) : Bits :=
  let y := splitUnary x
  let z := splitUnary (afterFrame y)
  bitEncode (graphInstance (firstFrame y).length (firstFrame z).length (afterFrame z))

private theorem polyConvert : IsPolyTime convertClique := by
  have hs : IsPolyTime splitUnary := polyScan _ _ _
  have hz := (hs.comp polyAfterFrame).comp hs
  exact emitInstance (unaryLength (hs.comp polyFirstFrame)) (unaryLength (hz.comp polyFirstFrame))
    (hz.comp polyAfterFrame)

private theorem correct (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) = iteratedShuffleMembershipDec (convertClique (encodeKG k n b)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  have hw : WellFormed (graphInstance k n b) := wellFormed _ _ _ _ _
  simp only [convertClique, encodeKG, splitUnary_eq, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, iteratedShuffleMembershipDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  exact ⟨fun ⟨S, hS⟩ => ofCliqueSet hb S hS, toCliqueSet hb⟩

/-- **SAT reduces to ITERATED SHUFFLE MEMBERSHIP.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Warmuth and Haussler (1984). -/
public theorem satDec_polyManyOneRed_iteratedShuffleMembership :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec iteratedShuffleMembershipDec := by
  refine ⟨convertClique ∘ reduceClique, isPolyTime_reduceClique.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact correct 1 0 [] rfl
  | some φ => exact correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
