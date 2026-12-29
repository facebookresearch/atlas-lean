/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Sequencing to minimize maximum cumulative cost belongs to NP

The certificate gives a rank table and a trace in strictly increasing rank order. Each
trace row names a task and gives two running totals. Starting the totals at the reversed
components of the bound makes their difference the cost so far minus the bound. Only
nonempty prefixes need pass the comparison, even for a negative bound.

Strict increase and the trace length force each task to occur once. The verifier checks
transitivity on the listed edges themselves; strict increase along edges rules out loops.

`compress` replaces a schedule with gaps by ranks below the number of tasks. `walk_sound`
and `walk_complete` relate adjacent trace checks to the prefix sums in `Legal`. A rank table
need not be canonical: even on malformed certificate bits, `rank` is a total function and
`verify_sound` extracts a schedule from it whenever the checks pass. `polyVerify` uses frame
loops and a two-item SUBSET-SUM test for each binary addition. Each addition needs at most
one extra bit, giving the quadratic length bound in `certificate_bound`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := SequencingToMinimizeMaximumCumulativeCostInstance
private abbrev Bits := List Bool
private abbrev Pair := ℕ × ℕ

private def diff (p : Pair) : ℤ := (p.1 : ℤ) - p.2

private def charge (i : Input) (j : ℕ) := i.1.getD j (0, 0)

private def start (i : Input) : Pair := i.2.2.swap

private def advance (i : Input) (p : Pair) (j : ℕ) : Pair :=
  (p.1 + (charge i j).1, p.2 + (charge i j).2)

/-- The prefix ending at task `j`, restricted to the tasks in `l`. -/
private def subtotal (i : Input) (r : ℕ → ℕ) (l : List ℕ) (j : ℕ) : ℤ :=
  ∑ k ∈ l.toFinset, if r k ≤ r j then diff (charge i k) else 0

private def Legal (i : Input) (r : ℕ → ℕ) (p : Pair) (l : List ℕ) : Prop :=
  l.Pairwise (fun a b => r a < r b) ∧
    ∀ j ∈ l, j < i.1.length ∧ diff p + subtotal i r l j ≤ 0

private theorem legal_cons {i : Input} {r : ℕ → ℕ} {p : Pair} {j : ℕ} {l : List ℕ} :
    Legal i r p (j :: l) ↔ j < i.1.length ∧ (advance i p j).1 ≤ (advance i p j).2 ∧
      (∀ k ∈ l, r j < r k) ∧ Legal i r (advance i p j) l := by
  have hd : diff (advance i p j) = diff p + diff (charge i j) := by
    simp only [diff, advance, Nat.cast_add]; omega
  simp only [Legal, List.pairwise_cons, List.forall_mem_cons]
  by_cases hs : ∀ k ∈ l, r j < r k
  · have hn : j ∉ l.toFinset := fun h => lt_irrefl _ (hs _ (List.mem_toFinset.mp h))
    have hzero : subtotal i r l j = 0 := Finset.sum_eq_zero fun k hk =>
      ite_eq_right (not_le.mpr (hs k (List.mem_toFinset.mp hk)))
    have he (k : ℕ) (hk : r j ≤ r k) :
        subtotal i r (j :: l) k = diff (charge i j) + subtotal i r l k := by
      rw [subtotal, List.toFinset_cons, Finset.sum_insert hn, ite_eq_left hk]; rfl
    have ht (k : ℕ) (hk : k ∈ l) : diff p + subtotal i r (j :: l) k =
        diff (advance i p j) + subtotal i r l k := by rw [he k (hs k hk).le, hd, add_assoc]
    rw [he j le_rfl, hzero, add_zero, ← hd]
    have hb : diff (advance i p j) ≤ 0 ↔ (advance i p j).1 ≤ (advance i p j).2 := by
      simp [diff]
    rw [hb]
    constructor
    · rintro ⟨⟨_, hl⟩, ⟨hj, hb'⟩, h⟩
      exact ⟨hj, hb', hs, hl, fun k hk => by rw [← ht k hk]; exact h k hk⟩
    · rintro ⟨hj, hb', _, hl, h⟩
      exact ⟨⟨hs, hl⟩, ⟨hj, hb'⟩, fun k hk => by rw [ht k hk]; exact h k hk⟩
  · simp [hs]

private def Edges (i : Input) (r : ℕ → ℕ) : Prop :=
  ∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2 < i.1.length ∧ r a.1 < r a.2 ∧
    ∀ b ∈ i.2.1, a.2 = b.1 → (a.1, b.2) ∈ i.2.1

private theorem subtotal_eq (i : Input) (r : ℕ → ℕ) {l : List ℕ}
    (hl : l.toFinset = Finset.range i.1.length) (t : Task i) :
    subtotal i r l t = ∑ u ∈ Finset.univ.filter (fun u : Task i => r u ≤ r t), cost i u := by
  rw [subtotal, hl, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [charge, List.getD_eq_getElem _ _ u.isLt]; rfl

private theorem sound {i : Input} {r : ℕ → ℕ} {l : List ℕ} (he : Edges i r)
    (hn : l.length = i.1.length) (hl : Legal i r (start i) l) :
    WellFormed i ∧ SequencingToMinimizeMaximumCumulativeCostFeasible i := by
  have hp (a b : Task i) (h : Prec i a b) : r a < r b := (he (a, b) h).2.2.1
  have hnd : l.Nodup := hl.1.imp fun {a b} hab => ne_of_apply_ne r hab.ne
  have hall : l.toFinset = Finset.range i.1.length := by
    refine Finset.eq_of_subset_of_card_le (fun j hj =>
      Finset.mem_range.mpr (hl.2 j (List.mem_toFinset.mp hj)).1) ?_
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hn]
  have hm (a : Task i) : a.val ∈ l := List.mem_toFinset.mp (hall.symm ▸ Finset.mem_range.mpr a.isLt)
  refine ⟨⟨fun a ha => ⟨(he a ha).1, (he a ha).2.1⟩,
    { irrefl := fun a h => lt_irrefl _ (hp a a h)
      trans := fun a b c h k => (he (a, b) h).2.2.2 (b, c) k rfl }⟩,
    fun t => r t, ?_, hp, fun t => ?_⟩
  · intro a b hab
    apply Fin.ext
    exact List.Pairwise.forall_of_forall_of_flip (R := fun j k => r j = r k → j = k)
      (fun _ _ _ => rfl) (hl.1.imp fun h e => (h.ne e).elim)
      (hl.1.imp fun h e => (h.ne e.symm).elim) (hm a) (hm b) hab
  · have h := (hl.2 t (hm t)).2
    rw [subtotal_eq i r hall t] at h
    simp only [start, diff, Prod.fst_swap, Prod.snd_swap, bound] at h ⊢
    omega

/-- Compress an arbitrary schedule to the ranks of its occupied slots. -/
private theorem compress {i : Input} (hw : WellFormed i)
    (hf : SequencingToMinimizeMaximumCumulativeCostFeasible i) :
    ∃ g : List ℕ, g.length = i.1.length ∧ (∀ a ∈ g, a < i.1.length) ∧
      ∀ r : ℕ → ℕ, (∀ j (hj : j < g.length), r j = g[j]) → Edges i r ∧
        ∃ l : List ℕ, l.length = i.1.length ∧ Legal i r (start i) l := by
  obtain ⟨σ, hinj, hp, hs⟩ := hf
  let s := Finset.univ.image σ
  have hc : s.card = i.1.length := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let f (t : Task i) : s := ⟨σ t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let ρ (t : Task i) := (s.orderIsoOfFin hc).symm (f t)
  refine ⟨List.ofFn (fun t => (ρ t).val), List.length_ofFn, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    exact (ρ t).isLt
  intro r hr
  have hρ (t : Task i) : r t = (ρ t).val := by
    rw [hr _ (by simp), List.getElem_ofFn]
  have hlt (a b : Task i) : r a < r b ↔ σ a < σ b := by
    rw [hρ, hρ, ← Fin.lt_def, show ρ a < ρ b ↔ _ from (s.orderIsoOfFin hc).symm.lt_iff_lt]
    rfl
  constructor
  · intro a ha
    obtain ⟨hu, hv⟩ := hw.1 a ha
    refine ⟨hu, hv, (hlt ⟨a.1, hu⟩ ⟨a.2, hv⟩).mpr (hp _ _ ha), fun b hb hab => ?_⟩
    have hbc : Prec i ⟨a.2, hv⟩ ⟨b.2, (hw.1 b hb).2⟩ := by
      change (a.2, b.2) ∈ i.2.1
      rwa [hab]
    exact hw.2.trans ⟨a.1, hu⟩ ⟨a.2, hv⟩ ⟨b.2, (hw.1 b hb).2⟩ ha hbc
  let le (a b : ℕ) := decide (r a ≤ r b)
  let l := (List.range i.1.length).mergeSort le
  have hperm : l.Perm (List.range i.1.length) := List.mergeSort_perm _ _
  have hm (j : ℕ) : j ∈ l ↔ j < i.1.length := hperm.mem_iff.trans List.mem_range
  have hset : l.toFinset = Finset.range i.1.length := by ext; simp [hm]
  have hsort : l.Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · simp only [le, decide_eq_true_eq]; exact fun _ _ _ => le_trans
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _
  have hne : l.Pairwise (· ≠ ·) := hperm.nodup_iff.mpr List.nodup_range
  refine ⟨l, hperm.length_eq.trans List.length_range, (hsort.and hne).imp_of_mem ?_, ?_⟩
  · intro a b ha hb h
    have hle : r a ≤ r b := of_decide_eq_true h.1
    refine lt_of_le_of_ne hle fun e => ?_
    let u : Task i := ⟨a, (hm a).mp ha⟩
    let v : Task i := ⟨b, (hm b).mp hb⟩
    have he : σ u = σ v := le_antisymm (not_lt.mp fun h => e.not_gt ((hlt v u).mpr h))
      (not_lt.mp fun h => e.not_lt ((hlt u v).mpr h))
    exact h.2 (congrArg Fin.val (hinj he))
  · intro j hj
    let t : Task i := ⟨j, (hm j).mp hj⟩
    refine ⟨t.isLt, ?_⟩
    have hfilter : Finset.univ.filter (fun u : Task i => r u ≤ r t) =
        Finset.univ.filter (fun u => σ u ≤ σ t) := by
      ext u; simp only [Finset.mem_filter, ← not_lt, hlt]
    change diff (start i) + subtotal i r l t ≤ 0
    rw [subtotal_eq i r hset t, hfilter]
    have h := hs t
    simp only [start, diff, Prod.fst_swap, Prod.snd_swap, bound] at h ⊢
    omega

/-! ### Checking the precedence list -/

private def rank (g : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) g)

private theorem read_rank (g j : Bits) : decodeNat (frameAt j g) = rank g (decodeNat j) := by
  simp [rank, frameAt, decode_encodeNat]

private def readPair (b : Bits) : Pair := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem read_pair {b : Bits} {a : Pair} (h : bitDecode b = some a) : readPair b = a := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private def matchesEdge (c e : Bits) : Bool :=
  decide ((readPair e).1 = (readPair c).1) && decide ((readPair e).2 = (readPair c).2)

private def closes (c b : Bits) : Bool :=
  let a := firstFrame c
  !decide ((readPair a).2 = (readPair b).1) ||
    anyF matchesEdge (delimit (firstFrame a) ++ afterFrame b) (afterFrame c)

private def edge (c a : Bits) : Bool :=
  let x := firstFrame c
  let g := afterFrame c
  let es := firstFrame (afterFrame x)
  frameLt (firstFrame a) (firstFrame x) && (frameLt (afterFrame a) (firstFrame x) &&
    (decide (decodeNat (frameAt (firstFrame a) g) < decodeNat (frameAt (afterFrame a) g)) &&
      allF closes (delimit a ++ es) es))

private theorem edges_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (g : Bits) :
    allF edge (delimit x ++ g) (firstFrame (afterFrame x)) = true ↔ Edges i (rank g) := by
  obtain ⟨hc, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  have hm (c : Bits) : anyF matchesEdge c (firstFrame (afterFrame x)) =
      i.2.1.any (fun e => decide (e.1 = (readPair c).1) && decide (e.2 = (readPair c).2)) :=
    anyF_decode he fun b e hb => by rw [matchesEdge, read_pair hb]
  have hcl (a : Bits) : allF closes (delimit a ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame x)) = i.2.1.all (fun b => !decide ((readPair a).2 = b.1) ||
        i.2.1.any fun e => decide (e.1 = (readPair a).1) && decide (e.2 = b.2)) := by
    apply allF_decode he
    intro b p hb
    simp only [closes, firstFrame_delimit, afterFrame_delimit, hm, ← read_pair hb, readPair]
    rfl
  rw [allF_decode (Q := fun a => decide (a.1 < i.1.length) && (decide (a.2 < i.1.length) &&
    (decide (rank g a.1 < rank g a.2) && i.2.1.all fun b => !decide (a.2 = b.1) ||
      i.2.1.any fun e => decide (e.1 = a.1) && decide (e.2 = b.2)))) he (by
      intro b a hb
      simp only [edge, firstFrame_delimit, afterFrame_delimit, frameLt_decode hc, read_rank,
        hcl, ← read_pair hb, readPair]
      rfl)]
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, Edges]
  simp [or_iff_not_imp_left]

/-! ### The trace, with the empty payload reserved as a boundary marker -/

private def index (a : Bits) := decodeNat (firstFrame a)

private def initialOrLast (x a : Bits) : Bits :=
  let k := afterFrame (afterFrame x)
  if a.isEmpty then delimit (afterFrame k) ++ firstFrame k else afterFrame a

private def updates (p d q : Bits) : Bool :=
  decide ((readPair p).1 + (readPair d).1 = (readPair q).1) &&
    (decide ((readPair p).2 + (readPair d).2 = (readPair q).2) &&
      !decide ((readPair q).2 < (readPair q).1))

private def step (c a b : Bits) : Bool :=
  let x := firstFrame c
  let g := afterFrame c
  b.isEmpty || (frameLt (firstFrame b) (firstFrame x) &&
    ((a.isEmpty || decide (decodeNat (frameAt (firstFrame a) g) <
      decodeNat (frameAt (firstFrame b) g))) &&
    updates (initialOrLast x a) (frameAt (firstFrame b) (firstFrame x)) (afterFrame b)))

private def Before (r : ℕ → ℕ) (a : Bits) (j : ℕ) : Prop := a = [] ∨ r (index a) < r j

private theorem step_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (g a b : Bits)
    (hb : b ≠ []) (p : Pair) (hp : readPair (initialOrLast x a) = p) :
    step (delimit x ++ g) a b = true ↔ index b < i.1.length ∧ Before (rank g) a (index b) ∧
      readPair (afterFrame b) = advance i p (index b) ∧
      (advance i p (index b)).1 ≤ (advance i p (index b)).2 := by
  have hc := (decode_pair_fields hx).1
  simp only [step, firstFrame_delimit, afterFrame_delimit, frameLt_decode hc, read_rank,
    Bool.or_eq_true, List.isEmpty_iff, hb, false_or, Bool.and_eq_true, decide_eq_true_eq,
    Before, index]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  have hd : readPair (frameAt (firstFrame b) (firstFrame x)) = charge i (index b) := by
    rw [charge, index, List.getD_eq_getElem _ _ h]
    exact read_pair (frameAt_decode hc h)
  simp only [updates, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, hp, hd, advance, index, Prod.ext_iff]
  omega

private def walk (c a : Bits) (bs : List Bits) : Prop :=
  (∀ b ∈ bs, b ≠ []) ∧ (((a :: bs).zip (bs ++ [[]])).all fun z => step c z.1 z.2) = true

private theorem walk_cons (c a b : Bits) (bs : List Bits) :
    walk c a (b :: bs) ↔ b ≠ [] ∧ step c a b = true ∧ walk c b bs := by
  simp only [walk, List.forall_mem_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
    Bool.and_eq_true]
  tauto

private theorem walk_sound {x : Bits} {i : Input} (hx : bitDecode x = some i) (g : Bits)
    {a : Bits} {bs : List Bits} (h : walk (delimit x ++ g) a bs) :
    Legal i (rank g) (readPair (initialOrLast x a)) (bs.map index) ∧
      ∀ j ∈ bs.map index, Before (rank g) a j := by
  induction bs generalizing a with
  | nil => simp [Legal]
  | cons b bs ih =>
    obtain ⟨hb, hs, ht⟩ := (walk_cons _ _ _ _).mp h
    obtain ⟨hj, hprev, hq, hle⟩ := (step_iff hx g a b hb _ rfl).mp hs
    obtain ⟨hl, hall⟩ := ih ht
    have he : initialOrLast x b = afterFrame b := by simp [initialOrLast, hb]
    rw [he, hq] at hl
    have hlt (j : ℕ) (hm : j ∈ bs.map index) := (hall j hm).resolve_left hb
    rw [List.map_cons, legal_cons, List.forall_mem_cons]
    refine ⟨⟨hj, hle, hlt, hl⟩, hprev, fun j hm => ?_⟩
    exact hprev.imp_right fun h' => h'.trans (hlt j hm)

private def rows (i : Input) : Pair → List ℕ → List Bits
  | _, [] => []
  | p, j :: l => bitEncode (j, advance i p j) :: rows i (advance i p j) l

private theorem rows_length (i : Input) (p : Pair) (l : List ℕ) :
    (rows i p l).length = l.length := by
  induction l generalizing p <;> simp_all [rows]

private theorem walk_complete {x : Bits} {i : Input} (hx : bitDecode x = some i) (g : Bits)
    {p : Pair} {l : List ℕ} (hl : Legal i (rank g) p l) (a : Bits)
    (hp : readPair (initialOrLast x a) = p) (ha : ∀ j ∈ l, Before (rank g) a j) :
    walk (delimit x ++ g) a (rows i p l) := by
  induction l generalizing p a with
  | nil => simp [walk, rows, step]
  | cons j l ih =>
    obtain ⟨hj, hle, hlt, ht⟩ := legal_cons.mp hl
    let b := bitEncode (j, advance i p j)
    have hb : b ≠ [] := by
      change delimit (encodeNat j) ++ bitEncode (advance i p j) ≠ []
      intro he
      have := congrArg List.length he
      simp at this
    obtain ⟨hi, hq⟩ := decode_pair_fields (bitDecode_bitEncode (j, advance i p j))
    have hi' : index b = j := Option.some.inj hi
    have hq' : readPair (afterFrame b) = advance i p j := read_pair hq
    rw [rows, walk_cons]
    refine ⟨hb, (step_iff hx g a b hb p hp).mpr ?_, ih ht b ?_ ?_⟩
    · rw [hi']; exact ⟨hj, ha j (by simp), hq', hle⟩
    · simpa [initialOrLast, hb] using hq'
    · intro k hk
      exact Or.inr (hi'.symm ▸ hlt k hk)

private def frames (bs : List Bits) := (bs.map delimit).flatten

private def check (x g t : Bits) : Bool :=
  let c := delimit x ++ g
  allF edge c (firstFrame (afterFrame x)) &&
    (all2 (fun _ _ _ => true) [] (firstFrame x) t &&
      (allF (fun _ b => !b.isEmpty) [] t && all2 step c (delimit [] ++ t) (t ++ delimit [])))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && check q.1 (firstFrame q.2) (afterFrame q.2)

private theorem check_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (g t : Bits) :
    check x g t = true ↔ Edges i (rank g) ∧
      ∃ bs, t = frames bs ∧ bs.length = i.1.length ∧ walk (delimit x ++ g) [] bs := by
  have hc := (decode_pair_fields hx).1
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hc
  obtain ⟨cs, hcs, hd⟩ := Option.bind_eq_some_iff.mp hc
  have hn := length_eq_of_mapM_eq_some _ hd
  simp only [check, Bool.and_eq_true, edges_iff hx]
  refine and_congr_right fun _ => ?_
  cases ht : undelimitBlocks t with
  | none =>
    constructor
    · simp [all2, ht]
    · rintro ⟨bs, rfl, _⟩
      simp [frames, undelimitBlocks_flatten_delimit] at ht
  | some bs =>
    have hbt : t = frames bs := blocks_decode_sound ht
    have hstep : all2 step (delimit x ++ g) (delimit [] ++ t) (t ++ delimit []) =
        ((([] :: bs).zip (bs ++ [[]])).all fun z => step (delimit x ++ g) z.1 z.2) := by
      have ha : delimit [] ++ t = frames ([] :: bs) := by simp [hbt, frames]
      have hb : t ++ delimit [] = frames (bs ++ [[]]) := by simp [hbt, frames]
      rw [ha, hb, frames, frames, all2_frames]
      simp
    rw [hstep]
    have he (ds : List Bits) : t = frames ds ↔ ds = bs := by
      constructor
      · intro h
        rw [h, frames, undelimitBlocks_flatten_delimit] at ht
        exact Option.some.inj ht
      · rintro rfl; exact hbt
    simp [he, allF, all2, hcs, ht, hn, walk]
    tauto

private theorem initial_eq {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    readPair (initialOrLast x []) = start i := by
  have h := read_pair (decode_pair_fields (decode_pair_fields hx).2).2
  simpa [initialOrLast, readPair, start] using congrArg Prod.swap h

private theorem verify_sound {x w : Bits} {i : Input} (hx : bitDecode x = some i)
    (h : verify (x, w) = true) :
    WellFormed i ∧ SequencingToMinimizeMaximumCumulativeCostFeasible i := by
  obtain ⟨he, bs, _, hn, hw⟩ := (check_iff hx _ _).mp (Bool.and_eq_true _ _ |>.mp h).2
  have hl := (walk_sound hx _ hw).1
  rw [initial_eq hx] at hl
  exact sound he ((List.length_map _).trans hn) hl

private def certificate (i : Input) (g l : List ℕ) :=
  delimit (bitEncode g) ++ frames (rows i (start i) l)

private theorem verify_complete {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (g l : List ℕ) (he : Edges i (rank (bitEncode g))) (hn : l.length = i.1.length)
    (hl : Legal i (rank (bitEncode g)) (start i) l) : verify (x, certificate i g l) = true := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, certificate, firstFrame_delimit,
    afterFrame_delimit, check_iff hx]
  exact ⟨he, _, rfl, (rows_length _ _ _).trans hn,
    walk_complete hx _ hl [] (initial_eq hx) (fun _ _ => Or.inl rfl)⟩

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyEdge : IsPolyTime fun s => edge (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have m : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a))
  have t : IsPolyTime fun s => closes (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp a) (a.comp f)))
      (polyAnyF m (polyPack ((f.comp f).comp f) (a.comp a)) (f.comp a))
  have costs := (f.comp f).comp f
  have g := f.comp a
  have es := ((f.comp f).comp a).comp f
  exact combine Bool.and (polyFrameLt (a.comp f) costs) (combine Bool.and
    (polyFrameLt (a.comp a) costs) (combine Bool.and
      (polyNatLt (polyFrameAt (a.comp f) g) (polyFrameAt (a.comp a) g))
      (polyAllF t (polyPack a es) es)))

/-- Verify one coordinate of an update by selecting both summands in SUBSET-SUM. -/
private theorem polyCoordinate {p d q : Bits → Bits} (hp : IsPolyTime p) (hd : IsPolyTime d)
    (hq : IsPolyTime q) :
    IsPolyTime fun s => decide (decodeNat (p s) + decodeNat (d s) = decodeNat (q s)) := by
  have normal := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hc := polyPack (hq.comp normal)
    (polyPack (hp.comp normal) ((hd.comp normal).comp polyDelimit))
  have hm := (polyPair hc (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert hm using 1
  funext s
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff]
  simpa [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] using
    (Cslib.Complexity.Karp.SSVerify.ssCheck_encode [decodeNat (p s), decodeNat (d s)]
      (decodeNat (q s)) [true, true]).symm

private theorem polyStep : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have prev := a.comp f
  have next := a.comp a
  have k := ((f.comp f).comp a).comp a
  have p := polyIte (prev.comp polyIsEmpty) (polyPack (k.comp a) (k.comp f)) (prev.comp a)
  have d := polyFrameAt (next.comp f) ((f.comp f).comp f)
  have q := next.comp a
  have g := f.comp a
  have inc := combine Bool.or (prev.comp polyIsEmpty)
    (polyNatLt (polyFrameAt (prev.comp f) g) (polyFrameAt (next.comp f) g))
  exact combine Bool.or (next.comp polyIsEmpty) (combine Bool.and
    (polyFrameLt (next.comp f) ((f.comp f).comp f)) (combine Bool.and inc (combine Bool.and
      (polyCoordinate (p.comp f) (d.comp f) (q.comp f)) (combine Bool.and
        (polyCoordinate (p.comp a) (d.comp a) (q.comp a))
        (polyNotB (polyNatLt (q.comp a) (q.comp f)))))))

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have t := w.comp polyAfterFrame
  have c := polyPack x (w.comp polyFirstFrame)
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ps := polyDecodable_list pair
  have ok : PolyDecodable Input := polyDecodable_prod ps (polyDecodable_prod ps pair)
  have al := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst [])
    (x.comp polyFirstFrame) t
  have ne := polyAllF (P := fun _ b => !b.isEmpty) (polyNotB (polyAfterFrame.comp polyIsEmpty))
    (polyConst []) t
  have steps := polyAll2 polyStep c (polyPack (polyConst []) t)
    (polyAppend t (polyConst (delimit [])))
  have es := polyAllF polyEdge c ((x.comp polyAfterFrame).comp polyFirstFrame)
  refine polyFromRaw (combine Bool.and (ok _ x) (combine Bool.and es
    (combine Bool.and al (combine Bool.and ne steps)))) ?_
  rintro ⟨u, v⟩
  simp only [Function.comp_apply, show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### A quadratic bound for the certificate -/

private def width (p : Pair) := max p.1.size p.2.size

private theorem width_le {b : Bits} {p : Pair} (h : bitDecode b = some p) :
    width p ≤ b.length + 1 := by
  have hs (u : Bits) : (decodeNat u).size ≤ u.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le u
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts h
  rw [width, ← (Option.some.inj hu : decodeNat u = p.1),
    ← (Option.some.inj hv : decodeNat v = p.2), List.length_append, length_delimit]
  have := hs u
  have := hs v
  omega

private theorem widths {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    width (start i) ≤ x.length + 1 ∧ ∀ j < i.1.length, width (charge i j) ≤ x.length + 1 := by
  obtain ⟨c, y, rfl, hc, hy⟩ := decoded_pair_parts hx
  obtain ⟨e, b, rfl, _, hb⟩ := decoded_pair_parts hy
  simp only [List.length_append, length_delimit]
  constructor
  · have he : width (start i) = width i.2.2 := max_comm _ _
    rw [he]
    exact (width_le hb).trans (by omega)
  · intro j hj
    have hs := sum_le_of_decode (fun a : Pair => width a - 1)
      (fun _ _ ha => Nat.sub_le_iff_le_add.mpr (width_le ha)) hc
    have hm : charge i j ∈ i.1 := by
      rw [charge, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => width a - 1) hm)).trans hs
    omega

private theorem rows_bound {i : Input} {n : ℕ} (hn : i.1.length ≤ n)
    (hw : ∀ j < i.1.length, width (charge i j) ≤ n + 1) (l : List ℕ)
    (hl : ∀ j ∈ l, j < i.1.length) (p : Pair) (k : ℕ) (hk : k + l.length ≤ n)
    (hp : width p ≤ n + 1 + k) :
    (frames (rows i p l)).length ≤ l.length * (16 * n + 11) := by
  induction l generalizing p k with
  | nil => simp [frames, rows]
  | cons j l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.length_cons] at hk
    have hadd {a b : ℕ} (ha : a.size ≤ n + 1 + k) (hb : b.size ≤ n + 1) :
        (a + b).size ≤ n + 1 + (k + 1) := by
      have h := Nat.size_le.mp (hb.trans (Nat.le_add_right _ k))
      rw [Nat.size_le, ← Nat.add_assoc, pow_succ]
      have := Nat.size_le.mp ha
      omega
    have hq : width (advance i p j) ≤ n + 1 + (k + 1) := by
      obtain ⟨hu, hv⟩ := max_le_iff.mp hp
      obtain ⟨ha, hb⟩ := max_le_iff.mp (hw j hl.1)
      exact max_le (hadd hu ha) (hadd hv hb)
    have ht := ih hl.2 (advance i p j) (k + 1) (by omega) hq
    have hj : j.size ≤ n := Nat.size_le.mpr ((hl.1.trans_le hn).trans Nat.lt_two_pow_self)
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hq
    change (delimit (delimit (bitEncode j) ++ bitEncode (advance i p j)) ++
      frames (rows i (advance i p j) l)).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem certificate_bound {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {g l : List ℕ} (hg : g.length = i.1.length) (hb : ∀ a ∈ g, a < i.1.length)
    (hn : l.length = i.1.length) (hl : Legal i (rank (bitEncode g)) (start i) l) :
    (certificate i g l).length ≤ 20 * (x.length + 1) ^ 2 := by
  have h := decoded_fst_list_length_le hx
  have h₁ := bounded_nat_list_encode_length_le g x.length (hg.le.trans h)
    (fun a ha => (hb a ha).trans_le h)
  obtain ⟨hp, hw⟩ := widths hx
  have h₂ := rows_bound h hw l (fun j hj => (hl.2 j hj).1) (start i) 0 (by omega) hp
  have h₃ := h₂.trans (Nat.mul_le_mul_right _ (hn.le.trans h))
  rw [certificate, List.length_append, length_delimit]
  nlinarith

/-- **SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeMaximumCumulativeCost_mem_NP :
    sequencingToMinimizeMaximumCumulativeCostDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [sequencingToMinimizeMaximumCumulativeCostDec, hx, verify]
  | some i =>
    simp only [sequencingToMinimizeMaximumCumulativeCostDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨g, hg, hb, h⟩ := compress hw hf
      have hr (j : ℕ) (hj : j < g.length) : rank (bitEncode g) j = g[j] := by
        have hj' : decodeNat (encodeNat j) < g.length := by simpa [decode_encodeNat] using hj
        have he : rank (bitEncode g) j = g[decodeNat (encodeNat j)] :=
          Option.some.inj (frameAt_decode (bitDecode_bitEncode g) hj')
        simpa [decode_encodeNat] using he
      obtain ⟨he, l, hn, hl⟩ := h _ hr
      exact ⟨certificate i g l, by simpa using certificate_bound hx hg hb hn hl,
        verify_complete hx g l he hn hl⟩
    · rintro ⟨w, _, h⟩
      exact verify_sound hx h

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
