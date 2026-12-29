/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# Three-processor job-shop scheduling with equal task lengths belongs to NP

The witness gives a table of binary start and finish times, indexed by job and position.
It also supplies a list of indices. Checking that this list is closed under predecessors and
contains every row length and the number of jobs lets us loop over all positions, even when
several tasks have identical data. We never loop up to the deadline.

The table need not be validated as a separate encoding: the two total frame lookups at each
position always give numbers. We check their sum relation, the deadline and the constraints
on all ordered pairs of positions, including injectivity even for zero-duration tasks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
  (polyAddEq decodeNat_eq_of_decode size_decodeNat_le)
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Enumerating all tasks with a certified index list -/

/-- **Checking a list of indices against a table.** Let $r$ be a bit string that encodes a list
$N$ of natural numbers and $x$ a bit string that encodes a list of rows, each a list of pairs of
natural numbers. The check accepts $r$ and $x$ exactly when every positive entry $n$ of $N$ has
its predecessor $n - 1$ in $N$, the number of rows lies in $N$, and every row is nonempty with its
length in $N$. -/
public def covers (r jobs : Bits) : Bool :=
  allF (fun R n => decide (decodeNat n = 0) ||
    anyF (fun u v => decide (decodeNat v + 1 = decodeNat u)) n R) r r &&
  anyF (fun xs n => frameCountEq n xs) jobs r &&
  allF (fun R row => frameLt [] row && anyF (fun xs n => frameCountEq n xs) row R) r jobs

/-- **A list of indices covering a job list.** A list $N$ of natural numbers covers the jobs of a
job-shop instance when every positive entry $n$ of $N$ has its predecessor $n - 1$ in $N$, the
number of jobs lies in $N$, and every job has at least one task and its number of tasks in $N$.
Then $N$ contains every index of a job and every position of a task within its job. -/
public def Covers (ns : List ℕ) (i : JobShopSchedulingInstance) : Prop :=
  (∀ n ∈ ns, n = 0 ∨ ∃ k ∈ ns, k + 1 = n) ∧ i.2.1.length ∈ ns ∧
    ∀ row ∈ i.2.1, 0 < row.length ∧ row.length ∈ ns

private theorem count_mem {α : Type} [BitstringEncoding α] {r xs : Bits} {ns : List ℕ}
    {l : List α} (hr : bitDecode r = some ns) (hl : bitDecode xs = some l) :
    anyF (fun ys n => frameCountEq n ys) xs r = decide (l.length ∈ ns) := by
  rw [anyF_decode (Q := fun n => decide (l.length = n)) hr (fun b n hb => by
    rw [frameCountEq_decode hl, decodeNat_eq_of_decode hb])]
  rw [Bool.eq_iff_iff]
  simp

public theorem covers_iff {r jobs : Bits} {ns : List ℕ} {i : JobShopSchedulingInstance}
    (hr : bitDecode r = some ns) (hj : bitDecode jobs = some i.2.1) :
    covers r jobs = true ↔ Covers ns i := by
  unfold covers
  rw [allF_decode (Q := fun n => decide (n = 0) || ns.any fun k => decide (k + 1 = n)) hr
    (fun b n hb => by
      rw [anyF_decode (Q := fun k => decide (k + 1 = n)) hr (fun v k hv => by
        rw [decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hb]), decodeNat_eq_of_decode hb]),
    count_mem hr hj, allF_decode (Q := fun row => decide (0 < row.length) &&
      decide (row.length ∈ ns)) hj (fun b row hb => by
        rw [frameLt_decode hb, count_mem hr hb]; rfl)]
  simp only [Covers, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, and_assoc]

public theorem mem_below {ns : List ℕ} {i : JobShopSchedulingInstance} (hc : Covers ns i)
    {n : ℕ} (hn : n ∈ ns) (j : Fin n) : j.val ∈ ns := by
  suffices ∀ m ∈ ns, j.val ≤ m → j.val ∈ ns from this n hn j.isLt.le
  intro m
  induction m with
  | zero => intro h hm; rwa [Nat.eq_zero_of_le_zero hm]
  | succ m ih =>
    intro h hm
    rcases eq_or_lt_of_le hm with he | hl
    · rwa [he]
    obtain ⟨k, hk, he⟩ := (hc.1 _ h).resolve_left (Nat.succ_ne_zero _)
    exact ih (Nat.succ.inj he ▸ hk) (Nat.le_of_lt_succ hl)

/-- **A check on every index of a list.** Let $P$ be a check on pairs of bit strings and $c$ a bit
string. Let $r$ be a bit string that encodes a list $N$ of natural numbers and $x$ a bit string that
encodes a list $(a_0, \dots, a_{\ell - 1})$ whose indices $0, \dots, \ell - 1$ all lie in $N$. The
check accepts exactly when $P$ accepts $c$ together with the binary encoding of $j$ for every index
$j < \ell$; the entries of $N$ that are not indices of the list are skipped. -/
public def allIx (P : Bits → Bits → Bool) (c r xs : Bits) : Bool :=
  allF (fun z j => !frameLt j (firstFrame z) ||
    P (afterFrame z) (encodeNat (decodeNat j))) (delimit xs ++ c) r

public theorem allIx_iff {α : Type} [BitstringEncoding α] {r xs : Bits} {ns : List ℕ}
    {l : List α} (hr : bitDecode r = some ns) (hl : bitDecode xs = some l)
    (hm : ∀ j : Fin l.length, j.val ∈ ns) (P : Bits → Bits → Bool) (c : Bits) :
    allIx P c r xs = true ↔ ∀ j : Fin l.length, P c (encodeNat j) = true := by
  unfold allIx
  rw [allF_decode (Q := fun j => !decide (j < l.length) || P c (encodeNat j)) hr
    (fun b j hb => by
      rw [firstFrame_delimit, afterFrame_delimit, frameLt_decode hl, decodeNat_eq_of_decode hb])]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ← imp_iff_not_or]
  exact ⟨fun h j => h j (hm j) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

/-- **A check on every task of a table.** Let $P$ be a check on pairs of bit strings and $c$ a bit
string. Let $r$ be a bit string that encodes a list $N$ of natural numbers and $x$ a bit string
that encodes a list of rows, each a list of pairs of natural numbers, such that every positive
entry of $N$ has its predecessor in $N$, the number of rows lies in $N$, and every row is nonempty
with its length in $N$. The check accepts exactly when $P$ accepts $c$ together with the key of
every task, the key of the entry at position $k$ of row $j$ being the self-delimiting binary
encoding of $j$ followed by the binary encoding of $k$. -/
public def allTasks (P : Bits → Bits → Bool) (c r jobs : Bits) : Bool :=
  allIx (fun z j => allIx (fun y k => P (afterFrame y) (delimit (firstFrame y) ++ k))
    (delimit j ++ afterFrame (afterFrame z)) (firstFrame z)
    (frameAt j (firstFrame (afterFrame z)))) (delimit r ++ (delimit jobs ++ c)) r jobs

/-- **The key of a task.** In a job-shop instance, the key of the task at position $k$ of job $j$ is
the bit string made of the self-delimiting binary encoding of $j$ followed by the binary encoding
of $k$. -/
public def key {i : JobShopSchedulingInstance} (t : Task i) : Bits :=
  delimit (encodeNat t.1) ++ encodeNat t.2

public theorem readAt {α : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (hl : bitDecode xs = some l) (j : Fin l.length) :
    bitDecode (α := α) (frameAt (encodeNat j) xs) = some (l.get j) := by
  simpa using frameAt_decode hl (j := encodeNat j) (by simp)

public theorem allTasks_iff {r jobs : Bits} {ns : List ℕ} {i : JobShopSchedulingInstance}
    (hr : bitDecode r = some ns) (hj : bitDecode jobs = some i.2.1) (hc : Covers ns i)
    (P : Bits → Bits → Bool) (c : Bits) :
    allTasks P c r jobs = true ↔ ∀ t : Task i, P c (key (i := i) t) = true := by
  rw [allTasks, allIx_iff hr hj (mem_below hc hc.2.1), Sigma.forall]
  refine forall_congr' fun j => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [allIx_iff hr (readAt hj j) (mem_below hc (hc.2.2 _ (List.get_mem _ _)).2)]
  simp only [firstFrame_delimit, afterFrame_delimit, key]

public theorem polyAllIx {P : Bits → Bits → Bool}
    (hp : ∀ {c j : Bits → Bits}, IsPolyTime c → IsPolyTime j → IsPolyTime fun s => P (c s) (j s))
    {c r xs : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) (hx : IsPolyTime xs) :
    IsPolyTime fun s => allIx P (c s) (r s) (xs s) := by
  have hn : IsPolyTime fun b => encodeNat (decodeNat b) := by
    simp_rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  unfold allIx
  apply polyAllF _ (polyPack hx hc) hr
  exact combine Bool.or (polyNotB (polyFrameLt polyAfterFrame (polyFirstFrame.comp polyFirstFrame)))
    (hp (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp hn))

public theorem polyAllTasks {P : Bits → Bits → Bool}
    (hp : ∀ {c t : Bits → Bits}, IsPolyTime c → IsPolyTime t → IsPolyTime fun s => P (c s) (t s))
    {c r jobs : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) (hj : IsPolyTime jobs) :
    IsPolyTime fun s => allTasks P (c s) (r s) (jobs s) := by
  unfold allTasks
  apply polyAllIx _ (polyPack hr (polyPack hj hc)) hr hj
  intro z j hz hi
  apply polyAllIx _ (polyPack hi ((hz.comp polyAfterFrame).comp polyAfterFrame))
    (hz.comp polyFirstFrame) (polyFrameAt hi ((hz.comp polyAfterFrame).comp polyFirstFrame))
  intro y k hy hk
  exact hp (hy.comp polyAfterFrame) (polyPack (hy.comp polyFirstFrame) hk)

public theorem polyCovers {r jobs : Bits → Bits} (hr : IsPolyTime r) (hj : IsPolyTime jobs) :
    IsPolyTime fun s => covers (r s) (jobs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hcnt : IsPolyTime fun s => frameCountEq (afterFrame s) (firstFrame s) :=
    polyFrameCountEq hA hF
  have hpred : IsPolyTime fun s => decide (decodeNat (afterFrame s) + 1 =
      decodeNat (firstFrame s)) := polyAddEq hA (polyConst (encodeNat 1)) hF
  unfold covers
  refine combine Bool.and (combine Bool.and (polyAllF ?_ hr hr) (polyAnyF hcnt hj hr))
    (polyAllF ?_ hr hj)
  · exact combine Bool.or (polyNatEq hA (polyConst [])) (polyAnyF hpred hA hF)
  · exact combine Bool.and (polyFrameLt (polyConst []) hA) (polyAnyF hcnt hA hF)

/-! ### The local constraints and the raw verifier -/

private def cell (xs p : Bits) : Bits :=
  frameAt (afterFrame p) (frameAt (firstFrame p) xs)

private def values (xs p : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame (cell xs p)), decodeNat (afterFrame (cell xs p)))

private def times (i : JobShopSchedulingInstance) (w : Bits) (t : Task i) : ℕ × ℕ :=
  values w (key (i := i) t)

private def pairCheck (jobs d w p q : Bits) : Bool :=
  let a := values jobs p
  let b := values jobs q
  let s := values w p
  let t := values w q
  decide (0 < a.2) && !decide (3 < a.2) && decide (a.1 = b.1) &&
    decide (s.1 + a.1 = s.2) && !decide (decodeNat d < s.2) &&
    (!decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
      !decide (decodeNat (afterFrame p) + 1 = decodeNat (afterFrame q)) ||
      (!decide (a.2 = b.2) && !decide (t.1 < s.2))) &&
    (!decide (a.2 = b.2) ||
      ((!decide (s.1 = t.1) || (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))) &&
        (!decide (s.1 < t.1) || !decide (t.1 < s.2))))

private def PairOK (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) (t u : Task i) : Prop :=
  0 < taskProcessor i t ∧ taskProcessor i t ≤ 3 ∧ taskLength i t = taskLength i u ∧
    (v t).1 + taskLength i t = (v t).2 ∧ (v t).2 ≤ i.2.2 ∧
    (t.1.val = u.1.val → t.2.val + 1 = u.2.val →
      taskProcessor i t ≠ taskProcessor i u ∧ (v t).2 ≤ (v u).1) ∧
    (taskProcessor i t = taskProcessor i u →
      ((v t).1 = (v u).1 → t = u) ∧ ((v t).1 < (v u).1 → (v t).2 ≤ (v u).1))

private theorem values_eq {xs : Bits} {rows : List (List (ℕ × ℕ))}
    (h : bitDecode xs = some rows) (j : Fin rows.length) (k : Fin (rows.get j).length) :
    values xs (delimit (encodeNat j) ++ encodeNat k) = (rows.get j).get k := by
  obtain ⟨ha, hb⟩ := decode_pair_fields (readAt (readAt h j) k)
  simp only [values, cell, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb]

private theorem same_task {i : JobShopSchedulingInstance} (t u : Task i) :
    t.1.val = u.1.val ∧ t.2.val = u.2.val ↔ t = u := by
  constructor
  · obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    rintro ⟨hj, hk⟩
    obtain rfl : j = j' := Fin.ext hj
    obtain rfl : k = k' := Fin.ext hk
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem pairCheck_iff {jobs d : Bits} {i : JobShopSchedulingInstance}
    (hj : bitDecode jobs = some i.2.1) (hd : bitDecode d = some i.2.2) (w : Bits) (t u : Task i) :
    pairCheck jobs d w (key (i := i) t) (key (i := i) u) = true ↔ PairOK i (times i w) t u := by
  simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, or_assoc]
  simp only [← imp_iff_not_or]
  simp only [PairOK, times, key, values_eq hj, decodeNat_eq_of_decode hd, firstFrame_delimit,
    afterFrame_delimit, decode_encodeNat, not_lt, ne_eq, and_assoc, taskProcessor, taskLength,
    same_task (i := i) t u]

-- Context for the outer loop: indices, jobs, deadline, table. The inner one adds the first key.
private def compareTask (z q : Bits) : Bool :=
  let c := afterFrame (afterFrame z)
  pairCheck (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c)) (firstFrame z) q

private def checkTask (z p : Bits) : Bool :=
  allTasks compareTask (delimit p ++ z) (firstFrame z) (firstFrame (afterFrame z))

private def check (x r w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  decide (decodeNat (firstFrame x) = 3) && decide (0 < decodeNat d) && covers r jobs &&
    allTasks checkTask (delimit r ++ (delimit jobs ++ (delimit d ++ w))) r jobs

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) z.1).isSome &&
    (bitDecode (α := List ℕ) (firstFrame z.2)).isSome && check z.1 (firstFrame z.2) (afterFrame z.2)

private theorem check_iff {x r : Bits} {i : JobShopSchedulingInstance} {ns : List ℕ}
    (hx : bitDecode x = some i) (hr : bitDecode r = some ns) (w : Bits) :
    check x r w = true ↔ i.1 = 3 ∧ 0 < i.2.2 ∧ Covers ns i ∧ ∀ t u, PairOK i (times i w) t u := by
  obtain ⟨hm, hy⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hy
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, decodeNat_eq_of_decode hm,
    decodeNat_eq_of_decode hd, covers_iff (i := i) hr hj, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hc => ?_
  rw [allTasks_iff hr hj hc]
  refine forall_congr' fun t => ?_
  simp only [checkTask, firstFrame_delimit, afterFrame_delimit]
  rw [allTasks_iff hr hj hc]
  refine forall_congr' fun u => ?_
  simp only [compareTask, firstFrame_delimit, afterFrame_delimit]
  exact pairCheck_iff hj hd w t u

/-! ### Polynomial time -/

private theorem polyPairCheck {jobs d w p q : Bits → Bits} (hj : IsPolyTime jobs)
    (hd : IsPolyTime d) (hw : IsPolyTime w) (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => pairCheck (jobs s) (d s) (w s) (p s) (q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) hj)
  have hb := polyFrameAt (hq.comp hA) (polyFrameAt (hq.comp hF) hj)
  have hs := polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) hw)
  have ht := polyFrameAt (hq.comp hA) (polyFrameAt (hq.comp hF) hw)
  have hjEq := polyNatEq (hp.comp hF) (hq.comp hF)
  have hkEq := polyNatEq (hp.comp hA) (hq.comp hA)
  have hnext := polyAddEq (hp.comp hA) (polyConst (encodeNat 1)) (hq.comp hA)
  have hmach := polyNatEq (ha.comp hA) (hb.comp hA)
  have hbefore := polyNotB (polyNatLt (ht.comp hF) (hs.comp hA))
  have hseq := combine Bool.or (combine Bool.or (polyNotB hjEq) (polyNotB hnext))
    (combine Bool.and (polyNotB hmach) hbefore)
  have hslot := combine Bool.or (polyNotB hmach) (combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq (hs.comp hF) (ht.comp hF))) (combine Bool.and hjEq hkEq))
    (combine Bool.or (polyNotB (polyNatLt (hs.comp hF) (ht.comp hF))) hbefore))
  have hproc := combine Bool.and (polyNatLt (polyConst []) (ha.comp hA))
    (polyNotB (polyNatLt (polyConst (encodeNat 3)) (ha.comp hA)))
  have htask := combine Bool.and (combine Bool.and (combine Bool.and hproc
    (polyNatEq (ha.comp hF) (hb.comp hF))) (polyAddEq (hs.comp hF) (ha.comp hF) (hs.comp hA)))
    (polyNotB (polyNatLt hd (hs.comp hA)))
  exact combine Bool.and (combine Bool.and htask hseq) hslot

private theorem polyCheck {x r w : Bits → Bits} (hx : IsPolyTime x) (hr : IsPolyTime r)
    (hw : IsPolyTime w) : IsPolyTime fun s => check (x s) (r s) (w s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := (hx.comp hA).comp hF
  have hd := (hx.comp hA).comp hA
  have hhead := combine Bool.and (polyNatEq (hx.comp hF) (polyConst (encodeNat 3)))
    (polyNatLt (polyConst []) hd)
  refine combine Bool.and (combine Bool.and hhead (polyCovers hr hj))
    (polyAllTasks (P := checkTask) ?_ (polyPack hr (polyPack hj (polyPack hd hw))) hr hj)
  intro z p hz hp
  refine polyAllTasks (P := compareTask) ?_ (polyPack hp hz) (hz.comp hF) ((hz.comp hA).comp hF)
  intro y q hy hq
  have hc := (hy.comp hA).comp hA
  exact polyPairCheck (hc.comp hF) ((hc.comp hA).comp hF) ((hc.comp hA).comp hA) (hy.comp hF) hq

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hr := hw.comp polyFirstFrame
  have hnat := polyDecodable_nat
  have hjobs := polyDecodable_list (polyDecodable_list (polyDecodable_prod hnat hnat))
  have hi : PolyDecodable JobShopSchedulingInstance :=
    polyDecodable_prod hnat (polyDecodable_prod hjobs hnat)
  have hv := combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_list hnat _ hr))
    (polyCheck hx hr (hw.comp polyAfterFrame))
  refine polyFromRaw hv fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### Relating local checks to schedules -/

private theorem sound {i : JobShopSchedulingInstance} (hm : i.1 = 3) (hd : 0 < i.2.2)
    {ns : List ℕ} (hc : Covers ns i) {v : Task i → ℕ × ℕ} (hv : ∀ t u, PairOK i v t u) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  have hfinish (t : Task i) : (v t).1 + taskLength i t = (v t).2 := (hv t t).2.2.2.1
  have hseq (t u : Task i) := (hv t u).2.2.2.2.2.1
  have hmach (t u : Task i) := (hv t u).2.2.2.2.2.2
  have hw : WellFormed i := by
    refine ⟨by omega, fun row h => List.length_pos_iff_ne_nil.mp (hc.2.2 row h).1, ?_, ?_, hd⟩
    · simp only [List.forall_mem_iff_get]
      intro j k
      have h := hv ⟨j, k⟩ ⟨j, k⟩
      rw [hm]
      exact ⟨h.1, h.2.1⟩
    · rw [List.forall_mem_iff_get]
      intro j
      rw [List.isChain_iff_getElem]
      intro k hk
      exact (hseq ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩ rfl rfl).1
  refine ⟨⟨hw, hm, ?_⟩, fun t => (v t).1, fun t u h => (hmach t u h).1, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_iff_get]
    by_cases h : Nonempty (Task i)
    · obtain ⟨t⟩ := h
      exact ⟨taskLength i t, fun j k => (hv ⟨j, k⟩ t).2.2.1⟩
    · exact ⟨0, fun j k => (h ⟨⟨j, k⟩⟩).elim⟩
  · intro t u he hl
    rw [hfinish]
    exact (hmach u t he.symm).2 hl
  · intro j k k' he
    rw [hfinish]
    exact (hseq ⟨j, k⟩ ⟨j, k'⟩ rfl he.symm).2
  · intro j k _
    rw [hfinish]
    exact (hv ⟨j, k⟩ ⟨j, k⟩).2.2.2.2.1

/-- Propagate the deadline backwards from the last task of each job. -/
private theorem finishesBy {i : JobShopSchedulingInstance} {σ : Task i → ℕ}
    (hseq : ∀ j (k k' : Fin (i.2.1.get j).length), k'.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2)
    (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
    σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2 := by
  by_cases h : k.val + 1 = (i.2.1.get j).length
  · exact hd j k h
  let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
  exact (hseq j k k' rfl).trans ((Nat.le_add_right _ _).trans (finishesBy hseq hd j k'))
termination_by (i.2.1.get j).length - k.val

private theorem complete {i : JobShopSchedulingInstance} (hw : RestrictedWellFormed i)
    (hf : JobShopSchedulingFeasible i) : ∃ v, ∀ t u, PairOK i v t u := by
  obtain ⟨⟨-, -, hp, hchain, -⟩, hm, l, hl⟩ := hw
  obtain ⟨σ, hinj, hsep, hseq, hd⟩ := hf
  simp only [List.forall_mem_iff_get] at hp hchain hl
  refine ⟨fun t => (σ t, σ t + taskLength i t), fun t u => ?_⟩
  refine ⟨(hp t.1 t.2).1, (hp t.1 t.2).2.trans_eq hm, (hl t.1 t.2).trans (hl u.1 u.2).symm,
    rfl, finishesBy hseq hd t.1 t.2, ?_, fun he => ⟨hinj t u he, hsep u t he.symm⟩⟩
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := u
  intro hj hk
  obtain rfl : j = j' := Fin.ext hj
  refine ⟨?_, hseq j k k' hk.symm⟩
  have he : k.val + 1 = k'.val := hk
  have hb : k.val + 1 < (i.2.1.get j).length := he.symm ▸ k'.isLt
  have h := List.isChain_iff_getElem.mp (hchain j) k.val hb
  simpa only [taskProcessor, List.get_eq_getElem, he] using h

/-! ### A short witness -/

private def table (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) : List (List (ℕ × ℕ)) :=
  List.ofFn fun j => List.ofFn fun k => v ⟨j, k⟩

private theorem times_table (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) :
    times i (bitEncode (table i v)) = v := by
  funext t
  obtain ⟨j, k⟩ := t
  let a : Fin (table i v).length := ⟨j.val, by simp [table]⟩
  let b : Fin ((table i v).get a).length := ⟨k.val, by simp [a, table]⟩
  exact (values_eq (bitDecode_bitEncode (table i v)) a b).trans (by simp [table, a, b])

private theorem input_bounds {x : Bits} {i : JobShopSchedulingInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ (∀ row ∈ i.2.1, row.length ≤ x.length) ∧
      i.2.2.size ≤ x.length + 1 := by
  obtain ⟨m, rows, d⟩ := i
  obtain ⟨mw, y, rfl, -, hy⟩ := decoded_pair_parts hx
  obtain ⟨jobs, dw, rfl, hj, hd⟩ := decoded_pair_parts hy
  have hlen := decoded_list_length_le hj
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hs := size_decodeNat_le dw
  rw [decodeNat_eq_of_decode hd] at hs
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, fun row h => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h)
  omega

private theorem range_covers {x : Bits} {i : JobShopSchedulingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) : Covers (List.range (x.length + 1)) i := by
  obtain ⟨hj, hrow, -⟩ := input_bounds hx
  simp only [Covers, List.mem_range]
  refine ⟨?_, by omega, fun row h => ⟨List.length_pos_iff_ne_nil.mpr (hw.2.1 _ h),
    Nat.lt_succ_of_le (hrow row h)⟩⟩
  rintro (_ | k) hk
  · exact Or.inl rfl
  · exact Or.inr ⟨k, by omega, rfl⟩

private theorem witness_length {x : Bits} {i : JobShopSchedulingInstance}
    (hx : bitDecode x = some i) {v : Task i → ℕ × ℕ} (hv : ∀ t u, PairOK i v t u) :
    (delimit (bitEncode (List.range (x.length + 1))) ++ bitEncode (table i v)).length ≤
      26 * (x.length + 1) ^ 3 := by
  obtain ⟨hj, hrows, hd⟩ := input_bounds hx
  let n := x.length + 1
  have hbits (t : Task i) : (bitEncode (v t)).length ≤ 3 * n + 1 := by
    obtain ⟨-, -, -, he, hle, -⟩ := hv t t
    have hs := (Nat.size_le_size (show (v t).1 ≤ i.2.2 by omega)).trans hd
    have hf := (Nat.size_le_size hle).trans hd
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have ht : (bitEncode (table i v)).length ≤ n * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) := by
    refine (length_encode_list_le _ (n * (2 * (3 * n + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [table, List.length_ofFn]; omega))
    rw [table, List.forall_mem_ofFn_iff]
    intro j
    have h := hrows _ (List.get_mem i.2.1 j)
    refine (length_encode_list_le _ (3 * n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
    rw [List.forall_mem_ofFn_iff]
    exact fun k => hbits ⟨j, k⟩
  have hr := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  rw [List.length_append, length_delimit]
  have hn : 1 ≤ n := Nat.succ_pos _
  have hn₂ := Nat.le_mul_of_pos_right n hn
  have hn₃ := Nat.le_mul_of_pos_right (n * n) hn
  change 2 * (bitEncode (List.range n)).length + 1 + _ ≤ 26 * n ^ 3
  nlinarith

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when all tasks have the same
length.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorEqualLengthJobShop_mem_NP :
    threeProcessorEqualLengthJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 26 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorEqualLengthJobShopDec, hx, verify]
  | some i =>
    simp only [threeProcessorEqualLengthJobShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨v, hv⟩ := complete hw hf
      let ns := List.range (x.length + 1)
      refine ⟨delimit (bitEncode ns) ++ bitEncode (table i v), ?_, ?_⟩
      · simpa using witness_length hx hv
      · simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          Option.isSome_some, Bool.true_and]
        rw [check_iff hx (bitDecode_bitEncode ns), times_table]
        exact ⟨hw.2.1, hw.1.2.2.2.2, range_covers hx hw.1, hv⟩
    · rintro ⟨w, -, h⟩
      cases hr : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [verify, hr] at h
      | some ns =>
        simp only [verify, hx, hr, Option.isSome_some, Bool.true_and] at h
        obtain ⟨hm, hd, hc, hv⟩ := (check_iff hx hr _).mp h
        exact sound hm hd hc hv

-- The key of a task, unfolded, for use outside this module.
@[nolint docBlame]
public theorem key_eq {i : JobShopSchedulingInstance} (t : Task i) :
    key t = delimit (encodeNat t.1) ++ encodeNat t.2 := by
  unfold key
  rfl

-- The covering condition, unfolded, for use outside this module.
@[nolint docBlame]
public theorem Covers_iff (ns : List ℕ) (i : JobShopSchedulingInstance) :
    Covers ns i ↔ (∀ n ∈ ns, n = 0 ∨ ∃ k ∈ ns, k + 1 = n) ∧ i.2.1.length ∈ ns ∧
      ∀ row ∈ i.2.1, 0 < row.length ∧ row.length ∈ ns := Iff.rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop
