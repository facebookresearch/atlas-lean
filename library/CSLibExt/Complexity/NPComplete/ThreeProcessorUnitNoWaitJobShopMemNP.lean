/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# NP membership for three-processor unit-time no-wait job-shop scheduling

A certificate has the same ragged shape as the jobs. At each task it gives the pair
(start time, processor). The verifier matches the processor against the input, checks
successive times and tests rows for pairwise disjointness. Because lengths are one,
these pairs are precisely the occupied slots. The verifier never enumerates times up
to the binary deadline. For an input of length `n`, the proof bounds the certificate
length by `n * (8 * n + 23)` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance taskProcessor taskLength)
open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := List (ℕ × ℕ)

private def Matches (d : ℕ) (t s : ℕ × ℕ) : Prop :=
  t.1 = 1 ∧ 0 < t.2 ∧ t.2 ≤ 3 ∧ t.2 = s.2 ∧ s.1 < d

private def Fits (d : ℕ) (job row : Row) : Prop :=
  job ≠ [] ∧ (job.IsChain fun a b => a.2 ≠ b.2) ∧
    (row.IsChain fun a b => b.1 = a.1 + 1) ∧ List.Forall₂ (Matches d) job row

private def Valid (i : JobShopSchedulingInstance) (c : List Row) : Prop :=
  i.1 = 3 ∧ 0 < i.2.2 ∧ List.Forall₂ (Fits i.2.2) i.2.1 c ∧ c.Pairwise List.Disjoint

private theorem increasing {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ a b : Fin n, b.val = a.val + 1 → f b = f a + 1) : StrictMono f := by
  cases n with
  | zero => intro a; exact Fin.elim0 a
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    rw [h a.castSucc a.succ rfl]
    exact Nat.lt_succ_self _

private theorem sound {i : JobShopSchedulingInstance} {c : List Row} (hv : Valid i c) :
    WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopFeasible i := by
  obtain ⟨hm, hd, pairs, sep⟩ := hv
  let idx (j : Fin i.2.1.length) := j.cast pairs.length_eq
  have fit (j : Fin i.2.1.length) : Fits i.2.2 (i.2.1.get j) (c.get (idx j)) :=
    pairs.get j.isLt (idx j).isLt
  let pos (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :=
    k.cast (fit j).2.2.2.length_eq
  let slot (t : JobShopScheduling.Task i) := (c.get (idx t.1)).get (pos t.1 t.2)
  have matchSlot (t : JobShopScheduling.Task i) :
      Matches i.2.2 ((i.2.1.get t.1).get t.2) (slot t) :=
    (fit t.1).2.2.2.get t.2.isLt (pos t.1 t.2).isLt
  have unit : ∀ job ∈ i.2.1, ∀ t ∈ job, t.1 = 1 := by
    intro job hj t ht
    obtain ⟨j, rfl⟩ := List.get_of_mem hj
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    exact (matchSlot ⟨j, k⟩).1
  have wf : JobShopScheduling.WellFormed i := by
    refine ⟨by omega, List.forall_mem_iff_get.mpr (fun j => (fit j).1), ?_,
      List.forall_mem_iff_get.mpr (fun j => (fit j).2.1), hd⟩
    intro job hj t ht
    obtain ⟨j, rfl⟩ := List.get_of_mem hj
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    rw [hm]
    exact ⟨(matchSlot ⟨j, k⟩).2.1, (matchSlot ⟨j, k⟩).2.2.1⟩
  let σ (t : JobShopScheduling.Task i) := (slot t).1
  have step (j) (k l : Fin (i.2.1.get j).length) (h : l.val = k.val + 1) :
      σ ⟨j, l⟩ = σ ⟨j, k⟩ + 1 := by
    have hl : k.val + 1 < (c.get (idx j)).length := by rw [← h]; exact (pos j l).isLt
    have he := List.isChain_iff_getElem.mp (fit j).2.2.1 k.val hl
    obtain ⟨l, hl'⟩ := l
    change l = k.val + 1 at h
    subst l
    exact he
  have ordered (j j' : Fin i.2.1.length) (k : Fin (i.2.1.get j).length)
      (k' : Fin (i.2.1.get j').length) (h : j < j') : slot ⟨j, k⟩ ≠ slot ⟨j', k'⟩ := by
    have dis := List.pairwise_iff_get.mp sep (idx j) (idx j') h
    exact List.disjoint_iff_ne.mp dis _ (List.get_mem _ (pos j k)) _ (List.get_mem _ (pos j' k'))
  refine ⟨⟨⟨wf, hm, 1, unit⟩, unit⟩, σ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
    have he : slot ⟨j, k⟩ = slot ⟨j', k'⟩ := Prod.ext ht
      ((matchSlot ⟨j, k⟩).2.2.2.1.symm.trans (hp.trans (matchSlot ⟨j', k'⟩).2.2.2.1))
    rcases lt_trichotomy j j' with h | rfl | h
    · exact (ordered j j' k k' h he).elim
    · have eq := (increasing (f := fun l => σ ⟨j, l⟩) (step j)).injective ht
      rw [eq]
    · exact (ordered j' j k' k h he.symm).elim
  · intro t t' _ ht
    rw [show taskLength i t' = 1 from (matchSlot t').1]
    exact ht
  · intro j k k' h
    rw [show taskLength i ⟨j, k⟩ = 1 from (matchSlot ⟨j, k⟩).1]
    exact step j k k' h
  · intro j k _
    rw [show taskLength i ⟨j, k⟩ = 1 from (matchSlot ⟨j, k⟩).1]
    exact (matchSlot ⟨j, k⟩).2.2.2.2

private theorem complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    (hf : ThreeProcessorUnitNoWaitJobShopFeasible i) : ∃ c, Valid i c := by
  obtain ⟨⟨⟨_, nonempty, proc, chain, hd⟩, hm, _⟩, unit⟩ := hw
  obtain ⟨σ, inj, _, next, last⟩ := hf
  have one (t : JobShopScheduling.Task i) : taskLength i t = 1 :=
    unit _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  simp only [one] at next last
  let row (j : Fin i.2.1.length) := List.ofFn fun k : Fin (i.2.1.get j).length =>
    (σ ⟨j, k⟩, taskProcessor i ⟨j, k⟩)
  refine ⟨List.ofFn row, hm, hd, ?_, ?_⟩
  · refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm, ?_⟩
    intro a ha ha'
    rw [List.get_ofFn]
    let j : Fin i.2.1.length := ⟨a, ha⟩
    change Fits _ (i.2.1.get j) (row j)
    refine ⟨nonempty _ (List.get_mem _ j), chain _ (List.get_mem _ j),
      List.isChain_ofFn.mpr (fun k hk => next j _ _ rfl), ?_⟩
    refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm, ?_⟩
    intro b hb hb'
    let k : Fin (i.2.1.get j).length := ⟨b, hb⟩
    let l : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
    have hle : k ≤ l := Fin.mk_le_mk.mpr (by omega)
    have hlt := (increasing (f := fun p => σ ⟨j, p⟩) (next j)).monotone hle
    have hend := last j l (by change (i.2.1.get j).length - 1 + 1 = _; omega)
    have hp := proc _ (List.get_mem _ j) _ (List.get_mem _ k)
    rw [hm] at hp
    unfold row
    rw [List.get_ofFn]
    exact ⟨one ⟨j, k⟩, hp.1, hp.2, rfl, lt_of_le_of_lt hlt hend⟩
  · apply List.pairwise_ofFn.mpr
    intro j j' hj
    apply List.disjoint_iff_ne.mpr
    intro a ha b hb he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hb
    have eq := inj ⟨j, k⟩ ⟨j', k'⟩ (Prod.mk.inj he).2 (Prod.mk.inj he).1
    exact hj.ne (congrArg Sigma.fst eq)

/-! ### Checking each head against the remaining frames

The state consists of an accumulated verdict followed by the unconsumed frames. An
adjacency test inspects the next frame only; a disjointness test scans the whole tail.
-/

private abbrev Word := List Bool

private def advance (p : Word → Word → Bool) (s : Word) : Word :=
  let x := s.tail
  (s.headD false && (x.isEmpty || p (firstFrame x) (afterFrame x))) :: afterFrame x

private def passes (p : Word → Word → Bool) (x : Word) : Bool :=
  let s := true :: x
  ((advance p)^[(bitEncode s).length + 1] s).headD false

private theorem polyPasses {p : Word → Word → Bool}
    (hp : IsPolyTime fun x => p (firstFrame x) (afterFrame x))
    {g : Word → Word} (hg : IsPolyTime g) : IsPolyTime fun x => passes p (g x) := by
  have hid : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hv := combine Bool.and (polyHead hid)
    (combine Bool.or (polyTail.comp polyIsEmpty) (polyTail.comp hp))
  have hstep : IsPolyTime (advance p) :=
    polyAppend (hv.comp isPolyTime_singleton) (polyTail.comp polyAfterFrame)
  have hit := hstep.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s.tail
    simp only [advance, List.length_cons, List.length_tail] at *
    omega
  exact polyHead ((polyAppend (polyConst [true]) hg).comp hit)

private theorem splitList {α : Type} [BitstringEncoding α] {x : Word} {xs : List α}
    (hx : bitDecode x = some xs) (hne : x ≠ []) :
    ∃ a as, xs = a :: as ∧ bitDecode (firstFrame x) = some a ∧
      bitDecode (afterFrame x) = some as := by
  cases h : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hne h] at hx; contradiction
  | some pr =>
    obtain ⟨q, r⟩ := pr
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, decode_list_delimit] at hx
    obtain ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨a, as, rfl, by simpa [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h] using ha,
      by simpa [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h] using has⟩

private theorem empty_iff {α : Type} [BitstringEncoding α] {x : Word} {xs : List α}
    (hx : bitDecode x = some xs) : x = [] ↔ xs = [] := by
  constructor
  · rintro rfl
    exact (Option.some.inj hx).symm
  · intro h
    by_contra hn
    obtain ⟨_, _, he, _⟩ := splitList hx hn
    simp [h] at he

private theorem passes_iff {α : Type} [BitstringEncoding α] {x : Word} {xs : List α}
    {p : Word → Word → Bool} {Q : List α → Prop} (hx : bitDecode x = some xs)
    (hn : Q []) (hc : ∀ {a as b bs}, bitDecode b = some a → bitDecode bs = some as →
      (Q (a :: as) ↔ p b bs = true ∧ Q as)) : passes p x = true ↔ Q xs := by
  have run (ys : List α) (y : Word) (hy : bitDecode y = some ys) (v : Bool) (n : ℕ)
      (fuel : ys.length ≤ n) :
      ((advance p)^[n] (v :: y)).headD false = true ↔ v = true ∧ Q ys := by
    induction ys generalizing n y v with
    | nil =>
      have := (empty_iff hy).mpr rfl
      subst y
      have fix : advance p [v] = [v] := by simp [advance]
      rw [Function.iterate_fixed fix]
      simp [hn]
    | cons a as ih =>
      obtain ⟨_, _, he, hb, hbs⟩ := splitList hy (by simp [empty_iff hy])
      cases he
      cases n with
      | zero => simp at fuel
      | succ n =>
        rw [Function.iterate_succ_apply, advance, List.tail_cons, List.headD_cons,
          ih _ hbs _ n (by simpa using fuel), hc hb hbs]
        simp [List.isEmpty_iff, empty_iff hy, and_assoc]
  have hlen := decoded_list_length_le hx
  simpa only [passes, true_and] using run xs x hx true ((bitEncode (true :: x)).length + 1)
    (by rw [length_bitEncode_bits, List.length_cons]; omega)

private def adjacent (p : Word → Word → Bool) (x : Word) : Bool :=
  passes (fun b bs => bs.isEmpty || p b (firstFrame bs)) x

private theorem adjacent_iff {x : Word} {xs : Row} {p : Word → Word → Bool}
    {R : ℕ × ℕ → ℕ × ℕ → Prop} (hx : bitDecode x = some xs)
    (hp : ∀ {a b u v}, bitDecode u = some a → bitDecode v = some b → (p u v = true ↔ R a b)) :
    adjacent p x = true ↔ xs.IsChain R := by
  refine passes_iff (Q := List.IsChain R) hx (by simp) ?_
  intro a as u us hu hus
  cases as with
  | nil => simp [(empty_iff hus).mpr rfl]
  | cons b bs =>
    obtain ⟨_, _, he, hb, _⟩ := splitList hus (by simp [empty_iff hus])
    cases he
    simp only [List.isChain_cons_cons, Bool.or_eq_true, List.isEmpty_iff, empty_iff hus,
      List.cons_ne_nil, false_or, hp hu hb]

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Word} {xs : List α}
    {p : Word → Word → Bool} {R : α → Prop} (hx : bitDecode x = some xs)
    (hp : ∀ {a b}, bitDecode b = some a → (p c b = true ↔ R a)) :
    allF p c x = true ↔ ∀ a ∈ xs, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hx (fun _ _ h =>
    Bool.eq_iff_iff.mpr (by simpa using hp h))]
  simp

private theorem aligned_iff {α : Type} [BitstringEncoding α] {x y c : Word} {xs ys : List α}
    {p : Word → Word → Word → Bool} {R : α → α → Prop} (hx : bitDecode x = some xs)
    (hy : bitDecode y = some ys) (hp : ∀ {a b u v}, bitDecode u = some a →
      bitDecode v = some b → (p c u v = true ↔ R a b)) :
    all2 p c x y = true ↔ List.Forall₂ R xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun _ _ _ _ ha hb =>
    Bool.eq_iff_iff.mpr (by simpa using hp ha hb)), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

/-! ### The bit-string verifier -/

private def different (a b : Word) : Bool :=
  !(decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)))

private def apart (row other : Word) : Bool :=
  allF (fun r y => allF different y r) row other

private def changes (a b : Word) : Bool :=
  !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def follows (a b : Word) : Bool :=
  decide (decodeNat (firstFrame b) = decodeNat (incBits (normalizeNat (firstFrame a))))

private def matchTask (d t s : Word) : Bool :=
  decide (decodeNat (firstFrame t) = decodeNat (encodeNat 1)) &&
    decide (decodeNat [] < decodeNat (afterFrame t)) &&
    !decide (decodeNat (encodeNat 3) < decodeNat (afterFrame t)) &&
    decide (decodeNat (afterFrame t) = decodeNat (afterFrame s)) &&
    decide (decodeNat (firstFrame s) < decodeNat d)

private def fitRow (d job row : Word) : Bool :=
  !job.isEmpty && adjacent changes job && adjacent follows row && all2 matchTask d job row

private def check (x w : Word) : Bool :=
  let jobs := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 3)) &&
    decide (decodeNat [] < decodeNat d) && all2 fitRow d jobs w && passes (allF apart) w

private def verify (q : Word × Word) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && check q.1 q.2

private theorem fields {u : Word} {a : ℕ × ℕ} (h : bitDecode u = some a) :
    decodeNat (firstFrame u) = a.1 ∧ decodeNat (afterFrame u) = a.2 := by
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  exact ⟨Option.some.inj hx, Option.some.inj hy⟩

private theorem apart_iff {u v : Word} {a b : Row}
    (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    apart u v = true ↔ a.Disjoint b := by
  rw [List.disjoint_iff_ne]
  rw [apart, all_iff (R := fun y => ∀ x ∈ a, x ≠ y) hv]
  · exact ⟨fun h x hx y hy => h y hy x hx, fun h y hy x hx => h x hx y hy⟩
  intro y q hq
  refine all_iff hu ?_
  intro x p hp
  simp only [different, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq,
    decide_eq_false_iff_not, (fields hp).1, (fields hp).2, (fields hq).1, (fields hq).2]
  exact ⟨fun h he => h (congrArg Prod.fst he.symm) (congrArg Prod.snd he.symm),
    fun h h₁ h₂ => h (Prod.ext h₁.symm h₂.symm)⟩

private theorem fitRow_iff {d u v : Word} {a b : Row}
    (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    fitRow d u v = true ↔ Fits (decodeNat d) a b := by
  simp only [fitRow, Fits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ne_eq, empty_iff hu, and_assoc]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · refine adjacent_iff hu ?_
    intro x y p q hp hq
    simp [changes, (fields hp).2, (fields hq).2]
  · refine adjacent_iff hv ?_
    intro x y p q hp hq
    simp [follows, normalizeNat_eq_encode_decode, incBits_encodeNat,
      decode_encodeNat, (fields hp).1, (fields hq).1]
  · refine aligned_iff hu hv ?_
    intro x y p q hp hq
    simp [matchTask, Matches, decode_encodeNat, (fields hp).1, (fields hp).2,
      (fields hq).1, (fields hq).2, show decodeNat [] = 0 from rfl, and_assoc]

private theorem verify_iff {x w : Word} {i : JobShopSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Valid i c := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hr
  have em : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have ed : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hd
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Valid, Bool.and_eq_true,
    decide_eq_true_eq, em, ed, decode_encodeNat, show decodeNat [] = 0 from rfl, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine aligned_iff hj hw ?_
    intro a b u v hu hv
    rw [fitRow_iff hu hv, ed]
  · refine passes_iff (Q := List.Pairwise List.Disjoint) hw (by simp) ?_
    intro a as u us hu hus
    rw [List.pairwise_cons, all_iff hus (R := a.Disjoint) (fun h => apart_iff hu h)]

/-! ### Polynomial running time -/

private theorem polyInc : IsPolyTime incBits := by
  let step (carry b : Bool) : Bool × Word := (carry && b, [xor carry b])
  let finish (carry : Bool) : Word := if carry then [true] else []
  have copy (x : Word) : scan step finish false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  have eq : scan step finish true = incBits := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [scan, step, copy, incBits, ih]
  rw [← eq]
  exact polyScan _ _ _

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have t := r.comp f
  have s := r.comp r
  have hdiff : IsPolyTime fun z => different (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.and (polyNatEq (f.comp f) t) (polyNatEq (f.comp r) s))
  have hapart : IsPolyTime fun z => apart (firstFrame z) (afterFrame z) :=
    polyAllF (P := fun a b => allF different b a) (polyAllF hdiff r f) f r
  have hchange : IsPolyTime fun z => adjacent changes (firstFrame (afterFrame z)) :=
    polyPasses (p := fun a b => b.isEmpty || changes a (firstFrame b))
      (combine Bool.or (r.comp polyIsEmpty) (polyNotB (polyNatEq (f.comp r) (t.comp r)))) t
  have hnext : IsPolyTime fun z => adjacent follows (afterFrame (afterFrame z)) :=
    polyPasses (p := fun a b => b.isEmpty || follows a (firstFrame b))
      (combine Bool.or (r.comp polyIsEmpty) (polyNatEq (t.comp f)
        (((f.comp f).comp NormalizeMachine.isPolyTime_normalizeNat).comp polyInc))) s
  have htask : IsPolyTime fun z => matchTask (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    have hlen := polyNatEq (t.comp f) (polyConst (encodeNat 1))
    have hpos := polyNatLt (polyConst []) (t.comp r)
    have hbound := polyNotB (polyNatLt (polyConst (encodeNat 3)) (t.comp r))
    have heq := polyNatEq (t.comp r) (s.comp r)
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hlen hpos)
      hbound) heq) (polyNatLt (s.comp f) f)
  have hfit : IsPolyTime fun z => fitRow (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (t.comp polyIsEmpty))
      hchange) hnext) (polyAll2 htask f t s)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp unframe
  have w := r.comp unframe
  have d := x.comp s
  have hm := polyNatEq (x.comp f) (polyConst (encodeNat 3))
  have hd := polyNatLt (polyConst []) d
  have hc := combine Bool.and (combine Bool.and (combine Bool.and hm hd)
    (polyAll2 hfit d (x.comp t) w)) (polyPasses (p := allF apart) (polyAllF hapart f r) w)
  have rows : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (rows _ w)) hc) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Certificate size

Count a row against its matching job and sum over the jobs. This charges each slot
once even for unequal job lengths; a binary deadline contributes only its bit size.
-/

private theorem row_size {d : ℕ} {job row : Row} (h : List.Forall₂ (Matches d) job row) :
    (bitEncode row).length ≤ job.length * (4 * d.size + 7) := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons t s ts ss ht _ ih =>
    obtain ⟨_, _, hp, he, hd⟩ := ht
    have hs := Nat.size_le_size hd.le
    have hp' : s.2.size ≤ 2 := Nat.size_le_size (he ▸ hp : s.2 ≤ 3)
    change (delimit (bitEncode s) ++ bitEncode ss).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul ts.length]
    omega

private theorem rows_size {d : ℕ} {jobs c : List Row} (h : List.Forall₂ (Fits d) jobs c) :
    (bitEncode c).length ≤ (jobs.map List.length).sum * (8 * d.size + 14) + jobs.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons job row jobs c hfit _ ih =>
    have hrow := row_size hfit.2.2.2
    change (delimit (bitEncode row) ++ bitEncode c).length ≤ _
    have he : job.length * (8 * d.size + 14) = job.length * (4 * d.size + 7) * 2 := by ring
    rw [List.length_append, length_delimit, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, he]
    omega

private theorem short {x : Word} {i : JobShopSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (hv : Valid i c) :
    (bitEncode c).length ≤ x.length * (8 * x.length + 23) := by
  obtain ⟨_, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hr
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hcount := decoded_list_length_le hj
  have hs := length_normalizeNat_le (afterFrame (afterFrame x))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    show decodeNat (afterFrame (afterFrame x)) = i.2.2 from Option.some.inj hd] at hs
  have h₁ := length_afterFrame_le x
  have h₂ := length_frames (afterFrame x)
  refine (rows_size hv.2.2.1).trans ?_
  rw [show 8 * x.length + 23 = (8 * x.length + 22) + 1 by omega,
    Nat.mul_add x.length _ 1, Nat.mul_one]
  have hjx : (firstFrame (afterFrame x)).length ≤ x.length := by omega
  exact Nat.add_le_add (Nat.mul_le_mul (hsum.trans hjx) (by omega)) (hcount.trans hjx)

/-- **THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorUnitNoWaitJobShop_mem_NP :
    threeProcessorUnitNoWaitJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 8 * Polynomial.X + Polynomial.C 23), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorUnitNoWaitJobShopDec, hx, verify]
  | some i =>
    simp only [threeProcessorUnitNoWaitJobShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hc,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop
