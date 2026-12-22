/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Perm.Subperm

/-!
# Borda manipulation with two manipulators

`bordaManipulation_mem_NP` uses two rankings as a certificate when the electorate
is nonempty. The verifier counts points in unary by scanning each ranking.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda (score points)

private abbrev Bits := List Bool
private abbrev Update := Bits → Bits → Bits → Bits

private def run (u : Update) (c x a : Bits) : Bits :=
  ((undelimitBlocks x).getD []).foldl (fun z b => u c b z) a

private def state (c x a : Bits) := delimit c ++ (delimit x ++ a)

private def step (u : Update) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  state c (afterFrame x) (if x.isEmpty then a else u c (firstFrame x) a)

private theorem iterStep (u : Update) (c : Bits) (k : ℕ) (bs : List Bits) (a : Bits)
    (h : bs.length ≤ k) :
    (step u)^[k] (state c (bs.map delimit).flatten a) =
      state c [] (bs.foldl (fun z b => u c b z) a) := by
  induction k generalizing bs a with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have he : step u (state c [] a) = state c [] a := by simp [step, state]
      exact (congrArg ((step u)^[k]) he).trans (ih [] a (by simp))
    | cons b bs =>
      have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> rfl
      simp only [List.map_cons, List.flatten_cons, List.foldl_cons]
      unfold step state
      simp only [firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte]
      exact ih bs _ (by simpa using h)

private def Fast (u : Update) :=
  ∀ {c b a : Bits → Bits}, IsPolyTime c → IsPolyTime b → IsPolyTime a →
    IsPolyTime fun s => u (c s) (b s) (a s)

private theorem polyRun {u : Update} (hu : Fast u)
    (hl : ∀ c b a, (u c b a).length ≤ a.length + b.length + 1)
    {c x a : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) (ha : IsPolyTime a) :
    IsPolyTime fun s => run u (c s) (x s) (a s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hi := ht.comp hf
  have hz := ht.comp ht
  have hs : IsPolyTime (step u) :=
    polyPack hf (polyPack (hi.comp ht)
      (polyIte (hi.comp polyIsEmpty) hz (hu hf (hi.comp hf) hz)))
  have it := IsPolyTime.iterate hs 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have h₁ := length_frames (afterFrame s)
    have h₂ := length_frames (firstFrame (afterFrame s))
    have h₃ := hl (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
      (afterFrame (afterFrame s))
    simp only [step, state, List.length_append, length_delimit]
    split <;> omega
  have h := polyIte (hx.comp polyUndelimitBlocksIsSome)
    (((polyPack hc (polyPack hx ha)).comp it).comp hz) ha
  convert h using 2 with s
  simp only [Function.comp_apply, run]
  cases e : undelimitBlocks (x s) with
  | none => simp
  | some bs =>
    have hk := blocks_length_le e
    have he := blocks_decode_sound e
    have hi' := iterStep u (c s) ((bitEncode (state (c s) (x s) (a s))).length + 1)
      bs (a s) (by
        rw [length_bitEncode_bits]
        simp only [state, List.length_append, length_delimit]
        omega)
    rw [← he] at hi'
    simp only [state] at hi'
    simp [hi']

private theorem decodedRun {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (u : Update) (c a : Bits) (f : Bits → α → Bits)
    (hf : ∀ b y, bitDecode b = some y → ∀ z, u c b z = f z y) :
    run u c x a = xs.foldl f a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  simp only [run, hb, Option.getD_some]
  have hr := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm hb hx
  induction hr generalizing a with
  | nil => rfl
  | cons h _ ih => simp [hf _ _ h, ih]

private theorem natEq {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

private def tally : Update := fun c b a =>
  if decodeNat b = decodeNat c then false :: a else a

private theorem fastTally : Fast tally := by
  intro c b a hc hb ha
  simpa only [decide_eq_true_eq, List.cons_append, List.nil_append, tally] using
    polyIte (polyNatEq hb hc) (polyAppend (polyConst [false]) ha) ha

private theorem tallyCount (d : ℕ) (xs : List ℕ) (a : Bits) :
    (xs.foldl (fun z y => if y = d then false :: z else z) a).length =
      a.length + xs.count d := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases h : y = d <;> simp [h]
    omega

private def once (v b : Bits) : Bool :=
  let z := run tally b v []
  !z.isEmpty && z.tail.isEmpty

private theorem onceEq {v : Bits} {xs : List ℕ} (hv : bitDecode v = some xs)
    (b : Bits) : once v b = decide (xs.count (decodeNat b) = 1) := by
  have h := decodedRun hv tally b [] (fun z y => if y = decodeNat b then false :: z else z)
    fun p y hp z => by simp [tally, natEq hp]
  have he : ∀ z : Bits, (!z.isEmpty && z.tail.isEmpty) = decide (z.length = 1) := by
    rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> rfl
  simp [once, he, h, tallyCount]

private def voteOK (m v : Bits) : Bool :=
  frameCountEq m v && allF (fun n b => decide (decodeNat b < decodeNat n)) m v &&
    allF once v v

private theorem voteIff {v : Bits} {xs : List ℕ} (hv : bitDecode v = some xs) (m : Bits) :
    voteOK m v = true ↔ IsVote (decodeNat m) xs := by
  unfold voteOK
  rw [frameCountEq_decode hv, allF_decode (Q := fun y => decide (y < decodeNat m)) hv
    (fun b y hb => by rw [natEq hb]), allF_decode (Q := fun y => decide (xs.count y = 1))
      hv (fun b y hb => by rw [onceEq hv, natEq hb])]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ← List.nodup_iff_count_of_mem, IsVote]
  constructor
  · rintro ⟨⟨hl, hsub⟩, hd⟩
    exact (List.subperm_of_subset hd (fun y hy => List.mem_range.mpr (hsub y hy))).perm_of_length_le
      (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, fun y hy => List.mem_range.mp (hp.mem_iff.mp hy)⟩,
      hp.symm.nodup List.nodup_range⟩

private theorem polyVote {m v : Bits → Bits} (hm : IsPolyTime m) (hv : IsPolyTime v) :
    IsPolyTime fun s => voteOK (m s) (v s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hu := polyRun fastTally (by
    intro c b a
    unfold tally
    split
    · rw [List.length_cons]
      omega
    · omega) ht hf (polyConst [])
  have ho : IsPolyTime fun s => once (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (hu.comp polyIsEmpty)) ((hu.comp polyTail).comp polyIsEmpty)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hm hv)
    (polyAllF (P := fun n b => decide (decodeNat b < decodeNat n)) (polyNatLt ht hf) hm hv))
    (polyAllF ho hv hv)

-- For a ranking, the number of entries after the candidate is its Borda contribution.
private def reset : Update := fun c b a =>
  if decodeNat b = decodeNat c then [] else false :: a

private theorem fastReset : Fast reset := by
  intro c b a hc hb ha
  simpa only [decide_eq_true_eq, List.cons_append, List.nil_append, reset] using
    polyIte (polyNatEq hb hc) (polyConst []) (polyAppend (polyConst [false]) ha)

private theorem resetBound (c b a : Bits) :
    (reset c b a).length ≤ a.length + 1 := by
  unfold reset
  split <;> simp

private theorem runBound (c v : Bits) : (run reset c v []).length ≤ v.length := by
  have aux (bs : List Bits) (a : Bits) :
      (bs.foldl (fun z b => reset c b z) a).length ≤ a.length + bs.length := by
    induction bs generalizing a with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons, List.length_cons]
      have := ih (reset c b a)
      have := resetBound c b a
      omega
  unfold run
  cases h : undelimitBlocks v with
  | none => simp
  | some bs => simpa using (aux bs []).trans (by simpa using blocks_length_le h :
      ([] : Bits).length + bs.length ≤ v.length)

private def mark (d : ℕ) (z : Bits) (y : ℕ) : Bits := if y = d then [] else false :: z

private theorem markMiss {d : ℕ} {v : List ℕ} (h : d ∉ v) (n : ℕ) :
    v.foldl (mark d) (List.replicate n false) = List.replicate (n + v.length) false := by
  induction v generalizing n with
  | nil => simp
  | cons b v ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, show mark d (List.replicate n false) b =
      List.replicate (n + 1) false by simp [mark, Ne.symm h.1, List.replicate_succ],
      ih h.2, List.length_cons, show n + 1 + v.length = n + (v.length + 1) by omega]

private theorem markHit {d : ℕ} {v : List ℕ} (hd : d ∈ v) (hn : v.Nodup) (a : Bits) :
    v.foldl (mark d) a = List.replicate (v.length - 1 - v.idxOf d) false := by
  induction v generalizing a with
  | nil => simp at hd
  | cons b v ih =>
    obtain ⟨hb, hv⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons, List.length_cons]
    by_cases h : b = d
    · subst b
      simpa [mark] using markMiss hb 0
    · rw [ih ((List.mem_cons.mp hd).resolve_left (Ne.symm h)) hv, List.idxOf_cons]
      simp [h, Nat.sub_sub, Nat.add_comm]

private theorem pointEq {m d : ℕ} {v : List ℕ} (hv : IsVote m v) (hd : d < m) :
    points (bordaVector m) v d = m - 1 - v.idxOf d := by
  have hi := List.idxOf_lt_length_of_mem (hv.mem_iff.mpr (List.mem_range.mpr hd))
  rw [hv.length_eq] at hi
  unfold points bordaVector
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse, List.getElem_range,
    List.length_range]

private def addPoints : Update := fun c v a => run reset c v [] ++ a

private theorem fastAdd : Fast addPoints := by
  intro c v a hc hv ha
  exact polyAppend (polyRun fastReset (fun c b z => (resetBound c b z).trans (by omega))
    hc hv (polyConst [])) ha

private def total (c vs : Bits) := run addPoints c vs []

private theorem polyTotal {c vs : Bits → Bits} (hc : IsPolyTime c) (hv : IsPolyTime vs) :
    IsPolyTime fun s => total (c s) (vs s) := by
  exact polyRun fastAdd (fun c v a => by
    simp only [addPoints, List.length_append]
    have := runBound c v
    omega) hc hv (polyConst [])

private theorem unaryAdd (n m : ℕ) :
    List.replicate n false ++ List.replicate m false = List.replicate (n + m) false := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.succ_add, List.replicate_succ, ih]

private theorem totalEq {x b : Bits} {vs : List (List ℕ)} {m d : ℕ}
    (hx : bitDecode x = some vs) (hb : bitDecode b = some d)
    (hv : ∀ v ∈ vs, IsVote m v) (hd : d < m) :
    total b x = List.replicate (bordaScore m vs d) false := by
  let f (z : Bits) (v : List ℕ) := v.foldl (mark d) [] ++ z
  have he : total b x = vs.foldl f [] := by
    refine decodedRun hx addPoints b [] f fun p v hp z => ?_
    unfold addPoints f
    rw [decodedRun hp reset b [] (mark d) (fun q y hq a => by
      simp [reset, mark, natEq hb, natEq hq])]
  rw [he]
  suffices ∀ n, vs.foldl f (List.replicate n false) =
      List.replicate (bordaScore m vs d + n) false by simpa using this 0
  clear hx he
  induction vs with
  | nil => simp [bordaScore, score]
  | cons v vs ih =>
    intro n
    have hp := hv v (by simp)
    have hm := hp.mem_iff.mpr (List.mem_range.mpr hd)
    have hn := hp.symm.nodup List.nodup_range
    have hl : v.length = m := by simpa using hp.length_eq
    have hf : f (List.replicate n false) v =
        List.replicate (points (bordaVector m) v d + n) false := by
      simp only [f, markHit hm hn, hl, unaryAdd, pointEq hp hd]
    rw [List.foldl_cons, hf, ih (fun w hw => hv w (by simp [hw]))]
    simp [bordaScore, score, Nat.add_left_comm, Nat.add_assoc]

private def leUnary (a b : Bits) : Bool :=
  (run (fun _ _ z => z.tail) [] b a).isEmpty

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leUnary (a s) (b s) := by
  have hf : Fast (fun _ _ z => z.tail) := fun _ _ hz => hz.comp polyTail
  exact (polyRun hf (by
    intro c p z
    rw [List.length_tail]
    omega) (polyConst []) hb ha).comp polyIsEmpty

private theorem leUnaryEq (i j : ℕ) :
    leUnary (List.replicate i false) (List.replicate j false) = decide (i ≤ j) := by
  have he : undelimitBlocks (List.replicate j false) = some (List.replicate j []) := by
    have h : ((List.replicate j ([] : Bits)).map delimit).flatten = List.replicate j false := by
      induction j with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, delimit]
    rw [← h, undelimitBlocks_flatten_delimit]
  simp only [leUnary, run, he, Option.getD_some]
  clear he
  induction j generalizing i with
  | zero => cases i <;> simp [List.replicate_succ]
  | succ j ih =>
    rw [List.replicate_succ (a := ([] : Bits)), List.foldl_cons, List.tail_replicate, ih]
    exact decide_eq_decide.mpr (by omega)

private theorem decodeCons {α : Type} [BitstringEncoding α] {x y : Bits} {a : α}
    {l : List α} (hy : bitDecode y = some a) (hx : bitDecode x = some l) :
    bitDecode (delimit y ++ x) = some (a :: l) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he := undelimitBlocks_flatten_delimit (y :: bs)
  rw [List.map_cons, List.flatten_cons, ← blocks_decode_sound hb] at he
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  simp [he, List.mapM_cons, hy, hm]

private def rival (ctx b : Bits) : Bool :=
  let m := firstFrame ctx
  let c := firstFrame (afterFrame ctx)
  let vs := afterFrame (afterFrame ctx)
  decide (decodeNat b < decodeNat m) && leUnary (total b vs) (total c vs)

private theorem polyRival : IsPolyTime fun s => rival (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hv := (hf.comp ht).comp ht
  exact combine Bool.and (polyNatLt ht (hf.comp hf))
    (polyLe (polyTotal ht hv) (polyTotal ((hf.comp ht).comp hf) hv))

private theorem winnerIff {M C V W : Bits} {m c : ℕ} {vs : List (List ℕ)} {w : List ℕ}
    (hm : bitDecode M = some m) (hc : bitDecode C = some c) (hx : bitDecode V = some vs)
    (hw : bitDecode W = some w) (hv : ∀ v ∈ vs, IsVote m v) (ho : IsVote m w) (hlt : c < m) :
    allF rival (state M C V) W = true ↔
      ∀ d < m, bordaScore m vs d ≤ bordaScore m vs c := by
  let Q (d : ℕ) := decide (d < m) && decide (bordaScore m vs d ≤ bordaScore m vs c)
  have he : ∀ b d, bitDecode b = some d → rival (state M C V) b = Q d := by
    intro b d hb
    simp only [rival, state, firstFrame_delimit, afterFrame_delimit, natEq hb, natEq hm, Q]
    by_cases h : d < m
    · rw [totalEq hx hb hv h, totalEq hx hc hv hlt, leUnaryEq]
    · simp [h]
  rw [allF_decode hw he]
  simp only [List.all_eq_true, Q, Bool.and_eq_true, decide_eq_true_eq, ho.mem_iff, List.mem_range]
  exact ⟨fun h d hd => (h d hd).2, fun h d hd => ⟨hd, h d hd⟩⟩

private abbrev Certificate := List ℕ × List ℕ

private def election (m c v w : Bits) : Bool :=
  let a := firstFrame w
  let vs := state a (afterFrame w) v
  allF voteOK m vs && allF rival (state m c vs) a

private def verify (q : Bits × Bits) : Bool :=
  let m := firstFrame q.1
  let v := firstFrame (afterFrame q.1)
  let c := afterFrame (afterFrame q.1)
  (bitDecode (α := BordaManipulationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && decide (decodeNat c < decodeNat m) &&
    (v.isEmpty || election m c v q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hx := hf.comp hu
  have hw := ht.comp hu
  have hm := hx.comp hf
  have hv := (hx.comp ht).comp hf
  have hc := (hx.comp ht).comp ht
  have ha := hw.comp hf
  have hs := polyPack ha (polyPack (hw.comp ht) hv)
  have he := combine Bool.and (polyAllF (P := voteOK) (polyVote hf ht) hm hs)
    (polyAllF polyRival (polyPack hm (polyPack hc hs)) ha)
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable BordaManipulationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (hi _ hx) (polyDecodable_prod hl hl _ hw)) (polyNatLt hc hm))
    (combine Bool.or (hv.comp polyIsEmpty) he)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, election, state]

private theorem scoreOrder (m : ℕ) (a b : List ℕ) (vs : List (List ℕ)) (d : ℕ) :
    bordaScore m (a :: b :: vs) d = bordaScore m (vs ++ [a, b]) d := by
  simp [bordaScore, score, List.sum_append, Nat.add_comm, Nat.add_assoc]

private theorem electionIff {M C V W : Bits} {m c : ℕ} {vs : List (List ℕ)} {a b : List ℕ}
    (hm : bitDecode M = some m) (hc : bitDecode C = some c) (hx : bitDecode V = some vs)
    (hw : bitDecode W = some (a, b)) (hlt : c < m) :
    election M C V W = true ↔ (∀ v ∈ vs, IsVote m v) ∧ IsVote m a ∧ IsVote m b ∧
      ∀ d < m, bordaScore m (vs ++ [a, b]) d ≤ bordaScore m (vs ++ [a, b]) c := by
  classical
  obtain ⟨ha, hb⟩ := decode_pair_fields hw
  have hs := decodeCons ha (decodeCons hb hx)
  have he : allF voteOK M (state (firstFrame W) (afterFrame W) V) = true ↔
      ∀ v ∈ a :: b :: vs, IsVote m v := by
    change allF voteOK M (delimit (firstFrame W) ++ (delimit (afterFrame W) ++ V)) = true ↔ _
    rw [allF_decode (P := voteOK) (Q := fun v => decide (IsVote m v)) hs (c := M)
      (fun p v hp => by
        apply Bool.eq_iff_iff.mpr
        rw [voteIff hp, natEq hm, decide_eq_true_eq])]
    simp
  simp only [election, Bool.and_eq_true, he]
  constructor
  · rintro ⟨h, hwins⟩
    have ha' := h a (by simp)
    have hs' := (winnerIff hm hc hs ha h ha' hlt).mp hwins
    exact ⟨fun v hv => h v (by simp [hv]), ha', h b (by simp), by
      simpa only [scoreOrder] using hs'⟩
  · rintro ⟨hv, ha', hb', hwins⟩
    have h : ∀ v ∈ a :: b :: vs, IsVote m v := by
      simp only [List.forall_mem_cons]
      exact ⟨ha', hb', hv⟩
    exact ⟨h, (winnerIff hm hc hs ha h ha' hlt).mpr (by
      simpa only [scoreOrder] using hwins)⟩

private theorem emptyIff {V : Bits} {vs : List (List ℕ)} (hv : bitDecode V = some vs) :
    V.isEmpty = true ↔ vs = [] := by
  change (undelimitBlocks V).bind (List.mapM bitDecode) = some vs at hv
  obtain ⟨bs, h, he⟩ := Option.bind_eq_some_iff.mp hv
  have hl := (List.mapM_eq_some_iff_forall₂.mp he).length_eq
  have hb := blocks_length_le h
  rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, ← hl]
  constructor
  · omega
  · intro hz
    rw [blocks_decode_sound h, List.eq_nil_of_length_eq_zero hz]
    rfl

private theorem verifyIff {x w : Bits} {m c : ℕ} {vs : List (List ℕ)} {a b : List ℕ}
    (hx : bitDecode x = some (m, vs, c)) (hw : bitDecode w = some (a, b)) :
    verify (x, w) = true ↔ c < m ∧ (vs = [] ∨
      (∀ v ∈ vs, IsVote m v) ∧ IsVote m a ∧ IsVote m b ∧
        ∀ d < m, bordaScore m (vs ++ [a, b]) d ≤ bordaScore m (vs ++ [a, b]) c) := by
  obtain ⟨hm, h⟩ := decode_pair_fields hx
  obtain ⟨hv, hc⟩ := decode_pair_fields h
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, natEq hm, natEq hc, emptyIff hv]
  exact and_congr_right fun hlt => or_congr_right (electionIff hm hc hv hw hlt)

private theorem emptyFeasible {m c : ℕ} (hc : c < m) :
    BordaManipulationFeasible (m, [], c) := by
  let v := c :: (List.range m).erase c
  have hv : IsVote m v := (List.perm_cons_erase (List.mem_range.mpr hc)).symm
  refine ⟨v, v, hv, hv, fun d hd => ?_⟩
  change bordaScore m [v, v] d ≤ bordaScore m [v, v] c
  have hi : v.idxOf c = 0 := List.idxOf_cons_self
  simp only [bordaScore, score, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pointEq hv hd, pointEq hv hc, hi, one_mul]
  omega

private theorem short {x : Bits} {m c : ℕ} {vs : List (List ℕ)} {a b : List ℕ}
    (hx : bitDecode x = some (m, vs, c)) (hv : ∀ v ∈ vs, IsVote m v) (hne : vs ≠ [])
    (ha : IsVote m a) (hb : IsVote m b) :
    (bitEncode (a, b)).length ≤ 3 * (x.length * (2 * x.length + 1)) + 1 := by
  obtain ⟨_, h⟩ := decode_pair_fields hx
  obtain ⟨hs, _⟩ := decode_pair_fields h
  have hl := sum_le_of_decode (fun v : List ℕ => v.length)
    (fun _ _ hv => decoded_list_length_le hv) hs
  have h₁ := length_frames (afterFrame x)
  have h₂ := length_frames x
  have hm : m ≤ x.length := by
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have he : v.length = m := by simpa using (hv v (by simp)).length_eq
      rw [List.map_cons, List.sum_cons] at hl
      omega
  have bound (v : List ℕ) (hp : IsVote m v) :=
    bounded_nat_list_encode_length_le v x.length
      (by rw [hp.length_eq, List.length_range]; exact hm)
      (fun _ hy => (List.mem_range.mp (hp.mem_iff.mp hy)).trans_le hm)
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit]
  have := bound a ha
  have := bound b hb
  omega

end Helpers

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode bitDecode_bitEncode)

/-- **UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem bordaManipulation_mem_NP :
    bordaManipulationDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨3 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BordaManipulationInstance) x with
  | none => simp [bordaManipulationDec, hx, verify]
  | some i =>
    obtain ⟨m, vs, c⟩ := i
    have hd : bordaManipulationDec x =
        decide (WellFormed (m, vs, c) ∧ BordaManipulationFeasible (m, vs, c)) := by
      unfold bordaManipulationDec
      rw [hx]
    rw [hd, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨hv, hc⟩, a, b, ha, hb, hw⟩
      by_cases he : vs = []
      · refine ⟨bitEncode (([], []) : Certificate), ?_,
          (verifyIff hx (bitDecode_bitEncode _)).mpr ⟨hc, Or.inl he⟩⟩
        change 1 ≤ _
        simp
      · refine ⟨bitEncode (a, b), ?_, (verifyIff hx (bitDecode_bitEncode _)).mpr
          ⟨hc, Or.inr ⟨hv, ha, hb, hw⟩⟩⟩
        simpa using short hx hv he ha hb
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some p =>
        obtain ⟨a, b⟩ := p
        obtain ⟨hc, he | ⟨hv, ha, hb, hwin⟩⟩ := (verifyIff hx hw).mp h
        · subst vs
          exact ⟨⟨by simp, hc⟩, emptyFeasible hc⟩
        · exact ⟨⟨hv, hc⟩, a, b, ha, hb, hwin⟩

end MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
