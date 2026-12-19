/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Fin

/-!
# COPELAND^α constructive control by adding voters belongs to NP

One bit per unregistered voter selects a sublist, preserving repeated votes. A frame loop
implements both this selection and filtering by polynomial-time predicates. It keeps the
original payloads; equality tests compare decoded numbers, not their possibly noncanonical
encodings. A vote is valid exactly when it has the right length, all entries are in range and
each occurs once.

A nonempty election supplies its own candidate enumeration in the first vote, avoiding a loop
bounded by a binary input. With no voters every score is equal. For a fixed nonnegative rational
weight, the verifier compares unary scores scaled by its denominator, using one fixed block
per win or tie. Thus `mem_of_nonneg` does not require the public theorem's upper bound `h₁`:
that hypothesis records the stated range of the voting rule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open CondorcetConstructiveControlByAddingVoters (profile voteOrder)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

private abbrev Bits := List Bool
private abbrev Instance :=
  CondorcetConstructiveControlByAddingVoters.CondorcetConstructiveControlByAddingVotersInstance

/-! ### Selecting frames by a bit mask or a fixed predicate -/

private theorem decodedInduction {α : Type} [BitstringEncoding α]
    {M : Bits → List α → Prop} {x : Bits} {l : List α} (h : bitDecode x = some l)
    (nil : M [] []) (cons : ∀ p r a t, bitDecode p = some a → bitDecode r = some t →
      M r t → M (delimit p ++ r) (a :: t)) : M x l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  clear hb h
  suffices bitDecode (bs.map delimit).flatten = some l ∧ M (bs.map delimit).flatten l from
    this.2
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => exact ⟨rfl, nil⟩
  | cons ha _ ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact ⟨by rw [decode_list_delimit, ha, ih.1]; rfl, cons _ _ _ _ ha ih.1 ih.2⟩

private theorem decodeAppend {α : Type} [BitstringEncoding α] {x y : Bits} {l k : List α}
    (h : bitDecode x = some l) (g : bitDecode y = some k) :
    bitDecode (x ++ y) = some (l ++ k) := by
  refine decodedInduction (M := fun x l => bitDecode (x ++ y) = some (l ++ k)) h g ?_
  intro p r a t ha _ ih
  rw [List.append_assoc, decode_list_delimit, ha, ih]; rfl

-- The context is either a mask, consumed one bit at a time, or a constant parameter.
private def advance (shift : Bool) (c : Bits) : Bits := if shift then c.tail else c

private def pick {α : Type} (shift : Bool) (P : Bits → α → Bool) : Bits → List α → List α
  | _, [] => []
  | c, a :: t =>
    let rest := pick shift P (advance shift c) t
    if P c a then a :: rest else rest

private def state (c xs out : Bits) := delimit c ++ (delimit xs ++ out)

private def step (shift : Bool) (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  state (advance shift c) (afterFrame xs)
    (out ++ if !xs.isEmpty && P c (firstFrame xs) then delimit (firstFrame xs) else [])

private def selectF (shift : Bool) (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  let init := state c xs []
  afterFrame (afterFrame ((step shift P)^[(bitEncode init).length + 1] init))

private theorem polySelectF {shift : Bool} {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {c xs : Bits → Bits}
    (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => selectF shift P (c s) (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hA.comp hF
  have hC : IsPolyTime fun s => advance shift (firstFrame s) := by
    cases shift
    · exact hF
    · exact hF.comp polyTail
  have htest : IsPolyTime fun s => P (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hF (hX.comp hF)).comp hP
  have hstep : IsPolyTime (step shift P) :=
    polyPack hC (polyPack (hX.comp hA) (polyAppend (hA.comp hA)
      (polyIte (combine Bool.and (polyNotB (hX.comp polyIsEmpty)) htest)
        ((hX.comp hF).comp polyDelimit) (polyConst []))))
  have hi := IsPolyTime.iterate hstep 9 (fun s => by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_frames (firstFrame (afterFrame s))
    have h₄ : (advance shift (firstFrame s)).length ≤ (firstFrame s).length := by
      cases shift <;> simp [advance]
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [step, state, List.length_append, length_delimit]
    split <;> simp only [length_delimit, List.length_nil] <;> omega)
  exact ((polyPack hc (polyPack hx (polyConst []))).comp hi).comp (hA.comp hA)

private theorem selectF_decode {α : Type} [BitstringEncoding α] {shift : Bool}
    {P : Bits → Bits → Bool} {Q : Bits → α → Bool} {x : Bits} {l : List α}
    (h : bitDecode x = some l) (c : Bits)
    (he : ∀ d, (shift = false → d = c) → ∀ p a, bitDecode p = some a → P d p = Q d a) :
    bitDecode (selectF shift P c x) = some (pick shift Q c l) := by
  let M (x : Bits) (l : List α) := ∀ (d : Bits) (k : ℕ) (out : Bits), (shift = false → d = c) →
    l.length ≤ k → ∃ y, afterFrame (afterFrame ((step shift P)^[k] (state d x out))) = out ++ y ∧
      bitDecode y = some (pick shift Q d l)
  have run : M x l := by
    refine decodedInduction (M := M) h ?_ ?_
    · intro d k out hc hk
      refine ⟨[], ?_, rfl⟩
      clear hk hc
      induction k generalizing d with
      | zero => simp [state]
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        have hs : step shift P (state d [] out) = state (advance shift d) [] out := by
          simp [step, state]
        rw [hs, ih]
    · intro p r a t ha _ ih d k out hd' hk
      cases k with
      | zero => simp at hk
      | succ k =>
        have hn : (delimit p ++ r).isEmpty = false := by
          cases p <;> rfl
        have hs : step shift P (state d (delimit p ++ r) out) =
            state (advance shift d) r (out ++ if Q d a then delimit p else []) := by
          simp only [step, state, firstFrame_delimit, afterFrame_delimit, hn, he d hd' _ _ ha,
            Bool.not_false, Bool.true_and]
        rw [Function.iterate_succ_apply, hs]
        obtain ⟨y, hy, hd⟩ := ih (advance shift d) k (out ++ if Q d a then delimit p else [])
          (fun e => by simp [advance, e, hd' e]) (by simpa using hk)
        rw [hy, List.append_assoc]
        refine ⟨_, rfl, ?_⟩
        cases hq : Q d a <;> simp [pick, hq, decode_list_delimit, ha, hd]
  have hl := decoded_list_length_le h
  obtain ⟨y, hy, hd⟩ := run c ((bitEncode (state c x [])).length + 1) [] (fun _ => rfl) (by
    simp only [length_bitEncode_bits, state, List.length_append, length_delimit]; omega)
  simpa only [selectF, hy, List.nil_append] using hd

private theorem filter_decode {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {Q : α → Bool} {c x : Bits} {l : List α}
    (h : bitDecode x = some l) (he : ∀ p a, bitDecode p = some a → P c p = Q a) :
    bitDecode (selectF false P c x) = some (l.filter Q) := by
  have e : pick false (fun _ => Q) c l = l.filter Q := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => simp [pick, advance, List.filter_cons, ih]
  rw [← e]
  exact selectF_decode h c fun d hd => hd rfl ▸ he

private def masked {α : Type} (w : Bits) (l : List α) :=
  pick true (fun d _ => d.headD false) w l

private theorem masked_sublist {α : Type} (w : Bits) (l : List α) : (masked w l).Sublist l := by
  unfold masked
  induction l generalizing w with
  | nil => exact .slnil
  | cons a l ih =>
    rw [pick]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

private theorem mask_exists {α : Type} {k l : List α} (h : k.Sublist l) :
    ∃ w : Bits, w.length = l.length ∧ masked w l = k := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨w, hw, hk⟩ := ih
    exact ⟨false :: w, by simp [hw], hk⟩
  | cons_cons a _ ih =>
    obtain ⟨w, hw, hk⟩ := ih
    exact ⟨true :: w, by simp [hw], congrArg (a :: ·) hk⟩

private theorem decodeHead {α : Type} [BitstringEncoding α] {x : Bits} {a : α} {t : List α}
    (h : bitDecode x = some (a :: t)) : bitDecode (firstFrame x) = some a := by
  have aux : ∀ y (l : List α), bitDecode y = some l →
      ∀ b u, l = b :: u → bitDecode (firstFrame y) = some b := by
    intro y l hy
    refine decodedInduction (M := fun y l => ∀ b u, l = b :: u →
      bitDecode (firstFrame y) = some b) hy (by simp) ?_
    rintro p r b u hb _ _ _ _ e
    cases e
    simpa using hb
  exact aux x _ h _ _ rfl

private theorem empty_decode {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : x.isEmpty = l.isEmpty := by
  refine decodedInduction (M := fun x l => x.isEmpty = l.isEmpty) h rfl ?_
  intro p r _ _ _ _ _
  cases p <;> rfl

-- Each emitted mark has constant width, independent of the input.
private def tally (n : ℕ) := marks (List.replicate n true)

private theorem length_tally {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (n : ℕ) : (tally n x).length = n * l.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [tally, blocks_decode_sound hb, marks_frames, (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]
  generalize l.length = k
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
      List.length_replicate, Nat.mul_succ, Nat.add_comm]

private theorem polyTally (n : ℕ) : IsPolyTime (tally n) := polyBlocks _ _ _

private def longer (x y : Bits) : Bool := !decide (x.length ≤ y.length)

private theorem polyLonger {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => longer (x s) (y s) := polyNotB ((polyPair hy hx).comp polyLengthLe)

/-! ### Checking ballots and counting supporters -/

private def same (a b : Bits) := decide (decodeNat b = decodeNat a)

private def validVote (m v : Bits) :=
  frameCountEq m v && allF (fun c a => decide (decodeNat a < decodeNat c)) m v &&
    allF (fun u a => frameCountEq (encodeNat 1) (selectF false same a u)) v v

private theorem polyValidVote : IsPolyTime fun s => validVote (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hs : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := polyNatEq hA hF
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hF hA)
    (polyAllF (P := fun c a => decide (decodeNat a < decodeNat c)) (polyNatLt hA hF) hF hA))
    (polyAllF (P := fun u a => frameCountEq (encodeNat 1) (selectF false same a u))
      (polyFrameCountEq (polyConst _) (polySelectF hs hA hF)) hA hA)

private theorem nat_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem validVote_iff {v : Bits} {l : List ℕ} (h : bitDecode v = some l) (m : Bits) :
    validVote m v = true ↔ l.Perm (List.range (decodeNat m)) := by
  have hc (p : Bits) (a : ℕ) (ha : bitDecode p = some a) :
      frameCountEq (encodeNat 1) (selectF false same p v) = decide (l.count a = 1) := by
    have hd := filter_decode (P := same) (Q := fun b => b == a) (c := p) h
      (fun _ _ hb => by apply Bool.eq_iff_iff.mpr; simp [same, nat_decode ha, nat_decode hb])
    rw [frameCountEq_decode hd, decode_encodeNat, List.count_eq_countP,
      List.countP_eq_length_filter]
  unfold validVote
  rw [frameCountEq_decode h, allF_decode (Q := fun a => decide (a < decodeNat m)) h
    (fun _ _ ha => by rw [nat_decode ha]), allF_decode (Q := fun a => decide (l.count a = 1)) h hc]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ← List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨⟨hl, hb⟩, hn⟩
    exact (List.subperm_of_subset hn fun a ha => List.mem_range.mpr (hb a ha)).perm_of_length_le
      (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, fun _ ha => List.mem_range.mp (hp.subset ha)⟩,
      hp.nodup_iff.mpr List.nodup_range⟩

-- Among the two names, take the first present one. If neither is present, voteOrder
-- breaks the tie by index. This makes the lemma apply even before checking the ballot.
private def eitherName (c x : Bits) := same (firstFrame c) x || same (afterFrame c) x

private def prefersRaw (c v : Bits) :=
  let u := selectF false eitherName c v
  if u.isEmpty then decide (decodeNat (firstFrame c) < decodeNat (afterFrame c))
  else !same (firstFrame c) (afterFrame c) && same (firstFrame c) (firstFrame u)

private def prefers (a b : ℕ) (v : List ℕ) :=
  decide (v.idxOf a < v.idxOf b ∨ (v.idxOf a = v.idxOf b ∧ a < b))

private theorem prefersRaw_eq {v : Bits} {l : List ℕ} (h : bitDecode v = some l) (a b : Bits) :
    prefersRaw (delimit a ++ b) v = prefers (decodeNat a) (decodeNat b) l := by
  let test (x : ℕ) := decide (x = decodeNat a) || decide (x = decodeNat b)
  have hd := filter_decode (P := eitherName) (Q := test) (c := delimit a ++ b) h
    (fun _ _ hp => by simp [test, eitherName, same, nat_decode hp])
  have aux (i j : ℕ) (xs : List ℕ) :
      (match xs.filter (fun x => decide (x = i) || decide (x = j)) with
      | [] => decide (i < j)
      | y :: _ => !decide (j = i) && decide (y = i)) = prefers i j xs := by
    induction xs with
    | nil => simp [prefers]
    | cons x xs ih =>
      by_cases hi : x = i
      · subst x
        by_cases hj : i = j
        · subst j; simp [prefers]
        · simp [prefers, hj, Ne.symm hj]
      by_cases hj : x = j
      · subst x; simp [prefers, hi]
      simpa [List.filter_cons, hi, hj, prefers] using ih
  unfold prefersRaw
  rw [← aux]
  change _ = match l.filter test with
    | [] => _
    | _ :: _ => _
  cases he : l.filter test with
  | nil =>
    rw [he] at hd
    simp [empty_decode hd]
  | cons x xs =>
    rw [he] at hd
    simp [empty_decode hd, same, nat_decode (decodeHead hd)]

private theorem polyPrefers : IsPolyTime fun s => prefersRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he : IsPolyTime fun s => eitherName (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hF.comp hF)) (polyNatEq hA (hF.comp hA))
  have hu := polySelectF (shift := false) he hF hA
  exact polyIteB (hu.comp polyIsEmpty) (polyNatLt (hF.comp hF) (hF.comp hA))
    (combine Bool.and (polyNotB (polyNatEq (hF.comp hA) (hF.comp hF)))
      (polyNatEq (hu.comp hF) (hF.comp hF)))

private def majorityRaw (e a b : Bits) :=
  longer (tally 2 (selectF false prefersRaw (delimit a ++ b) e)) (tally 1 e)

private def majority (E : List (List ℕ)) (a b : ℕ) :=
  decide (E.length < 2 * (E.filter (prefers a b)).length)

private theorem majorityRaw_eq {e : Bits} {E : List (List ℕ)} (h : bitDecode e = some E)
    (a b : Bits) : majorityRaw e a b = majority E (decodeNat a) (decodeNat b) := by
  have hd := filter_decode (P := prefersRaw) (Q := prefers (decodeNat a) (decodeNat b))
    (c := delimit a ++ b) h (fun _ _ hp => prefersRaw_eq hp a b)
  apply Bool.eq_iff_iff.mpr
  simp [majorityRaw, longer, length_tally hd, length_tally h, majority]

private theorem polyMajority {e a b : Bits → Bits} (he : IsPolyTime e) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => majorityRaw (e s) (a s) (b s) :=
  polyLonger ((polySelectF (shift := false) polyPrefers (polyPack ha hb) he).comp (polyTally 2))
    (he.comp (polyTally 1))

-- Both the voters and the candidates can be counted by enumerating a finite ordinal.
private theorem count_fin {α : Type} {m : ℕ} {l : List α} {f : Fin m → α}
    (hl : l.Perm ((List.finRange m).map f)) (p : α → Bool) (P : Fin m → Prop) [DecidablePred P]
    (hp : ∀ i, p (f i) = true ↔ P i) : (l.filter p).length = (Finset.univ.filter P).card := by
  have he : p ∘ f = fun i => decide (P i) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by simp [hp])
  rw [(hl.filter p).length_eq, List.filter_map, List.length_map, he,
    ← List.countP_eq_length_filter, ← (List.nodup_finRange m).card_eq_countP (P := P),
    List.toFinset_finRange]

private theorem majority_iff {m : ℕ} (E : List (List ℕ)) (a b : Fin m) :
    majority E a b = true ↔ MajorityPrefers (profile m E) a b := by
  classical
  have he : E.Perm ((List.finRange E.length).map E.get) := by rw [List.map_get_finRange]
  unfold majority MajorityPrefers supporters
  rw [decide_eq_true_eq, Fintype.card_fin]
  rw [count_fin he (prefers a b) (fun i => (profile m E i).lt a b)
    (fun i => by simp [prefers, profile, voteOrder])]

/-! ### Scores and unique winners -/

private def contestRaw (tie : Bool) (c b : Bits) :=
  let e := firstFrame c
  let a := afterFrame c
  !same a b && if tie then !majorityRaw e a b && !majorityRaw e b a else majorityRaw e a b

private def contest (tie : Bool) (E : List (List ℕ)) (a b : ℕ) :=
  !decide (b = a) && if tie then !majority E a b && !majority E b a else majority E a b

private def scoreRaw (α : ℚ) (e u a : Bits) :=
  tally α.den (selectF false (contestRaw false) (delimit e ++ a) u) ++
    tally α.num.toNat (selectF false (contestRaw true) (delimit e ++ a) u)

private def score (α : ℚ) (E : List (List ℕ)) (U : List ℕ) (a : ℕ) :=
  α.den * (U.filter (contest false E a)).length + α.num.toNat * (U.filter (contest true E a)).length

private theorem polyScore (α : ℚ) {e u a : Bits → Bits} (he : IsPolyTime e) (hu : IsPolyTime u)
    (ha : IsPolyTime a) : IsPolyTime fun s => scoreRaw α (e s) (u s) (a s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have hA := polyFirstFrame.comp polyAfterFrame
  have hB := polyAfterFrame
  have hC (t : Bool) : IsPolyTime fun s => contestRaw t (firstFrame s) (afterFrame s) := by
    have hab := polyMajority hE hA hB
    have hne := polyNotB (polyNatEq hB hA)
    cases t
    · exact combine Bool.and hne hab
    · exact combine Bool.and hne
        (combine Bool.and (polyNotB hab) (polyNotB (polyMajority hE hB hA)))
  have h (t : Bool) := polySelectF (shift := false) (hC t) (polyPack he ha) hu
  exact polyAppend ((h false).comp (polyTally _)) ((h true).comp (polyTally _))

private theorem length_scoreRaw (α : ℚ) {e u : Bits} {E : List (List ℕ)} {U : List ℕ}
    (he : bitDecode e = some E) (hu : bitDecode u = some U) (a : Bits) :
    (scoreRaw α e u a).length = score α E U (decodeNat a) := by
  have h (t : Bool) := filter_decode (P := contestRaw t) (Q := contest t E (decodeNat a))
    (c := delimit e ++ a) hu (fun _ _ hb => by
      simp only [contestRaw, contest, same, firstFrame_delimit, afterFrame_delimit,
        majorityRaw_eq he, nat_decode hb])
  rw [scoreRaw, List.length_append, length_tally (h false), length_tally (h true)]
  rfl

private theorem score_eq {α : ℚ} (hα : 0 ≤ α) {m : ℕ} (E : List (List ℕ)) {U : List ℕ}
    (hU : U.Perm (List.range m)) (a : Fin m) :
    (score α E U a : ℚ) = α.den * copelandScore α (profile m E) a := by
  classical
  rw [← List.map_coe_finRange_eq_range] at hU
  have hw := count_fin hU (contest false E a)
    (fun b => b ≠ a ∧ MajorityPrefers (profile m E) a b) (fun b => by
      simp [contest, majority_iff, Fin.val_inj])
  have ht := count_fin hU (contest true E a)
    (fun b => b ≠ a ∧ ¬MajorityPrefers (profile m E) a b ∧ ¬MajorityPrefers (profile m E) b a)
    (fun b => by simp [contest, ← Bool.not_eq_true, majority_iff, Fin.val_inj])
  have hn : (α.num.toNat : ℚ) = (α.den : ℚ) * α := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hα), mul_comm]
    exact (div_eq_iff (by exact_mod_cast α.den_pos.ne')).mp α.num_div_den
  rw [score, hw, ht, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hn, copelandScore, mul_add,
    mul_assoc]
  congr 5
  ext
  simp

private def defeatsRaw (α : ℚ) (c d : Bits) :=
  let e := firstFrame c
  let p := afterFrame c
  same p d || longer (scoreRaw α e (firstFrame e) p) (scoreRaw α e (firstFrame e) d)

private def winnerRaw (α : ℚ) (m e p : Bits) :=
  if e.isEmpty then decide (decodeNat m = decodeNat (encodeNat 1))
  else allF (defeatsRaw α) (delimit e ++ p) (firstFrame e)

private theorem polyWinner (α : ℚ) {m e p : Bits → Bits} (hm : IsPolyTime m) (he : IsPolyTime e)
    (hp : IsPolyTime p) : IsPolyTime fun s => winnerRaw α (m s) (e s) (p s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have hU := hE.comp polyFirstFrame
  have hP := polyFirstFrame.comp polyAfterFrame
  have hd : IsPolyTime fun s => defeatsRaw α (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq polyAfterFrame hP)
      (polyLonger (polyScore α hE hU hP) (polyScore α hE hU polyAfterFrame))
  exact polyIteB (he.comp polyIsEmpty) (polyNatEq hm (polyConst _))
    (polyAllF hd (polyPack he hp) (he.comp polyFirstFrame))

private theorem empty_winner (α : ℚ) {m p : ℕ} (hp : p < m) :
    IsUniqueCopelandWinner α m [] p ↔ m = 1 := by
  classical
  have hs (a : Fin m) : copelandScore α (profile m []) a = α * ((m - 1 : ℕ) : ℚ) := by
    have hn (x y : Fin m) : ¬MajorityPrefers (profile m []) x y := by
      rw [← majority_iff]; simp [majority]
    have he : (Finset.univ.filter fun b : Fin m => b ≠ a) = Finset.univ.erase a := by
      ext; simp
    simp [copelandScore, hn, he, Finset.card_erase_of_mem]
  constructor
  · intro h
    have hall (d : Fin m) : d = ⟨p, hp⟩ := by
      by_contra hne
      simpa [hs] using h ⟨p, hp⟩ d rfl hne
    by_contra hne
    have he := (hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm
    exact absurd (congrArg Fin.val he) (by simp)
  · rintro rfl a d _ hne
    exact (hne (Subsingleton.elim _ _)).elim

private theorem winnerRaw_iff {α : ℚ} (hα : 0 ≤ α) {e : Bits} {E : List (List ℕ)}
    (he : bitDecode e = some E) (m p : Bits) (hp : decodeNat p < decodeNat m)
    (hw : ∀ v ∈ E, v.Perm (List.range (decodeNat m))) :
    winnerRaw α m e p = true ↔ IsUniqueCopelandWinner α (decodeNat m) E (decodeNat p) := by
  cases E with
  | nil => simp [winnerRaw, empty_decode he, empty_winner α hp]
  | cons U t =>
    let E := U :: t
    have hu := decodeHead he
    have hU := hw U List.mem_cons_self
    let a : Fin (decodeNat m) := ⟨decodeNat p, hp⟩
    let ok (d : ℕ) := decide (d = decodeNat p) || decide (score α E U d < score α E U a)
    have hd (r : Bits) (d : ℕ) (hr : bitDecode r = some d) :
        defeatsRaw α (delimit e ++ p) r = ok d := by
      apply Bool.eq_iff_iff.mpr
      simp [defeatsRaw, ok, same, longer, length_scoreRaw α he hu, nat_decode hr, a, E]
    have lt (d : Fin (decodeNat m)) : score α E U d < score α E U a ↔
        copelandScore α (profile _ E) d < copelandScore α (profile _ E) a := by
      rw [← Nat.cast_lt (α := ℚ), score_eq hα E hU, score_eq hα E hU,
        mul_lt_mul_iff_right₀ (by exact_mod_cast α.den_pos : (0 : ℚ) < α.den)]
    simp only [winnerRaw, empty_decode he, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      allF_decode hu hd, List.all_eq_true, ok, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h b d hb hne
      have hba : b = a := Fin.ext hb
      subst b
      exact (lt d).mp ((h d (hU.mem_iff.mpr (List.mem_range.mpr d.isLt))).resolve_left
        (fun eq => hne (Fin.ext eq)))
    · intro h d hmem
      let b : Fin (decodeNat m) := ⟨d, List.mem_range.mp (hU.subset hmem)⟩
      by_cases hba : b = a
      · exact .inl (congrArg Fin.val hba)
      · exact .inr ((lt b).mpr (h a b rfl hba))

/-! ### The bitstring verifier -/

private def check (α : ℚ) (x w : Bits) : Bool :=
  let m := firstFrame x
  let v := firstFrame (afterFrame x)
  let u := firstFrame (afterFrame (afterFrame x))
  let pk := afterFrame (afterFrame (afterFrame x))
  let p := firstFrame pk
  let q := selectF true (fun d _ => d.headD false) w u
  allF validVote m v && allF validVote m u && decide (decodeNat p < decodeNat m) &&
    !frameLt (afterFrame pk) q && winnerRaw α m (v ++ q) p

private def verify (α : ℚ) (z : Bits × Bits) :=
  (bitDecode (α := Instance) z.1).isSome && check α z.1 z.2

private theorem polyCheck (α : ℚ) {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check α (x s) (w s) := by
  have hm := hx.comp polyFirstFrame
  have hv := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hu := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hpk := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hp := hpk.comp polyFirstFrame
  have hq := polySelectF (shift := true) (P := fun d _ => d.headD false)
    (polyHead polyFirstFrame) hw hu
  have hgood := combine Bool.and (polyAllF polyValidVote hm hv) (polyAllF polyValidVote hm hu)
  exact combine Bool.and (combine Bool.and (combine Bool.and hgood (polyNatLt hp hm))
    (polyNotB (polyFrameLt (hpk.comp polyAfterFrame) hq)))
    (polyWinner α hm (polyAppend hv hq) hp)

private theorem polyVerify (α : ℚ) : IsPolyTime (verify α) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)))
  refine polyFromRaw (combine Bool.and (hi _ hx) (polyCheck α hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem validList_iff {v : Bits} {V : List (List ℕ)} (hv : bitDecode v = some V)
    (m : Bits) : allF validVote m v = true ↔ ∀ l ∈ V, l.Perm (List.range (decodeNat m)) := by
  classical
  have he := allF_decode (P := validVote) (c := m)
    (Q := fun l => decide (l.Perm (List.range (decodeNat m)))) hv
    (fun _ _ h => Bool.eq_iff_iff.mpr (by rw [validVote_iff h, decide_eq_true_eq]))
  simp [he]

private theorem verify_iff {α : ℚ} (hα : 0 ≤ α) {x : Bits} {i : Instance}
    (hi : bitDecode x = some i) (w : Bits) :
    verify α (x, w) = true ↔ WellFormed i ∧ (masked w i.2.2.1).length ≤ i.2.2.2.2 ∧
      IsUniqueCopelandWinner α i.1 (i.2.1 ++ masked w i.2.2.1) i.2.2.2.1 := by
  obtain ⟨m, V, W, p, k⟩ := i
  obtain ⟨hm, hr⟩ := decode_pair_fields hi
  obtain ⟨hv, hs⟩ := decode_pair_fields hr
  obtain ⟨hu, ht⟩ := decode_pair_fields hs
  obtain ⟨hp, hk⟩ := decode_pair_fields ht
  have hq := selectF_decode (shift := true) (P := fun d _ => d.headD false)
    (Q := fun d _ => d.headD false) hu w (fun _ _ _ _ _ => rfl)
  have he := decodeAppend hv hq
  simp only [verify, hi, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    validList_iff hv, validList_iff hu, decide_eq_true_eq, nat_decode hm, nat_decode hp,
    frameLt_decode hq, nat_decode hk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    WellFormed, masked, and_assoc]
  refine and_congr_right fun hV => and_congr_right fun hW => and_congr_right fun hpm =>
    and_congr_right fun _ => ?_
  have hw : ∀ v ∈ V ++ masked w W, v.Perm (List.range m) := by
    intro v h
    rcases List.mem_append.mp h with h | h
    · exact hV v h
    · exact hW v ((masked_sublist w W).subset h)
  simpa only [nat_decode hm, nat_decode hp, masked] using
    winnerRaw_iff hα he (firstFrame x) (firstFrame (afterFrame (afterFrame (afterFrame x))))
      (by rw [nat_decode hp, nat_decode hm]; exact hpm) (by rw [nat_decode hm]; exact hw)

private theorem mem_of_nonneg (α : ℚ) (hα : 0 ≤ α) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify α, polyVerify α, fun x => ?_⟩
  cases hi : bitDecode (α := Instance) x with
  | none => simp [copelandConstructiveControlByAddingVotersDec, hi, verify]
  | some i =>
    simp only [copelandConstructiveControlByAddingVotersDec, hi, decide_eq_true_eq,
      Polynomial.eval_X, verify_iff hα hi]
    constructor
    · rintro ⟨hf, Q, hs, hk, hw⟩
      obtain ⟨w, hlen, hq⟩ := mask_exists hs
      refine ⟨w, ?_, hf, ?_⟩
      · rw [hlen]
        exact (decoded_middle_list_length_le (decode_pair_fields hi).2).trans
          (length_afterFrame_le x)
      · rw [hq]; exact ⟨hk, hw⟩
    · rintro ⟨w, -, hf, hk, hw⟩
      exact ⟨hf, masked w i.2.2.1, masked_sublist _ _, hk, hw⟩

/-- **COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP for every rational `0 ≤ α ≤
1`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem copelandConstructiveControlByAddingVoters_mem_NP (α : ℚ) (h₀ : 0 ≤ α)
    (h₁ : α ≤ 1) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP := by
  have _ := h₁
  exact mem_of_nonneg α h₀

end MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters
