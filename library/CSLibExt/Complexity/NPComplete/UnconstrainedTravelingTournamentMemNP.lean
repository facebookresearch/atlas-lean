/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# Unconstrained traveling tournament belongs to NP

The certificate gives opponents, home flags and cumulative mileage at each match in team-major
order. It also supplies two-leg distances for checking the triangle inequalities and a list of
indices. We check coverage of the indices by successor closure, then use frame loops over this
list. Thus even on malformed inputs no loop runs for the value of a binary number. We use the
SUBSET-SUM verifier with every bit selected to check short sums of binary distances.

`inspectTicket` reads eleven frames: the indices, team count, last team, round count, last round,
half the team count, claimed total, two-leg distances, opponents, home flags and cumulative
mileage. Only the input must decode as an instance. The certificate tables are read as total
functions, with missing cells read as zero; a flag is home exactly when its value is one.
`audit_sound` therefore works without an assumption about certificate shape. Conversely,
`ticket_passes` and `ticket_length` use rectangular tables, of which the largest has one entry
per ordered triple of teams.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode)

private abbrev Word := List Bool
private abbrev Grid := ℕ → ℕ → ℕ

/-! ### Polynomial-time tests on raw words -/

private def Test (p : Word → Prop) : Prop :=
  ∃ f : Word → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ p x

private def Num (a : Word → ℕ) : Prop := IsPolyTime fun x => encodeNat (a x)

private theorem Test.both {p q : Word → Prop} (hp : Test p) (hq : Test q) :
    Test fun s => p s ∧ q s := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, by simp [ef, eg]⟩

private theorem Test.neg {p : Word → Prop} (hp : Test p) : Test fun s => ¬p s := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, by simp [← ef]⟩

private theorem Test.imp {p q : Word → Prop} (hp : Test p) (hq : Test q) :
    Test fun s => p s → q s := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem numConst (n : ℕ) : Num fun _ => n := polyConst _

private theorem numDecode {f : Word → Word} (hf : IsPolyTime f) : Num fun s => decodeNat (f s) := by
  unfold Num
  simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem numEq {a b : Word → ℕ} (ha : Num a) (hb : Num b) : Test fun s => a s = b s :=
  ⟨_, polyNatEq ha hb, by simp⟩

private theorem numLt {a b : Word → ℕ} (ha : Num a) (hb : Num b) : Test fun s => a s < b s :=
  ⟨_, polyNatLt ha hb, by simp⟩

private theorem numLe {a b : Word → ℕ} (ha : Num a) (hb : Num b) : Test fun s => a s ≤ b s := by
  simpa only [not_lt] using (numLt hb ha).neg

-- A fixed list of computed summands, not a binary bound on a loop.
private theorem testSum (fs : List (Word → ℕ)) (h : ∀ f ∈ fs, Num f) {t : Word → ℕ}
    (ht : Num t) : Test fun s => (fs.map fun f => f s).sum = t s := by
  have hblocks : IsPolyTime fun s =>
      (fs.map fun f => f s).flatMap fun a => delimit (encodeNat a) := by
    induction fs with
    | nil => exact polyConst []
    | cons f fs ih =>
      exact polyAppend ((show IsPolyTime _ from h f (by simp)).comp polyDelimit)
        (ih fun g hg => h g (by simp [hg]))
  have hinst : IsPolyTime fun s => encodeSS (fs.map fun f => f s) (t s) :=
    polyAppend ((show IsPolyTime _ from ht).comp polyDelimit) hblocks
  refine ⟨_, (polyPair hinst (polyConst (List.replicate fs.length true))).comp
    isPolyTime_ssCheck, fun s => ?_⟩
  simp only [Function.comp_apply, ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all (fs.map fun f => f s) fs.length (by simp)]

private theorem testStep {a b c d : Word → ℕ} (ha : Num a) (hb : Num b) (hc : Num c)
    (hd : Num d) : Test fun s => a s + b s + c s = d s := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using
    testSum [a, b, c] (by simp [ha, hb, hc]) hd

private theorem testPair {a b c : Word → ℕ} (ha : Num a) (hb : Num b) (hc : Num c) :
    Test fun s => a s + b s = c s := by
  simpa only [add_zero] using testStep ha hb (numConst 0) hc

private def indices (w : Word) : List ℕ := ((undelimitBlocks w).getD []).map decodeNat

private theorem polySelf : IsPolyTime (fun s : Word => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Quantification over an invalid list is vacuous. The coverage check rules out such a list.
private theorem testAll {xs : Word → Word} {p : Word → ℕ → Prop} (hx : IsPolyTime xs)
    (hp : Test fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Test fun s => ∀ i ∈ indices (xs s), p s i := by
  obtain ⟨f, hf, ef⟩ := hp
  let check := fun s b => f (delimit s ++ b)
  have hc : IsPolyTime fun s => check (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hf
  refine ⟨_, IsPolyTime.combine Bool.or (polyNotB (hx.comp polyUndelimitBlocksIsSome))
    (polyAllF hc polySelf hx), fun s => ?_⟩
  cases h : undelimitBlocks (xs s) <;>
    simp [indices, check, Function.comp_apply, allF, h, ef]

private theorem testSome {xs : Word → Word} {p : Word → ℕ → Prop} (hx : IsPolyTime xs)
    (hp : Test fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Test fun s => ∃ i ∈ indices (xs s), p s i := by
  simpa using (testAll (p := fun s i => ¬p s i) hx hp.neg).neg

private def slot (x : Word) (i : ℕ) : Word := frameAt (encodeNat i) x

private def grid (x : Word) (i j : ℕ) : ℕ := decodeNat (slot (slot x i) j)

private theorem polySlot {x : Word → Word} {i : Word → ℕ} (hx : IsPolyTime x) (hi : Num i) :
    IsPolyTime fun s => slot (x s) (i s) := polyFrameAt hi hx

private theorem numGrid {x : Word → Word} {i j : Word → ℕ} (hx : IsPolyTime x) (hi : Num i)
    (hj : Num j) : Num fun s => grid (x s) (i s) (j s) :=
  numDecode (polySlot (polySlot hx hi) hj)

/-! ### The checks, with quantifiers ranging over the supplied indices -/

private def eachIdx (w : Word) (n : ℕ) (p : ℕ → Prop) := ∀ i ∈ indices w, i < n → p i
private def someIdx (w : Word) (n : ℕ) (p : ℕ → Prop) := ∃ i ∈ indices w, i < n ∧ p i

private theorem testEach {xs : Word → Word} {n : Word → ℕ} {p : Word → ℕ → Prop}
    (hx : IsPolyTime xs) (hn : Num n)
    (hp : Test fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Test fun s => eachIdx (xs s) (n s) (p s) :=
  testAll (p := fun s i => i < n s → p s i) hx
    ((numLt (numDecode polyAfterFrame) (show Num (fun s => n (firstFrame s)) from
      polyFirstFrame.comp hn)).imp hp)

private theorem testExists {xs : Word → Word} {n : Word → ℕ} {p : Word → ℕ → Prop}
    (hx : IsPolyTime xs) (hn : Num n)
    (hp : Test fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Test fun s => someIdx (xs s) (n s) (p s) :=
  testSome (p := fun s i => i < n s ∧ p s i) hx
    ((numLt (numDecode polyAfterFrame) (show Num (fun s => n (firstFrame s)) from
      polyFirstFrame.comp hn)).both hp)

private def covers (w : Word) (R : ℕ) : Prop :=
  (∃ j ∈ indices w, j = 0) ∧ eachIdx w R fun i => ∃ j ∈ indices w, i + 1 = j

private def metric (w : Word) (n : ℕ) (D : Grid) (S : ℕ → Grid) : Prop :=
  eachIdx w n fun a => D a a = 0 ∧ eachIdx w n fun b => D a b = D b a ∧
    eachIdx w n fun c => D a b + D b c = S a b c ∧ D a c ≤ S a b c

private abbrev flags (H : Grid) (t r : ℕ) := decide (H t r = 1)

private def matchesOk (w : Word) (n R : ℕ) (O H : Grid) : Prop :=
  (eachIdx w n fun t => eachIdx w R fun r => O t r < n ∧ ¬O t r = t ∧ O (O t r) r = t ∧
    flags H (O t r) r = !flags H t r) ∧
  eachIdx w n fun a => eachIdx w n fun b => ¬a = b →
    someIdx w R fun r => O a r = b ∧ H a r = 1 ∧
      eachIdx w R fun j => O a j = b → H a j = 1 → j = r

-- `z` is the last team, `l` the last round and `u` the final total after returning home.
private def accounting (w : Word) (n z R l u : ℕ) (D V P : Grid) : Prop :=
  P 0 0 = D 0 (V 0 0) ∧
  (eachIdx w n fun t => eachIdx w l fun r => eachIdx w R fun j => r + 1 = j →
    P t r + D (V t r) (V t j) = P t j) ∧
  (eachIdx w z fun t => eachIdx w n fun b => t + 1 = b →
    P t l + D (V t l) t + D b (V b 0) = P b 0) ∧
  P z l + D (V z l) z = u

private theorem testOpposite {a b : Word → ℕ} (ha : Num a) (hb : Num b) :
    Test fun s => decide (a s = 1) = !decide (b s = 1) := by
  obtain ⟨f, hf, ef⟩ := numEq ha (numConst 1)
  obtain ⟨g, hg, eg⟩ := numEq hb (numConst 1)
  refine ⟨_, IsPolyTime.combine (fun x y => x == !y) hf hg, fun s => ?_⟩
  simp [← ef, ← eg]

private theorem numPlace {o h : Word → Word} {t r : Word → ℕ} (ho : IsPolyTime o)
    (hh : IsPolyTime h) (ht : Num t) (hr : Num r) :
    Num fun s => venue (grid (o s)) (flags (grid (h s))) (t s) (r s) := by
  obtain ⟨f, hf, ef⟩ := numEq (numGrid hh ht hr) (numConst 1)
  unfold Num venue flags
  simpa only [ef, decide_eq_true_eq, apply_ite encodeNat] using polyIte hf ht (numGrid ho ht hr)

private theorem polyFirst {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => firstFrame (x s) := hx.comp polyFirstFrame

private theorem polyRest {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => afterFrame (x s) := hx.comp polyAfterFrame

-- Apply only the closure rules matching each test, without unfolding the machines.
local macro "tour_poly" : tactic => `(tactic| with_reducible
  repeat' first
    | exact polySelf
    | apply Test.both | apply testEach | apply testExists | apply testSome
    | apply Test.neg | apply Test.imp | apply testOpposite | apply testStep | apply testPair
    | apply numEq | apply numLe | apply numLt
    | apply numPlace | apply numGrid | apply numDecode | apply numConst
    | apply polySlot | apply polyFirst | apply polyRest)

private def square (x : Word) (n : ℕ) : Prop :=
  frameCountEq (encodeNat n) x = true ∧
  allF (fun d row => frameCountEq d row) (encodeNat n) x = true

private theorem testSquare {x : Word → Word} {n : Word → ℕ} (hx : IsPolyTime x) (hn : Num n) :
    Test fun s => square (x s) (n s) := by
  refine Test.both ⟨_, polyFrameCountEq hn hx, fun _ => Iff.rfl⟩ ?_
  exact ⟨_, polyAllF (P := fun d row => frameCountEq d row)
    (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hx, fun _ => Iff.rfl⟩

private def audit (x w : Word) (n z R l h u : ℕ) (S : ℕ → Grid) (O H P : Grid) : Prop :=
  (bitDecode (α := TravelingTournamentInstance) x).isSome = true ∧
  square (firstFrame x) n ∧ 2 ≤ n ∧ h + h = n ∧ z + 1 = n ∧ z + z = R ∧ l + 1 = R ∧
  u ≤ decodeNat (afterFrame x) ∧ covers w R ∧ metric w n (grid (firstFrame x)) S ∧
  matchesOk w n R O H ∧ accounting w n z R l u (grid (firstFrame x)) (venue O (flags H)) P

private def inspectTicket (x b : Word) : Prop :=
  audit x (slot b 0) (decodeNat (slot b 1)) (decodeNat (slot b 2)) (decodeNat (slot b 3))
    (decodeNat (slot b 4)) (decodeNat (slot b 5)) (decodeNat (slot b 6))
    (fun i => grid (slot (slot b 7) i)) (grid (slot b 8)) (grid (slot b 9)) (grid (slot b 10))

private theorem testDecode {x : Word → Word} (hx : IsPolyTime x) :
    Test fun s => (bitDecode (α := TravelingTournamentInstance) (x s)).isSome = true :=
  ⟨_, polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    polyDecodable_nat _ hx, fun _ => Iff.rfl⟩

set_option maxHeartbeats 800000 in
-- The closure proof expands the entire test, including four nested frame loops.
private theorem testTicket : Test fun s => inspectTicket (firstFrame s) (afterFrame s) := by
  unfold inspectTicket audit covers metric matchesOk accounting
  apply Test.both (testDecode polyFirstFrame)
  apply Test.both (testSquare (polyFirst polyFirstFrame) (numDecode (polySlot polyAfterFrame
    (numConst 1))))
  tour_poly

private theorem verifier : ∃ f : Word × Word → Bool, IsPolyTime f ∧
    ∀ x b, f (x, b) = true ↔ inspectTicket x b := by
  obtain ⟨f, hf, ef⟩ := testTicket
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨fun q => f (delimit q.1 ++ q.2), polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hf) ?_, ?_⟩
  · rintro ⟨x, b⟩
    change f (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode b))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode b))) = _
    simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · simp only [ef, firstFrame_delimit, afterFrame_delimit, implies_true]

/-! ### Decoding, coverage and schedule validity -/

private theorem readSlot {α : Type} [BitstringEncoding α] {x : Word} {L : List α}
    (hx : bitDecode x = some L) (i : ℕ) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (slot x i) = some (L.getD i d) := by
  by_cases hi : i < L.length
  · simpa only [slot, decode_encodeNat, List.getD_eq_getElem _ d hi] using
      frameAt_decode hx (j := encodeNat i) (by simpa)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    have h := frameLt_decode hx (encodeNat i)
    unfold frameLt at h
    unfold slot frameAt
    cases he : undelimitBlocks x with
    | none => exact hd
    | some bs =>
      simp [he, hi] at h
      simpa only [decode_encodeNat, List.getD_eq_default _ _ h] using hd

private theorem readInput {x : Word} {i : TravelingTournamentInstance} (hx : bitDecode x = some i) :
    grid (firstFrame x) = distance i ∧ decodeNat (afterFrame x) = i.2 ∧
      ∀ n, square (firstFrame x) n ↔ numTeams i = n ∧ ∀ row ∈ i.1, row.length = n := by
  obtain ⟨hrows, hk⟩ := decode_pair_fields hx
  refine ⟨?_, Option.some.inj hk, fun n => ?_⟩
  · funext a b
    exact Option.some.inj (readSlot (readSlot hrows a (d := []) rfl) b (d := 0) rfl)
  · rw [square, frameCountEq_decode hrows, allF_decode hrows
      (Q := fun row => decide (row.length = n)) (fun _ _ h => by simp [frameCountEq_decode h])]
    simp [numTeams]

private theorem covers.mem {w : Word} {R : ℕ} (h : covers w R) {i : ℕ} (hi : i ≤ R) :
    i ∈ indices w := by
  induction i with
  | zero => obtain ⟨j, hj, rfl⟩ := h.1; exact hj
  | succ i ih =>
    obtain ⟨j, hj, rfl⟩ := h.2 i (ih (by omega)) hi
    exact hj

private theorem each_iff {w : Word} {n R : ℕ} (h : covers w R) (hn : n ≤ R) (p : ℕ → Prop) :
    eachIdx w n p ↔ ∀ i < n, p i :=
  ⟨fun f i hi => f i (h.mem (hi.le.trans hn)) hi, fun f i _ => f i⟩

private theorem some_iff {w : Word} {n R : ℕ} (h : covers w R) (hn : n ≤ R) (p : ℕ → Prop) :
    someIdx w n p ↔ ∃ i < n, p i := by
  constructor
  · rintro ⟨i, -, hi, hp⟩
    exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, h.mem (hi.le.trans hn), hi, hp⟩

private theorem schedule_iff {w : Word} {n : ℕ} (hw : covers w (numRounds n)) (hn : 2 ≤ n)
    (O H : Grid) : matchesOk w n (numRounds n) O H ↔ IsDoubleRoundRobin n O (flags H) := by
  have hnr : n ≤ numRounds n := by unfold numRounds; omega
  simp only [matchesOk, each_iff hw hnr, each_iff hw le_rfl, some_iff hw le_rfl,
    IsDoubleRoundRobin, Finset.card_eq_one_iff_existsUnique, ExistsUnique, Finset.mem_filter,
    Finset.mem_range, flags, decide_eq_true_eq, and_imp, and_assoc]

/-! ### Mileage in team-major order -/

private def partialTrip (D V : Grid) (t r : ℕ) : ℕ :=
  D t (V t 0) + ∑ j ∈ Finset.range r, D (V t j) (V t (j + 1))

private def spent (D V : Grid) (l t : ℕ) : ℕ :=
  ∑ a ∈ Finset.range t, (partialTrip D V a l + D (V a l) a)

private def running (D V : Grid) (l t r : ℕ) : ℕ := spent D V l t + partialTrip D V t r

private theorem running_next (D V : Grid) (l t r : ℕ) :
    running D V l t r + D (V t r) (V t (r + 1)) = running D V l t (r + 1) := by
  simp [running, partialTrip, Finset.sum_range_succ, add_assoc]

private theorem running_home (D V : Grid) (l t : ℕ) :
    running D V l t l + D (V t l) t = spent D V l (t + 1) := by
  simp [running, spent, Finset.sum_range_succ, add_assoc]

private theorem running_first (D V : Grid) (l t : ℕ) :
    running D V l t 0 = spent D V l t + D t (V t 0) := by simp [running, partialTrip]

private theorem accounting_iff {w : Word} {n R : ℕ} (hw : covers w R) (hn : 2 ≤ n)
    (hnr : n ≤ R) (u : ℕ) (D V P : Grid) :
    accounting w n (n - 1) R (R - 1) u D V P ↔
    (∀ t < n, ∀ r < R, P t r = running D V (R - 1) t r) ∧ u = spent D V (R - 1) n := by
  let l := R - 1
  change accounting w n (n - 1) R l u D V P ↔ _
  have hl : l < R := by unfold l; omega
  have hz : n - 1 < n := by omega
  have en : n - 1 + 1 = n := by omega
  constructor
  · rintro ⟨h0, hs, ht, hu⟩
    have eq : ∀ t < n, ∀ r < R, P t r = running D V l t r := by
      intro t htn
      induction t with
      | zero =>
        intro r hr
        induction r with
        | zero => simp [running_first, h0, spent]
        | succ r ih =>
          rw [← hs 0 (hw.mem (by omega)) (by omega) r (hw.mem (by omega)) (by omega)
            (r + 1) (hw.mem hr.le) hr rfl, ih (by omega), running_next]
      | succ t ih =>
        intro r hr
        induction r with
        | zero =>
          rw [← ht t (hw.mem (by omega)) (by omega) (t + 1) (hw.mem (by omega)) htn rfl,
            ih (by omega) l hl, running_home, running_first]
        | succ r ihr =>
          rw [← hs (t + 1) (hw.mem (by omega)) htn r (hw.mem (by omega)) (by omega)
            (r + 1) (hw.mem hr.le) hr rfl, ihr (by omega), running_next]
    rw [eq _ hz _ hl, running_home, en] at hu
    exact ⟨eq, hu.symm⟩
  · rintro ⟨eq, rfl⟩
    change ∀ t < n, ∀ r < R, P t r = running D V l t r at eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq 0 (by omega) 0 (by omega), running_first]; simp [spent]
    · rintro t _ ht r _ hr _ _ hj rfl
      rw [eq t ht r (by omega), eq t ht _ hj, running_next]
    · rintro t _ ht _ _ hb rfl
      rw [eq t (by omega) l hl, eq _ hb 0 (by omega), running_home, running_first]
    · rw [eq _ hz l hl, running_home, en]

private theorem audit_sound {x w : Word} {n z R l h u : ℕ} {S : ℕ → Grid} {O H P : Grid}
    (ha : audit x w n z R l h u S O H P) : unconstrainedTravelingTournamentDec x = true := by
  obtain ⟨hd, hs, hn, hh, hz, hR, hl, hu, hw, hm, hg, hp⟩ := ha
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hD, hk, hsquare⟩ := readInput hi
  obtain ⟨rfl, rows⟩ := (hsquare n).mp hs
  rw [hD] at hm hp
  rw [hk] at hu
  have ez : z = numTeams i - 1 := by omega
  have eR : R = numRounds (numTeams i) := by unfold numRounds; omega
  have el : l = R - 1 := by omega
  subst z l R
  have hnr : numTeams i ≤ numRounds (numTeams i) := by unfold numRounds; omega
  simp only [metric, each_iff hw hnr] at hm
  have hc := ((accounting_iff hw hn hnr u _ _ _).mp hp).2
  rw [hc] at hu
  simp only [unconstrainedTravelingTournamentDec, hi, decide_eq_true_eq]
  refine ⟨⟨hn, ⟨h, hh.symm⟩, rows, fun a ha => (hm a ha).1,
    fun a ha b hb => ((hm a ha).2 b hb).1, fun a ha b hb c hc' => ?_⟩,
    O, flags H, (schedule_iff hw hn O H).mp hg, hu⟩
  obtain ⟨he, hle⟩ := ((hm a ha).2 b hb).2 c hc'
  exact hle.trans_eq he.symm

/-! ### Constructing a ticket for a feasible schedule -/

private def pack (fields : List Word) : Word := (fields.map delimit).flatten
private def tab (n : ℕ) (f : ℕ → Word) : Word := pack ((List.range n).map f)
private def table (n R : ℕ) (A : Grid) : Word := tab n fun t => tab R fun r => encodeNat (A t r)

private theorem slot_pack (fields : List Word) (i : ℕ) :
    slot (pack fields) i = fields.getD i [] := by
  simp only [slot, frameAt, pack, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem slot_tab {n i : ℕ} (hi : i < n) (f : ℕ → Word) : slot (tab n f) i = f i := by
  rw [tab, slot_pack, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

private theorem grid_table {n R t r : ℕ} (ht : t < n) (hr : r < R) (A : Grid) :
    grid (table n R A) t r = A t r := by
  rw [grid, table, slot_tab ht, slot_tab hr, decode_encodeNat]

private theorem covers_tab (R : ℕ) : covers (tab (R + 1) encodeNat) R := by
  have eq : indices (tab (R + 1) encodeNat) = List.range (R + 1) := by
    rw [indices, tab, pack, undelimitBlocks_flatten_delimit]
    simp [Function.comp_def]
  unfold covers eachIdx
  rw [eq]
  exact ⟨⟨0, List.mem_range.mpr (by omega), rfl⟩,
    fun i _ hi => ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩⟩

private def ticket (n h u : ℕ) (D O H P : Grid) : Word :=
  let R := numRounds n
  pack [tab (R + 1) encodeNat, encodeNat n, encodeNat (n - 1), encodeNat R, encodeNat (R - 1),
    encodeNat h, encodeNat u, tab n fun a => table n n (fun b c => D a b + D b c),
    table n R O, table n R H, table n R P]

private theorem copy_schedule {n : ℕ} (hn : 2 ≤ n) (D : Grid) {O : Grid} {H : ℕ → ℕ → Bool}
    (hg : IsDoubleRoundRobin n O H) {O' H' : Grid}
    (ho : ∀ t < n, ∀ r < numRounds n, O' t r = O t r)
    (hh : ∀ t < n, ∀ r < numRounds n, flags H' t r = H t r) :
    IsDoubleRoundRobin n O' (flags H') ∧
      totalTravel D n O' (flags H') = totalTravel D n O H ∧
      ∀ t < n, ∀ r < numRounds n,
        running D (venue O' (flags H')) (numRounds n - 1) t r =
          running D (venue O H) (numRounds n - 1) t r := by
  have pos : 0 < numRounds n := by unfold numRounds; omega
  have hv : ∀ t < n, ∀ r < numRounds n, venue O' (flags H') t r = venue O H t r := by
    intro t ht r hr
    rw [venue, venue, ho _ ht _ hr, hh _ ht _ hr]
  have trip : ∀ t < n, ∀ r < numRounds n,
      partialTrip D (venue O' (flags H')) t r = partialTrip D (venue O H) t r := by
    intro t ht r hr
    unfold partialTrip
    rw [hv _ ht _ pos]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hv _ ht j (by omega), hv _ ht (j + 1) (by omega)]
  have prefixEq : ∀ k ≤ n, spent D (venue O' (flags H')) (numRounds n - 1) k =
      spent D (venue O H) (numRounds n - 1) k := by
    intro k hk
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn := (Finset.mem_range.mp ht).trans_le hk
    rw [trip _ htn _ (by omega), hv _ htn (numRounds n - 1) (by omega)]
  refine ⟨⟨?_, ?_⟩, prefixEq n le_rfl, fun t ht r hr => ?_⟩
  · intro t ht r hr
    have hm := hg.1 t ht r hr
    rw [ho _ ht _ hr, hh _ ht _ hr, ho _ hm.1 _ hr, hh _ hm.1 _ hr]
    exact hm
  · intro a ha b hb hne
    rw [← hg.2 a ha b hb hne]
    congr 1
    exact Finset.filter_congr fun r hr => by
      rw [ho _ ha _ (Finset.mem_range.mp hr), hh _ ha _ (Finset.mem_range.mp hr)]
  · unfold running
    rw [prefixEq t ht.le, trip t ht r hr]

private theorem ticket_passes {x : Word} {i : TravelingTournamentInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {h : ℕ} (hh : numTeams i = h + h)
    {O H P : Grid} {u : ℕ}
    (hu : u ≤ i.2) (hg : IsDoubleRoundRobin (numTeams i) O (flags H))
    (hp : ∀ t < numTeams i, ∀ r < numRounds (numTeams i),
      P t r = running (distance i) (venue O (flags H)) (numRounds (numTeams i) - 1) t r)
    (he : u = totalTravel (distance i) (numTeams i) O (flags H)) :
    inspectTicket x (ticket (numTeams i) h u (distance i) O H P) := by
  obtain ⟨hD, hk, hs⟩ := readInput hx
  let n := numTeams i
  let R := numRounds n
  have hn : 2 ≤ n := hw.1
  have hnr : n ≤ R := by unfold R numRounds; omega
  have hc := covers_tab R
  have ho : ∀ t < n, ∀ r < R, grid (table n R O) t r = O t r :=
    fun _ ht _ hr => grid_table ht hr O
  have hf : ∀ t < n, ∀ r < R, flags (grid (table n R H)) t r = flags H t r := by
    intro t ht r hr
    simp only [flags, grid_table ht hr]
  obtain ⟨hg', he'⟩ := copy_schedule hn (distance i) hg ho hf
  simp only [inspectTicket, ticket, slot_pack, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, decode_encodeNat, audit, hx, hD, hk]
  refine ⟨rfl, (hs _).mpr ⟨rfl, hw.2.2.1⟩, hn, hh.symm, by omega,
    by unfold numRounds; omega, by unfold numRounds; omega, hu, hc, ?_,
    (schedule_iff hc hn _ _).mpr hg', (accounting_iff hc hn hnr u _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro a _ ha
    refine ⟨hw.2.2.2.1 a ha, fun b _ hb => ⟨hw.2.2.2.2.1 a ha b hb, fun c _ hcc => ?_⟩⟩
    simp only [slot_tab ha, grid_table hb hcc]
    exact ⟨trivial, hw.2.2.2.2.2 a ha b hb c hcc⟩
  · intro t ht r hr
    rw [grid_table ht hr, hp _ ht _ hr]
    exact (he'.2 t ht r hr).symm
  · exact he.trans he'.1.symm

/-! ### A polynomial bound for certificates -/

private theorem running_le {n t r l : ℕ} (ht : t < n) (hr : r ≤ l) (D V : Grid) :
    running D V l t r ≤ spent D V l n := by
  have hm : Monotone (running D V l t) := monotone_nat_of_le_succ fun j => by
    rw [← running_next]; omega
  have hs : Monotone (spent D V l) := monotone_nat_of_le_succ fun j => by
    rw [← running_home, running]; omega
  apply (hm hr).trans
  apply le_trans _ (hs (show t + 1 ≤ n from ht))
  rw [← running_home]; omega

private theorem slot_length (x : Word) (j : ℕ) : (slot x j).length ≤ x.length := by
  unfold slot frameAt
  cases h : undelimitBlocks x with
  | none => exact Nat.zero_le _
  | some bs =>
    rw [decode_encodeNat, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h]
    change (bs.getD j []).length ≤ (bs.map delimit).flatten.length
    by_cases hj : j < bs.length
    · rw [List.getD_eq_getElem _ _ hj, List.length_flatten]
      have hmem : (delimit bs[j]).length ∈ (bs.map delimit).map List.length :=
        List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hj))
      have := List.le_sum_of_mem hmem
      rw [length_delimit] at this
      omega
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; exact Nat.zero_le _

private theorem input_size {x : Word} {i : TravelingTournamentInstance}
    (hx : bitDecode x = some i) :
    i.2.size ≤ x.length + 1 ∧ ∀ a b, (distance i a b).size ≤ x.length + 1 := by
  obtain ⟨hD, hk, -⟩ := readInput hx
  have aux (p : Word) (h : p.length ≤ x.length) : (decodeNat p).size ≤ x.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (by omega)
  rw [← hk, ← hD]
  exact ⟨aux _ (length_afterFrame_le _), fun a b =>
    aux _ ((slot_length _ b).trans ((slot_length _ a).trans (by have := length_frames x; omega)))⟩

private theorem pack_length (fields : List Word) (m : ℕ) (h : ∀ p ∈ fields, p.length ≤ m) :
    (pack fields).length ≤ fields.length * (2 * m + 1) := by
  induction fields with
  | nil => simp [pack]
  | cons b bs ih =>
    change (delimit b ++ pack bs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul bs.length]
    have := h b (by simp)
    have := ih (fun p hp => h p (by simp [hp]))
    omega

private theorem tab_length {n m k : ℕ} {f : ℕ → Word} (hn : n ≤ m)
    (hf : ∀ i < n, (f i).length ≤ k) : (tab n f).length ≤ m * (2 * k + 1) := by
  refine (pack_length _ k ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn))
  simpa using hf

private theorem table_length {n R m : ℕ} {A : Grid} (hn : n ≤ m) (hr : R ≤ m)
    (h : ∀ t < n, ∀ r < R, (A t r).size ≤ m) :
    (table n R A).length ≤ m * (2 * (m * (2 * m + 1)) + 1) := by
  refine tab_length hn fun t ht => tab_length hr fun r hr' => ?_
  simpa using h t ht r hr'

-- Each nested table adds one factor for the number of frames, and a delimiter per entry.
private noncomputable def budget : Polynomial ℕ :=
  let m := Polynomial.C 2 * (Polynomial.X + 1)
  let layer := fun k => m * (Polynomial.C 2 * k + 1)
  Polynomial.C 11 * (Polynomial.C 2 * layer (layer (layer m)) + 1)

private theorem ticket_length {x : Word} {i : TravelingTournamentInstance}
    (hx : bitDecode x = some i) {h u : ℕ} (hh : numTeams i = h + h) (hu : u ≤ i.2)
    {O H P : Grid} (ho : ∀ t < numTeams i, ∀ r < numRounds (numTeams i), O t r < numTeams i)
    (hf : ∀ t r, H t r ≤ 1) (hp : ∀ t < numTeams i, ∀ r < numRounds (numTeams i), P t r ≤ u) :
    (ticket (numTeams i) h u (distance i) O H P).length ≤ budget.eval x.length := by
  let n := numTeams i
  let R := numRounds n
  let m := 2 * (x.length + 1)
  let layer := fun k => m * (2 * k + 1)
  have hn : n ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hm : n ≤ m := by unfold m; omega
  have hr : R + 1 ≤ m := by unfold R numRounds m; omega
  have hr' : R ≤ m := by omega
  have hb : ∀ a ≤ m, a.size ≤ m := fun a ha =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  obtain ⟨hk, hd⟩ := input_size hx
  have hs : ∀ a b c, (distance i a b + distance i b c).size ≤ m := by
    intro a b c
    have h₁ := Nat.size_le.mp (hd a b)
    have h₂ := Nat.size_le.mp (hd b c)
    apply le_trans _ (show x.length + 1 + 1 ≤ m by unfold m; omega)
    rw [Nat.size_le, pow_succ]; omega
  have hi : (tab (R + 1) encodeNat).length ≤ layer m :=
    tab_length hr fun j hj => by simpa using hb j (by omega)
  have hS : (tab n fun a => table n n (fun b c => distance i a b + distance i b c)).length ≤
      layer (layer (layer m)) :=
    tab_length hm fun a _ => table_length hm hm fun b _ c _ => hs a b c
  have hO : (table n R O).length ≤ layer (layer m) :=
    table_length hm hr' fun t ht r hr'' => hb _ ((ho t ht r hr'').le.trans hm)
  have hH : (table n R H).length ≤ layer (layer m) :=
    table_length hm hr' fun t _ r _ => hb _ ((hf t r).trans (by unfold m; omega))
  have hu' : u.size ≤ m := (Nat.size_le_size hu).trans (hk.trans (by unfold m; omega))
  have hP : (table n R P).length ≤ layer (layer m) :=
    table_length hm hr' fun t ht r hr'' => (Nat.size_le_size (hp t ht r hr'')).trans hu'
  have grow (k : ℕ) : k ≤ layer k :=
    (show k ≤ 2 * k + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by unfold m; omega))
  have h₁ := grow m
  have h₂ := grow (layer m)
  have h₃ := grow (layer (layer m))
  have hn' := hb n hm
  have hz := hb (n - 1) (by omega)
  have hR := hb R hr'
  have hl := hb (R - 1) (by omega)
  have hh' := hb h (by change n = h + h at hh; omega)
  simp only [budget, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  refine pack_length _ (layer (layer (layer m))) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    BinaryNatEncoding.length_encodeNat]
  exact ⟨hi.trans (h₂.trans h₃), hn'.trans (h₁.trans (h₂.trans h₃)),
    hz.trans (h₁.trans (h₂.trans h₃)), hR.trans (h₁.trans (h₂.trans h₃)),
    hl.trans (h₁.trans (h₂.trans h₃)), hh'.trans (h₁.trans (h₂.trans h₃)),
    hu'.trans (h₁.trans (h₂.trans h₃)), hS, hO.trans h₃, hH.trans h₃, hP.trans h₃⟩

/-- **UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unconstrainedTravelingTournament_mem_NP :
    unconstrainedTravelingTournamentDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, ef⟩ := verifier
  refine ⟨budget, f, hf, fun x => ?_⟩
  constructor
  · intro yes
    cases hx : bitDecode (α := TravelingTournamentInstance) x with
    | none => simp [unconstrainedTravelingTournamentDec, hx] at yes
    | some i =>
      simp only [unconstrainedTravelingTournamentDec, hx, decide_eq_true_eq] at yes
      obtain ⟨hw, O, home, hg, hu⟩ := yes
      obtain ⟨h, hh⟩ := hw.2.1
      let n := numTeams i
      let R := numRounds n
      let u := totalTravel (distance i) n O home
      let H : Grid := fun t r => (home t r).toNat
      let P := running (distance i) (venue O home) (R - 1)
      have he : flags H = home := by
        funext t r
        simp [flags, H]
      refine ⟨ticket n h u (distance i) O H P, ticket_length hx hh hu
        (fun t ht r hr => (hg.1 t ht r hr).1) (fun t r => ?_) (fun t ht r hr => ?_),
        (ef _ _).mpr (ticket_passes hx hw hh hu ?_ ?_ ?_)⟩
      · unfold H; cases home t r <;> decide
      · exact running_le ht (Nat.le_sub_one_of_lt hr) _ _
      · rw [he]; exact hg
      · rw [he]; exact fun _ _ _ _ => rfl
      · rw [he]
  · rintro ⟨b, -, hb⟩
    exact audit_sound ((ef _ _).mp hb)

end MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament
