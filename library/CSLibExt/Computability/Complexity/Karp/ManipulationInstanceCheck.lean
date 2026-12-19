/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.CookLevin

/-!
# Polynomial-time validity of weighted three-candidate manipulation instances

Instances of the three-candidate weighted manipulation problems are triples
`(S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ`: the nonmanipulators' votes `S`, each a ranking
(a list of candidates) with a weight, the manipulators' weights `T` and the preferred candidate
`p`. An instance is well formed when every ranking of `S` is a permutation of `[0, 1, 2]` and
`p < 3`; the weights are arbitrary natural numbers.

The public results quantify over all bit strings `x : List Bool`, read with the generic decoder
`bitDecode` of `BitstringEncoding`:

* `instanceValid x` is a Boolean test;
* `instanceValid_eq_true_iff`: it holds exactly when `bitDecode x = some (S, T, p)` for a
  well-formed `(S, T, p)`;
* `isPolyTime_instanceValid`: it is polynomial-time.

The decoder is not injective. Besides the canonical bytes `bitEncode (S, T, p)` it accepts
strings whose number payloads are noncanonical, such as bit lists ending in `false`, which the
encoder never writes, and reads each payload with `Computability.decodeNat`. Validity is a
property of the decoded tuple, so it holds on such strings too; it does not say that `x` is
the canonical encoding of its tuple.

The test is one finite-state pass over the raw string. Its private construction mirrors the
decoder: a frame-wise fold that fails exactly when `undelimitBlocks` fails, a head-frame
checker that fails exactly when `undelimit` fails, and a five-state classifier that reads every
number payload as `decodeNat` does, false-ended payloads included. A fold with a finite state
is polynomial-time through the base finite-state scans of `StreamScan`. These helpers are
private to this module; `VetoManipulationMembershipMap` reaches them with `import all`.
-/

public section

namespace Cslib.Complexity.Karp.ManipulationInstance

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Finite-state folds are polynomial-time -/

-- **A finite-state fold is polynomial-time.** If the state type is finite, reading a bit string
-- from left to right with `step` from `q₀` and returning `fin` of the final state is
-- polynomial-time.
-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem isPolyTime_foldl {Q : Type} [Finite Q] (step : Q → Bool → Q) (q₀ : Q)
    (fin : Q → Bool) :
    IsPolyTime fun s : List Bool => fin (s.foldl step q₀) := by
  have hs : ∀ (s : List Bool) (q : Q),
      scan (fun q b => (step q b, ([] : List Bool))) (fun q => [fin q]) q s =
        [fin (s.foldl step q)] := by
    intro s
    induction s with
    | nil => intro q; rfl
    | cons b s ih => intro q; simpa [scan] using ih (step q b)
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    IsPolyTime.comp isPolyTime_dup (isPolyTime_heads fun a _ => a)
  have h := IsPolyTime.comp
    (polyScan (fun q b => (step q b, ([] : List Bool))) (fun q => [fin q]) q₀) head
  simpa [Function.comp_def, hs] using h

/-! ### Folding a checker over every frame -/

section Lift

variable {Q A β : Type} (F : Q → Bool → Q) (q₀ : Q) (res : Q → β) (agg : A → β → A)

/-- **One step of the frame-wise checker.** Between frames the state is `none`; inside a frame
it is the inner state and whether a payload bit is due. Each completed frame is folded into the
accumulator with `agg` applied to `res` of its final inner state. -/
private def frameFoldStep : Option (Q × Bool) × A → Bool → Option (Q × Bool) × A
  | (none, a), true => (some (q₀, true), a)
  | (none, a), false => (none, agg a (res q₀))
  | (some (q, true), a), b => (some (F q b, false), a)
  | (some (q, false), a), true => (some (q, true), a)
  | (some (q, false), a), false => (none, agg a (res q))

/-- The accumulator, if the input ended between frames. -/
private def frameFoldFin : Option (Q × Bool) × A → Option A
  | (none, a) => some a
  | (some _, _) => none

private theorem frameFoldStep_mid (p r : List Bool) (q : Q) (a : A) :
    (delimit p ++ r).foldl (frameFoldStep F q₀ res agg) (some (q, false), a) =
      r.foldl (frameFoldStep F q₀ res agg) (none, agg a (res (p.foldl F q))) := by
  induction p generalizing q with
  | nil => rfl
  | cons c p ih => exact ih (F q c)

private theorem frameFoldStep_frame (p r : List Bool) (a : A) :
    (delimit p ++ r).foldl (frameFoldStep F q₀ res agg) (none, a) =
      r.foldl (frameFoldStep F q₀ res agg) (none, agg a (res (p.foldl F q₀))) := by
  cases p with
  | nil => rfl
  | cons c p => exact frameFoldStep_mid F q₀ res agg p r (F q₀ c) a

private theorem frameFoldFin_mid_none (s : List Bool) (h : undelimit s = none) (q : Q) (a : A) :
    frameFoldFin (s.foldl (frameFoldStep F q₀ res agg) (some (q, false), a)) = none := by
  induction s using undelimit.induct generalizing q with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    exact ih hr (F q b)
  | case3 x h₁ h₂ =>
    rcases x with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;> first | rfl | simp_all

private theorem frameFoldFin_none (s : List Bool) (hs : s ≠ []) (h : undelimit s = none) (a : A) :
    frameFoldFin (s.foldl (frameFoldStep F q₀ res agg) (none, a)) = none := by
  match s, hs, h with
  | false :: r, _, h => simp [undelimit] at h
  | [true], _, _ => rfl
  | true :: c :: r, _, h =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    exact frameFoldFin_mid_none F q₀ res agg r hr (F q₀ c) a

private theorem undelimitBlocks_none {s : List Bool} (hs : s ≠ []) (h : undelimit s = none) :
    undelimitBlocks s = none := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons b s => simp [undelimitBlocks, undelimitBlocksAux, h]

/-- **The frame-wise checker mirrors the frame decoder.** It succeeds exactly when the input
splits into frames, and then returns the fold of `agg` over the frames' inner results. -/
private theorem frameFoldFin_foldl (s : List Bool) (a : A) :
    frameFoldFin (s.foldl (frameFoldStep F q₀ res agg) (none, a)) =
      (undelimitBlocks s).map fun ps => ps.foldl (fun a p => agg a (res (p.foldl F q₀))) a := by
  induction hn : s.length using Nat.strong_induction_on generalizing s a with
  | _ n ih =>
    by_cases hs : s = []
    · subst hs; rfl
    cases h : undelimit s with
    | none =>
      rw [frameFoldFin_none F q₀ res agg s hs h, undelimitBlocks_none hs h]
      rfl
    | some pr =>
      obtain ⟨p, r⟩ := pr
      obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
      rw [frameFoldStep_frame, blocks_delimit, Option.map_map]
      have hl : r.length < n := by
        rw [← hn, List.length_append, length_delimit]; omega
      rw [ih r.length hl r _ rfl]
      rfl

end Lift

/-! ### A checker on the first frame, another on the rest -/

section Head

variable {Q₁ Q₂ β γ : Type} (F₁ : Q₁ → Bool → Q₁) (res₁ : Q₁ → β) (F₂ : Q₂ → Bool → Q₂) (q₂ : Q₂)

/-- **One step of the head-frame checker.** While inside the first frame the state is the first
checker's state and whether a payload bit is due; after it, the first result and the second
checker's state. -/
private def headStep : (Q₁ × Bool) ⊕ (β × Q₂) → Bool → (Q₁ × Bool) ⊕ (β × Q₂)
  | .inl (q, true), b => .inl (F₁ q b, false)
  | .inl (q, false), true => .inl (q, true)
  | .inl (q, false), false => .inr (res₁ q, q₂)
  | .inr (r, q), b => .inr (r, F₂ q b)

/-- Both results, if the first frame was complete. -/
private def headFin (res₂ : Q₂ → γ) : (Q₁ × Bool) ⊕ (β × Q₂) → Option (β × γ)
  | .inl _ => none
  | .inr (r, q) => some (r, res₂ q)

private theorem headStep_tail (s : List Bool) (r : β) (q : Q₂) :
    s.foldl (headStep F₁ res₁ F₂ q₂) (.inr (r, q)) = .inr (r, s.foldl F₂ q) := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => exact ih (F₂ q b)

/-- **The head-frame checker mirrors the pair decoder.** It succeeds exactly when the input
starts with a complete frame, and then returns both checkers' results. -/
private theorem headFin_foldl (res₂ : Q₂ → γ) (s : List Bool) (q : Q₁) :
    headFin res₂ (s.foldl (headStep F₁ res₁ F₂ q₂) (.inl (q, false))) =
      (undelimit s).map fun pr => (res₁ (pr.1.foldl F₁ q), res₂ (pr.2.foldl F₂ q₂)) := by
  induction s using undelimit.induct generalizing q with
  | case1 r =>
    change headFin res₂ (r.foldl _ (.inr (res₁ q, q₂))) = _
    rw [headStep_tail]
    rfl
  | case2 b r ih =>
    change headFin res₂ (r.foldl _ (.inl (F₁ q b, false))) = _
    rw [ih (F₁ q b)]
    simp [undelimit, Option.map_map, Function.comp_def]
  | case3 x h₁ h₂ =>
    rcases x with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;> first | rfl | simp_all

end Head

/-! ### Classifying one number payload -/

-- **One step of the number classifier.** States `0`, `1`, `2`, `3` stand for the bit lists
-- `[]`, `[true]`, `[false]`, `[false, true]`; state `4` for every longer or other list.
-- Public, without a page, for `CoalitionalManipulationBorda`.
@[nolint docBlame]
def leafStep : Fin 5 → Bool → Fin 5
  | 0, true => 1
  | 0, false => 2
  | 2, true => 3
  | _, _ => 4

-- The class of a number: its value if it is below `3`, else `3`.
-- Public, without a page, for `CoalitionalManipulationBorda`.
@[nolint docBlame]
def leafRes : Fin 5 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3

private theorem leafStep_four (l : List Bool) : l.foldl leafStep 4 = 4 := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

-- **The classifier reads numbers as the decoder does.** On every bit list `l` it returns
-- `min (decodeNat l) 3`, false-ended payloads included.
-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem leafClass_eq (l : List Bool) :
    leafRes (l.foldl leafStep 0) = min (decodeNat l) 3 := by
  match l with
  | [] => decide
  | [true] => decide
  | [false] => decide
  | [false, true] => decide
  | true :: c :: t =>
    have h1 : (1 : ℕ) ≤ (decodePosNum (c :: t) : ℕ) := PosNum.one_le_cast _
    have h : 3 ≤ decodeNat (true :: c :: t) := by
      simp [decodeNat, decodeNum, decodePosNum]; omega
    change leafRes (t.foldl leafStep 4) = _
    rw [leafStep_four, Nat.min_eq_right h]; rfl
  | false :: false :: t =>
    have h1 : (1 : ℕ) ≤ (decodePosNum t : ℕ) := PosNum.one_le_cast _
    have h : 3 ≤ decodeNat (false :: false :: t) := by
      simp [decodeNat, decodeNum, decodePosNum]; omega
    change leafRes (t.foldl leafStep 4) = _
    rw [leafStep_four, Nat.min_eq_right h]; rfl
  | false :: true :: c :: t =>
    have h1 : (1 : ℕ) ≤ (decodePosNum (c :: t) : ℕ) := PosNum.one_le_cast _
    have h : 3 ≤ decodeNat (false :: true :: c :: t) := by
      simp [decodeNat, decodeNum, decodePosNum]; omega
    change leafRes (t.foldl leafStep 4) = _
    rw [leafStep_four, Nat.min_eq_right h]; rfl

/-! ### Rankings: three distinct entries among `0, 1, 2` -/

/-- Number of entries (capped at `4`) and whether the classes `0`, `1`, `2`, `3` occur. -/
private abbrev RankAcc := Fin 5 × Bool × Bool × Bool × Bool

/-- Record one entry class. -/
private def rankAgg : RankAcc → ℕ → RankAcc
  | (n, s₀, s₁, s₂, s₃), k =>
    (if n.val < 4 then n + 1 else 4, s₀ || decide (k = 0), s₁ || decide (k = 1),
      s₂ || decide (k = 2), s₃ || decide (k = 3))

/-- No entry recorded yet. -/
private def rankAcc₀ : RankAcc := (0, false, false, false, false)

/-- Exactly three entries, with classes `0`, `1` and `2` and none of class `3`. -/
private def rankOk : RankAcc → Bool
  | (n, s₀, s₁, s₂, s₃) => n == 3 && s₀ && s₁ && s₂ && !s₃

private def rankSt (L : List ℕ) : RankAcc :=
  (⟨min L.length 4, by omega⟩, decide (0 ∈ L), decide (1 ∈ L), decide (2 ∈ L), decide (3 ∈ L))

private theorem rankAgg_foldl (L ks : List ℕ) :
    ks.foldl rankAgg (rankSt L) = rankSt (L ++ ks) := by
  induction ks generalizing L with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons]
    have : rankAgg (rankSt L) k = rankSt (L ++ [k]) := by
      simp only [rankSt, rankAgg, List.length_append, List.length_singleton, List.mem_append,
        List.mem_singleton]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · apply Fin.ext
        change (if min L.length 4 < 4 then (⟨min L.length 4, by omega⟩ : Fin 5) + 1 else 4).val =
          min (L.length + 1) 4
        have key : ∀ m (hm : m < 5),
            (if m < 4 then (⟨m, hm⟩ : Fin 5) + 1 else 4).val = min (m + 1) 4 := by
          intro m hm
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
            rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [key]; omega
      all_goals simp [eq_comm]
    rw [this, ih]
    simp

private theorem perm_iff_classes (l : List ℕ) :
    ((l.map (min · 3)).length = 3 ∧ 0 ∈ l.map (min · 3) ∧ 1 ∈ l.map (min · 3) ∧
      2 ∈ l.map (min · 3) ∧ 3 ∉ l.map (min · 3)) ↔ l.Perm [0, 1, 2] := by
  constructor
  · rintro ⟨hl, h0, h1, h2, h3⟩
    rw [List.length_map] at hl
    match l, hl with
    | [a, b, c], _ =>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        at h0 h1 h2 h3
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> revert h0 h1 h2 h3 <;> decide
  · intro h
    have hl := h.length_eq
    match l, hl with
    | [a, b, c], _ =>
      have ha : a ∈ [0, 1, 2] := h.subset (by simp)
      have hb : b ∈ [0, 1, 2] := h.subset (by simp)
      have hc : c ∈ [0, 1, 2] := h.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> revert h <;> decide

private theorem rankOk_rankSt (L : List ℕ) :
    rankOk (rankSt L) = decide (L.length = 3 ∧ 0 ∈ L ∧ 1 ∈ L ∧ 2 ∈ L ∧ 3 ∉ L) := by
  have h : ((⟨min L.length 4, by omega⟩ : Fin 5) == 3) = decide (L.length = 3) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Fin.ext_iff]
    change min L.length 4 = 3 ↔ L.length = 3
    omega
  simp only [rankSt, rankOk, h]
  simp [Bool.and_assoc]

/-- **The ranking checker.** Folding the entry classes of number payloads `es` into `rankAcc₀`
accepts exactly when the decoded entries are a permutation of `[0, 1, 2]`. -/
private theorem rankOk_foldl (es : List (List Bool)) :
    rankOk (es.foldl (fun a e => rankAgg a (leafRes (e.foldl leafStep 0))) rankAcc₀) =
      decide ((es.map decodeNat).Perm [0, 1, 2]) := by
  have h0 : rankAcc₀ = rankSt [] := rfl
  have hf : es.foldl (fun a e => rankAgg a (leafRes (e.foldl leafStep 0))) rankAcc₀ =
      ((es.map decodeNat).map (min · 3)).foldl rankAgg rankAcc₀ := by
    rw [List.foldl_map, List.foldl_map]
    simp only [leafClass_eq]
  rw [hf, h0, rankAgg_foldl, List.nil_append, rankOk_rankSt]
  exact decide_eq_decide.mpr (perm_iff_classes _)

/-! ### The instance checker -/

/-- Checker state for a ranking: the frame-wise fold of entry classes. -/
private abbrev RankQ := Option (Fin 5 × Bool) × RankAcc

/-- One step of the ranking checker. -/
private def rankStep : RankQ → Bool → RankQ := frameFoldStep leafStep 0 leafRes rankAgg

/-- Checker state for a vote: its ranking frame, then its raw weight. -/
private abbrev VoteQ := (RankQ × Bool) ⊕ (Option RankAcc × Unit)

/-- One step of the vote checker. -/
private def voteStep : VoteQ → Bool → VoteQ := headStep rankStep frameFoldFin (fun _ _ => ()) ()

/-- Start of a vote. -/
private def voteStart : VoteQ := .inl ((none, rankAcc₀), false)

/-- A vote is accepted when its ranking frame is complete and is a ranking of `0, 1, 2`. -/
private def voteOk (q : VoteQ) : Bool :=
  match headFin (fun _ : Unit => ()) q with
  | some (some a, _) => rankOk a
  | _ => false

/-- Checker state for the list of votes. -/
private abbrev VotesQ := Option (VoteQ × Bool) × Bool

/-- One step of the vote-list checker: every vote must be accepted. -/
private def votesStep : VotesQ → Bool → VotesQ := frameFoldStep voteStep voteStart voteOk (· && ·)

/-- Checker state for a list of numbers: framing only. -/
private abbrev FramesQ := Option (Unit × Bool) × Unit

/-- One step of the number-list checker. -/
private def framesStep : FramesQ → Bool → FramesQ :=
  frameFoldStep (fun _ _ => ()) () (fun _ => ()) (fun _ _ => ())

/-- Checker state for the manipulators' weights followed by the preferred candidate. -/
private abbrev RestQ := (FramesQ × Bool) ⊕ (Option Unit × Fin 5)

/-- One step of the checker for the manipulators' weights and the preferred candidate. -/
private def restStep : RestQ → Bool → RestQ := headStep framesStep frameFoldFin leafStep 0

/-- Start of the manipulators' weights. -/
private def restStart : RestQ := .inl ((none, ()), false)

/-- Checker state for a whole instance. -/
private abbrev InstQ := (VotesQ × Bool) ⊕ (Option Bool × RestQ)

/-- One step of the instance checker. -/
private def instStep : InstQ → Bool → InstQ := headStep votesStep frameFoldFin restStep restStart

/-- Start of an instance. -/
private def instStart : InstQ := .inl ((none, true), false)

/-- What the instance checker found: whether the votes decode and are rankings, whether the
weights decode, and the class of the preferred candidate. -/
private def instRes (q : InstQ) : Option (Option Bool × Option (Option Unit × ℕ)) :=
  headFin (headFin leafRes) q

/-- **Validity of an encoded three-candidate weighted manipulation instance.** For every bit
string `x`, `instanceValid x` is `true` exactly when the generic decoder reads `x` as some
`(S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ` in which every ranking of `S` is a permutation of
`[0, 1, 2]` and `p < 3` (`instanceValid_eq_true_iff`). It tests the decoded tuple, not
canonical bytes: `x` need not equal `bitEncode (S, T, p)`. -/
def instanceValid (x : List Bool) : Bool :=
  match instRes (x.foldl instStep instStart) with
  | some (some okS, some (some _, pc)) => okS && decide (pc < 3)
  | _ => false

/-- **The preferred candidate of an encoded instance**, as `min p 3`; `3` if the string does not
split into the three fields. -/
private def pClass (x : List Bool) : ℕ :=
  match instRes (x.foldl instStep instStart) with
  | some (_, some (_, pc)) => pc
  | _ => 3

/-- **Validity is decided in polynomial time.** `instanceValid`, a function on all bit strings,
is polynomial-time (`IsPolyTime`). -/
theorem isPolyTime_instanceValid : IsPolyTime instanceValid :=
  isPolyTime_foldl instStep instStart fun q =>
    match instRes q with
    | some (some okS, some (some _, pc)) => okS && decide (pc < 3)
    | _ => false

/-- **Each class test of the preferred candidate is decided in polynomial time.** -/
private theorem isPolyTime_pClass_eq (c : ℕ) : IsPolyTime fun x => decide (pClass x = c) :=
  isPolyTime_foldl instStep instStart fun q =>
    decide ((match instRes q with
    | some (_, some (_, pc)) => pc
    | _ => 3) = c)

/-! ### What the checker computes -/

private theorem voteOk_foldl (v : List Bool) :
    voteOk (v.foldl voteStep voteStart) =
      ((undelimit v).bind fun pr => (undelimitBlocks pr.1).map fun es =>
        decide ((es.map decodeNat).Perm [0, 1, 2])).getD false := by
  have h := headFin_foldl rankStep frameFoldFin (fun (_ : Unit) _ => ()) () (fun _ : Unit => ()) v
    (none, rankAcc₀)
  unfold voteOk voteStep voteStart
  rw [h]
  cases hv : undelimit v with
  | none => simp
  | some pr =>
    obtain ⟨rb, wb⟩ := pr
    simp only [Option.map_some]
    rw [show (rankStep : RankQ → Bool → RankQ) = frameFoldStep leafStep 0 leafRes rankAgg from rfl,
      frameFoldFin_foldl]
    cases hr : undelimitBlocks rb with
    | none => simp [hr]
    | some es =>
      simp only [Option.map_some, rankOk_foldl]
      simp [hr]

private theorem foldl_and {γ : Type} (f : γ → Bool) (ps : List γ) (b : Bool) :
    ps.foldl (fun a p => a && f p) b = (b && ps.all f) := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih => simp [ih, Bool.and_assoc]

/-- **What the instance checker computes**, in terms of the raw framing of the input. -/
private theorem instRes_foldl (x : List Bool) :
    instRes (x.foldl instStep instStart) =
      (undelimit x).map fun pr =>
        ((undelimitBlocks pr.1).map fun vs => vs.all fun v => voteOk (v.foldl voteStep voteStart),
          (undelimit pr.2).map fun pr' =>
            ((undelimitBlocks pr'.1).map fun _ => (), min (decodeNat pr'.2) 3)) := by
  unfold instRes instStep instStart
  rw [headFin_foldl]
  congr 1
  funext pr
  unfold restStart restStep
  rw [headFin_foldl]
  simp only [votesStep, framesStep, frameFoldFin_foldl, leafClass_eq, foldl_and, Bool.true_and]

-- The pair decoder: one frame for the first component, the rest for the second.
-- Public, without a page, so that other reductions can reuse it.
theorem bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (s : List Bool) :
    bitDecode (α := α × β) s = (undelimit s).bind fun pr =>
      (bitDecode (α := α) pr.1).bind fun a => (bitDecode (α := β) pr.2).map fun b => (a, b) := by
  change (match undelimit s with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rcases undelimit s with _ | ⟨block, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases bitDecode (α := α) block with _ | a <;> rcases bitDecode (α := β) rest with _ | b <;> rfl

/-- The list decoder: split into frames, then decode each. -/
private theorem bitDecode_list_eq {α : Type} [BitstringEncoding α] (s : List Bool) :
    bitDecode (α := List α) s = (undelimitBlocks s).bind (·.mapM (bitDecode (α := α))) := rfl

/-- Every bit list decodes to a natural number. -/
private theorem bitDecode_nat_eq (s : List Bool) : bitDecode (α := ℕ) s = some (decodeNat s) := rfl

private theorem vote_iff (v : List Bool) :
    (∃ e, bitDecode (α := List ℕ × ℕ) v = some e ∧ e.1.Perm [0, 1, 2]) ↔
      voteOk (v.foldl voteStep voteStart) = true := by
  rw [voteOk_foldl, bitDecode_prod_eq]
  rcases hv : undelimit v with _ | ⟨rb, wb⟩
  · simp
  · simp only [Option.bind_some, decode_list_nat, bitDecode_nat_eq]
    rcases undelimitBlocks rb with _ | es <;> simp

private theorem votes_iff (vs : List (List Bool)) :
    (∃ S, vs.mapM (bitDecode (α := List ℕ × ℕ)) = some S ∧ ∀ e ∈ S, e.1.Perm [0, 1, 2]) ↔
      (vs.all fun v => voteOk (v.foldl voteStep voteStart)) = true := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.all_cons, Bool.and_eq_true, ← ih, ← vote_iff]
    simp only [List.mapM_cons]
    constructor
    · rintro ⟨S, hS, hp⟩
      rcases hv : bitDecode (α := List ℕ × ℕ) v with _ | e
      · simp [hv] at hS
      · rcases hvs : vs.mapM (bitDecode (α := List ℕ × ℕ)) with _ | S'
        · simp [hv, hvs] at hS
        · simp only [hv, hvs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            Option.some.injEq] at hS
          subst hS
          exact ⟨⟨e, rfl, hp e (by simp)⟩, S', rfl, fun e' he' => hp e' (by simp [he'])⟩
    · rintro ⟨⟨e, he, hpe⟩, S', hS', hp⟩
      refine ⟨e :: S', ?_, ?_⟩
      · simp [he, hS']
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | h
        · exact hpe
        · exact hp e' h

/-- **What the validity test decides.** For every bit string `x`, `instanceValid x = true` if
and only if there are `S`, `T` and `p` with `bitDecode x = some (S, T, p)`, the ranking `v.1`
of every vote `v ∈ S` a permutation of `[0, 1, 2]`, and `p < 3`. The weights in `S` and `T` are
unconstrained, and `x` may carry noncanonical number payloads: the statement is about the
decoded tuple, not about `x` being `bitEncode (S, T, p)`. -/
theorem instanceValid_eq_true_iff (x : List Bool) :
    instanceValid x = true ↔ ∃ S T p,
      bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, T, p) ∧
        (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3 := by
  unfold instanceValid
  rw [instRes_foldl]
  simp only [bitDecode_prod_eq, bitDecode_list_eq, bitDecode_nat_eq]
  rcases undelimit x with _ | ⟨sb, r⟩
  · simp
  rcases hr : undelimit r with _ | ⟨tb, pb⟩
  · simp [hr]
  rcases hs : undelimitBlocks sb with _ | vs
  · simp [hs]
  rcases ht : undelimitBlocks tb with _ | ts
  · simp [hs, hr, ht]
  simp only [Option.map_some, Option.bind_some, hs, hr, ht, mapM_decode_nat]
  rw [Bool.and_eq_true, decide_eq_true_eq, ← votes_iff]
  constructor
  · rintro ⟨⟨S, hS, hp⟩, h3⟩
    refine ⟨S, ts.map decodeNat, decodeNat pb, ?_, hp, by omega⟩
    simp [hS]
  · rintro ⟨S, T, p, h, hp, h3⟩
    rcases hS : vs.mapM (bitDecode (α := List ℕ × ℕ)) with _ | S'
    · simp [hS] at h
    · simp only [hS, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hS1, -, hp3⟩ := h
      exact ⟨⟨S', rfl, by rw [hS1]; exact hp⟩, by omega⟩

/-- **The class of the preferred candidate.** On a bit string decoding to `(S, T, p)`,
`pClass` is `min p 3`. -/
private theorem pClass_of_bitDecode {x : List Bool} {S : List (List ℕ × ℕ)} {T : List ℕ} {p : ℕ}
    (h : bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, T, p)) :
    pClass x = min p 3 := by
  unfold pClass
  rw [instRes_foldl]
  simp only [bitDecode_prod_eq, bitDecode_list_eq, bitDecode_nat_eq] at h
  rcases hx : undelimit x with _ | ⟨sb, r⟩
  · simp [hx] at h
  rcases hr : undelimit r with _ | ⟨tb, pb⟩
  · simp [hx, hr] at h
  have hp : decodeNat pb = p := by
    rcases hs : (undelimitBlocks sb).bind (·.mapM (bitDecode (α := List ℕ × ℕ))) with _ | S'
    · simp [hx, hr, hs] at h
    rcases ht : (undelimitBlocks tb).bind (·.mapM (bitDecode (α := ℕ))) with _ | T'
    · simp [hx, hr, hs, ht] at h
    simp only [hx, hr, Option.bind_some] at h
    rw [hs, ht] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2
  simp [hr, hp]

end Cslib.Complexity.Karp.ManipulationInstance
