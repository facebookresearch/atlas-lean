/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DistributedSatisficingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP

An instance `(a, b, c, d, Q)` has observations `0, …, a - 1` and `0, …, b - 1` and decisions
`0, …, c - 1` and `0, …, d - 1` for agents I and II, and a list `Q` of allowed quadruples. The four
counts are binary numbers, so the observations are not listed blindly. If an agent has no
observation, the condition on pairs is vacuous, and decision rules exist exactly when every agent
with an observation has a decision; `check` decides this case on the counts alone. Otherwise each
observation of each agent appears in some quadruple of a yes-instance, so `a, b ≤ |Q|`.

A certificate is a tuple `(U₁, G₁, U₂, G₂)`: the observations `U₁` of agent I and the decisions
`G₁` it takes on them, and the same `U₂`, `G₂` for agent II. In the second case `check` asks that
the instance is well formed, that `U₁` lists `0, …, a - 1` (its entries are distinct, below `a`,
and there are `a` of them) and `U₂` lists `0, …, b - 1`, that `G₁` holds `a` decisions below `c`
and `G₂` holds `b` decisions below `d`, and that for all observations `y₁` of `U₁` and `y₂` of
`U₂`, with decisions `u₁` and `u₂`, the quadruple `(y₁, y₂, u₁, u₂)` is listed in `Q`.

* `check_sound`: the decision rules read the decision of each observation at its position in
  `U₁` and `U₂` (`mem_of_rangeOk`).
* `check_complete`: decision rules pass with the certificate `certOf`, which lists the
  observations in increasing order. It has at most `24 (|x| + 1)²` bits on an encoding `x` of the
  instance (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`: the pairs of observations are visited with two
  nested `all2` loops and each quadruple is looked up with `anyF`. The numbers of entries of the
  four lists are compared with the observation counts by
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.frameCountEq`, and the distinctness of `U₁` and
  `U₂` is the frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`
  on canonical codes. `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says that
  it is polynomial-time.
* `distributedSatisficing_mem_NP`: ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP.

`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` are copied from the private helpers of the
same names in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `frames_of_decode` is the
forward direction of its private `bitDecode_list_iff`; `frames_of_decode` is also adapted from
the private `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
`verify`,
`decodeNat_eq_of_decode`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right`, `polyVerify` and `size_decodeNat_le` are copied, for this module's
types, from those in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the proof
of `distributedSatisficing_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP` there.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat)

/-! ### The check on decoded instances -/

/-- A certificate: the observations `U₁` of agent I and the decisions `G₁` it takes on them, and
the observations `U₂` of agent II and the decisions `G₂` it takes on them. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ

/-- Well-formedness, as a Boolean. -/
private def wf (i : DistributedSatisficingInstance) : Bool :=
  i.2.2.2.2.all fun q => decide (q.1 < i.1) && decide (q.2.1 < i.2.1) &&
    decide (q.2.2.1 < i.2.2.1) && decide (q.2.2.2 < i.2.2.2.1)

/-- The list `U` lists `0, …, a - 1` in some order: its entries are distinct, below `a`, and there
are `a` of them. -/
private def rangeOk (U : List ℕ) (a : ℕ) : Bool :=
  U.all (fun j => decide (U.count j < 2)) && U.all (fun j => decide (j < a)) &&
    decide (U.length = a)

/-- The list `G` holds `a` decisions, each below `c`. -/
private def valuesOk (G : List ℕ) (a c : ℕ) : Bool :=
  decide (G.length = a) && G.all fun g => decide (g < c)

/-- The quadruple `(y₁, y₂, u₁, u₂)` is listed in `Q`. -/
private def hits (Q : List (ℕ × ℕ × ℕ × ℕ)) (y₁ y₂ u₁ u₂ : ℕ) : Bool :=
  Q.any fun q => decide (q.1 = y₁) && decide (q.2.1 = y₂) && decide (q.2.2.1 = u₁) &&
    decide (q.2.2.2 = u₂)

/-- For every pair of observations, the pair of decisions is allowed. -/
private def pairsOk (Q : List (ℕ × ℕ × ℕ × ℕ)) (U₁ G₁ U₂ G₂ : List ℕ) : Bool :=
  decide (U₁.length = G₁.length) && (U₁.zip G₁).all fun p =>
    decide (U₂.length = G₂.length) && (U₂.zip G₂).all fun r => hits Q p.1 r.1 p.2 r.2

/-- The check of a certificate. When an agent has no observation, the condition is vacuous, and
decision rules exist exactly when each agent with an observation has a decision. -/
private def check (i : DistributedSatisficingInstance) (c : Certificate) : Bool :=
  wf i && if decide (i.1 = 0) || decide (i.2.1 = 0) then
      (decide (i.1 = 0) || decide (0 < i.2.2.1)) && (decide (i.2.1 = 0) || decide (0 < i.2.2.2.1))
    else
      rangeOk c.1 i.1 && valuesOk c.2.1 i.1 i.2.2.1 && rangeOk c.2.2.1 i.2.1 &&
        valuesOk c.2.2.2 i.2.1 i.2.2.2.1 && pairsOk i.2.2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2

-- The Boolean is well-formedness.
private theorem wf_iff (i : DistributedSatisficingInstance) : wf i = true ↔ WellFormed i := by
  simp only [wf, WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

-- A list of `a` distinct numbers below `a` lists every number below `a`.
private theorem mem_of_rangeOk {U : List ℕ} {a : ℕ} (h : rangeOk U a = true) {y : ℕ}
    (hy : y < a) : y ∈ U := by
  simp only [rangeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hlt⟩, hlen⟩ := h
  have hnd : U.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro j
    by_cases hj : j ∈ U
    · have := hc j hj
      omega
    · rw [List.count_eq_zero_of_not_mem hj]
      omega
  have hsub : U.toFinset ⊆ Finset.range a := fun j hj =>
    Finset.mem_range.2 (hlt j (List.mem_toFinset.1 hj))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen])
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hy)

/-- **Soundness.** A passing certificate gives a well-formed instance with decision rules. -/
private theorem check_sound {i : DistributedSatisficingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DistributedSatisficingFeasible i := by
  obtain ⟨a, b, cc, d, Q⟩ := i
  obtain ⟨U₁, G₁, U₂, G₂⟩ := c
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hwf, hrest⟩ := h
  refine ⟨(wf_iff _).1 hwf, ?_⟩
  by_cases hdeg : (decide (a = 0) || decide (b = 0)) = true
  · rw [ite_eq_left hdeg] at hrest
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrest hdeg
    refine ⟨fun y => ⟨0, hrest.1.resolve_left (Nat.pos_iff_ne_zero.1 y.pos)⟩,
      fun y => ⟨0, hrest.2.resolve_left (Nat.pos_iff_ne_zero.1 y.pos)⟩, fun yI yII => ?_⟩
    have := yI.2
    have := yII.2
    dsimp only at this
    omega
  · rw [ite_eq_right hdeg] at hrest
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨⟨hr₁, hv₁⟩, hr₂⟩, hv₂⟩, hpairs⟩ := hrest
    simp only [valuesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv₁ hv₂
    have hl₁ : U₁.length = a := by
      simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at hr₁
      exact hr₁.2
    have hl₂ : U₂.length = b := by
      simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at hr₂
      exact hr₂.2
    have hi₁ : ∀ y : Fin a, U₁.idxOf (y : ℕ) < U₁.length := fun y =>
      List.idxOf_lt_length_of_mem (mem_of_rangeOk hr₁ y.2)
    have hi₂ : ∀ y : Fin b, U₂.idxOf (y : ℕ) < U₂.length := fun y =>
      List.idxOf_lt_length_of_mem (mem_of_rangeOk hr₂ y.2)
    have hj₁ : ∀ y : Fin a, U₁.idxOf (y : ℕ) < G₁.length := fun y => by
      have := hi₁ y
      omega
    have hj₂ : ∀ y : Fin b, U₂.idxOf (y : ℕ) < G₂.length := fun y => by
      have := hi₂ y
      omega
    refine ⟨fun y => ⟨G₁[U₁.idxOf (y : ℕ)]'(hj₁ y), hv₁.2 _ (List.getElem_mem _)⟩,
      fun y => ⟨G₂[U₂.idxOf (y : ℕ)]'(hj₂ y), hv₂.2 _ (List.getElem_mem _)⟩,
      fun yI yII => ?_⟩
    simp only [pairsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpairs
    -- The entries of two lists at a common position are a pair of their `zip`.
    have hz : ∀ (l₁ l₂ : List ℕ) (t : ℕ) (h₁ : t < l₁.length) (h₂ : t < l₂.length),
        (l₁[t], l₂[t]) ∈ l₁.zip l₂ := by
      intro l₁ l₂ t h₁ h₂
      have h := List.getElem_mem (l := l₁.zip l₂) (n := t) (by simp [h₁, h₂])
      rwa [List.getElem_zip] at h
    have h₂ := (hpairs.2 _ (hz U₁ G₁ _ (hi₁ yI) (hj₁ yI))).2 _ (hz U₂ G₂ _ (hi₂ yII) (hj₂ yII))
    simp only [hits, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
    obtain ⟨q, hq, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h₂
    rw [List.getElem_idxOf] at h1 h2
    have hq' : q = ((yI : ℕ), (yII : ℕ), G₁[U₁.idxOf (yI : ℕ)]'(hj₁ yI),
        G₂[U₂.idxOf (yII : ℕ)]'(hj₂ yII)) :=
      Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    rw [← hq']
    exact hq

/-- The certificate of decision rules: nothing when an agent has no observation; otherwise the
observations of each agent in increasing order, with the decisions taken on them. -/
private def certOf (i : DistributedSatisficingInstance) (gI : Fin i.1 → Fin i.2.2.1)
    (gII : Fin i.2.1 → Fin i.2.2.2.1) : Certificate :=
  if i.1 = 0 ∨ i.2.1 = 0 then ([], [], [], []) else
    (List.range i.1, (List.range i.1).map (fun y => if h : y < i.1 then (gI ⟨y, h⟩ : ℕ) else 0),
      List.range i.2.1,
      (List.range i.2.1).map (fun y => if h : y < i.2.1 then (gII ⟨y, h⟩ : ℕ) else 0))

-- The numbers below `a`, in increasing order, pass the range check.
private theorem rangeOk_range (a : ℕ) : rangeOk (List.range a) a = true := by
  simp only [rangeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    List.length_range, and_true]
  refine ⟨fun j _ => ?_, fun j hj => hj⟩
  have := List.nodup_iff_count_le_one.1 (List.nodup_range (n := a)) j
  omega

/-- **Completeness.** Decision rules of a well-formed instance give a passing certificate. -/
private theorem check_complete {i : DistributedSatisficingInstance} (hw : WellFormed i)
    {gI : Fin i.1 → Fin i.2.2.1} {gII : Fin i.2.1 → Fin i.2.2.2.1}
    (hg : ∀ (yI : Fin i.1) (yII : Fin i.2.1),
      ((yI : ℕ), (yII : ℕ), (gI yI : ℕ), (gII yII : ℕ)) ∈ i.2.2.2.2) :
    check i (certOf i gI gII) = true := by
  obtain ⟨a, b, cc, d, Q⟩ := i
  dsimp only at gI gII hg hw
  simp only [check, Bool.and_eq_true]
  refine ⟨(wf_iff _).2 hw, ?_⟩
  by_cases hdeg : a = 0 ∨ b = 0
  · have hd : (decide (a = 0) || decide (b = 0)) = true := by simpa using hdeg
    rw [ite_eq_left hd]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Nat.lt_of_le_of_lt (Nat.zero_le _) (gI ⟨0, ha⟩).2)
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · exact Or.inl hb
      · exact Or.inr (Nat.lt_of_le_of_lt (Nat.zero_le _) (gII ⟨0, hb⟩).2)
  · have hd : (decide (a = 0) || decide (b = 0)) = false := by simpa using hdeg
    rw [ite_eq_right (by simp [hd])]
    simp only [certOf, ite_eq_right hdeg, Bool.and_eq_true]
    refine ⟨⟨⟨⟨rangeOk_range a, ?_⟩, rangeOk_range b⟩, ?_⟩, ?_⟩
    · simp only [valuesOk, List.length_map, List.length_range, decide_true, Bool.true_and,
        List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
      rintro _ ⟨y, hy, rfl⟩
      rw [dite_eq_left hy]
      exact (gI ⟨y, hy⟩).2
    · simp only [valuesOk, List.length_map, List.length_range, decide_true, Bool.true_and,
        List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
      rintro _ ⟨y, hy, rfl⟩
      rw [dite_eq_left hy]
      exact (gII ⟨y, hy⟩).2
    · simp only [pairsOk, List.length_map, decide_true, Bool.true_and, List.all_eq_true]
      intro p hp r hr
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
      simp only [List.getElem_zip, List.getElem_range, List.getElem_map, hits, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      have hs' : s < a := by simpa using hs
      have ht' : t < b := by simpa using ht
      refine ⟨_, hg ⟨s, hs'⟩ ⟨t, ht'⟩, ?_⟩
      simp [dite_eq_left hs', dite_eq_left ht']

/-! ### The check on raw bit strings -/

-- The scan that makes a binary payload canonical: copy it, and end it with `true` if it ends
-- with `false`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- The canonical frames of the numbers of a raw list.
private def natsRaw (xs : List Bool) : List Bool := frameMap natStep natFinish none xs

-- A quadruple `q` names observations and decisions in range, read on `delimit x ++ q` for the
-- encoding `x` of an instance `(a, b, c, d, Q)`.
private def quadOkRaw (x q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) < decodeNat (firstFrame x)) &&
    decide (decodeNat (firstFrame (afterFrame q)) < decodeNat (firstFrame (afterFrame x))) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame q))) <
      decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    decide (decodeNat (afterFrame (afterFrame (afterFrame q))) <
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame x)))))

-- The range check of a list `U` against the number in `N`: its entries are distinct and below
-- the number in `N`, and there are that many of them.
private def rangeOkRaw (N U : List Bool) : Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (natsRaw U) [true, true] &&
    allF (fun N v => decide (decodeNat v < decodeNat N)) N U && frameCountEq N U

-- The list `G` holds as many decisions as the number in `A`, each below the number in `C`.
private def valuesOkRaw (A C G : List Bool) : Bool :=
  frameCountEq A G && allF (fun C v => decide (decodeNat v < decodeNat C)) C G

-- The quadruple `q` is `(y₁, y₂, u₁, u₂)`, read on
-- `delimit (delimit (delimit y₁ ++ u₁) ++ (delimit y₂ ++ u₂)) ++ q`.
private def hitRaw (c q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (firstFrame (afterFrame q)) = decodeNat (firstFrame (afterFrame c))) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame q))) =
      decodeNat (afterFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame (afterFrame (afterFrame q))) =
      decodeNat (afterFrame (afterFrame c)))

-- The quadruples of `Q` allow the observation `y₂` with the decision `u₂` together with the
-- observation and decision of `c = delimit (delimit y₁ ++ u₁) ++ Q`, read on
-- `delimit c ++ delimit y₂ ++ u₂`.
private def innerRaw (c y₂ u₂ : List Bool) : Bool :=
  anyF hitRaw (delimit (firstFrame c) ++ (delimit y₂ ++ u₂)) (afterFrame c)

-- Every observation of agent II, with its decision, is allowed together with the observation
-- `y₁` and the decision `u₁`, read on `delimit c ++ delimit y₁ ++ u₁` with
-- `c = delimit (delimit U₂ ++ G₂) ++ Q`.
private def outerRaw (c y₁ u₁ : List Bool) : Bool :=
  all2 innerRaw (delimit (delimit y₁ ++ u₁) ++ afterFrame c) (firstFrame (firstFrame c))
    (afterFrame (firstFrame c))

-- Every pair of observations, with their decisions, is allowed.
private def pairsRaw (Q U₁ G₁ U₂ G₂ : List Bool) : Bool :=
  all2 outerRaw (delimit (delimit U₂ ++ G₂) ++ Q) U₁ G₁

-- The check on a raw instance `x = (a, b, c, d, Q)` and a raw certificate `w = (U₁, G₁, U₂, G₂)`.
private def checkRaw (x w : List Bool) : Bool :=
  allF quadOkRaw x (afterFrame (afterFrame (afterFrame (afterFrame x)))) &&
    if (firstFrame x).isEmpty || (firstFrame (afterFrame x)).isEmpty then
      ((firstFrame x).isEmpty || !(firstFrame (afterFrame (afterFrame x))).isEmpty) &&
        ((firstFrame (afterFrame x)).isEmpty ||
          !(firstFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty)
    else
      rangeOkRaw (firstFrame x) (firstFrame w) &&
        valuesOkRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x)))
          (firstFrame (afterFrame w)) &&
        rangeOkRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w))) &&
        valuesOkRaw (firstFrame (afterFrame x))
          (firstFrame (afterFrame (afterFrame (afterFrame x))))
          (afterFrame (afterFrame (afterFrame w))) &&
        pairsRaw (afterFrame (afterFrame (afterFrame (afterFrame x)))) (firstFrame w)
          (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
          (afterFrame (afterFrame (afterFrame w)))

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DistributedSatisficingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- The number in a payload is zero exactly when the payload is empty: the Boolean form of the
-- public `Cslib.Complexity.Karp.EqualCardinalityPartition.decodeNat_pos_iff`, whose module is
-- outside this module's imports.
private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp [this]

-- A raw list that decodes is the frames of payloads that decode to its elements.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The scan on every frame of a raw list of numbers gives the frames of their canonical codes.
private theorem natsRaw_eq {r : List Bool} {as : List ℕ} (h : bitDecode r = some as) :
    natsRaw r = ((as.map encodeNat).map delimit).flatten := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  rw [natsRaw, frameMap_frames]
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at ih ⊢
    simp only [List.map_cons, List.flatten_cons, ih, decodeNat_eq_of_decode hp]

-- On the frames of the canonical codes of a list of numbers, the multiplicity check says that
-- each entry occurs fewer than twice.
private theorem countCheck_codes (τ : List ℕ) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
        ((τ.map encodeNat).map delimit).flatten [true, true] =
      τ.all fun t => decide (τ.count t < 2) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun t _ => ?_
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

private theorem rangeOkRaw_eq {N U : List Bool} {us : List ℕ} (hU : bitDecode U = some us) :
    rangeOkRaw N U = rangeOk us (decodeNat N) := by
  rw [rangeOkRaw, rangeOk, natsRaw_eq hU, countCheck_codes, frameCountEq_decode hU,
    allF_decode (Q := fun j => decide (j < decodeNat N)) hU (fun v j hv => by
      rw [decodeNat_eq_of_decode hv])]

private theorem valuesOkRaw_eq {A C G : List Bool} {gs : List ℕ} (hG : bitDecode G = some gs) :
    valuesOkRaw A C G = valuesOk gs (decodeNat A) (decodeNat C) := by
  rw [valuesOkRaw, valuesOk, frameCountEq_decode hG,
    allF_decode (Q := fun g => decide (g < decodeNat C)) hG (fun v g hv => by
      rw [decodeNat_eq_of_decode hv])]

private theorem pairsRaw_eq {Qr U₁r G₁r U₂r G₂r : List Bool} {Q : List (ℕ × ℕ × ℕ × ℕ)}
    {U₁ G₁ U₂ G₂ : List ℕ} (hQ : bitDecode Qr = some Q) (hU₁ : bitDecode U₁r = some U₁)
    (hG₁ : bitDecode G₁r = some G₁) (hU₂ : bitDecode U₂r = some U₂)
    (hG₂ : bitDecode G₂r = some G₂) :
    pairsRaw Qr U₁r G₁r U₂r G₂r = pairsOk Q U₁ G₁ U₂ G₂ := by
  rw [pairsRaw, pairsOk, all2_decode (Q := fun y₁ u₁ => decide (U₂.length = G₂.length) &&
    (U₂.zip G₂).all fun r => hits Q y₁ r.1 u₁ r.2) hU₁ hG₁]
  intro y₁r u₁r y₁ u₁ hy₁ hu₁
  rw [outerRaw, firstFrame_delimit, firstFrame_delimit, afterFrame_delimit, afterFrame_delimit,
    all2_decode (Q := fun y₂ u₂ => hits Q y₁ y₂ u₁ u₂) hU₂ hG₂]
  intro y₂r u₂r y₂ u₂ hy₂ hu₂
  rw [innerRaw, firstFrame_delimit, afterFrame_delimit, hits, anyF_decode hQ]
  intro qr t hq
  obtain ⟨t₁, t₂, t₃, t₄⟩ := t
  obtain ⟨e₁, hq₁⟩ := decode_pair_fields hq
  obtain ⟨e₂, hq₂⟩ := decode_pair_fields hq₁
  obtain ⟨e₃, e₄⟩ := decode_pair_fields hq₂
  simp only [hitRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode e₁,
    decodeNat_eq_of_decode e₂, decodeNat_eq_of_decode e₃, decodeNat_eq_of_decode e₄,
    decodeNat_eq_of_decode hy₁, decodeNat_eq_of_decode hu₁, decodeNat_eq_of_decode hy₂,
    decodeNat_eq_of_decode hu₂]

private theorem wfRaw_eq {x : List Bool} {a b c d : ℕ} {Q : List (ℕ × ℕ × ℕ × ℕ)}
    (ha : bitDecode (firstFrame x) = some a) (hb : bitDecode (firstFrame (afterFrame x)) = some b)
    (hc : bitDecode (firstFrame (afterFrame (afterFrame x))) = some c)
    (hd : bitDecode (firstFrame (afterFrame (afterFrame (afterFrame x)))) = some d)
    (hQ : bitDecode (afterFrame (afterFrame (afterFrame (afterFrame x)))) = some Q) :
    allF quadOkRaw x (afterFrame (afterFrame (afterFrame (afterFrame x)))) =
      wf (a, b, c, d, Q) := by
  rw [wf, allF_decode hQ]
  intro qr t hq
  obtain ⟨t₁, t₂, t₃, t₄⟩ := t
  obtain ⟨e₁, hq₁⟩ := decode_pair_fields hq
  obtain ⟨e₂, hq₂⟩ := decode_pair_fields hq₁
  obtain ⟨e₃, e₄⟩ := decode_pair_fields hq₂
  simp only [quadOkRaw, decodeNat_eq_of_decode e₁, decodeNat_eq_of_decode e₂,
    decodeNat_eq_of_decode e₃, decodeNat_eq_of_decode e₄, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hc, decodeNat_eq_of_decode hd]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : DistributedSatisficingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨a, b, cc, d, Q⟩ := i
  obtain ⟨U₁, G₁, U₂, G₂⟩ := c
  obtain ⟨ha, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hb, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hd, hQ⟩ := decode_pair_fields hx₃
  obtain ⟨hU₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hG₁, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hU₂, hG₂⟩ := decode_pair_fields hw₂
  rw [checkRaw, check, wfRaw_eq ha hb hc hd hQ, isEmpty_eq, isEmpty_eq, isEmpty_eq, isEmpty_eq,
    rangeOkRaw_eq hU₁, rangeOkRaw_eq hU₂, valuesOkRaw_eq hG₁, valuesOkRaw_eq hG₂,
    pairsRaw_eq hQ hU₁ hG₁ hU₂ hG₂, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb,
    decodeNat_eq_of_decode hc, decodeNat_eq_of_decode hd]
  congr 2
  simp [Nat.pos_iff_ne_zero]

private theorem verify_of_decode {x w : List Bool} {i : DistributedSatisficingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DistributedSatisficingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyRangeOk {N U : List Bool → List Bool} (hN : IsPolyTime N)
    (hU : IsPolyTime U) : IsPolyTime fun s => rangeOkRaw (N s) (U s) := by
  have hCount : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (natsRaw (U s))
        [true, true] :=
    (polyPair (hU.comp (polyFrameMap natStep natFinish none))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and hCount
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hN hU)) (polyFrameCountEq hN hU)

private theorem polyValuesOk {A C G : List Bool → List Bool} (hA : IsPolyTime A)
    (hC : IsPolyTime C) (hG : IsPolyTime G) :
    IsPolyTime fun s => valuesOkRaw (A s) (C s) (G s) :=
  combine Bool.and (polyFrameCountEq hA hG)
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hC hG)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The first four frames of a bit string, and what follows the third and the fourth.
  have h₂ : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have h₃ : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have h₄ : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame s))) :=
    ((hA.comp hA).comp hA).comp hF
  have t₃ : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have t₄ : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame s))) :=
    ((hA.comp hA).comp hA).comp hA
  have hQuad : IsPolyTime fun s => quadOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt h₂ (hF.comp hF)) (polyNatLt h₃ (hF.comp h₂)))
      (polyNatLt h₄ (hF.comp h₃))) (polyNatLt t₄ (hF.comp h₄))
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq h₂ ((hF.comp hF).comp hF))
      (polyNatEq h₃ (hF.comp h₂)))
      (polyNatEq h₄ ((hF.comp hF).comp hA)))
      (polyNatEq t₄ ((hF.comp hA).comp hA))
  have hInner : IsPolyTime fun s =>
      innerRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hHit (polyPack (hF.comp hF) (polyPack (hA.comp hF) (hA.comp hA))) (hF.comp hA)
  have hOuter : IsPolyTime fun s =>
      outerRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hInner (polyPack (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hA))
      ((hF.comp hF).comp hF) ((hF.comp hF).comp hA)
  have hPairs {Q U₁ G₁ U₂ G₂ : List Bool → List Bool} (hQ : IsPolyTime Q) (hU₁ : IsPolyTime U₁)
      (hG₁ : IsPolyTime G₁) (hU₂ : IsPolyTime U₂) (hG₂ : IsPolyTime G₂) :
      IsPolyTime fun s => pairsRaw (Q s) (U₁ s) (G₁ s) (U₂ s) (G₂ s) :=
    polyAll2 hOuter (polyPack (polyPack hU₂ hG₂) hQ) hU₁ hG₁
  have hE := polyIsEmpty
  have hcond : IsPolyTime fun s =>
      (firstFrame (X s)).isEmpty || (firstFrame (afterFrame (X s))).isEmpty :=
    combine Bool.or ((hX.comp hF).comp hE) ((hX.comp h₂).comp hE)
  have hdeg : IsPolyTime fun s =>
      ((firstFrame (X s)).isEmpty || !(firstFrame (afterFrame (afterFrame (X s)))).isEmpty) &&
        ((firstFrame (afterFrame (X s))).isEmpty ||
          !(firstFrame (afterFrame (afterFrame (afterFrame (X s))))).isEmpty) :=
    combine Bool.and (combine Bool.or ((hX.comp hF).comp hE) (polyNotB ((hX.comp h₃).comp hE)))
      (combine Bool.or ((hX.comp h₂).comp hE) (polyNotB ((hX.comp h₄).comp hE)))
  have hmain : IsPolyTime fun s =>
      rangeOkRaw (firstFrame (X s)) (firstFrame (W s)) &&
        valuesOkRaw (firstFrame (X s)) (firstFrame (afterFrame (afterFrame (X s))))
          (firstFrame (afterFrame (W s))) &&
        rangeOkRaw (firstFrame (afterFrame (X s))) (firstFrame (afterFrame (afterFrame (W s)))) &&
        valuesOkRaw (firstFrame (afterFrame (X s)))
          (firstFrame (afterFrame (afterFrame (afterFrame (X s)))))
          (afterFrame (afterFrame (afterFrame (W s)))) &&
        pairsRaw (afterFrame (afterFrame (afterFrame (afterFrame (X s))))) (firstFrame (W s))
          (firstFrame (afterFrame (W s))) (firstFrame (afterFrame (afterFrame (W s))))
          (afterFrame (afterFrame (afterFrame (W s)))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyRangeOk (hX.comp hF) (hW.comp hF))
      (polyValuesOk (hX.comp hF) (hX.comp h₃) (hW.comp h₂)))
      (polyRangeOk (hX.comp h₂) (hW.comp h₃)))
      (polyValuesOk (hX.comp h₂) (hX.comp h₄) (hW.comp t₃)))
      (hPairs (hX.comp t₄) (hW.comp hF) (hW.comp h₂) (hW.comp h₃) (hW.comp t₃))
  exact combine Bool.and (polyAllF hQuad hX (hX.comp t₄)) (polyIteB hcond hdeg hmain)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DistributedSatisficingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
        (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- With observations for agent II, each observation of agent I appears in its own quadruple.
private theorem card_le_length {a b c d : ℕ} {Q : List (ℕ × ℕ × ℕ × ℕ)} {gI : Fin a → Fin c}
    {gII : Fin b → Fin d} (hg : ∀ (yI : Fin a) (yII : Fin b),
      ((yI : ℕ), (yII : ℕ), (gI yI : ℕ), (gII yII : ℕ)) ∈ Q) (hb : 0 < b) : a ≤ Q.length := by
  have hnd : ((List.finRange a).map fun y : Fin a =>
      ((y : ℕ), 0, (gI y : ℕ), (gII ⟨0, hb⟩ : ℕ))).Nodup :=
    (List.nodup_finRange a).map fun y z h => Fin.ext (congrArg Prod.fst h)
  have := (hnd.subperm fun q hq => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    exact hg y ⟨0, hb⟩).length_le
  simpa using this

-- Symmetrically for the observations of agent II.
private theorem card_le_length' {a b c d : ℕ} {Q : List (ℕ × ℕ × ℕ × ℕ)} {gI : Fin a → Fin c}
    {gII : Fin b → Fin d} (hg : ∀ (yI : Fin a) (yII : Fin b),
      ((yI : ℕ), (yII : ℕ), (gI yI : ℕ), (gII yII : ℕ)) ∈ Q) (ha : 0 < a) : b ≤ Q.length := by
  have hnd : ((List.finRange b).map fun y : Fin b =>
      (0, (y : ℕ), (gI ⟨0, ha⟩ : ℕ), (gII y : ℕ))).Nodup :=
    (List.nodup_finRange b).map fun y z h => Fin.ext (congrArg (fun q => q.2.1) h)
  have := (hnd.subperm fun q hq => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    exact hg ⟨0, ha⟩ y).length_le
  simpa using this

/-- The certificate of decision rules has at most `24 (|x| + 1)²` bits on an encoding `x` of the
instance. -/
private theorem length_certOf_le {x : List Bool} {i : DistributedSatisficingInstance}
    (hx : bitDecode x = some i) {gI : Fin i.1 → Fin i.2.2.1} {gII : Fin i.2.1 → Fin i.2.2.2.1}
    (hg : ∀ (yI : Fin i.1) (yII : Fin i.2.1),
      ((yI : ℕ), (yII : ℕ), (gI yI : ℕ), (gII yII : ℕ)) ∈ i.2.2.2.2) :
    (bitEncode (certOf i gI gII)).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨a, b, cc, d, Q⟩ := i
  dsimp only at gI gII hg
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hd, hQ⟩ := decode_pair_fields hx₃
  -- The list of quadruples and the two numbers of decisions are read on parts of `x`.
  have e₁ := length_afterFrame_le x
  have e₂ := length_afterFrame_le (afterFrame x)
  have e₃ := length_frames (afterFrame (afterFrame x))
  have e₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  have hQl : Q.length ≤ x.length := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hQ
    omega
  have hcs : cc.size ≤ x.length + 1 := by
    have := size_decodeNat_le (firstFrame (afterFrame (afterFrame x)))
    rw [decodeNat_eq_of_decode hc] at this
    omega
  have hds : d.size ≤ x.length + 1 := by
    have := size_decodeNat_le (firstFrame (afterFrame (afterFrame (afterFrame x))))
    rw [decodeNat_eq_of_decode hd] at this
    omega
  set Y := x.length + 1 with hY
  by_cases hdeg : a = 0 ∨ b = 0
  · simp only [certOf, ite_eq_left hdeg]
    change (delimit (bitEncode ([] : List ℕ)) ++ (delimit (bitEncode ([] : List ℕ)) ++
      (delimit (bitEncode ([] : List ℕ)) ++ bitEncode ([] : List ℕ)))).length ≤ _
    simp only [List.length_append, length_delimit]
    have : 1 ≤ Y := by omega
    change 2 * 0 + 1 + (2 * 0 + 1 + (2 * 0 + 1 + 0)) ≤ _
    nlinarith
  · have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have hal := card_le_length hg hb
    have hbl := card_le_length' hg ha
    simp only [certOf, ite_eq_right hdeg]
    set f := fun y => if h : y < a then (gI ⟨y, h⟩ : ℕ) else 0 with hf
    set g := fun y => if h : y < b then (gII ⟨y, h⟩ : ℕ) else 0 with hg'
    have hrange : ∀ n, n ≤ x.length → ∀ j ∈ List.range n, j.size ≤ Y := fun n hn j hj =>
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by have := List.mem_range.1 hj; omega)
    have hfs : ∀ v ∈ (List.range a).map f, v.size ≤ Y := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      have hy' := List.mem_range.1 hy
      simp only [hf, dite_eq_left hy']
      exact (Nat.size_le_size (gI ⟨y, hy'⟩).2.le).trans hcs
    have hgs : ∀ v ∈ (List.range b).map g, v.size ≤ Y := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      have hy' := List.mem_range.1 hy
      simp only [hg', dite_eq_left hy']
      exact (Nat.size_le_size (gII ⟨y, hy'⟩).2.le).trans hds
    have e₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y
      (hrange a (by omega))
    have e₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y hfs
    have e₃ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y
      (hrange b (by omega))
    have e₄ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y hgs
    simp only [List.length_range, List.length_map] at e₁ e₂ e₃ e₄
    change (delimit (bitEncode (List.range a)) ++ (delimit (bitEncode ((List.range a).map f)) ++
      (delimit (bitEncode (List.range b)) ++ bitEncode ((List.range b).map g)))).length ≤ _
    simp only [List.length_append, length_delimit]
    have hA : a * (2 * Y + 1) ≤ Y * (2 * Y + 1) := Nat.mul_le_mul_right _ (by omega)
    have hB : b * (2 * Y + 1) ≤ Y * (2 * Y + 1) := Nat.mul_le_mul_right _ (by omega)
    have hpoly : 7 * (Y * (2 * Y + 1)) + 3 ≤ 24 * Y ^ 2 := by
      have hY1 : 1 ≤ Y := by omega
      nlinarith
    omega

/-- **ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem distributedSatisficing_mem_NP :
    distributedSatisficingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DistributedSatisficingInstance) x with
  | none =>
    simp [distributedSatisficingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [distributedSatisficingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, gI, gII, hg⟩
      refine ⟨bitEncode (certOf i gI gII), ?_, ?_⟩
      · simpa using length_certOf_le hx hg
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hwf hg
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing
