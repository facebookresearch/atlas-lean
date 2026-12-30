/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DODGSON SCORE belongs to NP

Source:
J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "Voting schemes for which it can be difficult
to tell who won the election", Social Choice and Welfare 6 (1989), 157-165,
doi:10.1007/BF00303169;
E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Exact analysis of Dodgson elections: Lewis
Carroll's 1876 voting system is complete for parallel access to NP", Journal of the ACM 44
(1997), 806-825, doi:10.1145/268999.269002 (arXiv:cs/9907036), Section 3 (the decision problem
DodgsonScore and its NP-completeness, due to Bartholdi, Tovey and Trick).
-/
module

public import CSLibExt.Complexity.NPComplete.DodgsonScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# DODGSON SCORE belongs to NP

A certificate gives, for each voter in order, a run of switches in the voter's list: the number of
switches, the list after them, and for each switch its position `p`, the position `p + 1` and the
list after it. It also gives, for each candidate `d`, the numbers of voters whose final lists rank
`c` before `d` and `d` before `c`, and the number of switches that the bound `k` leaves unused.
The check `check i w` asks that the instance `(m, c, V, k)` is well formed, that each switch of a
voter's run exchanges the entries of the voter's current list at its two positions, that the
numbers of switches and the unused number add up to `k`, and that for every candidate `d ≠ c` the
voters ranking `c` before `d` outnumber those ranking `d` before `c`; without voters it asks
`m = 1`, as `c` then has no other candidate to beat.

* `check_sound`: a passing certificate gives a well-formed instance and at most `k` switches, the
  runs voter after voter, that make `c` a Condorcet winner. `isCondorcetWinner_iff` reads the
  Condorcet winners of profiles of permutations through these counts.
* `exists_positions`, `check_certOf`, `length_certOf`: switches that make `c` a Condorcet winner
  can be taken voter by voter: the switches themselves when they are at most `m |V|`, and
  otherwise those moving `c` to the top of every voter's list. Their certificate passes and has at
  most `bound |x|` bits on an encoding `x` of the instance.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates it
  to `check`. Additions and counts go through the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck`, a count as the sum of the ones a mask selects, and
  repeated entries of a voter's list through
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`. Two loops of this module are bounded
  iterations (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) of steps built from the maps of
  `FrameLoop`: a concatenated map over frames (`mapCat`) and the run of a voter's switches
  (`runStep`).
* `dodgsonScore_mem_NP`: DODGSON SCORE belongs to NP.

`decodeNat_eq_of_decode`, `verify` (with its docstring), `verify_of_decode`,
`verify_of_decode_none_left` and `verify_of_decode_none_right` are copies of the private
declarations of these names in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, with
this problem's types, and the `verify` item above, `polyVerify` and the outline of the proof of
`dodgsonScore_mem_NP` are adapted from that module. `frames_of_decodeList` is the forward direction
of the private `bitDecode_list_iff` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, that is,
the private `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`
followed by `blocks_decode_sound`. The end of `countCheck_normFrames` is adapted from the private
`canon_iff` of `KAnonymityMemNP`, and the SUBSET-SUM instances of `countRaw`, `succRaw` and
`sum_eq` follow its private `guardSS`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DodgsonScore

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### Switches -/

private theorem length_switchAt (l : List ℕ) (p : ℕ) : (switchAt l p).length = l.length := by
  simp [switchAt]

private theorem getD_switchAt {l : List ℕ} {p : ℕ} (hp : p + 1 < l.length) (q : ℕ) :
    (switchAt l p).getD q 0 =
      if q = p then l.getD (p + 1) 0 else if q = p + 1 then l.getD p 0 else l.getD q 0 := by
  simp only [switchAt, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h₁ : q = p + 1
  · subst h₁
    simp [hp]
  · by_cases h₂ : q = p
    · subst h₂
      simp [show q < l.length by omega]
    · simp [Ne.symm h₁, Ne.symm h₂, h₁, h₂]

private theorem switchAt_append (A B : List ℕ) (x y : ℕ) :
    switchAt (A ++ x :: y :: B) A.length = A ++ y :: x :: B := by
  have h₁ : (A ++ x :: y :: B).getD (A.length + 1) 0 = y := by
    simp [List.getD_eq_getElem?_getD]
  have h₂ : (A ++ x :: y :: B).getD A.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]
  rw [switchAt, h₁, h₂]
  simp [List.set_append_right]

private theorem perm_switchAt {l : List ℕ} {p : ℕ} (hp : p + 1 < l.length) :
    (switchAt l p).Perm l := by
  have h₀ : p < l.length := by omega
  simpa [switchAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem h₀] using List.set_set_perm h₀ hp

/-- The switches at positions `|A| - 1, …, 1, 0` move the entry after `A` to the front. -/
private theorem foldl_switchAt_moveTop (A : List ℕ) (c : ℕ) (B : List ℕ) :
    (List.range A.length).reverse.foldl switchAt (A ++ c :: B) = c :: (A ++ B) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => rfl
  | append_singleton A a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldl_cons, List.append_assoc,
      List.singleton_append, switchAt_append, ih]
    simp

/-! ### Switch sequences voter by voter -/

-- The positions of the switches of `S` in voter `v`'s list, in order.
private def positionsOf (S : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (S.filter fun s => decide (s.1 = v)).map (·.2)

private theorem getD_applySwitch {V : List (List ℕ)} {s : ℕ × ℕ} (hs : s.1 < V.length)
    (v : ℕ) : (applySwitch V s).getD v [] =
      if s.1 = v then switchAt (V.getD v []) s.2 else V.getD v [] := by
  simp only [applySwitch, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h
  · subst h
    simp [hs]
  · rfl

/-- The switches of `S` act on each voter's list separately. -/
private theorem foldl_applySwitch : ∀ (S : List (ℕ × ℕ)) (V : List (List ℕ)),
    (∀ s ∈ S, s.1 < V.length) →
      (S.foldl applySwitch V).length = V.length ∧
        ∀ v, (S.foldl applySwitch V).getD v [] = (positionsOf S v).foldl switchAt (V.getD v [])
  | [], V, _ => ⟨rfl, fun _ => rfl⟩
  | s :: S, V, hS => by
    have hs := hS s (List.mem_cons_self ..)
    have hlen : (applySwitch V s).length = V.length := by simp [applySwitch]
    obtain ⟨ih₁, ih₂⟩ := foldl_applySwitch S (applySwitch V s)
      (fun t ht => hlen ▸ hS t (List.mem_cons_of_mem _ ht))
    refine ⟨by rw [List.foldl_cons, ih₁, hlen], fun v => ?_⟩
    rw [List.foldl_cons, ih₂, getD_applySwitch hs]
    by_cases h : s.1 = v
    · simp [positionsOf, h]
    · simp [positionsOf, h]

private theorem positionsOf_append (S T : List (ℕ × ℕ)) (v : ℕ) :
    positionsOf (S ++ T) v = positionsOf S v ++ positionsOf T v := by
  simp [positionsOf]

-- The switch sequence that applies, in voter `v`'s list, the switches at the positions `P[v]`.
private def ofPositions (P : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range P.length).flatMap fun v => (P.getD v []).map fun p => (v, p)

private theorem positionsOf_ofPositions (P : List (List ℕ)) (v : ℕ) :
    positionsOf (ofPositions P) v = P.getD v [] := by
  suffices h : ∀ n ≤ P.length, positionsOf ((List.range n).flatMap fun u =>
      (P.getD u []).map fun p => (u, p)) v = if v < n then P.getD v [] else [] by
    rw [ofPositions, h _ le_rfl]
    split_ifs with hv
    · rfl
    · have : P[v]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, this]
  intro n hn
  induction n with
  | zero => simp [positionsOf]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, positionsOf_append, ih (by omega)]
    by_cases h : n = v
    · subst h
      simp [positionsOf, List.filter_map, Function.comp_def]
    · have : positionsOf ((P.getD n []).map fun p => (n, p)) v = [] := by
        simp [positionsOf, List.filter_map, Function.comp_def, h]
      rw [List.flatMap_singleton, this, List.append_nil]
      split_ifs <;> first | rfl | omega

private theorem length_ofPositions (P : List (List ℕ)) :
    (ofPositions P).length = (P.map List.length).sum := by
  rw [ofPositions, List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₁)]

private theorem sum_length_positionsOf : ∀ (S : List (ℕ × ℕ)) (n : ℕ), (∀ s ∈ S, s.1 < n) →
    ((List.range n).map fun v => (positionsOf S v).length).sum = S.length
  | [], n, _ => by simp [positionsOf]
  | s :: S, n, hS => by
    have ih := sum_length_positionsOf S n fun t ht => hS t (List.mem_cons_of_mem _ ht)
    have hs := hS s (List.mem_cons_self ..)
    have e : (fun v => (positionsOf (s :: S) v).length) =
        fun v => (if s.1 = v then 1 else 0) + (positionsOf S v).length := by
      funext v
      by_cases h : s.1 = v <;> simp [positionsOf, h, Nat.add_comm]
    have hone : ∀ k, ((List.range k).map fun v => if s.1 = v then 1 else 0).sum =
        if s.1 < k then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk]
        by_cases h₁ : s.1 < k
        · simp [h₁, show s.1 < k + 1 by omega, show s.1 ≠ k by omega]
        · by_cases h₂ : s.1 = k
          · simp [h₂]
          · simp [h₁, h₂, show ¬ s.1 < k + 1 by omega]
    rw [e, List.sum_map_add, ih, List.length_cons, Nat.add_comm, hone]
    simp [hs]

/-! ### Condorcet winners of profiles of permutations -/

private theorem perm_range_iff {m : ℕ} {l : List ℕ} :
    l.Perm (List.range m) ↔ l.length = m ∧ (∀ a ∈ l, a < m) ∧ l.Nodup := by
  constructor
  · intro h
    refine ⟨by simpa using h.length_eq, fun a ha => List.mem_range.mp (h.subset ha),
      h.nodup_iff.mpr List.nodup_range⟩
  · rintro ⟨hl, ha, hn⟩
    exact (hn.subperm fun a h => List.mem_range.mpr (ha a h)).perm_of_length_le (by simp [hl])

private theorem perm_foldl_switchAt {m : ℕ} : ∀ {l : List ℕ} (P : List ℕ),
    l.Perm (List.range m) → (∀ p ∈ P, p + 1 < m) → (P.foldl switchAt l).Perm (List.range m)
  | _, [], hl, _ => hl
  | l, p :: P, hl, hP => by
    have hp := hP p (List.mem_cons_self ..)
    have hlen : l.length = m := by simpa using hl.length_eq
    exact perm_foldl_switchAt P ((perm_switchAt (by omega)).trans hl)
      fun q hq => hP q (List.mem_cons_of_mem _ hq)

/-- A profile of permutations of the candidates has `c` as Condorcet winner exactly when, for every
other candidate `d`, more than half of the voters rank `c` before `d`. -/
private theorem isCondorcetWinner_iff {m c : ℕ} {F : List (List ℕ)}
    (hF : ∀ l ∈ F, l.Perm (List.range m)) (hc : c < m) :
    IsCondorcetWinner m F c ↔
      ∀ d < m, d ≠ c → F.length < 2 * F.countP fun l => decide (l.idxOf c < l.idxOf d) := by
  have hmem : ∀ (v : Fin F.length) (a : Fin m), a.1 ∈ F.get v := fun v a =>
    (hF _ (List.get_mem F v)).mem_iff.mpr (List.mem_range.mpr a.2)
  have hcard : ∀ (R : Profile (Fin m) (Fin F.length))
      (_ : ∀ v a b, (R v).lt a b ↔ (F.get v).idxOf a.1 < (F.get v).idxOf b.1) (a d : Fin m),
      (supporters R a d).card = F.countP fun l => decide (l.idxOf a.1 < l.idxOf d.1) := by
    intro R hR a d
    have hc := List.countP_ofFn F.get fun l => decide (l.idxOf a.1 < l.idxOf d.1)
    rw [List.ofFn_get] at hc
    rw [hc]
    congr 1
    ext v
    simp [supporters, hR]
  constructor
  · rintro ⟨R, hR, hwin⟩ d hd hdc
    have h := hwin ⟨c, hc⟩ ⟨d, hd⟩ rfl fun e => hdc (congrArg Fin.val e)
    unfold MajorityPrefers at h
    rwa [Fintype.card_fin, hcard R hR] at h
  · intro h
    refine ⟨fun v => MathlibExt.Order.StrictTotalOrder.mk
      (fun a b => (F.get v).idxOf a.1 < (F.get v).idxOf b.1) (fun _ => Nat.lt_irrefl _)
      (fun h₁ h₂ => Nat.lt_trans h₁ h₂) (fun {a b} hab => ?_), fun _ _ _ => Iff.rfl, ?_⟩
    · have hne : (F.get v).idxOf a.1 ≠ (F.get v).idxOf b.1 := fun e =>
        hab (Fin.ext ((List.idxOf_inj (hmem v a)).mp e))
      omega
    · intro a d ha hda
      unfold MajorityPrefers
      rw [Fintype.card_fin, hcard _ (fun _ _ _ => Iff.rfl), ha]
      exact h d.1 d.2 fun e => hda (Fin.ext (e.trans ha.symm))

-- `a` comes before `b` in `F`, read through the positions listed in `dom`.
private def precedes (dom F : List ℕ) (a b : ℕ) : Bool :=
  dom.any fun q => decide (F.getD q 0 = a) && dom.all fun q' => !decide (F.getD q' 0 = b) ||
    decide (q < q')

private theorem precedes_eq {m : ℕ} {dom F : List ℕ} (hdom : dom.Perm (List.range m))
    (hF : F.Perm (List.range m)) {a b : ℕ} (ha : a < m) (hb : b < m) :
    precedes dom F a b = decide (F.idxOf a < F.idxOf b) := by
  have hlen : F.length = m := by simpa using hF.length_eq
  have hnd : F.Nodup := hF.nodup_iff.mpr List.nodup_range
  have hdm : ∀ q, q ∈ dom ↔ q < m := fun q => by rw [hdom.mem_iff, List.mem_range]
  have haF : a ∈ F := hF.mem_iff.mpr (List.mem_range.mpr ha)
  have hbF : b ∈ F := hF.mem_iff.mpr (List.mem_range.mpr hb)
  have hia := List.idxOf_lt_length_iff.mpr haF
  have hib := List.idxOf_lt_length_iff.mpr hbF
  -- the position of an entry is its index
  have hpos : ∀ {x q}, x ∈ F → q < m → (F.getD q 0 = x ↔ q = F.idxOf x) := by
    intro x q hx hq
    have hix := List.idxOf_lt_length_iff.mpr hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    constructor
    · intro e
      have e' : F[q] = F[F.idxOf x] := e.trans (List.getElem_idxOf hix).symm
      exact (hnd.getElem_inj_iff).mp e'
    · rintro rfl
      exact List.getElem_idxOf hix
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [precedes, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨q, hq, hqa, hall⟩
    have hq' := (hdm q).mp hq
    have e := (hpos haF hq').mp hqa
    have := hall (F.idxOf b) ((hdm _).mpr (by omega))
    rcases this with h | h
    · exact absurd ((hpos hbF (by omega)).mpr rfl) h
    · omega
  · intro hlt
    refine ⟨F.idxOf a, (hdm _).mpr (by omega), (hpos haF (by omega)).mpr rfl, fun q' hq' => ?_⟩
    by_cases e : F.getD q' 0 = b
    · right
      rw [(hpos hbF ((hdm q').mp hq')).mp e]
      exact hlt
    · exact Or.inl e

/-! ### The check on decoded instances -/

/-- A step of a voter's certificate: a position `p`, the position `p + 1`, and the voter's list
after the switch of these two positions. -/
private abbrev Step := ℕ × ℕ × List ℕ

/-- A voter's certificate: the number of its steps, the voter's list after them, and the steps. -/
private abbrev VoterCert := ℕ × List ℕ × List Step

/-- The certificate: a certificate for each voter, in the order of the voters; for each candidate
`d`, at index `d`, the number of voters whose final list ranks `c` before `d` and the number that
rank `d` before `c`; and the number of switches that the bound `k` leaves unused. -/
private abbrev Certificate := List VoterCert × List (ℕ × ℕ) × ℕ

-- The list `st.2.2` is the list `L` of length `m` with the positions `st.1` and `st.2.1 = st.1 + 1`
-- exchanged, read at the positions listed in `dom`.
private def stepOk (m : ℕ) (dom L : List ℕ) (st : Step) : Bool :=
  decide (st.2.1 = st.1 + 1) && decide (st.2.1 < m) && decide (st.2.2.length = m) &&
    dom.all fun q => decide (st.2.2.getD q 0 =
      if q = st.1 then L.getD st.2.1 0 else if q = st.2.1 then L.getD st.1 0 else L.getD q 0)

-- The steps from the list `L`: whether each of them is a switch, and the last list.
private def runSteps (m : ℕ) (dom : List ℕ) : List ℕ → List Step → Bool × List ℕ
  | L, [] => (true, L)
  | L, st :: R => (stepOk m dom L st && (runSteps m dom st.2.2 R).1, (runSteps m dom st.2.2 R).2)

-- A voter's certificate for the voter's list `l`.
private def voterOk (m : ℕ) (l : List ℕ) (w : VoterCert) : Bool :=
  decide (w.2.2.length = w.1) && (runSteps m l l w.2.2).1 &&
    decide ((runSteps m l l w.2.2).2 = w.2.1)

-- The counts `n` of the voters that rank `c` before `d` and `d` before `c` in their final lists,
-- with more of the former.
private def countsOk (W : List VoterCert) (dom : List ℕ) (c d : ℕ) (n : ℕ × ℕ) : Bool :=
  decide ((W.map fun w => precedes dom w.2.1 c d).count true = n.1) &&
    decide ((W.map fun w => precedes dom w.2.1 d c).count true = n.2) && decide (n.2 < n.1)

-- `c` beats every other candidate in the final lists; without voters, it has no other candidate.
private def condorcetOk (m c : ℕ) (V : List (List ℕ)) (W : List VoterCert)
    (C : List (ℕ × ℕ)) : Bool :=
  match V with
  | [] => decide (m = 1)
  | l₀ :: _ => l₀.all fun d => decide (d = c) || countsOk W l₀ c d (C.getD d (0, 0))

/-- The check of a certificate against a decoded instance `(m, c, V, k)`. -/
private def check (i : DodgsonScoreInstance) (w : Certificate) : Bool :=
  decide (i.2.1 < i.1) && decide (0 < i.2.2.2) &&
    (i.2.2.1.all fun l => decide (l.length = i.1) && l.all (fun a => decide (a < i.1)) &&
      decide l.Nodup) &&
    (decide (i.2.2.1.length = w.1.length) &&
      (i.2.2.1.zip w.1).all fun p => voterOk i.1 p.1 p.2) &&
    decide ((w.1.map (·.1)).sum + w.2.2 = i.2.2.2) && condorcetOk i.1 i.2.1 i.2.2.1 w.1 w.2.1

/-! ### Soundness -/

private theorem eq_of_getD {α : Type} {l₁ l₂ : List α} (d : α) (h : l₁.length = l₂.length)
    (h' : ∀ q < l₁.length, l₁.getD q d = l₂.getD q d) : l₁ = l₂ := by
  apply List.ext_getElem h
  intro q h₁ h₂
  have := h' q h₁
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
    using this

private theorem stepOk_sound {m : ℕ} {dom L : List ℕ} {st : Step}
    (hdom : dom.Perm (List.range m)) (hL : L.length = m) (h : stepOk m dom L st = true) :
    st.1 + 1 < m ∧ st.2.2 = switchAt L st.1 := by
  obtain ⟨p, p', L'⟩ := st
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨rfl, hp⟩, hlen⟩, hall⟩ := h
  dsimp only at hp hlen hall ⊢
  refine ⟨hp, eq_of_getD 0 (by rw [length_switchAt]; omega) fun q hq => ?_⟩
  rw [getD_switchAt (by omega), hall q (hdom.mem_iff.mpr (List.mem_range.mpr (by omega)))]

private theorem runSteps_sound {m : ℕ} {dom : List ℕ} (hdom : dom.Perm (List.range m)) :
    ∀ (R : List Step) {L : List ℕ}, L.length = m → (runSteps m dom L R).1 = true →
      (∀ st ∈ R, st.1 + 1 < m) ∧ (runSteps m dom L R).2 = (R.map (·.1)).foldl switchAt L
  | [], _, _, _ => ⟨by simp, rfl⟩
  | st :: R, L, hL, h => by
    simp only [runSteps, Bool.and_eq_true] at h
    obtain ⟨hp, he⟩ := stepOk_sound hdom hL h.1
    have hL' : st.2.2.length = m := by rw [he, length_switchAt, hL]
    obtain ⟨ih₁, ih₂⟩ := runSteps_sound hdom R hL' h.2
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hp
      · exact ih₁ t ht
    · rw [runSteps, ih₂, he]
      rfl


private theorem voterOk_sound {m : ℕ} {l : List ℕ} {w : VoterCert} (hl : l.Perm (List.range m))
    (h : voterOk m l w = true) :
    w.2.2.length = w.1 ∧ (∀ st ∈ w.2.2, st.1 + 1 < m) ∧
      w.2.1 = (w.2.2.map (·.1)).foldl switchAt l := by
  simp only [voterOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨h₄, h₅⟩ := runSteps_sound hl w.2.2 (by simpa using hl.length_eq) h₂
  exact ⟨h₁, h₄, h₃.symm.trans h₅⟩

-- On final lists that are permutations, the masks count the voters by their rankings.
private theorem count_map_precedes {m : ℕ} {dom : List ℕ} (hdom : dom.Perm (List.range m))
    {W : List VoterCert} (hW : ∀ w ∈ W, w.2.1.Perm (List.range m)) {a b : ℕ} (ha : a < m)
    (hb : b < m) : (W.map fun w => precedes dom w.2.1 a b).count true =
      (W.map (·.2.1)).countP fun l => decide (l.idxOf a < l.idxOf b) := by
  rw [List.count, List.countP_map, List.countP_map]
  apply List.countP_congr
  intro w hw
  simp [precedes_eq hdom (hW w hw) ha hb]

-- Every voter ranks one of two different candidates before the other.
private theorem countP_add_countP {m : ℕ} {F : List (List ℕ)}
    (hF : ∀ l ∈ F, l.Perm (List.range m)) {a b : ℕ} (ha : a < m) (hab : a ≠ b) :
    (F.countP fun l => decide (l.idxOf a < l.idxOf b)) +
      (F.countP fun l => decide (l.idxOf b < l.idxOf a)) = F.length := by
  rw [List.length_eq_countP_add_countP (fun l => decide (l.idxOf a < l.idxOf b)) (l := F)]
  congr 1
  apply List.countP_congr
  intro l hl
  have hne : l.idxOf a ≠ l.idxOf b := fun e =>
    hab ((List.idxOf_inj ((hF l hl).mem_iff.mpr (List.mem_range.mpr ha))).mp e)
  simp only [decide_eq_true_eq, not_lt]
  omega

/-- **Soundness.** A passing certificate gives a well-formed instance and at most `k` switches that
make `c` a Condorcet winner: the steps of the voters' certificates, voter after voter. -/
private theorem check_sound {i : DodgsonScoreInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ DodgsonScoreFeasible i := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨W, C, s⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc, hk⟩, hV⟩, hVW, hvot⟩, hsum⟩, hcond⟩ := h
  have hWV : W.length = V.length := hVW.symm
  have hperm : ∀ l ∈ V, l.Perm (List.range m) := fun l hl => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hV l hl
    exact perm_range_iff.mpr ⟨h₁, h₂, h₃⟩
  -- the voters' certificates, voter by voter
  have hvc : ∀ v (hv : v < V.length), W[v].2.2.length = W[v].1 ∧
      (∀ st ∈ W[v].2.2, st.1 + 1 < m) ∧
        W[v].2.1 = (W[v].2.2.map (·.1)).foldl switchAt V[v] := fun v hv =>
    voterOk_sound (hperm _ (List.getElem_mem hv)) (hvot (V[v], W[v]) (by
      rw [List.mem_iff_getElem]
      exact ⟨v, by simp [hWV, hv], by simp⟩))
  have hfin : ∀ w ∈ W, w.2.1.Perm (List.range m) := by
    intro w hw
    obtain ⟨v, hvW, rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨-, h₂, h₃⟩ := hvc v (by omega)
    rw [h₃]
    exact perm_foldl_switchAt _ (hperm _ (List.getElem_mem _)) fun p hp => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp
      exact h₂ st hst
  let P := W.map fun w => w.2.2.map (·.1)
  have hPlen : P.length = V.length := by simp [P, hWV]
  have hPv : ∀ v (hv : v < V.length), P.getD v [] = W[v].2.2.map (·.1) := fun v hv => by
    simp [P, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show v < W.length by omega)]
  have hS : ∀ t ∈ ofPositions P, t.1 < V.length ∧ t.2 + 1 < m := by
    intro t ht
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
    rw [List.mem_range, hPlen] at hv
    rw [hPv v hv] at ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp
    exact ⟨hv, (hvc v hv).2.1 st hst⟩
  have hfold := foldl_applySwitch (ofPositions P) V fun t ht => (hS t ht).1
  have hfinal : (ofPositions P).foldl applySwitch V = W.map (·.2.1) := by
    refine eq_of_getD [] (by rw [hfold.1]; simp [hWV]) fun v hv => ?_
    rw [hfold.1] at hv
    rw [hfold.2 v, positionsOf_ofPositions, hPv v hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, List.getElem?_map,
      List.getElem?_eq_getElem (show v < W.length by omega), Option.getD_some, Option.map_some]
    exact ((hvc v hv).2.2).symm
  refine ⟨⟨hc, hperm, hk⟩, ofPositions P, ?_, hS, ?_⟩
  · -- the number of switches
    change (ofPositions P).length ≤ k
    rw [length_ofPositions]
    have : (P.map List.length).sum = (W.map (·.1)).sum := by
      simp only [P, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w hw
      obtain ⟨v, hvW, rfl⟩ := List.mem_iff_getElem.mp hw
      simp [(hvc v (by omega)).1]
    omega
  · change IsCondorcetWinner m ((ofPositions P).foldl applySwitch V) c
    rw [hfinal]
    have hF : ∀ l ∈ W.map (·.2.1), l.Perm (List.range m) := by
      intro l hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      exact hfin w hw
    rw [isCondorcetWinner_iff hF hc]
    intro d hd hdc
    cases V with
    | nil =>
      simp only [condorcetOk, decide_eq_true_eq] at hcond
      omega
    | cons l₀ V' =>
      simp only [condorcetOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      have hl₀ := hperm l₀ (List.mem_cons_self ..)
      rcases hcond d (hl₀.mem_iff.mpr (List.mem_range.mpr hd)) with h | h
      · exact absurd h hdc
      · simp only [countsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
        rw [count_map_precedes hl₀ hfin hc hd] at h₁
        rw [count_map_precedes hl₀ hfin hd hc] at h₂
        have := countP_add_countP hF hc (Ne.symm hdc)
        rw [List.length_map] at this
        rw [List.length_map]
        omega


/-! ### Completeness -/

-- The steps of the switches at the positions `P`, from the list `L`.
private def stepsOf : List ℕ → List ℕ → List Step
  | _, [] => []
  | L, p :: P => (p, p + 1, switchAt L p) :: stepsOf (switchAt L p) P

private theorem length_stepsOf : ∀ (L P : List ℕ), (stepsOf L P).length = P.length
  | _, [] => rfl
  | L, p :: P => by simp [stepsOf, length_stepsOf (switchAt L p) P]

private theorem runSteps_stepsOf {m : ℕ} (dom : List ℕ) : ∀ (P : List ℕ) {L : List ℕ},
    L.length = m → (∀ p ∈ P, p + 1 < m) →
      runSteps m dom L (stepsOf L P) = (true, P.foldl switchAt L)
  | [], _, _, _ => rfl
  | p :: P, L, hL, hP => by
    have hp := hP p (List.mem_cons_self ..)
    have hL' : (switchAt L p).length = m := by rw [length_switchAt, hL]
    have ih := runSteps_stepsOf dom P hL' fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have hstep : stepOk m dom L (p, p + 1, switchAt L p) = true := by
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨trivial, hp⟩, hL'⟩, fun q _ => getD_switchAt (by omega) q⟩
    simp only [stepsOf, runSteps, ih, hstep, Bool.and_self, List.foldl_cons]

-- The final list of each voter after the switches at the positions `P`.
private def finals (V P : List (List ℕ)) : List (List ℕ) :=
  (V.zip P).map fun q => q.2.foldl switchAt q.1

private theorem zip_map_zip {α β γ : Type} (f : α × β → γ) : ∀ (V : List α) (P : List β),
    V.zip ((V.zip P).map f) = (V.zip P).map fun q => (q.1, f q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: V, b :: P => by simp [zip_map_zip f V P]

/-- The certificate of the switches at the positions `P[v]` in each voter `v`'s list. -/
private def certOf (i : DodgsonScoreInstance) (P : List (List ℕ)) : Certificate :=
  ((i.2.2.1.zip P).map fun q => (q.2.length, q.2.foldl switchAt q.1, stepsOf q.1 q.2),
    (if i.2.2.1 = [] then [] else (List.range i.1).map fun d =>
      ((finals i.2.2.1 P).countP fun l => decide (l.idxOf i.2.1 < l.idxOf d),
        (finals i.2.2.1 P).countP fun l => decide (l.idxOf d < l.idxOf i.2.1))),
    i.2.2.2 - (P.map List.length).sum)

private theorem check_certOf {i : DodgsonScoreInstance} (hw : WellFormed i) {P : List (List ℕ)}
    (hP : P.length = i.2.2.1.length) (hpos : ∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1)
    (hsum : (P.map List.length).sum ≤ i.2.2.2)
    (hwin : IsCondorcetWinner i.1 (finals i.2.2.1 P) i.2.1) : check i (certOf i P) = true := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨hc, hperm, hk⟩ := hw
  dsimp only at hP hpos hsum hwin hc hperm hk
  have hF : ∀ l ∈ finals V P, l.Perm (List.range m) := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    exact perm_foldl_switchAt _ (hperm _ (List.of_mem_zip hq).1) (hpos _ (List.of_mem_zip hq).2)
  have hWF : ((V.zip P).map fun q => (q.2.length, q.2.foldl switchAt q.1,
      stepsOf q.1 q.2)).map (·.2.1) = finals V P := by
    simp [finals, Function.comp_def]
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hc, hk⟩, fun l hl => ?_⟩, by simp [hP], ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := perm_range_iff.mp (hperm l hl)
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rw [zip_map_zip]
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hl := hperm _ (List.of_mem_zip hq').1
    simp [voterOk, length_stepsOf,
      runSteps_stepsOf q'.1 q'.2 (by simpa using hl.length_eq) (hpos _ (List.of_mem_zip hq').2)]
  · have : ((V.zip P).map fun q => q.2.length) = P.map List.length := by
      rw [show (fun q : List ℕ × List ℕ => q.2.length) = List.length ∘ Prod.snd from rfl,
        ← List.map_map, List.map_snd_zip (by omega)]
    simp only [List.map_map, Function.comp_def, this]
    omega
  · rw [isCondorcetWinner_iff hF hc] at hwin
    cases V with
    | nil =>
      simp only [condorcetOk, decide_eq_true_eq]
      by_contra hm
      have h := hwin (if c = 0 then 1 else 0) (by split_ifs <;> omega)
        (by split_ifs <;> omega)
      simp [finals] at h
    | cons l₀ V' =>
      simp only [condorcetOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        reduceCtorEq, ↓reduceIte]
      intro d hd
      have hl₀ := hperm l₀ (List.mem_cons_self ..)
      have hdm : d < m := List.mem_range.mp (hl₀.subset hd)
      by_cases hdc : d = c
      · exact Or.inl hdc
      right
      have hfin : ∀ w ∈ ((l₀ :: V').zip P).map (fun q => (q.2.length, q.2.foldl switchAt q.1,
          stepsOf q.1 q.2)), w.2.1.Perm (List.range m) := by
        intro w hw
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
        exact hF _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have h := hwin d hdm hdc
      have h₂ := countP_add_countP hF hc (Ne.symm hdc)
      simp only [countsOk, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hdm, Option.map_some, Option.getD_some,
        count_map_precedes hl₀ hfin hc hdm, count_map_precedes hl₀ hfin hdm hc, hWF,
        decide_true, Bool.true_and, decide_eq_true_eq]
      omega

/-- Switches making `c` a Condorcet winner can be taken voter by voter, at most `k` and at most
`m |V|` in all: the switches themselves when they are at most `m |V|`, and otherwise those moving
`c` to the top of every voter's list. -/
private theorem exists_positions {i : DodgsonScoreInstance} (hw : WellFormed i)
    (hf : DodgsonScoreFeasible i) :
    ∃ P : List (List ℕ), P.length = i.2.2.1.length ∧ (∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1) ∧
      (P.map List.length).sum ≤ i.2.2.2 ∧ (P.map List.length).sum ≤ i.1 * i.2.2.1.length ∧
        IsCondorcetWinner i.1 (finals i.2.2.1 P) i.2.1 := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨hc, hperm, hk⟩ := hw
  obtain ⟨S, hSk, hSv, hwin⟩ := hf
  dsimp only at hc hperm hk hSk hSv hwin ⊢
  by_cases hsmall : S.length ≤ m * V.length
  · have hsum : (((List.range V.length).map (positionsOf S)).map List.length).sum = S.length := by
      rw [List.map_map]
      exact sum_length_positionsOf S _ fun t ht => (hSv t ht).1
    refine ⟨(List.range V.length).map (positionsOf S), by simp, ?_, by omega, by omega, ?_⟩
    · intro ps hps p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hps
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact (hSv t (List.mem_filter.mp ht).1).2
    · have hfold := foldl_applySwitch S V fun t ht => (hSv t ht).1
      convert hwin using 1
      refine eq_of_getD [] (by simp [finals, hfold.1]) fun v hv => ?_
      simp only [finals, List.length_map, List.length_zip, List.length_range, Nat.min_self]
        at hv
      rw [hfold.2 v]
      simp [finals, List.getD_eq_getElem?_getD, hv]
  · -- move `c` to the top of every voter's list
    replace hsmall : m * V.length < S.length := Nat.lt_of_not_le hsmall
    have hV : 0 < V.length := by
      obtain ⟨t, ht⟩ : ∃ t, t ∈ S := List.exists_mem_of_length_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hSv t ht).1
    have hcl : ∀ l ∈ V, l.idxOf c < m := fun l hl => by
      have := List.idxOf_lt_length_iff.mpr ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
      simpa [(hperm l hl).length_eq] using this
    have hsumP : ((V.map fun l => (List.range (l.idxOf c)).reverse).map List.length).sum ≤
        m * V.length := by
      have key : ∀ W : List (List ℕ), (∀ l ∈ W, l.idxOf c < m) →
          ((W.map fun l => (List.range (l.idxOf c)).reverse).map List.length).sum ≤
            m * W.length := by
        intro W hW
        induction W with
        | nil => simp
        | cons l W ih =>
          have h₁ := hW l (List.mem_cons_self ..)
          have h₂ := ih fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')
          simp only [List.map_cons, List.sum_cons, List.length_reverse, List.length_range,
            List.length_cons, Nat.mul_succ] at h₂ ⊢
          omega
      exact key V hcl
    refine ⟨V.map fun l => (List.range (l.idxOf c)).reverse, by simp, ?_, ?_, hsumP, ?_⟩
    · intro ps hps p hp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hps
      have := List.mem_range.mp (List.mem_reverse.mp hp)
      have := hcl l hl
      omega
    · omega
    · -- every final list starts with `c`
      have hmove : ∀ l : List ℕ, c ∈ l → (List.range (l.idxOf c)).reverse.foldl switchAt l =
          c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)) := by
        intro l hcl
        have hcl' := List.idxOf_lt_length_iff.mpr hcl
        have hsplit : l.take (l.idxOf c) ++ c :: l.drop (l.idxOf c + 1) = l := by
          conv_rhs => rw [← List.take_append_drop (l.idxOf c) l]
          rw [List.drop_eq_getElem_cons hcl', List.getElem_idxOf hcl']
        have hlen : (l.take (l.idxOf c)).length = l.idxOf c := by
          rw [List.length_take]
          omega
        generalize l.take (l.idxOf c) = A at hsplit hlen ⊢
        generalize l.drop (l.idxOf c + 1) = B at hsplit ⊢
        generalize l.idxOf c = j at hlen ⊢
        subst hsplit hlen
        exact foldl_switchAt_moveTop A c B
      have hmap : ∀ (W : List (List ℕ)) (g : List ℕ → List ℕ),
          finals W (W.map g) = W.map fun l => (g l).foldl switchAt l := by
        intro W g
        induction W with
        | nil => rfl
        | cons l W ih => simpa [finals] using ih
      have hfin : finals V (V.map fun l => (List.range (l.idxOf c)).reverse) =
          V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)) := by
        rw [hmap]
        exact List.map_congr_left fun l hl =>
          hmove l ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
      rw [hfin]
      have hF : ∀ l ∈ V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)),
          l.Perm (List.range m) := by
        intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        have hcl' := List.idxOf_lt_length_iff.mpr
          ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
        refine List.perm_middle.symm.trans ?_
        have hsplit : l.take (l.idxOf c) ++ c :: l.drop (l.idxOf c + 1) = l := by
          conv_rhs => rw [← List.take_append_drop (l.idxOf c) l]
          rw [List.drop_eq_getElem_cons hcl', List.getElem_idxOf hcl']
        rw [hsplit]
        exact hperm l hl
      rw [isCondorcetWinner_iff hF hc]
      intro d hd hdc
      have hall : (V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1))).countP
          (fun l => decide (l.idxOf c < l.idxOf d)) = V.length := by
        rw [List.countP_eq_length.mpr, List.length_map]
        intro l' hl'
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hdc)]
      rw [hall, List.length_map]
      omega


/-! ### Reading raw instances and certificates -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- A raw list that decodes is the list of the frames of its entries.
private theorem frames_of_decodeList {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem frameAt_frames_of_le (bs : List (List Bool)) {j : List Bool}
    (hj : bs.length ≤ decodeNat j) : frameAt j (bs.map delimit).flatten = [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hj]

-- An entry of a raw list of numbers, read at a binary index; past the end it reads as `0`.
private theorem decodeNat_frameAt {x j : List Bool} {l : List ℕ} (hx : bitDecode x = some l) :
    decodeNat (frameAt j x) = l.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < l.length
  · rw [decodeNat_eq_of_decode (frameAt_decode hx hj)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hx
    rw [frameAt_frames_of_le bs (by rw [hf.length_eq]; omega)]
    have : l[decodeNat j]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, this]
    rfl

-- The two numbers of an entry of a raw list of pairs, read at a binary index.
private theorem fields_frameAt {x j : List Bool} {C : List (ℕ × ℕ)} (hx : bitDecode x = some C) :
    decodeNat (firstFrame (frameAt j x)) = (C.getD (decodeNat j) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt j x)) = (C.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < C.length
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode hx hj)
    simp [decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]
  · obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hx
    rw [frameAt_frames_of_le bs (by rw [hf.length_eq]; omega)]
    have : C[decodeNat j]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, this]
    rfl

-- The frame of a lone self-delimiting form, with nothing after it.
@[simp] private theorem firstFrame_delimit_only (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

@[simp] private theorem afterFrame_delimit_only (p : List Bool) : afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

@[simp] private theorem isEmpty_delimit (p : List Bool) : (delimit p).isEmpty = false :=
  List.isEmpty_eq_false_iff.mpr (Cslib.Complexity.Karp.SSVerify.delimit_ne_nil p)

/-! ### A concatenated map over frames -/

-- One step of the map, on the state `delimit ctx ++ (delimit rest ++ acc)`: it appends `f ctx x`
-- for the first frame `x` of `rest` and drops that frame; once `rest` is used up it stays put.
private def mapStep (f : List Bool → List Bool → List Bool) (s : List Bool) : List Bool :=
  delimit (firstFrame s) ++ (delimit (afterFrame (firstFrame (afterFrame s))) ++
    (afterFrame (afterFrame s) ++ if (firstFrame (afterFrame s)).isEmpty then [] else
      f (firstFrame s) (firstFrame (firstFrame (afterFrame s)))))

-- The concatenation of `f ctx x` over the frames `x` of `xs`.
private def mapCat (f : List Bool → List Bool → List Bool) (ctx xs : List Bool) : List Bool :=
  afterFrame (afterFrame ((mapStep f)^[(bitEncode (delimit ctx ++ (delimit xs ++ []))).length + 1]
    (delimit ctx ++ (delimit xs ++ []))))

private theorem mapStep_iterate (f : List Bool → List Bool → List Bool) (ctx : List Bool) :
    ∀ (bs : List (List Bool)) (acc : List Bool) (k : ℕ), bs.length ≤ k →
      (mapStep f)^[k] (delimit ctx ++ (delimit (bs.map delimit).flatten ++ acc)) =
        delimit ctx ++ (delimit [] ++ (acc ++ (bs.map (f ctx)).flatten))
  | [], acc, k, _ => by
    simp only [List.map_nil, List.flatten_nil, List.append_nil]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hs : mapStep f (delimit ctx ++ (delimit [] ++ acc)) =
          delimit ctx ++ (delimit [] ++ acc) := by
        simp [mapStep, firstFrame_delimit, afterFrame_delimit]
      rw [hs, ih (by simp)]
  | b :: bs, acc, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hs : mapStep f (delimit ctx ++ (delimit ((b :: bs).map delimit).flatten ++ acc)) =
        delimit ctx ++ (delimit (bs.map delimit).flatten ++ (acc ++ f ctx b)) := by
      simp only [mapStep, firstFrame_delimit, afterFrame_delimit, List.map_cons, List.flatten_cons]
      simp
    rw [hs, mapStep_iterate f ctx bs _ k (by simpa using hk)]
    simp

private theorem mapCat_frames (f : List Bool → List Bool → List Bool) (ctx : List Bool)
    (bs : List (List Bool)) : mapCat f ctx (bs.map delimit).flatten = (bs.map (f ctx)).flatten := by
  rw [mapCat, mapStep_iterate f ctx bs [] _ ?_]
  · simp [afterFrame_delimit]
  · have := length_le_length_flatten_delimit bs
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega

private theorem length_mapStep {f : List Bool → List Bool → List Bool}
    (hlen : ∀ c x, (f c x).length ≤ 4 * x.length + 3) (s : List Bool) :
    (mapStep f s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (firstFrame (afterFrame s))
  have h₄ := hlen (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
  simp only [mapStep, List.length_append, length_delimit]
  split <;> (try simp only [List.length_nil]) <;> omega

private theorem polyMapCat {f : List Bool → List Bool → List Bool}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s))
    (hlen : ∀ c x, (f c x).length ≤ 4 * x.length + 3) {g h : List Bool → List Bool}
    (hg : IsPolyTime g) (hh : IsPolyTime h) : IsPolyTime fun s => mapCat f (g s) (h s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have happ : IsPolyTime fun s => f (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hF ((hA.comp hF).comp hF)).comp hf
  have hstep : IsPolyTime (mapStep f) :=
    polyPack hF (polyPack ((hA.comp hF).comp hA) (polyAppend (hA.comp hA)
      (polyIte ((hA.comp hF).comp polyIsEmpty) (polyConst []) happ)))
  have hit := IsPolyTime.iterate hstep 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_mapStep hlen s
    omega)
  exact ((polyPack hg (polyPack hh (polyConst []))).comp hit).comp (hA.comp hA)

/-! ### Arithmetic through the SUBSET-SUM verifier -/

private theorem polySSCheck {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ssCheck (a s) (b s) :=
  (polyPair ha hb).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem delimit_normalizeNat (p : List Bool) :
    delimit (normalizeNat p) = delimit (encodeNat (decodeNat p)) := by
  rw [normalizeNat_eq_encode_decode]

private theorem sum_pick_replicate_one : ∀ (w : List Bool),
    (pick (List.replicate w.length 1) w).sum = w.count true
  | [] => rfl
  | b :: w => by
    have ih := sum_pick_replicate_one w
    cases b <;> simp [pick, List.replicate_succ, ih, Nat.add_comm]

-- The number of `true` bits of a mask, compared with a raw number, as a SUBSET-SUM instance whose
-- numbers are ones.
private def countRaw (n mask ones : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat n) ++ ones) mask

private theorem countRaw_eq (n mask : List Bool) :
    countRaw n mask (List.replicate mask.length (delimit [true])).flatten =
      decide (mask.count true = decodeNat n) := by
  have he : delimit (normalizeNat n) ++ (List.replicate mask.length (delimit [true])).flatten =
      Cslib.Complexity.Karp.encodeSS (List.replicate mask.length 1) (decodeNat n) := by
    have hrep : ∀ n, (List.replicate n 1).flatMap (fun a => delimit (encodeNat a)) =
        (List.replicate n (delimit [true])).flatten := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]
        rfl
    rw [Cslib.Complexity.Karp.encodeSS, delimit_normalizeNat, hrep]
  rw [countRaw, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    sum_pick_replicate_one, decide_eq_true_iff]

-- `p + 1 = p'` for raw numbers `p` and `p'`.
private def succRaw (p p' : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat p') ++ (delimit (normalizeNat p) ++ delimit [true])) [true, true]

private theorem succRaw_eq (p p' : List Bool) :
    succRaw p p' = decide (decodeNat p' = decodeNat p + 1) := by
  have he : delimit (normalizeNat p') ++ (delimit (normalizeNat p) ++ delimit [true]) =
      Cslib.Complexity.Karp.encodeSS [decodeNat p, 1] (decodeNat p') := by
    simp only [Cslib.Complexity.Karp.encodeSS, delimit_normalizeNat, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rfl
  rw [succRaw, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]
  simp [pick, eq_comm]

/-! ### Repetitions among raw numbers -/

-- The canonical forms of the entries of a raw list of numbers, framed.
private def normFrames (xs : List Bool) : List Bool :=
  mapCat (fun _ x => delimit (normalizeNat x)) [] xs

-- No two entries of a raw list of numbers have the same value.
private theorem countCheck_normFrames {x : List Bool} {l : List ℕ} (hx : bitDecode x = some l) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames x) [true, true] =
      decide l.Nodup := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hx
  have hb : bs.map normalizeNat = l.map encodeNat := by
    clear hx
    induction hf with
    | nil => rfl
    | cons hba _ ih =>
      simp [ih, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hba]
  have hn : normFrames (bs.map delimit).flatten = ((bs.map normalizeNat).map delimit).flatten := by
    rw [normFrames, mapCat_frames, List.map_map]
    rfl
  rw [hn, hb, Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  dsimp only
  rw [Bool.eq_iff_iff, decide_eq_true_iff,
    ← List.nodup_map_iff (f := encodeNat) Computability.encodingNatBool.encode_injective,
    List.nodup_iff_count_le_one, List.all_eq_true]
  generalize l.map encodeNat = L
  simp only [beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons, List.length_nil]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega


/-! ### A voter's steps on raw bit strings -/

-- One entry of the switch test, on `e = delimit p ++ (delimit p' ++ (delimit L ++ L'))`: the entry
-- of `L'` at the position `q` is the entry of `L` at `p'`, `p` or `q`, as `q` is `p`, `p'` or
-- neither.
private def entryRaw (e q : List Bool) : Bool :=
  decide (decodeNat (frameAt q (afterFrame (afterFrame (afterFrame e)))) =
    decodeNat (if decide (decodeNat q = decodeNat (firstFrame e)) then
        frameAt (firstFrame (afterFrame e)) (firstFrame (afterFrame (afterFrame e)))
      else if decide (decodeNat q = decodeNat (firstFrame (afterFrame e))) then
        frameAt (firstFrame e) (firstFrame (afterFrame (afterFrame e)))
      else frameAt q (firstFrame (afterFrame (afterFrame e)))))

-- The step `r = delimit p ++ (delimit p' ++ L')` from the list `L`, with `ctx = delimit M ++ dom`.
private def stepRaw (ctx L r : List Bool) : Bool :=
  succRaw (firstFrame r) (firstFrame (afterFrame r)) &&
    decide (decodeNat (firstFrame (afterFrame r)) < decodeNat (firstFrame ctx)) &&
    frameCountEq (firstFrame ctx) (afterFrame (afterFrame r)) &&
    allF entryRaw (delimit (firstFrame r) ++ (delimit (firstFrame (afterFrame r)) ++
      (delimit L ++ afterFrame (afterFrame r)))) (afterFrame ctx)

private theorem stepRaw_eq {M dom Lr r : List Bool} {m : ℕ} {domd L : List ℕ} {st : Step}
    (hM : bitDecode (α := ℕ) M = some m) (hdom : bitDecode dom = some domd)
    (hL : bitDecode Lr = some L) (hr : bitDecode r = some st) :
    stepRaw (delimit M ++ dom) Lr r = stepOk m domd L st := by
  obtain ⟨p, p', L'⟩ := st
  obtain ⟨hp, hr'⟩ := decode_pair_fields hr
  obtain ⟨hp', hL'⟩ := decode_pair_fields hr'
  simp only [stepRaw, stepOk, firstFrame_delimit, afterFrame_delimit, succRaw_eq,
    decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hp', decodeNat_eq_of_decode hM,
    frameCountEq_decode hL']
  congr 1
  apply allF_decode hdom
  intro q a hq
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hL',
    decodeNat_frameAt hL, apply_ite decodeNat, decodeNat_eq_of_decode hq,
    decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hp']
  simp only [decide_eq_true_eq]

-- One step of the loop over a voter's steps, on the state
-- `delimit [ok] ++ (delimit ctx ++ (delimit L ++ R))`: the verdict so far, the context
-- `ctx = delimit M ++ dom`, the voter's current list and the steps still to read. It checks the
-- first step, takes its list as the current list and drops the step; once the steps are used up
-- it stays put.
private def runStep (s : List Bool) : List Bool :=
  delimit [(firstFrame s).headD false &&
      ((afterFrame (afterFrame (afterFrame s))).isEmpty ||
        stepRaw (firstFrame (afterFrame s)) (firstFrame (afterFrame (afterFrame s)))
          (firstFrame (afterFrame (afterFrame (afterFrame s)))))] ++
    (delimit (firstFrame (afterFrame s)) ++
      (delimit (if (afterFrame (afterFrame (afterFrame s))).isEmpty then
          firstFrame (afterFrame (afterFrame s))
        else afterFrame (afterFrame (firstFrame (afterFrame (afterFrame (afterFrame s)))))) ++
        afterFrame (afterFrame (afterFrame (afterFrame s)))))

private def runRaw (s : List Bool) : List Bool := runStep^[(bitEncode s).length + 1] s

private theorem runStep_iterate {M dom : List Bool} {m : ℕ} {domd : List ℕ}
    (hM : bitDecode (α := ℕ) M = some m) (hdom : bitDecode dom = some domd)
    {bs : List (List Bool)} {sts : List Step}
    (hf : List.Forall₂ (fun b st => bitDecode b = some st) bs sts) :
    ∀ (Lr : List Bool) (L : List ℕ), bitDecode Lr = some L → ∀ (ok : Bool) (k : ℕ),
      bs.length ≤ k → ∃ Lf, bitDecode (α := List ℕ) Lf = some (runSteps m domd L sts).2 ∧
        runStep^[k] (delimit [ok] ++ (delimit (delimit M ++ dom) ++
          (delimit Lr ++ (bs.map delimit).flatten))) =
          delimit [ok && (runSteps m domd L sts).1] ++ (delimit (delimit M ++ dom) ++
            (delimit Lf ++ [])) := by
  induction hf with
  | nil =>
    intro Lr L hL ok k _
    refine ⟨Lr, hL, ?_⟩
    simp only [List.map_nil, List.flatten_nil, runSteps, Bool.and_true]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hs : runStep (delimit [ok] ++ (delimit (delimit M ++ dom) ++ (delimit Lr ++ []))) =
          delimit [ok] ++ (delimit (delimit M ++ dom) ++ (delimit Lr ++ [])) := by
        simp [runStep, firstFrame_delimit, afterFrame_delimit]
      rw [hs, ih (by simp)]
  | @cons b st bs sts hb _ ih =>
    intro Lr L hL ok k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    obtain ⟨-, hb'⟩ := decode_pair_fields hb
    obtain ⟨-, hL'⟩ := decode_pair_fields hb'
    rw [Function.iterate_succ_apply]
    have hs : runStep (delimit [ok] ++ (delimit (delimit M ++ dom) ++
        (delimit Lr ++ ((b :: bs).map delimit).flatten))) =
        delimit [ok && stepOk m domd L st] ++ (delimit (delimit M ++ dom) ++
          (delimit (afterFrame (afterFrame b)) ++ (bs.map delimit).flatten)) := by
      simp [runStep, firstFrame_delimit, afterFrame_delimit, stepRaw_eq hM hdom hL hb]
    obtain ⟨Lf, hLf, he⟩ := ih _ _ hL' (ok && stepOk m domd L st) k (by simpa using hk)
    refine ⟨Lf, by simpa [runSteps] using hLf, ?_⟩
    rw [hs, he]
    simp [runSteps, Bool.and_assoc]

private theorem zip_all_eq : ∀ (l₁ l₂ : List ℕ),
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => decide (p.1 = p.2)) =
      decide (l₁ = l₂) := by
  intro l₁ l₂
  rw [Bool.eq_iff_iff]
  have h := (List.forall₂_iff_zip (R := (· = ·)) (l₁ := l₁) (l₂ := l₂))
  rw [List.forall₂_eq_eq_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h]
  exact and_congr_right' ⟨fun H a b hab => H (a, b) hab, fun H p hp => H hp⟩

-- A voter's certificate `w = delimit r ++ (delimit F ++ steps)` for the voter's raw list `l`.
private def voterRaw (M l w : List Bool) : Bool :=
  frameCountEq (firstFrame w) (afterFrame (afterFrame w)) &&
    (firstFrame (runRaw (delimit [true] ++ (delimit (delimit M ++ l) ++
      (delimit l ++ afterFrame (afterFrame w)))))).headD false &&
    all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
      (firstFrame (afterFrame (afterFrame (runRaw (delimit [true] ++ (delimit (delimit M ++ l) ++
        (delimit l ++ afterFrame (afterFrame w))))))))
      (firstFrame (afterFrame w))

private theorem voterRaw_eq {M l w : List Bool} {m : ℕ} {ld : List ℕ} {wd : VoterCert}
    (hM : bitDecode (α := ℕ) M = some m) (hl : bitDecode l = some ld)
    (hw : bitDecode w = some wd) : voterRaw M l w = voterOk m ld wd := by
  obtain ⟨r, F, sts⟩ := wd
  obtain ⟨hr, hw'⟩ := decode_pair_fields hw
  obtain ⟨hF, hsts⟩ := decode_pair_fields hw'
  obtain ⟨bs, hbs, hf⟩ := frames_of_decodeList hsts
  have hk : bs.length ≤ (bitEncode (delimit [true] ++ (delimit (delimit M ++ l) ++
      (delimit l ++ afterFrame (afterFrame w))))).length + 1 := by
    have := length_le_length_flatten_delimit bs
    rw [length_bitEncode_bits, hbs]
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨Lf, hLf, he⟩ := runStep_iterate hM hl hf l ld hl true _ hk
  have hrun : runRaw (delimit [true] ++ (delimit (delimit M ++ l) ++
      (delimit l ++ afterFrame (afterFrame w)))) =
      delimit [true && (runSteps m ld ld sts).1] ++ (delimit (delimit M ++ l) ++
        (delimit Lf ++ [])) := by
    have hS : delimit [true] ++ (delimit (delimit M ++ l) ++
        (delimit l ++ afterFrame (afterFrame w))) = delimit [true] ++
        (delimit (delimit M ++ l) ++ (delimit l ++ (bs.map delimit).flatten)) := by
      rw [hbs]
    rw [runRaw]
    conv_lhs => arg 3; rw [hS]
    exact he
  rw [voterRaw, hrun, frameCountEq_decode hsts, decodeNat_eq_of_decode hr]
  simp only [firstFrame_delimit, afterFrame_delimit, List.append_nil, List.headD_cons,
    Bool.true_and, firstFrame_delimit_only]
  rw [all2_decode hLf hF (Q := fun a b => decide (a = b)) (fun x y a b hx hy => by
    rw [decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy]), zip_all_eq]
  rfl


/-! ### Rankings and counts on raw bit strings -/

-- The inner test of `precedes`, on `e = delimit q ++ (delimit F ++ b)`: the entry of `F` at `q'`
-- is not `b`, or `q < q'`.
private def precQ₂ (e q' : List Bool) : Bool :=
  !decide (decodeNat (frameAt q' (firstFrame (afterFrame e))) =
      decodeNat (afterFrame (afterFrame e))) ||
    decide (decodeNat (firstFrame e) < decodeNat q')

-- The outer test of `precedes`, on `e = delimit dom ++ (delimit F ++ (delimit a ++ b))`.
private def precQ (e q : List Bool) : Bool :=
  decide (decodeNat (frameAt q (firstFrame (afterFrame e))) =
      decodeNat (firstFrame (afterFrame (afterFrame e)))) &&
    allF precQ₂ (delimit q ++ (delimit (firstFrame (afterFrame e)) ++
      afterFrame (afterFrame (afterFrame e)))) (firstFrame e)

-- `precedes` on raw bit strings.
private def precedesRaw (dom F a b : List Bool) : Bool :=
  anyF precQ (delimit dom ++ (delimit F ++ (delimit a ++ b))) dom

private theorem precedesRaw_eq {dom F a b : List Bool} {domd Fd : List ℕ}
    (hdom : bitDecode dom = some domd) (hF : bitDecode F = some Fd) :
    precedesRaw dom F a b = precedes domd Fd (decodeNat a) (decodeNat b) := by
  rw [precedesRaw, anyF_decode hdom (Q := fun q => decide (Fd.getD q 0 = decodeNat a) &&
    domd.all fun q' => !decide (Fd.getD q' 0 = decodeNat b) || decide (q < q'))]
  · rfl
  · intro q qd hq
    simp only [precQ, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hF,
      decodeNat_eq_of_decode hq]
    congr 1
    apply allF_decode hdom
    intro q' qd' hq'
    simp only [precQ₂, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hF,
      decodeNat_eq_of_decode hq, decodeNat_eq_of_decode hq']

-- The mask bit of a voter's certificate `w`: its final list puts `a` before `b`, with
-- `ctx = delimit dom ++ (delimit a ++ b)`.
private def maskF (ctx w : List Bool) : List Bool :=
  [precedesRaw (firstFrame ctx) (firstFrame (afterFrame w)) (firstFrame (afterFrame ctx))
    (afterFrame (afterFrame ctx))]

-- A one, framed, for every voter's certificate.
private def onesF (_ _ : List Bool) : List Bool := delimit [true]

private theorem mapCat_maskF {dom W a b : List Bool} {domd : List ℕ} {Wd : List VoterCert}
    (hdom : bitDecode dom = some domd) (hW : bitDecode W = some Wd) :
    mapCat maskF (delimit dom ++ (delimit a ++ b)) W =
      Wd.map fun w => precedes domd w.2.1 (decodeNat a) (decodeNat b) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hW
  rw [mapCat_frames]
  clear hW
  induction hf with
  | nil => rfl
  | @cons x w bs Wd hx _ ih =>
    obtain ⟨-, hx'⟩ := decode_pair_fields hx
    obtain ⟨hF, -⟩ := decode_pair_fields hx'
    simp only [List.map_cons, List.flatten_cons, ih, maskF, firstFrame_delimit, afterFrame_delimit,
      precedesRaw_eq hdom hF]
    rfl

private theorem mapCat_onesF {W : List Bool} {Wd : List VoterCert} (hW : bitDecode W = some Wd) :
    mapCat onesF [] W = (List.replicate Wd.length (delimit [true])).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hW
  rw [mapCat_frames, ← hf.length_eq]
  clear hW hf
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih, onesF, List.replicate_succ]

-- The counts of the voters that put `c` before `d` and `d` before `c`, read at index `d` of `Cr`.
private def countsRaw (dom c d W Cr : List Bool) : Bool :=
  countRaw (firstFrame (frameAt d Cr)) (mapCat maskF (delimit dom ++ (delimit c ++ d)) W)
      (mapCat onesF [] W) &&
    countRaw (afterFrame (frameAt d Cr)) (mapCat maskF (delimit dom ++ (delimit d ++ c)) W)
      (mapCat onesF [] W) &&
    decide (decodeNat (afterFrame (frameAt d Cr)) < decodeNat (firstFrame (frameAt d Cr)))

private theorem countsRaw_eq {dom c d W Cr : List Bool} {domd : List ℕ} {Wd : List VoterCert}
    {Cd : List (ℕ × ℕ)} (hdom : bitDecode dom = some domd) (hW : bitDecode W = some Wd)
    (hC : bitDecode Cr = some Cd) :
    countsRaw dom c d W Cr = countsOk Wd domd (decodeNat c) (decodeNat d)
      (Cd.getD (decodeNat d) (0, 0)) := by
  have hones := mapCat_onesF hW
  have hlen : ∀ a b : List Bool, (mapCat maskF (delimit dom ++ (delimit a ++ b)) W).length =
      Wd.length := fun a b => by rw [mapCat_maskF hdom hW, List.length_map]
  obtain ⟨h₁, h₂⟩ := fields_frameAt (j := d) hC
  rw [countsRaw, hones, ← hlen c d, countRaw_eq, hlen c d, ← hlen d c, countRaw_eq,
    mapCat_maskF hdom hW, mapCat_maskF hdom hW, h₁, h₂]
  rfl

-- `c` beats every other candidate, read on `e = delimit dom ++ (delimit c ++ (delimit W ++ Cr))`.
private def condD (e d : List Bool) : Bool :=
  decide (decodeNat d = decodeNat (firstFrame (afterFrame e))) ||
    countsRaw (firstFrame e) (firstFrame (afterFrame e)) d (firstFrame (afterFrame (afterFrame e)))
      (afterFrame (afterFrame (afterFrame e)))

-- `condorcetOk` on raw bit strings; the first voter's list lists the candidates.
private def condRaw (M c V W Cr : List Bool) : Bool :=
  if V.isEmpty then decide (decodeNat M = decodeNat [true]) else
    allF condD (delimit (firstFrame V) ++ (delimit c ++ (delimit W ++ Cr))) (firstFrame V)

private theorem condRaw_eq {M c V W Cr : List Bool} {m : ℕ} {Vd : List (List ℕ)}
    {Wd : List VoterCert} {Cd : List (ℕ × ℕ)} (hM : bitDecode (α := ℕ) M = some m)
    (hV : bitDecode V = some Vd) (hW : bitDecode W = some Wd) (hC : bitDecode Cr = some Cd) :
    condRaw M c V W Cr = condorcetOk m (decodeNat c) Vd Wd Cd := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hV
  cases hf with
  | nil =>
    simp [condRaw, condorcetOk, decodeNat_eq_of_decode hM, show decodeNat [true] = 1 from rfl]
  | @cons b l₀ bs V' hb _ =>
    simp only [condRaw, List.map_cons, List.flatten_cons, List.isEmpty_append, isEmpty_delimit,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit, condorcetOk]
    apply allF_decode hb
    intro d dd hd
    simp only [condD, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hd,
      countsRaw_eq hb hW hC]

/-! ### The check on raw bit strings -/

-- A voter's raw list `l` is a permutation of `0, …, m - 1`, read with `M` encoding `m`.
private def wfRaw (M l : List Bool) : Bool :=
  frameCountEq M l && allF (fun M a => decide (decodeNat a < decodeNat M)) M l &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames l) [true, true]

-- The number of steps of a voter's certificate `w`, in canonical form and framed.
private def firstsF (_ w : List Bool) : List Bool := delimit (normalizeNat (firstFrame w))

/-- The check on a raw instance `x = delimit M ++ (delimit C ++ (delimit V ++ K))` and a raw
certificate `w = delimit W ++ (delimit Cr ++ S)`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame x)) < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame (afterFrame x)))) &&
    allF wfRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    all2 voterRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) (firstFrame w) &&
    ssCheck (delimit (normalizeNat (afterFrame (afterFrame (afterFrame x)))) ++
        (mapCat firstsF [] (firstFrame w) ++ delimit (normalizeNat (afterFrame (afterFrame w)))))
      (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks (firstFrame w) ++ [true]) &&
    condRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (firstFrame w) (firstFrame (afterFrame w))

private theorem sum_eq {W S K : List Bool} {Wd : List VoterCert} {s k : ℕ}
    (hW : bitDecode W = some Wd) (hS : bitDecode (α := ℕ) S = some s)
    (hK : bitDecode (α := ℕ) K = some k) :
    ssCheck (delimit (normalizeNat K) ++ (mapCat firstsF [] W ++ delimit (normalizeNat S)))
        (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks W ++ [true]) =
      decide ((Wd.map (·.1)).sum + s = k) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList hW
  have hfirst : mapCat firstsF [] (bs.map delimit).flatten =
      ((Wd.map (·.1)).map fun a => delimit (encodeNat a)).flatten := by
    rw [mapCat_frames]
    clear hW
    induction hf with
    | nil => rfl
    | @cons x w bs Wd hx _ ih =>
      obtain ⟨hr, -⟩ := decode_pair_fields hx
      simp [ih, firstsF, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hr]
  have he : delimit (normalizeNat K) ++ (mapCat firstsF [] (bs.map delimit).flatten ++
      delimit (normalizeNat S)) = Cslib.Complexity.Karp.encodeSS (Wd.map (·.1) ++ [s]) k := by
    rw [hfirst, Cslib.Complexity.Karp.encodeSS, delimit_normalizeNat, delimit_normalizeNat,
      decodeNat_eq_of_decode hS, decodeNat_eq_of_decode hK, List.flatMap_append]
    simp [List.flatMap_def]
  have hm : Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks (bs.map delimit).flatten ++
      [true] = List.replicate (Wd.map (·.1) ++ [s]).length true := by
    rw [Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks_frames, hf.length_eq]
    simp [List.replicate_succ']
  rw [he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, decide_eq_true_iff, List.sum_append]
  simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DodgsonScoreInstance} {wd : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some wd) : checkRaw x w = check i wd := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨W, C, s⟩ := wd
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hc, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hV, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hW, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hS⟩ := decode_pair_fields hw₁
  have hwf : allF wfRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) =
      V.all fun l => decide (l.length = m) && l.all (fun a => decide (a < m)) &&
        decide l.Nodup := by
    apply allF_decode hV
    intro l ld hl
    rw [wfRaw, frameCountEq_decode hl, decodeNat_eq_of_decode hM, countCheck_normFrames hl]
    congr 2
    apply allF_decode hl
    intro a ad ha
    rw [decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hM]
  have hvot : all2 voterRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) (firstFrame w) =
      (decide (V.length = W.length) && (V.zip W).all fun p => voterOk m p.1 p.2) :=
    all2_decode hV hW fun l w' ld wd hl hw' => voterRaw_eq hM hl hw'
  simp only [checkRaw, check, decodeNat_eq_of_decode hM, decodeNat_eq_of_decode hc,
    decodeNat_eq_of_decode hK, hwf, hvot, sum_eq hW hS hK, condRaw_eq hM hV hW hC]
  rfl


/-! ### The verifier is polynomial-time -/

private theorem polyNorm {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => normalizeNat (a s) :=
  ha.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polyDelim {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => delimit (a s) :=
  ha.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit

private theorem polySuccRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => succRaw (a s) (b s) :=
  polySSCheck (polyPack (polyNorm hb) (polyPack (polyNorm ha) (polyConst (delimit [true]))))
    (polyConst [true, true])

private theorem polyCountRaw {n mask ones : List Bool → List Bool} (hn : IsPolyTime n)
    (hm : IsPolyTime mask) (ho : IsPolyTime ones) :
    IsPolyTime fun s => countRaw (n s) (mask s) (ones s) :=
  polySSCheck (polyPack (polyNorm hn) ho) hm

private theorem polyEntryRaw : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hp' : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hL : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have hL' : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hA
  exact polyNatEq (polyFrameAt hA hL')
    (polyIte (polyNatEq hA hp) (polyFrameAt hp' hL)
      (polyIte (polyNatEq hA hp') (polyFrameAt hp hL) (polyFrameAt hA hL)))

private theorem polyStepRaw {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => stepRaw (a s) (b s) (c s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun s => firstFrame (c s) := hc.comp hF
  have hp' : IsPolyTime fun s => firstFrame (afterFrame (c s)) := (hc.comp hA).comp hF
  have hL' : IsPolyTime fun s => afterFrame (afterFrame (c s)) := (hc.comp hA).comp hA
  have hM : IsPolyTime fun s => firstFrame (a s) := ha.comp hF
  have hdom : IsPolyTime fun s => afterFrame (a s) := ha.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (polySuccRaw hp hp')
    (polyNatLt hp' hM)) (polyFrameCountEq hM hL'))
    (polyAllF polyEntryRaw (polyPack hp (polyPack hp' (polyPack hb hL'))) hdom)

private theorem polyRunStep : IsPolyTime runStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hok : IsPolyTime fun s => (firstFrame s).headD false := polyHead hF
  have hctx : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hL : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have hR : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have hr : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame s))) := hR.comp hF
  have hE : IsPolyTime fun s => (afterFrame (afterFrame (afterFrame s))).isEmpty :=
    hR.comp polyIsEmpty
  have hbit := combine Bool.and hok (combine Bool.or hE (polyStepRaw hctx hL hr))
  exact polyPack (hbit.comp isPolyTime_singleton) (polyPack hctx
    (polyPack (polyIte hE hL ((hr.comp hA).comp hA)) (hR.comp hA)))

private theorem length_runStep (s : List Bool) : (runStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h₅ := length_frames (firstFrame (afterFrame (afterFrame (afterFrame s))))
  have h₆ := length_afterFrame_le (afterFrame (firstFrame (afterFrame (afterFrame (afterFrame s)))))
  simp only [runStep, List.length_append, length_delimit, List.length_cons, List.length_nil]
  split <;> omega

private theorem polyVoterRaw {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => voterRaw (a s) (b s) (c s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hit := IsPolyTime.iterate polyRunStep 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_runStep s
    omega)
  have hsteps : IsPolyTime fun s => afterFrame (afterFrame (c s)) := (hc.comp hA).comp hA
  have hrun : IsPolyTime fun s => runRaw (delimit [true] ++ (delimit (delimit (a s) ++ b s) ++
      (delimit (b s) ++ afterFrame (afterFrame (c s))))) :=
    (polyPack (polyConst [true]) (polyPack (polyPack ha hb) (polyPack hb hsteps))).comp hit
  have heq : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame s))) := polyNatEq (hA.comp hF) (hA.comp hA)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq (hc.comp hF) hsteps)
    (polyHead (hrun.comp hF)))
    (polyAll2 heq (polyConst []) (((hrun.comp hA).comp hA).comp hF) ((hc.comp hA).comp hF))

private theorem polyPrecQ₂ : IsPolyTime fun s => precQ₂ (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hq : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hFl : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hb : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  exact combine Bool.or (polyNotB (polyNatEq (polyFrameAt hA hFl) hb)) (polyNatLt hq hA)

private theorem polyPrecQ : IsPolyTime fun s => precQ (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hdom : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hFl : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have ha : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have hb : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hA
  exact combine Bool.and (polyNatEq (polyFrameAt hA hFl) ha)
    (polyAllF polyPrecQ₂ (polyPack hA (polyPack hFl hb)) hdom)

private theorem polyPrecedesRaw {dom F a b : List Bool → List Bool} (hdom : IsPolyTime dom)
    (hF : IsPolyTime F) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => precedesRaw (dom s) (F s) (a s) (b s) :=
  polyAnyF polyPrecQ (polyPack hdom (polyPack hF (polyPack ha hb))) hdom

private theorem polyMaskF : IsPolyTime fun s => maskF (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact (polyPrecedesRaw (hF.comp hF) ((hA.comp hA).comp hF) ((hF.comp hA).comp hF)
    ((hF.comp hA).comp hA)).comp isPolyTime_singleton

private theorem polyCountsRaw {dom c d W Cr : List Bool → List Bool} (h₁ : IsPolyTime dom)
    (h₂ : IsPolyTime c) (h₃ : IsPolyTime d) (h₄ : IsPolyTime W) (h₅ : IsPolyTime Cr) :
    IsPolyTime fun s => countsRaw (dom s) (c s) (d s) (W s) (Cr s) := by
  have hpr := polyFrameAt h₃ h₅
  have hn := hpr.comp polyFirstFrame
  have hn' := hpr.comp polyAfterFrame
  have hlen : ∀ c x, (maskF c x).length ≤ 4 * x.length + 3 := fun _ _ => by simp [maskF]
  have hm₁ := polyMapCat polyMaskF hlen (polyPack h₁ (polyPack h₂ h₃)) h₄
  have hm₂ := polyMapCat polyMaskF hlen (polyPack h₁ (polyPack h₃ h₂)) h₄
  have hones := polyMapCat (f := onesF) (polyConst _) (fun _ _ => by simp [onesF, length_delimit])
    (polyConst []) h₄
  exact combine Bool.and (combine Bool.and (polyCountRaw hn hm₁ hones) (polyCountRaw hn' hm₂ hones))
    (polyNatLt hn' hn)

private theorem polyCondD : IsPolyTime fun s => condD (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hdom : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hc : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hW : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have hCr : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hA
  exact combine Bool.or (polyNatEq hA hc) (polyCountsRaw hdom hc hA hW hCr)

private theorem polyCondRaw {M c V W Cr : List Bool → List Bool} (hM : IsPolyTime M)
    (hc : IsPolyTime c) (hV : IsPolyTime V) (hW : IsPolyTime W) (hCr : IsPolyTime Cr) :
    IsPolyTime fun s => condRaw (M s) (c s) (V s) (W s) (Cr s) :=
  polyIteB (hV.comp polyIsEmpty) (polyNatEq hM (polyConst [true]))
    (polyAllF polyCondD (polyPack (hV.comp polyFirstFrame) (polyPack hc (polyPack hW hCr)))
      (hV.comp polyFirstFrame))

private theorem polyWfRaw : IsPolyTime fun s => wfRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnorm : IsPolyTime fun s => normFrames (afterFrame s) :=
    polyMapCat (f := fun _ x => delimit (normalizeNat x)) (polyDelim (polyNorm hA))
      (fun _ x => by
        have := length_normalizeNat_le x
        simp only [length_delimit]
        omega) (polyConst []) hA
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq hF hA) (polyAllF (polyNatLt hA hF) hF hA))
    ((polyPair hnorm (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hM := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hV := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hWl := hW.comp hF
  have hCr := (hW.comp hA).comp hF
  have hS := (hW.comp hA).comp hA
  have hfirsts := polyMapCat (f := firstsF) (polyDelim (polyNorm (hA.comp hF)))
    (fun _ w => by
      have := length_normalizeNat_le (firstFrame w)
      have := length_frames w
      simp only [firstsF, length_delimit]
      omega) (polyConst []) hWl
  have hmarks : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.FrameMap.frameMarks (firstFrame (W s)) :=
    hWl.comp (Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan
      Cslib.Complexity.PolynomialEncoding.FrameMap.marksStep (fun _ => []) false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt hC hM) (polyNatLt (polyConst []) hK)) (polyAllF polyWfRaw hM hV))
    (polyAll2 (polyVoterRaw hF (hA.comp hF) (hA.comp hA)) hM hV hWl))
    (polySSCheck (polyPack (polyNorm hK) (polyAppend hfirsts (polyDelim (polyNorm hS))))
      (polyAppend hmarks (polyConst [true]))))
    (polyCondRaw hM hC hV hWl hCr)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DodgsonScoreInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem verify_of_decode {x w : List Bool} {i : DodgsonScoreInstance} {wd : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some wd) : verify (x, w) = check i wd := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DodgsonScoreInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DodgsonScoreInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))))))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]


/-! ### The certificate is short -/

-- A list whose entries are encoded in at most `E` bits each.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] : ∀ (l : List α) (E : ℕ),
    (∀ a ∈ l, (bitEncode a).length ≤ E) → (bitEncode l).length ≤ l.length * (2 * E + 1)
  | [], _, _ => by
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | a :: l, E, h => by
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := length_encode_list_le l E fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit]
    omega

private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private theorem size_le_self (a : ℕ) : a.size ≤ a :=
  BinaryNatEncoding.length_encodeNat a ▸ Cslib.Complexity.Karp.EmitSS.encodeNat_length_le a

-- The polynomial bound of the certificate.
private def bound (n : ℕ) : ℕ := 16 * n ^ 5 + 40 * n ^ 4 + 44 * n ^ 3 + 20 * n ^ 2 + 17 * n + 3

/-- **The certificate is short.** The certificate of at most `m |V|` switches in all, at positions
below `m`, has at most `bound |x|` bits on an encoding `x` of the instance. -/
private theorem length_certOf {x : List Bool} {i : DodgsonScoreInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {P : List (List ℕ)}
    (hP : P.length = i.2.2.1.length) (hpos : ∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1)
    (hsum : (P.map List.length).sum ≤ i.1 * i.2.2.1.length)
    (hsk : (P.map List.length).sum ≤ i.2.2.2) :
    (bitEncode (certOf i P)).length ≤ bound x.length := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨-, hperm, -⟩ := hw
  dsimp only at hP hpos hsum hsk hperm
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hV, hK⟩ := decode_pair_fields hx₂
  set n := x.length
  -- the raw instance bounds the numbers and lists of the certificate
  have hlen₁ := length_frames x
  have hlen₂ := length_frames (afterFrame x)
  have hlen₃ := length_frames (afterFrame (afterFrame x))
  have hVn : V.length ≤ n := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hV
    omega
  have hkn : k.size ≤ n + 1 := by
    have h₁ := length_normalizeNat_le (afterFrame (afterFrame (afterFrame x)))
    rw [normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hK,
      BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hs : (bitEncode (k - (P.map List.length).sum)).length ≤ n + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hkn
  cases V with
  | nil =>
    have hP0 : P = [] := List.eq_nil_of_length_eq_zero hP
    subst hP0
    have he : certOf (m, c, [], k) [] = ([], [], k - 0) := rfl
    rw [he, length_encode_pair, length_encode_pair]
    have : (bitEncode (k - 0)).length ≤ n + 1 := by simpa using hs
    simp only [bound]
    change 2 * 0 + 1 + (2 * 0 + 1 + (bitEncode (k - 0)).length) ≤ _
    omega
  | cons l₀ V' =>
    have hmn : m ≤ n := by
      obtain ⟨bs, hbs, hf⟩ := frames_of_decodeList hV
      cases hf with
      | @cons b _ bs' _ hb _ =>
        have h₁ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb
        have h₂ : l₀.length = m := by simpa using (hperm l₀ (List.mem_cons_self ..)).length_eq
        have h₄ : (firstFrame (afterFrame (afterFrame x))).length =
            2 * b.length + 1 + ((bs'.map delimit).flatten).length := by
          rw [hbs]
          simp [length_delimit]
        omega
    -- a permutation of the candidates
    have hlist : ∀ L : List ℕ, L.Perm (List.range m) → (bitEncode L).length ≤ n * (2 * n + 1) :=
      fun L hL => Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le L n
        (by have := hL.length_eq; simp only [List.length_range] at this; omega)
        fun a ha => lt_of_lt_of_le (List.mem_range.mp (hL.subset ha)) hmn
    -- the lists along the steps
    have hsteps : ∀ (L : List ℕ) (ps : List ℕ), L.Perm (List.range m) → (∀ p ∈ ps, p + 1 < m) →
        ∀ st ∈ stepsOf L ps, (bitEncode st).length ≤ 2 * n + 1 + (2 * n + 1 + n * (2 * n + 1)) := by
      intro L ps hL hps
      induction ps generalizing L with
      | nil => simp [stepsOf]
      | cons p ps ih =>
        have hp := hps p (List.mem_cons_self ..)
        have hL' : (switchAt L p).Perm (List.range m) :=
          (perm_switchAt (by
            have := hL.length_eq
            simp only [List.length_range] at this
            omega)).trans hL
        intro st hst
        rcases List.mem_cons.mp hst with rfl | hst
        · rw [length_encode_pair, length_encode_pair, BinaryNatEncoding.length_bitEncode,
            BinaryNatEncoding.length_bitEncode]
          have h₁ : p.size ≤ n := (size_le_self p).trans (by omega)
          have h₂ : (p + 1).size ≤ n + 1 := (size_le_self (p + 1)).trans (by omega)
          have h₃ := hlist _ hL'
          have h₄ : (p + 1).size ≤ n := (size_le_self (p + 1)).trans (by omega)
          omega
        · exact ih (switchAt L p) hL' (fun q hq => hps q (List.mem_cons_of_mem _ hq)) st hst
    -- the voters' certificates
    have hvoter : ∀ q ∈ (l₀ :: V').zip P,
        (bitEncode (q.2.length, q.2.foldl switchAt q.1, stepsOf q.1 q.2)).length ≤
          2 * (n * n) + 1 + (2 * (n * (2 * n + 1)) + 1 +
            n * n * (2 * (2 * n + 1 + (2 * n + 1 + n * (2 * n + 1))) + 1)) := by
      intro q hq
      have hq₁ := hperm _ (List.of_mem_zip hq).1
      have hq₂ := hpos _ (List.of_mem_zip hq).2
      have hlenq : q.2.length ≤ n * n := by
        have h₁ : q.2.length ≤ (P.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨q.2, (List.of_mem_zip hq).2, rfl⟩)
        have h₂ : m * (l₀ :: V').length ≤ n * n := Nat.mul_le_mul hmn hVn
        omega
      rw [length_encode_pair, length_encode_pair, BinaryNatEncoding.length_bitEncode]
      have h₁ : q.2.length.size ≤ n * n := (size_le_self _).trans hlenq
      have h₂ := hlist _ (perm_foldl_switchAt q.2 hq₁ hq₂)
      have h₃ := length_encode_list_le (stepsOf q.1 q.2) _ (hsteps q.1 q.2 hq₁ hq₂)
      rw [length_stepsOf] at h₃
      have h₄ := Nat.mul_le_mul_right (2 * (2 * n + 1 + (2 * n + 1 + n * (2 * n + 1))) + 1) hlenq
      omega
    -- all voters' certificates
    have hW := length_encode_list_le (((l₀ :: V').zip P).map fun q =>
        (q.2.length, q.2.foldl switchAt q.1, stepsOf q.1 q.2)) _ (by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      exact hvoter q hq)
    have hWl : (((l₀ :: V').zip P).map fun q =>
        (q.2.length, q.2.foldl switchAt q.1, stepsOf q.1 q.2)).length ≤ n := by
      simp only [List.length_map, List.length_zip]
      omega
    -- the counts
    have hcnt : ∀ d, (finals (l₀ :: V') P).countP (fun l => decide (l.idxOf c < l.idxOf d)) ≤ n ∧
        (finals (l₀ :: V') P).countP (fun l => decide (l.idxOf d < l.idxOf c)) ≤ n := by
      intro d
      have : (finals (l₀ :: V') P).length ≤ n := by
        simp only [finals, List.length_map, List.length_zip]
        omega
      exact ⟨(List.countP_le_length).trans this, (List.countP_le_length).trans this⟩
    have hC := length_encode_list_le ((List.range m).map fun d =>
        ((finals (l₀ :: V') P).countP fun l => decide (l.idxOf c < l.idxOf d),
          (finals (l₀ :: V') P).countP fun l => decide (l.idxOf d < l.idxOf c))) (2 * n + 1 + n) (by
      intro e he
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
      rw [length_encode_pair, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.length_bitEncode]
      have h₁ := (size_le_self _).trans (hcnt d).1
      have h₂ := (size_le_self _).trans (hcnt d).2
      omega)
    have hCl : ((List.range m).map fun d =>
        ((finals (l₀ :: V') P).countP fun l => decide (l.idxOf c < l.idxOf d),
          (finals (l₀ :: V') P).countP fun l => decide (l.idxOf d < l.idxOf c))).length ≤ n := by
      simp only [List.length_map, List.length_range]
      exact hmn
    have he : certOf (m, c, l₀ :: V', k) P = ((((l₀ :: V').zip P).map fun q =>
        (q.2.length, q.2.foldl switchAt q.1, stepsOf q.1 q.2)), (List.range m).map (fun d =>
          ((finals (l₀ :: V') P).countP fun l => decide (l.idxOf c < l.idxOf d),
            (finals (l₀ :: V') P).countP fun l => decide (l.idxOf d < l.idxOf c))),
        k - (P.map List.length).sum) := by
      simp [certOf]
    rw [he, length_encode_pair, length_encode_pair]
    have hW' := hW.trans (Nat.mul_le_mul_right _ hWl)
    have hC' := hC.trans (Nat.mul_le_mul_right _ hCl)
    calc _ ≤ 2 * (n * (2 * (2 * (n * n) + 1 + (2 * (n * (2 * n + 1)) + 1 +
          n * n * (2 * (2 * n + 1 + (2 * n + 1 + n * (2 * n + 1))) + 1))) + 1)) + 1 +
          (2 * (n * (2 * (2 * n + 1 + n) + 1)) + 1 + (n + 1)) := by omega
      _ = bound n := by
        simp only [bound]
        ring


/-- **DODGSON SCORE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem dodgsonScore_mem_NP :
    dodgsonScoreDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * Polynomial.X ^ 5 + Polynomial.C 40 * Polynomial.X ^ 4 +
    Polynomial.C 44 * Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X ^ 2 +
    Polynomial.C 17 * Polynomial.X + Polynomial.C 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DodgsonScoreInstance) x with
  | none =>
    simp [dodgsonScoreDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [dodgsonScoreDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨P, hP, hpos, hsk, hsum, hwin⟩ := exists_positions hw hf
      refine ⟨bitEncode (certOf i P), ?_, ?_⟩
      · have h := length_certOf hx hw hP hpos hsum hsk
        simpa [bound] using h
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_certOf hw hP hpos hsk hwin
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some wd =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DodgsonScore

