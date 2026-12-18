/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP

An instance `(m, V, c, k)` lists the votes `V` over the candidates `0, …, m - 1`, the
distinguished candidate `c` and the bound `k`. A certificate lists a mask of the votes (`true` for
a vote that is kept), the position of each candidate in each vote, an entry `(t, b)` for each
candidate `d` of the first vote, the number of kept votes and the slack between `k` and the number
of deleted votes. The check `check i T` asks that

* `c < m` and `0 < k ≤ |V|`;
* each vote lists `m` distinct candidates below `m`, so that it ranks all the candidates, and the
  given positions are those of its candidates;
* the mask has one bit per vote, the given number of kept votes is the number of its bits `true`,
  and the number of its bits `false` plus the slack is `k`;
* for each candidate `d ≠ c` of the first vote, the mask `b` selects only kept votes that put `c`
  at a smaller position than `d`, `t` is twice the number of votes that `b` selects, and the number
  of kept votes is below `t`.

The votes are compared through the given positions, and the counts are checked by the SUBSET-SUM
verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, run on lists of ones (or twos) with a selecting
mask.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance in which
  deleting the votes that its mask drops makes `c` the Condorcet winner, and for a well-formed
  instance, a mask that drops at most `k` votes whose deletion makes `c` the Condorcet winner gives
  a passing certificate, with at most `16 (|x| + 1)³` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check of
  `Cslib.Complexity.PolynomialEncoding.FrameCount` (on normalized payloads, for distinct
  candidates) and the SUBSET-SUM verifier (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `condorcetConstructiveControlByDeletingVoters_mem_NP`: the problem belongs to NP.

The verifier follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and its
counts and its normalization of payloads follow `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open CondorcetConstructiveControlByAddingVoters (IsCondorcetWinner profile voteOrder)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### The check on decoded instances -/

-- The certificate: a mask of the kept votes, the positions of the candidates in each vote, an
-- entry for each candidate of the first vote, the number of kept votes and a slack.
private abbrev Certificate := List Bool × List (List ℕ) × List (ℕ × List Bool) × ℕ × ℕ

-- `c` comes before `d` in a vote whose list of positions is `p`.
private def before (p : List ℕ) (c d : ℕ) : Bool := decide (p.getD c 0 < p.getD d 0)

-- A vote `v` lists `m` distinct candidates below `m`, and `p` gives the position of each.
private def voteOk (m : ℕ) (v p : List ℕ) : Bool :=
  decide (v.length = m) && v.all (fun a => decide (a < m)) && decide v.Nodup &&
    v.all fun a => decide (p.getD a 0 < v.length) && decide (v.getD (p.getD a 0) 0 = a)

-- The entry `(t, b)` of a candidate `d ≠ c`: the mask `b` selects kept votes that rank `c` above
-- `d`, `t` is twice the number of votes it selects, and the number `K` of kept votes is below `t`.
private def candOk (c : ℕ) (km : List Bool) (P : List (List ℕ)) (K d : ℕ)
    (e : ℕ × List Bool) : Bool :=
  decide (d = c) ||
    ((decide (e.2.length = km.length) && (e.2.zip km).all fun q => !q.1 || q.2) &&
      (decide (e.2.length = P.length) && (e.2.zip P).all fun q => !q.1 || before q.2 c d) &&
      decide (2 * e.2.count true = e.1) && decide (K < e.1))

-- The check of a certificate against a decoded instance.
private def check (i : CondorcetConstructiveControlByDeletingVotersInstance) (T : Certificate) :
    Bool :=
  decide (i.2.2.1 < i.1) && decide (0 < i.2.2.2) &&
    (decide (i.2.2.2 < i.2.1.length) || decide (i.2.1.length = i.2.2.2)) &&
    (decide (i.2.1.length = T.2.1.length) &&
      (i.2.1.zip T.2.1).all fun q => voteOk i.1 q.1 q.2) &&
    decide (T.1.length = i.2.1.length) &&
    decide (T.1.count true = T.2.2.2.1) && decide (T.1.count false + T.2.2.2.2 = i.2.2.2) &&
    (decide ((i.2.1.headD []).length = T.2.2.1.length) &&
      ((i.2.1.headD []).zip T.2.2.1).all fun q => candOk i.2.2.1 T.1 T.2.1 T.2.2.2.1 q.1 q.2)

/-! ### Votes, positions and supporters -/

-- The votes and the Condorcet winner are those of `CondorcetConstructiveControlByAddingVotersDefs`;
-- a membership proof for CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS may carry the same private
-- check of a Condorcet winner (`prefers`, `card_supporters` and `candOk`).

-- `c` is ranked above `d` in the vote `v`, as in `voteOrder`.
private def prefers (v : List ℕ) (c d : ℕ) : Bool :=
  decide (v.idxOf c < v.idxOf d ∨ (v.idxOf c = v.idxOf d ∧ c < d))

private theorem perm_of_voteOk {m : ℕ} {v p : List ℕ} (h : voteOk m v p = true) :
    v.Perm (List.range m) := by
  simp only [voteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hl, hlt⟩, hnd⟩, -⟩ := h
  exact (hnd.subperm fun a ha => List.mem_range.mpr (hlt a ha)).perm_of_length_le (by simp [hl])

private theorem pos_of_voteOk {m : ℕ} {v p : List ℕ} (h : voteOk m v p = true) {a : ℕ}
    (ha : a ∈ v) : p.getD a 0 = v.idxOf a := by
  simp only [voteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hnd⟩, hpos⟩ := h
  obtain ⟨hlt, heq⟩ := hpos a ha
  rw [List.getD_eq_getElem _ _ hlt] at heq
  conv_rhs => rw [← heq]
  exact (hnd.idxOf_getElem _ hlt).symm

-- For two distinct candidates of a vote, comparing positions is the vote's preference.
private theorem before_eq_prefers {v p : List ℕ} {c d : ℕ} (hc : c ∈ v) (hcd : c ≠ d)
    (hpc : p.getD c 0 = v.idxOf c) (hpd : p.getD d 0 = v.idxOf d) :
    before p c d = prefers v c d := by
  have hne : v.idxOf c ≠ v.idxOf d := fun h => hcd ((List.idxOf_inj hc).mp h)
  simp only [before, prefers, hpc, hpd]
  apply decide_eq_decide.mpr
  omega

private theorem card_supporters (m : ℕ) (E : List (List ℕ)) (a d : Fin m) :
    (supporters (profile m E) a d).card = E.countP fun v => prefers v a d := by
  classical
  conv_rhs => rw [← List.ofFn_getElem (xs := E)]
  rw [List.countP_ofFn]
  congr 1
  ext j
  simp [supporters, profile, voteOrder, prefers]

/-! ### Kept votes -/

-- The votes a mask keeps.
private def kept (V : List (List ℕ)) (km : List Bool) : List (List ℕ) :=
  ((V.zip km).filter (·.2)).map (·.1)

private theorem kept_sublist {V : List (List ℕ)} {km : List Bool} (h : V.length ≤ km.length) :
    (kept V km).Sublist V := by
  have := (List.filter_sublist (p := fun q : List ℕ × Bool => q.2) (l := V.zip km)).map
    Prod.fst
  rwa [List.map_fst_zip h] at this

private theorem length_kept {V : List (List ℕ)} {km : List Bool} (h : km.length ≤ V.length) :
    (kept V km).length = km.count true := by
  rw [kept, List.length_map, ← List.countP_eq_length_filter, List.count_eq_countP]
  conv_rhs => rw [← List.map_snd_zip h, List.countP_map]
  rfl

private theorem countP_kept {V : List (List ℕ)} {km : List Bool} (f : List ℕ → Bool) :
    (kept V km).countP f = (V.zip km).countP fun q => q.2 && f q.1 := by
  simp only [kept, List.countP_map, List.countP_filter, Function.comp_def, Bool.and_comm]

private theorem exists_mask {V' V : List (List ℕ)} (h : V'.Sublist V) :
    ∃ km : List Bool, km.length = V.length ∧ kept V km = V' := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨km, hl, hk⟩ := ih
    exact ⟨false :: km, by simp [hl], by simpa [kept] using hk⟩
  | cons_cons a _ ih =>
    obtain ⟨km, hl, hk⟩ := ih
    refine ⟨true :: km, by simp [hl], ?_⟩
    simp only [kept, List.zip_cons_cons, List.filter_cons_of_pos, List.map_cons] at hk ⊢
    rw [hk]

/-! ### Lists read position by position -/

private theorem of_zip_all {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : (l₁.zip l₂).all f = true) (j : ℕ) (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    f (l₁[j], l₂[j]) = true := by
  have hj : j < (l₁.zip l₂).length := by simp [h₁, h₂]
  have := List.all_eq_true.mp h _ (List.getElem_mem hj)
  simpa [List.getElem_zip] using this

private theorem zip_all_of {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : ∀ j (h₁ : j < l₁.length) (h₂ : j < l₂.length), f (l₁[j], l₂[j]) = true) :
    (l₁.zip l₂).all f = true := by
  rw [List.all_eq_true]
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, lt_min_iff] at hj
  simpa [List.getElem_zip] using h j hj.1 hj.2

private theorem count_le_countP {α : Type} {b : List Bool} {l : List α} {p : α → Bool}
    (hl : b.length = l.length)
    (h : ∀ j (hj : j < b.length), b[j] = true → p (l[j]'(hl ▸ hj)) = true) :
    b.count true ≤ l.countP p := by
  induction b generalizing l with
  | nil => simp
  | cons x b ih =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hs := ih hl fun j hj hb => h (j + 1) (by simpa using hj) hb
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      cases x <;> cases hy : p y <;> simp_all
      omega

/-! ### Soundness -/

private theorem mem_of_perm {m : ℕ} {v : List ℕ} (h : v.Perm (List.range m)) {a : ℕ}
    (ha : a < m) : a ∈ v :=
  h.symm.subset (List.mem_range.mpr ha)

/-- **Soundness.** A passing certificate gives a well-formed instance in which deleting the votes
its mask drops makes `c` the Condorcet winner. -/
private theorem check_sound {i : CondorcetConstructiveControlByDeletingVotersInstance}
    {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ CondorcetConstructiveControlByDeletingVotersFeasible i := by
  obtain ⟨m, V, c, k⟩ := i
  obtain ⟨km, P, D, K, s⟩ := T
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hk⟩, hkV⟩, hVP, hvotes⟩, hkm⟩, hK⟩, hs⟩, hD, hcand⟩ := h
  have hkV' : k ≤ V.length := by omega
  have hvote (j : ℕ) (hj : j < V.length) : voteOk m V[j] (P[j]'(hVP ▸ hj)) = true :=
    of_zip_all hvotes j hj (hVP ▸ hj)
  have hperm : ∀ v ∈ V, v.Perm (List.range m) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact perm_of_voteOk (hvote j hj)
  refine ⟨⟨hperm, hc, hk, hkV'⟩, kept V km, kept_sublist hkm.ge, ?_, ?_⟩
  · dsimp only
    rw [length_kept hkm.le]
    have := List.count_true_add_count_false km
    omega
  · intro a d ha hda
    dsimp only at ha ⊢
    have hdc : (d : ℕ) ≠ c := fun h => hda (Fin.ext (h.trans ha.symm))
    obtain ⟨v₀, V₁, rfl⟩ : ∃ v₀ V₁, V = v₀ :: V₁ := by
      cases V with
      | nil => simp at hkV'; omega
      | cons v₀ V₁ => exact ⟨v₀, V₁, rfl⟩
    simp only [List.headD_cons] at hD hcand
    obtain ⟨t, ht, htd⟩ := List.mem_iff_getElem.mp (mem_of_perm (hperm v₀ (by simp)) d.2)
    have hct := of_zip_all hcand t ht (hD ▸ ht)
    simp only [candOk, htd, hdc, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hct
    obtain ⟨⟨⟨⟨hl₁, hall₁⟩, hl₂, hall₂⟩, h2⟩, hKt⟩ := hct
    have hle : (D[t]'(hD ▸ ht)).2.count true ≤
        ((v₀ :: V₁).zip km).countP fun q => q.2 && prefers q.1 c d := by
      apply count_le_countP (by simp [hl₁, hkm])
      intro j hj hb
      have hjV : j < (v₀ :: V₁).length := by omega
      have hkmj := of_zip_all hall₁ j hj (by omega)
      have hPj := of_zip_all hall₂ j hj (by omega)
      simp only [hb, Bool.not_true, Bool.false_or] at hkmj hPj
      simp only [List.getElem_zip, hkmj, Bool.true_and]
      have hv := hvote j hjV
      have hcV := mem_of_perm (hperm _ (List.getElem_mem hjV)) hc
      have hdV := mem_of_perm (hperm _ (List.getElem_mem hjV)) d.2
      rw [← before_eq_prefers hcV hdc.symm (pos_of_voteOk hv hcV) (pos_of_voteOk hv hdV)]
      exact hPj
    unfold MajorityPrefers
    rw [Fintype.card_fin, card_supporters, countP_kept, length_kept hkm.le, ha]
    omega

/-! ### Completeness -/

-- The positions of the candidates `0, …, m - 1` in a vote.
private def positions (m : ℕ) (v : List ℕ) : List ℕ := (List.range m).map fun a => v.idxOf a

-- The mask of the kept votes that rank `c` above `d`.
private def maskFor (V : List (List ℕ)) (km : List Bool) (c d : ℕ) : List Bool :=
  (V.zip km).map fun q => q.2 && prefers q.1 c d

-- The certificate of the votes a mask keeps.
private def certificateOf (i : CondorcetConstructiveControlByDeletingVotersInstance)
    (km : List Bool) : Certificate :=
  (km, i.2.1.map (positions i.1),
    (i.2.1.headD []).map (fun d =>
      (2 * (maskFor i.2.1 km i.2.2.1 d).count true, maskFor i.2.1 km i.2.2.1 d)),
    km.count true, i.2.2.2 - km.count false)

private theorem positions_getD {m : ℕ} {v : List ℕ} {a : ℕ} (ha : a < m) :
    (positions m v).getD a 0 = v.idxOf a := by
  simp [positions, List.getD_eq_getElem?_getD, ha]

private theorem voteOk_positions {m : ℕ} {v : List ℕ} (hv : v.Perm (List.range m)) :
    voteOk m v (positions m v) = true := by
  have hnd : v.Nodup := hv.nodup_iff.mpr List.nodup_range
  have hmem : ∀ a ∈ v, a < m := fun a ha => List.mem_range.mp (hv.subset ha)
  simp only [voteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp [hv.length_eq], hmem⟩, hnd⟩, fun a ha => ?_⟩
  rw [positions_getD (hmem a ha)]
  have hlt := List.idxOf_lt_length_of_mem ha
  exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]⟩

private theorem count_maskFor (V : List (List ℕ)) (km : List Bool) (c d : ℕ) :
    (maskFor V km c d).count true = (V.zip km).countP fun q => q.2 && prefers q.1 c d := by
  simp [maskFor, List.count_eq_countP, List.countP_map, Function.comp_def]

/-- **Completeness.** For a well-formed instance and a mask of the votes whose deletion makes `c`
the Condorcet winner, deleting at most `k` votes, the certificate of the mask passes. -/
private theorem check_complete {i : CondorcetConstructiveControlByDeletingVotersInstance}
    (hw : WellFormed i) {km : List Bool} (hkm : km.length = i.2.1.length)
    (hdel : i.2.1.length ≤ (kept i.2.1 km).length + i.2.2.2)
    (hwin : IsCondorcetWinner i.1 (kept i.2.1 km) i.2.2.1) :
    check i (certificateOf i km) = true := by
  obtain ⟨m, V, c, k⟩ := i
  obtain ⟨hperm, hc, hk, hkV⟩ := hw
  dsimp only at hkm hdel hwin hperm hc hk hkV ⊢
  rw [length_kept hkm.le] at hdel
  have hcount := List.count_true_add_count_false km
  have hlenM (d : ℕ) : (maskFor V km c d).length = V.length := by simp [maskFor, hkm]
  simp only [check, certificateOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.length_map]
  and_intros
  · exact hc
  · exact hk
  · omega
  · trivial
  · refine zip_all_of fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact voteOk_positions (hperm _ (List.getElem_mem h₁))
  · exact decide_eq_true hkm
  · trivial
  · exact decide_eq_true (by omega)
  · trivial
  · refine zip_all_of fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    set d := (V.headD [])[j] with hd
    by_cases hdc : d = c
    · simp [candOk, hdc]
    obtain ⟨v₀, V₁, rfl⟩ : ∃ v₀ V₁, V = v₀ :: V₁ := by
      cases V with
      | nil => simp at hkV; omega
      | cons v₀ V₁ => exact ⟨v₀, V₁, rfl⟩
    have hdm : d < m := List.mem_range.mp ((hperm v₀ (by simp)).subset (List.getElem_mem h₁))
    simp only [candOk, hdc, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      hlenM, List.length_map]
    have hmask (j : ℕ) (hj : j < (maskFor (v₀ :: V₁) km c d).length) :
        (maskFor (v₀ :: V₁) km c d)[j] =
          (km[j]'(by simp [hlenM, hkm] at hj ⊢; omega) &&
            prefers ((v₀ :: V₁)[j]'(by simpa [hlenM] using hj)) c d) := by
      simp [maskFor, List.getElem_zip]
    and_intros
    · exact hkm.symm
    · refine zip_all_of fun j h₁ h₂ => ?_
      rw [hmask j h₁]
      cases km[j] <;> simp
    · trivial
    · refine zip_all_of fun j h₁ h₂ => ?_
      rw [hmask j h₁]
      have hjV : j < (v₀ :: V₁).length := by simpa [hlenM] using h₁
      simp only [List.getElem_map]
      have hcV := mem_of_perm (hperm _ (List.getElem_mem hjV)) hc
      rw [before_eq_prefers hcV (Ne.symm hdc) (positions_getD hc) (positions_getD hdm)]
      cases km[j] <;> cases prefers (v₀ :: V₁)[j] c d <;> simp
    · trivial
    · have h := hwin ⟨c, hc⟩ ⟨d, hdm⟩ rfl (fun h => hdc (congrArg Fin.val h))
      unfold MajorityPrefers at h
      rw [Fintype.card_fin, card_supporters, countP_kept, length_kept hkm.le] at h
      rw [count_maskFor]
      exact h

/-! ### The check on raw bit strings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan unframeBits marks)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

-- Normalizing a payload as a finite-state scan: `natStep`, `natFinish`, `scan_nat_aux` and
-- `scan_nat` are copies of the private ones of `KAnonymityMemNP.lean`, and sibling membership
-- proofs may carry them too.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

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

-- The payloads of a raw list of frames, normalized.
private def canon : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

-- The position test of a payload `a` of a vote `v` with positions `p`, read on `delimit v ++ p`.
private def posOkRaw (vp a : List Bool) : Bool :=
  frameLt (frameAt a (afterFrame vp)) (firstFrame vp) &&
    decide (decodeNat (frameAt (frameAt a (afterFrame vp)) (firstFrame vp)) = decodeNat a)

-- `voteOk` on a raw vote `v` with raw positions `p`, read on `delimit M ++ delimit v ++ p`.
private def voteOkRaw (M v p : List Bool) : Bool :=
  frameCountEq M v && allF (fun M a => decide (decodeNat a < decodeNat M)) M v &&
    countCheck false (canon v) [true, true] && allF posOkRaw (delimit v ++ p) v

-- A mask bit `b` implies the kept bit `k`.
private def keepRaw (_ b k : List Bool) : Bool := !b.headD false || k.headD false

-- A mask bit `b` implies that the positions `p` put `c` before `d`, read on `delimit c ++ d`.
private def beforeRaw (cd b p : List Bool) : Bool :=
  !b.headD false ||
    decide (decodeNat (frameAt (firstFrame cd) p) < decodeNat (frameAt (afterFrame cd) p))

-- The SUBSET-SUM instance with target `t` and one number `a` per frame of `u`.
private def sameSS (a : ℕ) (t u : List Bool) : List Bool :=
  delimit (normalizeNat t) ++ marks (delimit (encodeNat a)) u

-- `candOk` on a raw candidate `d` and a raw entry `e`, read on
-- `delimit (delimit c ++ delimit km ++ delimit P ++ K) ++ delimit d ++ e`.
private def candOkRaw (ctx d e : List Bool) : Bool :=
  decide (decodeNat d = decodeNat (firstFrame ctx)) ||
    (all2 keepRaw [] (afterFrame e) (firstFrame (afterFrame ctx)) &&
      all2 beforeRaw (delimit (firstFrame ctx) ++ d) (afterFrame e)
        (firstFrame (afterFrame (afterFrame ctx))) &&
      ssCheck (sameSS 2 (firstFrame e) (afterFrame e)) (unframeBits (afterFrame e)) &&
      decide (decodeNat (afterFrame (afterFrame (afterFrame ctx))) < decodeNat (firstFrame e)))

-- The SUBSET-SUM instance with target `k`, one `1` per frame of `u` and the number `s`.
private def delSS (k s u : List Bool) : List Bool :=
  delimit (normalizeNat k) ++ marks (delimit (encodeNat 1)) u ++ delimit (normalizeNat s)

-- The mask that selects the bits `false` of `u` and the last number.
private def negMask (u : List Bool) : List Bool := u.map (!·) ++ [true]

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame x))) < decodeNat (firstFrame x)) &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    (frameLt (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame x)) ||
      frameCountEq (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame x))) &&
    all2 voteOkRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    all2 (fun _ _ _ => true) [] (firstFrame w) (firstFrame (afterFrame x)) &&
    ssCheck (sameSS 1 (firstFrame (afterFrame (afterFrame (afterFrame w)))) (firstFrame w))
      (unframeBits (firstFrame w)) &&
    ssCheck (delSS (afterFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) (firstFrame w))
      (negMask (unframeBits (firstFrame w))) &&
    all2 candOkRaw (delimit (firstFrame (afterFrame (afterFrame x))) ++ (delimit (firstFrame w) ++
      (delimit (firstFrame (afterFrame w)) ++ firstFrame (afterFrame (afterFrame (afterFrame w))))))
      (firstFrame (firstFrame (afterFrame x))) (firstFrame (afterFrame (afterFrame w)))

-- Adapted from `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CondorcetConstructiveControlByDeletingVotersInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- Adapted from the private `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`.
private theorem decode_frames {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem natAt_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact decodeNat_of_decode (frameAt_decode h hj)
  · obtain ⟨bs, rfl, hf⟩ := decode_frames h
    rw [List.getD_eq_default _ _ (by omega)]
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    rfl

private theorem decode_headD {x : List Bool} {V : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some V) :
    bitDecode (α := List ℕ) (firstFrame x) = some (V.headD []) := by
  obtain ⟨bs, rfl, hf⟩ := decode_frames h
  cases hf with
  | nil => rfl
  | cons hba _ => simpa using hba

private theorem decode_bools {x : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) : x = bitEncode l := by
  obtain ⟨bs, rfl, hf⟩ := decode_frames h
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 2
  clear h
  induction hf with
  | nil => rfl
  | cons hba _ ih => rw [List.map_cons, ih, bool_eq_of_decode hba]; rfl

private theorem marks_decode {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) (mk : List Bool) :
    marks mk x = (List.replicate l.length mk).flatten := by
  obtain ⟨bs, rfl, hf⟩ := decode_frames h
  rw [Cslib.Complexity.PolynomialEncoding.StreamScan.marks_frames, hf.length_eq]

private theorem sum_pick_replicate (a : ℕ) (w : List Bool) :
    (pick (List.replicate w.length a) w).sum = a * w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [pick, List.replicate_succ, ih, Nat.mul_add, Nat.add_comm]

private theorem pick_append (as bs : List ℕ) (u v : List Bool) (h : as.length = u.length) :
    pick (as ++ bs) (u ++ v) = pick as u ++ pick bs v := by
  induction as generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b u => simp at h
  | cons a as ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b <;> simp [pick, ih u h]

private theorem sameSS_eq {x : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) (a : ℕ) (t : List Bool) :
    ssCheck (sameSS a t x) (unframeBits x) = decide (a * l.count true = decodeNat t) := by
  have he : sameSS a t x = Cslib.Complexity.Karp.encodeSS (List.replicate l.length a)
      (decodeNat t) := by
    rw [sameSS, marks_decode h, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.Karp.encodeSS, List.flatMap_replicate]
  have hx := decode_bools h
  subst hx
  rw [he, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, sum_pick_replicate, decide_eq_true_iff]

private theorem delSS_eq {x : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) (k s : List Bool) :
    ssCheck (delSS k s x) (negMask (unframeBits x)) =
      decide (l.count false + decodeNat s = decodeNat k) := by
  have he : delSS k s x = Cslib.Complexity.Karp.encodeSS
      (List.replicate l.length 1 ++ [decodeNat s]) (decodeNat k) := by
    simp only [delSS, marks_decode h, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.Karp.encodeSS, List.flatMap_append, List.flatMap_replicate,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hx := decode_bools h
  subst hx
  have hl : (List.replicate l.length 1).length = (l.map (!·)).length := by simp
  have hc : (l.map (!·)).count true = l.count false := by
    simp [List.count_eq_countP, List.countP_map, Function.comp_def]
  rw [he, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, Bool.eq_iff_iff,
    negMask, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick_append _ _ _ _ hl,
    List.sum_append, show List.replicate l.length 1 = List.replicate (l.map (!·)).length 1 by simp,
    sum_pick_replicate, hc, decide_eq_true_iff]
  simp [pick]

-- Copy of the private `countCheck_frames` of `KAnonymityMemNP.lean`.
private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

private theorem canon_eq {x : List Bool} {v : List ℕ} (h : bitDecode (α := List ℕ) x = some v) :
    countCheck false (canon x) [true, true] = decide v.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have he : canon (bs.map delimit).flatten =
      (((bs.map decodeNat).map encodeNat).map delimit).flatten := by
    rw [canon, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Function.comp_def]
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, he, countCheck_frames]
  generalize bs.map decodeNat = v
  have hinj : Function.Injective encodeNat := Computability.encodingNatBool.encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ v.map encodeNat
    · have := h a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro h a _
    have := h a; omega

private theorem voteOkRaw_eq (M : List Bool) {vr pr : List Bool} {v p : List ℕ}
    (hv : bitDecode vr = some v) (hp : bitDecode pr = some p) :
    voteOkRaw M vr pr = voteOk (decodeNat M) v p := by
  have h₁ : allF (fun M a => decide (decodeNat a < decodeNat M)) M vr =
      v.all fun a => decide (a < decodeNat M) :=
    allF_decode hv fun b a hb => by rw [decodeNat_of_decode hb]
  have h₂ : allF posOkRaw (delimit vr ++ pr) vr =
      v.all fun a => decide (p.getD a 0 < v.length) && decide (v.getD (p.getD a 0) 0 = a) :=
    allF_decode hv fun b a hb => by
      simp only [posOkRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hv,
        natAt_decode hp, natAt_decode hv, decodeNat_of_decode hb]
  simp only [voteOkRaw, voteOk, frameCountEq_decode hv, canon_eq hv, h₁, h₂]

private theorem candOkRaw_eq (C K' : List Bool) {kmr pr dr er : List Bool} {km : List Bool}
    {P : List (List ℕ)} {d : ℕ} {e : ℕ × List Bool} (hkm : bitDecode kmr = some km)
    (hP : bitDecode pr = some P) (hd : bitDecode dr = some d) (he : bitDecode er = some e) :
    candOkRaw (delimit C ++ (delimit kmr ++ (delimit pr ++ K'))) dr er =
      candOk (decodeNat C) km P (decodeNat K') d e := by
  obtain ⟨t, b⟩ := e
  obtain ⟨ht, hb⟩ := decode_pair_fields he
  have h₁ : all2 keepRaw [] (afterFrame er) kmr =
      (decide (b.length = km.length) && (b.zip km).all fun q => !q.1 || q.2) :=
    all2_decode (P := keepRaw) (Q := fun u k => !u || k) hb hkm fun x y u k hx hy => by
      simp [keepRaw, bool_eq_of_decode hx, bool_eq_of_decode hy]
  have h₂ : all2 beforeRaw (delimit C ++ dr) (afterFrame er) pr =
      (decide (b.length = P.length) &&
        (b.zip P).all fun q => !q.1 || before q.2 (decodeNat C) d) :=
    all2_decode (P := beforeRaw) (Q := fun u p => !u || before p (decodeNat C) d) hb hP
      fun x y u p hx hy => by
        simp [beforeRaw, before, bool_eq_of_decode hx, natAt_decode hy, decodeNat_of_decode hd]
  simp only [candOkRaw, candOk, firstFrame_delimit, afterFrame_delimit, h₁, h₂,
    sameSS_eq hb, decodeNat_of_decode hd, decodeNat_of_decode ht]

private theorem nonempty_eq (K : List Bool) : (!K.isEmpty) = decide (0 < decodeNat K) := by
  cases K with
  | nil => rfl
  | cons b K =>
    have := (decodeNat_eq_zero_iff (b :: K)).not.mpr (List.cons_ne_nil b K)
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool}
    {i : CondorcetConstructiveControlByDeletingVotersInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨m, V, c, k⟩ := i
  obtain ⟨km, P, D, K, s⟩ := T
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hk⟩ := decode_pair_fields hx₂
  obtain ⟨hkm, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hD, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hK, hs⟩ := decode_pair_fields hw₃
  have hvotes : all2 voteOkRaw (firstFrame x) (firstFrame (afterFrame x))
      (firstFrame (afterFrame w)) =
      (decide (V.length = P.length) && (V.zip P).all fun q => voteOk m q.1 q.2) := by
    rw [all2_decode (P := voteOkRaw) (Q := voteOk (decodeNat (firstFrame x))) hV hP
      fun _ _ _ _ hv hp => voteOkRaw_eq _ hv hp, decodeNat_of_decode hM]
  have hlen : all2 (fun _ _ _ => true) [] (firstFrame w) (firstFrame (afterFrame x)) =
      decide (km.length = V.length) := by
    rw [all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hkm hV
      fun _ _ _ _ _ _ => rfl]
    simp
  have hcand : all2 candOkRaw (delimit (firstFrame (afterFrame (afterFrame x))) ++
      (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame w)) ++
        firstFrame (afterFrame (afterFrame (afterFrame w))))))
      (firstFrame (firstFrame (afterFrame x))) (firstFrame (afterFrame (afterFrame w))) =
      (decide ((V.headD []).length = D.length) &&
        ((V.headD []).zip D).all fun q => candOk c km P K q.1 q.2) := by
    rw [all2_decode (P := candOkRaw)
      (Q := candOk (decodeNat (firstFrame (afterFrame (afterFrame x)))) km P
        (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame w))))))
      (decode_headD hV) hD fun _ _ _ _ hd he => candOkRaw_eq _ _ hkm hP hd he,
      decodeNat_of_decode hC, decodeNat_of_decode hK]
  simp only [checkRaw, check, hvotes, hlen, hcand, frameLt_decode hV, frameCountEq_decode hV,
    sameSS_eq hkm, delSS_eq hkm, nonempty_eq, decodeNat_of_decode hM, decodeNat_of_decode hC,
    decodeNat_of_decode hk, decodeNat_of_decode hK, decodeNat_of_decode hs, Nat.one_mul]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair polyAppend polyDelimit polyScan)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyNorm : IsPolyTime normalizeNat :=
  Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polyMarks (mk : List Bool) : IsPolyTime (marks mk) :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _

private theorem polyUnframe : IsPolyTime unframeBits :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _

private theorem polySS {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => ssCheck (f s) (g s) :=
  (polyPair hf hg).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polySameSS (a : ℕ) {t u : List Bool → List Bool} (ht : IsPolyTime t)
    (hu : IsPolyTime u) : IsPolyTime fun s => sameSS a (t s) (u s) :=
  polyAppend ((ht.comp polyNorm).comp polyDelimit) (hu.comp (polyMarks _))

private theorem polyNegMask : IsPolyTime negMask := by
  have he (u : List Bool) :
      scan (fun (_ : Unit) (b : Bool) => ((), [!b])) (fun _ => [true]) () u = negMask u := by
    induction u with
    | nil => rfl
    | cons b u ih => simp [scan, negMask, ih]
  simpa only [funext he] using
    polyScan (fun (_ : Unit) (b : Bool) => ((), [!b])) (fun _ => [true]) ()

private theorem polyVoteOkRaw : IsPolyTime fun s =>
    voteOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJ : IsPolyTime fun s => frameAt (afterFrame s) (afterFrame (firstFrame s)) :=
    polyFrameAt hA (hF.comp hA)
  have hPos : IsPolyTime fun s => posOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hJ (hF.comp hF)) (polyNatEq (polyFrameAt hJ (hF.comp hF)) hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq hF (hA.comp hF))
    (polyAllF (P := fun M a => decide (decodeNat a < decodeNat M)) (polyNatLt hA hF) hF
      (hA.comp hF)))
    ((polyPair ((hA.comp hF).comp
      (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
      (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)))
    (polyAllF hPos (polyPack (hA.comp hF) (hA.comp hA)) (hA.comp hF))

private theorem polyCandOkRaw : IsPolyTime fun s =>
    candOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hKeep : IsPolyTime fun s =>
      keepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hF))) (polyHead (hA.comp hA))
  have hBefore : IsPolyTime fun s =>
      beforeRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hF)))
      (polyNatLt (polyFrameAt (hF.comp hF) (hA.comp hA)) (polyFrameAt (hF.comp hA) (hA.comp hA)))
  have hC := hF.comp hF
  have hKM := (hF.comp hA).comp hF
  have hP := ((hF.comp hA).comp hA).comp hF
  have hK := ((hF.comp hA).comp hA).comp hA
  have hd := hA.comp hF
  have hT := (hA.comp hA).comp hF
  have hMA := (hA.comp hA).comp hA
  exact combine Bool.or (polyNatEq hd hC) (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 hKeep (polyConst []) hMA hKM) (polyAll2 hBefore (polyPack hC hd) hMA hP))
    (polySS (polySameSS 2 hT hMA) (hMA.comp polyUnframe))) (polyNatLt hK hT))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have xM := hX.comp hF
  have xV := (hX.comp hA).comp hF
  have xC := ((hX.comp hA).comp hA).comp hF
  have xK := ((hX.comp hA).comp hA).comp hA
  have wKM := hW.comp hF
  have wP := (hW.comp hA).comp hF
  have wD := ((hW.comp hA).comp hA).comp hF
  have wK := (((hW.comp hA).comp hA).comp hA).comp hF
  have wS := (((hW.comp hA).comp hA).comp hA).comp hA
  have hKMbits := wKM.comp polyUnframe
  have hDel : IsPolyTime fun s => delSS (afterFrame (afterFrame (afterFrame (X s))))
      (afterFrame (afterFrame (afterFrame (afterFrame (W s))))) (firstFrame (W s)) :=
    polyAppend (polyAppend ((xK.comp polyNorm).comp polyDelimit) (wKM.comp (polyMarks _)))
      ((wS.comp polyNorm).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt xC xM) (polyNotB (xK.comp polyIsEmpty)))
      (combine Bool.or (polyFrameLt xK xV) (polyFrameCountEq xK xV)))
    (polyAll2 polyVoteOkRaw xM xV wP))
    (polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true) (polyConst [])
      wKM xV))
    (polySS (polySameSS 1 wK wKM) hKMbits))
    (polySS hDel (hKMbits.comp polyNegMask)))
    (polyAll2 polyCandOkRaw (polyPack xC (polyPack wKM (polyPack wP wK))) (xV.comp hF) wD)

-- Adapted from `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyUnframe
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable CondorcetConstructiveControlByDeletingVotersInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list polyDecodable_bool)))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp

/-- **The certificate is short.** The certificate of a mask of the votes of a well-formed
instance is at most `16 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : CondorcetConstructiveControlByDeletingVotersInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {km : List Bool} (hkm : km.length = i.2.1.length) :
    (bitEncode (certificateOf i km)).length ≤ 16 * (x.length + 1) ^ 3 := by
  obtain ⟨m, V, c, k⟩ := i
  obtain ⟨hperm, -, -, hkV⟩ := hw
  dsimp only at hkm hperm hkV
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Vp, r₂, rfl, hVp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  set n := (delimit Mp ++ (delimit Vp ++ r₂)).length with hn
  have hVn : V.length ≤ n := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVp
    simp only [hn, List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (α := List ℕ) List.length
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hVp
  have hmn : ∀ v ∈ V, m ≤ n := by
    intro v hv
    have h₁ : v.length ≤ (V.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hv)
    have h₂ := (hperm v hv).length_eq
    simp only [List.length_range] at h₂
    simp only [hn, List.length_append, length_delimit]
    omega
  -- the positions
  have hP : (bitEncode (V.map (positions m))).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
    refine (length_encode_list_le _ (n * (2 * n + 1)) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hVn))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hm := hmn v hv
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n
      (by simpa [positions] using hm) fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hbv : b ∈ v := mem_of_perm (hperm v hv) (List.mem_range.mp hb)
    have hlt := List.idxOf_lt_length_of_mem hbv
    rw [(hperm v hv).length_eq, List.length_range] at hlt
    omega
  -- the entries of the candidates
  have hD : (bitEncode ((V.headD []).map fun d =>
      (2 * (maskFor V km c d).count true, maskFor V km c d))).length ≤
        n * (2 * (7 * n + 1) + 1) := by
    have hlenM (d : ℕ) : (maskFor V km c d).length = V.length := by simp [maskFor, hkm]
    have hhead : (V.headD []).length ≤ n := by
      cases V with
      | nil => simp
      | cons v₀ V₁ =>
        have := hmn v₀ (by simp)
        have h₂ := (hperm v₀ (by simp)).length_eq
        simp only [List.length_range] at h₂
        simp only [List.headD_cons]
        omega
    refine (length_encode_list_le _ (7 * n + 1) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hhead))
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    rw [length_encode_pair, length_bitEncode_bits, hlenM]
    have hc := List.count_le_length (a := true) (l := maskFor V km c d)
    rw [hlenM] at hc
    have : (bitEncode (2 * (maskFor V km c d).count true)).length ≤ 2 * n :=
      (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans (by omega)
    omega
  have hK : (bitEncode (km.count true)).length ≤ n :=
    (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans
      ((List.count_le_length).trans (hkm.trans_le hVn))
  have hS : (bitEncode (k - km.count false)).length ≤ n :=
    (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans (by omega)
  have hkmE : (bitEncode km).length = 3 * V.length := by rw [length_bitEncode_bits, hkm]
  simp only [certificateOf, length_encode_pair, hkmE]
  nlinarith [hP, hD, hK, hS, hVn]

/-- **CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem condorcetConstructiveControlByDeletingVoters_mem_NP :
    condorcetConstructiveControlByDeletingVotersDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := CondorcetConstructiveControlByDeletingVotersInstance) x with
  | none => simp [condorcetConstructiveControlByDeletingVotersDec, hx, verify]
  | some i =>
    simp only [condorcetConstructiveControlByDeletingVotersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, V', hsub, hdel, hwin⟩
      obtain ⟨km, hkm, rfl⟩ := exists_mask hsub
      refine ⟨bitEncode (certificateOf i km), length_certificateOf_le hx hw hkm, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      rw [checkRaw_eq hx (bitDecode_bitEncode _)]
      exact check_complete hw hkm hdel hwin
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨hdw, hc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hdw
      rw [checkRaw_eq hx hT] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters
