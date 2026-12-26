/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP

An instance `(m, V, W, c, k)` lists the registered votes `V` and the unregistered votes `W` over
the candidates `0, …, m - 1`, the distinguished candidate `c` and the bound `k`. A certificate
gives the number of voters of the enlarged election, the number of unregistered votes, the list
`0, …, m - 1`, the strictly increasing indices of the added votes, the added votes, and a record
for each candidate `d`: the strictly increasing list of the voters that rank `c` above `d`, with
the positions of `c` and `d` in each of their votes. The check `check i T` asks that

* the list `0, …, m - 1` is strictly increasing, below `m` and of length `m`, and each vote has
  length `m` and contains each entry of that list, so that it ranks every candidate once;
* `c < m` and `0 < k ≤ |W|`;
* the added votes are the votes of `W` at the given indices, and there are at most `k` of them;
* for each candidate `d ≠ c`, its record lists distinct voters of the enlarged election that rank
  `c` above `d` at the given positions, and the number of voters is below twice their number.

No count is computed: the number of voters is compared with the number of frames of the record's
list of voters written twice, and the other comparisons are of numbers with numbers or with
numbers of frames.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance in which
  adding the chosen votes makes `c` the Condorcet winner, and in a well-formed instance a sublist
  of at most `k` unregistered votes that does so gives a passing certificate, with at most
  `100 (|x| + 1)³` bits on an encoding `x` (`length_cert_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `condorcetConstructiveControlByAddingVoters_mem_NP`: the problem belongs to NP.

`map_eq_of_zip`, `mem_zip_map_self`, `decodeNat_eq_of_decode`, `verify` and its three decoding
lemmas `verify_of_decode`, `verify_of_decode_none_left` and `verify_of_decode_none_right` are copied
from the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `polyVerify` and the proof of
`condorcetConstructiveControlByAddingVoters_mem_NP` are adapted from its `polyVerify` and
`conjunctiveBooleanQuery_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)

/-! ### The check on decoded instances -/

/-- A record for a candidate `d`: the candidate, the strictly increasing list of the voters that
rank `c` above `d`, and for each of them the positions of `c` and `d` in their vote. -/
private abbrev Rec := ℕ × List ℕ × List (ℕ × ℕ)

/-- The certificate: the number of voters of the enlarged election, the number of unregistered
voters, the list `0, …, m - 1`, the strictly increasing list of the indices of the added votes, the
added votes, and the records of the candidates. -/
private abbrev Certificate := ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) × List Rec

/-- The pairs of each entry of a list with the next one, the last entry paired with the first. -/
private def cyc {α : Type} (l : List α) (d : α) : List (α × α) := l.zip (l.tail ++ [l.headD d])

/-- A strictly increasing list of numbers below `N`: each entry of `l ++ [N]` is below the next
one, cyclically, except `N`. -/
private def sortedBelow (N : ℕ) (l : List ℕ) : Bool :=
  l.all (fun a => decide (a < N)) &&
    (cyc (l ++ [N]) 0).all fun p => decide (p.1 < p.2) || decide (p.1 = N)

/-- A vote of length `m` that contains every entry of `R`. -/
private def voteOK (m : ℕ) (R : List ℕ) (v : List ℕ) : Bool :=
  decide (v.length = m) && R.all fun k => v.contains k

/-- A voter `j` of the election `E` and the positions `(i, i')` of `c` and `d` in its vote, with
`i < i'`. -/
private def pairOK (c d : ℕ) (E : List (List ℕ)) (p : ℕ × ℕ × ℕ) : Bool :=
  decide (p.2.1 < p.2.2) && decide (p.2.2 < (E.getD p.1 []).length) &&
    decide ((E.getD p.1 []).getD p.2.1 0 = c) && decide ((E.getD p.1 []).getD p.2.2 0 = d)

/-- The record `r` of the candidate `d` in an election `E` of `N` voters: its voters are strictly
increasing and below `N`, each ranks `c` above `d` at the given positions, and they are more than
half of the `N` voters. -/
private def candOK (c d : ℕ) (E : List (List ℕ)) (N : ℕ) (r : Rec) : Bool :=
  sortedBelow N r.2.1 &&
    (decide (r.2.1.length = r.2.2.length) && (r.2.1.zip r.2.2).all (pairOK c d E)) &&
    decide (N < (r.2.1 ++ r.2.1).length)

/-- The check of a certificate against a decoded instance. -/
private def check (i : CondorcetConstructiveControlByAddingVotersInstance) (T : Certificate) :
    Bool :=
  sortedBelow i.1 T.2.2.1 && decide (T.2.2.1.length = i.1) &&
    i.2.1.all (voteOK i.1 T.2.2.1) && i.2.2.1.all (voteOK i.1 T.2.2.1) &&
    decide (i.2.2.2.1 < i.1) && decide (0 < i.2.2.2.2) &&
    (decide (i.2.2.2.2 < i.2.2.1.length) || decide (i.2.2.1.length = i.2.2.2.2)) &&
    decide (i.2.2.1.length = T.2.1) && sortedBelow T.2.1 T.2.2.2.1 &&
    !decide (i.2.2.2.2 < T.2.2.2.1.length) &&
    (decide (T.2.2.2.1.length = T.2.2.2.2.1.length) &&
      (T.2.2.2.1.zip T.2.2.2.2.1).all fun p =>
        decide (p.1 < i.2.2.1.length) && decide (i.2.2.1.getD p.1 [] = p.2)) &&
    decide ((i.2.1 ++ T.2.2.2.2.1).length = T.1) &&
    T.2.2.1.all fun d => decide (d = i.2.2.2.1) ||
      T.2.2.2.2.2.any fun r => decide (r.1 = d) &&
        candOK i.2.2.2.1 d (i.2.1 ++ T.2.2.2.2.1) T.1 r

/-! ### Soundness -/

-- The pairs of `l` with its successors, the last paired with `h`, give a chain.
private theorem isChain_of_zip {α : Type} {R : α → α → Prop} {f : α × α → Bool}
    (hf : ∀ a b, f (a, b) = true → R a b) :
    ∀ (l : List α) (h : α), (l.zip (l.tail ++ [h])).all f = true → List.IsChain R l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, h, hall => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at hall
    exact .cons_cons (hf a b hall.1) (isChain_of_zip hf (b :: t) h (by simpa using hall.2))

private theorem isChain_lt_of {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (fun a b => a < b ∨ a = N) (l ++ [N]) → List.IsChain (· < ·) l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, hl, hc => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
    refine .cons_cons ?_ (isChain_lt_of (b :: t) (fun x hx => hl x (by simp [hx]))
      (by simpa using hc.2))
    rcases hc.1 with h | h
    · exact h
    · exact absurd h (hl a (by simp)).ne

private theorem of_sortedBelow {N : ℕ} {l : List ℕ} (h : sortedBelow N l = true) :
    (∀ a ∈ l, a < N) ∧ l.Pairwise (· < ·) := by
  simp only [sortedBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hc := isChain_of_zip (R := fun a b => a < b ∨ a = N)
    (f := fun p => decide (p.1 < p.2) || decide (p.1 = N)) (fun a b hab => by simpa using hab)
    (l ++ [N]) _ (List.all_eq_true.2 h.2)
  exact List.sortedLT_iff_pairwise.1 (List.sortedLT_iff_isChain.2 (isChain_lt_of l h.1 hc))

private theorem mem_of_cover {M : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < M) (hnd : l.Nodup)
    (hlen : l.length = M) {k : ℕ} (hk : k < M) : k ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range M := fun a ha =>
    Finset.mem_range.2 (hl a (List.mem_toFinset.1 ha))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen])
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hk)

-- A vote of length `m` that contains every candidate below `m` ranks all the candidates.
private theorem perm_range_of {m : ℕ} {v : List ℕ} (hlen : v.length = m)
    (hmem : ∀ k < m, k ∈ v) : v.Perm (List.range m) :=
  ((List.nodup_range).subperm fun k hk => hmem k (List.mem_range.1 hk)).perm_of_length_le
    (by simp [hlen]) |>.symm

private theorem map_eq_of_zip {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (t : List Y), us.length = t.length → (∀ p ∈ us.zip t, f p.1 = p.2) →
      us.map f = t
  | [], [], _, _ => rfl
  | u :: us, e :: t, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, map_eq_of_zip f us t hl h.2]

-- The entries of a list at strictly increasing indices form a sublist.
private theorem map_getD_sublist {α : Type} (W : List α) (d : α) {J : List ℕ}
    (hJ : J.Pairwise (· < ·)) (hb : ∀ j ∈ J, j < W.length) : (J.map (W.getD · d)).Sublist W := by
  have h := List.map_getElem_sublist (l := W) (is := J.pmap (fun j h => (⟨j, h⟩ : Fin W.length)) hb)
    (by
      rw [List.pairwise_pmap]
      exact hJ.imp fun h _ _ => h)
  convert h using 1
  rw [List.map_pmap]
  conv_lhs => rw [← List.pmap_eq_map (p := fun j => j < W.length) (H := hb)]
  refine List.pmap_congr_left _ fun j hj h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₁]

private theorem mem_zip_of_mem_left {X Y : Type} {us : List X} {t : List Y}
    (hl : us.length = t.length) {u : X} (hu : u ∈ us) : ∃ y, (u, y) ∈ us.zip t := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  exact ⟨t[k]'(hl ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [hk, ← hl], by simp⟩⟩

/-- The order of a vote on two candidates read off their positions: in a vote without repeated
candidates, `c` at position `i` and `d` at position `i' > i` means that `c` is preferred. -/
private theorem voteOrder_lt_of {m : ℕ} {v : List ℕ} (hnd : v.Nodup) {a d : Fin m} {i i' : ℕ}
    (hii : i < i') (hi' : i' < v.length) (ha : v.getD i 0 = a) (hd : v.getD i' 0 = d) :
    (voteOrder (m := m) v).lt a d := by
  have hi : i < v.length := hii.trans hi'
  rw [List.getD_eq_getElem _ _ hi] at ha
  rw [List.getD_eq_getElem _ _ hi'] at hd
  have h₁ : v.idxOf (a : ℕ) = i := by rw [← ha]; exact hnd.idxOf_getElem i hi
  have h₂ : v.idxOf (d : ℕ) = i' := by rw [← hd]; exact hnd.idxOf_getElem i' hi'
  exact Or.inl (by rw [h₁, h₂]; exact hii)

/-- **Soundness.** A passing certificate gives a well-formed instance in which adding the chosen
votes makes `c` the Condorcet winner. -/
private theorem check_sound {i : CondorcetConstructiveControlByAddingVotersInstance}
    {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ CondorcetConstructiveControlByAddingVotersFeasible i := by
  classical
  obtain ⟨m, V, W, c, K⟩ := i
  obtain ⟨N, NW, R, J, W', D⟩ := T
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hRl⟩, hV⟩, hW⟩, hc⟩, hK⟩, hKW⟩, hNW⟩, hJ⟩, hJK⟩, ⟨hJW, hzip⟩⟩, hN⟩,
    hD⟩ := h
  obtain ⟨hRb, hRp⟩ := of_sortedBelow hR
  have hcov : ∀ k < m, k ∈ R := fun k hk => mem_of_cover hRb hRp.nodup hRl hk
  have hvote : ∀ v, voteOK m R v = true → v.Perm (List.range m) := by
    intro v hv
    simp only [voteOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    exact perm_range_of hv.1 fun k hk => List.contains_iff_mem.1 (hv.2 k (hcov k hk))
  obtain ⟨hJb, hJp⟩ := of_sortedBelow hJ
  have hW' : J.map (W.getD · []) = W' :=
    map_eq_of_zip _ J W' hJW fun p hp => (hzip p hp).2
  have hsub : W'.Sublist W := hW' ▸ map_getD_sublist W [] hJp fun j hj => hNW ▸ hJb j hj
  refine ⟨⟨fun v hv => hvote v (hV v hv), fun v hv => hvote v (hW v hv), hc, hK,
    show K ≤ W.length by omega⟩,
    W', hsub, by rw [← hW', List.length_map]; exact hJK, ?_⟩
  -- Every vote of the enlarged election ranks all the candidates.
  have hE : ∀ v ∈ V ++ W', v.Nodup := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact (hvote v (hV v hv)).nodup_iff.2 List.nodup_range
    · exact (hvote v (hW v (hsub.subset hv))).nodup_iff.2 List.nodup_range
  intro a d ha hda
  have hdc : (d : ℕ) ≠ c := fun h => hda (Fin.ext (by rw [h, ha]))
  obtain ⟨r, hr, hrd, hcand⟩ := (hD d (hcov d d.isLt)).resolve_left hdc
  obtain ⟨d', Jd, Pd⟩ := r
  simp only at hrd
  subst hrd
  simp only [candOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcand
  obtain ⟨⟨hJd, hlen, hpairs⟩, hmaj⟩ := hcand
  obtain ⟨hJdb, hJdp⟩ := of_sortedBelow hJd
  -- The voters of the record support `c` against `d`.
  set E := V ++ W'
  have hsup : (Jd.pmap (fun j h => (⟨j, h⟩ : Fin E.length))
      fun j hj => hN ▸ hJdb j hj).toFinset ⊆ supporters (profile m E) a d := by
    intro j hj
    simp only [List.mem_toFinset, List.mem_pmap] at hj
    obtain ⟨j', hj', rfl⟩ := hj
    obtain ⟨p, hp⟩ := mem_zip_of_mem_left hlen hj'
    have hpk := hpairs (j', p) hp
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hpk
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hpk
    have hjE : j' < E.length := hN ▸ hJdb j' hj'
    rw [List.getD_eq_getElem _ _ hjE] at h₂ h₃ h₄
    rw [supporters, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      voteOrder_lt_of (hE _ (List.getElem_mem hjE)) h₁ h₂ (by rw [h₃, ha]) h₄⟩
  have hcard := Finset.card_le_card hsup
  rw [List.toFinset_card_of_nodup (hJdp.nodup.pmap fun _ _ _ _ h => by
      simpa using h), List.length_pmap] at hcard
  simp only [List.length_append] at hmaj
  change Fintype.card (Fin E.length) < 2 * _
  rw [Fintype.card_fin]
  change E.length < 2 * (supporters (profile m E) a d).card
  omega

/-! ### Completeness -/

private theorem zip_append_all {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (· < ·) l → ∀ h : ℕ,
      ((l ++ [N]).zip ((l ++ [N]).tail ++ [h])).all
        (fun p => decide (p.1 < p.2) || decide (p.1 = N)) = true
  | [], _, _, h => by simp
  | [a], hl, _, h => by simp [hl a (by simp)]
  | a :: b :: t, hl, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have ih := zip_append_all (b :: t) (fun x hx => hl x (by simp [hx])) hc.2 h
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons] at ih ⊢
    simp only [Bool.and_eq_true]
    exact ⟨by simp [hc.1], ih⟩

private theorem sortedBelow_of {N : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < N)
    (hs : l.Pairwise (· < ·)) : sortedBelow N l = true := by
  simp only [sortedBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨hl, List.all_eq_true.1 (zip_append_all l hl
    (List.sortedLT_iff_isChain.1 (List.sortedLT_iff_pairwise.2 hs)) _)⟩

private theorem mem_zip_map_self {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (p : X × Y), p ∈ us.zip (us.map f) → p.1 ∈ us ∧ p.2 = f p.1
  | [], _, h => by simp at h
  | u :: us, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_zip_map_self f us p h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- A vote ranks `a` above `b`, as `voteOrder` compares candidates. -/
private def prefB (v : List ℕ) (a b : ℕ) : Bool :=
  decide (v.idxOf a < v.idxOf b) || (decide (v.idxOf a = v.idxOf b) && decide (a < b))

private theorem voteOrder_lt_iff {m : ℕ} (v : List ℕ) (a b : Fin m) :
    (voteOrder (m := m) v).lt a b ↔ prefB v a b = true := by
  simp only [prefB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- The voters of an election `E` that rank `c` above `d`, in increasing order. -/
private def supL (c d : ℕ) (E : List (List ℕ)) : List ℕ :=
  (List.range E.length).filter fun j => prefB (E.getD j []) c d

/-- The positions of `c` and `d` in the votes of the voters of `supL c d E`. -/
private def posL (c d : ℕ) (E : List (List ℕ)) : List (ℕ × ℕ) :=
  (supL c d E).map fun j => ((E.getD j []).idxOf c, (E.getD j []).idxOf d)

private theorem card_supporters {m : ℕ} (E : List (List ℕ)) (a d : Fin m) :
    (supporters (profile m E) a d).card = (supL a d E).length := by
  classical
  rw [← List.toFinset_card_of_nodup (show (supL a d E).Nodup from List.nodup_range.filter _)]
  have h : (supporters (profile m E) a d).map Fin.valEmbedding = (supL a d E).toFinset := by
    ext j
    simp only [supporters, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, supL, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i.isLt, ?_⟩
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact (voteOrder_lt_iff _ a d).1 hi
    · rintro ⟨hj, hp⟩
      refine ⟨⟨j, hj⟩, ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ hj] at hp
      exact (voteOrder_lt_iff _ a d).2 hp
  rw [← h, Finset.card_map]

open Classical in
/-- The indices of the votes of a sublist `W'` of `W`, in increasing order. -/
private noncomputable def idxs (W W' : List (List ℕ)) : List ℕ :=
  if h : W'.Sublist W then (Classical.choose (List.sublist_eq_map_getElem h)).map Fin.val
  else []

/-- The certificate of a sublist `W'` of the unregistered votes. -/
private noncomputable def certificateOf (i : CondorcetConstructiveControlByAddingVotersInstance)
    (W' : List (List ℕ)) : Certificate :=
  ((i.2.1 ++ W').length, i.2.2.1.length, List.range i.1, idxs i.2.2.1 W', W',
    (List.range i.1).map fun d => (d, supL i.2.2.2.1 d (i.2.1 ++ W'),
      posL i.2.2.2.1 d (i.2.1 ++ W')))

/-- **Completeness.** A well-formed instance in which adding a sublist `W'` of at most `k`
unregistered votes makes `c` the Condorcet winner passes the certificate of `W'`. -/
private theorem check_complete {i : CondorcetConstructiveControlByAddingVotersInstance}
    (hw : WellFormed i) {W' : List (List ℕ)} (hsub : W'.Sublist i.2.2.1)
    (hlen : W'.length ≤ i.2.2.2.2) (hwin : IsCondorcetWinner i.1 (i.2.1 ++ W') i.2.2.2.1) :
    check i (certificateOf i W') = true := by
  classical
  obtain ⟨m, V, W, c, K⟩ := i
  obtain ⟨hV, hW, hc, hK, hKW⟩ := hw
  dsimp only at hsub hlen hwin hV hW hc hK hKW
  obtain ⟨hidx, hidxp⟩ := Classical.choose_spec (List.sublist_eq_map_getElem hsub)
  set is := Classical.choose (List.sublist_eq_map_getElem hsub)
  have hJ : idxs W W' = is.map Fin.val := by simp [idxs, hsub, is]
  have hvoteOK : ∀ v, v.Perm (List.range m) → voteOK m (List.range m) v = true := by
    intro v hv
    simp only [voteOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨by simp [hv.length_eq], fun k hk => List.contains_iff_mem.2 (hv.mem_iff.2 hk)⟩
  have hE : ∀ v ∈ V ++ W', v.Perm (List.range m) := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hV v hv
    · exact hW v (hsub.subset hv)
  simp only [check, certificateOf, hJ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt,
    List.length_range, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, trivial⟩, fun v hv => hvoteOK v (hV v hv)⟩,
    fun v hv => hvoteOK v (hW v hv)⟩, hc⟩, hK⟩, by omega⟩, trivial⟩, ?_⟩, ?_⟩, ?_, ?_⟩, trivial⟩,
    ?_⟩
  · exact sortedBelow_of (fun a ha => List.mem_range.1 ha) List.pairwise_lt_range
  · refine sortedBelow_of (fun a ha => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact j.isLt
    · exact List.pairwise_map.2 (hidxp.imp fun h => h)
  · rw [hidx, List.length_map] at hlen
    exact hlen
  · rw [hidx, List.length_map]
  · intro p hp
    rw [hidx, List.zip_map'] at hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨j.isLt, by simp⟩
  · intro d hd
    by_cases hdc : d = c
    · exact Or.inl hdc
    refine Or.inr ⟨(d, supL c d (V ++ W'), posL c d (V ++ W')), List.mem_map.2 ⟨d, hd, rfl⟩,
      rfl, ?_⟩
    have hdm : d < m := List.mem_range.1 hd
    simp only [candOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, by simp [posL], fun p hp => ?_⟩, ?_⟩
    · refine sortedBelow_of (fun j hj => ?_) ?_
      · exact List.mem_range.1 (List.mem_filter.1 hj).1
      · exact List.pairwise_lt_range.filter _
    · obtain ⟨hp1, hp2⟩ := mem_zip_map_self _ _ p hp
      obtain ⟨j, i₁, i₂⟩ := p
      dsimp only at hp1 hp2
      obtain ⟨⟩ := hp2
      simp only [supL, List.mem_filter, List.mem_range] at hp1
      obtain ⟨hj, hpref⟩ := hp1
      rw [List.getD_eq_getElem _ _ hj] at hpref ⊢
      have hv := hE _ (List.getElem_mem hj)
      have hcv : c ∈ (V ++ W')[j] := hv.mem_iff.2 (List.mem_range.2 hc)
      have hdv : d ∈ (V ++ W')[j] := hv.mem_iff.2 (List.mem_range.2 hdm)
      have hci := List.idxOf_lt_length_of_mem hcv
      have hdi := List.idxOf_lt_length_of_mem hdv
      have hne : (V ++ W')[j].idxOf c ≠ (V ++ W')[j].idxOf d := fun h => hdc (by
        rw [← List.getElem_idxOf hdi, ← List.getElem_idxOf hci]
        simp only [h])
      simp only [prefB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpref
      have hlt : (V ++ W')[j].idxOf c < (V ++ W')[j].idxOf d :=
        hpref.resolve_right fun h => hne h.1
      simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.getD_eq_getElem _ _ hj]
      refine ⟨⟨⟨hlt, hdi⟩, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hci, List.getElem_idxOf hci]
      · rw [List.getD_eq_getElem _ _ hdi, List.getElem_idxOf hdi]
    · have h := hwin ⟨c, hc⟩ ⟨d, hdm⟩ rfl (fun h => hdc (congrArg Fin.val h))
      change Fintype.card (Fin (V ++ W').length) < 2 * _ at h
      rw [Fintype.card_fin, card_supporters] at h
      dsimp only at h
      simp only [List.length_append] at h ⊢
      omega

/-! ### The check on raw bit strings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The frames of a raw list with the first frame moved to the end. -/
private def rot (L : List Bool) : List Bool := afterFrame L ++ delimit (firstFrame L)

/-- A number `v` in a raw list `L` of numbers. -/
private def memRaw (v L : List Bool) : Bool :=
  anyF (fun v a => decide (decodeNat a = decodeNat v)) v L

/-- A strictly increasing raw list `L` of numbers below `N`. -/
private def sortedRaw (N L : List Bool) : Bool :=
  allF (fun N a => decide (decodeNat a < decodeNat N)) N L &&
    all2 (fun N a b => decide (decodeNat a < decodeNat b) || decide (decodeNat a = decodeNat N)) N
      (L ++ delimit N) (rot (L ++ delimit N))

/-- A vote `v` of length `m` that contains every entry of `R`, with the context
`c = delimit m ++ R`. -/
private def voteRaw (c v : List Bool) : Bool :=
  frameCountEq (firstFrame c) v && allF (fun v k => memRaw k v) v (afterFrame c)

/-- Two lists of numbers with equal entries. -/
private def listEqRaw (a b : List Bool) : Bool :=
  all2 (fun _ x y => decide (decodeNat x = decodeNat y)) [] a b

/-- An added vote `w` equal to the vote at index `j` of `W`. -/
private def chosenRaw (W j w : List Bool) : Bool :=
  frameLt j W && listEqRaw (frameAt j W) w

/-- A voter `j` of the election `E` and the positions `p` of `c` and `d` in its vote, with the
context `delimit E ++ delimit c ++ d`. -/
private def pairRaw (c j p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (afterFrame p)) &&
    frameLt (afterFrame p) (frameAt j (firstFrame c)) &&
    decide (decodeNat (frameAt (firstFrame p) (frameAt j (firstFrame c))) =
      decodeNat (firstFrame (afterFrame c))) &&
    decide (decodeNat (frameAt (afterFrame p) (frameAt j (firstFrame c))) =
      decodeNat (afterFrame (afterFrame c)))

/-- The record `r` of the candidate `d`, with the context `x = delimit C ++ d` where
`C = delimit c ++ delimit N ++ delimit E ++ D`. -/
private def candRaw (x r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (afterFrame x)) &&
    (sortedRaw (firstFrame (afterFrame (firstFrame x))) (firstFrame (afterFrame r)) &&
      all2 pairRaw (delimit (firstFrame (afterFrame (afterFrame (firstFrame x)))) ++
          (delimit (firstFrame (firstFrame x)) ++ afterFrame x))
        (firstFrame (afterFrame r)) (afterFrame (afterFrame r)) &&
      frameLt (firstFrame (afterFrame (firstFrame x)))
        (firstFrame (afterFrame r) ++ firstFrame (afterFrame r)))

/-- A candidate `d` that is `c` or has a passing record in `D`, with the context
`C = delimit c ++ delimit N ++ delimit E ++ D`. -/
private def outerRaw (C d : List Bool) : Bool :=
  decide (decodeNat d = decodeNat (firstFrame C)) ||
    anyF candRaw (delimit C ++ d) (afterFrame (afterFrame (afterFrame C)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  sortedRaw (firstFrame x) (firstFrame (afterFrame (afterFrame w))) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame w))) &&
    allF voteRaw (delimit (firstFrame x) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame x)) &&
    allF voteRaw (delimit (firstFrame x) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame x))) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame x)))) <
      decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x))))) &&
    (frameLt (afterFrame (afterFrame (afterFrame (afterFrame x))))
        (firstFrame (afterFrame (afterFrame x))) ||
      frameCountEq (afterFrame (afterFrame (afterFrame (afterFrame x))))
        (firstFrame (afterFrame (afterFrame x)))) &&
    frameCountEq (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame x))) &&
    sortedRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    !frameLt (afterFrame (afterFrame (afterFrame (afterFrame x))))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    all2 chosenRaw (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) &&
    frameCountEq (firstFrame w) (firstFrame (afterFrame x) ++
      firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) &&
    allF outerRaw (delimit (firstFrame (afterFrame (afterFrame (afterFrame x)))) ++
        (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame x) ++
          firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) ++
          afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
      (firstFrame (afterFrame (afterFrame w)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CondorcetConstructiveControlByAddingVotersInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decode_flatten {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : bs.mapM (bitDecode (α := α)) = some as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, h]

private theorem blocks_of_list {α : Type} [BitstringEncoding α] {L : List Bool} {l : List α}
    (hL : bitDecode (α := List α) L = some l) :
    ∃ bs : List (List Bool), L = (bs.map delimit).flatten ∧
      bs.mapM (bitDecode (α := α)) = some l := by
  obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hL
  rw [Option.mem_def] at hbs hm
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, hm⟩

private theorem decode_append {α : Type} [BitstringEncoding α] {L₁ L₂ : List Bool}
    {l₁ l₂ : List α} (h₁ : bitDecode (α := List α) L₁ = some l₁)
    (h₂ : bitDecode (α := List α) L₂ = some l₂) :
    bitDecode (α := List α) (L₁ ++ L₂) = some (l₁ ++ l₂) := by
  obtain ⟨bs₁, rfl, hm₁⟩ := blocks_of_list h₁
  obtain ⟨bs₂, rfl, hm₂⟩ := blocks_of_list h₂
  rw [← List.flatten_append, ← List.map_append]
  exact decode_flatten (by simp [List.mapM_append, hm₁, hm₂])

private theorem decode_frame {α : Type} [BitstringEncoding α] {B : List Bool} {b : α}
    (hB : bitDecode (α := α) B = some b) : bitDecode (α := List α) (delimit B) = some [b] := by
  have h := decode_flatten (bs := [B]) (as := [b]) (by simp [hB])
  simpa using h

private theorem decode_rot {α : Type} [BitstringEncoding α] {L : List Bool} {a : α}
    {l : List α} (hL : bitDecode (α := List α) L = some (a :: l)) :
    bitDecode (α := List α) (rot L) = some (l ++ [a]) ∧
      bitDecode (α := α) (firstFrame L) = some a := by
  obtain ⟨bs, rfl, hm⟩ := blocks_of_list hL
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    rw [List.mapM_cons] at hm
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hm
    | some a' =>
      cases hr : bs.mapM (bitDecode (α := α)) with
      | none => simp [hb, hr] at hm
      | some l' =>
        simp only [hb, hr, Option.pure_def] at hm
        obtain ⟨rfl, rfl⟩ := hm
        simp only [List.map_cons, List.flatten_cons, rot, firstFrame_delimit, afterFrame_delimit]
        exact ⟨decode_append (decode_flatten hr) (decode_frame hb), hb⟩

-- The frame of a raw list at a binary index, the default value past its end.
private theorem frameAt_decodeD {β : Type} [BitstringEncoding β] {X : List Bool} {xs : List β}
    (hX : bitDecode (α := List β) X = some xs) {d : β} (hd : bitDecode (α := β) [] = some d)
    (j : List Bool) : bitDecode (α := β) (frameAt j X) = some (xs.getD (decodeNat j) d) := by
  by_cases h : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact frameAt_decode hX h
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hX
    rw [Option.mem_def] at hbs hm
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have hf : frameAt j X = [] := by
      simp only [frameAt, hbs]
      exact List.getD_eq_default _ _ (by omega)
    rw [hf]
    exact hd

private theorem decode_nil_list : bitDecode (α := List ℕ) [] = some [] := rfl

private theorem decode_nil_nat : bitDecode (α := ℕ) [] = some 0 := rfl

private theorem memRaw_eq {v L : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    memRaw v L = l.contains (decodeNat v) :=
  (anyF_decode hL fun b a hb => by rw [decodeNat_eq_of_decode hb]; rfl).trans List.any_beq'

private theorem sortedRaw_eq {N L : List Bool} {l : List ℕ} (hL : bitDecode L = some l) :
    sortedRaw N L = sortedBelow (decodeNat N) l := by
  have hA := decode_append hL (decode_frame (rfl : bitDecode (α := ℕ) N = some (decodeNat N)))
  obtain ⟨a, l', hal⟩ : ∃ a l', l ++ [decodeNat N] = a :: l' :=
    List.exists_cons_of_ne_nil (by simp)
  rw [hal] at hA
  have hR := (decode_rot hA).1
  simp only [sortedRaw, sortedBelow, cyc, hal, List.tail_cons, List.headD_cons]
  rw [allF_decode hL fun b a hb => by rw [decodeNat_eq_of_decode hb],
    all2_decode hA hR fun u v a b hu hv => by
      rw [decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv]]
  simp

private theorem voteRaw_eq {M Rr v : List Bool} {R l : List ℕ} (hR : bitDecode Rr = some R)
    (hv : bitDecode v = some l) : voteRaw (delimit M ++ Rr) v = voteOK (decodeNat M) R l := by
  simp only [voteRaw, voteOK, firstFrame_delimit, afterFrame_delimit]
  rw [frameCountEq_decode hv,
    allF_decode hR fun b a hb => by rw [memRaw_eq hv, decodeNat_eq_of_decode hb]]

private theorem all_zip_eq_iff : ∀ (la lb : List ℕ),
    (decide (la.length = lb.length) && (la.zip lb).all fun p => decide (p.1 = p.2)) =
      decide (la = lb)
  | [], [] => rfl
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: la, b :: lb => by
    have ih := all_zip_eq_iff la lb
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
      List.cons.injEq] at ih ⊢
    rw [Bool.eq_iff_iff] at ih ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    constructor
    · rintro ⟨hl, hab, hrest⟩
      exact ⟨hab, ih.1 ⟨hl, hrest⟩⟩
    · rintro ⟨hab, hrest⟩
      exact ⟨(ih.2 hrest).1, hab, (ih.2 hrest).2⟩

private theorem listEqRaw_eq {a b : List Bool} {la lb : List ℕ} (ha : bitDecode a = some la)
    (hb : bitDecode b = some lb) : listEqRaw a b = decide (la = lb) := by
  rw [listEqRaw, all2_decode ha hb fun x y p q hx hy => by
    rw [decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy]]
  exact all_zip_eq_iff la lb

private theorem chosenRaw_eq {Wr j w : List Bool} {W : List (List ℕ)} {j' : ℕ} {w' : List ℕ}
    (hW : bitDecode Wr = some W) (hj : bitDecode (α := ℕ) j = some j')
    (hw : bitDecode w = some w') :
    chosenRaw Wr j w = (decide (j' < W.length) && decide (W.getD j' [] = w')) := by
  simp only [chosenRaw]
  rw [frameLt_decode hW, listEqRaw_eq (frameAt_decodeD hW decode_nil_list j) hw,
    decodeNat_eq_of_decode hj]

private theorem pairRaw_eq {Er cr d j p : List Bool} {E : List (List ℕ)} {c j' : ℕ}
    {q : ℕ × ℕ} (hE : bitDecode Er = some E) (hc : bitDecode (α := ℕ) cr = some c)
    (hj : bitDecode (α := ℕ) j = some j') (hp : bitDecode p = some q) :
    pairRaw (delimit Er ++ (delimit cr ++ d)) j p = pairOK c (decodeNat d) E (j', q) := by
  obtain ⟨i, i'⟩ := q
  obtain ⟨hi, hi'⟩ := decode_pair_fields hp
  have hv := frameAt_decodeD hE decode_nil_list j
  rw [decodeNat_eq_of_decode hj] at hv
  have h₁ := decodeNat_eq_of_decode (frameAt_decodeD hv decode_nil_nat (firstFrame p))
  have h₂ := decodeNat_eq_of_decode (frameAt_decodeD hv decode_nil_nat (afterFrame p))
  rw [decodeNat_eq_of_decode hi] at h₁
  rw [decodeNat_eq_of_decode hi'] at h₂
  simp only [pairRaw, pairOK, firstFrame_delimit, afterFrame_delimit, frameLt_decode hv,
    decodeNat_eq_of_decode hi, decodeNat_eq_of_decode hi', decodeNat_eq_of_decode hc, h₁, h₂]

private theorem candRaw_eq {cr Nr Er Dr dr r : List Bool} {c N : ℕ} {E : List (List ℕ)}
    {rec : Rec} (hc : bitDecode (α := ℕ) cr = some c) (hN : bitDecode (α := ℕ) Nr = some N)
    (hE : bitDecode Er = some E) (hr : bitDecode r = some rec) :
    candRaw (delimit (delimit cr ++ (delimit Nr ++ (delimit Er ++ Dr))) ++ dr) r =
      (decide (rec.1 = decodeNat dr) && candOK c (decodeNat dr) E N rec) := by
  obtain ⟨d', Jd, Pd⟩ := rec
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hr
  obtain ⟨hJ, hP⟩ := decode_pair_fields h₂
  simp only [candRaw, candOK, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h₁]
  rw [sortedRaw_eq hJ, all2_decode hJ hP fun j p j' q hj hp => pairRaw_eq hE hc hj hp,
    frameLt_decode (decode_append hJ hJ), decodeNat_eq_of_decode hN]

private theorem outerRaw_eq {cr Nr Er Dr dr : List Bool} {c N : ℕ} {E : List (List ℕ)}
    {D : List Rec} (hc : bitDecode (α := ℕ) cr = some c) (hN : bitDecode (α := ℕ) Nr = some N)
    (hE : bitDecode Er = some E) (hD : bitDecode Dr = some D) :
    outerRaw (delimit cr ++ (delimit Nr ++ (delimit Er ++ Dr))) dr =
      (decide (decodeNat dr = c) || D.any fun r => decide (r.1 = decodeNat dr) &&
        candOK c (decodeNat dr) E N r) := by
  simp only [outerRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hc]
  rw [anyF_decode hD fun r rec hr => candRaw_eq hc hN hE hr]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool}
    {i : CondorcetConstructiveControlByAddingVotersInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨m, V, W, c, K⟩ := i
  obtain ⟨N, NW, R, J, W', D⟩ := T
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hW, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hc, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hN, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hNW, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hJ, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hW', hD⟩ := decode_pair_fields hw₄
  have hE := decode_append hV hW'
  simp only [checkRaw, check]
  rw [sortedRaw_eq hR, frameCountEq_decode hR,
    allF_decode hV fun v l hv => voteRaw_eq hR hv, allF_decode hW fun v l hv => voteRaw_eq hR hv,
    frameLt_decode hW, frameCountEq_decode hW, frameCountEq_decode hW, sortedRaw_eq hJ,
    frameLt_decode hJ, all2_decode hJ hW' fun j v j' v' hj hv => chosenRaw_eq hW hj hv,
    frameCountEq_decode hE,
    allF_decode hR fun d d' hd => by rw [outerRaw_eq hc hN hE hD, decodeNat_eq_of_decode hd],
    decodeNat_eq_of_decode hm, decodeNat_eq_of_decode hc, decodeNat_eq_of_decode hK,
    decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hNW, decodeNat_eq_of_decode decode_nil_nat]

private theorem verify_of_decode {x w : List Bool}
    {i : CondorcetConstructiveControlByAddingVotersInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := CondorcetConstructiveControlByAddingVotersInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

private theorem polyRot {L : List Bool → List Bool} (hL : IsPolyTime L) :
    IsPolyTime fun s => rot (L s) :=
  polyAppend (hL.comp polyAfterFrame) ((hL.comp polyFirstFrame).comp polyDelimit)

private theorem polyMemRaw {V L : List Bool → List Bool} (hV : IsPolyTime V)
    (hL : IsPolyTime L) : IsPolyTime fun s => memRaw (V s) (L s) :=
  polyAnyF (P := fun v a => decide (decodeNat a = decodeNat v))
    (polyNatEq polyAfterFrame polyFirstFrame) hV hL

private theorem polySortedRaw {N L : List Bool → List Bool} (hN : IsPolyTime N)
    (hL : IsPolyTime L) : IsPolyTime fun s => sortedRaw (N s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL' : IsPolyTime fun s => L s ++ delimit (N s) := polyAppend hL (hN.comp polyDelimit)
  have hStep : IsPolyTime fun s => (fun N a b => decide (decodeNat a < decodeNat b) ||
      decide (decodeNat a = decodeNat N)) (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatLt (hA.comp hF) (hA.comp hA)) (polyNatEq (hA.comp hF) hF)
  exact combine Bool.and (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N))
    (polyNatLt hA hF) hN hL) (polyAll2 hStep hN hL' (polyRot hL'))

private theorem polyVoteRaw : IsPolyTime fun s => voteRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyFrameCountEq (hF.comp hF) hA)
    (polyAllF (P := fun v k => memRaw k v) (polyMemRaw hA hF) hA (hF.comp hA))

private theorem polyListEqRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => listEqRaw (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAll2 (P := fun _ x y => decide (decodeNat x = decodeNat y))
    (polyNatEq (hA.comp hF) (hA.comp hA)) (polyConst []) ha hb

private theorem polyChosenRaw : IsPolyTime fun s => chosenRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyFrameLt (hA.comp hF) hF)
    (polyListEqRaw (polyFrameAt (hA.comp hF) hF) (hA.comp hA))

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := hA.comp hF
  have hp := hA.comp hA
  have hE := hF.comp hF
  have hc := (hF.comp hA).comp hF
  have hd := (hF.comp hA).comp hA
  have hp₁ := hp.comp hF
  have hp₂ := hp.comp hA
  have hv := polyFrameAt hj hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt hp₁ hp₂)
    (polyFrameLt hp₂ hv)) (polyNatEq (polyFrameAt hp₁ hv) hc)) (polyNatEq (polyFrameAt hp₂ hv) hd)

private theorem polyCandRaw : IsPolyTime fun s => candRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC := hF.comp hF
  have hd := hF.comp hA
  have hc := hC.comp hF
  have hN := (hC.comp hA).comp hF
  have hE := ((hC.comp hA).comp hA).comp hF
  have hJ := (hA.comp hA).comp hF
  have hP := (hA.comp hA).comp hA
  exact combine Bool.and (polyNatEq (hA.comp hF) hd) (combine Bool.and (combine Bool.and
    (polySortedRaw hN hJ) (polyAll2 polyPairRaw (polyPack hE (polyPack hc hd)) hJ hP))
    (polyFrameLt hN (polyAppend hJ hJ)))

private theorem polyOuterRaw : IsPolyTime fun s => outerRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNatEq hA (hF.comp hF))
    (polyAnyF polyCandRaw (polyPack hF hA) (((hF.comp hA).comp hA).comp hA))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm := hX.comp hF
  have hV := (hX.comp hA).comp hF
  have hWW := ((hX.comp hA).comp hA).comp hF
  have hc := (((hX.comp hA).comp hA).comp hA).comp hF
  have hK := (((hX.comp hA).comp hA).comp hA).comp hA
  have hN := hW.comp hF
  have hNW := (hW.comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hF
  have hJ := (((hW.comp hA).comp hA).comp hA).comp hF
  have hW' := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hD := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hA
  have hE := polyAppend hV hW'
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polySortedRaw hm hR) (polyFrameCountEq hm hR))
    (polyAllF polyVoteRaw (polyPack hm hR) hV)) (polyAllF polyVoteRaw (polyPack hm hR) hWW))
    (polyNatLt hc hm)) (polyNatLt (polyConst []) hK))
    (combine Bool.or (polyFrameLt hK hWW) (polyFrameCountEq hK hWW)))
    (polyFrameCountEq hNW hWW)) (polySortedRaw hNW hJ)) (polyNotB (polyFrameLt hK hJ)))
    (polyAll2 polyChosenRaw hWW hJ hW')) (polyFrameCountEq hN hE))
    (polyAllF polyOuterRaw (polyPack hc (polyPack hN (polyPack hE hD))) hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hvotes : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hinst : PolyDecodable CondorcetConstructiveControlByAddingVotersInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hvotes (polyDecodable_prod hvotes
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod hvotes
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
            (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

-- The encoding of a list whose entries have encodings of length at most `k`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (k : ℕ) :
    ∀ (as : List α), (∀ a ∈ as, (bitEncode a).length ≤ k) →
      (bitEncode as).length ≤ as.length * (2 * k + 1)
  | [], _ => by change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | a :: as, h => by
    have ha := h a (by simp)
    have hs := length_bitEncode_list_le k as fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_rec_le {n : ℕ} {r : Rec} (hd : r.1 ≤ n) (hJ : r.2.1.length ≤ n)
    (hJb : ∀ a ∈ r.2.1, a < n) (hP : r.2.2.length ≤ n)
    (hPb : ∀ p ∈ r.2.2, p.1 ≤ n ∧ p.2 ≤ n) :
    (bitEncode r).length ≤ 10 * n * n + 7 * n + 2 := by
  have hlen : ∀ {a m : ℕ}, a ≤ m → (bitEncode a).length ≤ m := fun h =>
    (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans h
  obtain ⟨d, J, P⟩ := r
  dsimp only at hd hJ hJb hP hPb
  rw [length_bitEncode_pair, length_bitEncode_pair]
  have h₁ := hlen hd
  have h₂ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le J n hJ hJb
  have h₃ : (bitEncode P).length ≤ P.length * (2 * (3 * n + 1) + 1) :=
    length_bitEncode_list_le _ P fun p hp => by
      rw [length_bitEncode_pair]
      have := hlen (hPb p hp).1
      have := hlen (hPb p hp).2
      omega
  have h₄ : P.length * (2 * (3 * n + 1) + 1) ≤ n * (2 * (3 * n + 1) + 1) :=
    Nat.mul_le_mul_right _ hP
  nlinarith

/-- **The certificate is short.** The certificate of a sublist of the unregistered votes of a
well-formed instance is at most `100 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_cert_le {x : List Bool}
    {i : CondorcetConstructiveControlByAddingVotersInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {W' : List (List ℕ)} (hsub : W'.Sublist i.2.2.1) :
    (bitEncode (certificateOf i W')).length ≤ 100 * (x.length + 1) ^ 3 := by
  have hlen : ∀ {a m : ℕ}, a ≤ m → (bitEncode a).length ≤ m := fun h =>
    (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le _).trans h
  obtain ⟨m, V, W, c, K⟩ := i
  obtain ⟨hV, hW, hc, hK, hKW⟩ := hw
  dsimp only at hsub hV hW hc hK hKW
  -- The input bounds the numbers of votes and of candidates.
  obtain ⟨mr, r₁, hxe, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Vr, r₂, hr₁e, hVr, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Wr, r₃, hr₂e, hWr, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hVl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVr
  have hWl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hWr
  have hxl : Vr.length + Wr.length ≤ x.length := by
    rw [hxe, hr₁e, hr₂e]
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (α := List ℕ) List.length
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hWr
  obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil W (by
    rintro rfl
    simp only [List.length_nil] at hKW
    omega)
  have hm : m ≤ x.length := by
    have h₁ : w₀.length ≤ (W.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem hw₀)
    rw [(hW w₀ hw₀).length_eq, List.length_range] at h₁
    omega
  set n := x.length
  have hW'l := hsub.length_le
  have hEl : (V ++ W').length ≤ n := by
    simp only [List.length_append]
    omega
  have hvote : ∀ v ∈ V ++ W', v.length = m ∧ ∀ a ∈ v, a < m := by
    intro v hv
    have hp : v.Perm (List.range m) := by
      rcases List.mem_append.1 hv with hv | hv
      · exact hV v hv
      · exact hW v (hsub.subset hv)
    exact ⟨by rw [hp.length_eq, List.length_range],
      fun a ha => List.mem_range.1 (hp.mem_iff.1 ha)⟩
  -- The six fields of the certificate.
  have hJ : (bitEncode (idxs W W')).length ≤ n * (2 * n + 1) := by
    obtain ⟨hidx, -⟩ := Classical.choose_spec (List.sublist_eq_map_getElem hsub)
    have he : idxs W W' = (Classical.choose (List.sublist_eq_map_getElem hsub)).map Fin.val := by
      simp [idxs, hsub]
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n ?_
      fun a ha => ?_
    · rw [he, List.length_map]
      rw [hidx, List.length_map] at hW'l
      omega
    · rw [he] at ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      have := j.isLt
      omega
  have hR : (bitEncode (List.range m)).length ≤ n * (2 * n + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n
      (by rw [List.length_range]; exact hm) fun a ha => by have := List.mem_range.1 ha; omega
  have hWv : (bitEncode W').length ≤ W'.length * (2 * (n * (2 * n + 1)) + 1) :=
    length_bitEncode_list_le _ W' fun v hv => by
      obtain ⟨h₁, h₂⟩ := hvote v (List.mem_append_right V hv)
      exact Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ n (by omega)
        fun a ha => by have := h₂ a ha; omega
  have hWv' : W'.length * (2 * (n * (2 * n + 1)) + 1) ≤ n * (2 * (n * (2 * n + 1)) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hD : (bitEncode ((List.range m).map fun d => (d, supL c d (V ++ W'),
      posL c d (V ++ W')))).length ≤ n * (2 * (10 * n * n + 7 * n + 2) + 1) := by
    refine (length_bitEncode_list_le (10 * n * n + 7 * n + 2) _ fun r hr => ?_).trans ?_
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
      have hsupl : (supL c d (V ++ W')).length ≤ n :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hEl)
      refine length_rec_le (by have := List.mem_range.1 hd; omega) hsupl
        (fun a ha => ?_) (by simp only [posL, List.length_map]; exact hsupl) (fun p hp => ?_)
      · have := List.mem_range.1 (List.mem_filter.1 ha).1
        omega
      · simp only [posL, List.mem_map] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hjE := List.mem_range.1 (List.mem_filter.1 hj).1
        rw [List.getD_eq_getElem _ _ hjE]
        have hl := (hvote _ (List.getElem_mem hjE)).1
        exact ⟨(List.idxOf_le_length).trans (by omega), (List.idxOf_le_length).trans (by omega)⟩
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hm
  have hNE := hlen hEl
  have hNW := hlen (show W.length ≤ n by omega)
  unfold certificateOf
  dsimp only
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
    length_bitEncode_pair]
  nlinarith

/-- **CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem condorcetConstructiveControlByAddingVoters_mem_NP :
    condorcetConstructiveControlByAddingVotersDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CondorcetConstructiveControlByAddingVotersInstance) x with
  | none =>
    simp [condorcetConstructiveControlByAddingVotersDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [condorcetConstructiveControlByAddingVotersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, W', hsub, hlen, hwin⟩
      refine ⟨bitEncode (certificateOf i W'), ?_, ?_⟩
      · simpa using length_cert_le hx hw hsub
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hlen hwin
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
