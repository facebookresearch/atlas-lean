/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.NodupEquivFin

/-!
# SECOND-ORDER COPELAND MANIPULATION (unique winner) belongs to NP

A certificate for an instance with candidates `C`, sincere votes `V` and distinguished candidate
`p` gives the manipulator's vote `M` and, for the votes `V` followed by `M`, the numbers that
decide the second-order Copeland winner:

* for each ordered pair `(a, b)` of candidates and each voter, the positions of `a` and `b` in the
  voter's vote, the masks of the voters who rank `a` above `b` and `b` above `a`, and the numbers
  `N(a, b)` and `N(b, a)` of those voters;
* for each candidate `a`, the masks of the candidates `b` with `N(b, a) < N(a, b)`, which `a`
  beats, and with `N(a, b) < N(b, a)`, which beat `a`; the numbers `w(a)` and `l(a)` of those
  candidates; the sums `sp(a)` and `sm(a)` of the numbers of wins and of losses of the
  candidates that `a` beats; and the sums `X = w(a) + l(p)`, `Y = w(p) + l(a)`,
  `Z = sp(a) + sm(p)` and `U = sp(p) + sm(a)`;
* the numbers of wins and of losses of all candidates, as two lists, and the four numbers of `p`.

The check `check i T` asks that the candidates are distinct, that each vote, the manipulator's
included, has as many entries as there are candidates and contains every candidate, that `p` is a
candidate, that the data agree with the votes and with one another, and that every candidate
`q ≠ p` has `w(q) + l(p) < w(p) + l(q)`, or `w(q) + l(p) = w(p) + l(q)` and
`sp(q) + sm(p) < sp(p) + sm(q)`. On checked data the Copeland score of a candidate `a` is
`w(a) - l(a)` and its second-order score is `sp(a) - sm(a)`, so the last condition says that `p` is
the unique second-order Copeland winner.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  and a well-formed, feasible instance passes the certificate of some permutation of its
  candidates, taken as the manipulator's vote; such a certificate has at most
  `1000 (|x| + 1)⁴` bits on an encoding `x` (`length_certOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`, `polyVerify`);
  `checkRaw_eq` relates it to `check`. Sums of selected numbers and numbers of `true` entries of
  masks are checked with the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, and the
  distinctness of the candidates with the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`.
* `secondOrderCopelandManipulation_mem_NP`: SECOND-ORDER COPELAND MANIPULATION (unique winner)
  belongs to NP.

The layout of the verifier and of its proofs, and the proof of the main theorem, follow
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The helpers copied or adapted from
private code of other modules are collected in one section of the raw part, the section on helpers
copied from other modules, each with a note naming its source: from
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP` its private `natStep`, `natFinish`, `scan_nat_aux`,
`scan_nat`, `canonRows`, `bitDecode_list_iff`, `guard`, `guard_iff`, `polyGuard`, `canon_iff` and
`polyCount`; from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` its private
`verify`, `verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right`,
`decodeNat_eq_of_decode` and `polyVerify`; and from
`CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP` and
`Cslib.Complexity.PolynomialEncoding.FrameLoop` the private `decoded_bools_eq` and
`blocks_of_decode`.

## Main statements

* `secondOrderCopelandManipulation_mem_NP`: SECOND-ORDER COPELAND MANIPULATION (unique winner)
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)
open Cslib.Complexity.Karp.SSVerify (pick)

/-! ### The check on decoded instances -/

-- Generic glue on lists, masks and finite sums (`all₂_eq_zip` to `filter_eq_map`). Sibling
-- membership proofs carry the same glue; it is kept private so that maintainers can fold the copies
-- into one shared lemma later.

/-- Batteries' lockstep check `List.all₂` in the form of the right side of `FrameLoop.all2_decode`:
equal lengths, and `Q` at each position of the zipped lists. -/
private theorem all₂_eq_zip {α β : Type} (Q : α → β → Bool) (as : List α) (bs : List β) :
    List.all₂ Q as bs =
      (decide (as.length = bs.length) && (as.zip bs).all fun q => Q q.1 q.2) := by
  rw [Bool.eq_iff_iff, List.all₂_eq_true, List.forall₂_iff_zip]
  simp

private theorem all₂_iff {α β : Type} {Q : α → β → Bool} {as : List α} {bs : List β} :
    List.all₂ Q as bs = true ↔ as.length = bs.length ∧
      ∀ k (h₁ : k < as.length) (h₂ : k < bs.length), Q as[k] bs[k] = true := by
  rw [List.all₂_eq_true, List.forall₂_iff_get]
  rfl

private theorem all₂_true {α β : Type} (as : List α) (bs : List β) :
    List.all₂ (fun _ _ => true) as bs = decide (as.length = bs.length) := by
  simp [all₂_eq_zip]

private theorem all₂_map {α β : Type} (f : α → β) (Q : α → β → Bool) (as : List α)
    (h : ∀ a ∈ as, Q a (f a) = true) : List.all₂ Q as (as.map f) = true := by
  rw [all₂_iff]
  refine ⟨by simp, fun k h₁ _ => ?_⟩
  simpa using h _ (List.getElem_mem h₁)

/-- The pair `pp` lists positions in the vote `v` whose entries are `a` and `b`. -/
private def posOk (a b : ℕ) (v : List ℕ) (pp : ℕ × ℕ) : Bool :=
  decide (pp.1 < v.length) && decide (v.getD pp.1 0 = a) && decide (pp.2 < v.length) &&
    decide (v.getD pp.2 0 = b)

/-- The data on an ordered pair `(a, b)` of candidates: for each voter, the positions of `a` and
`b` in their vote; the masks of the voters ranking `a` above `b` and `b` above `a`; and the
numbers of those voters. -/
private abbrev Cell := List (ℕ × ℕ) × List Bool × List Bool × ℕ × ℕ

/-- The data on the pair `(a, b)` are right for the votes `Vs`: the positions list, vote by vote,
positions of `a` and `b`; the masks record, vote by vote, which of the two positions is smaller;
and `N` and `N'` are the numbers of `true` entries of the masks. -/
private def cellOk (Vs : List (List ℕ)) (a b : ℕ) : Cell → Bool
  | (pos, B, B', N, N') =>
    List.all₂ (posOk a b) Vs pos && List.all₂ (fun pp t => t == decide (pp.1 < pp.2)) pos B &&
      List.all₂ (fun pp t => t == decide (pp.2 < pp.1)) pos B' && decide (B.count true = N) &&
      decide (B'.count true = N')

/-- The data on a candidate `a`: the data on the pairs `(a, b)`, one per candidate `b`; the masks
of the candidates that `a` beats and that beat `a`; the numbers `w` and `l` of those candidates;
the sums `sp` and `sm` of the numbers of wins and of losses of the candidates that `a` beats; and
the sums `X`, `Y`, `Z`, `U` compared with the distinguished candidate. -/
private abbrev Row := List Cell × List Bool × List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The data on the candidate `a` are right for the candidates `C`, the votes `Vs` and the lists
`Wins` and `Losses`: they hold checked data on the pair `(a, b)` for each entry `b` of `C`, in
order; the two masks record, pair by pair, whether `N' < N` and whether `N < N'`; `w` and `l` are
the numbers of `true` entries of the masks; and `sp` and `sm` are the sums of the entries of
`Wins` and of `Losses` that the first mask selects. -/
private def rowLocal (C : List ℕ) (Vs : List (List ℕ)) (Wins Losses : List ℕ) (a : ℕ) :
    Row → Bool
  | (cells, Wm, Lm, w, l, sp, sm, _) =>
    List.all₂ (cellOk Vs a) C cells &&
      List.all₂ (fun c t => t == decide (c.2.2.2.2 < c.2.2.2.1)) cells Wm &&
      List.all₂ (fun c t => t == decide (c.2.2.2.1 < c.2.2.2.2)) cells Lm &&
      decide (Wm.count true = w) && decide (Lm.count true = l) &&
      decide ((pick Wins Wm).sum = sp) && decide ((pick Losses Wm).sum = sm)

/-- The comparison of the candidate `a` with the distinguished candidate `p`, whose numbers are
`wp`, `lp`, `spp` and `smp`: if `a = p`, the numbers of `a` are these; `X = w + lp`,
`Y = wp + l`, `Z = sp + smp` and `U = spp + sm`; and if `a ≠ p`, then `X < Y`, or `X = Y` and
`Z < U`. -/
private def rowWin (p wp lp spp smp a : ℕ) : Row → Bool
  | (_, _, _, w, l, sp, sm, X, Y, Z, U) =>
    (!decide (a = p) || (decide (w = wp) && decide (l = lp) && decide (sp = spp) &&
        decide (sm = smp))) &&
      decide (w + lp = X) && decide (wp + l = Y) && decide (sp + smp = Z) &&
      decide (spp + sm = U) &&
      (decide (a = p) || decide (X < Y) || (decide (X = Y) && decide (Z < U)))

/-- The certificate: the manipulator's vote, the data on each candidate, the numbers of wins and
of losses of each candidate, and the numbers of the distinguished candidate. -/
private abbrev Certificate := List ℕ × List Row × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ

/-- `v` has as many entries as `C` and contains every entry of `C`. -/
private def isPermOf (C v : List ℕ) : Bool :=
  List.all₂ (fun _ _ => true) v C && C.all fun a => v.any fun b => decide (b = a)

/-- The check of a certificate against a decoded instance `(C, V, p)`: the candidates are
distinct; each sincere vote and the manipulator's vote `M` have as many entries as `C` and
contain every entry of `C`; `p` is a candidate; the data on each candidate, in the order of `C`,
pass `rowLocal` and `rowWin` for the votes `V` followed by `M`; and `Wins` and `Losses` list the
numbers `w` and `l` of the candidates, in the same order. -/
private def check : SecondOrderCopelandManipulationInstance → Certificate → Bool
  | (C, V, p), (M, Rows, Wins, Losses, wp, lp, spp, smp) =>
    decide C.Nodup && V.all (isPermOf C) && isPermOf C M && C.any (fun a => decide (a = p)) &&
      List.all₂ (fun a r => rowLocal C (V ++ [M]) Wins Losses a r && rowWin p wp lp spp smp a r)
        C Rows &&
      List.all₂ (fun r w => decide (r.2.2.2.1 = w)) Rows Wins &&
      List.all₂ (fun r l => decide (r.2.2.2.2.1 = l)) Rows Losses

private theorem isPermOf_iff {C v : List ℕ} (hC : C.Nodup) :
    isPermOf C v = true ↔ v.Perm C := by
  simp only [isPermOf, all₂_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    have hsub : C ⊆ v := fun a ha => by
      obtain ⟨b, hb, hba⟩ := h a ha
      exact hba ▸ hb
    exact ((hC.subperm hsub).perm_of_length_le hl.le).symm
  · intro hp
    exact ⟨hp.length_eq, fun a ha => ⟨a, hp.mem_iff.2 ha, rfl⟩⟩

/-! ### The profile of a list of votes -/

/-- The vote of voter `k`: the `k`-th entry of `V`, and `M` for the last voter. -/
private def vote (V : List (List ℕ)) (M : List ℕ) (k : Fin (V.length + 1)) : List ℕ :=
  (V ++ [M])[k.1]'(by have := k.2; simp; omega)

private theorem vote_mem (V : List (List ℕ)) (M : List ℕ) (k : Fin (V.length + 1)) :
    vote V M k ∈ V ++ [M] :=
  List.getElem_mem _

/-- The profile of the votes `V` followed by the vote `M`, each of which contains every entry of
`C`: a voter prefers the candidate with the earlier first occurrence in their vote (main's
`rankOrder`, with first positions as ranks). -/
private def profileOf (C : List ℕ) (V : List (List ℕ)) (M : List ℕ)
    (h : ∀ v ∈ V ++ [M], ∀ a ∈ C, a ∈ v) : Profile {x // x ∈ C} (Fin (V.length + 1)) :=
  fun k => MathlibExt.GameTheory.Matching.StableMechanism.rankOrder
    (fun a => (vote V M k).idxOf a.1)
    (fun a _ e => Subtype.ext ((List.idxOf_inj (h _ (vote_mem V M k) _ a.2)).1 e))

/-- The number of `true` entries of a list `B` of `n` Booleans is the number of positions below `n`
where `B` is `true`. -/
private theorem count_true_eq_card {n : ℕ} (B : List Bool) (hB : B.length = n) :
    B.count true = (Finset.univ.filter fun k : Fin n => B.getD k false = true).card := by
  subst hB
  have hB : B = List.ofFn (fun k : Fin B.length => B.getD k false) := by
    apply List.ext_getElem (by simp)
    intro k h₁ h₂
    simp
  conv_lhs => rw [hB]
  exact Cslib.Complexity.Karp.KGVerify.count_ofFn _

/-- For lists `xs` and `W` of length `n`, the sum of the entries of `xs` that `W` selects is the
sum over the positions `j < n` of `xs[j]` if `W[j]` is `true`, and `0` otherwise. -/
private theorem sum_pick (xs : List ℕ) (W : List Bool) (n : ℕ) (hx : xs.length = n)
    (hW : W.length = n) :
    ((pick xs W).sum : ℤ) =
      ∑ j : Fin n, if W.getD j false = true then (xs.getD j 0 : ℤ) else 0 := by
  induction xs generalizing W n with
  | nil => subst hx; simp [pick]
  | cons x xs ih =>
    cases W with
    | nil => simp at hW hx; omega
    | cons w W =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hx; omega⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hW
      rw [Fin.sum_univ_succ, Cslib.Complexity.Karp.SSVerify.sum_pick_cons, Nat.cast_add,
        List.tail_cons, ih W n hx hW]
      cases w <;> simp

/-- For an equivalence `e` from `Fin n` to `β` and a list `W` whose entry at each position `j < n`
is `true` exactly when `R (e j)`, the elements of `β` that satisfy `R` are the images under `e` of
the positions where `W` is `true`. -/
private theorem filter_eq_map {n : ℕ} {β : Type} [Fintype β] (e : Fin n ≃ β) (R : β → Prop)
    {inst : DecidablePred R} (W : List Bool) (hW : ∀ j : Fin n, W.getD j false = true ↔ R (e j)) :
    Finset.univ.filter R =
      (Finset.univ.filter fun j : Fin n => W.getD j false = true).map e.toEmbedding := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · intro hb
    exact ⟨e.symm b, (hW _).2 (by simpa using hb), by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact (hW j).1 hj

-- Read on `MathlibExt.GameTheory.SocialChoice.majorityPrefers_iff_netPreference_pos`.
/-- A candidate `a` beats a candidate `b` exactly when fewer voters rank `b` above `a` than rank
`a` above `b`. -/
private theorem majority_iff {C : List ℕ} {n : ℕ} (P : Profile {x // x ∈ C} (Fin n))
    (a b : {x // x ∈ C}) :
    MajorityPrefers P a b ↔ (supporters P b a).card < (supporters P a b).card := by
  rw [MathlibExt.GameTheory.SocialChoice.majorityPrefers_iff_netPreference_pos,
    MathlibExt.GameTheory.SocialChoice.netPreference]
  change 0 < ((supporters P a b).card : ℤ) - (supporters P b a).card ↔ _
  omega

section Bridge

variable {C : List ℕ} (hC : C.Nodup) {V : List (List ℕ)} {M : List ℕ}
  (hV : ∀ v ∈ V ++ [M], v.Perm C)

include hV in
private theorem mem_of_perm : ∀ v ∈ V ++ [M], ∀ a ∈ C, a ∈ v :=
  fun v hv _ ha => (hV v hv).mem_iff.2 ha

include hC hV in
private theorem nodup_vote (k : Fin (V.length + 1)) : (vote V M k).Nodup :=
  (hV _ (vote_mem V M k)).nodup_iff.2 hC

include hC hV in
/-- For distinct candidates `C` and votes `V` followed by `M` that are permutations of `C`, the
numbers `N` and `N'` of checked data on the pair `(a, b)` are the numbers of voters of the profile
who rank `a` above `b` and `b` above `a`. -/
private theorem cellOk_card {a b : {x // x ∈ C}} {c : Cell}
    (h : cellOk (V ++ [M]) a.1 b.1 c = true) :
    c.2.2.2.1 = (supporters (profileOf C V M (mem_of_perm hV)) a b).card ∧
      c.2.2.2.2 = (supporters (profileOf C V M (mem_of_perm hV)) b a).card := by
  classical
  obtain ⟨pos, B, B', N, N'⟩ := c
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq, all₂_iff] at h
  obtain ⟨⟨⟨⟨⟨hl₁, hpos⟩, hl₂, hB⟩, hl₃, hB'⟩, hN⟩, hN'⟩ := h
  have hlen : (V ++ [M]).length = V.length + 1 := by simp
  -- the positions are the positions of `a` and `b` in each vote
  have hidx (k : Fin (V.length + 1)) (hk : k.1 < pos.length) :
      pos[k.1].1 = (vote V M k).idxOf a.1 ∧ pos[k.1].2 = (vote V M k).idxOf b.1 := by
    have hk' : k.1 < (V ++ [M]).length := by omega
    have hp := hpos k.1 hk' hk
    simp only [posOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hp
    have hnd := nodup_vote hC hV k
    change (V ++ [M])[k.1].Nodup at hnd
    rw [List.getD_eq_getElem _ _ h₁] at h₂
    rw [List.getD_eq_getElem _ _ h₃] at h₄
    refine ⟨?_, ?_⟩
    · change pos[k.1].1 = (V ++ [M])[k.1].idxOf a.1
      rw [← h₂, hnd.idxOf_getElem]
    · change pos[k.1].2 = (V ++ [M])[k.1].idxOf b.1
      rw [← h₄, hnd.idxOf_getElem]
  refine ⟨?_, ?_⟩
  · change N = _
    rw [← hN, count_true_eq_card B (n := V.length + 1) (by omega)]
    congr 1
    apply Finset.filter_congr
    intro k _
    have hk : k.1 < pos.length := by omega
    have hD' := hB k.1 hk (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [beq_iff_eq] at hD'
    rw [hD', decide_eq_true_eq, (hidx k hk).1, (hidx k hk).2]
    rfl
  · change N' = _
    rw [← hN', count_true_eq_card B' (n := V.length + 1) (by omega)]
    congr 1
    apply Finset.filter_congr
    intro k _
    have hk : k.1 < pos.length := by omega
    have hD' := hB' k.1 hk (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [beq_iff_eq] at hD'
    rw [hD', decide_eq_true_eq, (hidx k hk).1, (hidx k hk).2]
    rfl


include hC hV in
/-- For distinct candidates `C` and votes `V` followed by `M` that are permutations of `C`, the
masks of checked data on a candidate `a` have one entry per candidate, the entry at the position
of `b` in `C` records whether `a` beats `b` and whether `b` beats `a`, and the numbers `w`, `l`,
`sp` and `sm` are those the check asks for. -/
private theorem rowLocal_spec {Wins Losses : List ℕ} {a : {x // x ∈ C}} {r : Row}
    (h : rowLocal C (V ++ [M]) Wins Losses a.1 r = true) :
    r.2.1.length = C.length ∧ r.2.2.1.length = C.length ∧
      (∀ j : Fin C.length,
        (r.2.1.getD j false = true ↔
          MajorityPrefers (profileOf C V M (mem_of_perm hV)) a (List.Nodup.getEquiv C hC j)) ∧
        (r.2.2.1.getD j false = true ↔
          MajorityPrefers (profileOf C V M (mem_of_perm hV)) (List.Nodup.getEquiv C hC j) a)) ∧
      r.2.1.count true = r.2.2.2.1 ∧ r.2.2.1.count true = r.2.2.2.2.1 ∧
      (pick Wins r.2.1).sum = r.2.2.2.2.2.1 ∧ (pick Losses r.2.1).sum = r.2.2.2.2.2.2.1 := by
  obtain ⟨cells, Wm, Lm, w, l, sp, sm, rest⟩ := r
  simp only [rowLocal, Bool.and_eq_true, decide_eq_true_eq, all₂_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl₁, hcells⟩, hl₂, hW⟩, hl₃, hL⟩, hw⟩, hl⟩, hsp⟩, hsm⟩ := h
  dsimp only
  refine ⟨by omega, by omega, fun j => ?_, hw, hl, hsp, hsm⟩
  have hj₁ : j.1 < cells.length := by omega
  have hc := hcells j.1 j.2 hj₁
  obtain ⟨hN, hN'⟩ := cellOk_card (b := List.Nodup.getEquiv C hC j) hC hV hc
  have hWj := hW j.1 hj₁ (by omega)
  have hLj := hL j.1 hj₁ (by omega)
  simp only [beq_iff_eq] at hWj hLj
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), hWj, hLj,
    decide_eq_true_eq, decide_eq_true_eq, majority_iff, majority_iff, ← hN, ← hN']
  exact ⟨Iff.rfl, Iff.rfl⟩

include hC hV in
/-- For distinct candidates `C` and votes `V` followed by `M` that are permutations of `C`, the
Copeland score of a candidate `a` with checked data is `w - l`. -/
private theorem copeland_eq {Wins Losses : List ℕ} {a : {x // x ∈ C}} {r : Row}
    (h : rowLocal C (V ++ [M]) Wins Losses a.1 r = true) :
    MathlibExt.GameTheory.SocialChoice.copelandScore (profileOf C V M (mem_of_perm hV)) a =
      (r.2.2.2.1 : ℤ) - r.2.2.2.2.1 := by
  obtain ⟨hWl, hLl, hmask, hw, hl, -, -⟩ := rowLocal_spec hC hV h
  unfold MathlibExt.GameTheory.SocialChoice.copelandScore
  rw [filter_eq_map (List.Nodup.getEquiv C hC) _ r.2.1 (fun j => (hmask j).1),
    filter_eq_map (List.Nodup.getEquiv C hC) _ r.2.2.1 (fun j => (hmask j).2),
    Finset.card_map, Finset.card_map, ← count_true_eq_card _ hWl, ← count_true_eq_card _ hLl,
    hw, hl]

include hC hV in
/-- For distinct candidates `C`, votes `V` followed by `M` that are permutations of `C`, checked
data on every candidate in the order of `C`, and lists `Wins` and `Losses` of their numbers `w`
and `l`, the second-order score of a candidate `a` with checked data is `sp - sm`. -/
private theorem secondOrder_eq {Wins Losses : List ℕ} {Rows : List Row}
    (hRl : C.length = Rows.length)
    (hrows : ∀ j (h₁ : j < C.length) (h₂ : j < Rows.length),
      rowLocal C (V ++ [M]) Wins Losses C[j] Rows[j] = true)
    (hWl : Rows.length = Wins.length)
    (hWins : ∀ j (h₁ : j < Rows.length) (h₂ : j < Wins.length), Rows[j].2.2.2.1 = Wins[j])
    (hLl : Rows.length = Losses.length)
    (hLosses : ∀ j (h₁ : j < Rows.length) (h₂ : j < Losses.length), Rows[j].2.2.2.2.1 = Losses[j])
    {a : {x // x ∈ C}} {r : Row} (h : rowLocal C (V ++ [M]) Wins Losses a.1 r = true) :
    MathlibExt.GameTheory.SocialChoice.secondOrderCopelandScore
        (profileOf C V M (mem_of_perm hV)) a =
      (r.2.2.2.2.2.1 : ℤ) - r.2.2.2.2.2.2.1 := by
  obtain ⟨hWml, -, hmask, -, -, hsp, hsm⟩ := rowLocal_spec hC hV h
  have hcs (j : Fin C.length) :
      MathlibExt.GameTheory.SocialChoice.copelandScore (profileOf C V M (mem_of_perm hV))
        (List.Nodup.getEquiv C hC j) = (Wins.getD j 0 : ℤ) - Losses.getD j 0 := by
    have hj : j.1 < Rows.length := by omega
    have hr := hrows j.1 j.2 hj
    rw [copeland_eq hC hV (a := List.Nodup.getEquiv C hC j) hr,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      ← hWins j.1 hj (by omega), ← hLosses j.1 hj (by omega)]
  unfold MathlibExt.GameTheory.SocialChoice.secondOrderCopelandScore
  rw [filter_eq_map (List.Nodup.getEquiv C hC) _ r.2.1 (fun j => (hmask j).1), Finset.sum_map,
    Finset.sum_filter, ← hsp, ← hsm, sum_pick Wins r.2.1 C.length (by omega) hWml,
    sum_pick Losses r.2.1 C.length (by omega) hWml, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.coe_toEmbedding, hcs j]
  split <;> simp

private theorem rowWin_iff {p wp lp spp smp a : ℕ} {r : Row} :
    rowWin p wp lp spp smp a r = true ↔
      (a = p → r.2.2.2.1 = wp ∧ r.2.2.2.2.1 = lp ∧ r.2.2.2.2.2.1 = spp ∧
        r.2.2.2.2.2.2.1 = smp) ∧
      r.2.2.2.1 + lp = r.2.2.2.2.2.2.2.1 ∧ wp + r.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.1 ∧
      r.2.2.2.2.2.1 + smp = r.2.2.2.2.2.2.2.2.2.1 ∧ spp + r.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.2.2 ∧
      (a = p ∨ r.2.2.2.2.2.2.2.1 < r.2.2.2.2.2.2.2.2.1 ∨
        (r.2.2.2.2.2.2.2.1 = r.2.2.2.2.2.2.2.2.1 ∧
          r.2.2.2.2.2.2.2.2.2.1 < r.2.2.2.2.2.2.2.2.2.2)) := by
  obtain ⟨cells, Wm, Lm, w, l, sp, sm, X, Y, Z, U⟩ := r
  simp only [rowWin, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    refine ⟨fun hap => ?_, h₂, h₃, h₄, h₅, by tauto⟩
    rcases h₁ with h₁ | h₁
    · exact absurd hap h₁
    · exact ⟨h₁.1.1.1, h₁.1.1.2, h₁.1.2, h₁.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨⟨⟨⟨⟨?_, h₂⟩, h₃⟩, h₄⟩, h₅⟩, by tauto⟩
    by_cases hap : a = p
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := h₁ hap
      exact Or.inr ⟨⟨⟨e₁, e₂⟩, e₃⟩, e₄⟩
    · exact Or.inl hap

include hC hV in
/-- For distinct candidates `C`, votes `V` followed by `M` that are permutations of `C`, a
candidate `p`, data on every candidate in the order of `C` that pass `rowLocal` and `rowWin`, and
lists `Wins` and `Losses` of their numbers `w` and `l`, the candidate `p` is the unique
second-order Copeland winner of the profile. -/
private theorem isUniqueWinner_of_rows {Wins Losses : List ℕ} {Rows : List Row}
    {p wp lp spp smp : ℕ} (hp : p ∈ C) (hRl : C.length = Rows.length)
    (hrows : ∀ j (h₁ : j < C.length) (h₂ : j < Rows.length),
      rowLocal C (V ++ [M]) Wins Losses C[j] Rows[j] = true ∧
        rowWin p wp lp spp smp C[j] Rows[j] = true)
    (hWl : Rows.length = Wins.length)
    (hWins : ∀ j (h₁ : j < Rows.length) (h₂ : j < Wins.length), Rows[j].2.2.2.1 = Wins[j])
    (hLl : Rows.length = Losses.length)
    (hLosses : ∀ j (h₁ : j < Rows.length) (h₂ : j < Losses.length), Rows[j].2.2.2.2.1 = Losses[j]) :
    IsUniqueWinner (profileOf C V M (mem_of_perm hV)) ⟨p, hp⟩ := by
  have hloc := fun j h₁ h₂ => (hrows j h₁ h₂).1
  -- the scores of the candidate at position `j`
  have hscore (j : Fin C.length) :
      copelandScore (profileOf C V M (mem_of_perm hV)) (List.Nodup.getEquiv C hC j) =
        (Rows[j.1]'(by omega)).2.2.2.1 - ((Rows[j.1]'(by omega)).2.2.2.2.1 : ℤ) ∧
      secondOrderScore (profileOf C V M (mem_of_perm hV)) (List.Nodup.getEquiv C hC j) =
        (Rows[j.1]'(by omega)).2.2.2.2.2.1 - ((Rows[j.1]'(by omega)).2.2.2.2.2.2.1 : ℤ) :=
    ⟨copeland_eq hC hV (a := List.Nodup.getEquiv C hC j) (hloc j.1 j.2 (by omega)),
      secondOrder_eq hC hV hRl hloc hWl hWins hLl hLosses (a := List.Nodup.getEquiv C hC j)
        (hloc j.1 j.2 (by omega))⟩
  intro q hq
  set e := List.Nodup.getEquiv C hC
  obtain ⟨jq, rfl⟩ := e.surjective q
  obtain ⟨jp, hjp⟩ := e.surjective ⟨p, hp⟩
  rw [← hjp] at hq ⊢
  have hq' : C[jq.1] ≠ p := by
    intro h
    apply hq
    rw [hjp]
    exact Subtype.ext h
  have hp' : C[jp.1] = p := congrArg Subtype.val hjp
  have wq := rowWin_iff.1 (hrows jq.1 jq.2 (by omega)).2
  have wp' := rowWin_iff.1 (hrows jp.1 jp.2 (by omega)).2
  obtain ⟨-, x₁, x₂, x₃, x₄, hcmp⟩ := wq
  obtain ⟨hpv, -⟩ := wp'
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hpv hp'
  obtain ⟨cq, sq⟩ := hscore jq
  obtain ⟨cp, sp⟩ := hscore jp
  rw [cq, cp, sq, sp]
  rcases hcmp with h | h | h
  · exact absurd h hq'
  · left; omega
  · right; constructor <;> omega

end Bridge


private theorem vote_castSucc (V : List (List ℕ)) (M : List ℕ) (k : Fin V.length) :
    vote V M k.castSucc = V[k.1] := by
  simp [vote, List.getElem_append_left]

private theorem vote_last (V : List (List ℕ)) (M : List ℕ) :
    vote V M (Fin.last V.length) = M := by
  simp [vote]

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : SecondOrderCopelandManipulationInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ SecondOrderCopelandManipulationFeasible i := by
  obtain ⟨C, V, p⟩ := i
  obtain ⟨M, Rows, Wins, Losses, wp, lp, spp, smp⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨hC, hV⟩, hM⟩, hp⟩, hrows⟩, hW⟩, hL⟩ := h
  have hVp : ∀ v ∈ V, v.Perm C := fun v hv => (isPermOf_iff hC).1 (hV v hv)
  have hMp := (isPermOf_iff hC).1 hM
  have hp' : p ∈ C := by
    obtain ⟨a, ha, hap⟩ := hp
    exact hap ▸ ha
  have hall : ∀ v ∈ V ++ [M], v.Perm C := by
    intro v hv
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    exacts [hVp v hv, hMp]
  refine ⟨⟨hC, hVp, hp'⟩, hp', profileOf C V M (mem_of_perm hall), fun k a b => ?_, ?_⟩
  · change (vote V M k.castSucc).idxOf a.1 < (vote V M k.castSucc).idxOf b.1 ↔ _
    rw [vote_castSucc]
    rfl
  · rw [all₂_iff] at hrows hW hL
    simp only [Bool.and_eq_true] at hrows
    exact isUniqueWinner_of_rows hC hall hp' hrows.1 hrows.2 hW.1
      (fun j h₁ h₂ => by simpa using hW.2 j h₁ h₂) hL.1 (fun j h₁ h₂ => by simpa using hL.2 j h₁ h₂)

/-! ### Completeness -/

/-- The data on the pair `(a, b)` for the votes `Vs`, with the first positions of `a` and `b`. -/
private def cellOf (Vs : List (List ℕ)) (a b : ℕ) : Cell :=
  (Vs.map fun v => (v.idxOf a, v.idxOf b), Vs.map (fun v => decide (v.idxOf a < v.idxOf b)),
    Vs.map (fun v => decide (v.idxOf b < v.idxOf a)),
    (Vs.map fun v => decide (v.idxOf a < v.idxOf b)).count true,
    (Vs.map fun v => decide (v.idxOf b < v.idxOf a)).count true)

/-- The data on the pairs `(a, b)`, one per candidate `b`. -/
private def cellsOf (C : List ℕ) (Vs : List (List ℕ)) (a : ℕ) : List Cell := C.map (cellOf Vs a)

/-- The mask of the pairs `(a, b)` with `N(b, a) < N(a, b)`. -/
private def winMask (cs : List Cell) : List Bool := cs.map fun c => decide (c.2.2.2.2 < c.2.2.2.1)

/-- The mask of the pairs `(a, b)` with `N(a, b) < N(b, a)`. -/
private def lossMask (cs : List Cell) : List Bool := cs.map fun c => decide (c.2.2.2.1 < c.2.2.2.2)

/-- The numbers of wins of the candidates. -/
private def winsOf (C : List ℕ) (Vs : List (List ℕ)) : List ℕ :=
  C.map fun a => (winMask (cellsOf C Vs a)).count true

/-- The numbers of losses of the candidates. -/
private def lossesOf (C : List ℕ) (Vs : List (List ℕ)) : List ℕ :=
  C.map fun a => (lossMask (cellsOf C Vs a)).count true

/-- The numbers of wins and losses of `a`, and the sums of the numbers of wins and of losses of the
candidates that `a` beats. -/
private def scoresOf (C : List ℕ) (Vs : List (List ℕ)) (a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((winMask (cellsOf C Vs a)).count true, (lossMask (cellsOf C Vs a)).count true,
    (pick (winsOf C Vs) (winMask (cellsOf C Vs a))).sum,
    (pick (lossesOf C Vs) (winMask (cellsOf C Vs a))).sum)

/-- The data on the candidate `a`, compared with the distinguished candidate `p`. -/
private def rowOf (C : List ℕ) (Vs : List (List ℕ)) (p a : ℕ) : Row :=
  (cellsOf C Vs a, winMask (cellsOf C Vs a), lossMask (cellsOf C Vs a), (scoresOf C Vs a).1,
    (scoresOf C Vs a).2.1, (scoresOf C Vs a).2.2.1, (scoresOf C Vs a).2.2.2,
    (scoresOf C Vs a).1 + (scoresOf C Vs p).2.1, (scoresOf C Vs p).1 + (scoresOf C Vs a).2.1,
    (scoresOf C Vs a).2.2.1 + (scoresOf C Vs p).2.2.2,
    (scoresOf C Vs p).2.2.1 + (scoresOf C Vs a).2.2.2)

/-- The certificate of the manipulator's vote `M`. -/
private def certOf (C : List ℕ) (V : List (List ℕ)) (M : List ℕ) (p : ℕ) : Certificate :=
  (M, C.map (rowOf C (V ++ [M]) p), winsOf C (V ++ [M]), lossesOf C (V ++ [M]),
    (scoresOf C (V ++ [M]) p).1, (scoresOf C (V ++ [M]) p).2.1, (scoresOf C (V ++ [M]) p).2.2.1,
    (scoresOf C (V ++ [M]) p).2.2.2)

private theorem cellOf_ok {Vs : List (List ℕ)} {a b : ℕ} (h : ∀ v ∈ Vs, a ∈ v ∧ b ∈ v) :
    cellOk Vs a b (cellOf Vs a b) = true := by
  simp only [cellOf, cellOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨all₂_map _ _ _ fun v hv => ?_, ?_⟩, ?_⟩
  · obtain ⟨ha, hb⟩ := h v hv
    have ha' := List.idxOf_lt_length_iff.2 ha
    have hb' := List.idxOf_lt_length_iff.2 hb
    simp [posOk, ha', hb']
  · rw [show (Vs.map fun v => decide (v.idxOf a < v.idxOf b)) =
      (Vs.map fun v => (v.idxOf a, v.idxOf b)).map (fun pp => decide (pp.1 < pp.2)) by
        simp [List.map_map, Function.comp_def]]
    exact all₂_map _ _ _ fun _ _ => by simp
  · rw [show (Vs.map fun v => decide (v.idxOf b < v.idxOf a)) =
      (Vs.map fun v => (v.idxOf a, v.idxOf b)).map (fun pp => decide (pp.2 < pp.1)) by
        simp [List.map_map, Function.comp_def]]
    exact all₂_map _ _ _ fun _ _ => by simp

private theorem rowOf_local {C : List ℕ} {Vs : List (List ℕ)} {p a : ℕ}
    (h : ∀ v ∈ Vs, ∀ b ∈ C, b ∈ v) (ha : a ∈ C) :
    rowLocal C Vs (winsOf C Vs) (lossesOf C Vs) a (rowOf C Vs p a) = true := by
  simp only [rowOf, rowLocal, scoresOf, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨all₂_map _ _ _ fun b hb => cellOf_ok fun v hv => ⟨h v hv a ha, h v hv b hb⟩, ?_⟩, ?_⟩
  · exact all₂_map _ _ _ fun _ _ => by simp
  · exact all₂_map _ _ _ fun _ _ => by simp


/-- For distinct candidates `C`, every order on the candidates compares first positions in some
permutation of `C` (read on main's `exists_ballotOfRanking_eq`). -/
private theorem exists_vote {C : List ℕ} (hC : C.Nodup)
    (r : MathlibExt.Order.StrictTotalOrder {x // x ∈ C}) :
    ∃ M : List ℕ, M.Perm C ∧ ∀ a b : {x // x ∈ C}, r.lt a b ↔ M.idxOf a.1 < M.idxOf b.1 := by
  obtain ⟨⟨l, hnd, hall⟩, hl⟩ := MathlibExt.GameTheory.SocialChoice.exists_ballotOfRanking_eq r
  have hidx (a : {x // x ∈ C}) :
      (l.map Subtype.val).idxOf a.1 = @List.idxOf _ instBEqOfDecidableEq a l := by
    simp only [List.idxOf, List.findIdx_map]
    congr 1
    funext x
    by_cases h : x = a
    · subst h; simp
    · have h' : x.1 ≠ a.1 := fun e => h (Subtype.ext e)
      simp [h, h']
  refine ⟨l.map Subtype.val, ?_, fun a b => ?_⟩
  · have hp : l.Perm C.attach :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_attach.2 hC)).2 fun a => by simp [hall a]
    simpa using hp.map Subtype.val
  · rw [← hl, hidx, hidx]
    exact Iff.rfl

/-- **Completeness.** A well-formed, feasible instance passes the certificate of some permutation
`M` of its candidates, taken as the manipulator's vote. -/
private theorem check_complete {i : SecondOrderCopelandManipulationInstance} (hw : WellFormed i)
    (hf : SecondOrderCopelandManipulationFeasible i) :
    ∃ M : List ℕ, M.Perm i.1 ∧ check i (certOf i.1 i.2.1 M i.2.2) = true := by
  obtain ⟨C, V, p⟩ := i
  obtain ⟨hC, hV, hp⟩ := hw
  obtain ⟨hp', P, hsinc, hwin⟩ := hf
  dsimp only at hC hV hp hp' P hsinc hwin ⊢
  obtain ⟨M, hMp, hMlt⟩ := exists_vote hC (P (Fin.last V.length))
  have hall : ∀ v ∈ V ++ [M], v.Perm C := by
    intro v hv
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    exacts [hV v hv, hMp]
  have hmem := mem_of_perm hall
  -- the profile is the profile of the votes
  have hPeq : P = profileOf C V M hmem := by
    funext k
    apply MathlibExt.Order.StrictTotalOrder.ext
    funext a b
    apply propext
    induction k using Fin.lastCases with
    | last =>
      change _ ↔ (vote V M (Fin.last _)).idxOf a.1 < (vote V M (Fin.last _)).idxOf b.1
      rw [vote_last]
      exact hMlt a b
    | cast j =>
      change _ ↔ (vote V M j.castSucc).idxOf a.1 < (vote V M j.castSucc).idxOf b.1
      rw [vote_castSucc]
      exact hsinc j a b
  rw [hPeq] at hwin
  refine ⟨M, hMp, ?_⟩
  have hloc : ∀ a ∈ C, rowLocal C (V ++ [M]) (winsOf C (V ++ [M])) (lossesOf C (V ++ [M])) a
      (rowOf C (V ++ [M]) p a) = true :=
    fun a ha => rowOf_local hmem ha
  -- the rows of the certificate
  have hRl : C.length = (C.map (rowOf C (V ++ [M]) p)).length := by simp
  have hrows : ∀ j (h₁ : j < C.length) (h₂ : j < (C.map (rowOf C (V ++ [M]) p)).length),
      rowLocal C (V ++ [M]) (winsOf C (V ++ [M])) (lossesOf C (V ++ [M])) C[j]
        (C.map (rowOf C (V ++ [M]) p))[j] = true := by
    intro j h₁ h₂
    simpa using hloc _ (List.getElem_mem h₁)
  have hWl : (C.map (rowOf C (V ++ [M]) p)).length = (winsOf C (V ++ [M])).length := by
    simp [winsOf]
  have hWins : ∀ j (h₁ : j < (C.map (rowOf C (V ++ [M]) p)).length)
      (h₂ : j < (winsOf C (V ++ [M])).length),
      (C.map (rowOf C (V ++ [M]) p))[j].2.2.2.1 = (winsOf C (V ++ [M]))[j] := by
    intro j h₁ h₂
    simp [rowOf, scoresOf, winsOf]
  have hLl : (C.map (rowOf C (V ++ [M]) p)).length = (lossesOf C (V ++ [M])).length := by
    simp [lossesOf]
  have hLosses : ∀ j (h₁ : j < (C.map (rowOf C (V ++ [M]) p)).length)
      (h₂ : j < (lossesOf C (V ++ [M])).length),
      (C.map (rowOf C (V ++ [M]) p))[j].2.2.2.2.1 = (lossesOf C (V ++ [M]))[j] := by
    intro j h₁ h₂
    simp [rowOf, scoresOf, lossesOf]
  -- the scores of a candidate
  have hcs : ∀ (a : ℕ) (ha : a ∈ C),
      copelandScore (profileOf C V M hmem) ⟨a, ha⟩ =
        ((scoresOf C (V ++ [M]) a).1 : ℤ) - (scoresOf C (V ++ [M]) a).2.1 ∧
      secondOrderScore (profileOf C V M hmem) ⟨a, ha⟩ =
        ((scoresOf C (V ++ [M]) a).2.2.1 : ℤ) - (scoresOf C (V ++ [M]) a).2.2.2 := fun a ha =>
    ⟨copeland_eq hC hall (a := ⟨a, ha⟩) (hloc a ha),
      secondOrder_eq hC hall hRl hrows hWl hWins hLl hLosses (a := ⟨a, ha⟩) (hloc a ha)⟩
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hC, fun v hv => (isPermOf_iff hC).2 (hV v hv)⟩, (isPermOf_iff hC).2 hMp⟩,
    ⟨p, hp, by simp⟩⟩, ?_⟩, ?_⟩, ?_⟩
  · apply all₂_map
    intro a ha
    rw [Bool.and_eq_true]
    refine ⟨hloc a ha, rowWin_iff.2 ⟨fun hap => by subst hap; simp [rowOf], by simp [rowOf],
      by simp [rowOf], by simp [rowOf], by simp [rowOf], ?_⟩⟩
    by_cases hap : a = p
    · exact Or.inl hap
    · right
      have hne : (⟨a, ha⟩ : {x // x ∈ C}) ≠ ⟨p, hp'⟩ := fun h => hap (congrArg Subtype.val h)
      have hwq := hwin ⟨a, ha⟩ hne
      obtain ⟨cq, sq⟩ := hcs a ha
      obtain ⟨cp, sp⟩ := hcs p hp'
      rw [cq, cp, sq, sp] at hwq
      simp only [rowOf]
      rcases hwq with h | ⟨h₁, h₂⟩
      · left; omega
      · right; constructor <;> omega
  · rw [all₂_iff]
    exact ⟨hWl, fun j h₁ h₂ => by simpa using hWins j h₁ h₂⟩
  · rw [all₂_iff]
    exact ⟨hLl, fun j h₁ h₂ => by simpa using hLosses j h₁ h₂⟩


/-! ### The check on raw bit strings -/

section Raw

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend polyDelimit
  unframeBits unframeBits_encode polyBlocks)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- Generic glue on raw encodings (`decode_nats` to `polyND`). Sibling membership proofs carry the
-- same glue; it is kept private so that maintainers can fold the copies into one shared lemma
-- later.

/-- A raw bit string that decodes to a list of natural numbers is the sequence of frames of their
payloads. -/
private theorem decode_nats {x : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ns) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧ ns = bs.map decodeNat := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, rfl⟩

/-- Payloads that decode to the Booleans `bs`, position by position, are the one-bit strings of
`bs`. -/
private theorem forall₂_bool {cs : List (List Bool)} {bs : List Bool}
    (h : List.Forall₂ (fun c b => bitDecode (α := Bool) c = some b) cs bs) :
    cs = bs.map fun b => [b] := by
  induction h with
  | nil => rfl
  | cons hb _ ih => rw [bool_eq_of_decode hb, ih]; rfl

/-- The `k`-th field of a raw tuple `delimit f₀ ++ (delimit f₁ ++ ⋯)`, counted from `0`. -/
private def fld (k : ℕ) (r : List Bool) : List Bool := firstFrame (afterFrame^[k] r)

/-- The bits after the first `k` fields of a raw tuple. -/
private def tl (k : ℕ) (r : List Bool) : List Bool := afterFrame^[k] r

private theorem polyTl (k : ℕ) : IsPolyTime (tl k) := by
  induction k with
  | zero => exact Cslib.Complexity.isPolyTime_id
  | succ k ih =>
    have h : tl (k + 1) = tl k ∘ afterFrame := funext fun r => Function.iterate_succ_apply _ _ _
    rw [h]
    exact polyAfterFrame.comp ih

private theorem polyFld (k : ℕ) : IsPolyTime (fld k) := (polyTl k).comp polyFirstFrame

-- Follows the proof of the public `Cslib.Complexity.Karp.SSVerify.count_pick`.
/-- The sum of the entries `1` that a mask `B` selects from one entry `1` per entry of `B` is the
number of `true` entries of `B`. -/
private theorem pick_ones (B : List Bool) :
    (pick (List.replicate B.length 1) B).sum = B.count true := by
  induction B with
  | nil => rfl
  | cons b B ih => cases b <;> simp [pick, List.replicate_succ, ih, Nat.add_comm]

private theorem polyND {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => delimit (normalizeNat (f s)) :=
  (hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit

/-! #### Helpers copied from other modules

Every helper of this section is copied or closely adapted from private code of another module,
which a one-line note names; they are kept together so that one later change can replace them by
shared public lemmas. -/

-- Copy of the private `natStep` of `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Adapted from the private `canonRows` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean` (one level of frames).
/-- The payloads of a sequence of frames, each normalized. -/
private def normFrames : List Bool → List Bool := frameMap natStep natFinish none

-- The frame form of `normFrames`, as in the proof of the private `canon_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten = (bs.map fun b => delimit (normalizeNat b)).flatten := by
  simp only [normFrames, frameMap_frames, scan_nat]

-- Adapted from the scan `ones` inside the private `polyGuard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
/-- One frame holding the binary number `1` per bit of `u`. -/
private def ones (u : List Bool) : List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), delimit [true])) (fun _ => []) () u

-- The flattened form of `ones`, for the private `guard_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem ones_eq (u : List Bool) : ones u = (u.map fun _ => delimit [true]).flatten := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [ones, scan] at ih ⊢; simp [ih]

-- Copy of the private `decodeNat_eq_of_decode` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- A payload that decodes to the natural number `n` denotes `n`. -/
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- The statement of the private `decoded_bools_eq` of
-- `CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP`; its first
-- steps follow the private `blocks_of_decode` of
-- `library/CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`.
/-- A raw bit string that decodes to a list of Booleans is its canonical encoding. -/
private theorem decode_bools {x : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) x = some bs) : x = bitEncode bs := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some bs at h
  obtain ⟨cs, hc, hm⟩ := Option.bind_eq_some_iff.mp h
  have hx : x = (cs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hc
  rw [hx, forall₂_bool (List.mapM_eq_some_iff_forall₂.mp hm)]
  change _ = ((bs.map bitEncode).map delimit).flatten
  rfl

-- Adapted from the two directions of the private `bitDecode_list_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
/-- Appending the frame of a payload that decodes to `a` to a raw list that decodes to `as` gives a
raw list that decodes to `as ++ [a]`. -/
private theorem decode_append_frame {α : Type} [BitstringEncoding α] {xs y : List Bool}
    {as : List α} {a : α} (hxs : bitDecode (α := List α) xs = some as)
    (hy : bitDecode (α := α) y = some a) :
    bitDecode (α := List α) (xs ++ delimit y) = some (as ++ [a]) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hxs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hxs
  have hx : xs = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  change (undelimitBlocks (xs ++ delimit y)).bind (List.mapM bitDecode) = some (as ++ [a])
  rw [hx, show (bs.map delimit).flatten ++ delimit y = ((bs ++ [y]).map delimit).flatten by simp,
    undelimitBlocks_flatten_delimit, Option.bind_some]
  apply List.mapM_eq_some_iff_forall₂.mpr
  exact List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm) (List.Forall₂.cons hy .nil)

-- Adapted from the private `guard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
/-- The mask `B` has `N` entries `true`: the SUBSET-SUM verifier on one number `1` per entry of `B`
and the target `N`, with the mask `B`. -/
private def countEqRaw (B N : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat N) ++ ones (unframeBits B)) (unframeBits B)

-- Adapted from the private `guard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
/-- `a + b = c`: the SUBSET-SUM verifier on the numbers `a`, `b` and the target `c`, with both
numbers selected. -/
private def addEqRaw (a b c : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

-- Adapted from the private `guard_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem countEqRaw_eq {B : List Bool} {Bl : List Bool} (N : List Bool)
    (hB : bitDecode (α := List Bool) B = some Bl) :
    countEqRaw B N = decide (Bl.count true = decodeNat N) := by
  rw [decode_bools hB]
  have hones : ∀ l : List Bool, (l.map fun _ => delimit [true]).flatten =
      (List.replicate l.length 1).flatMap fun a => delimit (encodeNat a) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.flatten_cons, List.length_cons,
        List.replicate_succ, List.flatMap_cons, ih]; rfl
  have he : delimit (normalizeNat N) ++ ones (unframeBits (bitEncode Bl)) =
      Cslib.Complexity.Karp.encodeSS (List.replicate Bl.length 1) (decodeNat N) := by
    rw [unframeBits_encode, ones_eq, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode,
      hones]
  rw [countEqRaw, he, unframeBits_encode, Bool.eq_iff_iff, ssCheck_encode, pick_ones,
    decide_eq_true_eq]

-- Adapted from the private `guard_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem addEqRaw_eq (a b c : List Bool) :
    addEqRaw a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  rw [addEqRaw, he, Bool.eq_iff_iff, ssCheck_encode, decide_eq_true_eq]
  simp [pick]

-- Adapted from the private `canonRows` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
/-- The entries of a raw list of natural numbers are distinct: no normalized payload occurs
twice. -/
private def nodupRaw (C : List Bool) : Bool := countCheck false (normFrames C) [true, true]

-- Adapted from the private `canon_iff` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem nodupRaw_eq {C : List Bool} {Cl : List ℕ}
    (hC : bitDecode (α := List ℕ) C = some Cl) : nodupRaw C = decide Cl.Nodup := by
  obtain ⟨bs, rfl, rfl⟩ := decode_nats hC
  have hmap : (bs.map fun b => delimit (normalizeNat b)) =
      ((bs.map decodeNat).map encodeNat).map delimit := by
    simp [normalizeNat_eq_encode_decode]
  rw [nodupRaw, normFrames_frames, hmap, countCheck, undelimitBlocks_flatten_delimit,
    Bool.eq_iff_iff, decide_eq_true_eq,
    ← List.nodup_map_iff (f := encodeNat) Computability.encodingNatBool.encode_injective,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (bs.map decodeNat).map encodeNat
    · have := h a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro h a _
    have := h a; omega

-- Adapted from the private `polyGuard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem polySS {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => ssCheck (x s) (w s) :=
  (polyPair hx hw).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

-- Adapted from the private `polyGuard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem polyCountEq {B N : List Bool → List Bool} (hB : IsPolyTime B)
    (hN : IsPolyTime N) : IsPolyTime fun s => countEqRaw (B s) (N s) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact polySS (polyAppend (polyND hN) ((hB.comp hu).comp (polyScan _ _ _))) (hB.comp hu)

-- Adapted from the private `polyGuard` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => addEqRaw (a s) (b s) (c s) :=
  polySS (polyAppend (polyND hc) (polyAppend (polyND ha) (polyND hb)))
    (Cslib.Complexity.isPolyTime_const [true, true])

-- Adapted from the private `polyCount` of
-- `library/CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem polyNodup {C : List Bool → List Bool} (hC : IsPolyTime C) :
    IsPolyTime fun s => nodupRaw (C s) :=
  (polyPair (hC.comp (polyFrameMap _ _ _))
    (Cslib.Complexity.isPolyTime_const [true, true])).comp
    (isPolyTime_countCheck false)

-- Adapted from the private `verify` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier of a raw check** `c` on instances of type `α` and certificates of type `β`: the
instance and the certificate decode, and `c` passes. -/
private def verifyOf (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && c q.1 q.2

-- Adapted from the private `verify_of_decode` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyOf_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : List Bool → List Bool → Bool} {x w : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hw : bitDecode w = some b) : verifyOf α β c (x, w) = c x w := by
  simp [verifyOf, hx, hw]

-- Adapted from the private `verify_of_decode_none_left` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyOf_of_decode_none_left {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {c : List Bool → List Bool → Bool} {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifyOf α β c (x, w) = false := by
  simp [verifyOf, hx]

-- Adapted from the private `verify_of_decode_none_right` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyOf_of_decode_none_right {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {c : List Bool → List Bool → Bool} {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifyOf α β c (x, w) = false := by
  simp [verifyOf, hw]

-- Adapted from the private `polyVerify` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerifyOf {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyDecodable α) (hβ : PolyDecodable β) {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) :
    IsPolyTime (verifyOf α β c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hc hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyOf]

/-! #### The tests -/

/-- `(pa, pb)` are positions of `a` and `b` in the vote `v`, read on `delimit a ++ b`, `v` and the
raw pair `pp`. -/
private def posOkRaw (c v pp : List Bool) : Bool :=
  frameLt (firstFrame pp) v &&
    decide (decodeNat (frameAt (firstFrame pp) v) = decodeNat (firstFrame c)) &&
    frameLt (afterFrame pp) v &&
    decide (decodeNat (frameAt (afterFrame pp) v) = decodeNat (afterFrame c))

/-- The mask bit `t` records `pa < pb`. -/
private def ltBitRaw (_ pp t : List Bool) : Bool :=
  t.headD false == decide (decodeNat (firstFrame pp) < decodeNat (afterFrame pp))

/-- The mask bit `t` records `pb < pa`. -/
private def gtBitRaw (_ pp t : List Bool) : Bool :=
  t.headD false == decide (decodeNat (afterFrame pp) < decodeNat (firstFrame pp))

/-- The entries of `ns` selected by the mask `mk` sum to `t`. -/
private def maskSumRaw (ns mk t : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat t) ++ normFrames ns) (unframeBits mk)

/-- The vote `v` has as many entries as `C` and contains every entry of `C`. -/
private def isPermRaw (C v : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] v C &&
    allF (fun v a => anyF (fun a b => decide (decodeNat b = decodeNat a)) a v) v C

/-- The data `e` on the pair `(a, b)`, read on `delimit a ++ Vs` and `b`. -/
private def cellOkRaw (c b e : List Bool) : Bool :=
  all2 posOkRaw (delimit (fld 0 c) ++ b) (tl 1 c) (fld 0 e) &&
    all2 ltBitRaw [] (fld 0 e) (fld 1 e) && all2 gtBitRaw [] (fld 0 e) (fld 2 e) &&
    countEqRaw (fld 1 e) (fld 3 e) && countEqRaw (fld 2 e) (tl 4 e)

/-- The mask bit `t` records that the first candidate of the pair `e` wins. -/
private def winBitRaw (_ e t : List Bool) : Bool :=
  t.headD false == decide (decodeNat (tl 4 e) < decodeNat (fld 3 e))

/-- The mask bit `t` records that the first candidate of the pair `e` loses. -/
private def lossBitRaw (_ e t : List Bool) : Bool :=
  t.headD false == decide (decodeNat (fld 3 e) < decodeNat (tl 4 e))

/-- The data `r` on the candidate `a` that does not involve the distinguished candidate. -/
private def rowLocalRaw (C Vs Wins Losses a r : List Bool) : Bool :=
  all2 cellOkRaw (delimit a ++ Vs) C (fld 0 r) && all2 winBitRaw [] (fld 0 r) (fld 1 r) &&
    all2 lossBitRaw [] (fld 0 r) (fld 2 r) && countEqRaw (fld 1 r) (fld 3 r) &&
    countEqRaw (fld 2 r) (fld 4 r) && maskSumRaw Wins (fld 1 r) (fld 5 r) &&
    maskSumRaw Losses (fld 1 r) (fld 6 r)

/-- The comparison of the candidate `a` with the distinguished candidate `p`. -/
private def rowWinRaw (p wp lp spp smp a r : List Bool) : Bool :=
  (!decide (decodeNat a = decodeNat p) ||
      (decide (decodeNat (fld 3 r) = decodeNat wp) && decide (decodeNat (fld 4 r) = decodeNat lp) &&
        decide (decodeNat (fld 5 r) = decodeNat spp) &&
        decide (decodeNat (fld 6 r) = decodeNat smp))) &&
    addEqRaw (fld 3 r) lp (fld 7 r) && addEqRaw wp (fld 4 r) (fld 8 r) &&
    addEqRaw (fld 5 r) smp (fld 9 r) && addEqRaw spp (fld 6 r) (tl 10 r) &&
    (decide (decodeNat a = decodeNat p) || decide (decodeNat (fld 7 r) < decodeNat (fld 8 r)) ||
      (decide (decodeNat (fld 7 r) = decodeNat (fld 8 r)) &&
        decide (decodeNat (fld 9 r) < decodeNat (tl 10 r))))

/-- The data `r` on the candidate `a`, read on the context
`delimit C ++ (delimit Vs ++ (delimit Wins ++ (delimit Losses ++ (delimit p ++ ⋯))))`. -/
private def rowOkRaw (c a r : List Bool) : Bool :=
  rowLocalRaw (fld 0 c) (fld 1 c) (fld 2 c) (fld 3 c) a r &&
    rowWinRaw (fld 4 c) (fld 5 c) (fld 6 c) (fld 7 c) (tl 8 c) a r

/-- The context of the checks on the candidates, from the raw instance `x` and certificate `T`. -/
private def ctxRaw (x T : List Bool) : List Bool :=
  delimit (fld 0 x) ++ (delimit (fld 1 x ++ delimit (fld 0 T)) ++ (delimit (fld 2 T) ++
    (delimit (fld 3 T) ++ (delimit (tl 2 x) ++ (delimit (fld 4 T) ++ (delimit (fld 5 T) ++
      (delimit (fld 6 T) ++ tl 7 T)))))))

/-- The check on a raw instance `x` and a raw certificate `T`. -/
private def checkRaw (x T : List Bool) : Bool :=
  nodupRaw (fld 0 x) && allF isPermRaw (fld 0 x) (fld 1 x) && isPermRaw (fld 0 x) (fld 0 T) &&
    anyF (fun p a => decide (decodeNat a = decodeNat p)) (tl 2 x) (fld 0 x) &&
    all2 rowOkRaw (ctxRaw x T) (fld 0 x) (fld 1 T) &&
    all2 (fun _ r w => decide (decodeNat (fld 3 r) = decodeNat w)) [] (fld 1 T) (fld 2 T) &&
    all2 (fun _ r l => decide (decodeNat (fld 4 r) = decodeNat l)) [] (fld 1 T) (fld 3 T)

/-! #### The raw tests read the decoded data -/

private theorem maskSumRaw_eq {ns mk : List Bool} {nl : List ℕ} {ml : List Bool} (t : List Bool)
    (hns : bitDecode (α := List ℕ) ns = some nl) (hmk : bitDecode (α := List Bool) mk = some ml) :
    maskSumRaw ns mk t = decide ((pick nl ml).sum = decodeNat t) := by
  obtain ⟨bs, rfl, rfl⟩ := decode_nats hns
  have he : delimit (normalizeNat t) ++ (bs.map fun b => delimit (normalizeNat b)).flatten =
      Cslib.Complexity.Karp.encodeSS (bs.map decodeNat) (decodeNat t) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode, List.flatMap_def,
      Function.comp_def]
  rw [maskSumRaw, decode_bools hmk, unframeBits_encode, normFrames_frames, he, Bool.eq_iff_iff,
    ssCheck_encode, decide_eq_true_eq]

private theorem isPermRaw_eq {C v : List Bool} {Cl vl : List ℕ}
    (hC : bitDecode (α := List ℕ) C = some Cl) (hv : bitDecode (α := List ℕ) v = some vl) :
    isPermRaw C v = isPermOf Cl vl := by
  rw [isPermRaw, isPermOf, all2_decode (Q := fun _ _ => true) hv hC (fun _ _ _ _ _ _ => rfl),
    allF_decode hC (Q := fun a => vl.any fun b => decide (b = a)) (fun a n ha => by
      rw [anyF_decode hv (Q := fun b => decide (b = n)) (fun b m hb => by
        rw [decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb])])]
  simp only [all₂_eq_zip]

private theorem frameAt_nat {v j : List Bool} {vl : List ℕ}
    (hv : bitDecode (α := List ℕ) v = some vl) (hj : decodeNat j < vl.length) :
    decodeNat (frameAt j v) = vl.getD (decodeNat j) 0 := by
  rw [decodeNat_eq_of_decode (frameAt_decode hv hj), List.getD_eq_getElem _ _ hj]

private theorem posOkRaw_eq (a b : List Bool) {v pp : List Bool} {vl : List ℕ} {q : ℕ × ℕ}
    (hv : bitDecode (α := List ℕ) v = some vl) (hpp : bitDecode (α := ℕ × ℕ) pp = some q) :
    posOkRaw (delimit a ++ b) v pp = posOk (decodeNat a) (decodeNat b) vl q := by
  obtain ⟨pa, pb⟩ := q
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hpp
  have e₁ := decodeNat_eq_of_decode h₁
  have e₂ := decodeNat_eq_of_decode h₂
  simp only [posOkRaw, posOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hv]
  by_cases ha : pa < vl.length
  · by_cases hb : pb < vl.length
    · rw [frameAt_nat hv (by rw [e₁]; exact ha), frameAt_nat hv (by rw [e₂]; exact hb), e₁, e₂]
    · simp [e₁, e₂, hb]
  · simp [e₁, ha]

private theorem ltBitRaw_eq (c : List Bool) {pp t : List Bool} {q : ℕ × ℕ} {x : Bool}
    (hpp : bitDecode (α := ℕ × ℕ) pp = some q) (ht : bitDecode (α := Bool) t = some x) :
    ltBitRaw c pp t = (x == decide (q.1 < q.2)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hpp
  rw [ltBitRaw, bool_eq_of_decode ht, decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂]
  rfl

private theorem gtBitRaw_eq (c : List Bool) {pp t : List Bool} {q : ℕ × ℕ} {x : Bool}
    (hpp : bitDecode (α := ℕ × ℕ) pp = some q) (ht : bitDecode (α := Bool) t = some x) :
    gtBitRaw c pp t = (x == decide (q.2 < q.1)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hpp
  rw [gtBitRaw, bool_eq_of_decode ht, decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂]
  rfl

private theorem cellOkRaw_eq (a b : List Bool) {Vs e : List Bool} {Vl : List (List ℕ)}
    {cell : Cell} (hVs : bitDecode Vs = some Vl) (he : bitDecode e = some cell) :
    cellOkRaw (delimit a ++ Vs) b e = cellOk Vl (decodeNat a) (decodeNat b) cell := by
  obtain ⟨pos, B, B', N, N'⟩ := cell
  obtain ⟨hpos, he₁⟩ := decode_pair_fields he
  obtain ⟨hB, he₂⟩ := decode_pair_fields he₁
  obtain ⟨hB', he₃⟩ := decode_pair_fields he₂
  obtain ⟨hN, hN'⟩ := decode_pair_fields he₃
  simp only [cellOkRaw, cellOk, fld, tl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    firstFrame_delimit, afterFrame_delimit]
  rw [all2_decode hVs hpos (fun v pp vl q hv hq => posOkRaw_eq a b hv hq),
    all2_decode hpos hB (fun pp t q x hq ht => ltBitRaw_eq [] hq ht),
    all2_decode hpos hB' (fun pp t q x hq ht => gtBitRaw_eq [] hq ht),
    countEqRaw_eq _ hB, countEqRaw_eq _ hB', decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hN']
  simp only [all₂_eq_zip]

private theorem winBitRaw_eq (c : List Bool) {e t : List Bool} {cell : Cell} {x : Bool}
    (he : bitDecode e = some cell) (ht : bitDecode (α := Bool) t = some x) :
    winBitRaw c e t = (x == decide (cell.2.2.2.2 < cell.2.2.2.1)) := by
  obtain ⟨pos, B, B', N, N'⟩ := cell
  obtain ⟨-, he₁⟩ := decode_pair_fields he
  obtain ⟨-, he₂⟩ := decode_pair_fields he₁
  obtain ⟨-, he₃⟩ := decode_pair_fields he₂
  obtain ⟨hN, hN'⟩ := decode_pair_fields he₃
  simp only [winBitRaw, fld, tl, Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [bool_eq_of_decode ht, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hN']
  rfl

private theorem lossBitRaw_eq (c : List Bool) {e t : List Bool} {cell : Cell} {x : Bool}
    (he : bitDecode e = some cell) (ht : bitDecode (α := Bool) t = some x) :
    lossBitRaw c e t = (x == decide (cell.2.2.2.1 < cell.2.2.2.2)) := by
  obtain ⟨pos, B, B', N, N'⟩ := cell
  obtain ⟨-, he₁⟩ := decode_pair_fields he
  obtain ⟨-, he₂⟩ := decode_pair_fields he₁
  obtain ⟨-, he₃⟩ := decode_pair_fields he₂
  obtain ⟨hN, hN'⟩ := decode_pair_fields he₃
  simp only [lossBitRaw, fld, tl, Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [bool_eq_of_decode ht, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hN']
  rfl

private theorem rowLocalRaw_eq {Cr Vr Wr Lr a r : List Bool} {C : List ℕ} {Vl : List (List ℕ)}
    {Wins Losses : List ℕ} {row : Row} (hC : bitDecode Cr = some C) (hV : bitDecode Vr = some Vl)
    (hW : bitDecode Wr = some Wins) (hL : bitDecode Lr = some Losses)
    (hr : bitDecode r = some row) :
    rowLocalRaw Cr Vr Wr Lr a r = rowLocal C Vl Wins Losses (decodeNat a) row := by
  obtain ⟨cells, Wm, Lm, w, l, sp, sm, rest⟩ := row
  obtain ⟨h0, r1⟩ := decode_pair_fields hr
  obtain ⟨h1, r2⟩ := decode_pair_fields r1
  obtain ⟨h2, r3⟩ := decode_pair_fields r2
  obtain ⟨h3, r4⟩ := decode_pair_fields r3
  obtain ⟨h4, r5⟩ := decode_pair_fields r4
  obtain ⟨h5, r6⟩ := decode_pair_fields r5
  obtain ⟨h6, -⟩ := decode_pair_fields r6
  simp only [rowLocalRaw, rowLocal, fld, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  rw [all2_decode hC h0 (fun b e n cell hb he => by
      rw [cellOkRaw_eq a b hV he, decodeNat_eq_of_decode hb]),
    all2_decode h0 h1 (fun e t cell x he ht => winBitRaw_eq [] he ht),
    all2_decode h0 h2 (fun e t cell x he ht => lossBitRaw_eq [] he ht),
    countEqRaw_eq _ h1, countEqRaw_eq _ h2, maskSumRaw_eq _ hW h1, maskSumRaw_eq _ hL h1,
    decodeNat_eq_of_decode h3, decodeNat_eq_of_decode h4, decodeNat_eq_of_decode h5,
    decodeNat_eq_of_decode h6]
  simp only [all₂_eq_zip]

private theorem rowWinRaw_eq (p wp lp spp smp a : List Bool) {r : List Bool} {row : Row}
    (hr : bitDecode r = some row) :
    rowWinRaw p wp lp spp smp a r = rowWin (decodeNat p) (decodeNat wp) (decodeNat lp)
      (decodeNat spp) (decodeNat smp) (decodeNat a) row := by
  obtain ⟨cells, Wm, Lm, w, l, sp, sm, X, Y, Z, U⟩ := row
  obtain ⟨-, r1⟩ := decode_pair_fields hr
  obtain ⟨-, r2⟩ := decode_pair_fields r1
  obtain ⟨-, r3⟩ := decode_pair_fields r2
  obtain ⟨h3, r4⟩ := decode_pair_fields r3
  obtain ⟨h4, r5⟩ := decode_pair_fields r4
  obtain ⟨h5, r6⟩ := decode_pair_fields r5
  obtain ⟨h6, r7⟩ := decode_pair_fields r6
  obtain ⟨h7, r8⟩ := decode_pair_fields r7
  obtain ⟨h8, r9⟩ := decode_pair_fields r8
  obtain ⟨h9, h10⟩ := decode_pair_fields r9
  simp only [rowWinRaw, rowWin, fld, tl, Function.iterate_succ_apply',
    Function.iterate_zero_apply, addEqRaw_eq, decodeNat_eq_of_decode h3, decodeNat_eq_of_decode h4,
    decodeNat_eq_of_decode h5, decodeNat_eq_of_decode h6, decodeNat_eq_of_decode h7,
    decodeNat_eq_of_decode h8, decodeNat_eq_of_decode h9, decodeNat_eq_of_decode h10]

private theorem rowOkRaw_eq {Cr Vr Wr Lr pr wpr lpr sppr smpr a r : List Bool} {C : List ℕ}
    {Vl : List (List ℕ)} {Wins Losses : List ℕ} {row : Row} (hC : bitDecode Cr = some C)
    (hV : bitDecode Vr = some Vl) (hW : bitDecode Wr = some Wins)
    (hL : bitDecode Lr = some Losses) (hr : bitDecode r = some row) :
    rowOkRaw (delimit Cr ++ (delimit Vr ++ (delimit Wr ++ (delimit Lr ++ (delimit pr ++
        (delimit wpr ++ (delimit lpr ++ (delimit sppr ++ smpr)))))))) a r =
      (rowLocal C Vl Wins Losses (decodeNat a) row &&
        rowWin (decodeNat pr) (decodeNat wpr) (decodeNat lpr) (decodeNat sppr) (decodeNat smpr)
          (decodeNat a) row) := by
  simp only [rowOkRaw, fld, tl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    firstFrame_delimit, afterFrame_delimit]
  rw [rowLocalRaw_eq hC hV hW hL hr, rowWinRaw_eq _ _ _ _ _ _ hr]

-- The numbers of wins and of losses of a decoded row.
private theorem row_fields {r : List Bool} {row : Row} (hr : bitDecode r = some row) :
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r)))) = row.2.2.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))) =
        row.2.2.2.2.1 := by
  obtain ⟨cells, Wm, Lm, w, l, rest⟩ := row
  obtain ⟨-, r1⟩ := decode_pair_fields hr
  obtain ⟨-, r2⟩ := decode_pair_fields r1
  obtain ⟨-, r3⟩ := decode_pair_fields r2
  obtain ⟨h3, r4⟩ := decode_pair_fields r3
  obtain ⟨h4, -⟩ := decode_pair_fields r4
  exact ⟨decodeNat_eq_of_decode h3, decodeNat_eq_of_decode h4⟩

-- Follows the layout of the private `checkRaw_eq` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x T : List Bool} {i : SecondOrderCopelandManipulationInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hT : bitDecode T = some cert) :
    checkRaw x T = check i cert := by
  obtain ⟨C, V, p⟩ := i
  obtain ⟨M, Rows, Wins, Losses, wp, lp, spp, smp⟩ := cert
  obtain ⟨hC, x1⟩ := decode_pair_fields hx
  obtain ⟨hV, hp⟩ := decode_pair_fields x1
  obtain ⟨hM, T1⟩ := decode_pair_fields hT
  obtain ⟨hRows, T2⟩ := decode_pair_fields T1
  obtain ⟨hW, T3⟩ := decode_pair_fields T2
  obtain ⟨hL, T4⟩ := decode_pair_fields T3
  obtain ⟨hwp, T5⟩ := decode_pair_fields T4
  obtain ⟨hlp, T6⟩ := decode_pair_fields T5
  obtain ⟨hspp, hsmp⟩ := decode_pair_fields T6
  have hVs := decode_append_frame hV hM
  simp only [checkRaw, check, ctxRaw, fld, tl, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  rw [nodupRaw_eq hC, allF_decode hV (fun v vl hv => isPermRaw_eq hC hv), isPermRaw_eq hC hM,
    anyF_decode hC (Q := fun a => decide (a = p)) (fun a n ha => by
      rw [decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hp]),
    all2_decode hC hRows (fun a r n row ha hr => by
      rw [rowOkRaw_eq hC hVs hW hL hr, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hp,
        decodeNat_eq_of_decode hwp, decodeNat_eq_of_decode hlp, decodeNat_eq_of_decode hspp,
        decodeNat_eq_of_decode hsmp]),
    all2_decode hRows hW (Q := fun r w => decide (r.2.2.2.1 = w)) (fun r w row n hr hw => by
      rw [(row_fields hr).1, decodeNat_eq_of_decode hw]),
    all2_decode hRows hL (Q := fun r l => decide (r.2.2.2.2.1 = l)) (fun r l row n hr hl => by
      rw [(row_fields hr).2, decodeNat_eq_of_decode hl])]
  simp only [all₂_eq_zip]

/-! #### The verifier is polynomial-time -/

private theorem polyMaskSum {ns mk t : List Bool → List Bool} (hns : IsPolyTime ns)
    (hmk : IsPolyTime mk) (ht : IsPolyTime t) :
    IsPolyTime fun s => maskSumRaw (ns s) (mk s) (t s) :=
  polySS (polyAppend (polyND ht) (hns.comp (polyFrameMap _ _ _))) (hmk.comp (polyBlocks _ _ _))

private theorem polyIsPerm {C v : List Bool → List Bool} (hC : IsPolyTime C)
    (hv : IsPolyTime v) : IsPolyTime fun s => isPermRaw (C s) (v s) :=
  combine Bool.and (polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true)
      (Cslib.Complexity.isPolyTime_const []) hv hC)
    (polyAllF (P := fun v a => anyF (fun a b => decide (decodeNat b = decodeNat a)) a v)
      (polyAnyF (polyNatEq polyAfterFrame polyFirstFrame) polyAfterFrame polyFirstFrame) hv hC)

private theorem polyPosOk {c v pp : List Bool → List Bool} (hc : IsPolyTime c)
    (hv : IsPolyTime v) (hpp : IsPolyTime pp) : IsPolyTime fun s => posOkRaw (c s) (v s) (pp s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt (hpp.comp polyFirstFrame) hv)
      (polyNatEq (polyFrameAt (hpp.comp polyFirstFrame) hv) (hc.comp polyFirstFrame)))
      (polyFrameLt (hpp.comp polyAfterFrame) hv))
    (polyNatEq (polyFrameAt (hpp.comp polyAfterFrame) hv) (hc.comp polyAfterFrame))

private theorem polyLtBit {c pp t : List Bool → List Bool} (hpp : IsPolyTime pp)
    (ht : IsPolyTime t) : IsPolyTime fun s => ltBitRaw (c s) (pp s) (t s) :=
  combine (· == ·) (polyHead ht) (polyNatLt (hpp.comp polyFirstFrame) (hpp.comp polyAfterFrame))

private theorem polyGtBit {c pp t : List Bool → List Bool} (hpp : IsPolyTime pp)
    (ht : IsPolyTime t) : IsPolyTime fun s => gtBitRaw (c s) (pp s) (t s) :=
  combine (· == ·) (polyHead ht) (polyNatLt (hpp.comp polyAfterFrame) (hpp.comp polyFirstFrame))

private theorem polyWinBit {c e t : List Bool → List Bool} (he : IsPolyTime e)
    (ht : IsPolyTime t) : IsPolyTime fun s => winBitRaw (c s) (e s) (t s) :=
  combine (· == ·) (polyHead ht) (polyNatLt (he.comp (polyTl 4)) (he.comp (polyFld 3)))

private theorem polyLossBit {c e t : List Bool → List Bool} (he : IsPolyTime e)
    (ht : IsPolyTime t) : IsPolyTime fun s => lossBitRaw (c s) (e s) (t s) :=
  combine (· == ·) (polyHead ht) (polyNatLt (he.comp (polyFld 3)) (he.comp (polyTl 4)))

private theorem polyT₂ : IsPolyTime fun s => firstFrame (afterFrame s) :=
  polyAfterFrame.comp polyFirstFrame

private theorem polyT₃ : IsPolyTime fun s => afterFrame (afterFrame s) :=
  polyAfterFrame.comp polyAfterFrame

private theorem polyCellOk {c b e : List Bool → List Bool} (hc : IsPolyTime c)
    (hb : IsPolyTime b) (he : IsPolyTime e) : IsPolyTime fun s => cellOkRaw (c s) (b s) (e s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 (polyPosOk polyFirstFrame polyT₂ polyT₃) (polyPack (hc.comp (polyFld 0)) hb)
      (hc.comp (polyTl 1)) (he.comp (polyFld 0)))
    (polyAll2 (polyLtBit (c := firstFrame) polyT₂ polyT₃)
      (Cslib.Complexity.isPolyTime_const []) (he.comp (polyFld 0))
      (he.comp (polyFld 1))))
    (polyAll2 (polyGtBit (c := firstFrame) polyT₂ polyT₃)
      (Cslib.Complexity.isPolyTime_const []) (he.comp (polyFld 0))
      (he.comp (polyFld 2))))
    (polyCountEq (he.comp (polyFld 1)) (he.comp (polyFld 3))))
    (polyCountEq (he.comp (polyFld 2)) (he.comp (polyTl 4)))

private theorem polyRowLocal {C Vs W L a r : List Bool → List Bool} (hC : IsPolyTime C)
    (hVs : IsPolyTime Vs) (hW : IsPolyTime W) (hL : IsPolyTime L) (ha : IsPolyTime a)
    (hr : IsPolyTime r) :
    IsPolyTime fun s => rowLocalRaw (C s) (Vs s) (W s) (L s) (a s) (r s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and
      (polyAll2 (polyCellOk polyFirstFrame polyT₂ polyT₃) (polyPack ha hVs) hC
        (hr.comp (polyFld 0)))
      (polyAll2 (polyWinBit (c := firstFrame) polyT₂ polyT₃)
        (Cslib.Complexity.isPolyTime_const []) (hr.comp (polyFld 0))
        (hr.comp (polyFld 1))))
      (polyAll2 (polyLossBit (c := firstFrame) polyT₂ polyT₃)
        (Cslib.Complexity.isPolyTime_const []) (hr.comp (polyFld 0))
        (hr.comp (polyFld 2))))
      (polyCountEq (hr.comp (polyFld 1)) (hr.comp (polyFld 3))))
      (polyCountEq (hr.comp (polyFld 2)) (hr.comp (polyFld 4))))
      (polyMaskSum hW (hr.comp (polyFld 1)) (hr.comp (polyFld 5))))
    (polyMaskSum hL (hr.comp (polyFld 1)) (hr.comp (polyFld 6)))

private theorem polyRowWin {p wp lp spp smp a r : List Bool → List Bool} (hp : IsPolyTime p)
    (hwp : IsPolyTime wp) (hlp : IsPolyTime lp) (hspp : IsPolyTime spp) (hsmp : IsPolyTime smp)
    (ha : IsPolyTime a) (hr : IsPolyTime r) :
    IsPolyTime fun s => rowWinRaw (p s) (wp s) (lp s) (spp s) (smp s) (a s) (r s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq ha hp))
      (combine Bool.and (combine Bool.and (combine Bool.and
        (polyNatEq (hr.comp (polyFld 3)) hwp) (polyNatEq (hr.comp (polyFld 4)) hlp))
        (polyNatEq (hr.comp (polyFld 5)) hspp)) (polyNatEq (hr.comp (polyFld 6)) hsmp)))
    (polyAddEq (hr.comp (polyFld 3)) hlp (hr.comp (polyFld 7))))
    (polyAddEq hwp (hr.comp (polyFld 4)) (hr.comp (polyFld 8))))
    (polyAddEq (hr.comp (polyFld 5)) hsmp (hr.comp (polyFld 9))))
    (polyAddEq hspp (hr.comp (polyFld 6)) (hr.comp (polyTl 10))))
    (combine Bool.or (combine Bool.or (polyNatEq ha hp)
      (polyNatLt (hr.comp (polyFld 7)) (hr.comp (polyFld 8))))
      (combine Bool.and (polyNatEq (hr.comp (polyFld 7)) (hr.comp (polyFld 8)))
        (polyNatLt (hr.comp (polyFld 9)) (hr.comp (polyTl 10)))))

private theorem polyRowOk {c a r : List Bool → List Bool} (hc : IsPolyTime c)
    (ha : IsPolyTime a) (hr : IsPolyTime r) : IsPolyTime fun s => rowOkRaw (c s) (a s) (r s) :=
  combine Bool.and
    (polyRowLocal (hc.comp (polyFld 0)) (hc.comp (polyFld 1)) (hc.comp (polyFld 2))
      (hc.comp (polyFld 3)) ha hr)
    (polyRowWin (hc.comp (polyFld 4)) (hc.comp (polyFld 5)) (hc.comp (polyFld 6))
      (hc.comp (polyFld 7)) (hc.comp (polyTl 8)) ha hr)

-- Follows the layout of the private `polyCheckRaw` of
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hx₀ := hX.comp (polyFld 0)
  have hx₁ := hX.comp (polyFld 1)
  have hx₂ := hX.comp (polyTl 2)
  have hw (k : ℕ) := hW.comp (polyFld k)
  have hctx : IsPolyTime fun s => ctxRaw (X s) (W s) :=
    polyPack hx₀ (polyPack (polyAppend hx₁ ((hw 0).comp polyDelimit)) (polyPack (hw 2)
      (polyPack (hw 3) (polyPack hx₂ (polyPack (hw 4) (polyPack (hw 5) (polyPack (hw 6)
        (hW.comp (polyTl 7)))))))))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNodup hx₀) (polyAllF (polyIsPerm polyFirstFrame polyAfterFrame) hx₀ hx₁))
    (polyIsPerm hx₀ (hw 0)))
    (polyAnyF (P := fun p a => decide (decodeNat a = decodeNat p))
      (polyNatEq polyAfterFrame polyFirstFrame) hx₂ hx₀))
    (polyAll2 (polyRowOk polyFirstFrame polyT₂ polyT₃) hctx hx₀ (hw 1)))
    (polyAll2 (P := fun _ r w => decide (decodeNat (fld 3 r) = decodeNat w))
      (polyNatEq (polyT₂.comp (polyFld 3)) polyT₃)
      (Cslib.Complexity.isPolyTime_const []) (hw 1) (hw 2)))
    (polyAll2 (P := fun _ r l => decide (decodeNat (fld 4 r) = decodeNat l))
      (polyNatEq (polyT₂.comp (polyFld 4)) polyT₃)
      (Cslib.Complexity.isPolyTime_const []) (hw 1) (hw 3))

private theorem polyVerify :
    IsPolyTime (verifyOf SecondOrderCopelandManipulationInstance Certificate checkRaw) := by
  have hn := polyDecodable_nat
  have hb := polyDecodable_bool
  have hinst : PolyDecodable SecondOrderCopelandManipulationInstance :=
    polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn)
  have hcell : PolyDecodable Cell :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
      (polyDecodable_prod (polyDecodable_list hb)
        (polyDecodable_prod (polyDecodable_list hb) (polyDecodable_prod hn hn)))
  have h4 : PolyDecodable (ℕ × ℕ × ℕ × ℕ) :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hrow : PolyDecodable Row :=
    polyDecodable_prod (polyDecodable_list hcell) (polyDecodable_prod (polyDecodable_list hb)
      (polyDecodable_prod (polyDecodable_list hb) (polyDecodable_prod hn
        (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn h4))))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hn) (polyDecodable_prod (polyDecodable_list hrow)
      (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_prod (polyDecodable_list hn) h4)))
  exact polyVerifyOf hinst hcert polyCheckRaw

/-! #### The certificate is short -/

-- Generic glue on encoding lengths (`length_pair` and `length_list_le`). Sibling membership proofs
-- carry the same glue (for example the private `csp_s2_gen_pair` of
-- `library/CSLibExt/Computability/Complexity/Karp/BinaryCspCorrect.lean`); it is kept private so
-- that maintainers can fold the copies into one shared lemma later.

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

-- The encoding of a list whose entries are encoded in at most `D` bits each (the argument of
-- the public `list_nat_encode_length_le` of
-- `library/CSLibExt/Computability/Complexity/PolynomialEncoding/Bounds.lean`, for any entries).
private theorem length_list_le {α : Type} [BitstringEncoding α] (as : List α) (D : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ D) :
    (bitEncode as).length ≤ as.length * (2 * D + 1) := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_cellOf_le {Vs : List (List ℕ)} {a b T : ℕ} (hm : Vs.length ≤ T)
    (hv : ∀ v ∈ Vs, v.length ≤ T) :
    (bitEncode (cellOf Vs a b)).length ≤ 12 * T ^ 2 + 21 * T + 4 := by
  have e (k : ℕ) : (bitEncode k).length ≤ k := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k
  have hpos : (bitEncode (Vs.map fun v => (v.idxOf a, v.idxOf b))).length ≤ T * (6 * T + 3) := by
    refine (length_list_le _ (3 * T + 1) fun pp hpp => ?_).trans ?_
    · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hpp
      have h₁ := (e (v.idxOf a)).trans (List.idxOf_le_length.trans (hv v hv'))
      have h₂ := (e (v.idxOf b)).trans (List.idxOf_le_length.trans (hv v hv'))
      rw [length_pair]
      omega
    · rw [List.length_map]
      exact (Nat.mul_le_mul_right _ hm).trans (by ring_nf; omega)
  have hB (f : List ℕ → Bool) : (bitEncode (Vs.map f)).length ≤ 3 * T := by
    rw [length_bitEncode_bits, List.length_map]
    omega
  have hN (f : List ℕ → Bool) : (bitEncode ((Vs.map f).count true)).length ≤ T :=
    (e _).trans ((List.count_le_length).trans (by simpa using hm))
  simp only [cellOf, length_pair]
  have := hB fun v => decide (v.idxOf a < v.idxOf b)
  have := hB fun v => decide (v.idxOf b < v.idxOf a)
  have := hN fun v => decide (v.idxOf a < v.idxOf b)
  have := hN fun v => decide (v.idxOf b < v.idxOf a)
  nlinarith

private theorem pick_sum_le (as : List ℕ) (w : List Bool) : (pick as w).sum ≤ as.sum :=
  (Cslib.Complexity.Karp.SSVerify.pick_sublist as w).sum_le_sum fun _ _ => Nat.zero_le _

private theorem count_winMask_le (C : List ℕ) (Vs : List (List ℕ)) (a : ℕ) :
    (winMask (cellsOf C Vs a)).count true ≤ C.length :=
  List.count_le_length.trans (by simp [winMask, cellsOf])

private theorem count_lossMask_le (C : List ℕ) (Vs : List (List ℕ)) (a : ℕ) :
    (lossMask (cellsOf C Vs a)).count true ≤ C.length :=
  List.count_le_length.trans (by simp [lossMask, cellsOf])

/-- The numbers of a candidate are at most the square of the number of candidates. -/
private theorem scoresOf_le (C : List ℕ) (Vs : List (List ℕ)) (a : ℕ) :
    (scoresOf C Vs a).1 ≤ C.length ∧ (scoresOf C Vs a).2.1 ≤ C.length ∧
      (scoresOf C Vs a).2.2.1 ≤ C.length * C.length ∧
      (scoresOf C Vs a).2.2.2 ≤ C.length * C.length := by
  refine ⟨count_winMask_le C Vs a, count_lossMask_le C Vs a, ?_, ?_⟩
  · refine (pick_sum_le _ _).trans ((List.sum_le_length_nsmul _ C.length fun x hx => ?_).trans ?_)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact count_winMask_le C Vs b
    · simp [winsOf]
  · refine (pick_sum_le _ _).trans ((List.sum_le_length_nsmul _ C.length fun x hx => ?_).trans ?_)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact count_lossMask_le C Vs b
    · simp [lossesOf]

private theorem length_rowOf_le {C : List ℕ} {Vs : List (List ℕ)} {p a T : ℕ} (hT : 1 ≤ T)
    (hn : C.length ≤ T) (hm : Vs.length ≤ T) (hv : ∀ v ∈ Vs, v.length ≤ T) :
    (bitEncode (rowOf C Vs p a)).length ≤ 202 * T ^ 3 := by
  have hcells : (bitEncode (cellsOf C Vs a)).length ≤ T * (2 * (12 * T ^ 2 + 21 * T + 4) + 1) :=
    (length_list_le _ _ fun c hc => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      exact length_cellOf_le hm hv).trans
      (Nat.mul_le_mul_right _ (by simpa [cellsOf] using hn))
  have hW : (bitEncode (winMask (cellsOf C Vs a))).length ≤ 3 * T := by
    rw [length_bitEncode_bits]; simp [winMask, cellsOf]; omega
  have hL : (bitEncode (lossMask (cellsOf C Vs a))).length ≤ 3 * T := by
    rw [length_bitEncode_bits]; simp [lossMask, cellsOf]; omega
  obtain ⟨s₁, s₂, s₃, s₄⟩ := scoresOf_le C Vs a
  obtain ⟨t₁, t₂, t₃, t₄⟩ := scoresOf_le C Vs p
  have hnn : C.length * C.length ≤ T * T := Nat.mul_le_mul hn hn
  have e (k : ℕ) : (bitEncode k).length ≤ k := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k
  simp only [rowOf, length_pair]
  have := e (scoresOf C Vs a).1
  have := e (scoresOf C Vs a).2.1
  have := e (scoresOf C Vs a).2.2.1
  have := e (scoresOf C Vs a).2.2.2
  have := e ((scoresOf C Vs a).1 + (scoresOf C Vs p).2.1)
  have := e ((scoresOf C Vs p).1 + (scoresOf C Vs a).2.1)
  have := e ((scoresOf C Vs a).2.2.1 + (scoresOf C Vs p).2.2.2)
  have := e ((scoresOf C Vs p).2.2.1 + (scoresOf C Vs a).2.2.2)
  nlinarith

/-- **The certificate is short.** If `x` decodes to an instance with candidates `C` whose sincere
votes are permutations of `C`, the certificate of a permutation `M` of `C` has at most
`1000 (|x| + 1)⁴` bits. -/
private theorem length_certOf_le {x : List Bool} {C : List ℕ} {V : List (List ℕ)} {p : ℕ}
    {M : List ℕ} (hx : bitDecode x = some (C, V, p)) (hV : ∀ v ∈ V, v.Perm C)
    (hM : M.Perm C) : (bitEncode (certOf C V M p)).length ≤ 1000 * (x.length + 1) ^ 4 := by
  have e (k : ℕ) : (bitEncode k).length ≤ k := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k
  set T := x.length + 1 with hTdef
  have hT : 1 ≤ T := by omega
  have hn : C.length ≤ T := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx; omega
  have hVl : V.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hm : (V ++ [M]).length ≤ T := by simp; omega
  have hv : ∀ v ∈ V ++ [M], v.length ≤ T := by
    intro v hv
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · rw [(hV v hv).length_eq]; exact hn
    · rw [hM.length_eq]; exact hn
  -- every candidate has at most `T` bits, so the manipulator's vote is short
  have hsize : ∀ a ∈ C, a.size ≤ T := by
    obtain ⟨Cr, r, rfl, hCr, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hsum := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun b a hb => by
      rw [← decodeNat_eq_of_decode hb, ← MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
        ← normalizeNat_eq_encode_decode]
      have := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
      omega) hCr
    intro a ha
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) ha)
    simp only [List.length_append, length_delimit] at hTdef
    omega
  have hMl : (bitEncode M).length ≤ T * (2 * T + 1) :=
    (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le M T fun a ha =>
      hsize a (hM.subset ha)).trans (Nat.mul_le_mul_right _ (by rw [hM.length_eq]; exact hn))
  have hrows : (bitEncode (C.map (rowOf C (V ++ [M]) p))).length ≤ T * (2 * (202 * T ^ 3) + 1) :=
    (length_list_le _ _ fun r hr => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
      exact length_rowOf_le hT hn hm hv).trans (Nat.mul_le_mul_right _ (by simpa using hn))
  have hwins : (bitEncode (winsOf C (V ++ [M]))).length ≤ T * (2 * T + 1) :=
    (length_list_le _ T fun w hw => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw
      exact (e _).trans ((count_winMask_le C _ a).trans hn)).trans
      (Nat.mul_le_mul_right _ (by simpa [winsOf] using hn))
  have hlosses : (bitEncode (lossesOf C (V ++ [M]))).length ≤ T * (2 * T + 1) :=
    (length_list_le _ T fun w hw => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw
      exact (e _).trans ((count_lossMask_le C _ a).trans hn)).trans
      (Nat.mul_le_mul_right _ (by simpa [lossesOf] using hn))
  obtain ⟨t₁, t₂, t₃, t₄⟩ := scoresOf_le C (V ++ [M]) p
  have hnn : C.length * C.length ≤ T * T := Nat.mul_le_mul hn hn
  have e₁ := e (scoresOf C (V ++ [M]) p).1
  have e₂ := e (scoresOf C (V ++ [M]) p).2.1
  have e₃ := e (scoresOf C (V ++ [M]) p).2.2.1
  have e₄ := e (scoresOf C (V ++ [M]) p).2.2.2
  have h₂ : T ≤ T ^ 2 := by nlinarith
  have h₃ : T ^ 2 ≤ T ^ 3 := by nlinarith
  have h₄ : T ^ 3 ≤ T ^ 4 := by nlinarith
  simp only [certOf, length_pair]
  nlinarith

/-! ### Membership in NP -/

-- Adapted from the proof of `conjunctiveBooleanQuery_mem_NP` in
-- `library/CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **SECOND-ORDER COPELAND MANIPULATION (unique winner) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem secondOrderCopelandManipulation_mem_NP :
    secondOrderCopelandManipulationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 4,
    verifyOf SecondOrderCopelandManipulationInstance Certificate checkRaw, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SecondOrderCopelandManipulationInstance) x with
  | none =>
    simp [secondOrderCopelandManipulationDec, hx, verifyOf_of_decode_none_left hx]
  | some i =>
    simp only [secondOrderCopelandManipulationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨M, hM, hc⟩ := check_complete hw hf
      refine ⟨bitEncode (certOf i.1 i.2.1 M i.2.2), ?_, ?_⟩
      · simpa using length_certOf_le hx hw.2.1 hM
      · rw [verifyOf_of_decode hx (bitDecode_bitEncode _),
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyOf_of_decode_none_right hw] at hv
      | some T =>
        rw [verifyOf_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv
end Raw

end MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
