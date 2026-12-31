/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellGapCertificate
import CSLibExt.Complexity.NPComplete.FreeCellStepSize

/-!
# Realizing tip exchanges by certified transfers

The intermediate stock arrangements are local to the workshop. The transfer of the upper part
of a split is certified just once and the same certificate is reused to retrieve it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation MetaMathlibExt BitstringEncoding

variable {i : FreeCellInstance} {s t W : State} {P Q : Profile} {A B C : List Card}
  {U : List (List Card)} {d b e : ℕ}

private theorem whole_workshop (hw : WellFormed i) (hs : ReachEq i s) :
    Workshop i.1 (4 * i.1) (gc i) s := by
  have hp := profile_physical hw hs
  obtain ⟨t, ht, he⟩ := hs
  obtain ⟨hsub, hne⟩ := reach_keeps hw ht
  have hc : cardsOf s <+~ i.2.2.2.flatten := (he.1.flatten.append he.2).symm.subperm.trans hsub
  obtain ⟨hsize, -, hv⟩ := perm_deck_iff.1 hw.2.2
  have hw' := hp.1.1.trans (min_le_right _ _)
  refine ⟨by simpa [profile] using hw', by simpa [profile] using hp.2,
    fun p h => hne _ (he.1.mem_iff.2 h), hc.length_le.trans_eq hsize, ?_⟩
  intro z hz
  obtain ⟨h₁, -, h₂⟩ := hv z (hc.subset hz)
  exact ⟨h₁, h₂⟩

private theorem transfer_cards : cardsOf (transferState (A ++ C) B U W) =
    A ++ C ++ B ++ U.flatten ++ cardsOf W := by
  have h (p : List Card) : (slot p).flatten = p := by cases p <;> simp [slot]
  simp only [cardsOf, transferState, flatten_append, h, append_assoc]

-- The size bound needs only the shape of the table and the bounds inherited from its source.
private def StepBound (i : FreeCellInstance) (d b : ℕ) : Prop :=
  ∀ (ns : List MNode) (k : ℕ) (A B C : List Card) (U : List (List Card)) (W : State),
    BoundedTable i.1 ns → k < ns.length → ns.length ≤ d →
    Workshop i.1 (4 * i.1) (gc i) (transferState (A ++ C) B U W) →
    (bitEncode (mapStep forgetCard (1, ns, k, A, B, U))).length ≤ b

private theorem step_bound (D : Polynomial ℕ) : ∃ M : Polynomial ℕ, ∀ i : FreeCellInstance,
    WellFormed i → StepBound i (D.eval i.1) (M.eval (bitEncode i).length) := by
  obtain ⟨M, hm⟩ := len_forget_step_poly D
  refine ⟨M, ?_⟩
  intro i hw ns k A B C U W hns hk hd hs
  have hsize := hs.size
  have hv := hs.valid
  have hu := hs.width
  rw [transfer_cards] at hsize hv
  simp only [length_append] at hsize
  simp only [transferState, length_append] at hu
  refine hm i (1, ns, k, A, B, U) hw rfl hk hd ?_ ?_ ?_ ?_ ?_ (fun r hr => (hns.2 r hr).2)
  · intro z hz
    simp only [stepCards, stNodes, stP, stQ, stU, mem_append, mem_flatMap] at hz
    rcases hz with (((⟨r, hr, hz⟩ | hz) | hz) | hz)
    · exact (hns.2 r hr).1 z hz
    all_goals exact hv z (by simp only [mem_append]; tauto)
  all_goals simp only [stP, stQ, stU]; omega

private theorem certified_step (hsize : StepBound i d b)
    (hwhole : Workshop i.1 (4 * i.1) (gc i) (transferState (A ++ C) B U W))
    (hx : Equiv s (transferState (A ++ C) B U W)) (hw : U.length + 2 + e ≤ i.2.1)
    (hA : supB A (C.headD (0, 0)) = true) (hB : supB B (C.headD (0, 0)) = true)
    (hcert : Certified i.1 e (gc i) C W d) :
    MacroRel i b s (transferState A (B ++ C) U W) := by
  obtain ⟨ns, k, -, hns, hd, hk, hroot⟩ := hcert [] (by simp [BoundedTable, nodesB])
  rw [length_nil, Nat.zero_add] at hd
  let r : MStep := (1, ns, k, A, B, U)
  refine .inr ⟨r, one_ne_zero, ?_, hsize ns k A B C U W hns hk hd hwhole⟩
  have ho : (stRec r).1 = (C, W, e, gc i) := hroot
  simp only [transferB, Bool.and_eq_true, decide_eq_true_eq, permB_iff, ndChunk, ndScratch,
    ndWidth, ndCells, ho]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hns.1, hk⟩, hA⟩, hB⟩, hw⟩, min_le_left _ _⟩, hx.1⟩, hx.2⟩,
    .refl _⟩, .refl _⟩

private theorem after_macro (hs : ReachEq i s) (h : MacroRel i b s t) : ReachEq i t := by
  obtain ⟨u, hu, hsu⟩ := macroRel_rev h
  have hreach : ReachEq i u := by
    clear hu
    induction hsu with
    | refl => exact hs
    | tail _ hm ih => exact reachEq_rev_step ih hm
  obtain ⟨v, hv, he⟩ := hreach
  exact ⟨v, hv, he.trans hu.symm⟩

-- Certificate construction only uses the station stock. The other slots need not be
-- touched, even if they are currently empty.
private def GapBound (n d : ℕ) : Prop :=
  ∀ {e c : ℕ} {K : Stock} {l : Bool} {u v : ℕ} {C : List Card} {W : State},
    Gap c e K l u v → (∀ z, K.count z ≤ 2) → (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) →
    u < v → Chunk l u v C → RecordInput n e c C W →
    Bank K (e - 1) (profile W).cols (profile W).stock → Certified n e c C W d

private theorem exchange_once (hw : WellFormed i) (hgap : GapBound i.1 d)
    (hsize : StepBound i d b) (h : Exchange i P Q) (hs : ReachEq i s)
    (he : profile s = P.real i) :
    ∃ t, ReachEq i t ∧ BankRep i Q (profile t) ∧ MacroRel i b s t := by
  obtain ⟨hP, _, T, a, f, hcols, hk, hcols', hl, hu, hb, hg⟩ := h
  obtain ⟨R, H, hr, hh, hreal⟩ := good_bank hP
  have hs₀ := whole_workshop hw hs
  have eq : profile s = (Profile.mk (a ::ₘ f ::ₘ (T + R)) H).live := by
    rw [he, hreal, hcols, Multiset.cons_add, Multiset.cons_add]
  have rep : ColsRep (a ::ₘ f ::ₘ (T + R)) s.1 := ⟨hs₀.piles, congrArg Profile.cols eq⟩
  obtain ⟨p, V, hp, hv, ep⟩ := rep.pop
  obtain ⟨q, Z, hq, hz, eq'⟩ := hv.pop
  obtain ⟨U, Y, hU, hY, ez⟩ := hz.separate
  obtain ⟨A, C, rfl, hc, ha, hq'⟩ := exchange_chunk hp hq hl hu hb
  let W : State := (Y, s.2)
  have es : Equiv s (transferState (A ++ C) q U W) := by
    refine ⟨?_, .refl _⟩
    simpa only [transferState, W, append_assoc] using
      ep.trans ((eq'.trans (ez.append_left _)).append_left _)
  have hfull : Workshop i.1 (4 * i.1) (gc i) (transferState (A ++ C) q U W) := by
    obtain ⟨t, ht, et⟩ := hs
    exact whole_workshop hw ⟨t, ht, et.trans es⟩
  have hbound : (P.spare i) ≤ 4 * i.1 :=
    (Nat.sub_le _ _).trans (min_le_right _ _)
  have hroom : U.length + 2 + P.spare i ≤ i.2.1 := by
    have h₁ := hU.length_le
    have h₂ := hP.1.1
    have h₃ : gw i ≤ i.2.1 := min_le_left _ _
    simp only [Profile.spare, hcols, Multiset.card_cons] at h₂ ⊢
    omega
  have hwY : W.1.length ≤ P.spare i :=
    (hY.length_le.trans hr.card_le).trans (Nat.sub_le _ _)
  have hW : Workshop i.1 (P.spare i) (gc i) W :=
    hs₀.sub (U := slot (A ++ C) ++ slot q ++ U) hwY es
  have hin : RecordInput i.1 (P.spare i) (gc i) C W := by
    have hlen := hfull.size
    have hval := hfull.valid
    rw [transfer_cards] at hlen hval
    simp only [length_append] at hlen
    refine ⟨hbound, min_le_right _ _, hc.ne hu, hc.chain, by omega, ?_, hW⟩
    exact fun z hm => hval z (by simp only [mem_append]; tauto)
  have hbank : Bank P.stock (P.spare i - 1) (profile W).cols (profile W).stock := by
    have h₁ : (profile W).cols = R := hY.2.trans hr.live
    have h₂ : (profile W).stock = H := congrArg Profile.stock eq
    rwa [h₁, h₂]
  have htwo (z : Point) : P.stock.count z ≤ 2 :=
    (Multiset.count_le_of_le z (Multiset.le_add_left _ _)).trans (hP.1.2.2.2 z)
  have hcert := hgap hg htwo hP.1.2.2.1 hu hc hin hbank
  have hA : supB A (C.headD (0, 0)) = true := ha.support hc hu
  have hB : supB q (C.headD (0, 0)) = true := hq.support (by rwa [← hl]) hu
  have hstep := certified_step hsize hfull es hroom hA hB hcert
  refine ⟨_, after_macro hs hstep, ⟨R, H, ?_, hh, ?_⟩, hstep⟩
  · have heq : Q.spare i = P.spare i := by
      simp only [Profile.spare, hcols, hcols', Multiset.card_cons]
    rwa [← hk, heq]
  · have ht : ColsRep (T + R) (U ++ Y) :=
      ⟨fun p h => hz.1 p (ez.mem_iff.2 h), (Multiset.coe_eq_coe.2 (ez.symm.map _)).trans hz.2⟩
    have hnew := ((ht.cons hq').cons ha).2
    rw [hcols', Multiset.cons_add, Multiset.cons_add]
    refine Profile.ext ?_ ?_
    · simpa only [transferState, profile, Profile.live, W, append_assoc] using hnew
    · have hstock := congrArg Profile.stock eq
      exact hstock

theorem exchange_sim : PolySim (OnReal Exchange) := by
  obtain ⟨D, hD⟩ := gap_certificate
  obtain ⟨M, hM⟩ := step_bound D
  obtain ⟨L, H, hbank⟩ := bank_sim
  refine ⟨1 + L, M + H, ?_⟩
  rintro i hw _ _ ⟨P, Q, h, rfl, rfl⟩
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  intro s hs he
  obtain ⟨t, ht, hrep, hm⟩ := exchange_once hw hD (hM i hw) h hs he
  have hsim : Sim i (H.eval (bitEncode i).length) (L.eval i.1) (profile t) (Q.real i) :=
    hbank i hw _ _ ⟨Q, h.2.1, hrep, good_bank h.2.1⟩
  obtain ⟨u, hu, eu, pu⟩ := (hsim.mono (Nat.le_add_left _ (M.eval (bitEncode i).length))
    le_rfl) t ht rfl
  refine ⟨u, hu, eu, (RWithin.single ?_).trans macroRel_equiv pu⟩
  rcases hm with hm | ⟨r, hr, hv, hb⟩
  · exact .inl hm
  · exact .inr ⟨r, hr, hv, hb.trans (Nat.le_add_right _ _)⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
