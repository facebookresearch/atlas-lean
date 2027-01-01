/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellExchange
public import CSLibExt.Complexity.NPComplete.FreeCellChunk

/-!
# Certifying transfers across a gap

Use the spare positions as a workshop, changing the bank by actual reversible moves before
using a station. A split adds the certificates for the two shorter intervals. The cost bound
is linear in the transferred length at a fixed depth, although executing a split may require
two physical transfers of its upper chunk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

variable {n e c d u v b : ℕ} {l m : Bool} {K H : Stock} {R : Multiset GSlot}
  {W : State} {C : List Card}

private def StockBounds (n : ℕ) (K : Stock) : Prop :=
  (∀ z, K.count z ≤ 2) ∧ ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n

-- With one spare position, a positive activation uses that position directly.
private def BankBound (n c d : ℕ) : Prop :=
  ∀ (e : ℕ) (K : Stock) (R R' : Multiset GSlot) (H H' : Stock), e ≤ 4 * n →
    StockBounds n K → Bank K (e - 1) R H → Bank K (if e = 1 then 1 else e - 1) R' H' →
    H.card ≤ c → H'.card ≤ c →
    ∃ ps : List Profile, ps.head? = some ⟨R, H⟩ ∧ ps.getLast? = some ⟨R', H'⟩ ∧
      ps.IsChain (PhysStep (n, e, c, [])) ∧ ps.length ≤ d

private theorem StockBounds.draw (hk : StockBounds n K) (l : Bool) (b : ℕ) :
    StockBounds n (activate K l b) := by
  have h := activate_le K l b
  exact ⟨fun z => (Multiset.count_le_of_le z h).trans (hk.1 z),
    fun z hz => hk.2 z (Multiset.mem_of_le h hz)⟩

private theorem bank_exists (he : e ≤ 4 * n) (hc : c ≤ 4 * n) (hk : StockBounds n K)
    (h : Valid c e K) : ∃ R H, Bank K (e - 1) R H ∧ H.card ≤ c := by
  have hg : (Profile.mk 0 K).Good (n, e, c, []) := by
    refine ⟨⟨by simp, by simp, hk.2, ?_⟩, ?_, ?_⟩
    · simpa [Profile.inventory] using hk.1
    · simp [Profile.settled]
    · simpa [gc, Profile.spare, gw, min_eq_left he, min_eq_left hc] using h
  obtain ⟨R, H, hb, hr, -⟩ := good_bank hg
  exact ⟨R, H, by simpa [Profile.spare, gw, min_eq_left he] using hb,
    by simpa [gc, min_eq_left hc] using hr⟩

private theorem rebank (hb : BankBound n c d) (hk : StockBounds n K)
    (hw : RecordInput n e c C W) (hi : Bank K (e - 1) (profile W).cols (profile W).stock)
    (ho : Bank K (if e = 1 then 1 else e - 1) R H) (hh : H.card ≤ c) :
    ∃ V, RecordInput n e c C V ∧ profile V = ⟨R, H⟩ ∧
      ∀ f, Certified n e c C V f → Certified n e c C W (f + d) := by
  have hc : (profile W).stock.card ≤ c := by simpa [profile] using hw.scratch.cells
  obtain ⟨ps, h₁, h₂, h₃, h₄⟩ := hb _ _ _ _ _ _ hw.width hk hi ho hc hh
  have he : profile W = (Profile.mk (profile W).cols (profile W).stock).live :=
    (live_profile hw.scratch.piles).symm
  obtain ⟨V, hv, he', hv'⟩ := certify_after_phys h₁ h₂ h₃ hw he
  have hout : (Profile.mk R H).live = ⟨R, H⟩ := Profile.ext ho.live rfl
  exact ⟨V, hv, he'.trans hout, fun f h => (hv' f h).mono (Nat.add_le_add_left h₄ f)⟩

private theorem bank_station (ha : Auxiliary K l b) (h : Bank (activate K l b) (e - 1) R H) :
    Bank K (if e + 1 = 1 then 1 else (e + 1) - 1)
      (if drawStart K l b = b then R else GSlot.free l b (drawStart K l b) ::ₘ R) H := by
  by_cases heq : drawStart K l b = b
  · rw [ite_eq_left heq]
    have hK : activate K l b = K := by simp [activate, heq, band]
    rw [hK] at h
    exact h.mono (by split <;> omega)
  · rw [ite_eq_right heq]
    have hp := lt_of_le_of_ne (drawStart_le K l b) heq
    exact (Bank.cons (ha.resolve_right heq) hp h).mono (by split <;> omega)

private theorem station_index (hw : Workshop n (e + 1) c W) (p : ℕ)
    (hr : R.card ≤ e)
    (he : profile W = ⟨if p = b then R else GSlot.free l b p ::ₘ R, H⟩) :
    ∃ j, j ≤ W.1.length ∧ SlotRep (.free l b p) (asideP W j) ∧
      profile (asideW W j) = ⟨R, H⟩ ∧ Workshop n e c (asideW W j) := by
  have finish (j : ℕ) (hq : profile (asideW W j) = ⟨R, H⟩) : Workshop n e c (asideW W j) := by
    have ht := congrArg (fun Z => Z.cols.card) hq
    simp only [profile, Multiset.coe_card, length_map] at ht
    exact hw.sub (ht.trans_le hr) (aside_spec hw.piles j)
  by_cases h : p = b
  · rw [ite_eq_left h] at he
    let j := W.1.length
    have hs : SlotRep (.free l b p) (asideP W j) :=
      .inl ⟨by simp [asideP, j], rfl, h⟩
    have hq : profile (asideW W j) = ⟨R, H⟩ := by simpa [asideW, j] using he
    exact ⟨j, le_rfl, hs, hq, finish j hq⟩
  · rw [ite_eq_right h] at he
    have hm : GSlot.free l b p ∈ W.1.map pileSlot := by
      rw [← Multiset.mem_coe]
      change GSlot.free l b p ∈ (profile W).cols
      rw [he]; exact Multiset.mem_cons_self _ _
    obtain ⟨s, hs, es⟩ := mem_map.1 hm
    obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hs
    have ha : asideP W j = s := by rw [asideP, ite_eq_left hj, getD_eq_getElem _ _ hj, hjs]
    have hn := hw.piles s hs
    have hrep : SlotRep (.free l b p) (asideP W j) := by rw [ha]; exact .inr ⟨hn, es⟩
    have h₁ := (profile_equiv (aside_spec hw.piles j)).symm.trans he
    have h₂ := congrArg Profile.cols h₁
    simp only [profile, ha, slot, hn, ↓reduceIte, singleton_append, map_cons,
      ← Multiset.cons_coe, es, Multiset.cons_inj_right] at h₂
    have h₃ := congrArg Profile.stock h₁
    have hq : profile (asideW W j) = ⟨R, H⟩ := Profile.ext h₂ h₃
    exact ⟨j, hj.le, hrep, hq, finish j hq⟩

private theorem prepare_station (hb : BankBound n c d) (hk : StockBounds n K)
    (hw : RecordInput n (e + 1) c C W)
    (hi : Bank K ((e + 1) - 1) (profile W).cols (profile W).stock)
    (ha : Auxiliary K l b) (hp : Valid c e (activate K l b)) :
    ∃ V j, RecordInput n (e + 1) c C V ∧ j ≤ V.1.length ∧
      SlotRep (.free l b (drawStart K l b)) (asideP V j) ∧
      Workshop n e c (asideW V j) ∧
      Bank (activate K l b) (e - 1) (profile (asideW V j)).cols (profile (asideW V j)).stock ∧
      ∀ f, Certified n (e + 1) c C V f → Certified n (e + 1) c C W (f + d) := by
  obtain ⟨R, H, hr, hh⟩ := bank_exists ((Nat.le_succ _).trans hw.width) hw.cells (hk.draw l b) hp
  obtain ⟨V, hv, he, ret⟩ := rebank hb hk hw hi (bank_station ha hr) hh
  obtain ⟨j, hj, hl, hv', hW⟩ := station_index hv.scratch (drawStart K l b)
    (hr.card_le.trans (Nat.sub_le _ _)) he
  exact ⟨V, j, hv, hj, hl, hW, by rw [hv']; exact hr, ret⟩

private theorem add_level (e w d : ℕ) (hw : 0 < w) :
    e * w * (d + 1) + 1 + d ≤ (e + 1) * w * (d + 1) := by
  rw [Nat.succ_mul, Nat.add_mul]
  have h := Nat.mul_le_mul_right (d + 1) hw
  rw [Nat.one_mul] at h
  omega

private theorem certify_gap (hb : BankBound n c d) (hg : Gap c e K l u v)
    (hk : StockBounds n K) (hu : u < v) (hC : Chunk l u v C)
    (hw : RecordInput n e c C W) (hi : Bank K (e - 1) (profile W).cols (profile W).stock) :
    Certified n e c C W ((e + 1) * (v - u) * (d + 1)) := by
  induction hg generalizing C W with
  | same => omega
  | @cells e K l u v h =>
    obtain ⟨V, hv, he, ret⟩ := rebank hb hk hw hi (.nil _ _) (by omega)
    have hf : V.2.length = K.card := by
      simpa only [profile, Multiset.coe_card, length_map] using
        congrArg (fun Z => Z.stock.card) he
    have hlen := hC.len
    refine (ret _ (.cells hv (by omega))).mono ?_
    refine le_trans ?_ (add_level e (v - u) d (by omega))
    omega
  | @use e K l u v m b ha hp _ ih =>
    obtain ⟨V, j, hv, hj, _, hw', hbank, ret⟩ := prepare_station hb hk hw hi ha hp
    have hc' := hv.child hw' (Sublist.refl C) hC hu
    have child := ih (hk.draw m b) hu hC hc' hbank
    exact (ret _ (.aside hv hj hw'.width child)).mono (add_level _ _ _ (by omega))
  | @split e K l u v b ha hp h₁ h₂ _ _ ih jh =>
    obtain ⟨V, j, hv, hj, hs, hw', hbank, ret⟩ := prepare_station hb hk hw hi ha hp
    obtain ⟨D, E, rfl, hd, he⟩ := hC.split h₁ h₂
    have high := ih (hk.draw l b) h₁ he (hv.child hw' (sublist_append_right _ _) he h₁) hbank
    have low := jh (hk.draw l b) h₂ hd (hv.child hw' (sublist_append_left _ _) hd h₂) hbank
    refine (ret _ (.split hv hj hw'.width (hd.ne h₂) (he.ne h₁)
      (hs.support he h₁) low high)).mono ?_
    rw [← Nat.add_mul, ← Nat.mul_add,
      show v - drawStart K l b + (drawStart K l b - u) = v - u by omega]
    exact add_level _ _ _ (by omega)

theorem gap_certificate : ∃ D : Polynomial ℕ, ∀ {n e c : ℕ} {K : Stock} {l : Bool} {u v : ℕ}
    {C : List Card} {W : State}, Gap c e K l u v → (∀ z, K.count z ≤ 2) →
    (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) → u < v → Chunk l u v C → RecordInput n e c C W →
    Bank K (e - 1) (profile W).cols (profile W).stock → Certified n e c C W (D.eval n) := by
  obtain ⟨P, hP⟩ := bank_moves
  refine ⟨(4 * Polynomial.X + 1) * (4 * Polynomial.X) * (P + 1), ?_⟩
  intro n e c K l u v C W hg htwo hrange hu hC hw hi
  have hb : BankBound n c (P.eval n) := fun e K R R' H H' he hk =>
    hP n e c K R R' H H' he hw.cells hk.1 hk.2
  refine (certify_gap hb hg ⟨htwo, hrange⟩ hu hC hw hi).mono ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hw.width)
    (hC.len.symm.trans_le hw.size))

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
