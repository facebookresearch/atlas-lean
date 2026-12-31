/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellSimulation
public import CSLibExt.Complexity.NPComplete.FreeCellStock
import CSLibExt.Complexity.NPComplete.FreeCellProfileBridge
import CSLibExt.Complexity.NPComplete.FreeCellTrim

/-!
# Realizing profiles by banking whole layers

For a good profile, bank enough whole layers in unreserved slots to leave only as many cards as
fit in cells. If there was a spare slot, the chosen bank leaves at least one spare.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

inductive Bank : Stock → ℕ → Multiset GSlot → Stock → Prop
  | nil (K : Stock) (q : ℕ) : Bank K q 0 K
  | cons {K H : Stock} {q b : ℕ} {l : Bool} {R : Multiset GSlot} (hw : Whole K l b)
      (hp : drawStart K l b < b) (h : Bank (activate K l b) q R H) :
      Bank K (q + 1) (GSlot.free l b (drawStart K l b) ::ₘ R) H

theorem Bank.mono {K H : Stock} {q q' : ℕ} {R : Multiset GSlot} (h : Bank K q R H)
    (hq : q ≤ q') : Bank K q' R H := by
  induction h generalizing q' with
  | nil K q => exact .nil K q'
  | cons hw hp _ ih =>
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact .cons hw hp (ih (by omega))

theorem Bank.card_le {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H) :
    R.card ≤ q := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp only [Multiset.card_cons]; omega

theorem Bank.live {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H) :
    R.filter (fun a => ¬a.empty) = R := by
  induction h with
  | nil => simp
  | cons hw hp _ ih =>
    rw [Multiset.filter_cons_of_pos _ (by simp only [GSlot.empty, GSlot.free]; omega), ih]

theorem Bank.cards {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H) :
    R.bind GSlot.cards + H = K := by
  induction h with
  | nil => simp
  | @cons K H q b l R hw hp _ ih =>
    rw [Multiset.cons_bind, add_assoc, ih]
    exact add_tsub_cancel_of_le (band_drawStart_le K l b)

/-! ### Taking a whole block of the stock first, or adding it -/

private theorem draw_of_other_block {K : Stock} {l m : Bool} {b d : ℕ} (hb : Whole K l b)
    (hd : Whole K m d)
    (hne : GSlot.free l b (drawStart K l b) ≠ GSlot.free m d (drawStart K m d)) :
    drawStart (activate K m d) l b = drawStart K l b := by
  apply draw_outside
  by_cases h : l = m
  · subst m
    rcases lt_trichotomy b d with h | h | h
    · exact .inr (.inl (by_contra fun hn => hb (draw_mem (not_le.1 hn).le h)))
    · exact absurd (by rw [h]) hne
    · exact .inr (.inr (by_contra fun hn => hd (draw_mem (not_le.1 hn).le h)))
  · exact .inl h

/- A bank that does not draw a whole block of the stock leaves it in the stock, and drawing it
first gives a bank with one more draw. -/
private theorem Bank.insert {K H : Stock} {q : ℕ} {R : Multiset GSlot} {l : Bool} {b : ℕ}
    (h : Bank K q R H) (hw : Whole K l b) (hp : drawStart K l b < b)
    (hm : GSlot.free l b (drawStart K l b) ∉ R) :
    band l (drawStart K l b) b ≤ H ∧
      Bank K (q + 1) (GSlot.free l b (drawStart K l b) ::ₘ R) (H - band l (drawStart K l b) b) := by
  induction h with
  | nil K q => exact ⟨band_drawStart_le .., .cons hw hp (.nil _ _)⟩
  | @cons K H q d m R hd hpd _ ih =>
    rw [Multiset.mem_cons, not_or] at hm
    have he := draw_of_other_block hw hd hm.1
    have hw' : Whole (activate K m d) l b := fun h => hw (Multiset.mem_of_le (activate_le ..) h)
    obtain ⟨hs, ht⟩ := ih hw' (he.le.trans_lt hp) (by rw [he]; exact hm.2)
    rw [he] at hs ht
    exact ⟨hs, by rw [Multiset.cons_swap]; exact .cons hd hpd ht⟩

/- A bank that draws a whole block of the stock can draw it first. -/
private theorem Bank.extract {K H : Stock} {q : ℕ} {R : Multiset GSlot} {l : Bool} {b : ℕ}
    (h : Bank K q R H) (hw : Whole K l b) (hp : drawStart K l b < b)
    (hm : GSlot.free l b (drawStart K l b) ∈ R) :
    Bank (activate K l b) (q - 1) (R.erase (GSlot.free l b (drawStart K l b))) H := by
  induction h with
  | nil => simp at hm
  | @cons K H q d m R hd hpd hb ih =>
    by_cases h : GSlot.free l b (drawStart K l b) = GSlot.free m d (drawStart K m d)
    · have hl : l = m := congrArg GSlot.l h
      have he : b = d := congrArg GSlot.b h
      subst m; subst d
      rwa [Multiset.erase_cons_head, Nat.add_sub_cancel]
    have ht := (Multiset.mem_cons.1 hm).resolve_left h
    have hn : R ≠ 0 := by intro hz; simp [hz] at ht
    have hq := (Multiset.card_pos.2 hn).trans_le hb.card_le
    have he := draw_of_other_block hw hd h
    have he' := draw_of_other_block hd hw (Ne.symm h)
    have hw' : Whole (activate K m d) l b := fun hz => hw (Multiset.mem_of_le (activate_le ..) hz)
    have hd' : Whole (activate K l b) m d := fun hz => hd (Multiset.mem_of_le (activate_le ..) hz)
    have hr := ih hw' (he.le.trans_lt hp) (by rwa [he])
    rw [activate_comm, he] at hr
    have hs := Bank.cons hd' (he'.le.trans_lt hpd) hr
    rw [he', Nat.sub_add_cancel hq] at hs
    rwa [Multiset.erase_cons_tail _ (Ne.symm h), Nat.add_sub_cancel]

private theorem drawStart_le_of_mem {K : Stock} {l : Bool} {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → (∀ z, a ≤ z → z < b → (l, z) ∈ K) → drawStart K l b ≤ a
  | 0, h, _ => by simp [drawStart]
  | b + 1, h, hin => by
    rcases Nat.lt_or_ge b a with hb | hb
    · have : a = b + 1 := by omega
      subst this; exact drawStart_le _ _ _
    · simp only [drawStart, hin b hb (by omega), ↓reduceIte]
      exact drawStart_le_of_mem hb fun z h1 h2 => hin z h1 (by omega)

/- **Packing.** For a stock of multiplicity at most two, any list of intervals jointly contained
in the stock can be replaced by at most as many whole draws covering at least as many cards. -/
private theorem bank_of_bands {K : Stock} (htwo : ∀ z, K.count z ≤ 2) {I : List (Bool × ℕ × ℕ)}
    (hI : bands I ≤ K) : ∃ R H, Bank K I.length R H ∧ (bands I).card + H.card ≤ K.card := by
  suffices ∀ n (K : Stock) (I : List (Bool × ℕ × ℕ)), I.length = n → (∀ z, K.count z ≤ 2) →
      bands I ≤ K → ∃ R H, Bank K I.length R H ∧ (bands I).card + H.card ≤ K.card from
    this _ K I rfl htwo hI
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K I hn htwo hI
  by_cases hne : ∃ u ∈ I, u.2.1 < u.2.2
  swap
  · have h0 : bands I = 0 := by
      ext ⟨l, z⟩
      rw [count_bands, Multiset.count_zero, countP_eq_zero]
      intro u hu hc
      simp only [decide_eq_true_eq] at hc
      exact hne ⟨u, hu, by omega⟩
    exact ⟨0, K, .nil K _, by simp [h0]⟩
  obtain ⟨⟨l, a0, d0⟩, h0, had⟩ := hne
  simp only at had
  have hex : ∃ t, d0 ≤ t ∧ (l, t) ∉ K := by
    refine ⟨max d0 ((K.map Prod.snd).sup + 1), le_max_left _ _, fun hm => ?_⟩
    have := Multiset.le_sup (Multiset.mem_map_of_mem Prod.snd hm)
    have := le_max_right d0 ((K.map Prod.snd).sup + 1)
    simp only at *
    omega
  classical
  obtain ⟨t, ⟨hdt, hwt⟩, htmin⟩ : ∃ t, (d0 ≤ t ∧ (l, t) ∉ K) ∧
      ∀ t' < t, ¬ (d0 ≤ t' ∧ (l, t') ∉ K) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t' h => Nat.find_min hex h⟩
  have hblock : ∀ z, a0 ≤ z → z < t → (l, z) ∈ K := by
    intro z h1 h2
    rcases Nat.lt_or_ge z d0 with h | h
    · exact mem_of_bands hI h0 h1 h
    · by_contra hz
      exact htmin z h2 ⟨h, hz⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = drawStart K l t := ⟨_, rfl⟩
  have hsa : s ≤ a0 := hsdef ▸ drawStart_le_of_mem (by omega) hblock
  have hst : s < t := by omega
  -- the intervals meeting the block lie in it
  let meets : Bool × ℕ × ℕ → Bool := fun u => u.1 = l ∧ u.2.1 < u.2.2 ∧ u.2.1 < t ∧ s < u.2.2
  have hin : ∀ u ∈ I, meets u → u.1 = l ∧ s ≤ u.2.1 ∧ u.2.2 ≤ t := by
    intro u hu hm
    simp only [meets, decide_eq_true_eq] at hm
    obtain ⟨hl, hlt, hat, hsd⟩ := hm
    refine ⟨hl, ?_, ?_⟩
    · by_contra has
      have hpos : 0 < s := by omega
      have hm := mem_of_bands hI hu (z := s - 1) (by omega) (by omega)
      rw [hl, hsdef] at hm
      exact drawStart_not_mem (K := K) (l := l) (b := t) (hsdef ▸ hpos) hm
    · by_contra hdt'
      have hm := mem_of_bands hI hu (z := t) (by omega) (by omega)
      rw [hl] at hm
      exact hwt hm
  set IB := I.filter meets with hIB
  set IR := I.filter (fun u => !meets u) with hIR
  have hlen : IB.length + IR.length = I.length := by
    rw [← length_append]; exact (filter_append_perm meets I).length_eq
  have hsplit : ∀ l' z, (bands I).count (l', z) =
      IB.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) +
        IR.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) := fun l' z => by
    rw [count_bands]; exact countP_eq_countP_filter_add _ _ _
  have hIR0 : ∀ z, s ≤ z → z < t → IR.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro z h1 h2
    rw [countP_eq_zero]
    intro u hu hc
    simp only [hIR, mem_filter, meets, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hu
    simp only [decide_eq_true_eq] at hc
    exact hu.2 ⟨hc.1, by omega, by omega, by omega⟩
  have hIB0 : ∀ l' z, ¬ (l' = l ∧ s ≤ z ∧ z < t) →
      IB.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro l' z hn
    rw [countP_eq_zero]
    intro u hu hc
    simp only [hIB, mem_filter] at hu
    obtain ⟨hl, h1, h2⟩ := hin u hu.1 hu.2
    simp only [decide_eq_true_eq] at hc
    exact hn ⟨hc.1.symm.trans hl, by omega, by omega⟩
  set J0 := IB.map fun u => (u.2.1, u.2.2) with hJ0
  set J := J0.mergeSort (fun a b => decide (a.1 ≤ b.1)) with hJ
  have hJperm : J ~ J0 := mergeSort_perm _ _
  have hJsorted : J.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := pairwise_mergeSort (le := fun a b : ℕ × ℕ => decide (a.1 ≤ b.1))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) J0
    exact this.imp fun h => by simpa using h
  have hcovJ : ∀ z, cover J z = IB.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) := by
    intro z
    rw [cover, hJperm.countP_eq, hJ0, countP_map]
    apply countP_congr
    intro u hu
    simp only [hIB, mem_filter] at hu
    have := (hin u hu.1 hu.2).1
    simp [this]
  have h2 : ∀ z, cover J z ≤ 2 := by
    intro z
    have := hsplit l z
    have hk := Multiset.le_iff_count.1 hI (l, z)
    have := htwo (l, z)
    rw [hcovJ]; omega
  have hmem0 : (l, a0, d0) ∈ IB := by
    simp only [hIB, mem_filter, meets, decide_eq_true_eq]
    exact ⟨h0, trivial, had, by omega, by omega⟩
  have hJlen : J.length = IB.length := by rw [hJperm.length_eq, hJ0, length_map]
  have hJne : J ≠ [] := by
    intro h; rw [h] at hJlen; exact (ne_nil_of_mem hmem0) (length_eq_zero_iff.1 hJlen.symm)
  obtain ⟨F, hFl, hF⟩ := exists_double_cover J hJne hJsorted h2
  set I' := F.map (fun y => (l, y.1, y.2)) ++ IR with hI'def
  have hcI' : ∀ l' z, (bands I').count (l', z) =
      (if l' = l then cover F z else 0) +
        IR.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) := by
    intro l' z
    rw [count_bands, hI'def, countP_append, countP_map]
    congr 1
    split_ifs with hl
    · subst hl
      apply countP_congr
      intro y _
      simp [Function.comp]
    · rw [countP_eq_zero]
      intro y _ hc
      simp only [Function.comp, decide_eq_true_eq] at hc
      exact hl hc.1.symm
  have hI' : bands I' ≤ activate K l t := by
    rw [Multiset.le_iff_count]
    rintro ⟨l', z⟩
    rw [hcI', activate, Multiset.count_sub, count_band, ← hsdef]
    have hk := Multiset.le_iff_count.1 hI (l', z)
    rw [hsplit] at hk
    by_cases hb : l' = l ∧ s ≤ z ∧ z < t
    · obtain ⟨hl, h1, h2'⟩ := hb
      subst hl
      rw [hIR0 z h1 h2', hF z, ite_eq_left (⟨rfl, h1, h2'⟩ : l' = l' ∧ s ≤ z ∧ z < t),
        ite_eq_left rfl]
      have := hcovJ z
      split_ifs <;> omega
    · rw [ite_eq_right hb]
      by_cases hl : l' = l
      · subst hl
        have h0' : cover J z = 0 := by rw [hcovJ]; exact hIB0 l' z hb
        rw [ite_eq_left rfl, hF z, h0']
        simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
        omega
      · rw [ite_eq_right hl, hIB0 l' z hb] at *
        omega
  have hcard : (bands I).card ≤ (bands I').card + (t - s) := by
    rw [← card_band l s t, ← Multiset.card_add]
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    rintro ⟨l', z⟩
    rw [Multiset.count_add, hcI', hsplit, count_band]
    by_cases hb : l' = l ∧ s ≤ z ∧ z < t
    · obtain ⟨hl, h1, h2'⟩ := hb
      subst hl
      rw [hIR0 z h1 h2', hF z, ite_eq_left (⟨rfl, h1, h2'⟩ : l' = l' ∧ s ≤ z ∧ z < t),
        ite_eq_left rfl, ← hcovJ]
      have := h2 z
      split_ifs <;> omega
    · rw [hIB0 l' z hb, ite_eq_right hb]
      by_cases hl : l' = l
      · subst hl
        have h0' : cover J z = 0 := by rw [hcovJ]; exact hIB0 l' z hb
        rw [ite_eq_left rfl, hF z, h0']
        simp
      · rw [ite_eq_right hl]
        omega
  have hlt : I'.length < n := by
    rw [hI'def, length_append, length_map]; omega
  obtain ⟨R', H', hb, hc⟩ := ih I'.length hlt (activate K l t) I' rfl
    (fun z => (Multiset.count_le_of_le _ (activate_le K l t)).trans (htwo z)) hI'
  have hds : drawStart K l t < t := by omega
  refine ⟨GSlot.free l t (drawStart K l t) ::ₘ R', H', (Bank.cons hwt hds hb).mono (by omega), ?_⟩
  have := card_activate K l t
  rw [← hsdef] at this
  omega

def Profile.Good (P : Profile) (i : FreeCellInstance) : Prop :=
  P.OK i ∧ P.settled ∧ Valid (gc i) (P.spare i) P.stock

def BankRep (i : FreeCellInstance) (P T : Profile) : Prop :=
  ∃ R H, Bank P.stock (P.spare i - 1) R H ∧ H.card ≤ gc i ∧
    T = (Profile.mk (P.cols + R) H).live

open Classical in
noncomputable def Profile.real (P : Profile) (i : FreeCellInstance) : Profile :=
  if h : ∃ T, BankRep i P T then h.choose else P.live

theorem good_bank {i : FreeCellInstance} {P : Profile} (h : P.Good i) :
    BankRep i P (P.real i) := by
  have hex : ∃ T, BankRep i P T := by
    obtain ⟨hok, -, I, hl, hI, hc⟩ := h
    have htwo : ∀ z, P.stock.count z ≤ 2 := fun z =>
      (Multiset.count_le_of_le z (Multiset.le_add_left _ _)).trans (hok.2.2.2 z)
    obtain ⟨R, H, hb, hcard⟩ := bank_of_bands htwo hI
    exact ⟨_, R, H, hb.mono hl, by omega, rfl⟩
  unfold Profile.real
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ### Banks seen slot by slot -/

private theorem Bank.zero {K H : Stock} {R : Multiset GSlot} (h : Bank K 0 R H) :
    R = 0 ∧ H = K := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩

private theorem Bank.tight {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H) :
    Bank K R.card R H := by
  induction h with
  | nil K q => exact .nil K 0
  | cons hw hp _ ih => simpa only [Multiset.card_cons] using Bank.cons hw hp ih

private theorem Bank.slots {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H) :
    ∀ a ∈ R, a.base = [] ∧ a.u < a.b ∧ ∀ r, a.u ≤ r → r < a.b → (a.l, r) ∈ K := by
  induction h with
  | nil => simp
  | @cons K H q b l R hw hp _ ih =>
    intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨rfl, hp, fun r h1 h2 => draw_mem h1 h2⟩
    · obtain ⟨h1, h2, h3⟩ := ih a ha
      exact ⟨h1, h2, fun r hr1 hr2 => Multiset.mem_of_le (activate_le K l b) (h3 r hr1 hr2)⟩

private theorem Bank.empty_of {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H)
    (hK : K = 0) : R = 0 := by
  cases h with
  | nil => rfl
  | cons hw hp _ =>
    subst hK
    exact absurd (draw_mem le_rfl hp) (Multiset.notMem_zero _)

private theorem erase_cons_mem {α : Type} [DecidableEq α] {y z : α} {M : Multiset α}
    (h : z ∈ M) : (y ::ₘ M).erase z = y ::ₘ M.erase z := by
  by_cases hyz : y = z
  · subst hyz; rw [Multiset.erase_cons_head, Multiset.cons_erase h]
  · exact Multiset.erase_cons_tail _ hyz

private theorem Bank.leaf {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H)
    (hR : R ≠ 0) : ∃ a ∈ R, Bank K q (R.erase a) (H + a.cards) := by
  induction h with
  | nil => exact absurd rfl hR
  | @cons K H q b l R hw hp h ih =>
    by_cases h0 : R = 0
    · subst h0
      have hH : H = activate K l b := by
        simpa using h.cards
      refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      rw [Multiset.erase_cons_head, hH]
      have : activate K l b + (GSlot.free l b (drawStart K l b)).cards = K := by
        simp only [activate, GSlot.cards, GSlot.free]
        exact tsub_add_cancel_of_le (band_drawStart_le K l b)
      rw [this]
      exact .nil K (q + 1)
    · obtain ⟨a, ha, hb⟩ := ih h0
      refine ⟨a, Multiset.mem_cons_of_mem ha, ?_⟩
      rw [erase_cons_mem ha]
      exact .cons hw hp hb

/- A longest whole block of a nonempty stock bounds every run of the stock. -/
private theorem longest_block {n : ℕ} {K : Stock} (hK : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n)
    (hne : K ≠ 0) : ∃ l b, Whole K l b ∧ drawStart K l b < b ∧ b ≤ n + 1 ∧
      ∀ l' u' b', u' < b' → (∀ r, u' ≤ r → r < b' → (l', r) ∈ K) →
        b' - u' ≤ b - drawStart K l b := by
  classical
  let S := ((Finset.univ : Finset Bool) ×ˢ Finset.range (n + 2)).filter
    fun p => (p.1, p.2) ∉ K ∧ drawStart K p.1 p.2 < p.2
  -- every run lies in a member of `S` at least as long
  have hrun : ∀ l' u' b', u' < b' → (∀ r, u' ≤ r → r < b' → (l', r) ∈ K) →
      ∃ p ∈ S, b' - u' ≤ p.2 - drawStart K p.1 p.2 := by
    intro l' u' b' hub hin
    obtain ⟨r, hbr, hw, hd⟩ := draw_block_end K l' b'
    have hdu : drawStart K l' b' ≤ u' := draw_le_of_mem hin
    have hr1 : (l', r - 1) ∈ K := draw_mem (K := K) (l := l') (b := r) (by omega) (by omega)
    have hrn := (hK _ hr1).2
    refine ⟨(l', r), ?_, by simp only; omega⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      true_and]
    exact ⟨by simp only at hrn; omega, hw, by omega⟩
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨p₀, hp₀, -⟩ := hrun z.1 z.2 (z.2 + 1) (by omega) fun r h1 h2 => by
    rw [show r = z.2 by omega]; exact hz
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => p.2 - drawStart K p.1 p.2) ⟨p₀, hp₀⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and] at hp
  refine ⟨p.1, p.2, hp.2.1, hp.2.2, by omega, fun l' u' b' hub hin => ?_⟩
  obtain ⟨q, hq, hle⟩ := hrun l' u' b' hub hin
  exact hle.trans (hmax q hq)

/-! ### Walks of physical steps between banks -/

/- `k` physical steps lead from `X` to `Y` through states of inventory `K`. -/
private inductive Walk (i : FreeCellInstance) (K : Stock) : ℕ → Profile → Profile → Prop
  | refl {X : Profile} (hX : X.Physical i) (hK : X.inventory = K) : Walk i K 0 X X
  | step {k : ℕ} {X Y Z : Profile} (h : PhysStep i X Y) (hX : X.inventory = K)
      (w : Walk i K k Y Z) : Walk i K (k + 1) X Z

section Walks

variable {i : FreeCellInstance} {K : Stock}

private theorem Walk.start {k : ℕ} {X Y : Profile} (w : Walk i K k X Y) :
    X.Physical i ∧ X.inventory = K := by
  cases w with
  | refl hX hK => exact ⟨hX, hK⟩
  | step h hX _ => exact ⟨h.1, hX⟩

private theorem Walk.finish {k : ℕ} {X Y : Profile} (w : Walk i K k X Y) :
    Y.Physical i ∧ Y.inventory = K := by
  induction w with
  | refl hX hK => exact ⟨hX, hK⟩
  | step _ _ _ ih => exact ih

private theorem Walk.trans {k m : ℕ} {X Y Z : Profile} (w : Walk i K k X Y) (v : Walk i K m Y Z) :
    Walk i K (k + m) X Z := by
  induction w with
  | refl => simpa using v
  | step h hX _ ih => rw [Nat.add_right_comm]; exact .step h hX (ih v)

private theorem Walk.snoc {k : ℕ} {X Y Z : Profile} (w : Walk i K k X Y) (h : PhysStep i Y Z)
    (hZ : Z.inventory = K) : Walk i K (k + 1) X Z :=
  w.trans (.step h w.finish.2 (.refl h.2.1 hZ))

private theorem PhysStep.symm' {X Y : Profile} (h : PhysStep i X Y) : PhysStep i Y X :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem Walk.symm {k : ℕ} {X Y : Profile} (w : Walk i K k X Y) : Walk i K k Y X := by
  induction w with
  | refl hX hK => exact .refl hX hK
  | step h hX _ ih => exact ih.snoc h.symm' hX

private theorem Walk.list {k : ℕ} {X Y : Profile} (w : Walk i K k X Y) :
    ∃ l : List Profile, l.head? = some X ∧ l.getLast? = some Y ∧ l.IsChain (PhysStep i) ∧
      l.length = k + 1 := by
  induction w with
  | refl => exact ⟨[_], rfl, rfl, List.isChain_singleton _, rfl⟩
  | @step k X Y Z h _ _ ih =>
    obtain ⟨l, hh, hl, hc, hlen⟩ := ih
    rcases l with _ | ⟨a, l⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨X :: a :: l, rfl, ?_, List.isChain_cons_cons.2 ⟨h, hc⟩, by simp [hlen]⟩
      rw [List.getLast?_cons_cons]; exact hl

end Walks

private theorem gmove_add {X Y : Profile} (s : GSlot) : GMove X Y → GMove (X.add s) (Y.add s)
  | .cell T K a x he => by
    change GMove ⟨s ::ₘ a ::ₘ T, (a.l, x) ::ₘ K⟩ ⟨s ::ₘ a.atTip x ::ₘ T, K⟩
    rw [Multiset.cons_swap s a, Multiset.cons_swap s (a.atTip x)]
    exact .cell _ _ _ _ he
  | .reserve P l b => by
    change GMove (P.add s) ⟨s ::ₘ GSlot.free l b b ::ₘ P.cols, P.stock⟩
    rw [Multiset.cons_swap s]
    exact .reserve _ _ _
  | .exchange T K a d hl he hb => by
    change GMove ⟨s ::ₘ a ::ₘ d ::ₘ T, K⟩ ⟨s ::ₘ a.atTip d.u ::ₘ d.atTip a.u ::ₘ T, K⟩
    rw [Multiset.cons_swap s a, Multiset.cons_swap s d, Multiset.cons_swap s (a.atTip d.u),
      Multiset.cons_swap s (d.atTip a.u)]
    exact .exchange _ _ _ _ hl he hb

private theorem physical_add {n e c : ℕ} {X : Profile} {s : GSlot} {K : Stock}
    (hX : X.Physical (n, e, c, [])) (hK : X.inventory = K) (he : e + 1 ≤ 4 * n)
    (htwo : ∀ z, (s.cards + K).count z ≤ 2) (hs : 1 ≤ s.u ∧ s.u ≤ s.b ∧ s.b ≤ n + 1) :
    (X.add s).Physical (n, e + 1, c, []) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hX
  have hw : gw (n, e, c, []) = e := min_eq_left (show e ≤ 4 * n by omega)
  have hw' : gw (n, e + 1, c, []) = e + 1 := min_eq_left he
  have h1' : X.cols.card ≤ e := by rw [hw] at h1; exact h1
  refine ⟨⟨?_, ?_, h3, ?_⟩, h5⟩
  · change (s ::ₘ X.cols).card ≤ gw (n, e + 1, c, [])
    rw [hw', Multiset.card_cons]; omega
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hs
    · exact h2 a ha
  · intro z
    have : (X.add s).inventory = s.cards + K := by
      rw [← hK]; simp [Profile.inventory, Profile.add, Multiset.cons_bind, add_assoc]
    rw [this]; exact htwo z

private theorem Walk.lift {n e c : ℕ} {K : Stock} {s : GSlot} {k : ℕ} {X Y : Profile}
    (w : Walk (n, e, c, []) K k X Y) (he : e + 1 ≤ 4 * n)
    (htwo : ∀ z, (s.cards + K).count z ≤ 2) (hs : 1 ≤ s.u ∧ s.u ≤ s.b ∧ s.b ≤ n + 1) :
    Walk (n, e + 1, c, []) (s.cards + K) k (X.add s) (Y.add s) := by
  have hinv : ∀ {Z : Profile}, Z.inventory = K → (Z.add s).inventory = s.cards + K := by
    intro Z hZ
    rw [← hZ]; simp [Profile.inventory, Profile.add, Multiset.cons_bind, add_assoc]
  induction w with
  | refl hX hK => exact .refl (physical_add hX hK he htwo hs) (hinv hK)
  | step h hX w ih =>
    have hY := w.start
    exact .step ⟨physical_add h.1 hX he htwo hs, physical_add h.2.1 hY.2 he htwo hs,
      h.2.2.imp (gmove_add s) (gmove_add s)⟩ (hinv hX) ih

/-! ### Banking one run of the stock -/

private theorem phys_cfg {n e c : ℕ} {K : Stock} (he : e ≤ 4 * n) (hc : c ≤ 4 * n)
    (htwo : ∀ z, K.count z ≤ 2) (hK : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) {R : Multiset GSlot}
    {H : Stock} (hinv : R.bind GSlot.cards + H = K)
    (hR : ∀ a ∈ R, 1 ≤ a.u ∧ a.u ≤ a.b ∧ a.b ≤ n + 1) (hcard : R.card ≤ e) (hH : H.card ≤ c) :
    (Profile.mk R H).Physical (n, e, c, []) := by
  have hw : gw (n, e, c, []) = e := min_eq_left he
  have hg : gc (n, e, c, []) = c := min_eq_left hc
  refine ⟨⟨by simpa [hw] using hcard, hR, fun z hz => hK z ?_, ?_⟩, by simpa [hg] using hH⟩
  · rw [← hinv]; exact Multiset.mem_add.2 (.inr hz)
  · intro z
    simp only [Profile.inventory]
    rw [hinv]; exact htwo z

private theorem sub_band_succ {H : Stock} {l : Bool} {x b : ℕ} (h : band l x b ≤ H) (hx : x < b) :
    H - band l (x + 1) b = (l, x) ::ₘ (H - band l x b) := by
  have hcons : band l x b = (l, x) ::ₘ band l (x + 1) b := by
    unfold band
    rw [show b - x = (b - (x + 1)) + 1 by omega, List.range'_succ]
    simp
  have hmem : (l, x) ∉ band l (x + 1) b := fun hm => by have := mem_band.1 hm; omega
  have hpos : 1 ≤ H.count (l, x) := by
    have := Multiset.le_iff_count.1 h (l, x)
    rw [hcons, Multiset.count_cons_self] at this
    omega
  rw [hcons]
  ext z
  by_cases hz : z = (l, x)
  · subst hz
    simp only [Multiset.count_sub, Multiset.count_cons_self, Multiset.count_eq_zero.2 hmem]
    omega
  · simp only [Multiset.count_sub, Multiset.count_cons_of_ne hz]

private theorem band_le_band {l : Bool} {u t b : ℕ} (h : u ≤ t) : band l t b ≤ band l u b := by
  rw [Multiset.le_iff_subset (nodup_band ..)]
  intro z hz
  obtain ⟨rfl, h1, h2⟩ := mem_band.1 hz
  exact mem_band.2 ⟨rfl, by omega, h2⟩

/- Reserving a slot and feeding it banks the run `[u, b)` of the stock. -/
private theorem walk_layer {n e c : ℕ} {K : Stock} (he : e ≤ 4 * n) (hc : c ≤ 4 * n)
    (htwo : ∀ z, K.count z ≤ 2) (hK : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) {R : Multiset GSlot}
    {H : Stock} (hinv : R.bind GSlot.cards + H = K)
    (hR : ∀ a ∈ R, 1 ≤ a.u ∧ a.u ≤ a.b ∧ a.b ≤ n + 1) (hcard : R.card + 1 ≤ e) (hH : H.card ≤ c)
    {l : Bool} {u b : ℕ} (hub : u < b) (hu : 1 ≤ u) (hb : b ≤ n + 1) (hband : band l u b ≤ H) :
    Walk (n, e, c, []) K (b - u + 1) ⟨R, H⟩ ⟨.free l b u ::ₘ R, H - band l u b⟩ := by
  let st : ℕ → Profile := fun m => ⟨.free l b (b - m) ::ₘ R, H - band l (b - m) b⟩
  have hst : ∀ m, m ≤ b - u → (st m).Physical (n, e, c, []) ∧ (st m).inventory = K := by
    intro m hm
    have hle : band l (b - m) b ≤ H := (band_le_band (by omega)).trans hband
    have hinv' :
        (GSlot.free l b (b - m) ::ₘ R).bind GSlot.cards + (H - band l (b - m) b) = K := by
      rw [Multiset.cons_bind, add_assoc, add_comm (R.bind _), ← add_assoc]
      simp only [GSlot.cards, GSlot.free]
      rw [add_tsub_cancel_of_le hle, add_comm]; exact hinv
    refine ⟨phys_cfg he hc htwo hK hinv' ?_ (by simpa using hcard) ?_, hinv'⟩
    · intro a ha
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · simp only [GSlot.free]; omega
      · exact hR a ha
    · exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans hH
  have key : ∀ t m, t + m = b - u → Walk (n, e, c, []) K t (st m) (st (b - u)) := by
    intro t
    induction t with
    | zero =>
      intro m hm
      rw [show m = b - u by omega]
      exact .refl (hst _ le_rfl).1 (hst _ le_rfl).2
    | succ t ih =>
      intro m hm
      have hx : b - (m + 1) < b := by omega
      have hstep : PhysStep (n, e, c, []) (st m) (st (m + 1)) := by
        refine ⟨(hst m (by omega)).1, (hst (m + 1) (by omega)).1, .inl ?_⟩
        have hle : band l (b - (m + 1)) b ≤ H := (band_le_band (by omega)).trans hband
        have e1 : st m = ⟨.free l b (b - (m + 1) + 1) ::ₘ R, (l, b - (m + 1)) ::ₘ
            (H - band l (b - (m + 1)) b)⟩ := by
          simp only [st]
          rw [← sub_band_succ hle hx, show b - (m + 1) + 1 = b - m by omega]
        rw [e1]
        exact .cell R _ (.free l b (b - (m + 1) + 1)) (b - (m + 1)) rfl
      exact .step hstep (hst m (by omega)).2 (ih (m + 1) (by omega))
  have h0 := key (b - u) 0 (by omega)
  have hr : PhysStep (n, e, c, []) ⟨R, H⟩ (st 0) := by
    have e0 : st 0 = (Profile.mk R H).add (.free l b b) := by
      simp [st, Profile.add, band]
    refine ⟨?_, (hst 0 (by omega)).1, .inl ?_⟩
    · exact phys_cfg he hc htwo hK hinv hR (by omega) hH
    · rw [e0]; exact .reserve _ _ _
  have := Walk.step hr (by simp only [Profile.inventory]; exact hinv) h0
  simpa [st, show b - (b - u) = u by omega, Nat.add_comm] using this

private theorem Bank.bounds {n : ℕ} {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H)
    (hK : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) : ∀ a ∈ R, 1 ≤ a.u ∧ a.u ≤ a.b ∧ a.b ≤ n + 1 := by
  intro a ha
  obtain ⟨-, hub, hin⟩ := h.slots a ha
  have h1 := hK _ (hin a.u le_rfl hub)
  have h2 := hK _ (hin (a.b - 1) (by omega) (by omega))
  simp only at h1 h2
  omega

private theorem slot_eq_free {K H : Stock} {q : ℕ} {R : Multiset GSlot} (h : Bank K q R H)
    {a : GSlot} (ha : a ∈ R) : GSlot.free a.l a.b a.u = a := by
  have := (h.slots a ha).1
  exact GSlot.ext this.symm rfl rfl rfl

/- One bank is moved, within the width and the cells, to a bank that draws a longest block. -/
private theorem toward {n e c : ℕ} {K : Stock} (he : e ≤ 4 * n) (hc : c ≤ 4 * n) (he2 : 2 ≤ e)
    (htwo : ∀ z, K.count z ≤ 2) (hK : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) {l : Bool} {b : ℕ}
    (hw : Whole K l b) (hp : drawStart K l b < b) (hb : b ≤ n + 1)
    (hlong : ∀ l' u' b', u' < b' → (∀ r, u' ≤ r → r < b' → (l', r) ∈ K) →
      b' - u' ≤ b - drawStart K l b)
    {R : Multiset GSlot} {H : Stock} (hR : Bank K (e - 1) R H) (hH : H.card ≤ c) :
    ∃ (R₁ : Multiset GSlot) (H₁ : Stock) (k : ℕ), k ≤ 2 * n + 4 ∧
      GSlot.free l b (drawStart K l b) ∈ R₁ ∧ Bank K (e - 1) R₁ H₁ ∧ H₁.card ≤ c ∧
      Walk (n, e, c, []) K k ⟨R, H⟩ ⟨R₁, H₁⟩ := by
  have hs₀ : 1 ≤ drawStart K l b := (hK _ (draw_mem le_rfl hp)).1
  have hinv := hR.cards
  have hbd := hR.bounds hK
  have hRc := hR.card_le
  by_cases hm : GSlot.free l b (drawStart K l b) ∈ R
  · exact ⟨R, H, 0, by omega, hm, hR, hH,
      .refl (phys_cfg he hc htwo hK hinv hbd (by omega) hH) hinv⟩
  obtain ⟨hband, hins⟩ := Bank.insert hR.tight hw hp hm
  by_cases hlt : R.card < e - 1
  · refine ⟨_, _, b - drawStart K l b + 1, by omega, Multiset.mem_cons_self _ _,
      hins.mono (by omega), (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans hH,
      walk_layer he hc htwo hK hinv hbd (by omega) hH hp hs₀ hb hband⟩
  have hcard : R.card = e - 1 := le_antisymm hRc (not_lt.1 hlt)
  have hne : R ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨S, hS, hleaf⟩ := Bank.leaf hR hne
  have hmS : GSlot.free l b (drawStart K l b) ∉ R.erase S :=
    fun h => hm (Multiset.mem_of_mem_erase h)
  obtain ⟨-, hins'⟩ := Bank.insert hleaf.tight hw hp hmS
  obtain ⟨-, hSub, hSin⟩ := hR.slots S hS
  have hSlen := hlong S.l S.u S.b hSub hSin
  have hSbd := hbd S hS
  have hH₁eq : H - band l (drawStart K l b) b + S.cards =
      H + S.cards - band l (drawStart K l b) b := tsub_add_eq_add_tsub hband
  have hcS : S.cards.card = S.b - S.u := card_band _ _ _
  have hcT : (H - band l (drawStart K l b) b).card = H.card - (b - drawStart K l b) := by
    rw [Multiset.card_sub hband, card_band]
  have hcT' : b - drawStart K l b ≤ H.card := by
    have := Multiset.card_le_card hband; rwa [card_band] at this
  have hH₁ : (H - band l (drawStart K l b) b + S.cards).card ≤ c := by
    rw [Multiset.card_add, hcT, hcS]; omega
  have hecard : (R.erase S).card + 1 = R.card := Multiset.card_erase_add_one hS
  have hins'' := hins'.mono (show (R.erase S).card + 1 ≤ e - 1 by omega)
  rw [← hH₁eq] at hins''
  -- bank the longest block through the spare slot
  have w₁ := walk_layer (R := R) he hc htwo hK hinv hbd (by omega) hH hp hs₀ hb hband
  -- and give back the last draw `S` to the cells
  have w₂ := walk_layer (R := GSlot.free l b (drawStart K l b) ::ₘ R.erase S)
    (H := H - band l (drawStart K l b) b + S.cards) (l := S.l) he hc htwo hK hins''.cards
    (hins''.bounds hK) (by rw [Multiset.card_cons]; omega) hH₁ hSub hSbd.1 hSbd.2.2
    (Multiset.le_add_left _ _)
  have e₁ : GSlot.free S.l S.b S.u ::ₘ GSlot.free l b (drawStart K l b) ::ₘ R.erase S =
      GSlot.free l b (drawStart K l b) ::ₘ R := by
    rw [slot_eq_free hR hS, Multiset.cons_swap, Multiset.cons_erase hS]
  have e₂ : H - band l (drawStart K l b) b + S.cards - band S.l S.u S.b =
      H - band l (drawStart K l b) b := add_tsub_cancel_right _ _
  rw [e₁, e₂] at w₂
  refine ⟨_, _, _, ?_, Multiset.mem_cons_self _ _, hins'', hH₁, w₁.trans w₂.symm⟩
  omega

/- Two banks with the same number bound are joined within the width and the cells. -/
private theorem align {n c : ℕ} (hc : c ≤ 4 * n) : ∀ (e : ℕ), e ≤ 4 * n →
    ∀ (K : Stock) (R R' : Multiset GSlot) (H H' : Stock), (∀ z, K.count z ≤ 2) →
    (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) → Bank K (e - 1) R H → Bank K (e - 1) R' H' →
    H.card ≤ c → H'.card ≤ c → ∃ k ≤ e * (4 * n + 8), Walk (n, e, c, []) K k ⟨R, H⟩ ⟨R', H'⟩ := by
  intro e
  induction e with
  | zero =>
    intro he K R R' H H' htwo hK hR hR' hH hH'
    obtain ⟨rfl, rfl⟩ := Bank.zero hR
    obtain ⟨rfl, rfl⟩ := Bank.zero hR'
    exact ⟨0, Nat.zero_le _, .refl (phys_cfg he hc htwo hK (by simp) (by simp) (by simp) hH)
      (by simp [Profile.inventory])⟩
  | succ e ih =>
    intro he K R R' H H' htwo hK hR hR' hH hH'
    have hph : ∀ {X : Multiset GSlot} {Y : Stock}, Bank K e X Y → Y.card ≤ c →
        (Profile.mk X Y).Physical (n, e + 1, c, []) := fun hX hY =>
      phys_cfg he hc htwo hK hX.cards (hX.bounds hK) (hX.card_le.trans (by omega)) hY
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · obtain ⟨rfl, rfl⟩ := Bank.zero hR
      obtain ⟨rfl, rfl⟩ := Bank.zero hR'
      exact ⟨0, by omega, .refl (hph (.nil _ _) hH) (by simp [Profile.inventory])⟩
    by_cases hK0 : K = 0
    · have h1 := Bank.empty_of hR hK0
      have h2 := Bank.empty_of hR' hK0
      subst h1 h2
      have e1 : H = K := by simpa using hR.cards
      have e2 : H' = K := by simpa using hR'.cards
      subst e1 e2
      exact ⟨0, by omega, .refl (hph hR hH) hR.cards⟩
    obtain ⟨l, b, hw, hp, hb, hlong⟩ := longest_block hK hK0
    obtain ⟨R₁, H₁, k₁, hk₁, hm₁, hb₁, hH₁, w₁⟩ :=
      toward he hc (by omega) htwo hK hw hp hb hlong hR hH
    obtain ⟨R₂, H₂, k₂, hk₂, hm₂, hb₂, hH₂, w₂⟩ :=
      toward he hc (by omega) htwo hK hw hp hb hlong hR' hH'
    have x₁ := Bank.extract hb₁ hw hp hm₁
    have x₂ := Bank.extract hb₂ hw hp hm₂
    rw [show e + 1 - 1 - 1 = e - 1 by omega] at x₁ x₂
    have hle := activate_le K l b
    obtain ⟨k, hk, w⟩ := ih (by omega) _ _ _ _ _
      (fun z => (Multiset.count_le_of_le z hle).trans (htwo z))
      (fun z hz => hK z (Multiset.mem_of_le hle hz)) x₁ x₂ hH₁ hH₂
    have hsum : (GSlot.free l b (drawStart K l b)).cards + activate K l b = K := by
      simp only [GSlot.cards, GSlot.free, activate]
      rw [add_comm]; exact tsub_add_cancel_of_le (band_drawStart_le K l b)
    have hs : 1 ≤ (GSlot.free l b (drawStart K l b)).u ∧
        (GSlot.free l b (drawStart K l b)).u ≤ (GSlot.free l b (drawStart K l b)).b ∧
        (GSlot.free l b (drawStart K l b)).b ≤ n + 1 :=
      hb₁.bounds hK _ hm₁
    have wl := w.lift (s := GSlot.free l b (drawStart K l b)) (by omega)
      (by rw [hsum]; exact htwo) hs
    rw [hsum] at wl
    have e₁ : (Profile.mk (R₁.erase (GSlot.free l b (drawStart K l b))) H₁).add
        (GSlot.free l b (drawStart K l b)) = ⟨R₁, H₁⟩ := by
      simp only [Profile.add, Multiset.cons_erase hm₁]
    have e₂ : (Profile.mk (R₂.erase (GSlot.free l b (drawStart K l b))) H₂).add
        (GSlot.free l b (drawStart K l b)) = ⟨R₂, H₂⟩ := by
      simp only [Profile.add, Multiset.cons_erase hm₂]
    rw [e₁, e₂] at wl
    refine ⟨k₁ + (k + k₂), ?_, w₁.trans (wl.trans w₂.symm)⟩
    have : (e + 1) * (4 * n + 8) = e * (4 * n + 8) + (4 * n + 8) := Nat.succ_mul _ _
    omega

/- **Bank lemma.** Suppose `e, c ≤ 4n` and the stock has ranks in `1, …, n` with multiplicities
at most two. Two banks of this stock, each leaving at most `c` cards, are joined by polynomially
many physical steps if each uses at most `e - 1` whole draws (truncated at zero); when `e = 1`
the second bank alone may instead use one draw. -/
theorem bank_moves : ∃ P : Polynomial ℕ, ∀ (n e c : ℕ) (K : Stock) (R R' : Multiset GSlot)
    (H H' : Stock), e ≤ 4 * n → c ≤ 4 * n → (∀ z, K.count z ≤ 2) →
    (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 ≤ n) → Bank K (e - 1) R H →
    Bank K (if e = 1 then 1 else e - 1) R' H' → H.card ≤ c → H'.card ≤ c →
    ∃ l : List Profile, l.head? = some ⟨R, H⟩ ∧ l.getLast? = some ⟨R', H'⟩ ∧
      l.IsChain (PhysStep (n, e, c, [])) ∧ l.length ≤ P.eval n := by
  refine ⟨(4 * Polynomial.X + 8) * (4 * Polynomial.X + 8), ?_⟩
  intro n e c K R R' H H' he hc htwo hK hR hR' hH hH'
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hsq0 : (4 * n + 8) * (4 * n + 8) = 4 * n * (4 * n + 8) + 8 * (4 * n + 8) :=
    Nat.add_mul _ _ _
  have hsq : 4 * n + 1 ≤ (4 * n + 8) * (4 * n + 8) := by omega
  rcases Nat.lt_or_ge e 2 with he2 | he2
  · obtain ⟨hR0, hHK⟩ : R = 0 ∧ H = K := Bank.zero (by simpa [show e - 1 = 0 by omega] using hR)
    subst hR0
    subst H
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · obtain ⟨hR0', hHK'⟩ := Bank.zero (show Bank K 0 R' H' by simpa using hR')
      subst hR0'
      subst H'
      exact ⟨[⟨0, K⟩], rfl, rfl, List.isChain_singleton _, by simp⟩
    · have hR'' : Bank K 1 R' H' := by simpa using hR'
      cases hR'' with
      | nil => exact ⟨[⟨0, K⟩], rfl, rfl, List.isChain_singleton _, by simp⟩
      | @cons _ _ q b l R₀ hw hp h₀ =>
        obtain ⟨hR₀, hH₀⟩ := Bank.zero (show Bank (activate K l b) 0 R₀ H' by simpa using h₀)
        subst hR₀
        subst H'
        have hs₀ : 1 ≤ drawStart K l b := (hK _ (draw_mem le_rfl hp)).1
        have hbn : b ≤ n + 1 := by
          have := (hK _ (draw_mem (K := K) (l := l) (b := b) (x := b - 1) (by omega)
            (by omega))).2
          simp only at this; omega
        have w := walk_layer (R := 0) (H := K) (l := l) he hc htwo hK (by simp) (by simp)
          (by simp) hH hp hs₀ hbn (band_drawStart_le K l b)
        obtain ⟨L, h1, h2, h3, h4⟩ := w.list
        exact ⟨L, h1, h2, h3, by omega⟩
  · rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))] at hR'
    obtain ⟨k, hk, w⟩ := align hc e he K R R' H H' htwo hK hR hR' hH hH'
    obtain ⟨L, h1, h2, h3, h4⟩ := w.list
    refine ⟨L, h1, h2, h3, ?_⟩
    have : e * (4 * n + 8) ≤ 4 * n * (4 * n + 8) := Nat.mul_le_mul_right _ he
    omega

theorem Profile.Physical.good {i : FreeCellInstance} {P : Profile} (h : P.Physical i)
    (hs : P.settled) : P.Good i := by
  exact ⟨h.1, hs, valid_of_card_le _ h.2⟩

theorem Profile.Physical.bank {i : FreeCellInstance} {P : Profile} (h : P.Physical i) :
    BankRep i P P.live := by
  exact ⟨0, P.stock, .nil _ _, h.2, by rw [add_zero]⟩

private theorem band_cons' {l : Bool} {x b : ℕ} (h : x < b) :
    band l x b = (l, x) ::ₘ band l (x + 1) b := by
  unfold band
  rw [show b - x = (b - (x + 1)) + 1 by omega, List.range'_succ]
  simp

private theorem gmove_inventory {P Q : Profile} (h : GMove P Q) (hp : ∀ a ∈ P.cols, a.u ≤ a.b)
    (hq : ∀ a ∈ Q.cols, a.u ≤ a.b) : P.inventory = Q.inventory := by
  cases h with
  | cell T K a x hx =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    simp only [Profile.inventory, Multiset.cons_bind, GSlot.cards, GSlot.atTip]
    rw [hx, band_cons' (show x < a.b by omega)]
    simp only [Multiset.cons_add, Multiset.add_cons]
  | reserve P l b =>
    simp [Profile.inventory, Profile.add, GSlot.cards, GSlot.free, band]
  | exchange T K a d hl he hb =>
    have hd := hp d (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    simp only [Profile.inventory, Multiset.cons_bind, GSlot.cards, GSlot.atTip]
    rw [band_cons' (show a.u < a.b by omega), band_cons' (show a.u < d.b by omega), he, hl]
    simp only [Multiset.cons_add, Multiset.add_cons, ← add_assoc]

private theorem gmove_frame {P Q : Profile} (V : Multiset GSlot) (h : GMove P Q) :
    GMove ⟨V + P.cols, P.stock⟩ ⟨V + Q.cols, Q.stock⟩ := by
  cases h with
  | cell T K a x hx =>
    simpa only [Multiset.add_cons] using GMove.cell (V + T) K a x hx
  | reserve P l b =>
    simpa only [Profile.add, Multiset.add_cons] using GMove.reserve ⟨V + P.cols, P.stock⟩ l b
  | exchange T K a d hl he hb =>
    simpa only [Multiset.add_cons] using GMove.exchange (V + T) K a d hl he hb

private theorem physical_frame {i : FreeCellInstance} {U X : Profile} (hU : U.Good i)
    (hX : X.Physical (i.1, U.spare i, gc i, [])) (hinv : X.inventory = U.stock) :
    (Profile.mk (U.cols + X.cols) X.stock).Physical i := by
  obtain ⟨⟨hc, hs, hk, -⟩, hcard⟩ := hX
  obtain ⟨⟨hUc, hUs, -, hUcnt⟩, -, -⟩ := hU
  have hc' : X.cols.card ≤ U.spare i := hc.trans (min_le_left _ _)
  have hcard' : X.stock.card ≤ gc i := hcard.trans (min_le_left _ _)
  have hsp : U.spare i = gw i - U.cols.card := rfl
  refine ⟨⟨?_, fun a ha => ?_, hk, fun z => ?_⟩, hcard'⟩
  · change (U.cols + X.cols).card ≤ gw i
    rw [Multiset.card_add]
    omega
  · rcases Multiset.mem_add.1 ha with ha | ha
    · exact hUs a ha
    · exact hs a ha
  · have e : (Profile.mk (U.cols + X.cols) X.stock).inventory = U.inventory := by
      simp only [Profile.inventory, Multiset.add_bind, add_assoc]
      rw [show X.cols.bind GSlot.cards + X.stock = X.inventory from rfl, hinv]
    rw [e]
    exact hUcnt z

private theorem chain_sim {i : FreeCellInstance} (hw : WellFormed i) {U : Profile}
    (hU : U.Good i) : ∀ (l : List Profile) (X : Profile),
      (X :: l).IsChain (PhysStep (i.1, U.spare i, gc i, [])) → X.inventory = U.stock →
      ∀ s, ReachEq i s → profile s = (Profile.mk (U.cols + X.cols) X.stock).live →
        ∃ t, ReachEq i t ∧ profile t = (Profile.mk (U.cols + ((X :: l).getLast (by simp)).cols)
          ((X :: l).getLast (by simp)).stock).live ∧ RWithin (MacroRel i 0) l.length s t
  | [], X, _, _, s, hs, es => ⟨s, hs, es, .here ⟨.refl _, .refl _⟩⟩
  | Y :: l, X, hc, hinv, s, hs, es => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨hX, hY, hm⟩ := hxy
    have hub : ∀ {Z : Profile}, Z.Physical (i.1, U.spare i, gc i, []) → ∀ a ∈ Z.cols,
        a.u ≤ a.b := fun hZ a ha => (hZ.1.2.1 a ha).2.1
    have hinvY : Y.inventory = U.stock := by
      rcases hm with hm | hm
      · rw [← gmove_inventory hm (hub hX) (hub hY), hinv]
      · rw [gmove_inventory hm (hub hY) (hub hX), hinv]
    have hstep : PhysStep i (Profile.mk (U.cols + X.cols) X.stock)
        (Profile.mk (U.cols + Y.cols) Y.stock) :=
      ⟨physical_frame hU hX hinv, physical_frame hU hY hinvY,
        hm.imp (gmove_frame U.cols) (gmove_frame U.cols)⟩
    obtain ⟨t₁, ht₁, et₁, hst⟩ := phys_lift hw hs hstep es
    obtain ⟨t, ht, et, hr⟩ := chain_sim hw hU l Y hc' hinvY t₁ ht₁ et₁
    refine ⟨t, ht, by rwa [List.getLast_cons_cons], ?_⟩
    rcases hst with rfl | hrev
    · exact hr.mono (by simp)
    · simpa only [List.length_cons] using RWithin.cons (Or.inl hrev) hr

theorem bank_sim : PolySim fun i P Q => ∃ U, U.Good i ∧ BankRep i U P ∧ BankRep i U Q := by
  obtain ⟨Pm, hPm⟩ := bank_moves
  refine ⟨Pm, 0, fun i hw P Q ⟨U, hU, ⟨R, H, hb, hH, hP⟩, ⟨R', H', hb', hH', hQ⟩⟩ => ?_⟩
  have hcnt : ∀ z, U.stock.count z ≤ 2 := fun z =>
    (Multiset.count_le_of_le z (Multiset.le_add_left _ _)).trans (hU.1.2.2.2 z)
  have he : U.spare i ≤ 4 * i.1 := by
    have := min_le_right i.2.1 (4 * i.1)
    simp only [Profile.spare, gw] at this ⊢
    omega
  have hc : gc i ≤ 4 * i.1 := min_le_right _ _
  have hb'' : Bank U.stock (if U.spare i = 1 then 1 else U.spare i - 1) R' H' :=
    hb'.mono (by split <;> omega)
  obtain ⟨l, h1, h2, hch, hl⟩ :=
    hPm i.1 (U.spare i) (gc i) U.stock R R' H H' he hc hcnt hU.1.2.2.1 hb hb'' hH hH'
  obtain ⟨X, l', rfl⟩ : ∃ X l', l = X :: l' := by
    rcases l with _ | ⟨X, l'⟩
    · simp at h1
    · exact ⟨X, l', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at h1
  subst h1
  have hlast : (Profile.mk R H :: l').getLast (by simp) = ⟨R', H'⟩ := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h2
    exact Option.some.inj h2
  intro s hs es
  have es' : profile s = (Profile.mk (U.cols + R) H).live := es.trans hP
  obtain ⟨t, ht, et, hr⟩ := chain_sim hw hU l' ⟨R, H⟩ hch hb.cards s hs es'
  rw [hlast] at et
  refine ⟨t, ht, et.trans hQ.symm, ?_⟩
  simp only [Polynomial.eval_zero]
  refine hr.mono ?_
  simp only [List.length_cons] at hl
  omega

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
