/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellAdmit

/-!
# Settling the cells of FreeCell profiles

Place cell cards greedily on matching tips until no placement is possible. Every physical profile
settles, all settlements of a profile agree up to reassignment within tip components, and
settlements across a physical edge agree up to reassignment or differ by one erasure in either
direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open Relation MetaMathlibExt BitstringEncoding

variable {i : FreeCellInstance} {P Q U V : Profile}

inductive Feed (i : FreeCellInstance) : Profile → Profile → Prop
  | step (T : Multiset GSlot) (K : Stock) (a : GSlot) (x : ℕ) (h : a.u = x + 1)
      (hp : (Profile.mk (a ::ₘ T) ((a.l, x) ::ₘ K)).Physical i)
      (hq : (Profile.mk (a.atTip x ::ₘ T) K).Physical i) :
      Feed i ⟨a ::ₘ T, (a.l, x) ::ₘ K⟩ ⟨a.atTip x ::ₘ T, K⟩

def Settles (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.Physical i ∧ ReflTransGen (Feed i) P Q ∧ Q.Physical i ∧ Q.settled

def Reduce (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.Good i ∧ ∃ T, Same i P T ∧ Activation i Q T

theorem Feed.dec (h : Feed i P Q) : Q.stock.card < P.stock.card := by
  cases h; simp

theorem Reduce.target (h : Reduce i P Q) : Q.Good i := by
  obtain ⟨-, _, -, hQ, -⟩ := h
  exact hQ

theorem Reduce.dec (h : Reduce i P Q) : Q.cols.card < P.cols.card := by
  obtain ⟨-, _, ht, -, -, l, b, -, rfl⟩ := h
  rw [ht.card_eq]
  simp [Profile.activate]

theorem Reduce.transport (h : Reduce i P Q) (hU : U.Good i) (e : Same i U P) : Reduce i U Q := by
  obtain ⟨-, T, hT, hA⟩ := h
  exact ⟨hU, T, e.trans hT, hA⟩

theorem feed_physical {T : Multiset GSlot} {K : Stock} {a : GSlot} {x : ℕ}
    (he : a.u = x + 1) (hp : (Profile.mk (a ::ₘ T) ((a.l, x) ::ₘ K)).Physical i) :
    (Profile.mk (a.atTip x ::ₘ T) K).Physical i := by
  obtain ⟨⟨hc, ha, hk, hv⟩, hg⟩ := hp
  have hx := (hk (a.l, x) (Multiset.mem_cons_self ..)).1
  have h₁ := ha a (Multiset.mem_cons_self ..)
  have hcards : (a.atTip x).cards = (a.l, x) ::ₘ a.cards := by
    simp only [GSlot.atTip, GSlot.cards, he]
    rw [band_split (Nat.le_succ x) (he.ge.trans h₁.2.1)]
    simp [band]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Multiset.card_cons] using hc
  · intro d hd
    rcases Multiset.mem_cons.1 hd with rfl | hd
    · exact ⟨hx, (Nat.le_succ x).trans (he.ge.trans h₁.2.1), h₁.2.2⟩
    · exact ha d (Multiset.mem_cons_of_mem hd)
  · exact fun z hz => hk z (Multiset.mem_cons_of_mem hz)
  · simpa only [Profile.inventory, Multiset.cons_bind, hcards, Multiset.cons_add,
      Multiset.add_cons] using hv
  · simp only [Multiset.card_cons] at hg
    exact le_trans (Nat.le_succ _) hg

theorem settle_exists {P : Profile} (h : P.Physical i) : ∃ Q, Settles i P Q := by
  by_cases hs : P.settled
  · exact ⟨P, h, .refl, h, hs⟩
  unfold Profile.settled at hs
  push Not at hs
  obtain ⟨a, ha, x, he, hx⟩ := hs
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨K, hK⟩ := Multiset.exists_cons_of_mem hx
  have hf : Feed i P ⟨a.atTip x ::ₘ T, K⟩ := by
    rw [show P = ⟨a ::ₘ T, (a.l, x) ::ₘ K⟩ from Profile.ext hT hK] at h ⊢
    exact .step _ _ _ _ he h (feed_physical he h)
  obtain ⟨Q, -, hq, hphys, hset⟩ := settle_exists (feed_physical (T := T) (K := K) he (by
    rwa [← hT, ← hK]))
  exact ⟨Q, h, .head hf hq, hphys, hset⟩
termination_by P.stock.card
decreasing_by exact hf.dec

/-! ### Feeding a chosen slot -/

/- The profile after placing the stock card `(a.l, x)` on the tip `x + 1` of slot `a`. -/
private def feedAt (P : Profile) (a : GSlot) (x : ℕ) : Profile :=
  ⟨a.atTip x ::ₘ P.cols.erase a, P.stock.erase (a.l, x)⟩

private theorem Feed.source (h : Feed i P Q) : P.Physical i := by
  cases h with | step _ _ _ _ _ hp _ => exact hp

private theorem Feed.target (h : Feed i P Q) : Q.Physical i := by
  cases h with | step _ _ _ _ _ _ hq => exact hq

private theorem Feed.cols_card (h : Feed i P Q) : Q.cols.card = P.cols.card := by
  cases h; simp

private theorem feed_at (h : P.Physical i) {a : GSlot} {x : ℕ} (ha : a ∈ P.cols)
    (he : a.u = x + 1) (hx : (a.l, x) ∈ P.stock) : Feed i P (feedAt P a x) := by
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨K, hK⟩ := Multiset.exists_cons_of_mem hx
  have hP : P = ⟨a ::ₘ T, (a.l, x) ::ₘ K⟩ := Profile.ext hT hK
  have hF : feedAt P a x = ⟨a.atTip x ::ₘ T, K⟩ := by
    simp [feedAt, hT, hK, Multiset.erase_cons_head]
  rw [hF]
  rw [hP] at h ⊢
  exact .step _ _ _ _ he h (feed_physical he h)

private theorem feed_inv (h : Feed i P Q) :
    ∃ a x, a ∈ P.cols ∧ a.u = x + 1 ∧ (a.l, x) ∈ P.stock ∧ Q = feedAt P a x := by
  cases h with
  | step T K a x he _ _ =>
    exact ⟨a, x, Multiset.mem_cons_self _ _, he, Multiset.mem_cons_self _ _, by
      simp [feedAt, Multiset.erase_cons_head]⟩

private theorem tips_feedAt {a : GSlot} {x : ℕ} (ha : a ∈ P.cols) :
    (feedAt P a x).tips = (a.l, x) ::ₘ P.tips.erase a.tip := by
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem ha
  simp [feedAt, Profile.tips, hT, Multiset.erase_cons_head, GSlot.atTip, GSlot.tip]

private theorem settled_iff :
    P.settled ↔ ∀ t ∈ P.tips, ∀ x, t.2 = x + 1 → (t.1, x) ∉ P.stock := by
  simp [Profile.settled, Profile.tips, GSlot.tip]

private theorem no_feed (hs : P.settled) (h : Feed i P Q) : False := by
  obtain ⟨a, x, ha, he, hx, -⟩ := feed_inv h
  exact hs a ha x he hx

private theorem settled_path (hs : P.settled) (h : ReflTransGen (Feed i) P Q) : Q = P := by
  rcases h.cases_head with rfl | ⟨_, h', -⟩
  · rfl
  · exact (no_feed hs h').elim

/-! ### Tips linked through the vacant cells -/

/- Two tips of one lane whose gap the vacant cells bridge. -/
private def NGen (i : FreeCellInstance) (P : Profile) (x y : Point) : Prop :=
  x ∈ P.tips ∧ y ∈ P.tips ∧ x.1 = y.1 ∧ x.2 ≤ y.2 ∧ y.2 + P.stock.card ≤ x.2 + gc i + 1

private def NLink (i : FreeCellInstance) (P : Profile) : Point → Point → Prop := EqvGen (NGen i P)

private def SlotRel (i : FreeCellInstance) (P : Profile) (a a' : GSlot) : Prop :=
  a.base = a'.base ∧ a.l = a'.l ∧ a.b = a'.b ∧ NLink i P a.tip a'.tip

/- Same stock, same tips, and slots matched with equal fixed data and linked tips. -/
private def NSame (i : FreeCellInstance) (P P' : Profile) : Prop :=
  P.stock = P'.stock ∧ P.tips = P'.tips ∧ Multiset.Rel (SlotRel i P) P.cols P'.cols

private theorem nlink_congr (hk : P.stock = Q.stock) (ht : P.tips = Q.tips) :
    NLink i P = NLink i Q := by
  have : NGen i P = NGen i Q := by
    funext x y
    simp only [NGen, hk, ht]
  simp only [NLink, this]

private theorem NSame.refl : NSame i P P :=
  ⟨rfl, rfl, Multiset.rel_refl_of_refl_on fun _ _ => ⟨rfl, rfl, rfl, EqvGen.refl _⟩⟩

private theorem NSame.symm (h : NSame i P Q) : NSame i Q P := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  have hl := nlink_congr (i := i) h.1 h.2.1
  refine (Multiset.rel_flip.2 h.2.2).mono fun a _ b _ hab => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨h1.symm, h2.symm, h3.symm, hl ▸ EqvGen.symm _ _ h4⟩

private theorem NSame.trans (h : NSame i P Q) (g : NSame i Q U) : NSame i P U := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, ?_⟩
  have hl := nlink_congr (i := i) h.1 h.2.1
  have : IsTrans GSlot (SlotRel i P) := ⟨fun a b c h1 h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
      EqvGen.trans _ _ _ h1.2.2.2 h2.2.2.2⟩⟩
  have g' : Multiset.Rel (SlotRel i P) Q.cols U.cols := g.2.2.mono fun a _ b _ hab =>
    ⟨hab.1, hab.2.1, hab.2.2.1, hl ▸ hab.2.2.2⟩
  exact Multiset.Rel.trans _ h.2.2 g'

private theorem NSame.settled (h : NSame i P Q) (hs : P.settled) : Q.settled := by
  rw [settled_iff] at hs ⊢
  rw [← h.1, ← h.2.1]
  exact hs

/-! ### Feeding keeps linked tips linked -/

/- The point `(l, x + 1)` moved down to `(l, x)`. -/
private def fpt (l : Bool) (x : ℕ) (p : Point) : Point := if p = (l, x + 1) then (l, x) else p

private theorem stock_feedAt_card {a : GSlot} {x : ℕ} (hx : (a.l, x) ∈ P.stock) :
    (feedAt P a x).stock.card + 1 = P.stock.card := by
  exact Multiset.card_erase_add_one hx

private theorem mem_tips_feedAt {a : GSlot} {x : ℕ} (ha : a ∈ P.cols) (he : a.u = x + 1)
    {p : Point} (hp : p ∈ P.tips) : fpt a.l x p ∈ (feedAt P a x).tips := by
  rw [tips_feedAt ha]
  unfold fpt
  split_ifs with h
  · exact Multiset.mem_cons_self _ _
  · refine Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne ?_).2 hp)
    simpa [GSlot.tip, he] using h

private theorem nlink_feed {a : GSlot} {x : ℕ} (ha : a ∈ P.cols) (he : a.u = x + 1)
    (hx : (a.l, x) ∈ P.stock) {p q : Point} (hpq : NLink i P p q) :
    NLink i (feedAt P a x) (fpt a.l x p) (fpt a.l x q) := by
  induction hpq with
  | rel p q hg =>
    obtain ⟨hp, hq, hl, hle, hgap⟩ := hg
    have hc := stock_feedAt_card hx
    by_cases hpe : p = (a.l, x + 1) <;> by_cases hqe : q = (a.l, x + 1)
    · rw [hpe, hqe]; exact EqvGen.refl _
    · refine EqvGen.rel _ _ ⟨mem_tips_feedAt ha he hp, mem_tips_feedAt ha he hq, ?_, ?_, ?_⟩ <;>
        simp only [fpt, hpe, hqe, ↓reduceIte] <;> subst hpe <;> simp at hl hle hgap ⊢ <;> omega
    · refine EqvGen.rel _ _ ⟨mem_tips_feedAt ha he hp, mem_tips_feedAt ha he hq, ?_, ?_, ?_⟩ <;>
        simp only [fpt, hpe, hqe, ↓reduceIte] <;> subst hqe
      · simpa using hl
      · obtain ⟨p1, p2⟩ := p
        simp only at hl hle hpe ⊢
        subst hl
        have : p2 ≠ x + 1 := fun h => hpe (by rw [h])
        omega
      · simp at hle hgap ⊢; omega
    · refine EqvGen.rel _ _ ⟨mem_tips_feedAt ha he hp, mem_tips_feedAt ha he hq, ?_, ?_, ?_⟩ <;>
        simp only [fpt, hpe, hqe, ↓reduceIte] <;> omega
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact EqvGen.trans _ _ _ ih jh

private theorem nlink_fix {a : GSlot} {x : ℕ} (h : (feedAt P a x).Physical i) (ha : a ∈ P.cols)
    {p : Point} (hp : p ∈ (feedAt P a x).tips) : NLink i (feedAt P a x) p (fpt a.l x p) := by
  unfold fpt
  split_ifs with he
  · subst he
    refine EqvGen.symm _ _ (EqvGen.rel _ _ ⟨?_, hp, rfl, by simp, ?_⟩)
    · rw [tips_feedAt ha]; exact Multiset.mem_cons_self _ _
    · have := h.2; simp only; omega
  · exact EqvGen.refl _

private theorem slotRel_feed {a : GSlot} {x : ℕ} (h : (feedAt P a x).Physical i) (ha : a ∈ P.cols)
    (he : a.u = x + 1) (hx : (a.l, x) ∈ P.stock) {s s' : GSlot} (hs : SlotRel i P s s')
    (h1 : s.tip ∈ (feedAt P a x).tips) (h2 : s'.tip ∈ (feedAt P a x).tips) :
    SlotRel i (feedAt P a x) s s' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, EqvGen.trans _ _ _ (nlink_fix h ha h1) (EqvGen.trans _ _ _
    (nlink_feed ha he hx hs.2.2.2) (EqvGen.symm _ _ (nlink_fix h ha h2)))⟩

private theorem tip_mem_feedAt {a s : GSlot} {x : ℕ} (hs : s ∈ P.cols.erase a) :
    s.tip ∈ (feedAt P a x).tips :=
  Multiset.mem_map_of_mem _ (Multiset.mem_cons_of_mem hs)

/- For profiles agreeing up to numerical links, the first physical, feeding the same lane and
rank to eligible slots in each preserves that agreement. -/
private theorem feed_nsame (hN : NSame i P Q) (hP : P.Physical i) {a a' : GSlot} {x : ℕ}
    (ha : a ∈ P.cols) (he : a.u = x + 1) (hx : (a.l, x) ∈ P.stock) (ha' : a' ∈ Q.cols)
    (he' : a'.u = x + 1) (hl : a'.l = a.l) : NSame i (feedAt P a x) (feedAt Q a' x) := by
  have hR := (feed_at hP ha he hx).target
  have htip : a'.tip = a.tip := by simp [GSlot.tip, he, he', hl]
  have hT : (feedAt P a x).tips = (feedAt Q a' x).tips := by
    rw [tips_feedAt ha, tips_feedAt ha', htip, hl, hN.2.1]
  refine ⟨by simp [feedAt, hN.1, hl], hT, ?_⟩
  have hfix : ∀ {s s'}, SlotRel i P s s' → s.tip ∈ (feedAt P a x).tips →
      s'.tip ∈ (feedAt Q a' x).tips → SlotRel i (feedAt P a x) s s' := fun hs h1 h2 =>
    slotRel_feed hR ha he hx hs h1 (hT ▸ h2)
  have hrel := hN.2.2
  rw [← Multiset.cons_erase ha] at hrel
  obtain ⟨b, bs, hab, hT', hQ⟩ := Multiset.rel_cons_left.1 hrel
  change Multiset.Rel (SlotRel i (feedAt P a x)) (a.atTip x ::ₘ P.cols.erase a)
    (a'.atTip x ::ₘ Q.cols.erase a')
  by_cases hb : b = a'
  · subst hb
    have hbs : Q.cols.erase b = bs := by rw [hQ, Multiset.erase_cons_head]
    rw [hbs]
    refine Multiset.Rel.cons ⟨hab.1, hab.2.1, hab.2.2.1, ?_⟩ (hT'.mono fun s hs s' hs' h => ?_)
    · simp only [GSlot.tip, GSlot.atTip, hl]; exact EqvGen.refl _
    · exact hfix h (tip_mem_feedAt hs) (by rw [← hbs] at hs'; exact tip_mem_feedAt hs')
  · have ha'bs : a' ∈ bs := by
      have : a' ∈ b ::ₘ bs := hQ ▸ ha'
      rcases Multiset.mem_cons.1 this with h | h
      · exact absurd h.symm hb
      · exact h
    rw [← Multiset.cons_erase ha'bs] at hT'
    obtain ⟨c, cs, hca, hcs, hTe⟩ := Multiset.rel_cons_right.1 hT'
    have hQe : Q.cols.erase a' = b ::ₘ bs.erase a' := by
      rw [hQ, Multiset.erase_cons_tail _ hb]
    have hTe' : P.cols.erase a = c ::ₘ cs := hTe
    rw [hQe, hTe', Multiset.cons_swap (a'.atTip x)]
    have hbmem : b ∈ Q.cols.erase a' := by rw [hQe]; exact Multiset.mem_cons_self _ _
    have hcmem : c ∈ P.cols.erase a := by rw [hTe']; exact Multiset.mem_cons_self _ _
    refine Multiset.Rel.cons ⟨hab.1, hab.2.1, hab.2.2.1, ?_⟩ (Multiset.Rel.cons
      ⟨hca.1, hca.2.1, hca.2.2.1, ?_⟩ (hcs.mono fun s hs s' hs' h => ?_))
    · -- the fed tip and the partner of the old tip
      have h1 := nlink_feed (i := i) ha he hx hab.2.2.2
      have h2 := nlink_fix hR ha (hT ▸ tip_mem_feedAt (x := x) hbmem)
      have : fpt a.l x a.tip = (a.l, x) := by simp [fpt, GSlot.tip, he]
      rw [this] at h1
      exact EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ h2)
    · have h1 := nlink_feed (i := i) ha he hx hca.2.2.2
      have h2 := nlink_fix hR ha (tip_mem_feedAt (x := x) hcmem)
      have : fpt a.l x a'.tip = (a.l, x) := by simp [fpt, GSlot.tip, he', hl]
      rw [this] at h1
      have h3 : (a'.atTip x).tip = (a.l, x) := by simp [GSlot.tip, GSlot.atTip, hl]
      rw [h3]
      exact EqvGen.trans _ _ _ h2 h1
    · have hs2 : s ∈ P.cols.erase a := by rw [hTe']; exact Multiset.mem_cons_of_mem hs
      have hs2' : s' ∈ Q.cols.erase a' := by
        rw [hQe]; exact Multiset.mem_cons_of_mem hs'
      exact hfix h (tip_mem_feedAt hs2) (tip_mem_feedAt hs2')

private theorem erase_cons_of_mem {α : Type} [DecidableEq α] {y z : α} {M : Multiset α}
    (h : z ∈ M) : (y ::ₘ M).erase z = y ::ₘ M.erase z := by
  by_cases hyz : y = z
  · subst hyz; rw [Multiset.erase_cons_head, Multiset.cons_erase h]
  · exact Multiset.erase_cons_tail _ hyz

/- Feeding present slots with the indicated tips at distinct lane-rank pairs commutes. -/
private theorem feedAt_comm {a₁ a₂ : GSlot} {x₁ x₂ : ℕ} (ha₁ : a₁ ∈ P.cols) (ha₂ : a₂ ∈ P.cols)
    (he₁ : a₁.u = x₁ + 1) (he₂ : a₂.u = x₂ + 1) (hne : (a₁.l, x₁) ≠ (a₂.l, x₂)) :
    feedAt (feedAt P a₁ x₁) a₂ x₂ = feedAt (feedAt P a₂ x₂) a₁ x₁ := by
  have h12 : a₁ ≠ a₂ := by
    rintro rfl
    exact hne (by rw [show x₁ = x₂ by omega])
  have m2 : a₂ ∈ P.cols.erase a₁ := (Multiset.mem_erase_of_ne (Ne.symm h12)).2 ha₂
  have m1 : a₁ ∈ P.cols.erase a₂ := (Multiset.mem_erase_of_ne h12).2 ha₁
  simp only [feedAt]
  rw [erase_cons_of_mem m2, erase_cons_of_mem m1, Multiset.cons_swap, Multiset.erase_comm,
    Multiset.erase_comm P.stock]

private theorem feed_mem {a₁ a₂ : GSlot} {x₁ x₂ : ℕ} (ha₂ : a₂ ∈ P.cols)
    (hx₂ : (a₂.l, x₂) ∈ P.stock) (he₁ : a₁.u = x₁ + 1) (he₂ : a₂.u = x₂ + 1)
    (hne : (a₁.l, x₁) ≠ (a₂.l, x₂)) :
    a₂ ∈ (feedAt P a₁ x₁).cols ∧ (a₂.l, x₂) ∈ (feedAt P a₁ x₁).stock := by
  have h12 : a₁ ≠ a₂ := by
    rintro rfl
    exact hne (by rw [show x₁ = x₂ by omega])
  exact ⟨Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (Ne.symm h12)).2 ha₂),
    (Multiset.mem_erase_of_ne (Ne.symm hne)).2 hx₂⟩

/-! ### Settling is confluent up to linked tips -/

private theorem settle_nsame : ∀ n : ℕ, ∀ {P Q U V : Profile}, P.stock.card = n →
    NSame i P Q → Settles i P U → Settles i Q V → NSame i U V := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q U V hn hN hU hV
  rcases hU.2.1.cases_head with rfl | ⟨P₁, h₁, hU₁⟩
  · have hs := hN.settled hU.2.2.2
    rw [settled_path hs hV.2.1]
    exact hN
  have hQs : ¬ Q.settled := fun hs => no_feed (hN.symm.settled hs) h₁
  rcases hV.2.1.cases_head with rfl | ⟨Q₁, h₁', hV₁⟩
  · exact absurd hV.2.2.2 hQs
  obtain ⟨a, x, ha, he, hx, rfl⟩ := feed_inv h₁
  obtain ⟨a', x', ha', he', hx', rfl⟩ := feed_inv h₁'
  have hc : (feedAt P a x).stock.card < n := by have := stock_feedAt_card hx; omega
  by_cases hv : (a.l, x) = (a'.l, x')
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨hl, rfl⟩ := hv
    exact ih _ hc rfl (feed_nsame hN hU.1 ha he hx ha' he' hl.symm)
      ⟨h₁.target, hU₁, hU.2.2⟩ ⟨h₁'.target, hV₁, hV.2.2⟩
  · have hta : a.tip ∈ Q.tips := hN.2.1 ▸ Multiset.mem_map_of_mem _ ha
    obtain ⟨a₁, ha₁, hat⟩ := Multiset.mem_map.1 hta
    have hl₁ : a₁.l = a.l := congrArg Prod.fst hat
    have hu₁ : a₁.u = x + 1 := by rw [← he]; exact congrArg Prod.snd hat
    have hx₁ : (a₁.l, x) ∈ Q.stock := by rw [hl₁, ← hN.1]; exact hx
    have hne : (a₁.l, x) ≠ (a'.l, x') := by rwa [hl₁]
    have hN₂ := feed_nsame hN hU.1 ha he hx ha₁ hu₁ hl₁
    have hQ₂ := feed_at hV.1 ha₁ hu₁ hx₁
    obtain ⟨m₁, s₁⟩ := feed_mem ha₁ hx₁ he' hu₁ hne.symm
    obtain ⟨m₂, s₂⟩ := feed_mem ha' hx' hu₁ he' hne
    have hcomm := feedAt_comm ha' ha₁ he' hu₁ hne.symm
    have f₁ := feed_at h₁'.target m₁ hu₁ s₁
    obtain ⟨W, hW⟩ := settle_exists f₁.target
    have f₂ := feed_at hQ₂.target m₂ he' s₂
    rw [← hcomm] at f₂
    have hUW := ih _ hc rfl hN₂ ⟨h₁.target, hU₁, hU.2.2⟩ ⟨hQ₂.target, .head f₂ hW.2.1, hW.2.2⟩
    have hc' : (feedAt Q a' x').stock.card < n := by
      have := stock_feedAt_card hx'; rw [← hN.1] at this; omega
    have hVW := ih _ hc' rfl NSame.refl ⟨h₁'.target, hV₁, hV.2.2⟩
      ⟨h₁'.target, .head f₁ hW.2.1, hW.2.2⟩
    exact hUW.trans hVW.symm

private theorem link_of_nlink {x y : Point} (h : NLink i P x y) : Link i P x y := by
  induction h with
  | rel x y hg =>
    obtain ⟨hx, hy, hl, hle, hgap⟩ := hg
    exact EqvGen.rel _ _ ⟨hx, hy, hl, hle, .cells hgap⟩
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact EqvGen.trans _ _ _ ih jh

private theorem same_of_nsame (h : NSame i U V) : Same i U V := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold labels
  rw [← link_eq_of h.1 h.2.1]
  refine Multiset.rel_eq.1 (Multiset.rel_map.2 (h.2.2.mono fun a _ b _ hab => ?_))
  obtain ⟨h1, h2, h3, h4⟩ := hab
  rw [h1, h2, h3, Link.eq (link_of_nlink h4)]

theorem settle_same (h : Settles i P U) (g : Settles i P V) : Same i U V :=
  same_of_nsame (settle_nsame _ rfl NSame.refl h g)

/-! ### A physical edge changes the settlement by linked tips or one reservation -/

private theorem settles_head (h : Feed i P Q) (hq : Settles i Q V) : Settles i P V :=
  ⟨h.source, .head h hq.2.1, hq.2.2⟩

private theorem path_cols_card {X Y : Profile} (h : ReflTransGen (Feed i) X Y) :
    Y.cols.card = X.cols.card := by
  induction h with
  | refl => rfl
  | tail _ hf ih => rw [hf.cols_card, ih]

private theorem path_physical {X Y : Profile} (h : ReflTransGen (Feed i) X Y)
    (hX : X.Physical i) : Y.Physical i := by
  induction h with
  | refl => exact hX
  | tail _ hf _ => exact hf.target

private theorem exchange_nsame {T : Multiset GSlot} {K : Stock} {a d : GSlot}
    (hP : (Profile.mk (a ::ₘ d ::ₘ T) K).Physical i) (hl : a.l = d.l) (he : a.u + 1 = d.u) :
    NSame i ⟨a ::ₘ d ::ₘ T, K⟩ ⟨a.atTip d.u ::ₘ d.atTip a.u ::ₘ T, K⟩ := by
  have hg := hP.2
  have hlink : NLink i ⟨a ::ₘ d ::ₘ T, K⟩ a.tip d.tip := by
    refine EqvGen.rel _ _ ⟨?_, ?_, hl, ?_, ?_⟩
    · simp [Profile.tips]
    · simp [Profile.tips]
    · simp only [GSlot.tip]; omega
    · simp only [GSlot.tip] at hg ⊢; omega
  have ha : (a.atTip d.u).tip = d.tip := by simp [GSlot.tip, GSlot.atTip, hl]
  have hd : (d.atTip a.u).tip = a.tip := by simp [GSlot.tip, GSlot.atTip, hl]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [Profile.tips, Multiset.map_cons, ha, hd]
    exact Multiset.cons_swap _ _ _
  · refine Multiset.Rel.cons ⟨rfl, rfl, rfl, ?_⟩ (Multiset.Rel.cons ⟨rfl, rfl, rfl, ?_⟩
      (Multiset.rel_refl_of_refl_on fun _ _ => ⟨rfl, rfl, rfl, EqvGen.refl _⟩))
    · rw [ha]; exact hlink
    · rw [hd]; exact EqvGen.symm _ _ hlink

private theorem add_physical {X : Profile} {s : GSlot} (hX : X.Physical i)
    (hc : X.cols.card + 1 ≤ gw i) (hs : 1 ≤ s.u ∧ s.u ≤ s.b ∧ s.b ≤ i.1 + 1)
    (hcards : s.cards = 0) : (X.add s).Physical i := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hX
  refine ⟨⟨?_, ?_, h3, ?_⟩, h5⟩
  · simpa [Profile.add] using hc
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hs
    · exact h2 a ha
  · simpa [Profile.inventory, Profile.add, Multiset.cons_bind, hcards] using h4

private theorem feed_add {X Y : Profile} {s : GSlot} (h : Feed i X Y)
    (hX : (X.add s).Physical i) : Feed i (X.add s) (Y.add s) := by
  cases h with
  | step T K a x he hp hq =>
    have e1 : (Profile.mk (a ::ₘ T) ((a.l, x) ::ₘ K)).add s =
        ⟨a ::ₘ s ::ₘ T, (a.l, x) ::ₘ K⟩ := by
      simp [Profile.add, Multiset.cons_swap]
    have e2 : (Profile.mk (a.atTip x ::ₘ T) K).add s = ⟨a.atTip x ::ₘ s ::ₘ T, K⟩ := by
      simp [Profile.add, Multiset.cons_swap]
    rw [e1] at hX ⊢
    rw [e2]
    exact .step _ _ _ _ he hX (feed_physical he hX)

private theorem path_add {X Y : Profile} {s : GSlot} (h : ReflTransGen (Feed i) X Y)
    (hc : X.cols.card + 1 ≤ gw i) (hs : 1 ≤ s.u ∧ s.u ≤ s.b ∧ s.b ≤ i.1 + 1)
    (hcards : s.cards = 0) : ReflTransGen (Feed i) (X.add s) (Y.add s) := by
  induction h with
  | refl => exact .refl
  | tail hxy hf ih =>
    refine ih.tail (feed_add hf (add_physical hf.source ?_ hs hcards))
    rw [path_cols_card hxy]; exact hc

private theorem mem_of_drawStart {K : Stock} {l : Bool} :
    ∀ {b r : ℕ}, drawStart K l b ≤ r → r < b → (l, r) ∈ K
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | b + 1, r, h1, h2 => by
    simp only [drawStart] at h1
    split_ifs at h1 with hb
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
      · exact mem_of_drawStart h1 h
      · exact hb
    · omega

private theorem band_cons {l : Bool} {t b : ℕ} (h : t < b) :
    band l t b = (l, t) ::ₘ band l (t + 1) b := by
  unfold band
  rw [show b - t = (b - (t + 1)) + 1 by omega, List.range'_succ]
  simp

private theorem sub_band_erase {K : Stock} {l : Bool} {t b : ℕ} (h : t < b) :
    (K - band l (t + 1) b).erase (l, t) = K - band l t b := by
  rw [band_cons h]
  ext z
  by_cases hz : z = (l, t)
  · subst hz
    simp only [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_cons_self]
    omega
  · simp only [Multiset.count_erase_of_ne hz, Multiset.count_sub, Multiset.count_cons_of_ne hz]

private theorem mem_sub_band {K : Stock} {l : Bool} {t b : ℕ} (hK : (l, t) ∈ K) :
    (l, t) ∈ K - band l (t + 1) b := by
  have h0 : (band l (t + 1) b).count (l, t) = 0 :=
    Multiset.count_eq_zero.2 fun h => by have := mem_band.1 h; omega
  rw [← Multiset.count_pos, Multiset.count_sub, h0, Nat.sub_zero]
  exact Multiset.count_pos.2 hK

/- If the profile with the new empty reservation is physical, successive feeds can fill that
slot to its greedy activation. -/
private theorem fill {X : Profile} {l : Bool} {b : ℕ} (hX : (X.add (.free l b b)).Physical i) :
    ReflTransGen (Feed i) (X.add (.free l b b)) (X.activate l b) := by
  have hd := drawStart_le X.stock l b
  have key : ∀ m, m ≤ b - drawStart X.stock l b →
      ReflTransGen (Feed i) (X.add (.free l b b))
        ⟨.free l b (b - m) ::ₘ X.cols, X.stock - band l (b - m) b⟩ ∧
      (Profile.mk (.free l b (b - m) ::ₘ X.cols) (X.stock - band l (b - m) b)).Physical i := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : (Profile.mk (.free l b (b - 0) ::ₘ X.cols) (X.stock - band l (b - 0) b)) =
          X.add (.free l b b) := by
        simp [Profile.add, band]
      rw [e]
      exact ⟨.refl, hX⟩
    | succ m ih =>
      intro hm
      obtain ⟨hp, hph⟩ := ih (by omega)
      have htb : b - (m + 1) < b := by omega
      have h1 : b - m = b - (m + 1) + 1 := by omega
      rw [h1] at hp hph
      have hK : (l, b - (m + 1)) ∈ X.stock := mem_of_drawStart (by omega) htb
      have hf := feed_at hph (a := .free l b (b - (m + 1) + 1)) (x := b - (m + 1))
        (Multiset.mem_cons_self _ _) rfl (mem_sub_band hK)
      have e : feedAt ⟨.free l b (b - (m + 1) + 1) ::ₘ X.cols, X.stock - band l (b - (m + 1) + 1) b⟩
          (.free l b (b - (m + 1) + 1)) (b - (m + 1)) =
          ⟨.free l b (b - (m + 1)) ::ₘ X.cols, X.stock - band l (b - (m + 1)) b⟩ := by
        simp only [feedAt, Multiset.erase_cons_head, GSlot.atTip, GSlot.free]
        rw [sub_band_erase htb]
      rw [e] at hf
      exact ⟨hp.tail hf, hf.target⟩
  obtain ⟨hp, -⟩ := key (b - drawStart X.stock l b) le_rfl
  rw [show b - (b - drawStart X.stock l b) = drawStart X.stock l b by omega] at hp
  exact hp

private theorem reserve_reduce {l : Bool} {b : ℕ}
    (hQ : (P.add (.free l b b)).Physical i) (hp : Settles i P U)
    (hq : Settles i (P.add (.free l b b)) V) : Reduce i V U := by
  have hs : 1 ≤ (GSlot.free l b b).u ∧ (GSlot.free l b b).u ≤ (GSlot.free l b b).b ∧
      (GSlot.free l b b).b ≤ i.1 + 1 :=
    hQ.1.2.1 _ (Multiset.mem_cons_self _ _)
  have hcards : (GSlot.free l b b).cards = 0 := by simp [GSlot.cards, GSlot.free, band]
  have hcP : P.cols.card + 1 ≤ gw i := by simpa [Profile.add] using hQ.1.1
  have hcU : U.cols.card = P.cols.card := path_cols_card hp.2.1
  have h1 := path_add hp.2.1 hcP hs hcards
  have hUs : (U.add (.free l b b)).Physical i := add_physical hp.2.2.1 (hcU ▸ hcP) hs hcards
  have h2 := fill hUs
  have hT : (U.activate l b).Physical i := path_physical h2 hUs
  have hset : (U.activate l b).settled := settled_activate hp.2.2.2 l b
  have hsame := settle_same hq ⟨hQ, h1.trans h2, hT, hset⟩
  refine ⟨hq.2.2.1.good hq.2.2.2, U.activate l b, hsame, hp.2.2.1.good hp.2.2.2, hT.good hset, l,
    b, .plain ⟨?_, ?_, ?_⟩ (.inr hp.2.2.1.2), rfl⟩
  · simp only [Profile.spare]; omega
  · exact valid_of_card_le _ hp.2.2.1.2
  · exact valid_of_card_le _ ((Multiset.card_le_card (activate_le _ _ _)).trans hp.2.2.1.2)

theorem settle_step (h : PhysStep i P Q) (hp : Settles i P U) (hq : Settles i Q V) :
    Same i U V ∨ Reduce i U V ∨ Reduce i V U := by
  obtain ⟨hP, hQ, hm | hm⟩ := h
  · cases hm with
    | cell T K a x he => exact .inl (settle_same hp (settles_head (.step T K a x he hP hQ) hq))
    | reserve _ l b => exact .inr (.inr (reserve_reduce hQ hp hq))
    | exchange T K a d hl he hb =>
      exact .inl (same_of_nsame (settle_nsame _ rfl (exchange_nsame hP hl he) hp hq))
  · cases hm with
    | cell T K a x he => exact .inl (settle_same (settles_head (.step T K a x he hQ hP) hp) hq)
    | reserve _ l b => exact .inr (.inl (reserve_reduce hP hq hp))
    | exchange T K a d hl he hb =>
      exact .inl (same_of_nsame (settle_nsame _ rfl (exchange_nsame hQ hl he) hq hp)).symm

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
