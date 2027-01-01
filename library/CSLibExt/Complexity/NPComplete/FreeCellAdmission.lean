/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellSettle
import CSLibExt.Complexity.NPComplete.FreeCellProfileBridge

/-!
# Simulating admissible FreeCell reservations

For a full block, the new slot itself can be part of the bank. A partial block may instead
need to be reached through the joint reservation of two slots, exchanging their tips. The
draw on the lower of the two after the upper one has only single copies, so the branching
in this construction still gives a polynomial bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open MetaMathlibExt BitstringEncoding

/-! ### Routes and their simulations -/

-- Each primitive operation has a polynomial simulation in either direction. Use a
-- common unit of cost for them before converting the total into a number of macro steps.
private inductive Route (i : FreeCellInstance) : ℕ → Profile → Profile → Prop
  | stay {P k} : Route i k P P
  | bank {U P Q} (h : U.Good i) (hp : BankRep i U P) (hq : BankRep i U Q) : Route i 1 P Q
  | phys {P Q} (h : PhysStep i P Q) : Route i 1 P.live Q.live
  | swap {P Q} (h : Exchange i P Q) : Route i 1 (P.real i) (Q.real i)
  | trans {P Q T k j} (p : Route i k P Q) (q : Route i j Q T) : Route i (k + j) P T
  | mono {P Q k j} (p : Route i k P Q) (h : k ≤ j) : Route i j P Q

variable {i : FreeCellInstance} {P Q T : Profile} {k t b d j e r : ℕ} {l m : Bool} {K : Stock}

private theorem Route.symm (h : Route i k P Q) : Route i k Q P := by
  induction h with
  | stay => exact .stay
  | bank g hp hq => exact .bank g hq hp
  | phys h => exact .phys ⟨h.2.1, h.1, h.2.2.symm⟩
  | swap h => exact .swap h.symm
  | trans _ _ ih jh => rw [Nat.add_comm]; exact jh.trans ih
  | mono _ h ih => exact ih.mono h

private theorem Route.sim {B D : ℕ} (h : Route i k P Q) (hw : WellFormed i) (hD : 1 ≤ D)
    (hb : ∀ U P Q, U.Good i → BankRep i U P → BankRep i U Q → Sim i B D P Q)
    (hx : ∀ P Q, Exchange i P Q → Sim i B D (P.real i) (Q.real i)) :
    Sim i B (k * D) P Q := by
  induction h with
  | stay => exact .refl
  | bank g hp hq => rw [Nat.one_mul]; exact hb _ _ _ g hp hq
  | phys h =>
    intro s hs he
    obtain ⟨u, hu, eu, hm⟩ := phys_lift hw hs h he
    refine ⟨u, hu, eu, ?_⟩
    rw [Nat.one_mul]
    rcases hm with rfl | hm
    · exact .here ⟨.refl _, .refl _⟩
    · exact (RWithin.single (.inl hm)).mono hD
  | swap h => rw [Nat.one_mul]; exact hx _ _ h
  | trans _ _ ih jh => rw [Nat.add_mul]; exact ih.trans jh
  | mono _ h ih => exact ih.mono le_rfl (Nat.mul_le_mul_right _ h)

-- Charge a block of n+3 primitive operations per leg. This includes filling one slot
-- from cells, with a bank adjustment at each end.
private def Legs (i : FreeCellInstance) (k : ℕ) (P Q : Profile) : Prop :=
  Route i (k * (i.1 + 3)) (P.real i) (Q.real i)

private theorem Legs.symm (h : Legs i k P Q) : Legs i k Q P := Route.symm h

private theorem Legs.trans (h : Legs i k P Q) (g : Legs i t Q T) : Legs i (k + t) P T := by
  rw [Legs, Nat.add_mul]
  exact Route.trans h g

private theorem Legs.mono (h : Legs i k P Q) (he : k ≤ t) : Legs i t P Q :=
  Route.mono h (Nat.mul_le_mul_right _ he)

private theorem Legs.swap (h : Exchange i P Q) : Legs i 1 P Q :=
  Route.mono (.swap h) (by rw [Nat.one_mul]; omega)

/-! ### Plain activations -/

-- When the stock fits, move each card in turn from its cell to the new column.
private theorem fill_slot {a : GSlot} {T : Multiset GSlot} {K : Stock} {u : ℕ}
    (hu : u ≤ a.u) (hp : (Profile.mk (a ::ₘ T) (band a.l u a.u + K)).Physical i) :
    Route i (a.u - u) (Profile.mk (a ::ₘ T) (band a.l u a.u + K)).live
      (Profile.mk (a.atTip u ::ₘ T) K).live := by
  rcases hu.eq_or_lt with rfl | hlt
  · simpa [band, GSlot.atTip] using
      (Route.stay (i := i) (P := (Profile.mk (a ::ₘ T) K).live) (k := 0))
  let x := a.u - 1
  have hx : a.u = x + 1 := by dsimp only [x]; omega
  have hl : u ≤ x := by omega
  have hband : band a.l u a.u + K = (a.l, x) ::ₘ (band a.l u x + K) := by
    rw [hx, band_split hl (Nat.le_succ x), add_comm (band a.l u x), add_assoc]
    have h₁ : band a.l x x.succ = {(a.l, x)} := by simp [band]
    rw [h₁, Multiset.singleton_add]
  rw [hband] at hp ⊢
  have hq := feed_physical hx hp
  have hstep : PhysStep i ⟨a ::ₘ T, (a.l, x) ::ₘ (band a.l u x + K)⟩
      ⟨a.atTip x ::ₘ T, band a.l u x + K⟩ := ⟨hp, hq, .inl (.cell _ _ _ _ hx)⟩
  have hrest := fill_slot (a := a.atTip x) (T := T) (K := K) (u := u) hl hq
  exact ((Route.phys hstep).trans hrest).mono (by change 1 + (x - u) ≤ _; omega)
termination_by a.u - u
decreasing_by change x - u < _; omega

private theorem ceiling_bounds (h : (P.activate l b).Good i) : 1 ≤ b ∧ b ≤ i.1 + 1 := by
  obtain ⟨hu, hl, hh⟩ := h.1.2.1 _ (Multiset.mem_cons_self _ _)
  exact ⟨hu.trans hl, hh⟩

private theorem fill_from_stock (hp : P.Good i) (hq : (P.activate l b).Good i)
    (hc : P.stock.card ≤ gc i) : Legs i 1 P (P.activate l b) := by
  obtain ⟨hb, hn⟩ := ceiling_bounds hq
  let a := GSlot.free l b b
  have hs : (Profile.mk (a ::ₘ P.cols) P.stock).Physical i := by
    refine ⟨⟨?_, ?_, hp.1.2.2.1, ?_⟩, hc⟩
    · simpa only [Profile.activate, Multiset.card_cons] using hq.1.1
    · intro z hz
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact ⟨hb, le_rfl, hn⟩
      · exact hp.1.2.1 _ hz
    · simpa [Profile.inventory, a, GSlot.cards, GSlot.free, band] using hp.1.2.2.2
  have hstock : band l (drawStart P.stock l b) b + activate P.stock l b = P.stock :=
    add_tsub_cancel_of_le (band_drawStart_le ..)
  have hf : Route i (b - drawStart P.stock l b) P.live (P.activate l b).live := by
    have hfill := fill_slot (i := i) (a := a) (T := P.cols) (K := activate P.stock l b)
      (u := drawStart P.stock l b) (drawStart_le P.stock l b) (by
        change (Profile.mk (a ::ₘ P.cols) (band l (drawStart P.stock l b) b + _)).Physical i
        rwa [hstock])
    have he : (Profile.mk (a ::ₘ P.cols) P.stock).live = P.live := by
      simp [Profile.live, a, GSlot.empty, GSlot.free]
    change Route i (b - drawStart P.stock l b)
      (Profile.mk (a ::ₘ P.cols) (band l (drawStart P.stock l b) b + activate P.stock l b)).live
      (P.activate l b).live at hfill
    rwa [hstock, he] at hfill
  have hphys : P.Physical i := ⟨hp.1, hc⟩
  have hphys' : (P.activate l b).Physical i :=
    ⟨hq.1, (Multiset.card_le_card (activate_le ..)).trans hc⟩
  have before := Route.bank hp (good_bank hp) hphys.bank
  have after := Route.bank hq hphys'.bank (good_bank hq)
  exact ((before.trans hf).trans after).mono (by rw [Nat.one_mul]; omega)

private theorem bank_activation (hq : (P.activate l b).Good i)
    (he : 2 ≤ P.spare i) (ha : Auxiliary P.stock l b) :
    BankRep i P ((P.activate l b).real i) := by
  obtain ⟨R, H, hr, hh, eq⟩ := good_bank hq
  have hsp := spare_activate hq
  by_cases hd : drawStart P.stock l b = b
  · change Bank (activate P.stock l b) _ _ _ at hr
    rw [activate_empty hd] at hr
    refine ⟨R, H, hr.mono (by omega), hh, ?_⟩
    rw [eq]
    simp [Profile.activate, Profile.live, Multiset.cons_add, GSlot.free, GSlot.empty, hd]
  · have hpos := lt_of_le_of_ne (drawStart_le P.stock l b) hd
    have h := Bank.cons (ha.resolve_right hd) hpos hr
    refine ⟨_, H, h.mono (by omega), hh, ?_⟩
    rw [eq]
    simp only [Profile.activate, Multiset.add_cons, Multiset.cons_add]

private theorem plain (hp : P.Good i) (hq : (P.activate l b).Good i)
    (h : Auxiliary P.stock l b ∨ P.stock.card ≤ gc i) : Legs i 1 P (P.activate l b) := by
  by_cases hc : P.stock.card ≤ gc i
  · exact fill_from_stock hp hq hc
  have he : 2 ≤ P.spare i := by
    by_contra! hn
    obtain ⟨I, hI, -, hK⟩ := hp.2.2
    have hnil : I = [] := List.length_eq_zero_iff.1 (by omega)
    exact hc (by simpa [hnil, bands] using hK)
  exact Route.mono (.bank hp (good_bank hp) (bank_activation hq he (h.resolve_right hc)))
    (by rw [Nat.one_mul]; omega)

/-! ### Comparing two orders of activation -/

private theorem spare_child (he : P.spare i = e + 1) (hq : (P.activate l b).Good i) :
    (P.activate l b).spare i = e := by
  exact Nat.succ.inj ((spare_activate hq).symm.trans he)

private theorem positive_good (hp : P.Good i) (he : P.spare i = e + 1)
    (h : drawStart P.stock l b < b) (hv : Valid (gc i) e (activate P.stock l b)) :
    (P.activate l b).Good i := by
  have hm : (l, b - 1) ∈ P.stock := draw_mem (b := b) (by omega) (by omega)
  have hn : b - 1 ≤ i.1 := (hp.1.2.2.1 _ hm).2
  exact hp.activate (by omega) (by omega) (by omega) (by rwa [he])

private theorem joint_good (he : P.spare i = e + 1) (hm : (P.activate m d).Good i)
    (hl : (P.activate l b).Good i) (h : Admit (gc i) e (activate P.stock m d) l b) :
    ((P.activate m d).activate l b).Good i ∧ ((P.activate l b).activate m d).Good i := by
  obtain ⟨hb, hn⟩ := ceiling_bounds hl
  obtain ⟨hd, hr⟩ := ceiling_bounds hm
  obtain ⟨hpos, -, hv⟩ := h.ready
  constructor
  · apply hm.activate (by rwa [spare_child he hm]) hb hn
    rw [spare_child he hm]
    exact hv
  · apply hl.activate (by rwa [spare_child he hl]) hd hr
    rw [spare_child he hl, Profile.activate]
    rw [activate_comm] at hv
    exact hv

private theorem commute_separate (h : Separate P.stock l b m d) :
    (P.activate m d).activate l b = (P.activate l b).activate m d := by
  have g : Separate P.stock m d l b := by
    rcases h with h | h | h
    · exact .inl (Ne.symm h)
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  apply Profile.ext
  · simp only [Profile.activate, activate, draw_outside h, draw_outside g]
    exact Multiset.cons_swap ..
  · exact activate_comm ..

-- In the overlapping case the original tips agree, so cancellation in the two-element
-- multiset of new tips leaves the same second tip in either order.
private theorem joint_swap (he : P.spare i = e + 1)
    (hs : drawStart P.stock l j = drawStart P.stock l b)
    (hg : JointGap (gc i) (e + 1) P.stock l j b)
    (hj : (P.activate l j).Good i) (h₁ : ((P.activate l j).activate l b).Good i)
    (h₂ : ((P.activate l b).activate l j).Good i) :
    Legs i 1 ((P.activate l j).activate l b) ((P.activate l b).activate l j) := by
  let u := drawStart P.stock l j
  let v := drawStart (activate P.stock l b) l j
  have hv : drawStart (activate P.stock l j) l b = v := by
    have h := drawTips_comm P.stock l j l b
    rw [hs] at h
    simpa using h
  have hc : ((P.activate l j).activate l b).cols =
      GSlot.free l j u ::ₘ GSlot.free l b v ::ₘ P.cols := by
    simp only [Profile.activate, hv, u]
    exact Multiset.cons_swap ..
  have hd : ((P.activate l b).activate l j).cols =
      GSlot.free l j v ::ₘ GSlot.free l b u ::ₘ P.cols := by
    simp only [Profile.activate, v, u, hs]
  have hk : ((P.activate l j).activate l b).stock = ((P.activate l b).activate l j).stock :=
    activate_comm ..
  have huv : u ≤ v := draw_anti (activate_le ..)
  rcases huv.eq_or_lt with h | h
  · have eq : (P.activate l j).activate l b = (P.activate l b).activate l j :=
      Profile.ext (by rw [hc, hd, h]) hk
    rw [eq]; exact Route.stay
  apply Legs.swap
  refine ⟨h₁, h₂, P.cols, GSlot.free l j u, GSlot.free l b v, hc, hk, hd, rfl, h,
    drawStart_le .., ?_⟩
  have hsp := spare_child he hj
  have hsp' := spare_activate h₁
  have hz : ((P.activate l j).activate l b).spare i = e + 1 - 2 := by omega
  rw [hz, hk]
  exact hg

/-! ### A quadratic bound on the number of legs -/

-- A single-layer draw stays single on every smaller stock. At a pivot only one
-- recursive obligation can retain double ranks. Each of the two other obligations
-- becomes empty if the original draw already consisted of singles.
private def Singles (K : Stock) (l : Bool) (b : ℕ) :=
  ∀ z, drawStart K l b ≤ z → z < b → K.count (l, z) ≤ 1

open Classical in
private noncomputable def allowance (e : ℕ) (K : Stock) (l : Bool) (b : ℕ) :=
  if Singles K l b then 6 * e + 1 else 6 * e * e + 1

open Classical in
private noncomputable def side (e : ℕ) (K : Stock) (l : Bool) (b : ℕ) :=
  if Singles K l b then 1 else 6 * e + 1

private noncomputable def cost (e : ℕ) (K : Stock) (l : Bool) (b : ℕ) :=
  if drawStart K l b = b then 1 else allowance e K l b

private theorem allowance_succ (e : ℕ) (K : Stock) (l : Bool) (b : ℕ) :
    allowance (e + 1) K l b = allowance e K l b + 2 * side e K l b + 4 := by
  simp only [allowance, side]
  split <;> simp only [Nat.mul_succ, Nat.add_mul]
  omega

private theorem allowance_le : allowance e K l b ≤ 6 * e * e + 1 := by
  unfold allowance
  split
  · by_cases h : e = 0
    · simp [h]
    · have := Nat.le_mul_of_pos_right (6 * e) (Nat.pos_of_ne_zero h)
      omega
  · exact le_rfl

private theorem cost_pos : 1 ≤ cost e K l b := by
  unfold cost allowance
  split_ifs <;> omega

private theorem cost_le {H : Stock} (h : H ≤ K) : cost e H l b ≤ allowance e K l b := by
  have hs (hs : Singles K l b) : Singles H l b := fun z hz hb =>
    (Multiset.count_le_of_le _ h).trans (hs z ((draw_anti h).trans hz) hb)
  by_cases hd : Singles K l b
  · simp only [cost, allowance, hs hd, hd, ↓reduceIte]; split <;> omega
  · rw [allowance, ite_eq_right hd, cost]
    split
    · omega
    · exact allowance_le

private theorem cost_side (hk : Thin K) (hj : j ≤ b)
    (hs : drawStart K l j = drawStart K l b) (hr : b ≤ r)
    (he : drawStart K l r = drawStart K l b) :
    cost e (activate K l r) l j ≤ side e K l b := by
  let H := activate K l r
  have hu : drawStart K l b ≤ drawStart H l j := hs.ge.trans (draw_anti (activate_le ..))
  have bounds (z : ℕ) (hz : drawStart H l j ≤ z) (hz' : z < j) :
      H.count (l, z) = K.count (l, z) - 1 := by
    have hm : (l, z) ∈ band l (drawStart K l r) r := mem_band.2 ⟨rfl, by omega, by omega⟩
    exact (Multiset.count_sub ..).trans (by rw [Multiset.count_eq_one_of_mem (nodup_band ..) hm])
  have hsingle : Singles H l j := by
    intro z hz hz'
    rw [bounds z hz hz']
    have := hk.1 (l, z)
    omega
  change cost e H l j ≤ _
  by_cases h : Singles K l b
  · have hem : drawStart H l j = j := by
      rcases (drawStart_le H l j).eq_or_lt with heq | hlt
      · exact heq
      have hpos := Multiset.count_pos.2 (draw_mem (K := H) (l := l) le_rfl hlt)
      rw [bounds _ le_rfl hlt] at hpos
      have := h _ hu (hlt.trans_le hj)
      omega
    simp [cost, side, hem, h]
  · simp only [side, h, ↓reduceIte, cost, allowance, hsingle]
    split <;> omega

/-! ### Realization by induction on the number of spare columns -/

-- Recursive hypotheses quantify over profiles, not just stocks: two child proofs
-- can be used with different slots held fixed, but both have one spare column fewer.
private def Available (i : FreeCellInstance) (e : ℕ) :=
  ∀ {P : Profile} {l : Bool} {b : ℕ}, P.Good i → P.spare i = e → (P.activate l b).Good i →
    Admit (gc i) e P.stock l b → Legs i (cost e P.stock l b) P (P.activate l b)

private theorem outside_route (ih : Available i e) (hp : P.Good i) (he : P.spare i = e + 1)
    (hq : (P.activate l b).Good i) (hw : Whole P.stock m d) (hd : drawStart P.stock m d < d)
    (hs : Separate P.stock l b m d) (h : Admit (gc i) e (activate P.stock m d) l b) :
    Legs i (allowance (e + 1) P.stock l b) P (P.activate l b) := by
  have hm := positive_good hp he hd h.ready.2.1
  obtain ⟨hu, hv⟩ := joint_good he hm hq h
  have first := plain hp hm (.inl (.inl hw))
  have mid := ih hm (spare_child he hm) hu h
  have last := plain hq hv (.inl (.inl (fun ht => hw (Multiset.mem_of_le (activate_le ..) ht))))
  rw [commute_separate hs] at mid
  have hc := cost_le (l := l) (b := b) (e := e) (activate_le P.stock m d)
  refine ((first.trans mid).trans last.symm).mono ?_
  rw [allowance_succ]
  change 1 + cost e (activate P.stock m d) l b + 1 ≤ _
  omega

-- Adjoin a whole block and exchange the two new tips. The recursive call below this
-- direct edge has only single ranks left on its draw.
private theorem direct_route (ih : Available i e) (hp : P.Good i) (he : P.spare i = e + 1)
    (hj : (P.activate l j).Good i) (hw : Whole P.stock l r) (hd : drawStart P.stock l r < r)
    (hs : drawStart P.stock l j = drawStart P.stock l r)
    (h : Admit (gc i) e (activate P.stock l r) l j) (hg : JointGap (gc i) (e + 1) P.stock l j r) :
    Legs i (1 + cost e (activate P.stock l r) l j + 1 + 1) P (P.activate l j) := by
  have hr := positive_good hp he hd h.ready.2.1
  obtain ⟨hu, hv⟩ := joint_good he hr hj h
  have first := plain hp hr (.inl (.inl hw))
  have mid := ih hr (spare_child he hr) hu h
  have sw := joint_swap he hs hg hj hv hu
  have last := plain hj hv (.inl (.inl (fun ht => hw (Multiset.mem_of_le (activate_le ..) ht))))
  exact ((first.trans mid).trans sw.symm).trans last.symm

private theorem pivot_route (ih : Available i e) (hp : P.Good i) (he : P.spare i = e + 1)
    (hq : (P.activate l b).Good i) (hj : j < b) (hd : drawStart P.stock l j < j)
    (hs : drawStart P.stock l j = drawStart P.stock l b)
    (h₁ : Admit (gc i) e (activate P.stock l j) l b)
    (h₂ : Admit (gc i) e (activate P.stock l b) l j) (hg : JointGap (gc i) (e + 1) P.stock l j b) :
    Legs i (allowance (e + 1) P.stock l b) P (P.activate l b) := by
  have hJ := positive_good hp he hd h₁.ready.2.1
  obtain ⟨hu, hv⟩ := joint_good he hJ hq h₁
  obtain ⟨r, hr, hw, hstart, h₂', hg'⟩ := raise_pair (e := e + 1) hp.thin hd hj hs h₂ hg
  have first := direct_route ih hp he hJ hw (by omega) (hs.trans hstart.symm) h₂' hg'
  have p₁ := ih hJ (spare_child he hJ) hu h₁
  have p₂ := ih hq (spare_child he hq) hv h₂
  have sw := joint_swap he hs hg hJ hu hv
  have main := cost_le (l := l) (b := b) (e := e) (activate_le P.stock l j)
  have left := cost_side (e := e) hp.thin hj.le hs hr hstart
  have right := cost_side (e := e) hp.thin hj.le hs le_rfl rfl
  refine (((first.trans p₁).trans sw).trans p₂.symm).mono ?_
  rw [allowance_succ]
  simp only [Profile.activate]
  omega

private theorem available (i : FreeCellInstance) (e : ℕ) : Available i e := by
  induction e with
  | zero =>
    intro P l b _ _ _ h
    exact (Nat.lt_irrefl _ h.ready.1).elim
  | succ e ih =>
    intro P l b hp he hq h
    by_cases hem : drawStart P.stock l b = b
    · rw [cost, ite_eq_left hem]
      exact plain hp hq (.inl (.inr hem))
    rw [cost, ite_eq_right hem]
    cases h with
    | plain _ h =>
      exact (plain hp hq h).mono (by unfold allowance; split <;> omega)
    | outside _ hw hd hs h =>
      exact outside_route ih hp he hq hw hd hs h
    | @direct _ _ _ _ r _ hb hw hd hs _ h hg =>
      have p := direct_route ih hp he hq hw (by omega) hs h hg
      have hc := cost_side (e := e) hp.thin (j := b) le_rfl rfl hb.le hs.symm
      exact p.mono (by rw [allowance_succ]; omega)
    | pivot _ hj hd hs h₁ h₂ hg =>
      exact pivot_route ih hp he hq hj hd hs h₁ h₂ hg

private theorem activation_route (h : Activation i P Q) :
    Route i ((6 * (4 * i.1) * (4 * i.1) + 1) * (i.1 + 3)) (P.real i) (Q.real i) := by
  obtain ⟨hp, hq, l, b, ha, rfl⟩ := h
  have path := available i (P.spare i) hp rfl hq ha
  have hsp : P.spare i ≤ 4 * i.1 := (Nat.sub_le _ _).trans (min_le_right _ _)
  have hc := (cost_le (K := P.stock) (e := P.spare i) (l := l) (b := b) le_rfl).trans
    allowance_le
  exact Legs.mono path (hc.trans (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsp) hsp) 1))

theorem admit_sim (hb : PolySim fun i P Q => ∃ U, U.Good i ∧ BankRep i U P ∧ BankRep i U Q)
    (hx : PolySim (OnReal Exchange)) :
    PolySim (OnReal fun i P Q => Activation i P Q ∨ Activation i Q P) := by
  obtain ⟨D, B, hD⟩ := hb
  obtain ⟨F, G, hF⟩ := hx
  let X : Polynomial ℕ := Polynomial.X
  refine ⟨(6 * (4 * X) * (4 * X) + 1) * (X + 3) * (D + F + 1), B + G, ?_⟩
  rintro i hw _ _ ⟨P, Q, h, rfl, rfl⟩
  have path : Route i ((6 * (4 * i.1) * (4 * i.1) + 1) * (i.1 + 3)) (P.real i) (Q.real i) :=
    h.elim activation_route (fun g => (activation_route g).symm)
  simp only [X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  refine path.sim hw (by omega) ?_ ?_
  · intro U P Q hU hp hq
    exact (hD i hw _ _ ⟨U, hU, hp, hq⟩).mono (by omega) (by omega)
  · intro P Q h
    exact (hF i hw _ _ ⟨P, Q, h, rfl, rfl⟩).mono (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
