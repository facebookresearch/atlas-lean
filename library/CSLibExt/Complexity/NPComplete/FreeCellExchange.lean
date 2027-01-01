/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellBank
public import CSLibExt.Complexity.NPComplete.FreeCellTrim

/-!
# Tip exchanges in FreeCell profiles

A gap can be crossed using vacant cells or by activating a whole stock block or an empty slot.
An intermediate tip splits the transfer into two shorter ones. The upper part moves twice, but
its certificate need be supplied only once.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

inductive Gap (c : ℕ) : ℕ → Stock → Bool → ℕ → ℕ → Prop
  | same {e K l u} : Gap c e K l u u
  | cells {e K l u v} (h : v + K.card ≤ u + c + 1) : Gap c e K l u v
  | use {e K l u v m b} (ha : Auxiliary K m b) (hp : Valid c e (activate K m b))
      (hg : Gap c e (activate K m b) l u v) : Gap c (e + 1) K l u v
  | split {e K l u v b} (ha : Auxiliary K l b) (hp : Valid c e (activate K l b))
      (h₁ : u < drawStart K l b) (h₂ : drawStart K l b < v)
      (hg : Gap c e (activate K l b) l u (drawStart K l b))
      (hh : Gap c e (activate K l b) l (drawStart K l b) v) : Gap c (e + 1) K l u v

variable {c e f u v b : ℕ} {K : Stock} {l : Bool} {i : FreeCellInstance} {P Q T : Profile}

theorem Gap.mono (h : Gap c e K l u v) (hef : e ≤ f) : Gap c f K l u v := by
  induction h generalizing f with
  | same => exact .same
  | cells h => exact .cells h
  | use ha hp _ ih =>
    cases f with
    | zero => omega
    | succ f => exact .use ha (valid_mono hp (by omega)) (ih (by omega))
  | split ha hp h₁ h₂ _ _ ih jh =>
    cases f with
    | zero => omega
    | succ f =>
      exact .split ha (valid_mono hp (by omega)) h₁ h₂ (ih (by omega)) (jh (by omega))

theorem Gap.restrict (h : Gap c e K l u v) {x y : ℕ} (hx : u ≤ x) (hxy : x ≤ y)
    (hy : y ≤ v) : Gap c e K l x y := by
  induction h generalizing x y with
  | same => rw [show x = y by omega]; exact .same
  | cells h => exact .cells (by omega)
  | use ha hp _ ih => exact .use ha hp (ih hx hxy hy)
  | @split e K l u v b ha hp h₁ h₂ _ _ ih jh =>
    by_cases hl : y ≤ drawStart K l b
    · exact .use ha hp (ih hx hxy hl)
    by_cases hr : drawStart K l b ≤ x
    · exact .use ha hp (jh hr hxy hy)
    exact .split ha hp (by omega) (by omega) (ih hx (by omega) le_rfl) (jh le_rfl (by omega) hy)

theorem Gap.trim (h : Gap c e K l u v) {m x r} (ht : Trim K m x r) (hk : Thin K) :
    Gap c e (K - band m x r) l u v := by
  induction h generalizing r with
  | same => exact .same
  | cells h =>
    exact .cells ((Nat.add_le_add_left (Multiset.card_le_card (Multiset.sub_le_self ..)) _).trans h)
  | @use e K l u v n b ha hp hg ih =>
    obtain ⟨d, hd, -, eq⟩ := ht.follow ha
    have hk' := hk.mono (activate_le K n b)
    rcases eq with eq | ⟨y, htr, eq⟩
    · exact .use hd (eq.symm ▸ hp) (eq.symm ▸ hg)
    · refine .use hd ?_ ?_ <;> rw [eq]
      · exact htr.valid hk' hp
      · exact ih htr hk'
  | @split e K l u v b ha hp h₁ h₂ hg hh ih jh =>
    obtain ⟨d, hd, hs, eq⟩ := ht.follow ha
    have hk' := hk.mono (activate_le K l b)
    refine .split hd ?_ (by rwa [hs]) (by rwa [hs]) ?_ ?_
    · rcases eq with eq | ⟨y, htr, eq⟩ <;> rw [eq]
      · exact hp
      · exact htr.valid hk' hp
    · rw [hs]
      rcases eq with eq | ⟨y, htr, eq⟩ <;> rw [eq]
      · exact hg
      · exact ih htr hk'
    · rw [hs]
      rcases eq with eq | ⟨y, htr, eq⟩ <;> rw [eq]
      · exact hh
      · exact jh htr hk'

-- Only gaps between present tips contribute to reachability of tip values.
def Link (i : FreeCellInstance) (P : Profile) : Point → Point → Prop :=
  EqvGen fun x y => x ∈ P.tips ∧ y ∈ P.tips ∧ x.1 = y.1 ∧ x.2 ≤ y.2 ∧
    Gap (gc i) (P.spare i) P.stock x.1 x.2 y.2

def labels (i : FreeCellInstance) (P : Profile) :=
  P.cols.map fun a => (a.base, a.l, a.b, Link i P a.tip)

def Same (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.stock = Q.stock ∧ P.tips = Q.tips ∧ labels i P = labels i Q

theorem Same.refl : Same i P P := ⟨rfl, rfl, rfl⟩

theorem Same.symm (h : Same i P Q) : Same i Q P := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Same.trans (h : Same i P Q) (g : Same i Q T) : Same i P T :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

theorem Same.card_eq (h : Same i P Q) : P.cols.card = Q.cols.card := by
  simpa only [Profile.tips, Multiset.card_map] using congrArg Multiset.card h.2.1

theorem link_eq_of (hk : P.stock = Q.stock) (ht : P.tips = Q.tips) : Link i P = Link i Q := by
  have he : P.spare i = Q.spare i := by
    have hc : P.cols.card = Q.cols.card := by
      simpa only [Profile.tips, Multiset.card_map] using congrArg Multiset.card ht
    rw [Profile.spare, Profile.spare, hc]
  rw [Link, Link, ht, he, hk]

theorem Same.link_eq (h : Same i P Q) : Link i P = Link i Q := link_eq_of h.1 h.2.1

variable {x y z : Point} {p q : ℕ}

theorem Link.refl : Link i P x x := EqvGen.refl _

theorem Link.symm (h : Link i P x y) : Link i P y x := EqvGen.symm _ _ h

theorem Link.trans (h : Link i P x y) (g : Link i P y z) : Link i P x z :=
  EqvGen.trans _ _ _ h g

theorem Link.eq (h : Link i P x y) : Link i P x = Link i P y := by
  funext z
  exact propext ⟨fun f => h.symm.trans f, fun f => h.trans f⟩

theorem Link.lane (h : Link i P x y) : x.1 = y.1 := by
  induction h with
  | rel _ _ h => exact h.2.2.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def NoTip (P : Profile) (l : Bool) (u v : ℕ) : Prop :=
  ∀ r, (l, r) ∈ P.tips → u < r → r < v → False

-- Every path from one side of a missing gap to the other must straddle that gap in one step.
theorem Link.gap (h : Link i P (l, u) (l, v)) (hu : u ≤ p) (hv : q ≤ v)
    (hp : p < q) (hn : NoTip P l p q) : Gap (gc i) (P.spare i) P.stock l p q := by
  by_contra notgap
  let side (a : Point) := a.1 = l ∧ a.2 ≤ p
  have closed {a d : Point} (e : Link i P a d) : side a ↔ side d := by
    induction e with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
    | rel a d h =>
      obtain ⟨_, hd, he, hlo, hg⟩ := h
      constructor
      · rintro ⟨ha, hle⟩
        have hl := he.symm.trans ha
        refine ⟨hl, ?_⟩
        by_contra! hh
        have hhi : q ≤ d.2 := by
          by_contra! hlt
          exact hn d.2 (by rwa [← hl, Prod.mk.eta]) hh hlt
        rw [ha] at hg
        exact notgap (hg.restrict hle hp.le hhi)
      · exact fun ⟨hf, hr⟩ => ⟨he.trans hf, hlo.trans hr⟩
  have := ((closed h).1 ⟨rfl, hu⟩).2
  exact (not_le_of_gt (hp.trans_le hv)) this

private theorem link_of_gaps {u v : ℕ} (hu : (l, u) ∈ P.tips) (hv : (l, v) ∈ P.tips) (hle : u ≤ v)
    (h : ∀ p q, u ≤ p → q ≤ v → p < q → (l, p) ∈ P.tips → (l, q) ∈ P.tips → NoTip P l p q →
      Gap (gc i) (P.spare i) P.stock l p q) : Link i P (l, u) (l, v) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact .refl
  by_cases hn : NoTip P l u v
  · exact .rel _ _ ⟨hu, hv, rfl, hlt.le, h u v le_rfl le_rfl hlt hu hv hn⟩
  unfold NoTip at hn
  push Not at hn
  obtain ⟨r, hr, h₁, h₂, -⟩ := hn
  have a := link_of_gaps hu hr h₁.le (fun p q h₃ h₄ => h p q h₃ (h₄.trans h₂.le))
  have d := link_of_gaps hr hv h₂.le (fun p q h₃ h₄ => h p q (h₁.le.trans h₃) h₄)
  exact a.trans d
termination_by v - u
decreasing_by all_goals omega

theorem Link.restrict (h : Link i P (l, u) (l, v)) (hu : u ≤ p) (hv : q ≤ v) (hp : p ≤ q)
    (hs : (l, p) ∈ P.tips) (ht : (l, q) ∈ P.tips) : Link i P (l, p) (l, q) := by
  apply link_of_gaps hs ht hp
  exact fun _ _ h₁ h₂ h₃ _ _ hn => h.gap (hu.trans h₁) (h₂.trans hv) h₃ hn

theorem Profile.Good.thin (h : P.Good i) : Thin P.stock := by
  have sub : P.stock ≤ P.inventory := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Profile.inventory, Multiset.count_add]
    exact Nat.le_add_left _ _
  exact ⟨fun z => (Multiset.count_le_of_le z sub).trans (h.1.2.2.2 z),
    fun z hz => (h.1.2.2.1 z hz).1⟩

-- Completing a partial draw changes the residual stock by a trim, not the new tip.
theorem extend_draw (h : Thin K) (hb : drawStart K l b < b) :
    ∃ d, b ≤ d ∧ Whole K l d ∧ drawStart K l d = drawStart K l b ∧
      (d = b ∨ Trim (activate K l b) l b d ∧ activate K l d = activate K l b - band l b d) := by
  obtain ⟨d, hd, hw, he⟩ := draw_block_end K l b
  refine ⟨d, hd, hw, he, ?_⟩
  rcases hd.eq_or_lt with h | hbd
  · exact .inl h.symm
  have ht : Trim (activate K l b) l b d := by
    refine ⟨hbd, fun hz => hw (Multiset.mem_of_le (activate_le ..) hz), ?_, ?_⟩
    · intro z hz hlt
      exact mem_after_sub (draw_mem (he.le.trans (hb.le.trans hz)) hlt)
        fun hm => (not_lt_of_ge hz) (mem_band.1 hm).2.2
    · have hp : (l, b - 1) ∈ band l (drawStart K l b) b :=
        mem_band.2 ⟨rfl, by omega, by omega⟩
      rw [activate, Multiset.count_sub, Multiset.count_eq_one_of_mem (nodup_band ..) hp]
      have := h.1 (l, b - 1)
      omega
  have hd' : activate K l d = activate K l b - band l b d := by
    rw [activate, he, band_split hb.le hd, activate, tsub_tsub]
  exact .inr ⟨ht, hd'⟩

private theorem complete_draw (h : Thin K) (hv : Valid c e (activate K l b)) :
    ∃ d, Auxiliary K l d ∧ drawStart K l d = drawStart K l b ∧
      Valid c e (activate K l d) ∧ ∀ m x y, Gap c e (activate K l b) m x y →
        Gap c e (activate K l d) m x y := by
  rcases (drawStart_le K l b).eq_or_lt with h₀ | hb
  · exact ⟨b, .inr h₀, rfl, hv, fun _ _ _ g => g⟩
  obtain ⟨d, -, hw, he, hres⟩ := extend_draw h hb
  rcases hres with rfl | ⟨ht, hd'⟩
  · exact ⟨_, .inl hw, rfl, hv, fun _ _ _ g => g⟩
  have hk := h.mono (activate_le K l b)
  refine ⟨d, .inl hw, he, ?_, ?_⟩ <;> rw [hd']
  · exact ht.valid hk hv
  · exact fun _ _ _ g => g.trim ht hk

theorem tips_activate (P : Profile) (l : Bool) (b : ℕ) :
    (P.activate l b).tips = (l, drawStart P.stock l b) ::ₘ P.tips := by
  simp only [Profile.tips, Profile.activate, GSlot.tip, GSlot.free, Multiset.map_cons]

theorem spare_activate (ha : (P.activate l b).Good i) :
    P.spare i = (P.activate l b).spare i + 1 := by
  have := ha.1.1
  simp only [Profile.spare, Profile.activate, Multiset.card_cons] at this ⊢
  omega

theorem Profile.Good.activate (hp : P.Good i) (he : 0 < P.spare i) (hb : 1 ≤ b)
    (hn : b ≤ i.1 + 1) (hv : Valid (gc i) (P.spare i - 1) (Internal.activate P.stock l b)) :
    (P.activate l b).Good i := by
  have hd := drawStart_le P.stock l b
  have hpos : 1 ≤ drawStart P.stock l b := by
    rcases hd.eq_or_lt with h | h
    · omega
    · exact (hp.1.2.2.1 _ (draw_mem le_rfl h)).1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, settled_activate hp.2.1 l b, ?_⟩
  · simp only [Profile.activate, Multiset.card_cons, Profile.spare] at he ⊢
    omega
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨hpos, hd, hn⟩
    · exact hp.1.2.1 a ha
  · exact fun z hz => hp.1.2.2.1 z (Multiset.mem_of_le (activate_le ..) hz)
  · rw [inventory_activate]
    exact hp.1.2.2.2
  · have hsp : (P.activate l b).spare i = P.spare i - 1 := by
      simp only [Profile.activate, Profile.spare, Multiset.card_cons]
      omega
    rw [hsp]
    exact hv

private theorem link_forget_le {m : Bool} (h : P.Good i) (ha : (P.activate l b).Good i)
    (hu : (m, u) ∈ P.tips) (hv : (m, v) ∈ P.tips) (he : u ≤ v)
    (hl : Link i (P.activate l b) (m, u) (m, v)) : Link i P (m, u) (m, v) := by
  apply link_of_gaps hu hv he
  intro p q hp hq hpq _ _ hn
  have no {a d : ℕ} (h₁ : p ≤ a) (h₂ : d ≤ q)
      (h₃ : m = l → a < drawStart P.stock l b → drawStart P.stock l b < d → False) :
      NoTip (P.activate l b) m a d := by
    intro r hr lo hi
    rw [tips_activate, Multiset.mem_cons] at hr
    rcases hr with hx | hx
    · obtain ⟨hm, rfl⟩ := Prod.mk.inj hx
      exact h₃ hm lo hi
    · exact hn r hx (h₁.trans_lt lo) (hi.trans_le h₂)
  obtain ⟨d, hd, hs, hvd, lift⟩ := complete_draw (l := l) (b := b) h.thin ha.2.2
  rw [spare_activate ha]
  by_cases hin : m = l ∧ p < drawStart P.stock l b ∧ drawStart P.stock l b < q
  · obtain ⟨rfl, h₁, h₂⟩ := hin
    refine .split hd hvd (by rwa [hs]) (by rwa [hs]) ?_ ?_ <;> rw [hs]
    · exact lift _ _ _ (hl.gap hp (h₂.le.trans hq) h₁ (no le_rfl h₂.le (by intros; omega)))
    · exact lift _ _ _ (hl.gap (hp.trans h₁.le) hq h₂ (no h₁.le le_rfl (by intros; omega)))
  · exact .use hd hvd (lift _ _ _ (hl.gap hp hq hpq
      (no le_rfl le_rfl fun hm lo hi => hin ⟨hm, lo, hi⟩)))

theorem link_forget (h : P.Good i) (ha : (P.activate l b).Good i) {x y : Point}
    (hx : x ∈ P.tips) (hy : y ∈ P.tips) (hl : Link i (P.activate l b) x y) : Link i P x y := by
  obtain ⟨m, u⟩ := x
  obtain ⟨n, v⟩ := y
  have hmn : m = n := hl.lane
  subst n
  rcases le_total u v with he | he
  · exact link_forget_le h ha hx hy he hl
  · exact (link_forget_le h ha hy hx he hl.symm).symm

-- The indicated slots exchange their tips while all other assignments are restored.
def Exchange (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.Good i ∧ Q.Good i ∧ ∃ T a d, P.cols = a ::ₘ d ::ₘ T ∧ P.stock = Q.stock ∧
    Q.cols = a.atTip d.u ::ₘ d.atTip a.u ::ₘ T ∧ a.l = d.l ∧ a.u < d.u ∧ d.u ≤ a.b ∧
    Gap (gc i) (P.spare i) P.stock a.l a.u d.u

def OnReal (R : FreeCellInstance → Profile → Profile → Prop) (i : FreeCellInstance)
    (P Q : Profile) : Prop := ∃ U V, R i U V ∧ P = U.real i ∧ Q = V.real i

/-! ### Exchanging two tips of a component -/

variable {a d : GSlot} {R : Multiset GSlot}

theorem GSlot.tip_mem (h : a ∈ P.cols) : a.tip ∈ P.tips := Multiset.mem_map.2 ⟨a, h, rfl⟩

private theorem gap_of_same (h : Same i P Q) :
    Gap (gc i) (P.spare i) P.stock = Gap (gc i) (Q.spare i) Q.stock := by
  rw [Profile.spare, Profile.spare, h.card_eq, h.1]

theorem swap_pair (hp : P.Good i) (hc : P.cols = a ::ₘ d ::ₘ R)
    (hd : Q.cols = a.atTip d.u ::ₘ d.atTip a.u ::ₘ R) (hk : P.stock = Q.stock)
    (h : Link i P a.tip d.tip) (hu : a.u ≤ d.u) (hb : d.u ≤ a.b) : Q.Good i ∧ Same i P Q := by
  have hl : a.l = d.l := h.lane
  have ta : (a.atTip d.u).tip = d.tip := by simp [GSlot.tip, GSlot.atTip, hl]
  have td : (d.atTip a.u).tip = a.tip := by simp [GSlot.tip, GSlot.atTip, hl]
  have ht : P.tips = Q.tips := by
    rw [Profile.tips, Profile.tips, hc, hd]
    simp only [Multiset.map_cons, ta, td, Multiset.cons_swap]
  have eq : Same i P Q := by
    refine ⟨hk, ht, ?_⟩
    unfold labels
    rw [← link_eq_of (i := i) hk ht, hc, hd]
    simp only [Multiset.map_cons, ta, td, h.eq]
    rfl
  refine ⟨⟨?_, ?_, ?_⟩, eq⟩
  · obtain ⟨hc', hr, hz, hcnt⟩ := hp.1
    have ha := hr a (by rw [hc]; simp)
    have he := hr d (by rw [hc]; simp)
    refine ⟨eq.card_eq ▸ hc', ?_, by rwa [← hk], ?_⟩
    · intro z hz
      rw [hd, Multiset.mem_cons, Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact ⟨he.1, hb, ha.2.2⟩
      · exact ⟨ha.1, hu.trans he.2.1, he.2.2⟩
      · exact hr z (by rw [hc]; simp [hz])
    · have inv : P.inventory = Q.inventory := by
        rw [Profile.inventory, Profile.inventory, hc, hd, hk]
        simp only [Multiset.cons_bind, GSlot.cards, GSlot.atTip, hl]
        rw [band_split hu hb, band_split hu he.2.1]
        ac_rfl
      rwa [← inv]
  · intro z hz x hx
    have hm := GSlot.tip_mem hz
    rw [← ht] at hm
    obtain ⟨w, hw, he⟩ := Multiset.mem_map.1 hm
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    rw [← hk, ← h₁]
    exact hp.2.1 w hw x (h₂.trans hx)
  · rw [← hk, Profile.spare, ← eq.card_eq]
    exact hp.2.2

theorem Exchange.symm (h : Exchange i P Q) : Exchange i Q P := by
  obtain ⟨hp, hq, T, a, d, hc, hk, hd, hl, hu, hb, hg⟩ := h
  have ha := hp.1.2.1 d (by rw [hc]; simp)
  have he : P.cols.card = Q.cols.card := by simp [hc, hd]
  refine ⟨hq, hp, T, d.atTip a.u, a.atTip d.u, hd.trans (Multiset.cons_swap ..), hk.symm,
    hc.trans (Multiset.cons_swap ..), hl.symm, hu, ha.2.1, ?_⟩
  simp only [GSlot.atTip, Profile.spare, ← hl, ← he, ← hk]
  exact hg

private inductive Shuffle (i : FreeCellInstance) : ℕ → Profile → Profile → Prop
  | refl {P : Profile} : Shuffle i 0 P P
  | step {P Q : Profile} (h : Exchange i P Q) : Shuffle i 1 P Q
  | trans {d e : ℕ} {P Q U : Profile} (h : Shuffle i d P Q) (k : Shuffle i e Q U) :
      Shuffle i (d + e) P U
  | mono {d e : ℕ} {P Q : Profile} (h : Shuffle i d P Q) (hd : d ≤ e) : Shuffle i e P Q

private theorem Shuffle.sim {u d B : ℕ} (h : Shuffle i u P Q)
    (hs : ∀ P Q, Exchange i P Q → Sim i B d (P.real i) (Q.real i)) :
    Sim i B (u * d) (P.real i) (Q.real i) := by
  induction h with
  | refl => exact .refl
  | step h => rw [Nat.one_mul]; exact hs _ _ h
  | trans _ _ ih jh => rw [Nat.add_mul]; exact ih.trans jh
  | mono _ hd ih => exact ih.mono le_rfl (Nat.mul_le_mul_right _ hd)

-- Pick the next larger present tip, so that only the strictly shorter right gap recurs.
private theorem shuffle_pair {a d : GSlot} {R : Multiset GSlot} {P Q : Profile}
    (hp : P.Good i) (hc : P.cols = a ::ₘ d ::ₘ R)
    (hd : Q.cols = a.atTip d.u ::ₘ d.atTip a.u ::ₘ R) (hk : P.stock = Q.stock)
    (h : Link i P a.tip d.tip) (hu : a.u < d.u) (hb : d.u ≤ a.b) :
    Shuffle i (2 * (d.u - a.u)) P Q := by
  have hl : a.l = d.l := h.lane
  have el : Link i P (a.l, a.u) (a.l, d.u) := by simpa only [GSlot.tip, ← hl] using h
  have ht : (a.l, d.u) ∈ P.tips := by
    rw [hl]
    exact GSlot.tip_mem (a := d) (by rw [hc]; simp)
  have ha : (a.l, a.u) ∈ P.tips := GSlot.tip_mem (a := a) (by rw [hc]; simp)
  have ex : ∃ v, a.u < v ∧ (a.l, v) ∈ P.tips := ⟨d.u, hu, ht⟩
  obtain ⟨hr, hm⟩ := Nat.find_spec ex
  have hle := Nat.find_min' ex ⟨hu, ht⟩
  have hgap : Gap (gc i) (P.spare i) P.stock a.l a.u (Nat.find ex) := by
    apply el.gap le_rfl hle hr
    exact fun u hmem hlt hgt => Nat.find_min ex hgt ⟨hlt, hmem⟩
  have hq := (swap_pair hp hc hd hk h hu.le hb).1
  rcases hle.eq_or_lt with he | he
  · rw [he] at hgap
    exact (Shuffle.step ⟨hp, hq, R, a, d, hc, hk, hd, hl, hu, hb, hgap⟩).mono (by omega)
  obtain ⟨z, hz, ez⟩ := Multiset.mem_map.1 hm
  obtain ⟨hzl, hzu⟩ := Prod.mk.inj ez
  have hz' := hp.1.2.1 z hz
  rw [hc, Multiset.mem_cons, Multiset.mem_cons] at hz
  have hzr : z ∈ R := by
    rcases hz with rfl | rfl | hz <;> first | exact hz | omega
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hzr
  let X : Profile := ⟨a.atTip z.u ::ₘ d ::ₘ z.atTip a.u ::ₘ S, P.stock⟩
  let Y : Profile := ⟨a.atTip d.u ::ₘ d.atTip z.u ::ₘ z.atTip a.u ::ₘ S, P.stock⟩
  have p₁ : P.cols = a ::ₘ z ::ₘ d ::ₘ S := by rw [hc, hS, Multiset.cons_swap d z]
  have x₁ : X.cols = a.atTip z.u ::ₘ z.atTip a.u ::ₘ d ::ₘ S := by
    simp only [X, Multiset.cons_swap]
  have la : Link i P a.tip z.tip := by
    rw [ez]
    exact el.restrict le_rfl hle hr.le ha hm
  obtain ⟨hx, eqx⟩ := swap_pair hp p₁ x₁ rfl la (by omega) (by omega)
  have px : Exchange i P X :=
    ⟨hp, hx, _, _, _, p₁, rfl, x₁, hzl.symm, by omega, by omega, by rwa [hzu]⟩
  have lx : Link i X (a.atTip z.u).tip d.tip := by
    rw [← eqx.link_eq]
    have e : (a.atTip z.u).tip = z.tip := by simp [GSlot.tip, GSlot.atTip, hzl]
    rw [e]
    exact la.symm.trans h
  have x₂ : X.cols = a.atTip z.u ::ₘ d ::ₘ z.atTip a.u ::ₘ S := rfl
  have y₂ : Y.cols = (a.atTip z.u).atTip d.u ::ₘ d.atTip (a.atTip z.u).u ::ₘ
      z.atTip a.u ::ₘ S := rfl
  have hlt : (a.atTip z.u).u < d.u := hzu.trans_lt he
  obtain ⟨hy, eqy⟩ := swap_pair hx x₂ y₂ rfl lx hlt.le hb
  have xy := shuffle_pair hx x₂ y₂ rfl lx hlt hb
  have y₃ : Y.cols = z.atTip a.u ::ₘ d.atTip z.u ::ₘ a.atTip d.u ::ₘ S := by
    simp only [Y, Multiset.cons_swap]
  have q₃ : Q.cols = (z.atTip a.u).atTip (d.atTip z.u).u ::ₘ
      (d.atTip z.u).atTip (z.atTip a.u).u ::ₘ a.atTip d.u ::ₘ S := by
    change Q.cols = z ::ₘ d.atTip a.u ::ₘ a.atTip d.u ::ₘ S
    simp only [hd, hS, Multiset.cons_swap]
  have yq : Exchange i Y Q := by
    refine ⟨hy, hq, _, _, _, y₃, hk, q₃, hzl.trans hl, ?_, hz'.2.1, ?_⟩
    · exact hr.trans_eq hzu.symm
    · rw [← gap_of_same (eqx.trans eqy)]
      simp only [GSlot.atTip, hzl, hzu]
      exact hgap
  refine (((Shuffle.step px).trans xy).trans (.step yq)).mono ?_
  simp only [GSlot.atTip]
  omega
termination_by d.u - a.u
decreasing_by simp only [GSlot.atTip]; omega

-- The shared slots C are still available as intermediate tips. Choose the smallest tip not
-- yet shared, and give that slot the (necessarily no smaller) tip required at the other end.
private theorem fix_one {A D C : Multiset GSlot} (hp : P.Good i) (hq : Q.Good i)
    (h : Same i P Q) (ha : P.cols = A + C) (hd : Q.cols = D + C) (hne : A ≠ 0) :
    ∃ d A' D' P', A.card = A'.card + 1 ∧ D = d ::ₘ D' ∧
      P'.cols = A' + d ::ₘ C ∧ P'.Good i ∧ Same i P' Q ∧
      Shuffle i (2 * (i.1 + 1)) P P' := by
  classical
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  have ex : ∃ n : ℕ, ∃ a ∈ A, a.u = n := ⟨z.u, z, hz, rfl⟩
  obtain ⟨a, hA, hu⟩ := Nat.find_spec ex
  let tag (a : GSlot) := (a.base, a.l, a.b, Link i P a.tip)
  have ht : A.map tag = D.map tag := by
    have ht := h.2.2
    unfold labels at ht
    rw [← h.link_eq, ha, hd, Multiset.map_add, Multiset.map_add, Multiset.add_left_inj] at ht
    exact ht
  have hm : tag a ∈ D.map tag := ht ▸ Multiset.mem_map.2 ⟨a, hA, rfl⟩
  obtain ⟨d, hD, he⟩ := Multiset.mem_map.1 hm
  simp only [tag, Prod.mk.injEq] at he
  obtain ⟨eb, el, er, et⟩ := he
  have hm' : d.tip ∈ A.map GSlot.tip := by
    have htip := h.2.1
    rw [Profile.tips, Profile.tips, ha, hd, Multiset.map_add, Multiset.map_add,
      Multiset.add_left_inj] at htip
    rw [htip]
    exact Multiset.mem_map.2 ⟨d, hD, rfl⟩
  obtain ⟨f, hf, ef⟩ := Multiset.mem_map.1 hm'
  have hfu : f.u = d.u := (Prod.mk.inj ef).2
  have hle : a.u ≤ f.u := hu.le.trans (Nat.find_min' ex ⟨f, hf, rfl⟩)
  have hdb := hq.1.2.1 d (by rw [hd]; exact Multiset.mem_add.2 (.inl hD))
  have hd' : a.atTip f.u = d := GSlot.ext eb.symm el.symm er.symm hfu
  obtain ⟨A', ea⟩ := Multiset.exists_cons_of_mem hA
  obtain ⟨D', ed⟩ := Multiset.exists_cons_of_mem hD
  rcases hle.eq_or_lt with eq | hlt
  · refine ⟨d, A', D', P, by rw [ea, Multiset.card_cons], ed, ?_, hp, h,
      Shuffle.refl.mono (Nat.zero_le _)⟩
    have he : a = d := by rw [← eq] at hd'; exact hd'
    rw [ha, ea, he, Multiset.cons_add, Multiset.add_cons]
  rw [ea, Multiset.mem_cons] at hf
  obtain ⟨B, eB⟩ := Multiset.exists_cons_of_mem (hf.resolve_left (by rintro rfl; omega))
  have hlink : Link i P a.tip f.tip := by rw [ef, ← et]; exact .refl
  have hc : P.cols = a ::ₘ f ::ₘ (B + C) := by rw [ha, ea, eB, Multiset.cons_add, Multiset.cons_add]
  let P' : Profile := ⟨a.atTip f.u ::ₘ f.atTip a.u ::ₘ (B + C), P.stock⟩
  have hc' : P'.cols = a.atTip f.u ::ₘ f.atTip a.u ::ₘ (B + C) := rfl
  have hb : f.u ≤ a.b := by rw [hfu, ← er]; exact hdb.2.1
  obtain ⟨hp', hsame⟩ := swap_pair hp hc hc' rfl hlink hlt.le hb
  refine ⟨d, f.atTip a.u ::ₘ B, D', P', ?_, ed, ?_, hp', hsame.symm.trans h, ?_⟩
  · rw [ea, eB, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]
  · rw [hc', hd', Multiset.add_cons, Multiset.cons_add]
  · exact (shuffle_pair hp hc hc' rfl hlink hlt hb).mono (by omega)

private theorem shuffle_all {P : Profile} {A D C : Multiset GSlot}
    (hp : P.Good i) (hq : Q.Good i) (h : Same i P Q)
    (ha : P.cols = A + C) (hd : Q.cols = D + C) :
    Shuffle i (A.card * (2 * (i.1 + 1))) P Q := by
  by_cases hn : A = 0
  · have hD : D = 0 := by
      have hc := h.card_eq
      rw [ha, hd, Multiset.card_add, Multiset.card_add, hn, Multiset.card_zero] at hc
      exact Multiset.card_eq_zero.1 (by omega)
    have eq : P = Q := Profile.ext (by rw [ha, hd, hn, hD]) h.1
    rw [eq]
    exact Shuffle.refl.mono (Nat.zero_le _)
  obtain ⟨d, A', D', P', hA, ed, hp', hg, he, hstep⟩ := fix_one hp hq h ha hd hn
  rw [ed, Multiset.cons_add, ← Multiset.add_cons] at hd
  have hs := shuffle_all hg hq he hp' hd
  rw [hA, Nat.succ_mul, Nat.add_comm]
  exact hstep.trans hs
termination_by A.card
decreasing_by omega

theorem same_sim (h : PolySim (OnReal Exchange)) :
    PolySim (OnReal fun i P Q => P.Good i ∧ Q.Good i ∧ Same i P Q) := by
  obtain ⟨D, B, he⟩ := h
  refine ⟨4 * Polynomial.X * (2 * (Polynomial.X + 1)) * D, B, ?_⟩
  rintro i hw _ _ ⟨P, Q, ⟨hp, hq, hs⟩, rfl, rfl⟩
  have path := shuffle_all (A := P.cols) (D := Q.cols) (C := 0) hp hq hs
    (add_zero _).symm (add_zero _).symm
  have bound : P.cols.card ≤ 4 * i.1 := hp.1.1.trans (min_le_right _ _)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact (path.mono (Nat.mul_le_mul_right _ bound)).sim
    (fun X Y hxy => he i hw _ _ ⟨X, Y, hxy, rfl, rfl⟩)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
