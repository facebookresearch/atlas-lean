/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellProfile

/-!
# Arithmetic of the stock

Activating a slot of ceiling `b` in lane `l` takes the ranks in `[drawStart K l b, b)` from the
stock. Two activations commute on the residual stock and the multiset of new tips, not necessarily
on their assignment. `Valid` allows at most `e - 1` intervals, with truncated subtraction, leaving
at most `c` cards. For multiplicities at most two it survives trimming a positive suffix of a
block when the rank immediately below the cut has multiplicity at most one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List

/-! ### Activation -/

/- The start of the greedy draw of a slot of ceiling `b` in lane `l`: the least `x ≤ b` such that
every rank of `[x, b)` in lane `l` lies in `K`. -/
def drawStart (K : Stock) (l : Bool) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if (l, b) ∈ K then drawStart K l b else b + 1

/- The stock left after activating a slot of ceiling `b` in lane `l`. -/
def activate (K : Stock) (l : Bool) (b : ℕ) : Stock := K - band l (drawStart K l b) b

/- An activation at `b` is whole when rank `b` of lane `l` is not in the stock: it takes the
whole of a block, or nothing. -/
def Whole (K : Stock) (l : Bool) (b : ℕ) : Prop := (l, b) ∉ K

/- Activate a reserved slot of ceiling `b` in lane `l` in a profile. -/
def Profile.activate (P : Profile) (l : Bool) (b : ℕ) : Profile :=
  ⟨GSlot.free l b (drawStart P.stock l b) ::ₘ P.cols, Internal.activate P.stock l b⟩

theorem drawStart_le (K : Stock) (l : Bool) : ∀ b, drawStart K l b ≤ b
  | 0 => le_rfl
  | b + 1 => by
    simp only [drawStart]
    split_ifs
    · exact (drawStart_le K l b).trans (Nat.le_succ b)
    · exact le_rfl

theorem mem_band {l l' : Bool} {u b r : ℕ} : (l', r) ∈ band l u b ↔ l' = l ∧ u ≤ r ∧ r < b := by
  simp only [band, Multiset.mem_coe, mem_map, mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨r, ⟨h1, by omega⟩, rfl, rfl⟩

theorem nodup_band (l : Bool) (u b : ℕ) : (band l u b).Nodup := by
  simp only [band, Multiset.coe_nodup]
  exact (nodup_range' ..).map fun _ _ h => (Prod.mk.inj h).2

theorem card_band (l : Bool) (u b : ℕ) : (band l u b).card = b - u := by
  simp [band]

private theorem mem_of_drawStart_le (K : Stock) (l : Bool) :
    ∀ b r, drawStart K l b ≤ r → r < b → (l, r) ∈ K
  | 0, _, _, h => by omega
  | b + 1, r, h1, h2 => by
    simp only [drawStart] at h1
    split_ifs at h1 with hb
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
      · exact mem_of_drawStart_le K l b r h1 h
      · exact hb
    · omega

theorem band_drawStart_le (K : Stock) (l : Bool) (b : ℕ) : band l (drawStart K l b) b ≤ K := by
  rw [Multiset.le_iff_subset (nodup_band _ _ _)]
  intro z hz
  obtain ⟨l', r⟩ := z
  obtain ⟨rfl, h1, h2⟩ := mem_band.1 hz
  exact mem_of_drawStart_le K l' b r h1 h2

theorem drawStart_not_mem {K : Stock} {l : Bool} : ∀ {b : ℕ}, 0 < drawStart K l b →
    (l, drawStart K l b - 1) ∉ K
  | 0, h => by simp [drawStart] at h
  | b + 1, h => by
    simp only [drawStart] at h ⊢
    split_ifs at h ⊢ with hb
    · exact drawStart_not_mem h
    · simpa using hb

theorem card_activate (K : Stock) (l : Bool) (b : ℕ) :
    (activate K l b).card + (b - drawStart K l b) = K.card := by
  have h := band_drawStart_le K l b
  have hc := Multiset.card_le_card h
  rw [activate, Multiset.card_sub h, ← card_band l (drawStart K l b) b]
  omega

theorem activate_le (K : Stock) (l : Bool) (b : ℕ) : activate K l b ≤ K :=
  Multiset.sub_le_self _ _

theorem inventory_activate (P : Profile) (l : Bool) (b : ℕ) :
    (P.activate l b).inventory = P.inventory := by
  simp only [Profile.inventory, Profile.activate, Multiset.cons_bind, GSlot.cards, GSlot.free,
    Internal.activate]
  rw [add_assoc, add_comm (Multiset.bind _ _), ← add_assoc,
    add_tsub_cancel_of_le (band_drawStart_le _ _ _)]
  exact add_comm _ _

theorem settled_activate {P : Profile} (h : P.settled) (l : Bool) (b : ℕ) :
    (P.activate l b).settled := by
  intro a ha x hx
  have hle := activate_le P.stock l b
  simp only [Profile.activate, Multiset.mem_cons] at ha ⊢
  rcases ha with rfl | ha
  · simp only [GSlot.free] at hx ⊢
    intro hm
    have := drawStart_not_mem (K := P.stock) (l := l) (b := b) (by omega)
    rw [hx, Nat.add_sub_cancel] at this
    exact this (Multiset.mem_of_le hle hm)
  · exact fun hm => h a ha x hx (Multiset.mem_of_le hle hm)

theorem count_band (l l' : Bool) (u w z : ℕ) :
    (band l u w).count (l', z) = if l' = l ∧ u ≤ z ∧ z < w then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem (nodup_band l u w) (mem_band.2 h)
  · exact Multiset.count_eq_zero.2 fun hm => h (mem_band.1 hm)

private theorem mem_sub_band {K : Stock} {l l' : Bool} {u w z : ℕ} :
    (l', z) ∈ K - band l u w ↔ (if l' = l ∧ u ≤ z ∧ z < w then 1 else 0) < K.count (l', z) := by
  rw [← Multiset.count_pos, Multiset.count_sub, count_band]
  omega

private theorem drawStart_congr {K K' : Stock} {l : Bool} : ∀ {b : ℕ},
    (∀ z, z < b → ((l, z) ∈ K ↔ (l, z) ∈ K')) → drawStart K l b = drawStart K' l b
  | 0, _ => rfl
  | b + 1, h => by
    have ih := drawStart_congr (K := K) (K' := K') (l := l) (b := b) fun z hz => h z (by omega)
    by_cases hb : (l, b) ∈ K
    · have hb' := (h b (by omega)).1 hb
      simp [drawStart, hb, hb', ih]
    · have hb' : (l, b) ∉ K' := fun h' => hb ((h b (by omega)).2 h')
      simp [drawStart, hb, hb']

private theorem drawStart_eq {K : Stock} {l : Bool} {s : ℕ} : ∀ {b : ℕ}, s ≤ b →
    (∀ z, s ≤ z → z < b → (l, z) ∈ K) → (s = 0 ∨ (l, s - 1) ∉ K) → drawStart K l b = s
  | 0, hs, _, _ => by simp [drawStart]; omega
  | b + 1, hs, hin, hout => by
    rcases Nat.lt_or_ge b s with h | h
    · have hsb : s = b + 1 := by omega
      subst hsb
      have : (l, b) ∉ K := by simpa using hout
      simp [drawStart, this]
    · have hb := hin b h (by omega)
      simp only [drawStart, hb, ↓reduceIte]
      exact drawStart_eq h (fun z h1 h2 => hin z h1 (by omega)) hout

private theorem drawStart_out (K : Stock) (l : Bool) (b : ℕ) :
    drawStart K l b = 0 ∨ (l, drawStart K l b - 1) ∉ K := by
  rcases Nat.eq_zero_or_pos (drawStart K l b) with h | h
  · exact .inl h
  · exact .inr (drawStart_not_mem h)

private theorem drawStart_of_mem {K : Stock} {l : Bool} {b : ℕ} : ∀ {d : ℕ}, b ≤ d →
    (∀ z, b ≤ z → z < d → (l, z) ∈ K) → drawStart K l d = drawStart K l b
  | 0, hbd, _ => by rw [show b = 0 by omega]
  | d + 1, hbd, hin => by
    rcases Nat.lt_or_ge d b with h | h
    · rw [show b = d + 1 by omega]
    · have hd := hin d h (by omega)
      simp only [drawStart, hd, ↓reduceIte]
      exact drawStart_of_mem h fun z h1 h2 => hin z h1 (by omega)

private theorem mem_activate_other {K : Stock} {l m : Bool} (hlm : l ≠ m) (b z : ℕ) :
    (m, z) ∈ activate K l b ↔ (m, z) ∈ K := by
  rw [activate, mem_sub_band, ite_eq_right (by tauto), Multiset.count_pos]

private theorem band_add_band {l : Bool} {s t b d : ℕ} (h1 : s ≤ t) (h2 : t ≤ b) (h3 : b ≤ d) :
    band l s b + band l t d = band l s d + band l t b := by
  ext ⟨l', z⟩
  simp only [Multiset.count_add, count_band]
  by_cases hl : l' = l
  · simp only [hl, true_and]
    split_ifs <;> omega
  · simp [hl]

private theorem comm_same (K : Stock) (l : Bool) {b d : ℕ} (hbd : b ≤ d) :
    ({drawStart K l b, drawStart (activate K l b) l d} : Multiset ℕ) =
        {drawStart K l d, drawStart (activate K l d) l b} ∧
      activate (activate K l b) l d = activate (activate K l d) l b := by
  have h1le := drawStart_le K l b
  have h2le := drawStart_le K l d
  have h1in := mem_of_drawStart_le K l b
  have h2in := mem_of_drawStart_le K l d
  have h1out := drawStart_out K l b
  have h2out := drawStart_out K l d
  by_cases hA : b ≤ drawStart K l d
  · have e2 : drawStart (activate K l b) l d = drawStart K l d := by
      refine drawStart_eq h2le (fun z hz1 hz2 => ?_) ?_
      · rw [activate, mem_sub_band, ite_eq_right (by omega), Multiset.count_pos]
        exact h2in z hz1 hz2
      · rcases h2out with h | h
        · exact .inl h
        · refine .inr fun hm => h ?_
          exact Multiset.mem_of_le (activate_le K l b) hm
    have e1 : drawStart (activate K l d) l b = drawStart K l b := by
      refine drawStart_congr fun z hz => ?_
      rw [activate, mem_sub_band, ite_eq_right (by omega), Multiset.count_pos]
    refine ⟨by rw [e2, e1]; exact Multiset.pair_comm _ _, ?_⟩
    simp only [activate] at e1 e2 ⊢
    rw [e2, e1]
    exact tsub_right_comm
  · push Not at hA
    have hs : drawStart K l b = drawStart K l d :=
      drawStart_eq (by omega) (fun z h1 h2 => h2in z h1 (by omega)) h2out
    set s := drawStart K l d with hsdef
    set t := drawStart (activate K l b) l b with htdef
    have hsub : ∀ z, z < b → ((l, z) ∈ activate K l d ↔ (l, z) ∈ activate K l b) := by
      intro z hz
      rw [activate, activate, mem_sub_band, mem_sub_band, hs]
      have hzd : z < d := by omega
      simp [hz, hzd, ← hsdef]
    have e2 : drawStart (activate K l b) l d = t := by
      refine drawStart_of_mem hbd fun z h1 h2 => ?_
      rw [activate, mem_sub_band, ite_eq_right (by omega), Multiset.count_pos]
      exact h2in z (by omega) h2
    have e1 : drawStart (activate K l d) l b = t := drawStart_congr hsub
    have hts : s ≤ t := by
      by_contra hlt
      push Not at hlt
      have ht1 := mem_of_drawStart_le (activate K l b) l b (s - 1) (by omega) (by omega)
      rcases h2out with h | h
      · omega
      · exact h (Multiset.mem_of_le (activate_le K l b) ht1)
    have htb : t ≤ b := drawStart_le _ _ _
    refine ⟨by rw [e2, e1, hs], ?_⟩
    simp only [activate] at e1 e2 hs ⊢
    rw [e2, e1, hs, tsub_tsub, tsub_tsub, band_add_band hts htb hbd]

theorem drawTips_comm (K : Stock) (l : Bool) (b : ℕ) (m : Bool) (d : ℕ) :
    ({(l, drawStart K l b), (m, drawStart (activate K l b) m d)} : Multiset Point) =
      {(m, drawStart K m d), (l, drawStart (activate K m d) l b)} := by
  by_cases hlm : l = m
  · subst hlm
    rcases le_total b d with h | h
    · have := congrArg (Multiset.map fun r => (l, r)) (comm_same K l h).1
      simpa using this
    · have := congrArg (Multiset.map fun r => (l, r)) (comm_same K l h).1
      simpa using this.symm
  · have e1 : drawStart (activate K l b) m d = drawStart K m d :=
      drawStart_congr fun z _ => mem_activate_other hlm b z
    have e2 : drawStart (activate K m d) l b = drawStart K l b :=
      drawStart_congr fun z _ => mem_activate_other (Ne.symm hlm) d z
    rw [e1, e2]
    exact Multiset.pair_comm _ _

theorem activate_comm (K : Stock) (l : Bool) (b : ℕ) (m : Bool) (d : ℕ) :
    activate (activate K l b) m d = activate (activate K m d) l b := by
  by_cases hlm : l = m
  · subst hlm
    rcases le_total b d with h | h
    · exact (comm_same K l h).2
    · exact (comm_same K l h).2.symm
  · have e1 : drawStart (activate K l b) m d = drawStart K m d :=
      drawStart_congr fun z _ => mem_activate_other hlm b z
    have e2 : drawStart (activate K m d) l b = drawStart K l b :=
      drawStart_congr fun z _ => mem_activate_other (Ne.symm hlm) d z
    conv_lhs => rw [activate, e1]
    conv_rhs => rw [activate, e2]
    exact tsub_right_comm

/-! ### Double coverage of intervals in one lane -/

/- The number of intervals `[a, d)` of the list containing `z`. -/
def cover (J : List (ℕ × ℕ)) (z : ℕ) : ℕ := J.countP fun t => t.1 ≤ z ∧ z < t.2

/- The largest right end of the intervals of the list (`0` if there is none). -/
private def maxEnd (J : List (ℕ × ℕ)) : ℕ := J.foldr (fun t m => max t.2 m) 0

private theorem le_maxEnd {J : List (ℕ × ℕ)} {t : ℕ × ℕ} (h : t ∈ J) : t.2 ≤ maxEnd J := by
  induction J with
  | nil => simp at h
  | cons x J ih =>
    simp only [maxEnd, foldr_cons] at ih ⊢
    rcases mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem exists_of_lt_maxEnd {J : List (ℕ × ℕ)} {z : ℕ} (h : z < maxEnd J) :
    ∃ t ∈ J, z < t.2 := by
  induction J with
  | nil => simp [maxEnd] at h
  | cons x J ih =>
    simp only [maxEnd, foldr_cons] at ih h
    rcases lt_max_iff.1 h with h | h
    · exact ⟨x, mem_cons_self, h⟩
    · obtain ⟨t, ht, hz⟩ := ih h
      exact ⟨t, mem_cons_of_mem _ ht, hz⟩

private theorem cover_append_single (J : List (ℕ × ℕ)) (x : ℕ × ℕ) (z : ℕ) :
    cover (J ++ [x]) z = cover J z + if x.1 ≤ z ∧ z < x.2 then 1 else 0 := by
  simp [cover, countP_append]

private theorem cover_pos_iff {J : List (ℕ × ℕ)} {a z : ℕ} (hJ : ∀ t ∈ J, t.1 ≤ a)
    (hz : a ≤ z) : 1 ≤ cover J z ↔ z < maxEnd J := by
  constructor
  · intro h
    obtain ⟨t, ht, hp⟩ := countP_pos_iff.1 h
    simp only [decide_eq_true_eq] at hp
    exact lt_of_lt_of_le hp.2 (le_maxEnd ht)
  · intro h
    obtain ⟨t, ht, hzt⟩ := exists_of_lt_maxEnd h
    exact countP_pos_iff.2 ⟨t, ht, by simpa using ⟨(hJ t ht).trans hz, hzt⟩⟩

/- **Double coverage.** For a nonempty list sorted by left ends, with no rank covered more than
twice, a strictly shorter list covers just the doubly covered ranks, each exactly once. -/
theorem exists_double_cover : ∀ J : List (ℕ × ℕ), J ≠ [] → J.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ z, cover J z ≤ 2) → ∃ F : List (ℕ × ℕ), F.length + 1 ≤ J.length ∧
      ∀ z, cover F z = if 2 ≤ cover J z then 1 else 0 := by
  intro J
  induction J using reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton J x ih =>
    intro _ hs h2
    have hJx : ∀ t ∈ J, t.1 ≤ x.1 := fun t ht => (pairwise_append.1 hs).2.2 t ht x (by simp)
    by_cases hne : J = []
    · subst hne
      refine ⟨[], by simp, fun z => ?_⟩
      have := h2 z
      simp only [nil_append] at this ⊢
      have h1 : cover [x] z ≤ 1 := by simp only [cover]; exact (countP_le_length).trans (by simp)
      have h3 : ¬ 2 ≤ cover [x] z := by omega
      simp only [h3, ↓reduceIte]
      rfl
    · have h2' : ∀ z, cover J z ≤ 2 := fun z => by
        have := h2 z; rw [cover_append_single] at this; omega
      obtain ⟨F, hl, hF⟩ := ih hne (pairwise_append.1 hs).1 h2'
      have hlen : ((x.1, min x.2 (maxEnd J)) :: F).length + 1 ≤ (J ++ [x]).length := by
        simp only [length_cons, length_append]; simp; omega
      refine ⟨(x.1, min x.2 (maxEnd J)) :: F, hlen, fun z => ?_⟩
      have hz := h2 z
      rw [cover_append_single] at hz ⊢
      have hc : cover ((x.1, min x.2 (maxEnd J)) :: F) z =
          (if x.1 ≤ z ∧ z < min x.2 (maxEnd J) then 1 else 0) + cover F z := by
        simp only [cover, countP_cons]
        split_ifs <;> simp_all
        omega
      rw [hc, hF z]
      by_cases hx : x.1 ≤ z ∧ z < x.2
      · have hpos := cover_pos_iff hJx hx.1
        simp only [hx, and_self, ↓reduceIte] at hz ⊢
        by_cases hm : z < maxEnd J
        · have := hpos.2 hm
          simp only [lt_min_iff, hx.2, hm, and_self, ↓reduceIte]
          split_ifs <;> omega
        · have h0 : cover J z = 0 := by by_contra h0; exact hm (hpos.1 (by omega))
          simp only [lt_min_iff, hm, and_false, ↓reduceIte, h0]
          rfl
      · have hx' : ¬ (x.1 ≤ z ∧ z < min x.2 (maxEnd J)) := fun h => hx ⟨h.1, lt_of_lt_of_le h.2
          (min_le_left _ _)⟩
        simp only [hx, hx', ↓reduceIte, Nat.add_zero, Nat.zero_add]

/-! ### Validity -/

/- The cards of a list of intervals `(lane, low, ceiling)`. -/
def bands (I : List (Bool × ℕ × ℕ)) : Stock := (I.map fun t => band t.1 t.2.1 t.2.2).sum

theorem count_bands (I : List (Bool × ℕ × ℕ)) (l : Bool) (z : ℕ) :
    (bands I).count (l, z) = I.countP fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2 := by
  induction I with
  | nil => simp [bands]
  | cons u I ih =>
    simp only [bands, map_cons, sum_cons, Multiset.count_add] at ih ⊢
    rw [ih, count_band, countP_cons]
    simp only [decide_eq_true_eq]
    by_cases h : u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2
    · rw [ite_eq_left (⟨h.1.symm, h.2⟩ : l = u.1 ∧ u.2.1 ≤ z ∧ z < u.2.2), ite_eq_left h]
      omega
    · rw [ite_eq_right (fun h' : l = u.1 ∧ u.2.1 ≤ z ∧ z < u.2.2 => h ⟨h'.1.symm, h'.2⟩),
        ite_eq_right h]
      omega

theorem mem_of_bands {I : List (Bool × ℕ × ℕ)} {K : Stock} (hI : bands I ≤ K)
    {u : Bool × ℕ × ℕ} (hu : u ∈ I) {z : ℕ} (h1 : u.2.1 ≤ z) (h2 : z < u.2.2) :
    (u.1, z) ∈ K := by
  have hc : 1 ≤ (bands I).count (u.1, z) := by
    rw [count_bands]
    exact countP_pos_iff.2 ⟨u, hu, by simp [h1, h2]⟩
  exact Multiset.count_pos.1 (lt_of_lt_of_le hc (Multiset.le_iff_count.1 hI _))

/- The stock fits `c` cells once at most `e - 1` intervals of it are banked in piles. -/
def Valid (c e : ℕ) (K : Stock) : Prop :=
  ∃ I : List (Bool × ℕ × ℕ), I.length ≤ e - 1 ∧ bands I ≤ K ∧ K.card - (bands I).card ≤ c

theorem valid_of_card_le {c : ℕ} (e : ℕ) {K : Stock} (h : K.card ≤ c) : Valid c e K :=
  ⟨[], by simp, by simp only [bands, map_nil, sum_nil]; exact Multiset.zero_le _,
    by simpa [bands] using h⟩

theorem valid_mono {c e e' : ℕ} {K : Stock} (h : Valid c e K) (he : e ≤ e') : Valid c e' K := by
  obtain ⟨I, hl, hI, hc⟩ := h
  exact ⟨I, by omega, hI, hc⟩

/- For `e ≥ 2`, validity after one activation with `e - 1` spare slots implies validity before
it with `e` spare slots. -/
theorem valid_of_activate {c e : ℕ} {K : Stock} {l : Bool} {b : ℕ} (he : 2 ≤ e)
    (h : Valid c (e - 1) (activate K l b)) : Valid c e K := by
  obtain ⟨I, hl, hI, hc⟩ := h
  have hb := band_drawStart_le K l b
  have hk := card_activate K l b
  have hI' : band l (drawStart K l b) b + bands I ≤ K := by
    calc band l (drawStart K l b) b + bands I ≤ band l (drawStart K l b) b + activate K l b :=
          add_le_add_right hI _
      _ = K := add_tsub_cancel_of_le hb
  refine ⟨(l, drawStart K l b, b) :: I, by simp only [length_cons]; omega, ?_, ?_⟩
  · simpa [bands] using hI'
  · have : (bands ((l, drawStart K l b, b) :: I)).card =
        (b - drawStart K l b) + (bands I).card := by
      simp [bands, card_band]
    omega

/- **Trimming.** Removing a positive suffix `[x, r)` of a block whose rank below `x` is at most
single keeps a stock with multiplicities at most two valid. -/
theorem valid_trim {c e : ℕ} {K : Stock} {l : Bool} {x r : ℕ} (htwo : ∀ z, K.count z ≤ 2)
    (hxr : x < r) (hr : (l, r) ∉ K) (hpos : ∀ z, x ≤ z → z < r → (l, z) ∈ K)
    (hx : K.count (l, x - 1) ≤ 1) (h : Valid c e K) : Valid c e (K - band l x r) := by
  obtain ⟨I, hlen, hI, hc⟩ := h
  have hbK : band l x r ≤ K := by
    rw [Multiset.le_iff_subset (nodup_band _ _ _)]
    rintro ⟨l', z⟩ hz
    obtain ⟨rfl, h1, h2⟩ := mem_band.1 hz
    exact hpos z h1 h2
  have hHc : (K - band l x r).card + (r - x) = K.card := by
    rw [Multiset.card_sub hbK, card_band]
    have := Multiset.card_le_card hbK
    rw [card_band] at this
    omega
  -- the intervals of lane `l` meeting `[x, r)` end by `r`
  let meets : Bool × ℕ × ℕ → Bool := fun u => u.1 = l ∧ u.2.1 < u.2.2 ∧ u.2.1 < r ∧ x < u.2.2
  have hin : ∀ u ∈ I, meets u → u.1 = l ∧ u.2.2 ≤ r := by
    intro u hu hm
    simp only [meets, decide_eq_true_eq] at hm
    refine ⟨hm.1, ?_⟩
    by_contra hd
    have := mem_of_bands hI hu (z := r) (by omega) (by omega)
    rw [hm.1] at this
    exact hr this
  set IB := I.filter meets with hIB
  set IR := I.filter (fun u => !meets u) with hIR
  have hsplit : ∀ l' z, (bands I).count (l', z) =
      IB.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) +
        IR.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) := fun l' z => by
    rw [count_bands]; exact countP_eq_countP_filter_add _ _ _
  have hIR0 : ∀ z, x ≤ z → z < r → IR.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro z h1 h2
    rw [countP_eq_zero]
    intro u hu hc
    simp only [hIR, mem_filter, meets, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hu
    simp only [decide_eq_true_eq] at hc
    exact hu.2 ⟨hc.1, by omega, by omega, by omega⟩
  have hIB0 : ∀ l' z, ¬ (l' = l ∧ z < r) →
      IB.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro l' z hn
    rw [countP_eq_zero]
    intro u hu hc
    simp only [hIB, mem_filter] at hu
    obtain ⟨hl, h2⟩ := hin u hu.1 hu.2
    simp only [decide_eq_true_eq] at hc
    exact hn ⟨hc.1.symm.trans hl, by omega⟩
  by_cases hne : IB = []
  · refine ⟨I, hlen, ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      rintro ⟨l', z⟩
      rw [Multiset.count_sub, count_band]
      have hk := Multiset.le_iff_count.1 hI (l', z)
      by_cases hb : l' = l ∧ x ≤ z ∧ z < r
      · obtain ⟨hl, h1, h2⟩ := hb
        subst hl
        rw [hsplit, hne, countP_nil, hIR0 z h1 h2]
        simp
      · rw [ite_eq_right hb]; omega
    · omega
  -- the interval crossing `x - 1`, truncated at `x`
  have hmIB : ∀ u ∈ IB, u.1 = l ∧ u.2.1 < u.2.2 ∧ u.2.1 < r ∧ x < u.2.2 ∧ u.2.2 ≤ r := by
    intro u hu
    simp only [hIB, mem_filter] at hu
    have h1 := hin u hu.1 hu.2
    have h2 := hu.2
    simp only [meets, decide_eq_true_eq] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
  obtain ⟨C, hC⟩ : ∃ C, C = IB.filter (fun u => u.2.1 < x) := ⟨_, rfl⟩
  have hC1 : C.length ≤ 1 := by
    have hcount : C.length ≤ (bands I).count (l, x - 1) := by
      rw [count_bands, hC, ← countP_eq_length_filter]
      calc IB.countP (fun u => u.2.1 < x) ≤ IB.countP (fun u => u.1 = l ∧ u.2.1 ≤ x - 1 ∧
            x - 1 < u.2.2) := by
            apply countP_mono_left
            intro u hu hp
            obtain ⟨h1, -, -, h4, -⟩ := hmIB u hu
            simp only [decide_eq_true_eq] at hp ⊢
            exact ⟨h1, by omega, by omega⟩
        _ ≤ I.countP (fun u => u.1 = l ∧ u.2.1 ≤ x - 1 ∧ x - 1 < u.2.2) := by
            rw [hIB]; exact filter_sublist.countP_le
    have := Multiset.le_iff_count.1 hI (l, x - 1)
    omega
  obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = IB.map fun u => (max u.2.1 x, u.2.2) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = J0.mergeSort (fun a b => decide (a.1 ≤ b.1)) := ⟨_, rfl⟩
  have hJperm : J ~ J0 := hJ ▸ mergeSort_perm _ _
  have hJsorted : J.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := pairwise_mergeSort (le := fun a b : ℕ × ℕ => decide (a.1 ≤ b.1))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) J0
    rw [hJ]
    exact this.imp fun h => by simpa using h
  have hcovJ : ∀ z, cover J z =
      if x ≤ z then IB.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) else 0 := by
    intro z
    rw [cover, hJperm.countP_eq, hJ0, countP_map]
    split_ifs with hz
    · apply countP_congr
      intro u hu
      have := (hmIB u hu).1
      simp only [Function.comp, decide_eq_true_eq, this, true_and, max_le_iff, hz, and_true]
    · rw [countP_eq_zero]
      intro u _ hp
      simp only [Function.comp, decide_eq_true_eq, max_le_iff] at hp
      omega
  have h2 : ∀ z, cover J z ≤ 2 := by
    intro z
    rw [hcovJ]
    split_ifs
    · have := hsplit l z
      have hk := Multiset.le_iff_count.1 hI (l, z)
      have := htwo (l, z)
      omega
    · omega
  have hJne : J ≠ [] := by
    intro h
    have := hJperm.length_eq
    rw [h, hJ0, length_map] at this
    exact hne (length_eq_zero_iff.1 this.symm)
  obtain ⟨F, hFl, hF⟩ := exists_double_cover J hJne hJsorted h2
  have hJlen : J.length = IB.length := by rw [hJperm.length_eq, hJ0, length_map]
  -- counts of the new pieces
  have hTl : ∀ z, (C.map fun u => (u.1, u.2.1, x)).countP
      (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) =
        if z < x then IB.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) else 0 := by
    intro z
    rw [countP_map, hC, countP_filter]
    split_ifs with hz
    · apply countP_congr
      intro u hu
      obtain ⟨h1, -, -, h4, -⟩ := hmIB u hu
      simp only [Function.comp, decide_eq_true_eq, Bool.and_eq_true, h1, true_and]
      constructor
      · rintro ⟨⟨h2, h3⟩, h5⟩; exact ⟨h2, by omega⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨h2, hz⟩, by omega⟩
    · rw [countP_eq_zero]
      intro u _ hp
      simp only [Function.comp, decide_eq_true_eq, Bool.and_eq_true] at hp
      omega
  have hTo : ∀ l' z, l' ≠ l → (C.map fun u => (u.1, u.2.1, x)).countP
      (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro l' z hl
    rw [countP_eq_zero]
    intro u hu hp
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hu
    rw [hC, mem_filter] at hv
    simp only [decide_eq_true_eq] at hp
    exact hl (hp.1.symm.trans (hmIB v hv.1).1)
  have hFl : ∀ z, (F.map fun y => (l, y.1, y.2)).countP
      (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) = cover F z := by
    intro z
    rw [countP_map, cover]
    apply countP_congr
    intro y _
    simp [Function.comp]
  have hFo : ∀ l' z, l' ≠ l → (F.map fun y => (l, y.1, y.2)).countP
      (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 := by
    intro l' z hl
    rw [countP_eq_zero]
    intro u hu hp
    obtain ⟨y, -, rfl⟩ := mem_map.1 hu
    simp only [decide_eq_true_eq] at hp
    exact hl hp.1.symm
  obtain ⟨I', hI'def⟩ : ∃ I', I' = (C.map fun u => (u.1, u.2.1, x)) ++
      F.map (fun y => (l, y.1, y.2)) ++ IR := ⟨_, rfl⟩
  have hcI' : ∀ l' z, (bands I').count (l', z) =
      (C.map fun u => (u.1, u.2.1, x)).countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) +
        (F.map fun y => (l, y.1, y.2)).countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) +
          IR.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) := by
    intro l' z
    rw [count_bands, hI'def, countP_append, countP_append]
  have hIBo : ∀ l' z, l' ≠ l → IB.countP (fun u => u.1 = l' ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 :=
    fun l' z hl => hIB0 l' z (fun h => hl h.1)
  have hIBr : ∀ z, r ≤ z → IB.countP (fun u => u.1 = l ∧ u.2.1 ≤ z ∧ z < u.2.2) = 0 :=
    fun z hz => hIB0 l z (fun h => by omega)
  refine ⟨I', ?_, ?_, ?_⟩
  · have hlen' : IB.length + IR.length = I.length := by
      rw [← length_append]; exact (filter_append_perm meets I).length_eq
    have : I'.length = C.length + F.length + IR.length := by
      rw [hI'def, length_append, length_append, length_map, length_map]
    omega
  · rw [Multiset.le_iff_count]
    rintro ⟨l', z⟩
    rw [hcI', Multiset.count_sub, count_band]
    have hk := Multiset.le_iff_count.1 hI (l', z)
    rw [hsplit] at hk
    by_cases hl : l' = l
    · rw [hl] at hk ⊢
      rw [hTl, hFl, hF z, hcovJ z]
      have hk2 := htwo (l, z)
      by_cases hzx : z < x
      · rw [ite_eq_left hzx, ite_eq_right (show ¬ x ≤ z by omega),
          ite_eq_right (show ¬ (l = l ∧ x ≤ z ∧ z < r) by omega)]
        simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_zero]
        omega
      · rw [ite_eq_right hzx, ite_eq_left (show x ≤ z by omega)]
        by_cases hzr : z < r
        · rw [hIR0 z (by omega) hzr, ite_eq_left (show l = l ∧ x ≤ z ∧ z < r from
            ⟨rfl, by omega, hzr⟩)]
          split_ifs <;> omega
        · rw [hIBr z (by omega), ite_eq_right (show ¬ (l = l ∧ x ≤ z ∧ z < r) by omega)]
          rw [hIBr z (by omega)] at hk
          simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
          omega
    · rw [hTo l' z hl, hFo l' z hl, ite_eq_right (fun h : l' = l ∧ x ≤ z ∧ z < r => hl h.1)]
      rw [hIBo l' z hl] at hk
      omega
  · have hcard : (bands I).card ≤ (bands I').card + (r - x) := by
      rw [← card_band l x r, ← Multiset.card_add]
      apply Multiset.card_le_card
      rw [Multiset.le_iff_count]
      rintro ⟨l', z⟩
      rw [Multiset.count_add, hcI', hsplit, count_band]
      by_cases hl : l' = l
      · rw [hl]
        rw [hTl, hFl, hF z, hcovJ z]
        by_cases hzx : z < x
        · rw [ite_eq_left hzx, ite_eq_right (show ¬ x ≤ z by omega)]
          simp only [Nat.reduceLeDiff, ↓reduceIte]
          omega
        · rw [ite_eq_right hzx, ite_eq_left (show x ≤ z by omega)]
          by_cases hzr : z < r
          · rw [hIR0 z (by omega) hzr, ite_eq_left (show l = l ∧ x ≤ z ∧ z < r from
              ⟨rfl, by omega, hzr⟩)]
            have := h2 z
            rw [hcovJ z, ite_eq_left (show x ≤ z by omega)] at this
            split_ifs <;> omega
          · rw [hIBr z (by omega)]
            simp only [Nat.reduceLeDiff, ↓reduceIte]
            omega
      · rw [hTo l' z hl, hFo l' z hl, hIBo l' z hl]
        omega
    omega

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
