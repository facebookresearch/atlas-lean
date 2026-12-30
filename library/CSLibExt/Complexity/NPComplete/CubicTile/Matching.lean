/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Slots

/-!
# The matching before inserting fillers

Combine internal matches and the two orientations of the intercell links.
All matching positions are indexed by the physical cell and local slot.
The global seat numbers are used for comparisons along the spine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Book

variable {m n : ℕ} {x y u v : Coord m n} {p q : Bool} {a b c d : ℕ}
  {bits : List Bool} {z : Mode}

/-- Every internal edge joins two different site triples. -/
theorem Inside.apart (h : Inside z p a b) : a / 3 ≠ b / 3 := by
  have hn := h.bounds.2.2
  cases p
  · obtain ⟨i, j, he, rfl, rfl⟩ := h
    have := anchor_bounds he.fans.1
    have := anchor_bounds he.fans.2
    have := (fan_ends he.fans.1).2.2.2
    omega
  · change Mid z.odd a b ∨ TailEdge z.tails a b at h
    rcases h with ⟨i, j, _, rfl, rfl⟩ | ht
    · unfold third at *
      omega
    · unfold TailEdge at ht
      split at ht <;> omega

/-- The symmetric matching on slot triples in the full grid. -/
def Match (bits : List Bool) (p : Bool) (x : Coord m n) (a : ℕ)
    (y : Coord m n) (b : ℕ) : Prop :=
  (x = y ∧ Inside (mode bits x) p a b) ∨ Link p x a y b ∨ Link p y b x a

/-- Matching can be read in either direction. -/
theorem Match.symm (h : Match bits p x a y b) : Match bits p y b x a := by
  rcases h with ⟨rfl, hi⟩ | hl
  · exact .inl ⟨rfl, hi.symm⟩
  · exact .inr hl.symm

/-- A matched endpoint is occupied on its page according to the local flags. -/
theorem Match.used (h : Match bits p x a y b) : Used (mode bits x) p a := by
  rcases h with ⟨rfl, hi⟩ | hl
  · exact .inr ⟨b, hi⟩
  · exact .inl ((reserved_iff ..).mpr ⟨y, b, hl⟩)

/-- Conversely every occupied slot has a matching partner on its page. -/
theorem used_iff (bits : List Bool) (p : Bool) (x : Coord m n) (a : ℕ) :
    Used (mode bits x) p a ↔ ∃ y b, Match bits p x a y b := by
  constructor
  · rintro (hr | ⟨b, h⟩)
    · obtain ⟨y, b, hl⟩ := (reserved_iff ..).mp hr
      exact ⟨y, b, .inr hl⟩
    · exact ⟨x, b, .inl ⟨rfl, h⟩⟩
  · rintro ⟨y, b, h⟩
    exact h.used

/-- The matched slot determines its page, its partner cell and the slot there. -/
theorem Match.unique (h : Match bits p x a y b) (h' : Match bits q x a v d) :
    p = q ∧ y = v ∧ b = d := by
  rcases h with ⟨rfl, hi⟩ | hl
  · rcases h' with ⟨rfl, hi'⟩ | hl'
    · exact ⟨(hi.unique hi').1, rfl, (hi.unique hi').2⟩
    · exact (hi.not_reserved q ((reserved_iff ..).mpr ⟨v, d, hl'⟩)).elim
  · rcases h' with ⟨rfl, hi'⟩ | hl'
    · exact (hi'.not_reserved p ((reserved_iff ..).mpr ⟨y, b, hl⟩)).elim
    · rcases hl with h₁ | h₁ <;> rcases hl' with h₂ | h₂
      · exact h₁.start_inj h₂
      · exact (h₂.end_ne_start h₁ rfl).elim
      · exact (h₁.end_ne_start h₂ rfl).elim
      · exact h₁.end_inj h₂

/-- Matches within one cell always join two different sites. -/
theorem Match.apart (h : Match bits p x a y b) (he : x = y) : a / 3 ≠ b / 3 := by
  subst y
  rcases h with ⟨_, hi⟩ | hl | hl
  · exact hi.apart
  · exact (lt_irrefl _ hl.bounds.1).elim
  · exact (lt_irrefl _ hl.bounds.1).elim

private theorem forward (h : Match bits p x a y b) (hab : seat x a < seat y b) :
    (x = y ∧ Inside (mode bits x) p a b ∧ a < b) ∨ Link p x a y b := by
  unfold seat at hab
  rcases h with ⟨rfl, hi⟩ | hl | hl
  · exact .inl ⟨rfl, hi, by omega⟩
  · exact .inr hl
  · have := hl.bounds
    omega

/-- On one page two matches in increasing seat order cannot alternate. -/
theorem Match.nested (h : Match bits p x a y b) (h' : Match bits p u c v d)
    (hab : seat x a < seat y b) (hcd : seat u c < seat v d)
    (hl : seat x a < seat u c) (hm : seat u c < seat y b) : seat v d ≤ seat y b := by
  have hb := h.symm.used.bounds.1
  have hc := h'.used.bounds.1
  rcases forward h hab with ⟨rfl, hi, he⟩ | hg <;>
    rcases forward h' hcd with ⟨rfl, hi', he'⟩ | hg'
  · unfold seat at *
    have hx : x = u := rank_injective (by omega)
    subst u
    have := hi.nested hi' he he' (by omega) (by omega)
    omega
  · have := (hg'.outside x hi.bounds.1 hi.bounds.2.1).1
    omega
  · have := (hg.outside u hi'.bounds.1 hi'.bounds.2.1).2
    omega
  · exact hg.nested hg' hl hm

/-- A chosen site hits all three slots of its triple. The set uses site numbers,
while `a` is a slot number in spine order. -/
def Hit (odd : Bool) (s : Finset ℕ) (a : ℕ) : Prop :=
  ∃ i ∈ s, pos odd i = a / 3

variable {odd : Bool} {s : Finset ℕ} {i j : ℕ}

/-- A slot in a specified triple is hit exactly when the site is chosen. -/
theorem hit_iff (he : pos odd i = a / 3) : Hit odd s a ↔ i ∈ s := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact pos_injective odd (h.trans he.symm) ▸ hj
  · exact fun h => ⟨i, h, he⟩

private theorem hit_lower (h : j ∈ fan odd p i) :
    Hit odd s (anchor odd p i j) ↔ i ∈ body s := by
  have hi := (pos_lt odd i).mp (fan_ends h).2.1
  have hb := anchor_bounds h
  rw [hit_iff (i := i) (by omega)]
  simp [body, hi]

private theorem hit_mid (h : (i, j) ∈ upper odd ∨ (j, i) ∈ upper odd) :
    Hit odd s (third odd i) ↔ i ∈ body s := by
  have hi : i < 469 := by
    apply (pos_lt odd i).mp
    rcases h with h | h <;> have ht := (upper_page odd).1 _ h <;>
      simp only [interval] at ht <;> omega
  rw [hit_iff (i := i) (by unfold third; omega)]
  simp [body, hi]

private theorem avoid_lower (z : Mode) (s : Finset ℕ) :
    (∀ a b, Inside z false a b → Hit z.odd s a → ¬Hit z.odd s b) ↔
    (∀ e ∈ lower z.odd, live z.west z.east z.mask e.1 →
      e.2.1 ∈ body s → e.2.2 ∉ body s) := by
  constructor
  · rintro h ⟨e, i, j⟩ he ha hi hj
    have hl : Low z i j := ⟨e, .inl he, ha⟩
    exact h _ _ ⟨i, j, hl, rfl, rfl⟩ ((hit_lower hl.fans.1).mpr hi)
      ((hit_lower hl.fans.2).mpr hj)
  · rintro h a b he hi hj
    obtain ⟨i, j, hl, rfl, rfl⟩ := he
    have h₁ := (hit_lower hl.fans.1).mp hi
    have h₂ := (hit_lower hl.fans.2).mp hj
    obtain ⟨e, he | he, ha⟩ := hl
    · exact h _ he ha h₁ h₂
    · exact h _ he ha h₂ h₁

private theorem avoid_middle (odd : Bool) (s : Finset ℕ) :
    (∀ a b, Mid odd a b → Hit odd s a → ¬Hit odd s b) ↔
    (∀ e ∈ upper odd, e.1 ∈ body s → e.2 ∉ body s) := by
  constructor
  · rintro h ⟨i, j⟩ he hi hj
    exact h _ _ ⟨i, j, .inl he, rfl, rfl⟩ ((hit_mid (.inl he)).mpr hi)
      ((hit_mid (.inr he)).mpr hj)
  · rintro h a b ⟨i, j, he, rfl, rfl⟩ hi hj
    have h₁ := (hit_mid he).mp hi
    have h₂ := (hit_mid he.symm).mp hj
    rcases he with he | he
    · exact h _ he h₁ h₂
    · exact h _ he h₂ h₁

private theorem hit_tail (odd : Bool) (s : Finset ℕ) :
    (Hit odd s 1407 ↔ 469 ∈ s) ∧ (Hit odd s 1409 ↔ 469 ∈ s) ∧
    (Hit odd s 1410 ↔ 470 ∈ s) ∧ (Hit odd s 1412 ↔ 470 ∈ s) := by
  exact ⟨hit_iff (by cases odd <;> decide +kernel), hit_iff (by cases odd <;> decide +kernel),
    hit_iff (by cases odd <;> decide +kernel), hit_iff (by cases odd <;> decide +kernel)⟩

private theorem avoid_tails (bits : List Bool) (x : Coord m n) (s : Finset ℕ) :
    (∀ a b, TailEdge (mode bits x).tails a b → Hit (oddRow x) s a → ¬Hit (oddRow x) s b) ↔
    ((mate x = x → 469 ∈ s → 470 ∉ s) ∧
      (mate x ≠ x → (tailPort x ∈ s → 470 ∉ s) ∧ (tailPort x + 1 ∈ s → 469 ∉ s))) := by
  have h₆ : Hit (oddRow x) s 20 ↔ tailPort x ∈ s := by
    apply hit_iff
    unfold tailPort
    cases oddRow x <;> decide +kernel
  have h₇ : Hit (oddRow x) s 23 ↔ tailPort x + 1 ∈ s := by
    apply hit_iff
    unfold tailPort
    cases oddRow x <;> decide +kernel
  obtain ⟨_, h₈, _, h₉⟩ := hit_tail (oddRow x) s
  simp only [TailEdge, mode_tails]
  by_cases he : mate x = x
  · simp only [he, ne_eq, not_true_eq_false, ite_false, false_implies, true_implies, and_true]
    constructor
    · exact fun h hi hj => h _ _ (.inl ⟨rfl, rfl⟩) (h₈.mpr hi) (h₉.mpr hj)
    · rintro h a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ha hb
      · exact h (h₈.mp ha) (h₉.mp hb)
      · exact h (h₈.mp hb) (h₉.mp ha)
  · simp only [he, false_implies, true_and, true_implies,
      ne_eq, not_false_eq_true]
    constructor
    · intro h
      exact ⟨fun hi hj => h _ _ (.inl ⟨rfl, rfl⟩) (h₆.mpr hi) (h₉.mpr hj),
        fun hi hj => h _ _ (.inr (.inl ⟨rfl, rfl⟩)) (h₇.mpr hi) (h₈.mpr hj)⟩
    · rintro ⟨h, h'⟩ a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ha hb
      · exact h (h₆.mp ha) (h₉.mp hb)
      · exact h' (h₇.mp ha) (h₈.mp hb)
      · exact h (h₆.mp hb) (h₉.mp ha)
      · exact h' (h₇.mp hb) (h₈.mp ha)

private theorem inside_iff (bits : List Bool) (x : Coord m n) (s : Finset ℕ) :
    (∀ p a b, Inside (mode bits x) p a b → Hit (oddRow x) s a → ¬Hit (oddRow x) s b) ↔
    Expanded (oddRow x) (active bits x) (body s) ∧
    (mate x = x → 469 ∈ s → 470 ∉ s) ∧
    (mate x ≠ x → (tailPort x ∈ s → 470 ∉ s) ∧ (tailPort x + 1 ∈ s → 469 ∉ s)) := by
  rw [← avoid_tails bits x s]
  constructor
  · intro h
    refine ⟨⟨?_, (avoid_lower (mode bits x) s).mp (h false), (avoid_middle ..).mp ?_⟩, ?_⟩
    · exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · exact fun a b he => h true a b (.inl he)
    · exact fun a b he => h true a b (.inr he)
  · rintro ⟨⟨_, hl, hu⟩, ht⟩ (_ | _) a b he
    · exact (avoid_lower (mode bits x) s).mpr hl a b he
    · rcases he with h | h
      · exact (avoid_middle ..).mpr hu a b h
      · exact ht a b h

private def PairFree (r : Coord m n → Finset ℕ) (x : Coord m n) (a : ℕ)
    (y : Coord m n) (b : ℕ) : Prop :=
  ∀ i ≤ 1, Hit (oddRow x) (r x) (a + 3 * i) → ¬Hit (oddRow y) (r y) (b + 3 - 3 * i)

private theorem pair_iff (r : Coord m n → Finset ℕ)
    (ha : pos (oddRow x) i = a / 3) (ha' : pos (oddRow x) (i + 1) = (a + 3) / 3)
    (hb : pos (oddRow y) j = b / 3) (hb' : pos (oddRow y) (j + 1) = (b + 3) / 3) :
    PairFree r x a y b ↔ Compatible (r x) i (r y) j := by
  have h₀ : a + 3 * 0 = a := rfl
  have h₁ : a + 3 * 1 = a + 3 := rfl
  have h₂ : b + 3 - 3 * 0 = b + 3 := rfl
  have h₃ : b + 3 - 3 * 1 = b := by omega
  constructor
  · intro h
    have hs := h 0 (by decide)
    have ht := h 1 le_rfl
    rw [h₀, h₂, hit_iff ha, hit_iff hb'] at hs
    rw [h₁, h₃, hit_iff ha', hit_iff hb] at ht
    exact ⟨hs, ht⟩
  · intro h k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · rw [h₀, h₂, hit_iff ha, hit_iff hb']
      exact h.1
    · rw [h₁, h₃, hit_iff ha', hit_iff hb]
      exact h.2

private theorem horizontal_iff (r : Coord m n → Finset ℕ) :
    (∀ x y, Step x y → PairFree r x 14 y 2) ↔
    (∀ x y, East x y → Compatible (r x) 202 (r y) 18) := by
  have he (x y : Coord m n) (h : East x y) (ho : oddRow x = false) :
      PairFree r x 14 y 2 ↔ Compatible (r x) 202 (r y) 18 := by
    have hy := h.ranks.1.symm.trans ho
    apply pair_iff <;> first | rw [ho]; decide +kernel | rw [hy]; decide +kernel
  have ho (x y : Coord m n) (h : East x y) (hp : oddRow y = true) :
      PairFree r y 14 x 2 ↔ Compatible (r x) 202 (r y) 18 := by
    have hx := h.ranks.1.trans hp
    have hf : PairFree r y 14 x 2 ↔ Compatible (r y) 18 (r x) 202 := by
      apply pair_iff <;> first | rw [hx]; decide +kernel | rw [hp]; decide +kernel
    rw [hf]
    unfold Compatible
    tauto
  constructor
  · intro h x y hx
    cases hp : oddRow x
    · exact (he x y hx hp).mp (h _ _ (step_iff.mpr (.inl ⟨hp, hx⟩)))
    · have hy := hx.ranks.1.symm.trans hp
      exact (ho x y hx hy).mp (h _ _ (step_iff.mpr (.inr ⟨hy, hx⟩)))
  · intro h x y hx
    rcases step_iff.mp hx with ⟨hp, hh⟩ | ⟨hp, hh⟩
    · exact (he x y hh hp).mpr (h _ _ hh)
    · exact (ho y x hh hp).mpr (h _ _ hh)

private theorem vertical_iff (r : Coord m n → Finset ℕ) (h : South x y) (ho : oddRow x = !p) :
    PairFree r x (vertical p) y (vertical p) ↔
    if p then Compatible (r x) 176 (r y) 40 else Compatible (r x) 469 (r y) 469 := by
  have hy : oddRow y = p := by rw [h.ranks.2.2] at ho; simpa using ho
  cases p <;> apply pair_iff <;> first | rw [ho]; decide +kernel | rw [hy]; decide +kernel

/-- A family of site choices avoids the matching when no edge has both of
its endpoint triples hit. This does not constrain site numbers outside the grid. -/
def AvoidsMatch (bits : List Bool) (r : Coord m n → Finset ℕ) : Prop :=
  ∀ p x a y b, Match bits p x a y b →
    Hit (oddRow x) (r x) a → ¬Hit (oddRow y) (r y) b

/-- Avoiding matches on slots is exactly site independence, provided that
all selected site numbers are below 471. -/
theorem avoidsMatch_iff (bits : List Bool) {r : Coord m n → Finset ℕ}
    (hr : ∀ x, r x ⊆ Finset.range 471) :
    AvoidsMatch bits r ↔ SitePacking (active bits) r := by
  constructor
  · intro h
    have hi (x : Coord m n) := (inside_iff bits x (r x)).mp
      (fun p a b he => h p x a x b (.inl ⟨rfl, he⟩))
    have hd {p : Bool} {x y : Coord m n} (hs : South x y) (ho : oddRow x = !p) :=
      (vertical_iff r hs ho).mp
        (fun i hh => h p _ _ _ _ (.inr (.inl (.down hs ho hh))))
    refine ⟨fun x => ⟨hr x, (hi x).1⟩, fun x => ⟨?_, (hi x).2.2⟩, ?_, ?_⟩
    · by_cases he : mate x = x
      · rw [he]
        exact (hi x).2.1 he
      have hv : hasVertical false x = true := (mode_tails bits x).mpr he
      rcases (hasVertical_iff ..).mp hv with ⟨y, hs, ho⟩ | ⟨y, hs, ho⟩
      · rw [(hs.mates ho).1]
        exact (hd (p := false) hs ho).1
      · rw [(hs.mates ho).2.1]
        exact fun hx hy => (hd (p := false) hs ho).2 hy hx
    · apply (horizontal_iff r).mp
      rintro x y ⟨he, hs⟩ i hh
      exact h _ _ _ _ _ (.inr (.inl (.across he hs hh)))
    · exact fun _ _ hs ho => hd (p := true) hs ho
  · rintro ⟨hi, ht, he, hd⟩
    have hl {p : Bool} {x y : Coord m n} {a b : ℕ} (h : Link p x a y b) :
        Hit (oddRow x) (r x) a → ¬Hit (oddRow y) (r y) b := by
      cases h with
      | across hr hs hh => exact (horizontal_iff r).mpr he _ _ ⟨hr, hs⟩ _ hh
      | down hs ho hh =>
        refine (vertical_iff r hs ho).mpr ?_ _ hh
        cases p
        · have hx := (ht x).1
          have hy := (ht y).1
          rw [(hs.mates ho).1] at hx
          rw [(hs.mates ho).2.1] at hy
          exact ⟨hx, fun h₁ h₂ => hy h₂ h₁⟩
        · exact hd x y hs ho
    rintro p x a y b (⟨rfl, h⟩ | h | h)
    · have hu (he : mate x = x) : 469 ∈ r x → 470 ∉ r x := by
        simpa only [he] using (ht x).1
      exact (inside_iff bits x (r x)).mpr ⟨(hi x).2, hu, (ht x).2⟩ p a b h
    · exact hl h
    · exact fun h₁ h₂ => hl h h₂ h₁

/-- For positive width the two-page matching admits at least `m * n * 230` selected sites in
range, with no matched slots both selected, exactly when the grid has a satisfying signal.
-/
theorem match_iff (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    (∃ r : Coord m n → Finset ℕ, (∀ x, r x ⊆ Finset.range 471) ∧ AvoidsMatch bits r ∧
      m * n * 230 ≤ ∑ x, (r x).card) ↔ GridSat m n bits := by
  rw [← sitePacking_iff hn (localPacking m n bits)]
  constructor
  · rintro ⟨r, hr, ha, hc⟩
    exact ⟨r, (avoidsMatch_iff bits hr).mp ha, hc⟩
  · rintro ⟨r, hp, hc⟩
    have hr := fun x => (hp.1 x).1
    exact ⟨r, hr, (avoidsMatch_iff bits hr).mpr hp, hc⟩

end MetaMathlibExt.Complexity.NPComplete.CubicTile
