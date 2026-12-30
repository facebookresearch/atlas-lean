/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Transport

/-!
# Scheduling three prescribed lists of lengths

A counter records how much growth its marked cycle still needs and which parts
have yet to start. Each step consumes at least one unused part. As long as a
short part remains, there is a reserve of more than thirty letters per unused
part plus thirty. This permits a switch to a new long part whenever a counter
approaches zero.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

/-- The current profile, the growth still required in its marked cycle,
and the multiset of lengths not yet started. -/
structure Counter where
  now : Profile
  left : ℕ
  rest : Multiset ℕ

/-- All intended lengths, including singletons. -/
def Counter.target (x : Counter) : Multiset ℕ :=
  (x.now.1 + x.left) ::ₘ (x.now.2 + x.rest)

/-- The marked length is at least two, its remaining growth and unused parts
are positive, and together they require exactly `T` further letters. -/
structure Valid (T : ℕ) (x : Counter) : Prop where
  active : 2 ≤ x.now.1
  pos : 1 ≤ x.left
  good : ∀ s ∈ x.rest, 1 ≤ s
  balance : T = x.left + x.rest.sum

/-- At least one unused length is below fourteen. -/
def Short (x : Counter) : Prop := ∃ s ∈ x.rest, s < 14

/-- Three valid counters with `R` unused parts in total and a reserve
of more than `30 * (R + 1)` letters if any unused part is short. -/
structure State (T R : ℕ) (x y z : Counter) : Prop where
  first : Valid T x
  second : Valid T y
  third : Valid T z
  count : R = x.rest.card + y.rest.card + z.rest.card
  reserve : Short x ∨ Short y ∨ Short z → 30 * (R + 1) < T

variable {T R m e : ℕ} {x y z : Counter}

/-- There is a new state with fewer than `R` unused parts and the same targets.
For each realization of the current profiles on `n` letters, the new profiles
admit a realization whose size plus the new remaining growth is `n + T`. -/
def Transition (T R : ℕ) (x y z : Counter) : Prop :=
  ∃ T' R' x' y' z', R' < R ∧ State T' R' x' y' z' ∧
    x'.target = x.target ∧ y'.target = y.target ∧ z'.target = z.target ∧
    ∀ n, Realized n x.now y.now z.now →
      ∃ n', n' + T' = n + T ∧ Realized n' x'.now y'.now z'.now

private theorem State.rotate (h : State T R x y z) : State T R y z x :=
  ⟨h.second, h.third, h.first, by rw [h.count]; omega, fun hs => h.reserve (by tauto)⟩

private theorem State.reverse (h : State T R x y z) : State T R z y x :=
  ⟨h.third, h.second, h.first, by rw [h.count]; omega, fun hs => h.reserve (by tauto)⟩

private theorem Transition.rotate (h : Transition T R x y z) : Transition T R y z x := by
  obtain ⟨t, r, a, b, c, hr, hs, ha, hb, hc, he⟩ := h
  refine ⟨t, r, b, c, a, hr, hs.rotate, hb, hc, ha, fun n hn => ?_⟩
  obtain ⟨n', hn', h'⟩ := he n hn.rotate.rotate
  exact ⟨n', hn', h'.rotate⟩

private theorem Transition.reverse (h : Transition T R x y z) : Transition T R z y x := by
  obtain ⟨t, r, a, b, c, hr, hs, ha, hb, hc, he⟩ := h
  refine ⟨t, r, c, b, a, hr, hs.reverse, hc, hb, ha, fun n hn => ?_⟩
  obtain ⟨n', hn', h'⟩ := he n hn.reverse
  exact ⟨n', hn', h'.reverse⟩

private def cost : Step → ℕ
  | .grow => 0
  | _ => 1

private def Move (T e m : ℕ) (x : Counter) (d : Step) : Prop :=
  ∃ x' : Counter, x'.now = d.act m (x.now.1 + e, x.now.2) ∧
    Valid (T - (e + m)) x' ∧ x'.target = x.target ∧ x'.rest ≤ x.rest ∧
    x'.rest.card + cost d = x.rest.card ∧ e + m ≤ T

private theorem Valid.grow (h : Valid T x) (hl : e + m < x.left) : Move T e m x .grow := by
  have ha := h.active
  have hb := h.balance
  refine ⟨⟨(x.now.1 + e + m, x.now.2), x.left - (e + m), x.rest⟩, rfl,
    ⟨?_, ?_, h.good, ?_⟩, ?_, le_rfl, rfl, by omega⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · simp only [Counter.target, Nat.add_assoc, Nat.add_sub_of_le hl.le]

private theorem Valid.loose (h : Valid T x) {s : ℕ} (hs : s ∈ x.rest)
    (hm : s ≤ m) (hl : m < x.left) : Move T 0 m x (.loose s) := by
  obtain ⟨l, hrest⟩ := Multiset.exists_cons_of_mem hs
  have ha := h.active
  have hb := h.balance
  rw [hrest, Multiset.sum_cons] at hb
  have hd : l ≤ x.rest := hrest.symm ▸ Multiset.le_cons_self l s
  refine ⟨⟨(x.now.1 + (m - s), s ::ₘ x.now.2), x.left - (m - s), l⟩, rfl,
    ⟨?_, ?_, fun _ hi => h.good _ (Multiset.mem_of_le hd hi), ?_⟩,
    ?_, hd, ?_, by omega⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · simp only [Counter.target, hrest, Multiset.cons_add, Multiset.add_cons]
    rw [show x.now.1 + (m - s) + (x.left - (m - s)) = x.now.1 + x.left by omega]
  · rw [hrest, Multiset.card_cons]; rfl

private theorem Valid.turn (h : Valid T x) {b : ℕ} (hb : x.left = e + b)
    (hm : b + 2 ≤ m) (hu : m ≤ 11) (hl : ∃ s ∈ x.rest, 14 ≤ s) :
    Move T e m x (.turn b) := by
  obtain ⟨s, hs, hs'⟩ := hl
  obtain ⟨l, hrest⟩ := Multiset.exists_cons_of_mem hs
  have ht := h.balance
  rw [hrest, Multiset.sum_cons] at ht
  have hd : l ≤ x.rest := hrest.symm ▸ Multiset.le_cons_self l s
  refine ⟨⟨(m - b, (x.now.1 + e + b) ::ₘ x.now.2), s - (m - b), l⟩, rfl,
    ⟨?_, ?_, fun _ hi => h.good _ (Multiset.mem_of_le hd hi), ?_⟩,
    ?_, hd, ?_, by omega⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · simp only [Counter.target, hrest, Multiset.cons_add, Multiset.add_cons, hb,
      Nat.add_assoc, Nat.add_sub_of_le (show m - b ≤ s by omega)]
    exact Multiset.cons_swap ..
  · rw [hrest, Multiset.card_cons]; rfl

private theorem proceed {a b c : Step} (h : State T R x y z)
    (he : e % 2 = 0) (ht : Tile m a b c) (hd : 0 < cost a + cost b + cost c)
    (hs : Short x ∨ Short y ∨ Short z → e + m ≤ 23)
    (hx : Move T e m x a) (hy : Move T e m y b) (hz : Move T e m z c) :
    Transition T R x y z := by
  obtain ⟨x', ex, vx, tx, lx, cx, hT⟩ := hx
  obtain ⟨y', ey, vy, ty, ly, cy, _⟩ := hy
  obtain ⟨z', ez, vz, tz, lz, cz, _⟩ := hz
  have hr := h.count
  refine ⟨_, x'.rest.card + y'.rest.card + z'.rest.card, x', y', z', by omega,
    ⟨vx, vy, vz, rfl, ?_⟩, tx, ty, tz, ?_⟩
  · have mono {p q : Counter} (hl : p.rest ≤ q.rest) : Short p → Short q := by
      rintro ⟨s, hm, hlt⟩
      exact ⟨s, Multiset.mem_of_le hl hm, hlt⟩
    intro h'
    have old := h'.imp (mono lx) (Or.imp (mono ly) (mono lz))
    have := h.reserve old
    have := hs old
    omega
  · intro n hn
    refine ⟨n + e + m, by omega, ?_⟩
    rw [ex, ey, ez]
    exact (hn.fill he).extend ht


private theorem use_short (h : State T R x y z) (hs : Short x)
    (hx : 14 ≤ x.left) (hy : 14 ≤ y.left) (hz : 14 ≤ z.left) : Transition T R x y z := by
  obtain ⟨s, hm, hl⟩ := hs
  obtain ⟨m, h₁, h₂, t⟩ := loose (h.first.good s hm) (by omega)
  exact proceed h (e := 0) rfl t (Nat.zero_lt_succ _) (by intro; omega)
    (h.first.loose hm h₁ (by omega)) (h.second.grow (by omega)) (h.third.grow (by omega))

private theorem long_part (h : Valid T x) (hr : x.rest.card ≤ R)
    (hs : (30 * (R + 1) < T ∧ x.left ≤ 19) ∨ (¬Short x ∧ x.left < T)) :
    ∃ s ∈ x.rest, 14 ≤ s := by
  by_contra! hn
  have hb := h.balance
  rcases hs with h₁ | h₂
  · have hu := x.rest.sum_le_card_nsmul 13 (fun s hm => by have := hn s hm; omega)
    rw [smul_eq_mul] at hu
    omega
  · have hz : x.rest = 0 := by
      by_contra hne
      obtain ⟨s, hm⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hne)
      exact h₂.1 ⟨s, hm, hn s hm⟩
    rw [hz, Multiset.sum_zero] at hb
    omega

private theorem margin (h : Valid T x) (hs : ¬Short x) (hr : 0 < x.rest.card) :
    x.left + 14 ≤ T := by
  obtain ⟨s, hm⟩ := Multiset.card_pos_iff_exists_mem.mp hr
  have hl : 14 ≤ s := le_of_not_gt fun hlt => hs ⟨s, hm, hlt⟩
  rw [h.balance]
  exact Nat.add_le_add_left (hl.trans (Multiset.le_sum_of_mem hm)) _

-- Include consecutive counters through the first gap greater than three.
private theorem switches (h : State T R x y z) (hr : 0 < R)
    (hxy : x.left ≤ y.left) (hyz : y.left ≤ z.left)
    (hs : Short x ∨ Short y ∨ Short z → x.left ≤ 13) : Transition T R x y z := by
  have hc := h.count
  have room (w : Counter) (hw : Valid T w) (hw' : w = x ∨ w = y ∨ w = z)
      (hl : w.left ≤ x.left + 6) : ∃ s ∈ w.rest, 14 ≤ s := by
    apply long_part hw (R := R) (by rcases hw' with rfl | rfl | rfl <;> omega)
    by_cases ha : Short x ∨ Short y ∨ Short z
    · exact .inl ⟨h.reserve ha, by have := hs ha; omega⟩
    have hm : x.left + 14 ≤ T := by
      have hx : ¬ Short x := fun hh => ha (.inl hh)
      have hy : ¬ Short y := fun hh => ha (.inr (.inl hh))
      have hz : ¬ Short z := fun hh => ha (.inr (.inr hh))
      by_cases ax : 0 < x.rest.card
      · exact margin h.first hx ax
      by_cases ay : 0 < y.rest.card
      · have := margin h.second hy ay
        omega
      have := margin h.third hz (by omega)
      omega
    refine .inr ⟨?_, by omega⟩
    rcases hw' with rfl | rfl | rfl <;> tauto
  have hx := room x h.first (.inl rfl) (by omega)
  have hp := h.first.pos
  let e := 2 * ((x.left - 1) / 2)
  let a := x.left - e
  have he : e % 2 = 0 := by unfold e; omega
  have ha : 1 ≤ a := by unfold a e; omega
  have hb : a ≤ 2 := by unfold a e; omega
  have eq : x.left = e + a := by unfold a e; omega
  have spent (m : ℕ) (hu : m ≤ 11) : Short x ∨ Short y ∨ Short z → e + m ≤ 23 :=
    fun h' => by have := hs h'; omega
  by_cases h₁ : y.left ≤ x.left + 3
  · let g := y.left - x.left
    have hg : g ≤ 3 := by unfold g; omega
    have ey : y.left = e + (a + g) := by unfold g; omega
    have hy := room y h.second (.inr (.inl rfl)) (by omega)
    by_cases h₂ : z.left ≤ y.left + 3
    · let k := z.left - y.left
      have hk : k ≤ 3 := by unfold k; omega
      have ez : z.left = e + (a + g + k) := by unfold k; omega
      have hz := room z h.third (.inr (.inr rfl)) (by omega)
      obtain ⟨m, hm, hu, t⟩ := switchThree ha hb hg hk
      exact proceed h he t (Nat.zero_lt_succ _) (spent m hu)
        (h.first.turn eq (by omega) hu hx) (h.second.turn ey (by omega) hu hy)
        (h.third.turn ez hm hu hz)
    · obtain ⟨m, hm, hu, t⟩ := switchTwo ha hb hg
      have h₃ : m ≤ 11 := by omega
      exact proceed h he t (Nat.zero_lt_succ _) (spent m h₃)
        (h.first.turn eq (by omega) h₃ hx) (h.second.turn ey hm h₃ hy)
        (h.third.grow (by omega))
  · obtain ⟨m, hm, hu, t⟩ := switchOne ha hb
    have h₃ : m ≤ 11 := by omega
    exact proceed h he t (Nat.zero_lt_succ _) (spent m h₃)
      (h.first.turn eq hm h₃ hx) (h.second.grow (by omega)) (h.third.grow (by omega))

private theorem sorted (h : State T R x y z) (hr : 0 < R)
    (hxy : x.left ≤ y.left) (hyz : y.left ≤ z.left) : Transition T R x y z := by
  by_cases hs : Short x ∨ Short y ∨ Short z → x.left ≤ 13
  · exact switches h hr hxy hyz hs
  push Not at hs
  obtain ⟨hs, hl⟩ := hs
  rcases hs with hs | hs | hs
  · exact use_short h hs hl (by omega) (by omega)
  · exact (use_short h.rotate hs (by omega) (by omega) hl).rotate.rotate
  · exact (use_short h.reverse hs (by omega) (by omega) hl).reverse

/-- From a state of three valid counters satisfying the reserve condition, if
at least one unused part remains, a transition decreases the unused count
while preserving the targets, reserve condition, and realizability at the
same final size. -/
theorem State.progress (h : State T R x y z) (hr : 0 < R) : Transition T R x y z := by
  rcases le_total x.left y.left with h₁ | h₁
  · rcases le_total y.left z.left with h₂ | h₂
    · exact sorted h hr h₁ h₂
    rcases le_total x.left z.left with h₃ | h₃
    · exact (sorted h.reverse.rotate.rotate hr h₃ h₂).rotate.reverse
    · exact (sorted h.rotate.rotate hr h₃ h₁).rotate
  · rcases le_total x.left z.left with h₂ | h₂
    · exact (sorted h.rotate.rotate.reverse hr h₁ h₂).reverse.rotate
    rcases le_total y.left z.left with h₃ | h₃
    · exact (sorted h.rotate hr h₃ h₂).rotate.rotate
    · exact (sorted h.reverse hr h₃ h₁).reverse

end MathlibExt.GroupTheory.SparseCycleProduct
