/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OrientalHouseDefs

/-!
# Directed visits in ORIENTAL HOUSE

The first and last directions of a visit agree across every edge of the visit. On an edge
between regions they are fixed by the direction of that edge. These local constraints suffice
to force a path through a two-row rectangle, including its incoming and outgoing steps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

variable {i : OrientalHouseInstance} {x y z : Cell i} {d e : ℕ}

/-- The arrow pointing back along a grid edge, for the codes `1` through `4`. -/
def back (d : ℕ) : ℕ :=
  if d = 1 then 2 else if d = 2 then 1 else if d = 3 then 4 else if d = 4 then 3 else d

lemma back_back (d : ℕ) : back (back d) = d := by
  unfold back
  grind

lemma MovesInDirection.rev (h : MovesInDirection x y d) : MovesInDirection y x (back d) := by
  rcases h with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
  · exact .inr (.inl ⟨rfl, a, b.symm⟩)
  · exact .inl ⟨rfl, a, b.symm⟩
  · exact .inr (.inr (.inr ⟨rfl, a.symm, b⟩))
  · exact .inr (.inr (.inl ⟨rfl, a.symm, b⟩))

lemma MovesInDirection.unique (h : MovesInDirection x y d) (k : MovesInDirection x z d) :
    y = z := by
  unfold MovesInDirection at *
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma MovesInDirection.code (h : MovesInDirection x y d) (k : MovesInDirection x y e) : d = e := by
  unfold MovesInDirection at *
  omega

lemma MovesInDirection.bounds (h : MovesInDirection x y d) : 1 ≤ d ∧ d ≤ 4 := by
  unfold MovesInDirection at h
  omega

/-- Directions on the two edges incident to a cell and on the two edges delimiting its
region visit. Missing edges at the endpoints can be assigned arbitrary values. -/
structure Visit where
  arrive : ℕ
  depart : ℕ
  first : ℕ
  last : ℕ

/-- Local consequences of a solution, with times numbered from zero. The visit boundaries
are tracked even for unmarked cells, including a blank end of a domino. -/
structure Trace (i : OrientalHouseInstance) where
  time : Cell i → ℕ
  size : ℕ
  v : Cell i → Visit
  inj : Function.Injective time
  bound (x : Cell i) : time x < size
  start {x : Cell i} : coords x = i.1 → time x = 0 ∧ (v x).first = 0
  finish {x : Cell i} : coords x = i.2.1 → time x + 1 = size
  prev (x : Cell i) : coords x ≠ i.1 → ∃ y, time y + 1 = time x
  next (x : Cell i) : coords x ≠ i.2.1 → ∃ y, time x + 1 = time y
  step {x y : Cell i} : time x + 1 = time y →
    MovesInDirection x y (v x).depart ∧ (v x).depart = (v y).arrive
  clue (x : Cell i) : (entry i x).2 ≠ 0 → (v x).first = (entry i x).2 ∨ (v x).last = (entry i x).2
  join {x y : Cell i} : time x + 1 = time y → (entry i x).1 = (entry i y).1 →
    (v x).first = (v y).first ∧ (v x).last = (v y).last
  cross {x y : Cell i} : time x + 1 = time y → (entry i x).1 ≠ (entry i y).1 →
    (v x).last = (v x).depart ∧ (v y).first = (v y).arrive

/-- A maximal interval of the label of `x` around its first occurrence in `q`. -/
def Run (q : List (Cell i)) (x : Cell i) (a b : ℕ) : Prop :=
  a ≤ q.idxOf x ∧ q.idxOf x ≤ b ∧ b < q.length ∧
  (∀ j, a ≤ j → j ≤ b → (q[j]?).map (fun y => (entry i y).1) = some (entry i x).1) ∧
  (a = 0 ∨ (q[a - 1]?).map (fun y => (entry i y).1) ≠ some (entry i x).1) ∧
  (q[b + 1]?).map (fun y => (entry i y).1) ≠ some (entry i x).1

/-- Every cell occurring in a list belongs to such a maximal interval. -/
lemma exists_run (q : List (Cell i)) (x : Cell i) (hx : x ∈ q) :
    ∃ a b, Run q x a b := by
  classical
  let P (j : ℕ) := (q[j]?).map (fun y => (entry i y).1) ≠ some (entry i x).1
  have hp : ¬ P (q.idxOf x) := by
    simp only [P, List.getElem?_idxOf hx, Option.map_some, ne_eq, not_not]
  have hq : P q.length := by simp [P]
  have h : ∃ j, q.idxOf x < j ∧ P j := ⟨q.length, List.idxOf_lt_length_iff.mpr hx, hq⟩
  let a := Nat.findGreatest (fun j => P (j - 1)) (q.idxOf x)
  obtain ⟨ha, h₁, h₂⟩ := Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (fun j => P (j - 1)) (q.idxOf x) = a from rfl)
  obtain ⟨hb, h₃⟩ := Nat.find_spec h
  have h₄ := Nat.find_min' h (show q.idxOf x < q.length ∧ P q.length from
    ⟨List.idxOf_lt_length_iff.mpr hx, hq⟩)
  refine ⟨a, Nat.find h - 1, ha, by omega, by omega, ?_, or_iff_not_imp_left.mpr h₁, ?_⟩
  · intro j hj hk
    by_contra hn
    rcases lt_trichotomy j (q.idxOf x) with hlt | rfl | hgt
    · exact h₂ (n := j + 1) (by omega) hlt hn
    · exact hp hn
    · exact Nat.find_min h (by omega : j < Nat.find h) ⟨hgt, hn⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]

private lemma Run.eq {q : List (Cell i)} {a b c f : ℕ} (hx : Run q x a b) (hy : Run q y c f)
    (h : q.idxOf x + 1 = q.idxOf y) (hr : (entry i x).1 = (entry i y).1) : a = c ∧ b = f := by
  obtain ⟨ha, hb, -, h₁, h₂, h₃⟩ := hx
  obtain ⟨hc, hf, -, h₄, h₅, h₆⟩ := hy
  rw [hr] at h₁ h₂ h₃
  constructor
  · rcases lt_trichotomy a c with hlt | he | hgt
    · exact False.elim ((h₅.resolve_left (by omega)) (h₁ _ (by omega) (by omega)))
    · exact he
    · exact False.elim ((h₂.resolve_left (by omega)) (h₄ _ (by omega) (by omega)))
  · rcases lt_trichotomy b f with hlt | he | hgt
    · exact False.elim (h₃ (h₄ _ (by omega) (by omega)))
    · exact he
    · exact False.elim (h₆ (h₁ _ (by omega) (by omega)))

private noncomputable def heading (q : List (Cell i)) (j : ℕ) : ℕ :=
  if j = 0 then 0 else Classical.epsilon (StepInDirection q (j - 1) j)

private lemma heading_eq {q : List (Cell i)} {j : ℕ}
    (hj : 0 < j) (h : StepInDirection q (j - 1) j d) : heading q j = d := by
  have h' : StepInDirection q (j - 1) j (heading q j) := by
    rw [heading, ite_eq_right hj.ne']
    exact Classical.epsilon_spec ⟨d, h⟩
  obtain ⟨x, y, hx, hy, m⟩ := h
  obtain ⟨x', y', hx', hy', m'⟩ := h'
  cases Option.some.inj (hx'.symm.trans hx)
  cases Option.some.inj (hy'.symm.trans hy)
  exact m'.code m

/-- A solution gives a trace of its support, in order. -/
theorem exists_trace {s f : Cell i} (hs : coords s = i.1) (hf : coords f = i.2.1)
    (p : (Grid i).Walk s f) (hp : p.IsHamiltonian) (hr : ArrowRule i p.support) :
    ∃ r : Trace i, ∀ x, r.time x = p.support.idxOf x := by
  let q := p.support
  have qx (x : Cell i) : q[q.idxOf x]? = some x := List.getElem?_idxOf (hp.mem_support x)
  have lt (x : Cell i) : q.idxOf x < q.length := List.idxOf_lt_length_iff.mpr (hp.mem_support x)
  have nd : q.Nodup := hp.isPath.support_nodup
  have runs (x : Cell i) : ∃ a b, Run q x a b ∧ ((entry i x).2 ≠ 0 →
      (heading q a = (entry i x).2 ∨ heading q (b + 1) = (entry i x).2)) := by
    by_cases hx : (entry i x).2 = 0
    · obtain ⟨a, b, hh⟩ := exists_run q x (hp.mem_support x)
      exact ⟨a, b, hh, fun h => (h hx).elim⟩
    obtain ⟨a, b, ha, hb, hlen, hall, hl, hr', hd⟩ := hr _ _ (qx x) hx
    refine ⟨a, b, ⟨ha, hb, hlen, hall, hl, hr'⟩, fun _ => ?_⟩
    rcases hd with ⟨ha, h⟩ | h
    · exact .inl (heading_eq ha h)
    · exact .inr (heading_eq (Nat.succ_pos b) h)
  choose a b hruns using runs
  let v (x : Cell i) : Visit :=
    ⟨heading q (q.idxOf x), heading q (q.idxOf x + 1), heading q (a x), heading q (b x + 1)⟩
  refine ⟨⟨(fun x => q.idxOf x), q.length, v, ?_, lt, ?_, ?_, ?_, ?_, ?_,
    fun x h => (hruns x).2 h, ?_, ?_⟩,
    fun _ => rfl⟩
  · intro x y h
    change q.idxOf x = q.idxOf y at h
    exact Option.some.inj ((qx x).symm.trans (h ▸ qx y : q[q.idxOf x]? = some y))
  · intro x hx
    have hxs : x = s := Prod.ext (Fin.ext (congrArg Prod.fst (hx.trans hs.symm)))
      (Fin.ext (congrArg Prod.snd (hx.trans hs.symm)))
    have hz : q.idxOf x = 0 := by
      apply (nd.getElem?_inj (lt x)).mp
      rw [qx, ← List.head?_eq_getElem?, List.head?_eq_some_head p.support_ne_nil,
        p.head_support, hxs]
    have ha := (hruns x).1.1
    exact ⟨hz, by change heading q (a x) = 0; simp [heading, show a x = 0 by omega]⟩
  · intro x hx
    have hxf : x = f := Prod.ext (Fin.ext (congrArg Prod.fst (hx.trans hf.symm)))
      (Fin.ext (congrArg Prod.snd (hx.trans hf.symm)))
    have hz : q.idxOf x = q.length - 1 := by
      apply (nd.getElem?_inj (lt x)).mp
      rw [qx, ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast p.support_ne_nil,
        p.getLast_support, hxf]
    change q.idxOf x + 1 = q.length
    have := lt x
    omega
  · intro x hx
    have h0 : 0 < q.idxOf x := by
      by_contra! h
      have he := qx x
      rw [Nat.eq_zero_of_le_zero h, ← List.head?_eq_getElem?,
        List.head?_eq_some_head p.support_ne_nil, p.head_support] at he
      exact hx ((Option.some.inj he) ▸ hs)
    refine ⟨q[q.idxOf x - 1]'(by have := lt x; omega), ?_⟩
    rw [nd.idxOf_getElem]
    omega
  · intro x hx
    have h0 : q.idxOf x + 1 < q.length := by
      by_contra! h
      have he := qx x
      rw [show q.idxOf x = q.length - 1 by have := lt x; omega, ← List.getLast?_eq_getElem?,
        List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support] at he
      exact hx ((Option.some.inj he) ▸ hf)
    exact ⟨q[q.idxOf x + 1], (nd.idxOf_getElem _ h0).symm⟩
  · intro x y h
    change q.idxOf x + 1 = q.idxOf y at h
    have hchain : q.IsChain (Grid i).Adj := p.isChain_adj_support
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp
      (show q[q.idxOf x + 1]? = some y by rw [h]; exact qx y)
    have hadj := List.isChain_iff_getElem.mp hchain (q.idxOf x) hlt
    rw [List.getElem_idxOf, he] at hadj
    have hm : ∃ d, MovesInDirection x y d := by
      rw [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
        at hadj
      rcases hadj with ⟨h₁ | h₁, h₂⟩ | ⟨h₁ | h₁, h₂⟩
      · exact ⟨2, .inr (.inl ⟨rfl, h₁, h₂.symm⟩)⟩
      · exact ⟨1, .inl ⟨rfl, h₁, h₂.symm⟩⟩
      · exact ⟨4, .inr (.inr (.inr ⟨rfl, h₂.symm, h₁⟩))⟩
      · exact ⟨3, .inr (.inr (.inl ⟨rfl, h₂.symm, h₁⟩))⟩
    obtain ⟨d, m⟩ := hm
    have hd : StepInDirection q (q.idxOf x + 1 - 1) (q.idxOf x + 1) d :=
      ⟨x, y, qx x, by rw [h]; exact qx y, m⟩
    refine ⟨?_, congrArg (heading q) h⟩
    change MovesInDirection x y (heading q (q.idxOf x + 1))
    rwa [heading_eq (Nat.succ_pos _) hd]
  · intro x y h hl
    obtain ⟨h₁, h₂⟩ := (hruns x).1.eq (hruns y).1 h hl
    exact ⟨congrArg (heading q) h₁, congrArg (fun j => heading q (j + 1)) h₂⟩
  · intro x y h hl
    change q.idxOf x + 1 = q.idxOf y at h
    constructor
    · obtain ⟨h₁, h₂, -, h₃, -⟩ := (hruns x).1
      have he : b x = q.idxOf x := by
        by_contra hn
        have hn' := h₃ (q.idxOf y) (by omega) (by omega)
        rw [qx y, Option.map_some] at hn'
        exact hl (Option.some.inj hn').symm
      exact congrArg (fun j => heading q (j + 1)) he
    · obtain ⟨h₁, h₂, -, h₃, -⟩ := (hruns y).1
      have he : a y = q.idxOf y := by
        by_contra hn
        have hn' := h₃ (q.idxOf x) (by omega) (by omega)
        rw [qx x, Option.map_some] at hn'
        exact hl (Option.some.inj hn')
      exact congrArg (heading q) he

namespace Trace

variable (r : Trace i)

lemma follow (m : MovesInDirection x y d) (hx : coords x ≠ i.2.1) :
    (r.v x).depart = d ↔ r.time x + 1 = r.time y := by
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := r.next x hx
    have hm := (r.step hz).1
    rw [hd] at hm
    rwa [m.unique hm]
  · exact fun h => (r.step h).1.code m

lemma precede (m : MovesInDirection x y d) (hy : coords y ≠ i.1) :
    (r.v y).arrive = d ↔ r.time x + 1 = r.time y := by
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := r.prev y hy
    obtain ⟨hm, he⟩ := r.step hz
    rw [he, hd] at hm
    rwa [m.rev.unique hm.rev]
  · intro h
    rw [← (r.step h).2]
    exact (r.step h).1.code m

lemma no_return (hx : coords x ≠ i.1) (hx' : coords x ≠ i.2.1) :
    (r.v x).depart ≠ back (r.v x).arrive := by
  obtain ⟨y, hy⟩ := r.prev x hx
  obtain ⟨m, h⟩ := r.step hy
  intro hrev
  rw [← h, r.follow m.rev hx'] at hrev
  omega

end Trace

/-- The four possible orientations of a rectangle. The letters refer to the unrotated view. -/
structure Frame where
  n : ℕ
  s : ℕ
  w : ℕ
  e : ℕ
  rotation : (n = 1 ∧ s = 2 ∧ w = 3 ∧ e = 4) ∨ (n = 4 ∧ s = 3 ∧ w = 1 ∧ e = 2) ∨
    (n = 2 ∧ s = 1 ∧ w = 4 ∧ e = 3) ∨ (n = 3 ∧ s = 4 ∧ w = 2 ∧ e = 1)

/-- A cell with a given clue, away from the endpoints. -/
def Marked (x : Cell i) (d : ℕ) : Prop :=
  coords x ≠ i.1 ∧ coords x ≠ i.2.1 ∧ (entry i x).2 = d ∧ d ≠ 0

/-- The side facing `d` meets no cell of the same label. This includes a side on the rim. -/
def Rim (x : Cell i) (d : ℕ) : Prop := ∀ y, MovesInDirection x y d → (entry i x).1 ≠ (entry i y).1

/-- The seed has rows `a b c d` and `f g h k`. Only `k` is a separate region. -/
structure Seed (i : OrientalHouseInstance) (u : Frame) where
  a : Cell i
  b : Cell i
  c : Cell i
  d : Cell i
  f : Cell i
  g : Cell i
  h : Cell i
  k : Cell i
  marks : Marked a u.s ∧ Marked b u.n ∧ Marked c u.n ∧ Marked d u.n ∧
    Marked f u.s ∧ Marked g u.w ∧ Marked h u.s ∧ Marked k u.s
  top : MovesInDirection a b u.e ∧ MovesInDirection b c u.e ∧ MovesInDirection c d u.e
  bottom : MovesInDirection f g u.e ∧ MovesInDirection g h u.e ∧ MovesInDirection h k u.e
  down : MovesInDirection a f u.s ∧ MovesInDirection b g u.s ∧
    MovesInDirection c h u.s ∧ MovesInDirection d k u.s
  labels : (entry i a).1 = (entry i f).1 ∧ (entry i b).1 = (entry i f).1 ∧
    (entry i c).1 = (entry i f).1 ∧ (entry i d).1 = (entry i f).1 ∧
    (entry i g).1 = (entry i f).1 ∧ (entry i h).1 = (entry i f).1
  outside : Rim a u.n ∧ Rim a u.w ∧ Rim b u.n ∧ Rim c u.n ∧ Rim d u.n ∧ Rim d u.e ∧
    Rim d u.s ∧ Rim f u.s ∧ Rim f u.w ∧ Rim g u.s ∧ Rim h u.s ∧ Rim h u.e ∧ ∀ j, Rim k j

private def Lit (p : Visit) (n s w e d : ℕ) : Prop :=
  (p.arrive = n ∨ p.arrive = s ∨ p.arrive = w ∨ p.arrive = e) ∧
  (p.depart = n ∨ p.depart = s ∨ p.depart = w ∨ p.depart = e) ∧
  (p.arrive = n → p.depart ≠ s) ∧ (p.arrive = s → p.depart ≠ n) ∧
  (p.arrive = w → p.depart ≠ e) ∧ (p.arrive = e → p.depart ≠ w) ∧
  (p.first = d ∨ p.last = d)

private def Bond (p q : Visit) (d : ℕ) : Prop :=
  (p.depart = d ↔ q.arrive = d) ∧ (p.depart = d → p.first = q.first ∧ p.last = q.last)

private def OpenSide (p : Visit) (d r : ℕ) : Prop :=
  (p.depart = d → p.last = d) ∧ (p.arrive = r → p.first = r)

private lemma lit (r : Trace i) (u : Frame) (hx : Marked x d) :
    Lit (r.v x) u.n u.s u.w u.e d := by
  obtain ⟨hx, hx', he, hn⟩ := hx
  obtain ⟨y, hy⟩ := r.prev x hx
  obtain ⟨z, hz⟩ := r.next x hx'
  have hi := (r.step hy).1.bounds
  rw [(r.step hy).2] at hi
  have ho := (r.step hz).1.bounds
  have hf := r.no_return hx hx'
  have hd := r.clue x (he ▸ hn)
  rw [he] at hd
  have hr := u.rotation
  unfold Lit back at *
  grind

private lemma bond (r : Trace i) {j k : ℕ} (hx : Marked x j) (hy : Marked y k)
    (m : MovesInDirection x y d) (h : (entry i x).1 = (entry i y).1) :
    Bond (r.v x) (r.v y) d ∧ Bond (r.v y) (r.v x) (back d) := by
  obtain ⟨hx, hx', -, -⟩ := hx
  obtain ⟨hy, hy', -, -⟩ := hy
  exact ⟨⟨(r.follow m hx').trans (r.precede m hy).symm,
    fun hd => r.join ((r.follow m hx').mp hd) h⟩,
    ⟨(r.follow m.rev hy').trans (r.precede m.rev hx).symm,
    fun hd => r.join ((r.follow m.rev hy').mp hd) h.symm⟩⟩

private lemma openSide (r : Trace i) {j : ℕ} (hx : Marked x j) (h : Rim x d) :
    OpenSide (r.v x) d (back d) := by
  obtain ⟨hx, hx', -, -⟩ := hx
  constructor
  · intro hd
    obtain ⟨y, hy⟩ := r.next x hx'
    have m := (r.step hy).1
    rw [hd] at m
    exact ((r.cross hy (h _ m)).1).trans hd
  · intro hd
    obtain ⟨y, hy⟩ := r.prev x hx
    obtain ⟨m, hm⟩ := r.step hy
    rw [hm, hd] at m
    have mr := m.rev
    rw [back_back] at mr
    exact ((r.cross hy (h _ mr).symm).2).trans hd

set_option maxHeartbeats 3000000 in
-- Case splits over the eight cells' possible incoming and outgoing edges.
private lemma seed_steps (a b c d f g h k : Visit) (N S W E : ℕ)
    (hns : N ≠ S) (hnw : N ≠ W) (hne : N ≠ E) (hsw : S ≠ W) (hse : S ≠ E) (hwe : W ≠ E)
    (ha : Lit a N S W E S) (hb : Lit b N S W E N)
    (hc : Lit c N S W E N) (hd : Lit d N S W E N)
    (hf : Lit f N S W E S) (hg : Lit g N S W E W)
    (hh : Lit h N S W E S) (hk : k.arrive = S ∨ k.depart = S)
    (hab : Bond a b E ∧ Bond b a W) (hbc : Bond b c E ∧ Bond c b W)
    (hcd : Bond c d E ∧ Bond d c W) (haf : Bond a f S ∧ Bond f a N)
    (hbg : Bond b g S ∧ Bond g b N) (hch : Bond c h S ∧ Bond h c N)
    (hfg : Bond f g E ∧ Bond g f W) (hgh : Bond g h E ∧ Bond h g W)
    (hdk : d.depart = S ↔ k.arrive = S) (hkh : k.depart = W ↔ h.arrive = W)
    (ha' : OpenSide a N S ∧ OpenSide a W E) (hb' : OpenSide b N S)
    (hc' : OpenSide c N S) (hd' : OpenSide d N S ∧ OpenSide d E W ∧ OpenSide d S N)
    (hf' : OpenSide f S N ∧ OpenSide f W E) (hg' : OpenSide g S N)
    (hh' : OpenSide h S N ∧ OpenSide h E W) :
    f.arrive = N ∧ f.depart = N ∧ a.depart = E ∧ b.depart = E ∧ c.depart = E ∧
      d.depart = S ∧ k.depart = W ∧ h.depart = W ∧ g.depart = S := by
  unfold Lit Bond OpenSide at *
  -- The west clue on `g` forces entry through `h`. The separate south clue on `k`
  -- then forces the preceding visit to end at `d`, having entered from below `f`.
  have hw : h.arrive = W := by grind (splits := 200)
  have hs : d.depart = S := by grind
  have hn : f.arrive = N := by grind (splits := 200)
  grind (splits := 200)

/-- The path must enter from below `f`, visit `f a b c d k h g`, and leave below `g`, in
coordinates relative to the seed's frame. -/
theorem Seed.forced {u : Frame} (t : Seed i u) (r : Trace i) :
    (r.v t.f).arrive = u.n ∧ (r.v t.f).depart = u.n ∧ (r.v t.a).depart = u.e ∧
    (r.v t.b).depart = u.e ∧ (r.v t.c).depart = u.e ∧ (r.v t.d).depart = u.s ∧
    (r.v t.k).depart = u.w ∧ (r.v t.h).depart = u.w ∧ (r.v t.g).depart = u.s := by
  obtain ⟨ha, hb, hc, hd, hf, hg, hh, hk⟩ := t.marks
  obtain ⟨hab, hbc, hcd⟩ := t.top
  obtain ⟨hfg, hgh, hhk⟩ := t.bottom
  obtain ⟨haf, hbg, hch, hdk⟩ := t.down
  obtain ⟨al, bl, cl, dl, gl, hl⟩ := t.labels
  obtain ⟨an, aw, bn, cn, dn, de, ds, fs, fw, gs, hs, he, ko⟩ := t.outside
  have rot := u.rotation
  have hns : back u.n = u.s := by unfold back; grind
  have hsn : back u.s = u.n := by rw [← hns, back_back]
  have hwe : back u.w = u.e := by unfold back; grind
  have hew : back u.e = u.w := by rw [← hwe, back_back]
  have hkw := hhk.rev
  rw [hew] at hkw
  have hks : (r.v t.k).arrive = u.s ∨ (r.v t.k).depart = u.s := by
    obtain ⟨p, hp⟩ := r.prev _ hk.1
    obtain ⟨q, hq⟩ := r.next _ hk.2.1
    have hv : (entry i t.k).2 ≠ 0 := hk.2.2.1 ▸ hk.2.2.2
    have hin := (r.cross hp (ko _ _ (r.step hp).1.rev).symm).2
    have hout := (r.cross hq (ko _ _ (r.step hq).1)).1
    simpa only [hin, hout, hk.2.2.1] using r.clue _ hv
  refine seed_steps _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (lit r u ha) (lit r u hb) (lit r u hc) (lit r u hd) (lit r u hf)
    (lit r u hg) (lit r u hh) hks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ((r.follow hdk hd.2.1).trans (r.precede hdk hk.1).symm)
    ((r.follow hkw hk.2.1).trans (r.precede hkw hh.1).symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hew] using bond r ha hb hab (al.trans bl.symm)
  · simpa only [hew] using bond r hb hc hbc (bl.trans cl.symm)
  · simpa only [hew] using bond r hc hd hcd (cl.trans dl.symm)
  · simpa only [hsn] using bond r ha hf haf al
  · simpa only [hsn] using bond r hb hg hbg (bl.trans gl.symm)
  · simpa only [hsn] using bond r hc hh hch (cl.trans hl.symm)
  · simpa only [hew] using bond r hf hg hfg gl.symm
  · simpa only [hew] using bond r hg hh hgh (gl.trans hl.symm)
  · rw [← hns, ← hwe]
    exact ⟨openSide r ha an, openSide r ha aw⟩
  · simpa only [hns] using openSide r hb bn
  · simpa only [hns] using openSide r hc cn
  · exact ⟨by simpa only [hns] using openSide r hd dn,
      by simpa only [hew] using openSide r hd de, by simpa only [hsn] using openSide r hd ds⟩
  · exact ⟨by simpa only [hsn] using openSide r hf fs, by simpa only [hwe] using openSide r hf fw⟩
  · simpa only [hsn] using openSide r hg gs
  · exact ⟨by simpa only [hsn] using openSide r hh hs, by simpa only [hew] using openSide r hh he⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
