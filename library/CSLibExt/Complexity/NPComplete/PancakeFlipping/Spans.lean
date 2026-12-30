/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Breaks

/-!
# Efficient prefix reversals across suspended words

In a local computation a token is a translated number or a nonempty word in one of
two orientations. Inspect the two neighbors of a numeric head. A visible neighbor has a
unique position in a winning word. The only invisible neighbor allowed by the checker
is the delayed command in a protected span.

The finite search records the arms consumed and the remaining tokens at each return.
An invalid transition or insufficient fuel invalidates the entire calculation, including
branches other than the one followed by a particular sorting path.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- Cutting just before `y` breaks a bad edge and leaves a winning word. The condition
that the old head is a neighbor of `y` is separate. -/
def Via (y : ℕ) (w : List ℕ) : Prop :=
  ∃ p s : List ℕ, w = p ++ y :: s ∧ p ≠ [] ∧ near (p.reverse.headD 0) y = false ∧
    Wins (p.reverse ++ y :: s)

/-- In a word with a displayed occurrence of `y`, a successful cut at `y` must use
that occurrence. The prefix must be nonempty and end at a breakpoint. -/
theorem via_append (p : List ℕ) (y : ℕ) (s : List ℕ) :
    Via y (p ++ y :: s) ↔
      p ≠ [] ∧ near (p.reverse.headD 0) y = false ∧ Wins (p.reverse ++ y :: s) := by
  refine ⟨?_, fun h => ⟨p, s, rfl, h⟩⟩
  rintro ⟨u, v, he, hu, hb, hw⟩
  have hn := ((List.reverse_perm u).append_right (y :: v)).nodup_iff.mp hw.nodup
  have hv := (List.nodup_middle.mp hn).notMem
  have hs := hn
  rw [← he] at hs
  have ht := (List.nodup_middle.mp hs).notMem
  rcases List.append_eq_append_iff.mp he with ⟨r, _, hr⟩ | ⟨r, _, hr⟩
  · cases r with
    | nil => simp only [List.nil_append, List.cons.injEq] at hr
             rw [hr.2] at he ⊢
             rw [List.append_cancel_right he]
             exact ⟨hu, hb, hw⟩
    | cons a r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      exact (ht (by simp [hr.2])).elim
  · cases r with
    | nil => simp only [List.nil_append, List.cons.injEq] at hr
             rw [hr.2] at he hw
             rw [List.append_cancel_right he]
             exact ⟨hu, hb, hw⟩
    | cons a r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      exact (hv (by simp [hr.2])).elim

/-- For a head `b + z` with `1 < z`, winning is equivalent to a cut
as in `Via` before one of the two neighboring values. -/
theorem wins_neighbors {w : List ℕ} {b z : ℕ} (hz : 1 < z) (he : w.headD 0 = b + z) :
    Wins w ↔ Via (b + (z - 1)) w ∨ Via (b + (z + 1)) w := by
  constructor
  · intro hw
    obtain ⟨p, y, s, h, hp, hy, hb, hn⟩ := hw.next (by omega)
    simp only [near, Bool.or_eq_true, beq_iff_eq] at hy
    have hv : Via y w := ⟨p, s, h, hp, hb, hn⟩
    rcases show y = b + (z - 1) ∨ y = b + (z + 1) by omega with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · have f (y : ℕ) (hy : near (b + z) y) (hv : Via y w) : Wins w := by
      obtain ⟨p, s, rfl, hp, hb, hw⟩ := hv
      apply Wins.cut hp _ hb hw
      rw [← he] at hy
      cases p with
      | nil => contradiction
      | cons => exact hy
    rintro (h | h) <;> exact f _ (by simp [near]; omega) h

/-- The first word occurs contiguously, in either orientation, in the second. -/
def Inside (x w : List ℕ) : Prop := x <:+: w ∨ x.reverse <:+: w

/-- Reversing the containing word preserves occurrence up to reversal. -/
theorem Inside.reverse {x w : List ℕ} (h : Inside x w) : Inside x w.reverse := by
  rcases h with h | h
  · exact Or.inr h.reverse
  · exact Or.inl (by simpa using h.reverse)

/-- Two contiguous inclusions up to reversal compose by `List.IsInfix.trans`. -/
theorem Inside.trans {x v w : List ℕ} (h : Inside x v) (g : Inside v w) : Inside x w := by
  rcases g with g | g
  · exact h.imp (·.trans g) (·.trans g)
  · exact h.reverse.imp (·.trans g) (·.trans g)

/-- A base and three nonempty words. Tokens 20, 22, and 24 respectively
denote `X`, `A`, and `B`. Each next odd token denotes the reversal.
The head of `A` must exceed `base + 2` for the cut before local 1. -/
structure Spans where
  base : ℕ
  X : List ℕ
  A : List ℕ
  B : List ℕ
  xne : X ≠ []
  ane : A ≠ []
  bne : B ≠ []
  /-- The key leading A lies beyond the two possible neighbors of local 1. -/
  key : base + 2 < A.headD 0

namespace Spans

/-- Expand an individual token, translating ordinary numbers by the base. -/
def token (c : Spans) (t : ℕ) : List ℕ :=
  if t = 20 then c.X else if t = 21 then c.X.reverse else
  if t = 22 then c.A else if t = 23 then c.A.reverse else
  if t = 24 then c.B else if t = 25 then c.B.reverse else [c.base + t]

/-- Change orientation on the six span tokens. -/
def turn (t : ℕ) : ℕ :=
  if t < 20 ∨ 25 < t then t else if t % 2 = 0 then t + 1 else t - 1

/-- Expand a signed token list by concatenation. -/
def expand (c : Spans) (p : List ℕ) := p.flatMap c.token

variable (c : Spans)

/-- An ordinary token below 20 is a translated singleton. -/
theorem token_lt {t : ℕ} (ht : t < 20) : c.token t = [c.base + t] := by
  unfold token
  split_ifs <;> first | rfl | omega

private theorem token_ne (t : ℕ) : c.token t ≠ [] := by
  unfold token
  split_ifs <;> simp [c.xne, c.ane, c.bne]

private theorem token_turn (t : ℕ) : c.token (turn t) = (c.token t).reverse := by
  by_cases h : t < 20 ∨ 25 < t
  · rw [show turn t = t by simp [turn, h]]
    unfold token
    split_ifs <;> first | rfl | omega
  · rcases show t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [turn, token]

/-- Expanding a nonempty list yields a nonempty word. -/
theorem expand_ne {p : List ℕ} (h : p ≠ []) : c.expand p ≠ [] := by
  cases p with
  | nil => contradiction
  | cons t p => simp [expand, token_ne]

/-- Expansion distributes over concatenation by `List.flatMap_append`. -/
theorem expand_append (p q : List ℕ) : c.expand (p ++ q) = c.expand p ++ c.expand q :=
  List.flatMap_append

/-- Reverse the token order and toggle orientations to reverse the expanded word. -/
theorem mirror (p : List ℕ) : c.expand (p.reverse.map turn) = (c.expand p).reverse := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.reverse_cons, List.map_append, expand_append, ih]
    simp [expand, token_turn]


/-- No winning cut before the delayed command is possible in either orientation
of the context, with the fixed suffix `s` and arbitrary intervening words. -/
def Shield (s : List ℕ) : Prop :=
  ∀ u v : List ℕ,
    (¬ Via (c.base + 6) (u ++ c.X ++ v ++ s)) ∧
    (¬ Via (c.base + 6) (u ++ c.X.reverse ++ v ++ s))

private theorem shielded {s p : List ℕ} (h : c.Shield s) (hx : 20 ∈ p ∨ 21 ∈ p) :
    ¬ Via (c.base + 6) (c.expand p ++ s) := by
  rcases hx with hx | hx <;> obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hx
  · simpa [expand, token] using (h (c.expand u) (c.expand v)).1
  · simpa [expand, token] using (h (c.expand u) (c.expand v)).2

private theorem mem_number {p : List ℕ} {n : ℕ} (hn : n < 20) (hm : n ∈ p) :
    c.base + n ∈ c.expand p :=
  List.mem_flatMap.mpr ⟨n, hm, by simp [c.token_lt hn]⟩

private theorem head_token (t : ℕ) (v : List ℕ) :
    (c.token t ++ v).headD 0 = (c.token t).headD 0 := by
  have ht := c.token_ne t
  cases heq : c.token t <;> simp [heq] at ht ⊢

-- The turned predecessor is the new head. For an opaque predecessor either both
-- neighbors are displayed elsewhere or the cut is before 1 after reversed A.
private def edge (y t : ℕ) (q : List ℕ) : Option Bool :=
  if t < 20 then some (!near t y)
  else if (y = 1 ∧ t = 22) ∨ (0 < y ∧ y - 1 ∈ q ∧ y + 1 ∈ q) then some true
  else none

private theorem check_edge {y t : ℕ} {q s : List ℕ} {d : Bool} (hy : y < 19)
    (hd : edge y t q = some d) (hw : Wins (c.expand (t :: q) ++ s)) :
    near ((c.token t).headD 0) (c.base + y) = false ↔ d = true := by
  unfold edge at hd
  split at hd
  · rename_i ht
    simp only [Option.some.injEq] at hd
    rw [← hd, token_lt c ht, List.headD_cons]
    simp [near, Nat.add_assoc]
  · split at hd
    · rename_i h
      simp only [Option.some.injEq] at hd
      simp only [← hd, iff_true]
      rcases h with ⟨rfl, rfl⟩ | ⟨hp, hm, hn⟩
      · change near (c.A.headD 0) (c.base + 1) = false
        have hk := c.key
        simp only [near, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      · have hnw := hw.nodup
        have he : (c.token t ++ (c.expand q ++ s)).Nodup := by
          simpa only [expand, List.flatMap_cons, List.append_assoc] using hnw
        have hf (n : ℕ) (hlt : n < 20) (hmem : n ∈ q) :
            (c.token t).headD 0 ≠ c.base + n := by
          have ht := c.token_ne t
          apply (List.nodup_append.mp he).2.2 _ _ _ (List.mem_append_left s
            (c.mem_number hlt hmem))
          cases heq : c.token t <;> simp [heq] at ht ⊢
        have h₁ := hf (y - 1) (by omega) hm
        have h₂ := hf (y + 1) (by omega) hn
        simp only [near, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
    · contradiction

private theorem at_cut {u v s : List ℕ} {y : ℕ} (hy : y < 19) (hu : u ≠ []) :
    Via (c.base + y) (c.expand (u ++ y :: v) ++ s) ↔
      near ((c.expand (u.reverse.map turn)).headD 0) (c.base + y) = false ∧
        Wins (c.expand (u.reverse.map turn ++ y :: v) ++ s) := by
  have ht : c.expand (y :: v) = (c.base + y) :: c.expand v := by
    simp [expand, c.token_lt (show y < 20 by omega)]
  rw [expand_append, expand_append, mirror, ht, List.append_assoc, List.append_assoc,
      List.cons_append, via_append, and_iff_right (c.expand_ne hu)]


-- The outer option detects a failed check. An inner none is a blocked cut.
private def move (protectedX : Bool) (p : List ℕ) (y : ℕ) : Option (Option (List ℕ)) :=
  let j := p.idxOf y
  let u := p.take j
  let v := p.drop (j + 1)
  if y < 19 ∧ u ≠ [] ∧ p = u ++ y :: v then
    let r := u.reverse.map turn
    (edge y (r.headD 0) (r.tail ++ y :: v)).map fun d =>
      if d then some (r ++ y :: v) else none
  else if protectedX ∧ y = 6 ∧ (20 ∈ p ∨ 21 ∈ p) then some none
  else none

private theorem move_iff {s p : List ℕ} {y : ℕ} {g : Bool} {r : Option (List ℕ)}
    (hg : g = true → c.Shield s) (hr : move g p y = some r) :
    Via (c.base + y) (c.expand p ++ s) ↔ ∃ q, r = some q ∧ Wins (c.expand q ++ s) := by
  unfold move at hr
  dsimp only at hr
  split at hr
  · rename_i h
    obtain ⟨hy, hu, he⟩ := h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hr
    conv => lhs; rw [he, c.at_cut hy hu]
    generalize ht : ((p.take (p.idxOf y)).reverse.map turn) = a at hd ⊢
    have ha : a ≠ [] := by
      simpa only [← ht, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff] using hu
    cases a with
    | nil => contradiction
    | cons t q =>
      simp only [List.headD_cons, List.tail_cons, List.cons_append] at hd ⊢
      have hh : (c.expand (t :: q)).headD 0 = (c.token t).headD 0 :=
        c.head_token _ (c.expand q)
      rw [hh]
      constructor
      · rintro ⟨hb, hw⟩
        rw [(c.check_edge hy hd hw).mp hb]
        exact ⟨_, rfl, hw⟩
      · rintro ⟨w, hw, hs⟩
        cases d with
        | false => contradiction
        | true =>
          simp only [↓reduceIte, Option.some.injEq] at hw
          subst w
          exact ⟨(c.check_edge hy hd hs).mpr rfl, hs⟩
  · split at hr
    · rename_i h
      obtain ⟨hg', rfl, hm⟩ := h
      cases hr
      simp [c.shielded (hg hg') hm]
    · contradiction

private theorem inside_context {p : List ℕ} (h : 20 ∈ p ∨ 21 ∈ p) :
    Inside c.X (c.expand p) := by
  rcases h with h | h <;> obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp h
  · exact Or.inl ⟨c.expand u, c.expand v, by simp [expand, token]⟩
  · exact Or.inr ⟨c.expand u, c.expand v, by simp [expand, token]⟩

/-- For each available arm, the forward orientation acts according to `R`
across any nonempty word containing the context in either orientation.
The backward orientation cannot win across any nonempty word. Flags
`g` and `later` require protection of the suffix now and after an arm,
respectively. -/
structure Rules (s arms : List ℕ) (g later : Bool) (R : ℕ → List ℕ → Prop) : Prop where
  shield : g = true → c.Shield s
  pop : ∀ a ∈ arms, ∀ v : List ℕ, v ≠ [] → Inside c.X v →
    (Wins (c.token a ++ v ++ s) ↔ ∃ t, R a t ∧ Wins (v ++ t))
  trap : ∀ a ∈ arms, ∀ v : List ℕ, v ≠ [] → ¬ Wins ((c.token a).reverse ++ v ++ s)
  delay : later = true → ∀ a ∈ arms, ∀ t, R a t → c.Shield t

/-- A frontier records the sequence of consumed arm tokens and the residual word. -/
abbrev Front := List ℕ × List ℕ

/-- Semantics of a frontier, applying suffix changes in the recorded order and
testing the remaining word at the resulting suffix. -/
def Returns (R : ℕ → List ℕ → Prop) (s : List ℕ) : List ℕ → List ℕ → Prop
  | [], p => Wins (c.expand p ++ s)
  | a :: l, p => ∃ t, R a t ∧ Returns R t l p

private def follow (k : List ℕ → Option (List Front)) : Option (Option (List ℕ)) →
    Option (List Front)
  | none => none
  | some none => some []
  | some (some q) => k q

private def merge (l r : Option (List Front)) : Option (List Front) :=
  l.bind fun u => r.map fun v => u ++ v

/-- Enumerate both neighbor cuts until returning at token 20. Consume at most one
forward arm, reject a reversed arm, and fail the check on any unhandled case. -/
private def walk (later : Bool) : ℕ → List ℕ → Bool → List ℕ → Option (List Front)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | d + 1, arms, g, z :: r =>
    let p := z :: r
    if z = 20 then some [([], p)]
    else if z ∈ arms ∧ (20 ∈ r ∨ 21 ∈ r) then
      (walk later d [] later r).map fun l => l.map fun f => (z :: f.1, f.2)
    else if turn z ∈ arms ∧ r ≠ [] then some []
    else if 1 < z ∧ z < 18 then
      let k := walk later d arms g
      merge (follow k (move g p (z - 1))) (follow k (move g p (z + 1)))
    else none


private theorem follow_iff {s p : List ℕ} {y : ℕ} {g : Bool} {l : List Front}
    {R : ℕ → List ℕ → Prop} {k : List ℕ → Option (List Front)}
    (hg : g = true → c.Shield s)
    (ih : ∀ q m, k q = some m →
      (Wins (c.expand q ++ s) ↔ ∃ f ∈ m, c.Returns R s f.1 f.2))
    (hl : follow k (move g p y) = some l) :
    Via (c.base + y) (c.expand p ++ s) ↔ ∃ f ∈ l, c.Returns R s f.1 f.2 := by
  cases he : move g p y with
  | none => simp [he, follow] at hl
  | some r =>
    rw [c.move_iff hg he]
    rw [he] at hl
    cases r with
    | none =>
      simp only [follow, Option.some.injEq] at hl
      simp [← hl]
    | some q =>
      simpa using ih q l hl

private theorem walk_iff {s arms p : List ℕ} {g later : Bool} {R : ℕ → List ℕ → Prop}
    {d : ℕ} {l : List Front} (rules : c.Rules s arms g later R)
    (hl : walk later d arms g p = some l) :
    Wins (c.expand p ++ s) ↔ ∃ f ∈ l, c.Returns R s f.1 f.2 := by
  induction d generalizing p arms s g l with
  | zero => simp [walk] at hl
  | succ d ih =>
    cases p with
    | nil => simp [walk] at hl
    | cons z p =>
      rw [walk] at hl
      by_cases hz : z = 20
      · rw [ite_eq_left hz] at hl
        cases hl
        simp [Returns]
      rw [ite_eq_right hz] at hl
      by_cases h : z ∈ arms ∧ (20 ∈ p ∨ 21 ∈ p)
      · rw [ite_eq_left h] at hl
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
        change Wins (c.token z ++ c.expand p ++ s) ↔ _
        have hp : p ≠ [] := by rintro rfl; simp at h
        rw [rules.pop z h.1 _ (c.expand_ne hp) (c.inside_context h.2)]
        constructor
        · rintro ⟨t, ht, hw⟩
          have rt : c.Rules t [] later later R :=
            ⟨fun h' => rules.delay h' z h.1 t ht, by simp, by simp, by simp⟩
          obtain ⟨f, hf, hr⟩ := (ih rt hm).mp hw
          exact ⟨_, List.mem_map_of_mem hf, by rw [Returns]; exact ⟨t, ht, hr⟩⟩
        · rintro ⟨f, hf, hr⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
          simp only [Returns] at hr
          obtain ⟨t, ht, hw⟩ := hr
          have rt : c.Rules t [] later later R :=
            ⟨fun h' => rules.delay h' z h.1 t ht, by simp, by simp, by simp⟩
          exact ⟨t, ht, (ih rt hm).mpr ⟨e, he, hw⟩⟩
      rw [ite_eq_right h] at hl
      by_cases h : turn z ∈ arms ∧ p ≠ []
      · rw [ite_eq_left h] at hl
        cases hl
        have hf := rules.trap (turn z) h.1 _ (c.expand_ne h.2)
        rw [token_turn, List.reverse_reverse] at hf
        change Wins (c.token z ++ c.expand p ++ s) ↔ _
        simp [hf, -List.append_assoc]
      rw [ite_eq_right h] at hl
      by_cases h : 1 < z ∧ z < 18
      · rw [ite_eq_left h] at hl
        have hz : (c.expand (z :: p) ++ s).headD 0 = c.base + z := by
          simp [expand, token_lt c (show z < 20 by omega)]
        obtain ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.mp hl
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hr
        rw [wins_neighbors h.1 hz, c.follow_iff rules.shield (fun _ _ => ih rules) hu,
          c.follow_iff rules.shield (fun _ _ => ih rules) hv]
        simp only [List.mem_append, or_and_right, exists_or]
      · rw [ite_eq_right h] at hl
        contradiction


/-- Initial nine-place body with the two suspended arms. -/
def fork : List ℕ := [1, 22, 3, 24, 5, 2, 7, 4, 9]

/-- Residual body with B still pending. -/
def afterA : List ℕ := [1, 2, 3, 24, 5, 4, 7, 8, 9]

/-- Residual body with A still pending. -/
def afterB : List ℕ := [1, 22, 3, 4, 5, 2, 7, 8, 9]

set_option maxRecDepth 8000 in
private theorem entry_table :
    walk true 9 [22, 24] false (8 :: 20 :: fork) =
      some [([24], 20 :: afterB), ([22], 20 :: afterA)] := by decide +kernel

set_option maxRecDepth 8000 in
private theorem afterA_table :
    walk false 7 [24] false (6 :: 20 :: afterA) =
      some [([24], 20 :: List.range' 1 9)] := by decide +kernel

set_option maxRecDepth 8000 in
private theorem afterB_table :
    walk false 7 [22] false (6 :: 20 :: afterB) =
      some [([22], 20 :: List.range' 1 9)] := by decide +kernel

/-- Under the arm rules with protection after either arm, the initial switch wins
exactly when executing A and returning to `afterA`, or executing B and returning to
`afterB`, gives a winning continuation with the intervening context restored. -/
theorem choose {s : List ℕ} {R : ℕ → List ℕ → Prop} (h : c.Rules s [22, 24] false true R) :
    Wins (c.expand (8 :: 20 :: fork) ++ s) ↔
      (∃ t, R 22 t ∧ Wins (c.expand (20 :: afterA) ++ t)) ∨
      (∃ t, R 24 t ∧ Wins (c.expand (20 :: afterB) ++ t)) := by
  rw [c.walk_iff h entry_table, or_comm]
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
    exists_eq_left, Returns]

/-- With B's arm rules, the delayed call after A wins exactly when B executes
and returns to a winning continuation with the nine local numbers in order. -/
theorem finishA {s : List ℕ} {R : ℕ → List ℕ → Prop} (h : c.Rules s [24] false false R) :
    Wins (c.expand (6 :: 20 :: afterA) ++ s) ↔
      ∃ t, R 24 t ∧ Wins (c.expand (20 :: List.range' 1 9) ++ t) := by
  rw [c.walk_iff h afterA_table]
  simp only [List.mem_singleton, exists_eq_left, Returns]

/-- With A's arm rules, the delayed call after B wins exactly when A executes
and returns to a winning continuation with the nine local numbers in order. -/
theorem finishB {s : List ℕ} {R : ℕ → List ℕ → Prop} (h : c.Rules s [22] false false R) :
    Wins (c.expand (6 :: 20 :: afterB) ++ s) ↔
      ∃ t, R 22 t ∧ Wins (c.expand (20 :: List.range' 1 9) ++ t) := by
  rw [c.walk_iff h afterB_table]
  simp only [List.mem_singleton, exists_eq_left, Returns]


/-- Closed twelve-place receiver body, missing the key and the test. -/
def closed : List ℕ := [1, 2, 9, 8, 5, 6, 4, 3, 11, 12]

/-- Receiver body after inserting the key. -/
def opened : List ℕ := [1, 2, 3, 4, 6, 5, 8, 9, 10, 11, 12]

private theorem no_arms (s : List ℕ) : c.Rules s [] false false (fun _ _ => False) :=
  ⟨by simp, by simp, by simp, by simp⟩

set_option maxRecDepth 8000 in
private theorem key_table :
    walk false 6 [] false (10 :: 20 :: closed) = some [([], 20 :: opened)] := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem test_table :
    walk false 6 [] false (7 :: 20 :: opened) = some [([], 20 :: List.range' 1 12)] := by
  decide +kernel

/-- With a closed receiver, key 10 returns to the intervening word and opened
receiver, preserving the winning predicate for every suffix. -/
theorem enter_key (s : List ℕ) :
    Wins (c.expand (10 :: 20 :: closed) ++ s) ↔ Wins (c.expand (20 :: opened) ++ s) := by
  rw [c.walk_iff (c.no_arms s) key_table]
  simp only [List.mem_singleton, exists_eq_left, Returns]

/-- Test 7 cannot win against a closed receiver, for any suffix. -/
theorem test_closed (s : List ℕ) : ¬ Wins (c.expand (7 :: 20 :: closed) ++ s) := by
  have ht : walk false 6 [] false (7 :: 20 :: closed) = some [] := by decide +kernel
  rw [c.walk_iff (c.no_arms s) ht]
  simp

/-- With an opened receiver, test 7 returns to the intervening word and sorted
receiver, preserving the winning predicate for every suffix. -/
theorem enter_test (s : List ℕ) :
    Wins (c.expand (7 :: 20 :: opened) ++ s) ↔
      Wins (c.expand (20 :: List.range' 1 12) ++ s) := by
  rw [c.walk_iff (c.no_arms s) test_table]
  simp only [List.mem_singleton, exists_eq_left, Returns]

end Spans

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
