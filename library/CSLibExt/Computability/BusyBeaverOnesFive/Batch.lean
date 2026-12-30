/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import Mathlib.Tactic

/-!
# Batches of partial machines

A batch holds partial machines that wait at an undefined instruction. Expanding a batch defines
this instruction in all ways that are needed up to renaming of unused states.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-! ### Bit patterns -/

/-- The number with the lowest `n` bits set. -/
def full (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem testBit_full (n i : ℕ) : (full n).testBit i = decide (i < n) := by
  have : full n = 2 ^ n - 1 := by
    change 1 <<< n - 1 = _
    rw [Nat.one_shiftLeft]
  rw [this, Nat.testBit_two_pow_sub_one]

theorem testBit_land (x y i : ℕ) : (Nat.land x y).testBit i = and (x.testBit i) (y.testBit i) :=
  Nat.testBit_and x y i

theorem testBit_lor (x y i : ℕ) : (Nat.lor x y).testBit i = or (x.testBit i) (y.testBit i) :=
  Nat.testBit_or x y i

theorem testBit_xor' (x y i : ℕ) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) :=
  Nat.testBit_xor x y i

theorem testBit_shl (x k i : ℕ) :
    (Nat.shiftLeft x k).testBit i = and (decide (k ≤ i)) (x.testBit (i - k)) :=
  Nat.testBit_shiftLeft x

theorem testBit_shr (x k i : ℕ) : (Nat.shiftRight x k).testBit i = x.testBit (k + i) :=
  Nat.testBit_shiftRight x

/-- `x` consists of `m` copies of the lowest `n` bits of `x₀`. -/
def IsRep (n x₀ m x : ℕ) : Prop :=
  ∀ j, x.testBit j = and (decide (j < m * n)) (x₀.testBit (j % n))

theorem IsRep.append {n x₀ m m' x y : ℕ} (hx : IsRep n x₀ m x) (hy : IsRep n x₀ m' y) :
    IsRep n x₀ (m + m') (Nat.lor x (Nat.shiftLeft y (m * n))) := by
  intro j
  rw [testBit_lor, testBit_shl, hx, hy, Nat.add_mul]
  by_cases h : j < m * n
  · simp [h, Nat.not_le.mpr h, show j < m * n + m' * n by omega]
  · have h1 : m * n ≤ j := by omega
    have h2 : (j - m * n) % n = j % n := by
      conv_rhs => rw [← Nat.sub_add_cancel h1, Nat.add_mul_mod_self_right]
    have h3 : j - m * n < m' * n ↔ j < m * n + m' * n := by omega
    simp [h, h1, h2, h3]

/-- Twenty copies of the lowest `n` bits. -/
noncomputable def rep (n x : ℕ) : ℕ :=
  (fun x₁ => (fun x₂ => (fun x₄ => (fun x₅ => (fun x₁₀ =>
    Nat.lor x₁₀ (Nat.shiftLeft x₁₀ (Nat.mul 10 n)))
    (Nat.lor x₅ (Nat.shiftLeft x₅ (Nat.mul 5 n))))
    (Nat.lor x₄ (Nat.shiftLeft x₁ (Nat.mul 4 n))))
    (Nat.lor x₂ (Nat.shiftLeft x₂ (Nat.mul 2 n))))
    (Nat.lor x₁ (Nat.shiftLeft x₁ (Nat.mul 1 n))))
    (Nat.land x (full n))

theorem isRep_rep (n x : ℕ) : IsRep n x 20 (rep n x) := by
  have h1 : IsRep n x 1 (Nat.land x (full n)) := by
    intro j
    rw [testBit_land, testBit_full, Nat.one_mul]
    by_cases h : j < n
    · simp [h, Nat.mod_eq_of_lt h]
    · simp [h]
  have h2 := h1.append h1
  have h4 := h2.append h2
  have h5 := h4.append h1
  have h10 := h5.append h5
  exact h10.append h10

theorem testBit_rep {n i c : ℕ} (x : ℕ) (hi : i < n) (hc : c < 20) :
    (rep n x).testBit (c * n + i) = x.testBit i := by
  rw [isRep_rep n x, Nat.mul_comm c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have : n * c + i < 20 * n := by nlinarith
  simp [this]

/-- The union of the blocks of `n` bits with numbers in `cs`. -/
noncomputable def pat (n : ℕ) (cs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun c _ ih => Nat.lor (Nat.shiftLeft (full n) (Nat.mul c n)) ih) cs

theorem testBit_pat {n i : ℕ} (c : ℕ) (cs : List ℕ) (hi : i < n) :
    (pat n cs).testBit (c * n + i) = decide (c ∈ cs) := by
  induction cs with
  | nil => simp [pat]
  | cons d cs ih =>
    change (Nat.lor (Nat.shiftLeft (full n) (d * n)) (pat n cs)).testBit _ = _
    rw [testBit_lor, testBit_shl, testBit_full, ih]
    have : (and (decide (d * n ≤ c * n + i)) (decide (c * n + i - d * n < n))) =
        decide (c = d) := by
      rcases lt_trichotomy c d with h | rfl | h
      · have : c * n + n ≤ d * n := by nlinarith
        simp [h.ne]
        omega
      · simp [hi]
      · have : d * n + n ≤ c * n := by nlinarith
        simp [h.ne']
        omega
    rw [this]
    by_cases h : c = d <;> simp [h]

/-! ### Batches -/

/-- A batch of `n` lanes: tables, the unused states `C`, `D`, `E` that are already in use, and
configurations. -/
structure Batch where
  n : ℕ
  t : Tab ℕ
  u2 : ℕ
  u3 : ℕ
  u4 : ℕ
  s : Cfg ℕ

/-- The states in use. The first two states are always in use. -/
def Used (u2 u3 u4 : Bool) : Fin 5 → Prop
  | 0 => True
  | 1 => True
  | 2 => u2 = true
  | 3 => u3 = true
  | 4 => u4 = true

/-- A lane only mentions states in use, and states come into use in order. -/
structure WellFormed (T : Tab Bool) (u2 u3 u4 : Bool) (s : Cfg Bool) : Prop where
  three : u3 = true → u2 = true
  four : u4 = true → u3 = true
  source : ∀ q a, T.code q a ≠ (false, false, false) → Used u2 u3 u4 q
  target : ∀ q a q', T.code q a = bitsOf q' → Used u2 u3 u4 q'
  current : ∀ q, (s.s0, s.s1, s.s2) = bitsOf q → Used u2 u3 u4 q

/-- All machines that follow the table and reach the configuration within `τ` steps are good. -/
def Settled (T : Tab Bool) (u2 u3 u4 : Bool) (s : Cfg Bool) (τ : ℕ) : Prop :=
  WellFormed T u2 u3 u4 s → ∀ M t q, t ≤ τ → TabFits T M → CfgFits s (run M t) q → Good M

/-- Every lane of the batch is settled. -/
def Batch.Settled (b : Batch) (τ : ℕ) : Prop :=
  ∀ i < b.n, busyBeaverOnes_five_wanted.Settled (b.t.lane i) (b.u2.testBit i) (b.u3.testBit i)
    (b.u4.testBit i) (b.s.lane i) τ

/-! ### Defining one more instruction -/

/-- `T'` is `T` with the instruction for `q` and `a` defined. -/
structure IsPut (T T' : Tab Bool) (q : Fin 5) (a w d : Bool) (q' : Fin 5) : Prop where
  code : ∀ q₁ a₁, T'.code q₁ a₁ = if q₁ = q ∧ a₁ = a then bitsOf q' else T.code q₁ a₁
  w : ∀ q₁ a₁, T'.w.at q₁ a₁ = if q₁ = q ∧ a₁ = a then w else T.w.at q₁ a₁
  d : ∀ q₁ a₁, T'.d.at q₁ a₁ = if q₁ = q ∧ a₁ = a then d else T.d.at q₁ a₁

/-- The next states that have to be considered: those in use and the first unused one. -/
def Allowed (u2 u3 : Bool) : Fin 5 → Prop
  | 0 => True
  | 1 => True
  | 2 => True
  | 3 => u2 = true
  | 4 => u3 = true

theorem bitsOf_ne (q : Fin 5) : bitsOf q ≠ (false, false, false) := by decide +revert

theorem IsPut.tabFits {T T' : Tab Bool} {q q' : Fin 5} {a w d : Bool} {M : Machine 5}
    (h : IsPut T T' q a w d q') (hT : TabFits T M) (hM : M q (sym a) = (sym w, dir d, some q')) :
    TabFits T' M := by
  intro q₁ a₁
  rw [h.code, h.w, h.d]
  by_cases hq : q₁ = q ∧ a₁ = a
  · obtain ⟨rfl, rfl⟩ := hq
    exact .inr ⟨q', by simp, by simpa using hM⟩
  · simpa only [ite_eq_right hq] using hT q₁ a₁

theorem IsPut.wellFormed {T T' : Tab Bool} {q q' : Fin 5} {a w d u2 u3 u4 : Bool} {s : Cfg Bool}
    (h : IsPut T T' q a w d q') (hW : WellFormed T u2 u3 u4 s) (hq : Used u2 u3 u4 q)
    (hq' : Allowed u2 u3 q') :
    WellFormed T' (or u2 (decide (q' = 2))) (or u3 (decide (q' = 3)))
      (or u4 (decide (q' = 4))) s := by
  have mono : ∀ r, Used u2 u3 u4 r →
      Used (or u2 (decide (q' = 2))) (or u3 (decide (q' = 3))) (or u4 (decide (q' = 4))) r := by
    intro r hr
    fin_cases r <;> simp_all [Used]
  have new : Used (or u2 (decide (q' = 2))) (or u3 (decide (q' = 3)))
      (or u4 (decide (q' = 4))) q' := by
    fin_cases q' <;> simp [Used]
  refine ⟨?_, ?_, fun q₁ a₁ hne => ?_, fun q₁ a₁ q₂ he => ?_, fun r hr => mono r (hW.current r hr)⟩
  · intro h3
    rcases Bool.or_eq_true_iff.mp h3 with h3 | h3
    · simp [hW.three h3]
    · have : q' = 3 := of_decide_eq_true h3
      subst this
      have : u2 = true := hq'
      simp [this]
  · intro h4
    rcases Bool.or_eq_true_iff.mp h4 with h4 | h4
    · simp [hW.four h4]
    · have : q' = 4 := of_decide_eq_true h4
      subst this
      have : u3 = true := hq'
      simp [this]
  · by_cases hk : q₁ = q ∧ a₁ = a
    · exact hk.1 ▸ mono q hq
    · rw [h.code, ite_eq_right hk] at hne
      exact mono _ (hW.source q₁ a₁ hne)
  · by_cases hk : q₁ = q ∧ a₁ = a
    · rw [h.code, ite_eq_left hk] at he
      exact bitsOf_injective he ▸ new
    · rw [h.code, ite_eq_right hk] at he
      exact mono _ (hW.target q₁ a₁ q₂ he)

theorem exists_sym (x : Fin 2) : ∃ b, x = sym b := by
  have : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases this x with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem exists_dir (x : Move) : ∃ b, x = dir b := by
  cases x
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem settled_of_children {T : Tab Bool} {u2 u3 u4 : Bool} {s : Cfg Bool} {τ : ℕ}
    (hτ : τ < 4098)
    (H : ∀ q w d q', (s.s0, s.s1, s.s2) = bitsOf q → Allowed u2 u3 q' →
      ∃ T', IsPut T T' q s.c w d q' ∧ Settled T' (or u2 (decide (q' = 2)))
        (or u3 (decide (q' = 3))) (or u4 (decide (q' = 4))) s τ) :
    Settled T u2 u3 u4 s τ := by
  intro hW M t q ht hT hs
  have hused := hW.current q hs.bits
  obtain ⟨w, d, next, hM⟩ : ∃ w d next, M q (sym s.c) = (w, d, next) := ⟨_, _, _, rfl⟩
  obtain ⟨w, rfl⟩ := exists_sym w
  obtain ⟨d, rfl⟩ := exists_dir d
  cases next with
  | none =>
    apply good_of_haltsWithin (t := t + 1) _ (by omega)
    rw [HaltsWithin, run_succ, step_state_of_some M hs.state, hs.scan, hM]
  | some q' =>
    have direct : ∀ N : Machine 5, ∀ r, TabFits T N → CfgFits s (run N t) q →
        N q (sym s.c) = (sym w, dir d, some r) → Allowed u2 u3 r → Good N := by
      intro N r hN hsN hNq hr
      obtain ⟨T', hT', hset⟩ := H q w d r hs.bits hr
      exact hset (hT'.wellFormed hW hused hr) N t q ht (hT'.tabFits hN hNq) hsN
    by_cases hq' : Allowed u2 u3 q'
    · exact direct M q' hT hs hM hq'
    · obtain ⟨r, hr, hr0, hur, huq'⟩ : ∃ r, Allowed u2 u3 r ∧ r ≠ 0 ∧ ¬ Used u2 u3 u4 r ∧
          ¬ Used u2 u3 u4 q' := by
        have h3 := hW.three
        have h4 := hW.four
        fin_cases q'
        · exact absurd trivial hq'
        · exact absurd trivial hq'
        · exact absurd trivial hq'
        · have h2 : u2 = false := Bool.eq_false_of_not_eq_true hq'
          subst h2
          have h3' : u3 = false := by cases u3 <;> simp_all
          subst h3'
          exact ⟨2, trivial, by decide, by simp [Used], by simp [Used]⟩
        · have h3' : u3 = false := Bool.eq_false_of_not_eq_true hq'
          subst h3'
          have h4' : u4 = false := by cases u4 <;> simp_all
          subst h4'
          cases u2
          · exact ⟨2, trivial, by decide, by simp [Used], by simp [Used]⟩
          · exact ⟨3, rfl, by decide, by simp [Used], by simp [Used]⟩
      have hq0 : q' ≠ 0 := by
        rintro rfl
        exact huq' trivial
      let e := Equiv.swap q' r
      have fix : ∀ x, Used u2 u3 u4 x → e x = x := by
        intro x hx
        apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl
          exact huq' hx
        · rintro rfl
          exact hur hx
      have fix' : ∀ x, Used u2 u3 u4 x → e.symm x = x := fun x hx => by
        rw [Equiv.symm_apply_eq, fix x hx]
      have he : e 0 = 0 := fix 0 trivial
      apply good_of_rename e he
      apply direct (rename e M) r _ _ _ hr
      · intro q₁ a₁
        rcases hT q₁ a₁ with h | ⟨q₂, h, hMq⟩
        · exact .inl h
        · refine .inr ⟨q₂, h, ?_⟩
          have hu₁ : Used u2 u3 u4 q₁ := hW.source q₁ a₁ (h ▸ bitsOf_ne q₂)
          simp only [rename, fix' q₁ hu₁, hMq, Option.map_some, fix q₂ (hW.target _ _ _ h)]
      · rw [run_rename e he]
        refine ⟨?_, hs.bits, hs.scan, hs.left, hs.right⟩
        simp only [renameConfig, hs.state, Option.map_some, fix q hused]
      · simp only [rename, fix' q hused, hM, Option.map_some, e, Equiv.swap_apply_left]

/-! ### Expanding a batch -/

section Ten

variable {α β γ : Type}

/-- Combine two families of columns. -/
def Ten.zip (f : α → β → γ) (s : Ten α) (t : Ten β) : Ten γ :=
  ⟨f s.a0 t.a0, f s.a1 t.a1, f s.b0 t.b0, f s.b1 t.b1, f s.c0 t.c0, f s.c1 t.c1, f s.d0 t.d0,
    f s.d1 t.d1, f s.e0 t.e0, f s.e1 t.e1⟩

theorem Ten.at_zip (f : α → β → γ) (s : Ten α) (t : Ten β) (q : Fin 5) (a : Bool) :
    (s.zip f t).at q a = f (s.at q a) (t.at q a) := by
  fin_cases q <;> cases a <;> rfl

theorem Ten.at_map (f : α → β) (t : Ten α) (q : Fin 5) (a : Bool) :
    (t.map f).at q a = f (t.at q a) := by
  fin_cases q <;> cases a <;> rfl

/-- The column of each instruction marks the lanes that are about to use it. -/
noncomputable def onehot (A X : α → α → α) (s0 s1 s2 c : α) : Ten α :=
  (fun e cc => (fun d b a => (fun a1 b1 c1 d1 e1 =>
      ⟨X a a1, a1, X b b1, b1, X cc c1, c1, X d d1, d1, X e e1, e1⟩)
        (A a c) (A b c) (A cc c) (A d c) (A e c))
      (X s2 e) (X s1 cc) (X (X s0 cc) e))
    (A s2 s0) (A s1 s0)

end Ten

theorem onehot_at {s0 s1 s2 c : Bool} {q : Fin 5} (h : (s0, s1, s2) = bitsOf q) (q₁ : Fin 5)
    (a₁ : Bool) : (onehot and xor s0 s1 s2 c).at q₁ a₁ = decide (q₁ = q ∧ a₁ = c) := by
  simp only [bitsOf] at h
  fin_cases q <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> cases c <;> fin_cases q₁ <;> cases a₁ <;> rfl

theorem onehot_map {i : ℕ} (s0 s1 s2 c : ℕ) :
    (onehot Nat.land Nat.xor s0 s1 s2 c).map (fun n => n.testBit i) =
      onehot and xor (s0.testBit i) (s1.testBit i) (s2.testBit i) (c.testBit i) := by
  simp only [onehot, Ten.map, testBit_land, testBit_xor']

/-- Twenty copies of the lanes; the selected instructions are set to `p`. -/
noncomputable def fill (n : ℕ) (sel : Ten ℕ) (p : ℕ) (t : Ten ℕ) : Ten ℕ :=
  sel.zip (fun m x => (fun y => Nat.xor y (Nat.land m (Nat.xor y p))) (rep n x)) t

theorem fill_at {n i c : ℕ} (hi : i < n) (hc : c < 20) (sel : Ten ℕ) (p : ℕ) (t : Ten ℕ)
    {q : Fin 5} {a : Bool}
    (hsel : ∀ q₁ a₁, (sel.at q₁ a₁).testBit (c * n + i) = decide (q₁ = q ∧ a₁ = a))
    (q₁ : Fin 5) (a₁ : Bool) :
    ((fill n sel p t).at q₁ a₁).testBit (c * n + i) =
      if q₁ = q ∧ a₁ = a then p.testBit (c * n + i) else (t.at q₁ a₁).testBit i := by
  rw [fill, Ten.at_zip]
  simp only [testBit_xor', testBit_land, hsel, testBit_rep _ hi hc]
  by_cases h : q₁ = q ∧ a₁ = a <;> simp [h]

/-- Define the current instruction in twenty ways: the copy with number `4 q + 2 d + w` writes
`w`, moves right if `d = 1`, and enters state `q`. -/
noncomputable def Batch.expand (b : Batch) : Batch :=
  (fun sel =>
    { n := Nat.mul 20 b.n
      t := ⟨fill b.n sel (pat b.n [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]) b.t.w,
        fill b.n sel (pat b.n [2, 3, 6, 7, 10, 11, 14, 15, 18, 19]) b.t.d,
        fill b.n sel (pat b.n [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19]) b.t.n0,
        fill b.n sel (pat b.n [4, 5, 6, 7, 8, 9, 10, 11]) b.t.n1,
        fill b.n sel (pat b.n [12, 13, 14, 15, 16, 17, 18, 19]) b.t.n2⟩
      u2 := Nat.lor (rep b.n b.u2) (pat b.n [8, 9, 10, 11])
      u3 := Nat.lor (rep b.n b.u3) (pat b.n [12, 13, 14, 15])
      u4 := Nat.lor (rep b.n b.u4) (pat b.n [16, 17, 18, 19])
      s := b.s.map (rep b.n) })
    ((onehot Nat.land Nat.xor b.s.s0 b.s.s1 b.s.s2 b.s.c).map (rep b.n))

/-- The copies that have to be considered. -/
noncomputable def Batch.alive (b : Batch) : ℕ :=
  Nat.lor (pat b.n [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])
    (Nat.lor (Nat.land (pat b.n [12, 13, 14, 15]) (rep b.n b.u2))
      (Nat.land (pat b.n [16, 17, 18, 19]) (rep b.n b.u3)))

/-- The claim for one lane. -/
def Batch.LaneSettled (b : Batch) (τ i : ℕ) : Prop :=
  busyBeaverOnes_five_wanted.Settled (b.t.lane i) (b.u2.testBit i) (b.u3.testBit i)
    (b.u4.testBit i) (b.s.lane i) τ

/-- The number of a copy. -/
def childCode (w d : Bool) (q : Fin 5) : ℕ := 4 * q.val + 2 * d.toNat + w.toNat

theorem childCode_lt (w d : Bool) (q : Fin 5) : childCode w d q < 20 := by decide +revert

theorem childCode_code : ∀ (w d : Bool) (q : Fin 5),
    (decide (childCode w d q ∈ [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19]),
      decide (childCode w d q ∈ [4, 5, 6, 7, 8, 9, 10, 11]),
      decide (childCode w d q ∈ [12, 13, 14, 15, 16, 17, 18, 19])) = bitsOf q := by decide

theorem childCode_w : ∀ (w d : Bool) (q : Fin 5),
    decide (childCode w d q ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]) = w := by decide

theorem childCode_d : ∀ (w d : Bool) (q : Fin 5),
    decide (childCode w d q ∈ [2, 3, 6, 7, 10, 11, 14, 15, 18, 19]) = d := by decide

theorem childCode_used : ∀ (w d : Bool) (q : Fin 5),
    decide (childCode w d q ∈ [8, 9, 10, 11]) = decide (q = 2) ∧
    decide (childCode w d q ∈ [12, 13, 14, 15]) = decide (q = 3) ∧
    decide (childCode w d q ∈ [16, 17, 18, 19]) = decide (q = 4) := by decide

theorem childCode_low : ∀ (w d : Bool) (q : Fin 5), q = 0 ∨ q = 1 ∨ q = 2 →
    childCode w d q ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide

theorem Batch.isPut_expand (b : Batch) {i : ℕ} (hi : i < b.n) (q : Fin 5) (w d : Bool)
    (q' : Fin 5) (hq : ((b.s.lane i).s0, (b.s.lane i).s1, (b.s.lane i).s2) = bitsOf q) :
    IsPut (b.t.lane i) (b.expand.t.lane (childCode w d q' * b.n + i)) q (b.s.lane i).c w d q' := by
  have hc := childCode_lt w d q'
  have hsel : ∀ q₁ a₁, (((onehot Nat.land Nat.xor b.s.s0 b.s.s1 b.s.s2 b.s.c).map (rep b.n)).at
      q₁ a₁).testBit (childCode w d q' * b.n + i) = decide (q₁ = q ∧ a₁ = (b.s.lane i).c) := by
    intro q₁ a₁
    rw [Ten.at_map, testBit_rep _ hi hc, ← onehot_at hq]
    have := congrArg (fun t => t.at q₁ a₁) (onehot_map (i := i) b.s.s0 b.s.s1 b.s.s2 b.s.c)
    simp only [Ten.at_map] at this
    exact this
  have key : ∀ (f : Tab ℕ → Ten ℕ) (g : Tab Bool → Ten Bool) (cs : List ℕ),
      (∀ (t : Tab ℕ) j, g (t.lane j) = (f t).map fun n => n.testBit j) →
      f b.expand.t = fill b.n ((onehot Nat.land Nat.xor b.s.s0 b.s.s1 b.s.s2 b.s.c).map (rep b.n))
        (pat b.n cs) (f b.t) → ∀ q₁ a₁,
      (g (b.expand.t.lane (childCode w d q' * b.n + i))).at q₁ a₁ =
        if q₁ = q ∧ a₁ = (b.s.lane i).c then decide (childCode w d q' ∈ cs) else
          (g (b.t.lane i)).at q₁ a₁ := by
    intro f g cs hg hf q₁ a₁
    rw [hg, hg, Ten.at_map, Ten.at_map, hf, fill_at hi hc _ _ _ hsel, testBit_pat _ _ hi]
  have hw := key Tab.w Tab.w _ (fun _ _ => rfl) rfl
  have hd := key Tab.d Tab.d _ (fun _ _ => rfl) rfl
  have h0 := key Tab.n0 Tab.n0 _ (fun _ _ => rfl) rfl
  have h1 := key Tab.n1 Tab.n1 _ (fun _ _ => rfl) rfl
  have h2 := key Tab.n2 Tab.n2 _ (fun _ _ => rfl) rfl
  refine ⟨fun q₁ a₁ => ?_, fun q₁ a₁ => ?_, fun q₁ a₁ => ?_⟩
  · rw [Tab.code, h0, h1, h2]
    split
    · exact childCode_code w d q'
    · rfl
  · rw [hw, childCode_w]
  · rw [hd, childCode_d]

theorem Batch.lane_expand (b : Batch) {i c : ℕ} (hi : i < b.n) (hc : c < 20) :
    b.expand.s.lane (c * b.n + i) = b.s.lane i := by
  have : ∀ xs : List ℕ, (xs.map (rep b.n)).map (fun n => n.testBit (c * b.n + i)) =
      xs.map fun n => n.testBit i := by
    intro xs
    rw [List.map_map]
    exact List.map_congr_left fun x _ => testBit_rep x hi hc
  change Cfg.map _ (Cfg.map (rep b.n) b.s) = Cfg.map _ b.s
  simp only [Cfg.map, this, testBit_rep _ hi hc]

theorem Batch.laneSettled_of_expand {b : Batch} {τ : ℕ} (hτ : τ < 4098) {i : ℕ} (hi : i < b.n)
    (H : ∀ j < b.expand.n, b.alive.testBit j = true → b.expand.LaneSettled τ j) :
    b.LaneSettled τ i := by
  apply settled_of_children hτ
  intro q w d q' hq hall
  refine ⟨_, b.isPut_expand hi q w d q' hq, ?_⟩
  have hc := childCode_lt w d q'
  obtain ⟨h2, h3, h4⟩ := childCode_used w d q'
  have := H (childCode w d q' * b.n + i) (by
    change _ < 20 * b.n
    nlinarith) (by
    rw [alive, testBit_lor, testBit_lor, testBit_land, testBit_land, testBit_pat _ _ hi,
      testBit_pat _ _ hi, testBit_pat _ _ hi, testBit_rep _ hi hc, testBit_rep _ hi hc, h3, h4]
    have : ∀ q : Fin 5, (q = 0 ∨ q = 1 ∨ q = 2) ∨ q = 3 ∨ q = 4 := by decide
    rcases this q' with h | rfl | rfl
    · rw [decide_eq_true (childCode_low w d q' h), Bool.true_or]
    · have : b.u2.testBit i = true := hall
      simp [this]
    · have : b.u3.testBit i = true := hall
      simp [this])
  unfold LaneSettled at this
  rw [b.lane_expand hi hc] at this
  have hu2 : b.expand.u2.testBit (childCode w d q' * b.n + i) =
      or (b.u2.testBit i) (decide (q' = 2)) := by
    change (Nat.lor (rep b.n b.u2) (pat b.n [8, 9, 10, 11])).testBit _ = _
    rw [testBit_lor, testBit_rep _ hi hc, testBit_pat _ _ hi, h2]
  have hu3 : b.expand.u3.testBit (childCode w d q' * b.n + i) =
      or (b.u3.testBit i) (decide (q' = 3)) := by
    change (Nat.lor (rep b.n b.u3) (pat b.n [12, 13, 14, 15])).testBit _ = _
    rw [testBit_lor, testBit_rep _ hi hc, testBit_pat _ _ hi, h3]
  have hu4 : b.expand.u4.testBit (childCode w d q' * b.n + i) =
      or (b.u4.testBit i) (decide (q' = 4)) := by
    change (Nat.lor (rep b.n b.u4) (pat b.n [16, 17, 18, 19])).testBit _ = _
    rw [testBit_lor, testBit_rep _ hi hc, testBit_pat _ _ hi, h4]
  rw [hu2, hu3, hu4] at this
  exact this

/-! ### Compressing a batch -/

/-- A way to move lanes down: each stage `(k, stay, move)` moves the lanes in `move` down by `k`
places and keeps the lanes in `stay`. -/
abbrev Plan := List (ℕ × ℕ × ℕ)

/-- Apply a plan to a column. -/
noncomputable def squeeze (p : Plan) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun s _ ih x =>
    ih (Nat.lor (Nat.land x s.2.1) (Nat.shiftRight (Nat.land x s.2.2) s.1))) p x

/-- Check that a plan never merges two lanes of `m`, and pass the final set of lanes on. -/
noncomputable def planCheck (p : Plan) (k : ℕ → Bool) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) k (fun s _ ih m =>
    (fun d => Bool.rec false (Bool.rec false (Bool.rec false
        (ih (Nat.lor s.2.1 d)) (Nat.beq (Nat.shiftLeft d s.1) s.2.2))
        (Nat.beq (Nat.land s.2.1 d) 0)) (Nat.beq (Nat.lor s.2.1 s.2.2) m))
      (Nat.shiftRight s.2.2 s.1)) p m

theorem planCheck_sound {p : Plan} {k : ℕ → Bool} {m : ℕ} (h : planCheck p k m = true) :
    ∃ m', k m' = true ∧ ∀ i, m.testBit i = true → ∃ i', m'.testBit i' = true ∧
      ∀ x, (squeeze p x).testBit i' = x.testBit i := by
  induction p generalizing m with
  | nil => exact ⟨m, h, fun i hi => ⟨i, hi, fun _ => rfl⟩⟩
  | cons s p ih =>
    obtain ⟨n, stay, move⟩ := s
    set d := Nat.shiftRight move n with hd
    have h : Bool.rec false (Bool.rec false (Bool.rec false (planCheck p k (Nat.lor stay d))
        (Nat.beq (Nat.shiftLeft d n) move)) (Nat.beq (Nat.land stay d) 0))
        (Nat.beq (Nat.lor stay move) m) = true := h
    cases h1 : Nat.beq (Nat.lor stay move) m with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
    cases h2 : Nat.beq (Nat.land stay d) 0 with
    | false => rw [h1, h2] at h; exact absurd h (by simp)
    | true =>
    cases h3 : Nat.beq (Nat.shiftLeft d n) move with
    | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
    | true =>
    rw [h1, h2, h3] at h
    obtain ⟨m', hm', H⟩ := ih h
    refine ⟨m', hm', fun i hi => ?_⟩
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 : ∀ j, and (stay.testBit j) (d.testBit j) = false := fun j => by
      rw [← testBit_land, Nat.eq_of_beq_eq_true h2, Nat.zero_testBit]
    have h3 := Nat.eq_of_beq_eq_true h3
    have hdj : ∀ j, d.testBit j = move.testBit (n + j) := fun j => testBit_shr move n j
    rw [← h1, testBit_lor, Bool.or_eq_true_iff] at hi
    rcases hi with hi | hi
    · obtain ⟨i', hi', Hx⟩ := H i (by rw [testBit_lor, hi, Bool.true_or])
      refine ⟨i', hi', fun x => (Hx _).trans ?_⟩
      have := h2 i
      rw [hi, Bool.true_and, hdj] at this
      rw [testBit_lor, testBit_shr, testBit_land, testBit_land, this, hi, Bool.and_true,
        Bool.and_false, Bool.or_false]
    · have hle : n ≤ i := by
        rw [← h3, testBit_shl, Bool.and_eq_true_iff] at hi
        exact of_decide_eq_true hi.1
      have hdi : d.testBit (i - n) = true := by
        rw [hdj, Nat.add_sub_cancel' hle]
        exact hi
      obtain ⟨i', hi', Hx⟩ := H (i - n) (by rw [testBit_lor, hdi, Bool.or_true])
      refine ⟨i', hi', fun x => (Hx _).trans ?_⟩
      have := h2 (i - n)
      rw [hdi, Bool.and_true] at this
      rw [testBit_lor, testBit_shr, testBit_land, testBit_land, this, Bool.and_false,
        Bool.false_or, Nat.add_sub_cancel' hle, hi, Bool.and_true]

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
