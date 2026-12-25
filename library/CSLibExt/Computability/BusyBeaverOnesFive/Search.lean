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
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Packed
import all CSLibExt.Computability.BusyBeaverOnesFive.Automaton
import all CSLibExt.Computability.BusyBeaverOnesFive.Slices
import all CSLibExt.Computability.BusyBeaverOnesFive.Saturate
import Mathlib.Tactic

/-!
# The search over partial machines

Breadth-first search over partial machines. Every level defines the instruction at which the
lanes wait, runs all lanes, and drops the lanes that repeat or that have no undefined instruction
left. Lanes that are still running after a fixed number of steps are collected as *hard* tables.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- The number of lanes of a mask without gaps with less than `2 ^ k` lanes, plus `n`. -/
noncomputable def count (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun m n => Bool.rec (Nat.succ n) n (Nat.beq m 0))
    (fun k ih m n => (fun s => (fun y => Bool.rec (ih y (Nat.add n s)) (ih m n) (Nat.beq y 0))
      (Nat.shiftRight m s)) (Nat.pow 2 k)) k

/-- In each lane the parity of the number of set bits up to this lane. -/
noncomputable def parity (one k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ x => x) (fun _ ih s x =>
    (fun y => force y (ih (Nat.mul 2 s) y)) (Nat.land one (Nat.xor x (Nat.shiftLeft x s)))) k

/-- The stages that move the lanes of a mask to the front. -/
noncomputable def mkPlan (one lg k : ℕ) : ℕ → ℕ → ℕ → Plan :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Plan) (fun _ _ _ => []) (fun _ ih s m z =>
    (fun p => (fun move => (fun stay => (s, stay, move) ::
        ih (Nat.mul 2 s) (Nat.lor stay (Nat.shiftRight move s)) (Nat.xor z (Nat.land z p)))
      (Nat.xor m move)) (Nat.land p m)) (parity one lg 1 z)) k

/-- Evaluate ten columns. -/
noncomputable def Ten.force {γ : Type} (t : Ten ℕ) (k : γ) : γ :=
  busyBeaverOnes_five_wanted.force t.a0 (busyBeaverOnes_five_wanted.force t.a1
    (busyBeaverOnes_five_wanted.force t.b0 (busyBeaverOnes_five_wanted.force t.b1
      (busyBeaverOnes_five_wanted.force t.c0 (busyBeaverOnes_five_wanted.force t.c1
        (busyBeaverOnes_five_wanted.force t.d0 (busyBeaverOnes_five_wanted.force t.d1
          (busyBeaverOnes_five_wanted.force t.e0 (busyBeaverOnes_five_wanted.force t.e1 k)))))))))

/-- Evaluate a table. -/
noncomputable def Tab.force {γ : Type} (t : Tab ℕ) (k : γ) : γ :=
  t.w.force (t.d.force (t.n0.force (t.n1.force (t.n2.force k))))

@[simp]
theorem Tab.force_eq {γ : Type} (t : Tab ℕ) (k : γ) : t.force k = k := by
  simp only [Tab.force, Ten.force, busyBeaverOnes_five_wanted.force_eq]

/-- Move the lanes of `m` to the front with a given plan. -/
noncomputable def Batch.compressWith (b : Batch) (lg m : ℕ) (k : Batch → Bool) (p : Plan) :
    Bool :=
  planCheck p (fun m' => (fun n' =>
    Bool.rec false ((b.s.map (squeeze p)).tidy fun s => (fun t => t.force
      (k ⟨n', t, squeeze p b.u2, squeeze p b.u3, squeeze p b.u4, s⟩)) (b.t.map (squeeze p)))
      (Nat.ble m' (full n'))) (count lg m' 0)) m

/-- Ten equal columns. -/
def Ten.all {α : Type} (x : α) : Ten α := ⟨x, x, x, x, x, x, x, x, x, x⟩

/-- The table without instructions. -/
def Tab.none : Tab ℕ := ⟨.all 0, .all 0, .all 0, .all 0, .all 0⟩

/-- Keep the lanes of `m` only. -/
noncomputable def Batch.compress (b : Batch) (m : ℕ) (k : Batch → Bool) : Bool :=
  (fun one => Bool.rec (Bool.rec ((fun lg => b.compressWith lg m k
      (mkPlan one lg lg 1 m (Nat.land one (Nat.shiftLeft (Nat.xor m one) 1))))
      (Nat.succ (Nat.log2 b.n)))
      (k ⟨0, .none, 0, 0, 0, ⟨0, 0, 0, 0, [], []⟩⟩) (Nat.beq m 0))
    (k b) (Nat.beq m one)) (full b.n)

theorem Batch.compress_sound {b : Batch} {m : ℕ} {k : Batch → Bool}
    (h : b.compress m k = true) : ∃ b', k b' = true ∧ ∀ i, m.testBit i = true →
      ∃ i' < b'.n, b'.t.lane i' = b.t.lane i ∧ b'.u2.testBit i' = b.u2.testBit i ∧
        b'.u3.testBit i' = b.u3.testBit i ∧ b'.u4.testBit i' = b.u4.testBit i ∧
        ∀ c q, CfgFits (b.s.lane i) c q → CfgFits (b'.s.lane i') c q := by
  unfold compress at h
  beta_reduce at h
  cases hone : Nat.beq m (full b.n) with
  | true =>
    rw [hone] at h
    refine ⟨b, h, fun i hi => ⟨i, ?_, rfl, rfl, rfl, rfl, fun _ _ h => h⟩⟩
    rw [Nat.eq_of_beq_eq_true hone, testBit_full] at hi
    exact of_decide_eq_true hi
  | false =>
  cases hzero : Nat.beq m 0 with
  | true =>
    rw [hone, hzero] at h
    refine ⟨_, h, fun i hi => ?_⟩
    rw [Nat.eq_of_beq_eq_true hzero, Nat.zero_testBit] at hi
    exact absurd hi (by simp)
  | false =>
  rw [hone, hzero] at h
  obtain ⟨lg, p, h⟩ : ∃ lg p, b.compressWith lg m k p = true := ⟨_, _, h⟩
  obtain ⟨m', hm', H⟩ := planCheck_sound h
  cases hle : Nat.ble m' (full (count lg m' 0)) with
  | false => simp only [hle] at hm'; exact absurd hm' (by simp)
  | true =>
  simp only [hle, Cfg.tidy, force_eq, Tab.force_eq] at hm'
  refine ⟨_, hm', fun i hi => ?_⟩
  obtain ⟨i', hi', Hx⟩ := H i hi
  have hlt : i' < count lg m' 0 := by
    by_contra! hge
    have h1 : m' ≤ full (count lg m' 0) := Nat.le_of_ble_eq_true hle
    have h2 : full (count lg m' 0) < 2 ^ count lg m' 0 := by
      have : full (count lg m' 0) = 2 ^ count lg m' 0 - 1 := by
        change 1 <<< count lg m' 0 - 1 = _
        rw [Nat.one_shiftLeft]
      have := Nat.two_pow_pos (count lg m' 0)
      omega
    have h3 := Nat.testBit_lt_two_pow ((h1.trans_lt h2).trans_le
      (Nat.pow_le_pow_right (by norm_num) hge))
    rw [hi'] at h3
    exact absurd h3 (by simp)
  refine ⟨i', hlt, ?_, Hx _, Hx _, Hx _, fun c q hfit => ?_⟩
  · simp only [Tab.lane, Tab.map, Ten.map, Hx]
  · apply CfgFits.tidy (s := b.s.map (squeeze p))
    have : (b.s.map (squeeze p)).lane i' = b.s.lane i := by
      have hl : ∀ xs : List ℕ, (xs.map (squeeze p)).map (fun n => n.testBit i') =
          xs.map fun n => n.testBit i := by
        intro xs
        rw [List.map_map]
        exact List.map_congr_left fun x _ => Hx x
      simp only [Cfg.lane, Cfg.map, hl, Hx]
    rw [this]
    exact hfit

theorem WellFormed.congr {T : Tab Bool} {u2 u3 u4 : Bool} {s s' : Cfg Bool}
    (h : WellFormed T u2 u3 u4 s)
    (hs : ∀ q, (s'.s0, s'.s1, s'.s2) = bitsOf q → Used u2 u3 u4 q) :
    WellFormed T u2 u3 u4 s' := ⟨h.three, h.four, h.source, h.target, hs⟩

theorem Batch.laneSettled_of_compress {b b' : Batch} {τ i : ℕ} (hb' : b'.Settled τ)
    (H : ∃ i' < b'.n, b'.t.lane i' = b.t.lane i ∧ b'.u2.testBit i' = b.u2.testBit i ∧
        b'.u3.testBit i' = b.u3.testBit i ∧ b'.u4.testBit i' = b.u4.testBit i ∧
        ∀ c q, CfgFits (b.s.lane i) c q → CfgFits (b'.s.lane i') c q) : b.LaneSettled τ i := by
  obtain ⟨i', hi', hT, h2, h3, h4, hs⟩ := H
  have := hb' i' hi'
  rw [hT, h2, h3, h4] at this
  intro hW M t q ht hM hfit
  refine this (hW.congr fun r hr => ?_) M t q ht hM (hs _ _ hfit)
  have : r = q := bitsOf_injective (hr.symm.trans (hs _ _ hfit).bits)
  exact this ▸ hW.current q hfit.bits

/-! ### One phase -/

/-- Combine all ten columns. -/
def Ten.fold {α : Type} (f : α → α → α) (t : Ten α) : α :=
  f (f (f (f t.a0 t.a1) (f t.b0 t.b1)) (f (f t.c0 t.c1) (f t.d0 t.d1))) (f t.e0 t.e1)

/-- The lanes whose current instruction is undefined, and those among them where all other
instructions are defined. -/
noncomputable def Batch.waiting {γ : Type} (b : Batch) (k : ℕ → ℕ → γ) : γ :=
  (fun sel defined => (fun wait => k wait (Nat.land wait
      ((sel.zip Nat.lor defined).fold Nat.land)))
    (Nat.xor (full b.n) ((sel.zip Nat.land defined).fold Nat.lor)))
    (onehot Nat.land Nat.xor b.s.s0 b.s.s1 b.s.s2 b.s.c)
    (b.t.n0.zip Nat.lor (b.t.n1.zip Nat.lor b.t.n2))

/-- A part of a level: first `p` plain steps, then `r` steps while looking for cycles. If `sieve`
holds, then the machines that are still running go through a sieve. -/
structure Stage where
  p : ℕ
  r : ℕ
  sieve : Bool

/-- Drop the lanes in `acc`, those whose last undefined instruction is about to be used and, if
`sieve` holds, those that are running and decided by the sieve. -/
noncomputable def Batch.settle (b : Batch) (acc : ℕ) (sieve : Bool) (k : Batch → Bool) : Bool :=
  b.waiting fun wait last => (fun m => Bool.rec (motive := fun _ => Bool) (b.compress m k)
    (undecided b.t (full b.n) false fun x => undecided b.t (full b.n) true fun y =>
      b.compress (Nat.land m (Nat.lor wait (Nat.land x y))) k) sieve)
    (Nat.xor (full b.n) (Nat.lor acc last))

/-- Run all lanes for one stage and drop the lanes that are done. -/
noncomputable def Batch.phase (b : Batch) (g : Stage) (k : Batch → Bool) : Bool :=
  (fun s : Packed => s.force (room b.n (Nat.lor b.s.width 7) s.l s.r fun W =>
    runP b.t b.n (fun W s₁ => loopP b.t b.n s₁ (fun W s₂ acc =>
      Batch.settle { b with s := s₂.unpack b.n W } acc g.sieve k) g.r W s₁ ⟨full b.n, 0, 0, 0, 0⟩ 0)
      g.p W s)) (b.s.pack b.n)

theorem good_of_last {T : Tab Bool} {M : Machine 5} {s : Cfg Bool} {t : ℕ} {q : Fin 5}
    (ht : t < 4098) (hT : TabFits T M) (hs : CfgFits s (run M t) q)
    (hlast : ∀ q₁ a₁, (q₁ = q ∧ a₁ = s.c) ∨ T.code q₁ a₁ ≠ (false, false, false)) : Good M := by
  obtain ⟨w, d, next, hM⟩ : ∃ w d next, M q (sym s.c) = (w, d, next) := ⟨_, _, _, rfl⟩
  cases next with
  | none =>
    apply good_of_haltsWithin (t := t + 1) _ (by omega)
    rw [HaltsWithin, run_succ, step_state_of_some M hs.state, hs.scan, hM]
  | some q' =>
    have hall : ∀ q₁ a, (M q₁ a).2.2 ≠ none := by
      intro q₁ a
      obtain ⟨a₁, rfl⟩ := exists_sym a
      rcases hlast q₁ a₁ with ⟨rfl, rfl⟩ | hne
      · rw [hM]
        exact Option.some_ne_none _
      · rcases hT q₁ a₁ with h | ⟨q₂, -, h⟩
        · exact absurd h hne
        · rw [h]
          exact Option.some_ne_none _
    apply good_of_not_halts
    rintro ⟨t, ht⟩
    have : ∀ t, (run M t).state ≠ none := by
      intro t
      induction t with
      | zero => exact Option.some_ne_none (0 : Fin 5)
      | succ t ih =>
        obtain ⟨q₁, hq₁⟩ := Option.ne_none_iff_exists'.mp ih
        rw [run_succ, step_state_of_some M hq₁]
        exact hall _ _
    exact this t ht

theorem testBit_fold_land (t : Ten ℕ) (i : ℕ) (h : (t.fold Nat.land).testBit i = true)
    (q : Fin 5) (a : Bool) : (t.at q a).testBit i = true := by
  simp only [Ten.fold, testBit_land, Bool.and_eq_true_iff] at h
  fin_cases q <;> cases a <;> simp only [Ten.at] <;> tauto

theorem testBit_fold_lor' (t : Ten ℕ) (i : ℕ) (h : ∀ q a, (t.at q a).testBit i = false) :
    (t.fold Nat.lor).testBit i = false := by
  simp only [Ten.fold, testBit_lor, Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨h 0 false, h 0 true⟩, h 1 false, h 1 true⟩, ⟨h 2 false, h 2 true⟩, h 3 false, h 3 true⟩,
    h 4 false, h 4 true⟩

theorem Tab.code_lane (t : Tab ℕ) (i : ℕ) (q : Fin 5) (a : Bool) :
    (t.lane i).code q a =
      ((t.n0.at q a).testBit i, (t.n1.at q a).testBit i, (t.n2.at q a).testBit i) := by
  simp only [Tab.code, Tab.lane, Tab.map, Ten.at_map]

theorem Batch.waiting_sound {γ : Type} (b : Batch) (k : ℕ → ℕ → γ) :
    ∃ wait last, b.waiting k = k wait last ∧ (∀ i < b.n, wait.testBit i = false → ∀ q,
      ((b.s.lane i).s0, (b.s.lane i).s1, (b.s.lane i).s2) = bitsOf q →
        (b.t.lane i).code q (b.s.lane i).c ≠ (false, false, false)) ∧
      ∀ i < b.n, last.testBit i = true → ∀ q,
        ((b.s.lane i).s0, (b.s.lane i).s1, (b.s.lane i).s2) = bitsOf q →
        ∀ q₁ a₁, (q₁ = q ∧ a₁ = (b.s.lane i).c) ∨
          (b.t.lane i).code q₁ a₁ ≠ (false, false, false) := by
  have hsel : ∀ i q, ((b.s.lane i).s0, (b.s.lane i).s1, (b.s.lane i).s2) = bitsOf q →
      ∀ q₁ a₁, ((onehot Nat.land Nat.xor b.s.s0 b.s.s1 b.s.s2 b.s.c).at q₁ a₁).testBit i =
        decide (q₁ = q ∧ a₁ = (b.s.lane i).c) := by
    intro i q hq q₁ a₁
    rw [← onehot_at hq]
    have := congrArg (fun t => t.at q₁ a₁) (onehot_map (i := i) b.s.s0 b.s.s1 b.s.s2 b.s.c)
    simp only [Ten.at_map] at this
    exact this
  have hdef : ∀ i q a, (b.t.lane i).code q a = (false, false, false) ↔
      ((b.t.n0.zip Nat.lor (b.t.n1.zip Nat.lor b.t.n2)).at q a).testBit i = false := by
    intro i q a
    rw [Tab.code_lane, Ten.at_zip, Ten.at_zip, testBit_lor, testBit_lor]
    simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
  refine ⟨_, _, rfl, fun i hi hw q hq hcode => ?_, fun i hi hl q hq q₁ a₁ => ?_⟩
  · rw [testBit_xor', testBit_full, decide_eq_true hi, testBit_fold_lor'] at hw
    · exact absurd hw (by simp)
    · intro q₁ a₁
      rw [Ten.at_zip, testBit_land, hsel i q hq]
      by_cases h : q₁ = q ∧ a₁ = (b.s.lane i).c
      · obtain ⟨rfl, rfl⟩ := h
        rw [(hdef i _ _).mp hcode, Bool.and_false]
      · simp [h]
  · rw [testBit_land, Bool.and_eq_true_iff] at hl
    have := testBit_fold_land _ i hl.2 q₁ a₁
    rw [Ten.at_zip, testBit_lor, hsel i q hq, Bool.or_eq_true_iff] at this
    rcases this with h | h
    · exact .inl (of_decide_eq_true h)
    · right
      rw [ne_eq, hdef, h]
      simp

theorem Batch.settle_sound {b : Batch} {acc : ℕ} {sieve : Bool} {k : Batch → Bool}
    (h : b.settle acc sieve k = true) : ∃ b', k b' = true ∧ ∀ i < b.n, acc.testBit i = false →
      ∀ M t q, t < 4098 → TabFits (b.t.lane i) M → CfgFits (b.s.lane i) (run M t) q →
        busyBeaverOnes_five_wanted.Good M ∨ ∃ i' < b'.n, b'.t.lane i' = b.t.lane i ∧
          b'.u2.testBit i' = b.u2.testBit i ∧ b'.u3.testBit i' = b.u3.testBit i ∧
          b'.u4.testBit i' = b.u4.testBit i ∧
          ∀ c q, CfgFits (b.s.lane i) c q → CfgFits (b'.s.lane i') c q := by
  unfold settle at h
  obtain ⟨wait, last, hw, -, hlast⟩ := Batch.waiting_sound b fun wait last =>
    (fun m => Bool.rec (motive := fun _ => Bool) (b.compress m k)
      (undecided b.t (full b.n) false fun x => undecided b.t (full b.n) true fun y =>
        b.compress (Nat.land m (Nat.lor wait (Nat.land x y))) k) sieve)
      (Nat.xor (full b.n) (Nat.lor acc last))
  have h := hw.symm.trans h
  have hone : ∀ i < b.n, (full b.n).testBit i = true := fun i hi => by
    rw [testBit_full, decide_eq_true hi]
  have hm : ∀ i < b.n, acc.testBit i = false → last.testBit i = false →
      (Nat.xor (full b.n) (Nat.lor acc last)).testBit i = true := fun i hi h₁ h₂ => by
    rw [testBit_xor', testBit_lor, hone i hi, h₁, h₂]
    rfl
  cases sieve with
  | false =>
    obtain ⟨b', hb', H⟩ := Batch.compress_sound h
    refine ⟨b', hb', fun i hi ha M t q ht hM hfit => ?_⟩
    by_cases hl : last.testBit i = true
    · exact .inl (good_of_last ht hM hfit (hlast i hi hl q hfit.bits))
    · exact .inr (H i (hm i hi ha (Bool.eq_false_of_not_eq_true hl)))
  | true =>
    obtain ⟨x, h, hx⟩ := undecided_sound h
    obtain ⟨y, h, hy⟩ := undecided_sound h
    obtain ⟨b', hb', H⟩ := Batch.compress_sound h
    refine ⟨b', hb', fun i hi ha M t q ht hM hfit => ?_⟩
    by_cases hl : last.testBit i = true
    · exact .inl (good_of_last ht hM hfit (hlast i hi hl q hfit.bits))
    by_cases h₁ : x.testBit i = true
    · by_cases h₂ : y.testBit i = true
      · refine .inr (H i ?_)
        rw [testBit_land, testBit_lor, testBit_land,
          hm i hi ha (Bool.eq_false_of_not_eq_true hl), h₁, h₂]
        simp
      · exact .inl (good_of_not_halts (hy i (hone i hi) (Bool.eq_false_of_not_eq_true h₂) M hM))
    · exact .inl (good_of_not_halts (hx i (hone i hi) (Bool.eq_false_of_not_eq_true h₁) M hM))

theorem Batch.phase_sound {b : Batch} {g : Stage} {k : Batch → Bool} (h : b.phase g k = true) :
    ∃ b', k b' = true ∧ ∀ τ, τ + g.p + g.r < 4098 → b'.Settled (τ + g.p + g.r) → b.Settled τ := by
  unfold phase at h
  beta_reduce at h
  rw [Packed.force_eq] at h
  obtain ⟨W₀, -, h, hs₀⟩ := room_sound h
  obtain ⟨W₁, s₁, h, hs₁, H₁⟩ := runP_sound hs₀ h
  obtain ⟨W₂, s₂, acc, h, hs₂, H₂⟩ := loopP_sound hs₁ hs₁
    ⟨full_lt _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩ h
  obtain ⟨b', hb', H₃⟩ := Batch.settle_sound h
  refine ⟨b', hb', fun τ hτ hset i hi hW M t q ht hM hfit => ?_⟩
  have hP : Closed (b.t.lane i) (Used (b.u2.testBit i) (b.u3.testBit i) (b.u4.testBit i)) :=
    hW.target
  obtain ⟨j, hj, q₁, hq₁, hfit₁, -⟩ := H₁ i hi M _ t 0 hM hP
    (.zero (hW.current q hfit.bits) (hfit.same (Cfg.pack_same hi _)))
  have hone : (full b.n).testBit i = true := by rw [testBit_full, decide_eq_true hi]
  have hz : ∀ k, (cells b.n i 0).getD k false = false := fun k => by
    rw [getD_cells hi, Nat.zero_testBit]
  obtain ⟨⟨j', hj', q₂, hq₂, hfit₂, -⟩, hacc⟩ := H₂ i hi M _ (t + j) 0 q₁ hM hP hfit₁
    ⟨.zero hq₁ hfit₁, .inl ⟨by simp [Marks.lane, hone],
      fun n => (hz n).trans (decide_eq_false (by rw [Nat.add_zero]; omega)).symm,
      fun n => (hz n).trans (decide_eq_false (by rw [Nat.add_zero]; omega)).symm,
      fun n ⟨i', hi', hle⟩ => by
        have : i' = 0 := by omega
        subst this
        simp only [add_zero] at hle
        omega, fun n ⟨i', hi', hle⟩ => by
        have : i' = 0 := by omega
        subst this
        simp only [add_zero] at hle
        omega⟩, by simp⟩
  have hfit₂ := hfit₂.same (Packed.unpack_same hi hs₂)
  by_cases ha : acc.testBit i = true
  · exact good_of_not_halts (hacc ha)
  rcases H₃ i hi (Bool.eq_false_of_not_eq_true ha) M (t + j + j') q₂ (by omega) hM hfit₂ with
    hgood | H₃
  · exact hgood
  refine Batch.laneSettled_of_compress (b := { b with s := s₂.unpack b.n W₂ }) hset H₃
    (hW.congr fun r' hr' => ?_) M (t + j + j') q₂ (by omega) hM hfit₂
  have : r' = q₂ := bitsOf_injective (hr'.symm.trans hfit₂.bits)
  exact this ▸ hq₂

/-! ### Levels -/

/-- Run a list of phases. -/
noncomputable def phases (l : List Stage) : Batch → (Batch → Bool) → Bool :=
  List.rec (motive := fun _ => Batch → (Batch → Bool) → Bool) (fun b k => k b)
    (fun g _ ih b k => b.phase g fun b' => ih b' k) l

/-- The number of steps in a list of phases. -/
def duration (l : List Stage) : ℕ := (l.map fun g => g.p + g.r).sum

theorem phases_sound {l : List Stage} {b : Batch} {k : Batch → Bool}
    (h : phases l b k = true) : ∃ b', k b' = true ∧
      ∀ τ, τ + duration l < 4098 → b'.Settled (τ + duration l) → b.Settled τ := by
  induction l generalizing b with
  | nil => exact ⟨b, h, fun τ _ h => h⟩
  | cons g l ih =>
    obtain ⟨b₁, hb₁, H₁⟩ := Batch.phase_sound (k := fun b' => phases l b' k) h
    obtain ⟨b₂, hb₂, H₂⟩ := ih hb₁
    have hd : duration (g :: l) = g.p + g.r + duration l := by simp [duration]
    refine ⟨b₂, hb₂, fun τ hτ hset => H₁ τ (by omega) (H₂ _ (by omega) ?_)⟩
    rw [hd] at hset
    convert hset using 1
    ring

/-- Tables of lanes for which no decision was made. -/
structure Hard where
  n : ℕ
  t : Tab ℕ

/-- All machines that follow a table of the list are good. -/
def Hard.Good (h : Hard) : Prop :=
  ∀ i < h.n, ∀ M, TabFits (h.t.lane i) M → busyBeaverOnes_five_wanted.Good M

/-- Add the tables of a batch to the list. -/
noncomputable def Hard.append (h : Hard) (b : Batch) : Hard :=
  (fun f : Ten ℕ → Ten ℕ → Ten ℕ => ⟨Nat.add h.n b.n, f h.t.w b.t.w, f h.t.d b.t.d,
      f h.t.n0 b.t.n0, f h.t.n1 b.t.n1, f h.t.n2 b.t.n2⟩)
    (Ten.zip fun x y => Nat.lor (Nat.land x (full h.n)) (Nat.shiftLeft y h.n))

theorem Hard.append_good {h : Hard} {b : Batch} (H : (h.append b).Good) :
    h.Good ∧ ∀ i < b.n, ∀ M, TabFits (b.t.lane i) M → busyBeaverOnes_five_wanted.Good M := by
  constructor
  · intro i hi M hM
    refine H i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) M ?_
    have hbit : ∀ x y : ℕ, (Nat.lor (Nat.land x (full h.n)) (Nat.shiftLeft y h.n)).testBit i =
        x.testBit i := by
      intro x y
      simp [testBit_full, hi, Nat.not_le.mpr hi]
    have : (h.append b).t.lane i = h.t.lane i := by
      simp only [append, Tab.lane, Tab.map, Ten.map, Ten.zip, hbit]
    rw [this]
    exact hM
  · intro i hi M hM
    refine H (h.n + i) (Nat.add_lt_add_left hi _) M ?_
    have hbit : ∀ x y : ℕ, (Nat.lor (Nat.land x (full h.n)) (Nat.shiftLeft y h.n)).testBit
        (h.n + i) = y.testBit i := by
      intro x y
      simp [testBit_full]
    have : (h.append b).t.lane (h.n + i) = b.t.lane i := by
      simp only [append, Tab.lane, Tab.map, Ten.map, Ten.zip, hbit]
    rw [this]
    exact hM

/-- One level of the search: define the next instruction, run all lanes, and separate the lanes
that wait at an undefined instruction from those that still run. -/
noncomputable def level (l : List Stage) (b : Batch) (k : Batch → Batch → Bool) : Bool :=
  b.expand.compress b.alive fun b₁ => phases l b₁ fun b₂ => b₂.waiting fun wait _ =>
    b₂.compress wait fun w => b₂.compress (Nat.xor (full b₂.n) wait) fun d => k w d

theorem level_sound {l : List Stage} {b : Batch} {k : Batch → Batch → Bool}
    (h : level l b k = true) : ∃ w d, k w d = true ∧ ∀ τ, τ + duration l < 4098 →
      w.Settled (τ + duration l) → d.Settled (τ + duration l) → b.Settled τ := by
  obtain ⟨b₁, hb₁, H₁⟩ := Batch.compress_sound h
  obtain ⟨b₂, hb₂, H₂⟩ := phases_sound hb₁
  obtain ⟨wait, _, hw, -, -⟩ := b₂.waiting_sound fun wait _ => b₂.compress wait fun w =>
    b₂.compress (Nat.xor (full b₂.n) wait) fun d => k w d
  rw [hw] at hb₂
  obtain ⟨w, hw, H₃⟩ := Batch.compress_sound hb₂
  obtain ⟨d, hd, H₄⟩ := Batch.compress_sound hw
  refine ⟨w, d, hd, fun τ hτ hws hds i hi => ?_⟩
  apply Batch.laneSettled_of_expand (by omega) hi
  intro j _ hj
  apply Batch.laneSettled_of_compress _ (H₁ j hj)
  apply H₂ τ hτ
  intro i hi
  by_cases hwt : wait.testBit i = true
  · exact Batch.laneSettled_of_compress hws (H₃ i hwt)
  · apply Batch.laneSettled_of_compress hds (H₄ i _)
    rw [testBit_xor', testBit_full, decide_eq_true hi, Bool.eq_false_of_not_eq_true hwt]
    rfl

/-- Search one level for each list of phases, and collect the hard tables. -/
noncomputable def search (ls : List (List Stage)) : Batch → Hard → (Hard → Bool) → Bool :=
  List.rec (motive := fun _ => Batch → Hard → (Hard → Bool) → Bool)
    (fun b h k => Bool.rec false (k h) (Nat.beq b.n 0))
    (fun l _ ih b h k => level l b fun w d => ih w (h.append d) k) ls

theorem search_sound {ls : List (List Stage)} {b : Batch} {h : Hard} {k : Hard → Bool}
    (H : search ls b h k = true) : ∃ h', k h' = true ∧
      (h'.Good → h.Good ∧ ∀ τ, τ + (ls.map duration).sum < 4098 → b.Settled τ) := by
  induction ls generalizing b h with
  | nil =>
    change Bool.rec false (k h) (Nat.beq b.n 0) = true at H
    cases hn : Nat.beq b.n 0 with
    | false => rw [hn] at H; exact absurd H (by simp)
    | true =>
      rw [hn] at H
      refine ⟨h, H, fun hg => ⟨hg, fun τ _ i hi => ?_⟩⟩
      rw [Nat.eq_of_beq_eq_true hn] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | cons l ls ih =>
    obtain ⟨w, d, hwd, H₁⟩ := level_sound (k := fun w d => search ls w (h.append d) k) H
    obtain ⟨h', hh', H₂⟩ := ih hwd
    refine ⟨h', hh', fun hg => ?_⟩
    obtain ⟨hh, hset⟩ := H₂ hg
    obtain ⟨hh, hd⟩ := Hard.append_good hh
    refine ⟨hh, fun τ hτ => ?_⟩
    have : ((l :: ls).map duration).sum = duration l + (ls.map duration).sum := by simp
    rw [this] at hτ
    exact H₁ τ (by omega) (hset _ (by omega)) fun i hi _ M t q _ hM _ => hd i hi M hM

/-! ### Keeping some lanes of a list of tables -/

/-- Keep the lanes of `m`, moved to the front with a given plan. -/
noncomputable def Hard.keepWith (h : Hard) (lg m : ℕ) (k : Hard → Bool) (p : Plan) : Bool :=
  planCheck p (fun m' => (fun n' => Bool.rec false
    ((fun t => t.force (k ⟨n', t⟩)) (h.t.map (squeeze p))) (Nat.ble m' (full n')))
    (count lg m' 0)) m

/-- Keep the lanes of `m` only. -/
noncomputable def Hard.keep (h : Hard) (m : ℕ) (k : Hard → Bool) : Bool :=
  (fun one => Bool.rec (Bool.rec ((fun lg => h.keepWith lg m k
      (mkPlan one lg lg 1 m (Nat.land one (Nat.shiftLeft (Nat.xor m one) 1))))
      (Nat.succ (Nat.log2 h.n))) (k ⟨0, .none⟩) (Nat.beq m 0))
    (k h) (Nat.beq m one)) (full h.n)

theorem lt_of_testBit_of_le_full {m n i : ℕ} (hle : m ≤ full n) (hi : m.testBit i = true) :
    i < n := by
  by_contra! hge
  have h2 : full n < 2 ^ n := by
    have : full n = 2 ^ n - 1 := by
      change 1 <<< n - 1 = _
      rw [Nat.one_shiftLeft]
    have := Nat.two_pow_pos n
    omega
  have h3 := Nat.testBit_lt_two_pow ((hle.trans_lt h2).trans_le
    (Nat.pow_le_pow_right (by norm_num) hge))
  rw [hi] at h3
  exact absurd h3 (by simp)

theorem Hard.keep_sound {h : Hard} {m : ℕ} {k : Hard → Bool} (H : h.keep m k = true) :
    ∃ h', k h' = true ∧ (h'.Good → ∀ i, m.testBit i = true → ∀ M, TabFits (h.t.lane i) M →
      busyBeaverOnes_five_wanted.Good M) := by
  unfold keep at H
  beta_reduce at H
  cases hone : Nat.beq m (full h.n) with
  | true =>
    rw [hone] at H
    refine ⟨h, H, fun hg i hi => hg i ?_⟩
    rw [Nat.eq_of_beq_eq_true hone, testBit_full] at hi
    exact of_decide_eq_true hi
  | false =>
  cases hzero : Nat.beq m 0 with
  | true =>
    rw [hone, hzero] at H
    refine ⟨_, H, fun _ i hi => ?_⟩
    rw [Nat.eq_of_beq_eq_true hzero, Nat.zero_testBit] at hi
    exact absurd hi (by simp)
  | false =>
  rw [hone, hzero] at H
  obtain ⟨lg, p, H⟩ : ∃ lg p, h.keepWith lg m k p = true := ⟨_, _, H⟩
  obtain ⟨m', hm', H⟩ := planCheck_sound H
  cases hle : Nat.ble m' (full (count lg m' 0)) with
  | false => simp only [hle] at hm'; exact absurd hm' (by simp)
  | true =>
  simp only [hle, Tab.force_eq] at hm'
  refine ⟨_, hm', fun hg i hi M hM => ?_⟩
  obtain ⟨i', hi', Hx⟩ := H i hi
  refine hg i' (lt_of_testBit_of_le_full (Nat.le_of_ble_eq_true hle) hi') M ?_
  have : (h.t.map (squeeze p)).lane i' = h.t.lane i := by
    simp only [Tab.lane, Tab.map, Ten.map, Hx]
  rw [this]
  exact hM

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
