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
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import Mathlib.Tactic

/-!
# Labels for the cells of a tape

A certificate that a machine never halts can be given by finitely many labels for the cells left of
the head and finitely many labels for the cells right of it. A label knows the symbol of its cell,
the labels that the next cell away from the head may have, and, for the time just after the head
has written this cell, the state of the machine and the labels that the scanned cell may have. If
every step of the machine leads from a labelled tape to a labelled tape, the machine never halts.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- A label for the cells on one side of the head: the symbol, the digits of the state that is
entered when a cell with this label is written, whether the label is used for a blank tape, the
labels `succ` of the next cell on the same side, and the labels `out` of the scanned cell. -/
structure Label where
  sym : Bool
  state : Bool × Bool × Bool
  blank : Bool
  succ : ℕ → Bool
  out : ℕ → Bool

/-- The property of the labels that is needed for one step: the last written cell has the label
with number `i` on side `a`, the machine is in state `q`, the scanned cell has the symbol `x`, and
the label of the cell behind it has number `k`. -/
def StepsTo (T : Tab Bool) (f : Bool) (a b : List Label) (i : ℕ) (q : Fin 5) (x : Bool) (k : ℕ) :
    Prop :=
  T.code q x ≠ (false, false, false) ∧
    (T.d.at q x = !f ∧ (∃ (j : ℕ) (y : Label), a[j]? = some y ∧ y.sym = T.w.at q x ∧
      y.state = T.code q x ∧ y.succ i = true ∧ y.out k = true) ∨
    T.d.at q x = f ∧ (∃ (j : ℕ) (y : Label), b[j]? = some y ∧ y.sym = T.w.at q x ∧
      y.state = T.code q x ∧ y.out i = true ∧ y.succ k = true))

/-- Every step after writing a cell on side `a` stays within the labels; `f` tells whether `a` is
the right side. -/
def Closes (T : Tab Bool) (f : Bool) (a b : List Label) : Prop :=
  ∀ (i : ℕ) (l : Label), a[i]? = some l → ∀ q, l.state = bitsOf q →
    ∀ (j : ℕ) (y : Label), b[j]? = some y → l.out j = true →
      ∀ k, y.succ k = true → StepsTo T f a b i q y.sym k

/-- The step from side `f` to the other side; `false` is the left side. -/
def away (f : Bool) : ℤ := bif f then -1 else 1

/-- The tape is labelled: `a` are the labels on side `f`, where the last cell was written, and `b`
those on the other side, which starts with the scanned cell; `u` and `v` are the numbers of the
labels, starting at the head. -/
structure LabelFits (a b : List Label) (f : Bool) (c : Config 5) (q : Fin 5) (u v : ℕ → ℕ) :
    Prop where
  state : c.state = some q
  near : ∀ n : ℕ, ∃ l, a[u n]? = some l ∧ c.tape (c.head - away f - away f * n) = sym l.sym ∧
    l.succ (u (n + 1)) = true
  far : ∀ n : ℕ, ∃ l, b[v n]? = some l ∧ c.tape (c.head + away f * n) = sym l.sym ∧
    l.succ (v (n + 1)) = true
  link : ∃ l, a[u 0]? = some l ∧ l.state = bitsOf q ∧ l.out (v 0) = true

theorem LabelFits.next {T : Tab Bool} {M : Machine 5} (hM : TabFits T M) {a b : List Label}
    {f : Bool} (h : Closes T f a b) {c : Config 5} {q : Fin 5} {u v : ℕ → ℕ}
    (hc : LabelFits a b f c q u v) : ∃ q' u' v', LabelFits a b f (step M c) q' u' v' ∨
      LabelFits b a (!f) (step M c) q' u' v' := by
  obtain ⟨l, hl, hq, hv⟩ := hc.link
  obtain ⟨y, hy, hscan, hk⟩ := hc.far 0
  rw [Nat.cast_zero, mul_zero, add_zero] at hscan
  obtain ⟨hdef, hstep⟩ := h _ l hl q hq _ y hy hv _ hk
  obtain ⟨q', hq', hMq⟩ := (hM q y.sym).resolve_left hdef
  have hs : step M c = ⟨some q', c.head + (dir (T.d.at q y.sym)).shift,
      Function.update c.tape c.head (sym (T.w.at q y.sym))⟩ := by
    rw [step_of_state_some M hc.state, hscan, hMq]
  have hodd : ∀ (g : Bool) (n : ℕ), away g * ((n : ℤ) + 1) ≠ 0 := by
    intro g n
    cases g <;> simp only [away, Bool.cond_true, Bool.cond_false] <;> omega
  refine ⟨q', ?_⟩
  rcases hstep with ⟨hd, j, z, hz, hw, hn, hzu, hzv⟩ | ⟨hd, j, z, hz, hw, hn, hzu, hzv⟩
  · have hshift : (dir (T.d.at q y.sym)).shift = away f := by rw [hd]; cases f <;> rfl
    refine ⟨fun n => Nat.casesOn n j u, fun n => v (n + 1), .inl ⟨by rw [hs], ?_, ?_, ?_⟩⟩
    · intro n
      rw [hs, hshift]
      dsimp only
      cases n with
      | zero =>
        refine ⟨z, hz, ?_, hzu⟩
        rw [show c.head + away f - away f - away f * ((0 : ℕ) : ℤ) = c.head by push_cast; ring,
          Function.update_self, hw]
      | succ n =>
        obtain ⟨l', hl', ht, hs'⟩ := hc.near n
        refine ⟨l', hl', ?_, hs'⟩
        have e : c.head + away f - away f - away f * ((n + 1 : ℕ) : ℤ) =
            c.head - away f * ((n : ℤ) + 1) := by push_cast; ring
        have := hodd f n
        rw [e, Function.update_of_ne (by omega), ← ht]
        congr 1
        ring
    · intro n
      rw [hs, hshift]
      dsimp only
      obtain ⟨l', hl', ht, hs'⟩ := hc.far (n + 1)
      refine ⟨l', hl', ?_, hs'⟩
      have e : c.head + away f + away f * (n : ℤ) = c.head + away f * ((n : ℤ) + 1) := by ring
      have := hodd f n
      rw [e, Function.update_of_ne (by omega), ← ht]
      push_cast
      rfl
    · exact ⟨z, hz, hn.trans hq', hzv⟩
  · have hshift : (dir (T.d.at q y.sym)).shift = -away f := by rw [hd]; cases f <;> rfl
    have hneg : away (!f) = -away f := by cases f <;> rfl
    refine ⟨fun n => Nat.casesOn n j fun n => v (n + 1), u, .inr ⟨by rw [hs], ?_, ?_, ?_⟩⟩
    · intro n
      rw [hs, hshift, hneg]
      dsimp only
      cases n with
      | zero =>
        refine ⟨z, hz, ?_, hzv⟩
        rw [show c.head + -away f - -away f - -away f * ((0 : ℕ) : ℤ) = c.head by push_cast; ring,
          Function.update_self, hw]
      | succ n =>
        obtain ⟨l', hl', ht, hs'⟩ := hc.far (n + 1)
        refine ⟨l', hl', ?_, hs'⟩
        have e : c.head + -away f - -away f - -away f * ((n + 1 : ℕ) : ℤ) =
            c.head + away f * ((n : ℤ) + 1) := by push_cast; ring
        have := hodd f n
        rw [e, Function.update_of_ne (by omega), ← ht]
        push_cast
        rfl
    · intro n
      rw [hs, hshift, hneg]
      dsimp only
      obtain ⟨l', hl', ht, hs'⟩ := hc.near n
      refine ⟨l', hl', ?_, hs'⟩
      have e : c.head + -away f + -away f * (n : ℤ) = c.head - away f * ((n : ℤ) + 1) := by ring
      have := hodd f n
      rw [e, Function.update_of_ne (by omega), ← ht]
      congr 1
      ring
    · exact ⟨z, hz, hn.trans hq', hzu⟩

theorem not_halts_of_closes {T : Tab Bool} {M : Machine 5} (hM : TabFits T M) {L R : List Label}
    (hL : Closes T false L R) (hR : Closes T true R L) {q : Fin 5} {u v : ℕ → ℕ}
    (h : LabelFits L R false (initial 5) q u v) : ¬ Halts M := by
  have key : ∀ n, ∃ q u v, LabelFits L R false (run M n) q u v ∨
      LabelFits R L true (run M n) q u v := by
    intro n
    induction n with
    | zero => exact ⟨q, u, v, .inl h⟩
    | succ n ih =>
      rw [run_succ]
      obtain ⟨q, u, v, h | h⟩ := ih
      · exact h.next hM hL
      · obtain ⟨q', u', v', h | h⟩ := h.next hM hR
        · exact ⟨q', u', v', .inr h⟩
        · exact ⟨q', u', v', .inl h⟩
  rintro ⟨n, hn⟩
  obtain ⟨q, u, v, h | h⟩ := key n <;> exact absurd (h.state.symm.trans hn) (Option.some_ne_none q)

/-- The labels for blank tapes have the symbol `0` and can be continued. -/
def BlankOK (ls : List Label) : Prop :=
  ∀ (i : ℕ) (l : Label), ls[i]? = some l → l.blank = true → l.sym = false ∧
    ∃ (j : ℕ) (l' : Label), ls[j]? = some l' ∧ l'.blank = true ∧ l.succ j = true

theorem BlankOK.exists {ls : List Label} (h : BlankOK ls) {l : Label} (hl : ls[0]? = some l)
    (hb : l.blank = true) : ∃ u : ℕ → ℕ, u 0 = 0 ∧
      ∀ n, ∃ l, ls[u n]? = some l ∧ l.sym = false ∧ l.succ (u (n + 1)) = true := by
  choose! g hg using fun (p : ℕ × Label) (hp : ls[p.1]? = some p.2 ∧ p.2.blank = true) =>
    show ∃ p' : ℕ × Label, (ls[p'.1]? = some p'.2 ∧ p'.2.blank = true) ∧
      p.2.sym = false ∧ p.2.succ p'.1 = true by
      obtain ⟨h₁, j, l', h₂, h₃, h₄⟩ := h _ _ hp.1 hp.2
      exact ⟨(j, l'), ⟨h₂, h₃⟩, h₁, h₄⟩
  have hn : ∀ n, ls[(g^[n] (0, l)).1]? = some (g^[n] (0, l)).2 ∧ (g^[n] (0, l)).2.blank = true := by
    intro n
    induction n with
    | zero => exact ⟨hl, hb⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hg _ ih).1
  refine ⟨fun n => (g^[n] (0, l)).1, rfl, fun n => ⟨_, (hn n).1, (hg _ (hn n)).2.1, ?_⟩⟩
  change (g^[n] (0, l)).2.succ (g^[n + 1] (0, l)).1 = true
  rw [Function.iterate_succ_apply']
  exact (hg _ (hn n)).2.2

theorem not_halts_of_labels {T : Tab Bool} {M : Machine 5} (hM : TabFits T M) {L R : List Label}
    {l r : Label} (hl : L[0]? = some l) (hr : R[0]? = some r) (hlb : l.blank = true)
    (hrb : r.blank = true) (hlr : l.out 0 = true) (hs : l.state = (true, false, false))
    (hbL : BlankOK L) (hbR : BlankOK R) (hL : Closes T false L R) (hR : Closes T true R L) :
    ¬ Halts M := by
  obtain ⟨u, hu₀, hu⟩ := hbL.exists hl hlb
  obtain ⟨v, hv₀, hv⟩ := hbR.exists hr hrb
  refine not_halts_of_closes hM hL hR (q := 0) (u := u) (v := v) ⟨rfl, fun n => ?_, fun n => ?_, l,
    by rw [hu₀]; exact hl, hs, by rw [hv₀]; exact hlr⟩
  · obtain ⟨l', hl', hsym, hsucc⟩ := hu n
    exact ⟨l', hl', by rw [hsym]; rfl, hsucc⟩
  · obtain ⟨l', hl', hsym, hsucc⟩ := hv n
    exact ⟨l', hl', by rw [hsym]; rfl, hsucc⟩

/-! ### Many machines at once -/

/-- The labels of one side for `n` machines, `w` labels for each. The first five numbers have the
binary digit number `k * n + i` for the label with number `k` of machine `i`. The digit with number
`(x * (w + 1) + k) * n + i` of `succ` and `out` tells whether the label with number `k` belongs to
the set of the label with number `x`, for machine `i`. -/
structure Side where
  sym : ℕ
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  blank : ℕ
  succ : ℕ
  out : ℕ

section Kernel

/-- The number whose product with a number of `n` digits consists of `w` copies of it. -/
noncomputable def copies (n w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.succ (Nat.shiftLeft ih n)) w

/-- Numbers used for all tables with `n` machines and `w` labels: the number of digits of a row, the
lowest `n` digits, the lowest row without its last block, the first blocks of all rows, and the
factors that copy a block along its row, a row to all rows, and a row so that its block with number
`x` comes to the start of the row with number `x`. -/
structure Sizes where
  row : ℕ
  one : ℕ
  first : ℕ
  starts : ℕ
  along : ℕ
  rows : ℕ
  diag : ℕ

/-- The numbers for `n` machines with `w` labels on each side. -/
noncomputable def Sizes.of (n w : ℕ) : Sizes :=
  ⟨Nat.mul (Nat.succ w) n, full n, full (Nat.mul w n),
    Nat.mul (full n) (copies (Nat.mul (Nat.succ w) n) w), copies n w,
    copies (Nat.mul (Nat.succ w) n) w, copies (Nat.mul w n) w⟩

/-- The row with number `x`. -/
def Sizes.rowOf (z : Sizes) (m x : ℕ) : ℕ := Nat.land (Nat.shiftRight m (Nat.mul x z.row)) z.first

/-- A row with one block for each label as the first blocks of all rows. -/
def Sizes.spread (z : Sizes) (r : ℕ) : ℕ := Nat.land (Nat.mul r z.diag) z.starts

/-- The union over the scanned labels: which labels can come after a label of `out` with a symbol
that is accepted by `pick`. -/
noncomputable def reach (z : Sizes) (n : ℕ) (pick : ℕ → ℕ → ℕ) (out : ℕ) (b : Side) (w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.lor (Nat.land
    (Nat.mul (pick (Nat.land (Nat.shiftRight out (Nat.mul k n)) z.starts)
      (Nat.mul (Nat.land (Nat.shiftRight b.sym (Nat.mul k n)) z.one) z.rows)) z.along)
    (Nat.mul (z.rowOf b.succ k) z.rows)) ih) w

/-- The first blocks of the rows of all labels with symbol `x` and state `n0`, `n1`, `n2` instead of
those of the label with number `y`. -/
def Side.differs (z : Sizes) (n : ℕ) (c : Side) (y x n0 n1 n2 : ℕ) : ℕ :=
  (fun f : ℕ → ℕ => Nat.lor (Nat.lor (Nat.xor (f c.sym) x) (Nat.xor (f c.s0) n0))
      (Nat.lor (Nat.xor (f c.s1) n1) (Nat.xor (f c.s2) n2)))
    fun m => Nat.mul (Nat.land (Nat.shiftRight m (Nat.mul y n)) z.one) z.rows

/-- The union over the labels `y` of side `c` with symbol `x` and state `n0`, `n1`, `n2`, in the
machines of `go`: rows for the labels in the set `test` of `y`, filled with the set `row` of `y`. -/
noncomputable def sumRows (z : Sizes) (n x n0 n1 n2 go : ℕ) (c : Side) (test row init w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) init (fun y ih => Nat.lor (Nat.land
    (Nat.mul ((fun m => Nat.xor m (Nat.land m (c.differs z n y x n0 n1 n2)))
      (Nat.land go (z.spread (z.rowOf test y)))) z.along)
    (Nat.mul (z.rowOf row y) z.rows)) ih) w

/-- The labels of `next` that cannot come after the instruction `x`, `d`, `n0`, `n1`, `n2`, for each
label of the last written cell; `a` are the labels on the side `f` of this cell and `b` those on
the side of the scanned cell. -/
noncomputable def badStep (z : Sizes) (n w f : ℕ) (a b : Side) (next x d n0 n1 n2 : ℕ) : ℕ :=
  (fun act => (fun go => (fun good => Nat.xor next (Nat.land next good))
      (sumRows z n x n0 n1 n2 go a a.succ a.out
        (sumRows z n x n0 n1 n2 (Nat.xor act go) b b.out b.succ 0 w) w))
    (Nat.land act (Nat.xor d f))) (Nat.land z.starts (Nat.lor n0 (Nat.lor n1 n2)))

/-- The column selected by five disjoint columns. -/
def among (a b c d e ta tb tc td te : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.land a ta) (Nat.land b tb))
    (Nat.lor (Nat.land c tc) (Nat.lor (Nat.land d td) (Nat.land e te)))

/-- The labels that cannot come after writing a cell with a label of `a`. -/
noncomputable def badSide (z : Sizes) (n w : ℕ) (t : Tab ℕ) (f : ℕ) (a b : Side) : ℕ :=
  (fun s0 s1 s2 => (fun e c => (fun a' b' d => Nat.lor
      (badStep z n w f a b (reach z n (fun q s => Nat.xor q (Nat.land q s)) a.out b w)
        (among a' b' c d e t.w.a0 t.w.b0 t.w.c0 t.w.d0 t.w.e0)
        (among a' b' c d e t.d.a0 t.d.b0 t.d.c0 t.d.d0 t.d.e0)
        (among a' b' c d e t.n0.a0 t.n0.b0 t.n0.c0 t.n0.d0 t.n0.e0)
        (among a' b' c d e t.n1.a0 t.n1.b0 t.n1.c0 t.n1.d0 t.n1.e0)
        (among a' b' c d e t.n2.a0 t.n2.b0 t.n2.c0 t.n2.d0 t.n2.e0))
      (badStep z n w f a b (reach z n Nat.land a.out b w)
        (among a' b' c d e t.w.a1 t.w.b1 t.w.c1 t.w.d1 t.w.e1)
        (among a' b' c d e t.d.a1 t.d.b1 t.d.c1 t.d.d1 t.d.e1)
        (among a' b' c d e t.n0.a1 t.n0.b1 t.n0.c1 t.n0.d1 t.n0.e1)
        (among a' b' c d e t.n1.a1 t.n1.b1 t.n1.c1 t.n1.d1 t.n1.e1)
        (among a' b' c d e t.n2.a1 t.n2.b1 t.n2.c1 t.n2.d1 t.n2.e1)))
    (Nat.xor (Nat.xor s0 c) e) (Nat.xor s1 c) (Nat.xor s2 e))
    (Nat.land s2 s0) (Nat.land s1 s0))
    (z.spread (Nat.land a.s0 z.first)) (z.spread (Nat.land a.s1 z.first))
    (z.spread (Nat.land a.s2 z.first))

/-- The labels whose set `succ` contains a label for the blank tape. -/
noncomputable def hitBlank (z : Sizes) (n : ℕ) (c : Side) (w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.lor (Nat.land
    (Nat.shiftRight c.succ (Nat.mul k n))
    (Nat.mul (Nat.land (Nat.shiftRight c.blank (Nat.mul k n)) z.one) z.rows)) ih) w

/-- The labels for the blank tape that are wrong. -/
noncomputable def badBlank (z : Sizes) (n w : ℕ) (c : Side) : ℕ :=
  (fun f : ℕ → ℕ => Nat.land (f c.blank) (Nat.lor (f c.sym) (Nat.xor z.starts
      (Nat.land z.starts (hitBlank z n c w)))))
    fun m => z.spread (Nat.land m z.first)

/-- The machines for which the first labels do not fit the blank tape. -/
def badStart (one : ℕ) (l r : Side) : ℕ :=
  Nat.lor (Nat.xor one (Nat.land one (Nat.land (Nat.land l.blank r.blank) (Nat.land l.out l.s0))))
    (Nat.land one (Nat.lor l.s1 l.s2))

/-- The certificate for a list of tables: `w` labels for each side of the head. -/
noncomputable def Hard.labelled (h : Hard) (w : ℕ) (l r : Side) : Bool :=
  (fun z : Sizes => (fun t : Tab ℕ => and (and (Nat.blt 0 w) (Nat.beq (badStart z.one l r) 0))
    (and (and (Nat.beq (badBlank z h.n w l) 0) (Nat.beq (badBlank z h.n w r) 0))
      (and (Nat.beq (badSide z h.n w t 0 l r) 0) (Nat.beq (badSide z h.n w t z.starts r l) 0))))
    (h.t.map fun m => Nat.mul (Nat.land m z.one) z.rows)) (Sizes.of h.n w)

end Kernel

/-! ### One of the machines -/

theorem testBit_mul_copies {n m i : ℕ} (hm : m < 2 ^ n) (hi : i < n) (w k : ℕ) :
    (Nat.mul m (copies n w)).testBit (k * n + i) = (decide (k < w) && m.testBit i) := by
  induction w generalizing k with
  | zero => simp [copies]
  | succ w ih =>
    have e : Nat.mul m (copies n (w + 1)) = 2 ^ n * Nat.mul m (copies n w) + m := by
      change m * (copies n w <<< n + 1) = 2 ^ n * (m * copies n w) + m
      rw [Nat.shiftLeft_eq]
      ring
    rw [e, Nat.testBit_two_pow_mul_add _ hm]
    cases k with
    | zero => rw [Nat.zero_mul, Nat.zero_add, ite_eq_left hi]; simp
    | succ k =>
      have h₁ : ¬ (k + 1) * n + i < n := by nlinarith
      have h₂ : (k + 1) * n + i - n = k * n + i := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [ite_eq_right h₁, h₂, ih]
      simp

theorem mul_copies_lt {n m : ℕ} (hm : m < 2 ^ n) (w : ℕ) :
    Nat.mul m (copies n w) < 2 ^ (w * n) := by
  induction w with
  | zero => simp [copies]
  | succ w ih =>
    have e : Nat.mul m (copies n (w + 1)) = 2 ^ n * Nat.mul m (copies n w) + m := by
      change m * (copies n w <<< n + 1) = 2 ^ n * (m * copies n w) + m
      rw [Nat.shiftLeft_eq]
      ring
    rw [e, show (w + 1) * n = n + w * n by ring, pow_add]
    nlinarith [Nat.two_pow_pos n]

theorem mul_blocks {B m : ℕ} (hB : 0 < B) {c : ℕ} (h : ∀ x, c / B ^ x % B * m < B) (x : ℕ) :
    c * m / B ^ x % B = c / B ^ x % B * m := by
  induction x generalizing c with
  | zero =>
    have h₀ := h 0
    simp only [pow_zero, Nat.div_one] at h₀ ⊢
    conv_lhs => rw [← Nat.div_add_mod c B, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h₀]
  | succ x ih =>
    have h₀ := h 0
    simp only [pow_zero, Nat.div_one] at h₀
    have e : c * m / B = c / B * m := by
      conv_lhs => rw [← Nat.div_add_mod c B, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div hB,
        Nat.div_eq_of_lt h₀, Nat.add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]
    exact ih fun x => by
      have := h (x + 1)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this

theorem testBit_block (c r x j : ℕ) (hj : j < r) :
    (c / (2 ^ r) ^ x % 2 ^ r).testBit j = c.testBit (x * r + j) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, ← pow_mul,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.mul_comm r x]

theorem land_full_lt {n x : ℕ} : Nat.land x (full n) < 2 ^ n :=
  lt_of_le_of_lt Nat.and_le_right (full_lt n)

section Matrix

variable {n w i : ℕ}

/-- The number of digits of a row. -/
abbrev rowSize (n w : ℕ) : ℕ := Nat.mul (Nat.succ w) n

theorem lt_rowSize {k : ℕ} (hi : i < n) (hk : k < w) : k * n + i < rowSize n w := by
  have : rowSize n w = w * n + n := by
    change (w + 1) * n = _
    ring
  nlinarith

theorem lt_first {k : ℕ} (hi : i < n) (hk : k < w) : k * n + i < Nat.mul w n := by
  change _ < w * n
  nlinarith

theorem first_le : 2 ^ (Nat.mul w n) ≤ 2 ^ rowSize n w :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (Nat.le_succ w))

theorem one_le : 2 ^ n ≤ 2 ^ rowSize n w :=
  Nat.pow_le_pow_right (by norm_num) (by
    change n ≤ (w + 1) * n
    nlinarith)

theorem testBit_rows {r x k : ℕ} (hr : r < 2 ^ Nat.mul w n) (hi : i < n) (hk : k < w) :
    (Nat.mul r (Sizes.of n w).rows).testBit (x * rowSize n w + (k * n + i)) =
      (decide (x < w) && r.testBit (k * n + i)) :=
  testBit_mul_copies (hr.trans_le first_le) (lt_rowSize hi hk) w x

theorem testBit_ones {r x : ℕ} (hr : r < 2 ^ n) (hi : i < n) :
    (Nat.mul r (Sizes.of n w).rows).testBit (x * rowSize n w + i) =
      (decide (x < w) && r.testBit i) :=
  testBit_mul_copies (hr.trans_le one_le) (by change i < (w + 1) * n; nlinarith) w x

theorem testBit_starts {x j : ℕ} (hj : j < rowSize n w) :
    (Sizes.of n w).starts.testBit (x * rowSize n w + j) = (decide (x < w) && decide (j < n)) := by
  rw [← testBit_full n j]
  exact testBit_mul_copies ((full_lt n).trans_le one_le) hj w x

theorem testBit_rowOf {m x k : ℕ} (hi : i < n) (hk : k < w) :
    ((Sizes.of n w).rowOf m x).testBit (k * n + i) =
      m.testBit (x * rowSize n w + (k * n + i)) := by
  change (Nat.land (Nat.shiftRight m (Nat.mul x (rowSize n w))) (full (Nat.mul w n))).testBit _ = _
  rw [testBit_land, testBit_shr, testBit_full, decide_eq_true (lt_first hi hk), Bool.and_true]
  rfl

theorem rowOf_lt {m x : ℕ} : (Sizes.of n w).rowOf m x < 2 ^ Nat.mul w n := land_full_lt

theorem testBit_spread {r x : ℕ} (hr : r < 2 ^ Nat.mul w n) (hi : i < n) (hx : x < w) :
    ((Sizes.of n w).spread r).testBit (x * rowSize n w + i) = r.testBit (x * n + i) := by
  have h₁ : i < rowSize n w := by change i < (w + 1) * n; nlinarith
  have h₂ : x * rowSize n w + i = x * Nat.mul w n + (x * n + i) := by
    change x * ((w + 1) * n) + i = x * (w * n) + (x * n + i)
    ring
  change (Nat.land (Nat.mul r (copies (Nat.mul w n) w)) (Sizes.of n w).starts).testBit _ = _
  rw [testBit_land, testBit_starts h₁, h₂, testBit_mul_copies hr (lt_first hi hx),
    decide_eq_true hx, decide_eq_true hi]
  simp

/-- The digits of `c` lie in the first blocks of the rows. -/
def InStarts (n w c : ℕ) : Prop := ∀ x j, n ≤ j → j < rowSize n w →
  c.testBit (x * rowSize n w + j) = false

theorem inStarts_land (c : ℕ) : InStarts n w (Nat.land c (Sizes.of n w).starts) := by
  intro x j hn hj
  rw [testBit_land, testBit_starts hj, decide_eq_false (Nat.not_lt.mpr hn), Bool.and_false,
    Bool.and_false]

theorem InStarts.mono {a b : ℕ} (h : InStarts n w a)
    (hb : ∀ j, b.testBit j = true → a.testBit j = true) : InStarts n w b := by
  intro x j hn hj
  by_contra hne
  have := hb _ (Bool.eq_true_of_not_eq_false hne)
  rw [h x j hn hj] at this
  exact absurd this (by simp)

theorem testBit_along {c x k : ℕ} (hc : InStarts n w c) (hi : i < n) (hk : k < w) :
    (Nat.mul c (Sizes.of n w).along).testBit (x * rowSize n w + (k * n + i)) =
      c.testBit (x * rowSize n w + i) := by
  have hr : i < rowSize n w := by change i < (w + 1) * n; nlinarith
  have hlt : ∀ x, c / (2 ^ rowSize n w) ^ x % 2 ^ rowSize n w < 2 ^ n := by
    intro x
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases hj' : j < rowSize n w
    · rw [testBit_block _ _ _ _ hj', hc x j hj hj']
    · rw [Nat.testBit_mod_two_pow, decide_eq_false hj', Bool.false_and]
  have hb : ∀ x, c / (2 ^ rowSize n w) ^ x % 2 ^ rowSize n w * copies n w < 2 ^ rowSize n w :=
    fun x => (mul_copies_lt (hlt x) w).trans_le first_le
  change (c * copies n w).testBit _ = _
  rw [← testBit_block _ _ _ _ (lt_rowSize hi hk), mul_blocks (Nat.two_pow_pos _) hb,
    ← testBit_block _ _ _ _ hr]
  have := testBit_mul_copies (hlt x) hi w k
  rw [decide_eq_true hk, Bool.true_and] at this
  exact this

/-- Membership in the set of the label with number `x` for machine `i`. -/
def isIn (n w i m x k : ℕ) : Bool := decide (k < w) && m.testBit (x * rowSize n w + (k * n + i))

/-- The labels of machine `i`. -/
def Side.lane (n w i : ℕ) (c : Side) : List Label :=
  (List.range w).map fun x => ⟨c.sym.testBit (x * n + i), (c.s0.testBit (x * n + i),
    c.s1.testBit (x * n + i), c.s2.testBit (x * n + i)), c.blank.testBit (x * n + i),
    isIn n w i c.succ x, isIn n w i c.out x⟩

theorem getElem?_lane {c : Side} {x : ℕ} {l : Label} : (c.lane n w i)[x]? = some l ↔ x < w ∧
    l = ⟨c.sym.testBit (x * n + i), (c.s0.testBit (x * n + i), c.s1.testBit (x * n + i),
      c.s2.testBit (x * n + i)), c.blank.testBit (x * n + i), isIn n w i c.succ x,
      isIn n w i c.out x⟩ := by
  unfold Side.lane
  rw [List.getElem?_map]
  by_cases hx : x < w
  · rw [List.getElem?_range hx]
    simp [hx, eq_comm]
  · rw [List.getElem?_eq_none (by simpa using hx)]
    simp [hx]

theorem reach_of_mem {pick : ℕ → ℕ → ℕ}
    (hp : ∀ q s j, (pick q s).testBit j = true → q.testBit j = true) {out : ℕ} {b : Side}
    {x y k m : ℕ} (hi : i < n) (hx : x < w) (hy : y < m) (hm : m ≤ w) (hk : k < w)
    (hpick : ∀ q s, q.testBit (x * rowSize n w + i) = out.testBit (x * rowSize n w + (y * n + i)) →
      s.testBit (x * rowSize n w + i) = b.sym.testBit (y * n + i) →
      (pick q s).testBit (x * rowSize n w + i) = true)
    (hs : b.succ.testBit (y * rowSize n w + (k * n + i)) = true) :
    (reach (Sizes.of n w) n pick out b m).testBit (x * rowSize n w + (k * n + i)) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (Nat.lor (Nat.land (Nat.mul (pick (Nat.land (Nat.shiftRight out (Nat.mul m n))
      (Sizes.of n w).starts) (Nat.mul (Nat.land (Nat.shiftRight b.sym (Nat.mul m n)) (full n))
        (Sizes.of n w).rows)) (Sizes.of n w).along)
      (Nat.mul ((Sizes.of n w).rowOf b.succ m) (Sizes.of n w).rows))
      (reach (Sizes.of n w) n pick out b m)).testBit _ = true
    rw [testBit_lor, Bool.or_eq_true_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
    · exact .inr (ih hlt (by omega))
    · left
      have hr : i < rowSize n w := by change i < (w + 1) * n; nlinarith
      rw [testBit_land, testBit_along ((inStarts_land _).mono (hp _ _)) hi hk, hpick, Bool.true_and,
        testBit_rows rowOf_lt hi hk, testBit_rowOf hi hk, hs, decide_eq_true hx]
      · rfl
      · rw [testBit_land, testBit_starts hr, decide_eq_true hx, decide_eq_true hi, testBit_shr]
        change (_ && true) = _
        rw [Bool.and_true]
        congr 1
        change y * n + (x * rowSize n w + i) = _
        ring
      · rw [testBit_ones land_full_lt hi, testBit_land, testBit_shr, testBit_full,
          decide_eq_true hi, decide_eq_true hx, Bool.and_true, Bool.true_and]
        rfl

theorem testBit_differs {c : Side} {y x n0 n1 n2 p : ℕ} (hi : i < n) (hp : p < w)
    (h : (c.differs (Sizes.of n w) n y x n0 n1 n2).testBit (p * rowSize n w + i) = false) :
    c.sym.testBit (y * n + i) = x.testBit (p * rowSize n w + i) ∧
      (c.s0.testBit (y * n + i), c.s1.testBit (y * n + i), c.s2.testBit (y * n + i)) =
        (n0.testBit (p * rowSize n w + i), n1.testBit (p * rowSize n w + i),
          n2.testBit (p * rowSize n w + i)) := by
  have key : ∀ m, (Nat.mul (Nat.land (Nat.shiftRight m (Nat.mul y n)) (Sizes.of n w).one)
      (Sizes.of n w).rows).testBit (p * rowSize n w + i) = m.testBit (y * n + i) := by
    intro m
    change (Nat.mul (Nat.land (Nat.shiftRight m (Nat.mul y n)) (full n)) _).testBit _ = _
    rw [testBit_ones land_full_lt hi, testBit_land, testBit_shr, testBit_full, decide_eq_true hi,
      decide_eq_true hp, Bool.and_true, Bool.true_and]
    rfl
  unfold Side.differs at h
  beta_reduce at h
  simp only [testBit_lor, testBit_xor', key, Bool.or_eq_false_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨by simpa using h₁, ?_⟩
  rw [show c.s0.testBit (y * n + i) = n0.testBit (p * rowSize n w + i) by simpa using h₂,
    show c.s1.testBit (y * n + i) = n1.testBit (p * rowSize n w + i) by simpa using h₃,
    show c.s2.testBit (y * n + i) = n2.testBit (p * rowSize n w + i) by simpa using h₄]

theorem of_sumRows {c : Side} {x n0 n1 n2 go test row init m p k : ℕ} (hi : i < n) (hp : p < w)
    (hk : k < w) (hm : m ≤ w)
    (h : (sumRows (Sizes.of n w) n x n0 n1 n2 go c test row init m).testBit
      (p * rowSize n w + (k * n + i)) = true) :
    init.testBit (p * rowSize n w + (k * n + i)) = true ∨
      go.testBit (p * rowSize n w + i) = true ∧ ∃ y < w,
        c.sym.testBit (y * n + i) = x.testBit (p * rowSize n w + i) ∧
        (c.s0.testBit (y * n + i), c.s1.testBit (y * n + i), c.s2.testBit (y * n + i)) =
          (n0.testBit (p * rowSize n w + i), n1.testBit (p * rowSize n w + i),
            n2.testBit (p * rowSize n w + i)) ∧
        isIn n w i test y p = true ∧ isIn n w i row y k = true := by
  induction m with
  | zero => exact .inl h
  | succ m ih =>
    obtain ⟨mk, hmk⟩ : ∃ mk, mk = Nat.land go ((Sizes.of n w).spread
      ((Sizes.of n w).rowOf test m)) := ⟨_, rfl⟩
    have e : sumRows (Sizes.of n w) n x n0 n1 n2 go c test row init (m + 1) =
        Nat.lor (Nat.land (Nat.mul (Nat.xor mk (Nat.land mk
          (c.differs (Sizes.of n w) n m x n0 n1 n2))) (Sizes.of n w).along)
          (Nat.mul ((Sizes.of n w).rowOf row m) (Sizes.of n w).rows))
          (sumRows (Sizes.of n w) n x n0 n1 n2 go c test row init m) := by rw [hmk]; rfl
    rw [e] at h
    clear e
    change (Nat.lor (Nat.land (Nat.mul (Nat.xor mk (Nat.land mk
        (c.differs (Sizes.of n w) n m x n0 n1 n2))) (Sizes.of n w).along)
      (Nat.mul ((Sizes.of n w).rowOf row m) (Sizes.of n w).rows))
      (sumRows (Sizes.of n w) n x n0 n1 n2 go c test row init m)).testBit _ = true at h
    rw [testBit_lor, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · right
      have hbit : mk.testBit (p * rowSize n w + i) = (go.testBit (p * rowSize n w + i) &&
          test.testBit (m * rowSize n w + (p * n + i))) := by
        rw [hmk, testBit_land, testBit_spread rowOf_lt hi hp, testBit_rowOf hi hp]
      have hst : InStarts n w (Nat.xor mk (Nat.land mk
          (c.differs (Sizes.of n w) n m x n0 n1 n2))) := by
        have h₀ : InStarts n w mk := (inStarts_land (Nat.mul ((Sizes.of n w).rowOf test m)
          (Sizes.of n w).diag)).mono fun j hj => by
            rw [hmk, testBit_land, Bool.and_eq_true_iff] at hj
            exact hj.2
        refine h₀.mono fun j hj => ?_
        rw [testBit_xor', testBit_land] at hj
        generalize mk.testBit j = u at hj
        cases u
        · simp at hj
        · rfl
      rw [testBit_land, testBit_along hst hi hk, testBit_rows rowOf_lt hi hk, testBit_rowOf hi hk,
        testBit_xor', testBit_land, hbit, decide_eq_true hp, Bool.true_and] at h
      have h' : go.testBit (p * rowSize n w + i) = true ∧
          test.testBit (m * rowSize n w + (p * n + i)) = true ∧
          (c.differs (Sizes.of n w) n m x n0 n1 n2).testBit (p * rowSize n w + i) = false ∧
          row.testBit (m * rowSize n w + (k * n + i)) = true := by
        revert h
        cases go.testBit (p * rowSize n w + i) <;>
          cases test.testBit (m * rowSize n w + (p * n + i)) <;>
          cases (c.differs (Sizes.of n w) n m x n0 n1 n2).testBit (p * rowSize n w + i) <;>
          cases row.testBit (m * rowSize n w + (k * n + i)) <;> decide
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h'
      obtain ⟨h₅, h₆⟩ := testBit_differs hi hp h₃
      exact ⟨h₁, m, by omega, h₅, h₆, by rw [isIn, h₂, decide_eq_true hp]; rfl,
        by rw [isIn, h₄, decide_eq_true hk]; rfl⟩
    · exact ih (by omega) h

theorem mem_lane {c : Side} {x : ℕ} (hx : x < w) : (c.lane n w i)[x]? =
    some ⟨c.sym.testBit (x * n + i), (c.s0.testBit (x * n + i), c.s1.testBit (x * n + i),
      c.s2.testBit (x * n + i)), c.blank.testBit (x * n + i), isIn n w i c.succ x,
      isIn n w i c.out x⟩ := getElem?_lane.mpr ⟨hx, rfl⟩

theorem of_badStep {f p k : ℕ} {a b : Side} {next x d n0 n1 n2 : ℕ} (hi : i < n) (hp : p < w)
    (hk : k < w) (h : badStep (Sizes.of n w) n w f a b next x d n0 n1 n2 = 0)
    (hnext : next.testBit (p * rowSize n w + (k * n + i)) = true) :
    (n0.testBit (p * rowSize n w + i), n1.testBit (p * rowSize n w + i),
        n2.testBit (p * rowSize n w + i)) ≠ (false, false, false) ∧
      (d.testBit (p * rowSize n w + i) = !f.testBit (p * rowSize n w + i) ∧
        (∃ (j : ℕ) (y : Label), (a.lane n w i)[j]? = some y ∧
          y.sym = x.testBit (p * rowSize n w + i) ∧ y.state = (n0.testBit (p * rowSize n w + i),
            n1.testBit (p * rowSize n w + i), n2.testBit (p * rowSize n w + i)) ∧
          y.succ p = true ∧ y.out k = true) ∨
      d.testBit (p * rowSize n w + i) = f.testBit (p * rowSize n w + i) ∧
        (∃ (j : ℕ) (y : Label), (b.lane n w i)[j]? = some y ∧
          y.sym = x.testBit (p * rowSize n w + i) ∧ y.state = (n0.testBit (p * rowSize n w + i),
            n1.testBit (p * rowSize n w + i), n2.testBit (p * rowSize n w + i)) ∧
          y.out p = true ∧ y.succ k = true)) := by
  unfold badStep at h
  beta_reduce at h
  have h₀ := congrArg (fun m => m.testBit (p * rowSize n w + (k * n + i))) h
  simp only [testBit_xor', testBit_land, hnext, Nat.zero_testBit, Bool.true_and, Bool.true_xor,
    Bool.not_eq_false'] at h₀
  have hr : i < rowSize n w := by change i < (w + 1) * n; nlinarith
  have hst : (Sizes.of n w).starts.testBit (p * rowSize n w + i) = true := by
    rw [testBit_starts hr, decide_eq_true hp, decide_eq_true hi]
    rfl
  rcases of_sumRows hi hp hk le_rfl h₀ with h | ⟨hgo, y, hy, hs, hn, ht, hrow⟩
  · rcases of_sumRows hi hp hk le_rfl h with h | ⟨hgo, y, hy, hs, hn, ht, hrow⟩
    · simp at h
    · simp only [testBit_xor', testBit_land, testBit_lor, hst, Bool.true_and] at hgo
      have : (n0.testBit (p * rowSize n w + i), n1.testBit (p * rowSize n w + i),
          n2.testBit (p * rowSize n w + i)) ≠ (false, false, false) ∧
          d.testBit (p * rowSize n w + i) = f.testBit (p * rowSize n w + i) := by
        revert hgo
        cases n0.testBit (p * rowSize n w + i) <;> cases n1.testBit (p * rowSize n w + i) <;>
          cases n2.testBit (p * rowSize n w + i) <;> cases d.testBit (p * rowSize n w + i) <;>
          cases f.testBit (p * rowSize n w + i) <;> decide
      exact ⟨this.1, .inr ⟨this.2, y, _, mem_lane hy, hs, hn, ht, hrow⟩⟩
  · simp only [testBit_xor', testBit_land, testBit_lor, hst, Bool.true_and] at hgo
    have : (n0.testBit (p * rowSize n w + i), n1.testBit (p * rowSize n w + i),
        n2.testBit (p * rowSize n w + i)) ≠ (false, false, false) ∧
        d.testBit (p * rowSize n w + i) = !f.testBit (p * rowSize n w + i) := by
      revert hgo
      cases n0.testBit (p * rowSize n w + i) <;> cases n1.testBit (p * rowSize n w + i) <;>
        cases n2.testBit (p * rowSize n w + i) <;> cases d.testBit (p * rowSize n w + i) <;>
        cases f.testBit (p * rowSize n w + i) <;> decide
    exact ⟨this.1, .inl ⟨this.2, y, _, mem_lane hy, hs, hn, ht, hrow⟩⟩

theorem testBit_among {q : Fin 5} {i s0 s1 s2 : ℕ}
    (hq : (s0.testBit i, s1.testBit i, s2.testBit i) = bitsOf q) (t : Ten ℕ) :
    (among (Nat.xor (Nat.xor s0 (Nat.land s1 s0)) (Nat.land s2 s0)) (Nat.xor s1 (Nat.land s1 s0))
        (Nat.land s1 s0) (Nat.xor s2 (Nat.land s2 s0)) (Nat.land s2 s0)
        t.a0 t.b0 t.c0 t.d0 t.e0).testBit i = (t.at q false).testBit i ∧
    (among (Nat.xor (Nat.xor s0 (Nat.land s1 s0)) (Nat.land s2 s0)) (Nat.xor s1 (Nat.land s1 s0))
        (Nat.land s1 s0) (Nat.xor s2 (Nat.land s2 s0)) (Nat.land s2 s0)
        t.a1 t.b1 t.c1 t.d1 t.e1).testBit i = (t.at q true).testBit i := by
  simp only [among, testBit_lor, testBit_land, testBit_xor']
  fin_cases q <;> simp only [bitsOf, Prod.mk.injEq] at hq <;> obtain ⟨h₀, h₁, h₂⟩ := hq <;>
    simp [h₀, h₁, h₂, Ten.at]

/-- The columns of the table, copied to all rows. -/
noncomputable def Tab.wide (n w : ℕ) (t : Tab ℕ) : Tab ℕ :=
  t.map fun m => Nat.mul (Nat.land m (full n)) (Sizes.of n w).rows

theorem closes_of_badSide {t : Tab ℕ} {f : ℕ} {g : Bool} {a b : Side} (hi : i < n)
    (hf : ∀ p < w, f.testBit (p * rowSize n w + i) = g)
    (h : badSide (Sizes.of n w) n w (t.wide n w) f a b = 0) :
    Closes (t.lane i) g (a.lane n w i) (b.lane n w i) := by
  intro p l hl q hq y y' hy' hout k hk
  obtain ⟨hp, rfl⟩ := getElem?_lane.mp hl
  obtain ⟨hy, rfl⟩ := getElem?_lane.mp hy'
  simp only [isIn, Bool.and_eq_true_iff, decide_eq_true_iff] at hout hk
  obtain ⟨-, hout⟩ := hout
  obtain ⟨hk, hs⟩ := hk
  have hspread : ∀ m, ((Sizes.of n w).spread (Nat.land m (Sizes.of n w).first)).testBit
      (p * rowSize n w + i) = m.testBit (p * n + i) := by
    intro m
    change ((Sizes.of n w).spread (Nat.land m (full (Nat.mul w n)))).testBit _ = _
    rw [testBit_spread land_full_lt hi hp, testBit_land, testBit_full,
      decide_eq_true (lt_first hi hp), Bool.and_true]
  have hq' : ((((Sizes.of n w).spread (Nat.land a.s0 (Sizes.of n w).first)).testBit
      (p * rowSize n w + i)), (((Sizes.of n w).spread (Nat.land a.s1 (Sizes.of n w).first)).testBit
      (p * rowSize n w + i)), (((Sizes.of n w).spread (Nat.land a.s2 (Sizes.of n w).first)).testBit
      (p * rowSize n w + i))) = bitsOf q := by rw [hspread, hspread, hspread]; exact hq
  have hwide : ∀ m, (Nat.mul (Nat.land m (full n)) (Sizes.of n w).rows).testBit
      (p * rowSize n w + i) = m.testBit i := by
    intro m
    rw [testBit_ones land_full_lt hi, testBit_land, testBit_full, decide_eq_true hi,
      decide_eq_true hp, Bool.and_true, Bool.true_and]
  have hat : ∀ (u : Ten ℕ) (r : Bool), ((u.map fun m => Nat.mul (Nat.land m (full n))
      (Sizes.of n w).rows).at q r).testBit (p * rowSize n w + i) = (u.at q r).testBit i := by
    intro u r
    rw [Ten.at_map, hwide]
  have hc : ∀ r, (t.lane i).code q r = ((t.n0.at q r).testBit i, (t.n1.at q r).testBit i,
      (t.n2.at q r).testBit i) := fun r => Tab.code_lane t i q r
  have hw : ∀ r, (t.lane i).w.at q r = (t.w.at q r).testBit i := fun r => Ten.at_map ..
  have hd : ∀ r, (t.lane i).d.at q r = (t.d.at q r).testBit i := fun r => Ten.at_map ..
  unfold badSide at h
  beta_reduce at h
  obtain ⟨h0, h1⟩ := Nat.or_eq_zero_iff.mp h
  have H := testBit_among hq'
  change StepsTo _ _ _ _ _ _ (b.sym.testBit (y * n + i)) _
  unfold StepsTo
  cases hsym : b.sym.testBit (y * n + i) with
  | false =>
    have := of_badStep hi hp hk h0 (reach_of_mem (pick := fun q s => Nat.xor q (Nat.land q s))
      (fun q s j hj => by
        rw [testBit_xor', testBit_land] at hj
        cases hqj : q.testBit j
        · rw [hqj] at hj
          simp at hj
        · rfl) hi hp hy le_rfl hk (fun q s hq hs => by
        rw [testBit_xor', testBit_land, hq, hs, hout, hsym]; rfl) hs)
    rw [(H _).1, (H _).1, (H _).1, (H _).1, (H _).1, hf p hp] at this
    simp only [Tab.wide, Tab.map, hat] at this
    rw [hc, hw, hd]
    exact this
  | true =>
    have := of_badStep hi hp hk h1 (reach_of_mem (pick := Nat.land)
      (fun q s j hj => by
        rw [testBit_land, Bool.and_eq_true_iff] at hj
        exact hj.1) hi hp hy le_rfl hk (fun q s hq hs => by
        rw [testBit_land, hq, hs, hout, hsym]; rfl) hs)
    rw [(H _).2, (H _).2, (H _).2, (H _).2, (H _).2, hf p hp] at this
    simp only [Tab.wide, Tab.map, hat] at this
    rw [hc, hw, hd]
    exact this

theorem of_hitBlank {c : Side} {p m : ℕ} (hi : i < n) (hp : p < w) (hm : m ≤ w)
    (h : (hitBlank (Sizes.of n w) n c m).testBit (p * rowSize n w + i) = true) :
    ∃ k < w, c.blank.testBit (k * n + i) = true ∧
      c.succ.testBit (p * rowSize n w + (k * n + i)) = true := by
  induction m with
  | zero => simp [hitBlank] at h
  | succ m ih =>
    change (Nat.lor (Nat.land (Nat.shiftRight c.succ (Nat.mul m n)) (Nat.mul (Nat.land
      (Nat.shiftRight c.blank (Nat.mul m n)) (full n)) (Sizes.of n w).rows))
      (hitBlank (Sizes.of n w) n c m)).testBit _ = true at h
    rw [testBit_lor, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · rw [testBit_land, testBit_ones land_full_lt hi, testBit_land, testBit_shr, testBit_shr,
        testBit_full, decide_eq_true hi, decide_eq_true hp, Bool.and_true, Bool.true_and,
        Bool.and_eq_true_iff] at h
      refine ⟨m, by omega, h.2, ?_⟩
      rw [← h.1]
      congr 1
      change _ = m * n + (p * rowSize n w + i)
      ring
    · exact ih (by omega) h

theorem blankOK_of_badBlank {c : Side} (hi : i < n) (h : badBlank (Sizes.of n w) n w c = 0) :
    BlankOK (c.lane n w i) := by
  intro p l hl hb
  obtain ⟨hp, rfl⟩ := getElem?_lane.mp hl
  have hspread : ∀ m, ((Sizes.of n w).spread (Nat.land m (Sizes.of n w).first)).testBit
      (p * rowSize n w + i) = m.testBit (p * n + i) := by
    intro m
    change ((Sizes.of n w).spread (Nat.land m (full (Nat.mul w n)))).testBit _ = _
    rw [testBit_spread land_full_lt hi hp, testBit_land, testBit_full,
      decide_eq_true (lt_first hi hp), Bool.and_true]
  have hr : i < rowSize n w := by change i < (w + 1) * n; nlinarith
  have hst : (Sizes.of n w).starts.testBit (p * rowSize n w + i) = true := by
    rw [testBit_starts hr, decide_eq_true hp, decide_eq_true hi]
    rfl
  have h₀ := congrArg (fun m => m.testBit (p * rowSize n w + i)) h
  unfold badBlank at h₀
  simp only [testBit_land, testBit_lor, testBit_xor', hspread, hst, Nat.zero_testBit,
    Bool.true_and, Bool.true_xor] at h₀
  change c.blank.testBit (p * n + i) = true at hb
  rw [hb, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at h₀
  obtain ⟨k, hk, hkb, hks⟩ := of_hitBlank hi hp le_rfl h₀.2
  exact ⟨h₀.1, k, _, mem_lane hk, hkb, by
    change isIn n w i c.succ p k = true
    rw [isIn, hks, decide_eq_true hk]
    rfl⟩

end Matrix

theorem Hard.good_of_labelled {h : Hard} {w : ℕ} {l r : Side} (H : h.labelled w l r = true) :
    h.Good := by
  intro i hi M hM
  unfold labelled at H
  beta_reduce at H
  simp only [Bool.and_eq_true_iff, Nat.beq_eq] at H
  obtain ⟨⟨hw, hs⟩, ⟨hbL, hbR⟩, hcL, hcR⟩ := H
  have hw : 0 < w := by simpa [Nat.blt_eq] using hw
  have hone : (full h.n).testBit i = true := by rw [testBit_full, decide_eq_true hi]
  obtain ⟨h₀, h₁⟩ := Nat.or_eq_zero_iff.mp (show Nat.lor (Nat.xor (full h.n) (Nat.land (full h.n)
    (Nat.land (Nat.land l.blank r.blank) (Nat.land l.out l.s0))))
    (Nat.land (full h.n) (Nat.lor l.s1 l.s2)) = 0 from hs)
  have h₀ := congrArg (fun m => m.testBit i) h₀
  have h₁ := congrArg (fun m => m.testBit i) h₁
  simp only [testBit_land, testBit_lor, testBit_xor', hone, Nat.zero_testBit, Bool.true_and,
    Bool.true_xor, Bool.not_eq_false', Bool.and_eq_true_iff, Bool.or_eq_false_iff] at h₀ h₁
  obtain ⟨⟨hlb, hrb⟩, ho, hs0⟩ := h₀
  have h0 : 0 * h.n + i = i := by omega
  have hr : i < rowSize h.n w := by change i < (w + 1) * h.n; nlinarith
  refine good_of_not_halts (not_halts_of_labels hM (mem_lane hw) (mem_lane hw) ?_ ?_ ?_ ?_
    (blankOK_of_badBlank hi hbL) (blankOK_of_badBlank hi hbR)
    (closes_of_badSide (g := false) hi (fun p _ => Nat.zero_testBit _) hcL)
    (closes_of_badSide (g := true) hi (fun p hp => by
      rw [testBit_starts hr, decide_eq_true hp, decide_eq_true hi]; rfl) hcR))
  · change l.blank.testBit (0 * h.n + i) = true
    rw [h0, hlb]
  · change r.blank.testBit (0 * h.n + i) = true
    rw [h0, hrb]
  · change isIn h.n w i l.out 0 0 = true
    rw [isIn, h0, Nat.zero_mul, Nat.zero_add, ho, decide_eq_true hw]
    rfl
  · change (l.s0.testBit (0 * h.n + i), l.s1.testBit (0 * h.n + i),
      l.s2.testBit (0 * h.n + i)) = _
    rw [h0, hs0, h₁.1, h₁.2]

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
