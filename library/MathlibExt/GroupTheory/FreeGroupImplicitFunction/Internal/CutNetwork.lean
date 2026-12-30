/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Graphs with two labels on each edge, and heights in a strip

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

1. Each edge of a directed graph carries two elements of a group. `transport_powers` gives a
   potential on the vertices that relates the two labels of every edge, when at each vertex the two
   labels of every closed walk are powers of one element with the same exponent, in two frames that
   agree at the root.
2. `Track.loops` checks this condition for a graph over a line in which each step reads one of two
   letters or pauses, if the root has time `0` and the two pairs of letters have the same
   commutator.
3. A strip has heights between `-a` and `b`, and its steps change the height by `a` or by `-b`,
   where `a` is prime to `a + b`. `Strip.track` and `Strip.alignment` give such a line.
4. `correct_heights` replaces heights whose steps are only approximate by exact ones.
   `gap_of_approx` checks its arithmetic condition, and `long_match` compares the heights at which
   two copies of one long word start in the strip.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.CutNetwork

section Networks

variable {V H : Type} [Group H]

-- Walks along edges in either direction. Each of the two labels of a walk is the product of the
-- labels of its edges, inverted for the edges taken backwards.
inductive Walk (E : V → V → H → H → Prop) : V → V → H → H → Prop
  | nil (v) : Walk E v v 1 1
  | edge {v w a b} (h : E v w a b) : Walk E v w a b
  | rev {v w a b} (h : Walk E v w a b) : Walk E w v a⁻¹ b⁻¹
  | seq {u v w a b c d} (h : Walk E u v a b) (h' : Walk E v w c d) :
      Walk E u w (a * c) (b * d)

-- Some walk joins `v` to `w`.
private def Linked (E : V → V → H → H → Prop) (v w : V) : Prop :=
  ∃ a b, Walk E v w a b

variable {E : V → V → H → H → Prop} {v w u : V}

private theorem Linked.refl (E : V → V → H → H → Prop) (v : V) : Linked E v v :=
  ⟨_, _, .nil _⟩

private theorem Linked.symm (h : Linked E v w) : Linked E w v := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨_, _, h.rev⟩

private theorem Linked.trans (h : Linked E u v) (h' : Linked E v w) : Linked E u w := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨c, d, h'⟩ := h'
  exact ⟨_, _, h.seq h'⟩

-- If every edge of one graph is a walk of another, so is every walk.
theorem Walk.collapse {F : V → V → H → H → Prop}
    (he : ∀ v w a b, E v w a b → Walk F v w a b) {a b : H} (h : Walk E v w a b) :
    Walk F v w a b := by
  induction h with
  | nil => exact .nil _
  | edge h => exact he _ _ _ _ h
  | rev _ ih => exact ih.rev
  | seq _ _ ih ih' => exact ih.seq ih'

-- A choice of one vertex in each component, which is `root` in the component of `root`.
private theorem anchors (root : V) (E : V → V → H → H → Prop) :
    ∃ f : V → V, f root = root ∧ (∀ v, Linked E (f v) v) ∧
      ∀ v w, Linked E v w → f v = f w := by
  classical
  let choose := fun S : V → Prop => if S root then root else if h : ∃ v, S v then h.choose else root
  have hc (v : V) : Linked E v (choose (Linked E v)) := by
    unfold choose
    split
    · assumption
    · split
      · exact Exists.choose_spec _
      · exact absurd (show ∃ w, Linked E v w from ⟨v, Linked.refl E v⟩) (by assumption)
  refine ⟨fun v => choose (Linked E v), by simp [choose, Linked.refl], fun v => (hc v).symm, ?_⟩
  intro v w hvw
  apply congrArg choose
  funext a
  exact propext ⟨hvw.symm.trans, hvw.trans⟩

-- **Potentials.** If at each vertex some element conjugates the first label of every closed walk to
-- the second, and this element is `1` at the root, then there are elements `P v` with `P root = 1`
-- and `a * P w = P v * b` for every edge from `v` to `w` with labels `a` and `b`.
private theorem transport (root : V) (E : V → V → H → H → Prop)
    (loops : ∀ v, ∃ p : H, (v = root → p = 1) ∧
      ∀ a b, Walk E v v a b → a * p = p * b) :
    ∃ P : V → H, P root = 1 ∧ ∀ v w a b, E v w a b → a * P w = P v * b := by
  obtain ⟨f, hroot, hf, heq⟩ := anchors root E
  choose p hp hloop using loops
  choose x y hxy using (show ∀ v, ∃ x y, Walk E (f v) v x y from hf)
  let P := fun v => (x v)⁻¹ * p (f v) * y v
  refine ⟨P, ?_, ?_⟩
  · have h := hxy root
    rw [hroot] at h
    have he := hloop root _ _ h
    simp only [hp root rfl, mul_one, one_mul] at he
    simp [P, hroot, hp root rfl, he]
  · intro v w a b h
    have hw := hxy w
    have e := heq v w ⟨a, b, .edge h⟩
    rw [← e] at hw
    have hc := hloop (f v) _ _ (((hxy v).seq (.edge h)).seq hw.rev)
    unfold P
    rw [← e]
    calc
      _ = (x v)⁻¹ * (x v * a * (x w)⁻¹ * p (f v)) * y w := by group
      _ = _ := by rw [hc]; group

-- The same when the labels of the closed walks at each vertex are conjugates `x * c ^ n * x⁻¹` and
-- `y * c ^ n * y⁻¹` of powers of one element, with `x = y` at the root.
theorem transport_powers (root : V) (E : V → V → H → H → Prop)
    (loops : ∀ v, ∃ x y c : H, (v = root → x = y) ∧ ∀ a b, Walk E v v a b →
      ∃ n : ℤ, a = x * c ^ n * x⁻¹ ∧ b = y * c ^ n * y⁻¹) :
    ∃ P : V → H, P root = 1 ∧ ∀ v w a b, E v w a b → a * P w = P v * b := by
  apply transport root E
  intro v
  obtain ⟨x, y, c, hroot, he⟩ := loops v
  refine ⟨x * y⁻¹, fun h => by rw [hroot h, mul_inv_cancel], ?_⟩
  intro a b hw
  obtain ⟨n, rfl, rfl⟩ := he a b hw
  group

/-! ### Two alphabets with the same commutator -/

-- The letter `x` or `y`.
def symbol (x y : H) (i : Bool) : H := bif i then y else x

-- The product of the first `n` letters of a two-sided sequence from time `0` on.
private def pos (x y : H) (src : ℤ → Bool) : ℕ → H
  | 0 => 1
  | n + 1 => pos x y src n * symbol x y (src n)

-- The inverse product for the letters before time `-2`, after `y⁻¹ * x⁻¹` for the times `-2` and
-- `-1`.
private def neg (x y : H) (src : ℤ → Bool) : ℕ → H
  | 0 => y⁻¹ * x⁻¹
  | n + 1 => neg x y src n * (symbol x y (src (.negSucc (n + 2))))⁻¹

-- The product of the letters from time `0` to time `n`. For `n ≤ -2` it is the inverse of the
-- product from time `n` to time `0`, with the letters `x` and `y` at the times `-2` and `-1`. At
-- time `-1` it is the inverse of the letter of the lane.
private def frame (x y : H) (src : ℤ → Bool) (b : Bool) : ℤ → H
  | .ofNat n => pos x y src n
  | .negSucc 0 => (symbol x y b)⁻¹
  | .negSucc (n + 1) => neg x y src n

-- The letter read at time `n`. The sequence `src` gives it, except at the times `-2` and `-1`,
-- where the lanes before and after the step decide between `x y` and `y x`.
def direction (src : ℤ → Bool) (s t : Bool) (n : ℤ) :=
  if n = -2 then !t else if n = -1 then s else src n

-- The exponent of the commutator that a step contributes.
private def winding (t : Bool) (n : ℤ) : ℤ := if n = -2 ∧ t = false then -1 else 0

-- A step multiplies the frame by its letter, up to a power of the commutator.
private theorem frame_step (x y : H) (src : ℤ → Bool) (s t : Bool) (n : ℤ) :
    frame x y src s n * symbol x y (direction src s t n) =
      (x⁻¹ * y⁻¹ * x * y) ^ winding t n * frame x y src t (n + 1) := by
  match n with
  | .ofNat k =>
    rw [show Int.ofNat k + 1 = Int.ofNat (k + 1) from rfl]
    simp [frame, pos, direction, winding]
  | .negSucc 0 =>
    rw [show Int.negSucc 0 + 1 = .ofNat 0 by decide]
    simp [frame, pos, direction, winding]
  | .negSucc 1 =>
    rw [show Int.negSucc 1 + 1 = .negSucc 0 by decide]
    cases t <;> simp [frame, neg, direction, symbol, winding, mul_assoc]
  | .negSucc (k + 2) =>
    rw [show Int.negSucc (k + 2) + 1 = .negSucc (k + 1) by omega]
    have h₁ : Int.negSucc (k + 2) ≠ -2 := by omega
    have h₂ : Int.negSucc (k + 2) ≠ -1 := by omega
    simp only [frame, neg, direction, winding, h₁, h₂, ↓reduceIte, false_and, zpow_zero,
      one_mul, inv_mul_cancel_right]

-- If every edge changes two functions on the vertices by the same power of `c`, so does every walk.
private theorem along (E : V → V → H → H → Prop) (A B : V → H) (c : H)
    (he : ∀ v w a b, E v w a b → ∃ n : ℤ, A v * a = c ^ n * A w ∧ B v * b = c ^ n * B w)
    {v w : V} {a b : H} (h : Walk E v w a b) :
    ∃ n : ℤ, A v * a = c ^ n * A w ∧ B v * b = c ^ n * B w := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | edge h => exact he _ _ _ _ h
  | rev h ih =>
    obtain ⟨n, ha, hb⟩ := ih
    refine ⟨-n, ?_, ?_⟩
    · rw [zpow_neg, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← ha, mul_inv_cancel_right]
    · rw [zpow_neg, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hb, mul_inv_cancel_right]
  | seq h h' ih ih' =>
    obtain ⟨m, ha, hb⟩ := ih
    obtain ⟨n, ha', hb'⟩ := ih'
    exact ⟨m + n, by rw [zpow_add, ← mul_assoc, ha, mul_assoc, ha', mul_assoc],
      by rw [zpow_add, ← mul_assoc, hb, mul_assoc, hb', mul_assoc]⟩

-- A map from the vertices to a line with integer times, where each vertex has a lane and carries a
-- two-sided sequence of letters.
structure Track (V : Type) where
  time : V → ℤ
  lane : V → Bool
  src : V → ℤ → Bool

-- An edge that moves one step to the right and reads one letter, `x` or `y` in the first label and
-- `X` or `Y` in the second. The elements `R` change the frame at both ends.
def Track.Edge (T : Track V) (R : V → H) (x y X Y : H) (u v : V) (a b : H) : Prop :=
  let i := direction (T.src u) (T.lane u) (T.lane v) (T.time u)
  T.time v = T.time u + 1 ∧ T.src v = T.src u ∧
    a = (R u)⁻¹ * symbol x y i * R v ∧ b = (R u)⁻¹ * symbol X Y i * R v

-- An edge that stays at the same place and only changes the frame.
def Track.Pause (T : Track V) (R : V → H) (u v : V) (a b : H) : Prop :=
  T.time v = T.time u ∧ T.src v = T.src u ∧ T.lane v = T.lane u ∧
    a = (R u)⁻¹ * R v ∧ b = (R u)⁻¹ * R v

-- Either kind of edge.
def Track.Step (T : Track V) (R : V → H) (x y X Y : H) (u v : V) (a b : H) : Prop :=
  T.Edge R x y X Y u v a b ∨ T.Pause R u v a b

-- If `x, y` and `X, Y` have the same commutator and the root has time `0`, then the labels of the
-- closed walks at each vertex are conjugates of equal powers of one element, with the same
-- conjugating element at the root.
theorem Track.loops (T : Track V) (R : V → H) {x y X Y : H}
    (hxy : x⁻¹ * y⁻¹ * x * y = X⁻¹ * Y⁻¹ * X * Y)
    (E : V → V → H → H → Prop) (he : ∀ v w a b, E v w a b → T.Step R x y X Y v w a b)
    (root : V) (hroot : T.time root = 0) (v : V) :
    ∃ s t c : H, (v = root → s = t) ∧ ∀ a b, Walk E v v a b →
      ∃ n : ℤ, a = s * c ^ n * s⁻¹ ∧ b = t * c ^ n * t⁻¹ := by
  let A := fun v => frame x y (T.src v) (T.lane v) (T.time v) * R v
  let B := fun v => frame X Y (T.src v) (T.lane v) (T.time v) * R v
  let c := x⁻¹ * y⁻¹ * x * y
  have step (u w : V) (a b : H) (hw : E u w a b) :
      ∃ n : ℤ, A u * a = c ^ n * A w ∧ B u * b = c ^ n * B w := by
    rcases he _ _ _ _ hw with h | ⟨ht, hs, hl, rfl, rfl⟩
    case inr => exact ⟨0, by simp [A, B, ht, hs, hl, mul_assoc]⟩
    obtain ⟨ht, hs, rfl, rfl⟩ := h
    refine ⟨winding (T.lane w) (T.time u), ?_, ?_⟩
    · simp only [A, c, ht, hs, mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc, frame_step]
      simp only [mul_assoc]
    · simp only [B, c, hxy, ht, hs, mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc, frame_step]
      simp only [mul_assoc]
  refine ⟨(A v)⁻¹, (B v)⁻¹, c, ?_, fun a b h => ?_⟩
  · rintro rfl
    simp [A, B, hroot, frame, pos]
  · obtain ⟨n, ha, hb⟩ := along E A B c step h
    exact ⟨n, by rw [inv_inv, mul_assoc, ← ha, inv_mul_cancel_left],
      by rw [inv_inv, mul_assoc, ← hb, inv_mul_cancel_left]⟩

/-! ### Strips -/

-- A strip with step sizes `a` and `b`, an inverse `c` of `a` modulo `a + b`, and an origin `g` for
-- the cyclic order of the residues modulo `a + b`.
structure Strip where
  a : ℤ
  b : ℤ
  c : ℤ
  g : ℤ
  ha : 0 < a
  hb : 0 < b
  inv : c * a ≡ 1 [ZMOD a + b]
  hg : 0 < g
  hg' : g < a + b

namespace Strip

variable (S : Strip)

-- The place of the height `h` in the cyclic order, between `-g` and `a + b - g - 1`.
def clock (h : ℤ) := (S.c * h + S.g) % (S.a + S.b) - S.g

-- The height `h` is in the strip and does not have the last place in the cyclic order.
def Fits (h : ℤ) := -S.a ≤ h ∧ h ≤ S.b ∧ S.clock h ≠ S.a + S.b - S.g - 1

private theorem period_pos : 0 < S.a + S.b := add_pos S.ha S.hb

private theorem bounds (h : ℤ) : -S.g ≤ S.clock h ∧ S.clock h < S.a + S.b - S.g := by
  have hn := Int.emod_nonneg (S.c * h + S.g) S.period_pos.ne'
  have hl := Int.emod_lt_of_pos (S.c * h + S.g) S.period_pos
  unfold clock
  omega

private theorem clock_mod (h : ℤ) : S.clock h ≡ S.c * h [ZMOD S.a + S.b] := by
  unfold clock
  simpa only [add_sub_cancel_right] using (Int.mod_modEq (S.c * h + S.g)
    (S.a + S.b)).sub_right S.g

-- Places are determined modulo `a + b`.
private theorem uniq {x y : ℤ} (hx : -S.g ≤ x ∧ x < S.a + S.b - S.g)
    (hy : -S.g ≤ y ∧ y < S.a + S.b - S.g) (he : x ≡ y [ZMOD S.a + S.b]) : x = y := by
  have h := he.add_right S.g
  rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

-- The place determines the height modulo `a + b`.
private theorem residue (h : ℤ) :
    (S.a * S.clock h + S.a) % (S.a + S.b) = (h + S.a) % (S.a + S.b) := by
  have h₁ := (S.clock_mod h).mul_left S.a
  have h₂ : S.a * (S.c * h) ≡ h [ZMOD S.a + S.b] := by
    rw [← mul_assoc, mul_comm S.a S.c]
    simpa only [one_mul] using S.inv.mul_right h
  exact (h₁.trans h₂).add_right _

-- The place `-1` belongs to the two ends of the strip.
private theorem seam {h : ℤ} (hb : S.Fits h) : S.clock h = -1 ↔ h = -S.a ∨ h = S.b := by
  have hg := S.hg
  have hg' := S.hg'
  obtain ⟨h₁, h₂, _⟩ := hb
  constructor
  · intro ht
    have hr := S.residue h
    rw [ht, mul_neg_one, neg_add_cancel, Int.zero_emod] at hr
    by_cases hh : h = S.b
    · exact Or.inr hh
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hr
      omega
  · intro hseam
    apply S.uniq (S.bounds h) (by omega)
    apply (S.clock_mod h).trans
    have ha : h ≡ -S.a [ZMOD S.a + S.b] := by
      rcases hseam with rfl | rfl
      · exact Int.ModEq.rfl
      · rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
    apply (ha.mul_left S.c).trans
    rw [mul_neg, Int.neg_modEq_neg]
    exact S.inv

-- A step up by `a` or down by `b` moves one place forward.
private theorem advance {h k : ℤ} (hb : S.Fits h) (he : k = h + S.a ∨ k = h - S.b) :
    S.clock k = S.clock h + 1 := by
  have hc : k ≡ h + S.a [ZMOD S.a + S.b] := by
    rcases he with rfl | rfl
    · exact Int.ModEq.rfl
    · exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  have hi : S.c * k ≡ S.c * h + 1 [ZMOD S.a + S.b] := by
    apply (hc.mul_left S.c).trans
    rw [mul_add]
    exact S.inv.add_left _
  have hne := hb.2.2
  have hlim := S.bounds h
  exact S.uniq (S.bounds k) (by omega)
    ((S.clock_mod k).trans (hi.trans ((S.clock_mod h).add_right 1).symm))

-- The heights `f` give a map to a line: the time is the place, the lane tells whether the height is
-- the upper end, and the letters come from the residues.
def track (f : V → ℤ) : Track V where
  time v := S.clock (f v)
  lane v := decide (f v = S.b)
  src _ t := decide (S.b < (S.a * t + S.a) % (S.a + S.b))

-- The height `0` has time `0`.
theorem time_zero {f : V → ℤ} {o : V} (ho : f o = 0) : (S.track f).time o = 0 := by
  simp [track, clock, ho, Int.emod_eq_of_lt S.hg.le S.hg']

-- A step up by `a` reads the letter `x` (`i = false`), and a step down by `b` reads `y`
-- (`i = true`).
theorem alignment {f : V → ℤ} {u v : V} {i : Bool} (hu : S.Fits (f u)) (hv : S.Fits (f v))
    (he : f v = bif i then f u - S.b else f u + S.a) :
    let T := S.track f
    T.time v = T.time u + 1 ∧ direction (T.src u) (T.lane u) (T.lane v) (T.time u) = i := by
  have ht : S.clock (f v) = S.clock (f u) + 1 :=
    S.advance hu (by
      cases i
      · exact Or.inl he
      · exact Or.inr he)
  refine ⟨ht, ?_⟩
  have ha := S.ha
  have hb := S.hb
  have h₀ := S.seam hu
  have h₁ := S.seam hv
  have hlu := hu.1
  have hhu := hu.2.1
  have hlv := hv.1
  have hhv := hv.2.1
  simp only [track, direction, S.residue]
  by_cases h₂ : S.clock (f u) = -2
  · rw [ite_eq_left h₂]
    cases i <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp <;> omega
  rw [ite_eq_right h₂]
  by_cases h₃ : S.clock (f u) = -1
  · rw [ite_eq_left h₃]
    cases i <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp <;> omega
  rw [ite_eq_right h₃, Int.emod_eq_of_lt (by omega) (by omega)]
  cases i <;> simp only [Bool.cond_true, Bool.cond_false] at he <;> simp <;> omega

end Strip

end Networks

/-! ### Exact heights from approximate ones -/

section Heights

variable {V : Type} [Fintype V]

-- The difference `y - x` is a combination of `a` and `b` with coefficients of total size at most
-- `n`, up to an error `n * e`.
private def Close (a b e : ℤ) (x y : ℤ) (n : ℕ) : Prop :=
  ∃ i j : ℤ, |i| + |j| ≤ n ∧ |y - x - (i * a + j * b)| ≤ n * e

private theorem close_add {a b e x y z : ℤ} {m n : ℕ}
    (h : Close a b e x y m) (h' : Close a b e y z n) : Close a b e x z (m + n) := by
  obtain ⟨i, j, h₁, h₂⟩ := h
  obtain ⟨k, l, h₃, h₄⟩ := h'
  refine ⟨i + k, j + l, ?_, ?_⟩
  · have := abs_add_le i k
    have := abs_add_le j l
    omega
  · rw [show z - x - ((i + k) * a + (j + l) * b) =
        (y - x - (i * a + j * b)) + (z - y - (k * a + l * b)) by ring,
      Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₂ h₄)

-- The vertices reached from `u` by `n` close steps. A step may stay at its vertex if `0 ≤ e`.
private noncomputable def Clusters (a b e : ℤ) (f : V → ℤ) (u : V) : ℕ → Finset V := by
  classical
  exact Nat.rec {u} fun _ S => Finset.univ.filter fun w => ∃ v ∈ S, Close a b e (f v) (f w) 1

-- A set that contains `u`, is closed under close steps, and in which all heights differ from that
-- of `u` by short combinations, up to a small error.
private theorem reaches {a b e : ℤ} (he : 0 ≤ e) (f : V → ℤ) (u : V) :
    ∃ S : Finset V, u ∈ S ∧ (∀ v ∈ S, ∀ w, Close a b e (f v) (f w) 1 → w ∈ S) ∧
      ∀ v ∈ S, Close a b e (f u) (f v) (Fintype.card V) := by
  classical
  let C := Clusters a b e f u
  have hc (v : V) : Close a b e (f v) (f v) 1 := ⟨0, 0, by simp, by simpa using he⟩
  have mem (n : ℕ) (v : V) : v ∈ C (n + 1) ↔ ∃ w ∈ C n, Close a b e (f w) (f v) 1 := by
    simp [C, Clusters]
  have inc (n : ℕ) : C n ⊆ C (n + 1) := fun v hv => (mem n v).mpr ⟨v, hv, hc v⟩
  have hu (n : ℕ) : u ∈ C n := by
    induction n with
    | zero => exact Finset.mem_singleton_self _
    | succ n ih => exact inc n ih
  have hfix : ∃ n ≤ Fintype.card V, C (n + 1) ⊆ C n := by
    by_contra! hh
    have big (n : ℕ) (hn : n ≤ Fintype.card V) : n < (C n).card := by
      induction n with
      | zero => exact Finset.card_pos.mpr ⟨_, hu 0⟩
      | succ n ih =>
        have hlt := Finset.card_lt_card (show C n ⊂ C (n + 1) from ⟨inc n, hh n (by omega)⟩)
        exact lt_of_le_of_lt (ih (by omega)) hlt
    exact (Nat.not_lt_of_ge (Finset.card_le_univ _)) (big _ le_rfl)
  obtain ⟨n, hn, hs⟩ := hfix
  refine ⟨C n, hu n, fun v hv w hw => hs ((mem n w).mpr ⟨v, hv, hw⟩), ?_⟩
  have hdist (k : ℕ) (v : V) (hv : v ∈ C k) : Close a b e (f u) (f v) k := by
    induction k generalizing v with
    | zero =>
      obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨0, 0, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, h⟩ := (mem k v).mp hv
      exact close_add (ih w hw) h
  intro v hv
  obtain ⟨i, j, hj, h⟩ := hdist n v hv
  exact ⟨i, j, by omega, h.trans (Int.mul_le_mul_of_nonneg_right (by omega) he)⟩

-- Two vertices are linked by a chain of close steps.
private def LinkedH (a b e : ℤ) (f : V → ℤ) :=
  Relation.EqvGen (fun u v => Close a b e (f u) (f v) 1)

-- Linked heights differ by a short combination, up to a small error.
private theorem close_linked {a b e : ℤ} (he : 0 ≤ e) {f : V → ℤ} {u v : V}
    (h : LinkedH a b e f u v) : Close a b e (f u) (f v) (Fintype.card V) := by
  obtain ⟨S, hu, hs, hc⟩ := reaches (a := a) (b := b) he f u
  have hsym {x y : ℤ} (h : Close a b e x y 1) : Close a b e y x 1 := by
    obtain ⟨i, j, hi, hj⟩ := h
    refine ⟨-i, -j, by simpa, ?_⟩
    rw [show x - y - (-i * a + -j * b) = -(y - x - (i * a + j * b)) by ring, abs_neg]
    exact hj
  have hm (v w : V) (h : LinkedH a b e f v w) : v ∈ S ↔ w ∈ S := by
    induction h with
    | rel v w h => exact ⟨fun hv => hs v hv w h, fun hw => hs w hw v (hsym h)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hc v ((hm _ _ h).mp hu)

-- A choice of a lowest vertex in each component, except that the component of `o` gets `o`.
omit [Fintype V] in
private theorem representative [Finite V] {a b e : ℤ} (f : V → ℤ) (o : V) :
    ∃ r : V → V, (∀ v, LinkedH a b e f (r v) v) ∧
      (∀ u v, LinkedH a b e f u v → r u = r v) ∧
      (∀ v, r v = o ∨ f (r v) ≤ f v) ∧ r o = o := by
  classical
  let _ := Fintype.ofFinite V
  let L := LinkedH a b e f
  let C := fun v => Finset.univ.filter (L v)
  have mem (v w : V) : w ∈ C v ↔ L v w := by simp [C]
  have nonempty (v : V) : (C v).Nonempty := ⟨v, (mem v v).mpr (.refl v)⟩
  let pick := fun t : Finset V => if o ∈ t then o else
    if ht : t.Nonempty then (Finset.exists_min_image t f ht).choose else o
  have hs (v : V) : pick (C v) ∈ C v ∧ (pick (C v) = o ∨ f (pick (C v)) ≤ f v) := by
    have hmin := (Finset.exists_min_image (C v) f (nonempty v)).choose_spec
    unfold pick
    split
    · exact ⟨by assumption, Or.inl rfl⟩
    · rw [dite_eq_left (nonempty v)]
      exact ⟨hmin.1, Or.inr (hmin.2 v ((mem v v).mpr (.refl v)))⟩
  refine ⟨fun v => pick (C v), fun v => .symm _ _ ((mem v _).mp (hs v).1), ?_,
    fun v => (hs v).2, ?_⟩
  · intro u v h
    apply congrArg pick
    ext w
    rw [mem, mem]
    exact ⟨fun hu => .trans _ _ _ (.symm _ _ h) hu, fun hv => .trans _ _ _ h hv⟩
  · exact ite_eq_left ((mem o o).mpr (.refl o))

-- Combinations of `a` and `b` with small coefficients are zero as soon as they are close to zero.
def Gap (a b e : ℤ) (n : ℕ) : Prop :=
  ∀ i j : ℤ, |i| + |j| ≤ 2 * (n : ℤ) + 2 →
    |i * a + j * b| ≤ (2 * (n : ℤ) + 2) * e → i * a + j * b = 0

-- **Exact heights.** Let the heights `f` lie in the strip, with `f o = 0`. If `Gap` holds, then
-- there are heights `g` in the strip, with `g o = 0`, in which every difference that was a
-- combination of `a` and `b` with coefficients of total size at most one up to an error `e` is
-- exactly this combination.
theorem correct_heights {a b e : ℤ} (he : 0 ≤ e) (gap : Gap a b e (Fintype.card V))
    (f : V → ℤ) (o : V) (ho : f o = 0) (hb : ∀ v, -a ≤ f v ∧ f v ≤ b) :
    ∃ g : V → ℤ, g o = 0 ∧ (∀ v, -a ≤ g v ∧ g v ≤ b) ∧
      ∀ u v : V, ∀ i j : ℤ, |i| + |j| ≤ 1 → |f v - f u - (i * a + j * b)| ≤ e →
        g v = g u + (i * a + j * b) := by
  classical
  obtain ⟨r, hr, hsame, hmin, hroot⟩ := representative (a := a) (b := b) (e := e) f o
  choose i j hlen herr using fun v => close_linked he (hr v)
  let δ := fun v => i v * a + j v * b
  let init := fun u => if u = o then 0 else -a
  have bound (v : V) : |f v - f (r v) - δ v| ≤ (Fintype.card V : ℤ) * e := herr v
  have near (x y : ℤ) (hl : |x| + |y| ≤ 2 * (Fintype.card V : ℤ) + 2)
      (hu : |x * a + y * b| ≤ 2 * ((Fintype.card V : ℤ) * e) + 2 * e) : x * a + y * b = 0 :=
    gap x y hl (by rwa [add_mul, mul_assoc])
  have he' : 0 ≤ (Fintype.card V : ℤ) * e := Int.mul_nonneg (by omega) he
  have hz : δ o = 0 := by
    have h := bound o
    rw [hroot, sub_self, zero_sub, abs_neg] at h
    apply near
    · have hl := hlen o
      omega
    · change |δ o| ≤ _
      omega
  refine ⟨fun v => init (r v) + δ v, by simp [hroot, init, hz], ?_, ?_⟩
  · intro v
    dsimp only
    have hv := abs_le.mp (bound v)
    have hl := hlen v
    have hone : |(1 : ℤ)| = 1 := by decide
    have hfv := hb v
    have hfr := hb (r v)
    by_cases ho' : r v = o
    · rw [ho', ho] at hv
      rw [ho', show init o = 0 by simp [init], zero_add]
      constructor
      · by_contra! h
        have h₁ : (i v + 1) * a + j v * b = δ v + a := by unfold δ; ring
        have h₂ := near (i v + 1) (j v) (by have := abs_add_le (i v) 1; omega)
          (by rw [h₁, abs_le]; omega)
        omega
      · by_contra! h
        have h₁ : i v * a + (j v - 1) * b = δ v - b := by unfold δ; ring
        have h₂ := near (i v) (j v - 1) (by have := abs_sub (j v) 1; omega)
          (by rw [h₁, abs_le]; omega)
        omega
    · have hle := (hmin v).resolve_left ho'
      rw [show init (r v) = -a by simp [init, ho']]
      constructor
      · by_contra! h
        have h₂ : δ v = 0 := near (i v) (j v) (by omega) (by change |δ v| ≤ _; rw [abs_le]; omega)
        omega
      · by_contra! h
        have h₁ : (i v - 1) * a + (j v - 1) * b = δ v - a - b := by unfold δ; ring
        have h₂ := near (i v - 1) (j v - 1)
          (by have := abs_sub (i v) 1; have := abs_sub (j v) 1; omega)
          (by rw [h₁, abs_le]; omega)
        omega
  · intro u v x y hxy h
    dsimp only
    have hr' : r u = r v := hsame u v (.rel _ _ ⟨x, y, by simpa, by simpa⟩)
    have hv := bound v
    have hu := bound u
    rw [hr'] at hu ⊢
    have hl := hlen u
    have hl' := hlen v
    have h₁ : (i v - i u - x) * a + (j v - j u - y) * b =
        δ v - δ u - (x * a + y * b) := by unfold δ; ring
    have h₂ := near (i v - i u - x) (j v - j u - y)
      (by
        have := abs_sub (i v - i u) x
        have := abs_sub (j v - j u) y
        have := abs_sub (i v) (i u)
        have := abs_sub (j v) (j u)
        omega)
      (by rw [h₁, abs_le]; rw [abs_le] at hv hu h; omega)
    omega

-- A function with integer values misses one of the first `card V + 1` natural numbers.
private theorem missing (F : V → ℤ) : ∃ i : Fin (Fintype.card V + 1), ∀ v, F v ≠ i.val := by
  by_contra! h
  choose g hg using h
  have hinj : Function.Injective g := by
    intro i j he
    have hcast := (hg i).symm.trans ((congrArg F he).trans (hg j))
    exact Fin.ext (by exact_mod_cast hcast)
  have hle := Fintype.card_le_of_injective g hinj
  simp at hle

-- Let `a` and `b` be positive, let `c` be an inverse of `a` modulo `a + b`, and let all heights lie
-- between `-a` and `b`. If `a + b` is larger than the number of vertices plus one, then an origin
-- can be chosen for which all heights fit.
theorem exists_strip {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c * a ≡ 1 [ZMOD a + b])
    (hs : (Fintype.card V : ℤ) + 1 < a + b) (f : V → ℤ) (hf : ∀ v, -a ≤ f v ∧ f v ≤ b) :
    ∃ S : Strip, S.a = a ∧ S.b = b ∧ ∀ v, S.Fits (f v) := by
  obtain ⟨i, hi⟩ := missing (fun v => (c * f v) % (a + b))
  let g := a + b - (i.val : ℤ) - 1
  have hg : 0 < g := by unfold g; omega
  have hg' : g < a + b := by unfold g; omega
  let S : Strip := ⟨a, b, c, g, ha, hb, hc, hg, hg'⟩
  refine ⟨S, rfl, rfl, fun v => ⟨(hf v).1, (hf v).2, ?_⟩⟩
  intro he
  have h : S.clock (f v) = (i.val : ℤ) := by
    change S.clock (f v) = a + b - g - 1 at he
    unfold g at he
    omega
  have hm : S.clock (f v) ≡ c * f v [ZMOD a + b] := by
    simpa only [Strip.clock, S, add_sub_cancel_right] using
      (Int.mod_modEq (c * f v + g) (a + b)).sub_right g
  rw [h, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega)] at hm
  exact hi v hm.symm

-- Let `g = q * a - p * (a + b)`, where `p` is prime to `q`. If `q > 2 * n + 2` and
-- `(2 * n + 2) * (q * e + |g|) < a + b`, then `Gap a b e n` holds.
theorem gap_of_approx {a b e q p g : ℤ} {n : ℕ}
    (hq : 2 * (n : ℤ) + 2 < q) (hbez : ∃ u v : ℤ, u * p + v * q = 1)
    (hg : q * a - p * (a + b) = g)
    (hsize : (2 * (n : ℤ) + 2) * (q * e + |g|) < a + b) : Gap a b e n := by
  intro i j hlen hnear
  let T := 2 * (n : ℤ) + 2
  have hq₀ : 0 < q := by omega
  have hl : |i - j| ≤ T := (abs_sub i j).trans hlen
  have hs : |q * (i * a + j * b) - (i - j) * g| < a + b := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul, abs_of_pos hq₀]
    apply lt_of_le_of_lt _ hsize
    calc
      _ ≤ q * (T * e) + T * |g| := add_le_add (mul_le_mul_of_nonneg_left hnear hq₀.le)
        (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
      _ = _ := by unfold T; ring
  have equation : q * (i * a + j * b) - (i - j) * g = (a + b) * ((i - j) * p + j * q) := by
    rw [← hg]; ring
  have hzero := Int.eq_zero_of_abs_lt_dvd (show a + b ∣ _ from ⟨_, equation⟩) hs
  have hp : 0 < a + b := (abs_nonneg _).trans_lt hs
  rw [equation] at hzero
  have hd := (mul_eq_zero.mp hzero).resolve_left hp.ne'
  obtain ⟨u, v, hbez⟩ := hbez
  have hdiv : q ∣ i - j := by
    refine ⟨v * (i - j) - u * j, ?_⟩
    calc
      i - j = (i - j) * (u * p + v * q) - u * ((i - j) * p + j * q) := by
        rw [hbez, hd]; ring
      _ = _ := by ring
  have heq := Int.eq_zero_of_abs_lt_dvd hdiv (hl.trans_lt hq)
  rw [← equation, heq, zero_mul, sub_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hq₀.ne'

-- Let `q * a` be `g` modulo `a + b`, and let a word of `m * q` steps, with `m * |g| ≥ a + b`, stay
-- in the strip from the heights `x` and `y`. Then `x` and `y` differ by at most `|g|`.
theorem long_match {a b g : ℤ} {m q : ℕ} (hg : (q : ℤ) * a ≡ g [ZMOD a + b])
    (hm : a + b ≤ (m : ℤ) * |g|) {x y : ℤ} (F : ℕ → ℤ) (h₀ : F 0 = 0)
    (hstep : ∀ j < m * q, F (j + 1) = F j + a ∨ F (j + 1) = F j - b)
    (hx : ∀ j ≤ m * q, -a ≤ x + F j ∧ x + F j ≤ b)
    (hy : ∀ j ≤ m * q, -a ≤ y + F j ∧ y + F j ≤ b) : |x - y| ≤ |g| := by
  by_contra! hbad
  have hsep (j k : ℕ) (hj : j ≤ m * q) (hk : k ≤ m * q) :
      |F j - F k| + |g| < a + b := by
    have hxj := hx j hj
    have hxk := hx k hk
    have hyj := hy j hj
    have hyk := hy k hk
    rw [← lt_sub_iff_add_lt, abs_lt]
    rcases lt_or_ge (x - y) 0 with h | h
    · rw [abs_of_neg h] at hbad
      omega
    · rw [abs_of_nonneg h] at hbad
      omega
  have hmod (j : ℕ) (hj : j ≤ m * q) : F j ≡ j * a [ZMOD a + b] := by
    induction j with
    | zero => simp [h₀]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      apply Int.ModEq.trans _ ((ih (by omega)).add_right a)
      rcases hstep j hj with h | h
      · rw [h]
      · rw [h, Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
  have hsample (i : ℕ) (hi : i ≤ m) : F (i * q) ≡ i * g [ZMOD a + b] := by
    apply (hmod _ (Nat.mul_le_mul_right q hi)).trans
    rw [Nat.cast_mul, mul_assoc]
    exact hg.mul_left _
  have hval (i : ℕ) (hi : i ≤ m) : F (i * q) = i * g := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have h₁ := hsample (i + 1) hi
      have h₂ := hsample i (by omega)
      have h := h₁.sub h₂
      rw [show ((↑(i + 1) : ℤ) * g - ↑i * g) = g by push_cast; ring] at h
      have hd := Int.modEq_iff_dvd.mp h.symm
      have hl := hsep ((i + 1) * q) (i * q) (Nat.mul_le_mul_right q hi)
        (Nat.mul_le_mul_right q (by omega))
      have hz := Int.eq_zero_of_abs_lt_dvd hd ((abs_sub _ _).trans_lt hl)
      rw [ih (by omega)] at hz
      rw [show ((i.succ : ℕ) : ℤ) * g = (i : ℤ) * g + g by push_cast; ring]
      omega
  have hh := hsep (m * q) 0 le_rfl (Nat.zero_le _)
  rw [hval m le_rfl, h₀, sub_zero, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hh
  have := abs_nonneg g
  omega

end Heights

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.CutNetwork
