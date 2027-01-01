/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate

/-!
# Drawing the switches

The two lanes of a switch have separate positions. Only the nonsatisfying lane
continues to another switch, entering its chosen lane. Thus the lanes form paths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

open Role

variable {S : Type} {W : Wiring S}

private def Follows (W : Wiring S) (b : S → Bool) (x y : S × Bool) : Prop :=
  x.2 = W.bad x.1 ∧ W.step x.1 = y.1 ∧ b y.1 = y.2

-- Give each terminal lane a block. In that block a lane's offset from the right
-- is its distance to the terminal. Two spare positions separate different blocks.
private theorem number [Finite S] {b : S → Bool} (h : Breaks W b) :
    ∃ f : S × Bool → ℕ, Function.Injective f ∧
      ∀ x y, f x + 1 = f y ↔ Follows W b x y := by
  classical
  let _ := Fintype.ofFinite S
  let next (x : S × Bool) := (W.step x.1, b (W.step x.1))
  let good (x : S × Bool) := x.2 ≠ W.bad x.1
  have reach (x : S × Bool) : ∃ n, good (next^[n] x) := by
    let K : Set S := {s | ∃ n : ℕ, next^[n+1] x = (s, b s)}
    have hx : W.step x.1 ∈ K := ⟨0, rfl⟩
    obtain ⟨s, ⟨n, hn⟩, hs⟩ := h K ⟨_, hx⟩ (by
      rintro s ⟨m, hm⟩
      exact ⟨m+1, by rw [Function.iterate_succ_apply', hm]⟩)
    exact ⟨n+1, by rw [hn]; exact hs⟩
  let r (x : S × Bool) := Nat.find (reach x)
  let stop (x : S × Bool) := next^[r x] x
  have pos (x) : 0 < r x ↔ x.2 = W.bad x.1 := by
    simp only [r, Nat.find_pos, Function.iterate_zero_apply, good, not_not]
  have step (x) (hx : 0 < r x) : r x = r (next x) + 1 := by
    exact Nat.find_comp_succ (reach x) (reach (next x)) ((Nat.find_pos _).mp hx)
  have same (x) (hx : 0 < r x) : stop x = stop (next x) := by
    simp only [stop, step x hx, Function.iterate_succ_apply]
  have rigid (n : ℕ) (x y) (hx : r x = n) (hy : r y = n) (he : stop x = stop y) : x = y := by
    induction n generalizing x y with
    | zero => simpa [stop, hx, hy] using he
    | succ n ih =>
      have px : 0 < r x := by omega
      have py : 0 < r y := by omega
      have hxy : next x = next y := ih _ _ (by have := step x px; omega)
        (by have := step y py; omega) (by rwa [← same x px, ← same y py])
      have hfst := W.step.injective (congrArg Prod.fst hxy)
      exact Prod.ext hfst (by rw [(pos x).mp px, (pos y).mp py, hfst])
  let m := Finset.univ.sup r + 2
  have bound (x) : r x + 1 < m := by
    have hmax : r x ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ x)
    unfold m
    omega
  let e := Fintype.equivFin (S × Bool)
  let block (x) := m * (e (stop x)).val
  let f (x) := block x + (m - r x)
  have close (x y) (lo : f x ≤ f y) (hi : f y ≤ f x + 1) : stop x = stop y := by
    have bx := bound x
    have by' := bound y
    have sep (u v) (hu : e (stop u) < e (stop v)) : block u + m ≤ block v := by
      simpa only [block, Nat.mul_succ] using Nat.mul_le_mul_left m (show
        (e (stop u)).val + 1 ≤ (e (stop v)).val from hu)
    unfold f at lo hi
    rcases lt_trichotomy (e (stop x)) (e (stop y)) with hlt | heq | hgt
    · have := sep x y hlt; omega
    · exact e.injective heq
    · have := sep y x hgt; omega
  have inj : Function.Injective f := by
    intro x y he
    have hstop := close x y he.le (by omega)
    have hb : block x = block y := by unfold block; rw [hstop]
    have hx := bound x
    have hy := bound y
    unfold f at he
    exact rigid (r x) x y rfl (by omega) hstop
  have jump (x) (hx : 0 < r x) : f x + 1 = f (next x) := by
    have hb : block x = block (next x) := by unfold block; rw [same x hx]
    have hr := step x hx
    have hu := bound x
    unfold f
    omega
  refine ⟨f, inj, fun x y => ⟨fun he => ?_, fun hy => ?_⟩⟩
  · have hstop := close x y (by omega) he.ge
    have hb : block x = block y := by unfold block; rw [hstop]
    have px : 0 < r x := by unfold f at he; omega
    have hxy := inj ((jump x px).symm.trans he)
    subst y
    exact ⟨(pos x).mp px, rfl, rfl⟩
  · obtain ⟨hx, hy, hb⟩ := hy
    have hxy : next x = y := Prod.ext hy (by change b (W.step x.1) = _; rwa [hy])
    rw [jump x ((pos x).mpr hx), hxy]

private abbrev Spot (S : Type) := (S × Bool) × ℕ

private def point (W : Wiring S) (b : S → Bool) (s : S) : (r : Role) → Fin (slots r) → Spot S
  | input, _ => ((s, b s), 0)
  | spare, _ => ((s, !b s), 0)
  | pivot, i => ((s, decide (i.val = 0)), 16)
  | joint, i => if i.val = 0 then ((s, true), 32) else ((W.var s, false), 32)
  | out c, _ => ((s, c), 48)
  | mark c, _ => ((s, c), 35)
  | tag, i => if i.val = 0 then ((s, b s), if b s then 14 else 11)
      else ((W.var s, b (W.var s)), if b (W.var s) then 11 else 14)

-- A second description, from the point of view of a single lane. The marker serving
-- the chosen direction is three units closer to the junction than the other marker.
private inductive Stamp (W : Wiring S) (b : S → Bool) : S × Role → Spot S → Prop
  | start (s) : Stamp W b (s, input) ((s, b s), 0)
  | extra (s) : Stamp W b (s, spare) ((s, !b s), 0)
  | turn (s c) : Stamp W b (s, pivot) ((s, c), 16)
  | meet (s c) : Stamp W b (port W s c, joint) ((s, c), 32)
  | stop (s c) : Stamp W b (s, out c) ((s, c), 48)
  | hard (s c) : Stamp W b (s, mark c) ((s, c), 35)
  | soft (s c) : Stamp W b (port W s c, tag) ((s, b s), if b s = c then 14 else 11)

private theorem stamp_point (W : Wiring S) (b : S → Bool) (s : S) (r : Role)
    (i : Fin (slots r)) : Stamp W b (s, r) (point W b s r i) := by
  cases r with
  | input => exact .start s
  | spare => exact .extra s
  | pivot => exact .turn s _
  | joint =>
    simp only [point]
    split
    · exact .meet s true
    · simpa [port] using Stamp.meet (W := W) (b := b) (W.var s) false
  | mark c => exact .hard s c
  | out c => exact .stop s c
  | tag =>
    simp only [point]
    split
    · exact .soft s true
    · cases h : b (W.var s) <;>
        simpa [port, h] using Stamp.soft (W := W) (b := b) (W.var s) false

private theorem Stamp.point_eq {b : S → Bool} {v : S × Role} {p : Spot S}
    (h : Stamp W b v p) : ∃ i, point W b v.1 v.2 i = p := by
  cases h with
  | start s | extra s | stop s c | hard s c => exact ⟨(0 : Fin 1), rfl⟩
  | turn s c => cases c <;> first | exact ⟨(1 : Fin 2), rfl⟩ | exact ⟨(0 : Fin 2), rfl⟩
  | meet s c =>
    cases c
    · exact ⟨(1 : Fin 2), by simp [point, port]⟩
    · exact ⟨(0 : Fin 2), rfl⟩
  | soft s c =>
    cases c
    · exact ⟨(1 : Fin 2), by cases h : b s <;> simp [point, port, h]⟩
    · exact ⟨(0 : Fin 2), rfl⟩

private def coord (f : S × Bool → ℕ) (p : Spot S) : ℕ := 64 * f p.1 + p.2

private theorem Stamp.range {b : S → Bool} {v : S × Role} {p : Spot S} (h : Stamp W b v p) :
    p.2 ≤ 48 ∧ (p.2 ≥ 44 → v = (p.1.1, out p.1.2)) ∧
      (p.2 ≤ 4 → (v = (p.1.1, input) ∧ p.1.2 = b p.1.1) ∨
        (v = (p.1.1, spare) ∧ p.1.2 = !b p.1.1)) := by
  cases h <;> simp
  split <;> simp

private theorem point_apart (W : Wiring S) (b : S → Bool) {f : S × Bool → ℕ}
    (hi : Function.Injective f) (s : S) (r : Role) (i j : Fin (slots r))
    (h : Near (coord f (point W b s r i)) (coord f (point W b s r j))) : i = j := by
  have far (x y : S × Bool) (a c : ℕ) (hne : x ≠ y) (ha : 11 ≤ a) (hb : a ≤ 32)
      (hc : 11 ≤ c) (hd : c ≤ 32) : ¬ Near (coord f (x, a)) (coord f (y, c)) := by
    have := hi.ne hne
    simp only [Near, coord]
    norm_cast
    omega
  cases r with
  | input | spare | out _ | mark _ => exact Subsingleton.elim (α := Fin 1) i j
  | pivot =>
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (far _ _ _ _ (by simp) (by decide)
      (by decide) (by decide) (by decide) h).elim
  | joint =>
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (far _ _ _ _ (by simp) (by decide)
      (by decide) (by decide) (by decide) h).elim
  | tag =>
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; apply far _ _ _ _ _ _ _ _ _ h <;>
      first | simp [W.moves, (W.moves s).symm] | (split <;> decide))

private theorem same_lane {b : S → Bool} {x y : S × Role} {p q : Spot S}
    (u : Stamp W b x p) (v : Stamp W b y q) (he : p.1 = q.1)
    (h : p.2 ≤ q.2 + 20) (g : q.2 ≤ p.2 + 20) (hne : x ≠ y) : Edge W x y := by
  cases u <;> cases v <;> simp only [Prod.mk.injEq] at he <;>
    obtain ⟨rfl, hside⟩ := he <;>
    simp only [Edge, wire, Prod.mk.injEq, true_and, and_true, or_false, false_or, or_self,
      eq_self, ne_eq, not_true_eq_false, Nat.reduceAdd] at h g hne hside ⊢
  all_goals try contradiction
  all_goals try subst_vars
  all_goals try split_ifs at *
  all_goals simp [port] at *
  all_goals grind

private theorem next_lane {b : S → Bool} {x y : S × Role} {p q : Spot S}
    (u : Stamp W b x p) (v : Stamp W b y q) {f : S × Bool → ℕ}
    (hf : ∀ x y, f x + 1 = f y ↔ Follows W b x y)
    (he : f p.1 < f q.1) (g : coord f q ≤ coord f p + 20) : Edge W x y := by
  have hp := u.range.1
  unfold coord at g
  obtain ⟨hc, hs, hb⟩ := (hf p.1 q.1).mp (by omega)
  have hx := u.range.2.1 (by omega)
  have hy := (v.range.2.2 (by omega)).resolve_right fun h => by
    have hh := h.2
    rw [← hb] at hh
    exact (Bool.not_ne_self _ hh.symm).elim
  rw [hx, hy.1]
  exact .inl ⟨hc, hs⟩

private theorem touches {b : S → Bool} {x y : S × Role} {p q : Spot S}
    (u : Stamp W b x p) (v : Stamp W b y q) {f : S × Bool → ℕ} (hi : Function.Injective f)
    (hf : ∀ x y, f x + 1 = f y ↔ Follows W b x y)
    (h : Near (coord f p) (coord f q)) (hne : x ≠ y) : Edge W x y := by
  unfold Near at h
  norm_cast at h
  rcases lt_trichotomy (f p.1) (f q.1) with he | he | he
  · exact next_lane u v hf he h.2
  · unfold coord at h
    rw [he] at h
    exact same_lane u v (hi he) (by omega) (by omega) hne
  · exact Or.symm (next_lane v u hf he h.1)

private def Contact (W : Wiring S) (b : S → Bool) (f : S × Bool → ℕ) (x y : S × Role) :=
  ∃ p q, Stamp W b x p ∧ Stamp W b y q ∧ Near (coord f p) (coord f q)

private theorem local_contact {b : S → Bool} {f : S × Bool → ℕ} {x y : S × Role}
    {l : S × Bool} {i j : ℕ} (u : Stamp W b x (l, i)) (v : Stamp W b y (l, j))
    (h : i ≤ j + 20) (g : j ≤ i + 20) : Contact W b f x y := by
  refine ⟨_, _, u, v, ?_⟩
  simp only [Near, coord]
  norm_cast
  omega

private theorem directed_contact {b : S → Bool} (hb : ∀ s, b s = b (W.var s))
    {f : S × Bool → ℕ} (hf : ∀ x y, f x + 1 = f y ↔ Follows W b x y)
    (s t : S) (r r' : Role) (h : wire W s t r r') : Contact W b f (s, r) (t, r') := by
  cases r <;> cases r' <;> simp only [wire] at h
  case pivot.input =>
    subst t
    exact local_contact (.turn s (b s)) (.start s) (by decide) (by decide)
  case pivot.spare =>
    subst t
    exact local_contact (.turn s (!b s)) (.extra s) (by decide) (by decide)
  case pivot.joint =>
    rcases h with rfl | rfl
    · exact local_contact (.turn s true) (.meet s true) (by decide) (by decide)
    · simpa [port] using local_contact (W := W) (b := b) (f := f) (.turn (W.var t) false)
        (.meet (W.var t) false) (by decide) (by decide)
  case out.input c =>
    obtain ⟨hc, hs⟩ := h
    have he := (hf (s, c) (t, b t)).mpr ⟨hc, hs, rfl⟩
    refine ⟨_, _, .stop s c, .start t, ?_⟩
    simp only [Near, coord]
    norm_cast
    omega
  case out.joint c =>
    subst t
    exact local_contact (.stop s c) (.meet s c) (by decide) (by decide)
  case mark.pivot c =>
    subst t
    exact local_contact (.hard s c) (.turn s c) (by decide) (by decide)
  case mark.joint c =>
    subst t
    exact local_contact (.hard s c) (.meet s c) (by decide) (by decide)
  case mark.out c d =>
    obtain ⟨rfl, rfl⟩ := h
    exact local_contact (.hard s c) (.stop s c) (by decide) (by decide)
  case tag.input =>
    rcases h with rfl | rfl
    · exact local_contact (.soft s true) (.start s) (by split <;> decide) (by omega)
    · simpa [port] using local_contact (W := W) (b := b) (f := f) (.soft (W.var s) false)
        (.start (W.var s)) (by split <;> decide) (by omega)
  case tag.pivot =>
    rcases h with rfl | rfl
    · exact local_contact (.soft s true) (.turn s (b s)) (by split <;> decide) (by omega)
    · simpa [port] using local_contact (W := W) (b := b) (f := f) (.soft (W.var s) false)
        (.turn (W.var s) (b (W.var s))) (by split <;> decide) (by omega)
  case tag.joint =>
    subst t
    have aux (u : S) : Contact W b f (port W u (b u), tag) (port W u (b u), joint) :=
      local_contact (.soft u (b u)) (.meet u (b u)) (by simp) (by simp)
    cases he : b s with
    | false => simpa [← hb s, he, port] using aux (W.var s)
    | true => simpa [he, port] using aux s
  case tag.tag =>
    subst t
    simpa [port] using local_contact (W := W) (b := b) (f := f)
      (.soft (W.var s) false) (.soft (W.var s) true) (by split_ifs <;> decide)
        (by split_ifs <;> decide)

private theorem drawLanes (b : S → Bool) (hb : ∀ s, b s = b (W.var s))
    (f : S × Bool → ℕ) (hi : Function.Injective f)
    (hf : ∀ x y, f x + 1 = f y ↔ Follows W b x y) : Nonempty (Realization W) := by
  refine ⟨⟨fun x i => coord f (point W b x.1 x.2 i), fun x => point_apart W b hi x.1 x.2,
    fun {x y} hn {i j} h => touches (stamp_point W b x.1 x.2 i) (stamp_point W b y.1 y.2 j)
      hi hf h hn, ?_⟩⟩
  rintro ⟨s, r⟩ ⟨t, r'⟩ he
  have hc : Contact W b f (s, r) (t, r') := by
    rcases he with he | he
    · exact directed_contact hb hf s t r r' he
    · obtain ⟨p, q, u, v, h⟩ := directed_contact hb hf t s r' r he
      exact ⟨q, p, v, u, h.symm⟩
  obtain ⟨p, q, u, v, h⟩ := hc
  obtain ⟨i, rfl⟩ := u.point_eq
  obtain ⟨j, rfl⟩ := v.point_eq
  exact ⟨i, j, h⟩

/-- On a finite set of switches, consistent choices breaking all clause cycles give a
drawing with the stated piece counts. -/
public theorem realize [Finite S] (h : Accepts W) : Nonempty (Realization W) := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨f, hi, hf⟩ := number h
  exact drawLanes b hb f hi hf

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
