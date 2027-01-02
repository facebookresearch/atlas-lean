/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
import Mathlib.Tactic.IntervalCases

/-!
# Colour profiles of the strips

A lane is represented by the position of the unique change of colour in a list of
five colours. Successive strips share the last and first colour. The two end pins on
alternate sides equate the outer colours of consecutive pairs of strips.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

open Exchange Gate

abbrev Wire := ℕ → Bool
abbrev Triple := Bool × Bool × Bool

def row (w : Wire) (i : ℕ) : Triple := (w (4 * i + 1), w (4 * i + 2), w (4 * i + 3))

def profile (a b : Bool) : Lane → Triple
  | (false, false) => (b, b, b)
  | (false, true) => (a, b, b)
  | (true, false) => (a, a, b)
  | (true, true) => (a, a, a)

-- The centre of a two-edge path may be either neighbour's colour.
def between (a x b : Bool) : Prop := x = a ∨ x = b

def square (a x b y : Bool) : Prop :=
  between a x b ∧ between x b y ∧ between b y a ∧ between y a x

inductive Mode where
  | copy | turn₁ | turn₂ | turn₃ | free₁ | free₃
  deriving DecidableEq

open Mode

def mode : Gate → ℕ → Mode
  | exchange low, _ => turn₁
  | exchange middle, _ => turn₂
  | exchange high, _ => turn₃
  | exchange test, _ => copy
  | mix side en, i => if en i then (if side then free₃ else free₁) else copy

def isTest : Gate → Bool
  | exchange test => true
  | _ => false

def Local (a b : Bool) (x y : Triple) : Mode → Prop
  | copy => y = x
  | turn₁ => square a x.1 x.2.1 y.1 ∧ y.2 = x.2
  | turn₂ => y.1 = x.1 ∧ square x.1 x.2.1 x.2.2 y.2.1 ∧ y.2.2 = x.2.2
  | turn₃ => y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ square x.2.1 x.2.2 b y.2.2
  | free₁ => between a y.1 x.2.1 ∧ y.2 = x.2
  | free₃ => y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ between x.2.1 y.2.2 b

instance instDecidableLocal (a b : Bool) (x y : Triple) (o : Mode) :
    Decidable (Local a b x y o) := by
  cases o <;> unfold Local <;> simp only [square, between] <;> infer_instance

private def permit : Mode → Lane → Lane → Prop
  | turn₁, p, q => q = move low p
  | turn₂, p, q => q = move middle p
  | turn₃, p, q => q = move high p
  | copy, p, q => q = p
  | free₁, p, q => q.1 = p.1 ∧ (q.2 ≠ p.2 → p.1 = false)
  | free₃, p, q => q.1 = p.1 ∧ (q.2 ≠ p.2 → p.1 = true)

private instance instDecidablePermit (o : Mode) (p q : Lane) : Decidable (permit o p q) := by
  cases o <;> unfold permit <;> infer_instance

private theorem local_profile (a b : Bool) (o : Mode) (p : Lane) (y : Triple) :
    Local a b (profile a b p) y o ↔ ∃ q, y = profile a b q ∧ permit o p q := by
  cases o <;> revert a b p y <;> decide +kernel

private theorem profile_inj {a b : Bool} (h : a ≠ b) : Function.Injective (profile a b) := by
  intro p q
  revert a b p q
  decide +kernel

private theorem test_profile (a b : Bool) (p q : Lane) (h : a ≠ b) :
    between (profile a b p).2.2 b (profile b a q).1 ↔ allowed test p q = true := by
  unfold between
  revert a b p q
  decide +kernel

variable {m : ℕ}

def Link (m : ℕ) (g : Gate) (w v : Wire) : Prop :=
  (∀ i ≤ m, v (4 * i) = w (4 * i)) ∧
  (∀ i < m, Local (w (4 * i)) (w (4 * (i + 1))) (row w i) (row v i) (mode g i)) ∧
  (isTest g = true → ∀ i, i + 1 < m →
    between (w (4 * i + 3)) (w (4 * (i + 1))) (w (4 * (i + 1) + 1)))

def Colour (r : Wire) (s : State m) (w : Wire) : Prop :=
  (∀ i ≤ m, w (4 * i) = r i) ∧
  ∀ i : Fin m, row w i = profile (r i) (r (i.val + 1)) (s i)

def Alternates (m : ℕ) (r : Wire) : Prop := ∀ i < m, r i ≠ r (i + 1)

def Caps (m : ℕ) (r : Wire) : Prop := ∀ i, i + 1 < m → r i = r (i + 2)

theorem colour_exists (r : Wire) (s : State m) : ∃ w, Colour r s w := by
  let z := fun i => if h : i < m then profile (r i) (r (i + 1)) (s ⟨i, h⟩)
    else (false, false, false)
  let w := fun y : ℕ => match y % 4 with
    | 0 => r (y / 4)
    | 1 => (z (y / 4)).1
    | 2 => (z (y / 4)).2.1
    | _ => (z (y / 4)).2.2
  refine ⟨w, fun i _ => ?_, fun i => ?_⟩
  · simp [w]
  · have hd (j : ℕ) (hj : j < 4) : (4 * i.val + j) / 4 = i.val := by omega
    have hr (j : ℕ) (hj : j < 4) : (4 * i.val + j) % 4 = j := by omega
    simp [row, w, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hr 1 (by decide),
      hr 2 (by decide), hr 3 (by decide), z]

private theorem permit_step (g : Gate) (s t : State m) :
    Step g s t ↔ (∀ i : Fin m, permit (mode g i) (s i) (t i)) ∧
      (isTest g = true → ∀ i j : Fin m, i.val + 1 = j.val → allowed test (s i) (s j) = true) := by
  cases g with
  | exchange e => cases e <;> simp [Step, mode, permit, funext_iff, isTest, allowed, move]
  | mix side en =>
    simp only [Step, isTest, Bool.false_eq_true, false_implies, and_true]
    apply forall_congr'
    intro i
    cases side <;> cases he : en i <;> simp [mode, permit, he, Prod.ext_iff]

theorem link_out {r w v : Wire} {s : State m} {g : Gate} (hc : Colour r s w)
    (hl : Link m g w v) (hcaps : Caps m r) : ∃ t : State m, Colour r t v ∧
      (Alternates m r → Step g s t) := by
  have hv (i : Fin m) : ∃ q, row v i = profile (r i) (r (i.val + 1)) q ∧
      permit (mode g i) (s i) q := by
    apply (local_profile ..).mp
    rw [← hc.2 i, ← hc.1 i i.isLt.le, ← hc.1 (i.val + 1) i.isLt]
    exact hl.2.1 _ i.isLt
  choose t ht hp using hv
  refine ⟨t, ⟨fun i hi => (hl.1 i hi).trans (hc.1 i hi), ht⟩,
    fun ha => (permit_step ..).mpr ⟨hp, fun hg i j hij => ?_⟩⟩
  have hi : i.val + 1 < m := hij.symm ▸ j.isLt
  have h := hl.2.2 hg _ hi
  change between (row w i).2.2 (w (4 * (i.val + 1))) (row w (i.val + 1)).1 at h
  rw [hc.2 i, hc.1 _ hi.le, hij, hc.2 j, ← hij] at h
  rw [← hcaps _ hi] at h
  exact (test_profile _ _ _ _ (ha _ i.isLt)).mp h

theorem link_in {r w v : Wire} {s t : State m} {g : Gate} (hc : Colour r s w)
    (hd : Colour r t v) (ha : Alternates m r) (hr : Caps m r) (hs : Step g s t) :
    Link m g w v := by
  obtain ⟨hp, hq⟩ := (permit_step ..).mp hs
  refine ⟨fun i hi => (hd.1 _ hi).trans (hc.1 _ hi).symm, fun i hi => ?_, fun hg i hi => ?_⟩
  · rw [hc.1 i hi.le, hc.1 (i + 1) hi, hc.2 ⟨i, hi⟩, hd.2 ⟨i, hi⟩]
    exact (local_profile ..).mpr ⟨_, rfl, hp ⟨i, hi⟩⟩
  · let u : Fin m := ⟨i, by omega⟩
    let z : Fin m := ⟨i + 1, hi⟩
    change between (row w u).2.2 (w (4 * (i + 1))) (row w z).1
    rw [hc.2 u, hc.1 _ hi.le, hc.2 z, show r (z.val + 1) = r i from (hr i hi).symm]
    exact (test_profile _ _ _ _ (ha i u.isLt)).mpr (hq hg u z rfl)

def Trace (m : ℕ) (gs : List Gate) (c : ℕ → Wire) : Prop :=
  ∀ x, ∀ h : x < gs.length, Link m gs[x] (c x) (c (x + 1))

theorem Trace.border {gs : List Gate} {c : ℕ → Wire} (ht : Trace m gs c)
    {i x : ℕ} (hi : i ≤ m) (hx : x ≤ gs.length) : c x (4 * i) = c 0 (4 * i) := by
  induction x with
  | zero => rfl
  | succ x ih => exact ((ht x hx).1 i hi).trans (ih (by omega))

def Pins (m : ℕ) (gs : List Gate) (c : ℕ → Wire) : Prop :=
  (∀ i < m, row (c 0) i = (c 0 (4 * (i + 1)), c 0 (4 * (i + 1)), c 0 (4 * (i + 1)))) ∧
  (∀ i < m, row (c gs.length) i = (c gs.length (4 * i), c gs.length (4 * i), c gs.length (4 * i)))

def Live (m : ℕ) (gs : List Gate) (c : ℕ → Wire) : Prop :=
  ∃ x ≤ gs.length, ∃ y ≤ 4 * m, c x y ≠ c 0 0

def BoardRun (m : ℕ) (gs : List Gate) : Prop :=
  ∃ c, Trace m gs c ∧ Pins m gs c ∧ Caps m (fun i => c 0 (4 * i)) ∧ Live m gs c

private theorem trace_of_run {r : Wire} (ha : Alternates m r) (hr : Caps m r)
    {gs : List Gate} {s t : State m} (hs : Run gs s t) (w : Wire) (hw : Colour r s w) :
    ∃ c, c 0 = w ∧ Trace m gs c ∧ Colour r t (c gs.length) := by
  induction gs generalizing s w with
  | nil =>
    change t = s at hs
    exact ⟨fun _ => w, rfl, fun _ h => by simp at h, hs.symm ▸ hw⟩
  | cons g gs ih =>
    obtain ⟨u, hu, h⟩ := hs
    obtain ⟨v, hv⟩ := colour_exists r u
    obtain ⟨c, rfl, ht, he⟩ := ih h v hv
    refine ⟨fun x => Nat.casesOn x w c, rfl, ?_, he⟩
    rintro (_ | x) hx
    · exact link_in hw hv ha hr hu
    · exact ht x (Nat.lt_of_succ_lt_succ hx)

private theorem decode_trace {r : Wire} {gs : List Gate} (hr : Caps m r)
    {c : ℕ → Wire} (ht : Trace m gs c) {s : State m} (h0 : Colour r s (c 0)) :
    (∀ x ≤ gs.length, ∃ t : State m, Colour r t (c x)) ∧
      ∃ t : State m, Colour r t (c gs.length) ∧ (Alternates m r → Run gs s t) := by
  induction gs generalizing c s with
  | nil =>
    refine ⟨fun x hx => ?_, s, h0, fun _ => rfl⟩
    simp only [List.length_nil, Nat.le_zero] at hx
    subst x
    exact ⟨s, h0⟩
  | cons g gs ih =>
    obtain ⟨u, hv, hs⟩ := link_out h0 (ht 0 (by simp)) hr
    have ht' : Trace m gs (fun x => c (x + 1)) := fun x hx => ht (x + 1) (by simpa)
    obtain ⟨h, t, he, hrun⟩ := ih ht' hv
    refine ⟨?_, t, he, fun ha => ⟨u, hs ha, hrun ha⟩⟩
    rintro (_ | x) hx
    · exact ⟨s, h0⟩
    · exact h x (Nat.le_of_succ_le_succ hx)

private theorem cap_dichotomy {r : Wire} (hr : Caps m r) :
    Alternates m r ∨ ∀ i ≤ m, r i = r 0 := by
  by_cases h : r 0 = r 1
  · right
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => rfl
      | 1 => exact h.symm
      | k + 2 => exact (hr k (by omega)).symm.trans (ih k (by omega) (by omega))
  · left
    intro i hi
    induction i with
    | zero => exact h
    | succ i ih => rw [← hr i hi]; exact (ih (by omega)).symm

private theorem constant_colour {r w : Wire} {s : State m} (h : Colour r s w)
    (hr : ∀ i ≤ m, r i = r 0) {y : ℕ} (hy : y ≤ 4 * m) : w y = r 0 := by
  let i := y / 4
  have hi : i ≤ m := by unfold i; omega
  by_cases he : y = 4 * i
  · rw [he, h.1 _ hi, hr i hi]
  have hi' : i < m := by unfold i at *; omega
  have hw := h.2 ⟨i, hi'⟩
  change row w i = profile (r i) (r (i + 1)) _ at hw
  rw [hr i hi, hr (i + 1) hi'] at hw
  have hh : row w i = (r 0, r 0, r 0) := by
    rw [hw]; rcases s ⟨i, hi'⟩ with ⟨_ | _, _ | _⟩ <;> rfl
  have hz : y = 4 * i + 1 ∨ y = 4 * i + 2 ∨ y = 4 * i + 3 := by unfold i at *; omega
  simp only [row, Prod.mk.injEq] at hh
  rcases hz with h' | h' | h' <;> rw [h']
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem boardRun_iff (hm : 0 < m) (gs : List Gate) :
    BoardRun m gs ↔ Run (m := m) gs (fun _ => (false, false)) (fun _ => (true, true)) := by
  constructor
  · rintro ⟨c, ht, ⟨hp, hq⟩, hr, x, hx, y, hy, hl⟩
    let r := fun i => c 0 (4 * i)
    have hs : Colour (m := m) r (fun _ => (false, false)) (c 0) :=
      ⟨fun _ _ => rfl, fun i => hp i i.isLt⟩
    obtain ⟨h, t, he, hrun⟩ := decode_trace hr ht hs
    rcases cap_dichotomy hr with ha | ha
    · have hf : t = fun _ => (true, true) := by
        funext i
        apply profile_inj (ha i i.isLt)
        rw [← he.2 i, hq i i.isLt, ht.border i.isLt.le (le_refl _)]
        rfl
      rw [← hf]
      exact hrun ha
    · obtain ⟨u, hu⟩ := h x hx
      exact (hl (constant_colour hu ha hy)).elim
  · intro hs
    let r := fun i : ℕ => decide (i % 2 = 1)
    have ha : Alternates m r := by
      intro i _; simp [r]; omega
    have hr : Caps m r := by
      intro i _; simp [r]
    obtain ⟨w, hw⟩ := colour_exists (m := m) r (fun _ => (false, false))
    obtain ⟨c, rfl, ht, he⟩ := trace_of_run ha hr hs w hw
    refine ⟨c, ht, ⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, 0, by omega,
      4, by omega, ?_⟩
    · rw [hw.2 ⟨i, hi⟩, hw.1 _ hi]; rfl
    · rw [he.2 ⟨i, hi⟩, he.1 _ hi.le]; rfl
    · exact (hw.1 i (by omega)).trans ((hr i hi).trans (hw.1 (i + 2) (by omega)).symm)
    · exact fun h => ha 0 hm ((hw.1 0 (by omega)).symm.trans (h.symm.trans (hw.1 1 hm)))

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
