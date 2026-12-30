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
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeRun
import Mathlib.Tactic

/-!
# The interpreter for the cascade machine is sound
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

open Cslib.BusyBeaver Program

/-! ### Numbers -/

/-- Values for the unknowns of a list. -/
structure Val where
  num : ℕ → ℕ
  zone : ℕ → List ℕ
  rest : List Bool

/-- The number that is stored as `N`. -/
def Val.of (ρ : Val) (N : ℕ) : ℕ := N / 1024 + 2 * if N % 1024 = 0 then 0 else ρ.num (N % 1024)

section Numbers

variable (ρ : Val)

theorem of_add (N j : ℕ) : ρ.of (N + 1024 * j) = ρ.of N + j := by
  unfold Val.of
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left]
  omega

theorem of_sub {N j : ℕ} (h : 1024 * j ≤ N) : ρ.of (N - 1024 * j) + j = ρ.of N := by
  rw [← of_add, Nat.sub_add_cancel h]

theorem of_ge {N j : ℕ} (h : 1024 * j ≤ N) : j ≤ ρ.of N := by
  rw [← of_sub ρ h]
  exact Nat.le_add_left _ _

theorem of_zero : ρ.of 0 = 0 := by simp [Val.of]

theorem of_mul (j : ℕ) : ρ.of (1024 * j) = j := by
  have := of_add ρ 0 j
  rwa [of_zero, Nat.zero_add, Nat.zero_add] at this

theorem of_sum {M N : ℕ} (h : M % 1024 * (N % 1024) = 0) : ρ.of (M + N) = ρ.of M + ρ.of N := by
  rcases Nat.mul_eq_zero.mp h with h | h
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [Nat.add_comm, of_add, of_mul, Nat.add_comm]
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [of_add, of_mul]

theorem par_eq (N : ℕ) : par N = odd (ρ.of N) := by
  unfold Val.of
  rw [odd_add_mul]
  exact Bool.eq_iff_iff.mpr (by simp only [par, odd, Nat.beq_eq, beq_iff_eq]; exact Iff.rfl)

theorem same_eq {M N : ℕ} : same M N = true ↔ odd (ρ.of M) = odd (ρ.of N) := by
  rw [← par_eq, ← par_eq]
  unfold same par
  have h₁ : ∀ n : ℕ, Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 := fun n => Nat.mod_two_eq_zero_or_one n
  rcases h₁ (Nat.div M 1024) with h | h <;> rcases h₁ (Nat.div N 1024) with h' | h' <;>
    rw [h, h'] <;> decide

theorem flip_eq (a : Bool) : flip a = !a := by cases a <;> rfl

end Numbers

theorem pickB_true {γ : Type} (t e : γ) : pickB true t e = t := rfl

theorem pickB_false {γ : Type} (t e : γ) : pickB false t e = e := rfl

/-! ### Rows of static blocks -/

/-- The blocks of a row. -/
def Zone.den (ρ : Val) : Zone → List ℕ
  | .leaf k => [k]
  | .pow n => (List.replicate n [1537, 3075, 72141, 30825, 299]).flatten
  | .node a b => a.den ρ ++ b.den ρ
  | .var i => ρ.zone i

/-- No part of the row is empty. -/
def Zone.Full (ρ : Val) : Zone → Prop
  | .leaf _ => True
  | .pow n => n ≠ 0
  | .node a b => a.Full ρ ∧ b.Full ρ
  | .var i => ρ.zone i ≠ []

/-- No part of the optional row is empty. -/
def FullO (ρ : Val) (r : Option Zone) : Prop := ∀ z ∈ r, Zone.Full ρ z

/-- The blocks of an optional row. -/
def denO (ρ : Val) (r : Option Zone) : List ℕ := (r.map (Zone.den ρ)).getD []

/-- The cells of a row of static blocks in front of `l`. -/
def statCells : List ℕ → List Bool → List Bool
  | [], l => l
  | k :: ks, l => sep (w (2 * k + 3) (statCells ks l))

/-- The cells of the same row after a particle in state `C` has left it. -/
def combCells : List ℕ → List Bool → List Bool
  | [], l => l
  | k :: ks, l => sep (w 1 (mid (w (2 * k + 1) (combCells ks l))))

theorem combCells_append (ks js : List ℕ) (l : List Bool) :
    combCells (ks ++ js) l = combCells ks (combCells js l) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (fun l => sep (w 1 (mid (w (2 * k + 1) l)))) ih

theorem statCells_append (ks js : List ℕ) (l : List Bool) :
    statCells (ks ++ js) l = statCells ks (statCells js l) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (fun l => sep (w (2 * k + 3) l)) ih

section Rows

variable (ρ : Val)

theorem den_optPow (n : ℕ) : denO ρ (optPow n) = (Zone.pow n).den ρ := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem den_optNode (r : Option Zone) (b : Zone) :
    (optNode r b).den ρ = denO ρ r ++ b.den ρ := by cases r <;> rfl

theorem den_optNode' (a : Zone) (r : Option Zone) :
    (optNode' a r).den ρ = a.den ρ ++ denO ρ r := by
  cases r with
  | none => exact (List.append_nil _).symm
  | some r => rfl

theorem fullO_none : FullO ρ none := fun _ h => by simp at h

theorem fullO_some {z : Zone} : FullO ρ (some z) ↔ z.Full ρ := by simp [FullO]

theorem full_optPow (n : ℕ) : FullO ρ (optPow n) := by
  cases n with
  | zero => exact fullO_none ρ
  | succ n => exact (fullO_some ρ).mpr (Nat.succ_ne_zero n)

theorem full_optNode {r : Option Zone} {b : Zone} (hr : FullO ρ r) (hb : b.Full ρ) :
    (optNode r b).Full ρ := by
  cases r with
  | none => exact hb
  | some r => exact ⟨(fullO_some ρ).mp hr, hb⟩

theorem full_optNode' {a : Zone} {r : Option Zone} (ha : a.Full ρ) (hr : FullO ρ r) :
    (optNode' a r).Full ρ := by
  cases r with
  | none => exact ha
  | some r => exact ⟨ha, (fullO_some ρ).mp hr⟩

theorem Zone.Full.den_ne {t : Zone} (h : t.Full ρ) : t.den ρ ≠ [] := by
  induction t with
  | leaf k => exact List.cons_ne_nil _ _
  | pow n =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp [Zone.den, List.replicate_succ]
  | node a b iha _ => exact List.append_ne_nil_of_left_ne_nil (iha h.1) _
  | var i => exact h

theorem popFirst_spec (t : Zone) (f : ℕ → Option Zone → Outcome) :
    popFirst t f = .fail ∨ ∃ k r, popFirst t f = f k r ∧ t.den ρ = k :: denO ρ r ∧
      (t.Full ρ → FullO ρ r) := by
  induction t generalizing f with
  | leaf k => exact .inr ⟨k, none, rfl, rfl, fun _ => fullO_none ρ⟩
  | pow n =>
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      refine .inr ⟨_, _, rfl, ?_, fun _ => (fullO_some ρ).mpr
        (full_optNode' ρ ⟨trivial, trivial, trivial, trivial⟩ (full_optPow ρ _))⟩
      change _ = 1537 :: Zone.den ρ (optNode' _ _)
      rw [den_optNode', Nat.pred_succ, den_optPow]
      simp [Zone.den, List.replicate_succ]
  | node a b iha =>
    rcases iha fun k r => f k (some (optNode r b)) with h | ⟨k, r, h, hd, hf⟩
    · exact .inl h
    · refine .inr ⟨k, _, h, ?_, fun h => (fullO_some ρ).mpr (full_optNode ρ (hf h.1) h.2)⟩
      change _ ++ _ = k :: Zone.den ρ (optNode r b)
      rw [hd, den_optNode, List.cons_append]
  | var i => exact .inl rfl

theorem popLast_spec (t : Zone) (f : ℕ → Option Zone → Outcome) :
    popLast t f = .fail ∨ ∃ k r, popLast t f = f k r ∧ t.den ρ = denO ρ r ++ [k] ∧
      (t.Full ρ → FullO ρ r) := by
  induction t generalizing f with
  | leaf k => exact .inr ⟨k, none, rfl, rfl, fun _ => fullO_none ρ⟩
  | pow n =>
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      refine .inr ⟨_, _, rfl, ?_, fun _ => (fullO_some ρ).mpr
        (full_optNode ρ (full_optPow ρ _) ⟨trivial, trivial, trivial, trivial⟩)⟩
      change _ = Zone.den ρ (optNode _ _) ++ [299]
      rw [den_optNode, Nat.pred_succ, den_optPow]
      simp [Zone.den, List.replicate_succ']
  | node a b _ ihb =>
    rcases ihb fun k r => f k (some (optNode' a r)) with h | ⟨k, r, h, hd, hf⟩
    · exact .inl h
    · refine .inr ⟨k, _, h, ?_, fun h => (fullO_some ρ).mpr (full_optNode' ρ h.1 (hf h.2))⟩
      change _ ++ _ = Zone.den ρ (optNode' a r) ++ [k]
      rw [hd, den_optNode', List.append_assoc]
  | var i => exact .inl rfl

end Rows

/-! ### Lists and outcomes -/

/-- The cells `L` have the form that is described by the items. -/
def Sat (ρ : Val) : Items → List Bool → Prop
  | .hole, L => L = ρ.rest
  | .any, _ => True
  | .blank, L => L = []
  | .stat a x, L => ∃ l, Sat ρ x l ∧ L = sep (w (ρ.of a) l)
  | .digit d c x, L => d ≤ 3 ∧ ∃ l, Sat ρ x l ∧ L = dig d (w (ρ.of c) l)
  | .zone r x, L => r.Full ρ ∧ ∃ l, Sat ρ x l ∧ L = statCells (r.den ρ) l
  | .comb r x, L => r.Full ρ ∧ ∃ l, Sat ρ x l ∧ L = combCells (r.den ρ) l

theorem sat_optZone {ρ : Val} {r : Option Zone} {x : Items} {l : List Bool} (hr : FullO ρ r)
    (h : Sat ρ x l) : Sat ρ (optZone r x) (statCells (denO ρ r) l) := by
  cases r with
  | none => exact h
  | some r => exact ⟨(fullO_some ρ).mp hr, l, h, rfl⟩

theorem sat_optComb {ρ : Val} {r : Option Zone} {x : Items} {l : List Bool} (hr : FullO ρ r)
    (h : Sat ρ x l) : Sat ρ (optComb r x) (combCells (denO ρ r) l) := by
  cases r with
  | none => exact h
  | some r => exact ⟨(fullO_some ρ).mp hr, l, h, rfl⟩

/-- The outcome is right for `t` particles that come over `b` words to `L`. -/
def Spec (ρ : Val) (b t : ℕ) (L : List Bool) : Outcome → Prop
  | .fail => True
  | .done _ b' x => ∃ L', Sat ρ x L' ∧ Runs (odd b) t b L (ρ.of b') L'
  | .wrong _ t' e y => ∃ t₀ b₁ L₁ L', t₀ + t' = t ∧ 1 ≤ t' ∧ Sat ρ y L' ∧
      Runs (odd b) t₀ b L b₁ L₁ ∧ One (!odd b) b₁ (ρ.of e) L₁ L'
  | .used _ t' y => ∃ t₀ b₁ L₁ L', t₀ + t' = t ∧ 1 ≤ t' ∧ Sat ρ y L' ∧
      Runs (odd b) t₀ b L b₁ L₁ ∧ Used b₁ L₁ L'

/-- A runner gives right outcomes. -/
def Sound (ρ : Val) (ih : Runner) : Prop :=
  ∀ h b t x L, 1 ≤ ρ.of b → Sat ρ x L → Spec ρ (ρ.of b) t L (ih h b t x)

section Spec

variable {ρ : Val} {b b₁ s t : ℕ} {L L₁ : List Bool} {o : Outcome}

theorem Spec.after (S : Spec ρ b₁ t L₁ o) (H : Runs (odd b) s b L b₁ L₁) (hp : odd b₁ = odd b) :
    Spec ρ b (s + t) L o := by
  cases o with
  | fail => trivial
  | done _ b' x =>
    obtain ⟨L', h₁, h₂⟩ := S
    exact ⟨L', h₁, H.trans (hp ▸ h₂)⟩
  | wrong _ t' e y =>
    obtain ⟨t₀, b₂, L₂, L', h₁, h₂, h₃, h₄, h₅⟩ := S
    exact ⟨s + t₀, b₂, L₂, L', by omega, h₂, h₃, H.trans (hp ▸ h₄), hp ▸ h₅⟩
  | used _ t' y =>
    obtain ⟨t₀, b₂, L₂, L', h₁, h₂, h₃, h₄, h₅⟩ := S
    exact ⟨s + t₀, b₂, L₂, L', by omega, h₂, h₃, H.trans (hp ▸ h₄), h₅⟩

theorem Spec.next (S : Spec ρ b₁ (Nat.pred t) L₁ o) (ht : 1 ≤ t)
    (H : Runs (odd b) 1 b L b₁ L₁) (hp : odd b₁ = odd b) : Spec ρ b t L o := by
  have := S.after H hp
  rwa [Nat.pred_eq_sub_one, Nat.add_sub_cancel' ht] at this

theorem pick_spec {c : Bool} {u v : Outcome} (h₁ : c = true → Spec ρ b t L u)
    (h₂ : c = false → Spec ρ b t L v) : Spec ρ b t L (pickB c u v) := by
  cases c with
  | false => exact h₂ rfl
  | true => exact h₁ rfl

theorem pick_or_fail {c : Bool} {u : Outcome} (h : c = true → Spec ρ b t L u) :
    Spec ρ b t L (pickB c u .fail) := pick_spec h fun _ => trivial

theorem le_of_ble {m n : ℕ} (h : Nat.ble m n = true) : m ≤ n := Nat.le_of_ble_eq_true h

theorem lt_of_ble {m n : ℕ} (h : Nat.ble m n = false) : n < m := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (not_lt.mp hc)] at h
  exact Bool.noConfusion h

theorem of_one (ρ : Val) : ρ.of 1024 = 1 := of_mul ρ 1

theorem of_two (ρ : Val) : ρ.of 2048 = 2 := of_mul ρ 2

theorem of_three (ρ : Val) : ρ.of 3072 = 3 := of_mul ρ 3

theorem of_add_one (ρ : Val) (N : ℕ) : ρ.of (Nat.add N 1024) = ρ.of N + 1 := of_add ρ N 1

theorem of_add_two (ρ : Val) (N : ℕ) : ρ.of (Nat.add N 2048) = ρ.of N + 2 := of_add ρ N 2

theorem of_add_three (ρ : Val) (N : ℕ) : ρ.of (Nat.add N 3072) = ρ.of N + 3 := of_add ρ N 3

theorem of_sub_one (ρ : Val) {N : ℕ} (h : Nat.ble 1024 N = true) :
    ρ.of N = ρ.of (Nat.sub N 1024) + 1 := (of_sub ρ (j := 1) (le_of_ble h)).symm

theorem of_sub_two (ρ : Val) {N : ℕ} (h : Nat.ble 2048 N = true) :
    ρ.of N = ρ.of (Nat.sub N 2048) + 2 := (of_sub ρ (j := 2) (le_of_ble h)).symm

theorem of_ge_one (ρ : Val) {N : ℕ} (h : Nat.ble 1024 N = true) : 1 ≤ ρ.of N :=
  of_ge ρ (j := 1) (le_of_ble h)

theorem of_ge_three (ρ : Val) {N : ℕ} (h : Nat.ble 3072 N = true) : 3 ≤ ρ.of N :=
  of_ge ρ (j := 3) (le_of_ble h)

theorem sat_stat {x : Items} {l : List Bool} {a n : ℕ} (h : Sat ρ x l) (ha : ρ.of a = n) :
    Sat ρ (.stat a x) (sep (w n l)) := ⟨l, h, by rw [ha]⟩

theorem sat_digit {x : Items} {l : List Bool} {d c n : ℕ} (h : Sat ρ x l) (hd : d ≤ 3)
    (hc : ρ.of c = n) : Sat ρ (.digit d c x) (dig d (w n l)) := ⟨hd, l, h, by rw [hc]⟩

end Spec

theorem not_odd_add_two (b : ℕ) : (!odd (b + 2)) = odd (b + 1) := by
  rw [odd_succ (b + 1), Bool.not_not]

section Steps

variable {ρ : Val} {ih : Runner} {b t t₀ t' h' : ℕ} {h : Hints} {L Y Z V V' : List Bool}
  {y z : Items}

theorem statBad_spec {a e : ℕ} (ht : 1 ≤ t')
    (h₁ : Runs (odd (ρ.of b)) t₀ (ρ.of b) L (ρ.of b) (sep (w (a + 1) Z)))
    (H : One false (a + 1) (ρ.of e) Z Y) (hy : Sat ρ y Y) :
    Spec ρ (ρ.of b) (t₀ + t') L (statBad b h t' e y) := by
  refine pick_spec (fun hb => ?_) fun _ => pick_or_fail fun hb => ?_
  · have hb := of_sub_two ρ hb
    refine ⟨t₀, _, _, _, rfl, ht, sat_stat (sat_digit hy (by omega) rfl) (of_one ρ), h₁, ?_⟩
    rw [hb, not_odd_add_two]
    exact H.static_bad _
  · obtain rfl := Nat.eq_of_beq_eq_true hb
    refine ⟨t₀, _, _, _, rfl, ht, sat_digit hy (by omega) rfl, h₁, ?_⟩
    rw [of_one]
    exact H.static_used

/-- The end of a second arrival at an inner level. -/
theorem turnEnd_spec (hih : Sound ρ ih) {b₀ f e : ℕ} {A : Bool} (hb : ρ.of b = b₀ + 1)
    (ht : 1 ≤ t) (T : Turn b₀ f L V) (H : One A f (ρ.of e) V V') (hy : Sat ρ y V') :
    Spec ρ (ρ.of b) t L (turnEnd ih b t A h e y) := by
  cases A with
  | true =>
    refine pick_or_fail (c := Nat.ble 2048 b) fun h₂ => ?_
    have h₂ := of_sub_two ρ h₂
    obtain rfl : b₀ = ρ.of (Nat.sub b 2048) + 1 := by omega
    refine ⟨0, _, _, _, Nat.zero_add _, ht, sat_stat hy (of_add_one ρ e), .refl _ _ _, ?_⟩
    rw [h₂, not_odd_add_two]
    exact T.good H
  | false =>
    refine pick_spec (c := Nat.ble 3072 b) (fun h₃ => ?_) fun _ => pick_or_fail fun h₂ => ?_
    · have h₂ := of_sub_two ρ (Nat.ble_eq_true_of_le ((le_of_ble h₃).trans' (by omega)))
      have h₃ := of_ge_three ρ h₃
      obtain ⟨b₁, hb₁⟩ : ∃ b₁, ρ.of (Nat.sub b 2048) = b₁ + 1 :=
        Nat.exists_eq_add_of_le' (by omega)
      obtain rfl : b₀ = b₁ + 2 := by omega
      have S := hih h (Nat.sub b 2048) (Nat.pred t) (.stat 1024 (.digit 1 e y)) _ (by omega)
        (sat_stat (sat_digit hy (by omega) rfl) (of_one ρ))
      have R := (T.bad H).runs
      rw [h₂, hb₁]
      rw [hb₁] at S
      exact S.next ht (by rwa [odd_add_two (b₁ + 1)]) (odd_add_two (b₁ + 1)).symm
    · obtain rfl := Nat.eq_of_beq_eq_true h₂
      rw [of_two] at hb ⊢
      obtain rfl : b₀ = 1 := by omega
      exact ⟨0, _, _, _, Nat.zero_add _, ht, sat_digit hy (by omega) rfl, .refl _ _ _, T.used H⟩

/-- A second arrival at an inner level. -/
theorem turn_spec (hih : Sound ρ ih) {b₀ f : ℕ} (hb : ρ.of b = b₀ + 1) (ht : 1 ≤ t)
    (hf : 1 ≤ ρ.of f) (T : Turn b₀ (ρ.of f) L V) (hy : Sat ρ y V) :
    Spec ρ (ρ.of b) t L (turn ih b t f h y) := by
  have S := hih h f 1 y V hf hy
  unfold turn
  generalize ih h f 1 y = o at S ⊢
  cases o with
  | fail => trivial
  | done k a y' =>
    obtain ⟨V', h₁, h₂⟩ := S
    obtain ⟨e, H, he⟩ := h₂.one
    change Spec ρ _ _ _ (turnDone ih b t f k a y')
    refine pick_or_fail (c := Nat.ble 1024 a) fun ha => ?_
    have ha := of_sub_one ρ ha
    have he : e = ρ.of (Nat.sub a 1024) := by omega
    rw [he] at H
    exact turnEnd_spec hih hb ht T (by rwa [par_eq ρ]) h₁
  | wrong k t' e y' =>
    obtain ⟨t₀, b₁, L₁, V', h₁, h₂, h₃, h₄, H⟩ := S
    obtain rfl : t₀ = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h₄
    exact turnEnd_spec hih hb ht T (by rwa [par_eq ρ, flip_eq]) h₃
  | used _ _ _ => trivial

/-- A static block with an odd number of words. -/
theorem statOdd_spec (hih : Sound ρ ih) {a : ℕ} (hb : 1 ≤ ρ.of b) (ha : par a = true)
    (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (sep (w (ρ.of a) Z)) (statOdd ih h b t a z) := by
  have ho : odd (ρ.of a) = true := by rw [← par_eq, ha]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ρ.of a = a₀ + 1 := by
    refine Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
    rw [h0] at ho
    exact absurd ho (by decide)
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  have S := hih h a t z Z (by omega) hz
  unfold statOdd
  generalize ih h a t z = o at S ⊢
  cases o with
  | fail => trivial
  | done k a' z' =>
    obtain ⟨Z', h₁, h₂⟩ := S
    rw [ho, ha₀] at h₂
    refine ⟨_, sat_stat h₁ rfl, ?_⟩
    rw [hb₀, ha₀]
    exact h₂.static b₀
  | wrong k t' e y =>
    obtain ⟨t₀, a₁, Z₁, Y, rfl, h₂, h₃, h₄, H⟩ := S
    rw [ho, ha₀] at h₄
    rw [ho] at H
    obtain ⟨a₂, rfl⟩ := Nat.exists_eq_add_of_le' (h₄.pos (Nat.succ_pos a₀))
    refine statBad_spec h₂ ?_ H h₃
    rw [hb₀, ha₀]
    exact h₄.static b₀
  | used k t' y =>
    obtain ⟨t₀, a₁, Z₁, Y, rfl, h₂, h₃, h₄, H⟩ := S
    rw [ho, ha₀] at h₄
    obtain ⟨a₂, rfl⟩ := Nat.exists_eq_add_of_le' (h₄.pos (Nat.succ_pos a₀))
    refine Spec.after (L₁ := sep (w (a₂ + 1) Z₁)) (b₁ := ρ.of b)
      (turn_spec hih hb₀ h₂ (by rw [of_two]; omega) ?_ h₃) ?_ rfl
    · rw [of_two]
      exact H.turn b₀
    · rw [hb₀, ha₀]
      exact h₄.static b₀

/-- A static block with an even number of words. -/
theorem statEven_spec (hih : Sound ρ ih) {a : ℕ} (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t)
    (ha : par a = false) (ha' : 1 ≤ ρ.of a) (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (sep (w (ρ.of a) Z)) (statEven ih h b t a z) := by
  have ho : odd (ρ.of a) = false := by rw [← par_eq, ha]
  obtain ⟨a₀, ha₀⟩ := Nat.exists_eq_add_of_le' ha'
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  have S := hih h a 1 z Z ha' hz
  unfold statEven
  generalize ih h a 1 z = o at S ⊢
  cases o with
  | fail => trivial
  | done k a' z' =>
    obtain ⟨Z', h₁, h₂⟩ := S
    obtain ⟨e, H, he⟩ := h₂.one
    change Spec ρ _ _ _ (evenDone b t k a' z')
    refine pick_or_fail (c := Nat.ble 1024 a') fun ha' => ?_
    have ha' := of_sub_one ρ ha'
    have he : e = ρ.of (Nat.sub a' 1024) := by omega
    rw [he] at H
    rw [ho, ha₀] at H
    rw [ha₀]
    have := statBad_spec (b := b) (h := k) (y := z') (t₀ := 0) ht (.refl _ _ _) H h₁
    rwa [Nat.zero_add] at this
  | wrong k t' e y =>
    obtain ⟨t₀, a₁, Z₁, Y, h₁, h₂, h₃, h₄, H⟩ := S
    obtain rfl : t₀ = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h₄
    rw [ho, ha₀] at H
    have S := hih k b (Nat.pred t) (.stat (Nat.add e 1024) y) _ hb
      (sat_stat h₃ (of_add_one ρ e))
    have R := (H.static_good b₀).runs
    rw [← hb₀, ← ha₀] at R
    exact S.next ht R rfl
  | used k t' y =>
    obtain ⟨t₀, a₁, Z₁, Y, h₁, h₂, h₃, h₄, H⟩ := S
    obtain rfl : t₀ = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h₄
    rw [ha₀] at H ⊢
    refine turn_spec hih hb₀ ht (by rw [of_two]; omega) ?_ h₃
    rw [of_two]
    exact H.turn b₀

theorem isLeaf_spec {a : ℕ} (h : isLeaf a = true) (l : List Bool) :
    sep (w (ρ.of a) l) = statCells [(a / 1024 - 3) / 2] l := by
  have hpar : ∀ {x y : Bool}, and x y = true → x = true ∧ y = true := by decide
  obtain ⟨h₁, h₂⟩ := hpar h
  obtain ⟨h₂, h₃⟩ := hpar h₂
  have h₁ : a % 1024 = 0 := Nat.eq_of_beq_eq_true h₁
  have h₃ : 1024 * 3 ≤ a := le_of_ble h₃
  have h₂ : a / 1024 % 2 = 1 := Nat.eq_of_beq_eq_true h₂
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h₁
  rw [Nat.mul_div_cancel_left _ (by omega)] at h₂ ⊢
  rw [of_mul]
  change _ = sep (w (2 * ((j - 3) / 2) + 3) l)
  rw [show 2 * ((j - 3) / 2) + 3 = j by omega]

theorem asLeaf_eq (a : ℕ) (f : Zone → Outcome) : asLeaf a f = f (.leaf ((a / 1024 - 3) / 2)) :=
  first_eq _ _

theorem stat_spec (hih : Sound ρ ih) {a : ℕ} {o : Outcome} (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t)
    (hz : Sat ρ (.stat a z) L) : Spec ρ (ρ.of b) t L (stat ih h b t a z o) := by
  obtain ⟨Z, hz, rfl⟩ := hz
  refine pick_spec (fun ha => ?_) fun ha => pick_or_fail fun ha' =>
    statEven_spec hih hb ht ha (of_ge_one ρ ha') hz
  have S := statOdd_spec (h := h) (t := t) hih hb ha hz
  cases z with
  | stat a' y =>
    refine pick_spec (c := and (isLeaf a) (isLeaf a')) (fun hc => ?_) fun _ => S
    have hpar : ∀ {x y : Bool}, and x y = true → x = true ∧ y = true := by decide
    obtain ⟨h₁, h₂⟩ := hpar hc
    obtain ⟨l, hy, rfl⟩ := hz
    rw [asLeaf_eq, asLeaf_eq, isLeaf_spec h₁, isLeaf_spec h₂]
    exact hih h b t (.zone (.node (.leaf _) (.leaf _)) y) _ hb ⟨⟨trivial, trivial⟩, l, hy, rfl⟩
  | zone r' y =>
    refine pick_spec (c := isLeaf a) (fun h₁ => ?_) fun _ => S
    obtain ⟨hr, l, hy, rfl⟩ := hz
    rw [asLeaf_eq, isLeaf_spec h₁]
    exact hih h b t (.zone (.node (.leaf _) r') y) _ hb ⟨⟨trivial, hr⟩, l, hy, rfl⟩
  | hole => exact S
  | any => exact S
  | blank => exact S
  | digit _ _ _ => exact S
  | comb _ _ => exact S

/-! #### Rows of static blocks -/

theorem row_static {a a' : ℕ} (H : Runs true t (a + 1) L a' V) (js : List ℕ) (b : ℕ) :
    Runs (odd (b + 1)) t (b + 1) (statCells js (sep (w (a + 1) L))) (b + 1)
      (statCells js (sep (w a' V))) := by
  induction js generalizing b with
  | nil => exact H.static b
  | cons j js ih =>
    have := ih (2 * j + 2)
    rw [show odd (2 * j + 2 + 1) = true by rw [Nat.add_assoc, Nat.add_comm, odd_add_mul]; rfl]
      at this
    exact this.static b

theorem row_runs {a' k : ℕ} (H : Runs true t 3 L a' V) (js : List ℕ) (b : ℕ) :
    Runs (odd (b + 1)) t (b + 1) (statCells (js ++ [k]) L) (b + 1)
      (statCells js (sep (w (2 * k + a') V))) := by
  have := H.shift k
  rw [Nat.add_comm 3, Nat.add_comm a'] at this
  rw [statCells_append]
  exact row_static this js b

theorem row_bad {a e k : ℕ} (H : One false (a + 1) e L V) (js : List ℕ) (b : ℕ) :
    One (odd (b + 1)) (b + 2) b (statCells js (sep (w (2 * k + (a + 1)) L)))
      (combCells js (sep (w 1 (mid (w (2 * k + e) V))))) := by
  induction js generalizing b with
  | nil =>
    have := H.shift k
    rw [Nat.add_comm (a + 1), Nat.add_comm e] at this
    exact this.static_bad b
  | cons j js ih =>
    have := ih (2 * j + 1)
    rw [show odd (2 * j + 1 + 1) = false by rw [Nat.add_assoc, Nat.add_comm, odd_add_mul]; rfl]
      at this
    exact this.static_bad b

theorem row_used_one {a e : ℕ} (k : ℕ) (H : One false (a + 1) e L V) :
    Used 1 (sep (w (2 * k + (a + 1)) L)) (mid (w (2 * k + e) V)) := by
  have := H.shift k
  rw [Nat.add_comm (a + 1), Nat.add_comm e] at this
  exact this.static_used

theorem row_used {a e k : ℕ} (H : One false (a + 1) e L V) (j : ℕ) (js : List ℕ) :
    Used 1 (statCells (j :: js) (sep (w (2 * k + (a + 1)) L)))
      (mid (w (2 * j + 1) (combCells js (sep (w 1 (mid (w (2 * k + e) V))))))) := by
  have := row_bad (k := k) H js (2 * j + 1)
  rw [show odd (2 * j + 1 + 1) = false by rw [Nat.add_assoc, Nat.add_comm, odd_add_mul]; rfl]
    at this
  exact this.static_used

theorem of_row (ρ : Val) (k f : ℕ) : ρ.of (Nat.add (Nat.mul 2048 k) f) = 2 * k + ρ.of f := by
  have := of_add ρ f (2 * k)
  rw [show 1024 * (2 * k) = 2048 * k by ring, Nat.add_comm, Nat.add_comm (ρ.of f)] at this
  exact this

/-- The outcome for a row when the outcome behind it is known. -/
theorem zoneEnd_spec {r : Zone} {l : List Bool} {o : Outcome} (hr : r.Full ρ) (hb : 1 ≤ ρ.of b)
    (S : Spec ρ 3 t l o) : Spec ρ (ρ.of b) t (statCells (r.den ρ) l) (zoneEnd b r o) := by
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨js, k, hd⟩ : ∃ js k, r.den ρ = js ++ [k] :=
    ⟨_, _, (List.dropLast_append_getLast (hr.den_ne ρ)).symm⟩
  cases o with
  | fail => trivial
  | done h' f x' =>
    obtain ⟨V, h₁, h₂⟩ := S
    change Spec ρ _ _ _ (zoneDone b r h' f x')
    refine pick_spec (c := Nat.beq f 3072) (fun hf => ?_) fun _ => ?_
    · obtain rfl := Nat.eq_of_beq_eq_true hf
      rw [of_three] at h₂
      refine ⟨_, ⟨hr, _, h₁, rfl⟩, ?_⟩
      have := row_runs (k := k) h₂ js b₀
      rw [hb₀, hd]
      rwa [show statCells js (sep (w (2 * k + 3) V)) = statCells (js ++ [k]) V by
        rw [statCells_append]; rfl] at this
    · rcases popLast_spec ρ r fun k r =>
        .done h' b (optZone r (.stat (Nat.add (Nat.mul 2048 k) f) x')) with h | ⟨k', r', h, hd', hf⟩
      · rw [h]; trivial
      · rw [h]
        refine ⟨_, sat_optZone (hf hr) (sat_stat h₁ (of_row ρ k' f)), ?_⟩
        rw [hd', hb₀]
        exact row_runs h₂ (denO ρ r') b₀
  | wrong h' t' e y =>
    obtain ⟨t₀, a₁, L₁, V, rfl, h₂, h₃, h₄, H⟩ := S
    obtain ⟨a₂, rfl⟩ := Nat.exists_eq_add_of_le' (h₄.pos (by omega))
    change Spec ρ _ _ _ (zoneWrong b r h' t' e y)
    refine pick_spec (c := Nat.beq e 1024) (fun he => ?_) fun _ => ?_
    · have R := row_runs (k := k) h₄ js b₀
      obtain rfl := Nat.eq_of_beq_eq_true he
      rw [of_one] at H
      refine pick_spec (c := Nat.ble 2048 b) (fun hb₂ => ?_) fun _ => pick_or_fail fun hb₂ => ?_
      · have hb₂ := of_sub_two ρ hb₂
        refine ⟨t₀, _, _, _, rfl, h₂, ⟨hr, _, h₃, rfl⟩, by rw [hb₀, hd]; exact R, ?_⟩
        rw [← hb₀, hb₂, not_odd_add_two, hd, combCells_append]
        exact row_bad H js _
      · obtain rfl := Nat.eq_of_beq_eq_true hb₂
        rcases popFirst_spec ρ r fun k r =>
          .used h' t' (.digit 1 (Nat.add (Nat.mul 2048 k) 1024) (optComb r y)) with
          h | ⟨k', r', h, hd', hf⟩
        · unfold zoneOut
          rw [h]; trivial
        · unfold zoneOut
          rw [h]
          refine ⟨t₀, _, _, _, rfl, h₂, sat_digit (sat_optComb (hf hr) h₃) (by omega)
            (of_row ρ k' 1024), by rw [hb₀, hd]; exact R, ?_⟩
          rw [← hb₀, of_one]
          have hd'' := hd.symm.trans hd'
          cases js with
          | nil =>
            obtain ⟨rfl, h₀⟩ := List.cons.inj hd''
            rw [← h₀]
            exact row_used_one k H
          | cons j js =>
            obtain ⟨rfl, h₀⟩ := List.cons.inj hd''
            rw [← h₀, show js.append [k] = js ++ [k] from rfl, combCells_append]
            exact row_used H j js
    · rcases popLast_spec ρ r fun k r => first (Nat.add (Nat.mul 2048 k) e) fun c =>
        pickB (Nat.ble 2048 b)
          (.wrong h' t' (Nat.sub b 2048) (optComb r (.stat 1024 (.digit 1 c y))))
          (pickB (Nat.beq b 1024) (Option.rec (motive := fun _ => Outcome)
            (.used h' t' (.digit 1 c y)) (zoneOut h' t' (.stat 1024 (.digit 1 c y))) r) .fail) with
        h | ⟨k', r', h, hd', hf⟩
      · rw [h]; trivial
      · rw [h, first_eq]
        have R := row_runs (k := k') h₄ (denO ρ r') b₀
        rw [← hd', ← hb₀] at R
        have hy := sat_stat (sat_digit (d := 1) h₃ (by omega) (of_row ρ k' e)) (of_one ρ)
        refine pick_spec (c := Nat.ble 2048 b) (fun hb₂ => ?_) fun _ => pick_or_fail fun hb₂ => ?_
        · have hb₂ := of_sub_two ρ hb₂
          refine ⟨t₀, _, _, _, rfl, h₂, sat_optComb (hf hr) hy, R, ?_⟩
          rw [hb₂, not_odd_add_two]
          exact row_bad H (denO ρ r') _
        · obtain rfl := Nat.eq_of_beq_eq_true hb₂
          cases r' with
          | none =>
            refine ⟨t₀, _, _, _, rfl, h₂, sat_digit (d := 1) h₃ (by omega) (of_row ρ k' e), R, ?_⟩
            rw [of_one]
            exact row_used_one k' H
          | some r' =>
            change Spec ρ _ _ _ (zoneOut h' t' _ r')
            rcases popFirst_spec ρ r' fun k r => .used h' t' (.digit 1
              (Nat.add (Nat.mul 2048 k) 1024) (optComb r (.stat 1024 (.digit 1
                (Nat.add (Nat.mul 2048 k') e) y)))) with h₀ | ⟨k₀, r'', h₀, hd₀, hf₀⟩
            · unfold zoneOut
              rw [h₀]; trivial
            · unfold zoneOut
              rw [h₀]
              refine ⟨t₀, _, _, _, rfl, h₂, sat_digit (d := 1) (sat_optComb
                (hf₀ ((fullO_some ρ).mp (hf hr))) hy) (by omega) (of_row ρ k₀ 1024), R, ?_⟩
              rw [of_one]
              change Used 1 (statCells (r'.den ρ) _) _
              rw [hd₀]
              exact row_used H k₀ (denO ρ r'')
  | used _ _ _ => trivial

theorem zoneRun_spec (hih : Sound ρ ih) {r : Zone} {x : Items} {l : List Bool} (hr : r.Full ρ)
    (hb : 1 ≤ ρ.of b) (hx : Sat ρ x l) :
    Spec ρ (ρ.of b) t (statCells (r.den ρ) l) (zoneRun ih h b t r x) := by
  have S := hih h 3072 t x l (by rw [of_three]; omega) hx
  unfold zoneRun
  generalize ih h 3072 t x = o at S ⊢
  rw [of_three] at S
  cases o with
  | fail => trivial
  | done h' f x' => exact zoneEnd_spec hr hb S
  | wrong h' t' e y => exact zoneEnd_spec hr hb S
  | used h' t' y =>
    change Spec ρ _ _ _ (popLast r fun k r' => first (Nat.add (Nat.mul 2048 k) 3072) fun a =>
      Option.rec (motive := fun _ => Outcome) (statOdd ih h' b t a x)
        (fun r' => zoneEnd b r' (statOdd ih h' 3072 t a x)) r')
    rcases popLast_spec ρ r fun k r' => first (Nat.add (Nat.mul 2048 k) 3072) fun a =>
      Option.rec (motive := fun _ => Outcome) (statOdd ih h' b t a x)
        (fun r' => zoneEnd b r' (statOdd ih h' 3072 t a x)) r' with h₀ | ⟨k, r', h₀, hd, hf⟩
    · rw [h₀]
      trivial
    · rw [h₀, first_eq, hd]
      have ho : par (Nat.add (Nat.mul 2048 k) 3072) = true := by
        rw [par_eq ρ, of_row, of_three, Nat.add_comm, odd_add_mul]
        rfl
      cases r' with
      | none =>
        have := statOdd_spec (h := h') (t := t) hih hb ho hx
        rwa [of_row, of_three] at this
      | some r' =>
        have := statOdd_spec (h := h') (b := 3072) (t := t) hih (by rw [of_three]; omega) ho hx
        rw [of_row, of_three] at this
        rw [statCells_append]
        exact zoneEnd_spec ((fullO_some ρ).mp (hf hr)) hb this

theorem zone_spec (hih : Sound ρ ih) {r : Zone} {x : Items} {o : Outcome} (hb : 1 ≤ ρ.of b)
    (hz : Sat ρ (.zone r x) L) : Spec ρ (ρ.of b) t L (zone ih h b t r x o) := by
  obtain ⟨hr, l, hx, rfl⟩ := hz
  have S := zoneRun_spec (h := h) (t := t) hih hr hb hx
  cases x with
  | stat a y =>
    refine pick_spec (c := isLeaf a) (fun h₁ => ?_) fun _ => S
    obtain ⟨l, hy, rfl⟩ := hx
    rw [asLeaf_eq, isLeaf_spec h₁, ← statCells_append]
    exact hih h b t (.zone (.node r (.leaf _)) y) _ hb ⟨⟨hr, trivial⟩, l, hy, rfl⟩
  | zone r' y =>
    obtain ⟨hr', l, hy, rfl⟩ := hx
    rw [← statCells_append]
    exact hih h b t (.zone (.node r r') y) _ hb ⟨⟨hr, hr'⟩, l, hy, rfl⟩
  | hole => exact S
  | any => exact S
  | blank => exact S
  | digit _ _ _ => exact S
  | comb _ _ => exact S

theorem comb_spec (hih : Sound ρ ih) {r : Zone} {x : Items} {o : Outcome} (hb : 1 ≤ ρ.of b)
    (hz : Sat ρ (.comb r x) L) : Spec ρ (ρ.of b) t L (comb ih h b t r x o) := by
  obtain ⟨hr, l, hx, rfl⟩ := hz
  unfold comb
  rcases popFirst_spec ρ r fun k r =>
    ih h b t (.stat 1024 (.digit 1 (Nat.add (Nat.mul 2048 k) 1024) (optComb r x))) with
    h' | ⟨k, r', h', hd, hf⟩
  · rw [h']; trivial
  · rw [h', hd]
    have S := hih h b t (.stat 1024 (.digit 1 (Nat.add (Nat.mul 2048 k) 1024) (optComb r' x))) _ hb
      (sat_stat (sat_digit (sat_optComb (hf hr) hx) (by omega) rfl) (of_one ρ))
    rwa [of_row, of_one] at S

/-! #### Digits -/

/-- After `s` particles `f` words are in front; their parity may have changed. -/
theorem slide'_spec (hih : Sound ρ ih) {f s r : ℕ} (hf : 1 ≤ ρ.of f) (hr : s + r = t)
    (R : Runs (odd (ρ.of b)) s (ρ.of b) L (ρ.of f) V) (hy : Sat ρ y V) :
    Spec ρ (ρ.of b) t L (slide' ih b f h y r) := by
  subst hr
  refine pick_spec (c := Nat.beq r 0) (fun h₀ => ?_) fun h₀ => ?_
  · obtain rfl := Nat.eq_of_beq_eq_true h₀
    exact ⟨V, hy, R⟩
  · have h₁ : 1 ≤ r := by
      refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
      rw [h] at h₀
      exact Bool.noConfusion h₀
    refine pick_spec (fun hc => ?_) fun hc => ?_
    · exact (hih h f r y V hf hy).after R ((same_eq ρ).mp hc)
    · have hne : odd (ρ.of f) = !odd (ρ.of b) := by
        have := (same_eq ρ (M := f) (N := b)).not.mp (by rw [hc]; decide)
        revert this
        cases odd (ρ.of b) <;> cases odd (ρ.of f) <;> decide
      have S := hih h f 1 y V hf hy
      generalize ih h f 1 y = o at S ⊢
      cases o with
      | fail => trivial
      | done k a y' =>
        obtain ⟨V', h₂, h₃⟩ := S
        obtain ⟨e, h₄, he⟩ := h₃.one
        change Spec ρ _ _ _ (slideDone r k a y')
        refine pick_or_fail (c := Nat.ble 1024 a) fun ha => ?_
        have ha := of_sub_one ρ ha
        have he : e = ρ.of (Nat.sub a 1024) := by omega
        rw [he, hne] at h₄
        exact ⟨s, _, _, _, rfl, h₁, h₂, R, h₄⟩
      | wrong k t' e y' =>
        obtain ⟨t₀, b₁, L₁, V', h₂, h₃, h₄, h₅, h₆⟩ := S
        obtain rfl : t₀ = 0 := by omega
        obtain ⟨rfl, rfl⟩ := h₅
        rw [hne, Bool.not_not] at h₆
        change Spec ρ _ _ _ (slideWrong ih b r k t' e y')
        refine pick_or_fail (c := same (Nat.add e 1024) b) fun hq => ?_
        have S := hih k (Nat.add e 1024) (Nat.pred r) y' V' (by rw [of_add_one]; omega) h₄
        have R₂ := h₆.runs
        rw [← of_add_one] at R₂
        have := S.after (R.trans R₂) ((same_eq ρ).mp hq)
        rwa [show s + 1 + Nat.pred r = s + r by rw [Nat.pred_eq_sub_one]; omega] at this
      | used _ _ _ => trivial

/-- A particle leaves with the right phase and `f` words are in front. -/
theorem slide_spec (hih : Sound ρ ih) {f g : ℕ} (ht : 1 ≤ t) (hf : ρ.of f = g + 1)
    (H : One (odd (ρ.of b)) (ρ.of b) g L V) (hy : Sat ρ y V) :
    Spec ρ (ρ.of b) t L (slide ih b t f h y) := by
  have R := H.runs
  rw [← hf] at R
  exact slide'_spec hih (by omega) (by rw [Nat.pred_eq_sub_one]; omega) R hy

/-- No particle goes on to the next level. -/
theorem few_spec {d d' c : ℕ} (hb : 1 ≤ ρ.of b) (hd : d ≤ d') (hd' : d' ≤ 3)
    (hz : Sat ρ (.digit d c z) L) : Spec ρ (ρ.of b) (d' - d) L (few h b d d' c z) := by
  obtain ⟨-, Z, hz, rfl⟩ := hz
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  refine pick_spec (c := Nat.ble 2 d) (fun h₁ => ?_) fun h₁ =>
    pick_spec (c := Nat.ble 2 d') (fun h₂ => pick_or_fail fun h₃ => ?_) fun h₂ => ?_
  · have h₁ := le_of_ble h₁
    refine ⟨_, sat_digit hz hd' rfl, ?_⟩
    rw [hb₀]
    exact dig_few hd hd' b₀ _ 0 Z (by rw [ite_eq_right (by omega)])
  · have h₁ := lt_of_ble h₁
    have h₂ := le_of_ble h₂
    refine ⟨_, sat_digit hz hd' rfl, ?_⟩
    rw [of_add_two, of_sub_one ρ h₃, hb₀]
    exact dig_few hd hd' b₀ _ 1 Z (by rw [ite_eq_left (by omega)])
  · have h₂ := lt_of_ble h₂
    refine ⟨_, sat_digit hz hd' rfl, ?_⟩
    rw [hb₀]
    exact dig_few hd hd' b₀ _ 0 Z (by rw [ite_eq_right (by omega)])

theorem pick_digit (d : ℕ) : pickB (Nat.ble 2 d) 2048 1024 = 1024 * ((if 2 ≤ d then 1 else 0) + 1) ∧
    pickB (Nat.ble 2 d) 1 0 = if 2 ≤ d then 1 else 0 := by
  cases h : Nat.ble 2 d with
  | false => rw [ite_eq_right (Nat.not_le.mpr (lt_of_ble h))]; exact ⟨rfl, rfl⟩
  | true => rw [ite_eq_left (le_of_ble h)]; exact ⟨rfl, rfl⟩

theorem of_front (ρ : Val) (b x : ℕ) :
    ρ.of (Nat.add b (Nat.mul 2048 x)) = ρ.of b + 2 * x := by
  have := of_add ρ b (2 * x)
  rwa [show 1024 * (2 * x) = 2048 * x by ring] at this

theorem Spec.rest {b₁ s r : ℕ} {L₁ : List Bool} {o : Outcome} (S : Spec ρ b₁ r L₁ o)
    (hr : s + r = t) (H : Runs (odd (ρ.of b)) s (ρ.of b) L b₁ L₁)
    (hp : ∃ j, b₁ = ρ.of b + 2 * j) : Spec ρ (ρ.of b) t L o := by
  obtain ⟨j, rfl⟩ := hp
  exact hr ▸ S.after H (odd_add_mul _ j)

/-- `i` particles go on to the next level. -/
theorem many₃_spec (hih : Sound ρ ih) {c d d' i s p : ℕ} (hb : 1 ≤ ρ.of b) (hd : d ≤ 3)
    (hd' : d' ≤ 3) (hs : s = 4 * i + d') (hst : s ≤ t + d) (hi : 1 ≤ i)
    (hc : 1024 * (2 * i + p) ≤ c) (hp : p = if d ≤ 1 then 1 else 0)
    (ho : odd (ρ.of c) = odd p) (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (dig d (w (ρ.of c) Z)) (many₃ ih h b t d c z p s i d') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  have hf : ρ.of (Nat.sub c (Nat.mul 1024 (Nat.add p (Nat.mul 2 (Nat.pred (n + 1)))))) +
      (p + 2 * n) = ρ.of c :=
    of_sub ρ (N := c) (j := p + 2 * n) (le_trans (Nat.mul_le_mul_left _ (by omega)) hc)
  have hf₂ : 2 ≤ ρ.of (Nat.sub c (Nat.mul 1024 (Nat.add p (Nat.mul 2 (Nat.pred (n + 1)))))) := by
    refine of_ge ρ (j := 2) ?_
    change 1024 * 2 ≤ c - 1024 * (p + 2 * n)
    omega
  have S := hih h (Nat.sub c (Nat.mul 1024 (Nat.add p (Nat.mul 2 (Nat.pred (n + 1)))))) (n + 1) z Z
    (by omega) hz
  unfold many₃
  generalize Nat.sub c (Nat.mul 1024 (Nat.add p (Nat.mul 2 (Nat.pred (n + 1))))) = f at S hf hf₂ ⊢
  have hof : odd (ρ.of f) = false := by
    rw [← hf, show ρ.of f + (p + 2 * n) = ρ.of f + p + 2 * n by ring, odd_add_mul] at ho
    have hp : p = 0 ∨ p = 1 := by rw [hp]; split <;> simp
    rcases hp with rfl | rfl
    · exact ho
    · rw [odd_succ] at ho
      revert ho
      cases odd (ρ.of f) <;> decide
  generalize ih h f (n + 1) z = o at S ⊢
  cases o with
  | fail => trivial
  | done k f' z' =>
    obtain ⟨Z', h₁, h₂⟩ := S
    rw [hof] at h₂
    change Spec ρ _ _ _ (manyDone ih _ _ d' k f' z')
    unfold manyDone
    rw [first_eq, (pick_digit d').1, (pick_digit d').2]
    generalize hq : (if 2 ≤ d' then 1 else 0) = q
    refine pick_or_fail fun hm => ?_
    have hm := le_of_ble hm
    have hf' := of_sub ρ (N := f') (j := q + 1) hm
    have R := h₂.through (by omega) hd hd' b₀ p q hp hq.symm (by omega)
    rw [← hb₀, show ρ.of f + 2 * n + p = ρ.of c by omega,
      show ρ.of f' - (q + 1) = ρ.of (f' - 1024 * (q + 1)) by omega] at R
    have S := hih k (Nat.add b (Nat.mul 2048 (Nat.add (Nat.pred (Nat.mul 2 (n + 1)))
      (Nat.add p q)))) (Nat.sub t (Nat.sub s d)) (.digit d' (Nat.sub f' (1024 * (q + 1))) z') _
      (by rw [of_front]; omega) (sat_digit h₁ hd' rfl)
    have e : ρ.of b + 2 * p + 4 * n + 2 + 2 * q = ρ.of b +
        2 * Nat.add (Nat.pred (Nat.mul 2 (n + 1))) (Nat.add p q) := by
      change _ = ρ.of b + 2 * (2 * (n + 1) - 1 + (p + q))
      omega
    rw [of_front] at S
    rw [e] at R
    exact S.rest (by change 3 - d + 4 * n + 1 + d' + (t - (s - d)) = t; omega) R ⟨_, rfl⟩
  | wrong k t' e y =>
    obtain ⟨t₀, f₁, Z₁, Y, h₁, h₂, h₃, h₄, H⟩ := S
    rw [hof] at h₄ H
    have hf₁ := h₄.pos (by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h₂
    have R := h₄.start (by omega) hd j b₀ p hp
    rw [← hb₀, show ρ.of f + 2 * (t₀ + j) + p = ρ.of c by omega] at R
    change Spec ρ _ _ _ (manyWrong ih b t d (n + 1) p k (j + 1) e y)
    unfold manyWrong
    rw [first_eq]
    have e₁ : Nat.add b (Nat.add (Nat.mul 4096 (Nat.sub (n + 1) (j + 1))) (Nat.mul 2048 p)) =
        Nat.add b (Nat.mul 2048 (2 * t₀ + p)) := by
      change b + (4096 * (n + 1 - (j + 1)) + 2048 * p) = b + 2048 * (2 * t₀ + p)
      rw [show n + 1 - (j + 1) = t₀ by omega]
      ring
    have e₂ : Nat.sub t (Nat.sub (Nat.add (Nat.mul 4 (Nat.sub (n + 1) (j + 1))) 3) d) =
        t - (4 * t₀ + 3 - d) := by
      change t - (4 * (n + 1 - (j + 1)) + 3 - d) = _
      rw [show n + 1 - (j + 1) = t₀ by omega]
    rw [e₁, e₂]
    have hz' : Zero (w (f₁ + 2 * j) Z₁) := by
      rw [show f₁ + 2 * j = f₁ + 2 * j - 1 + 1 by omega]
      exact zero_w _ _
    have T := (H.shift j).turn hz' (ρ.of b + 2 * p + 4 * t₀ - 1)
    have S := turn_spec (b := Nat.add b (Nat.mul 2048 (2 * t₀ + p))) (t := t - (4 * t₀ + 3 - d))
      (f := Nat.add e (Nat.mul 2048 (j + 1))) (h := k) (y := y) hih
      (b₀ := ρ.of b + 2 * p + 4 * t₀ - 1) (by rw [of_front]; omega) (by omega)
      (by rw [of_front]; omega)
      (by rw [of_front, show ρ.of e + 2 * (j + 1) = ρ.of e + 2 * j + 2 by ring]; exact T) h₃
    rw [of_front] at S
    rw [show ρ.of b + 2 * p + 4 * t₀ = ρ.of b + 2 * (2 * t₀ + p) by ring] at R
    exact S.rest (by omega) R ⟨_, rfl⟩
  | used k t' y =>
    obtain ⟨t₀, f₁, Z₁, Y, h₁, h₂, h₃, h₄, H⟩ := S
    rw [hof] at h₄
    have hf₁ := h₄.pos (by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h₂
    have R := h₄.start (by omega) hd j b₀ p hp
    rw [← hb₀, show ρ.of f + 2 * (t₀ + j) + p = ρ.of c by omega] at R
    change Spec ρ _ _ _ (manyUsed ih b t d (n + 1) p k (j + 1) y)
    unfold manyUsed
    rw [first_eq]
    have e₁ : Nat.add b (Nat.add (Nat.mul 4096 (Nat.sub (n + 1) (j + 1))) (Nat.mul 2048 p)) =
        Nat.add b (Nat.mul 2048 (2 * t₀ + p)) := by
      change b + (4096 * (n + 1 - (j + 1)) + 2048 * p) = b + 2048 * (2 * t₀ + p)
      rw [show n + 1 - (j + 1) = t₀ by omega]
      ring
    have e₂ : Nat.sub t (Nat.sub (Nat.add (Nat.mul 4 (Nat.sub (n + 1) (j + 1))) 3) d) =
        t - (4 * t₀ + 3 - d) := by
      change t - (4 * (n + 1 - (j + 1)) + 3 - d) = _
      rw [show n + 1 - (j + 1) = t₀ by omega]
    rw [e₁, e₂]
    rw [show ρ.of b + 2 * p + 4 * t₀ = ρ.of b + 2 * (2 * t₀ + p) by ring] at R
    have hz' : Zero (w (f₁ + 2 * j) Z₁) := by
      rw [show f₁ + 2 * j = f₁ + 2 * j - 1 + 1 by omega]
      exact zero_w _ _
    have hb' := of_front ρ b (2 * t₀ + p)
    generalize Nat.add b (Nat.mul 2048 (2 * t₀ + p)) = b' at hb' ⊢
    rw [← hb'] at R
    refine Spec.rest (s := 3 - d + 4 * t₀) (r := t - (4 * t₀ + 3 - d)) ?_ (by omega) R ⟨_, hb'⟩
    unfold manyUsed'
    cases j with
    | zero =>
      exact slide_spec hih (g := ρ.of b' + 2) (by omega) (of_add_three ρ b')
        (H.last hz' _) h₃
    | succ j =>
      have H' := (H.more j).last hz' (ρ.of b')
      have S := hih k (Nat.add b' 2048) (Nat.pred (t - (4 * t₀ + 3 - d)))
        (.digit 0 (Nat.sub (Nat.mul 2048 (j + 1 + 1)) 3072) (.stat 1024 y)) _
        (by rw [of_add_two]; omega) (sat_digit (n := 2 * j + 1) (sat_stat h₃ (of_one ρ)) (by omega)
          (by
            have := of_mul ρ (2 * j + 1)
            rwa [show 1024 * (2 * j + 1) = 2048 * (j + 1 + 1) - 3072 by omega] at this))
      have R' := H'.runs
      rw [show ρ.of b' + 1 + 1 = ρ.of (Nat.add b' 2048) from (of_add_two ρ b').symm] at R'
      exact S.next (by omega) R' (by rw [of_add_two, odd_add_two])

theorem many_spec (hih : Sound ρ ih) {c d p : ℕ} (hb : 1 ≤ ρ.of b) (hd : d ≤ 3) (ht : 4 ≤ t + d)
    (hc : 1024 * (p + 2) ≤ c) (hp : p = if d ≤ 1 then 1 else 0) (ho : par c = odd p)
    (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (dig d (w (ρ.of c) Z)) (many ih h b t d c z p) := by
  unfold many many₂
  simp only [first_eq]
  have hl : ∀ m n : ℕ, least m n = min m n := fun m n => by
    unfold least
    cases h : Nat.ble m n with
    | false => exact (Nat.min_eq_right (lt_of_ble h).le).symm
    | true => exact (Nat.min_eq_left (le_of_ble h)).symm
  rw [hl]
  change Spec ρ _ _ _ (many₃ ih h b t d c z p (min (t + d) (4 * ((c / 1024 - p) / 2) + 3))
    (min (t + d) (4 * ((c / 1024 - p) / 2) + 3) / 4)
    (min (t + d) (4 * ((c / 1024 - p) / 2) + 3) % 4))
  have hc' : p + 2 ≤ c / 1024 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hc'' : 1024 * (c / 1024) ≤ c := Nat.mul_div_le c 1024
  exact many₃_spec hih hb hd (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.mul_le_mul_left 1024 (by omega)) hc'') hp (by rw [← par_eq, ho]) hz

theorem one_runs {o : Outcome} (H : One (odd (ρ.of b)) (ρ.of b) (ρ.of b + 1) L V)
    (S : Spec ρ (ρ.of (Nat.add b 2048)) (Nat.pred t) V o) (ht : 1 ≤ t) :
    Spec ρ (ρ.of b) t L o := by
  have R := H.runs
  rw [show ρ.of b + 1 + 1 = ρ.of (Nat.add b 2048) from (of_add_two ρ b).symm] at R
  exact S.next ht R (by rw [of_add_two, odd_add_two])

theorem twice_spec (hih : Sound ρ ih) (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t) (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (dig 3 (w 0 (dig 3 (w 0 Z)))) (twice ih h b t z) := by
  cases z with
  | stat a x =>
    obtain ⟨l, hx, rfl⟩ := hz
    refine pick_or_fail (c := Nat.ble 1024 a) fun ha => ?_
    have ha₁ := of_ge_one ρ ha
    obtain ⟨a₀, ha₀⟩ := Nat.exists_eq_add_of_le' ha₁
    have key : ∀ (k : Hints) (e : ℕ) (y : Items) (V : List Bool), Sat ρ y V →
        One true (ρ.of a) (ρ.of e) l V → Spec ρ (ρ.of b) t
          (dig 3 (w 0 (dig 3 (w 0 (sep (w (ρ.of a) l))))))
          (ih k (Nat.add b 2048) (Nat.pred t) (.digit 0 (Nat.add e 2048) y)) := by
      intro k e y V hy H
      rw [ha₀] at H ⊢
      have H₁ := (H.empty_static_good 0).last (c := 0) ⟨_, rfl⟩ (ρ.of b)
      rw [show 0 + ρ.of e + 2 = ρ.of (Nat.add e 2048) by rw [of_add_two]; omega] at H₁
      exact one_runs H₁ (hih k (Nat.add b 2048) (Nat.pred t) (.digit 0 (Nat.add e 2048) y) _
        (by rw [of_add_two]; omega) (sat_digit (d := 0) hy (by omega) rfl)) ht
    have S := hih h a 1 x l ha₁ hx
    generalize ih h a 1 x = o at S ⊢
    cases o with
    | fail => trivial
    | done k a' y =>
      obtain ⟨V, h₁, h₂⟩ := S
      obtain ⟨e, H, he⟩ := h₂.one
      change Spec ρ _ _ _ (twiceDone ih b t a k a' y)
      refine pick_or_fail (c := and (par a) (Nat.ble 1024 a')) fun hp => ?_
      have hpar : ∀ {x y : Bool}, and x y = true → x = true ∧ y = true := by decide
      obtain ⟨hp, ha'⟩ := hpar hp
      have ha' := of_sub_one ρ ha'
      have he : e = ρ.of (Nat.sub a' 1024) := by omega
      rw [he, ← par_eq, hp] at H
      exact key _ _ _ _ h₁ H
    | wrong k t' e y =>
      obtain ⟨t₀, b₁, L₁, V, h₁, h₂, h₃, h₄, H⟩ := S
      obtain rfl : t₀ = 0 := by omega
      obtain ⟨rfl, rfl⟩ := h₄
      change Spec ρ _ _ _ (twiceWrong ih b t a k t' e y)
      refine pick_spec (c := par a) (fun _ => trivial) fun hp => ?_
      rw [← par_eq, hp] at H
      exact key _ _ _ _ h₃ H
    | used _ _ _ => trivial
  | hole => trivial
  | any => trivial
  | blank => trivial
  | digit _ _ _ => trivial
  | zone _ _ => trivial
  | comb _ _ => trivial

theorem empty_spec (hih : Sound ρ ih) (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t) (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (dig 3 (w 0 Z)) (empty ih h b t z) := by
  cases z with
  | hole => trivial
  | any => trivial
  | blank =>
    obtain rfl : Z = [] := hz
    refine pick_or_fail (c := Nat.ble 2048 b) fun h₂ => ?_
    refine ⟨0, _, _, _, Nat.zero_add _, ht, sat_stat (sat_digit (d := 1) (n := 1) (x := .blank) rfl
      (by omega) (of_one ρ)) (of_one ρ), .refl _ _ _, ?_⟩
    rw [of_sub_two ρ h₂, not_odd_add_two]
    exact one_blank _
  | stat a x =>
    obtain ⟨l, hx, rfl⟩ := hz
    refine pick_or_fail (c := Nat.ble 1024 a) fun ha => ?_
    have ha₁ := of_ge_one ρ ha
    obtain ⟨a₀, ha₀⟩ := Nat.exists_eq_add_of_le' ha₁
    have key : ∀ (A : Bool) (k : Hints) (e : ℕ) (y : Items) (V : List Bool), Sat ρ y V →
        One A (ρ.of a) (ρ.of e) l V → Spec ρ (ρ.of b) t (dig 3 (w 0 (sep (w (ρ.of a) l))))
          (emptyStatEnd ih b t A k e y) := by
      intro A k e y V hy H
      rw [ha₀] at H ⊢
      cases A with
      | true =>
        refine pick_or_fail
          (c := Nat.beq (Nat.mul (Nat.mod b 1024) (Nat.mod e 1024)) 0) fun h₀ => ?_
        have h₀ : b % 1024 * ((Nat.add e 3072) % 1024) = 0 := by
          rw [show Nat.add e 3072 = e + 1024 * 3 from rfl, Nat.add_mul_mod_self_left]
          exact Nat.eq_of_beq_eq_true h₀
        have h₁ := of_sum ρ h₀
        rw [of_add_three] at h₁
        exact slide_spec hih (g := ρ.of b + ρ.of e + 2) ht (by exact h₁.trans (by omega))
          (H.empty_static_good _) hy
      | false =>
        refine pick_or_fail (c := Nat.ble 2048 b) fun h₂ => ?_
        have h₂ := of_sub_two ρ h₂
        refine ⟨0, _, _, _, Nat.zero_add _, ht, sat_stat (sat_digit (d := 1) (n := 1)
          (sat_digit (d := 0) hy (by omega) rfl) (by omega) (of_one ρ)) (of_one ρ), .refl _ _ _, ?_⟩
        rw [h₂, not_odd_add_two]
        exact H.empty_static_bad _
    have S := hih h a 1 x l ha₁ hx
    generalize ih h a 1 x = o at S ⊢
    cases o with
    | fail => trivial
    | done k a' y =>
      obtain ⟨V, h₁, h₂⟩ := S
      obtain ⟨e, H, he⟩ := h₂.one
      change Spec ρ _ _ _ (emptyStatDone ih b t a k a' y)
      refine pick_or_fail (c := Nat.ble 1024 a') fun ha' => ?_
      have ha' := of_sub_one ρ ha'
      have he : e = ρ.of (Nat.sub a' 1024) := by omega
      rw [he] at H
      exact key _ _ _ _ _ h₁ (by rwa [par_eq ρ])
    | wrong k t' e y =>
      obtain ⟨t₀, b₁, L₁, V, h₁, h₂, h₃, h₄, H⟩ := S
      obtain rfl : t₀ = 0 := by omega
      obtain ⟨rfl, rfl⟩ := h₄
      exact key _ _ _ _ _ h₃ (by rwa [par_eq ρ, flip_eq])
    | used _ _ _ => trivial
  | digit d c x =>
    obtain ⟨hd, l, hx, rfl⟩ := hz
    refine pick_spec (c := Nat.beq d 0) (fun h₀ => ?_) fun h₀ => pick_spec (c := Nat.beq d 2)
      (fun h₂ => ?_) fun h₂ => pick_spec (c := Nat.ble 1024 c) (fun hc => pick_spec
      (c := Nat.beq d 1) (fun h₁ => ?_) fun h₁ => pick_or_fail (c := Nat.beq d 3) fun h₃ => ?_)
      fun _ => pick_or_fail (c := and (Nat.beq d 3) (Nat.beq c 0)) fun h₃ => ?_
    · obtain rfl := Nat.eq_of_beq_eq_true h₀
      exact hih h b t (.stat (Nat.add c 1024) x) _ hb (sat_stat hx (of_add_one ρ c))
    · obtain rfl := Nat.eq_of_beq_eq_true h₂
      exact hih h b t (.stat 1024 (.digit 0 c x)) _ hb
        (sat_stat (sat_digit hx (by omega) rfl) (of_one ρ))
    · obtain rfl := Nat.eq_of_beq_eq_true h₁
      have H := (one_mid 0 (ρ.of (Nat.sub c 1024)) l).last (c := 0) ⟨_, rfl⟩ (ρ.of b)
      rw [of_sub_one ρ hc]
      exact one_runs H (hih h (Nat.add b 2048) (Nat.pred t)
        (.digit 0 1024 (.digit 2 (Nat.sub c 1024) x)) _ (by rw [of_add_two]; omega)
        (sat_digit (d := 0) (n := 1) (sat_digit (d := 2) hx (by omega) rfl)
          (by omega) (of_one ρ))) ht
    · obtain rfl := Nat.eq_of_beq_eq_true h₃
      have hc₁ := of_ge_one ρ hc
      obtain ⟨c₀, hc₀⟩ := Nat.exists_eq_add_of_le' hc₁
      have key : ∀ (k : Hints) (e : ℕ) (y : Items) (V : List Bool), Sat ρ y V →
          One false (ρ.of c) (ρ.of e) l V → Spec ρ (ρ.of b) t
            (dig 3 (w 0 (dig 3 (w (ρ.of c) l)))) (emptyEnd ih b t k e y) := by
        intro k e y V hy H
        have H₁ := H.last (by rw [hc₀]; exact zero_w _ _) 0
        have H₂ := H₁.last (c := 0) ⟨_, rfl⟩ (ρ.of b)
        exact one_runs H₂ (hih k (Nat.add b 2048) (Nat.pred t) (.digit 0 1024 (.digit 0 e y)) _
          (by rw [of_add_two]; omega) (sat_digit (d := 0) (n := 1)
            (sat_digit (d := 0) hy (by omega) rfl) (by omega) (of_one ρ))) ht
      have S := hih h c 1 x l hc₁ hx
      generalize ih h c 1 x = o at S ⊢
      cases o with
      | fail => trivial
      | done k a y =>
        obtain ⟨V, h₁, h₂⟩ := S
        obtain ⟨e, H, he⟩ := h₂.one
        change Spec ρ _ _ _ (emptyDone ih b t c k a y)
        refine pick_spec (c := par c) (fun _ => trivial) fun hp => pick_or_fail
          (c := Nat.ble 1024 a) fun ha => ?_
        have ha := of_sub_one ρ ha
        have he : e = ρ.of (Nat.sub a 1024) := by omega
        rw [he, ← par_eq, hp] at H
        exact key _ _ _ _ h₁ H
      | wrong k t' e y =>
        obtain ⟨t₀, b₁, L₁, V, h₁, h₂, h₃, h₄, H⟩ := S
        obtain rfl : t₀ = 0 := by omega
        obtain ⟨rfl, rfl⟩ := h₄
        change Spec ρ _ _ _ (emptyWrong ih b t c k t' e y)
        refine pick_or_fail (c := par c) fun hp => ?_
        rw [← par_eq, hp] at H
        exact key _ _ _ _ h₃ H
      | used _ _ _ => trivial
    · have hpar : ∀ {x y : Bool}, and x y = true → x = true ∧ y = true := by decide
      obtain ⟨h₃, h₄⟩ := hpar h₃
      obtain rfl := Nat.eq_of_beq_eq_true h₃
      obtain rfl := Nat.eq_of_beq_eq_true h₄
      rw [of_zero]
      exact twice_spec hih hb ht hx
  | zone r x =>
    obtain ⟨hr, l, hx, rfl⟩ := hz
    change Spec ρ _ _ _ (popFirst r fun k r => ih h b t (.digit 3 0
      (.stat (Nat.add (Nat.mul 2048 k) 3072) (optZone r x))))
    rcases popFirst_spec ρ r fun k r => ih h b t (.digit 3 0
      (.stat (Nat.add (Nat.mul 2048 k) 3072) (optZone r x))) with h' | ⟨k, r', h', hd, hf⟩
    · rw [h']; trivial
    · rw [h', hd]
      exact hih h b t _ _ hb (sat_digit (d := 3) (sat_stat (sat_optZone (hf hr) hx)
        (by rw [of_row, of_three])) (by omega) (of_zero ρ))
  | comb r x => trivial

theorem last_spec (hih : Sound ρ ih) {c : ℕ} (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t) (hz : Sat ρ z Z) :
    Spec ρ (ρ.of b) t (dig 3 (w (ρ.of c) Z)) (last ih h b t c z) := by
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  refine pick_spec (c := Nat.ble 1024 c) (fun hc => pick_or_fail (c := par c) fun hp => ?_)
    fun _ => pick_or_fail (c := Nat.beq c 0) fun hc => ?_
  · have hc₁ := of_ge_one ρ hc
    have hz' : Zero (w (ρ.of c) Z) := by
      rw [show ρ.of c = ρ.of c - 1 + 1 by omega]
      exact zero_w _ _
    have ho : odd (ρ.of c) = true := by rw [← par_eq, hp]
    have S := hih h c 1 z Z hc₁ hz
    generalize ih h c 1 z = o at S ⊢
    cases o with
    | fail => trivial
    | done k a y =>
      obtain ⟨V, h₁, h₂⟩ := S
      obtain ⟨e, H, he⟩ := h₂.one
      rw [ho] at H
      exact turn_spec hih hb₀ ht (by rw [of_add_one]; omega)
        (by rw [of_add_one, he]; exact H.turn hz' b₀) h₁
    | wrong k t' e y =>
      obtain ⟨t₀, b₁, L₁, V, h₁, h₂, h₃, h₄, H⟩ := S
      obtain rfl : t₀ = 0 := by omega
      obtain ⟨rfl, rfl⟩ := h₄
      rw [ho] at H
      exact one_runs (H.last hz' _) (hih k (Nat.add b 2048) (Nat.pred t) (.digit 0 e y) _
        (by rw [of_add_two]; omega) (sat_digit h₃ (by omega) rfl)) ht
    | used k t' y =>
      obtain ⟨t₀, b₁, L₁, V, h₁, h₂, h₃, h₄, H⟩ := S
      obtain rfl : t₀ = 0 := by omega
      obtain ⟨rfl, rfl⟩ := h₄
      exact slide_spec hih (g := ρ.of b + 2) ht (of_add_three ρ b) (H.last hz' _) h₃
  · obtain rfl := Nat.eq_of_beq_eq_true hc
    rw [of_zero]
    exact empty_spec hih hb ht hz

theorem one_spec (hih : Sound ρ ih) {c d : ℕ} (hb : 1 ≤ ρ.of b) (hd : d ≤ 3) (ht : 4 ≤ t + d)
    (hz : Sat ρ z Z) : Spec ρ (ρ.of b) t (dig d (w (ρ.of c) Z)) (one ih h b t d c z) := by
  obtain ⟨b₀, hb₀⟩ := Nat.exists_eq_add_of_le' hb
  refine pick_spec (c := Nat.beq d 3) (fun h₃ => ?_) fun h₃ => pick_spec (c := Nat.beq d 2)
    (fun h₂ => ?_) fun h₂ => pick_or_fail (c := Nat.ble 1024 c) fun hc => ?_
  · obtain rfl := Nat.eq_of_beq_eq_true h₃
    exact last_spec hih hb (by omega) hz
  · obtain rfl := Nat.eq_of_beq_eq_true h₂
    have S := hih h b (Nat.pred t) (.digit 3 c z) _ hb (sat_digit hz le_rfl rfl)
    have R := dig_two_three b₀ (w (ρ.of c) Z)
    rw [← hb₀] at R
    exact S.next (by omega) R rfl
  · have h₃ := Nat.ne_of_beq_eq_false h₃
    have h₂ := Nat.ne_of_beq_eq_false h₂
    have S := hih h (Nat.add b 2048) (Nat.sub t (Nat.sub 3 d)) (.digit 3 (Nat.sub c 1024) z) _
      (by rw [of_add_two]; omega) (sat_digit hz le_rfl rfl)
    have R := dig_few hd le_rfl b₀ (ρ.of (Nat.sub c 1024)) 1 Z (by rw [ite_eq_left (by omega)])
    rw [← hb₀, ← of_sub_one ρ hc] at R
    rw [of_add_two] at S
    exact S.rest (by change 3 - d + (t - (3 - d)) = t; omega) R ⟨1, rfl⟩

theorem digit_spec (hih : Sound ρ ih) {c d : ℕ} {o : Outcome} (hb : 1 ≤ ρ.of b)
    (hz : Sat ρ (.digit d c z) L) : Spec ρ (ρ.of b) t L (digit ih h b t d c z o) := by
  have hz₀ := hz
  obtain ⟨hd, Z, hz, rfl⟩ := hz
  refine pick_spec (c := Nat.ble (Nat.add t d) 3) (fun h₁ => ?_) fun h₁ => ?_
  · have h₁ : t + d ≤ 3 := le_of_ble h₁
    have := few_spec (h := h) (d' := Nat.add t d) hb (Nat.le_add_left d t) h₁ hz₀
    rwa [show Nat.add t d - d = t from Nat.add_sub_cancel t d] at this
  · have h₁ : 3 < t + d := lt_of_ble h₁
    have hpar : ∀ {x y : Bool}, and x y = true → x = true ∧ y = true := by decide
    refine pick_spec (c := Nat.ble 2 d) (fun h₂ => ?_) fun h₂ => ?_ <;>
      refine pick_spec (fun hc => ?_) fun _ => one_spec hih hb hd h₁ hz
    · have h₂ := le_of_ble h₂
      obtain ⟨hp, hc⟩ := hpar hc
      refine many_spec hih hb hd h₁ (le_of_ble hc) (by rw [ite_eq_right (by omega)]) ?_ hz
      rw [flip_eq] at hp
      revert hp
      cases par c <;> decide
    · have h₂ := lt_of_ble h₂
      obtain ⟨hp, hc⟩ := hpar hc
      exact many_spec hih hb hd h₁ (le_of_ble hc) (by rw [ite_eq_left (by omega)]) hp hz

theorem plain_spec (hih : Sound ρ ih) {x : Items} (hb : 1 ≤ ρ.of b) (ht : 1 ≤ t)
    (hx : Sat ρ x L) : Spec ρ (ρ.of b) t L (plain ih b t x h) := by
  cases x with
  | hole => trivial
  | any => trivial
  | blank => trivial
  | stat a x => exact stat_spec (o := .fail) hih hb ht hx
  | digit d c x => exact digit_spec (o := .fail) hih hb hx
  | zone r x => exact zone_spec (o := .fail) hih hb hx
  | comb r x => exact comb_spec (o := .fail) hih hb hx

end Steps

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
