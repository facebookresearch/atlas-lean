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
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeSound
import Mathlib.Tactic

/-!
# Macros for the cascade machine

A macro is a statement about the first items of a list. It has unknown numbers and rows; when it
is used they get values from the list at hand.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade

open Cslib.BusyBeaver Program

/-- The statement that a macro makes. -/
def Macro.Valid : Macro → Prop
  | .none => True
  | .good b t b' p x => ∀ (ρ : Val) (L : List Bool), Sat ρ p L →
      ∃ L', Sat ρ x L' ∧ Runs (odd b) t b L b' L'
  | .bad b t e p x => ∀ (ρ : Val) (L : List Bool), Sat ρ p L →
      ∃ b₁ L₁ L', Sat ρ x L' ∧ Runs (odd b) t b L b₁ L₁ ∧ One (!odd b) b₁ e L₁ L'

/-! ### The values of the unknowns -/

/-- The value of the unknown number `e`. -/
def Env.numb (ρ : Val) : Env → ℕ → ℕ
  | .nil, _ => 0
  | .num a' a E, e => if a % 1024 = e then (ρ.of a' - a / 1024) / 2 else E.numb ρ e
  | .zone _ _ E, e => E.numb ρ e

/-- The value of the unknown row `i`. -/
def Env.row (ρ : Val) : Env → ℕ → List ℕ
  | .nil, _ => [0]
  | .num _ _ E, i => E.row ρ i
  | .zone j r E, i => if j = i then r.den ρ else E.row ρ i

/-- The values for a macro whose items are followed by `l`. -/
def Env.val (ρ : Val) (E : Env) (l : List Bool) : Val := ⟨E.numb ρ, E.row ρ, l⟩

/-- The values fit to the unknowns. -/
def Env.Ok (ρ : Val) : Env → Prop
  | .nil => True
  | .num a' a E => (a % 1024 ≠ 0 ∧ 1024 * (a / 1024) ≤ a' ∧ odd (a / 1024) = odd (ρ.of a')) ∧ E.Ok ρ
  | .zone _ r E => r.Full ρ ∧ E.Ok ρ

/-- The second environment has more values than the first one. -/
structure Env.Le (ρ : Val) (E E' : Env) : Prop where
  num : ∀ e, newNum E e = false → newNum E' e = false ∧ E'.numb ρ e = E.numb ρ e
  row : ∀ i, newZone E i = false → newZone E' i = false ∧ E'.row ρ i = E.row ρ i

section Match

variable {ρ : Val} {E E' E'' : Env}

theorem Env.Le.refl (ρ : Val) (E : Env) : E.Le ρ E := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

theorem Env.Le.trans (h₁ : E.Le ρ E') (h₂ : E'.Le ρ E'') : E.Le ρ E'' where
  num e h := by
    obtain ⟨h₃, h₄⟩ := h₁.num e h
    obtain ⟨h₅, h₆⟩ := h₂.num e h₃
    exact ⟨h₅, h₆.trans h₄⟩
  row i h := by
    obtain ⟨h₃, h₄⟩ := h₁.row i h
    obtain ⟨h₅, h₆⟩ := h₂.row i h₃
    exact ⟨h₅, h₆.trans h₄⟩

theorem beq_of_ne {m n : ℕ} (h : m ≠ n) : Nat.beq m n = false := by
  cases h' : Nat.beq m n with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h') h

theorem newNum_num (a' a : ℕ) (E : Env) (e : ℕ) :
    newNum (.num a' a E) e = if a % 1024 = e then false else newNum E e := by
  change pickB (Nat.beq (a % 1024) e) false (newNum E e) = _
  split
  · next h => rw [h, Nat.beq_refl]; rfl
  · next h => rw [beq_of_ne h]; rfl

theorem newZone_zone (j : ℕ) (r : Zone) (E : Env) (i : ℕ) :
    newZone (.zone j r E) i = if j = i then false else newZone E i := by
  change pickB (Nat.beq j i) false (newZone E i) = _
  split
  · next h => rw [h, Nat.beq_refl]; rfl
  · next h => rw [beq_of_ne h]; rfl

theorem Env.Le.num_new {a' a : ℕ} (h : newNum E (a % 1024) = true) : E.Le ρ (.num a' a E) where
  num e he := by
    have hne : a % 1024 ≠ e := by
      rintro rfl
      rw [h] at he
      exact Bool.noConfusion he
    exact ⟨by rw [newNum_num, ite_eq_right hne, he], ite_eq_right hne⟩
  row i hi := ⟨hi, rfl⟩

theorem Env.Le.row_new {j : ℕ} {r : Zone} (h : newZone E j = true) : E.Le ρ (.zone j r E) where
  num e he := ⟨he, rfl⟩
  row i hi := by
    have hne : j ≠ i := by
      rintro rfl
      rw [h] at hi
      exact Bool.noConfusion hi
    exact ⟨by rw [newZone_zone, ite_eq_right hne, hi], ite_eq_right hne⟩

theorem and_true_iff {x y : Bool} : and x y = true → x = true ∧ y = true := by
  revert x y
  decide

theorem matchNum_spec {a a' : ℕ} (f : Env → Outcome) (hE : E.Ok ρ) :
    matchNum a a' E f = .fail ∨ ∃ E₁, matchNum a a' E f = f E₁ ∧ E₁.Ok ρ ∧ E.Le ρ E₁ ∧
      ∀ E' l, E₁.Le ρ E' → (E'.val ρ l).of a = ρ.of a' := by
  unfold matchNum
  rw [first_eq]
  cases h₀ : Nat.beq (Nat.mod a 1024) 0 with
  | true =>
    have h₀ : a % 1024 = 0 := Nat.eq_of_beq_eq_true h₀
    cases h₁ : Nat.beq a a' with
    | false => exact .inl rfl
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h₁
      refine .inr ⟨E, rfl, hE, .refl _ _, fun E' l _ => ?_⟩
      unfold Val.of
      rw [ite_eq_left h₀, ite_eq_left h₀]
  | false =>
    have h₀ : a % 1024 ≠ 0 := Nat.ne_of_beq_eq_false h₀
    cases h₁ : and (newNum E (Nat.mod a 1024)) (and (Nat.ble (Nat.sub a (Nat.mod a 1024)) a')
        (same a a')) with
    | false => exact .inl rfl
    | true =>
      obtain ⟨h₁, h₂⟩ := and_true_iff h₁
      obtain ⟨h₂, h₃⟩ := and_true_iff h₂
      have h₂ : a - a % 1024 ≤ a' := le_of_ble h₂
      have h₄ : 1024 * (a / 1024) ≤ a' := by omega
      have h₅ : odd (a / 1024) = odd (ρ.of a') := by
        rw [← par_eq]
        have := (same_eq (ρ := ⟨fun _ => 0, fun _ => [], []⟩) ).mp h₃
        rw [← par_eq, ← par_eq] at this
        rw [← this]
        exact Bool.eq_iff_iff.mpr (by simp only [par, odd, Nat.beq_eq, beq_iff_eq]; exact Iff.rfl)
      refine .inr ⟨.num a' a E, rfl, ⟨⟨h₀, h₄, h₅⟩, hE⟩, .num_new h₁, fun E' l hE' => ?_⟩
      have h₆ := (hE'.num (a % 1024) (by rw [newNum_num, ite_eq_left rfl])).2
      have h₇ : a / 1024 ≤ ρ.of a' := of_ge ρ h₄
      change a / 1024 + 2 * (if a % 1024 = 0 then 0 else E'.numb ρ (a % 1024)) = _
      rw [ite_eq_right h₀, h₆]
      change a / 1024 + 2 * (if a % 1024 = a % 1024 then _ else _) = _
      rw [ite_eq_left rfl]
      have h₈ : (a / 1024) % 2 = ρ.of a' % 2 := by
        unfold odd at h₅
        rcases Nat.mod_two_eq_zero_or_one (a / 1024) with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one (ρ.of a') with h' | h' <;> simp_all
      omega

theorem matchZone_spec (r : Zone) {r' : Zone} {f : Env → Outcome} (hE : E.Ok ρ)
    (hr : r'.Full ρ) :
    matchZone r r' E f = .fail ∨ ∃ E₁, matchZone r r' E f = f E₁ ∧ E₁.Ok ρ ∧ E.Le ρ E₁ ∧
      ∀ E' l, E₁.Le ρ E' → r.Full (E'.val ρ l) ∧ r.den (E'.val ρ l) = r'.den ρ := by
  induction r generalizing r' E f with
  | leaf k =>
    cases r' with
    | leaf k' =>
      change pickB (Nat.beq k k') (f E) .fail = .fail ∨ ∃ E₁,
        pickB (Nat.beq k k') (f E) .fail = f E₁ ∧ _
      cases h : Nat.beq k k' with
      | false => exact .inl rfl
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true h
        exact .inr ⟨E, rfl, hE, .refl _ _, fun _ _ _ => ⟨trivial, rfl⟩⟩
    | pow _ => exact .inl rfl
    | node _ _ => exact .inl rfl
    | var _ => exact .inl rfl
  | pow n =>
    cases r' with
    | pow n' =>
      change pickB (Nat.beq n n') (f E) .fail = .fail ∨ ∃ E₁,
        pickB (Nat.beq n n') (f E) .fail = f E₁ ∧ _
      cases h : Nat.beq n n' with
      | false => exact .inl rfl
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true h
        exact .inr ⟨E, rfl, hE, .refl _ _, fun _ _ _ => ⟨hr, rfl⟩⟩
    | leaf _ => exact .inl rfl
    | node _ _ => exact .inl rfl
    | var _ => exact .inl rfl
  | node a b iha ihb =>
    cases r' with
    | node a' b' =>
      rcases iha (r' := a') (f := fun E => matchZone b b' E f) hE hr.1 with
        h | ⟨E₁, h₁, h₂, h₃, h₄⟩
      · exact .inl h
      · rcases ihb (r' := b') (f := f) h₂ hr.2 with h | ⟨E₂, h₅, h₆, h₇, h₈⟩
        · exact .inl (h₁.trans h)
        · refine .inr ⟨E₂, h₁.trans h₅, h₆, h₃.trans h₇, fun E' l hE' => ?_⟩
          obtain ⟨h₉, h₁₀⟩ := h₄ E' l (h₇.trans hE')
          obtain ⟨h₁₁, h₁₂⟩ := h₈ E' l hE'
          exact ⟨⟨h₉, h₁₁⟩, by simp only [Zone.den, h₁₀, h₁₂]⟩
    | leaf _ => exact .inl rfl
    | pow _ => exact .inl rfl
    | var _ => exact .inl rfl
  | var i =>
    change pickB (newZone E i) (f (.zone i r' E)) .fail = .fail ∨ ∃ E₁,
      pickB (newZone E i) (f (.zone i r' E)) .fail = f E₁ ∧ _
    cases h : newZone E i with
    | false => exact .inl rfl
    | true =>
      refine .inr ⟨.zone i r' E, rfl, ⟨hr, hE⟩, .row_new h, fun E' l hE' => ?_⟩
      have h₆ := (hE'.row i (by rw [newZone_zone, ite_eq_left rfl])).2
      have h₇ : E'.row ρ i = r'.den ρ := by
        rw [h₆]
        exact ite_eq_left rfl
      exact ⟨fun h₀ => hr.den_ne ρ (h₇.symm.trans h₀), h₇⟩

theorem matchItems_spec (p : Items) {x : Items} {f : Env → Items → Outcome} {L : List Bool}
    (hE : E.Ok ρ) (hx : Sat ρ x L) :
    matchItems p x E f = .fail ∨ ∃ E' z l, matchItems p x E f = f E' z ∧ E'.Ok ρ ∧ E.Le ρ E' ∧
      Sat ρ z l ∧ Sat (E'.val ρ l) p L := by
  induction p generalizing x E L with
  | hole => exact .inr ⟨E, x, L, rfl, hE, .refl _ _, hx, rfl⟩
  | any => exact .inr ⟨E, .any, L, rfl, hE, .refl _ _, trivial, trivial⟩
  | blank =>
    cases x with
    | blank => exact .inr ⟨E, .any, L, rfl, hE, .refl _ _, trivial, hx⟩
    | hole => exact .inl rfl
    | any => exact .inl rfl
    | stat _ _ => exact .inl rfl
    | digit _ _ _ => exact .inl rfl
    | zone _ _ => exact .inl rfl
    | comb _ _ => exact .inl rfl
  | stat a p ih =>
    cases x with
    | stat a' x =>
      obtain ⟨l', hx, rfl⟩ := hx
      rcases matchNum_spec (a := a) (a' := a') (fun E => matchItems p x E f) hE with
        h | ⟨E₁, h₁, h₂, h₃, h₄⟩
      · exact .inl h
      · rcases ih h₂ hx with h | ⟨E', z, l, h₅, h₆, h₇, h₈, h₉⟩
        · exact .inl (h₁.trans h)
        · exact .inr ⟨E', z, l, h₁.trans h₅, h₆, h₃.trans h₇, h₈, l', h₉, by rw [h₄ E' l h₇]⟩
    | hole => exact .inl rfl
    | any => exact .inl rfl
    | blank => exact .inl rfl
    | digit _ _ _ => exact .inl rfl
    | zone _ _ => exact .inl rfl
    | comb _ _ => exact .inl rfl
  | digit d c p ih =>
    cases x with
    | digit d' c' x =>
      obtain ⟨hd, l', hx, rfl⟩ := hx
      change pickB (Nat.beq d d') (matchNum c c' E fun E => matchItems p x E f) .fail = .fail ∨
        ∃ E' z l, pickB (Nat.beq d d') (matchNum c c' E fun E => matchItems p x E f) .fail =
          f E' z ∧ _
      cases hdd : Nat.beq d d' with
      | false => exact .inl rfl
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true hdd
        rcases matchNum_spec (a := c) (a' := c') (fun E => matchItems p x E f) hE with
          h | ⟨E₁, h₁, h₂, h₃, h₄⟩
        · exact .inl h
        · rcases ih h₂ hx with h | ⟨E', z, l, h₅, h₆, h₇, h₈, h₉⟩
          · exact .inl (h₁.trans h)
          · exact .inr ⟨E', z, l, h₁.trans h₅, h₆, h₃.trans h₇, h₈, hd, l', h₉,
              by rw [h₄ E' l h₇]⟩
    | hole => exact .inl rfl
    | any => exact .inl rfl
    | blank => exact .inl rfl
    | stat _ _ => exact .inl rfl
    | zone _ _ => exact .inl rfl
    | comb _ _ => exact .inl rfl
  | zone r p ih =>
    cases x with
    | zone r' x =>
      obtain ⟨hr, l', hx, rfl⟩ := hx
      rcases matchZone_spec r (f := fun E => matchItems p x E f) hE hr with
        h | ⟨E₁, h₁, h₂, h₃, h₄⟩
      · exact .inl h
      · rcases ih h₂ hx with h | ⟨E', z, l, h₅, h₆, h₇, h₈, h₉⟩
        · exact .inl (h₁.trans h)
        · obtain ⟨h₁₀, h₁₁⟩ := h₄ E' l h₇
          exact .inr ⟨E', z, l, h₁.trans h₅, h₆, h₃.trans h₇, h₈, h₁₀, l', h₉, by rw [h₁₁]⟩
    | hole => exact .inl rfl
    | any => exact .inl rfl
    | blank => exact .inl rfl
    | stat _ _ => exact .inl rfl
    | digit _ _ _ => exact .inl rfl
    | comb _ _ => exact .inl rfl
  | comb r p ih =>
    cases x with
    | comb r' x =>
      obtain ⟨hr, l', hx, rfl⟩ := hx
      rcases matchZone_spec r (f := fun E => matchItems p x E f) hE hr with
        h | ⟨E₁, h₁, h₂, h₃, h₄⟩
      · exact .inl h
      · rcases ih h₂ hx with h | ⟨E', z, l, h₅, h₆, h₇, h₈, h₉⟩
        · exact .inl (h₁.trans h)
        · obtain ⟨h₁₀, h₁₁⟩ := h₄ E' l h₇
          exact .inr ⟨E', z, l, h₁.trans h₅, h₆, h₃.trans h₇, h₈, h₁₀, l', h₉, by rw [h₁₁]⟩
    | hole => exact .inl rfl
    | any => exact .inl rfl
    | blank => exact .inl rfl
    | stat _ _ => exact .inl rfl
    | digit _ _ _ => exact .inl rfl
    | zone _ _ => exact .inl rfl

/-! ### The result of a macro -/

theorem putNum_spec (hE : E.Ok ρ) (l : List Bool) (a : ℕ) :
    ρ.of (putNum E a) = (E.val ρ l).of a := by
  unfold putNum
  rw [first_eq]
  cases h₀ : Nat.beq (Nat.mod a 1024) 0 with
  | true =>
    have h₀ : a % 1024 = 0 := Nat.eq_of_beq_eq_true h₀
    change ρ.of a = _
    unfold Val.of
    rw [ite_eq_left h₀, ite_eq_left h₀]
  | false =>
    have h₀ : a % 1024 ≠ 0 := Nat.ne_of_beq_eq_false h₀
    unfold Val.of
    rw [ite_eq_right h₀]
    change ρ.of _ = a / 1024 + 2 * E.numb ρ (a % 1024)
    rw [pickB_false]
    induction E with
    | nil =>
      change ρ.of (a - a % 1024) = _
      rw [show a - a % 1024 = 1024 * (a / 1024) by omega, of_mul]
      rfl
    | num a' a₀ E ih =>
      obtain ⟨⟨h₁, h₂, h₃⟩, hE⟩ := hE
      change ρ.of (pickB (Nat.beq (a₀ % 1024) (a % 1024)) (a + a' - a₀) _) = a / 1024 +
        2 * if a₀ % 1024 = a % 1024 then (ρ.of a' - a₀ / 1024) / 2 else E.numb ρ (a % 1024)
      split
      · next h =>
        rw [h, Nat.beq_refl, pickB_true, show a + a' - a₀ = a' - 1024 * (a₀ / 1024) +
          1024 * (a / 1024) by omega, of_add]
        have h₄ := of_sub ρ h₂
        have h₅ : (a₀ / 1024) % 2 = ρ.of a' % 2 := by
          unfold odd at h₃
          rcases Nat.mod_two_eq_zero_or_one (a₀ / 1024) with h | h <;>
            rcases Nat.mod_two_eq_zero_or_one (ρ.of a') with h' | h' <;> simp_all
        omega
      · next h =>
        rw [beq_of_ne h, pickB_false]
        exact ih hE
    | zone _ _ E ih => exact ih hE.2

theorem putZone_spec (hE : E.Ok ρ) (l : List Bool) {r : Zone} (hr : r.Full (E.val ρ l)) :
    (putZone E r).Full ρ ∧ (putZone E r).den ρ = r.den (E.val ρ l) := by
  induction r with
  | leaf k => exact ⟨trivial, rfl⟩
  | pow n => exact ⟨hr, rfl⟩
  | node a b iha ihb =>
    obtain ⟨h₁, h₂⟩ := iha hr.1
    obtain ⟨h₃, h₄⟩ := ihb hr.2
    exact ⟨⟨h₁, h₃⟩, congrArg₂ (· ++ ·) h₂ h₄⟩
  | var i =>
    change (putVar E i).Full ρ ∧ (putVar E i).den ρ = E.row ρ i
    clear hr
    induction E with
    | nil => exact ⟨trivial, rfl⟩
    | num _ _ E ih => exact ih hE.2
    | zone j r E ih =>
      change (pickB (Nat.beq i j) r (putVar E i)).Full ρ ∧ (pickB (Nat.beq i j) r _).den ρ =
        if j = i then r.den ρ else E.row ρ i
      split
      · next h => rw [h, Nat.beq_refl]; exact ⟨hE.1, rfl⟩
      · next h => rw [beq_of_ne (Ne.symm h)]; exact ih hE.2

theorem putItems_spec (hE : E.Ok ρ) {z x : Items} {l L : List Bool} (hz : Sat ρ z l)
    (hx : Sat (E.val ρ l) x L) : Sat ρ (putItems E z x) L := by
  induction x generalizing L with
  | hole =>
    obtain rfl : L = l := hx
    exact hz
  | any => trivial
  | blank => exact hx
  | stat a x ih =>
    obtain ⟨l', hx, rfl⟩ := hx
    exact ⟨l', ih hx, by rw [putNum_spec hE l]⟩
  | digit d c x ih =>
    obtain ⟨hd, l', hx, rfl⟩ := hx
    exact ⟨hd, l', ih hx, by rw [putNum_spec hE l]⟩
  | zone r x ih =>
    obtain ⟨hr, l', hx, rfl⟩ := hx
    obtain ⟨h₁, h₂⟩ := putZone_spec hE l hr
    exact ⟨h₁, l', ih hx, by rw [h₂]⟩
  | comb r x ih =>
    obtain ⟨hr, l', hx, rfl⟩ := hx
    obtain ⟨h₁, h₂⟩ := putZone_spec hE l hr
    exact ⟨h₁, l', ih hx, by rw [h₂]⟩

/-! ### The use of a macro -/

theorem frontOk_spec {b₀ b : ℕ} (h : frontOk b₀ b = true) : ∃ j, ρ.of b = b₀ + 2 * j := by
  obtain ⟨h₁, h₂⟩ := and_true_iff h
  have h₁ : 1024 * b₀ ≤ b := le_of_ble h₁
  have h₂ := (same_eq ρ).mp h₂
  have h₃ := of_ge ρ h₁
  rw [show Nat.mul 1024 b₀ = 1024 * b₀ from rfl, of_mul] at h₂
  refine ⟨(ρ.of b - b₀) / 2, ?_⟩
  unfold odd at h₂
  rcases Nat.mod_two_eq_zero_or_one b₀ with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (ρ.of b) with h' | h' <;> simp_all <;> omega

theorem of_shift (ρ : Val) {b₀ b j : ℕ} (h : ρ.of b = b₀ + 2 * j) (h' : 1024 * b₀ ≤ b) (c : ℕ) :
    ρ.of (Nat.sub (Nat.add b (Nat.mul 1024 c)) (Nat.mul 1024 b₀)) = c + 2 * j := by
  change ρ.of (b + 1024 * c - 1024 * b₀) = _
  have h₁ := of_sub ρ h'
  rw [show b + 1024 * c - 1024 * b₀ = b - 1024 * b₀ + 1024 * c by omega, of_add]
  omega

theorem applyMacro_spec {ih : Runner} (hih : Sound ρ ih) {h : Hints} {b t : ℕ} {x : Items}
    {M : Macro} {L : List Bool} (hM : M.Valid) (hb : 1 ≤ ρ.of b) (hx : Sat ρ x L) :
    Spec ρ (ρ.of b) t L (applyMacro ih h b t x M) := by
  cases M with
  | none => trivial
  | good b₀ t₀ b₁ p y =>
    refine pick_or_fail (c := and (frontOk b₀ b) (Nat.ble t₀ t)) fun hc => ?_
    obtain ⟨h₁, h₂⟩ := and_true_iff hc
    have h₂ := le_of_ble h₂
    have h₃ : 1024 * b₀ ≤ b := le_of_ble (and_true_iff h₁).1
    obtain ⟨j, hj⟩ := frontOk_spec (ρ := ρ) h₁
    rcases matchItems_spec p (E := .nil) (f := fun E z => slide' ih b
      (Nat.sub (Nat.add b (Nat.mul 1024 b₁)) (Nat.mul 1024 b₀)) h (putItems E z y) (Nat.sub t t₀))
      trivial hx with h' | ⟨E', z, l, h₄, h₅, -, h₆, h₇⟩
    · rw [h']; trivial
    · rw [h₄]
      obtain ⟨L', h₈, h₉⟩ := hM _ L h₇
      have R := h₉.shift j
      rw [← hj, ← odd_add_mul b₀ j, ← hj, ← of_shift ρ hj h₃ b₁] at R
      exact slide'_spec hih (R.pos hb) (Nat.add_sub_cancel' h₂) R (putItems_spec h₅ h₆ h₈)
  | bad b₀ t₀ e p y =>
    refine pick_or_fail (c := and (frontOk b₀ b) (Nat.blt t₀ t)) fun hc => ?_
    obtain ⟨h₁, h₂⟩ := and_true_iff hc
    have h₂ : t₀ + 1 ≤ t := le_of_ble h₂
    have h₃ : 1024 * b₀ ≤ b := le_of_ble (and_true_iff h₁).1
    obtain ⟨j, hj⟩ := frontOk_spec (ρ := ρ) h₁
    rcases matchItems_spec p (E := .nil) (f := fun E z => .wrong h (Nat.sub t t₀)
      (Nat.sub (Nat.add b (Nat.mul 1024 e)) (Nat.mul 1024 b₀)) (putItems E z y))
      trivial hx with h' | ⟨E', z, l, h₄, h₅, -, h₆, h₇⟩
    · rw [h']; trivial
    · rw [h₄]
      obtain ⟨b₁, L₁, L', h₈, h₉, h₁₀⟩ := hM _ L h₇
      have R := h₉.shift j
      have R' := h₁₀.shift j
      rw [← hj, ← odd_add_mul b₀ j, ← hj] at R
      rw [← odd_add_mul b₀ j, ← hj, ← of_shift ρ hj h₃ e] at R'
      exact ⟨t₀, _, _, L', Nat.add_sub_cancel' (by omega), by change 1 ≤ t - t₀; omega,
        putItems_spec h₅ h₆ h₈, R, R'⟩

/-! ### The interpreter -/

theorem run_spec {T R : ℕ → Macro} (hT : ∀ i, (T i).Valid) (hR : ∀ i, (R i).Valid) (ρ : Val)
    (n : ℕ) : Sound ρ (run T R n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ => trivial
  | succ n ih =>
    intro h b t x L hb hx
    change Spec ρ (ρ.of b) t L (first b fun b => first t (round T R (run T R n) h x b))
    rw [first_eq, first_eq]
    refine pick_spec (c := Nat.beq t 0) (fun h₀ => ?_) fun h₀ => ?_
    · obtain rfl := Nat.eq_of_beq_eq_true h₀
      exact ⟨L, hx, rfl, rfl⟩
    · have ht := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_beq_eq_false h₀)
      cases h with
      | stop => exact plain_spec ih hb ht hx
      | wait m h => cases m <;> exact plain_spec ih hb ht hx
      | use i h => exact applyMacro_spec ih (hT i) hb hx
      | cycle h =>
        change Spec ρ (ρ.of b) t L (first (turns t x) fun i => applyMacro _ h b t x (R i))
        rw [first_eq]
        exact applyMacro_spec ih (hR _) hb hx

end Match

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.cascade
