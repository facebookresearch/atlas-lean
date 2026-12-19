/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
import Mathlib.Tactic

/-!
# One switch between bounded subtraction menus

**A turn spent switching.** With the button available the mover may remove between one and
$k_1$ counters, or pass the unchanged heap to the opponent under the permanent cap $k_2$.
This includes pushing on an empty heap. For positive caps the two phases admit exact modular
outcome tests starting at heap zero.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4 and proof, p. 15.
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy.PushButtonSubtraction

open Finset

/-- **Game with a live or spent button.** The position $(n,b)$ stores the heap size and whether
the button remains available. Removing one through the active cap ($k_1$ if live, $k_2$ if
spent) preserves the flag. A live button also allows a move to $(n,\mathrm{false})$ without
removing anything. Normal play ends only when there is no legal move.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), Definition 2.0.1, p. 5, and Theorem 4.2.4, p. 15. -/
abbrev game (k₁ k₂ : ℕ) (start : ℕ × Bool) : ImpartialGame where
  Pos := ℕ × Bool
  eqDec := inferInstance
  moves z :=
    let take := ((range z.1).filter (fun m => z.1 ≤ m + (if z.2 then k₁ else k₂))).image
      (fun m => (m, z.2))
    if z.2 then insert (z.1, false) take else take
  rank z := 2 * z.1 + z.2.toNat
  rank_lt := by
    rintro ⟨n, b⟩ ⟨m, c⟩ h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_insert, mem_image, mem_filter,
      mem_range, Prod.mk.injEq] at h
    · obtain ⟨v, ⟨hv, _⟩, rfl, rfl⟩ := h
      simp; omega
    · rcases h with ⟨rfl, rfl⟩ | ⟨v, ⟨hv,_⟩, rfl, rfl⟩ <;> simp; omega
  start := start

private abbrev P (k h n : ℕ) (b : Bool) := IsP (game k h (0, false)) (n, b)

private theorem image_quantifier (Q : ℕ → Prop) (n k : ℕ) :
    (∀ a x, x < n → n ≤ x + k → x = a → Q a) ↔ ∀ x < n, n ≤ x + k → Q x := by
  exact ⟨fun H x hx h => H x x hx h rfl, fun H _ x hx h eq => eq ▸ H x hx h⟩

private theorem spent_rec (k h n : ℕ) : P k h n false ↔
    ∀ m < n, n ≤ m + h → ¬ P k h m false := by
  unfold P
  rw [isP_iff]
  simp [game, and_imp, image_quantifier]

private theorem live_rec (k h n : ℕ) : P k h n true ↔
    ¬ P k h n false ∧ ∀ m < n, n ≤ m + k → ¬ P k h m true := by
  unfold P
  rw [isP_iff]
  simp [game, and_imp, image_quantifier]

/-- **Spent-button outcome.** In the switched subtraction game with the button already used,
a heap $n$ is losing exactly when $k_2+1$ divides $n$. Only removals up to $k_2$ are legal;
the first-phase cap has no effect. In particular an empty heap is losing in this phase.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, proof of Theorem 4.2.4, p. 15; the formula also
covers a zero subtraction cap as proved here. -/
theorem spent_isP_iff (k h n : ℕ) : IsP (game k h (n, false)) (n, false) ↔ h + 1 ∣ n := by
  change P k h n false ↔ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [spent_rec]
    constructor
    · intro avoid
      by_contra hd
      let d := n % (h + 1)
      have pos : 0 < d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
      have small : d ≤ h := Nat.lt_succ_iff.mp (Nat.mod_lt n (by omega))
      have le : d ≤ n := Nat.mod_le ..
      exact avoid (n - d) (by omega) (by omega) ((ih _ (by omega)).mpr (Nat.dvd_sub_mod n))
    · intro hn m hm near hp
      have hd := Nat.dvd_sub hn ((ih _ hm).mp hp)
      have := Nat.le_of_dvd (by omega : 0 < n - m) hd
      omega

variable {k h : ℕ}

private theorem live (n : ℕ) : P k h n true ↔
    ¬ (h + 1) ∣ n ∧ ∀ m < n, n ≤ m + k → ¬ P k h m true := by
  rw [live_rec, show P k h n false ↔ _ from spent_isP_iff k h n]

private theorem after_loss {x n : ℕ} (hx : P k h x true) (hlt : x < n) (hne : n ≤ x + k) :
    ¬ P k h n true := fun H => (live n).mp H |>.2 x hlt hne hx

private theorem next_loss {x : ℕ} (hx : P k h x true) (miss : ¬ (h + 1) ∣ x + (k + 1)) :
    P k h (x + (k + 1)) true := by
  refine (live _).mpr ⟨miss, fun m hm near => after_loss hx (by omega) (by omega)⟩

private theorem skipped {x : ℕ} (hx : P k h x true) (hit : (h + 1) ∣ x + (k + 1)) (hh : 0 < h) :
    P k h (x + (k + 1) + 1) true := by
  refine (live _).mpr ⟨fun hd => ?_, fun m hm near => ?_⟩
  · have := (Nat.dvd_add_right hit).mp hd
    have := Nat.dvd_one.mp this
    omega
  · by_cases eq : m = x + (k + 1)
    · subst m; exact fun H => (live _).mp H |>.1 hit
    · exact after_loss hx (by omega) (by omega)

private theorem one_loss (k : ℕ) (hh : 0 < h) : P k h 1 true := by
  refine (live _).mpr ⟨fun hd => by have := Nat.dvd_one.mp hd; omega, fun m hm _ => ?_⟩
  obtain rfl : m = 0 := by omega
  exact fun H => (live _).mp H |>.1 (dvd_zero _)

-- A strip of consecutive candidate losses spaced k+1 apart, up to the first candidate whose
-- heap is already losing after a push.
private theorem strip {base b : ℕ} (hb : P k h base true)
    (miss : ∀ j, 0 < j → j ≤ b → ¬ (h + 1) ∣ base + (k + 1) * j) :
    P k h (base + (k + 1) * b) true := by
  induction b with
  | zero => simpa using hb
  | succ b ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact next_loss (ih fun j hj hle => miss j hj (by omega))
      (by simpa only [Nat.mul_succ, ← Nat.add_assoc] using miss (b + 1) (by omega) le_rfl)

-- If n is r steps past a known losing heap with 0 ≤ r ≤ k, only r = 0 can itself lose.
private theorem within_strip {x r : ℕ} (hx : P k h x true) (hr : r ≤ k) :
    P k h (x + r) true ↔ r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hp
  · simpa using hx
  · exact iff_of_false (after_loss hx (by omega) (by omega)) (by omega)

private theorem no_collision (hk : 0 < k) (hh : 0 < h)
    (miss : ∀ j, ¬ (h + 1) ∣ (k + 1) * j + 1) (n : ℕ) : P k h n true ↔ n % (k + 1) = 1 := by
  cases n with
  | zero =>
    simp only [Nat.zero_mod, Nat.zero_ne_one, iff_false]
    exact fun H => (live _).mp H |>.1 (dvd_zero _)
  | succ n =>
    let r := n % (k + 1)
    let j := n / (k + 1)
    have hr : r < k + 1 := Nat.mod_lt _ (by omega)
    have split : r + (k + 1) * j = n := Nat.mod_add_div ..
    have hx := strip (k := k) (b := j) (one_loss k hh)
      (fun a _ _ => by simpa only [Nat.add_comm 1] using miss a)
    have eq : n + 1 = (1 + (k + 1) * j) + r := by omega
    rw [eq, within_strip hx (by omega), show 1 + (k + 1) * j + r = (r + 1) + (k + 1) * j by omega,
      Nat.add_mul_mod_self_left]
    rcases Nat.eq_zero_or_pos r with hz | hp
    · simp [hz, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
    · by_cases last : r = k
      · simp [last, Nat.ne_of_gt (by omega : 0 < k)]
      · simp [Nat.mod_eq_of_lt (by omega : r + 1 < k + 1), hp.ne']

private theorem collision (hk : 0 < k) (hh : 0 < h) {a : ℕ}
    (hit : (h + 1) ∣ (k + 1) * a + 1) (early : ∀ j < a, ¬ (h + 1) ∣ (k + 1) * j + 1) (n : ℕ) :
    P k h n true ↔ (n % ((k + 1) * a + 1)) % (k + 1) = 1 := by
  let s := k + 1
  let D := s * a + 1
  have ha : 0 < a := by
    by_contra! hz
    obtain rfl : a = 0 := by omega
    simp at hit
    omega
  have hitQ (q : ℕ) : h + 1 ∣ D * q := dvd_mul_of_dvd_left hit _
  have miss (q j : ℕ) (hj : j < a) : ¬ (h + 1) ∣ (D * q + 1) + s * j := by
    have eq : (D * q + 1) + s * j = D * q + (s * j + 1) := by omega
    rw [eq, Nat.dvd_add_right (hitQ q)]
    exact early j hj
  have start (q : ℕ) : P k h (D * q + 1) true := by
    induction q with
    | zero => simpa using one_loss k hh
    | succ q ih =>
      have H := strip (b := a - 1) ih (fun j _ hj => miss q j (by omega))
      have eq : (D * q + 1 + s * (a - 1)) + s = D * q + D := by
        have hmul := congrArg (s * ·) (Nat.sub_add_cancel (by omega : 1 ≤ a))
        simp only [Nat.mul_add, Nat.mul_one] at hmul
        dsimp [D]; omega
      have edge : h + 1 ∣ (D * q + 1 + s * (a - 1)) + s := eq ▸ (Nat.dvd_add (hitQ q) hit)
      have next := skipped H edge hh
      change P k h ((D * q + 1 + s * (a - 1)) + s + 1) true at next
      rwa [Nat.mul_succ, ← eq]
  let r := n % D
  let q := n / D
  have hr : r < D := Nat.mod_lt _ (by dsimp [D]; omega)
  have split : r + D * q = n := Nat.mod_add_div ..
  change P k h n true ↔ r % s = 1
  by_cases hz : r = 0
  · rw [← split, hz, Nat.zero_add, Nat.zero_mod]
    exact iff_of_false (fun H => (live _).mp H |>.1 (hitQ q)) (by decide)
  · let j := (r - 1) / s
    let t := (r - 1) % s
    have ht : t < s := Nat.mod_lt _ (by dsimp [s]; omega)
    have decomp : t + s * j = r - 1 := Nat.mod_add_div ..
    have hj : j < a := (Nat.div_lt_iff_lt_mul (by dsimp [s]; omega)).mpr (by
      dsimp [D] at hr; rw [Nat.mul_comm]; omega)
    have H := strip (b := j) (start q) (fun b _ hb => miss q b (by omega))
    rw [show n = (D * q + 1 + s * j) + t by omega, within_strip H (by dsimp [s] at ht; omega)]
    rw [show r = (t + 1) + s * j by omega, Nat.add_mul_mod_self_left]
    rcases Nat.eq_zero_or_pos t with ht0 | htp
    · simp [ht0, Nat.mod_eq_of_lt (by dsimp [s]; omega : 1 < s)]
    · by_cases he : t + 1 = s
      · simp [he, htp.ne']
      · simp [Nat.mod_eq_of_lt (by omega : t + 1 < s), htp.ne']

open Classical in
/-- **Period of the live-button outcome test.** Put $s=k_1+1$ and $t=k_2+1$. If some
nonnegative $a$ solves $t\mid sa+1$, use the smallest such $a$ and return $sa+1$; if there is
no solution, return $s$. For positive caps any such first solution is positive.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4, p. 15. -/
noncomputable def period (k h : ℕ) : ℕ :=
  if H : ∃ a : ℕ, h + 1 ∣ (k + 1) * a + 1 then (k + 1) * Nat.find H + 1 else k + 1

/-- **Live-button losing heaps.** Let $k_1,k_2>0$ be the removal caps before and after the
switch, and $D$ the period defined by the first solution $a\ge0$ of
$(k_1+1)a\equiv-1\pmod{k_2+1}$: $D=(k_1+1)a+1$ if it exists, otherwise $D=k_1+1$.
At every heap $n$, before the switch the next player loses exactly if the remainder of $n$
modulo $D$ is $1$ modulo $k_1+1$. In particular heap zero wins before the switch, since the
button itself remains playable even there.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4 and proof, p. 15; the residue
test spells out the losing heaps in the proof's period block. -/
theorem live_isP_iff {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (n : ℕ) :
    IsP (game k h (n, true)) (n, true) ↔ n % period k h % (k + 1) = 1 := by
  classical
  change P k h n true ↔ _
  unfold period
  split
  next H => exact collision hk hh (Nat.find_spec H) (fun j hj => Nat.find_min H hj) n
  next H => simpa only [Nat.mod_mod] using no_collision hk hh (not_exists.mp H) n

/-- **Least positive outcome period.** With positive caps $k_1,k_2$, put $s=k_1+1$ and $t=k_2+1$.
If $t$ divides $sa+1$ for a nonnegative integer $a$, the first such $a$ gives the least positive
period $sa+1$ of the live-button losing heaps. Otherwise the least positive period is $s$.
The equivalence between losing at $n$ and at its shift holds from $n=0$.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4, p. 15, for the period; its
minimality among all positive shifts is proved here. -/
theorem least_live_period {k h : ℕ} (hk : 0 < k) (hh : 0 < h) :
    IsLeast {d : ℕ | 0 < d ∧ ∀ n, IsP (game k h (n + d, true)) (n + d, true) ↔
      IsP (game k h (n, true)) (n, true)} (period k h) := by
  classical
  let s := k + 1
  let D := period k h
  have hs : 1 < s := by dsimp [s]; omega
  constructor
  · refine ⟨?_, fun n => ?_⟩
    · unfold period; split <;> omega
    · simp only [live_isP_iff hk hh, Nat.add_mod_right]
  · rintro d ⟨hd, shift⟩
    have same (n : ℕ) : n % D % s = 1 → (n + d) % D % s = 1 := by
      simpa only [live_isP_iff hk hh] using (shift n).mpr
    have atOne : (1 + d) % D % s = 1 := (live_isP_iff hk hh _).mp ((shift 1).mpr (one_loss k hh))
    change D ≤ d
    by_contra! ltD
    have h1 : 1 + d < D := by
      by_contra! h1
      rw [show 1 + d = D by omega, Nat.mod_self, Nat.zero_mod] at atOne
      contradiction
    rw [Nat.mod_eq_of_lt h1] at atOne
    have div : s ∣ d := ⟨(1 + d) / s, by have := Nat.mod_add_div (1 + d) s; omega⟩
    have sd := Nat.le_of_dvd hd div
    by_cases H : ∃ a : ℕ, h + 1 ∣ s * a + 1
    · let a := Nat.find H
      have he : D = s * a + 1 := dite_eq_left H
      have ha : 1 ≤ a := by
        by_contra! hz
        have hit := Nat.find_spec H
        change h + 1 ∣ s * a + 1 at hit
        simp [show a = 0 by omega] at hit
        omega
      let z := 1 + s * (a - 1)
      have edge : z + s = D := by
        have := congrArg (s * ·) (Nat.sub_add_cancel ha)
        simp only [Nat.mul_add, Nat.mul_one] at this
        dsimp [z]; omega
      have good : z % D % s = 1 := by
        rw [Nat.mod_eq_of_lt (by omega : z < D)]
        exact (Nat.add_mul_mod_self_left 1 s (a - 1)).trans (Nat.mod_eq_of_lt hs)
      have bad := same z good
      rw [Nat.mod_eq_sub_mod (by omega : D ≤ z + d), show z + d - D = d - s by omega,
        Nat.mod_eq_of_lt (by omega : d - s < D),
        Nat.mod_eq_zero_of_dvd (Nat.dvd_sub div (dvd_refl s))] at bad
      contradiction
    · have he : D = s := dite_eq_right H
      omega

end MetaMathlibExt.SpragueGrundy.PushButtonSubtraction
