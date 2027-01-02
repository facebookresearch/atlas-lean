/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import Mathlib.Tactic

/-!
# Five-state machines with at most 4098 ones and 47,176,870 steps

A machine is *good* when it halts within a fixed number of steps or never, and when at most 4098
cells hold a one whenever it halts. This notion is stable under reflection and renaming of states,
so that it is enough to study machines whose first instruction writes a one, moves right and enters
the second state. Another machine may first take steps in which it writes only blanks, but at most
four of them before it halts or writes a one, if either ever happens. The bound for a good machine
leaves room for them, unless all instructions for blank cells write a one or halt, so that there are
no such steps.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- At most 4098 cells hold a one. -/
def Few (t : ℤ → Fin 2) : Prop :=
  ∃ S : Finset ℤ, S.card ≤ 4098 ∧ ∀ i, t i = 1 → i ∈ S

/-- If the machine halts when it is started in the configuration `c`, then it does so within `n`
steps, and there are at most 4098 ones. -/
def GoodAt (n : ℕ) (M : Machine 5) (c : Config 5) : Prop :=
  ∀ t, ((step M)^[t] c).state = none → Few ((step M)^[t] c).tape ∧ ((step M)^[n] c).state = none

/-- Every instruction for a blank cell writes a one or halts. -/
def Eager (M : Machine 5) : Prop := ∀ q, (M q 0).1 = 1 ∨ (M q 0).2.2 = none

/-- If the machine halts on the blank tape, it leaves at most 4098 ones and takes at most
47,176,866 steps, or 47,176,870 steps if every instruction for a blank cell writes a one or
halts. -/
def Good (M : Machine 5) : Prop :=
  GoodAt 47176866 M (initial 5) ∨ Eager M ∧ GoodAt 47176870 M (initial 5)

theorem haltTime_le_of_goodAt {M : Machine 5} {n : ℕ} (h : GoodAt n M (initial 5))
    (hM : Halts M) : haltTime M hM ≤ n :=
  haltTime_le M hM (h _ (haltsWithin_haltTime M hM)).2

theorem scoreOf_le_of_goodAt {M : Machine 5} {n : ℕ} (h : GoodAt n M (initial 5)) :
    scoreOf M ≤ 4098 := by
  by_cases hM : Halts M
  · obtain ⟨S, hS, hmem⟩ := (h (haltTime M hM) (haltsWithin_haltTime M hM)).1
    rw [scoreOf, dite_eq_left hM]
    exact (Finset.card_le_card fun i hi => hmem i (Finset.mem_filter.mp hi).2).trans hS
  · rw [scoreOf, dite_eq_right hM]
    exact Nat.zero_le _

theorem goodAt_of_step {M : Machine 5} {c : Config 5} {n : ℕ} (hc : c.state ≠ none)
    (h : GoodAt n M (step M c)) : GoodAt (n + 1) M c := by
  intro t ht
  cases t with
  | zero => exact absurd ht hc
  | succ t => exact h t ht

theorem goodAt_of_iterate {M : Machine 5} {c : Config 5} {m : ℕ} (n : ℕ)
    (hc : ∀ k < n, ((step M)^[k] c).state ≠ none)
    (h : GoodAt m M ((step M)^[n] c)) : GoodAt (m + n) M c := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    exact goodAt_of_step (hc 0 n.succ_pos) (ih (fun k hk => hc (k + 1) (by omega)) h)

theorem goodAt_of_not_halts {M : Machine 5} {c : Config 5} {n : ℕ}
    (h : ∀ t, ((step M)^[t] c).state ≠ none) : GoodAt n M c :=
  fun t ht => absurd ht (h t)

theorem good_of_not_halts {M : Machine 5} (h : ¬ Halts M) : Good M :=
  .inl (goodAt_of_not_halts fun t ht => h ⟨t, ht⟩)

theorem few_run {M : Machine 5} {t : ℕ} (ht : t ≤ 4098) : Few (run M t).tape :=
  ⟨(Finset.Icc (-(t : ℤ)) t).filter fun i => (run M t).tape i = 1,
    (onesAt_le_steps M t).trans ht,
    fun _ hi => Finset.mem_filter.mpr ⟨mem_window_of_tape_eq_one M t hi, hi⟩⟩

theorem iterate_of_state_none {M : Machine 5} {c : Config 5} (hc : c.state = none) (k : ℕ) :
    (step M)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_of_state_none M hc]

theorem GoodAt.mono {M : Machine 5} {c : Config 5} {m n : ℕ} (h : GoodAt m M c) (hmn : m ≤ n) :
    GoodAt n M c := by
  intro t ht
  obtain ⟨hf, hm⟩ := h t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_of_state_none hm]
  exact ⟨hf, hm⟩

theorem goodAt_of_haltsWithin {M : Machine 5} {t : ℕ} (h : HaltsWithin M t) (ht : t ≤ 4098) :
    GoodAt t M (initial 5) := by
  refine fun s _ => ⟨?_, h⟩
  change Few (run M s).tape
  rcases Nat.lt_or_ge s t with hst | hst
  · exact few_run (hst.le.trans ht)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    have : run M (t + k) = run M t := by
      rw [Nat.add_comm, run, Function.iterate_add_apply]
      exact iterate_of_state_none h k
    rw [this]
    exact few_run ht

theorem good_of_haltsWithin {M : Machine 5} {t : ℕ} (h : HaltsWithin M t) (ht : t ≤ 4098) :
    Good M :=
  .inl ((goodAt_of_haltsWithin h ht).mono (by omega))

/-- Let `f` be a map of configurations that commutes with the step functions of `M` and `N`. Suppose
that for every `c`, the state of `f c` is `none` exactly when that of `c` is, and `Few (f c).tape`
implies `Few c.tape`. Then `GoodAt n N (f c)` implies `GoodAt n M c`. -/
theorem goodAt_of_semiconj {M N : Machine 5} (f : Config 5 → Config 5)
    (hstep : ∀ c, f (step M c) = step N (f c))
    (hstate : ∀ c, (f c).state = none ↔ c.state = none)
    (hfew : ∀ c, Few (f c).tape → Few c.tape) {c : Config 5} {n : ℕ} (h : GoodAt n N (f c)) :
    GoodAt n M c := by
  intro t ht
  have key : ∀ t, f ((step M)^[t] c) = (step N)^[t] (f c) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', hstep, ih, Function.iterate_succ_apply']
  obtain ⟨hf, hn⟩ := h t (key t ▸ (hstate _).mpr ht)
  exact ⟨hfew _ (key t ▸ hf), (hstate _).mp (key n ▸ hn)⟩

/-- Move the head and the tape by `k` cells. -/
def translate (k : ℤ) (c : Config 5) : Config 5 :=
  ⟨c.state, c.head + k, fun i => c.tape (i - k)⟩

theorem translate_step (k : ℤ) (M : Machine 5) (c : Config 5) :
    translate k (step M c) = step M (translate k c) := by
  cases h : c.state with
  | none =>
    rw [step_of_state_none M h, step_of_state_none M (show (translate k c).state = none from h)]
  | some q =>
    rw [step_of_state_some M h, step_of_state_some M (show (translate k c).state = some q from h)]
    simp only [translate, add_sub_cancel_right, add_right_comm]
    congr 1
    funext i
    by_cases hi : i = c.head + k
    · subst hi
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (by omega)]

theorem Few.of_embedding {s t : ℤ → Fin 2} (f : ℤ ↪ ℤ) (h : ∀ i, t i = 1 → s (f i) = 1)
    (hs : Few s) : Few t := by
  obtain ⟨S, hS, hmem⟩ := hs
  refine ⟨S.preimage f f.injective.injOn, ?_, fun i hi => ?_⟩
  · exact (Finset.card_le_card_of_injOn f (fun i hi => Finset.mem_preimage.mp hi)
      f.injective.injOn).trans hS
  · exact Finset.mem_preimage.mpr (hmem _ (h i hi))

theorem goodAt_of_translate (k : ℤ) {M : Machine 5} {c : Config 5} {n : ℕ}
    (h : GoodAt n M (translate k c)) : GoodAt n M c :=
  goodAt_of_semiconj (translate k) (translate_step k M) (fun _ => .rfl)
    (fun c => Few.of_embedding (Equiv.addRight k).toEmbedding fun i hi => by
      simpa [translate] using hi) h

/-- The opposite head movement. -/
def Opp : Move → Move
  | .left => .right
  | .right => .left

theorem Opp_shift (d : Move) : (Opp d).shift = -d.shift := by cases d <;> rfl

/-- The mirror image of a machine. -/
def mirror (M : Machine 5) : Machine 5 := fun q a => ((M q a).1, Opp (M q a).2.1, (M q a).2.2)

/-- The mirror image of a configuration. -/
def mirrorConfig (c : Config 5) : Config 5 := ⟨c.state, -c.head, fun i => c.tape (-i)⟩

theorem mirrorConfig_step (M : Machine 5) (c : Config 5) :
    mirrorConfig (step M c) = step (mirror M) (mirrorConfig c) := by
  cases h : c.state with
  | none =>
    rw [step_of_state_none M h,
      step_of_state_none _ (show (mirrorConfig c).state = none from h)]
  | some q =>
    rw [step_of_state_some M h, step_of_state_some _ (show (mirrorConfig c).state = some q from h)]
    simp only [mirrorConfig, mirror, neg_neg, Opp_shift, neg_add]
    congr 1
    funext i
    by_cases hi : i = -c.head
    · subst hi
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (by omega)]

theorem goodAt_of_mirror {M : Machine 5} {c : Config 5} {n : ℕ}
    (h : GoodAt n (mirror M) (mirrorConfig c)) : GoodAt n M c :=
  goodAt_of_semiconj mirrorConfig (mirrorConfig_step M) (fun _ => .rfl)
    (fun c => Few.of_embedding (Equiv.neg ℤ).toEmbedding fun i hi => by
      simpa [mirrorConfig] using hi) h

theorem good_of_mirror {M : Machine 5} (h : Good (mirror M)) : Good M :=
  h.imp goodAt_of_mirror fun h => ⟨h.1, goodAt_of_mirror h.2⟩

/-- Rename the states of a machine. -/
def rename (e : Equiv.Perm (Fin 5)) (M : Machine 5) : Machine 5 :=
  fun q a => ((M (e.symm q) a).1, (M (e.symm q) a).2.1, (M (e.symm q) a).2.2.map e)

/-- Rename the state of a configuration. -/
def renameConfig (e : Equiv.Perm (Fin 5)) (c : Config 5) : Config 5 :=
  ⟨c.state.map e, c.head, c.tape⟩

theorem renameConfig_step (e : Equiv.Perm (Fin 5)) (M : Machine 5) (c : Config 5) :
    renameConfig e (step M c) = step (rename e M) (renameConfig e c) := by
  cases h : c.state with
  | none => rw [step_of_state_none M h, step_of_state_none _ (by simp [renameConfig, h])]
  | some q =>
    rw [step_of_state_some M h, step_of_state_some _ (show (renameConfig e c).state = some (e q) by
      simp [renameConfig, h])]
    simp [rename, renameConfig]

theorem goodAt_of_rename (e : Equiv.Perm (Fin 5)) {M : Machine 5} {c : Config 5} {n : ℕ}
    (h : GoodAt n (rename e M) (renameConfig e c)) : GoodAt n M c :=
  goodAt_of_semiconj (renameConfig e) (renameConfig_step e M)
    (fun _ => Option.map_eq_none_iff) (fun _ h => h) h

theorem Eager.of_rename (e : Equiv.Perm (Fin 5)) {M : Machine 5} (h : Eager (rename e M)) :
    Eager M := fun q => by simpa [rename] using h (e q)

theorem initial_five : initial 5 = ⟨some 0, 0, fun _ => 0⟩ := rfl

theorem good_of_rename (e : Equiv.Perm (Fin 5)) (he : e 0 = 0) {M : Machine 5}
    (h : Good (rename e M)) : Good M := by
  have h₀ : ∀ {n}, GoodAt n (rename e M) (initial 5) → GoodAt n M (initial 5) := fun h => by
    apply goodAt_of_rename e
    rw [initial_five, renameConfig, Option.map_some, he]
    exact h
  exact h.imp h₀ fun h => ⟨h.1.of_rename e, h₀ h.2⟩

theorem run_rename (e : Equiv.Perm (Fin 5)) (he : e 0 = 0) (M : Machine 5) (t : ℕ) :
    run (rename e M) t = renameConfig e (run M t) := by
  induction t with
  | zero =>
    change initial 5 = renameConfig e (initial 5)
    rw [initial_five, renameConfig, Option.map_some, he]
  | succ t ih => rw [run_succ, run_succ, ih, renameConfig_step]

/-- A machine that keeps moving right in its first state never halts. -/
theorem not_halts_of_march {M : Machine 5} {w : Fin 2} (h : M 0 0 = (w, .right, some 0)) :
    ¬ Halts M := by
  have key : ∀ t : ℕ, (run M t).state = some 0 ∧ (run M t).head = t ∧
      ∀ i : ℤ, t ≤ i → (run M t).tape i = 0 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨hs, hh, ht⟩ := ih
      rw [run_succ, step_of_state_some M hs, hh, ht t le_rfl, h]
      refine ⟨rfl, ?_, fun i hi => ?_⟩
      · simp [Move.shift]
      · push_cast at hi
        change Function.update (run M t).tape t w i = 0
        rw [Function.update_of_ne (by omega)]
        exact ht i (by omega)
  rintro ⟨t, ht⟩
  rw [HaltsWithin, (key t).1] at ht
  exact Option.some_ne_none _ ht

theorem good_of_right {M : Machine 5} {q : Option (Fin 5)} (h : M 0 0 = (1, .right, q))
    (H : ∀ N : Machine 5, N 0 0 = (1, .right, some 1) → Good N) : Good M := by
  cases q with
  | none =>
    apply good_of_haltsWithin (t := 1) _ (by norm_num)
    change (step M (initial 5)).state = none
    rw [step_state_of_some M (show (initial 5).state = some 0 from rfl)]
    exact congrArg (·.2.2) h
  | some r =>
    by_cases hr : r = 0
    · subst hr
      exact good_of_not_halts (not_halts_of_march h)
    · have h01 : (1 : Fin 5) ≠ 0 := by decide
      have he : Equiv.swap r 1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hr) h01.symm
      apply good_of_rename (Equiv.swap r 1) he
      apply H
      simp [rename, he, h]

/-- If the machine runs on a blank tape for `s` steps, but halts or writes a one in the next step,
then `s ≤ 4`: a machine that enters a state twice in this way goes on like this forever. -/
theorem le_four_of_blank {M : Machine 5} {s : ℕ}
    (h : ∀ k ≤ s, (run M k).state ≠ none ∧ (run M k).tape = fun _ => 0)
    (hs : ¬ ((run M (s + 1)).state ≠ none ∧ (run M (s + 1)).tape = fun _ => 0)) : s ≤ 4 := by
  choose! q hq using fun k hk => Option.ne_none_iff_exists'.mp (h k hk).1
  have key : ∀ i j, i < j → j ≤ s → q i ≠ q j := by
    intro i j hij hj heq
    have h₀ : translate ((run M j).head - (run M i).head) (run M i) = run M j := by
      rw [show run M j = ⟨some (q i), (run M j).head, fun _ => 0⟩ by
        rw [← (h j hj).2, heq, ← hq j hj]]
      simp only [translate, hq i (by omega), (h i (by omega)).2]
      congr 1
      ring
    have h₁ : ∀ k, translate ((run M j).head - (run M i).head) (run M (i + k)) =
        run M (j + k) := by
      intro k
      induction k with
      | zero => exact h₀
      | succ k ih => rw [← Nat.add_assoc, run_succ, translate_step, ih, ← run_succ, Nat.add_assoc]
    have h₂ := h (i + (s + 1 - j)) (by omega)
    have h₃ := h₁ (s + 1 - j)
    rw [show j + (s + 1 - j) = s + 1 by omega] at h₃
    rw [← h₃] at hs
    exact hs ⟨h₂.1, by simp only [translate, h₂.2]⟩
  have hinj : Set.InjOn q (Finset.range (s + 1)) := by
    intro i hi j hj heq
    have hi : i < s + 1 := Finset.mem_range.mp hi
    have hj : j < s + 1 := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd heq (key i j hij (by omega))
    · exact hij
    · exact absurd heq.symm (key j i hij (by omega))
  have := Finset.card_le_card_of_injOn q (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- It is enough to study machines whose first instruction writes a one, moves right and
enters the second state. -/
theorem goodAt_of_normalized (H : ∀ N : Machine 5, N 0 0 = (1, .right, some 1) → Good N)
    (M : Machine 5) : GoodAt 47176870 M (initial 5) := by
  by_cases hblank : ∀ t, (run M t).state ≠ none ∧ (run M t).tape = fun _ => 0
  · exact goodAt_of_not_halts fun t => (hblank t).1
  push Not at hblank
  classical
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hblank = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h₀ =>
    absurd (Nat.find_spec hblank) (by rw [h₀]; exact fun h => h (Option.some_ne_none _) rfl)
  have hbefore : ∀ k ≤ s, (run M k).state ≠ none ∧ (run M k).tape = fun _ => 0 := by
    intro k hk
    have := Nat.find_min hblank (show k < Nat.find hblank by omega)
    push Not at this
    exact this
  have hafter : ¬ ((run M (s + 1)).state ≠ none ∧ (run M (s + 1)).tape = fun _ => 0) := by
    have := Nat.find_spec hblank
    rw [hs] at this
    exact fun h => this h.1 h.2
  have hs₄ := le_four_of_blank hbefore hafter
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hbefore s le_rfl).1
  have hconf : run M s = ⟨some q, (run M s).head, fun _ => 0⟩ := by
    rw [← hq, ← (hbefore s le_rfl).2]
  obtain ⟨w, d, nx, hM⟩ : ∃ w d nx, M q 0 = (w, d, nx) := ⟨_, _, _, rfl⟩
  cases nx with
  | none =>
    refine (goodAt_of_haltsWithin (t := s + 1) ?_ (by omega)).mono (by omega)
    rw [HaltsWithin, run_succ, hconf, step_state_of_some M rfl, hM]
  | some r =>
    obtain rfl : w = 1 := by
      by_contra hne
      have h₀ : w = 0 := by
        have : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
        exact this w hne
      refine hafter ⟨?_, ?_⟩ <;> rw [run_succ, hconf, step_of_state_some M rfl, hM]
      · exact Option.some_ne_none r
      · rw [h₀]
        exact Function.update_eq_self _ _
    have hN : rename (Equiv.swap 0 q) M 0 0 = (1, d, some (Equiv.swap 0 q r)) := by
      simp [rename, hM]
    have back : ∀ n, GoodAt n (rename (Equiv.swap 0 q) M) (initial 5) →
        GoodAt (n + s) M (initial 5) := by
      intro n h
      apply goodAt_of_iterate s fun k hk => (hbefore k hk.le).1
      change GoodAt n M (run M s)
      rw [hconf]
      apply goodAt_of_translate (-(run M s).head)
      apply goodAt_of_rename (Equiv.swap 0 q)
      rwa [show renameConfig (Equiv.swap 0 q)
        (translate (-(run M s).head) ⟨some q, (run M s).head, fun _ => 0⟩) = initial 5 by
          simp [renameConfig, translate, initial_five]]
    have hgood : Good (rename (Equiv.swap 0 q) M) := by
      cases d with
      | right => exact good_of_right hN H
      | left =>
        apply good_of_mirror
        exact good_of_right (q := some (Equiv.swap 0 q r)) (by simp [mirror, hN, Opp]) H
    rcases hgood with h | ⟨he, h⟩
    · exact (back _ h).mono (by omega)
    · obtain rfl : s = 0 := by
        by_contra hne
        obtain ⟨h₁, h₂⟩ := hbefore 1 (by omega)
        have hst : run M 1 = _ := step_of_state_some M (c := initial 5) rfl
        rw [hst] at h₁ h₂
        rcases he.of_rename _ 0 with h | h
        · have := congrFun h₂ 0
          change Function.update (fun _ => (0 : Fin 2)) (0 : ℤ) (M 0 0).1 0 = 0 at this
          rw [Function.update_self, h] at this
          exact one_ne_zero this
        · exact h₁ h
      exact back _ h

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
