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
# Five-state machines with at most 4098 ones

A machine is *good* when at most 4098 cells hold a one whenever it halts. This notion is stable
under translation, reflection and renaming of states, so that it is enough to study machines
whose first instruction writes a one, moves right and enters the second state.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- At most 4098 cells hold a one. -/
def Few (t : ℤ → Fin 2) : Prop :=
  ∃ S : Finset ℤ, S.card ≤ 4098 ∧ ∀ i, t i = 1 → i ∈ S

/-- Every halting configuration reached from `c` has at most 4098 ones. -/
def GoodAt (M : Machine 5) (c : Config 5) : Prop :=
  ∀ t, ((step M)^[t] c).state = none → Few ((step M)^[t] c).tape

/-- If the machine halts on the blank tape, it leaves at most 4098 ones. -/
def Good (M : Machine 5) : Prop := GoodAt M (initial 5)

theorem scoreOf_le_of_good {M : Machine 5} (h : Good M) : scoreOf M ≤ 4098 := by
  by_cases hM : Halts M
  · obtain ⟨S, hS, hmem⟩ := h (haltTime M hM) (haltsWithin_haltTime M hM)
    rw [scoreOf, dite_eq_left hM]
    exact (Finset.card_le_card fun i hi => hmem i (Finset.mem_filter.mp hi).2).trans hS
  · rw [scoreOf, dite_eq_right hM]
    exact Nat.zero_le _

theorem goodAt_of_step {M : Machine 5} {c : Config 5} (hc : c.state ≠ none)
    (h : GoodAt M (step M c)) : GoodAt M c := by
  intro t ht
  cases t with
  | zero => exact absurd ht hc
  | succ t => exact h t ht

theorem goodAt_of_iterate {M : Machine 5} {c : Config 5} (n : ℕ)
    (hc : ∀ k < n, ((step M)^[k] c).state ≠ none)
    (h : GoodAt M ((step M)^[n] c)) : GoodAt M c := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    exact goodAt_of_step (hc 0 n.succ_pos) (ih (fun k hk => hc (k + 1) (by omega)) h)

theorem goodAt_of_not_halts {M : Machine 5} {c : Config 5}
    (h : ∀ t, ((step M)^[t] c).state ≠ none) : GoodAt M c :=
  fun t ht => absurd ht (h t)

theorem good_of_not_halts {M : Machine 5} (h : ¬ Halts M) : Good M :=
  goodAt_of_not_halts fun t ht => h ⟨t, ht⟩

theorem few_run {M : Machine 5} {t : ℕ} (ht : t ≤ 4098) : Few (run M t).tape :=
  ⟨(Finset.Icc (-(t : ℤ)) t).filter fun i => (run M t).tape i = 1,
    (onesAt_le_steps M t).trans ht,
    fun _ hi => Finset.mem_filter.mpr ⟨mem_window_of_tape_eq_one M t hi, hi⟩⟩

theorem iterate_of_state_none {M : Machine 5} {c : Config 5} (hc : c.state = none) (k : ℕ) :
    (step M)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_of_state_none M hc]

theorem good_of_halted {M : Machine 5} {t : ℕ} (h : (run M t).state = none)
    (hf : Few (run M t).tape) (hall : t ≤ 4098 ∨ (∀ s < t, (run M s).state ≠ none)) :
    Good M := by
  intro s hs
  change Few (run M s).tape
  rcases Nat.lt_or_ge s t with hst | hst
  · rcases hall with ht | hall
    · exact few_run (hst.le.trans ht)
    · exact absurd hs (hall s hst)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    have : run M (t + k) = run M t := by
      rw [Nat.add_comm, run, Function.iterate_add_apply]
      exact iterate_of_state_none h k
    rw [this]
    exact hf

theorem good_of_haltsWithin {M : Machine 5} {t : ℕ} (h : HaltsWithin M t) (ht : t ≤ 4098) :
    Good M :=
  good_of_halted h (few_run ht) (.inl ht)

/-- A map of configurations that commutes with the step functions transports goodness. -/
theorem goodAt_of_semiconj {M N : Machine 5} (f : Config 5 → Config 5)
    (hstep : ∀ c, f (step M c) = step N (f c))
    (hstate : ∀ c, c.state = none → (f c).state = none)
    (hfew : ∀ c, Few (f c).tape → Few c.tape) {c : Config 5} (h : GoodAt N (f c)) :
    GoodAt M c := by
  intro t ht
  have key : ∀ t, f ((step M)^[t] c) = (step N)^[t] (f c) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', hstep, ih, Function.iterate_succ_apply']
  exact hfew _ (key t ▸ h t (key t ▸ hstate _ ht))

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

theorem goodAt_of_translate (k : ℤ) {M : Machine 5} {c : Config 5}
    (h : GoodAt M (translate k c)) : GoodAt M c :=
  goodAt_of_semiconj (translate k) (translate_step k M) (fun _ h => h)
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

theorem goodAt_of_mirror {M : Machine 5} {c : Config 5}
    (h : GoodAt (mirror M) (mirrorConfig c)) : GoodAt M c :=
  goodAt_of_semiconj mirrorConfig (mirrorConfig_step M) (fun _ h => h)
    (fun c => Few.of_embedding (Equiv.neg ℤ).toEmbedding fun i hi => by
      simpa [mirrorConfig] using hi) h

theorem good_of_mirror {M : Machine 5} (h : Good (mirror M)) : Good M := goodAt_of_mirror h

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

theorem goodAt_of_rename (e : Equiv.Perm (Fin 5)) {M : Machine 5} {c : Config 5}
    (h : GoodAt (rename e M) (renameConfig e c)) : GoodAt M c :=
  goodAt_of_semiconj (renameConfig e) (renameConfig_step e M)
    (fun c hc => by simp [renameConfig, hc]) (fun _ h => h) h

theorem initial_five : initial 5 = ⟨some 0, 0, fun _ => 0⟩ := rfl

theorem good_of_rename (e : Equiv.Perm (Fin 5)) (he : e 0 = 0) {M : Machine 5}
    (h : Good (rename e M)) : Good M := by
  apply goodAt_of_rename e
  rw [initial_five, renameConfig, Option.map_some, he]
  exact h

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

/-- It is enough to study machines whose first instruction writes a one, moves right and
enters the second state. -/
theorem good_of_normalized (H : ∀ N : Machine 5, N 0 0 = (1, .right, some 1) → Good N)
    (M : Machine 5) : Good M := by
  by_cases hblank : ∀ t, (run M t).tape = fun _ => 0
  · intro t _
    refine ⟨∅, by simp, fun i hi => ?_⟩
    change (run M t).tape i = 1 at hi
    rw [hblank t] at hi
    exact absurd hi (by simp)
  · push Not at hblank
    classical
    let t := Nat.find hblank
    have ht : (run M t).tape ≠ fun _ => 0 := Nat.find_spec hblank
    have hpos : t ≠ 0 := by
      intro h0
      rw [h0] at ht
      exact ht rfl
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hblank' : (run M s).tape = fun _ => 0 := by
      by_contra hne
      exact Nat.find_min hblank (show s < t by omega) hne
    rw [hs, Nat.succ_eq_add_one, run_succ] at ht
    obtain ⟨q, hq⟩ : ∃ q, (run M s).state = some q := by
      apply Option.ne_none_iff_exists'.mp
      intro hnone
      rw [step_of_state_none M hnone] at ht
      exact ht hblank'
    rw [step_of_state_some M hq] at ht
    have hw : (M q 0).1 = 1 := by
      by_contra hne
      have h0 : (M q 0).1 = 0 := by
        have : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
        exact this _ hne
      apply ht
      simp only [hblank', h0]
      exact Function.update_eq_self _ _
    have hlive : ∀ k < s, (run M k).state ≠ none := by
      intro k hk hnone
      have := haltsWithin_mono (M := M) hnone hk.le
      rw [HaltsWithin, hq] at this
      exact Option.some_ne_none _ this
    apply goodAt_of_iterate s hlive
    change GoodAt M (run M s)
    have hconf : run M s = ⟨some q, (run M s).head, fun _ => 0⟩ := by
      rw [← hq, ← hblank']
    rw [hconf]
    apply goodAt_of_translate (-(run M s).head)
    apply goodAt_of_rename (Equiv.swap 0 q)
    have hstart : renameConfig (Equiv.swap 0 q)
        (translate (-(run M s).head) ⟨some q, (run M s).head, fun _ => 0⟩) = initial 5 := by
      simp [renameConfig, translate, initial_five]
    rw [hstart]
    change Good _
    obtain ⟨w, d, nx, hM⟩ : ∃ w d nx, M q 0 = (w, d, nx) := ⟨_, _, _, rfl⟩
    have hw1 : w = 1 := by rw [hM] at hw; exact hw
    subst hw1
    have hN : rename (Equiv.swap 0 q) M 0 0 = (1, d, nx.map (Equiv.swap 0 q)) := by
      simp [rename, hM]
    cases d with
    | right => exact good_of_right hN H
    | left =>
      apply good_of_mirror
      exact good_of_right (q := nx.map (Equiv.swap 0 q)) (by simp [mirror, hN, Opp]) H

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
