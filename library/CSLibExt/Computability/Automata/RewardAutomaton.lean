/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FunctionalWeighted

/-!
# Containment of finite automata with natural rewards

Every run starting at the initial state counts, whatever its endpoint. The value of
a word is the greatest reward of such a run, with bottom reserved for the absence of
any run. Containment compares these values pointwise.
-/

@[expose] public section

namespace Cslib.Automata

/-- A weighted finite automaton with natural rewards. The initial state belongs to
the finite state set. The finite table may give several rewards for the same source,
letter and destination. No terminal symbol or final set is required.

Source: P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter
Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version
(2014)](https://arxiv.org/html/1304.4104v2), §7, Definition 19 and the containment
definition immediately following it (not read; unverified). -/
structure RewardAutomaton (Sig Q : Type*) [Finite Sig] [Fintype Q] where
  /-- The initial state. -/
  init : Q
  /-- Each transition records the source, letter, reward and target. -/
  trans : Finset (Q × Sig × ℕ × Q)

variable {Sig Q P : Type*} [Finite Sig] [Fintype Q] [Fintype P]

namespace RewardAutomaton

variable (A : RewardAutomaton Sig Q)

/-- A run on a word $w$ starts at the initial state. Its state sequence $s$ and
reward sequence $r$ follow one transition for each successive letter of $w$.
There is no condition on the last state.

Source: P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter
Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version
(2014)](https://arxiv.org/html/1304.4104v2), §7, Definition 19 and the containment
definition immediately following it (not read; unverified). -/
def IsRun (w : List Sig) (s : Fin (w.length + 1) → Q) (r : Fin w.length → ℕ) : Prop :=
  s 0 = A.init ∧ ∀ i, (s i.castSucc, w.get i, r i, s i.succ) ∈ A.trans

/-- The finite set of sums of transition rewards of runs on a word. -/
noncomputable def runValues (w : List Sig) : Finset ℕ := by
  classical
  let states : Finset (Fin (w.length + 1) → Q) := Finset.univ
  let rewards : Finset (Fin w.length → ℕ) :=
    Fintype.piFinset fun _ ↦ A.trans.image (fun t ↦ t.2.2.1)
  exact ((states ×ˢ rewards).filter fun p ↦ A.IsRun w p.1 p.2).image fun p ↦ ∑ i, p.2 i

/-- The quantitative language maps a word to the maximum reward of its runs, with
bottom below every natural number when there is no run.

Source: P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter
Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version
(2014)](https://arxiv.org/html/1304.4104v2), §7, Definition 19 and the containment
definition immediately following it (not read; unverified). -/
noncomputable def quantLang (w : List Sig) : WithBot ℕ :=
  (A.runValues w).max

/-- Membership in the reward set means that some run on the word has that total. -/
theorem mem_runValues {w : List Sig} {k : ℕ} :
    k ∈ A.runValues w ↔ ∃ s r, A.IsRun w s r ∧ (∑ i, r i) = k := by
  classical
  simp only [runValues, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨s, r⟩, ⟨_, h⟩, hk⟩
    exact ⟨s, r, h, hk⟩
  · rintro ⟨s, r, h, rfl⟩
    exact ⟨(s, r), ⟨fun i ↦ ⟨_, h.2 i, rfl⟩, h⟩, rfl⟩

/-- The empty run stays at the initial state and earns zero. -/
theorem isRun_nil : A.IsRun [] (fun _ ↦ A.init) (fun _ ↦ 0) :=
  ⟨rfl, fun i ↦ Fin.elim0 i⟩

/-- The empty word has value zero. -/
@[simp] theorem quantLang_nil : A.quantLang [] = ↑(0 : ℕ) := by
  have hv : A.runValues [] = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨A.mem_runValues.mpr
      ⟨_, _, A.isRun_nil, by simp⟩, ?_⟩
    intro k hk
    obtain ⟨s, r, _, rfl⟩ := A.mem_runValues.mp hk
    simp
  rw [quantLang, hv, Finset.max_singleton]
  rfl

/-- The value of a word is bottom exactly when there is no run on it.
In particular a run of reward zero rules out bottom. -/
theorem quantLang_eq_bot_iff (w : List Sig) :
    A.quantLang w = ⊥ ↔ ¬ ∃ s r, A.IsRun w s r := by
  rw [quantLang, Finset.max_eq_bot, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro he ⟨s, r, h⟩
    exact he _ (A.mem_runValues.mpr ⟨s, r, h, rfl⟩)
  · intro h k hk
    obtain ⟨s, r, hr, _⟩ := A.mem_runValues.mp hk
    exact h ⟨s, r, hr⟩

/-- The value on a word with a run is the total of an actual run and bounds the
total of every run on the word. -/
theorem exists_max_run {w : List Sig} {s : Fin (w.length + 1) → Q} {r : Fin w.length → ℕ}
    (h : A.IsRun w s r) :
    ∃ s' r', A.IsRun w s' r' ∧ A.quantLang w = ↑(∑ i, r' i) ∧
      ∀ t u, A.IsRun w t u → (∑ i, u i) ≤ ∑ i, r' i := by
  obtain ⟨k, hk⟩ := Finset.max_of_mem (A.mem_runValues.mpr ⟨s, r, h, rfl⟩)
  obtain ⟨s', r', h', rfl⟩ := A.mem_runValues.mp (Finset.mem_of_max hk)
  exact ⟨s', r', h', hk, fun t u hu ↦
    Finset.le_max_of_eq (A.mem_runValues.mpr ⟨t, u, hu, rfl⟩) hk⟩

/-- Containment over a common alphabet compares maximum rewards pointwise on all
words, allowing different finite state sets. A word without a run on the left
imposes no condition on the right.

Source: P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter
Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version
(2014)](https://arxiv.org/html/1304.4104v2), §7, Definition 19 and the containment
definition immediately following it (not read; unverified). -/
def Contained (B : RewardAutomaton Sig P) : Prop := A.quantLang ≤ B.quantLang

/-- Containment holds exactly when every run on the left has a run on the same
word on the right earning at least as much. -/
theorem contained_iff (B : RewardAutomaton Sig P) :
    A.Contained B ↔ ∀ w s r, A.IsRun w s r → ∃ t u, B.IsRun w t u ∧ (∑ i, r i) ≤ ∑ i, u i := by
  constructor
  · intro h w s r hr
    have le : (↑(∑ i, r i) : WithBot ℕ) ≤ B.quantLang w :=
      (Finset.le_max (A.mem_runValues.mpr ⟨s, r, hr, rfl⟩)).trans (h w)
    rw [quantLang, Finset.max_eq_sup_coe, Finset.le_sup_iff (WithBot.bot_lt_coe _)] at le
    obtain ⟨k, hk, hle⟩ := le
    obtain ⟨t, u, hu, rfl⟩ := B.mem_runValues.mp hk
    exact ⟨t, u, hu, WithBot.coe_le_coe.mp hle⟩
  · intro h w
    apply Finset.max_le
    intro k hk
    obtain ⟨s, r, hr, rfl⟩ := A.mem_runValues.mp hk
    obtain ⟨t, u, hu, le⟩ := h w s r hr
    exact (WithBot.coe_le_coe.mpr le).trans (Finset.le_max (B.mem_runValues.mpr ⟨t, u, hu, rfl⟩))

end RewardAutomaton

namespace FunctionalWeighted.WeightedAutomaton

variable {terminal : Sig} (A : MeasureAutomaton .sum Sig terminal Q)

/-- Keep all edges of a sum automaton, converting each integer weight to its natural
part and dropping the acceptance condition. Negative weights become zero. -/
noncomputable def toRewardAutomaton : RewardAutomaton Sig Q := by
  classical
  exact ⟨A.init, A.trans.attach.image fun t ↦
    (t.val.1, t.val.2.1, (A.weight t).toNat, t.val.2.2)⟩

private theorem mem_toRewardAutomaton (p q : Q) (a : Sig) (k : ℕ) :
    (p, a, k, q) ∈ A.toRewardAutomaton.trans ↔
      ∃ h : (p, a, q) ∈ A.trans, (A.weight ⟨(p, a, q), h⟩).toNat = k := by
  classical
  simp only [toRewardAutomaton, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨⟨p', a', q'⟩, ht⟩, he⟩
    cases he
    exact ⟨ht, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨(p, a, q), h⟩, rfl⟩

/-- On a word whose last letter is the terminal symbol, a run after conversion is
exactly an accepting state sequence with the natural parts of its edge weights. -/
theorem isRun_toRewardAutomaton_iff {w : List Sig} (j : Fin w.length)
    (hj : j.succ = Fin.last w.length) (ht : w.get j = terminal)
    (s : Fin (w.length + 1) → Q) (r : Fin w.length → ℕ) :
    A.toRewardAutomaton.IsRun w s r ↔
      ∃ h : A.IsAcceptingRun w s, ∀ i, (A.runWeights w s h.2.2.1 i).toNat = r i := by
  constructor
  · rintro ⟨init, steps⟩
    have edges (i) : step w s i ∈ A.trans :=
      ((A.mem_toRewardAutomaton ..).mp (steps i)).choose
    have hf : s (Fin.last _) ∈ A.final := by
      rw [← hj]
      exact (A.target_final_iff _ (edges j)).mpr ht
    exact ⟨⟨Nat.zero_lt_of_lt j.isLt, init, edges, hf⟩,
      fun i ↦ ((A.mem_toRewardAutomaton ..).mp (steps i)).choose_spec⟩
  · rintro ⟨h, hr⟩
    exact ⟨h.2.1, fun i ↦ (A.mem_toRewardAutomaton ..).mpr ⟨h.2.2.1 i, hr i⟩⟩

variable [DecidableEq Q] [DecidableEq Sig]

/-- For nonnegative weights and a word ending in the terminal symbol, the original
sum automaton has exactly the rewards of the converted automaton cast to rationals. -/
theorem runValues_toRewardAutomaton (hn : ∀ t, 0 ≤ A.weight t) {w : List Sig}
    (j : Fin w.length) (hj : j.succ = Fin.last w.length) (ht : w.get j = terminal) :
    A.runValues w = (A.toRewardAutomaton.runValues w).image (Nat.cast : ℕ → ℚ) := by
  have val (s) (h : A.IsAcceptingRun w s) :
      A.runValue h = ((∑ i, (A.runWeights w s h.2.2.1 i).toNat : ℕ) : ℚ) := by
    simp only [runValue, Measure.eval, runWeights, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hn _)]
  ext x
  rw [mem_runValues, Finset.mem_image]
  constructor
  · rintro ⟨s, h, rfl⟩
    refine ⟨_, A.toRewardAutomaton.mem_runValues.mpr ⟨s, _, ?_, rfl⟩, (val s h).symm⟩
    exact (A.isRun_toRewardAutomaton_iff j hj ht _ _).mpr ⟨h, fun _ ↦ rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨s, r, run, rfl⟩ := A.toRewardAutomaton.mem_runValues.mp hk
    obtain ⟨h, he⟩ := (A.isRun_toRewardAutomaton_iff j hj ht _ _).mp run
    exact ⟨s, h, by rw [val s h]; simp only [he]⟩

/-- For nonnegative weights and a word ending in the terminal symbol, the word values
agree after coercing natural rewards to rationals and preserving bottom. -/
theorem quantLang_toRewardAutomaton (hn : ∀ t, 0 ≤ A.weight t) {w : List Sig}
    (j : Fin w.length) (hj : j.succ = Fin.last w.length) (ht : w.get j = terminal) :
    A.quantLang w = WithBot.map (Nat.cast : ℕ → ℚ) (A.toRewardAutomaton.quantLang w) := by
  rw [quantLang, A.runValues_toRewardAutomaton hn j hj ht, RewardAutomaton.quantLang]
  rcases (A.toRewardAutomaton.runValues w).eq_empty_or_nonempty with he | he
  · simp [he]
  · rw [← Finset.coe_max' (he.image _), ← Finset.coe_max' he, WithBot.map_coe,
      Nat.mono_cast.map_finset_max' he]

end FunctionalWeighted.WeightedAutomaton

end Cslib.Automata
