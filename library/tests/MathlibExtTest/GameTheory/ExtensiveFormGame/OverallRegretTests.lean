/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.OverallRegret

/-! Examples for the average overall regret.

The tree: one player chooses `a : Bool` once and receives `1` for `true` and `0` for `false`.
The player has perfect recall, and the expected payoff of a behavior strategy is the probability
of `true`. Every hypothesis of the theorems used is proved:

* in two rounds that play `true` and then `false`, the total improvement of a behavior strategy
  `τ` is `2 τ(true) - 1`, the average overall regret is `1 / 2`, and some pure plan attaining
  the maximum chooses `true`;
* the constant play of `true` is a behavioral Nash equilibrium, read off from its average overall
  regret. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.OverallRegret

open MathlibExt.GameTheory ExtensiveFormGame

noncomputable section

/-- One player, one information set, Boolean actions. -/
abbrev G := ExtensiveFormGame Unit (fun _ => Unit) (fun _ _ => Bool)

/-- The player chooses once and receives $1$ for true and $0$ for false. -/
def tree : G := .decision () () fun a => .terminal fun _ => if a then 1 else 0

/-- The behavior strategy that chooses $a$ with probability one. -/
def play (a : Bool) : ∀ j, BehaviorStrategy (fun (_ : Unit) (_ : Unit) => Bool) j :=
  fun _ _ => PMF.pure a

private theorem expectedPayoff_tree
    (σ : ∀ j, BehaviorStrategy (fun (_ : Unit) (_ : Unit) => Bool) j) :
    tree.expectedPayoff (tree.behaviorDistribution σ) () = (σ () () true).toReal := by
  have hl : ∀ l : tree.Leaf, tree.behaviorDistribution σ l = σ () () l.1 := fun l => by
    rw [behaviorDistribution_apply]
    simp [tree, reach]
  unfold expectedPayoff
  simp only [hl]
  erw [Fintype.sum_sigma]
  have hc : Fintype.card (ExtensiveFormGame.terminal (I := fun _ : Unit => Unit)
      (A := fun _ _ => Bool) fun _ => 1).Leaf = 1 :=
    Fintype.card_eq_one_iff.2 ⟨PUnit.unit, fun _ => rfl⟩
  simp [tree, leafPayoff, hc]

private theorem deviationGain_tree (τ : BehaviorStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) :
    tree.deviationGain () (![play true, play false]) τ = 2 * (τ () true).toReal - 1 := by
  simp only [deviationGain, expectedPayoff_tree, Fin.sum_univ_two, Function.update_self]
  simp [play]
  ring

private theorem toReal_le_one (τ : BehaviorStrategy (fun (_ : Unit) (_ : Unit) => Bool) ()) :
    (τ () true).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (τ ()).coe_le_one true)

/-- Two rounds that play true and then false: the average overall regret is $1/2$. -/
theorem overallRegret_tree : tree.overallRegret () (![play true, play false]) = 1 / 2 := by
  have hlow := deviationGain_le_mul_overallRegret tree () (![play true, play false])
    (fun _ => PMF.pure true)
  rw [deviationGain_tree] at hlow
  norm_num at hlow
  have hup : (⨆ τ, tree.deviationGain () (![play true, play false]) τ) ≤ 1 :=
    ciSup_le fun τ => by rw [deviationGain_tree]; linarith [toReal_le_one τ]
  have : tree.overallRegret () (![play true, play false]) ≤ 1 / 2 := by
    rw [overallRegret]
    norm_num
    linarith
  linarith

private theorem perfectRecall_tree : tree.PerfectRecall () := by
  intro l l' p q p' q' h a a' hl hl'
  have hlen : ∀ (l : tree.Leaf) (p q : List (OwnMove (fun (_ : Unit) (_ : Unit) => Bool) ()))
      (h : Unit) (a : Bool), tree.trace () l = p ++ ⟨h, a⟩ :: q → p = [] := by
    rintro ⟨b, u⟩ p q h a hl
    have := congrArg List.length hl
    simp [tree, trace] at this
    exact List.length_eq_zero_iff.1 (by omega)
  rw [hlen l p q h a hl, hlen l' p' q' h a' hl']

/-- In these two rounds, some pure plan attaining the maximum improvement chooses true. -/
theorem pure_maximizer_tree : ∃ s : PureStrategy (fun (_ : Unit) (_ : Unit) => Bool) (),
    (∀ τ, tree.deviationGain () (![play true, play false]) τ ≤
      tree.deviationGain () (![play true, play false]) fun h => PMF.pure (s h)) ∧ s () = true := by
  obtain ⟨s, hs, heq⟩ := exists_pure_deviationGain_max perfectRecall_tree
    (![play true, play false])
  refine ⟨s, hs, ?_⟩
  rw [overallRegret_tree, deviationGain_tree] at heq
  by_contra hne
  have : s () = false := by simpa using hne
  simp [this] at heq
  norm_num at heq

/-- The constant play of true is a behavioral Nash equilibrium. -/
theorem isBehavioralNash_play_true : tree.IsBehavioralNash (play true) := by
  refine (overallRegret_const_nonpos_iff tree (T := 1) one_pos (play true)).1 fun ⟨⟩ => ?_
  rw [overallRegret]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  refine ciSup_le fun τ => ?_
  simp only [deviationGain, expectedPayoff_tree, Finset.univ_unique, Finset.sum_singleton]
  simp only [Function.update_self, play, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  linarith [toReal_le_one τ]

end

end MathlibExtTest.GameTheory.ExtensiveFormGame.OverallRegret
