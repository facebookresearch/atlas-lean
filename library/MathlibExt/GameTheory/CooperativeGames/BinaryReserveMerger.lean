/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reading joint reserve needs from the savings on a merger -/

@[expose] public section
namespace MathlibExt.GameTheory.BinaryReserveMerger

/-- **Saving when two accounts buy emergency capacity together.** The call rates are
$p≤r$, with simultaneous calls at rate $j$. A unit bought in advance costs $k$;
a missing unit costs one on the day. A separate account chooses zero or one unit.
The merged desk may buy zero, one or two units; one leaves a shortage only when
both accounts call. Subtract its cheapest expected bill from the two separate bills.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes alternative
choices. The buying rules and the observed difference are specified here. -/
def saving (p r j k : ℝ) := min p k + min r k - min (p + r) (min (k + j) (2 * k))

/-- **Only a merger with zero savings can conceal the ordered account call rates.**
Suppose $0≤j≤p≤r$ and $p+r-j≤1$. Observing the saving for every tariff from zero
to one identifies both marginal rates and the joint rate if the curve is nonzero.
Its strictly positive prices run from the simultaneous-call rate to the union rate,
excluding both ends, and its peak prices fill the closed interval between the two
individual rates. If $p=j$, every saving vanishes and precisely the laws with the
smaller call nested inside the larger one are observationally equivalent. The
accounts cannot be labeled from merger savings alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the comparison
convention. The merger and its price experiments are derived here. -/
theorem merger (p r j : ℝ) (jn : 0 ≤ j) (jp : j ≤ p) (pr : p ≤ r) (cap : p + r - j ≤ 1) :
    let I := Set.Icc (0 : ℝ) 1
    (∀ k, saving p r j k=max 0 (min (p - j) (min (k - j) (p + r - j - k)))) ∧
      (∀ k ∈ I, saving p r j k≤p - j) ∧
      (j<p → ∀ k ∈ I, (0<saving p r j k ↔ j<k ∧ k<p + r - j) ∧
        (saving p r j k=p - j ↔ p≤k ∧ k≤r)) ∧
      ∀ P R J : ℝ, 0≤J → J≤P → P≤R → P + R - J≤1 →
        ((∀ k ∈ I, saving p r j k=saving P R J k) ↔
          (p=j ∧ P=J) ∨ (p=P ∧ r=R ∧ j=J)) := by
  intro I
  have form (x y z k : ℝ) (h : z≤x) (s : x≤y) :
      saving x y z k=max 0 (min (x - z) (min (k - z) (x + y - z - k))) := by
    dsimp [saving]; grind
  have bound (x y z k : ℝ) (h : z≤x) (s : x≤y) : saving x y z k≤x - z := by
    rw [form _ _ _ _ h s]; grind
  have facts (x y z k : ℝ) (h : z<x) (s : x≤y) :
      (0<saving x y z k ↔ z<k ∧ k<x + y - z) ∧ (saving x y z k=x - z ↔ x≤k ∧ k≤y) := by
    rw [form _ _ _ _ h.le s]; grind
  have top (x y z : ℝ) (h : z≤x) (s : x≤y) : saving x y z x=x - z := by
    rw [form _ _ _ _ h s]; grind
  have zero (x y k : ℝ) (s : x≤y) : saving x y x k=0 := by rw [form _ _ _ _ le_rfl s]; grind
  refine ⟨fun k => form _ _ _ k jp pr, fun k _ => bound _ _ _ k jp pr,
    fun h k _ => facts _ _ _ k h pr, ?_⟩
  intro P R J Jn JP PR Cap
  have pin : p ∈ I := ⟨by linarith, by linarith⟩; have rin : r ∈ I := ⟨by linarith, by linarith⟩
  have Pin : P ∈ I := ⟨by linarith, by linarith⟩; have Rin : R ∈ I := ⟨by linarith, by linarith⟩
  constructor
  · intro same
    have lo := bound P R J p JP PR; rw [← same p pin, top _ _ _ jp pr] at lo
    have hi := bound p r j P jp pr; rw [same P Pin, top _ _ _ JP PR] at hi
    have height := le_antisymm lo hi
    by_cases never : p=j
    · exact Or.inl ⟨never, by linarith⟩
    · right; have active := lt_of_le_of_ne jp (Ne.symm never); have act : J<P := by linarith
      have peak (k : ℝ) (ik : k ∈ I) : (p≤k ∧ k≤r) ↔ (P≤k ∧ k≤R) := by
        rw [← (facts _ _ _ k active pr).2,← (facts _ _ _ k act PR).2, same k ik, height]
      have a := (peak p pin).1 ⟨le_rfl, pr⟩; have b := (peak P Pin).2 ⟨le_rfl, PR⟩
      have c := (peak r rin).1 ⟨pr, le_rfl⟩; have d := (peak R Rin).2 ⟨PR, le_rfl⟩
      exact ⟨le_antisymm b.1 a.1, le_antisymm c.2 d.2, by linarith [a.1, b.1]⟩
  · rintro (⟨e, f⟩|⟨rfl, rfl, rfl⟩) k _
    · rw [e, f, zero _ _ _ (e ▸ pr), zero _ _ _ (f ▸ PR)]
    · rfl

end MathlibExt.GameTheory.BinaryReserveMerger
