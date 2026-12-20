/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn
import Mathlib.Tactic.NormNum

public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open scoped ENNReal

private abbrev Labels (_ : Unit) := Bool
private abbrev Actions (_ : Unit) (_ : Bool) := Bool
private abbrev Game := ExtensiveFormGame Unit Labels Actions

private def forget : Game := .decision () false fun _ =>
  .decision () true fun b => .terminal fun _ => if b then 1 else 0

private noncomputable def leaf (a b : Bool) : forget.Leaf := ⟨a, b, PUnit.unit⟩
private noncomputable def coin : PMF Bool := PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
  simp [← two_mul, ENNReal.mul_inv_cancel])
private noncomputable def correlated : MixedStrategy Actions () := coin.map fun a _ => a

private theorem point (β : BehaviorStrategy Actions ()) (a b : Bool) :
    forget.behaviorDistribution (fun _ => β) (leaf a b) = β false a * β true b := by
  rw [behaviorDistribution_apply]; simp [forget, leaf, reach]

private theorem atom (s : PureStrategy Actions ()) (a b : Bool) :
    leaf a b ∈ (forget.pureDistribution fun _ => s).support ↔ a = s false ∧ b = s true := by
  rw [PMF.mem_support_iff]; change forget.behaviorDistribution (fun _ h => PMF.pure (s h)) _ ≠ _ ↔ _
  rw [point]; simp [PMF.pure_apply, and_comm]

private theorem diag (a b : Bool) :
    leaf a b ∈ (correlated.bind fun s => forget.pureDistribution (fun _ => s)).support ↔ a = b := by
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨s, hs, hab⟩
    obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    obtain ⟨ha, hb⟩ := (atom _ _ _).1 hab
    exact ha.trans hb.symm
  · rintro rfl
    refine ⟨fun _ => a, (PMF.mem_support_map_iff ..).2 ⟨a, ?_, rfl⟩, (atom _ _ _).2 ⟨rfl, rfl⟩⟩
    rw [PMF.mem_support_iff]; norm_num [coin, PMF.ofFintype_apply]

private theorem different (β : BehaviorStrategy Actions ()) :
    correlated.bind (fun s => forget.pureDistribution (fun _ => s)) ≠
      forget.behaviorDistribution (fun _ => β) := by
  intro he
  have supp (a b : Bool) : β false a * β true b ≠ 0 ↔ a = b := by
    have hd := diag a b; rwa [he, PMF.mem_support_iff, point] at hd
  have hf := (mul_ne_zero_iff.mp ((supp false false).2 rfl)).1
  have ht := (mul_ne_zero_iff.mp ((supp true true).2 rfl)).2
  exact Bool.noConfusion ((supp false true).1 (mul_ne_zero hf ht))

/-- **A mixed strategy without a behavior equivalent.** In a finite imperfect-recall game,
a player can randomize over pure plans in a way that no behavior strategy reproduces on
terminal histories. This can happen with two binary decisions and no repeated visit to any
one information set.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §4.11, p. 127, discussion of Figure 4.7, for failure of the
mixed-to-behavior implication without perfect recall; this one-player witness is independent. -/
theorem exists_mixed_not_behavior_without_recall :
    ∃ (t : ExtensiveFormGame Unit (fun _ => Bool) (fun _ _ => Bool))
      (μ : MixedStrategy (fun (_ : Unit) (_ : Bool) => Bool) ()),
      ¬ t.PerfectRecall () ∧ (∀ l : t.Leaf, ((t.trace () l).map Sigma.fst).Nodup) ∧
      ∀ β : BehaviorStrategy (fun (_ : Unit) (_ : Bool) => Bool) (),
        μ.bind (fun s => t.pureDistribution (fun _ => s)) ≠
          t.behaviorDistribution (fun _ => β) := by
  refine ⟨forget, correlated, ?_, ?_, different⟩
  · intro h
    have he := h (leaf false true) (leaf true true) [⟨false, false⟩] [] [⟨false, true⟩] []
      true true true (by simp [leaf, forget, trace]) (by simp [leaf, forget, trace])
    simp at he
  · rintro ⟨a, b, u⟩; simp [forget, trace]

end MathlibExt.GameTheory.ExtensiveFormGame
