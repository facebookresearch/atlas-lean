/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn
import Mathlib.Tactic

/-! Examples for perfect recall and Kuhn's realization equivalence.

* A hidden fair coin followed by one decision at a common information set: two different chance
  histories share one personal trace, and the player has perfect recall.
* Forgetting one's own first choice violates perfect recall, and then mixed to behavior fails:
  no behavior strategy has the terminal-history law of the fair lottery between AA and BB.
* A fair lottery on the plans AA and BB and independent fair choices at two mutually exclusive
  information sets induce the same terminal-history law but different laws on complete plans.
* Boundary: at an information set met twice on one path (absent-mindedness), independent visits
  give positive probability to choosing differently, which no mixture of complete plans does. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn

open MathlibExt.GameTheory ExtensiveFormGame

noncomputable section

/-- Terminal histories of a coin followed by one binary decision. -/
abbrev CoinLeaf := Σ _ : Fin 2, Σ _ : Bool, PUnit.{1}

/-- Terminal histories of two binary decisions. -/
abbrev TwoLeaf := Σ _ : Bool, Σ _ : Bool, PUnit.{1}

/-- One player; information sets and actions are both Booleans. -/
abbrev G := ExtensiveFormGame Unit (fun _ => Bool) (fun _ _ => Bool)

/-- The common action type at every information set. -/
abbrev Act := fun (_ : Unit) (_ : Bool) => Bool

/-- A fair binary lottery. -/
def fair : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

theorem fair_apply (b : Bool) : fair b = 2⁻¹ := rfl

/-- A fair coin with outcomes `0` and `1`. -/
def fairCoin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

/-- A zero payoff vector. -/
def zero : Unit → ℝ := fun _ => 0

/-- Every trace of length at most one gives perfect recall. -/
theorem perfectRecall_of_length_le_one {t : G} (ht : ∀ l : t.Leaf, (t.trace () l).length ≤ 1) :
    t.PerfectRecall () := by
  intro l l' p q p' q' h a a' hl hl'
  have h₁ := ht l
  have h₂ := ht l'
  rw [hl] at h₁
  rw [hl'] at h₂
  simp only [List.length_append, List.length_cons] at h₁ h₂
  rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : p'.length = 0)]

/-! ### A hidden coin and a common information set -/

/-- A fair coin is drawn and not observed; the player then decides at information set `false`. -/
noncomputable def hiddenCoin : G :=
  .chance fairCoin fun _ => .decision () false fun _ => .terminal zero

theorem hiddenCoin_trace (c : Fin 2) (a : Bool) :
    hiddenCoin.trace () ((⟨c, a, PUnit.unit⟩ : CoinLeaf) : hiddenCoin.Leaf) = [⟨false, a⟩] := by
  simp [hiddenCoin, trace]

/-- Different hidden chance histories share the same personal trace. -/
theorem hiddenCoin_trace_eq (a : Bool) :
    hiddenCoin.trace () ((⟨0, a, PUnit.unit⟩ : CoinLeaf) : hiddenCoin.Leaf) =
      hiddenCoin.trace () ((⟨1, a, PUnit.unit⟩ : CoinLeaf) : hiddenCoin.Leaf) ∧
      ((⟨0, a, PUnit.unit⟩ : CoinLeaf) : hiddenCoin.Leaf) ≠
        ((⟨1, a, PUnit.unit⟩ : CoinLeaf) : hiddenCoin.Leaf) := by
  refine ⟨by rw [hiddenCoin_trace, hiddenCoin_trace], fun h => ?_⟩
  have := congrArg Sigma.fst h
  simp at this

theorem hiddenCoin_perfectRecall : hiddenCoin.PerfectRecall () := by
  refine perfectRecall_of_length_le_one fun l => ?_
  change CoinLeaf at l
  obtain ⟨c, a, ⟨⟩⟩ := l
  rw [hiddenCoin_trace]
  simp

/-! ### Forgetting one's own first choice -/

/-- The player chooses at `false` and then, without remembering that choice, at `true`. -/
def forgetful : G :=
  .decision () false fun _ => .decision () true fun _ => .terminal zero

theorem forgetful_trace (a b : Bool) :
    forgetful.trace () ((⟨a, b, PUnit.unit⟩ : TwoLeaf) : forgetful.Leaf) =
      [⟨false, a⟩, ⟨true, b⟩] := by
  simp [forgetful, trace]

theorem not_forgetful_perfectRecall : ¬ forgetful.PerfectRecall () := by
  intro hr
  have := hr ((⟨false, false, PUnit.unit⟩ : TwoLeaf) : forgetful.Leaf)
    ((⟨true, false, PUnit.unit⟩ : TwoLeaf) : forgetful.Leaf) [⟨false, false⟩] []
    [⟨false, true⟩] [] true false false (by rw [forgetful_trace]; rfl)
    (by rw [forgetful_trace]; rfl)
  simp at this

/-- At the tree level, the second information set occurs after either first choice. -/
theorem forgetful_occursAfter (a : Bool) : OccursAfter () true forgetful [⟨false, a⟩] := by
  have := OccursAfter.decision (i := ()) (h := true) (j := ()) (h' := false)
    (next := fun _ : Bool => (ExtensiveFormGame.decision () true fun _ => .terminal zero : G)) a
    OccursAfter.here
  rwa [ownMove_self, List.singleton_append] at this

/-- The same failure seen through the occurrence-level characterization. -/
example : ¬ forgetful.PerfectRecall () := fun hr => by
  have := (perfectRecall_iff_occursAfter.1 hr) true _ _ (forgetful_occursAfter false)
    (forgetful_occursAfter true)
  simp at this

/-! ### A fair lottery on plans versus independent local randomization -/

/-- A fair coin selects information set `false` or `true`; the player chooses there. -/
noncomputable def splitCoin : G :=
  .chance fairCoin fun c => .decision () (c = 1) fun _ => .terminal zero

theorem splitCoin_trace (c : Fin 2) (a : Bool) :
    splitCoin.trace () ((⟨c, a, PUnit.unit⟩ : CoinLeaf) : splitCoin.Leaf) =
      [⟨decide (c = 1), a⟩] := by
  simp [splitCoin, trace]

theorem splitCoin_perfectRecall : splitCoin.PerfectRecall () := by
  refine perfectRecall_of_length_le_one fun l => ?_
  change CoinLeaf at l
  obtain ⟨c, a, ⟨⟩⟩ := l
  rw [splitCoin_trace]
  simp

/-- The constant plan choosing `b` at both information sets. -/
def constPlan (b : Bool) : PureStrategy Act () := fun _ => b

/-- A fair lottery between the complete plans AA and BB. -/
noncomputable def lottery : MixedStrategy Act () :=
  fair.map constPlan

/-- Independent fair choices at each information set. -/
noncomputable def fairLocal : BehaviorStrategy Act () := fun _ => fair

theorem seqMass_lottery_singleton (h a : Bool) : seqMass lottery [⟨h, a⟩] = 2⁻¹ := by
  rw [seqMass, lottery, PMF.toOuterMeasure_map_apply]
  have : constPlan ⁻¹' {s | Consistent s [⟨h, a⟩]} = {a} := by
    ext b
    simp [constPlan, Consistent]
  rw [this, PMF.toOuterMeasure_apply_singleton, fair_apply]

/-- The lottery on AA/BB and independent local randomization have the same terminal-history law
against every pure profile of the (absent) other players. -/
theorem lottery_realizationEquivalent_fairLocal (π : ∀ i, PureStrategy Act i) :
    (lottery.bind fun s => splitCoin.pureDistribution (Function.update π () s)) =
      splitCoin.behaviorDistribution (Function.update (pureBehavior π) () fairLocal) := by
  refine bind_pureDistribution_update_eq_behaviorDistribution splitCoin () _ _ ?_ π
  intro l
  change CoinLeaf at l
  obtain ⟨c, a, ⟨⟩⟩ := l
  rw [splitCoin_trace, seqMass_lottery_singleton]
  simp [fairLocal, fair_apply]

/-- The mixed plan choosing differently at the two information sets. -/
def mixedPlan : PureStrategy Act () := fun h => h

/-- But the laws on complete plans differ: the lottery never chooses differently at the two
information sets, while the product of independent local choices does with probability 1/4. -/
theorem lottery_ne_behaviorToMixed : lottery ≠ behaviorToMixed fairLocal := by
  intro h
  have hl : lottery mixedPlan = 0 := by
    rw [lottery, PMF.map_apply]
    refine tsum_eq_zero_iff.2 fun b => ite_eq_right fun hb => ?_
    have := congrFun hb (!b)
    cases b <;> simp [mixedPlan, constPlan] at this
  have hb : behaviorToMixed fairLocal mixedPlan ≠ 0 := by
    rw [behaviorToMixed_apply]
    simp [fairLocal, fair_apply]
  exact hb (h ▸ hl)

/-- Kuhn's equivalence in Atlas laws applies to the lottery game. -/
example : ∃ β : BehaviorStrategy Act (), ∀ π : ∀ i, PureStrategy Act i,
    splitCoin.mixedDistribution (Function.update (fun j => PMF.pure (π j)) () lottery) =
      splitCoin.behaviorDistribution (Function.update (pureBehavior π) () β) :=
  (kuhn_realizationEquivalence splitCoin () splitCoin_perfectRecall).1 lottery

/-! ### Without perfect recall, mixed to behavior fails -/

/-- In the forgetful game the lottery on AA/BB plays both moves alike: the second move agrees
with the first with probability `1/2` each way, and never differs from it. -/
theorem seqMass_lottery_pair (a b : Bool) :
    seqMass lottery [⟨false, a⟩, ⟨true, b⟩] = if a = b then 2⁻¹ else 0 := by
  rw [seqMass, lottery, PMF.toOuterMeasure_map_apply]
  by_cases hab : a = b
  · subst hab
    have : constPlan ⁻¹' {s | Consistent s [⟨false, a⟩, ⟨true, a⟩]} = {a} := by
      ext c
      simp [constPlan, Consistent]
    rw [this, PMF.toOuterMeasure_apply_singleton, fair_apply, ite_eq_left rfl]
  · have : constPlan ⁻¹' {s | Consistent s [⟨false, a⟩, ⟨true, b⟩]} = ∅ := by
      ext c
      simp only [constPlan, Consistent, Set.mem_preimage, Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hab
    rw [this, MeasureTheory.measure_empty, ite_eq_right hab]

/-- In the forgetful game only chance and the player move, so the others contribute factor `1`. -/
theorem forgetful_otherReach (π : ∀ i, PureStrategy Act i) (l : forgetful.Leaf) :
    forgetful.otherReach () (pureBehavior π) l = 1 := by
  change TwoLeaf at l
  obtain ⟨a, b, ⟨⟩⟩ := l
  simp [forgetful, otherReach]

/-- **Mixed to behavior fails without perfect recall.** In the forgetful game, no behavior
strategy has the terminal-history law of the fair lottery between the complete plans AA and BB:
a behavior strategy draws its two moves independently, so it cannot put probability `1/2` on
both AA and BB and none on AB. -/
theorem forgetful_lottery_ne_behaviorDistribution (π : ∀ i, PureStrategy Act i)
    (β : BehaviorStrategy Act ()) :
    (lottery.bind fun s => forgetful.pureDistribution (Function.update π () s)) ≠
      forgetful.behaviorDistribution (Function.update (pureBehavior π) () β) := by
  intro h
  have key (a b : Bool) : (if a = b then (2⁻¹ : ENNReal) else 0) = β false a * β true b := by
    obtain ⟨l, hl⟩ : ∃ l : forgetful.Leaf, l = ((⟨a, b, PUnit.unit⟩ : TwoLeaf) : forgetful.Leaf) :=
      ⟨_, rfl⟩
    have := DFunLike.congr_fun h l
    rw [bind_pureDistribution_update_apply, behaviorDistribution_update_apply,
      forgetful_otherReach, hl, forgetful_trace, seqMass_lottery_pair, one_mul, one_mul] at this
    simpa [ownReach] using this
  have hne : (2⁻¹ : ENNReal) ≠ 0 := by simp
  rcases mul_eq_zero.1 (key true false).symm with h0 | h0
  · exact hne (by simpa [h0] using key true true)
  · exact hne (by simpa [h0] using key false false)

/-- So the forgetful player's lottery has no realization-equivalent behavior strategy. -/
theorem not_exists_behavior_forgetful_lottery :
    ¬ ∃ β : BehaviorStrategy Act (), ∀ π : ∀ i, PureStrategy Act i,
      (lottery.bind fun s => forgetful.pureDistribution (Function.update π () s)) =
        forgetful.behaviorDistribution (Function.update (pureBehavior π) () β) :=
  fun ⟨β, hβ⟩ => forgetful_lottery_ne_behaviorDistribution (fun _ _ => false) β (hβ _)

/-! ### Boundary: an information set met twice -/

/-- The continuation after the first choice: `false` exits, `true` meets the same information set
again. -/
def amNext : Bool → G
  | false => .terminal zero
  | true => .decision () false fun _ => .terminal zero

/-- The absent-minded driver: one information set, possibly visited twice on a path. -/
def absentMinded : G := .decision () false amNext

/-- The history that continues at the first visit and exits at the second. -/
def disagree : absentMinded.Leaf :=
  Sigma.mk (β := fun a => (amNext a).Leaf) true (⟨false, PUnit.unit⟩ : Σ _ : Bool, PUnit.{1})

theorem absentMinded_trace_disagree :
    absentMinded.trace () disagree = [⟨false, true⟩, ⟨false, false⟩] := by
  simp [absentMinded, amNext, disagree, trace]

theorem not_absentMinded_perfectRecall : ¬ absentMinded.PerfectRecall () := by
  intro hr
  have := (hr.nodup_trace disagree)
  rw [absentMinded_trace_disagree] at this
  simp at this

/-- Independent fair choices at each visit. -/
noncomputable def fairVisits : BehaviorStrategy Act () := fun _ => fair

/-- No mixed strategy is realization equivalent to independent fair choices at each visit:
the disagreeing history has behavior probability `1/4` and probability zero under every
mixture of complete plans. -/
theorem absentMinded_no_mixed_equivalent (μ : MixedStrategy Act ()) (π : ∀ i, PureStrategy Act i) :
    (μ.bind fun s => absentMinded.pureDistribution (Function.update π () s)) ≠
      absentMinded.behaviorDistribution (Function.update (pureBehavior π) () fairVisits) := by
  intro h
  have h' := DFunLike.congr_fun h disagree
  rw [bind_pureDistribution_update_apply, behaviorDistribution_update_apply,
    absentMinded_trace_disagree] at h'
  have hz : seqMass μ [⟨false, true⟩, ⟨false, false⟩] = 0 := by
    rw [seqMass, PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.2 fun s => Set.indicator_of_notMem (fun hs => ?_) _
    have h₁ := hs ⟨false, true⟩ (by simp)
    have h₂ := hs ⟨false, false⟩ (by simp)
    simp only at h₁ h₂
    rw [h₁] at h₂
    exact absurd h₂ (by decide)
  have ho : absentMinded.otherReach () (pureBehavior π) disagree = 1 := by
    simp [absentMinded, amNext, disagree, otherReach]
  rw [hz, ho] at h'
  simp [fairVisits, ownReach, fair_apply] at h'

end

end MathlibExtTest.GameTheory.ExtensiveFormGame.Kuhn
