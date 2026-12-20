/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kuhn's theorem on realization equivalence

Let player `i` have perfect recall in a finite extensive-form game with arbitrary chance laws.
Call a mixed and a behavior strategy of `i` *realization equivalent* when, against every profile
of pure plans of the other players, they induce the same probability distribution on terminal
histories. This is the notion of Osborne and Rubinstein: it quantifies over the others' pure
plans, not over their mixed or behavior strategies. Each strategy of one kind has a realization
equivalent strategy of the other kind.

* From behavior to mixed, `behaviorToMixed` draws every information set independently, so the
  probability of a complete plan is the product of its local probabilities. This uses only that
  no information set of `i` repeats along a terminal history, which perfect recall implies.
* From mixed to behavior, `mixedToBehavior` chooses at `h` with the conditional law of the plan's
  action at `h` given that the plan agrees with the own past `ownPrefix t i h`. If this own past
  has probability zero, the conditional law is undefined and an arbitrary fallback law is used.

The witness strategy depends only on the given strategy of `i`; the equality then holds for all
pure plans of the other players. The terminal-history laws are the existing `pureDistribution`,
`behaviorDistribution` and `mixedDistribution` of `ExtensiveFormGame`.

## Main definitions

* `ExtensiveFormGame.behaviorToMixed`: the product mixed strategy of a behavior strategy.
* `ExtensiveFormGame.mixedToBehavior`: conditional own-sequence probabilities with a fallback.

## Main statements

* `ExtensiveFormGame.behaviorDistribution_eq_bind_behaviorToMixed`
* `ExtensiveFormGame.bind_eq_behaviorDistribution_mixedToBehavior`
* `ExtensiveFormGame.exists_mixed_realizationEquivalent`
* `ExtensiveFormGame.exists_behavior_realizationEquivalent`
* `ExtensiveFormGame.mixedDistribution_update_pure`: the bind form is the Atlas mixed
  distribution with the others' pure plans as degenerate mixed strategies.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §11.4,
  Proposition 214.1 and the converse argument on pp. 213–215.
* H. W. Kuhn, "Extensive games and the problem of information", in *Contributions to the Theory
  of Games II*, Annals of Mathematics Studies 28, Princeton University Press, 1953, 193–216.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

section BehaviorToMixed

variable {i : ι}

/-- Action `a` at `h` is compatible with a list of own moves if every move of the list at `h`
is `⟨h, a⟩`. -/
def CompatibleAt (T : List (OwnMove A i)) (h : I i) (a : A i h) : Prop :=
  ∀ x ∈ T, x.1 = h → x = ⟨h, a⟩

@[simp]
theorem compatibleAt_nil (h : I i) (a : A i h) : CompatibleAt ([] : List (OwnMove A i)) h a := by
  simp [CompatibleAt]

theorem compatibleAt_cons (x : OwnMove A i) (T : List (OwnMove A i)) (h : I i) (a : A i h) :
    CompatibleAt (x :: T) h a ↔ (x.1 = h → x = ⟨h, a⟩) ∧ CompatibleAt T h a := by
  simp [CompatibleAt]

/-- A plan agrees with a list of own moves iff its action at each information set is
compatible with the list. -/
theorem consistent_iff_forall_compatibleAt (s : PureStrategy A i) (T : List (OwnMove A i)) :
    Consistent s T ↔ ∀ h, CompatibleAt T h (s h) := by
  constructor
  · rintro hs h ⟨h', b⟩ hx rfl
    have hb : s h' = b := hs _ hx
    rw [hb]
  · rintro hs ⟨h', b⟩ hx
    exact (eq_of_heq (Sigma.mk.inj (hs h' ⟨h', b⟩ hx rfl)).2).symm

variable [Fintype (I i)] [∀ h, Fintype (A i h)]

omit [Fintype (I i)] in
theorem sum_behavior_eq_one (β : BehaviorStrategy A i) (h : I i) : ∑ a, β h a = 1 := by
  simpa only [tsum_fintype] using (β h).tsum_coe

/-- The mixed strategy that draws the action at every information set independently from the
behavior strategy. -/
noncomputable def behaviorToMixed (β : BehaviorStrategy A i) : MixedStrategy A i := by
  classical
  refine PMF.ofFintype (fun s => ∏ h, β h (s h)) ?_
  rw [← Fintype.prod_sum]
  simp only [sum_behavior_eq_one, prod_const_one]

theorem behaviorToMixed_apply (β : BehaviorStrategy A i) (s : PureStrategy A i) :
    behaviorToMixed β s = ∏ h, β h (s h) :=
  rfl

open Classical in
/-- Under independent local draws, the actions compatible with a list of own moves with
distinct information sets have the probability of the list. -/
theorem prod_sum_compatibleAt (β : BehaviorStrategy A i) :
    ∀ (T : List (OwnMove A i)), (T.map Sigma.fst).Nodup →
      ∏ h, ∑ a, β h a * (if CompatibleAt T h a then 1 else 0) = ownReach β T
  | [], _ => by simp [sum_behavior_eq_one]
  | ⟨h₀, b⟩ :: T, hT => by
    rw [List.map_cons, List.nodup_cons] at hT
    have hfree (a : A i h₀) : CompatibleAt T h₀ a := fun x hx hx₀ =>
      (hT.1 (List.mem_map.2 ⟨x, hx, hx₀⟩)).elim
    have hstep (h : I i) :
        ∑ a, β h a * (if CompatibleAt (⟨h₀, b⟩ :: T) h a then 1 else 0) =
          (if h = h₀ then β h₀ b else 1) *
            ∑ a, β h a * (if CompatibleAt T h a then 1 else 0) := by
      by_cases hh : h = h₀
      · subst hh
        have hc (a : A i h) : CompatibleAt (⟨h, b⟩ :: T) h a ↔ b = a := by
          rw [compatibleAt_cons]
          simp only [hfree a, and_true, forall_const, Sigma.mk.injEq, heq_eq_eq, true_and]
        simp only [hc, hfree, ↓reduceIte, mul_one, mul_ite, mul_zero, sum_ite_eq,
          mem_univ, sum_behavior_eq_one]
      · have hc (a : A i h) : CompatibleAt (⟨h₀, b⟩ :: T) h a ↔ CompatibleAt T h a := by
          rw [compatibleAt_cons]
          simp only [Ne.symm hh, false_implies, true_and]
        simp only [hc, hh, ↓reduceIte, one_mul]
    simp only [hstep, prod_mul_distrib, Fintype.prod_ite_eq', prod_sum_compatibleAt β T hT.2,
      ownReach_cons]

/-- The product mixed strategy gives a list of own moves without repeated information sets the
behavior probability of the list. -/
theorem seqMass_behaviorToMixed (β : BehaviorStrategy A i) {T : List (OwnMove A i)}
    (hT : (T.map Sigma.fst).Nodup) : seqMass (behaviorToMixed β) T = ownReach β T := by
  classical
  rw [← prod_sum_compatibleAt β T hT, Fintype.prod_sum, seqMass, PMF.toOuterMeasure_apply,
    tsum_fintype]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Consistent s T
  · rw [Set.indicator_of_mem hs, behaviorToMixed_apply]
    exact prod_congr rfl fun h _ => by
      rw [ite_eq_left ((consistent_iff_forall_compatibleAt s T).1 hs h), mul_one]
  · rw [Set.indicator_of_notMem hs]
    obtain ⟨h, hh⟩ := not_forall.1 (mt (consistent_iff_forall_compatibleAt s T).2 hs)
    exact (prod_eq_zero (mem_univ h) (by rw [ite_eq_right hh, mul_zero])).symm

variable [DecidableEq ι]

/-- **Kuhn, behavior to mixed.** If player `i` has perfect recall and has finitely many
information sets and actions, then for every behavior strategy `β` of `i` and every profile `π`
of pure plans of the other players, the product mixed strategy `behaviorToMixed β` and `β`
induce the same distribution on terminal histories. -/
theorem behaviorDistribution_eq_bind_behaviorToMixed (t : ExtensiveFormGame ι I A)
    (hr : t.PerfectRecall i) (β : BehaviorStrategy A i) (π : ∀ i, PureStrategy A i) :
    t.behaviorDistribution (Function.update (pureBehavior π) i β) =
      (behaviorToMixed β).bind fun s => t.pureDistribution (Function.update π i s) :=
  (bind_pureDistribution_update_eq_behaviorDistribution t i _ β
    (fun l => seqMass_behaviorToMixed β (hr.nodup_trace l)) π).symm

end BehaviorToMixed

/-- If player `i` has perfect recall and finitely many information sets and actions, then for
every behavior strategy `β` of `i` there is a mixed strategy `μ` of `i` such that, against every
profile `π` of pure plans of the other players, `μ` and `β` induce the same distribution on
terminal histories. The mixed strategy does not depend on `π`. -/
theorem exists_mixed_realizationEquivalent [DecidableEq ι] {i : ι} [Finite (I i)]
    [∀ h, Finite (A i h)] (t : ExtensiveFormGame ι I A) (hr : t.PerfectRecall i)
    (β : BehaviorStrategy A i) :
    ∃ μ : MixedStrategy A i, ∀ π : ∀ i, PureStrategy A i,
      (μ.bind fun s => t.pureDistribution (Function.update π i s)) =
        t.behaviorDistribution (Function.update (pureBehavior π) i β) := by
  have := Fintype.ofFinite (I i)
  have := fun h => Fintype.ofFinite (A i h)
  exact ⟨behaviorToMixed β, fun π => (behaviorDistribution_eq_bind_behaviorToMixed t hr β π).symm⟩

section MixedToBehavior

variable [DecidableEq ι] {i : ι}

omit [DecidableEq ι] in
theorem exists_mem_support_of_seqMass_ne_zero {μ : MixedStrategy A i} {T : List (OwnMove A i)}
    (hμ : seqMass μ T ≠ 0) : ∃ s ∈ {s | Consistent s T}, s ∈ μ.support := by
  obtain ⟨s, hs, hT⟩ := Set.not_disjoint_iff.1
    (mt (PMF.toOuterMeasure_apply_eq_zero_iff μ {s | Consistent s T}).2 hμ)
  exact ⟨s, hT, hs⟩

/-- The behavior strategy of conditional own-sequence probabilities: at `h`, the law of the
plan's action at `h` given that the plan agrees with the own past leading to `h`. When that own
past has probability zero, the fallback law `ν h` is used. -/
noncomputable def mixedToBehavior (t : ExtensiveFormGame ι I A) (i : ι) (μ : MixedStrategy A i)
    (ν : BehaviorStrategy A i) : BehaviorStrategy A i := fun h =>
  if hμ : seqMass μ (t.ownPrefix i h) = 0 then ν h
  else (μ.filter {s | Consistent s (t.ownPrefix i h)}
    (exists_mem_support_of_seqMass_ne_zero hμ)).map fun s => s h

theorem mixedToBehavior_apply_of_eq_zero (t : ExtensiveFormGame ι I A) (μ : MixedStrategy A i)
    (ν : BehaviorStrategy A i) {h : I i} (hμ : seqMass μ (t.ownPrefix i h) = 0) :
    mixedToBehavior t i μ ν h = ν h :=
  dite_eq_left hμ

/-- Away from null own pasts, the conditional law is a ratio of realization probabilities. -/
theorem mixedToBehavior_apply (t : ExtensiveFormGame ι I A) (μ : MixedStrategy A i)
    (ν : BehaviorStrategy A i) {h : I i} (hμ : seqMass μ (t.ownPrefix i h) ≠ 0) (a : A i h) :
    mixedToBehavior t i μ ν h a =
      seqMass μ (t.ownPrefix i h ++ [⟨h, a⟩]) / seqMass μ (t.ownPrefix i h) := by
  rw [mixedToBehavior, dite_eq_right hμ, PMF.map_apply]
  simp_rw [PMF.filter_apply]
  rw [div_eq_mul_inv, seqMass, seqMass, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun s => ?_
  have hc : Consistent s (t.ownPrefix i h ++ [⟨h, a⟩]) ↔
      Consistent s (t.ownPrefix i h) ∧ a = s h := by
    simp [consistent_append, eq_comm]
  by_cases hs : Consistent s (t.ownPrefix i h ++ [⟨h, a⟩])
  · obtain ⟨hp, ha⟩ := hc.1 hs
    have hs' : s ∈ {s | Consistent s (t.ownPrefix i h ++ [⟨h, a⟩])} := hs
    have hp' : s ∈ {s | Consistent s (t.ownPrefix i h)} := hp
    rw [ite_eq_left ha, Set.indicator_of_mem hp', Set.indicator_of_mem hs']
  · have hs' : s ∉ {s | Consistent s (t.ownPrefix i h ++ [⟨h, a⟩])} := hs
    rw [Set.indicator_of_notMem hs', zero_mul]
    by_cases ha : a = s h
    · have hp' : s ∉ {s | Consistent s (t.ownPrefix i h)} := fun hp => hs (hc.2 ⟨hp, ha⟩)
      rw [ite_eq_left ha, Set.indicator_of_notMem hp', zero_mul]
    · rw [ite_eq_right ha]

/-- Telescoping: along a list of own moves each preceded by its own past, the conditional
own-sequence probabilities multiply to the realization probability of the list. A null prefix
makes both sides zero, whatever the fallback law. -/
theorem ownReach_mixedToBehavior (t : ExtensiveFormGame ι I A) (μ : MixedStrategy A i)
    (ν : BehaviorStrategy A i) {T : List (OwnMove A i)}
    (hT : ∀ (p : List (OwnMove A i)) (h : I i) (a : A i h) (q : List (OwnMove A i)),
      T = p ++ ⟨h, a⟩ :: q → t.ownPrefix i h = p) :
    ownReach (mixedToBehavior t i μ ν) T = seqMass μ T := by
  induction T using List.reverseRecOn with
  | nil => simp
  | append_singleton T x ih =>
    obtain ⟨h, a⟩ := x
    have hp : t.ownPrefix i h = T := hT T h a [] rfl
    rw [ownReach_append, ih fun p h' a' q hs => hT p h' a' (q ++ [⟨h, a⟩]) (by simp [hs]),
      ownReach_cons, ownReach_nil, mul_one]
    by_cases hμ : seqMass μ T = 0
    · rw [hμ, zero_mul]
      exact (le_antisymm ((seqMass_append_le μ T _).trans_eq hμ) zero_le).symm
    · rw [mixedToBehavior_apply t μ ν (hp ▸ hμ), hp,
        ENNReal.mul_div_cancel hμ (ne_top_of_le_ne_top ENNReal.one_ne_top (seqMass_le_one μ T))]

/-- **Kuhn, mixed to behavior.** If player `i` has perfect recall, then for every mixed strategy
`μ` of `i`, every fallback behavior strategy `ν` and every profile `π` of pure plans of the other
players, `μ` and the conditional own-sequence behavior strategy `mixedToBehavior t i μ ν` induce
the same distribution on terminal histories. -/
theorem bind_eq_behaviorDistribution_mixedToBehavior (t : ExtensiveFormGame ι I A)
    (hr : t.PerfectRecall i) (μ : MixedStrategy A i) (ν : BehaviorStrategy A i)
    (π : ∀ i, PureStrategy A i) :
    (μ.bind fun s => t.pureDistribution (Function.update π i s)) =
      t.behaviorDistribution (Function.update (pureBehavior π) i (mixedToBehavior t i μ ν)) :=
  bind_pureDistribution_update_eq_behaviorDistribution t i μ _
    (fun _ => (ownReach_mixedToBehavior t μ ν fun _ _ _ _ hs => hr.ownPrefix_eq hs).symm) π

/-- If player `i` has perfect recall and every information set of `i` has a nonempty action
type, then for every mixed strategy `μ` of `i` there is a behavior strategy `β` of `i` such that,
against every profile `π` of pure plans of the other players, `μ` and `β` induce the same
distribution on terminal histories. The behavior strategy does not depend on `π`. -/
theorem exists_behavior_realizationEquivalent [∀ h, Nonempty (A i h)]
    (t : ExtensiveFormGame ι I A) (hr : t.PerfectRecall i) (μ : MixedStrategy A i) :
    ∃ β : BehaviorStrategy A i, ∀ π : ∀ i, PureStrategy A i,
      (μ.bind fun s => t.pureDistribution (Function.update π i s)) =
        t.behaviorDistribution (Function.update (pureBehavior π) i β) :=
  ⟨mixedToBehavior t i μ fun _ => PMF.pure (Classical.arbitrary _),
    bind_eq_behaviorDistribution_mixedToBehavior t hr μ _⟩

end MixedToBehavior

section MixedDistribution

variable [Fintype ι] [∀ i, Fintype (I i)] [∀ i h, Fintype (A i h)] [DecidableEq ι]

/-- With the others' pure plans as degenerate mixed strategies, independent sampling of complete
plans is the pushforward of the focal mixed strategy. -/
theorem mixedProfileDistribution_update_pure (i : ι) (μ : MixedStrategy A i)
    (π : ∀ i, PureStrategy A i) :
    mixedProfileDistribution (Function.update (fun j => PMF.pure (π j)) i μ) =
      μ.map (Function.update π i) := by
  classical
  ext s'
  have hval : mixedProfileDistribution (Function.update (fun j => PMF.pure (π j)) i μ) s' =
      ∏ j, Function.update (fun j => PMF.pure (π j)) i μ j (s' j) := rfl
  rw [hval, PMF.map_apply]
  by_cases hs' : ∀ j, j ≠ i → s' j = π j
  · have hupd : Function.update π i (s' i) = s' := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj, hs' j hj]
    rw [Fintype.prod_eq_single i fun j hj => by
        rw [Function.update_of_ne hj, hs' j hj, PMF.pure_apply_self],
      Function.update_self, tsum_eq_single (s' i), ite_eq_left hupd.symm]
    intro s hs
    refine ite_eq_right fun he => hs ?_
    rw [he, Function.update_self]
  · obtain ⟨j, hj, hne⟩ := not_forall₂.1 hs'
    rw [prod_eq_zero (mem_univ j) (by rw [Function.update_of_ne hj, PMF.pure_apply_of_ne _ _ hne])]
    refine (tsum_eq_zero_iff.2 fun s => ite_eq_right fun he => hne ?_).symm
    rw [he, Function.update_of_ne hj]

/-- Against pure plans of the others, the Atlas mixed terminal-history law of a focal mixed
strategy is its bind over the focal pure plans. -/
theorem mixedDistribution_update_pure (t : ExtensiveFormGame ι I A) (i : ι)
    (μ : MixedStrategy A i) (π : ∀ i, PureStrategy A i) :
    t.mixedDistribution (Function.update (fun j => PMF.pure (π j)) i μ) =
      μ.bind fun s => t.pureDistribution (Function.update π i s) := by
  rw [mixedDistribution, mixedProfileDistribution_update_pure, PMF.bind_map]
  rfl

/-- **Kuhn's realization equivalence** in terms of the Atlas mixed and behavior laws. Suppose
there are finitely many players, information sets and actions, every action type is nonempty,
and player `i` has perfect recall. Then every mixed strategy of `i` has a behavior strategy, and
every behavior strategy of `i` has a mixed strategy, chosen before the others' plans, such that
against every profile `π` of pure plans of the other players (played as degenerate mixed
strategies in `mixedDistribution`) the two induce the same distribution on terminal
histories. -/
theorem kuhn_realizationEquivalence [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A)
    (i : ι) (hr : t.PerfectRecall i) :
    (∀ μ : MixedStrategy A i, ∃ β : BehaviorStrategy A i, ∀ π : ∀ i, PureStrategy A i,
      t.mixedDistribution (Function.update (fun j => PMF.pure (π j)) i μ) =
        t.behaviorDistribution (Function.update (pureBehavior π) i β)) ∧
    (∀ β : BehaviorStrategy A i, ∃ μ : MixedStrategy A i, ∀ π : ∀ i, PureStrategy A i,
      t.mixedDistribution (Function.update (fun j => PMF.pure (π j)) i μ) =
        t.behaviorDistribution (Function.update (pureBehavior π) i β)) := by
  refine ⟨fun μ => ?_, fun β => ?_⟩
  · obtain ⟨β, hβ⟩ := exists_behavior_realizationEquivalent t hr μ
    exact ⟨β, fun π => (mixedDistribution_update_pure t i μ π).trans (hβ π)⟩
  · obtain ⟨μ, hμ⟩ := exists_mixed_realizationEquivalent t hr β
    exact ⟨μ, fun π => (mixedDistribution_update_pure t i μ π).trans (hμ π)⟩

end MixedDistribution

end ExtensiveFormGame

end MathlibExt.GameTheory
