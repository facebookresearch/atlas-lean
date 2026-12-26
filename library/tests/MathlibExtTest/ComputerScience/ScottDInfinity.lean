/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.ScottDInfinity

/-!
# Tests of Scott’s chosen-system isomorphism

A Boolean projection pair embeds `true` as the identity map. The tests distinguish the
embedded Boolean values, recover every stage coordinate, and specialize Scott’s formulas
to application and constant functions.

D. Scott, *Continuous Lattices*, Oxford PRG-7 (1971), Proposition 3.7, Section 4,
Propositions 4.1–4.2 and Theorem 4.4 (including the formulas in its proof).
-/

@[expose] public section

namespace MathlibExtTest.ComputerScience.ScottDInfinity

open Set Topology Topology.WithScott
open MathlibExt.Order.ScottDInfinityWanted
open MathlibExt.Order.ScottContinuity.ContinuousLattice

open MathlibExt.Order.InverseLimitDomainWanted (Maps Level)

attribute [local instance] MathlibExt.Order.InverseLimitDomainWanted.mapsSupSet
  MathlibExt.Order.InverseLimitDomainWanted.mapsLattice
  MathlibExt.Order.InverseLimitDomainWanted.Stage.lattice

noncomputable section

private def booleanMap (a : Bool) : Maps Bool Bool :=
  ⟨fun b => a ⊓ b, by
    cases a <;> simp⟩

private def booleanPair : ProjectionPair Bool (Maps Bool Bool) where
  emb := ⟨booleanMap, UpperScottContinuous.of_map_sSup fun s _ _ => by
    apply Subtype.ext
    funext b
    rw [maps_sSup_apply, ← Set.image_comp, sSup_image]
    change sSup s ⊓ b = ⨆ a ∈ s, a ⊓ b
    cases b
    · change sSup s ⊓ (⊥ : Bool) = ⨆ a ∈ s, a ⊓ ⊥
      simp only [inf_bot_eq, iSup_bot]
    · simp [sSup_eq_iSup]⟩
  proj := ⟨fun f => f.1 true, UpperScottContinuous.of_map_sSup fun s _ _ =>
    maps_sSup_apply _ _ s true⟩
  retract a := by change a ⊓ true = a; exact inf_top_eq a
  approx f b := by cases b <;> simp [booleanMap]

example : booleanPair.emb.1 true = ⟨id, UpperScottContinuous.id⟩ := by
  apply Subtype.ext
  funext b
  exact top_inf_eq b

example : Nontrivial (Limit Bool booleanPair) := by
  obtain ⟨c, _, _, incl, proj, _, hret, _⟩ :=
    exists_orderIso_scottContinuous_self_of_projectionPair Bool isContinuousLattice_bool booleanPair
  refine ⟨⟨(incl 0).1 false, (incl 0).1 true, ?_⟩⟩
  intro h
  have he := congrArg (proj 0).1 h
  rw [hret 0 false, hret 0 true] at he
  exact Bool.false_ne_true he

example :
    ∃ c : CompleteLattice (Limit Bool booleanPair),
      letI := c
      ∃ incl : (n : ℕ) → Maps (Level Bool n) (Limit Bool booleanPair),
        ∃ proj : (n : ℕ) → Maps (Limit Bool booleanPair) (Level Bool n),
          ∃ e : Limit Bool booleanPair ≃o Maps (Limit Bool booleanPair) (Limit Bool booleanPair),
            ∃ h : WithScott (Limit Bool booleanPair) ≃ₜ
                WithScott (Maps (Limit Bool booleanPair) (Limit Bool booleanPair)),
              (∀ n a, coord Bool booleanPair n ((incl n).1 a) = a) ∧
              (∀ f y, f.1 y = ⨆ n,
                (incl n).1 ((coord Bool booleanPair (n + 1) (e.symm f)).1 ((proj n).1 y))) ∧
              (∀ z, e.symm ⟨fun _ => z, UpperScottContinuous.const z⟩ = ⨆ n,
                (incl (n + 1)).1 ⟨fun _ => (proj n).1 z, UpperScottContinuous.const _⟩) ∧
              h (toScott ((incl 0).1 false)) ≠ h (toScott ((incl 0).1 true)) := by
  obtain ⟨c, _, _, incl, proj, hc, hr, _, e, _, _, hF, hG, h, _, _⟩ :=
    exists_orderIso_scottContinuous_self_of_projectionPair Bool isContinuousLattice_bool booleanPair
  refine ⟨c, incl, proj, e, h, ?_, ?_, ?_, ?_⟩
  · intro n a
    rw [← hc, hr]
  · intro f y
    simpa only [e.apply_symm_apply] using hF (e.symm f) y
  · intro z
    exact hG ⟨fun _ => z, UpperScottContinuous.const z⟩
  · intro he
    have he' := h.injective he
    have hp := congrArg (fun x => (proj 0).1 (ofScott x)) he'
    change (proj 0).1 ((incl 0).1 false) = (proj 0).1 ((incl 0).1 true) at hp
    rw [hr 0 false, hr 0 true] at hp
    exact Bool.false_ne_true hp

end

end MathlibExtTest.ComputerScience.ScottDInfinity
