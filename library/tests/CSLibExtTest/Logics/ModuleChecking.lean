/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ModuleChecking

namespace Cslib.ModuleCheckingTests

open OpenKripkeStructure

/-! ## A module whose environment can avoid the atom

The initial state `false` is an environment state with successors `false` and `true`, and
`true` loops. The atom holds only at `true`, and the environment has perfect information. -/

private def choice : OpenKripkeStructure Bool Unit where
  lts := ⟨fun s _ t => s = false ∨ t = true⟩
  initial := {false}
  label s _ := s = true
  init := false
  initial_eq := rfl
  env := {false}
  indist := Setoid.ker id
  mem_env_iff_of_indist s s' h := by
    rw [Setoid.ker_def] at h
    simp only [id] at h
    rw [h]

/-- The strategy tree in which the environment always takes the loop at `false`. -/
private def stay : Set (List Bool) := {x | ∃ n, x = List.replicate (n + 1) false}

private theorem vis_injective : Function.Injective choice.vis := by
  refine List.map_injective_iff.mpr fun a b h => ?_
  exact Setoid.ker_def.mp (Quotient.exact h)

private theorem stay_isStrategyTree : choice.IsStrategyTree stay where
  isNode := by
    rintro _ ⟨n, rfl⟩
    exact ⟨rfl, List.isChain_replicate_of_rel _ (Or.inl rfl)⟩
  root_mem := ⟨0, rfl⟩
  prefix_mem := by
    rintro _ ⟨n, rfl⟩ y hyx hy
    refine ⟨y.length - 1, List.eq_replicate_iff.mpr ⟨?_, fun b hb =>
      List.eq_of_mem_replicate (hyx.subset hb)⟩⟩
    have := List.length_pos_iff.mpr hy
    omega
  child_mem_of_not_mem_env := by
    rintro _ ⟨n, rfl⟩ s hs hsys
    simp only [List.getLast?_replicate, Nat.add_one_ne_zero, ite_false, Option.mem_def,
      Option.some.injEq] at hs
    exact absurd (Set.mem_singleton_iff.mpr hs.symm) hsys
  exists_child_mem_of_mem_env := by
    rintro _ ⟨n, rfl⟩ s hs _ _
    simp only [List.getLast?_replicate, Nat.add_one_ne_zero, ite_false, Option.mem_def,
      Option.some.injEq] at hs
    subst hs
    exact ⟨false, Or.inl rfl, n + 1, (List.replicate_succ' (n := n + 1)).symm⟩
  mem_iff_of_vis_eq x₁ x₂ _ _ h := by
    rw [vis_injective h]

-- In the whole computation tree, the root has a child `[false, true]` labelled by the atom.
example : CTL.Satisfies (treeLTS {x | choice.IsNode x}) (fun x => choice.nodeLabel x.val)
    ⟨[false], choice.isStrategyTree_setOf_isNode.root_mem⟩ (.existsNext (.atom ())) := by
  have hnode : choice.IsNode [false, true] :=
    ⟨rfl, List.isChain_cons_cons.mpr ⟨Or.inl rfl, List.isChain_singleton _⟩⟩
  exact ⟨(), ⟨[false, true], hnode⟩, ⟨true, rfl⟩, ⟨true, rfl, rfl⟩⟩

-- The environment can prune the child `[false, true]`, so `EX p` is not reactively satisfied.
example : ¬choice.ReactivelySatisfies (.existsNext (.atom ())) := by
  intro h
  obtain ⟨_, ⟨x, n, rfl⟩, ⟨t, ht⟩, s, hs, hlabel⟩ := h stay stay_isStrategyTree
  simp only [List.getLast?_replicate, Nat.add_one_ne_zero, ite_false, Option.mem_def,
    Option.some.injEq] at hs
  exact absurd (hs ▸ hlabel : false = true) Bool.false_ne_true

-- With the atom at both states, every strategy tree satisfies `EX p`, since the root keeps a
-- child.
private def choiceAll : OpenKripkeStructure Bool Unit :=
  { choice with label := fun _ _ => True }

example : choiceAll.ReactivelySatisfies (.existsNext (.atom ())) := by
  intro T hT
  obtain ⟨t, ht, hmem⟩ := hT.exists_child_mem_of_mem_env [false] hT.root_mem false rfl rfl
    ⟨false, Or.inl rfl⟩
  exact ⟨(), ⟨[false] ++ [t], hmem⟩, ⟨t, rfl⟩, t, by simp, trivial⟩

/-! ## Open pushdown systems

A one-state OPD whose stack symbol `false` is hidden and `true` is visible, with the pair
(control state, top `false`) an environment pair. -/

private def hidden : OpenPushdownSystem Unit Unit Bool Unit Bool where
  ctrlVars _ := ∅
  ctrlVars_injective _ _ _ := rfl
  visibleCtrl := ∅
  stackVars b := {b}
  stackVars_injective := Set.singleton_injective
  visibleStack := {true}
  init := ()
  internal := ∅
  push := Set.univ
  pop := Set.univ
  label _ _ _ := True
  env := {((), some false)}
  mem_env_iff q q' α α' _ h := by
    have hvis (b : Bool) : OpenPushdownSystem.visibleSymbol {true} {b} =
        if b then some {true} else none := by
      cases b <;> simp [OpenPushdownSystem.visibleSymbol, Set.subset_def]
    have heq : α.head? = α'.head? := by
      rcases ha : α.head? with _ | ⟨_ | _⟩ <;> rcases ha' : α'.head? with _ | ⟨_ | _⟩ <;>
        simp_all
    cases q
    cases q'
    rw [heq]

private theorem hidden_visSym (b : Bool) : hidden.visSym b = if b then some {true} else none := by
  cases b <;> simp [hidden, OpenPushdownSystem.visSym, OpenPushdownSystem.visibleSymbol,
    Set.subset_def]

-- The hidden symbol `false` has visible part `ε`, so the stack content depth is not visible.
example : ¬hidden.VisibleStackDepth := fun h => h false (by simp [hidden_visSym])

-- Pushing the hidden symbol makes two configurations look alike although only one of them is an
-- environment configuration, so this OPD induces no module.
example : ¬hidden.TurnVisible := by
  intro h
  have hv : hidden.visConfig ((), [false, true]) = hidden.visConfig ((), [true]) := by
    simp [OpenPushdownSystem.visConfig, OpenPushdownSystem.visStack, hidden_visSym]
  have := (h _ _ hv).mp (show ((), some false) ∈ hidden.env from rfl)
  simp [OpenPushdownSystem.IsEnvConfig, hidden] at this

/-- A one-state OPD with the single visible stack symbol `()` and no environment pairs. -/
private def visible : OpenPushdownSystem Unit Unit Unit Unit Unit where
  ctrlVars _ := ∅
  ctrlVars_injective _ _ _ := rfl
  visibleCtrl := ∅
  stackVars _ := Set.univ
  stackVars_injective _ _ _ := rfl
  visibleStack := Set.univ
  init := ()
  internal := ∅
  push := Set.univ
  pop := {((), some (), ())}
  label _ g _ := g = none
  env := ∅
  mem_env_iff _ _ _ _ _ _ := Iff.rfl

private theorem visible_visibleStackDepth : visible.VisibleStackDepth := fun _ => by
  simp [visible, OpenPushdownSystem.visSym, OpenPushdownSystem.visibleSymbol]

private noncomputable def visibleModule : OpenKripkeStructure (Unit × List Unit) Unit :=
  visible.toOpenKripkeStructure (visible.turnVisible_of_visibleStackDepth
    visible_visibleStackDepth)

-- The module of the OPD starts with the empty stack, where the atom holds, and can push.
example : visibleModule.init = ((), []) := rfl

example : visibleModule.label ((), []) () := rfl

example : visibleModule.lts.Tr ((), []) () ((), [()]) :=
  Or.inr (Or.inl ⟨(), trivial, rfl⟩)

-- A pop of a symbol removes it, and there is no pop of the bottom symbol.
example : visibleModule.lts.Tr ((), [()]) () ((), []) :=
  Or.inr (Or.inr (Or.inr ⟨(), rfl, rfl⟩))

example : ¬visibleModule.lts.Tr ((), []) () ((), []) := by
  simp [visibleModule, OpenPushdownSystem.toOpenKripkeStructure, OpenPushdownSystem.step,
    visible]

end Cslib.ModuleCheckingTests
