/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.OneCounterNetDeterminization

/-! Examples and checks for `MathlibExt.TheoryOfComputation.OneCounterNetDeterminization`. -/

namespace MathlibExtTest.TheoryOfComputation.OneCounterNetDeterminization

open Cslib.CounterNetsWanted CounterNet

/-- A one-counter net over a one-letter alphabet with one state, initial and accepting, whose
only transition reads the letter and subtracts one from the counter. -/
private def decNet : CounterNet (Fin 1) (Fin 1) 1 where
  init := {0}
  final := {0}
  trans := {(0, 0, fun _ => -1, 0)}

/-- `decNet` is deterministic. -/
private theorem decNet_isDeterministic : decNet.IsDeterministic := by
  refine ⟨Finset.card_singleton _, ?_⟩
  intro p σ e₁ q₁ e₂ q₂ h₁ h₂
  simp only [decNet, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
  obtain ⟨-, -, rfl, rfl⟩ := h₁
  obtain ⟨-, -, rfl, rfl⟩ := h₂
  rfl

/-- From counter `1`, `decNet` accepts the one-letter word. -/
private theorem decNet_mem_one : [0] ∈ decNet.languageFrom (fun _ => 1) := by
  rw [mem_languageFrom_iff]
  refine ⟨[(0, fun _ => 1), (0, fun _ => 0)], IsRun.step ?_ (IsRun.single _),
    ⟨0, fun _ => 1, rfl, Finset.mem_singleton_self _, rfl⟩,
    ⟨0, fun _ => 0, rfl, Finset.mem_singleton_self _⟩⟩
  have he : vecDiff (fun _ : Fin 1 => (0 : ℕ)) (fun _ => 1) = fun _ => -1 := by
    funext j
    simp [vecDiff]
  rw [he]
  exact Finset.mem_singleton_self _

/-- From counter `0`, `decNet` does not accept the one-letter word. -/
example : [0] ∉ decNet.languageFrom (fun _ => 0) := by
  rw [mem_languageFrom_iff]
  rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, -, rfl⟩, -⟩
  cases hrun with
  | @step w cfgs' p q u v σ hδ _ =>
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
    obtain ⟨-, rfl⟩ := hhead
    have he := congrArg (fun t => t.2.2.1) (Finset.mem_singleton.mp hδ)
    have h0 := congrFun he 0
    simp only [vecDiff] at h0
    omega

/-- From counter `2`, `decNet` accepts the one-letter word. -/
example : [0] ∈ decNet.languageFrom (fun _ => 2) :=
  decNet.languageFrom_mono (by intro j; simp) decNet_mem_one

/-- `decNet` is uniformly determinizable. -/
private theorem decNet_uniformlyDeterminizable : decNet.UniformlyDeterminizable :=
  (uniformlyDeterminizable_iff decNet).mpr
    ⟨Fin 1, inferInstance, decNet, decNet_isDeterministic, fun _ => rfl⟩

/-- `decNet` is ∀-, 0- and ∃-determinizable. -/
example : decNet.ForallDeterminizable ∧ decNet.ZeroDeterminizable ∧
    decNet.ExistsDeterminizable :=
  ⟨decNet_uniformlyDeterminizable.forallDeterminizable,
    decNet_uniformlyDeterminizable.forallDeterminizable.zeroDeterminizable,
    decNet_uniformlyDeterminizable.forallDeterminizable.zeroDeterminizable.existsDeterminizable⟩

/-- Some deterministic one-counter net over the one-letter alphabet, with states in a finite type,
accepts the one-letter word from counter `0`. -/
example : ∃ (P : Type) (_ : Finite P) (D : CounterNet (Fin 1) P 1), D.IsDeterministic ∧
    [0] ∈ D.languageFrom (fun _ => 0) := by
  obtain ⟨P, hP, D, hD, hL⟩ :=
    (forallDeterminizable_iff decNet).mp decNet_uniformlyDeterminizable.forallDeterminizable 1
  exact ⟨P, hP, D, hD, hL ▸ decNet_mem_one⟩

end MathlibExtTest.TheoryOfComputation.OneCounterNetDeterminization
