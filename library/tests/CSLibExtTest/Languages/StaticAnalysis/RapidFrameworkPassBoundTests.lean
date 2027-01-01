/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.RapidFrameworkPassBound
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Fin.Basic

/-!
# Tests for the Kam–Ullman pass bound

* Bit-vector problems: on a bounded distributive lattice, the functions `x ↦ (x ⊓ k) ⊔ g` form a
  rapid admissible set, so both pass bounds hold for them.
* On the chain `0 < 1 < 2 < 3`, the set of all functions that preserve binary meets is admissible
  and not rapid.
* The last clause of admissibility cannot be dropped: a distributive function space on the same
  chain is not rapid, although Algorithm K always stops within `d + 3` passes, because no function
  in it takes a value above `2` at the least element.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.RapidFrameworkPassBoundTests

open Cslib.StaticAnalysis

section BitVector

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- The transfer functions of bit-vector problems: keep `k` and generate `g`. -/
def genKill (L : Type*) [DistribLattice L] : Set (L → L) :=
  {f | ∃ k g : L, f = fun x => (x ⊓ k) ⊔ g}

theorem genKill_admissible : IsAdmissibleFunctionSpace (genKill L) where
  map_inf := by
    rintro _ ⟨k, g, rfl⟩ a b
    rw [← sup_inf_right, ← inf_inf_distrib_right]
  id_mem := ⟨⊤, ⊥, by ext; simp⟩
  comp_mem := by
    rintro _ ⟨k, g, rfl⟩ _ ⟨k', g', rfl⟩
    refine ⟨k' ⊓ k, (g' ⊓ k) ⊔ g, funext fun x => ?_⟩
    simp [inf_sup_right, inf_assoc, sup_assoc]
  exists_le_apply_bot x := ⟨_, ⟨⊤, x, rfl⟩, le_sup_right⟩

theorem genKill_rapid : IsRapid (genKill L) := by
  rw [isRapid_iff_of_orderTop genKill_admissible.map_inf]
  rintro _ ⟨k, g, rfl⟩ _ ⟨k', g', rfl⟩
  simp only [bot_inf_eq, bot_sup_eq, top_inf_eq, inf_sup_left]
  exact sup_le_sup_left inf_le_right _

example {V : Type*} [DecidableEq V] [Hashable V] (G : FlowGraph V) (f : V → L → L)
    (hf : ∀ v, f v ∈ genKill L) : G.passCountK f ≤ G.loopConnectedness + 3 ∧
      G.passCountMK f ≤ G.loopConnectedness + 2 := by
  obtain ⟨-, hK, -, -, hMK⟩ := kam_ullman_rapid_pass_bound (genKill_admissible (L := L))
  exact ⟨(hK genKill_rapid V G f hf).1, (hMK.2 genKill_rapid V G f hf).1⟩

end BitVector

/-- The function `0, 1, 2, 3 ↦ 0, 1, 1, 3` on the chain `0 < 1 < 2 < 3`. -/
def lower : Fin 4 → Fin 4 := ![0, 1, 1, 3]

section NotRapid

/-- All functions on the chain `0 < 1 < 2 < 3` that preserve binary meets. -/
def all : Set (Fin 4 → Fin 4) := {f | ∀ a b, f (a ⊓ b) = f a ⊓ f b}

theorem all_admissible : IsAdmissibleFunctionSpace all where
  map_inf _ hf := hf
  id_mem _ _ := rfl
  comp_mem f hf g hg a b := by simp [hf _ _, hg _ _]
  exists_le_apply_bot x := ⟨fun _ => x, fun _ _ => (inf_idem x).symm, le_rfl⟩

theorem not_rapid_all : ¬ IsRapid all := fun h =>
  absurd (h lower (show ∀ a b, _ by decide) (fun _ => 2) (show ∀ a b, _ by decide) 3) (by decide)

-- A flow graph of loop connectedness 2 needs six passes, one more than the bound for rapid sets.
example : ∃ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → Fin 4 → Fin 4), (∀ v, f v ∈ all) ∧
    G.loopConnectedness = 2 ∧ 6 ≤ G.passCountK f := by
  obtain ⟨n, G, f, hf, hd, hle⟩ :=
    (kam_ullman_rapid_pass_bound.{0} all_admissible).2.2.1 not_rapid_all 2 (by omega)
  exact ⟨n, G, f, hf, hd, mod_cast hle⟩

end NotRapid

section NotAdmissible

/-- The identity, `lower`, and the constant functions with values `1` and `2`. -/
def few : Set (Fin 4 → Fin 4) := {id, lower, fun _ => 1, fun _ => 2}

theorem few_distributive : IsDistributiveFunctionSpace few where
  map_inf := by rintro _ (rfl | rfl | rfl | rfl) <;> decide
  id_mem := .inl rfl
  comp_mem := by
    rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl)
    all_goals first
      | exact .inl (funext (by decide))
      | exact .inr (.inl (funext (by decide)))
      | exact .inr (.inr (.inl (funext (by decide))))
      | exact .inr (.inr (.inr (funext (by decide))))

-- Not rapid, not admissible, and still within the pass bound on every flow graph.
example : ¬ IsRapid few ∧ ¬ IsAdmissibleFunctionSpace few ∧
    ∀ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → Fin 4 → Fin 4),
      (∀ v, f v ∈ few) → G.passCountK f ≤ G.loopConnectedness + 3 := by
  have hrapid : ¬ IsRapid few := fun h =>
    absurd (h lower (.inr (.inl rfl)) (fun _ => 2) (.inr (.inr (.inr rfl))) 3) (by decide)
  have hbound := (forall_passCountK_le_iff few_distributive).2 (by
    rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) <;> decide)
  exact ⟨hrapid, fun h => hrapid ((kam_ullman_rapid_pass_bound.{0} h).1.2 hbound), hbound⟩

end NotAdmissible

end Cslib.StaticAnalysis.RapidFrameworkPassBoundTests
