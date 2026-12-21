/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Kernel (KernelInstance Graph WellFormed)

/-- For a fixed `k`, the decision problem accepts an encoded instance exactly when it is well
formed and feasible. -/
private theorem dec_bitEncode (k : ℕ) (i : KernelInstance) :
    kPathFreeDominatingSetDec k (bitEncode i) = true ↔ WellFormed i ∧ KPathFreeDominatingSetFeasible k i := by
  simp [kPathFreeDominatingSetDec, bitDecode_bitEncode]

/-- The arc `0 → 1`. -/
private abbrev arc : KernelInstance := (2, [(0, 1)])

/-- The instance has the vertex set, arc list and well formedness of KERNEL. -/
example (i : KernelInstance) : WellFormed i ↔ Kernel.WellFormed i := Iff.rfl

/-- A set with fewer than `k` vertices contains no path with `k` vertices. -/
private theorem not_hasPathIn_of_card {n k : ℕ} (G : Digraph (Fin n)) (S : Finset (Fin n))
    (h : S.card < k) : ¬ HasPathIn G S k := by
  rintro ⟨p, hp, hS, -⟩
  have := Finset.card_le_card_of_injOn (s := Finset.univ) p (fun j _ => hS j) hp.injOn
  simp at this
  omega

/-- With `k = 2`, the set `{0}` dominates `1` through the arc `0 → 1`, and one vertex holds no
path with two vertices. -/
private theorem arc_feasible : KPathFreeDominatingSetFeasible 2 arc := by
  refine ⟨{0}, fun y hy => ⟨0, by simp, ?_⟩, not_hasPathIn_of_card _ _ (by simp)⟩
  have : y = 1 := by
    fin_cases y
    · simp at hy
    · rfl
  subst this
  simp [Graph]

/-- With `k = 1`, one isolated vertex must be in the set to be dominated, and then the set holds
a path with one vertex. -/
private theorem one_not_feasible :
    ¬ KPathFreeDominatingSetFeasible 1 ((1, []) : KernelInstance) := by
  rintro ⟨S, hdom, hpath⟩
  have h0 : (0 : Fin 1) ∈ S := by
    by_contra h
    obtain ⟨x, -, hx⟩ := hdom 0 h
    simp [Graph] at hx
  exact hpath
    ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun _ => h0, fun j h => by omega⟩

/-- With `k = 0`, every set contains the path with no vertices, so no instance is feasible. -/
example (i : KernelInstance) : ¬ KPathFreeDominatingSetFeasible 0 i :=
  fun ⟨_, _, h⟩ => h ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- The decision problem with `k = 2` accepts the arc `0 → 1`. -/
example : kPathFreeDominatingSetDec 2 (bitEncode arc) = true :=
  (dec_bitEncode _ _).2 ⟨by unfold Kernel.WellFormed; decide, arc_feasible⟩

/-- With `k = 1` it rejects one isolated vertex, a well-formed instance. -/
example : WellFormed ((1, []) : KernelInstance) ∧
    kPathFreeDominatingSetDec 1 (bitEncode ((1, []) : KernelInstance)) = false :=
  ⟨by unfold Kernel.WellFormed; decide, by
    simp [kPathFreeDominatingSetDec, bitDecode_bitEncode, one_not_feasible]⟩

/-- With `k = 2` it rejects a loop: `{0}` is still 2-path-free and dominating, and only the
no-loop requirement rejects it. -/
example : KPathFreeDominatingSetFeasible 2 ((1, [(0, 0)]) : KernelInstance) ∧
    kPathFreeDominatingSetDec 2 (bitEncode ((1, [(0, 0)]) : KernelInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : KernelInstance) := by unfold Kernel.WellFormed; decide
  refine ⟨⟨{0}, fun y hy => absurd (by simp [Subsingleton.elim y 0]) hy,
    not_hasPathIn_of_card _ _ (by simp)⟩, by
    simp [kPathFreeDominatingSetDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : kPathFreeDominatingSetDec 2 [true] = false := by
  have h : bitDecode (α := KernelInstance) [true] = none := rfl
  simp [kPathFreeDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
