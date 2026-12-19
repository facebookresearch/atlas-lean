/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Security.AccessControl.HRU.SafetyUndecidable

/-!
Tests for the finite descriptions of safety questions: operations, commands and configurations
decode as their docstrings say (right and parameter indices read modulo their ranges, subjects
outside the object list and entries outside the subjects and objects discarded), and two small
instances, one unsafe through a leak in a command whose body cannot run to its end, one safe.
-/

open Cslib.Security.AccessControl.HRU

namespace Cslib.Security.AccessControl.HRU.SafetyUndecidableTests

/-! ### Decoding -/

/-- Tag `0` is `enter`: with two rights and three parameters, the right index `3` reads as `1`
and the parameter indices `4` and `5` as `1` and `2`. -/
example : OperationDescription.decode 1 2 (0, 3, 4, 5) = .enter 1 1 2 := rfl

/-- Tags `1` to `5` are delete, create subject, destroy subject, create object and destroy
object; unary operations use the first parameter index. -/
example : List.map (OperationDescription.decode 1 2)
      [(1, 0, 1, 2), (2, 0, 1, 2), (3, 0, 1, 2), (4, 0, 1, 2), (5, 0, 1, 2)] =
    [.delete 0 1 2, .createSubject 1, .destroySubject 1, .createObject 1, .destroyObject 1] :=
  rfl

/-- A command description starts with its arity minus one; its tests and operations read their
indices modulo the alphabet size and the arity. -/
example : CommandDescription.decode 1 (1, [(2, 3, 1)], [(0, 1, 1, 2)]) =
    { arity := 2, condition := [(0, 1, 1)], body := [.enter 1 1 0] } :=
  rfl

/-- Subjects `0` and `5`, objects `0` and `1`, and entries `(0, 1, 3)`, `(0, 7, 0)` and
`(1, 1, 0)`. -/
abbrev config : ConfigurationDescription := ([0, 5], [0, 1], [(0, 1, 3), (0, 7, 0), (1, 1, 0)])

/-- The subject `5`, which is not an object, is discarded. -/
example : (ConfigurationDescription.decode 1 config).subjects = {0} := by
  ext s
  simp only [ConfigurationDescription.decode, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_singleton_iff]
  omega

example : (ConfigurationDescription.decode 1 config).objects = {0, 1} := by
  ext o
  simp [ConfigurationDescription.decode]

/-- The entry `(0, 1, 3)` puts the right `1` into the cell `(0, 1)`. -/
example : (ConfigurationDescription.decode 1 config).matrix 0 1 = {1} := by
  ext r
  simp [ConfigurationDescription.decode]
  constructor <;> rintro rfl <;> rfl

/-- The entry `(0, 7, 0)` lies outside the objects, and the entry `(1, 1, 0)` outside the
subjects: both are discarded. -/
example : (ConfigurationDescription.decode 1 config).matrix 0 7 = ∅ ∧
    (ConfigurationDescription.decode 1 config).matrix 1 1 = ∅ := by
  constructor <;>
  · ext r
    simp [ConfigurationDescription.decode]

/-! ### Two instances -/

/-- One command of arity `1` over two rights: if the right `0` is in `(X, X)`, enter the right
`1` into `(X, X)`, then create the subject `X`. -/
abbrev leaky : CommandDescription := (0, [(0, 0, 0)], [(0, 1, 0, 0), (2, 0, 0, 0)])

/-- A single subject `0`, holding the right `0` over itself. -/
abbrev start : ConfigurationDescription := ([0], [0], [(0, 0, 0)])

/-- The single subject is unsafe for the right `1`, given by the index `3`: run with `X = 0`,
the command enters `1` into `(0, 0)`, although its body cannot run to its end, as `0` is already
an object. -/
theorem not_safe_leaky : ¬SafetyInput.Safe (1, [leaky], start, 3) := by
  unfold SafetyInput.Safe
  rw [not_not]
  apply ProtectionSystem.Leaks.unsafe
  have h0 : (0 : ℕ) ∈ (ConfigurationDescription.decode 1 start).subjects := by
    simp [ConfigurationDescription.decode]
  have h0' : (0 : ℕ) ∈ (ConfigurationDescription.decode 1 start).objects := by
    simp [ConfigurationDescription.decode]
  obtain ⟨Q₂, hQ₂⟩ := PrimOp.exists_yields_enter (ofNatSucc 1 3) _ h0 h0'
  refine ⟨CommandDescription.decode 1 leaky, by simp [SafetyInput.system], fun _ ↦ 0,
    List.forall_mem_cons.2 ⟨?_, List.forall_mem_nil _⟩, [], _, _, rfl, _, Q₂, .refl, hQ₂, 0, 0,
    ?_, ?_⟩
  · simp [ConfigurationDescription.decode]
  · rintro ⟨-, -, t, ht, -, -, h⟩
    simp only [List.mem_singleton] at ht
    subst ht
    exact absurd h (by decide)
  · obtain ⟨-, -, -, -, hcell, -⟩ := hQ₂
    rw [hcell]
    exact Set.mem_insert _ _

/-- The single subject is safe for the right `0`: the only operation that enters a right enters
the right `1`. -/
theorem safe_leaky : SafetyInput.Safe (1, [leaky], start, 0) := by
  rintro ⟨Q, -, α, hα, x, -, pre, op, post, hbody, Q₁, Q₂, -, hop, s, o, h₁, h₂⟩
  have he := hop.eq_enter_of_notMem_of_mem h₁ h₂
  simp only [SafetyInput.system, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hα
  subst hα
  have hmem : op ∈ (CommandDescription.decode 1 leaky).body := by
    rw [hbody]
    exact List.mem_append_right _ List.mem_cons_self
  simp [CommandDescription.decode, OperationDescription.decode] at hmem
  rcases List.mem_cons.1 hmem with rfl | hmem
  · simp only [PrimOp.map, PrimOp.enter.injEq] at he
    exact absurd he.1 (by decide)
  · obtain rfl := List.mem_singleton.1 hmem
    simp [PrimOp.map] at he

end Cslib.Security.AccessControl.HRU.SafetyUndecidableTests
