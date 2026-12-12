/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.RBAC96LiberalStar
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice

/-! # Liberal RBAC₉₆ regressions on the four-element diamond lattice -/

namespace Cslib.Security.AccessControl.RBAC96

private abbrev Level := Bool × Bool

private def clearance (u : Bool) : Level := if u then (true, true) else (true, false)

private def sessionLabel (s : Bool) : Level := if s then (true, true) else (true, false)

-- One user has two actual sessions with different labels. The other has
-- no current session, but can still be eligible to log in.
private def policy : Construction1 Bool Level Bool Unit Level :=
  Construction1.ofLabels clearance id (fun _ => true) sessionLabel (by
    intro s
    cases s <;> decide)

-- A junior read role is authorized without being directly assigned. The
-- direct write assignment has the bottom label, not the clearance label.
example : ¬policy.model.userAssignment true (.read (true, false)) ∧
    policy.model.Authorized true (.read (true, false)) ∧
    policy.model.userAssignment true (.write (false, false)) ∧
    ¬policy.model.userAssignment true (.write (true, true)) := by
  simp only [policy.ua_exact, policy.authorized_read_iff]
  simp [policy, Construction1.ofLabels, clearance]
  decide

-- An object's read assignment is unique and never a direct write assignment.
example : policy.model.permissionAssignment ((true, true), .read) (.read (true, true)) ∧
    ¬policy.model.permissionAssignment ((true, true), .read) (.read (true, false)) ∧
    ¬policy.model.permissionAssignment ((true, true), .read) (.write (true, true)) := by
  simp [policy, Construction1.ofLabels, directRole]

-- The top object's write permission is inherited by a middle write role.
-- This is not a direct permission of that middle role.
example : policy.model.Inherited ((true, true), .write) (.write (true, false)) ∧
    ¬policy.model.permissionAssignment ((true, true), .write) (.write (true, false)) := by
  constructor
  · refine ⟨.write (true, true), (policy.pa_exact ..).2 rfl, (write_le_write ..).2 ?_⟩
    decide
  · simp [policy, Construction1.ofLabels, directRole]

-- Authorization of the top write role does not permit a user to log in
-- at top without the matching read role. An unused low login is allowed.
example : policy.model.Authorized false (.write (true, true)) ∧
    ¬policy.MayLoginAt false (true, true) ∧ policy.MayLoginAt false (false, false) := by
  refine ⟨policy.authorized_write .., ?_⟩
  simp only [policy.mayLoginAt_iff]
  decide

-- The middle session reads down, writes up, and cannot use the owner's
-- top read role without activating it. Write up is allowed, not strict.
example : policy.CanRead () false (false, false) ∧
    ¬policy.CanRead () false (true, true) ∧ policy.CanRead () true (true, true) ∧
    policy.CanWrite () false (true, true) ∧ ¬policy.CanWrite () false (false, false) := by
  simp only [policy.canRead_iff, policy.canWrite_iff]
  decide

-- Incomparability denies both accesses, whereas equality permits both.
example : ¬policy.CanRead () false (false, true) ∧
    ¬policy.CanWrite () false (false, true) ∧
    policy.CanRead () false (true, false) ∧ policy.CanWrite () false (true, false) := by
  simp only [policy.canRead_iff, policy.canWrite_iff]
  decide

-- Apply the enforcement theorem to actual sessions, not just prospective
-- login eligibility. The middle-session write pushes the classification up.
example : policy.sessionLabel false ≤ policy.clearance (policy.model.owner false) ∧
    policy.sessionLabel false ≤ policy.objectLabel (true, true) := by
  obtain ⟨hclear, _, hwrite⟩ := policy.enforces_liberal_star ()
  refine ⟨hclear false, hwrite false (true, true) ((policy.canWrite_iff ..).2 ?_)⟩
  decide

example : SatisfiesLatticeAccessControl policy.sessionLabel policy.objectLabel policy.clearance
    policy.MayLoginAt (policy.CanRead ()) (policy.CanWrite ()) false :=
  satisfiesLatticeAccessControl policy ()

end Cslib.Security.AccessControl.RBAC96
