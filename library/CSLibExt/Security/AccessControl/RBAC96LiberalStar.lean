/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.RBAC1
public import CSLibExt.Security.AccessControl.LatticeBased
public import Mathlib.Order.BoundedOrder.Basic

/-! # RBAC₉₆ Construction 1 for the liberal star property

Lean's order points from junior to senior for roles and from lower to higher
for security labels. The two orders agree on read roles and are reversed on
write roles; no comparison crosses from one hierarchy to the other.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1–§4.2, pp. 92–94.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Security.AccessControl.RBAC96

/-- The disjoint read and write copies of the security classification order.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
inductive Role (Level : Type*) where
  | read (level : Level)
  | write (level : Level)

/-- The two distinct kinds of object permission in Construction 1.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 and §4.2. -/
inductive Operation where
  | read
  | write

/-- A permission is an object paired with exactly one of read or write.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
abbrev Permission (Object : Type*) := Object × Operation

variable {Level : Type*} [PartialOrder Level]

instance : PartialOrder (Role Level) where
  le r q := match r, q with
    | .read x, .read y => x ≤ y
    | .write x, .write y => y ≤ x
    | _, _ => False
  le_refl r := by cases r <;> exact le_rfl
  le_trans := by
    intro r q p hrq hqp
    cases r <;> cases q <;> cases p <;>
      first | exact le_trans hrq hqp | exact le_trans hqp hrq
            | exact False.elim hrq | exact False.elim hqp
  le_antisymm := by
    intro r q hrq hqr
    cases r <;> cases q
    · exact congrArg Role.read (le_antisymm hrq hqr)
    · exact False.elim hrq
    · exact False.elim hrq
    · exact congrArg Role.write (le_antisymm hqr hrq)

/-- Read-role comparison has the same orientation as label comparison.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
@[simp] theorem read_le_read (x y : Level) : Role.read x ≤ Role.read y ↔ x ≤ y := Iff.rfl

/-- Write-role comparison has the reverse orientation to label comparison.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
@[simp] theorem write_le_write (x y : Level) : Role.write x ≤ Role.write y ↔ y ≤ x := Iff.rfl

/-- No read role is junior to a write role.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
@[simp] theorem not_read_le_write (x y : Level) : ¬Role.read x ≤ Role.write y := id

/-- No write role is junior to a read role.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
@[simp] theorem not_write_le_read (x y : Level) : ¬Role.write x ≤ Role.read y := id

variable {User Object Session Snapshot : Type*}

/-- Each object permission is assigned directly to one role, with the
object's label and the permission's read or write tag.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 p. 93 and Construction 1. -/
def directRole (objectLabel : Object → Level) : Permission Object → Role Level
  | (o, .read) => .read (objectLabel o)
  | (o, .write) => .write (objectLabel o)

/-- The exact direct assignments and active-role constraints of
Construction 1. The RBAC₁ model requires its active roles to be authorized.
The configuration does not separately assume a session-clearance inequality.
Fixed session and object labels express tranquillity for this model.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §3 and §4.2, Construction 1. -/
structure Construction1 (User Object Session Snapshot Level : Type*)
    [PartialOrder Level] [OrderBot Level] where
  /-- The underlying system uses the junior-to-senior order on tagged roles.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
  model : RBAC1 User (Role Level) (Permission Object) Session Snapshot
  /-- The clearance of each user.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 p. 93. -/
  clearance : User → Level
  /-- The fixed classification of each object.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §3 and §4.1. -/
  objectLabel : Object → Level
  /-- The fixed label of each session, independent of the snapshot.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §3 and §4.2, Theorem 1. -/
  sessionLabel : Session → Level
  /-- Exactly the clearance read role and least-label write role are assigned.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
  ua_exact : ∀ u r, model.userAssignment u r ↔ r = .read (clearance u) ∨ r = .write ⊥
  /-- Exactly one matching direct assignment for each object permission.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 p. 93 and Construction 1. -/
  pa_exact : ∀ p r, model.permissionAssignment p r ↔ r = directRole objectLabel p
  /-- Exactly the matching read and write roles are active in a session.

  Source: Osborn, Sandhu and Munawer,
  <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Construction 1. -/
  active_exact : ∀ t s r, r ∈ model.activeRoles t s ↔
    r = .read (sessionLabel s) ∨ r = .write (sessionLabel s)

namespace Construction1

variable [OrderBot Level]
variable (c : Construction1 User Object Session Snapshot Level)

/-- Construct the RBAC₁ system for a family of requested sessions whose
labels are authorized by their owners' clearances. The proof argument is
used to build the underlying RBAC₁ model, not an additional hypothesis of
its enforcement theorem.

Derived here by letting clearance authorize the read role and the least
label authorize the matching write role in the reversed order.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 and §4.2, Construction 1. -/
def ofLabels (clearance : User → Level) (objectLabel : Object → Level)
    (owner : Session → User) (sessionLabel : Session → Level)
    (legal : ∀ s, sessionLabel s ≤ clearance (owner s)) :
    Construction1 User Object Session Snapshot Level where
  model := {
    userAssignment := fun u r => r = .read (clearance u) ∨ r = .write ⊥
    permissionAssignment := fun p r => r = directRole objectLabel p
    owner := owner
    activeRoles := fun _ s => {r | r = .read (sessionLabel s) ∨ r = .write (sessionLabel s)}
    activeRoles_authorized := by
      intro _ s r hr
      change r = .read (sessionLabel s) ∨ r = .write (sessionLabel s) at hr
      rcases hr with rfl | rfl
      · exact ⟨.read (clearance (owner s)), Or.inl rfl, (read_le_read ..).2 (legal s)⟩
      · exact ⟨.write ⊥, Or.inr rfl, (write_le_write ..).2 bot_le⟩ }
  clearance := clearance
  objectLabel := objectLabel
  sessionLabel := sessionLabel
  ua_exact := fun _ _ => Iff.rfl
  pa_exact := fun _ _ => Iff.rfl
  active_exact := fun _ _ _ => Iff.rfl

/-- A user can select a read role exactly at labels dominated by clearance.
The directly assigned write role cannot authorize any read role.

Derived here by eliminating the two direct user assignments.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 and Theorem 1(a). -/
theorem authorized_read_iff (u : User) (y : Level) :
    c.model.Authorized u (.read y) ↔ y ≤ c.clearance u := by
  constructor
  · rintro ⟨r, hr, hle⟩
    rcases (c.ua_exact u r).1 hr with rfl | rfl
    · exact (read_le_read ..).1 hle
    · exact (not_read_le_write _ _ hle).elim
  · intro h
    exact ⟨.read (c.clearance u), (c.ua_exact ..).2 (Or.inl rfl), (read_le_read ..).2 h⟩

/-- Every write role is authorized through the direct assignment of the
least-label write role. Authorization is not activation; a session must
activate a matching read and write pair.

Derived here from the reverse write order and the least label.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 p. 93 and Theorem 1(b). -/
theorem authorized_write (u : User) (y : Level) : c.model.Authorized u (.write y) :=
  ⟨.write ⊥, (c.ua_exact ..).2 (Or.inr rfl), (write_le_write ..).2 bot_le⟩

/-- A login at a label is eligible when both roles of the matching pair
are authorized, even if no active session currently has that label.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 pp. 92–93. -/
def MayLoginAt (u : User) (y : Level) : Prop :=
  c.model.Authorized u (.read y) ∧ c.model.Authorized u (.write y)

/-- Requiring the matching pair makes login eligibility exactly the usual
lattice clearance test, without adding a separate access guard.

Derived here using the read-role criterion and universal write authorization.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.1 pp. 92–93 and Theorem 1. -/
theorem mayLoginAt_iff (u : User) (y : Level) : c.MayLoginAt u y ↔ y ≤ c.clearance u := by
  constructor
  · exact fun h => (c.authorized_read_iff u y).1 h.1
  · exact fun h => ⟨(c.authorized_read_iff u y).2 h, c.authorized_write u y⟩

/-- An actual session is no higher than its owner's clearance. This follows
from authorization of its active read role, not from an assumed inequality
on the session label.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1(a). -/
theorem sessionLabel_le_clearance (t : Snapshot) (s : Session) :
    c.sessionLabel s ≤ c.clearance (c.model.owner s) :=
  (c.authorized_read_iff ..).1
    (c.model.activeRoles_authorized t s _ ((c.active_exact ..).2 (Or.inl rfl)))

/-- Read access is membership of the read permission in the inherited
permission set of the session at the snapshot.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1(a). -/
def CanRead (t : Snapshot) (s : Session) (o : Object) : Prop :=
  (o, Operation.read) ∈ c.model.permissions t s

/-- Write access is membership of the write permission in the inherited
permission set of the session at the snapshot.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1(b). -/
def CanWrite (t : Snapshot) (s : Session) (o : Object) : Prop :=
  (o, Operation.write) ∈ c.model.permissions t s

/-- A session may read exactly the objects at or below its session label.
This is the simple security property, with its converse for the exact
mandatory configuration with no extra discretionary restrictions.

Derived here by following inheritance from the unique direct read assignment.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1(a). -/
theorem canRead_iff (t : Snapshot) (s : Session) (o : Object) :
    c.CanRead t s o ↔ c.objectLabel o ≤ c.sessionLabel s := by
  rw [CanRead, RBAC1.mem_permissions_iff]
  constructor
  · rintro ⟨r, hr, j, hj, hle⟩
    have hj' : j = .read (c.objectLabel o) := (c.pa_exact _ j).1 hj
    subst j
    rcases (c.active_exact t s r).1 hr with rfl | rfl
    · exact (read_le_read ..).1 hle
    · exact (not_read_le_write _ _ hle).elim
  · intro h
    exact ⟨.read (c.sessionLabel s), (c.active_exact ..).2 (Or.inl rfl),
      .read (c.objectLabel o), (c.pa_exact ..).2 rfl, (read_le_read ..).2 h⟩

/-- A session may write exactly the objects at or above its session label.
The direction is the one in the final inequality of the paper's proof:
objects dominate the session, not the reverse.

Derived here by following inheritance in the reversed write hierarchy.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1(b), p. 94. -/
theorem canWrite_iff (t : Snapshot) (s : Session) (o : Object) :
    c.CanWrite t s o ↔ c.sessionLabel s ≤ c.objectLabel o := by
  rw [CanWrite, RBAC1.mem_permissions_iff]
  constructor
  · rintro ⟨r, hr, j, hj, hle⟩
    have hj' : j = .write (c.objectLabel o) := (c.pa_exact _ j).1 hj
    subst j
    rcases (c.active_exact t s r).1 hr with rfl | rfl
    · exact (not_write_le_read _ _ hle).elim
    · exact (write_le_write ..).1 hle
  · intro h
    exact ⟨.write (c.sessionLabel s), (c.active_exact ..).2 (Or.inr rfl),
      .write (c.objectLabel o), (c.pa_exact ..).2 rfl, (write_le_write ..).2 h⟩

/-- Construction 1 enforces session clearance, simple security, and the
liberal star property. Only a partial order with a least label is needed;
the finite-lattice case in the theorem is a specialization.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §4.2, Theorem 1. -/
theorem enforces_liberal_star (t : Snapshot) :
    (∀ s, c.sessionLabel s ≤ c.clearance (c.model.owner s)) ∧
    (∀ s o, c.CanRead t s o → c.objectLabel o ≤ c.sessionLabel s) ∧
    (∀ s o, c.CanWrite t s o → c.sessionLabel s ≤ c.objectLabel o) :=
  ⟨c.sessionLabel_le_clearance t,
    fun s o => (c.canRead_iff t s o).1, fun s o => (c.canWrite_iff t s o).1⟩

end Construction1

/-- The configuration realizes the repository's liberal lattice-access
policy, with sessions as subjects and the exact all-label login criterion.

Derived here by composing the authorization and permission theorems.

Source: Osborn, Sandhu and Munawer,
<https://www.profsandhu.com/journals/tissec/dac00(org).pdf>, §3 and §4.2, Theorem 1. -/
theorem satisfiesLatticeAccessControl {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    (c : Construction1 User Object Session Snapshot L) (t : Snapshot) :
    SatisfiesLatticeAccessControl c.sessionLabel c.objectLabel c.clearance
      c.MayLoginAt (c.CanRead t) (c.CanWrite t) false :=
  ⟨c.mayLoginAt_iff, (c.enforces_liberal_star t).2.1, (c.enforces_liberal_star t).2.2⟩

end Cslib.Security.AccessControl.RBAC96
