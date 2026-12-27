/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Role hierarchies and the sub-role relation of SHN

In the description logic SHN, a signature fixes a type $N_C$ of concept names, a type $\mathbf{R}$
of role names and a subset $\mathbf{R}_+ \subseteq \mathbf{R}$ of transitive role names. Because
SHN has no inverse roles, the roles are simply the role names, and a role name is transitive
exactly when it belongs to $\mathbf{R}_+$. A role inclusion axiom has the form $R \sqsubseteq S$
for role names $R$ and $S$, and a role hierarchy $\mathcal{R}$ is a finite set of role inclusion
axioms. The sub-role relation $\sqsubseteq^*$ of $\mathcal{R}$ is the reflexive-transitive closure
on $\mathbf{R}$ of the relation holding between $R$ and $S$ when $R \sqsubseteq S$ lies in
$\mathcal{R}$; $R$ is a sub-role of $S$, and $S$ is a super-role of $R$, when $R \sqsubseteq^* S$.

## Main definitions

* `Cslib.Logic.Modal.SHN.Signature`: a signature $(N_C, \mathbf{R}, \mathbf{R}_+)$ of concept
  names, role names and transitive role names.
* `Cslib.Logic.Modal.SHN.Signature.IsTransitive`: membership of a role name in $\mathbf{R}_+$.
* `Cslib.Logic.Modal.SHN.RoleInclusion`: a role inclusion axiom $R \sqsubseteq S$ between role
  names.
* `Cslib.Logic.Modal.SHN.RoleHierarchy`: a finite set of role inclusion axioms.
* `Cslib.Logic.Modal.SHN.RoleHierarchy.SubRole`: the sub-role relation $\sqsubseteq^*$ of a role
  hierarchy, defined via `Relation.ReflTransGen`.
* `Cslib.Logic.Modal.SHN.RoleHierarchy.SuperRole`: the converse relation, expressing that $S$ is a
  super-role of $R$.

## Main results

* `Cslib.Logic.Modal.SHN.RoleHierarchy.subRole_iff_eq_or_exists_chain`: $R \sqsubseteq^* S$ holds
  if and only if $R = S$ or there is a finite chain $R = R_0, R_1, \dots, R_k = S$ with $k \ge 1$
  and $R_{i-1} \sqsubseteq R_i$ in $\mathcal{R}$ for every $i$.

## References

* [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive Description
  Logics* (arXiv:cs/0005013v1: Definition 2.1, p. 3; Figure 1, p. 4; Section 5, p. 17; Figure 5,
  p. 18)][horrocks2000practicalarxiv]
* [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive Description
  Logics*, Logic Journal of the IGPL 8(3) (2000), 239-263
  (not read; unverified)][horrocks2000practical]
-/

@[expose] public section

namespace Cslib.Logic.Modal.SHN

universe u v

/-- **Signature of SHN.** Fixes a type `ConceptName` ($N_C$) of concept names, a type `Role`
($\mathbf{R}$) of role names, and a subset `transitiveRoles` ($\mathbf{R}_+ \subseteq \mathbf{R}$)
of transitive role names. No finiteness, nonemptiness or decidable-equality assumption is imposed
on `ConceptName` or `Role`. Because SHN has no inverse roles, the roles are the role names.

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) fixes $N_C$, $\mathbf{R}$
and $\mathbf{R}_+ \subseteq \mathbf{R}$ and then extends $\mathbf{R}$ by inverse roles $R^-$; this
structure keeps the role names alone for the inverse-free logic SHN of Section 5 (pp. 17-18).

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Figure 1, p. 4; Section 5,
pp. 17-18)][horrocks2000practicalarxiv]. -/
structure Signature where
  /-- The set $N_C$ of concept names. -/
  ConceptName : Type u
  /-- The set $\mathbf{R}$ of role names, which in SHN are all the roles. -/
  Role : Type v
  /-- The subset $\mathbf{R}_+ \subseteq \mathbf{R}$ of transitive role names. -/
  transitiveRoles : Set Role

/-- **Transitive role names of SHN.** Given an SHN signature `sig`, a role name `r : sig.Role` is
*transitive* (`sig.IsTransitive r`) when $r \in \mathbf{R}_+$ (`r ∈ sig.transitiveRoles`).

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) defines a possibly
inverse role $R$ to be transitive when $R \in \mathbf{R}_+$ or $\mathsf{Inv}(R) \in \mathbf{R}_+$.
Because SHN has no inverse roles, transitivity of a role name reduces to membership in
$\mathbf{R}_+$.

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Section 5,
p. 17)][horrocks2000practicalarxiv]. -/
def Signature.IsTransitive (sig : Signature.{u, v}) (r : sig.Role) : Prop :=
  r ∈ sig.transitiveRoles

/-- **Role inclusion axiom of SHN.** A role inclusion axiom `R ⊑ S` between two role names
`lhs rhs : Role`. Self-inclusions (`lhs = rhs`) are permitted.

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) allows either side of a
role inclusion axiom $R \sqsubseteq S$ to be an inverse role. In the inverse-free logic SHN of
Section 5 (pp. 17-18), both sides are role names.

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Section 5,
pp. 17-18)][horrocks2000practicalarxiv]. -/
@[ext]
structure RoleInclusion (Role : Type v) where
  /-- The role name on the left of the inclusion $R \sqsubseteq S$. -/
  lhs : Role
  /-- The role name on the right of the inclusion $R \sqsubseteq S$. -/
  rhs : Role

-- Decidable equality on role inclusion axioms when role names have decidable equality.
instance instDecidableEqRoleInclusion {Role : Type v} [DecidableEq Role] :
    DecidableEq (RoleInclusion Role) :=
  fun a b =>
    match decEq a.lhs b.lhs, decEq a.rhs b.rhs with
    | isTrue h₁, isTrue h₂ => isTrue (RoleInclusion.ext h₁ h₂)
    | isFalse h₁, _ => isFalse (fun h => h₁ (congrArg RoleInclusion.lhs h))
    | _, isFalse h₂ => isFalse (fun h => h₂ (congrArg RoleInclusion.rhs h))

/-- **Role hierarchy of SHN.** A role hierarchy $\mathcal{R}$ over a type `Role` of role names is a
finite set (`Finset`) of role inclusion axioms `RoleInclusion Role`. The empty hierarchy,
self-inclusions and cyclic sets of axioms are all allowed, and no decidable-equality assumption is
required on `Role`.

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) defines a role hierarchy
as a finite set of role inclusion axioms over possibly inverse roles; here the axioms relate role
names alone, for the inverse-free logic SHN of Section 5 (pp. 17-18).

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Section 5,
pp. 17-18)][horrocks2000practicalarxiv]. -/
abbrev RoleHierarchy (Role : Type v) := Finset (RoleInclusion Role)

namespace RoleHierarchy

variable {Role : Type v}

/-- **Sub-role relation of an SHN role hierarchy.** Given a role hierarchy $\mathcal{R}$ over
`Role`, `ℛ.SubRole r s` ($r \sqsubseteq^* s$) is the reflexive-transitive closure on all of `Role`
of the direct inclusion relation `⟨a, b⟩ ∈ ℛ`. In particular, `ℛ.SubRole r r` holds for every role
name `r`, even when `ℛ` is empty or `r` appears in no axiom of `ℛ`, and a cyclic hierarchy
containing both $r \sqsubseteq s$ and $s \sqsubseteq r$ for distinct role names $r \neq s$ makes
each a sub-role of the other (so the relation is a preorder, not necessarily antisymmetric). When
`ℛ.SubRole r s` holds, `r` is a *sub-role* of `s`.

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) defines $\sqsubseteq^*$
on possibly inverse $\mathcal{SI}$-roles as the reflexive-transitive closure of
$\mathcal{R} \cup \{\mathsf{Inv}(R) \sqsubseteq \mathsf{Inv}(S) \mid R \sqsubseteq S \in
\mathcal{R}\}$. In SHN there are no inverse roles, so the closure is taken over $\mathcal{R}$
alone on `Role`.

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Section 5, p. 17; Figure 5,
p. 18)][horrocks2000practicalarxiv]. -/
def SubRole (ℛ : RoleHierarchy Role) (r s : Role) : Prop :=
  Relation.ReflTransGen (fun a b => ⟨a, b⟩ ∈ ℛ) r s

/-- **Super-role relation of an SHN role hierarchy.** Given a role hierarchy $\mathcal{R}$ over
`Role`, `ℛ.SuperRole s r` holds when `s` is a *super-role* of `r` with respect to $\mathcal{R}$,
that is, when `r` is a sub-role of `s` (`ℛ.SubRole r s`, written $r \sqsubseteq^* s$).

Definition 2.1 of Horrocks, Sattler and Tobies (arXiv:cs/0005013v1, p. 3) defines the sub-role
relation $\sqsubseteq^*$ on possibly inverse roles; Section 5 (p. 17; Figure 5, p. 18) uses
transitive super-roles in the inverse-free logic SHN. Here the relation is restricted to role names
alone.

Source: [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive
Description Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3; Section 5, p. 17; Figure 5,
p. 18)][horrocks2000practicalarxiv]. -/
def SuperRole (ℛ : RoleHierarchy Role) (s r : Role) : Prop :=
  ℛ.SubRole r s

-- Every role name is a sub-role of itself.
theorem SubRole.refl (ℛ : RoleHierarchy Role) (r : Role) : ℛ.SubRole r r :=
  Relation.ReflTransGen.refl

-- Every role inclusion axiom in `ℛ` gives a sub-role relation.
theorem SubRole.single {ℛ : RoleHierarchy Role} {r s : Role} (h : ⟨r, s⟩ ∈ ℛ) :
    ℛ.SubRole r s :=
  Relation.ReflTransGen.single h

-- The sub-role relation is transitive.
theorem SubRole.trans {ℛ : RoleHierarchy Role} {r s t : Role}
    (h₁ : ℛ.SubRole r s) (h₂ : ℛ.SubRole s t) : ℛ.SubRole r t :=
  Relation.ReflTransGen.trans h₁ h₂

-- Adding axioms to a role hierarchy preserves the sub-role relation.
theorem SubRole.mono {ℛ₁ ℛ₂ : RoleHierarchy Role} (h : ℛ₁ ⊆ ℛ₂) {r s : Role}
    (hrs : ℛ₁.SubRole r s) : ℛ₂.SubRole r s :=
  Relation.ReflTransGen.mono (fun _ _ hab => h hab) r s hrs

-- In the empty role hierarchy, the sub-role relation is equality.
theorem subRole_empty_iff (r s : Role) : (∅ : RoleHierarchy Role).SubRole r s ↔ r = s :=
  (Relation.reflTransGen_iff_eq (fun _ => Finset.notMem_empty _)).trans eq_comm

-- `s` is a super-role of `r` iff `r` is a sub-role of `s`.
theorem superRole_iff_subRole (ℛ : RoleHierarchy Role) (s r : Role) :
    ℛ.SuperRole s r ↔ ℛ.SubRole r s :=
  Iff.rfl

/-- **Finite-chain characterization of the sub-role relation.** For any role hierarchy
$\mathcal{R}$ over `Role` and any role names $R, S : \mathrm{Role}$, `ℛ.SubRole R S`
($R \sqsubseteq^* S$) holds if and only if either $R = S$ or there exist $k \ge 1$ and a sequence
$R = R_0, R_1, \dots, R_k = S$ of role names such that $R_{i-1} \sqsubseteq R_i$ belongs to
$\mathcal{R}$ for every step $i$ (`⟨chain i.castSucc, chain i.succ⟩ ∈ ℛ` for all `i : Fin k`).

Source: derived here from the reflexive-transitive closure definition of `RoleHierarchy.SubRole`
for [I. Horrocks, U. Sattler and S. Tobies, *Practical Reasoning for Very Expressive Description
Logics* (arXiv:cs/0005013v1, Definition 2.1, p. 3)][horrocks2000practicalarxiv]. -/
theorem subRole_iff_eq_or_exists_chain (ℛ : RoleHierarchy Role) (r s : Role) :
    ℛ.SubRole r s ↔
      r = s ∨ ∃ k : ℕ, 1 ≤ k ∧ ∃ chain : Fin (k + 1) → Role,
        chain 0 = r ∧ chain (Fin.last k) = s ∧
        ∀ i : Fin k, ⟨chain i.castSucc, chain i.succ⟩ ∈ ℛ := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      refine Or.inr ?_
      rcases ih with rfl | ⟨k, _, chain, h0, hlast, hsteps⟩
      · refine ⟨1, le_rfl, fun i => if i.val = 0 then r else c, rfl, rfl, fun i => ?_⟩
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        simpa [hi] using hbc
      · let chain' : Fin (k + 2) → Role :=
          fun j => if hj : j.val < k + 1 then chain ⟨j.val, hj⟩ else c
        refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), chain', ?_, ?_, ?_⟩
        · simpa [chain'] using h0
        · simp [chain', Fin.last]
        · intro i
          by_cases hi : i.val < k
          · have hstep := hsteps ⟨i.val, hi⟩
            simpa [chain', hi, Nat.lt_trans hi (Nat.lt_succ_self k)] using hstep
          · have hieq : i.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi)
            have hlast' : chain ⟨i.val, i.isLt⟩ = b := by
              have hfin : (⟨i.val, i.isLt⟩ : Fin (k + 1)) = Fin.last k := by
                ext
                exact hieq
              rw [hfin]
              exact hlast
            simpa [chain', hi, i.isLt, hlast'] using hbc
  · rintro (rfl | ⟨k, _, chain, h0, hlast, hsteps⟩)
    · exact SubRole.refl ℛ r
    · have hreach : ∀ m : ℕ, (hm : m ≤ k) →
          ℛ.SubRole (chain 0) (chain ⟨m, Nat.lt_succ_of_le hm⟩) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact SubRole.refl ℛ (chain 0)
        | succ m ih =>
          intro hm
          have hm' : m ≤ k := Nat.le_of_succ_le hm
          have hmlt : m < k := Nat.lt_of_succ_le hm
          exact (ih hm').trans (SubRole.single (hsteps ⟨m, hmlt⟩))
      have hk := hreach k le_rfl
      rw [h0] at hk
      have hfin : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
      rwa [hfin, hlast] at hk

end RoleHierarchy

end Cslib.Logic.Modal.SHN
