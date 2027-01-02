/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupExtension.FiniteClasses
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Changing the section of a group extension

The factor set of a section is written additively in the kernel and projected to second
cohomology for the action induced by conjugation.
-/

namespace GroupExtension.Section

open groupCohomology

universe u

/-- **Changing the section changes the factor set by a coboundary.** Let $A$ be the abelian kernel
of a group extension of $Q$, with $Q$ acting on $A$ by conjugation through lifts. For two
set-theoretic sections related by $s'(q)=i(b(q))s(q)$, their factor sets satisfy
$c_{s'}(q,r)-c_s(q,r)=q\cdot b(r)-b(qr)+b(q)$. In particular, their classes in $H^2(Q,A)$ agree.
Here $s(q)s(r)=i(c_s(q,r))s(qr)$; neither section need preserve the identity.

Source: [C. Löh, *Group Cohomology* (§1.5.2, proof of Theorem 1.5.10,
pp. 34–35)][loeh2019groupcohomology] (not read; unverified); [J. S. Milne, *Class Field Theory*
(II, §1, Example 1.18(b), p. 65)][milne2020cft] (not read; unverified). -/
public theorem cocycle_sub_eq_coboundary {k Q : Type u} [CommRing k] [Group Q] {A : Rep k Q}
    {E : Type*} [Group E] {S : GroupExtension (Multiplicative A) E Q}
    (hA : ∀ (e : E) (n : Multiplicative A), (S.conjAct e n).toAdd = A.ρ (S.rightHom e) n.toAdd)
    (s s' : S.Section) (b : Q → A)
    (hb : ∀ q, s' q = S.inl (.ofAdd (b q)) * s q) :
    let c (t : S.Section) : cocycles₂ A := ⟨fun p ↦ (t.cocycle p.1 p.2).toAdd, by
      apply (mem_cocycles₂_iff _).2
      intro q r j
      have hc := congrArg Multiplicative.toAdd (t.cocycle_mul_cocycle_conjAct q r j)
      rw [toAdd_mul, toAdd_mul, hA, t.rightHom_section] at hc
      exact (add_comm _ _).trans hc⟩
    (∀ q r, (s'.cocycle q r).toAdd - (s.cocycle q r).toAdd =
      A.ρ q (b r) - b (q * r) + b q) ∧ H2π A (c s') = H2π A (c s) := by
  have hdiff (q r : Q) : (s'.cocycle q r).toAdd - (s.cocycle q r).toAdd =
      A.ρ q (b r) - b (q * r) + b q := by
    have hprod := s'.mul_eq_inl_cocycle_mul q r
    rw [hb q, hb r, hb (q * r), inl_mul_mul_inl_mul_conjAct, ← mul_assoc (S.inl _),
      ← map_mul] at hprod
    have hcoord := congrArg Multiplicative.toAdd (S.inl_injective (mul_right_cancel hprod))
    simp only [toAdd_mul, hA, s.rightHom_section, toAdd_ofAdd] at hcoord
    linear_combination (norm := abel) -hcoord
  refine ⟨hdiff, (H2π_eq_iff _ _).2 ⟨b, ?_⟩⟩
  funext ⟨q, r⟩
  exact (hdiff q r).symm

end GroupExtension.Section
