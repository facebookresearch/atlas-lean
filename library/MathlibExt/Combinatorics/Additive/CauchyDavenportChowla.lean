/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.ETransform

@[expose] public section

/-!
# Cauchy–Davenport–Chowla theorem

This file records the composite-modulus sumset bound obtained when every
nonzero element of the second summand is a unit.
-/

section

open scoped Pointwise

namespace MathlibExt.Combinatorics.Additive.CauchyDavenportChowlaWanted

/-- **Cauchy–Davenport–Chowla theorem.** Let $q$ be a positive integer and let $A$ and $B$ be
nonempty subsets of $\mathbb{Z}/q\mathbb{Z}$ such that $0 \in B$ and every nonzero element of $B$
is a unit of $\mathbb{Z}/q\mathbb{Z}$. Then $|A + B| \ge \min(q, |A| + |B| - 1)$, where
$A + B = \{a + b : a \in A, b \in B\}$.

Source: R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in
Mathematics 125, Cambridge University Press, 1997, Lemma 2.14; also stated as
Lemma 3.5 in H. Wang and S. Tian, arXiv:2608.12397v1. Mathlib's
`ZMod.cauchy_davenport` covers the prime-modulus special case.

Proves `Wanted` entry `cauchy_davenport_chowla`.
-/
theorem cauchy_davenport_chowla (q : ℕ) (A B : Finset (ZMod q)) :
    0 < q → A.Nonempty → B.Nonempty → (0 : ZMod q) ∈ B →
      (∀ b ∈ B, b ≠ (0 : ZMod q) → IsUnit b) →
        min q (A.card + B.card - 1) ≤ (A + B).card := by
  intro hq
  have : NeZero q := ⟨hq.ne'⟩
  revert A
  refine Finset.strongInductionOn B (fun B ih A hA hB h0B hunit => ?_)
  by_cases hB0 : ∃ b ∈ B, b ≠ (0 : ZMod q)
  · obtain ⟨u, huB, _hu0⟩ := hB0
    have hu : IsUnit u := hunit u huB _hu0
    by_cases hprog : ∃ e ∈ A, ∃ b ∈ B, e + b ∉ A
    · -- Dyson e-transform step: grow `A`, shrink `B`, keep the card sum.
      obtain ⟨e, heA, b, hbB, heb⟩ := hprog
      let T := Finset.addDysonETransform e (A, B)
      have hB'ss : T.2 ⊂ B := by
        refine ⟨Finset.inter_subset_left, fun h => heb ?_⟩
        exact Finset.mem_neg_vadd_finset_iff.mp (Finset.mem_of_mem_inter_right (h hbB))
      have h0B' : (0 : ZMod q) ∈ T.2 := by
        refine Finset.mem_inter.mpr ⟨h0B, Finset.mem_neg_vadd_finset_iff.mpr ?_⟩
        simpa using heA
      have hIH := ih _ hB'ss T.1 (hA.mono Finset.subset_union_left) ⟨0, h0B'⟩ h0B'
        (fun c hc => hunit c (hB'ss.1 hc))
      have hcardsum : T.1.card + T.2.card = A.card + B.card :=
        Finset.addDysonETransform.card e (A, B)
      rw [hcardsum] at hIH
      exact hIH.trans (Finset.card_le_card (Finset.addDysonETransform.subset e (A, B)))
    · -- Iterating translation by the unit `u` reaches every residue from `a`.
      have hstep : Set.MapsTo (· + u) (A : Set (ZMod q)) A := by
        intro a ha
        by_contra h
        exact hprog ⟨a, ha, u, huB, h⟩
      obtain ⟨a, ha⟩ := hA
      have hfull : A = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun x => ?_
        have hx := hstep.iterate ((x - a) * u⁻¹).val ha
        rwa [add_right_iterate_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc,
          ZMod.inv_mul_of_unit u hu, mul_one, add_sub_cancel] at hx
      calc min q (A.card + B.card - 1) ≤ q := min_le_left _ _
        _ = A.card := by rw [hfull, Finset.card_univ, ZMod.card]
        _ ≤ (A + B).card := Finset.card_le_card_add_right hB
  · -- `B = {0}`, so `A + B = A`.
    have hsingle : B = {0} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h0B, ?_⟩
      intro b hb
      by_contra hcon
      exact hB0 ⟨b, hb, hcon⟩
    rw [hsingle, Finset.card_add_singleton, Finset.card_singleton, Nat.add_sub_cancel]
    exact min_le_right _ _

end MathlibExt.Combinatorics.Additive.CauchyDavenportChowlaWanted
