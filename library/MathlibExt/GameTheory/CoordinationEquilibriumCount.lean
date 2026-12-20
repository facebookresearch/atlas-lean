/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# Listing all equilibria of identity coordination

Each nonempty subset of the common action set determines one equilibrium, and distinct subsets
produce different profiles. This is an output bound for explicit enumeration, not a lower
bound for computing one equilibrium or for returning a compressed description.
-/

@[expose] public section

namespace MathlibExt.GameTheory.IdentityCoordination

open Convexity Finset LemkeHowsonWanted

variable {A : Type*} [DecidableEq A]

/-- **Identity coordination payoff.** Both players receive $1$ on a match and $0$ otherwise.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.2.4, p. 105, witness game for Theorem 4.2.4. -/
def payoff (i j : A) : ℝ := if i = j then 1 else 0

private lemma weight_uniform (s : Finset A) (hs : s.Nonempty) (i : A) :
    (StdSimplex.subBarycenter (K := ℝ) s hs).weights i =
      if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  change (∑ j ∈ s, Finsupp.single j (s.card : ℝ)⁻¹) i = _
  simp [Finsupp.single_apply, eq_comm]

omit [DecidableEq A] in
private lemma support_uniform (s : Finset A) (hs : s.Nonempty) :
    (StdSimplex.subBarycenter (K := ℝ) s hs).weights.support = s := by
  classical
  ext i
  have h := Nat.cast_ne_zero (R := ℝ) |>.mpr (card_ne_zero.mpr hs)
  simp [Finsupp.mem_support_iff, weight_uniform, h]

variable [Fintype A]

private lemma row_best (p : StdSimplex ℝ A) (i : A) :
    i ∈ bestResponses₁ payoff p ↔ ∀ j, p.weights j ≤ p.weights i := by
  simp [bestResponses₁, payoff, ite_mul]

private lemma col_best (p : StdSimplex ℝ A) (i : A) :
    i ∈ bestResponses₂ payoff p ↔ ∀ j, p.weights j ≤ p.weights i := by
  simp [bestResponses₂, payoff, mul_ite]

omit [DecidableEq A] [Fintype A] in
private lemma mem_support_of_max (p : StdSimplex ℝ A) (i : A)
    (hi : ∀ j, p.weights j ≤ p.weights i) :
    i ∈ p.weights.support := by
  obtain ⟨j, hj⟩ := p.support_weights_nonempty
  exact Finsupp.mem_support_iff.mpr ((p.nonneg j).lt_of_ne (Finsupp.mem_support_iff.mp hj).symm
    |>.trans_le (hi j)).ne'

/-- **Nondegeneracy of identity coordination.** Facing an opponent with $r$ supported actions,
either player has at most $r$ pure best responses.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.2.4, p. 105, nondegeneracy of the witness for Theorem 4.2.4, proved here. -/
theorem nondegenerate : IsNondegenerate (payoff (A := A)) payoff :=
  ⟨fun p => card_le_card fun i hi => mem_support_of_max p i ((col_best p i).mp hi),
   fun p => card_le_card fun i hi => mem_support_of_max p i ((row_best p i).mp hi)⟩

-- Proved here: equal maximal weights on the support are forced by normalization to be reciprocal
-- to the support cardinality.
omit [DecidableEq A] [Fintype A] in
private lemma eq_uniform_of_max (p : StdSimplex ℝ A) (s : Finset A) (he : p.weights.support = s)
    (hs : s.Nonempty) (hm : ∀ i ∈ s, ∀ j, p.weights j ≤ p.weights i) :
    p = StdSimplex.subBarycenter (K := ℝ) s hs := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a ∈ s := hs
  have hc (i) (hi : i ∈ s) : p.weights i = p.weights a := le_antisymm (hm a ha i) (hm i hi a)
  have ht : ∑ i ∈ s, p.weights i = 1 := he ▸ p.total
  rw [sum_congr rfl (fun i hi => hc i hi), sum_const, nsmul_eq_mul] at ht
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨a, ha⟩)
  apply StdSimplex.ext
  ext i
  erw [weight_uniform s ⟨a, ha⟩ i]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, hc i hi]
    exact mul_left_cancel₀ hn (ht.trans (mul_inv_cancel₀ hn).symm)
  · rw [ite_eq_right hi]
    exact Finsupp.notMem_support_iff.mp (he ▸ hi)

/-- **Complete equilibrium classification.** In the identity coordination game on a finite action
set, a mixed-strategy pair is a Nash equilibrium if and only if both players use the uniform
distribution on the same nonempty subset.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.2.4, Theorem 4.2.4, p. 105, classification of the witness equilibria. -/
theorem nash_iff_uniform (x y : StdSimplex ℝ A) : IsBimatrixNash payoff payoff x y ↔
    ∃ (s : Finset A) (hs : s.Nonempty), x = StdSimplex.subBarycenter (K := ℝ) s hs ∧
      y = StdSimplex.subBarycenter (K := ℝ) s hs := by
  rw [isBimatrixNash_iff]
  simp_rw [row_best, col_best, ← Finsupp.mem_support_iff]
  constructor
  · rintro ⟨hy, hx⟩
    have hxy : x.weights.support = y.weights.support := Subset.antisymm
      (fun i hi => mem_support_of_max y i (hy i hi)) (fun i hi => mem_support_of_max x i (hx i hi))
    have hs := x.support_weights_nonempty
    exact ⟨_, hs, eq_uniform_of_max x _ rfl hs (hxy ▸ hx), eq_uniform_of_max y _ hxy.symm hs hy⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    rw [support_uniform]
    have h (i) (hi : i ∈ s) (j) : (StdSimplex.subBarycenter (K := ℝ) s hs).weights j ≤
        (StdSimplex.subBarycenter (K := ℝ) s hs).weights i := by
      simp only [weight_uniform, ite_eq_left hi]
      split
      · exact le_rfl
      · positivity
    exact ⟨h, h⟩

private noncomputable def supportEquiv :
    {p : StdSimplex ℝ A × StdSimplex ℝ A // IsBimatrixNash payoff payoff p.1 p.2} ≃
      {s : Finset A // s.Nonempty} where
  toFun p := ⟨p.val.1.weights.support, p.val.1.support_weights_nonempty⟩
  invFun s := ⟨(StdSimplex.subBarycenter (K := ℝ) s.val s.property,
      StdSimplex.subBarycenter (K := ℝ) s.val s.property),
    (nash_iff_uniform ..).mpr ⟨s.val, s.property, rfl, rfl⟩⟩
  right_inv s := Subtype.ext (support_uniform s.val s.property)
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨s, hs, rfl, rfl⟩ := (nash_iff_uniform x y).mp h
    exact Subtype.ext (Prod.ext (by simp [support_uniform]) (by simp [support_uniform]))

/-- **Exact number of equilibria.** With a common action set of size $k$, identity coordination
has $2^k-1$ distinct mixed Nash profiles.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.2.4, Theorem 4.2.4, p. 105, exact size of the example. -/
theorem ncard_nash :
    {p : StdSimplex ℝ A × StdSimplex ℝ A | IsBimatrixNash payoff payoff p.1 p.2}.ncard =
      2 ^ Fintype.card A - 1 := by
  classical
  rw [Set.ncard_ofPred, Nat.card_congr (supportEquiv (A := A))]
  simp_rw [nonempty_iff_ne_empty]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = (∅ : Finset A))]
  simp

/-- **Output lower bound for equilibrium enumeration.** Any list covering all Nash profiles
of the $k$-action identity coordination game has length at least $2^k-1$, even if repetitions
or extra entries are allowed. This bound concerns the length of the explicit output list.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §4.2.4, Theorem 4.2.4, p. 105, the output-counting lower bound. -/
theorem length_ge_of_lists_all_nash (out : List (StdSimplex ℝ A × StdSimplex ℝ A))
    (covers : ∀ p, IsBimatrixNash payoff payoff p.1 p.2 → p ∈ out) :
    2 ^ Fintype.card A - 1 ≤ out.length := by
  classical
  rw [← ncard_nash (A := A)]
  calc
    _ ≤ (↑out.toFinset : Set _).ncard := Set.ncard_le_ncard (fun p hp => List.mem_toFinset.mpr
      (covers p hp)) (Finset.finite_toSet _)
    _ ≤ out.length := by rw [Set.ncard_coe_finset]; exact out.toFinset_card_le

end MathlibExt.GameTheory.IdentityCoordination
