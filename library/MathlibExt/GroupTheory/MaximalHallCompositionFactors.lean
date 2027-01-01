/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import MathlibExt.GroupTheory.MaximalHall.BinaryLinear
import MathlibExt.GroupTheory.MaximalHall.RankTwo
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Occurrence of the three composition factors in Kourovka 17.92

Each witness is simple. We use the top subgroup and its trivial normal
subgroup, transporting the binary example along the isomorphism from
the group of linear automorphisms.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MaximalHallCompositionFactorsKourovka17Problem92Wanted

/-- **Hall subgroup (Kourovka 17.92).** A subgroup $H$ of a group $G$ is a Hall subgroup when its
order $|H|$ is coprime to its index $|G : H|$.

Here $|H|$ and $|G : H|$ are natural numbers, taken to be $0$ when infinite. -/
def IsHallSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Nat.Coprime (Nat.card H) H.index

/-- **Composition factor of a group (Kourovka 17.92).** For groups $G$ and $S$, $S$ is a
composition factor of $G$ when there are subgroups $H$ and $K$ of $G$ such that $H$ is subnormal in
$G$, $H \cap K$ is normal in $H$, and the quotient $H/(H \cap K)$ is a simple group isomorphic to
$S$. -/
def IsCompositionFactor (G S : Type*) [Group G] [Group S] : Prop :=
  ∃ (H K : Subgroup G) (_ : (K.subgroupOf H).Normal), H.IsSubnormal ∧
    IsSimpleGroup (H ⧸ K.subgroupOf H) ∧ Nonempty (H ⧸ K.subgroupOf H ≃* S)

/-- **Non-soluble groups with Hall maximal subgroups.** A group $G$ has this property when $G$ is
not soluble and every maximal subgroup of $G$ is a Hall subgroup. -/
def IsMaximalHallNonsoluble (G : Type*) [Group G] : Prop :=
  ¬ Group.IsSolvable G ∧ ∀ M : Subgroup G, IsCoatom M → IsHallSubgroup M

/-- **Kourovka 17.92, second half: the three factors occur.** The proposition that each of
$L_2(7)$, $L_2(11)$ and $L_5(2)$ is a composition factor of some finite non-soluble group all of
whose maximal subgroups are Hall subgroups. Here $L_n(q)$ is the projective special linear group
$\mathrm{PSL}_n(\mathbb{Z}/q\mathbb{Z})$, the quotient of $\mathrm{SL}_n(\mathbb{Z}/q\mathbb{Z})$
by its centre. -/
def maximalHallCompositionFactorsOccur : Prop :=
  (∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
      IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
      IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
      IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 2)))

private theorem occurs {G S : Type} [Group G] [Finite G] [IsSimpleGroup G] [Group S]
    (e : G ≃* S) (np : ¬ (Nat.card G).Prime)
    (hall : ∀ H : Subgroup G, IsCoatom H → Nat.Coprime (Nat.card H) H.index) :
    ∃ (A : Type) (_ : Group A) (_ : Finite A), IsMaximalHallNonsoluble A ∧
      IsCompositionFactor A S := by
  refine ⟨G, inferInstance, inferInstance, ⟨?_, hall⟩, ?_⟩
  · intro solv
    let : CommGroup G := { ‹Group G› with mul_comm := IsSimpleGroup.comm_iff_isSolvable.mpr solv }
    exact np (IsSimpleGroup.prime_card (α := G))
  · let H : Subgroup G := ⊤
    have norm : ((⊥ : Subgroup G).subgroupOf H).Normal := by
      rw [Subgroup.bot_subgroupOf]
      infer_instance
    let q : H ⧸ (⊥ : Subgroup G).subgroupOf H ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf H)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact ⟨H, ⊥, norm, Subgroup.IsSubnormal.top, q.isSimpleGroup_congr.mpr inferInstance,
      ⟨q.trans e⟩⟩

/--
**The three answer groups of Kourovka 17.92 occur.** Each of $L_2(7)$, $L_2(11)$ and $L_5(2)$ is a
composition factor of some finite non-soluble group all of whose maximal subgroups are Hall
subgroups, so the second half of the answer to Kourovka 17.92 holds. Here $L_n(q)$ is the
projective special linear group $\mathrm{PSL}_n(\mathbb{Z}/q\mathbb{Z})$, the quotient of
$\mathrm{SL}_n(\mathbb{Z}/q\mathbb{Z})$ by its centre.

Each of the three groups is itself non-soluble with all of its maximal subgroups Hall
(Levchuk-Likharev, Tyutyanov, as recalled by Maslova and Revin); with Maslova's theorem the three
groups are exactly the non-abelian composition factors.

Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.92 (V. S. Monakhov);
resolution: N. V. Maslova, Siberian Math. J. 53 (2012), 853-861; N. V. Maslova and D. O. Revin,
Finite groups whose maximal subgroups have the Hall property, Siberian Adv. Math. 23 (2013), no. 3,
Maslova-Revin, Introduction (by Levchuk-Likharev and Tyutyanov, L_2(7), L_2(11) and L_5(2) are
groups all of whose maximal subgroups are Hall; by Maslova (2012) every non-abelian composition
factor of such a group is one of them, so the three groups exhaust the non-abelian composition
factors); Kourovka Archive, Problem 17.92 (Answer: L_2(7), L_2(11), L_5(2)),
https://doi.org/10.3103/S105513441303005X.
-/
public theorem maximalHallCompositionFactorsOccur_holds : maximalHallCompositionFactorsOccur := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 7)
    (by rw [Nat.card_zmod]; decide)
  have := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 11)
    (by rw [Nat.card_zmod]; decide)
  obtain ⟨hc, ⟨e⟩⟩ := MaximalHall.binary_group
  obtain ⟨simple, hall⟩ := MaximalHall.binary_linear
  have := Nat.finite_of_card_ne_zero (ne_of_eq_of_ne hc (by decide))
  exact ⟨occurs (MulEquiv.refl _) (by rw [MaximalHall.seven_table.1]; norm_num)
      MaximalHall.seven_hall,
    occurs (MulEquiv.refl _) (by rw [MaximalHall.eleven_table.1]; norm_num)
      MaximalHall.eleven_hall,
    occurs e (by rw [hc]; norm_num) hall⟩

end MathlibExt.GroupTheory.MaximalHallCompositionFactorsKourovka17Problem92Wanted
