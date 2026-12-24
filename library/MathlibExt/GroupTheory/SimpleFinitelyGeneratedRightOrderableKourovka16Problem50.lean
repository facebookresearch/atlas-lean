/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finitely generated simple right-orderable groups (Kourovka Notebook Problem 16.50)

Kourovka Notebook, Archive of Solved Problems, Problem 16.50 (V. M. Kopytov, N. Ya. Medvedev): do
there exist simple finitely generated right-orderable groups? (Bergman: there are finitely generated
right-orderable groups equal to their derived subgroup.)
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.PiLex
import MathlibExt.GroupTheory.OrderedSwitch.Displacement

open OrderedSwitch

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleFinitelyGeneratedRightOrderableKourovka16Problem50Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.50 (V. M.
Kopytov, N. Ya. Medvedev). UnsolvedMath record UM-00701242 (`KOU-16.50`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Right-orderable as in Problem 16.48 (a linear order invariant under right multiplication); simple is
`IsSimpleGroup`, which excludes the trivial group.
-/

/-- **Right orders on a group (Kourovka Problem 16.50).** The right orders of a group $G$ are the
linear orders $\le$ on $G$, viewed as relations, that are invariant under right multiplication:
$a \le b$ implies $ac \le bc$ for all $a, b, c \in G$. -/
def rightOrders (G : Type*) [Group G] : Set (G → G → Prop) :=
  {r | IsLinearOrder G r ∧ ∀ a b c : G, r a b → r (a * c) (b * c)}

/-- **Kourovka Problem 16.50 (finitely generated simple right-orderable groups).** The statement
that there exists a finitely generated simple group $G$ admitting a right order, that is, a linear
order $\le$ on $G$ such that $a \le b$ implies $ac \le bc$ for all $a, b, c \in G$. The problem is
due to V. M. Kopytov and N. Ya. Medvedev. -/
def existsSimpleFGRightOrderable : Prop :=
  ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ Group.FG G ∧ (rightOrders G).Nonempty

/--
**Finitely generated simple right-orderable groups exist.** There is a finitely generated simple
group $G$ that admits a right order, that is, a linear order $\le$ on $G$ such that $a \le b$
implies $ac \le bc$ for all $a, b, c \in G$. This answers Kourovka Problem 16.50 positively.

Hyde and Lodha (Theorem 1.3) construct finitely generated simple groups of orientation-preserving
homeomorphisms of the real line, which are finitely generated simple left (or right) orderable
groups (Corollary 1.5 and the abstract). The Kourovka Archive answers 16.50 "Yes, such groups do
exist".

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 16.50 (V. M. Kopytov, N. Ya. Medvedev); resolution: J. Hyde and Y. Lodha, Finitely generated
infinite simple groups of homeomorphisms of the real line, Invent. Math. 218 (2019), 83-112,
arXiv:1807.06478, Theorem 1.3 (G_ρ is a finitely generated simple subgroup of Homeo+(ℝ)) and
Corollary 1.5 (finitely generated simple left orderable groups exist; by the abstract, equivalently
left or right orderable); Kourovka Archive, Problem 16.50 (Yes, such groups do exist),
https://arxiv.org/abs/1807.06478.
-/
public theorem existsSimpleFGRightOrderable_holds : existsSimpleFGRightOrderable := by
  refine ⟨switches, inferInstance, switches_simple, switches_fg, ?_⟩
  -- Compare inverse permutations at the first argument where they differ.
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let F : switches → Lex (ℕ → ℚ) := fun g ↦ toLex (fun n ↦ g.val.symm (e n))
  have inj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    apply inv_injective
    apply Equiv.Perm.ext
    intro x
    obtain ⟨n, rfl⟩ := he x
    exact congrFun (toLex.injective h) n
  let _ := LinearOrder.lift' F inj
  refine ⟨(· ≤ ·), inferInstance, fun a b c h ↦ ?_⟩
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_lt
  change F a < F b at hlt
  obtain ⟨n, hn, h⟩ := hlt
  have m : StrictMono c.val.symm := switches_inc (switches.inv_mem c.property)
  exact ⟨n, fun j hj ↦ congrArg c.val.symm (hn j hj), m h⟩

end MathlibExt.GroupTheory.SimpleFinitelyGeneratedRightOrderableKourovka16Problem50Wanted
