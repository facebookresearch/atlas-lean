/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.IncidenceAlgebra.Lattice
public import Mathlib.Order.Atoms
public import Mathlib.Order.LatticeIntervals

/-!
# The Möbius function and joins of atoms

Apply the crosscut theorem in the dual order to sum over subsets of the atoms. If their
join falls short of the top, the sum vanishes. In a distributive lattice, omitting an atom
leaves a join disjoint from that atom, so only the full set can contribute. Restricting the
Möbius recurrence to a closed interval gives the formula for arbitrary endpoints.
-/

@[expose] public section

open Finset IncidenceAlgebra OrderDual

namespace MathlibExt.Order.IncidenceAlgebra.Lattice

variable (𝕜 : Type*) [Ring 𝕜] {L : Type*}

section Bounded

variable [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L]

open Classical in
private lemma mu_bot_top_eq_sum_atom_subsets :
    mu 𝕜 (⊥ : L) ⊤ = ∑ S ∈ (univ.filter (IsAtom (α := L))).powerset,
      if S.sup id = ⊤ then (-1 : 𝕜) ^ S.card else 0 := by
  rw [← mu_toDual 𝕜 (⊤ : L) ⊥]
  let A := univ.filter (IsAtom (α := L))
  have hA (a : L) : a ∈ A ↔ IsAtom a := by simp [A]
  refine mu_bot_top_eq_sum_powerset (L := Lᵒᵈ) 𝕜 A ?_ ?_
  · exact fun h => ((hA ⊥).mp h).ne_bot rfl
  · intro s hs
    obtain ⟨a, ha, has⟩ := (eq_bot_or_exists_atom_le (ofDual s)).resolve_left hs
    exact ⟨toDual a, (hA a).mpr ha, has⟩

open Classical in
/-- Let $L$ be a finite lattice with bottom $\bot$ and top $\top$, and let $A$ be the set
of atoms, the elements covering $\bot$. If $\bigvee A \ne \top$, the Möbius function of $L$
with values in any ring satisfies $\mu(\bot,\top)=0$. The empty join is $\bot$, so the
hypothesis excludes the one-element lattice.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012, Chapter 3; G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*,
*Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368. -/
theorem mu_bot_top_eq_zero_of_not_join_atoms
    (h : (univ.filter (IsAtom (α := L))).sup id ≠ ⊤) : mu 𝕜 (⊥ : L) ⊤ = 0 := by
  rw [mu_bot_top_eq_sum_atom_subsets]
  refine sum_eq_zero fun S hS => ite_eq_right fun htop => h (top_le_iff.mp ?_)
  exact htop ▸ Finset.sup_mono (f := id) (mem_powerset.mp hS)

end Bounded

open Classical in
private lemma mu_Icc [PartialOrder L] [LocallyFiniteOrder L] [DecidableEq L]
    {x y : L} (a b : Set.Icc x y) : mu 𝕜 (a : L) (b : L) = mu 𝕜 a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases eq_or_ne a b with rfl | hab
    · simp
    rw [mu_eq_neg_sum_Ico_of_ne (mt Subtype.ext hab), mu_eq_neg_sum_Ico_of_ne hab,
      ← map_subtype_embedding_Ico (· ∈ Set.Icc x y) a b
        (fun _ _ _ h₁ h₂ ha hb => ⟨ha.1.trans h₁, h₂.trans hb.2⟩), sum_map]
    exact congrArg Neg.neg (sum_congr rfl fun c hc => ih c (mem_Ico.mp hc).2)

open Classical in
/-- Let $x \le y$ in a locally finite distributive lattice. Write $A$ for the set of elements
of $[x,y]$ that cover $x$, and put $k=|A|$. For the Möbius function with values in any ring,
$\mu(x,y)=(-1)^k$ if the join of $A$ in the interval is $y$, and $\mu(x,y)=0$ otherwise.
The empty join in the interval is $x$, giving $\mu(x,x)=1$.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012, Chapter 3; G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*,
*Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368. -/
theorem mu_of_finite_distributive_lattice [DistribLattice L] [LocallyFiniteOrder L]
    [DecidableEq L] {x y : L} (hxy : x ≤ y) :
    letI : Fact (x ≤ y) := ⟨hxy⟩
    let A := univ.filter (IsAtom (α := Set.Icc x y))
    mu 𝕜 x y = if A.sup id = ⊤ then (-1 : 𝕜) ^ A.card else 0 := by
  let : Fact (x ≤ y) := ⟨hxy⟩
  let : DistribLattice (Set.Icc x y) := { Set.Icc.lattice with
    le_sup_inf := fun _ _ _ => le_sup_inf }
  let A := univ.filter (IsAtom (α := Set.Icc x y))
  refine (mu_Icc 𝕜 (⊥ : Set.Icc x y) ⊤).trans ?_
  by_cases h : A.sup id = ⊤
  · rw [ite_eq_left h, mu_bot_top_eq_sum_atom_subsets,
      sum_eq_single_of_mem A (mem_powerset.mpr Subset.rfl), ite_eq_left h]
    intro S hS hne
    have hSA : S ⊆ A := mem_powerset.mp hS
    obtain ⟨a, ha, has⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, hne⟩)
    have hatom := (mem_filter.mp ha).2
    have hd : Disjoint a (S.sup id) := Finset.disjoint_sup_right.mpr fun b hb =>
      hatom.disjoint_of_ne (mem_filter.mp (hSA hb)).2 (fun e => has (e ▸ hb))
    exact ite_eq_right fun htop => hatom.ne_bot (by simpa [htop] using hd)
  · rw [ite_eq_right h]
    exact mu_bot_top_eq_zero_of_not_join_atoms 𝕜 h

end MathlibExt.Order.IncidenceAlgebra.Lattice
