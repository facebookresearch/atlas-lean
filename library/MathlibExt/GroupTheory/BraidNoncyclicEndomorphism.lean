/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroupShared
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.GroupTheory.BraidEndomorphism.Congruence

/-!
# Noncyclic braid endomorphisms

Reduce to an iterate preserving the strand permutation. Binary linking matrices
control precomposition on characters of the pure subgroup, and finite congruence
quotients then detect injectivity.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.102 (V. Lin; V. Shpilrain); part (c) in
the Archive of Solved Problems. UnsolvedMath record UM-00701086 (`KOU-14.102`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup.Braid

/-- **Kourovka Problem 14.102(a): non-injective braid endomorphisms with non-cyclic image.** The
statement that for some $n > 4$ the braid group $B_n$ on $n$ strands has a non-injective
endomorphism whose image is not cyclic (in particular not trivial). Posed by V. Lin and
V. Shpilrain. -/
def braidNonInjectiveNoncyclicEndomorphism : Prop :=
  ∃ n : ℕ, 4 < n ∧ ∃ φ : BraidGroup n →* BraidGroup n, ¬ Function.Injective φ ∧
    ¬ IsCyclic φ.range

section

variable {n : ℕ}
local notation "B" => CoxeterMatrix.ArtinGroup (CoxeterMatrix.A n)
local notation "σ" => CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A n)
local notation "P" => (MonoidHom.ker (strand n))

private theorem faithful (hn : 4 ≤ n) (ψ : B →* B) (hψ : ∀ x, strand n (ψ x) = strand n x) :
    Function.Injective ψ := by
  have : Group.FG B := Group.fg_iff.mpr
    ⟨Set.range σ, PresentedGroup.closure_range_of _, Set.finite_range _⟩
  let u : P →* P := (ψ.comp (P).subtype).codRestrict P fun x => (hψ x).trans x.property
  have hchar : ∀ (Q : Type) [Group Q], Nat.card Q = 2 →
      ∀ f : P →* Q, (∀ x, f (u x) = 1) → ∀ x, f x = 1 := by
    cases n with
    | zero => omega
    | succ n => exact characters (by omega) ψ hψ u (fun _ => rfl)
  apply (MonoidHom.ker_eq_bot_iff ψ).mp
  apply bot_unique
  intro p hp
  change ψ p = 1 at hp
  change p = 1
  by_contra h
  obtain ⟨F, _, _, f, hF, hfp⟩ := separate (by omega) p h
  let x : P := ⟨p, (hψ p).symm.trans (by rw [hp, map_one])⟩
  have hx : u x = 1 := Subtype.ext hp
  have e := detect u hchar hF (f.comp (P).subtype).rangeRestrict x hx
  exact hfp (congrArg Subtype.val e)

end

/--
**Non-injective endomorphisms of braid groups on five or more strands have cyclic image.** The
answer to Kourovka Problem 14.102(a) is negative: there is no $n > 4$ for which the braid group
$B_n$ on $n$ strands has a non-injective endomorphism whose image is not cyclic. Equivalently, for
every $n \ge 5$, every non-injective endomorphism of $B_n$ has cyclic image.

This was proved by Castel for $n \ge 6$ and by Chen, Kordek and Margalit for $n = 5$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.102 (V. Lin; V. Shpilrain). Part (c)
is in the Archive of Solved Problems, citing P. Linnell and T. Schick, J. Amer.
Math. Soc. 20 (2007), no. 4, 1003-1051 (every braid group is residually torsion-free
nilpotent-by-finite), with a comment of 2001 citing S. P. Humphries, Int. J. Algebra Comput. 11
(2001), no. 3, 363-373 (n < 7). Parts (a) and (b) are solved in the main list: (a) F. Castel,
Geometric representations of the braid groups, Astérisque 378 (2016) (n ≥ 6), and L. Chen,
K. Kordek and D. Margalit, Homomorphisms between braid groups, arXiv:1910.00712 (n = 5); (b)
S. Orevkov, Ann. Fac. Sci. Toulouse Math. 33 (2024), no. 1, 105-121, extending K. Kordek and
D. Margalit, Bull. London Math. Soc. 54 (2022), 95-111 (n ≥ 7).
-/
public theorem braidNonInjectiveNoncyclicEndomorphism_refuted :
    ¬ braidNonInjectiveNoncyclicEndomorphism := by
  rintro ⟨_ | n, hn, φ, hφ, hcyc⟩
  · omega
  have h : 4 ≤ n := by omega
  rcases permutation_cases h φ with he | ⟨ψ, hψ, hinj⟩
  · exact hcyc (cyclic h φ he)
  · exact hφ (hinj (faithful h ψ hψ))

end MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted
