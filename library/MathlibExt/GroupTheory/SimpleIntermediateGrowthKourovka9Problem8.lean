/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Simple
public import MathlibExt.GroupTheory.GroupGrowth
import MathlibExt.GroupTheory.SimpleIntermediateGrowth.SimpleQuotient

/-!
# A finitely generated simple group of intermediate growth

This module proves that some finitely generated simple group has intermediate growth: its growth
function is not bounded by a polynomial, and it is eventually smaller than every exponential
function. This is a positive answer to Problem 9.8 of the Kourovka Notebook.

The group is a quotient of the group `baseGroup` of permutations of a self-similar line of tiles,
which is studied in the modules of `MathlibExt.GroupTheory.SimpleIntermediateGrowth`.

## Main results

* `existsSimpleIntermediateGrowth_holds`: there is a finitely generated simple group of
  intermediate growth.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowthKourovka9Problem8Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 9.8 (R. I.
Grigorchuk) (not read; unverified).
UnsolvedMath record UM-00700543 (`KOU-9.8`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Growth is MathlibExt's `Group.Generators.growth` (size of the word ball of radius `n`) for a finite
generating family. Intermediate growth: not bounded by a polynomial (`¬ HasPolynomialGrowth`) and
subexponential (eventually at most `cⁿ` for every `c > 1`); both properties do not depend on the
finite generating family.
-/

/-- Kourovka 9.8 (R. I. Grigorchuk): there is a finitely generated simple group of intermediate
growth: for a finite generating family `P` the growth function `n ↦ |B(n)|` (MathlibExt
`Group.Generators.growth`) is not bounded by a polynomial and is subexponential (eventually below
`cⁿ` for every `c > 1`). -/
def existsSimpleIntermediateGrowth : Prop :=
  ∃ (G : Type) (_ : Group G) (ι : Type) (_ : Finite ι) (P : Group.Generators G ι),
    IsSimpleGroup G ∧ ¬ P.HasPolynomialGrowth ∧
      ∀ c : ℝ, 1 < c → ∀ᶠ n in Filter.atTop, (P.growth n : ℝ) ≤ c ^ n

open MathlibExt.GroupTheory.SimpleIntermediateGrowth

/--
**Finitely generated simple groups of intermediate growth exist.** There are a simple group $G$ and
a finite generating family $P$ of $G$ such that the growth function of $P$, which sends $n$ to the
number of elements of $G$ of word length at most $n$ with respect to $P$, is not bounded by a
polynomial in $n$ and, for every real $c > 1$, is at most $c^n$ for all sufficiently large $n$. This
answers Kourovka Problem 9.8 positively. The first examples of such groups are due to Nekrashevych.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in
Group Theory: The Kourovka Notebook, 21st issue (2026), Archive of Solved
Problems, Problem 9.8 (R. I. Grigorchuk) (not read; unverified);
resolution: V. Nekrashevych, Palindromic subshifts and
simple periodic groups of intermediate growth, Ann. of Math. 187 (2018), no. 3, 667-719, abstract:
finitely generated periodic groups built from minimal actions of the dihedral group on a Cantor set
are of intermediate growth when the Schreier graphs are linearly repetitive, giving the first
examples of simple groups of intermediate growth, https://doi.org/10.4007/annals.2018.187.3.2.
-/
public theorem existsSimpleIntermediateGrowth_holds : existsSimpleIntermediateGrowth := by
  classical
  obtain ⟨D, hD1, hD⟩ := exists_many_short_elements
  have hnt : Nontrivial baseGroup := by
    obtain ⟨F, hF, -⟩ := hD 0
    obtain ⟨x, -, y, -, hxy⟩ := Finset.one_lt_card.1 (show 1 < F.card by omega)
    exact ⟨x, y, hxy⟩
  obtain ⟨N, hN, hsimple⟩ := exists_isSimpleGroup_quotient (Finset.univ.image baseGen.val)
    (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact baseGen.closure_eq_top)
  let P := baseGen.map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  refine ⟨baseGroup ⧸ N, inferInstance, Conn × alternatingGroup (Fin 8), inferInstance, P, hsimple,
    ?_, ?_⟩
  · -- the growth is not polynomial
    rintro ⟨hfin, A, d, hAd⟩
    obtain ⟨⟨u, a⟩, ha⟩ : ∃ i, baseGen.val i ∉ N := by
      by_contra hcon
      push Not at hcon
      have h1 : N = ⊤ := by
        rw [eq_top_iff, ← baseGen.closure_eq_top, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩; exact hcon i
      have h2 := hsimple.toNontrivial
      rw [← not_subsingleton_iff_nontrivial] at h2
      exact h2 (by rw [h1]; exact QuotientGroup.subsingleton_quotient_top)
    obtain ⟨C, hC⟩ := Group.Generators.exists_wordLength_le_mul_of_monoidHom P baseGen
      ((QuotientGroup.mk' N).comp (conjBase u))
    obtain ⟨j, hj⟩ := exists_lt_two_pow_two_pow (A * (C + 1) ^ d) (D ^ d)
    obtain ⟨F, hF, hF'⟩ := hD j
    have := hfin (C * D ^ j)
    have h1 : F.card ≤ P.growth (C * D ^ j) := by
      rw [Group.Generators.growth, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (fun x : F =>
        (⟨(QuotientGroup.mk' N) (conjBase u x.1), (hC x.1).trans
          (Nat.mul_le_mul_left C (hF' x.1 x.2).1)⟩ :
            {g : baseGroup ⧸ N // P.wordLength g ≤ C * D ^ j})) fun x y hxy => ?_
      obtain ⟨k, hk⟩ := (hF' x.1 x.2).2
      obtain ⟨k', hk'⟩ := (hF' y.1 y.2).2
      exact Subtype.ext (mk_conjBase_injOn ha hk hk' (congrArg Subtype.val hxy))
    have h2 := (hF.trans h1).trans (hAd (C * D ^ j))
    have h3 : 1 ≤ D ^ j := Nat.one_le_pow _ _ (by omega)
    have h4 : A * (C * D ^ j + 1) ^ d ≤ A * (C + 1) ^ d * (D ^ d) ^ j := by
      calc A * (C * D ^ j + 1) ^ d ≤ A * ((C + 1) * D ^ j) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
        _ = A * (C + 1) ^ d * (D ^ d) ^ j := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j d, mul_assoc]
    omega
  · -- the growth is subexponential
    intro c hc
    filter_upwards [subexponential_baseGen hc] with n hn
    refine le_trans ?_ hn
    have := Group.Generators.finite_wordLength_le baseGen n
    have h1 : ∀ q : {q : baseGroup ⧸ N // P.wordLength q ≤ n},
        ∃ x : {x : baseGroup // baseGen.wordLength x ≤ n}, QuotientGroup.mk' N x.1 = q.1 := by
      rintro ⟨q, hq⟩
      obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff (g := q)).1 hq
      exact ⟨⟨baseGen.wordProd l, (baseGen.wordLength_wordProd_le l).trans hl⟩,
        (wordProd_map _ _ _ _).symm⟩
    choose f hf using h1
    exact_mod_cast Nat.card_le_card_of_injective f fun q q' h => Subtype.ext (by
      rw [← hf q, ← hf q', h])

end MathlibExt.GroupTheory.SimpleIntermediateGrowthKourovka9Problem8Wanted
