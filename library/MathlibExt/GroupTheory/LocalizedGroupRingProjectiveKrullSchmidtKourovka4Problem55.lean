/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Non-unique decompositions of projective Z_(p)G-modules (Kourovka Notebook Problem 4.55)

Kourovka Notebook, Problem 4.55 (K. W. Roggenkamp), marked solved in the 21st issue: let `G` be a
finite group, and `ℤ_(p)` the localization at `p`. Can every projective `ℤ_(p)G`-module be uniquely,
up to permutations and isomorphisms, written as a direct sum of indecomposable projective
`ℤ_(p)G`-modules? It is known that the category of finitely generated projective `ℤ_(p)G`-modules is
not a Krull-Schmidt category (S. M. Woods, Canadian J. Math. 26 (1974), 121-129).
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import MathlibExt.GroupTheory.LocalSplit.Refinement
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import MathlibExt.GroupTheory.LocalSplit.Full
import MathlibExt.GroupTheory.LocalSplit.Plane

@[expose] public section

namespace MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 4.55 (K. W. Roggenkamp). UnsolvedMath
record UM-00700262 (`KOU-4.55`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`ℤ_(p)` is `Localization.AtPrime (Ideal.span {p})` and `ℤ_(p)G` its group ring (`MonoidAlgebra`).
Indecomposable means non-zero and not the direct sum of two non-zero submodules; a decomposition is
a family of indecomposable projective submodules whose internal direct sum is the module
(`DirectSum.IsInternal`), and uniqueness matches any two decompositions by a bijection of the index
sets with isomorphic corresponding summands. The claim is stated for finitely generated projective
modules, where the counterexample lives; its refutation implies the refutation of the claim for all
projective modules.
-/

/-- Kourovka 4.55 (K. W. Roggenkamp), for finitely generated modules: for every finite group `G`
and prime `p`, every finitely generated projective `ℤ_(p)G`-module is uniquely, up to permutations
and isomorphisms, a direct sum of indecomposable projective `ℤ_(p)G`-modules. Here `ℤ_(p)` is the
localization of `ℤ` at the prime ideal `(p)` and `ℤ_(p)G` its group ring. -/
def finitelyGeneratedProjectivesUniquelyDecomposable : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [(Ideal.span {(p : ℤ)}).IsPrime], p.Prime →
    ∀ (M : Type) [AddCommGroup M]
      [Module (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) M],
      Module.Projective (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) M →
      Module.Finite (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) M →
      HasUniqueProjectiveDecomposition
        (MonoidAlgebra (Localization.AtPrime (Ideal.span {(p : ℤ)})) G) M

end MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

end

/-!
The proof here uses `SL₂` rather than the particular modules in the historical description.
The alternating projection factors through four sign projections. Under unique decomposition,
each indecomposable summand of its image would split off one of the sign images. Such a common
summand acts by zero in weight two, contradicting the test on the coordinate axis.
-/

open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

namespace LocalSplit

noncomputable section

private abbrev imageOf (f : R) := (LinearMap.mulRight R f).range

private abbrev project (f : R) : R →ₗ[R] imageOf f := (LinearMap.mulRight R f).rangeRestrict

private lemma fixed {f : R} (hf : IsIdempotentElem f) (x : imageOf f) : (x : R) * f = x := by
  obtain ⟨_, r, rfl⟩ := x
  change r * f * f = r * f
  rw [mul_assoc, hf.eq]

private lemma split {f : R} (hf : IsIdempotentElem f) : Retracts R (imageOf f) R :=
  ⟨(imageOf f).subtype, project f, fun x => Subtype.ext (fixed hf x)⟩

private abbrev PairOfSigns := imageOf plus × imageOf minus

private lemma split_alt : Retracts R (imageOf alt) (PairOfSigns × PairOfSigns) := by
  obtain ⟨p, q, r, s, h⟩ := factor_alt
  let into (p : R) : imageOf alt →ₗ[R] PairOfSigns :=
    ((project plus).prod (project minus)).comp ((LinearMap.mulRight R p).domRestrict _)
  let out (q : R) : PairOfSigns →ₗ[R] imageOf alt :=
    (project alt).comp ((LinearMap.mulRight R q).comp
      ((imageOf plus).subtype.coprod (imageOf minus).subtype))
  refine ⟨(into p).prod (into r), (out q).coprod (out s), ?_⟩
  intro x
  apply Subtype.ext
  change (x.val * p * plus + x.val * p * minus) * q * alt +
    (x.val * r * plus + x.val * r * minus) * s * alt = x.val
  rw [← mul_add, ← mul_add, plus_add_minus, ← add_mul]
  have hx := congrArg (fun y : R => x.val * y) h
  simp only [mul_add, ← mul_assoc] at hx
  rw [hx, fixed alt_idem, fixed alt_idem]

variable {T : Type} [AddCommGroup T] [Module R T]

-- The projection on the free module is right multiplication by its value at one.
private lemma common_summand {f : R} (hf : f = plus ∨ f = minus) (ht : Retracts R T (imageOf f))
    (i : T →ₗ[R] imageOf alt) (q : imageOf alt →ₗ[R] T) (hi : Function.LeftInverse q i)
    (x : T) : act residue (i x).val * weight residue 3 = 0 := by
  obtain ⟨j, p, hj⟩ := ht
  have he : IsIdempotentElem f :=
    hf.elim (fun h => h.symm ▸ plus_idem) (fun h => h.symm ▸ minus_idem)
  let y := p (project f 1)
  let b := (j y).val
  have gen (a : R) : a • y = p (project f a) := by
    unfold y
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have recover (u : T) : (j u).val • y = u := by
    rw [gen, show project f (j u).val = j u from Subtype.ext (fixed he _), hj u]
  have hb : IsIdempotentElem b := by
    change (j y).val * (j y).val = (j y).val
    rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, recover]
  have hfb : f * b = b := by
    have hfy : f • y = y := by
      rw [gen, show project f f = project f 1 by
        apply Subtype.ext
        change f * f = 1 * f
        rw [he.eq, one_mul]]
    change f * (j y).val = (j y).val
    rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, hfy]
  have hfact : ∃ r u : R, b = r * alt * u := by
    refine ⟨(i y).val, (j (q (project alt 1))).val, ?_⟩
    have ha : (i y).val • project alt 1 = i y := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact Subtype.ext (fixed alt_idem _)
    rw [fixed alt_idem, ← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, ← map_smul, ha, hi y]
  have hsign : plus * b = b ∨ minus * b = b := by
    rcases hf with h | h
    · exact Or.inl ((congrArg (· * b) h.symm).trans hfb)
    · exact Or.inr ((congrArg (· * b) h.symm).trans hfb)
  have hz := corner_zero hb hsign hfact
  have hx : (i x).val = (j x).val * b * (i y).val := by
    have hxb : (j x).val * b = (j x).val := by
      change (j x).val * (j y).val = (j x).val
      rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, recover]
    rw [hxb, ← smul_eq_mul, ← Submodule.coe_smul, ← map_smul, recover]
  rw [hx, map_mul, map_mul, mul_assoc, (weight_comm residue 3 _).eq, ← mul_assoc,
    mul_assoc _ (act residue b), hz, mul_zero, zero_mul]

private lemma obstruction (all : ∀ (T : Type) [AddCommGroup T] [Module R T],
    Module.Projective R T → Module.Finite R T → HasUniqueProjectiveDecomposition R T) : False := by
  let : Module.Projective R (imageOf plus) := (split plus_idem).projective
  let : Module.Finite R (imageOf plus) := (split plus_idem).finite
  let : Module.Projective R (imageOf minus) := (split minus_idem).projective
  let : Module.Finite R (imageOf minus) := (split minus_idem).finite
  apply alt_ne_zero
  refine retract_induction (S := R) (X := imageOf plus) (Y := imageOf minus) (Z := imageOf alt)
    all split_alt (fun x => act residue x.val * weight residue 3 = 0) (by simp) ?_ ?_
    ⟨alt, 1, one_mul _⟩
  · intro x y hx hy
    rw [Submodule.coe_add, map_add, add_mul, hx, hy, add_zero]
  · intro U q hi h x
    let : AddCommGroup U := @Submodule.addCommGroup R (imageOf alt) _ _ _ U
    rcases h with h | h
    · exact common_summand (T := U) (f := plus) (Or.inl rfl) h U.subtype q hi x
    · exact common_summand (T := U) (f := minus) (Or.inr rfl) h U.subtype q hi x

end

end LocalSplit

namespace MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

/--
Resolved false: Jayadevan constructs finitely generated indecomposable projective
`ℤ_(11)PSL₂(𝔽₁₁)`-modules `A, B, C, D` with `A ⊕ D ≅ B ⊕ C`, `A ≇ B` and `A ≇ C`, so `A ⊕ D` has two
inequivalent decompositions into indecomposable projectives. The solution is AI-generated and was
confirmed by D. Rumynin; the 21st issue of the Kourovka Notebook marks 4.55 solved ("No, not
every"). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 4.55 (K. W. Roggenkamp);
resolution: A. Jayadevan, Nonunique indecomposable projective decompositions over the localized
group ring of PSL2(F11), preprint, Zenodo record 22750727 (2026), abstract: for `O = ℤ_(11)` and `G
= PSL₂(𝔽₁₁)`, nonzero finitely generated indecomposable projective `O[G]`-modules `A, B, C, D` of
`O`-rank `44` with `A ⊕ D ≅ B ⊕ C`, `A ≇ B`, `A ≇ C`, so a projective module of rank `88` has two
inequivalent decompositions into indecomposable projectives; an AI solution confirmed by D. Rumynin,
which the Kourovka Notebook (21st issue) accepts: No, not every,
https://zenodo.org/records/22750727.
-/
public theorem finitelyGeneratedProjectivesUniquelyDecomposable_refuted :
    ¬ finitelyGeneratedProjectivesUniquelyDecomposable := by
  intro h
  exact LocalSplit.obstruction (@h LocalSplit.G _ _ 11 LocalSplit.instPrimeEleven (by decide))

end MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted
