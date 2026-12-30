/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Free products of three cyclic groups of prime orders (Kourovka Notebook Problem 5.53)

Kourovka Notebook, Archive of Solved Problems, Problem 5.53 (J. Wiegold, after P. Scott): let p, q,
r be distinct prime numbers; prove that the free product G = C_p * C_q * C_r of cyclic groups of
orders p, q, r is not the normal closure of a single element.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.PresentedGroup
import MathlibExt.GroupTheory.ThreeRotation.Poles
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExt.GroupTheory.ThreeCyclicFreeProductWeightKourovka5Problem53Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.53 (J.
Wiegold, after P. Scott). UnsolvedMath record UM-00700334 (`KOU-5.53`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

`C_p * C_q * C_r` is the presented group `⟨a, b, c | a^p, b^q, c^r⟩`.
-/

/-- The free product `C_p * C_q * C_r = ⟨a, b, c | a^p, b^q, c^r⟩` of cyclic groups of orders `p`,
`q`, `r`. -/
abbrev threeCyclicFreeProduct (p q r : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ p, FreeGroup.of 1 ^ q, FreeGroup.of 2 ^ r} :
    Set (FreeGroup (Fin 3)))

/-- Kourovka 5.53 (J. Wiegold, after P. Scott): for distinct primes `p`, `q`, `r`, the free product
`C_p * C_q * C_r` is not the normal closure of a single element. -/
def threeCyclicFreeProductNotNormallyMonogenic : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → q ≠ r → p ≠ r →
    ∀ g : threeCyclicFreeProduct p q r, Subgroup.normalClosure {g} ≠ ⊤

open ThreeRotation QuaternionRotation

variable {p q r : ℕ} {w : FreeGroup (Fin 3)}

-- A representation satisfying the power relations and nontrivial on one generator
-- cannot kill a word whose image normally generates the presented group.
private lemma nontrivial_word
    (hw : Subgroup.normalClosure ({PresentedGroup.mk _ w} : Set (threeCyclicFreeProduct p q r)) = ⊤)
    {G : Type} [Group G] (f : FreeGroup (Fin 3) →* G)
    (hf : ∀ i, f (FreeGroup.of i) ^ ![p, q, r] i = 1)
    (i : Fin 3) (hi : f (FreeGroup.of i) ≠ 1) : f w ≠ 1 := by
  let F : threeCyclicFreeProduct p q r →* G := QuotientGroup.lift _ f (by
    apply Subgroup.normalClosure_le_normal
    rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    · exact hf 0
    · exact hf 1
    · exact hf 2)
  intro e
  have hk : Subgroup.normalClosure ({PresentedGroup.mk _ w} : Set (threeCyclicFreeProduct p q r)) ≤
      F.ker := Subgroup.normalClosure_le_normal
        (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr e))
  rw [hw] at hk
  exact hi (MonoidHom.mem_ker.mp (hk (Subgroup.mem_top (PresentedGroup.of i))))

-- Apply the obstruction first to the projection onto each individual cyclic factor.
private lemma weight_ne_zero
    (hw : Subgroup.normalClosure ({PresentedGroup.mk _ w} : Set (threeCyclicFreeProduct p q r)) = ⊤)
    (i : Fin 3) (hp : Nat.Prime (![p, q, r] i)) : (weight w i : ZMod (![p, q, r] i)) ≠ 0 := by
  let n := ![p, q, r] i
  have : Fact n.Prime := ⟨hp⟩
  let f : FreeGroup (Fin 3) →* Multiplicative (ZMod n) :=
    (Int.castAddHom (ZMod n)).toMultiplicative.comp
      (FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))
  have eval (j : Fin 3) : f (FreeGroup.of j) =
      Multiplicative.ofAdd (if j = i then (1 : ZMod n) else 0) := by
    unfold f
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (↑(if j = i then (1 : ℤ) else 0) : ZMod n) = _
    split <;> simp
  have h (j : Fin 3) : f (FreeGroup.of j) ^ ![p, q, r] j = 1 := by
    rw [eval, ← ofAdd_nsmul]
    by_cases hj : j = i
    · subst j
      change Multiplicative.ofAdd (n • (if i = i then (1 : ZMod n) else 0)) = 1
      simp [nsmul_eq_mul]
    · simp [hj]
  have hi : f (FreeGroup.of i) ≠ 1 := by rw [eval]; simp
  intro he
  apply nontrivial_word hw f h i hi
  change Multiplicative.ofAdd (weight w i : ZMod n) = 1
  exact (congrArg Multiplicative.ofAdd he).trans ofAdd_zero

/--
Resolved true: the Kourovka Archive records 5.53 as proved by Howie, A proof of the Scott-Wiegold
conjecture on free products of cyclic groups (J. Pure Appl. Algebra 173 (2002), 167-176). Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.53 (J. Wiegold, after P.
Scott); resolution: J. Howie, A proof of the Scott-Wiegold conjecture on free products of cyclic
groups, J. Pure Appl. Algebra 173 (2002), no. 2, 167-176, Kourovka Archive, Problem 5.53: This is
proved (Howie); the Scott-Wiegold conjecture of the title is the statement of Problem 5.53,
https://doi.org/10.1016/S0022-4049(02)00042-7.
-/
public theorem threeCyclicFreeProductNotNormallyMonogenic_holds :
    threeCyclicFreeProductNotNormallyMonogenic := by
  -- Only the first inequality is needed: it rules out equality in all three angle bounds.
  intro p q r hp hq hr hpq _ _ g hg
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨a, b, c, ha, hpa, hqb, hrc, x, z, hz⟩ :=
    exists_scalar hp hq hr hpq w (weight_ne_zero hg 0 hp) (weight_ne_zero hg 1 hq)
      (weight_ne_zero hg 2 hr)
  let f := unitaryHomSpecialOrthogonalGroup.comp
    (FreeGroup.lift ![spin x a, spin north b, spin z c])
  have hf (i : Fin 3) : f (FreeGroup.of i) ^ ![p, q, r] i = 1 := by
    unfold f
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ← map_pow, rotation_eq_one]
    fin_cases i <;> simp [spin_pow, vector_spin, hpa, hqb, hrc]
  have hi : f (FreeGroup.of 0) ≠ 1 := by
    unfold f
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Ne, rotation_eq_one]
    change vector (spin x a) ≠ 0
    rw [vector_spin]
    exact smul_ne_zero ha.ne' (ne_zero_of_mem_unit_sphere x)
  exact nontrivial_word hg f hf 0 hi ((rotation_eq_one _).mpr hz)

end MathlibExt.GroupTheory.ThreeCyclicFreeProductWeightKourovka5Problem53Wanted
