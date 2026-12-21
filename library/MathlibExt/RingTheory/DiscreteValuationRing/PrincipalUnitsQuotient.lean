/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.RingTheory.DiscreteValuationRing.MaximalIdealGradedPiece
public import MathlibExt.RingTheory.LocalRing.PrincipalUnits

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Quotients of the unit filtration

Let `R` be a local ring with maximal ideal `𝔪` and residue field `k`, and let
`U ^ i = IsLocalRing.principalUnits R i` be the units congruent to `1` modulo `𝔪 ^ i`.
This file identifies the quotients of this filtration:

* `IsLocalRing.unitsQuotientPrincipalUnitsOneEquiv`: reduction modulo `𝔪` induces
  `Rˣ ⧸ U ^ 1 ≃* kˣ`;
* `IsDiscreteValuationRing.principalUnitsQuotientEquiv`: for a discrete valuation ring `B` and
  `n ≥ 1`, the class of `u` going to the class of `u - 1` is an isomorphism of
  `U ^ n ⧸ U ^ (n + 1)` with the additive group `𝔪 ^ n ⧸ 𝔪 ^ (n + 1)`
  (`IsDiscreteValuationRing.MaximalIdealGradedPiece B n`), which involves no choice;
* `IsDiscreteValuationRing.unitFiltration_quotients`: both statements together with the
  identification of `𝔪 ^ n ⧸ 𝔪 ^ (n + 1)` with `k` through any uniformizer, following
  J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version
  (preface dated May 24, 2022), §1.3.1, p. 23, Proposition 1.63.

The level-one isomorphism is built as Mathlib's
`ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits` is, from the kernel of
reduction and `QuotientGroup.quotientKerEquivOfSurjective`.
-/

@[expose] public section

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- **Units modulo the principal units of level one.** Let $R$ be a local ring with maximal
ideal $\mathfrak{m}$ and residue field $k = R/\mathfrak{m}$, and let
$U^1 = 1 + \mathfrak{m} \subseteq R^\times$ be its principal units of level one. Reduction
modulo $\mathfrak{m}$ induces an isomorphism of groups $R^\times / U^1 \cong k^\times$. -/
noncomputable def unitsQuotientPrincipalUnitsOneEquiv :
    Rˣ ⧸ principalUnits R 1 ≃* (ResidueField R)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq principalUnits_one_eq_ker_map_residue).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      (surjective_units_map_of_local_ringHom _ residue_surjective inferInstance))

/-- **The isomorphism $R^\times / U^1 \cong k^\times$ on a class.** Let $R$ be a local ring with
maximal ideal $\mathfrak{m}$ and residue field $k$. The isomorphism $R^\times / U^1 \cong
k^\times$ induced by reduction modulo $\mathfrak{m}$ sends the class of a unit $u$ to the
reduction of $u$ modulo $\mathfrak{m}$. -/
@[simp]
theorem unitsQuotientPrincipalUnitsOneEquiv_mk (u : Rˣ) :
    unitsQuotientPrincipalUnitsOneEquiv R (u : Rˣ ⧸ principalUnits R 1) =
      Units.map (residue R : R →* ResidueField R) u :=
  rfl

end IsLocalRing

namespace IsDiscreteValuationRing

open IsLocalRing

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

/-- **Successive quotients of the principal units of a DVR.** Let $B$ be a discrete valuation
ring with maximal ideal $\mathfrak{m}$, and for $i \ge 1$ let
$U^i = 1 + \mathfrak{m}^i \subseteq B^\times$ be its principal units of level $i$. For $n \ge 1$,
the map $u \mapsto u - 1$ induces an isomorphism of $U^n / U^{n+1}$ with the additive group
$\mathfrak{m}^n / \mathfrak{m}^{n+1}$, sending the class of $u$ to the class of $u - 1$; it
involves no choice. -/
noncomputable def principalUnitsQuotientEquiv {n : ℕ} (hn : 1 ≤ n) :
    principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n) ≃*
      Multiplicative (MaximalIdealGradedPiece B n) :=
  let φ : principalUnits B n →* Multiplicative (MaximalIdealGradedPiece B n) :=
    MonoidHom.mk'
      (fun u => Multiplicative.ofAdd (Submodule.Quotient.mk ⟨((u : Bˣ) : B) - 1, u.2⟩))
      (fun u v => by
        rw [← ofAdd_add, ← Submodule.Quotient.mk_add]
        congr 1
        rw [Submodule.Quotient.eq, Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, ← pow_succ']
        have h := coe_mul_sub_one_sub_mem_maximalIdeal_pow u.2 v.2
        exact Ideal.pow_le_pow_right (show n + 1 ≤ 2 * n by omega) (by simpa using h))
  (QuotientGroup.quotientMulEquivOfEq (N := φ.ker) (by
      ext u
      rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_principalUnits_iff]
      change _ ↔ Multiplicative.ofAdd _ = 1
      rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff,
        Ideal.smul_eq_mul, ← pow_succ'])).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ (by
      intro q
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd q)
      obtain ⟨u, hu, hux⟩ := exists_mem_principalUnits_coe_sub_one_eq hn x.2
      refine ⟨⟨u, hu⟩, ?_⟩
      change Multiplicative.ofAdd _ = q
      rw [← ofAdd_toAdd q, ← hx]
      congr 2
      exact Subtype.ext hux))

/-- **The isomorphism $U^n / U^{n+1} \cong \mathfrak{m}^n / \mathfrak{m}^{n+1}$ on a class.**
Let $B$ be a discrete valuation ring with maximal ideal $\mathfrak{m}$ and principal units
$U^i = 1 + \mathfrak{m}^i$, and let $n \ge 1$. The isomorphism of $U^n / U^{n+1}$ with the
additive group $\mathfrak{m}^n / \mathfrak{m}^{n+1}$ sends the class of $u \in U^n$ to the
class of $u - 1$. -/
@[simp]
theorem principalUnitsQuotientEquiv_mk {n : ℕ} (hn : 1 ≤ n) (u : principalUnits B n) :
    principalUnitsQuotientEquiv hn
        (u : principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk ⟨((u : Bˣ) : B) - 1, u.2⟩) :=
  rfl

/-- **Quotients of the unit filtration** (J.-M. Fontaine and Y. Ouyang, *Theory of p-adic
Galois Representations*, 2022 version (preface dated May 24, 2022), §1.3.1, p. 23,
Proposition 1.63). Let $B$ be a discrete valuation ring, such as the ring of integers of a
local field, with maximal ideal $\mathfrak{m}$ and residue field $k$, and let
$U^i = 1 + \mathfrak{m}^i \subseteq B^\times$ for $i \ge 1$. Then:

1. reduction modulo $\mathfrak{m}$ induces an isomorphism $B^\times / U^1 \cong k^\times$;
2. for $i \ge 1$, the map $1 + y \mapsto y \bmod \mathfrak{m}^{i+1}$ induces an isomorphism of
   $U^i / U^{i+1}$ with the additive group $\mathfrak{m}^i / \mathfrak{m}^{i+1}$; and for every
   uniformizer $\varpi$, the map $k \to \mathfrak{m}^i / \mathfrak{m}^{i+1}$ sending the class of
   $r$ to the class of $r \varpi^i$ is a $k$-linear isomorphism, whose inverse is multiplication
   by $\varpi^{-i}$.

This generalises Fontaine–Ouyang's Proposition 1.63, which is stated for $U_L = O_L^\times$,
where $L$ is a finite Galois extension of a local field $K$ (§1.3.1) and a local field is a
complete discrete valuation field whose residue field is perfect of characteristic $p > 0$
(Definition 1.16, p. 7). -/
theorem unitFiltration_quotients :
    (∃ e : Bˣ ⧸ principalUnits B 1 ≃* (ResidueField B)ˣ,
      ∀ u : Bˣ, e u = Units.map (residue B : B →* ResidueField B) u) ∧
    ∀ i : ℕ, 1 ≤ i →
      (∃ e : principalUnits B i ⧸ (principalUnits B (i + 1)).subgroupOf (principalUnits B i) ≃*
          Multiplicative (MaximalIdealGradedPiece B i),
        ∀ u : principalUnits B i,
          e u = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨((u : Bˣ) : B) - 1, u.2⟩)) ∧
      ∀ ϖ : B, Irreducible ϖ →
        ∃ e : ResidueField B ≃ₗ[ResidueField B] MaximalIdealGradedPiece B i,
          ∀ (r : B) (h : r * ϖ ^ i ∈ IsLocalRing.maximalIdeal B ^ i),
            e (residue B r) = Submodule.Quotient.mk ⟨r * ϖ ^ i, h⟩ := by
  refine ⟨⟨unitsQuotientPrincipalUnitsOneEquiv B, unitsQuotientPrincipalUnitsOneEquiv_mk B⟩,
    fun i hi => ⟨⟨principalUnitsQuotientEquiv hi, principalUnitsQuotientEquiv_mk hi⟩,
      fun ϖ hϖ => ?_⟩⟩
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal B :=
    hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  have hmem : ϖ ^ i ∈ IsLocalRing.maximalIdeal B ^ i := Ideal.pow_mem_pow hϖm i
  set v : MaximalIdealGradedPiece B i := Submodule.Quotient.mk ⟨ϖ ^ i, hmem⟩ with hv_def
  have hv : v ≠ 0 := by
    rw [hv_def, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff,
      Ideal.smul_eq_mul, ← pow_succ']
    change ϖ ^ i ∉ IsLocalRing.maximalIdeal B ^ (i + 1)
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
    omega
  let f : ResidueField B →ₗ[ResidueField B] MaximalIdealGradedPiece B i :=
    LinearMap.toSpanSingleton _ _ v
  have hinj : Function.Injective f := smul_left_injective _ hv
  have hsurj : Function.Surjective f :=
    (finrank_eq_one_iff_of_ne_zero' v hv).mp (finrank_maximalIdealGradedPiece B i)
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun r h => ?_⟩
  rfl

end IsDiscreteValuationRing
