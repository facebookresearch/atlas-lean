/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Shapiro's lemma for Tate cohomology in degree `0`

Let `k` be a commutative ring, `G` a finite group, `H ≤ G` a subgroup and `B` a `k`-linear
`H`-representation. This file gives Shapiro's isomorphism `Ĥ⁰(G, Coind_H^G B) ≅ Ĥ⁰(H, B)` on
Mathlib's Tate cohomology `tateCohomology`.

## Main results

* `TateCohomology.coindIsoZero`: the isomorphism. Through `TateCohomology.zeroBridge`, `Ĥ⁰` is the
  quotient of the invariants by the image of the norm map. Evaluation at `1` identifies the
  `G`-invariants of `Coind_H^G B` with the `H`-invariants of `B`, and it carries the image of the
  norm map of `G` onto the image of the norm map of `H`: for `f : Coind_H^G B`, the sum
  `∑ g, f g` is `N_H (∑ f (σ⁻¹))` over representatives `σ` of `G ⧸ H`, and `N_H b` is the image of
  the function supported on `H` sending `h` to `h • b` (`Rep.indToCoindAux`).

## Scope

Degree `0` only. Not covered: degree `-1`, naturality in `B`, and the compatibility with the
connecting homomorphisms `TateCohomology.δ`. Degrees `≥ 1` are `TateCohomology.coindIso` and degrees
`≤ -2` are `TateCohomology.coindIsoNeg`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3: Chapter I, §6, the Remark after Proposition (1.6.4), p. 63 (not read; unverified).
-/

-- The isomorphism is assembled from private helpers, so the definitions here are not exposed.
public section

universe u

open CategoryTheory Rep

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {H : Subgroup G}

omit [Fintype G] in
-- `(σ, h) ↦ h * σ.out⁻¹` is a bijection `(G ⧸ H) × H → G`.
private lemma bijective_mul_out_inv :
    Function.Bijective (fun p : (G ⧸ H) × H => (p.2 : G) * (p.1.out : G)⁻¹) := by
  constructor
  · rintro ⟨q, h⟩ ⟨q', h'⟩ hq
    simp only at hq
    have hqq : q = q' := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
      have : (q.out : G)⁻¹ * q'.out = (h : G)⁻¹ * h' :=
        calc (q.out : G)⁻¹ * q'.out = (h : G)⁻¹ * ((h : G) * (q.out : G)⁻¹) * q'.out := by group
          _ = (h : G)⁻¹ * ((h' : G) * (q'.out : G)⁻¹) * q'.out := by rw [hq]
          _ = (h : G)⁻¹ * h' := by group
      rw [this]
      exact H.mul_mem (H.inv_mem h.2) h'.2
    subst hqq
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel hq))
  · intro g
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    exact ⟨((g⁻¹ : G), c), by simp [hc]⟩

variable [Fintype H] (B : Rep.{u} k H)

open scoped Classical in
-- For `f : Coind_H^G B`, `∑ g, f g = N_H (∑ σ, f σ.out⁻¹)`.
private lemma sum_coind_eq_norm (f : coind H.subtype B) :
    ∑ g : G, f.1 g = B.ρ.norm (∑ q : G ⧸ H, f.1 (q.out : G)⁻¹) := by
  rw [← Fintype.sum_bijective _ bijective_mul_out_inv
    (fun p : (G ⧸ H) × H => f.1 ((p.2 : G) * (p.1.out : G)⁻¹)) _ (fun _ => rfl),
    Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Representation.norm]
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun h _ => f.2 h _

omit [Fintype H] in
-- The norm of `f : Coind_H^G B` is the constant function `∑ g, f g`.
private lemma coind_norm_apply (f : coind H.subtype B) (x : G) :
    ((coind H.subtype B).ρ.norm f).1 x = ∑ g : G, f.1 g := by
  have : ((coind H.subtype B).ρ.norm f).1 = ∑ g : G, ((coind H.subtype B).ρ g f).1 := by
    simp [Representation.norm]
  rw [this, Finset.sum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ (fun g => f.1 g) (fun _ => rfl)

omit [Fintype G] [Fintype H] in
-- A `G`-invariant `f : Coind_H^G B` is constant.
private lemma coind_apply_eq_of_mem_invariants {f : coind H.subtype B}
    (hf : f ∈ (coind H.subtype B).ρ.invariants) (x : G) : f.1 x = f.1 1 := by
  have := congrArg (fun f' : coind H.subtype B => f'.1 1) (hf x)
  rw [← this]
  change f.1 x = f.1 (1 * x)
  rw [one_mul]

omit [Fintype G] [Fintype H] in
-- Evaluation at `1` identifies the `G`-invariants of `Coind_H^G B` with the `H`-invariants of `B`.
private noncomputable def coindInvariantsEquiv :
    (coind H.subtype B).ρ.invariants ≃ₗ[k] B.ρ.invariants where
  toFun f := ⟨f.1.1 1, fun h => by
    have h1 := f.1.2 h 1
    simp only [Subgroup.coe_subtype, mul_one] at h1
    rw [← h1]
    exact coind_apply_eq_of_mem_invariants B f.2 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b := ⟨⟨fun _ => b.1, fun h _ => (b.2 h).symm⟩, fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x =>
    (coind_apply_eq_of_mem_invariants B f.2 x).symm))
  right_inv _ := rfl

omit [Fintype H] in
-- The same identification, on the kernels of the zeroth differentials.
private noncomputable def kerD₀₁CoindEquiv :
    LinearMap.ker (groupCohomology.d₀₁ (coind H.subtype B)).hom ≃ₗ[k]
      LinearMap.ker (groupCohomology.d₀₁ B).hom :=
  (LinearEquiv.ofEq _ _ (groupCohomology.d₀₁_ker_eq_invariants _)).trans
    ((coindInvariantsEquiv B).trans
      (LinearEquiv.ofEq _ _ (groupCohomology.d₀₁_ker_eq_invariants _).symm))

-- The identification carries the image of the norm of `G` onto the image of the norm of `H`.
private lemma map_range_zeroSC :
    (LinearMap.range (zeroSC (coind H.subtype B)).moduleCatToCycles).map
      (kerD₀₁CoindEquiv B).toLinearMap = LinearMap.range (zeroSC B).moduleCatToCycles := by
  classical
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨∑ q : G ⧸ H, f.1 (q.out : G)⁻¹, Subtype.ext ?_⟩
    change B.ρ.norm _ = ((coind H.subtype B).ρ.norm f).1 1
    rw [coind_norm_apply, sum_coind_eq_norm]
  · rintro ⟨b, rfl⟩
    let f : coind H.subtype B := ⟨indToCoindAux B 1 b, fun h x => by simp⟩
    refine ⟨_, ⟨f, rfl⟩, Subtype.ext ?_⟩
    change ((coind H.subtype B).ρ.norm f).1 1 = B.ρ.norm b
    rw [coind_norm_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ H),
      Fintype.sum_eq_zero (fun x : {g // g ∉ H} => f.1 x) (fun x => indToCoindAux_of_not_rel _ _ _
        fun hr => x.2 (by simpa using QuotientGroup.rightRel_apply.1 hr)), add_zero]
    simp only [Representation.norm]
    rw [LinearMap.sum_apply]
    have key : ∀ h : H, f.1 h = B.ρ h b := fun h => by
      simpa using indToCoindAux_mul_snd (A := B) 1 1 b h
    simp only [key]
    convert rfl

-- In Lean, the coinduced representation is `Rep.coind H.subtype B`, and the identifications of
-- `Ĥ⁰` with the invariants modulo the image of the norm map are `TateCohomology.zeroBridge`.
variable (H) in
/-- **Shapiro's lemma for Tate cohomology in degree zero.** Let $k$ be a commutative ring, $G$ a
finite group, $H$ a subgroup of $G$ and $B$ a $k$-linear representation of $H$. This is an
isomorphism $\hat{H}^0(G, \operatorname{Coind}_H^G B) \cong \hat{H}^0(H, B)$ of $k$-modules between
Tate cohomology groups, where $\operatorname{Coind}_H^G B$ is the representation of $G$ coinduced
from $B$. Under the identifications of $\hat{H}^0$ with the invariants modulo the image of the norm
map, it is induced by evaluating a $G$-invariant function $f \in \operatorname{Coind}_H^G B$ at $1$.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, the Remark after Proposition (1.6.4),
p. 63 (not read; unverified), which states Shapiro's isomorphism in every degree $n \in \mathbb{Z}$
for finite $G$; the description in degree $0$ through invariants and norms is derived here. -/
noncomputable def coindIsoZero :
    tateCohomology (coind H.subtype B) 0 ≅ tateCohomology B 0 :=
  zeroBridge (coind H.subtype B) ≪≫ (zeroSC _).moduleCatHomologyIso ≪≫
    (Submodule.Quotient.equiv _ _ (kerD₀₁CoindEquiv B) (map_range_zeroSC B)).toModuleIso ≪≫
    (zeroSC B).moduleCatHomologyIso.symm ≪≫ (zeroBridge B).symm

end TateCohomology
