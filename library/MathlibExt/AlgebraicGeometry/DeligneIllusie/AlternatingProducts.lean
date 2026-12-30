/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.MixedOperator
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Alternating products of the glued operator

Iterating the operator on the augmented unit produces multilinear cocycles.
Evaluation on a one-entry flag gives a wedge of divided differentials.
Alternatization thus introduces a factorial on each such flag, canceled
in degrees strictly below the characteristic.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

def prepend (m : (Fin n → OneForms X U) →ₘₗ[sections X U] Raw S U) :
    OneForms X U →ₗ[sections X U] (Fin n → OneForms X U) →ₘₗ[sections X U] Raw S U where
  toFun ω :=
    let l : Raw S U →ₗ[sections X U] Raw S U :=
      { toFun := mix ω
        map_add' := mix_add ω
        map_smul' := fun a z => mix_smul ω z a }
    l.compMultilinearMap m
  map_add' x y := by ext1 v; exact add_mix x y (m v)
  map_smul' a x := by ext1 v; exact smul_mix x (m v) a

def product (S : LiftedBasis p X) (U : X.left.Opens) :
    (n : ℕ) → (Fin n → OneForms X U) →ₘₗ[sections X U] Raw S U
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id _) _ (aug S 1)
  | n + 1 => LinearMap.uncurryLeft (prepend (product S U n))

theorem product_succ (v : Fin (n + 1) → OneForms X U) :
    product S U (n + 1) v = mix (v 0) (product S U n (Matrix.vecTail v)) := rfl

variable (S) (v : Fin n → OneForms X U)

theorem product_mem : product S U n v ∈ space S U n := by
  induction n with
  | zero => exact aug_mem one_mem_exteriorPower
  | succ n ih =>
    rw [product_succ]
    exact mix_mem _ _ (ih _)

theorem product_closed : delta (product S U n v) = 0 := by
  induction n with
  | zero =>
    change delta (aug S (1 : Omega X U)) = 0
    rw [delta_aug, deRham_one, aug_zero]
  | succ n ih =>
    rw [product_succ, delta_mix, ih]
    have h := mix_add (v 0) (0 : Raw S U) 0
    simpa using h.symm

theorem product_restrict (i : V ≤ U) :
    restrict i (product S U n v) = product S V n (fun j => pull X i (v j)) := by
  induction n with
  | zero =>
    change restrict i (aug S (1 : Omega X U)) = aug S 1
    rw [restrict_aug, map_one]
  | succ n ih => rw [product_succ, restrict_mix, ih, product_succ]; rfl

theorem product_head (hU : U ∈ S.opens) :
    head hU le_rfl (product S U n v) = ιMulti _ n (fun j => (S.lift U hU).zeta (v j)) := by
  induction n with
  | zero =>
    rw [ιMulti_zero_apply]
    exact map_one (rest X (le_refl U))
  | succ n ih =>
    rw [product_succ, head_mix, pull_self, ih, ιMulti_succ_apply]
    rfl

open MultilinearMap

/-- Apply an additive map to the formula `MultilinearMap.alternatization_apply`
for a product of the glued operators on the augmented unit. -/
theorem signed_sum {A : Type} [AddCommGroup A] (g : Raw S U →+ A) :
    g ((product S U n).alternatization v) =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • g (product S U n (v ∘ σ)) := by
  rw [alternatization_apply, _root_.map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, Units.smul_def]
  rfl

theorem alternating_mem : (product S U n).alternatization v ∈ space S U n := by
  rw [alternatization_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def, domDomCongr_apply]
  exact zsmul_mem (product_mem S _) _

theorem alternating_closed : delta ((product S U n).alternatization v) = 0 := by
  let g : Raw S U →+ Raw S U := AddMonoidHom.mk' delta delta_add
  change g ((product S U n).alternatization v) = 0
  rw [signed_sum]
  have h (w : Fin n → OneForms X U) : g (product S U n w) = 0 := product_closed S w
  simp [h]

theorem alternating_restrict (i : V ≤ U) :
    restrict i ((product S U n).alternatization v) =
      (product S V n).alternatization (fun j => pull X i (v j)) := by
  let g : Raw S U →+ Raw S V := restrict i
  change g ((product S U n).alternatization v) = _
  rw [signed_sum, alternatization_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact congrArg (Equiv.Perm.sign σ • ·) (product_restrict S (v ∘ σ) i)

theorem alternating_head (hU : U ∈ S.opens) :
    head hU le_rfl ((product S U n).alternatization v) =
      n.factorial • ιMulti _ n (fun j => (S.lift U hU).zeta (v j)) := by
  let g : Raw S U →+ Omega X U := head hU le_rfl
  let w (j : Fin n) := (S.lift U hU).zeta (v j)
  change g ((product S U n).alternatization v) = _
  rw [signed_sum]
  have e (σ : Equiv.Perm (Fin n)) : g (product S U n (v ∘ σ)) =
      Equiv.Perm.sign σ • ιMulti _ n w :=
    (product_head S _ hU).trans ((ιMulti _ n).map_perm w σ)
  simp only [e, smul_smul, Int.units_mul_self, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, w]

def factor (X : PrimeFieldScheme p) (U : X.left.Opens) (n : ℕ) : sections X U :=
  algebraMap (ZMod p) (sections X U) (n.factorial : ZMod p)⁻¹

theorem factor_res (i : V ≤ U) : res X i (factor X U n) = factor X V n :=
  DFunLike.congr_fun (Subsingleton.elim ((res X i).comp (algebraMap (ZMod p) _))
    (algebraMap (ZMod p) _)) _

theorem factor_mul (hn : n < p) : factor X U n ^ p * (n.factorial : sections X U) = 1 := by
  have h : (n.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    exact hn.not_ge
  have e : (p : sections X U) = 0 :=
    cast_eq_zero_of_isInCharacteristic (isInCharacteristic_of_over X) U
  let F := primePowerEndomorphism (sections X U) p e
  have h' : factor X U n * (n.factorial : sections X U) = 1 := by
    rw [factor, ← map_natCast (algebraMap (ZMod p) (sections X U)), ← map_mul,
      inv_mul_cancel₀ h, map_one]
  have eq := congrArg F h'
  rw [map_mul, map_natCast, map_one] at eq
  rw [← primePowerEndomorphism_apply _ p e]
  exact eq

def splitMap (U : X.left.Opens) (n : ℕ) : part X U n →ₗ[sections X U] Raw S U :=
  factor X U n • exteriorPower.alternatingMapLinearEquiv (product S U n).alternatization

theorem splitMap_wedge :
    splitMap S U n (exteriorPower.ιMulti _ n v) =
      factor X U n • (product S U n).alternatization v := by
  rw [splitMap, LinearMap.smul_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

variable (x : part X U n)

theorem split_mem : splitMap S U n x ∈ space S U n := by
  have hx : x ∈ Submodule.span (sections X U) (Set.range (exteriorPower.ιMulti _ n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    rw [splitMap_wedge]
    exact Submodule.smul_mem _ _ (alternating_mem S v)
  | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb

theorem split_closed : delta (splitMap S U n x) = 0 := by
  have hx : x ∈ Submodule.span (sections X U) (Set.range (exteriorPower.ιMulti _ n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    rw [splitMap_wedge, delta_smul, alternating_closed, smul_zero]
  | zero => rw [_root_.map_zero, delta_zero]
  | add a b _ _ ha hb => rw [map_add, delta_add, ha, hb, add_zero]
  | smul a b _ hb => rw [map_smul, delta_smul, hb, smul_zero]

theorem split_restrict (i : V ≤ U) :
    restrict i (splitMap S U n x) = splitMap S V n (powMapₛₗ n (res X i) (pull X i) x) := by
  have hx : x ∈ Submodule.span (sections X U) (Set.range (exteriorPower.ιMulti _ n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    rw [splitMap_wedge, restrict_smul, factor_res, alternating_restrict, powMapₛₗ_ιMulti,
      splitMap_wedge]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | smul a b _ hb => rw [map_smul, restrict_smul, hb, LinearMap.map_smulₛₗ, map_smul]

theorem split_head (hU : U ∈ S.opens) (hn : n < p) :
    head hU le_rfl (splitMap S U n x) = mapₛₗ _ (S.lift U hU).zeta x.val := by
  have hx : x ∈ Submodule.span (sections X U) (Set.range (exteriorPower.ιMulti _ n)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    rw [splitMap_wedge, head_smul, res_self, alternating_head, exteriorPower.ιMulti_apply_coe,
      mapₛₗ_ιMulti, ← Nat.cast_smul_eq_nsmul (sections X U), ← mul_smul, factor_mul hn, one_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, Submodule.coe_add, map_add]
  | smul a b _ hb =>
    rw [map_smul, head_smul, res_self, hb, Submodule.coe_smul, mapₛₗ_smul,
      primePowerEndomorphism_apply]

end MathlibExt.AlgebraicGeometry.DeligneIllusie.Raw
