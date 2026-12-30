/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direct summand over $\mathbb{Z}[X]$ that is not a sum of finitely generated modules

Over the Noetherian ring $\mathbb{Z}[X]$, a direct sum of finitely generated modules has an
indecomposable direct summand that is not finitely generated.

## References

For the different, integral-group-ring counterexample described in the statement, see
[P. A. Linnell, *Nonfree Projective Modules for Integral Group Rings*
(Theorems 1–2, p. 124)][linnell1982nonfree] and
[P. A. Linnell, G. Puninski and P. Smith, *Idempotent ideals and non-finitely generated
projective modules over integral group rings of polycyclic-by-finite groups*
(Introduction)][linnellPuninskiSmith2005idempotent].

Problem statement: UnsolvedMath record UM-00700107 (`KOU-2.33`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Algebra.DirectSummandFGModulesKourovka2Problem33Wanted

/-- Kourovka 2.33 (V. I. Kuz'minov): over a Noetherian ring `R`, every direct summand `N` of a
direct sum `⨁ i, M i` of finitely generated left `R`-modules is isomorphic to a direct sum of
finitely generated left `R`-modules. -/
def directSummandOfSumOfFGModulesIsSumOfFG : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] (ι : Type) (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)], (∀ i, Module.Finite R (M i)) →
    ∀ N : Submodule R (DirectSum ι M), (∃ N' : Submodule R (DirectSum ι M), IsCompl N N') →
      ∃ (κ : Type) (P : κ → Type) (_ : ∀ k, AddCommGroup (P k)) (_ : ∀ k, Module R (P k)),
        (∀ k, Module.Finite R (P k)) ∧ Nonempty (N ≃ₗ[R] DirectSum κ P)

open Polynomial

noncomputable section

-- The polynomial variable acts on coordinate i as multiplication by 6i.
private abbrev R := Polynomial ℤ

private abbrev Pt (i : ℤ) := Module.AEval ℤ ℤ (6 * i : ℤ)

private def val {i : ℤ} (x : Pt i) : ℤ := (Module.AEval.of ℤ ℤ (6 * i)).symm x

private def pt (i : ℤ) (x : ℤ) : Pt i := Module.AEval.of ℤ ℤ (6 * i) x

private def weight (i : ℤ) : ℤ := if i % 2 = 0 then 3 else -2

private def modulus (i : ℤ) : ℤ := if i % 2 = 0 then 2 else 3

private theorem eval_congr (i : ℤ) (p : R) :
    p.eval (6 * i) ≡ p.eval (6 * (i + 1)) [ZMOD modulus i] := by
  apply Int.modEq_iff_dvd.mpr
  apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ _)
  unfold modulus
  split <;> omega

-- One edge is a subgroup of two copies of the integers, hence is finitely generated.
private def Edge (i : ℤ) : Submodule R (Pt i × Pt (i + 1)) where
  carrier := {v | val v.1 ≡ val v.2 [ZMOD modulus i]}
  zero_mem' := Int.ModEq.refl _
  add_mem' ha hb := ha.add hb
  smul_mem' p v hv := by
    change val (p • v.1) ≡ val (p • v.2) [ZMOD modulus i]
    simpa only [val, Module.AEval.of_symm_smul, coe_aeval_eq_eval, Int.zsmul_eq_mul] using
      (eval_congr i p).mul hv

private abbrev V := (i : ℤ) → Pt i

-- The chain consists of finite sequences satisfying the congruence on every edge.
private def ChainMod : Submodule R V where
  carrier := {x | {i | val (x i) ≠ 0}.Finite ∧ ∀ i, val (x i) ≡ val (x (i + 1)) [ZMOD modulus i]}
  zero_mem' := ⟨by change {i : ℤ | (0 : ℤ) ≠ 0}.Finite; simp, fun _ ↦ Int.ModEq.refl _⟩
  add_mem' := by
    rintro x y ⟨hx, ha⟩ ⟨hy, hb⟩
    refine ⟨(hx.union hy).subset ?_, fun i ↦ (ha i).add (hb i)⟩
    intro i
    change val (x i) + val (y i) ≠ 0 → val (x i) ≠ 0 ∨ val (y i) ≠ 0
    omega
  smul_mem' p x hx := by
    refine ⟨hx.1.subset ?_, fun i ↦ ?_⟩
    · intro i
      change val (p • x i) ≠ 0 → val (x i) ≠ 0
      simp only [val, Module.AEval.of_symm_smul, coe_aeval_eq_eval]
      exact right_ne_zero_of_mul
    · simpa only [Pi.smul_apply, val, Module.AEval.of_symm_smul, coe_aeval_eq_eval,
        Int.zsmul_eq_mul] using (eval_congr i p).mul (hx.2 i)

private abbrev D := DirectSum ℤ (fun i ↦ ↥(Edge i))

private def asDFinsupp {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)] (f : ∀ i, β i)
    (hf : {i | f i ≠ 0}.Finite) : Π₀ i, β i :=
  ⟨f, Trunc.mk ⟨hf.toFinset.val, fun i ↦ by classical by_cases h : f i = 0 <;> simp_all⟩⟩

-- Restriction to all adjacent pairs embeds the chain in the external direct sum of edges.
private def pairAt (x : ChainMod) (i : ℤ) : Edge i :=
  ⟨(x.val i, x.val (i + 1)), x.property.2 i⟩

private def pack (x : ChainMod) : D := asDFinsupp (pairAt x) <| by
  apply (x.property.1.union (x.property.1.preimage (f := fun i : ℤ ↦ i + 1)
    (Set.injOn_of_injective (add_left_injective 1)))).subset
  intro i h
  by_contra hn
  apply h
  apply Subtype.ext
  apply Prod.ext
  · exact not_ne_iff.mp (fun h' ↦ hn (Or.inl h'))
  · exact not_ne_iff.mp (fun h' ↦ hn (Or.inr h'))

private def packMap : ChainMod →ₗ[R] D where
  toFun := pack
  map_add' _ _ := DFinsupp.ext fun _ ↦ rfl
  map_smul' _ _ := DFinsupp.ext fun _ ↦ rfl

private def rightVal (z : D) (i : ℤ) : ℤ := val (z i).val.2

-- Recover a vertex by weighting its two incident edges by 3 and −2.
private def blend (z : D) (i : ℤ) : ℤ :=
  weight i * val (z i).val.1 + weight (i - 1) * rightVal z (i - 1)

private theorem neighbor_weights (i : ℤ) :
    weight (i - 1) ≡ 0 [ZMOD modulus i] ∧ weight (i + 1) ≡ 0 [ZMOD modulus i] ∧
    weight i + weight (i - 1) = 1 := by
  simp only [weight, modulus, Int.ModEq]
  split_ifs <;> omega

private def unpack (z : D) : ChainMod := ⟨fun i ↦ pt i (blend z i), by
  refine ⟨?_, fun i ↦ ?_⟩
  · apply (z.finite_support.union (z.finite_support.preimage (f := fun i : ℤ ↦ i - 1)
      (Set.injOn_of_injective sub_left_injective))).subset
    intro i hi
    by_contra hn
    have h₁ : z i = 0 := not_ne_iff.mp (fun h ↦ hn (Or.inl h))
    have h₂ : z (i - 1) = 0 := not_ne_iff.mp (fun h ↦ hn (Or.inr h))
    apply hi
    change blend z i = 0
    simp [blend, rightVal, h₁, h₂, val]
  · obtain ⟨hm, hp, _⟩ := neighbor_weights i
    have hE := (z i).property
    change val (z i).val.1 ≡ val (z i).val.2 [ZMOD modulus i] at hE
    change blend z i ≡ blend z (i + 1) [ZMOD modulus i]
    unfold blend
    rw [show i + 1 - 1 = i by omega]
    unfold rightVal
    trans weight i * val (z i).val.2
    · simpa using (hE.mul_left (weight i)).add (hm.mul_right (val (z (i - 1)).val.2))
    · simpa using
        ((hp.mul_right (val (z (i + 1)).val.1)).add
          (Int.ModEq.refl (weight i * val (z i).val.2))).symm⟩

private def unpackMap : D →ₗ[R] ChainMod where
  toFun := unpack
  map_add' x y := by
    apply Subtype.ext
    funext i
    change weight i * (val (x i).val.1 + val (y i).val.1) +
      weight (i - 1) * (rightVal x (i - 1) + rightVal y (i - 1)) = blend x i + blend y i
    simp [blend, mul_add]
    abel
  map_smul' p x := by
    apply Subtype.ext
    funext i
    change weight i * val (p • (x i).val.1) + weight (i - 1) * val (p • (x (i - 1)).val.2) =
      val (p • pt i (blend x i))
    simp only [val, pt, Module.AEval.of_symm_smul, coe_aeval_eq_eval, LinearEquiv.symm_apply_apply,
      smul_eq_mul, sub_add_cancel, blend, rightVal]
    ring

private theorem unpack_pack (x : ChainMod) : unpackMap (packMap x) = x := by
  apply Subtype.ext
  funext i
  change weight i * val (x.val i) + weight (i - 1) * val (x.val (i - 1 + 1)) = val (x.val i)
  rw [show i - 1 + 1 = i by omega, ← add_mul, (neighbor_weights i).2.2, one_mul]

private def coord (x : ChainMod) (i : ℤ) : ℤ := val (x.val i)

private theorem coord_smul (p : R) (x : ChainMod) (i : ℤ) :
    coord (p • x) i = p.eval (6 * i) * coord x i := by
  change val (p • x.val i) = p.eval (6 * i) * val (x.val i)
  simp [val]

-- A polynomial vanishing on the support of x but not at i separates coordinate i.
private theorem coord_zero_of_zero (f : ChainMod →ₗ[R] ChainMod) (x : ChainMod) (i : ℤ)
    (hi : coord x i = 0) : coord (f x) i = 0 := by
  classical
  let s := x.property.1.toFinset
  have hs (j : ℤ) : j ∈ s ↔ coord x j ≠ 0 := Set.Finite.mem_toFinset _
  let p : R := ∏ j ∈ s, (X - C (6 * j))
  have hp (k : ℤ) : p.eval (6 * k) = ∏ j ∈ s, (6 * k - 6 * j) := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
  have hx : p • x = 0 := by
    apply Subtype.ext
    funext j
    change coord (p • x) j = 0
    rw [coord_smul, hp]
    by_cases hj : j ∈ s
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero hj (sub_self (6 * j))) _
    · simp [not_ne_iff.mp (mt (hs j).mpr hj)]
  have he : p.eval (6 * i) ≠ 0 := by
    rw [hp, Finset.prod_ne_zero_iff]
    intro j hj
    have hn : i ≠ j := fun h ↦ (hs j).mp hj (h ▸ hi)
    omega
  have hfx : p • f x = 0 := by rw [← map_smul, hx, map_zero]
  exact (mul_eq_zero.mp ((coord_smul p (f x) i).symm.trans
    (congrArg (fun y ↦ coord y i) hfx))).resolve_left he

-- The edge with entries (1,1) retracts to the weight of that edge at both its vertices.
private def bond (i : ℤ) : ChainMod :=
  unpack (DFinsupp.single (β := fun j ↦ ↥(Edge j)) i ⟨(pt i 1, pt (i + 1) 1), Int.ModEq.refl _⟩)

private theorem bond_left (i : ℤ) : coord (bond i) i = weight i := by
  change blend _ _ = _
  simp [blend, rightVal, DFinsupp.single_apply, show i ≠ i - 1 by omega, val, pt]

private theorem bond_right (i : ℤ) : coord (bond i) (i + 1) = weight i := by
  change blend _ _ = _
  unfold blend
  rw [show i + 1 - 1 = i by omega]
  simp [rightVal, DFinsupp.single_apply, val, pt]

-- Adding the two incident bonds realizes coordinate value 1.
private def unitAt (i : ℤ) : ChainMod := bond i + bond (i - 1)

private theorem unitAt_coord (i : ℤ) : coord (unitAt i) i = 1 := by
  change coord (bond i) i + coord (bond (i - 1)) i = 1
  have h := bond_right (i - 1)
  rw [sub_add_cancel] at h
  rw [bond_left, h, (neighbor_weights i).2.2]

private def coeffAt (f : ChainMod →ₗ[R] ChainMod) (i : ℤ) : ℤ := coord (f (unitAt i)) i

private theorem diagonal (f : ChainMod →ₗ[R] ChainMod) (x : ChainMod) (i : ℤ) :
    coord (f x) i = coord x i * coeffAt f i := by
  let p : R := C (coord x i)
  have h : coord (x - p • unitAt i) i = 0 := by
    change coord x i - coord (p • unitAt i) i = 0
    simp [coord_smul, unitAt_coord, p]
  have h' := coord_zero_of_zero f _ i h
  rw [map_sub, map_smul] at h'
  change coord (f x) i - coord (p • f (unitAt i)) i = 0 at h'
  simpa only [coord_smul, p, eval_C, sub_eq_zero, coeffAt] using h'

-- An idempotent has bits as diagonal entries. A bond forces the two endpoint bits to agree.
private theorem constant_coeff (f : ChainMod →ₗ[R] ChainMod) (hf : ∀ x, f (f x) = f x)
    (i j : ℤ) : coeffAt f i = coeffAt f j := by
  have bit (k : ℤ) : coeffAt f k = 0 ∨ coeffAt f k = 1 := by
    have h := diagonal f (f (unitAt k)) k
    rw [hf] at h
    change coeffAt f k = coeffAt f k * coeffAt f k at h
    have hprod : coeffAt f k * (coeffAt f k - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hprod).imp_right sub_eq_zero.mp
  have adj (k : ℤ) : coeffAt f k = coeffAt f (k + 1) := by
    have h := (f (bond k)).property.2 k
    change coord (f (bond k)) k ≡ coord (f (bond k)) (k + 1) [ZMOD modulus k] at h
    rw [diagonal, diagonal, bond_left, bond_right] at h
    rcases bit k with h₁ | h₁ <;> rcases bit (k + 1) with h₂ | h₂ <;>
      simp only [h₁, h₂, weight, modulus, Int.ModEq] at * <;> split_ifs at h <;> omega
  have allEq (k : ℤ) : coeffAt f k = coeffAt f 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (adj n).symm.trans ih
    | pred n ih => exact (adj _).trans (by simpa using ih)
  exact (allEq i).trans (allEq j).symm

-- The supports of finitely many generators miss some common coordinate.
private theorem missing_coord {Q : Type} [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    (g : Q →ₗ[R] ChainMod) : ∃ i, ∀ q, coord (g q) i = 0 := by
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := Q)
  have hfin := Set.finite_iUnion (fun k : Fin n ↦ (g (a k)).property.1)
  obtain ⟨i, hi⟩ := hfin.exists_notMem
  let ev : Q →ₗ[R] Pt i := (LinearMap.proj i).comp (ChainMod.subtype.comp g)
  have hker : (⊤ : Submodule R Q) ≤ ev.ker := by
    rw [← ha, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact not_ne_iff.mp fun h ↦ hi (Set.mem_iUnion.mpr ⟨k, h⟩)
  exact ⟨i, fun q ↦ hker (Submodule.mem_top : q ∈ (⊤ : Submodule R Q))⟩

private theorem no_decomposition {κ : Type} (P : κ → Type) [∀ k, AddCommGroup (P k)]
    [∀ k, Module R (P k)] (hfin : ∀ k, Module.Finite R (P k))
    (e : ChainMod ≃ₗ[R] DirectSum κ P) : False := by
  classical
  have vanishes (k : κ) (x : ChainMod) : (e x) k = 0 := by
    let g := e.symm.toLinearMap.comp (DirectSum.lof R κ P k)
    let h := (DirectSum.component R κ P k).comp e.toLinearMap
    let f := g.comp h
    have hg (t : P k) : h (g t) = t := by simp [h, g]
    have hf (y : ChainMod) : f (f y) = f y := congrArg g (hg (h y))
    obtain ⟨j, hj⟩ := missing_coord g
    have hc : coeffAt f j = 0 := hj (h (unitAt j))
    have hz : f x = 0 := by
      apply Subtype.ext
      funext i
      change coord (f x) i = 0
      rw [diagonal, constant_coeff f hf i j, hc, mul_zero]
    exact (hg (h x)).symm.trans ((congrArg h hz).trans (map_zero h))
  have hz : e (unitAt 0) = 0 := DFinsupp.ext fun k ↦ vanishes k _
  have hx : unitAt 0 = 0 := e.injective (hz.trans e.map_zero.symm)
  have hone := unitAt_coord 0
  rw [hx] at hone
  change (0 : ℤ) = 1 at hone
  omega

/--
Resolved false: the Kourovka Archive answers 2.33 "Not always", citing Linnell (1982). For a finite
non-soluble group `G`, Akasaki and Linnell found an infinitely generated projective `ℤG`-module `P`
that is not free; since every finitely generated projective `ℤG`-module is a generator, `P` has no
finitely generated direct summand, so `P`, a direct summand of a free module `⨁ ℤG`, is not a direct
sum of finitely generated modules (as recalled by Linnell, Puninski and Smith). Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.33 (V. I. Kuz'minov);
resolution: P. A. Linnell, Nonfree projective modules for integral group rings, Bull. London Math.
Soc. 14 (1982), 124-126; see also P. A. Linnell, G. Puninski and P. Smith, Idempotent ideals and
non-finitely generated projective modules over integral group rings of polycyclic-by-finite groups,
arXiv:math/0512446, Kourovka Archive, Problem 2.33: Not always (Linnell); Linnell-Puninski-Smith,
Introduction: for a finite non-soluble group G there is an infinitely generated projective ZG-module
that is not free and has no finitely generated direct summands, https://arxiv.org/abs/math/0512446.
-/
public theorem directSummandOfSumOfFGModulesIsSumOfFG_refuted :
    ¬ directSummandOfSumOfFGModulesIsSumOfFG := by
  intro h
  let e := LinearEquiv.ofInjective packMap (Function.LeftInverse.injective unpack_pack)
  let proj := e.toLinearMap.comp unpackMap
  have hproj (x : packMap.range) : proj x.val = x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact congrArg e (unpack_pack y)
  have hcompl : IsCompl packMap.range proj.ker :=
    LinearMap.isCompl_of_proj (R := R) (E := D) (p := packMap.range) (f := proj) hproj
  obtain ⟨κ, P, hAdd, hMod, hfin, ⟨d⟩⟩ := h R ℤ (fun i ↦ ↥(Edge i))
    (fun i ↦ Module.IsNoetherian.finite R (Edge i)) packMap.range ⟨proj.ker, hcompl⟩
  exact no_decomposition P hfin (e.trans d)

end

end MathlibExt.Algebra.DirectSummandFGModulesKourovka2Problem33Wanted
