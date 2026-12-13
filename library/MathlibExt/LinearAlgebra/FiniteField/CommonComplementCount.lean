/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness

/-!
# Common complements of two subspaces

In a finite-dimensional ambient space, parametrize complements of `U` by projections
onto `U`. For a second subspace `W` of the same dimension, the obstruction to also
complementing `W` is a single square block of the projection.
Count the invertible choices of this block and the free choices off it.
-/

namespace Submodule.CommonComplementCount

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Extending a map on a fixed complement by the identity on `U` gives every retraction. -/
private noncomputable def retractions {U C : Submodule K V} (h : IsCompl U C) :
    (C →ₗ[K] U) ≃ {p : V →ₗ[K] U // ∀ u : U, p (u : V) = u} where
  toFun f := ⟨LinearMap.ofIsCompl h LinearMap.id f, fun u => LinearMap.ofIsCompl_apply_left h u⟩
  invFun p := p.val.comp C.subtype
  left_inv _ := LinearMap.ext fun x => LinearMap.ofIsCompl_apply_right h x
  right_inv p := Subtype.ext (LinearMap.ofIsCompl_eq h (fun x => (p.prop x).symm) (fun _ => rfl))

private def block (U W : Submodule K V) {B C : Submodule K V} (hBC : B ≤ C) :
    (C →ₗ[K] U) →ₗ[K] (B →ₗ[K] (U ⧸ W.submoduleOf U)) where
  toFun f := (W.submoduleOf U).mkQ.comp (f.comp (inclusion hBC))
  map_add' f g := by ext; simp
  map_smul' t f := by ext; simp

private theorem block_surjective (U W : Submodule K V) {B C : Submodule K V} (hBC : B ≤ C) :
    Function.Surjective (block U W hBC) := by
  let I := W.submoduleOf U
  obtain ⟨s, hs⟩ := I.mkQ.exists_rightInverse_of_surjective I.range_mkQ
  obtain ⟨p, hp⟩ := (inclusion hBC).exists_leftInverse_of_injective (ker_inclusion B C hBC)
  intro g
  refine ⟨s.comp (g.comp p), ?_⟩
  change I.mkQ.comp ((s.comp (g.comp p)).comp (inclusion hBC)) = g
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hp, LinearMap.comp_id, ← LinearMap.comp_assoc,
    hs, LinearMap.id_comp]

/-- For a retraction, a vector of `B` whose image is in `U ∩ W` gives a vector of `W` in
its kernel by subtraction. Conversely, decompose any kernel vector of `W` along `U ∩ W` and `B`. -/
private theorem disjoint_iff_injective {U W B : Submodule K V} (hUB : Disjoint U B)
    (hBW : B ≤ W) (hs : (U ⊓ W) ⊔ B = W) (p : V →ₗ[K] U) (hp : ∀ u : U, p (u : V) = u)
    (f : B →ₗ[K] U) (hf : ∀ b : B, p (b : V) = f b) :
    Disjoint W p.ker ↔ Function.Injective ((W.submoduleOf U).mkQ.comp f) := by
  rw [Submodule.disjoint_def, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h b hb
    have hmem : f b ∈ W.submoduleOf U := (Submodule.Quotient.mk_eq_zero (W.submoduleOf U)).mp hb
    have hz : (b : V) - f b ∈ p.ker := by
      change p ((b : V) - f b) = 0
      rw [map_sub, hf, hp, sub_self]
    have he := sub_eq_zero.mp (h _ (W.sub_mem (hBW b.prop) hmem) hz)
    exact Subtype.ext (Submodule.disjoint_def.mp hUB _ (he.symm ▸ (f b).prop) b.prop)
  · intro h v hv hz
    obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.mp (hs.symm ▸ hv)
    let u' : U := ⟨u, hu.1⟩
    let b' : B := ⟨b, hb⟩
    have he : u' + f b' = 0 := by
      have he' : p (u + b) = 0 := hz
      rwa [map_add, hp u', hf b'] at he'
    have hneg : f b' = -u' := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact he
    have hm : f b' ∈ W.submoduleOf U := by rw [hneg]; exact W.neg_mem hu.2
    have hb' : b' = 0 := h b' ((Submodule.Quotient.mk_eq_zero _).mpr hm)
    rw [hb', map_zero, add_zero] at he
    rw [show b = 0 from congrArg Subtype.val hb', add_zero]
    exact congrArg Subtype.val he

private theorem graph_count [FiniteDimensional K V] {U W B C : Submodule K V}
    (hUC : IsCompl U C) (hk : finrank K U = finrank K W) (hBW : B ≤ W) (hBC : B ≤ C)
    (hs : (U ⊓ W) ⊔ B = W) :
    Nat.card {D : Submodule K V // IsCompl U D ∧ IsCompl W D} =
      Nat.card {f : C →ₗ[K] U // Function.Injective (block U W hBC f)} := by
  let e := (retractions hUC).trans U.isComplEquivProj.symm
  have hUB := hUC.disjoint.mono_right hBC
  symm
  apply Nat.card_congr
  refine (e.subtypeEquiv (q := fun z => IsCompl W z.val) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  intro f
  let p : V →ₗ[K] U := LinearMap.ofIsCompl hUC LinearMap.id f
  have hp (u : U) : p u.val = u := LinearMap.ofIsCompl_apply_left hUC u
  have hdim := Submodule.finrank_add_eq_of_isCompl (LinearMap.isCompl_of_proj hp)
  change Function.Injective (block U W hBC f) ↔ IsCompl W p.ker
  rw [Submodule.isCompl_iff_disjoint _ _ (by omega)]
  exact (disjoint_iff_injective hUB hBW hs p hp (f.comp (inclusion hBC))
    (fun b => LinearMap.ofIsCompl_apply_right hUC (inclusion hBC b))).symm

/-- Count all preimages of a condition under a surjective linear map, using a section. -/
private theorem card_condition {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (L : E →ₗ[K] F) (hL : Function.Surjective L) (P : F → Prop) :
    Nat.card {x : E // P (L x)} = Nat.card L.ker * Nat.card {y : F // P y} := by
  choose s hs using hL
  let e : {x : E // P (L x)} ≃ L.ker × {y : F // P y} := {
    toFun := fun x => (⟨x.val - s (L x.val), by simp [LinearMap.mem_ker, hs]⟩, ⟨L x.val, x.prop⟩)
    invFun := fun z => ⟨z.1.val + s z.2.val, by
      simpa [hs, LinearMap.mem_ker.mp z.1.prop] using z.2.prop⟩
    left_inv := fun _ => Subtype.ext (sub_add_cancel ..)
    right_inv := fun ⟨u, y⟩ => by
      apply Prod.ext <;> apply Subtype.ext <;> simp [hs, LinearMap.mem_ker.mp u.prop] }
  rw [Nat.card_congr e, Nat.card_prod]

private theorem card_injections (K E F : Type*) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (d : ℕ) (hE : finrank K E = d) (hF : finrank K F = d) :
    Nat.card {f : E →ₗ[K] F // Function.Injective f} = Nat.card (GL (Fin d) K) := by
  classical
  let b := (finBasisOfFinrankEq K E hE).equivFun
  let c := (finBasisOfFinrankEq K F hF).equivFun
  let e : {f : E →ₗ[K] F // Function.Injective f} ≃ (E ≃ₗ[K] F) := {
    toFun := fun f => f.val.linearEquivOfInjective f.prop (hE.trans hF.symm)
    invFun := fun f => ⟨f.toLinearMap, f.injective⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => LinearEquiv.ext fun _ => rfl }
  let g : (E ≃ₗ[K] F) ≃ ((Fin d → K) ≃ₗ[K] (Fin d → K)) := {
    toFun := fun f => (b.symm.trans f).trans c
    invFun := fun f => (b.trans f).trans c.symm
    left_inv := fun _ => LinearEquiv.ext fun _ => by simp
    right_inv := fun _ => LinearEquiv.ext fun _ => by simp }
  let h := (Matrix.GeneralLinearGroup.toLin (R := K) (n := Fin d)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin d → K))
  exact Nat.card_congr ((e.trans g).trans h.toEquiv.symm)

end Submodule.CommonComplementCount

namespace Submodule

open Module CommonComplementCount

/-- **Common complements of two subspaces over a finite field.** Let $U,W$ be $k$-dimensional
subspaces of an $n$-dimensional vector space over a field of order $q$. Put
$d=k-\dim(U\cap W)$. The number of subspaces complementary to both $U$ and $W$ is

$$q^{k(n-k)-d^2}\,|\mathrm{GL}_d(q)|.$$

For $U=W$ this gives $q^{k(n-k)}$. The ambient space need not equal $U+W$.
More generally, the identity holds over any field if every cardinality in the formula is
interpreted as a natural number, with infinite sets assigned zero.

Source: A. Gruica and A. Ravagnani, *Common Complements of Linear Subspaces and the
Sparseness of MRD Codes*, SIAM Journal on Applied Algebra and Geometry 6 (2022), no. 2,
79–110, [DOI](https://doi.org/10.1137/21M1428947), read in
[arXiv:2011.02993v2](https://arxiv.org/pdf/2011.02993v2), Notation 2.1, (2.1), and
Theorem 2.2, p. 5, and its proof, (2.4), p. 7. Their theorem counts subspaces meeting both
nontrivially; common complements are the positive inclusion–exclusion term in (2.4).
The displayed group-order form is derived here, including ambient dimensions below three. -/
public theorem natCard_common_complements (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (U W : Submodule K V) (hk : finrank K U = finrank K W) :
    let n := finrank K V
    let k := finrank K U
    let d := k - finrank K (U ⊓ W : Submodule K V)
    Nat.card {C : Submodule K V // IsCompl U C ∧ IsCompl W C} =
      (Nat.card K) ^ (k * (n - k) - d ^ 2) * Nat.card (GL (Fin d) K) := by
  classical
  let n := finrank K V
  let k := finrank K U
  let I := U ⊓ W
  let d := k - finrank K I
  obtain ⟨B, hIB, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show I ≤ W from inf_le_right)
  have hBW : B ≤ W := hs ▸ le_sup_right
  have hUB : Disjoint U B := Submodule.disjoint_def.mpr fun x xu xb =>
    Submodule.disjoint_def.mp hIB x ⟨xu, hBW xb⟩ xb
  obtain ⟨C, hBC, hCU⟩ := hUB.symm.exists_isCompl
  have hC : finrank K C = n - k := by
    have h := Submodule.finrank_add_eq_of_isCompl hCU
    dsimp only [n, k]; omega
  have hB : finrank K B = d := by
    have h := I.finrank_sup_add_finrank_inf_eq B
    rw [hs, hIB.eq_bot, finrank_bot, add_zero] at h
    dsimp only [k, d]; omega
  let Q := U ⧸ W.submoduleOf U
  have hQ : finrank K Q = d := by
    have h := (W.submoduleOf U).finrank_quotient_add_finrank
    rw [(W.submoduleOfEquivInf U).finrank_eq] at h
    dsimp only [Q, d, k, I]; omega
  let L := block U W hBC
  have hL : Function.Surjective L := block_surjective U W hBC
  have hker : finrank K L.ker = k * (n - k) - d ^ 2 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_linearMap,
      Module.finrank_linearMap, hC, hB, hQ] at h
    change d * d + finrank K L.ker = (n - k) * k at h
    rw [pow_two, mul_comm k]; omega
  rw [graph_count hCU.symm hk hBW hBC hs,
    card_condition L hL (fun g => Function.Injective g),
    Module.natCard_eq_pow_finrank (K := K) (V := L.ker), hker,
    card_injections K B Q d hB hQ]

end Submodule
