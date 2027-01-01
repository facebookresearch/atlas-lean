/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Brauer projection for arbitrary two-subgroups

An invariant weight contributes only on fixed points in characteristic two. Applying
this to the convolution defining a product proves multiplicativity even on elements
invariant only under the chosen subgroup.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MulAction Subgroup MonoidAlgebra

private theorem sum_zero_off_fixed {P X k : Type*} [Group P] [Fintype X] [MulAction P X]
    [Field k] [Finite k] [CharP k 2] (hP : IsPGroup 2 P) (f : X → k)
    (hi : ∀ p : P, ∀ x, f (p • x) = f x) (hz : ∀ x ∈ fixedPoints P X, f x = 0) :
    ∑ x, f x = 0 := by
  classical
  let instk : Fintype k := Fintype.ofFinite k
  change ∑ x, id (f x) = 0
  rw [← Fintype.sum_fiberwise' f id]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c = 0
  · simp [hc]
  let Y := {x : X // f x = c}
  let instAct : MulAction P Y :=
    { smul := fun p x ↦ ⟨p • x.val, (hi p x.val).trans x.property⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ _)
      mul_smul := fun p q x ↦ Subtype.ext (mul_smul p q x.val) }
  have hem : IsEmpty (fixedPoints P Y) := ⟨fun x ↦ hc (x.val.property.symm.trans <|
    hz _ fun p ↦ congrArg Subtype.val (x.property p))⟩
  have hdiv : 2 ∣ Nat.card Y := Nat.modEq_zero_iff_dvd.mp (by
    simpa using hP.card_modEq_card_fixedPoints Y)
  simp only [Finset.sum_const, Finset.card_univ, id_eq, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_eq_zero_of_left ((CharP.cast_eq_zero_iff k 2 (Nat.card Y)).mpr hdiv) _

variable {G k : Type*} [Group G] [Field k]

/-- **Brauer coefficient projection.** For a subgroup $P$ of $G$ and $a\in k[G]$, keep the
coefficients on $C_G(P)$ and replace all other coefficients with zero. The output is viewed
in the same ambient group algebra.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.1))][dade1971blocknotes]. -/
@[expose] public noncomputable def brauerCut (P : Subgroup G) (a : MonoidAlgebra k G) :
    MonoidAlgebra k G := by
  classical exact ofCoeff (a.coeff.filter (· ∈ centralizer (P : Set G)))

private theorem fixed_conj_iff {P : Subgroup G} {g : G} :
    (∀ p : P, MulAut.conj p.val g = g) ↔ g ∈ centralizer (P : Set G) := by
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, Subtype.forall,
    SetLike.mem_coe]

open Classical in
private theorem cut_sum [Fintype G] [Finite k] [CharP k 2] (P : Subgroup G) (hP : IsPGroup 2 P)
    (f : G → k) (hi : ∀ p : P, ∀ g : G, f (MulAut.conj p.val g) = f g) :
    ∑ g, f g = ∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ centralizer (P : Set G)), f g := by
  classical
  let instAct : MulAction P G := MulAction.compHom G (ConjAct.toConjAct.toMonoidHom.comp P.subtype)
  let C := centralizer (P : Set G)
  have herr := sum_zero_off_fixed (X := G) hP (fun x ↦ if x ∈ C then 0 else f x)
    (fun p x ↦ ?_) (fun x hx ↦ ?_)
  · have hsv : (∑ g ∈ Finset.univ.filter (fun x ↦ x ∉ C), f g) = 0 := by
      simpa only [Finset.sum_filter, ite_not] using herr
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun x ↦ x ∈ C) f, hsv, add_zero]
  · have hiff : (p • x : G) ∈ C ↔ x ∈ C := by
      change MulAut.conj p.val x ∈ C ↔ x ∈ C
      constructor
      · intro h
        have he := (MulAut.conj p.val).injective ((fixed_conj_iff.mpr h) p)
        rwa [← he]
      · intro h
        rwa [(fixed_conj_iff.mpr h) p]
    simp only [hiff, show f (p • x) = f x from hi p x]
  · rw [ite_eq_left (fixed_conj_iff.mp (fun p ↦ hx p))]

/-- **Brauer projection is multiplicative on invariant elements.** Let $P$ be a $2$-subgroup
of a finite group $G$, and let $k$ be a finite field of characteristic two. For elements
$a,b\in k[G]$ whose coefficients are invariant under conjugation by $P$, projection of
$ab$ to the terms in $C_G(P)$ is the product of the projections of $a$ and $b$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Proposition 13.2, (13.3))][dade1971blocknotes]. -/
public theorem brauerCut_mul [Finite G] [Finite k] [CharP k 2] {P : Subgroup G} (hP : IsPGroup 2 P)
    {a b : MonoidAlgebra k G} (ha : ∀ p : P, ∀ g, a.coeff (MulAut.conj p.val g) = a.coeff g)
    (hb : ∀ p : P, ∀ g, b.coeff (MulAut.conj p.val g) = b.coeff g) :
    brauerCut P (a * b) = brauerCut P a * brauerCut P b := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let C := centralizer (P : Set G)
  have hcut (v : MonoidAlgebra k G) (x : G) :
      (brauerCut P v).coeff x = if x ∈ C then v.coeff x else 0 := by rfl
  ext g
  rw [hcut, coeff_mul_apply_left, coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  by_cases hg : g ∈ C
  · rw [ite_eq_left hg, cut_sum P hP (fun x ↦ a.coeff x * b.coeff (x⁻¹ * g)) (fun p x ↦ ?_),
      Finset.sum_filter]
    · apply Finset.sum_congr rfl
      intro x _
      change (if x ∈ C then _ else _) = _
      by_cases hx : x ∈ C
      · simp only [hcut, ite_eq_left hx, ite_eq_left (C.mul_mem (C.inv_mem hx) hg)]
      · simp [hcut, hx]
    · rw [ha]
      have he := (fixed_conj_iff.mpr hg) p
      have h := hb p (x⁻¹ * g)
      rw [map_mul, map_inv, he] at h
      rw [h]
  · rw [ite_eq_right hg]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ C
    · have hnx : x⁻¹ * g ∉ C := fun h ↦ hg (by simpa using C.mul_mem hx h)
      simp [hcut, hnx]
    · simp [hcut, hx]

/-- **Augmentation preserved by Brauer projection.** Let $P$ be a $2$-subgroup of a finite
group $G$ and $k$ a finite field of characteristic two. For $a\in k[G]$ with coefficients
constant on $P$-conjugacy orbits, the sum of its coefficients equals the sum retained on
$C_G(P)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, proof of Proposition 13.15)][dade1971blocknotes]. -/
public theorem augmentation_brauerCut [Finite G] [Finite k] [CharP k 2] {P : Subgroup G}
    (hP : IsPGroup 2 P) (a : MonoidAlgebra k G)
    (ha : ∀ p : P, ∀ g, a.coeff (MulAut.conj p.val g) = a.coeff g) :
    lift k k G 1 (brauerCut P a) = lift k k G 1 a := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  have hs := cut_sum P hP a.coeff ha
  rw [Finset.sum_filter] at hs
  simpa [lift_apply, Finsupp.sum_fintype, brauerCut, Finsupp.filter_apply] using hs.symm

end MathlibExt.GroupTheory.GlaubermanZStar
