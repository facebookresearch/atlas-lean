/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Projective covers of the trivial module and Hall subgroups

`projectiveCoverDimensionImpliesHall` states that a finite group `G` of order `p^α m`, with `p`
prime and `p ∤ m`, has a Hall `p'`-subgroup whenever the indecomposable projective module of the
trivial representation over an algebraically closed field `k` of characteristic `p` has
`k`-dimension `p^α`. `projectiveCoverDimensionImpliesHall_refuted` disproves this statement.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.50 (A. I.
Saksonov) (not read; unverified). UnsolvedMath record UM-00700199 (`KOU-3.50`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

## Formalization notes

`G` is finite. The projective indecomposable module of the trivial representation is `kG e` for a
primitive idempotent `e` of `kG` (the only idempotents `f` with `f e = f = e f` are `0` and `e`)
with augmentation `ε(e) = 1`, `ε = MonoidAlgebra.lift k k G 1`; its dimension is the `finrank` of
the range of right multiplication by `e` (`LinearMap.mulRight k e`). A Hall `p'`-subgroup is a
subgroup of order `m`.

## The counterexample

`G = GL₃(𝔽₂) ⋊ C₂`, where `C₂` acts by the inverse-transpose automorphism; this group of order
`336 = 7 · 48` is isomorphic to `PGL₂(7)`. It acts on the 14 points and lines of the Fano plane,
the generator of `C₂` swapping points and lines. Take `p = 7`, `α = 1`, `m = 48` and `k` the
algebraic closure of `𝔽₇`. The element `e` of `kG` whose coefficient at `g` is a `G`-invariant
`𝔽₇`-valued incidence kernel evaluated at `g` applied to a fixed point and at that point is a
primitive idempotent of augmentation `1`, and `kG e` has dimension `7`. A subgroup `H` of order
`48` would have index `7`. The fourth power of an element of order `8` then acts trivially on the
cosets of `H`, so it and its conjugates lie in the normal core of `H`. One such product of three
conjugates is an element of order `7`, which contradicts `7 ∤ 48`. So `G` has no Hall
`7'`-subgroup.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TrivialModuleProjectiveCoverHallKourovka3Problem50Wanted

/-- Kourovka 3.50 (A. I. Saksonov): let `G` be a finite group of order `p^α m` with `p` prime and
`p ∤ m`, and let `k` be an algebraically closed field of characteristic `p`. If the indecomposable
projective `kG`-module of the trivial representation, `kG e` for a primitive idempotent `e` of `kG`
with augmentation `ε(e) = 1`, has `k`-dimension `p^α`, then `G` has a Hall `p'`-subgroup (a
subgroup of order `m`). -/
def projectiveCoverDimensionImpliesHall : Prop :=
  ∀ (p α m : ℕ) (G : Type) [Group G] [Finite G] (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
    p.Prime → Nat.card G = p ^ α * m → Nat.Coprime p m →
    (∃ e : MonoidAlgebra k G, IsIdempotentElem e ∧
      (∀ f : MonoidAlgebra k G, IsIdempotentElem f → f * e = f → e * f = f → f = 0 ∨ f = e) ∧
      MonoidAlgebra.lift k k G 1 e = 1 ∧
      Module.finrank k (LinearMap.range (LinearMap.mulRight k e)) = p ^ α) →
    ∃ H : Subgroup G, Nat.card H = m

section Helpers

-- Finite computations unfold the enumerations and matrix operations of the Fano group.
set_option maxRecDepth 4096

open Matrix MonoidAlgebra
open scoped BigOperators Matrix

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev BinaryMatrix := Matrix (Fin 3) (Fin 3) (ZMod 2)
private abbrev BinaryGL := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)
private abbrev Parity := Multiplicative (ZMod 2)

private def dual : MulAut BinaryGL where
  toFun a := (GeneralLinearGroup.transposeMulEquiv (Fin 3) a⁻¹).unop
  invFun a := (GeneralLinearGroup.transposeMulEquiv (Fin 3) a⁻¹).unop
  left_inv a := by
    dsimp
    rw [← MulOpposite.unop_inv, ← map_inv, inv_inv]
    exact Units.ext (transpose_transpose _)
  right_inv a := by
    dsimp
    rw [← MulOpposite.unop_inv, ← map_inv, inv_inv]
    exact Units.ext (transpose_transpose _)
  map_mul' a b := by
    rw [_root_.mul_inv_rev, map_mul, MulOpposite.unop_mul]

private def flipParity : Parity := Multiplicative.ofAdd 1

private lemma parity_cases (a : Parity) : a = 1 ∨ a = flipParity := by decide +revert

private lemma flipParity_ne_one : flipParity ≠ 1 := by decide

private def dualAction : Parity →* MulAut BinaryGL where
  toFun a := if a = 1 then 1 else dual
  map_one' := by simp
  map_mul' a b := by
    rcases parity_cases a with rfl | rfl <;> rcases parity_cases b with rfl | rfl
    · simp
    · simp
    · simp
    · have hd : (flipParity : Parity) * flipParity = 1 := by decide
      have hn : (flipParity : Parity) ≠ 1 := by decide
      rw [hd, ite_eq_left rfl, ite_eq_right hn]
      apply DFunLike.ext
      intro x
      exact (dual.left_inv x).symm

private abbrev FanoGroup := BinaryGL ⋊[dualAction] Parity

private def binaryGLEquiv : {a : BinaryMatrix // a.det ≠ 0} ≃ BinaryGL where
  toFun a := GeneralLinearGroup.mkOfDetNeZero a.1 a.2
  invFun a := ⟨a.val, a.det_ne_zero⟩
  left_inv _ := rfl
  right_inv _ := Units.ext rfl

private local instance : Fintype BinaryGL := Fintype.ofEquiv _ binaryGLEquiv
private local instance : Fintype FanoGroup := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private lemma fano_card : Nat.card FanoGroup = 336 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Matrix.card_GL_field (n := 3) (𝔽 := ZMod 2)]
  have hc : Nat.card Parity = 2 := Nat.card_zmod 2
  rw [hc, show Fintype.card (ZMod 2) = 2 by decide]
  decide

private abbrev BinaryVector := Fin 3 → ZMod 2
private abbrev FanoVector := {v : BinaryVector // v ≠ 0}
private abbrev FanoObject := Parity × FanoVector

private def vecPerm (a : BinaryGL) : Equiv.Perm FanoVector where
  toFun v := ⟨a.val *ᵥ v.val, fun h ↦ v.prop <|
    (mulVec_injective_of_isUnit a.isUnit) (h.trans (mulVec_zero _).symm)⟩
  invFun v := ⟨a.inv *ᵥ v.val, fun h ↦ v.prop <|
    (mulVec_injective_of_isUnit a⁻¹.isUnit) (h.trans (mulVec_zero _).symm)⟩
  left_inv v := Subtype.ext (by
    change a.inv *ᵥ (a.val *ᵥ v.val) = v.val
    rw [mulVec_mulVec, a.inv_val, one_mulVec])
  right_inv v := Subtype.ext (by
    change a.val *ᵥ (a.inv *ᵥ v.val) = v.val
    rw [mulVec_mulVec, a.val_inv, one_mulVec])

private def properAction : BinaryGL →* Equiv.Perm FanoObject where
  toFun a := Equiv.prodCongrRight fun b ↦ vecPerm (dualAction b a)
  map_one' := by
    apply Equiv.ext
    rintro ⟨b, v⟩
    change (b, vecPerm (dualAction b 1) v) = (b, v)
    rw [map_one]
    apply Prod.ext (x := (b, vecPerm 1 v)) (y := (b, v)) rfl
    apply Subtype.ext
    change (1 : BinaryMatrix) *ᵥ v.val = v.val
    exact one_mulVec v.val
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨t, v⟩
    change (t, vecPerm (dualAction t (a * b)) v) =
      (t, vecPerm (dualAction t a) (vecPerm (dualAction t b) v))
    simp only [map_mul, Prod.mk.injEq, true_and]
    apply Subtype.ext
    exact (mulVec_mulVec v.val (dualAction t a).val (dualAction t b).val).symm

private def swapAction : Parity →* Equiv.Perm FanoObject where
  toFun b := Equiv.prodCongr (Equiv.mulLeft b) (Equiv.refl FanoVector)
  map_one' := by ext x <;> simp
  map_mul' a b := by ext x <;> simp [mul_assoc]

private def fanoAction : FanoGroup →* Equiv.Perm FanoObject :=
  SemidirectProduct.lift properAction swapAction (by
    intro b
    apply MonoidHom.ext
    intro a
    apply Equiv.ext
    intro x
    rcases x with ⟨t, v⟩
    change (t, vecPerm (dualAction t (dualAction b a)) v) =
      (b * (b⁻¹ * t), vecPerm (dualAction (b⁻¹ * t) a) v)
    have hb : b⁻¹ = b := by
      rcases parity_cases b with rfl | rfl
      · simp
      · decide
    rw [mul_inv_cancel_left, hb, mul_comm b t, map_mul]
    rfl)

private def origin : FanoObject := (1, ⟨![1, 0, 0], by decide⟩)

private def singer : FanoGroup :=
  ⟨⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0],
    by decide, by decide⟩, 1⟩

private def flip : FanoGroup := ⟨1, flipParity⟩

private def orbitPoint (g : FanoGroup) : FanoObject := fanoAction g origin

set_option maxHeartbeats 1000000 in
-- The finite computation unfolds matrix operations.
private lemma singer_pow : singer ^ 7 = 1 := by
  apply SemidirectProduct.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    change (singer ^ 7).left.val i j = (1 : BinaryMatrix) i j
    fin_cases i <;> fin_cases j <;> decide
  · change (singer ^ 7).right = 1
    have h : SemidirectProduct.rightHom singer = 1 := rfl
    change SemidirectProduct.rightHom (singer ^ 7) = 1
    rw [map_pow, h, one_pow]

set_option maxHeartbeats 3000000 in
-- The check enumerates the seven powers of the generator.
private lemma orbit_bijective :
    Function.Bijective (fun i : Fin 7 ↦ (orbitPoint (singer ^ i.val)).2) := by
  constructor
  · intro i j
    exact (by decide : ∀ i j : Fin 7,
      (orbitPoint (singer ^ i.val)).2 = (orbitPoint (singer ^ j.val)).2 → i = j) i j
  · intro v
    exact (by decide : ∀ v : FanoVector,
      ∃ i : Fin 7, (orbitPoint (singer ^ i.val)).2 = v) v

set_option maxHeartbeats 1000000 in
-- The finite computation unfolds matrix operations.
private lemma orbitPoint_even (i : Fin 7) : (orbitPoint (singer ^ i.val)).1 = 1 := by
  exact (by decide : ∀ i : Fin 7, (orbitPoint (singer ^ i.val)).1 = 1) i

private lemma orbitPoint_surjective : Function.Surjective orbitPoint := by
  rintro ⟨b, v⟩
  obtain ⟨i, hi⟩ := orbit_bijective.2 v
  have h : orbitPoint (singer ^ i.val) = (1, v) := Prod.ext (orbitPoint_even i) hi
  rcases parity_cases b with rfl | rfl
  · exact ⟨_, h⟩
  · refine ⟨flip * singer ^ i.val, ?_⟩
    rw [orbitPoint, map_mul]
    change fanoAction flip (orbitPoint (singer ^ i.val)) = _
    rw [h]
    simp [fanoAction, flip, SemidirectProduct.lift, properAction, swapAction, vecPerm]

/-- One twenty-fourth of the projection on the permutation module on points and lines.
The projection has diagonal blocks `I / 2` and off-diagonal blocks `B / 2`, where `B` has
entry `3` on incident pairs and `5` elsewhere. Incidence is the vanishing of the binary dot
product. The scaling accounts for the twenty-four group elements over each orbit point. -/
private def kernel (x y : FanoObject) : ZMod 7 :=
  if x.1 = y.1 then
    if x.2 = y.2 then 6 else 0
  else if x.2.val ⬝ᵥ y.2.val = 0 then 4 else 2

private lemma dual_pairing (a : BinaryGL) (v w : BinaryVector) :
    (a.val *ᵥ v) ⬝ᵥ ((dual a).val *ᵥ w) = v ⬝ᵥ w := by
  change (a.val *ᵥ v) ⬝ᵥ (a.invᵀ *ᵥ w) = _
  rw [dotProduct_transpose_mulVec, mulVec_mulVec, a.inv_val, one_mulVec, dotProduct_comm]

private lemma kernel_proper (a : BinaryGL) (x y : FanoObject) :
    kernel (properAction a x) (properAction a y) = kernel x y := by
  rcases x with ⟨b, v⟩
  rcases y with ⟨c, w⟩
  change kernel (b, vecPerm (dualAction b a) v) (c, vecPerm (dualAction c a) w) = _
  by_cases h : b = c
  · subst c
    simp [kernel, (vecPerm (dualAction b a)).injective.eq_iff]
  · rcases parity_cases b with rfl | rfl <;> rcases parity_cases c with rfl | rfl
    · exact (h rfl).elim
    · simpa [kernel, h, dualAction, flipParity_ne_one, vecPerm] using congrArg
        (fun z : ZMod 2 ↦ if z = 0 then (4 : ZMod 7) else 2) (dual_pairing a v.val w.val)
    · simpa [kernel, h, dualAction, flipParity_ne_one, vecPerm, dotProduct_comm] using congrArg
        (fun z : ZMod 2 ↦ if z = 0 then (4 : ZMod 7) else 2) (dual_pairing a w.val v.val)
    · exact (h rfl).elim

private lemma kernel_invariant (g : FanoGroup) (x y : FanoObject) :
    kernel (fanoAction g x) (fanoAction g y) = kernel x y := by
  rcases g with ⟨a, b⟩
  rcases x with ⟨c, v⟩
  rcases y with ⟨d, w⟩
  change kernel (properAction a (b * c, v)) (properAction a (b * d, w)) =
    kernel (c, v) (d, w)
  rw [kernel_proper]
  simp [kernel]

set_option maxHeartbeats 2000000 in
-- The check sums the projection coefficients on fourteen objects.
private lemma kernel_projection (x : FanoObject) :
    (24 : ZMod 7) * (∑ z : FanoObject, kernel z origin * kernel x z) = kernel x origin := by
  decide +revert

private lemma kernel_augmentation :
    (24 : ZMod 7) * (∑ z : FanoObject, kernel z origin) = 1 := by decide

set_option maxHeartbeats 4000000 in
-- The check compares the projection columns on all pairs of objects.
private lemma kernel_span (x y : FanoObject) :
    (∑ v : FanoVector, (6 * kernel (1, v) y) * kernel x (1, v)) = kernel x y := by
  decide +revert

private lemma orbitPoint_mul (g h : FanoGroup) :
    orbitPoint (g * h) = fanoAction g (orbitPoint h) := by
  simp [orbitPoint, Equiv.Perm.mul_apply]

private lemma fiber_card (x : FanoObject) :
    (Finset.univ.filter (fun g : FanoGroup ↦ orbitPoint g = x)).card = 24 := by
  let n := (Finset.univ.filter (fun g : FanoGroup ↦ orbitPoint g = origin)).card
  have hn (y : FanoObject) :
      (Finset.univ.filter (fun g : FanoGroup ↦ orbitPoint g = y)).card = n := by
    obtain ⟨a, ha⟩ := orbitPoint_surjective y
    apply Finset.card_bij' (fun g _ ↦ a⁻¹ * g) (fun g _ ↦ a * g)
    · intro g hg
      have he := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [orbitPoint_mul, he, ← ha, ← orbitPoint_mul, inv_mul_cancel]
      exact (by simp [orbitPoint])
    · intro g hg
      have he := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitPoint_mul a g).trans (he ▸ ha)⟩
    · intro g _
      simp
    · intro g _
      simp
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset FanoGroup)
    (Finset.univ : Finset FanoObject) orbitPoint (fun _ ↦ (1 : ℕ))
  have hu : Finset.univ.filter (fun g : FanoGroup ↦ orbitPoint g ∈ Finset.univ) =
      Finset.univ := by simp
  rw [hu] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hn,
    Finset.card_univ] at h
  have hG : Fintype.card FanoGroup = 336 := Nat.card_eq_fintype_card.symm.trans fano_card
  have hX : Fintype.card FanoObject = 14 := by decide
  rw [hG, hX] at h
  have hn' : 14 * n = 336 := h
  exact (hn x).trans (by omega)

private lemma sum_orbit {R : Type*} [CommSemiring R] (f : FanoObject → R) :
    (∑ g : FanoGroup, f (orbitPoint g)) = 24 * ∑ x : FanoObject, f x := by
  rw [Finset.mul_sum]
  symm
  convert Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset FanoGroup)
    (Finset.univ : Finset FanoObject) orbitPoint (fun g ↦ f (orbitPoint g)) using 1
  · apply Finset.sum_congr rfl
    intro x _
    calc
      _ = ∑ g ∈ Finset.univ.filter (fun g : FanoGroup ↦ orbitPoint g = x), f x := by
        simp [fiber_card, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  · simp

private def orderEight : FanoGroup :=
  ⟨⟨!![1, 0, 1; 0, 1, 1; 0, 0, 1], !![1, 0, 1; 0, 1, 1; 0, 0, 1],
    by decide, by decide⟩, flipParity⟩

private def firstConjugator : FanoGroup :=
  ⟨⟨!![0, 1, 0; 1, 1, 0; 0, 0, 1], !![1, 1, 0; 1, 0, 0; 0, 0, 1],
    by decide, by decide⟩, 1⟩

private def secondConjugator : FanoGroup :=
  ⟨⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0],
    by decide, by decide⟩, 1⟩

set_option maxHeartbeats 2000000 in
-- The calculation unfolds eight multiplications in the semidirect product.
private lemma orderEight_pow : orderEight ^ 8 = 1 := by
  apply SemidirectProduct.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    change (orderEight ^ 8).left.val i j = (1 : BinaryMatrix) i j
    fin_cases i <;> fin_cases j <;> decide
  · change SemidirectProduct.rightHom (orderEight ^ 8) = 1
    rw [map_pow]
    change flipParity ^ 8 = 1
    decide

set_option maxHeartbeats 4000000 in
-- The matrix identity expresses the Singer element as three conjugate involutions.
private lemma singer_conjugates :
    singer = orderEight ^ 4 *
      (firstConjugator * orderEight ^ 4 * firstConjugator⁻¹) *
      (secondConjugator * orderEight ^ 4 * secondConjugator⁻¹) := by
  apply SemidirectProduct.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · decide

private lemma perm_pow_four {X : Type*} [Fintype X]
    (hX : Fintype.card X = 7) (σ : Equiv.Perm X) (h : σ ^ 8 = 1) : σ ^ 4 = 1 := by
  classical
  rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
  intro n hn
  have hd := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h)
  have hl := (Multiset.le_sum_of_mem hn).trans (σ.sum_cycleType_le)
  rw [hX] at hl
  exact (by decide : ∀ n : Fin 8, n.val ∣ 8 → n.val ∣ 4) ⟨n, by omega⟩ hd

private lemma no_hall (H : Subgroup FanoGroup) (hH : Nat.card H = 48) : False := by
  classical
  let := Fintype.ofFinite (FanoGroup ⧸ H)
  have hindex : H.index = 7 := by rw [Subgroup.index_eq_card_div, fano_card, hH]
  let π := MulAction.toPermHom FanoGroup (FanoGroup ⧸ H)
  have hcard : Fintype.card (FanoGroup ⧸ H) = 7 :=
    Nat.card_eq_fintype_card.symm.trans hindex
  -- The coset action kills the fourth power and therefore all of its conjugates.
  have h4 : π (orderEight ^ 4) = 1 := by
    rw [map_pow]
    apply perm_pow_four hcard
    rw [← map_pow, orderEight_pow, map_one]
  have hs : singer ∈ H := H.normalCore_le (by
    rw [H.normalCore_eq_ker, MonoidHom.mem_ker]
    change π singer = 1
    rw [singer_conjugates]
    simp [h4])
  have hn : singer ≠ 1 := by
    intro h
    have he : (orbitPoint (singer ^ (1 : Fin 7).val)).2 =
        (orbitPoint (singer ^ (0 : Fin 7).val)).2 := by simp [h]
    exact (by decide : (1 : Fin 7) ≠ 0) (orbit_bijective.1 he)
  have hdiv := H.orderOf_dvd_natCard hs
  rw [orderOf_eq_prime singer_pow hn, hH] at hdiv
  exact (by decide : ¬7 ∣ 48) hdiv

variable (k : Type) [Field k] [CharP k 7]

private def scalar : ZMod 7 →+* k := ZMod.castHom dvd_rfl k

private noncomputable def column (x : FanoObject) : MonoidAlgebra k FanoGroup :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ scalar k (kernel (orbitPoint g) x))

private lemma column_coeff (x : FanoObject) (g : FanoGroup) :
    (column k x).coeff g = scalar k (kernel (orbitPoint g) x) := by
  simp [column]

private lemma translate_column (g : FanoGroup) :
    single g 1 * column k origin = column k (orbitPoint g) := by
  ext h
  rw [coeff_single_mul_apply, one_mul, column_coeff, column_coeff]
  congr 1
  have hv := kernel_invariant g (orbitPoint (g⁻¹ * h)) origin
  rw [← orbitPoint_mul, mul_inv_cancel_left] at hv
  exact hv.symm

private lemma column_mul (a : MonoidAlgebra k FanoGroup) :
    a * column k origin = ∑ g : FanoGroup, a.coeff g • column k (orbitPoint g) := by
  classical
  have ha : (∑ g : FanoGroup, MonoidAlgebra.single g (a.coeff g)) = a := by
    ext g
    simp
  conv_lhs => rw [← ha, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = (a.coeff g • single g 1) * column k origin := by simp
    _ = _ := by rw [smul_mul_assoc, translate_column]

private lemma column_idempotent : IsIdempotentElem (column k origin) := by
  change column k origin * column k origin = column k origin
  ext g
  rw [column_mul]
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, column_coeff, smul_eq_mul,
    ← map_mul, ← map_sum]
  rw [sum_orbit (fun x ↦ kernel x origin * kernel (orbitPoint g) x)]
  exact congrArg (scalar k) (kernel_projection (orbitPoint g))

private lemma column_augmentation :
    lift k k FanoGroup 1 (column k origin) = 1 := by
  rw [lift_apply, Finsupp.sum_fintype]
  · simp only [MonoidHom.one_apply, smul_eq_mul, mul_one, column_coeff, ← map_sum]
    rw [sum_orbit (fun x ↦ kernel x origin), kernel_augmentation, map_one]
  · intro g
    exact zero_smul k ((1 : FanoGroup →* k) g)

private noncomputable def evenColumn (v : FanoVector) : MonoidAlgebra k FanoGroup :=
  column k (1, v)

private lemma range_column :
    LinearMap.range (LinearMap.mulRight k (column k origin)) =
      Submodule.span k (Set.range (evenColumn k)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a, rfl⟩
    change a * column k origin ∈ _
    rw [column_mul]
    apply Submodule.sum_mem
    intro g _
    apply Submodule.smul_mem
    apply (Submodule.mem_span_range_iff_exists_fun k).mpr
    refine ⟨fun v ↦ scalar k (6 * kernel (1, v) (orbitPoint g)), ?_⟩
    ext h
    simp only [evenColumn, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, column_coeff,
      smul_eq_mul, ← map_mul, ← map_sum]
    exact congrArg (scalar k) (kernel_span (orbitPoint h) (orbitPoint g))
  · rintro _ ⟨v, rfl⟩
    obtain ⟨g, hg⟩ := orbitPoint_surjective (1, v)
    refine ⟨single g 1, ?_⟩
    change single g 1 * column k origin = column k (1, v)
    rw [translate_column, hg]

private lemma evenColumn_independent : LinearIndependent k (evenColumn k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  obtain ⟨g, hg⟩ := orbitPoint_surjective (1, v)
  have hv := congrArg (fun a : MonoidAlgebra k FanoGroup ↦ a.coeff g) hc
  simp only [evenColumn, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, coeff_zero,
    Finsupp.zero_apply, column_coeff, hg, smul_eq_mul] at hv
  rw [Finset.sum_eq_single v] at hv
  · have hn : scalar k (6 : ZMod 7) ≠ 0 := by
      simpa only [map_zero] using (scalar k).injective.ne (by decide : (6 : ZMod 7) ≠ 0)
    have hq : kernel (1, v) (1, v) = 6 := by simp [kernel]
    rw [hq] at hv
    exact (mul_eq_zero.mp hv).resolve_right hn
  · intro w _ hw
    simp [kernel, Ne.symm hw]
  · simp

private lemma column_dimension : Module.finrank k
    (LinearMap.range (LinearMap.mulRight k (column k origin))) = 7 := by
  rw [range_column, finrank_span_eq_card (evenColumn_independent k)]
  decide

private lemma cyclic_sum_pow (c : Fin 7 → k) :
    (∑ i : Fin 7, c i • of k FanoGroup (singer ^ i.val)) ^ 7 =
      (∑ i : Fin 7, c i ^ 7) • (1 : MonoidAlgebra k FanoGroup) := by
  classical
  have : CharP (MonoidAlgebra k FanoGroup) 7 :=
    charP_of_injective_algebraMap (algebraMap k (MonoidAlgebra k FanoGroup)).injective 7
  let u : Fin 7 → MonoidAlgebra k FanoGroup := fun i ↦ c i • of k FanoGroup (singer ^ i.val)
  have hcomm (i j : Fin 7) : Commute (u i) (u j) := by
    apply Commute.smul_left
    apply Commute.smul_right
    exact (Commute.pow_pow (Commute.refl singer) _ _).map (of k FanoGroup)
  have hp (i : Fin 7) : u i ^ 7 = c i ^ 7 • (1 : MonoidAlgebra k FanoGroup) := by
    dsimp [u]
    rw [smul_pow, ← map_pow, pow_right_comm, singer_pow, one_pow, map_one]
  have hsum (t : Finset (Fin 7)) : (∑ i ∈ t, u i) ^ 7 = ∑ i ∈ t, u i ^ 7 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      rw [add_pow_char_of_commute (p := 7) (Commute.sum_right t u _ fun j _ ↦ hcomm i j), ih]
  change (∑ i, u i) ^ 7 = _
  rw [hsum]
  simp_rw [hp, Finset.sum_smul]

-- The seven translates by powers of the Singer element span the ideal.
-- Taking seventh powers then forces every subordinate idempotent to be a scalar multiple.
private lemma column_primitive (f : MonoidAlgebra k FanoGroup) (hf : IsIdempotentElem f)
    (hfe : f * column k origin = f) (hef : column k origin * f = f) :
    f = 0 ∨ f = column k origin := by
  classical
  let e := column k origin
  have hmem : f ∈ LinearMap.range (LinearMap.mulRight k e) := ⟨f, hfe⟩
  rw [show e = column k origin from rfl, range_column] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
  let v : Fin 7 ≃ FanoVector := Equiv.ofBijective _ orbit_bijective
  have hv (i : Fin 7) : orbitPoint (singer ^ i.val) = (1, v i) :=
    Prod.ext (orbitPoint_even i) rfl
  let a : MonoidAlgebra k FanoGroup := ∑ i : Fin 7, c (v i) • of k FanoGroup (singer ^ i.val)
  have ha : a * e = f := by
    dsimp [a]
    rw [Finset.sum_mul, ← hc, ← v.sum_comp]
    simp only [smul_mul_assoc, MonoidAlgebra.of_apply, e, translate_column, hv, evenColumn]
  have hpow (n : ℕ) : f ^ n * e = a ^ n * e := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        f ^ (n + 1) * e = f ^ n * f := by rw [pow_succ, mul_assoc, hfe]
        _ = (f ^ n * e) * f := by rw [mul_assoc, hef]
        _ = a ^ (n + 1) * e := by rw [ih, mul_assoc, hef, ← ha, ← mul_assoc, ← pow_succ]
  have hscalar : f = (∑ i : Fin 7, c (v i) ^ 7) • e := by
    have hp := hpow 7
    rw [hf.pow_eq (by decide), hfe, show a ^ 7 = _ from cyclic_sum_pow k (c ∘ v),
      smul_mul_assoc, one_mul] at hp
    exact hp
  let r : k := ∑ i : Fin 7, c (v i) ^ 7
  have hr : IsIdempotentElem r := by
    have h := hf.map (lift k k FanoGroup 1)
    rwa [hscalar, map_smul, column_augmentation, smul_eq_mul, mul_one] at h
  rcases hr.eq_zero_or_one with h | h
  · exact Or.inl (by rw [hscalar, show (∑ i : Fin 7, c (v i) ^ 7) = 0 from h, zero_smul])
  · exact Or.inr (by rw [hscalar, show (∑ i : Fin 7, c (v i) ^ 7) = 1 from h, one_smul])

private lemma counterexample (h : projectiveCoverDimensionImpliesHall) : False := by
  let k := AlgebraicClosure (ZMod 7)
  obtain ⟨H, hH⟩ := h 7 1 48 FanoGroup k (by decide) fano_card (by decide)
    ⟨column k origin, column_idempotent k, column_primitive k, column_augmentation k,
      column_dimension k⟩
  exact no_hall H hH

end Helpers

/--
Resolved false: the Kourovka Archive answers 3.50 "No, not always", citing Example 4.5 of Willems
(Math. Z. 171 (1980)): a finite group without a Hall `p'`-subgroup whose projective cover of the
trivial module over an algebraically closed field of characteristic `p` has dimension `p^α`. Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.50 (A. I. Saksonov)
(not read; unverified); resolution: W. Willems, Math. Z. 171 (1980), 163-174, Example 4.5; Kourovka
Archive, Problem 3.50: No, not always: see Example 4.5, arXiv:1401.0300v49 (not read; unverified).
-/
public theorem projectiveCoverDimensionImpliesHall_refuted :
    ¬ projectiveCoverDimensionImpliesHall
    := by
  intro h
  exact counterexample h

end MathlibExt.GroupTheory.TrivialModuleProjectiveCoverHallKourovka3Problem50Wanted
