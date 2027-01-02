/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.GroupTheory.FreeSolubleGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphisms of free soluble groups and finite generation

The automorphism group of the free metabelian group of rank three is not finitely generated.
Its action on the commutator module gives two-by-two semilinear matrices. Given finitely many
generators, specialization at two primes restricts their possible leading columns. An explicit
family of automorphisms violates this restriction, refuting Kourovka Problem 5.49(a).


## Attribution
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.49 (V. N.
Remeslennikov). UnsolvedMath record UM-00700330 (`KOU-5.49`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)

@[expose] public section

/-- Kourovka 5.49(a) (V. N. Remeslennikov): the automorphism group `A_(m,n)` of the free soluble
group of rank `m` and derived length `n` is finitely generated, for all `m` and `n`. -/
def freeSolubleAutomorphismGroupsFG : Prop :=
  ∀ m n : ℕ, Group.FG (MulAut (FreeSolubleGroup m n))

end

noncomputable section

open scoped commutatorElement

private abbrev Free := FreeGroup (Fin 3)
private abbrev M := FreeSolubleGroup 3 2
private abbrev A := Fin 3 → ℤ
private abbrev R := AddMonoidAlgebra ℚ A

private def exp (i : Fin 3) : A := Pi.single i 1

private def gen (i : Fin 3) : M :=
  QuotientGroup.mk' (Subgroup.derivedSeries Free 2) (FreeGroup.of i)

private lemma derived_le_ker {G H : Type*} [Group G] [Group H] (f : G →* H)
    (h : Subgroup.derivedSeries H 2 = ⊥) : Subgroup.derivedSeries G 2 ≤ f.ker := by
  apply (Subgroup.map_eq_bot_iff _).mp
  exact le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries f 2).trans h.le)

private lemma metabelian : Subgroup.derivedSeries M 2 = ⊥ := by
  let N := Subgroup.derivedSeries Free 2
  have h := Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N)
    (f := QuotientGroup.mk' N) 2
  rw [← h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

private def lift {G : Type*} [Group G] (h : Subgroup.derivedSeries G 2 = ⊥)
    (v : Fin 3 → G) : M →* G :=
  QuotientGroup.lift _ (FreeGroup.lift v) (derived_le_ker (FreeGroup.lift v) h)

@[simp] private lemma lift_gen {G : Type*} [Group G] (h : Subgroup.derivedSeries G 2 = ⊥)
    (v : Fin 3 → G) (i : Fin 3) : lift h v (gen i) = v i :=
  (QuotientGroup.lift_mk' _ _ _).trans FreeGroup.lift_apply_of

private lemma hom_ext {G : Type*} [Group G] {f g : M →* G}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  let q := QuotientGroup.mk' (Subgroup.derivedSeries Free 2)
  have he : f.comp q = g.comp q := FreeGroup.ext_hom _ _ h
  apply MonoidHom.ext
  intro x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries Free 2) x
  exact DFunLike.congr_fun he w

private abbrev E := Multiplicative A

private lemma mulComm_derived_two (G : Type*) [CommGroup G] :
    Subgroup.derivedSeries G 2 = ⊥ := by
  have h : Subgroup.derivedSeries G 1 = ⊥ := (commutator_eq_bot_iff G).mpr inferInstance
  apply le_bot_iff.mp
  exact (Subgroup.derivedSeries_antitone G (by decide : 1 ≤ 2)).trans h.le

private def ab : M →* E := lift (mulComm_derived_two E) (Multiplicative.ofAdd ∘ exp)

@[simp] private lemma ab_gen (i : Fin 3) : ab (gen i) = Multiplicative.ofAdd (exp i) :=
  lift_gen _ _ i

private abbrev axes : FreeAbelianGroup (Fin 3) ≃+ A :=
  (FreeAbelianGroup.equivFinsupp (Fin 3)).trans Finsupp.addEquivFunOnFinite

private lemma axes_of (i : Fin 3) : axes (FreeAbelianGroup.of i) = exp i := by
  change (⇑(FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) : A) = _
  simp [exp, Finsupp.single_eq_pi_single]

private def extend (v : Fin 3 → A) : A →+ A :=
  (FreeAbelianGroup.lift v).comp axes.symm.toAddMonoidHom

@[simp] private lemma extend_exp (v : Fin 3 → A) (i : Fin 3) : extend v (exp i) = v i := by
  simp [extend, ← axes_of i]

private lemma addHom_ext {f g : A →+ A} (h : ∀ i, f (exp i) = g (exp i)) : f = g := by
  have he : f.comp axes.toAddMonoidHom = g.comp axes.toAddMonoidHom := by
    apply FreeAbelianGroup.lift_ext
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, axes_of] using h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := axes.surjective x
  exact DFunLike.congr_fun he a

private def linearPart (f : M →* M) : A →+ A :=
  extend fun i ↦ (ab (f (gen i))).toAdd

private lemma ab_natural (f : M →* M) (g : M) :
    (ab (f g)).toAdd = linearPart f (ab g).toAdd := by
  have e : ab.comp f = (linearPart f).toMultiplicative.comp ab := by
    apply hom_ext
    intro i
    simp [linearPart]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e g)

private lemma linearPart_id : linearPart (MonoidHom.id M) = AddMonoidHom.id A := by
  apply addHom_ext
  intro i
  simp [linearPart]

private lemma linearPart_comp (f g : M →* M) :
    linearPart (f.comp g) = (linearPart f).comp (linearPart g) := by
  apply addHom_ext
  intro i
  simpa [linearPart] using ab_natural f (g (gen i))

private def latticeAction : MulAut M →* MulAut E where
  toFun f :=
    AddEquiv.toMultiplicative { linearPart f.toMonoidHom with
      invFun := linearPart f.symm.toMonoidHom
      left_inv := fun a ↦ by
        have e : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id M := by ext g; simp
        have h := (linearPart_comp f.symm.toMonoidHom f.toMonoidHom).symm
        rw [e, linearPart_id] at h
        exact DFunLike.congr_fun h a
      right_inv := fun a ↦ by
        have e : f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id M := by ext g; simp
        have h := (linearPart_comp f.toMonoidHom f.symm.toMonoidHom).symm
        rw [e, linearPart_id] at h
        exact DFunLike.congr_fun h a }
  map_one' := by
    apply MulEquiv.ext
    intro u
    change linearPart (MonoidHom.id M) u.toAdd = u.toAdd
    rw [linearPart_id]
    rfl
  map_mul' f g := by
    apply MulEquiv.ext
    intro a
    change linearPart (f.toMonoidHom.comp g.toMonoidHom) a.toAdd =
      (linearPart f.toMonoidHom).comp (linearPart g.toMonoidHom) a.toAdd
    rw [linearPart_comp]

private lemma latticeAction_ab (f : MulAut M) (g : M) :
    ab (f g) = latticeAction f (ab g) :=
  ab_natural f.toMonoidHom g

private abbrev V := Fin 3 → R

private def mon : E →* R := AddMonoidAlgebra.of ℚ A

private def action : E →* MulAut (Multiplicative V) where
  toFun a := AddEquiv.toMultiplicative
    { toFun := fun v ↦ mon a • v
      invFun := fun v ↦ mon a⁻¹ • v
      left_inv := fun v ↦ by simp [smul_smul, ← map_mul]
      right_inv := fun v ↦ by simp [smul_smul, ← map_mul]
      map_add' := smul_add (mon a) }
  map_one' := by
    apply MulEquiv.ext
    intro v
    change mon 1 • v.toAdd = v.toAdd
    simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro v
    change mon (a * b) • v.toAdd = mon a • mon b • v.toAdd
    rw [map_mul, mul_smul]

private abbrev D := SemidirectProduct (Multiplicative V) E action

private lemma D_two : Subgroup.derivedSeries D 2 = ⊥ := by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) bot_le
  intro x hx y hy
  have hx' := Group.Abelianization.commutator_le_ker
    (SemidirectProduct.rightHom (φ := action)) hx
  have hy' := Group.Abelianization.commutator_le_ker
    (SemidirectProduct.rightHom (φ := action)) hy
  change x.right = 1 at hx'
  change y.right = 1 at hy'
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply SemidirectProduct.ext
  · change x.left.toAdd + mon x.right • y.left.toAdd =
        y.left.toAdd + mon y.right • x.left.toAdd
    simp [hx', hy', add_comm]
  · exact mul_comm _ _

-- In the semidirect product, the right component records exponent sums. The left component
-- records the three Fox derivatives in the Laurent group algebra of the abelianization.
private def magnus : M →* D :=
  lift D_two fun i ↦ ⟨Multiplicative.ofAdd (Pi.single i 1), Multiplicative.ofAdd (exp i)⟩

private abbrev der (g : M) : V := (magnus g).left.toAdd

@[simp] private lemma der_gen (i : Fin 3) : der (gen i) = Pi.single i 1 :=
  congrArg (fun z : D ↦ z.left.toAdd) (lift_gen _ _ _)

private lemma magnus_right : (SemidirectProduct.rightHom (φ := action)).comp magnus = ab := by
  apply hom_ext
  intro i
  simp [magnus]

private lemma der_mul (g h : M) : der (g * h) = der g + mon (ab g) • der h := by
  have hg := DFunLike.congr_fun magnus_right g
  change (magnus g).right = ab g at hg
  change (magnus (g * h)).left.toAdd = _
  rw [map_mul]
  change der g + mon (magnus g).right • der h = _
  rw [hg]

private def twist (f : MulAut M) : R ≃+* R :=
  AddMonoidAlgebra.mapDomainRingEquiv ℚ (latticeAction f).toAdditive

@[simp] private lemma twist_mon (f : MulAut M) (a : E) :
    twist f (mon a) = mon (latticeAction f a) := by
  simp [twist, mon, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.mapDomainRingEquiv]
  rfl

private def transport (f : MulAut M) (v : V) : V :=
  fun j ↦ ∑ i, twist f (v i) * der (f (gen i)) j

private lemma transport_add (f : MulAut M) (v w : V) :
    transport f (v + w) = transport f v + transport f w := by
  funext j
  simp [transport, add_mul, Finset.sum_add_distrib]

private lemma transport_smul (f : MulAut M) (r : R) (v : V) :
    transport f (r • v) = twist f r • transport f v := by
  funext j
  simp [transport, Finset.mul_sum, mul_assoc]

@[simp] private lemma transport_single (f : MulAut M) (i : Fin 3) :
    transport f (Pi.single i 1) = der (f (gen i)) := by
  classical
  funext j
  simp [transport, Pi.single_apply, apply_ite]

private def mapD (f : MulAut M) : D →* D where
  toFun a := ⟨Multiplicative.ofAdd (transport f a.left.toAdd), latticeAction f a.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change transport f 0 = 0
      funext j
      simp [transport]
    · exact (latticeAction f).map_one
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change transport f (x.left.toAdd + mon x.right • y.left.toAdd) =
        transport f x.left.toAdd + mon (latticeAction f x.right) • transport f y.left.toAdd
      rw [transport_add, transport_smul, twist_mon]
    · exact (latticeAction f).map_mul _ _

private lemma der_natural (f : MulAut M) (g : M) : der (f g) = transport f (der g) := by
  have e : magnus.comp f.toMonoidHom = (mapD f).comp magnus := by
    apply hom_ext
    intro i
    apply SemidirectProduct.ext
    · change der (f (gen i)) = transport f (der (gen i))
      simp
    · change (magnus (f (gen i))).right = latticeAction f (magnus (gen i)).right
      have h (x : M) : (magnus x).right = ab x := DFunLike.congr_fun magnus_right x
      rw [h, h, latticeAction_ab]
  exact congrArg (fun z : D ↦ z.left.toAdd) (DFunLike.congr_fun e g)

private def row (v : V) : R :=
  ∑ i, (mon (Multiplicative.ofAdd (exp i)) - 1) * v i

private lemma row_add (v w : V) : row (v + w) = row v + row w := by
  simp [row, mul_add, Finset.sum_add_distrib]

private lemma row_smul (r : R) (v : V) : row (r • v) = r * row v := by
  simp [row, Finset.mul_sum, mul_left_comm]

private lemma row_der (g : M) : row (der g) = mon (ab g) - 1 := by
  let q := QuotientGroup.mk' (Subgroup.derivedSeries Free 2)
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries Free 2) g
  change row (der (q w)) = mon (ab (q w)) - 1
  induction w using FreeGroup.induction_on with
  | one => rw [map_one q]; simp [der, row]
  | of i =>
    change row (der (gen i)) = mon (ab (gen i)) - 1
    simp [row, Pi.single_apply, mul_ite]
  | inv_of i ih =>
    change row (der ((gen i)⁻¹)) = mon (ab ((gen i)⁻¹)) - 1
    change row (der (gen i)) = mon (ab (gen i)) - 1 at ih
    have h := row_add (der (gen i)⁻¹) (mon (ab (gen i)⁻¹) • der (gen i))
    rw [← der_mul, inv_mul_cancel, row_smul, ih, map_inv ab, mul_sub, ← map_mul mon,
      inv_mul_cancel, map_one, mul_one] at h
    have hzero : row (der (1 : M)) = 0 := by simp [der, row]
    rw [hzero] at h
    rw [map_inv ab]
    linear_combination -h
  | mul w v hw hv =>
    rw [map_mul q, der_mul, row_add, row_smul, hw, hv, map_mul ab, map_mul mon]
    ring

private def jac (f : MulAut M) : Matrix (Fin 3) (Fin 3) R := fun i j ↦ der (f (gen j)) i

private lemma jac_one : jac 1 = 1 := by
  ext i j
  simp [jac, Matrix.one_apply, Pi.single_apply]

private lemma jac_mul (f g : MulAut M) :
    jac (f * g) = jac f * (jac g).map (twist f) := by
  apply Matrix.ext
  intro i j
  change der (f (g (gen j))) i = _
  rw [der_natural]
  simp [transport, Matrix.mul_apply, jac, mul_comm]

private def rowMat : Matrix (Fin 1) (Fin 3) R :=
  fun _ i ↦ mon (Multiplicative.ofAdd (exp i)) - 1

private lemma rowMat_jac (f : MulAut M) : rowMat * jac f = rowMat.map (twist f) := by
  apply Matrix.ext
  intro i j
  change row (der (f (gen j))) = twist f (mon (Multiplicative.ofAdd (exp j)) - 1)
  rw [row_der, latticeAction_ab, ab_gen, map_sub, twist_mon, map_one]

private lemma twist_one : twist 1 = RingEquiv.refl R := by
  unfold twist
  rw [map_one]
  change AddMonoidAlgebra.mapDomainRingEquiv ℚ (AddEquiv.refl A) = _
  ext r
  simp [AddMonoidAlgebra.mapDomainRingEquiv]

private lemma twist_mul (f g : MulAut M) : twist (f * g) = (twist g).trans (twist f) := by
  unfold twist
  rw [map_mul]
  change AddMonoidAlgebra.mapDomainRingEquiv ℚ
    ((latticeAction g).toAdditive.trans (latticeAction f).toAdditive) = _
  apply AddMonoidAlgebra.mapDomainRingEquiv_trans

private abbrev K := FractionRing R

private def allTwists : MulAut M →* (R ≃+* R) where
  toFun := twist
  map_one' := twist_one
  map_mul' := twist_mul

private def σ : MulAut M →* (K ≃+* K) :=
  (IsFractionRing.ringEquivOfRingEquivHom R K).comp allTwists

private abbrev toK := algebraMap R K

@[simp] private lemma σ_toK (f : MulAut M) (r : R) : σ f (toK r) = toK (twist f r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (twist f) r

private def jacK (f : MulAut M) : Matrix (Fin 3) (Fin 3) K := (jac f).map toK

private lemma jacK_one : jacK 1 = 1 := by
  simp [jacK, jac_one]

private lemma jacK_mul (f g : MulAut M) :
    jacK (f * g) = jacK f * (jacK g).map (σ f) := by
  rw [jacK, jac_mul, Matrix.map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  exact (σ_toK f (jac g i j)).symm

private def rowK : Matrix (Fin 1) (Fin 3) K := rowMat.map toK

private lemma rowK_jacK (f : MulAut M) : rowK * jacK f = rowK.map (σ f) := by
  change rowMat.map toK * (jac f).map toK = _
  rw [← Matrix.map_mul, rowMat_jac]
  apply Matrix.ext
  intro i j
  exact (σ_toK f (rowMat i j)).symm

private def a : K := rowK 0 0
private def b : K := rowK 0 1
private def c : K := rowK 0 2

private lemma a_ne_zero : a ≠ 0 := by
  change toK (mon (Multiplicative.ofAdd (exp 0)) - 1) ≠ 0
  intro h
  have h' := (IsFractionRing.injective R K) (h.trans (map_zero toK).symm)
  have h'' := congrArg (fun r : R ↦ r.coeff (exp 0)) h'
  have hne : exp 0 ≠ 0 := by
    intro he
    have hz := congrFun he 0
    simp [exp] at hz
  simp [mon, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.one_def, hne] at h''

-- Over the fraction field, the kernel of the row [a, b, c] has dimension two.
-- These columns span it. Dividing the last two coordinates by a recovers the coefficients.
private def basis : Matrix (Fin 3) (Fin 2) K := !![-b, -c; a, 0; 0, a]

private def proj : Matrix (Fin 2) (Fin 3) K := !![0, a⁻¹, 0; 0, 0, a⁻¹]

private lemma proj_basis : proj * basis = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [proj, basis, Matrix.mul_apply, Fin.sum_univ_three, a_ne_zero]

private lemma rowK_basis : rowK * basis = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j <;>
    simp [basis, Matrix.mul_apply, Fin.sum_univ_three, a, b, c] <;> ring

private lemma basis_proj_of_zero (Y : Matrix (Fin 3) (Fin 2) K) (h : rowK * Y = 0) :
    basis * (proj * Y) = Y := by
  apply Matrix.ext
  intro i j
  have he : a * Y 0 j + b * Y 1 j + c * Y 2 j = 0 := by
    have hh := congrFun (congrFun h 0) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, a, b, c, add_assoc] using hh
  fin_cases i
  · simp [basis, proj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three]
    field_simp [a_ne_zero]
    linear_combination -he
  · simp [basis, proj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three,
      ← mul_assoc, a_ne_zero]
  · simp [basis, proj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, ← mul_assoc, a_ne_zero]

private def reducedJac (f : MulAut M) : Matrix (Fin 2) (Fin 2) K :=
  proj * (jacK f * basis.map (σ f))

private lemma basis_reducedJac (f : MulAut M) :
    basis * reducedJac f = jacK f * basis.map (σ f) := by
  apply basis_proj_of_zero
  rw [← Matrix.mul_assoc, rowK_jacK, ← Matrix.map_mul, rowK_basis]
  simp

private lemma reducedJac_one : reducedJac 1 = 1 := by
  simpa [reducedJac, jacK_one] using proj_basis

private lemma reducedJac_mul (f g : MulAut M) :
    reducedJac (f * g) = reducedJac f * (reducedJac g).map (σ f) := by
  calc
    reducedJac (f * g) =
        proj * (jacK f * (jacK g * basis.map (σ g)).map (σ f)) := by
      have e : (⇑(σ f * σ g) : K → K) = ⇑(σ f) ∘ ⇑(σ g) := rfl
      simp [reducedJac, jacK_mul, Matrix.mul_assoc, Matrix.map_mul, Matrix.map_map, e]
    _ = proj * (jacK f * ((basis * reducedJac g).map (σ f))) := by
      rw [basis_reducedJac]
    _ = _ := by rw [Matrix.map_mul]; simp [reducedJac, Matrix.mul_assoc]

private def reducedGL (f : MulAut M) : GL (Fin 2) K :=
  have h : reducedJac f * (reducedJac f⁻¹).map (σ f) = 1 := by
    rw [← reducedJac_mul, mul_inv_cancel, reducedJac_one]
  ⟨reducedJac f, (reducedJac f⁻¹).map (σ f), h,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h⟩

private abbrev C := _root_.commutator M

private instance commutatorCommGroup : CommGroup C where
  __ := (inferInstance : Group C)
  mul_comm x y := by
    apply Subtype.ext
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact Subgroup.mem_bot.mp (metabelian ▸
      Subgroup.commutator_mem_commutator x.property y.property)

private abbrev L := Additive C
private abbrev End := AddMonoid.End L

private def shift (x : M) : End :=
  (MulAut.conjNormal (H := C) x).toAdditive.toAddMonoidHom

private lemma shift_coe (x : M) (u : L) :
    ((shift x u).toMul : M) = x * (u.toMul : M) * x⁻¹ := rfl

private lemma shift_commute (x y : M) : Commute (shift x) (shift y) := by
  have hcomm : ⁅x, y⁆ ∈ C := Subgroup.commutator_mem_commutator trivial trivial
  apply AddMonoidHom.ext
  intro u
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((shift x (shift y u)).toMul : M) = (shift y (shift x u)).toMul
  simp only [shift_coe]
  let v : C := (MulAut.conjNormal (H := C) (y * x)) u.toMul
  have hxy : Commute ⁅x, y⁆ (v : M) := by
    exact congrArg Subtype.val (mul_comm (⟨⁅x, y⁆, hcomm⟩ : C) v)
  have h : x * y = ⁅x, y⁆ * (y * x) := by rw [commutatorElement_def]; group
  calc
    x * (y * (u.toMul : M) * y⁻¹) * x⁻¹ =
        (x * y) * (u.toMul : M) * (x * y)⁻¹ := by group
    _ = ⁅x, y⁆ * (v : M) * ⁅x, y⁆⁻¹ := by
      rw [h]
      change _ = ⁅x, y⁆ * ((y * x) * (u.toMul : M) * (y * x)⁻¹) * ⁅x, y⁆⁻¹
      group
    _ = v := by rw [hxy.eq, mul_inv_cancel_right]
    _ = _ := by change (y * x) * (u.toMul : M) * (y * x)⁻¹ = _; group

private def comm (x y : M) : L :=
  Additive.ofMul ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩

private def commMap (f : M →* M) : L →+ L :=
  ((f.comp C.subtype).codRestrict C (fun v ↦ by
    have h : C.map f ≤ C := by
      change (⁅(⊤ : Subgroup M), ⊤⁆ : Subgroup M).map f ≤ ⁅⊤, ⊤⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h ⟨v, v.property, rfl⟩)).toAdditive

private lemma commMap_comm (f : M →* M) (x y : M) :
    commMap f (comm x y) = comm (f x) (f y) := by
  apply Additive.toMul.injective
  exact Subtype.ext (map_commutatorElement f x y)

private lemma commMap_shift (f : M →* M) (x : M) (u : L) :
    commMap f (shift x u) = shift (f x) (commMap f u) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change f ((shift x u).toMul : M) = (shift (f x) (commMap f u)).toMul
  simp [shift_coe, commMap]

private lemma shift_translate (x : M) (v : L) : shift ((v.toMul : M) * x) = shift x := by
  apply AddMonoidHom.ext
  intro u
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((shift ((v.toMul : M) * x) u).toMul : M) = (shift x u).toMul
  simp only [shift_coe, mul_inv_rev]
  have hc := congrArg Subtype.val (mul_comm v.toMul (shift x u).toMul)
  change (v.toMul : M) * ((shift x u).toMul : M) =
    ((shift x u).toMul : M) * (v.toMul : M) at hc
  rw [shift_coe] at hc
  calc
    _ = (v.toMul : M) * (x * (u.toMul : M) * x⁻¹) * (v.toMul : M)⁻¹ := by group
    _ = _ := by rw [hc, mul_inv_cancel_right]

private lemma comm_translate (x y : M) (u : L) :
    comm x ((u.toMul : M) * y) = comm x y + (shift x u - u) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [sub_eq_add_neg]
  change ⁅x, (u.toMul : M) * y⁆ = ⁅x, y⁆ * (((shift x u).toMul : M) * (u.toMul : M)⁻¹)
  have hc := congrArg Subtype.val (mul_comm (shift x u).toMul (comm x y).toMul)
  change ((shift x u).toMul : M) * ⁅x, y⁆ = ⁅x, y⁆ * ((shift x u).toMul : M) at hc
  rw [← mul_assoc, ← hc, shift_coe, commutatorElement_def, commutatorElement_def]
  group

private abbrev x := gen 0
private abbrev y := gen 1
private abbrev z := gen 2

private def P (m : ℤ) : End := shift x - m
private def Q (n : ℤ) : End := shift y - n
private def T : End := shift z⁻¹

-- The corrections to the second and third generators fix this commutator word. Negating the
-- corrections therefore gives the inverse automorphism.
private def word (m n : ℤ) : L := P m (comm x y) + Q n (comm x z)

private def correction (m n : ℤ) : Fin 3 → L :=
  ![0, -(T (Q n (word m n))), T (P m (word m n))]

private def modify (m n : ℤ) (s : ℤ) : M →* M :=
  lift metabelian fun i ↦ ((s • correction m n i).toMul : M) * gen i

@[simp] private lemma modify_gen (m n s : ℤ) (i : Fin 3) :
    modify m n s (gen i) = ((s • correction m n i).toMul : M) * gen i := lift_gen ..

private lemma modify_shift (m n s : ℤ) (i : Fin 3) (a : L) :
    commMap (modify m n s) (shift (gen i) a) =
      shift (gen i) (commMap (modify m n s) a) := by
  rw [commMap_shift, modify_gen, shift_translate]

private lemma modify_shift_inv (m n s : ℤ) (i : Fin 3) (a : L) :
    commMap (modify m n s) (shift (gen i)⁻¹ a) =
      shift (gen i)⁻¹ (commMap (modify m n s) a) := by
  have e (b : L) : shift (gen i) (shift (gen i)⁻¹ b) = b := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [shift_coe, inv_inv]
    group
  have inj : Function.Injective (shift (gen i)) :=
    (MulAut.conjNormal (H := C) (gen i)).toAdditive.injective
  apply inj
  rw [← modify_shift, e, e]

private lemma P_apply (m : ℤ) (u : L) : P m u = shift x u - m • u := by
  rw [P, ← zsmul_one]
  rfl

private lemma Q_apply (n : ℤ) (u : L) : Q n u = shift y u - n • u := by
  rw [Q, ← zsmul_one]
  rfl

private lemma modify_P (m n s : ℤ) (u : L) :
    commMap (modify m n s) (P m u) = P m (commMap (modify m n s) u) := by
  rw [P_apply, map_sub, map_zsmul, modify_shift, P_apply]

private lemma modify_Q (m n s : ℤ) (u : L) :
    commMap (modify m n s) (Q n u) = Q n (commMap (modify m n s) u) := by
  rw [Q_apply, map_sub, map_zsmul, modify_shift, Q_apply]

private lemma modify_T (m n s : ℤ) (u : L) :
    commMap (modify m n s) (T u) = T (commMap (modify m n s) u) :=
  modify_shift_inv m n s 2 u

private lemma shiftCancellation (m n : ℤ) (w : L) :
    P m (shift x (T (Q n w)) - T (Q n w)) =
      Q n (shift x (T (P m w)) - T (P m w)) := by
  let X : End := shift x - 1
  have hpq : Commute (P m) (Q n) :=
    ((shift_commute x y).sub_left (Int.cast_commute _ _)).sub_right (Int.cast_commute _ _).symm
  have hpt : Commute (P m) T :=
    (shift_commute x z⁻¹).sub_left (Int.cast_commute _ _)
  have hqt : Commute (Q n) T :=
    (shift_commute y z⁻¹).sub_left (Int.cast_commute _ _)
  have hxp : Commute X (P m) :=
    ((Commute.refl (shift x)).sub_left (Commute.one_left _)).sub_right (Int.cast_commute _ _).symm
  have hxq : Commute X (Q n) :=
    ((shift_commute x y).sub_left (Commute.one_left _)).sub_right (Int.cast_commute _ _).symm
  have e : (P m * X * T) * Q n = (Q n * X * T) * P m := by
    rw [mul_assoc (P m) X T, (hxp.symm.mul_right hpt).eq, mul_assoc,
      hpq.eq, ← mul_assoc, ← (hxq.symm.mul_right hqt).eq, ← mul_assoc]
  exact DFunLike.congr_fun e w

private lemma modify_word (m n s : ℤ) : commMap (modify m n s) (word m n) = word m n := by
  let w := word m n
  let u := T (Q n w)
  let v := T (P m w)
  have hx : modify m n s x = x := by simp [x, correction]
  have hy : modify m n s y = ((s • -u).toMul : M) * y := by
    rw [modify_gen]
    rfl
  have hz : modify m n s z = ((s • v).toMul : M) * z := by
    rw [modify_gen]
    rfl
  change commMap (modify m n s) (P m (comm x y) + Q n (comm x z)) = _
  rw [map_add, modify_P, modify_Q, commMap_comm, commMap_comm, hx, hy, hz,
    comm_translate, comm_translate]
  simp only [map_add, map_zsmul, map_neg, smul_neg, neg_sub_neg, ← smul_sub]
  have h := shiftCancellation m n w
  change P m (shift x u - u) = Q n (shift x v - v) at h
  have hu : u - shift x u = -(shift x u - u) := (neg_sub _ _).symm
  simp only [hu, map_neg, h, smul_neg]
  dsimp only [w, word]
  abel

private lemma modify_correction (m n s : ℤ) (i : Fin 3) :
    commMap (modify m n s) (correction m n i) = correction m n i := by
  fin_cases i <;>
    simp [correction, modify_T, modify_Q, modify_P, modify_word]

private lemma modify_inverse (m n s : ℤ) :
    (modify m n (-s)).comp (modify m n s) = MonoidHom.id M := by
  apply hom_ext
  intro i
  have h := congrArg (fun u : L ↦ (u.toMul : M))
    (modify_correction m n (-s) i)
  change modify m n (-s) (correction m n i).toMul = _ at h
  rw [MonoidHom.comp_apply, modify_gen, map_mul]
  have he : ((s • correction m n i).toMul : M) =
      ((correction m n i).toMul : M) ^ s := rfl
  rw [he, map_zpow, h, modify_gen, MonoidHom.id_apply]
  change _ ^ s * (_ ^ (-s) * gen i) = gen i
  rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

set_option maxHeartbeats 600000 in
-- Unfolding the commutator action in the inverse laws is expensive.
private def witness (m n : ℤ) : MulAut M :=
  { modify m n 1 with
    invFun := modify m n (-1)
    left_inv := DFunLike.congr_fun (modify_inverse m n 1)
    right_inv := fun g ↦ by
      change modify m n 1 (modify m n (-1) g) = g
      have h := DFunLike.congr_fun (modify_inverse m n (-1)) g
      change modify m n (-(-1)) (modify m n (-1) g) = g at h
      rw [neg_neg] at h
      exact h }

private lemma ab_comm (u : L) : ab (u.toMul : M) = 1 :=
  Group.Abelianization.commutator_le_ker ab u.toMul.property

private def derivative : L →+ V where
  toFun u := der (u.toMul : M)
  map_zero' := by change (magnus 1).left.toAdd = 0; rw [map_one]; rfl
  map_add' u v := by
    change der ((u.toMul : M) * (v.toMul : M)) = der (u.toMul : M) + der (v.toMul : M)
    rw [der_mul, ab_comm, map_one, one_smul]

private def X (i : Fin 3) : R := mon (Multiplicative.ofAdd (exp i))

private lemma derivative_shift (g : M) (u : L) :
    derivative (shift g u) = mon (ab g) • derivative u := by
  change der ((shift g u).toMul : M) = _
  rw [shift_coe, der_mul, der_mul, map_mul ab, ab_comm, mul_one]
  have h : der g + mon (ab g) • der g⁻¹ = 0 := by
    rw [← der_mul, mul_inv_cancel]
    exact derivative.map_zero
  change der g + mon (ab g) • derivative u + mon (ab g) • der g⁻¹ = _
  rw [add_right_comm, h, zero_add]

private lemma derivative_comm (g h : M) :
    derivative (comm g h) =
      (1 - mon (ab h)) • der g + (mon (ab g) - 1) • der h := by
  have he : g * h = (comm g h).toMul * (h * g) := by
    change g * h = ⁅g, h⁆ * (h * g)
    rw [commutatorElement_def]
    group
  have e := congrArg (fun w : M ↦ der w) he
  rw [der_mul, der_mul, ab_comm, map_one, one_smul, der_mul] at e
  change der g + mon (ab g) • der h =
    derivative (comm g h) + (der h + mon (ab h) • der g) at e
  rw [sub_smul, sub_smul, one_smul, one_smul]
  calc
    _ = (der g + mon (ab g) • der h) - (der h + mon (ab h) • der g) := by
      rw [e, add_sub_cancel_right]
    _ = _ := by abel

private lemma derivative_P (m : ℤ) (u : L) :
    derivative (P m u) = (X 0 - (m : R)) • derivative u := by
  rw [P_apply, map_sub, derivative_shift, map_zsmul, sub_smul, ← Int.cast_smul_eq_zsmul R]
  simp [x, X]

private lemma derivative_Q (n : ℤ) (u : L) :
    derivative (Q n u) = (X 1 - (n : R)) • derivative u := by
  rw [Q_apply, map_sub, derivative_shift, map_zsmul, sub_smul, ← Int.cast_smul_eq_zsmul R]
  simp [y, X]

private lemma derivative_T (u : L) : derivative (T u) = mon ((ab z)⁻¹) • derivative u := by
  rw [T, derivative_shift, map_inv]

private lemma witness_gen (m n : ℤ) (i : Fin 3) :
    witness m n (gen i) = ((correction m n i).toMul : M) * gen i := by
  change modify m n 1 (gen i) = _
  rw [modify_gen, one_zsmul]

private lemma witness_σ (m n : ℤ) : σ (witness m n) = 1 := by
  have h : latticeAction (witness m n) = 1 := by
    apply MulEquiv.ext
    intro u
    change linearPart (witness m n).toMonoidHom u.toAdd = u.toAdd
    have he : linearPart (witness m n).toMonoidHom = AddMonoidHom.id A := by
      apply addHom_ext
      intro i
      simp only [linearPart, extend_exp, MulEquiv.coe_toMonoidHom, witness_gen, map_mul,
        ab_comm, one_mul, ab_gen]
      rfl
    rw [he]
    rfl
  have he : twist (witness m n) = RingEquiv.refl R := by
    change AddMonoidAlgebra.mapDomainRingEquiv ℚ _ = _
    rw [h]
    rw [← latticeAction.map_one]
    exact twist_one
  change IsFractionRing.ringEquivOfRingEquivHom R K (twist (witness m n)) = 1
  rw [he]
  exact map_one (IsFractionRing.ringEquivOfRingEquivHom R K)

private lemma witness_jac_apply (m n : ℤ) (i j : Fin 3) :
    jac (witness m n) i j = derivative (correction m n j) i + (Pi.single j 1 : V) i := by
  change der (witness m n (gen j)) i = _
  rw [witness_gen, der_mul, ab_comm, map_one, one_smul, der_gen]
  rfl

private def U (i : Fin 3) : K := toK (X i)

private def shiftScalar : K := toK (mon ((ab z)⁻¹))

private lemma witness_matrix (m n : ℤ) :
    reducedJac (witness m n) = 1 +
      (shiftScalar * (U 0 - 1)) •
      !![-((U 0 - m) * (U 1 - n)), (U 0 - m) ^ 2;
         -((U 1 - n) ^ 2), (U 0 - m) * (U 1 - n)] := by
  have ha : toK (X 0 - 1) = a := rfl
  have ha' : toK (X 0) - 1 = a := by rw [← ha]; simp
  have hu : U 0 - 1 = a := ha'
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedJac, witness_σ, jacK, witness_jac_apply, proj, basis, correction,
      word, derivative_T, derivative_Q, derivative_P, derivative_comm, x, y, z,
      Fin.sum_univ_three, Matrix.mul_apply, Pi.single_apply,
      U, shiftScalar, X, smul_eq_mul] <;>
    field_simp [a_ne_zero] <;> ring

private abbrev Plane := AddMonoidAlgebra ℚ (ℤ × ℤ)
private abbrev B := Polynomial Plane
private abbrev Mat (S : Type*) := Matrix (Fin 2) (Fin 2) S

private def splitAxes : A ≃+ ℤ × (ℤ × ℤ) where
  toFun u := (u 2, u 0, u 1)
  invFun u := ![u.2.1, u.2.2, u.1]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def splitRing : R ≃+* LaurentPolynomial Plane :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℚ splitAxes).trans AddMonoidAlgebra.curryRingEquiv

private def embedB : B →+* K :=
  toK.comp (splitRing.symm.toRingHom.comp Polynomial.toLaurent)

private lemma embedB_inj : Function.Injective embedB :=
  (IsFractionRing.injective R K).comp (splitRing.symm.injective.comp Polynomial.toLaurent_injective)

private abbrev atZero : B →+* Plane := Polynomial.constantCoeff

-- Use the third Laurent variable as the polynomial variable. A regular factor is invertible
-- after setting this variable to zero and evaluating its other two variables at the chosen point.
private inductive Reach (ρ : Plane →+* ℚ) : Mat K → Prop
  | one : Reach ρ 1
  | scale {N : Mat K} (hN : Reach ρ N) (v : K) (hv : v ≠ 0) : Reach ρ (v • N)
  | regular {N : Mat K} (hN : Reach ρ N) (D : Mat B) (hD : ρ (atZero D.det) ≠ 0) :
      Reach ρ (N * D.map embedB)
  | shift {N : Mat K} (hN : Reach ρ N) :
      Reach ρ (N * !![embedB Polynomial.X, 0; 0, 1])

private lemma Reach.mul {ρ : Plane →+* ℚ} {A D : Mat K} (hA : Reach ρ A) (hD : Reach ρ D) :
    Reach ρ (A * D) := by
  induction hD with
  | one => simpa using hA
  | scale h v hv ih => simpa [Matrix.mul_smul] using ih.scale v hv
  | regular h D hD ih => simpa [Matrix.mul_assoc] using ih.regular D hD
  | shift h ih => simpa [Matrix.mul_assoc] using ih.shift

private def regularDet (ρ : Plane →+* ℚ) (p : B) : Prop :=
  ∃ (k : ℕ) (u : B), p = Polynomial.X ^ k * u ∧ ρ (atZero u) ≠ 0

private lemma regularDet_mul {ρ : Plane →+* ℚ} {p q : B}
    (hp : regularDet ρ p) (hq : regularDet ρ q) : regularDet ρ (p * q) := by
  obtain ⟨k, u, rfl, hu⟩ := hp
  obtain ⟨l, v, rfl, hv⟩ := hq
  refine ⟨k + l, u * v, ?_, ?_⟩
  · rw [pow_add]; ring
  · simpa using mul_ne_zero hu hv

private lemma regularDet_of_X_mul {ρ : Plane →+* ℚ} {p : B}
    (h : regularDet ρ (Polynomial.X * p)) : regularDet ρ p := by
  obtain ⟨k, u, e, hu⟩ := h
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at e
    rw [← e] at hu
    simp [atZero] at hu
  | succ k =>
    refine ⟨k, u, ?_, hu⟩
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : B) ≠ 0)
    simpa only [pow_succ', mul_assoc] using e

private lemma regularDet_atZero {ρ : Plane →+* ℚ} {p : B}
    (h : regularDet ρ p) (hn : atZero p ≠ 0) : ρ (atZero p) ≠ 0 := by
  obtain ⟨k, u, rfl, hu⟩ := h
  cases k with
  | zero => simpa using hu
  | succ k => simp [atZero] at hn

private def rowValue (p q : Plane) (D : Mat Plane) (j : Fin 2) : Plane :=
  q * D 0 j - p * D 1 j

private lemma eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private lemma rowValue_column {p q : Plane} {ρ : Plane →+* ℚ}
    (bad : ∀ u v, q * u = p * v → ρ u = 0 ∧ ρ v = 0)
    {D : Mat B} (hd : regularDet ρ D.det) (hr : ∃ j, rowValue p q (D.map atZero) j ≠ 0)
    (i : Fin 2) (hi : ∃ k, atZero (D k i) ≠ 0) : rowValue p q (D.map atZero) i ≠ 0 := by
  let L := D.map atZero
  intro h
  obtain ⟨j, hj⟩ := hr
  obtain ⟨k, hk⟩ := hi
  have eqn : q * L 0 i = p * L 1 i := sub_eq_zero.mp h
  have hdet : L.det = 0 := by
    by_contra hn
    have ed : atZero D.det = L.det := RingHom.map_det _ _
    have he : ρ L.det ≠ 0 := ed ▸ regularDet_atZero hd (ed.trans_ne hn)
    have hcol := bad _ _ eqn
    apply he
    rw [RingHom.map_det]
    rcases eq_zero_or_one i with rfl | rfl <;> simp [Matrix.det_fin_two, hcol.1, hcol.2]
  apply hj
  change rowValue p q L j = 0
  have cross : L 0 j * L 1 i = L 0 i * L 1 j := by
    rw [Matrix.det_fin_two] at hdet
    rcases eq_zero_or_one i with rfl | rfl <;> rcases eq_zero_or_one j with rfl | rfl
    · rfl
    · exact (sub_eq_zero.mp hdet).symm
    · exact sub_eq_zero.mp hdet
    · rfl
  apply (mul_left_cancel₀ (show L k i ≠ 0 from hk))
  rw [mul_zero]
  unfold rowValue
  rcases eq_zero_or_one k with rfl | rfl
  · linear_combination L 0 j * eqn + p * cross
  · linear_combination L 1 j * eqn + q * cross

private def shifted (D : Mat B) : Mat B := D * !![Polynomial.X, 0; 0, 1]

private lemma shifted_zero (D : Mat B) (i : Fin 2) : shifted D i 0 = Polynomial.X * D i 0 := by
  simp [shifted, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma shifted_one (D : Mat B) (i : Fin 2) : shifted D i 1 = D i 1 := by
  simp [shifted, Matrix.mul_apply, Fin.sum_univ_two]

private lemma shifted_det (D : Mat B) : (shifted D).det = Polynomial.X * D.det := by
  simp [shifted, Matrix.det_mul, Matrix.det_fin_two, mul_comm]

private lemma shifted_map (D : Mat B) :
    (shifted D).map embedB = D.map embedB * !![embedB Polynomial.X, 0; 0, 1] := by
  rw [shifted, Matrix.map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- Up to a scalar, keep a polynomial matrix with a nonzero leading column outside the line
-- q u = p v. A shift multiplies the first column by X. If the second column vanishes modulo X,
-- divide both columns by X, retaining the old first column as the new leading column.
private lemma reach_certificate {p q : Plane} {ρ : Plane →+* ℚ}
    (hp : p ≠ 0) (bad : ∀ u v, q * u = p * v → ρ u = 0 ∧ ρ v = 0)
    {N : Mat K} (h : Reach ρ N) :
    ∃ (D : Mat B) (c : K), c ≠ 0 ∧ N = c • D.map embedB ∧
      regularDet ρ D.det ∧ ∃ j, rowValue p q (D.map atZero) j ≠ 0 := by
  induction h with
  | one =>
    refine ⟨1, 1, one_ne_zero, by simp, ⟨0, 1, by simp, by simp⟩, 1, ?_⟩
    simpa [rowValue, Matrix.one_apply] using hp
  | scale _ v hv ih =>
    obtain ⟨D, c, hc, rfl, hd, hr⟩ := ih
    exact ⟨D, v * c, mul_ne_zero hv hc, (mul_smul ..).symm, hd, hr⟩
  | regular _ E he ih =>
    obtain ⟨D, c, hc, rfl, hd, j, hj⟩ := ih
    refine ⟨D * E, c, hc, by rw [Matrix.smul_mul, Matrix.map_mul], ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact regularDet_mul hd ⟨0, _, by simp, he⟩
    · by_contra! hz
      apply hj
      let L := D.map atZero
      let H := E.map atZero
      have hdet : H.det ≠ 0 := by
        intro hzero
        apply he
        rw [RingHom.map_det]
        exact (congrArg ρ hzero).trans (map_zero ρ)
      have h0 := hz 0
      have h1 := hz 1
      rw [Matrix.map_mul] at h0 h1
      change q * (L * H) 0 0 - p * (L * H) 1 0 = 0 at h0
      change q * (L * H) 0 1 - p * (L * H) 1 1 = 0 at h1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
      apply mul_right_cancel₀ hdet
      rw [zero_mul, Matrix.det_fin_two]
      change (q * L 0 j - p * L 1 j) * _ = 0
      rcases eq_zero_or_one j with rfl | rfl
      · linear_combination H 1 1 * h0 - H 1 0 * h1
      · linear_combination H 0 0 * h1 - H 0 1 * h0
  | shift _ ih =>
    obtain ⟨D, c, hc, rfl, hd, hr⟩ := ih
    rw [Matrix.smul_mul, ← shifted_map]
    by_cases hcol : ∃ k, atZero (D k 1) ≠ 0
    · refine ⟨shifted D, c, hc, rfl, ?_, 1, ?_⟩
      · rw [shifted_det]
        exact regularDet_mul ⟨1, 1, by simp, by simp⟩ hd
      · simpa [rowValue, shifted_one] using rowValue_column bad hd hr 1 hcol
    · push Not at hcol
      have dvd (i : Fin 2) : Polynomial.X ∣ D i 1 := Polynomial.X_dvd_iff.mpr (hcol i)
      choose v hv using dvd
      let E : Mat B := fun i ↦ ![D i 0, v i]
      have he : shifted D = (Polynomial.X : B) • E := by
        apply Matrix.ext
        intro i j
        rcases eq_zero_or_one j with rfl | rfl
        · exact shifted_zero D i
        · exact (shifted_one D i).trans (hv i)
      have hdet : D.det = Polynomial.X * E.det := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : B) ≠ 0)
        rw [← shifted_det, he, Matrix.det_smul]
        simp [pow_two, mul_assoc]
      have hx : embedB Polynomial.X ≠ 0 := by
        intro h
        exact Polynomial.X_ne_zero (embedB_inj (h.trans (map_zero embedB).symm))
      refine ⟨E, c * embedB Polynomial.X, mul_ne_zero hc hx, ?_,
        regularDet_of_X_mul (hdet ▸ hd), 0, ?_⟩
      · rw [he, mul_smul]
        congr 1
        ext i j
        exact map_mul embedB _ _
      · obtain ⟨j, hj⟩ := hr
        rcases eq_zero_or_one j with rfl | rfl
        · exact hj
        · simp [rowValue, hcol] at hj

private def planeEval {S : Type*} [CommRing S] [Algebra ℚ S] (u v : Sˣ) : Plane →+* S :=
  (AddMonoidAlgebra.lift ℚ S (ℤ × ℤ)
    { toFun := fun a ↦ ↑(u ^ a.toAdd.1 * v ^ a.toAdd.2)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [zpow_add, mul_mul_mul_comm] }).toRingHom

private lemma planeEval_single {S : Type*} [CommRing S] [Algebra ℚ S] (u v : Sˣ)
    (a : ℤ × ℤ) (r : ℚ) :
    planeEval u v (AddMonoidAlgebra.single a r) =
      algebraMap ℚ S r * (↑(u ^ a.1) * ↑(v ^ a.2)) := by
  simp [planeEval, AddMonoidAlgebra.lift_single, Algebra.smul_def]

private def planeUnit (a : ℤ × ℤ) : Planeˣ :=
  (AddMonoidAlgebra.of ℚ (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd a)

private abbrev planeX := planeUnit (1, 0)
private abbrev planeY := planeUnit (0, 1)

private lemma planeEval_X {S : Type*} [CommRing S] [Algebra ℚ S] (u v : Sˣ) :
    planeEval u v (planeX : Plane) = u := by
  change planeEval u v (AddMonoidAlgebra.single (1, 0) 1) = _
  simp [planeEval_single]

private lemma planeEval_Y {S : Type*} [CommRing S] [Algebra ℚ S] (u v : Sˣ) :
    planeEval u v (planeY : Plane) = v := by
  change planeEval u v (AddMonoidAlgebra.single (0, 1) 1) = _
  simp [planeEval_single]

private lemma eval_comp {u v : Planeˣ} {s t : ℚˣ} (a b : ℚˣ)
    (hu : planeEval a b (u : Plane) = s) (hv : planeEval a b (v : Plane) = t) (f : Plane) :
    planeEval a b (planeEval u v f) = planeEval s t f := by
  have huu : Units.map (planeEval a b).toMonoidHom u = s := Units.ext hu
  have hvv : Units.map (planeEval a b).toMonoidHom v = t := Units.ext hv
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e r =>
    rw [planeEval_single, planeEval_single, map_mul, map_mul]
    congr 1
    · simp [planeEval_single]
    · congr 1
      · exact congrArg Units.val ((map_zpow (Units.map (planeEval a b).toMonoidHom) u e.1).trans
          (congrArg (fun w : ℚˣ ↦ w ^ e.1) huu))
      · exact congrArg Units.val ((map_zpow (Units.map (planeEval a b).toMonoidHom) v e.2).trans
          (congrArg (fun w : ℚˣ ↦ w ^ e.2) hvv))

private lemma axis_sub_ne (e : ℤ × ℤ) (he : e ≠ 0) (n : ℤ) : (planeUnit e : Plane) - n ≠ 0 := by
  intro h
  have w := congrArg (fun r : Plane ↦ r.coeff e) (sub_eq_zero.mp h)
  change (AddMonoidAlgebra.single e (1 : ℚ)).coeff e = _ at w
  rw [← zsmul_one (R := Plane) n] at w
  simp [AddMonoidAlgebra.one_def, he] at w

private lemma axes_vanish (m n : ℤ) (a b : ℚˣ) (ha : (a : ℚ) = m) (hb : (b : ℚ) = n)
    (u v : Plane) (h : ((planeY : Plane) - n) * u = ((planeX : Plane) - m) * v) :
    planeEval a b u = 0 ∧ planeEval a b v = 0 := by
  let ca := Units.map (algebraMap ℚ Plane).toMonoidHom a
  let cb := Units.map (algebraMap ℚ Plane).toMonoidHom b
  have ea : (ca : Plane) = m := by change algebraMap ℚ Plane (a : ℚ) = _; simp [ha]
  have eb : (cb : Plane) = n := by change algebraMap ℚ Plane (b : ℚ) = _; simp [hb]
  have eav : planeEval a b (ca : Plane) = a := by simp [ea, ha]
  have ebv : planeEval a b (cb : Plane) = b := by simp [eb, hb]
  constructor
  · have e := congrArg (planeEval ca planeY) h
    simp only [map_mul, map_sub, map_intCast, planeEval_X, planeEval_Y, ea, sub_self,
      zero_mul] at e
    have hzero := (mul_eq_zero.mp e).resolve_left (axis_sub_ne _ (by decide) n)
    rw [← eval_comp a b eav (planeEval_Y a b) u, hzero, map_zero]
  · have e := congrArg (planeEval planeX cb) h
    simp only [map_mul, map_sub, map_intCast, planeEval_X, planeEval_Y, eb, sub_self,
      zero_mul] at e
    have hzero := (mul_eq_zero.mp e.symm).resolve_left (axis_sub_ne _ (by decide) m)
    rw [← eval_comp a b (planeEval_X a b) ebv v, hzero, map_zero]

private lemma split_X (i : Fin 3) :
    splitRing (X i) = AddMonoidAlgebra.single ((exp i) 2)
      (AddMonoidAlgebra.single ((exp i) 0, (exp i) 1) 1) := by
  change AddMonoidAlgebra.curryRingEquiv
    ((AddMonoidAlgebra.mapDomainRingEquiv ℚ splitAxes) (AddMonoidAlgebra.single (exp i) 1)) = _
  have h : (AddMonoidAlgebra.mapDomainRingEquiv ℚ splitAxes)
      (AddMonoidAlgebra.single (exp i) 1) = AddMonoidAlgebra.single (splitAxes (exp i)) 1 := by
    simp [AddMonoidAlgebra.mapDomainRingEquiv]
  rw [h]
  change AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single
    ((exp i) 2, (exp i) 0, (exp i) 1) (1 : ℚ)) = _
  rw [AddMonoidAlgebra.curryRingEquiv_single]

private lemma embedX : embedB Polynomial.X = U 2 := by
  change toK (splitRing.symm (Polynomial.toLaurent Polynomial.X)) = _
  congr 1
  apply splitRing.injective
  rw [RingEquiv.apply_symm_apply, Polynomial.toLaurent_X, split_X]
  change AddMonoidAlgebra.single 1 (1 : Plane) = _
  congr 1

private lemma embedPlaneX : embedB (Polynomial.C (planeX : Plane)) = U 0 := by
  change toK (splitRing.symm (Polynomial.toLaurent _)) = _
  congr 1
  apply splitRing.injective
  rw [RingEquiv.apply_symm_apply, Polynomial.toLaurent_C, split_X]
  rfl

private lemma embedPlaneY : embedB (Polynomial.C (planeY : Plane)) = U 1 := by
  change toK (splitRing.symm (Polynomial.toLaurent _)) = _
  congr 1
  apply splitRing.injective
  rw [RingEquiv.apply_symm_apply, Polynomial.toLaurent_C, split_X]
  rfl

private lemma shiftScalar_cancel : U 2 * shiftScalar = 1 := by
  unfold U shiftScalar X
  rw [z, ab_gen, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

private def nilMatrix {S : Type*} [CommRing S] (p q : S) : Mat S :=
  !![-(p * q), p ^ 2; -(q ^ 2), p * q]

private def witnessPoly (p q : Plane) : Mat B :=
  (Polynomial.X : B) • 1 +
    Polynomial.C ((planeX : Plane) - 1) • (nilMatrix p q).map Polynomial.C

private lemma witnessPoly_map (m n : ℤ) :
    (witnessPoly ((planeX : Plane) - m) ((planeY : Plane) - n)).map embedB =
      U 2 • reducedJac (witness m n) := by
  rw [witness_matrix, smul_add, smul_smul, ← mul_assoc, shiftScalar_cancel, one_mul]
  apply Matrix.ext
  intro i j
  rcases eq_zero_or_one i with rfl | rfl <;> rcases eq_zero_or_one j with rfl | rfl <;>
    simp [witnessPoly, nilMatrix, smul_eq_mul, embedX, embedPlaneX, embedPlaneY]

private lemma witnessPoly_row (p q : Plane) (j : Fin 2) :
    rowValue p q ((witnessPoly p q).map atZero) j = 0 := by
  rcases eq_zero_or_one j with rfl | rfl <;>
    simp [rowValue, witnessPoly, nilMatrix, smul_eq_mul, atZero,
      Polynomial.coeff_zero_eq_eval_zero] <;> ring

private lemma witness_not_reach (m n : ℤ) (a b : ℚˣ) (ha : (a : ℚ) = m) (hb : (b : ℚ) = n) :
    ¬ Reach (planeEval a b) (reducedJac (witness m n)) := by
  let p : Plane := (planeX : Plane) - m
  let q : Plane := (planeY : Plane) - n
  let W := witnessPoly p q
  have hp : p ≠ 0 := axis_sub_ne _ (by decide) _
  intro h
  obtain ⟨D, c, _, e, _, j, hj⟩ := reach_certificate hp (axes_vanish m n a b ha hb) h
  have hW : W.map embedB = (U 2 * c) • D.map embedB := by
    change (witnessPoly _ _).map embedB = _
    rw [witnessPoly_map, e, mul_smul]
  have cross (i k : Fin 2) : D i k * W 0 1 = D 0 1 * W i k := by
    apply embedB_inj
    rw [map_mul, map_mul]
    have h₁ := congrFun (congrFun hW 0) 1
    have h₂ := congrFun (congrFun hW i) k
    change embedB (W 0 1) = _ * embedB (D 0 1) at h₁
    change embedB (W i k) = _ * embedB (D i k) at h₂
    rw [h₁, h₂]; ring
  have h01 : atZero (W 0 1) ≠ 0 := by
    simpa [W, witnessPoly, nilMatrix, smul_eq_mul, atZero, Polynomial.coeff_zero_eq_eval_zero] using
      mul_ne_zero (axis_sub_ne (1, 0) (by decide) 1) (pow_ne_zero 2 hp)
  have h₁ := congrArg atZero (cross 0 j)
  have h₂ := congrArg atZero (cross 1 j)
  simp only [map_mul] at h₁ h₂
  have hrow := witnessPoly_row p q j
  change q * atZero (W 0 j) - p * atZero (W 1 j) = 0 at hrow
  apply hj
  apply mul_right_cancel₀ h01
  change (q * atZero (D 0 j) - p * atZero (D 1 j)) * _ = 0 * _
  linear_combination q * h₁ - p * h₂ + atZero (D 0 1) * hrow

private lemma fg_twisted_generators (hfg : Group.FG (MulAut M)) :
    ∃ S : Set (MulAut M), S.Finite ∧ ∀ ρ : Plane →+* ℚ,
      (∀ f ∈ S, ∀ g : MulAut M, Reach ρ ((reducedJac f).map (σ g))) →
      ∀ f : MulAut M, Reach ρ (reducedJac f) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp hfg
  refine ⟨s ∪ Inv.inv '' s, hfin.union (hfin.image _), ?_⟩
  intro ρ h f
  have hf : f ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top f
  induction hf using Subgroup.closure_induction_right with
  | one => rw [reducedJac_one]; exact .one
  | mul_right u _ v hv ih =>
    rw [reducedJac_mul]
    exact ih.mul (h v (Or.inl hv) u)
  | mul_inv_cancel u _ v hv ih =>
    rw [reducedJac_mul]
    exact ih.mul (h v⁻¹ (Or.inr ⟨_, hv, rfl⟩) u)

private def diagFirst {S : Type*} [Zero S] [One S] (v : S) : Mat S := !![v, 0; 0, 1]
private def swap {S : Type*} [Zero S] [One S] : Mat S := !![0, 1; 1, 0]
private def upper {S : Type*} [Zero S] [One S] (v : S) : Mat S := !![1, v; 0, 1]

private lemma mat_two_ext {S : Type*} {A D : Mat S}
    (h₀ : A 0 0 = D 0 0) (h₁ : A 0 1 = D 0 1)
    (h₂ : A 1 0 = D 1 0) (h₃ : A 1 1 = D 1 1) : A = D := by
  apply Matrix.ext
  intro i j
  rcases eq_zero_or_one i with rfl | rfl <;> rcases eq_zero_or_one j with rfl | rfl <;> assumption

private lemma reach_swap (ρ : Plane →+* ℚ) : Reach ρ swap := by
  have h := (Reach.one (ρ := ρ)).regular (swap : Mat B) (by simp [swap, Matrix.det_fin_two])
  convert h using 1
  rw [one_mul]
  apply mat_two_ext <;> simp [swap]

private lemma reach_upper_one (ρ : Plane →+* ℚ) : Reach ρ (upper 1) := by
  have h := (Reach.one (ρ := ρ)).regular (upper 1) (by simp [upper, Matrix.det_fin_two])
  convert h using 1
  rw [one_mul]
  apply mat_two_ext <;> simp [upper]

private lemma reach_diag_one (ρ : Plane →+* ℚ) : Reach ρ (diagFirst 1) := by
  convert Reach.one (ρ := ρ) using 1
  apply mat_two_ext <;> simp [diagFirst]

private lemma reach_diag_mul {ρ : Plane →+* ℚ} {v w : K}
    (hv : Reach ρ (diagFirst v)) (hw : Reach ρ (diagFirst w)) : Reach ρ (diagFirst (v * w)) := by
  convert hv.mul hw using 1
  apply mat_two_ext <;> simp [diagFirst, Matrix.mul_apply, Fin.sum_univ_two]

private lemma reach_diag_inv {ρ : Plane →+* ℚ} {v : K}
    (hn : v ≠ 0) (h : Reach ρ (diagFirst v)) : Reach ρ (diagFirst v⁻¹) := by
  convert (((reach_swap ρ).mul h).mul (reach_swap ρ)).scale v⁻¹ (inv_ne_zero hn) using 1
  apply mat_two_ext <;> simp [diagFirst, swap, hn]

private lemma reach_diag_zpow {ρ : Plane →+* ℚ} {v : K}
    (hn : v ≠ 0) (hv : Reach ρ (diagFirst v)) (k : ℤ) : Reach ρ (diagFirst (v ^ k)) := by
  have hpow (d : ℕ) : Reach ρ (diagFirst (v ^ d)) := by
    induction d with
    | zero => simpa using reach_diag_one ρ
    | succ d ih => simpa only [pow_succ] using reach_diag_mul ih hv
  cases k with
  | ofNat k => exact (zpow_natCast v k).symm ▸ hpow k
  | negSucc k => simpa only [zpow_negSucc] using reach_diag_inv (pow_ne_zero (k + 1) hn) (hpow _)

private lemma reach_upper {ρ : Plane →+* ℚ} {v : K} (h : v ≠ 0 → Reach ρ (diagFirst v)) :
    Reach ρ (upper v) := by
  by_cases hn : v = 0
  · rw [hn]
    convert Reach.one (ρ := ρ) using 1
    apply mat_two_ext <;> simp [upper]
  · convert ((h hn).mul (reach_upper_one ρ)).mul (reach_diag_inv hn (h hn)) using 1
    apply mat_two_ext <;> simp [upper, diagFirst, Matrix.mul_apply, Fin.sum_univ_two, hn]

private lemma finite_scalars (D : Mat K) (hD : D.det ≠ 0) :
    ∃ S : Set K, S.Finite ∧ ∀ (ρ : Plane →+* ℚ) (τ : K ≃+* K),
      (∀ v ∈ S, v ≠ 0 → Reach ρ (diagFirst (τ v))) → Reach ρ (D.map τ) := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ D hD
  · intro d hd
    refine ⟨Set.range d, Set.finite_range _, ?_⟩
    intro ρ τ h
    have hn (i : Fin 2) : d i ≠ 0 := fun hz ↦ hd (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have v (i : Fin 2) := h (d i) ⟨_, rfl⟩ (hn i)
    convert ((v 0).mul (reach_swap ρ)).mul ((v 1).mul (reach_swap ρ)) using 1
    apply mat_two_ext <;> simp [diagFirst, swap, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal]
  · intro t
    refine ⟨{t.c}, Set.finite_singleton _, ?_⟩
    intro ρ τ h
    have hu : Reach ρ (upper (τ t.c)) := reach_upper fun hz ↦
      h _ rfl (fun e ↦ hz (e ▸ map_zero τ))
    obtain ⟨i, j, hij, v⟩ := t
    rcases eq_zero_or_one i with rfl | rfl <;> rcases eq_zero_or_one j with rfl | rfl
    · exact (hij rfl).elim
    · convert hu using 1
      apply mat_two_ext <;> simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
        Matrix.single, upper]
    · convert ((reach_swap ρ).mul hu).mul (reach_swap ρ) using 1
      apply mat_two_ext <;> simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
        Matrix.single, upper, swap, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (hij rfl).elim
  · intro A D _ _ ha hd
    obtain ⟨s, hs, ha⟩ := ha
    obtain ⟨t, ht, hd⟩ := hd
    refine ⟨s ∪ t, hs.union ht, ?_⟩
    intro ρ τ h
    rw [Matrix.map_mul]
    exact (ha ρ τ (fun v hv ↦ h v (Or.inl hv))).mul (hd ρ τ (fun v hv ↦ h v (Or.inr hv)))

private lemma choose_prime (S : Finset ℚ) : ∃ p : ℕ, p.Prime ∧
    ∀ r ∈ S, r ≠ 0 → padicNorm p r = 1 := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes
    (S.sup (fun r ↦ max r.num.natAbs r.den) + 1)
  have : Fact p.Prime := ⟨hprime⟩
  refine ⟨p, hprime, ?_⟩
  intro r hr hn
  have hb := Finset.le_sup (f := fun t : ℚ ↦ max t.num.natAbs t.den) hr
  have h₁ : ¬ (p : ℤ) ∣ r.num := fun hd ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hn)) (Int.natCast_dvd.mp hd)
    omega
  have h₂ : ¬ p ∣ r.den := fun hd ↦ by
    have := Nat.le_of_dvd r.den_pos hd
    omega
  rw [← Rat.num_div_den r, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr h₁,
    (padicNorm.nat_eq_one_iff _).mpr h₂, div_one]

private lemma norm_zpow_one {p : ℕ} [Fact p.Prime] {v : ℚ} (hn : padicNorm p v = 1)
    (k : ℤ) : padicNorm p (v ^ k) = 1 := by
  have e (n : ℕ) : padicNorm p (v ^ n) = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, padicNorm.mul, ih, hn, mul_one]
  cases k with
  | ofNat n => exact e n
  | negSucc n => rw [zpow_negSucc, ← one_div, padicNorm.div, e]; simp

private lemma sum_min_ne_zero {ι : Type*} (s : Finset ι) (x : ι → ℤ) (f : ι → ℚ)
    {p : ℕ} [Fact p.Prime] (k : ℤ) (lo : ∀ d ∈ s, k ≤ x d)
    (small : ∀ d ∈ s, padicNorm p (f d) ≤ 1)
    (unit : padicNorm p (∑ d ∈ s with x d = k, f d) = 1) :
    ∑ d ∈ s, (p : ℚ) ^ x d * f d ≠ 0 := by
  classical
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let F d := (p : ℚ) ^ (x d - k) * f d
  intro hz
  have hsum : ∑ d ∈ s, F d = 0 := by
    rw [← mul_left_cancel_iff_of_pos (a := (p : ℚ) ^ k) (zpow_pos (by positivity) _)]
    rw [mul_zero, Finset.mul_sum, ← hz]
    apply Finset.sum_congr rfl
    intro d _
    simp only [F, ← mul_assoc, ← zpow_add₀ hp]
    congr 2
    omega
  have hmin : ∑ d ∈ s with x d = k, F d = ∑ d ∈ s with x d = k, f d := by
    apply Finset.sum_congr rfl
    intro d hd
    simp [F, (Finset.mem_filter.mp hd).2]
  have hrest : padicNorm p (∑ d ∈ s with ¬ x d = k, F d) < 1 := by
    apply padicNorm.sum_lt' _ (by decide)
    intro d hd
    obtain ⟨hd, hne⟩ := Finset.mem_filter.mp hd
    have hpos : 0 < x d - k := by have := lo d hd; omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, x d - k = (j : ℤ) + 1 := ⟨(x d - k - 1).toNat, by omega⟩
    have hnat : padicNorm p ((p : ℚ) ^ j) ≤ 1 := by exact_mod_cast padicNorm.of_int ((p : ℤ) ^ j)
    change padicNorm p ((p : ℚ) ^ (x d - k) * f d) < 1
    rw [hj, zpow_add₀ hp, zpow_one, zpow_natCast, padicNorm.mul, padicNorm.mul]
    calc _ ≤ (1 * padicNorm p p) * 1 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hnat (padicNorm.nonneg _))
                (small d hd) (padicNorm.nonneg _) (mul_nonneg zero_le_one (padicNorm.nonneg _))
         _ < 1 := by simpa using (padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  have he := Finset.sum_filter_add_sum_filter_not s (fun d ↦ x d = k) F
  rw [hsum, hmin] at he
  have := congrArg (padicNorm p) (eq_neg_of_add_eq_zero_left he)
  rw [unit, padicNorm.neg] at this
  linarith

private def radius (f : R) : ℕ :=
  f.coeff.support.sup fun d ↦ Finset.univ.sup fun i ↦ (d i).natAbs

-- At fixed first and third coordinates, the difference of transformed exponents is a multiple
-- of the second coordinate vector. Applying the inverse lattice automorphism makes that multiple
-- divide every coordinate of the original difference, bounding its absolute value.
private lemma spread {f : R} {u v : A} (hu : u ∈ f.coeff.support) (hv : v ∈ f.coeff.support)
    (e : A ≃+ A) (hz : e u 2 = e v 2) (hx : e u 0 = e v 0) :
    (e u 1 - e v 1).natAbs ≤ 2 * radius f := by
  by_cases heq : u = v
  · simp [heq]
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Function.ne_iff.mp heq
  let k := e u 1 - e v 1
  have hw : u - v = k • e.symm (exp 1) := by
    apply e.injective
    rw [map_sub, map_zsmul, AddEquiv.apply_symm_apply]
    funext j
    fin_cases j <;> simp [exp, k, hx, hz]
  have he : u i - v i = k * e.symm (exp 1) i := congrFun hw i
  have hl : k.natAbs ≤ (u i - v i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi))
      (Int.natAbs_dvd_natAbs.mpr ⟨_, he⟩)
  have bound (d : A) (hd : d ∈ f.coeff.support) : (d i).natAbs ≤ radius f :=
    (Finset.le_sup (f := fun j ↦ (d j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun t : A ↦ Finset.univ.sup fun j ↦ (t j).natAbs) hd)
  have h₁ := bound u hu
  have h₂ := bound v hv
  have hh := Int.natAbs_add_le (u i) (-v i)
  rw [Int.natAbs_neg] at hh
  change k.natAbs ≤ _
  omega

private def coefficientChoices (f : R) (n : ℕ) : Finset ℚ :=
  Finset.univ.image fun d : f.coeff.support → Fin (2 * radius f + 2) ↦
    ∑ s : f.coeff.support, if d s = 0 then 0 else f.coeff s * (n : ℚ) ^ ((d s).val - 1)

private def face (f : R) (e : A ≃+ A) (k : ℤ) : Finset A :=
  f.coeff.support.filter fun d ↦ e d 2 = k

private def edge (f : R) (e : A ≃+ A) (k l : ℤ) : Finset A :=
  (face f e k).filter fun d ↦ e d 0 = l

private lemma normalized_edge_mem (f : R) (e : A ≃+ A) (k l : ℤ) (n : ℕ)
    (u : A) (hu : u ∈ edge f e k l) (low : ∀ d ∈ edge f e k l, e u 1 ≤ e d 1) :
    ∑ d ∈ edge f e k l, f.coeff d * (n : ℚ) ^ (e d 1 - e u 1) ∈ coefficientChoices f n := by
  classical
  let t := edge f e k l
  have mem (a : A) : a ∈ t ↔ (a ∈ f.coeff.support ∧ e a 2 = k) ∧ e a 0 = l := by
    simp only [t, edge, face, Finset.mem_filter]
  let idx (s : f.coeff.support) : Fin (2 * radius f + 2) :=
    if h : (s : A) ∈ t then
      ⟨(e s 1 - e u 1).toNat + 1, by
        have hd := mem _ |>.mp h
        have hu' := (mem u).mp hu
        have := spread hd.1.1 hu'.1.1 e (hd.1.2.trans hu'.1.2.symm) (hd.2.trans hu'.2.symm)
        omega⟩
    else 0
  refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
  change (∑ s ∈ f.coeff.support.attach, _) = _
  let F (d : A) := f.coeff d * (n : ℚ) ^ (e d 1 - e u 1)
  have hfilter : f.coeff.support.filter (· ∈ t) = t := by
    ext d
    exact Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨((mem d).mp h).1.1, h⟩⟩
  change _ = ∑ d ∈ t, F d
  conv_rhs => rw [← hfilter, Finset.sum_filter, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : (s : A) ∈ t
  · have := low _ hs
    simp [idx, hs, F, Fin.ext_iff, ← zpow_natCast (n : ℚ),
      Int.toNat_of_nonneg (by omega : 0 ≤ e s 1 - e u 1)]
  · simp [idx, hs]


private lemma matching_y {f : R} {e : A ≃+ A} {k l : ℤ} {d u : A}
    (hd : d ∈ edge f e k l) (hu : u ∈ edge f e k l) (hy : e d 1 = e u 1) : d = u := by
  simp only [edge, face, Finset.mem_filter] at hd hu
  apply e.injective
  funext i
  fin_cases i
  · exact hd.2.trans hu.2.symm
  · exact hy
  · exact hd.1.2.trans hu.1.2.symm

-- At the first prime n, the least second-coordinate exponent on an edge gives a unique term
-- of largest n-adic norm. The bound on edge lengths leaves finitely many normalized edge sums.
-- Choose the other prime m to make all their nonzero values m-adic units.
private lemma finite_faces (S : Finset R) :
    ∃ m n : ℕ, m.Prime ∧ n.Prime ∧ ∀ f ∈ S, ∀ (e : A ≃+ A) (k : ℤ),
      (face f e k).Nonempty →
        ∑ d ∈ face f e k, (m : ℚ) ^ e d 0 * ((n : ℚ) ^ e d 1 * f.coeff d) ≠ 0 := by
  classical
  let coeffs := S.biUnion fun f ↦ f.coeff.support.image f.coeff
  obtain ⟨n, hn, cn⟩ := choose_prime coeffs
  obtain ⟨m, hm, cm⟩ := choose_prime (insert (n : ℚ) (coeffs ∪ S.biUnion (coefficientChoices · n)))
  have : Fact n.Prime := ⟨hn⟩
  have : Fact m.Prime := ⟨hm⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hnm : padicNorm m n = 1 := cm _ (Finset.mem_insert_self ..) hn0
  refine ⟨m, n, hm, hn, ?_⟩
  intro f hf e k hs
  let s := face f e k
  obtain ⟨v, hv, hlo⟩ := s.exists_min_image (fun d ↦ e d 0) hs
  let l := e v 0
  let t := edge f e k l
  have hv' : v ∈ t := Finset.mem_filter.mpr ⟨hv, rfl⟩
  obtain ⟨u, hu, hu₀⟩ := t.exists_min_image (fun d ↦ e d 1) ⟨v, hv'⟩
  have ht (d : A) (hd : d ∈ t) : d ∈ s := (Finset.mem_filter.mp hd).1
  have hc (d : A) (hd : d ∈ s) : f.coeff d ∈ coeffs ∧ f.coeff d ≠ 0 := by
    have hd' := (Finset.mem_filter.mp hd).1
    exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hd'⟩,
      Finsupp.mem_support_iff.mp hd'⟩
  let b := ∑ d ∈ t, f.coeff d * (n : ℚ) ^ (e d 1 - e u 1)
  have hb : b ≠ 0 := by
    change ∑ d ∈ t, _ ≠ 0
    simp_rw [mul_comm (f.coeff _)]
    apply sum_min_ne_zero t _ _ (p := n) 0
    · intro d hd; have := hu₀ d hd; omega
    · intro d hd; exact (cn _ (hc d (ht d hd)).1 (hc d (ht d hd)).2).le
    · rw [Finset.sum_eq_single u]
      · exact cn _ (hc u (ht u hu)).1 (hc u (ht u hu)).2
      · intro d hd hne
        obtain ⟨hd, hdiff⟩ := Finset.mem_filter.mp hd
        exact (hne (matching_y hd hu (sub_eq_zero.mp hdiff))).elim
      · simp [hu]
  have hbm : padicNorm m b = 1 := cm b (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨_, hf, normalized_edge_mem f e k l n u hu hu₀⟩))) hb
  apply sum_min_ne_zero s _ _ l hlo
  · intro d hd
    rw [padicNorm.mul, norm_zpow_one hnm, one_mul]
    exact (cm _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hc d hd).1)) (hc d hd).2).le
  · have he : ∑ d ∈ t, (n : ℚ) ^ e d 1 * f.coeff d = (n : ℚ) ^ e u 1 * b := by
      dsimp only [b]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_left_comm, ← zpow_add₀ hn0, add_sub_cancel, mul_comm]
    change padicNorm m (∑ d ∈ t, _) = 1
    rw [he, padicNorm.mul, norm_zpow_one hnm, hbm, one_mul]

private def slicePoly (f : R) (e : A ≃+ A) (k : ℤ) : B :=
  ∑ d ∈ f.coeff.support, Polynomial.monomial (e d 2 - k).toNat
    (AddMonoidAlgebra.single (e d 0, e d 1) (f.coeff d))

private lemma split_twisted_single (g : MulAut M) (d : A) (r : ℚ) :
    splitRing (twist g (AddMonoidAlgebra.single d r)) =
      AddMonoidAlgebra.single ((latticeAction g).toAdditive d 2)
        (AddMonoidAlgebra.single
          ((latticeAction g).toAdditive d 0, (latticeAction g).toAdditive d 1) r) := by
  let e := (latticeAction g).toAdditive
  have he : twist g (AddMonoidAlgebra.single d r) = AddMonoidAlgebra.single (e d) r := by
    simp [twist, e, AddMonoidAlgebra.mapDomainRingEquiv]
    rfl
  rw [he]
  change AddMonoidAlgebra.curryRingEquiv
    ((AddMonoidAlgebra.mapDomainRingEquiv ℚ splitAxes) (AddMonoidAlgebra.single _ r)) = _
  have hs : (AddMonoidAlgebra.mapDomainRingEquiv ℚ splitAxes) (AddMonoidAlgebra.single (e d) r) =
      AddMonoidAlgebra.single (splitAxes (e d)) r := by
    exact AddMonoidAlgebra.domCongr_single (R := ℚ) splitAxes (e d) r
  rw [hs]
  change AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single
    ((e d) 2, (e d) 0, (e d) 1) r) = _
  rw [AddMonoidAlgebra.curryRingEquiv_single]

private lemma expand_twist (f : R) (g : MulAut M) (k : ℤ)
    (lo : ∀ d ∈ f.coeff.support, k ≤ (latticeAction g).toAdditive d 2) :
    splitRing (twist g f) = LaurentPolynomial.T k *
      Polynomial.toLaurent (slicePoly f (latticeAction g).toAdditive k) := by
  classical
  let e := (latticeAction g).toAdditive
  have dec : f = ∑ d ∈ f.coeff.support, AddMonoidAlgebra.single d (f.coeff d) := by
    ext d
    simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  conv_lhs => rw [dec]
  simp only [map_sum, slicePoly, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [split_twisted_single, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
    LaurentPolynomial.single_eq_C_mul_T, mul_left_comm, ← LaurentPolynomial.T_add]
  congr 2
  have := lo d hd
  omega

private lemma eval_slice (f : R) (e : A ≃+ A) (k : ℤ) (a b : ℚˣ)
    (lo : ∀ d ∈ f.coeff.support, k ≤ e d 2) :
    planeEval a b (atZero (slicePoly f e k)) =
      ∑ d ∈ face f e k, (a : ℚ) ^ e d 0 * ((b : ℚ) ^ e d 1 * f.coeff d) := by
  classical
  simp only [slicePoly, map_sum, face, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hz : e d 2 = k
  · simp [hz, atZero, planeEval_single, mul_comm, mul_left_comm]
  · have hk : (e d 2 - k).toNat ≠ 0 := by have := lo d hd; omega
    simp [hz, atZero, Polynomial.coeff_monomial, hk]

private def fromLaurent : LaurentPolynomial Plane →+* K := toK.comp splitRing.symm.toRingHom

private lemma z_ne : embedB Polynomial.X ≠ 0 :=
  fun h ↦ Polynomial.X_ne_zero (embedB_inj (h.trans (map_zero embedB).symm))

private lemma fromLaurent_T (k : ℤ) :
    fromLaurent (LaurentPolynomial.T k) = embedB Polynomial.X ^ k := by
  have hnat (d : ℕ) : fromLaurent (LaurentPolynomial.T (d : ℤ)) = embedB Polynomial.X ^ d := by
    rw [← Polynomial.toLaurent_X_pow]
    exact map_pow embedB _ d
  cases k with
  | ofNat d => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat d
  | negSucc d =>
    rw [zpow_negSucc]
    apply mul_right_cancel₀ (pow_ne_zero (d + 1) z_ne)
    rw [inv_mul_cancel₀ (pow_ne_zero _ z_ne), ← hnat, ← map_mul, ← LaurentPolynomial.T_add]
    rw [show Int.negSucc d + ↑(d + 1) = 0 by omega, LaurentPolynomial.T_zero, map_one]

private lemma reach_twist_of_slice {m n : ℕ} {a b : ℚˣ}
    (ha : (a : ℚ) = m) (hb : (b : ℚ) = n) (f : R) (hf : f ≠ 0)
    (face_ne : ∀ (e : A ≃+ A) (k : ℤ), (face f e k).Nonempty →
      ∑ d ∈ face f e k, (m : ℚ) ^ e d 0 * ((n : ℚ) ^ e d 1 * f.coeff d) ≠ 0)
    (g : MulAut M) : Reach (planeEval a b) (diagFirst (σ g (toK f))) := by
  let ρ := planeEval a b
  let e := (latticeAction g).toAdditive
  have hsup : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply hf
    ext x
    exact DFunLike.congr_fun h x
  obtain ⟨u, hu, hlo⟩ := f.coeff.support.exists_min_image (fun d ↦ e d 2) hsup
  let k := e u 2
  let D := slicePoly f e k
  have hD : ρ (atZero D) ≠ 0 := by
    rw [show ρ (atZero D) = _ from eval_slice f e k a b hlo, ha, hb]
    exact face_ne e k ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  have hreg : Reach ρ (diagFirst (embedB D)) := by
    have h := (Reach.one (ρ := ρ)).regular (diagFirst D) (by simpa [diagFirst, Matrix.det_fin_two])
    convert h using 1
    rw [one_mul]
    apply mat_two_ext <;> simp [diagFirst]
  have hshift : Reach ρ (diagFirst (embedB Polynomial.X)) := by
    simpa only [one_mul, diagFirst] using (Reach.one (ρ := ρ)).shift
  have h := congrArg fromLaurent (expand_twist f g k hlo)
  change fromLaurent (splitRing (twist g f)) =
    fromLaurent (LaurentPolynomial.T k * Polynomial.toLaurent D) at h
  rw [map_mul, fromLaurent_T] at h
  change toK (splitRing.symm (splitRing _)) = _ * embedB D at h
  rw [RingEquiv.symm_apply_apply] at h
  rw [σ_toK, h]
  exact reach_diag_mul (reach_diag_zpow z_ne hshift k) hreg

private lemma choose_specialization (s : Set K) (hs : s.Finite) :
    ∃ (m n : ℕ) (a b : ℚˣ), (a : ℚ) = m ∧ (b : ℚ) = n ∧
      ∀ v ∈ s, v ≠ 0 → ∀ g : MulAut M, Reach (planeEval a b) (diagFirst (σ g v)) := by
  classical
  choose num den hden eqn using fun x : K ↦ IsFractionRing.div_surjective R x
  let F := hs.toFinset.image num ∪ hs.toFinset.image den
  obtain ⟨m, n, hm, hn, hface⟩ := finite_faces F
  let a := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm.ne_zero)
  let b := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn.ne_zero)
  refine ⟨m, n, a, b, rfl, rfl, ?_⟩
  intro v hv hnz g
  have he : v = toK (num v) / toK (den v) := (eqn v).symm
  have hnum : num v ≠ 0 := by
    intro h
    apply hnz
    rw [he, h, map_zero, zero_div]
  have hd : den v ≠ 0 := nonZeroDivisors.ne_zero (hden v)
  have hnmem : num v ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hv))
  have hdmem : den v ∈ F :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hv))
  have h₁ := reach_twist_of_slice (a := a) (b := b) rfl rfl _ hnum (hface _ hnmem) g
  have h₂ := reach_twist_of_slice (a := a) (b := b) rfl rfl _ hd (hface _ hdmem) g
  have hd' : σ g (toK (den v)) ≠ 0 := (map_ne_zero (σ g)).mpr (by
    intro h; exact hd (IsFractionRing.injective R K (h.trans (map_zero toK).symm)))
  rw [he, map_div₀, div_eq_mul_inv]
  exact reach_diag_mul h₁ (reach_diag_inv hd' h₂)

private lemma rank_three_not_fg : ¬ Group.FG (MulAut M) := by
  intro hfg
  obtain ⟨s, hs, hgen⟩ := fg_twisted_generators hfg
  have hdet (f : MulAut M) : (reducedJac f).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (reducedGL f).isUnit).ne_zero
  choose t ht hτ using fun f : MulAut M ↦ finite_scalars (reducedJac f) (hdet f)
  let T := ⋃ f ∈ s, t f
  obtain ⟨m, n, a, b, ha, hb, h⟩ := choose_specialization T (hs.biUnion fun f _ ↦ ht f)
  apply witness_not_reach m n a b (by exact_mod_cast ha) (by exact_mod_cast hb)
  apply hgen
  intro f hf g
  exact hτ f _ (σ g) fun v hv hnz ↦ h v (Set.mem_iUnion₂.mpr ⟨f, hf, hv⟩) hnz g

end

/--
Resolved false: the Kourovka Archive answers 5.49(a) "No": the automorphism group `A_(3,2)` of the
free metabelian group of rank `3` is not finitely generated (Bachmuth and Mochizuki, The nonfinite
generation of Aut(G), G free metabelian of rank 3, Trans. Amer. Math. Soc. 270 (1982)), although
`A_(m,2)` is finitely generated for `m ≠ 3`. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 5.49 (V. N. Remeslennikov); resolution: (a) S. Bachmuth and H.
Y. Mochizuki, The nonfinite generation of Aut(G), G free metabelian of rank 3, Trans. Amer. Math.
Soc. 270 (1982), 693-700, and Aut(F) → Aut(F/F'') is surjective for free group F of rank ≥ 4, Trans.
Amer. Math. Soc. 292 (1985), 81-101; (b) V. Shpilrain, Automorphisms of F/R' groups, Internat. J.
Algebra Comput. 1 (1991), 177-184, Kourovka Archive, Problem 5.49: a) No: A_(3,2) is not finitely
generated, although A_(m,2) is whenever m ≠ 3 (Bachmuth-Mochizuki); b) No (Shpilrain),
https://doi.org/10.1090/S0002-9947-1982-0645339-3.
-/
public theorem freeSolubleAutomorphismGroupsFG_refuted : ¬ freeSolubleAutomorphismGroupsFG
    := by
  intro h
  exact rank_three_not_fg (h 3 2)

end MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted
