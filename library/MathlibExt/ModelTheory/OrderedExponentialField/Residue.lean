/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.StandardPart
public import MathlibExt.ModelTheory.OrderedExponentialField.Basic

/-!
# Residue exponential fields

Mathlib gives an ordered field `K` its natural valuation `ArchimedeanClass.addValuation K`, which
maps an element to its archimedean class, together with the valuation ring
`ArchimedeanClass.FiniteElement K` and the ordered residue field
`ArchimedeanClass.FiniteResidueField K`. This file states the defining properties of these objects
in the terms used for ordered exponential fields, defines when an exponential is compatible with the
natural valuation, and constructs the exponential which a compatible one induces on the residue
field.

## Main definitions

* `OrderedExponentialField.naturalValuationRing`, `OrderedExponentialField.infinitesimals`,
  `OrderedExponentialField.positiveUnits`: the valuation ring, the infinitesimals and the group of
  positive units of the natural valuation.
* `OrderedExponentialField.Exponential.IsVCompatible`: exponentials compatible with the natural
  valuation.
* `OrderedExponentialField.Exponential.IsVCompatible.residue`: the residue exponential.

## Main results

* `OrderedExponentialField.Exponential.IsVCompatible.exp_residue`: the residue exponential maps the
  residue of `a` to the residue of `exp a`.
* `OrderedExponentialField.Exponential.isVCompatible_of_archimedean`,
  `OrderedExponentialField.residueIso_exp`: over an archimedean field every exponential is
  compatible with the natural valuation, and the field is isomorphic to its residue exponential
  field.

## References

* [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
  (Chapter 2)][krapp2019thesis] (not read; unverified)
-/

@[expose] public section

namespace OrderedExponentialField

open ArchimedeanClass

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The natural valuation -/

/-- **Archimedean equivalence.** Let $K$ be a linearly ordered field and let $v$ be its natural
valuation, which maps an element to its archimedean class. For $x, y \in K$, $v(x) = v(y)$ if and
only if there is a positive integer $m$ with $|y| \le m |x|$ and $|x| \le m |y|$. -/
theorem naturalValuation_eq_iff (x y : K) :
    addValuation K x = addValuation K y ↔
      ∃ m : ℕ, 0 < m ∧ |y| ≤ m * |x| ∧ |x| ≤ m * |y| := by
  simp only [addValuation_apply, mk_eq_mk, nsmul_eq_mul]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m + n + 1, by lia, hm.trans ?_, hn.trans ?_⟩ <;>
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by lia)) (abs_nonneg _)
  · rintro ⟨m, -, hx, hy⟩
    exact ⟨⟨m, hx⟩, m, hy⟩

/-- **Order of the natural valuation.** Let $K$ be a linearly ordered field with natural valuation
$v$. For $x, y \in K$, $v(y) < v(x)$ if and only if $m |x| < |y|$ for every positive integer
$m$. -/
theorem naturalValuation_lt_iff (x y : K) :
    addValuation K y < addValuation K x ↔ ∀ m : ℕ, 0 < m → m * |x| < |y| := by
  simp only [addValuation_apply, mk_lt_mk, nsmul_eq_mul]
  refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
  obtain rfl | hm := m.eq_zero_or_pos
  · rw [Nat.cast_zero, zero_mul]
    exact (abs_nonneg x).trans_lt (by simpa using h 1 one_pos)
  · exact h m hm

variable (K) in
/-- **Value group of the natural valuation.** For a linearly ordered field $K$ with natural
valuation $v$, this is the ordered abelian group of the values of $v$ other than $\infty$. The class
of $x y$ is the sum of the classes of $x$ and $y$, and the class of $1$ is zero. -/
abbrev NaturalValueGroup : Type _ := AddUnits (ArchimedeanClass K)

/-- **Natural valuation on nonzero elements.** For a linearly ordered field $K$, this is the group
homomorphism from the multiplicative group $K^\times$ to the value group of the natural valuation
which maps a nonzero element to its archimedean class. -/
def unitValue : Additive Kˣ →+ NaturalValueGroup K where
  toFun x := ⟨mk (x.toMul : K), mk ((x.toMul⁻¹ : Kˣ) : K),
    by rw [← mk_mul, Units.mul_inv, mk_one], by rw [← mk_mul, Units.inv_mul, mk_one]⟩
  map_zero' := AddUnits.ext rfl
  map_add' _ _ := AddUnits.ext rfl

theorem coe_unitValue (x : Kˣ) :
    (unitValue (Additive.ofMul x) : ArchimedeanClass K) = addValuation K (x : K) := rfl

/-- **The value group consists of the values of nonzero elements.** For a linearly ordered field
$K$, every element of the value group of the natural valuation is the class of some element of
$K^\times$. -/
theorem unitValue_surjective : Function.Surjective (unitValue (K := K)) := by
  intro a
  obtain ⟨x, hx⟩ := mk_surjective K (a : ArchimedeanClass K)
  have h0 : x ≠ 0 := by
    rintro rfl
    have h := a.add_neg
    rw [← hx, mk_zero, top_add] at h
    exact top_ne_zero h
  exact ⟨Additive.ofMul (Units.mk0 x h0), AddUnits.ext hx⟩

variable (K) in
/-- **Valuation ring of the natural valuation.** For a linearly ordered field $K$ with natural
valuation $v$, this is the ring $\mathcal{O}_v = \{x \in K \mid v(x) \ge 0\}$. -/
noncomputable def naturalValuationRing : ValuationSubring K :=
  (addValuation K).toValuation.valuationSubring

@[simp]
theorem mem_naturalValuationRing {x : K} :
    x ∈ naturalValuationRing K ↔ 0 ≤ addValuation K x := Iff.rfl

variable (K) in
/-- **Infinitesimals.** For a linearly ordered field $K$ with natural valuation $v$, this is the set
$\mathcal{I}_v = \{x \in K \mid v(x) > 0\}$. -/
def infinitesimals : Set K := {x | 0 < addValuation K x}

@[simp]
theorem mem_infinitesimals {x : K} : x ∈ infinitesimals K ↔ 0 < addValuation K x := Iff.rfl

theorem zero_mem_infinitesimals : (0 : K) ∈ infinitesimals K := by
  simp [infinitesimals, lt_top_iff_ne_top]

/-- **The infinitesimals form the maximal ideal.** For a linearly ordered field $K$ with natural
valuation $v$, an element of the valuation ring $\mathcal{O}_v$ is in its maximal ideal if and only
if it is in $\mathcal{I}_v$. -/
theorem mem_maximalIdeal_iff (x : naturalValuationRing K) :
    x ∈ IsLocalRing.maximalIdeal (naturalValuationRing K) ↔ x.1 ∈ infinitesimals K := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact FiniteElement.not_isUnit_iff_mk_pos

variable (K) in
/-- **Positive units.** For a linearly ordered field $K$ with natural valuation $v$, this is the
group $\mathcal{U}_v^{>0} = \{x \in K^{>0} \mid v(x) = 0\}$, a subgroup of the multiplicative group
$K^{>0}$ of positive elements of $K$. -/
def positiveUnits : Subgroup {x : K // 0 < x} where
  carrier := {x | addValuation K x.1 = 0}
  mul_mem' {x y} hx hy := by
    change mk (x.1 * y.1) = 0
    rw [mk_mul, show mk x.1 = 0 from hx, show mk y.1 = 0 from hy, add_zero]
  one_mem' := mk_one
  inv_mem' {x} hx := by
    change mk (x.1⁻¹) = 0
    rw [mk_inv, show mk x.1 = 0 from hx, neg_zero]

@[simp]
theorem mem_positiveUnits {x : {x : K // 0 < x}} :
    x ∈ positiveUnits K ↔ addValuation K x.1 = 0 := Iff.rfl

theorem mem_image_positiveUnits {x : K} :
    x ∈ Subtype.val '' (positiveUnits K : Set {x : K // 0 < x}) ↔ 0 < x ∧ mk x = 0 :=
  ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨y.2, hy⟩, fun h ↦ ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

/-- **Order of the residue field.** Let $K$ be a linearly ordered field with natural valuation $v$,
and let $a \in \mathcal{O}_v$. The residue of $a$ in the ordered residue field
$\mathcal{O}_v / \mathcal{I}_v$ is positive if and only if $a$ is greater than every element of
$\mathcal{I}_v$. -/
theorem residue_pos_iff (a : FiniteElement K) :
    0 < FiniteResidueField.mk a ↔ ∀ x ∈ infinitesimals K, x < a.1 := by
  rw [← map_zero FiniteResidueField.mk, FiniteResidueField.mk_lt_mk, map_zero, ne_comm,
    FiniteResidueField.mk_ne_zero]
  constructor
  · rintro ⟨ha, h0⟩ x hx
    refine lt_of_mk_lt_mk_of_nonneg ?_ (le_of_lt ha)
    rwa [h0]
  · intro h
    refine ⟨h 0 zero_mem_infinitesimals, le_antisymm (not_lt.1 fun h' ↦ (h _ h').false) a.2⟩

theorem finiteResidueField_mk_surjective :
    Function.Surjective (FiniteResidueField.mk (K := K)) := by
  intro x
  induction x with | mk a
  exact ⟨a, rfl⟩

/-! ### Compatible exponentials and the residue exponential -/

namespace Exponential

/-- **Exponential compatible with the natural valuation.** Let $K$ be a linearly ordered field with
natural valuation $v$. An exponential $\exp$ on $K$ is $v$-compatible if
$\exp(\mathcal{O}_v) = \mathcal{U}_v^{>0}$ and $\exp(\mathcal{I}_v) = 1 + \mathcal{I}_v$, where
$\mathcal{O}_v$ is the valuation ring, $\mathcal{I}_v$ is the set of infinitesimals and
$\mathcal{U}_v^{>0}$ is the group of positive units.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
def IsVCompatible (E : Exponential K) : Prop :=
  E.exp '' (naturalValuationRing K : Set K) =
      Subtype.val '' (positiveUnits K : Set {x : K // 0 < x}) ∧
    E.exp '' infinitesimals K = (fun x ↦ 1 + x) '' infinitesimals K

namespace IsVCompatible

variable {E : Exponential K} (h : E.IsVCompatible)

include h

theorem mk_exp {a : K} (ha : 0 ≤ mk a) : mk (E.exp a) = 0 :=
  (mem_image_positiveUnits.1 (h.1.subset ⟨a, ha, rfl⟩)).2

theorem exists_exp_eq {b : K} (hb : 0 < b) (hb' : mk b = 0) : ∃ a, 0 ≤ mk a ∧ E.exp a = b :=
  h.1.superset (mem_image_positiveUnits.2 ⟨hb, hb'⟩)

theorem mk_exp_sub_exp_pos {a b : K} (hb : 0 ≤ mk b) :
    0 < mk (E.exp a - E.exp b) ↔ 0 < mk (a - b) := by
  have key : E.exp (a - b) - 1 = (E.exp a - E.exp b) / E.exp b := by
    rw [exp_sub, sub_div, div_self (E.exp_ne_zero b)]
  have h1 : mk (E.exp a - E.exp b) = mk (E.exp (a - b) - 1) := by
    rw [key, mk_div, h.mk_exp hb, sub_zero]
  rw [h1]
  constructor
  · intro hab
    obtain ⟨x, hx, hxe⟩ := h.2.superset ⟨_, hab, add_sub_cancel 1 (E.exp (a - b))⟩
    rwa [← E.exp_injective hxe]
  · intro hab
    obtain ⟨x, hx, hxe⟩ := h.2.subset ⟨_, hab, rfl⟩
    rw [← hxe]
    simpa using hx

/-- The function which maps the residue of `a` to the residue of `exp a`. -/
noncomputable def residueFun (r : FiniteResidueField K) : FiniteResidueField K :=
  .mk (.mk (E.exp (Function.surjInv finiteResidueField_mk_surjective r).1)
    (h.mk_exp (Function.surjInv finiteResidueField_mk_surjective r).2).ge)

theorem residueFun_mk (a : FiniteElement K) :
    h.residueFun (.mk a) = .mk (.mk (E.exp a.1) (h.mk_exp a.2).ge) := by
  refine FiniteResidueField.mk_eq_mk.2 ((h.mk_exp_sub_exp_pos a.2).2 ?_)
  exact FiniteResidueField.mk_eq_mk.1 (Function.surjInv_eq finiteResidueField_mk_surjective _)

theorem residueFun_add (r s : FiniteResidueField K) :
    h.residueFun (r + s) = h.residueFun r * h.residueFun s := by
  obtain ⟨a, rfl⟩ := finiteResidueField_mk_surjective r
  obtain ⟨b, rfl⟩ := finiteResidueField_mk_surjective s
  rw [← map_add, residueFun_mk, residueFun_mk, residueFun_mk, ← map_mul]
  exact congrArg _ (FiniteElement.ext (E.exp_add a.1 b.1))

theorem residueFun_strictMono : StrictMono h.residueFun := by
  intro r s hrs
  obtain ⟨a, rfl⟩ := finiteResidueField_mk_surjective r
  obtain ⟨b, rfl⟩ := finiteResidueField_mk_surjective s
  obtain ⟨hab, hne⟩ := FiniteResidueField.mk_lt_mk.1 hrs
  have hab' : a.1 < b.1 := hab
  rw [residueFun_mk, residueFun_mk, FiniteResidueField.mk_lt_mk]
  refine ⟨(FiniteElement.mk_lt_mk _ _ _ _).2 (E.exp_strictMono hab'), fun heq ↦ hne ?_⟩
  rw [FiniteResidueField.mk_eq_mk] at heq ⊢
  exact (h.mk_exp_sub_exp_pos b.2).1 heq

theorem residueFun_pos (r : FiniteResidueField K) : 0 < h.residueFun r := by
  obtain ⟨a, rfl⟩ := finiteResidueField_mk_surjective r
  rw [residueFun_mk, residue_pos_iff]
  exact fun x hx ↦ lt_of_mk_lt_mk_of_nonneg ((h.mk_exp a.2).trans_lt hx) (E.exp_pos _).le

theorem exists_residueFun_eq {s : FiniteResidueField K} (hs : 0 < s) :
    ∃ r, h.residueFun r = s := by
  obtain ⟨b, rfl⟩ := finiteResidueField_mk_surjective s
  obtain ⟨a, ha, hab⟩ := h.exists_exp_eq
    ((residue_pos_iff b).1 hs 0 zero_mem_infinitesimals) (FiniteResidueField.mk_ne_zero.1 hs.ne')
  exact ⟨.mk (.mk a ha), (h.residueFun_mk _).trans (congrArg _ (FiniteElement.ext hab))⟩

/-- **Residue exponential.** Let $K$ be a linearly ordered field with natural valuation $v$ and let
$\exp$ be a $v$-compatible exponential on $K$. The residue exponential is the exponential on the
ordered residue field $\overline{K} = \mathcal{O}_v / \mathcal{I}_v$ which maps the residue of $a$
to the residue of $\exp(a)$, for every $a \in \mathcal{O}_v$. Together with it, $\overline{K}$ is
the residue exponential field of $(K, \exp)$.

Source: [L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*
(Chapter 2, pp. 7–13)][krapp2019thesis] (not read; unverified). -/
noncomputable def residue : Exponential (FiniteResidueField K) :=
  .ofFun h.residueFun h.residueFun_add h.residueFun_strictMono h.residueFun_pos
    fun _ ↦ h.exists_residueFun_eq

/-- **Values of the residue exponential.** Let $K$ be a linearly ordered field with natural
valuation $v$ and let $\exp$ be a $v$-compatible exponential on $K$. For every
$a \in \mathcal{O}_v$, $\exp(a)$ is in $\mathcal{O}_v$ and the residue exponential maps the residue
of $a$ to the residue of $\exp(a)$. -/
theorem exp_residue (a : FiniteElement K) :
    h.residue.exp (.mk a) = .mk (.mk (E.exp a.1) (h.mk_exp a.2).ge) := h.residueFun_mk a

end IsVCompatible

end Exponential

/-! ### Archimedean fields -/

section Archimedean

variable [Archimedean K]

/-- **Value group of an archimedean field.** For an archimedean linearly ordered field $K$, the
value group of the natural valuation is $\{0\}$. -/
theorem naturalValueGroup_eq_zero_of_archimedean (a : NaturalValueGroup K) : a = 0 := by
  obtain ⟨x, rfl⟩ := unitValue_surjective a
  exact AddUnits.ext (mk_eq_zero_of_archimedean x.toMul.ne_zero)

theorem mk_nonneg_of_archimedean (x : K) : 0 ≤ mk x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · exact (mk_eq_zero_of_archimedean hx).ge

/-- **Valuation ring of an archimedean field.** For an archimedean linearly ordered field $K$ with
natural valuation $v$, $\mathcal{O}_v = K$. -/
theorem naturalValuationRing_eq_top_of_archimedean : naturalValuationRing K = ⊤ :=
  top_unique fun x _ ↦ mk_nonneg_of_archimedean x

/-- **Infinitesimals of an archimedean field.** For an archimedean linearly ordered field $K$ with
natural valuation $v$, $\mathcal{I}_v = \{0\}$. -/
theorem infinitesimals_eq_of_archimedean : infinitesimals K = {0} := by
  ext x
  refine ⟨fun hx ↦ by_contra fun h0 ↦ ?_, fun hx ↦ hx ▸ zero_mem_infinitesimals⟩
  exact (mem_infinitesimals.1 hx).ne' (mk_eq_zero_of_archimedean h0)

/-- **Exponentials on archimedean fields are compatible.** Every exponential on an archimedean
linearly ordered field $K$ is compatible with the natural valuation of $K$. -/
theorem Exponential.isVCompatible_of_archimedean (E : Exponential K) : E.IsVCompatible := by
  refine ⟨?_, by simp [infinitesimals_eq_of_archimedean]⟩
  ext y
  rw [mem_image_positiveUnits]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨E.exp_pos x, mk_eq_zero_of_archimedean (E.exp_ne_zero x)⟩
  · rintro ⟨hy, -⟩
    obtain ⟨x, hx⟩ := E.exists_exp_eq hy
    exact ⟨x, mk_nonneg_of_archimedean x, hx⟩

variable (K) in
/-- **Residue field of an archimedean field.** For an archimedean linearly ordered field $K$ with
natural valuation $v$, the residue map $K = \mathcal{O}_v \to \mathcal{O}_v / \mathcal{I}_v$ is an
isomorphism of ordered fields. -/
noncomputable def residueIso : K ≃+*o FiniteResidueField K where
  toRingEquiv := RingEquiv.ofBijective
    (FiniteResidueField.ofArchimedean (OrderRingHom.id K) : K →+* FiniteResidueField K)
    ⟨FiniteResidueField.ofArchimedean_injective _, fun r ↦ by
      obtain ⟨a, rfl⟩ := finiteResidueField_mk_surjective r
      exact ⟨a.1, rfl⟩⟩
  map_le_map_iff' := (OrderHomClass.mono (FiniteResidueField.ofArchimedean (OrderRingHom.id K))
    |>.strictMono_of_injective (FiniteResidueField.ofArchimedean_injective _)).le_iff_le

/-- **Residue exponential field of an archimedean field.** Let $\exp$ be an exponential on an
archimedean linearly ordered field $K$. The isomorphism from $K$ onto its ordered residue field maps
$\exp$ to the residue exponential, so the ordered exponential field $(K, \exp)$ is isomorphic to its
residue exponential field. -/
theorem residueIso_exp (E : Exponential K) (x : K) :
    residueIso K (E.exp x) = E.isVCompatible_of_archimedean.residue.exp (residueIso K x) :=
  (E.isVCompatible_of_archimedean.exp_residue (.mk x (mk_nonneg_of_archimedean x))).symm

end Archimedean

end OrderedExponentialField
