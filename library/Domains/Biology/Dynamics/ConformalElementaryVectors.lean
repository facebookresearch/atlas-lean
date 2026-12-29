/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conformal sums of elementary vectors in polyhedral cones

A sum of vectors is conformal when it has no cancellations: every summand has, in each
coordinate, either the entry `0` or the sign of the sum. Müller and Regensburger show that every
nonzero vector of an s-cone, the vectors of a linear subspace with some coordinates nonnegative
(such as a steady-state flux cone), is a conformal sum of support-minimal vectors, the elementary
modes of metabolic pathway analysis. In an s-cone, support-minimal, support-wise
non-decomposable and conformally non-decomposable vectors coincide, and there are finitely many
of them up to positive scaling. Every nonzero vector of a polyhedral cone `{x | 0 ≤ A x}` is
likewise a conformal sum of its conformally non-decomposable vectors, which serve as its
elementary vectors. In a closed orthant, these are exactly the vectors spanning an extreme ray of
the cone's intersection with the orthant.

## Main definitions

* `Conforms y x`: the sign vector of `y` is at most that of `x`.
* `IsSupportwiseNonDecomposable C x`, `IsConformallyNonDecomposable C x`: the source's swND and
  cND vectors of a convex cone containing `0`. Its SM vectors are
  `WantedExt.Biology.ElementaryModesWanted.IsElementaryMode`.
* `sCone S D`: the vectors of a subspace `S` that are nonnegative on the coordinates in `D`.
* `polyhedralCone A`: the cone `{x | 0 ≤ A x}`.
* `orthant σ`: the closed orthant of the vectors whose sign vector is at most `σ`.

## Main results

* `fluxCone_eq_sCone`: the steady-state flux cone `fluxCone` is the s-cone of the kernel.
* `exists_conformal_sum_of_mem_sCone`: every nonzero vector of an s-cone is a conformal sum of
  linearly independent support-minimal vectors, at most the dimension of the subspace and at
  most the size of the support many.
* `eq_smul_of_sign_eq`, `exists_finset_isElementaryMode`: support-minimal vectors with the same
  sign vector are positive multiples of each other, so there are finitely many up to scaling.
* `isElementaryMode_iff`: in an s-cone, SM, swND and cND coincide.
* `exists_conformal_sum_of_mem_polyhedralCone`, `exists_finset_isConformallyNonDecomposable`:
  the decomposition into cND vectors and their finiteness for polyhedral cones.
* `isConformallyNonDecomposable_iff_isExtremeRay`: in a closed orthant containing `x`, `x` is cND
  in a cone exactly when it spans an extreme ray of the cone's intersection with the orthant.

## Implementation notes

Vectors are real functions on an index type `ι`, and an s-cone takes any set `D` of nonnegative
coordinates; the source orders them last. The definitions allow any index type, except that
`polyhedralCone` needs finitely many columns; the theorems on s-cones and polyhedral cones assume
finitely many coordinates (and finitely many rows), while
`isConformallyNonDecomposable_iff_isExtremeRay` assumes neither. Cones are Mathlib's
`PointedCone`s, convex cones containing `0` that may contain lines, so that support-minimal vectors
are `IsElementaryMode` and extreme rays are the face-based `IsExtremeRay` of
`Domains.Biology.Dynamics.ElementaryModes`.

## References

* [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral geometry
  and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016),
  90)][muller2016elementary]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ConformalElementaryVectors

open WantedExt.Biology.ElementaryModesWanted
open scoped Matrix

variable {ι : Type*}

/-- **Conformal vectors.** A vector $y \in \mathbb R^\iota$ conforms to $x$, written
$\operatorname{sign}(y) \le \operatorname{sign}(x)$, if every nonzero entry of $y$ has the sign of
the same entry of $x$: for each $i$, $y_i = 0$ or
$\operatorname{sign}(y_i) = \operatorname{sign}(x_i)$. A sum $x = \sum_{e \in E} e$ is conformal
when every summand conforms to $x$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 2.1, and Theorem 3 in Section 3.1)][muller2016elementary]. -/
def Conforms (y x : ι → ℝ) : Prop :=
  ∀ i, y i ≠ 0 → SignType.sign (y i) = SignType.sign (x i)

/-- **Support-wise non-decomposable vectors.** A nonzero vector $x$ of a convex cone
$C \subseteq \mathbb R^\iota$ containing $0$ is support-wise non-decomposable (swND) if, whenever
$x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ whose supports lie in that of $x$, the supports of
$x_1$ and $x_2$ are equal.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 2.3, (swND))][muller2016elementary]. -/
def IsSupportwiseNonDecomposable (C : PointedCone ℝ (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₁ ≠ 0 → x₂ ≠ 0 →
    Function.support x₁ ⊆ Function.support x → Function.support x₂ ⊆ Function.support x →
      x = x₁ + x₂ → Function.support x₁ = Function.support x₂

/-- **Conformally non-decomposable vectors.** A nonzero vector $x$ of a convex cone
$C \subseteq \mathbb R^\iota$ containing $0$ is conformally non-decomposable (cND) if, whenever
$x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ that conform to $x$ (`Conforms`), $x_1 = \lambda x_2$
for some $\lambda > 0$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 2.3, (cND))][muller2016elementary]. -/
def IsConformallyNonDecomposable (C : PointedCone ℝ (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₁ ≠ 0 → x₂ ≠ 0 → Conforms x₁ x → Conforms x₂ x →
    x = x₁ + x₂ → ∃ c : ℝ, 0 < c ∧ x₁ = c • x₂

/-- **s-cones.** For a linear subspace $S \subseteq \mathbb R^\iota$ and a set $D$ of coordinates,
the s-cone $C(S, D) = \{x \in S : x_i \ge 0 \text{ for } i \in D\}$. For
$\iota = \{1, \dots, r\}$ and $D$ the last $d$ coordinates this is the source's $C(S, d)$; any set
of coordinates is allowed here.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, the definition of C(S, d))][muller2016elementary], stated there for the last $d$
coordinates. -/
def sCone (S : Submodule ℝ (ι → ℝ)) (D : Set ι) : PointedCone ℝ (ι → ℝ) where
  carrier := {x | x ∈ S ∧ ∀ i ∈ D, 0 ≤ x i}
  zero_mem' := ⟨S.zero_mem, fun _ _ => le_rfl⟩
  add_mem' := fun ha hb =>
    ⟨S.add_mem ha.1 hb.1, fun i hi => add_nonneg (ha.2 i hi) (hb.2 i hi)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ x hx
    exact ⟨S.smul_mem c hx.1, fun i hi => mul_nonneg hc (hx.2 i hi)⟩

-- `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.polyhedralCone` is the set
-- `{x | A x ≤ 0}` for `Fin` indices. This cone follows the source's sign convention `A x ≥ 0`
-- and is a `PointedCone` for any row type and any finite column type, as the lift to `ι ⊕ κ` and
-- the cone predicates need.
/-- **Polyhedral cones.** For a finite set $\iota$ of coordinates and a real matrix $A$ with rows
indexed by a set $\kappa$ and columns indexed by $\iota$, the cone
$\{x \in \mathbb R^\iota : Ax \ge 0\}$ cut out by the homogeneous inequalities $(Ax)_j \ge 0$,
$j \in \kappa$. It is a polyhedral cone when $\kappa$ is finite.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 2.2)][muller2016elementary]. -/
def polyhedralCone [Fintype ι] {κ : Type*} (A : Matrix κ ι ℝ) : PointedCone ℝ (ι → ℝ) where
  carrier := {x | ∀ j, 0 ≤ (A *ᵥ x) j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact add_nonneg (hx j) (hy j)
  smul_mem' := by
    rintro ⟨c, hc⟩ x hx j
    change 0 ≤ (A *ᵥ (c • x)) j
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hx j)

/-- Signs agree at a nonzero real exactly when the product is positive. -/
private theorem sign_eq_sign_iff {a b : ℝ} (ha : a ≠ 0) :
    SignType.sign a = SignType.sign b ↔ 0 < a * b := by
  rcases ha.lt_or_gt with ha | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [sign_neg ha, sign_neg hb, mul_pos_of_neg_of_neg ha hb]
  · simp [sign_neg ha]
  · rw [sign_neg ha, sign_pos hb]
    exact ⟨fun h => absurd h (by decide), fun h => by nlinarith⟩
  · rw [sign_pos ha, sign_neg hb]
    exact ⟨fun h => absurd h (by decide), fun h => by nlinarith⟩
  · simp [sign_pos ha]
  · simp [sign_pos ha, sign_pos hb, mul_pos ha hb]

/-- **Closed orthants.** For a sign vector $\sigma \in \{-, 0, +\}^\iota$, the closed orthant
$O = \{x : \operatorname{sign}(x) \le \sigma\}$ is the set of vectors whose nonzero entries have
the signs that $\sigma$ prescribes.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 2.1)][muller2016elementary]. -/
def orthant (σ : ι → SignType) : PointedCone ℝ (ι → ℝ) where
  carrier := {x | ∀ i, x i ≠ 0 → SignType.sign (x i) = σ i}
  zero_mem' := fun _ h => absurd rfl h
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i ≠ 0 at hi
    change SignType.sign (x i + y i) = σ i
    by_cases hxi : x i = 0
    · rw [hxi, zero_add] at hi ⊢
      exact hy i hi
    by_cases hyi : y i = 0
    · rw [hyi, add_zero] at hi ⊢
      exact hx i hi
    have h1 : 0 < x i * y i := (sign_eq_sign_iff hxi).mp ((hx i hxi).trans (hy i hyi).symm)
    have h2 := mul_self_pos.mpr hxi
    rw [← hx i hxi]
    exact (sign_eq_sign_iff hi).mpr (by nlinarith)
  smul_mem' := by
    rintro ⟨c, hc⟩ x hx i hi
    change c * x i ≠ 0 at hi
    change SignType.sign (c * x i) = σ i
    have hxi : x i ≠ 0 := right_ne_zero_of_mul hi
    have hc0 : 0 < c := lt_of_le_of_ne hc (Ne.symm (left_ne_zero_of_mul hi))
    have h2 := mul_self_pos.mpr hxi
    rw [← hx i hxi]
    exact (sign_eq_sign_iff hi).mpr (by nlinarith)

/-- **Flux cones are s-cones.** The steady-state flux cone of a stoichiometric matrix $N$ with
irreversible reactions $\mathrm{irrev}$ (`fluxCone`) is the s-cone of the subspace $\ker N$ and
the coordinates $\mathrm{irrev}$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, after Definition 1)][muller2016elementary]. -/
theorem fluxCone_eq_sCone [Fintype ι] {κ : Type*} (N : Matrix κ ι ℝ) (irrev : Set ι) :
    fluxCone N irrev = sCone (LinearMap.ker (Matrix.mulVecLin N)) irrev := by
  ext v
  exact Iff.rfl

private theorem mem_sCone {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x : ι → ℝ} :
    x ∈ sCone S D ↔ x ∈ S ∧ ∀ i ∈ D, 0 ≤ x i :=
  Iff.rfl

private theorem conforms_iff {y x : ι → ℝ} : Conforms y x ↔ ∀ i, y i ≠ 0 → 0 < y i * x i :=
  forall_congr' fun _ => forall_congr' fun hy => sign_eq_sign_iff hy

private theorem conforms_refl (x : ι → ℝ) : Conforms x x := fun _ _ => rfl

private theorem conforms_zero (x : ι → ℝ) : Conforms 0 x := fun _ h => absurd rfl h

private theorem Conforms.support_subset {y x : ι → ℝ} (h : Conforms y x) :
    Function.support y ⊆ Function.support x := by
  intro i hi hx
  have := conforms_iff.mp h i hi
  rw [hx, mul_zero] at this
  exact lt_irrefl _ this

private theorem Conforms.trans {z y x : ι → ℝ} (hzy : Conforms z y) (hyx : Conforms y x) :
    Conforms z x := fun i hi => (hzy i hi).trans (hyx i (hzy.support_subset hi))

private theorem Conforms.smul {y x : ι → ℝ} (h : Conforms y x) {c : ℝ} (hc : 0 < c) :
    Conforms (c • y) x := by
  rw [conforms_iff] at h ⊢
  intro i hi
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  have := h i (right_ne_zero_of_mul hi)
  nlinarith

private theorem Conforms.add {y z x : ι → ℝ} (hy : Conforms y x) (hz : Conforms z x) :
    Conforms (y + z) x := by
  rw [conforms_iff] at hy hz ⊢
  intro i hi
  simp only [Pi.add_apply] at hi ⊢
  have h1 : 0 ≤ y i * x i := by
    by_cases h : y i = 0
    · simp [h]
    · exact (hy i h).le
  have h2 : 0 ≤ z i * x i := by
    by_cases h : z i = 0
    · simp [h]
    · exact (hz i h).le
  rw [add_mul]
  by_cases h : y i = 0
  · have := hz i (by simpa [h] using hi)
    linarith
  · have := hy i h
    linarith

private theorem Conforms.sum {E : Finset (ι → ℝ)} {x : ι → ℝ} (h : ∀ e ∈ E, Conforms e x) :
    Conforms (∑ e ∈ E, e) x :=
  Finset.sum_induction _ (fun v => Conforms v x) (fun _ _ ha hb => ha.add hb) (conforms_zero x) h

private theorem support_ssubset_of_conforms {y x : ι → ℝ} (h : Conforms y x) {i : ι}
    (hi : x i ≠ 0) (hi' : y i = 0) : Function.support y ⊂ Function.support x :=
  lt_of_le_of_ne h.support_subset fun he => (show i ∈ Function.support y by rw [he]; exact hi) hi'

private theorem ne_smul_of_support_ssubset {y x : ι → ℝ}
    (h : Function.support y ⊂ Function.support x) (c : ℝ) : x ≠ c • y := by
  rintro rfl
  exact lt_irrefl _ (lt_of_lt_of_le h (Function.support_const_smul_subset c y))

private theorem isElementaryMode_smul {C : PointedCone ℝ (ι → ℝ)} {e : ι → ℝ}
    (he : IsElementaryMode C e) {c : ℝ} (hc : 0 < c) : IsElementaryMode C (c • e) := by
  refine ⟨C.smul_mem hc.le he.1, smul_ne_zero hc.ne' he.2.1, fun w hw hw0 => ?_⟩
  rw [Function.support_const_smul_of_ne_zero c e hc.ne']
  exact he.2.2 w hw hw0

/-- For `x` in an s-cone and a direction `y` of the subspace, not proportional to `x`, with support
inside that of `x` and with a coordinate where `y` and `x` have the same strict sign, some
`x - c • y` with `c > 0` lies in the cone, is nonzero, conforms to `x` and vanishes at a
coordinate where `x` does not. -/
private theorem exchange_pos [Finite ι] {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x y : ι → ℝ}
    (hx : x ∈ sCone S D) (hy : y ∈ S) (hxy : ∀ c : ℝ, x ≠ c • y)
    (hsupp : Function.support y ⊆ Function.support x) {i₁ : ι} (hi₁ : 0 < y i₁ * x i₁) :
    ∃ c : ℝ, 0 < c ∧ x - c • y ∈ sCone S D ∧ x - c • y ≠ 0 ∧ Conforms (x - c • y) x ∧
      ∃ i, x i ≠ 0 ∧ (x - c • y) i = 0 := by
  -- Move from `x` along `-y` up to the first coordinate that vanishes.
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀P, hmin⟩ := (Finset.univ.filter fun i => 0 < y i * x i).exists_min_image
    (fun i => x i / y i) ⟨i₁, by simp [hi₁]⟩
  have hi₀ : 0 < y i₀ * x i₀ := (Finset.mem_filter.mp hi₀P).2
  have hy₀ : y i₀ ≠ 0 := left_ne_zero_of_mul hi₀.ne'
  have hx₀ : x i₀ ≠ 0 := right_ne_zero_of_mul hi₀.ne'
  set c := x i₀ / y i₀ with hc
  have hcpos : 0 < c := by
    have : c = (y i₀ * x i₀) / y i₀ ^ 2 := by rw [hc]; field_simp
    rw [this]
    exact div_pos hi₀ (pow_pos (abs_pos.mpr hy₀) 2 |>.trans_eq (sq_abs _))
  have key : ∀ i, 0 ≤ (x i - c * y i) * x i := by
    intro i
    by_cases hpi : 0 < y i * x i
    · have hyi : y i ≠ 0 := left_ne_zero_of_mul hpi.ne'
      have h1 : c * (y i * x i) ≤ x i / y i * (y i * x i) :=
        mul_le_mul_of_nonneg_right (hmin i (by simp [hpi])) hpi.le
      have h2 : x i / y i * (y i * x i) = x i * x i := by field_simp
      nlinarith [h1, h2]
    · have h3 := mul_nonneg hcpos.le (neg_nonneg.mpr (not_lt.mp hpi))
      nlinarith [mul_self_nonneg (x i), h3]
  have hconf : Conforms (x - c • y) x := by
    rw [conforms_iff]
    intro i hi
    have hxi : x i ≠ 0 := by
      intro h0
      have hy0 : y i = 0 := by
        by_contra hy0
        exact hsupp hy0 h0
      exact hi (by simp [h0, hy0])
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact lt_of_le_of_ne (key i) (Ne.symm (mul_ne_zero hi hxi))
  refine ⟨c, hcpos, ⟨S.sub_mem (mem_sCone.mp hx).1 (S.smul_mem c hy), fun i hi => ?_⟩,
    sub_ne_zero.mpr (hxy c), hconf, i₀, hx₀, ?_⟩
  · by_contra hneg
    rw [not_le] at hneg
    have hpos := (conforms_iff.mp hconf) i hneg.ne
    have hxi := (mem_sCone.mp hx).2 i hi
    nlinarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc]
    rw [div_mul_cancel₀ _ hy₀, sub_self]

/-- **Exchange step** (the source's Lemma 2). For `x` in an s-cone and a nonzero direction `y` of
the subspace, not proportional to `x` and with support inside that of `x`, some `x - c • y` lies
in the cone, is nonzero, conforms to `x` and has strictly smaller support; `c > 0` when `y`
conforms to `x`. -/
private theorem exchange [Finite ι] {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x y : ι → ℝ}
    (hx : x ∈ sCone S D) (hy : y ∈ S) (hy0 : y ≠ 0) (hxy : ∀ c : ℝ, x ≠ c • y)
    (hsupp : Function.support y ⊆ Function.support x) :
    ∃ c : ℝ, x - c • y ∈ sCone S D ∧ x - c • y ≠ 0 ∧ Conforms (x - c • y) x ∧
      (∃ i, x i ≠ 0 ∧ (x - c • y) i = 0) ∧ (Conforms y x → 0 < c) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  have hxi : x i ≠ 0 := hsupp hi
  rcases lt_or_gt_of_ne (mul_ne_zero hi hxi) with hneg | hpos
  · obtain ⟨c, -, h1, h2, h3, h4⟩ := exchange_pos hx (S.neg_mem hy)
      (fun c h => hxy (-c) (by rw [h, neg_smul, smul_neg]))
      (by rwa [Function.support_neg]) (i₁ := i) (by simpa [neg_mul] using neg_pos.mpr hneg)
    have e : x - c • -y = x - (-c) • y := by rw [smul_neg, neg_smul]
    rw [e] at h1 h2 h3 h4
    exact ⟨-c, h1, h2, h3, h4, fun hconf =>
      absurd ((conforms_iff.mp hconf) i hi) (not_lt.mpr hneg.le)⟩
  · obtain ⟨c, hc, h1, h2, h3, h4⟩ := exchange_pos hx hy hxy hsupp hpos
    exact ⟨c, h1, h2, h3, h4, fun _ => hc⟩

/-- The decomposition of `exists_conformal_sum_of_mem_sCone`, without the dimension bound. -/
private theorem decompose [Finite ι] {S : Submodule ℝ (ι → ℝ)} {D : Set ι} :
    ∀ (n : ℕ) (x : ι → ℝ), (Function.support x).ncard = n → x ∈ sCone S D → x ≠ 0 →
      ∃ E : Finset (ι → ℝ), (∀ e ∈ E, IsElementaryMode (sCone S D) e ∧ Conforms e x) ∧
        LinearIndepOn ℝ id (E : Set (ι → ℝ)) ∧ E.card ≤ (Function.support x).ncard ∧
        ∑ e ∈ E, e = x := by
  -- Strong induction on the size of the support.
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hx0
  by_cases hsm : IsElementaryMode (sCone S D) x
  · refine ⟨{x}, fun e he => ?_, ?_, ?_, by simp⟩
    · rw [Finset.mem_singleton] at he
      subst he
      exact ⟨hsm, conforms_refl e⟩
    · rw [Finset.coe_singleton]
      exact LinearIndepOn.singleton (v := id) hx0
    · rw [Finset.card_singleton]
      exact (Set.ncard_pos).mpr (Function.support_nonempty_iff.mpr hx0)
  obtain ⟨w, hw, hw0, hwx⟩ : ∃ w ∈ sCone S D, w ≠ 0 ∧
      Function.support w ⊂ Function.support x := by
    by_contra hcon
    exact hsm ⟨hx, hx0, fun w hw hw0 hss => hcon ⟨w, hw, hw0, hss⟩⟩
  obtain ⟨c, hc, hc0, hcx, ⟨i, hi, hi'⟩, -⟩ :=
    exchange hx (mem_sCone.mp hw).1 hw0 (ne_smul_of_support_ssubset hwx) hwx.le
  have hss'' := support_ssubset_of_conforms hcx hi hi'
  obtain ⟨E'', hE'', -, -, hsum''⟩ := ih _ (hn ▸ Set.ncard_lt_ncard hss'') _ rfl hc hc0
  obtain ⟨e, he⟩ : E''.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hc0 (by simpa using hsum''.symm)
  obtain ⟨heSM, he''⟩ := hE'' e he
  have hex : Conforms e x := he''.trans hcx
  have hess : Function.support e ⊂ Function.support x := lt_of_le_of_lt he''.support_subset hss''
  obtain ⟨d, hd, hd0, hdx, ⟨j, hj, hj'⟩, hdpos⟩ :=
    exchange hx (mem_sCone.mp heSM.1).1 heSM.2.1 (ne_smul_of_support_ssubset hess) hess.le
  have hdpos := hdpos hex
  have hssS := support_ssubset_of_conforms hdx hj hj'
  obtain ⟨E, hE, hEli, hEcard, hEsum⟩ := ih _ (hn ▸ Set.ncard_lt_ncard hssS) _ rfl hd hd0
  have hEj : ∀ f ∈ E, f j = 0 := by
    intro f hf
    by_contra hfj
    have := (conforms_iff.mp (hE f hf).2) j hfj
    rw [hj', mul_zero] at this
    exact lt_irrefl _ this
  have hej : (d • e) j ≠ 0 := by
    have h := hj'
    rw [Pi.sub_apply, sub_eq_zero] at h
    rw [← h]
    exact hj
  have hspan : d • e ∉ Submodule.span ℝ (E : Set (ι → ℝ)) := by
    intro hmem
    have hle : Submodule.span ℝ (E : Set (ι → ℝ)) ≤ LinearMap.ker (LinearMap.proj j) := by
      rw [Submodule.span_le]
      intro f hf
      simp [hEj f hf]
    exact hej (by simpa using hle hmem)
  have hnotin : d • e ∉ E := fun h => hspan (Submodule.subset_span h)
  refine ⟨insert (d • e) E, fun f hf => ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hf with rfl | hf
    · exact ⟨isElementaryMode_smul heSM hdpos, hex.smul hdpos⟩
    · exact ⟨(hE f hf).1, (hE f hf).2.trans hdx⟩
  · rw [Finset.coe_insert]
    exact hEli.id_insert hspan
  · rw [Finset.card_insert_of_notMem hnotin]
    have := Set.ncard_lt_ncard hssS
    omega
  · rw [Finset.sum_insert hnotin, hEsum]
    abel

/-- **Conformal decomposition in s-cones.** Let $\iota$ be a finite set of coordinates,
$S \subseteq \mathbb R^\iota$ a linear subspace, $D \subseteq \iota$ a set of coordinates and
$C(S, D)$ the s-cone of the vectors of $S$ that are nonnegative on $D$ (`sCone`). Every nonzero
$x \in C(S, D)$ is a conformal sum of elementary vectors: there is a finite set $E$ of
support-minimal vectors of $C(S, D)$ (`IsElementaryMode`), each conforming to $x$ (`Conforms`), with
$x = \sum_{e \in E} e$. The set $E$ can be chosen linearly independent, with $|E| \le \dim S$ and
$|E| \le |\operatorname{supp}(x)|$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, Definition 1 and Theorem 3)][muller2016elementary]. -/
theorem exists_conformal_sum_of_mem_sCone [Finite ι] (S : Submodule ℝ (ι → ℝ)) (D : Set ι)
    {x : ι → ℝ} (hx : x ∈ sCone S D) (hx0 : x ≠ 0) :
    ∃ E : Finset (ι → ℝ), (∀ e ∈ E, IsElementaryMode (sCone S D) e ∧ Conforms e x) ∧
      LinearIndepOn ℝ id (E : Set (ι → ℝ)) ∧ E.card ≤ Module.finrank ℝ S ∧
      E.card ≤ (Function.support x).ncard ∧ ∑ e ∈ E, e = x := by
  obtain ⟨E, hE, hEli, hEcard, hEsum⟩ := decompose _ x rfl hx hx0
  refine ⟨E, hE, hEli, ?_, hEcard, hEsum⟩
  rw [← finrank_span_finset_eq_card hEli]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  intro e he
  exact (mem_sCone.mp (hE e he).1.1).1

/-- **Elementary vectors are determined by their sign vectors.** Let $\iota$ be a finite set of
coordinates, $S \subseteq \mathbb R^\iota$ a linear subspace, $D \subseteq \iota$ a set of
coordinates and $C(S, D)$ the s-cone of the vectors of $S$ that are nonnegative on $D$ (`sCone`).
Two support-minimal vectors $x, y$ (`IsElementaryMode`) with the same sign vector,
$\operatorname{sign}(x_i) = \operatorname{sign}(y_i)$ for every $i$, are positive multiples of each
other: $x = \lambda y$ for some $\lambda > 0$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, Proposition 4)][muller2016elementary]. -/
theorem eq_smul_of_sign_eq [Finite ι] {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x y : ι → ℝ}
    (hx : IsElementaryMode (sCone S D) x) (hy : IsElementaryMode (sCone S D) y)
    (hxy : ∀ i, SignType.sign (x i) = SignType.sign (y i)) : ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hsupp : Function.support y ⊆ Function.support x := by
    intro i hi hxi
    have := hxy i
    rw [hxi, sign_zero] at this
    exact hi (sign_eq_zero_iff.mp this.symm)
  by_cases hprop : ∃ c : ℝ, x = c • y
  · obtain ⟨c, hc⟩ := hprop
    refine ⟨c, ?_, hc⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.2.1
    have hxi : x i ≠ 0 := hsupp hi
    have h := (sign_eq_sign_iff hxi).mp (hxy i)
    rw [hc, Pi.smul_apply, smul_eq_mul] at h
    by_contra hc0
    have h1 : c * y i * y i ≤ 0 := by nlinarith [mul_self_nonneg (y i), not_lt.mp hc0]
    linarith
  · obtain ⟨c, hcC, hc0, hcx, ⟨i, hi, hi'⟩, -⟩ :=
      exchange hx.1 (mem_sCone.mp hy.1).1 hy.2.1 (not_exists.mp hprop) hsupp
    exact absurd (support_ssubset_of_conforms hcx hi hi') (hx.2.2 _ hcC hc0)

/-- **Finitely many elementary vectors.** Let $\iota$ be a finite set of coordinates,
$S \subseteq \mathbb R^\iota$ a linear subspace and $D \subseteq \iota$ a set of coordinates. The
s-cone $C(S, D)$ of the vectors of $S$ that are nonnegative on $D$ (`sCone`) has finitely many
support-minimal vectors (`IsElementaryMode`) up to positive scaling: there is a finite set $F$ such
that every support-minimal vector is $\lambda f$ for some $f \in F$ and $\lambda > 0$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, Proposition 4)][muller2016elementary]. -/
theorem exists_finset_isElementaryMode [Finite ι] (S : Submodule ℝ (ι → ℝ)) (D : Set ι) :
    ∃ F : Finset (ι → ℝ), ∀ x, IsElementaryMode (sCone S D) x →
      ∃ f ∈ F, ∃ c : ℝ, 0 < c ∧ x = c • f := by
  classical
  have := Fintype.ofFinite ι
  let rep : (ι → SignType) → (ι → ℝ) := fun σ =>
    if h : ∃ y, IsElementaryMode (sCone S D) y ∧ (fun i => SignType.sign (y i)) = σ then
      h.choose else 0
  refine ⟨Finset.univ.image rep, fun x hx =>
    ⟨rep fun i => SignType.sign (x i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  have h : ∃ y, IsElementaryMode (sCone S D) y ∧
      (fun i => SignType.sign (y i)) = fun i => SignType.sign (x i) := ⟨x, hx, rfl⟩
  have hrep : rep (fun i => SignType.sign (x i)) = h.choose := by simp only [rep, h, dite_true]
  rw [hrep]
  obtain ⟨hySM, hysign⟩ := h.choose_spec
  exact eq_smul_of_sign_eq hx hySM fun i => (congrFun hysign i).symm

private theorem isSupportwiseNonDecomposable_of_isElementaryMode {C : PointedCone ℝ (ι → ℝ)}
    {x : ι → ℝ} (h : IsElementaryMode C x) : IsSupportwiseNonDecomposable C x := by
  refine ⟨h.1, h.2.1, fun x₁ hx₁ x₂ hx₂ h₁ h₂ hs₁ hs₂ _ => ?_⟩
  have e₁ : Function.support x₁ = Function.support x :=
    by_contra fun hne => h.2.2 x₁ hx₁ h₁ (lt_of_le_of_ne hs₁ hne)
  have e₂ : Function.support x₂ = Function.support x :=
    by_contra fun hne => h.2.2 x₂ hx₂ h₂ (lt_of_le_of_ne hs₂ hne)
  rw [e₁, e₂]

private theorem isConformallyNonDecomposable_of_isSupportwiseNonDecomposable [Finite ι]
    {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x : ι → ℝ}
    (h : IsSupportwiseNonDecomposable (sCone S D) x) :
    IsConformallyNonDecomposable (sCone S D) x := by
  refine ⟨h.1, h.2.1, fun x₁ hx₁ x₂ hx₂ h₁ h₂ hc₁ hc₂ hsum => ?_⟩
  by_cases hprop : ∃ c : ℝ, x = c • x₁
  · obtain ⟨c, hc⟩ := hprop
    have hx₂eq : x₂ = (c - 1) • x₁ := by
      rw [sub_smul, one_smul, ← hc, hsum]
      abel
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h₁
    have p1 := (conforms_iff.mp hc₁) i hi
    rw [hc, Pi.smul_apply, smul_eq_mul] at p1
    have hc1 : c - 1 ≠ 0 := by
      rintro h0
      rw [h0, zero_smul] at hx₂eq
      exact h₂ hx₂eq
    have hx₂i : x₂ i ≠ 0 := by
      rw [hx₂eq, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc1 hi
    have p2 := (conforms_iff.mp hc₂) i hx₂i
    rw [hc, hx₂eq] at p2
    simp only [Pi.smul_apply, smul_eq_mul] at p2
    have hsq := mul_self_pos.mpr hi
    have hcpos : 0 < c := by
      by_contra h0
      nlinarith [not_lt.mp h0]
    have hc1pos : 0 < c - 1 := by
      by_contra h0
      have : (c - 1) * c * (x₁ i * x₁ i) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hcpos.le)
          hsq.le
      nlinarith
    refine ⟨(c - 1)⁻¹, inv_pos.mpr hc1pos, ?_⟩
    rw [hx₂eq, smul_smul, inv_mul_cancel₀ hc1, one_smul]
  · exfalso
    obtain ⟨c, hcC, hc0, hcx, ⟨i, hi, hi'⟩, hcpos⟩ :=
      exchange h.1 (mem_sCone.mp hx₁).1 h₁ (not_exists.mp hprop) hc₁.support_subset
    have hcpos := hcpos hc₁
    have hx₁i : x₁ i ≠ 0 := by
      intro h0
      apply hi
      simpa [h0] using hi'
    have he := h.2.2 (x - c • x₁) hcC (c • x₁) ((sCone S D).smul_mem hcpos.le hx₁) hc0
      (smul_ne_zero hcpos.ne' h₁) hcx.support_subset (hc₁.smul hcpos).support_subset
      (sub_add_cancel x (c • x₁)).symm
    have hmem : i ∈ Function.support (c • x₁) := by simp [hcpos.ne', hx₁i]
    rw [← he] at hmem
    exact hmem hi'

private theorem isElementaryMode_of_isConformallyNonDecomposable [Finite ι]
    {S : Submodule ℝ (ι → ℝ)} {D : Set ι} {x : ι → ℝ}
    (h : IsConformallyNonDecomposable (sCone S D) x) : IsElementaryMode (sCone S D) x := by
  classical
  by_contra hsm
  obtain ⟨E, hE, -, -, hEsum⟩ := decompose _ x rfl h.1 h.2.1
  obtain ⟨e, he⟩ : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h.2.1 (by simpa using hEsum.symm)
  obtain ⟨heSM, hex⟩ := hE e he
  have hrest : x - e = ∑ f ∈ E.erase e, f := by
    rw [← hEsum, ← Finset.add_sum_erase E _ he]
    abel
  have hne : x - e ≠ 0 := by
    intro h0
    apply hsm
    rw [sub_eq_zero.mp h0]
    exact heSM
  have hmem : x - e ∈ sCone S D := by
    rw [hrest]
    exact Submodule.sum_mem _ fun f hf => (hE f (Finset.mem_of_mem_erase hf)).1.1
  have hconf : Conforms (x - e) x := by
    rw [hrest]
    exact Conforms.sum fun f hf => (hE f (Finset.mem_of_mem_erase hf)).2
  obtain ⟨c, hc, hce⟩ := h.2.2 e heSM.1 (x - e) hmem heSM.2.1 hne hex hconf (by abel)
  apply hsm
  have hxe : x = (1 + c⁻¹) • e := by
    have h1 : x - e = c⁻¹ • e := by
      conv_rhs => rw [hce]
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [add_smul, one_smul, ← h1]
    abel
  rw [hxe]
  exact isElementaryMode_smul heSM (by positivity)

/-- **Equivalent definitions of elementary vectors in s-cones.** Let $\iota$ be a finite set of
coordinates, $S \subseteq \mathbb R^\iota$ a linear subspace, $D \subseteq \iota$ a set of
coordinates and $C(S, D)$ the s-cone of the vectors of $S$ that are nonnegative on $D$ (`sCone`). In
$C(S, D)$, a vector is support-minimal (`IsElementaryMode`) if and only if it is support-wise
non-decomposable (`IsSupportwiseNonDecomposable`), and if and only if it is conformally
non-decomposable (`IsConformallyNonDecomposable`).

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.1, Proposition 5)][muller2016elementary]. -/
theorem isElementaryMode_iff [Finite ι] (S : Submodule ℝ (ι → ℝ)) (D : Set ι) (x : ι → ℝ) :
    (IsElementaryMode (sCone S D) x ↔ IsSupportwiseNonDecomposable (sCone S D) x) ∧
      (IsElementaryMode (sCone S D) x ↔ IsConformallyNonDecomposable (sCone S D) x) :=
  ⟨⟨isSupportwiseNonDecomposable_of_isElementaryMode, fun h =>
      isElementaryMode_of_isConformallyNonDecomposable
        (isConformallyNonDecomposable_of_isSupportwiseNonDecomposable h)⟩,
    ⟨fun h => isConformallyNonDecomposable_of_isSupportwiseNonDecomposable
        (isSupportwiseNonDecomposable_of_isElementaryMode h),
      isElementaryMode_of_isConformallyNonDecomposable⟩⟩

section Polyhedral

variable {κ : Type*} [Fintype ι]

/-- The lift `x ↦ (x, A x)` of the source's Section 3.2. -/
private def lift (A : Matrix κ ι ℝ) : (ι → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) where
  toFun x := Sum.elim x (A *ᵥ x)
  map_add' x y := by
    funext k
    cases k <;> simp [Matrix.mulVec_add]
  map_smul' c x := by
    funext k
    cases k <;> simp [Matrix.mulVec_smul]

private theorem lift_injective (A : Matrix κ ι ℝ) : Function.Injective (lift A) :=
  fun _ _ h => funext fun i => congrFun h (Sum.inl i)

/-- The s-cone of the pairs `(x, A x)` with `x` in the polyhedral cone. -/
private abbrev liftCone (A : Matrix κ ι ℝ) : PointedCone ℝ (ι ⊕ κ → ℝ) :=
  sCone ((Submodule.span ℝ (polyhedralCone A : Set (ι → ℝ))).map (lift A)) (Set.range Sum.inr)

private theorem lift_mem_liftCone {A : Matrix κ ι ℝ} {x : ι → ℝ} (hx : x ∈ polyhedralCone A) :
    lift A x ∈ liftCone A := by
  refine ⟨Submodule.mem_map_of_mem (Submodule.subset_span hx), ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hx j

private theorem exists_of_mem_liftCone {A : Matrix κ ι ℝ} {v : ι ⊕ κ → ℝ}
    (hv : v ∈ liftCone A) : ∃ y ∈ polyhedralCone A, lift A y = v := by
  obtain ⟨⟨y, -, rfl⟩, hpos⟩ := hv
  exact ⟨y, fun j => hpos (Sum.inr j) ⟨j, rfl⟩, rfl⟩

private theorem conforms_of_conforms_lift {A : Matrix κ ι ℝ} {y x : ι → ℝ}
    (h : Conforms (lift A y) (lift A x)) : Conforms y x :=
  fun i hi => h (Sum.inl i) hi

private theorem conforms_lift {A : Matrix κ ι ℝ} {y z : ι → ℝ} (hy : y ∈ polyhedralCone A)
    (hz : z ∈ polyhedralCone A) (h : Conforms y (y + z)) :
    Conforms (lift A y) (lift A (y + z)) := by
  rintro (i | j) hk
  · exact h i hk
  · change (A *ᵥ y) j ≠ 0 at hk
    change SignType.sign ((A *ᵥ y) j) = SignType.sign ((A *ᵥ (y + z)) j)
    rw [sign_eq_sign_iff hk, Matrix.mulVec_add, Pi.add_apply]
    have h1 : 0 < (A *ᵥ y) j := lt_of_le_of_ne (hy j) (Ne.symm hk)
    have h2 := hz j
    nlinarith

private theorem cnd_of_cnd_lift {A : Matrix κ ι ℝ} {e : ι → ℝ} (he : e ∈ polyhedralCone A)
    (h : IsConformallyNonDecomposable (liftCone A) (lift A e)) :
    IsConformallyNonDecomposable (polyhedralCone A) e := by
  refine ⟨he, fun h0 => h.2.1 (by rw [h0, map_zero]),
    fun x₁ hx₁ x₂ hx₂ h₁ h₂ hc₁ hc₂ hsum => ?_⟩
  subst hsum
  obtain ⟨c, hc, hce⟩ := h.2.2 (lift A x₁) (lift_mem_liftCone hx₁) (lift A x₂)
    (lift_mem_liftCone hx₂) (fun h0 => h₁ (lift_injective A (by rw [h0, map_zero])))
    (fun h0 => h₂ (lift_injective A (by rw [h0, map_zero]))) (conforms_lift hx₁ hx₂ hc₁)
    (by rw [add_comm]; exact conforms_lift hx₂ hx₁ (by rw [add_comm]; exact hc₂))
    (map_add _ _ _)
  exact ⟨c, hc, lift_injective A (by rw [hce, map_smul])⟩

private theorem cnd_lift_of_cnd {A : Matrix κ ι ℝ} {e : ι → ℝ}
    (h : IsConformallyNonDecomposable (polyhedralCone A) e) :
    IsConformallyNonDecomposable (liftCone A) (lift A e) := by
  refine ⟨lift_mem_liftCone h.1, fun h0 => h.2.1 (lift_injective A (by rw [h0, map_zero])),
    fun v₁ hv₁ v₂ hv₂ h₁ h₂ hc₁ hc₂ hsum => ?_⟩
  obtain ⟨y₁, hy₁, rfl⟩ := exists_of_mem_liftCone hv₁
  obtain ⟨y₂, hy₂, rfl⟩ := exists_of_mem_liftCone hv₂
  have hsum' : e = y₁ + y₂ := lift_injective A (by rw [hsum, map_add])
  obtain ⟨c, hc, hce⟩ := h.2.2 y₁ hy₁ y₂ hy₂ (fun h0 => h₁ (by rw [h0, map_zero]))
    (fun h0 => h₂ (by rw [h0, map_zero])) (conforms_of_conforms_lift hc₁)
    (conforms_of_conforms_lift hc₂) hsum'
  exact ⟨c, hc, by rw [hce, map_smul]⟩

private theorem ncard_support_lift_le [Finite κ] (A : Matrix κ ι ℝ) (x : ι → ℝ) :
    (Function.support (lift A x)).ncard ≤
      (Function.support x).ncard + (Function.support (A *ᵥ x)).ncard := by
  have hsub : Function.support (lift A x) ⊆
      Sum.inl '' Function.support x ∪ Sum.inr '' Function.support (A *ᵥ x) := by
    rintro (i | j) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨j, h, rfl⟩
  calc (Function.support (lift A x)).ncard
      ≤ (Sum.inl '' Function.support x ∪ Sum.inr '' Function.support (A *ᵥ x)).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ (Sum.inl '' Function.support x).ncard +
          (Sum.inr '' Function.support (A *ᵥ x)).ncard := Set.ncard_union_le _ _
    _ = _ := by
        rw [Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective]

/-- **Conformal decomposition in polyhedral cones.** Let $A$ be a real matrix whose rows are indexed
by a finite set $\kappa$ and whose columns are indexed by a finite set $\iota$, and let
$C = \{x \in \mathbb R^\iota : Ax \ge 0\}$ be its polyhedral cone (`polyhedralCone`). Every nonzero
$x \in C$ is a conformal sum of elementary vectors of $C$, its conformally non-decomposable vectors
(`IsConformallyNonDecomposable`): there is a finite set $E$ of such vectors, each conforming to $x$
(`Conforms`), with $x = \sum_{e \in E} e$, $|E| \le \dim C$ (the dimension of the linear span of
$C$) and $|E| \le |\operatorname{supp}(x)| + |\operatorname{supp}(Ax)|$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.2, Definition 6, Lemma 7 and Theorem 8)][muller2016elementary]. -/
theorem exists_conformal_sum_of_mem_polyhedralCone [Finite κ] (A : Matrix κ ι ℝ) {x : ι → ℝ}
    (hx : x ∈ polyhedralCone A) (hx0 : x ≠ 0) :
    ∃ E : Finset (ι → ℝ),
      (∀ e ∈ E, IsConformallyNonDecomposable (polyhedralCone A) e ∧ Conforms e x) ∧
      E.card ≤ Module.finrank ℝ (Submodule.span ℝ (polyhedralCone A : Set (ι → ℝ))) ∧
      E.card ≤ (Function.support x).ncard + (Function.support (A *ᵥ x)).ncard ∧
      ∑ e ∈ E, e = x := by
  classical
  obtain ⟨F, hF, -, hcard₁, hcard₂, hsum⟩ := exists_conformal_sum_of_mem_sCone _ _
    (lift_mem_liftCone hx) fun h0 => hx0 (lift_injective A (by rw [h0, map_zero]))
  let res : (ι ⊕ κ → ℝ) → (ι → ℝ) := fun v i => v (Sum.inl i)
  have hres : ∀ v ∈ F, lift A (res v) = v := by
    intro v hv
    obtain ⟨y, -, rfl⟩ := exists_of_mem_liftCone (hF v hv).1.1
    rfl
  refine ⟨F.image res, fun e he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hvSM, hvc⟩ := hF v hv
    obtain ⟨y, hy, rfl⟩ := exists_of_mem_liftCone hvSM.1
    exact ⟨cnd_of_cnd_lift hy ((isElementaryMode_iff _ _ _).2.mp hvSM),
      conforms_of_conforms_lift hvc⟩
  · calc (F.image res).card ≤ F.card := Finset.card_image_le
      _ ≤ _ := hcard₁
      _ = _ := (Submodule.equivMapOfInjective _ (lift_injective A) _).finrank_eq.symm
  · calc (F.image res).card ≤ F.card := Finset.card_image_le
      _ ≤ _ := hcard₂
      _ ≤ _ := ncard_support_lift_le A x
  · rw [Finset.sum_image fun v hv w hw h => by rw [← hres v hv, ← hres w hw]; exact congrArg _ h]
    funext i
    have := congrFun hsum (Sum.inl i)
    rw [Finset.sum_apply] at this ⊢
    exact this

/-- **Finitely many elementary vectors of a polyhedral cone.** Let $A$ be a real matrix whose rows
are indexed by a finite set $\kappa$ and whose columns are indexed by a finite set $\iota$. The
polyhedral cone $\{x \in \mathbb R^\iota : Ax \ge 0\}$ (`polyhedralCone`) has finitely many
conformally non-decomposable vectors (`IsConformallyNonDecomposable`) up to positive scaling: there
is a finite set $F$ such that every such vector is $\lambda f$ for some $f \in F$ and $\lambda > 0$.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.2, Proposition 9)][muller2016elementary]. -/
theorem exists_finset_isConformallyNonDecomposable [Finite κ] (A : Matrix κ ι ℝ) :
    ∃ F : Finset (ι → ℝ), ∀ x, IsConformallyNonDecomposable (polyhedralCone A) x →
      ∃ f ∈ F, ∃ c : ℝ, 0 < c ∧ x = c • f := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_isElementaryMode
    ((Submodule.span ℝ (polyhedralCone A : Set (ι → ℝ))).map (lift A)) (Set.range Sum.inr)
  refine ⟨F.image fun v i => v (Sum.inl i), fun x hx => ?_⟩
  obtain ⟨f, hf, c, hc, hxf⟩ := hF (lift A x) ((isElementaryMode_iff _ _ _).2.mpr
    (cnd_lift_of_cnd hx))
  exact ⟨_, Finset.mem_image_of_mem _ hf, c, hc, funext fun i => congrFun hxf (Sum.inl i)⟩

end Polyhedral

private theorem mem_orthant_of_conforms {σ : ι → SignType} {x y : ι → ℝ} (hx : x ∈ orthant σ)
    (h : Conforms y x) : y ∈ orthant σ :=
  fun i hi => (h i hi).trans (hx i (h.support_subset hi))

private theorem conforms_of_mem_orthant {σ : ι → SignType} {y z : ι → ℝ} (hy : y ∈ orthant σ)
    (hz : z ∈ orthant σ) : Conforms y (y + z) := by
  intro i hi
  have hyz : y + z ∈ orthant σ := (orthant σ).add_mem hy hz
  have hne : (y + z) i ≠ 0 := by
    rw [Pi.add_apply]
    by_cases hzi : z i = 0
    · rwa [hzi, add_zero]
    · have h2 := (sign_eq_sign_iff hi).mp ((hy i hi).trans (hz i hzi).symm)
      intro h0
      have : z i = -y i := by linarith
      rw [this] at h2
      nlinarith [mul_self_nonneg (y i)]
  rw [hy i hi, hyz i hne]

private theorem eq_zero_of_mem_orthant {σ : ι → SignType} {v : ι → ℝ} (hv : v ∈ orthant σ)
    (hnv : -v ∈ orthant σ) : v = 0 := by
  funext i
  by_contra hi
  have h2 := hnv i (by simpa using hi)
  have h3 := (sign_eq_sign_iff hi).mp ((hv i hi).trans h2.symm)
  simp only [Pi.neg_apply] at h3
  nlinarith [mul_self_pos.mpr hi]

/-- **Elementary vectors as extreme rays in orthants.** Let $C \subseteq \mathbb R^\iota$ be a
convex cone containing $0$ (closed under addition and under multiplication by nonnegative reals; it
may contain lines), $O$ a closed orthant (`orthant`) and $x \in O$. Then $x$ is a conformally
non-decomposable vector of $C$ (`IsConformallyNonDecomposable`) if and only if $x$ spans an extreme
ray of $C \cap O$ (`IsExtremeRay`): $x$ is a nonzero vector of $C \cap O$ and the ray
$\{\lambda x : \lambda \ge 0\}$ is a face of $C \cap O$. The source states this for polyhedral cones
and extreme vectors defined by decompositions; the form for every such cone, and the equivalence
with faces, are derived here.

Source: [S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral
geometry and their relevance for metabolic pathway analysis* (Frontiers in Genetics 7 (2016), 90,
Section 3.2, Proposition 10, with (EX) in Section 2.3)][muller2016elementary]. -/
theorem isConformallyNonDecomposable_iff_isExtremeRay {C : PointedCone ℝ (ι → ℝ)}
    {σ : ι → SignType} {x : ι → ℝ} (hxσ : x ∈ orthant σ) :
    IsConformallyNonDecomposable C x ↔ IsExtremeRay (C ⊓ orthant σ) x := by
  have hxhull : x ∈ PointedCone.hull ℝ {x} := PointedCone.subset_hull rfl
  constructor
  · rintro ⟨hxC, hx0, hcnd⟩
    refine ⟨⟨hxC, hxσ⟩, hx0, Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr ⟨hxC, hxσ⟩), ?_⟩
    intro y z a hy hz ha hyz
    obtain ⟨r, hr, hrx⟩ := PointedCone.mem_hull_singleton.mp hyz
    obtain ⟨hyC, hyO⟩ := hy
    obtain ⟨hzC, hzO⟩ := hz
    by_cases hy0 : y = 0
    · rw [hy0]
      exact zero_mem _
    rcases hr.lt_or_eq with hr | rfl
    · by_cases hz0 : z = 0
      · refine PointedCone.mem_hull_singleton.mpr ⟨r / a, div_nonneg hr.le ha.le, ?_⟩
        rw [hz0, add_zero] at hrx
        rw [div_eq_inv_mul, mul_smul, hrx, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      have hxdec : x = (a / r) • y + r⁻¹ • z := by
        rw [div_eq_inv_mul, mul_smul, ← smul_add, ← hrx, smul_smul, inv_mul_cancel₀ hr.ne',
          one_smul]
      have hy' : (a / r) • y ∈ orthant σ := (orthant σ).smul_mem (div_pos ha hr).le hyO
      have hz' : r⁻¹ • z ∈ orthant σ := (orthant σ).smul_mem (inv_pos.mpr hr).le hzO
      obtain ⟨c, hc, hce⟩ := hcnd ((a / r) • y) (C.smul_mem (div_pos ha hr).le hyC) (r⁻¹ • z)
        (C.smul_mem (inv_pos.mpr hr).le hzC) (smul_ne_zero (div_pos ha hr).ne' hy0)
        (smul_ne_zero (inv_pos.mpr hr).ne' hz0)
        (by rw [hxdec]; exact conforms_of_mem_orthant hy' hz')
        (by rw [hxdec, add_comm]; exact conforms_of_mem_orthant hz' hy') hxdec
      have hz'' : r⁻¹ • z = c⁻¹ • ((a / r) • y) := by
        rw [hce, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have hxy : x = ((1 + c⁻¹) * (a / r)) • y := by
        rw [hxdec, hz'', smul_smul, ← add_smul]
        congr 1
        ring
      have h1 : (1 + c⁻¹) * (a / r) ≠ 0 := by positivity
      refine PointedCone.mem_hull_singleton.mpr ⟨((1 + c⁻¹) * (a / r))⁻¹, by positivity, ?_⟩
      rw [hxy, smul_smul, inv_mul_cancel₀ h1, one_smul]
    · rw [zero_smul] at hrx
      have hz : z = -(a • y) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hrx.symm
      have h0 : a • y = 0 :=
        eq_zero_of_mem_orthant ((orthant σ).smul_mem ha.le hyO) (by rw [← hz]; exact hzO)
      exact absurd ((smul_eq_zero.mp h0).resolve_left ha.ne') hy0
  · rintro ⟨⟨hxC, -⟩, hx0, hface⟩
    refine ⟨hxC, hx0, fun x₁ hx₁ x₂ hx₂ h₁ h₂ hc₁ hc₂ hsum => ?_⟩
    have m₁ : x₁ ∈ PointedCone.hull ℝ {x} :=
      hface.mem_of_smul_add_mem ⟨hx₁, mem_orthant_of_conforms hxσ hc₁⟩
        ⟨hx₂, mem_orthant_of_conforms hxσ hc₂⟩ one_pos (by rw [one_smul, ← hsum]; exact hxhull)
    have m₂ : x₂ ∈ PointedCone.hull ℝ {x} :=
      hface.mem_of_smul_add_mem ⟨hx₂, mem_orthant_of_conforms hxσ hc₂⟩
        ⟨hx₁, mem_orthant_of_conforms hxσ hc₁⟩ one_pos
        (by rw [one_smul, add_comm, ← hsum]; exact hxhull)
    obtain ⟨r₁, hr₁, rfl⟩ := PointedCone.mem_hull_singleton.mp m₁
    obtain ⟨r₂, hr₂, rfl⟩ := PointedCone.mem_hull_singleton.mp m₂
    have hr₁' : 0 < r₁ := lt_of_le_of_ne hr₁ (by rintro rfl; exact h₁ (zero_smul _ _))
    have hr₂' : 0 < r₂ := lt_of_le_of_ne hr₂ (by rintro rfl; exact h₂ (zero_smul _ _))
    exact ⟨r₁ / r₂, div_pos hr₁' hr₂', by rw [smul_smul, div_mul_cancel₀ _ hr₂'.ne']⟩

end Domains.Biology.Dynamics.ConformalElementaryVectors
