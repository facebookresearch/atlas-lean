/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rational line idempotents

A plane over a finite field is covered by the vertical line and the lines of finite slope.
Subtracting the full plane average from each line average separates their trivial components.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **Average of a finite list of basis vectors.** For a finite nonempty set $I$, a map
$f:I\to G$ has average $|I|^{-1}\sum_i[f(i)]$ in the rational group ring. For $I=\varnothing$,
the average is $0$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definition 5.3; parametrized form)][eisele-margolis2018zassenhaus]. -/
@[expose] public noncomputable def basisAverage {G I : Type*} [Fintype I] (f : I → G) :
    MonoidAlgebra ℚ G := (Fintype.card I : ℚ)⁻¹ • ∑ i, single (f i) 1

private theorem avg_mul {G I J : Type*} [Group G] [Fintype I] [Fintype J] (f : I → G) (g : J → G) :
    basisAverage f * basisAverage g = basisAverage (fun z : I × J ↦ f z.1 * g z.2) := by
  simp only [basisAverage, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, single_mul_single, one_mul, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_comm

private theorem avg_equiv {G I : Type*} [Fintype I] [Fintype G] (e : I ≃ G) :
    basisAverage (e : I → G) = basisAverage (id : G → G) := by
  simp only [basisAverage, Fintype.card_congr e, id_eq]
  rw [Equiv.sum_comp e (fun g ↦ single g (1 : ℚ))]

private theorem avg_mul_full {G I : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    (f : I → G) : basisAverage f * basisAverage (id : G → G) = basisAverage (id : G → G) := by
  have h (i : I) : ∑ x : G, single (f i * x) (1 : ℚ) = ∑ x : G, single x 1 :=
    Equiv.sum_comp (Equiv.mulLeft (f i)) (fun g ↦ single g (1 : ℚ))
  rw [avg_mul]
  simp [basisAverage, Fintype.card_prod, Fintype.sum_prod_type, h, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul]

/-- **Line of a given slope.** In $K^2$ the parameter $t$ gives $(t,st)$ on the line of slope
$s\in K$, and $(0,t)$ on the vertical line. The multiplicative notation denotes only the
additive group law of the plane.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A; slope coordinates here)][eisele-margolis2018zassenhaus]. -/
@[expose] public def slopePoint {K : Type*} [Field K] (s : Option K) (t : K) :
    Multiplicative (K × K) := Multiplicative.ofAdd (s.elim (0, t) fun m ↦ (t, m * t))

private theorem point_pair_bijective {K : Type*} [Field K] [Finite K] {i j : Option K}
    (hij : i ≠ j) : Function.Bijective (fun z : K × K ↦ slopePoint i z.1 * slopePoint j z.2) := by
  cases nonempty_fintype K
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  rintro ⟨x, y⟩ ⟨u, v⟩ he
  have h₁ := congrArg (fun z : Multiplicative (K × K) ↦ z.toAdd.1) he
  have h₂ := congrArg (fun z : Multiplicative (K × K) ↦ z.toAdd.2) he
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some b =>
      change 0 + y = 0 + v at h₁
      change x + b * y = u + b * v at h₂
      obtain rfl : y = v := by simpa using h₁
      exact Prod.ext (add_right_cancel h₂) rfl
  | some a =>
    cases j with
    | none =>
      change x + 0 = u + 0 at h₁
      change a * x + y = a * u + v at h₂
      obtain rfl : x = u := by simpa using h₁
      exact Prod.ext rfl (add_left_cancel h₂)
    | some b =>
      change x + y = u + v at h₁
      change a * x + b * y = a * u + b * v at h₂
      have hz : (a - b) * (x - u) = 0 := by linear_combination h₂ - b * h₁
      obtain rfl : x = u := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
        (sub_ne_zero.mpr fun h ↦ hij (congrArg some h)))
      exact Prod.ext rfl (add_left_cancel h₁)

private theorem avg_distinct_lines {K : Type*} [Field K] [Fintype K] {i j : Option K}
    (hij : i ≠ j) : basisAverage (slopePoint i) * basisAverage (slopePoint j) =
      basisAverage (id : Multiplicative (K × K) → _) := by
  rw [avg_mul]
  exact avg_equiv (Equiv.ofBijective _ (point_pair_bijective hij))

private theorem avg_coeff {I G : Type*} [Fintype I] (f : I → G) (hf : Function.Injective f)
    (v : G) [Decidable (v ∈ Set.range f)] : (basisAverage f).coeff v =
      if v ∈ Set.range f then (Fintype.card I : ℚ)⁻¹ else 0 := by
  classical
  by_cases h : v ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    simp [basisAverage, coeff_sum, Finsupp.single_apply, hf.eq_iff]
  · have hn (i : I) : f i ≠ v := fun he ↦ h ⟨i, he⟩
    simp [basisAverage, coeff_sum, hn, h]

private theorem point_zero {K : Type*} [Field K] (s : Option K) : slopePoint s 0 = 1 := by
  cases s <;> simp [slopePoint]

private theorem point_inj {K : Type*} [Field K] (s : Option K) :
    Function.Injective (slopePoint s) := by
  cases s with
  | none => exact fun _ _ h ↦ congrArg (fun v : Multiplicative (K × K) ↦ v.toAdd.2) h
  | some m => exact fun _ _ h ↦ congrArg (fun v : Multiplicative (K × K) ↦ v.toAdd.1) h

private theorem exists_slope {K : Type*} [Field K] (v : Multiplicative (K × K)) :
    ∃ s : Option K, v ∈ Set.range (slopePoint s) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  by_cases hx : x = 0
  · subst x
    exact ⟨none, y, rfl⟩
  · refine ⟨some (y / x), x, ?_⟩
    simp [slopePoint, hx]

private theorem slope_unique {K : Type*} [Field K] [Finite K] {s t : Option K}
    {v : Multiplicative (K × K)} (hv : v ≠ 1)
    (hs : v ∈ Set.range (slopePoint s)) (ht : v ∈ Set.range (slopePoint t)) : s = t := by
  by_contra hn
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have he : (a, (0 : K)) = (0, b) := (point_pair_bijective hn).injective (by
    change slopePoint s a * slopePoint t 0 = slopePoint s 0 * slopePoint t b
    rw [point_zero, point_zero, mul_one, one_mul, ha, hb])
  exact hv (ha.symm.trans ((congrArg (slopePoint s) (congrArg Prod.fst he)).trans (point_zero s)))

/-- **Plane blocks.** For a finite field $K$, the trivial block is the full average $A$ of
$K^2$. The block for a line $L$ is its average minus $A$ in the rational group algebra.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definitions 5.3–5.4; §7, Lemma 7.10)][eisele-margolis2018zassenhaus]. The source uses
cyclic-quotient idempotents and describes character kernels over prime fields. The construction
for arbitrary finite fields is given here. -/
@[expose] public noncomputable def planeBlock (K : Type*) [Field K] [Fintype K] :
    Option (Option K) → MonoidAlgebra ℚ (Multiplicative (K × K))
  | none => basisAverage id
  | some s => basisAverage (slopePoint s) - basisAverage id

private theorem sum_line_coeff {K : Type*} [Field K] [Fintype K] (v : Multiplicative (K × K)) :
    ∑ s : Option K, (basisAverage (slopePoint s)).coeff v =
      (single 1 (1 : ℚ)).coeff v + (Fintype.card K : ℚ)⁻¹ := by
  classical
  by_cases hv : v = 1
  · subst v
    have hm (s : Option K) : (1 : Multiplicative (K × K)) ∈ Set.range (slopePoint s) :=
      ⟨0, point_zero s⟩
    simp only [avg_coeff _ (point_inj _) _, hm, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, coeff_single, Finsupp.single_eq_same, nsmul_eq_mul, Nat.cast_add_one]
    have hn : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · obtain ⟨s, hs⟩ := exists_slope v
    rw [Finset.sum_eq_single s]
    · simp [avg_coeff _ (point_inj _) _, hs, Ne.symm hv]
    · intro j _ hjs
      have hj : v ∉ Set.range (slopePoint j) := fun h ↦ hjs (slope_unique hv h hs)
      simp [avg_coeff _ (point_inj _) _, hj]
    · simp

/-- **Complete orthogonal line projectors.** The $|K|+2$ plane blocks of a finite field $K$
are pairwise orthogonal idempotents summing to the identity of $\mathbb Q[K^2]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definition 5.4; §7, Lemma 7.10)][eisele-margolis2018zassenhaus]. These passages concern
cyclic quotients and prime-field character kernels, respectively. The complete orthogonal
decomposition for an arbitrary finite field $K$ is proved here. -/
public theorem complete_planeBlock (K : Type*) [Field K] [Fintype K] :
    CompleteOrthogonalIdempotents (planeBlock K) := by
  classical
  let A := basisAverage (id : Multiplicative (K × K) → _)
  let L (s : Option K) := basisAverage (slopePoint s)
  have hA : A * A = A := avg_mul_full id
  have hl (s) : L s * A = A := avg_mul_full (slopePoint s)
  have hr (s) : A * L s = A := (mul_comm ..).trans (hl s)
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change A * (L _ - A) = 0
      rw [mul_sub, hr, hA, sub_self]
    · change (L _ - A) * A = 0
      rw [sub_mul, hl, hA, sub_self]
    · rename_i s t
      change (L s - A) * (L t - A) = 0
      rw [sub_mul, mul_sub, mul_sub, hl, hr, hA,
        show L s * L t = A from avg_distinct_lines (fun h ↦ hij (congrArg some h))]
      simp
  · rw [Fintype.sum_option]
    change A + ∑ s, (L s - A) = 1
    ext v
    have hv : A.coeff v = ((Fintype.card K : ℚ) * Fintype.card K)⁻¹ := by
      rw [show A = basisAverage id from rfl, avg_coeff _ Function.injective_id]
      simp
    simp only [coeff_add, Finsupp.add_apply, coeff_sum, Finsupp.finsetSum_apply, coeff_sub,
      Finsupp.sub_apply]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      nsmul_eq_mul, L, sum_line_coeff, Nat.cast_add_one, hv, one_def]
    have hn : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    ring

/-- **Incidence with a plane direction.** The vector $(x,y)$ lies on the vertical line exactly
when $x=0$, and on the line with slope $s$ exactly when $y=sx$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, affine lines in the proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
@[expose] public def onSlope {K : Type*} [Field K] [DecidableEq K] (s : Option K)
    (z : K × K) : Bool := s.elim (decide (z.1 = 0)) fun m ↦ decide (z.2 = m * z.1)

private theorem line_range {K : Type*} [Field K] [DecidableEq K] {s : Option K} {z : K × K} :
    Multiplicative.ofAdd z ∈ Set.range (slopePoint s) ↔ onSlope s z = true := by
  obtain ⟨x, y⟩ := z
  cases s with
  | none =>
    constructor
    · rintro ⟨a, h⟩
      have hx : 0 = x := congrArg (fun v : Multiplicative (K × K) ↦ v.toAdd.1) h
      simpa [onSlope] using hx.symm
    · intro h
      have hx : x = 0 := by simpa [onSlope] using h
      exact ⟨y, hx ▸ rfl⟩
  | some m =>
    constructor
    · rintro ⟨a, h⟩
      have h₁ : a = x := congrArg (fun v : Multiplicative (K × K) ↦ v.toAdd.1) h
      have h₂ : m * a = y := congrArg (fun v : Multiplicative (K × K) ↦ v.toAdd.2) h
      simpa [onSlope, ← h₁] using h₂.symm
    · intro h
      have hy : y = m * x := by simpa [onSlope] using h
      exact ⟨x, hy ▸ rfl⟩

/-- **Coefficient of a plane projector.** Write $q=|K|$. The trivial projector has coefficient
$1/q^2$ everywhere, and the projector for a line $L$ has coefficient
$\mathbf 1_L(z)/q-1/q^2$ at $z$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definitions 5.3–5.4; line-projector coefficients here)][eisele-margolis2018zassenhaus]. -/
@[expose] public def planeCoefficient {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (i : Option (Option K)) (z : K × K) : ℚ :=
  let q : ℚ := Fintype.card K
  i.elim ((q * q)⁻¹) fun s ↦ (if onSlope s z then q⁻¹ else 0) - (q * q)⁻¹

/-- **Projector coefficient formula.** The rational group-ring coefficient of a plane block
at $z$ agrees with the affine incidence formula, including for the trivial block.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definitions 5.3–5.4; line-projector coefficients here)][eisele-margolis2018zassenhaus]. -/
public theorem coeff_planeBlock {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (i : Option (Option K)) (z : K × K) :
    (planeBlock K i).coeff (Multiplicative.ofAdd z) = planeCoefficient i z := by
  classical
  have hv : (basisAverage (id : Multiplicative (K × K) → _)).coeff (Multiplicative.ofAdd z) =
      ((Fintype.card K : ℚ) * Fintype.card K)⁻¹ := by
    rw [avg_coeff _ Function.injective_id]
    simp
  cases i with
  | none => exact hv
  | some s =>
    simp only [planeBlock, coeff_sub, Finsupp.sub_apply, hv, avg_coeff _ (point_inj s),
      line_range, planeCoefficient, Option.elim_some]

end MathlibExt.GroupTheory.ZassenhausConjecture
