/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Spaces of forms and evaluation of forms as linear functionals
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoAlg

open MvPolynomial
open MathlibExt.AlgebraicGeometry.Bezout (linearForm linearForm_isHomogeneous)

variable {k : ℕ}

/-- Coefficient vectors of linear forms vanishing at `x`. -/
def Perp (x : Fin k → ℝ) : Set (Fin k → ℝ) := {c | ∑ i, c i * x i = 0}

/-- Evaluating a real linear form gives the dot product of its coefficients with the point. -/
lemma eval_lin (c x : Fin k → ℝ) : eval x (linearForm c) = ∑ i, c i * x i := by
  simp [linearForm, map_sum]

/-- The real span of products of a linear form vanishing at `x`, a linear form vanishing at `y` and
a homogeneous form of degree `j`. -/
noncomputable def T (x y : Fin k → ℝ) (j : ℕ) : Submodule ℝ (MvPolynomial (Fin k) ℝ) :=
  Submodule.span ℝ {P | ∃ c ∈ Perp x, ∃ c' ∈ Perp y, ∃ w : MvPolynomial (Fin k) ℝ,
    w.IsHomogeneous j ∧ P = linearForm c * linearForm c' * w}

private lemma prod_mem_T {x y : Fin k → ℝ} {j : ℕ} {c c' : Fin k → ℝ}
    (hc : c ∈ Perp x) (hc' : c' ∈ Perp y)
    {w : MvPolynomial (Fin k) ℝ} (hw : w.IsHomogeneous j) :
    linearForm c * linearForm c' * w ∈ T x y j :=
  Submodule.subset_span ⟨c, hc, c', hc', w, hw, rfl⟩

private lemma mul_mem_T {x y : Fin k → ℝ} {j : ℕ} {P : MvPolynomial (Fin k) ℝ} (hP : P ∈ T x y j)
    {Q : MvPolynomial (Fin k) ℝ} {i : ℕ} (hQ : Q.IsHomogeneous i) : Q * P ∈ T x y (i + j) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨c, hc, c', hc', w, hw, rfl⟩ := hP
    rw [mul_left_comm Q]
    exact prod_mem_T hc hc' (hQ.mul hw)
  | zero => simp
  | add P P' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul r P _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- Adding real coefficient vectors adds their linear forms. -/
lemma lin_add (c c' : Fin k → ℝ) : linearForm (c + c') = linearForm c + linearForm c' := by
  simp [linearForm, add_mul, Finset.sum_add_distrib]

/-- Scaling a real coefficient vector by `r` multiplies its linear form by `C r`. -/
lemma lin_smul (r : ℝ) (c : Fin k → ℝ) : linearForm (r • c) = C r * linearForm c := by
  simp [linearForm, Finset.mul_sum, mul_assoc]

private lemma lin_sub (c c' : Fin k → ℝ) : linearForm (c - c') = linearForm c - linearForm c' := by
  simp [linearForm, sub_mul, Finset.sum_sub_distrib]

private lemma lin_single (i : Fin k) : linearForm (Pi.single i (1 : ℝ)) = X i := by
  simp only [linearForm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

variable {x y : Fin k → ℝ} {α β : Fin k → ℝ}

/-- Coefficients of `Xᵢ - xᵢ linearForm α - yᵢ linearForm β`, vanishing at both points when `α` and
`β` are dual to `x` and `y`. -/
private noncomputable def gvec (x y α β : Fin k → ℝ) (i : Fin k) : Fin k → ℝ :=
  Pi.single i 1 - x i • α - y i • β

private lemma X_eq (x y α β : Fin k → ℝ) (i : Fin k) :
    X i = C (x i) * linearForm α + C (y i) * linearForm β + linearForm (gvec x y α β i) := by
  rw [gvec, lin_sub, lin_sub, lin_smul, lin_smul, lin_single]; ring

private lemma gvec_perp (hx : ∑ j, α j * x j = 1) (hy : ∑ j, α j * y j = 0)
    (hx' : ∑ j, β j * x j = 0) (hy' : ∑ j, β j * y j = 1) (i : Fin k) :
    gvec x y α β i ∈ Perp x ∧ gvec x y α β i ∈ Perp y := by
  constructor <;>
  · simp only [Perp, Set.mem_ofPred_eq, gvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Pi.single_apply]
    simp [hx, hy, hx', hy']

/-- The remainder condition: a linear form vanishing at both points for `j = 1`, or membership in
`T x y (j - 2)` for `j ≥ 2`. -/
private def Good (x y : Fin k → ℝ) (j : ℕ) (R : MvPolynomial (Fin k) ℝ) : Prop :=
  (j = 1 ∧ ∃ g ∈ Perp x, g ∈ Perp y ∧ R = linearForm g) ∨ (2 ≤ j ∧ R ∈ T x y (j - 2))

section Split

variable (hx : ∑ j, α j * x j = 1) (hy : ∑ j, α j * y j = 0)
    (hx' : ∑ j, β j * x j = 0) (hy' : ∑ j, β j * y j = 1)
include hx hy hx' hy'

private lemma step {j : ℕ} (hj : 1 ≤ j) {R : MvPolynomial (Fin k) ℝ} (hR : Good x y j R) (ax ay : ℝ)
    (i : Fin k) : Good x y (j + 1) (C (x i * ay) * linearForm α * linearForm β ^ j +
      C (y i * ax) * linearForm β * linearForm α ^ j + linearForm (gvec x y α β i) *
        (C ax * linearForm α ^ j + C ay * linearForm β ^ j) + X i * R) := by
  right
  refine ⟨by omega, ?_⟩
  have hαy : α ∈ Perp y := hy
  have hβx : β ∈ Perp x := hx'
  obtain ⟨hgx, hgy⟩ := gvec_perp hx hy hx' hy' i
  have hpow (j' : ℕ) (c : Fin k → ℝ) : (linearForm c ^ j').IsHomogeneous j' := by
    simpa using (linearForm_isHomogeneous c).pow j'
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [show j' + 1 + 1 - 2 = j' by omega]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · rw [show C (x i * ay) * linearForm α * linearForm β ^ (j' + 1) =
        C (x i * ay) * (linearForm β * linearForm α * linearForm β ^ j') by ring]
    simpa using mul_mem_T (prod_mem_T hβx hαy (hpow j' β)) (isHomogeneous_C _ (x i * ay))
  · rw [show C (y i * ax) * linearForm β * linearForm α ^ (j' + 1) =
        C (y i * ax) * (linearForm β * linearForm α * linearForm α ^ j') by ring]
    simpa using mul_mem_T (prod_mem_T hβx hαy (hpow j' α)) (isHomogeneous_C _ (y i * ax))
  · rw [mul_add]
    refine add_mem ?_ ?_
    · rw [show linearForm (gvec x y α β i) * (C ax * linearForm α ^ (j' + 1)) =
          C ax * (linearForm (gvec x y α β i) * linearForm α * linearForm α ^ j') by ring]
      simpa using mul_mem_T (prod_mem_T hgx hαy (hpow j' α)) (isHomogeneous_C _ ax)
    · rw [show linearForm (gvec x y α β i) * (C ay * linearForm β ^ (j' + 1)) =
          C ay * (linearForm β * linearForm (gvec x y α β i) * linearForm β ^ j') by ring]
      simpa using mul_mem_T (prod_mem_T hβx hgy (hpow j' β)) (isHomogeneous_C _ ay)
  · rcases hR with ⟨h1, g, hg, hg', rfl⟩ | ⟨h2, hRT⟩
    · have hj' : j' = 0 := by omega
      subst hj'
      rw [X_eq x y α β i]
      have h0 : (1 : MvPolynomial (Fin k) ℝ).IsHomogeneous 0 := isHomogeneous_one _ _
      rw [show (C (x i) * linearForm α + C (y i) * linearForm β + linearForm (gvec x y α β i)) *
        linearForm g = C (x i) * (linearForm g * linearForm α * 1) +
          C (y i) * (linearForm β * linearForm g * 1) +
          linearForm (gvec x y α β i) * linearForm g * 1 by ring]
      refine add_mem (add_mem ?_ ?_) (prod_mem_T hgx hg' h0)
      · simpa using mul_mem_T (prod_mem_T hg hαy h0) (isHomogeneous_C _ (x i))
      · simpa using mul_mem_T (prod_mem_T hβx hg' h0) (isHomogeneous_C _ (y i))
    · have := mul_mem_T hRT (isHomogeneous_X ℝ i)
      rwa [show 1 + (j' + 1 - 2) = j' by omega] at this

private lemma decomp (j : ℕ) : ∀ m : Fin k →₀ ℕ, m.degree = j + 1 → ∃ R, Good x y (j + 1) R ∧
    monomial m (1 : ℝ) = C (eval x (monomial m 1)) * linearForm α ^ (j + 1) +
      C (eval y (monomial m 1)) * linearForm β ^ (j + 1) + R := by
  induction j with
  | zero =>
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i, m = Finsupp.single i 1 := by
      have hs : ∑ l, m l = 1 := by rw [← Finsupp.degree_eq_sum, hm]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h; push Not at h
        simp [h] at hs
      refine ⟨i, ?_⟩
      ext l
      by_cases hl : l = i
      · subst hl
        have : m l ≤ 1 := hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp; omega
      · have : m i + m l ≤ 1 := by
          rw [← hs, ← Finset.sum_pair (Ne.symm hl)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simp [Ne.symm hl]; omega
    refine ⟨linearForm (gvec x y α β i), Or.inl ⟨rfl, gvec x y α β i, (gvec_perp hx hy hx' hy' i).1,
      (gvec_perp hx hy hx' hy' i).2, rfl⟩, ?_⟩
    rw [show monomial (Finsupp.single i 1) (1 : ℝ) = X i from rfl]
    simp only [eval_X, zero_add, pow_one]
    exact X_eq x y α β i
  | succ j ih =>
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h; push Not at h
      have : m = 0 := Finsupp.ext h
      simp [this] at hm
    set m' := m - Finsupp.single i 1
    have hm' : m = m' + Finsupp.single i 1 := by
      ext l; by_cases hl : l = i
      · subst hl; simp [m']; omega
      · simp [m', Ne.symm hl]
    have hdeg : m'.degree = j + 1 := by
      have := congrArg Finsupp.degree hm'
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨R, hR, hRe⟩ := ih m' hdeg
    refine ⟨_, step hx hy hx' hy' (by omega) hR (eval x (monomial m' 1)) (eval y (monomial m' 1)) i,
      ?_⟩
    have hmono : monomial m (1 : ℝ) = X i * monomial m' 1 := by
      rw [hm', add_comm, ← mul_one (1 : ℝ), ← monomial_mul_monomial, mul_one]; rfl
    have ex : eval x (monomial m (1 : ℝ)) = x i * eval x (monomial m' 1) := by
      rw [hmono, eval_mul, eval_X]
    have ey : eval y (monomial m (1 : ℝ)) = y i * eval y (monomial m' 1) := by
      rw [hmono, eval_mul, eval_X]
    rw [ex, ey]
    conv_lhs => rw [hmono, hRe]
    rw [X_eq x y α β i]
    simp only [map_mul]
    ring

/-- Given `α` and `β` dual to `x` and `y`, a homogeneous form of degree `d ≥ 2` vanishing at both
points belongs to `T x y (d - 2)`. -/
theorem mem_T {d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin k) ℝ} (hf : f.IsHomogeneous d)
    (hfx : eval x f = 0) (hfy : eval y f = 0) : f ∈ T x y (d - 2) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hrep : f = ∑ m ∈ f.support, C (f.coeff m) * monomial m 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial, mul_one]
  have key : ∀ m ∈ f.support, ∃ R ∈ T x y (j + 1 - 2),
      monomial m (1 : ℝ) = C (eval x (monomial m 1)) * linearForm α ^ (j + 1) +
        C (eval y (monomial m 1)) * linearForm β ^ (j + 1) + R := by
    intro m hm
    have hdeg : m.degree = j + 1 := by
      have := hf (mem_support_iff.mp hm)
      rw [Finsupp.degree_eq_weight_one] at *; exact this
    obtain ⟨R, hR, he⟩ := decomp hx hy hx' hy' j m hdeg
    rcases hR with ⟨h1, -⟩ | ⟨-, hRT⟩
    · omega
    · exact ⟨R, hRT, he⟩
  choose! R hRT hRe using key
  have hex : eval x f = ∑ m ∈ f.support, f.coeff m * eval x (monomial m 1) := by
    conv_lhs => rw [hrep]
    simp [map_sum]
  have hey : eval y f = ∑ m ∈ f.support, f.coeff m * eval y (monomial m 1) := by
    conv_lhs => rw [hrep]
    simp [map_sum]
  have hsum : f = C (eval x f) * linearForm α ^ (j + 1) + C (eval y f) * linearForm β ^ (j + 1) +
      ∑ m ∈ f.support, C (f.coeff m) * R m := by
    calc f = ∑ m ∈ f.support, C (f.coeff m) * monomial m 1 := hrep
      _ = ∑ m ∈ f.support, C (f.coeff m) * (C (eval x (monomial m 1)) * linearForm α ^ (j + 1) +
            C (eval y (monomial m 1)) * linearForm β ^ (j + 1) + R m) :=
          Finset.sum_congr rfl fun m hm => by rw [← hRe m hm]
      _ = _ := by
          rw [hex, hey]
          simp only [mul_add, Finset.sum_add_distrib, map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [hsum, hfx, hfy, map_zero, zero_mul, zero_mul, zero_add, zero_add]
  exact Submodule.sum_mem _ fun m hm => by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hRT m hm)

end Split

/-- The real span of products of a linear form vanishing at `x` and a homogeneous form of degree
`j`. -/
noncomputable def T1 (x : Fin k → ℝ) (j : ℕ) : Submodule ℝ (MvPolynomial (Fin k) ℝ) :=
  Submodule.span ℝ {P | ∃ c ∈ Perp x, ∃ w : MvPolynomial (Fin k) ℝ,
    w.IsHomogeneous j ∧ P = linearForm c * w}

private lemma prod_mem_T1 {x : Fin k → ℝ} {j : ℕ} {c : Fin k → ℝ} (hc : c ∈ Perp x)
    {w : MvPolynomial (Fin k) ℝ} (hw : w.IsHomogeneous j) : linearForm c * w ∈ T1 x j :=
  Submodule.subset_span ⟨c, hc, w, hw, rfl⟩

private lemma mul_mem_T1 {x : Fin k → ℝ} {j : ℕ} {P : MvPolynomial (Fin k) ℝ} (hP : P ∈ T1 x j)
    {Q : MvPolynomial (Fin k) ℝ} {i : ℕ} (hQ : Q.IsHomogeneous i) : Q * P ∈ T1 x (i + j) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨c, hc, w, hw, rfl⟩ := hP
    rw [show Q * (linearForm c * w) = linearForm c * (Q * w) by ring]
    exact prod_mem_T1 hc (hQ.mul hw)
  | zero => simp
  | add P P' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul r P _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- Coefficients of the forms `Xᵢ - xᵢ linearForm α`, which vanish at `x` when `α · x = 1`. -/
private noncomputable def gvec1 (x α : Fin k → ℝ) (i : Fin k) : Fin k → ℝ := Pi.single i 1 - x i • α

private lemma X_eq1 (x α : Fin k → ℝ) (i : Fin k) :
    X i = C (x i) * linearForm α + linearForm (gvec1 x α i) := by
  rw [gvec1, lin_sub, lin_smul, lin_single]; ring

private lemma gvec1_perp {x α : Fin k → ℝ} (hx : ∑ j, α j * x j = 1) (i : Fin k) :
    gvec1 x α i ∈ Perp x := by
  simp only [Perp, Set.mem_ofPred_eq, gvec1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Pi.single_apply]
  simp [hx]

private lemma decomp1 {x α : Fin k → ℝ} (hx : ∑ j, α j * x j = 1) (j : ℕ) :
    ∀ m : Fin k →₀ ℕ, m.degree = j + 1 →
      monomial m (1 : ℝ) - C (eval x (monomial m 1)) * linearForm α ^ (j + 1) ∈ T1 x j := by
  induction j with
  | zero =>
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i, m = Finsupp.single i 1 := by
      have hs : ∑ l, m l = 1 := by rw [← Finsupp.degree_eq_sum, hm]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h; push Not at h
        simp [h] at hs
      refine ⟨i, ?_⟩
      ext l
      by_cases hl : l = i
      · subst hl
        have : m l ≤ 1 := hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp; omega
      · have : m i + m l ≤ 1 := by
          rw [← hs, ← Finset.sum_pair (Ne.symm hl)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simp [Ne.symm hl]; omega
    rw [show monomial (Finsupp.single i 1) (1 : ℝ) = X i from rfl]
    simp only [eval_X, zero_add, pow_one]
    rw [X_eq1 x α i, add_sub_cancel_left]
    simpa using prod_mem_T1 (gvec1_perp hx i) (isHomogeneous_one (σ := Fin k) (R := ℝ))
  | succ j ih =>
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h; push Not at h
      have : m = 0 := Finsupp.ext h
      simp [this] at hm
    set m' := m - Finsupp.single i 1
    have hm' : m = m' + Finsupp.single i 1 := by
      ext l; by_cases hl : l = i
      · subst hl; simp [m']; omega
      · simp [m', Ne.symm hl]
    have hdeg : m'.degree = j + 1 := by
      have := congrArg Finsupp.degree hm'
      rw [map_add, Finsupp.degree_single] at this
      omega
    have hR := ih m' hdeg
    have hmono : monomial m (1 : ℝ) = X i * monomial m' 1 := by
      rw [hm', add_comm, ← mul_one (1 : ℝ), ← monomial_mul_monomial, mul_one]; rfl
    have ex : eval x (monomial m (1 : ℝ)) = x i * eval x (monomial m' 1) := by
      rw [hmono, eval_mul, eval_X]
    rw [ex, hmono]
    set e := eval x (monomial m' (1 : ℝ))
    have hsplit : X i * monomial m' (1 : ℝ) - C (x i * e) * linearForm α ^ (j + 1 + 1) =
        X i * (monomial m' 1 - C e * linearForm α ^ (j + 1)) +
          C e * (linearForm (gvec1 x α i) * linearForm α ^ (j + 1)) := by
      rw [X_eq1 x α i, map_mul]; ring
    rw [hsplit]
    refine add_mem ?_ ?_
    · have := mul_mem_T1 hR (isHomogeneous_X ℝ i)
      rwa [show 1 + j = j + 1 by ring] at this
    · have hw : (linearForm α ^ (j + 1)).IsHomogeneous (j + 1) := by
        simpa using (linearForm_isHomogeneous α).pow (j + 1)
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (prod_mem_T1 (gvec1_perp hx i) hw)

/-- If `α · x = 1`, a homogeneous form of degree `d ≥ 1` vanishing at `x` belongs to
`T1 x (d - 1)`. -/
theorem mem_T1 {x α : Fin k → ℝ} (hx : ∑ j, α j * x j = 1) {d : ℕ} (hd : 1 ≤ d)
    {f : MvPolynomial (Fin k) ℝ} (hf : f.IsHomogeneous d) (hfx : eval x f = 0) :
    f ∈ T1 x (d - 1) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrep : f = ∑ m ∈ f.support, C (f.coeff m) * monomial m 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial, mul_one]
  have hex : eval x f = ∑ m ∈ f.support, f.coeff m * eval x (monomial m 1) := by
    conv_lhs => rw [hrep]
    simp [map_sum]
  have hdeg : ∀ m ∈ f.support, m.degree = j + 1 := fun m hm => by
    have := hf (mem_support_iff.mp hm); rwa [Finsupp.degree_eq_weight_one]
  have : f = C (eval x f) * linearForm α ^ (j + 1) + ∑ m ∈ f.support, C (f.coeff m) *
      (monomial m 1 - C (eval x (monomial m 1)) * linearForm α ^ (j + 1)) := by
    rw [hex]
    simp only [mul_sub, Finset.sum_sub_distrib, map_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [← hrep]; ring
  rw [this, hfx, map_zero, zero_mul, zero_add]
  exact Submodule.sum_mem _ fun m hm => by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (decomp1 hx j m (hdeg m hm))

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoAlg
