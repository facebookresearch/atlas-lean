/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict interlacing on the unit circle

The half-angle sines encode the circular order of two point sets. They also give the
residues in the partial fractions of their quotient of monic root polynomials.
-/

open Finset Real Complex Polynomial

namespace CircleInterlacing

private abbrev Idx (n : ℕ) := Fin (n + 1)

private noncomputable abbrev halfSin (x y : ℝ) := Real.sin ((x - y) / 2)

private noncomputable abbrev ratio {n : ℕ} (x y : Idx n → ℝ) (j : Idx n) :=
  (∏ l, halfSin (x j) (y l)) / ∏ l ∈ univ.erase j, halfSin (x j) (x l)

private lemma sine_pos {x y : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) (hy : y ∈ Set.Ico 0 (2 * π))
    (h : y < x) : 0 < halfSin x y :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2, hy.1])

private lemma split_prod {n : ℕ} (s : Finset (Idx n)) (x : ℝ) (y : Idx n → ℝ)
    (hx : x ∈ Set.Ico 0 (2 * π)) (hy : ∀ i ∈ s, y i ∈ Set.Ico 0 (2 * π))
    (hne : ∀ i ∈ s, x ≠ y i) : ∃ a : ℝ, 0 < a ∧ ∏ i ∈ s, halfSin x (y i) =
      (-1 : ℝ) ^ ((s.filter (fun i ↦ x < y i)).card) * a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | insert i s hi ih =>
    obtain ⟨a, ha, ea⟩ := ih (fun j hj ↦ hy j (mem_insert_of_mem hj))
      (fun j hj ↦ hne j (mem_insert_of_mem hj))
    have hyi := hy i (mem_insert_self ..)
    have hni := hne i (mem_insert_self ..)
    rw [prod_insert hi, ea, filter_insert]
    by_cases h : x < y i
    · have neg : halfSin x (y i) < 0 := by
        have hp := sine_pos hyi hx h
        dsimp only [halfSin] at hp ⊢
        rw [show (y i - x) / 2 = -((x - y i) / 2) by ring, Real.sin_neg] at hp; linarith
      refine ⟨-halfSin x (y i) * a, mul_pos (neg_pos.mpr neg) ha, ?_⟩
      simp [h, hi, pow_succ]; ring
    · have pos := sine_pos hx hyi (lt_of_le_of_ne (not_lt.mp h) hni.symm)
      exact ⟨halfSin x (y i) * a, mul_pos pos ha, by simp [h]; ring⟩

private lemma signs {n : ℕ} (x y : Idx n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (ix : ∀ j, x j ∈ Set.Ico 0 (2 * π)) (iy : ∀ l, y l ∈ Set.Ico 0 (2 * π))
    (dis : ∀ j l, x j ≠ y l) :
    ((∀ j l, y l < x j ↔ l < j) ∨ (∀ j l, y l < x j ↔ l ≤ j)) ↔
    ((∀ j, 0 < ratio x y j) ∨ (∀ j, ratio x y j < 0)) := by
  classical
  -- Rank the second list at each entry of the first.
  let B := fun j ↦ univ.filter (fun l ↦ y l < x j)
  let r := fun j ↦ (B j).card
  have bound j : r j ≤ n + 1 := by simpa [r, B] using card_filter_le univ (fun l ↦ y l < x j)
  have rank (j l) : y l < x j ↔ l.val < r j := by
    constructor
    · intro h
      have sub : Iic l ⊆ B j := fun i hi ↦
        mem_filter.mpr ⟨mem_univ _, (hy.monotone (mem_Iic.mp hi)).trans_lt h⟩
      change l.val < (B j).card; have q := card_le_card sub; rw [Fin.card_Iic] at q; omega
    · contrapose!
      intro h
      have sub : B j ⊆ Iio l := by
        intro a ha; exact mem_Iio.mpr (hy.lt_iff_lt.mp ((mem_filter.mp ha).2.trans_le h))
      simpa only [Fin.card_Iio] using card_le_card sub
  have mono : Monotone r := fun _ _ h ↦
    card_le_card (fun _ ha ↦ mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp ha).2.trans_le (hx.monotone h)⟩)
  have rp j : ∃ a : ℝ, 0 < a ∧ ratio x y j = (if (r j + j.val) % 2 = 1 then 1 else -1) * a := by
    obtain ⟨a, ha, ea⟩ := split_prod univ (x j) y (ix j) (fun l _ ↦ iy l) (fun l _ ↦ dis j l)
    obtain ⟨b, hb, eb⟩ := split_prod (univ.erase j) (x j) x (ix j) (fun l _ ↦ ix l)
      (fun l hl ↦ fun e ↦ (mem_erase.mp hl).1 (hx.injective e.symm))
    have cc := card_filter_add_card_filter_not (s := (univ : Finset (Idx n)))
      (p := fun l ↦ y l < x j)
    have ce : (univ.filter (fun l ↦ ¬ y l < x j)) = univ.filter (fun l ↦ x j < y l) := by
      ext l; simp only [mem_filter, mem_univ, true_and, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h (dis j l), le_of_lt⟩
    rw [ce, card_univ, Fintype.card_fin] at cc
    have de : (univ.erase j).filter (fun l ↦ x j < x l) = Ioi j := by
      ext l; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi, hx.lt_iff_lt]
      exact ⟨And.right, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    rw [de, Fin.card_Ioi] at eb
    refine ⟨a / b, div_pos ha hb, ?_⟩; rw [ratio, ea, eb, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    change r j + _ = n + 1 at cc
    have := j.isLt
    simp only [Nat.even_iff]; split_ifs <;> first | (exfalso; omega) | ring
  have sl j : (0 < ratio x y j ↔ (r j + j.val) % 2 = 1) ∧
      (ratio x y j < 0 ↔ (r j + j.val) % 2 = 0) := by
    obtain ⟨a, ha, h⟩ := rp j; rw [h]; by_cases he : (r j + j.val) % 2 = 1
    · simp [he, ha, ha.le]
    · simp [ha, show (r j + j.val) % 2 = 0 by omega, ha.le]
  have qr : ((∀ j l, y l < x j ↔ l < j) ∨ (∀ j l, y l < x j ↔ l ≤ j)) ↔
      (∀ j, r j = j.val) ∨ (∀ j, r j = j.val + 1) := by
    constructor
    · rintro (h|h)
      · left; intro j; have e : B j = Iio j := by ext l; simp [B, h]
        change (B j).card = _; rw [e, Fin.card_Iio]
      · right; intro j; have e : B j = Iic j := by ext l; simp [B, h]
        change (B j).card = _; rw [e, Fin.card_Iic]
    · rintro (h|h)
      · exact Or.inl (fun j l ↦ (rank j l).trans (by rw [h]; rfl))
      · exact Or.inr (fun j l ↦ (rank j l).trans (by rw [h]; exact Nat.lt_succ_iff))
  rw [qr]; constructor
  · rintro (h|h)
    · exact Or.inr (fun j ↦ (sl j).2.mpr (by rw [h]; omega))
    · exact Or.inl (fun j ↦ (sl j).1.mpr (by rw [h]; omega))
  · intro h
    have parity (i j) : (r i + i.val) % 2 = (r j + j.val) % 2 := by
      rcases h with h|h
      · exact ((sl i).1.mp (h i)).trans ((sl j).1.mp (h j)).symm
      · exact ((sl i).2.mp (h i)).trans ((sl j).2.mp (h j)).symm
    -- A constant sign forces successive ranks to have opposite parities.
    have sm : StrictMono r := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
      have le := mono (Fin.castSucc_le_succ i); have e := parity i.castSucc i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at e; omega)
    have lower (j : Idx n) : j.val ≤ r j := by
      have sub : (Iio j).image r ⊆ range (r j) := by
        intro a ha; obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (sm (mem_Iio.mp hi))
      simpa [card_image_of_injective _ sm.injective] using card_le_card sub
    have upper (j : Idx n) : r j ≤ j.val + 1 := by
      have sub : (Ioi j).image r ⊆ Ioc (r j) (n + 1) := by
        intro a ha; obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact mem_Ioc.mpr ⟨sm (mem_Ioi.mp hi), bound i⟩
      have e := card_le_card sub
      rw [card_image_of_injective _ sm.injective, Fin.card_Ioi, Nat.card_Ioc] at e
      have := j.isLt; have := bound j; omega
    by_cases e : r 0 = 0
    · left; intro j; have := lower j; have := upper j; have h := parity j 0; simp [e] at h; omega
    · right; intro j; have := lower j; have := upper j
      have ez := upper 0; have h := parity j 0
      simp only [Fin.val_zero] at ez h; omega

private noncomputable abbrev point (t : ℝ) := Complex.exp ((t : ℂ) * I)

private noncomputable abbrev phase {n : ℕ} (x y : Idx n → ℝ) :=
  point (((∑ i, y i) - (∑ i, x i)) / 2)

private noncomputable abbrev poly {n : ℕ} (u : Idx n → ℂ) : Polynomial ℂ := ∏ i, (X - C (u i))

private lemma ep (s t : ℝ) : point (s + t) = point s * point t := by
  simp [point, add_mul, Complex.exp_add]

private lemma es (s t : ℝ) : point (s - t) = point s / point t := by
  simp [point, sub_mul, Complex.exp_sub]

private lemma isum {n : ℕ} (x : Idx n → ℝ) : point (∑ j, x j) = ∏ j, point (x j) := by
  simp [point, Complex.ofReal_sum, sum_mul, Complex.exp_sum]

private lemma half_phase {n : ℕ} (x y : Idx n → ℝ) :
    phase x y = (∏ j, point (y j / 2)) / (∏ j, point (x j / 2)) := by
  rw [phase, sub_div, es]; simp only [← isum, div_eq_mul_inv, sum_mul]

private lemma chord (s t : ℝ) :
    point s - point t = 2 * I * point (s / 2) * point (t / 2) * (halfSin s t : ℂ) := by
  rw [halfSin, Complex.ofReal_sin, Complex.sin]
  have h₁ : point (s / 2) * point (t / 2) *
      Complex.exp (-(((s - t) / 2 : ℝ) : ℂ) * I) = point t := by
    rw [← Complex.ofReal_neg]
    change point _ * point _ * point (-((s - t) / 2)) = _; rw [← ep, ← ep]; congr 1; ring
  have h₂ : point (s / 2) * point (t / 2) * point ((s - t) / 2) = point s := by
    rw [← ep, ← ep]; congr 1; ring
  linear_combination h₂.symm - h₁.symm +
    (point (s / 2) * point (t / 2) * (point ((s - t) / 2) -
      Complex.exp (-(((s - t) / 2 : ℝ) : ℂ) * I))) * Complex.I_sq

private lemma at_node {n : ℕ} (u : Idx n → ℂ) (j : Idx n) : (poly u).eval (u j) = 0 := by
  simp only [poly, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_univ j) (sub_self _)

private lemma deriv_node {n : ℕ} (u : Idx n → ℂ) (j : Idx n) :
    (poly u).derivative.eval (u j) = ∏ i ∈ univ.erase j, (u j - u i) := by
  simp only [poly, derivative_prod_finset, derivative_X_sub_C, mul_one,
    eval_finsetSum, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  rw [sum_eq_single j]
  · intro i _ hi; exact prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ j⟩) (sub_self _)
  · simp

private lemma chords {n : ℕ} (x y : Idx n → ℝ) (j : Idx n) :
    (poly (point ∘ y)).eval (point (x j)) / (poly (point ∘ x)).derivative.eval (point (x j)) =
      2 * I * phase x y * point (x j) * (ratio x y j : ℂ) := by
  let h := fun z : ℝ ↦ point (z / 2)
  let c := 2 * I * h (x j)
  have eq (v) : point (x j) - point v = c * h v * (halfSin (x j) v : ℂ) := chord ..
  have mult := prod_erase_mul (s := (univ : Finset (Idx n))) (fun i ↦ h (x i)) (mem_univ j)
  have pt : point (x j) = h (x j) * h (x j) := by dsimp [h]; rw [← ep]; congr 1; ring
  rw [show point (x j) = (point ∘ x) j from rfl, deriv_node]
  simp only [poly, Polynomial.eval_prod, eval_sub, eval_X, eval_C, Function.comp_apply, eq,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    card_erase_of_mem (mem_univ j), Nat.add_sub_cancel]
  rw [half_phase, ratio]; push_cast
  change (c ^ (n + 1) * (∏ i, h (y i)) * _) / (c ^ n * (∏ i ∈ univ.erase j, h (x i)) * _) =
    2 * I * ((∏ i, h (y i)) / (∏ i, h (x i))) * point (x j) * _
  rw [← mult, pt, pow_succ]
  have hc : c ≠ 0 := by simp [c, h, point]
  have hh : h (x j) ≠ 0 := Complex.exp_ne_zero _
  have he : (∏ i ∈ univ.erase j, h (x i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hc, hh, he]; dsimp only [c]; ring

private lemma pfrac {n : ℕ} (u v : Idx n → ℂ) (hu : Function.Injective u) (z : ℂ)
    (hz : ∀ j, z ≠ u j) :
    (poly v).eval z / (poly u).eval z =
      1 + ∑ j, ((poly v).eval (u j) / (poly u).derivative.eval (u j)) / (z - u j) := by
  let p := poly u; let q := poly v
  have deg (a : Idx n → ℂ) : (poly a).degree = ((univ : Finset (Idx n)).card : WithBot ℕ) := by
    simp [poly, degree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (a i))]
  -- Subtract the two monic polynomials before interpolating at the poles.
  have dl := degree_sub_lt_left ((deg v).trans (deg u).symm) (monic_prod_X_sub_C v univ).ne_zero
    (show q.leadingCoeff = p.leadingCoeff by
      rw [(monic_prod_X_sub_C v univ).leadingCoeff, (monic_prod_X_sub_C u univ).leadingCoeff])
  have eq := Lagrange.eq_interpolate hu.injOn (lt_of_lt_of_eq dl (deg v))
  rw [Lagrange.interpolate_eq_sum] at eq
  simp only [eval_sub, at_node, sub_zero] at eq
  have val := congrArg (Polynomial.eval z) eq
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, Polynomial.eval_prod, eval_X] at val
  have ne : (poly u).eval z ≠ 0 := by
    simp only [poly, Polynomial.eval_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz j)
  apply (div_eq_iff ne).mpr; rw [add_mul, one_mul, sum_mul, ← sub_eq_iff_eq_add'];
  have ev (a : Idx n → ℂ) (w : ℂ) : (poly a).eval w = ∏ j, (w - a j) := by
    simp [poly, Polynomial.eval_prod]
  rw [ev v z, ev u z, val]; apply sum_congr rfl; intro j _
  rw [deriv_node]
  have e : (poly u).eval z = (∏ i ∈ univ.erase j, (z - u i)) * (z - u j) := by
    simpa [poly, Polynomial.eval_prod] using
      (prod_erase_mul (s := univ) (fun i ↦ z - u i) (mem_univ j)).symm
  rw [ev u z] at e; rw [e, ev v (u j)]; field_simp [sub_ne_zero.mpr (hz j)]

/-- **Half-angle sine ratios characterize circular interlacing and determine the residues.**

Let $x_j,y_l$ be the increasing arguments in $[0,2\pi)$ of two disjoint sets of $m\ge1$
points each. Put $u_j=e^{ix_j}$, $v_l=e^{iy_l}$, $d=(\sum_l y_l-\sum_j x_j)/2$,
$\sigma=e^{id}$, and define the real numbers

$$\omega_j=\frac{\prod_l\sin((x_j-y_l)/2)}{\prod_{l\ne j}\sin((x_j-x_l)/2)}.$$

The two sets strictly alternate around the circle if and only if the $\omega_j$ are all
positive or all negative. Either set may supply the first point after cutting the circle
at zero. With zero-based indices the two possible orders say $y_l<x_j$ exactly when $l<j$,
or exactly when $l\le j$, respectively.

For the monic polynomials $P(z)=\prod_j(z-u_j)$ and $Q(z)=\prod_l(z-v_l)$, the residues
are $Q(u_j)/P'(u_j)=2i\sigma u_j\omega_j$. Off the poles one has

$$\frac{Q(z)}{P(z)}=1+2i\sigma\sum_j\frac{u_j\omega_j}{z-u_j}.$$

The sum of the ratios is $(\sigma^{-1}-\sigma)/(2i)=-\sin d$. Under interlacing,
dividing by this sum gives strictly positive weights summing to one.

Source: L. Golinskii and M. Kudryavtsev, *An inverse spectral theory for finite CMV
matrices*, Inverse Problems and Imaging 4 (2010), no. 1, 93–110,
[DOI](https://doi.org/10.3934/ipi.2010.4.93), read in
[arXiv:0705.4353v1](https://arxiv.org/pdf/0705.4353v1#page=8), Proposition 3.1,
(3.2)–(3.4), pp. 8–9. The chord factorization following (3.9), p. 10, is used there for
spectral masses. The general residue, partial-fraction and normalization identities for
these two point sets are derived here. -/
public theorem sine_ratio_criterion_and_residues {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (ix : ∀ j, x j ∈ Set.Ico 0 (2 * π))
    (iy : ∀ j, y j ∈ Set.Ico 0 (2 * π)) (dis : ∀ j l, x j ≠ y l) :
    let u := fun j ↦ Complex.exp ((x j : ℂ) * I)
    let v := fun j ↦ Complex.exp ((y j : ℂ) * I)
    let d := ((∑ j, y j) - ∑ j, x j) / 2
    let σ := Complex.exp ((d : ℂ) * I)
    let ω := fun j ↦ (∏ l, Real.sin ((x j - y l) / 2)) /
      ∏ l ∈ univ.erase j, Real.sin ((x j - x l) / 2)
    let P : Polynomial ℂ := ∏ j, (X - C (u j))
    let Q : Polynomial ℂ := ∏ l, (X - C (v l))
    let alt := (∀ j l, y l < x j ↔ l < j) ∨ (∀ j l, y l < x j ↔ l ≤ j)
    (alt ↔ ((∀ j, 0 < ω j) ∨ (∀ j, ω j < 0))) ∧
      (∀ j, Q.eval (u j) / P.derivative.eval (u j) = 2 * I * σ * u j * (ω j : ℂ)) ∧
      (∀ z : ℂ, (∀ j, z ≠ u j) → Q.eval z / P.eval z =
        1 + 2 * I * σ * ∑ j, u j * (ω j : ℂ) / (z - u j)) ∧
      ((∑ j, ω j : ℝ) : ℂ) = (σ⁻¹ - σ) / (2 * I) ∧
      (∑ j, ω j) = -Real.sin d ∧
      (alt → (∀ j, 0 < ω j / ∑ i, ω i) ∧ ∑ j, ω j / (∑ i, ω i) = 1) := by
  dsimp only
  let u := point ∘ x; let v := point ∘ y; let σ := phase x y; let ω := ratio x y
  have ui : Function.Injective u := by
    intro i j eq; apply hx.injective
    apply Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) (ix i) (ix j)
    exact Subtype.ext eq
  have frac (z : ℂ) (hz : ∀ i, z ≠ u i) : (poly v).eval z / (poly u).eval z =
      1 + 2 * I * σ * ∑ j, u j * (ω j : ℂ) / (z - u j) := by
    rw [pfrac u v ui z hz, mul_sum]; congr 1; apply sum_congr rfl; intro j _
    rw [show (poly v).eval (u j) / (poly u).derivative.eval (u j) =
      2 * I * σ * u j * (ω j : ℂ) from chords x y j]; ring
  have un i : u i ≠ 0 := Complex.exp_ne_zero _
  have sn : σ ≠ 0 := Complex.exp_ne_zero _
  have eq0 := frac 0 (fun j ↦ (un j).symm)
  have e0 (a : Idx n → ℝ) : (poly (point ∘ a)).eval 0 = (-1 : ℂ) ^ (n + 1) * point (∑ j, a j) := by
    simp only [poly, Polynomial.eval_prod, eval_sub, eval_X, eval_C,
      Function.comp_apply, zero_sub, isum]
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using
      (show (∏ j, -point (a j)) = ∏ j, (-1 : ℂ) * point (a j) by simp)
  let d : ℝ := ((∑ j, y j) - (∑ j, x j)) / 2
  have ed : σ ^ 2 = point ((∑ j, y j) - (∑ j, x j)) := by
    rw [sq]; change point d * point d = _; rw [← ep]; congr 1; dsimp [d]; ring
  have ratio0 : (poly v).eval 0 / (poly u).eval 0 = σ ^ 2 := by rw [e0 y, e0 x, ed, es]; field_simp
  have neg j : u j * (ω j : ℂ) / (0 - u j) = -(ω j : ℂ) := by field_simp [un j]; ring
  simp only [ratio0, neg, sum_neg_distrib] at eq0
  have total : ((∑ j, ω j : ℝ) : ℂ) = (σ⁻¹ - σ) / (2 * I) := by
    rw [Complex.ofReal_sum]; field_simp [sn]; linear_combination eq0
  have sine : (σ⁻¹ - σ) / (2 * I) = -((Real.sin d : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]; change ((point d)⁻¹ - point d) / (2 * I) = _
    rw [neg_mul, Complex.exp_neg]
    change ((point d)⁻¹ - point d) / (2 * I) = -(((point d)⁻¹ - point d) * I / 2)
    apply (div_eq_iff (by norm_num : (2 : ℂ) * I ≠ 0)).mpr
    linear_combination ((point d)⁻¹ - point d) * Complex.I_sq
  have hs := signs x y hx hy ix iy dis
  refine ⟨hs, chords x y, frac, total, ?_, ?_⟩
  · exact_mod_cast total.trans sine
  · intro alt
    rcases hs.mp alt with h|h
    · have pos : 0 < ∑ j, ω j := sum_pos (fun i _ ↦ h i) univ_nonempty
      exact ⟨fun j ↦ div_pos (h j) pos, by
        change (∑ j, ω j / ∑ i, ω i) = 1
        simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ pos.ne'⟩
    · have neg : (∑ j, ω j) < 0 := sum_neg (fun i _ ↦ h i) univ_nonempty
      exact ⟨fun j ↦ div_pos_of_neg_of_neg (h j) neg, by
        change (∑ j, ω j / ∑ i, ω i) = 1
        simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ neg.ne⟩

end CircleInterlacing
