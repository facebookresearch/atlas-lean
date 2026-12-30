/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.Pipeline

/-!
# Polynomial bounds for the locality reduction

Explicit polynomial bounds on the scale $\sigma$ and the shift $\tau$ of the locality reduction.
For an input Hamiltonian with $m$ terms and coefficient norm $C = \sum_k |c_k|$ and an accuracy
$\varepsilon > 0$, put $x = m + C + 4 / \min(\varepsilon, 1) + 1$. Then
$$\sigma \le 8 \cdot 2^{128} \bigl(2^{32} (2^{32} x^{11})^{11}\bigr)^{52} + 1, \qquad
  |\tau| \le 2^{128} \bigl(2^{32} (2^{32} x^{11})^{11}\bigr)^{52} + x + 2^{32} x^{11},$$
polynomials in $x$. Each stage turns a bound $x \ge 1$ on the number of terms, the coefficient norm
and $1/\delta$ into the bound $2^{32} x^{11}$ (a subdivision round) or a coefficient-norm bound
$2^{128} x^{52}$ (the three-body reduction): each round's coupling is polynomial in the norm left
by the previous round.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction

set_option autoImplicit false

open SubdivisionGadget ThreeBodyGadget

/-! ## Coefficient norms of the constructions -/

theorem sum_map_le_sum_map' {α : Type*} (L : List α) {f g : α → ℚ} (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_map_affine (L : PauliHam) (a b : ℚ) :
    (L.map fun t => a + b * |t.1|).sum = L.length * a + b * normBound L := by
  induction L with
  | nil => simp [normBound]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, normBound_cons, List.length_cons]
    push_cast
    ring

theorem sum_map_const_le {α : Type*} (L : List α) {f : α → ℚ} {a : ℚ} (h : ∀ x ∈ L, f x ≤ a) :
    (L.map f).sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := h y List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    push_cast
    linarith

theorem sqrtLowerRat_le (q : ℚ) (hq : 0 ≤ q) : sqrtLowerRat q ≤ q + 1 := by
  have h1 := sq_sqrtLowerRat_le hq
  have h0 := sqrtLowerRat_nonneg q
  nlinarith

theorem normBound_subdivisionTerms (n : ℕ) {t : ℚ} (ht : 0 < t) (j : ℕ)
    (term : ℚ × PauliString) :
    normBound (subdivisionTerms n t j term) ≤ 2 * t ^ 2 + 2 * t + 2 * t * |term.1| := by
  have hΔ := ratPenalty_mem term.1 ht
  have hκ0 : 0 ≤ ratCoupling term.1 t := mul_nonneg (sqrtLowerRat_nonneg _) ht.le
  have hκ : ratCoupling term.1 t ≤ t * (|term.1| + 1) := by
    unfold ratCoupling
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sqrtLowerRat_le _ (abs_nonneg _)) ht.le
  have hs : |ratSign term.1| = 1 := by unfold ratSign; split_ifs <;> norm_num
  have hΔ0 : 0 ≤ ratPenalty term.1 t / 2 := by nlinarith [sq_nonneg t]
  simp only [subdivisionTerms, normBound, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  rw [abs_neg, abs_neg, abs_mul, hs, mul_one, abs_of_nonneg hκ0, abs_of_nonneg hΔ0]
  nlinarith

theorem normBound_subdivide_le (n : ℕ) {t : ℚ} (ht : 0 < t) (H : PauliHam) :
    normBound (subdivide n t H) ≤ normBound (lightPart H) +
      (heavyPart H).length * (2 * t ^ 2 + 2 * t) + 2 * t * normBound (heavyPart H) := by
  rw [subdivide, normBound_append, normBound_flatMap, ← Fin.sum_univ_def]
  have h1 : ∑ j : Fin (heavyPart H).length,
      normBound (subdivisionTerms n t j.val (heavyPart H)[j.1]) ≤
      ∑ j : Fin (heavyPart H).length, (2 * t ^ 2 + 2 * t + 2 * t * |((heavyPart H)[j.1]).1|) :=
    Finset.sum_le_sum fun j _ => normBound_subdivisionTerms n ht _ _
  have h2 : ∑ j : Fin (heavyPart H).length,
      (2 * t ^ 2 + 2 * t + 2 * t * |((heavyPart H)[j.1]).1|) =
      (heavyPart H).length * (2 * t ^ 2 + 2 * t) + 2 * t * normBound (heavyPart H) := by
    rw [Fin.sum_univ_fun_getElem (heavyPart H)
      (fun term => 2 * t ^ 2 + 2 * t + 2 * t * |term.1|), sum_map_affine]
  linarith

theorem normBound_tensorHam (n : ℕ) (H₁ H₂ : PauliHam) :
    normBound (tensorHam n H₁ H₂) = normBound H₁ * normBound H₂ := by
  have inner : ∀ (c : ℚ) (s : PauliString),
      normBound (H₂.map fun t₂ => (c * t₂.1, s ++ shiftString n t₂.2)) = |c| * normBound H₂ := by
    intro c s
    induction H₂ with
    | nil => simp [normBound]
    | cons t H ih =>
      rw [List.map_cons, normBound_cons, ih, normBound_cons, abs_mul]
      ring
  induction H₁ with
  | nil => simp [tensorHam, normBound]
  | cons t H ih =>
    rw [tensorHam, List.flatMap_cons, normBound_append, ← tensorHam, ih, inner, normBound_cons]
    ring

theorem normBound_yList_le (H : PauliHam) : normBound (yList H) ≤ 7 * normBound H := by
  have hsplit := normBound_filter_add IsCubic H
  rw [← cubicPart, ← quadPart] at hsplit
  have hq := normBound_nonneg (quadPart H)
  have hy : normBound ((cubicPart H).flatMap yTerms) = 7 * normBound (cubicPart H) := by
    rw [normBound_flatMap]
    have e : ∀ t : ℚ × PauliString, normBound (yTerms t) = 0 + 7 * |t.1| := by
      intro t
      simp only [yTerms, normBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        abs_abs, abs_neg]
      ring
    simp only [e]
    rw [sum_map_affine]
    ring
  rw [yList, normBound_append, hy]
  linarith

/-! ## A subdivision round -/

/-- **Growth constant of a subdivision round.** -/
def subC : ℚ := 2 ^ 32

-- Powers of a number at least one grow with the exponent.
theorem pow_mono_of_one_le {x : ℚ} (hx : 1 ≤ x) {i j : ℕ} (h : i ≤ j) : x ^ i ≤ x ^ j :=
  pow_le_pow_right₀ hx h

/-- **Size after a subdivision round.** If $x \ge 1$ bounds the number of terms, the coefficient
norm and $1/\delta$ for $0 < \delta \le 1$, the subdivided Hamiltonian has at most
$2^{32} x^{11}$ terms and coefficient norm at most $2^{32} x^{11}$. -/
theorem subdivide_bound (n : ℕ) {H : PauliHam} {x δ : ℚ} (hx : 1 ≤ x)
    (hL : (H.length : ℚ) ≤ x) (hC : normBound H ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 1 / δ ≤ x) :
    ((subdivide n (subdivisionParam H δ) H).length : ℚ) ≤ subC * x ^ 11 ∧
      normBound (subdivide n (subdivisionParam H δ) H) ≤ subC * x ^ 11 := by
  have hsplit := normBound_filter_add IsHeavy H
  rw [← heavyPart, ← lightPart] at hsplit
  set M := (heavyPart H).length with hMdef
  set C := normBound (heavyPart H) with hCdef
  set h := normBound (lightPart H) with hhdef
  have hC0 : 0 ≤ C := normBound_nonneg _
  have hh0 : 0 ≤ h := normBound_nonneg _
  have hCx : C ≤ x := by linarith
  have hhx : h ≤ x := by linarith
  have hMx : (M : ℚ) ≤ x := le_trans (by exact_mod_cast length_heavyPart_le H) hL
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have p1 : x ≤ x ^ 5 := by simpa using pow_mono_of_one_le hx (by norm_num : 1 ≤ 5)
  have p2 : x ^ 2 ≤ x ^ 5 := pow_mono_of_one_le hx (by norm_num)
  have p3 : x ^ 3 ≤ x ^ 5 := pow_mono_of_one_le hx (by norm_num)
  have p0 : (1 : ℚ) ≤ x ^ 5 := one_le_pow₀ hx
  -- the threshold
  have hQ : 9 * C * (h + 2 * C + δ) + 12 * C * h + 3 * h ^ 2 + 768 * (M : ℚ) ^ 2 * 4 ^ 2 * C ^ 2 ≤
      9 * x * (x + 2 * x + 1) + 12 * x * x + 3 * x ^ 2 + 768 * x ^ 2 * 4 ^ 2 * x ^ 2 := by
    gcongr
  have hQ0 : 0 ≤ 9 * C * (h + 2 * C + δ) + 12 * C * h + 3 * h ^ 2 +
      768 * (M : ℚ) ^ 2 * 4 ^ 2 * C ^ 2 := by positivity
  have hdiv : (9 * C * (h + 2 * C + δ) + 12 * C * h + 3 * h ^ 2 +
      768 * (M : ℚ) ^ 2 * 4 ^ 2 * C ^ 2) / δ ≤ 12339 * x ^ 5 := by
    rw [div_eq_mul_one_div]
    have := mul_le_mul hQ he (by positivity) (by positivity)
    have hx5 : (9 * x * (x + 2 * x + 1) + 12 * x * x + 3 * x ^ 2 + 768 * x ^ 2 * 4 ^ 2 * x ^ 2) * x
        ≤ 12339 * x ^ 5 := by linarith
    linarith
  have hMC : (M : ℚ) * C ≤ x * x := mul_le_mul hMx hCx hC0 hx0
  have hT : subdivisionThreshold M C h δ ≤ 12875 * x ^ 5 := by
    unfold subdivisionThreshold
    have t3 : 128 * (M : ℚ) * 4 * C ≤ 512 * x ^ 5 := by linarith
    linarith
  have hT0 : 0 ≤ subdivisionThreshold M C h δ := subdivisionThreshold_nonneg M hC0 hh0 hδ
  set t := subdivisionParam H δ with htdef
  have ht : t = 2 * subdivisionThreshold M C h δ + 2 := rfl
  have htpos : 0 < t := subdivisionParam_pos H hδ
  have htk : t ≤ 25752 * x ^ 5 := by rw [ht]; linarith
  have ht2 : t ^ 2 ≤ (25752 * x ^ 5) ^ 2 := pow_le_pow_left₀ htpos.le htk 2
  have hnb := normBound_subdivide_le n htpos H
  rw [← hMdef, ← hCdef, ← hhdef] at hnb
  have hA : (M : ℚ) * (2 * t ^ 2 + 2 * t) ≤ x * (2 * (25752 * x ^ 5) ^ 2 + 2 * (25752 * x ^ 5)) :=
    mul_le_mul hMx (by linarith) (by positivity) hx0
  have hB : 2 * t * C ≤ 2 * (25752 * x ^ 5) * x :=
    mul_le_mul (by linarith) hCx hC0 (by positivity)
  have q1 : x ≤ x ^ 11 := by simpa using pow_mono_of_one_le hx (by norm_num : 1 ≤ 11)
  have q6 : x ^ 6 ≤ x ^ 11 := pow_mono_of_one_le hx (by norm_num)
  refine ⟨?_, ?_⟩
  · have hlen : ((subdivide n t H).length : ℚ) ≤ 4 * x := by
      have := length_subdivide_le n t H
      have h' : ((subdivide n t H).length : ℚ) ≤ 4 * (H.length : ℚ) := by exact_mod_cast this
      linarith
    have := pow_nonneg hx0 11
    unfold subC
    linarith
  · have := pow_nonneg hx0 11
    unfold subC
    linarith

/-! ## The three-body reduction -/

/-- **Growth constant of the three-body reduction.** -/
def tbC : ℚ := 2 ^ 128

theorem normBound_bList_le {H : PauliHam} (j : Fin (cubicPart H).length) (i : Fin 3) :
    normBound (bList (cubicPart H)[j.1] i) ≤ tbBeta H := by
  have hc : |(cubicPart H)[j.1].1| ≤ normBound (cubicPart H) :=
    abs_le_normBound (List.getElem_mem j.2)
  have hn := normBound_nonneg (cubicPart H)
  revert i
  refine fin3_forall ?_ ?_ ?_
  · change normBound (scaleHam _ (projList _ 1)) ≤ _
    rw [normBound_scaleHam, normBound_projList _ (by norm_num), tbBeta,
      abs_of_nonneg (by have := abs_nonneg (cubicPart H)[j.1].1; positivity)]
    linarith
  · change normBound (projList _ 1) ≤ _
    rw [normBound_projList _ (by norm_num), tbBeta]
    linarith
  · change normBound (projList _ (-ratSign _)) ≤ _
    rw [normBound_projList _ (ratSign_neg_abs _), tbBeta]
    linarith

theorem normBound_bsqList_le {H : PauliHam} (j : Fin (cubicPart H).length) (i : Fin 3) :
    normBound (bsqList (cubicPart H)[j.1] i) ≤ tbBeta H ^ 2 := by
  have hc : |(cubicPart H)[j.1].1| ≤ normBound (cubicPart H) :=
    abs_le_normBound (List.getElem_mem j.2)
  have hn := normBound_nonneg (cubicPart H)
  have hβ : 1 ≤ tbBeta H := by unfold tbBeta; linarith
  have hβ2 : 1 ≤ tbBeta H ^ 2 := one_le_pow₀ hβ
  revert i
  refine fin3_forall ?_ ?_ ?_
  · change normBound (scaleHam _ (projList _ 1)) ≤ _
    rw [normBound_scaleHam, normBound_projList _ (by norm_num), mul_one,
      abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ 4 * |(cubicPart H)[j.1].1| / 3 := by
      have := abs_nonneg (cubicPart H)[j.1].1; positivity
    have h1 : 4 * |(cubicPart H)[j.1].1| / 3 ≤ tbBeta H := by unfold tbBeta; linarith
    exact pow_le_pow_left₀ h0 h1 2
  · change normBound (projList _ 1) ≤ _
    rw [normBound_projList _ (by norm_num)]
    exact hβ2
  · change normBound (projList _ (-ratSign _)) ≤ _
    rw [normBound_projList _ (ratSign_neg_abs _)]
    exact hβ2

theorem normBound_threeBodyOut_le (N : ℕ) {t : ℚ} (ht : 0 ≤ t) (H : PauliHam) :
    normBound (threeBodyOut N t H) ≤ (cubicPart H).length * (3 / 2 * t ^ 3) +
      normBound (yList H) + (cubicPart H).length * (3 * (t * tbBeta H ^ 2)) +
      (cubicPart H).length * (3 * (t ^ 2 * tbBeta H)) := by
  have hβ0 : 0 ≤ tbBeta H := by have := normBound_nonneg (cubicPart H); unfold tbBeta; linarith
  rw [threeBodyOut, normBound_append, normBound_append, normBound_append, normBound_flatMap,
    normBound_flatMap, normBound_flatMap, normBound_tensorHam]
  have hone : normBound oneList = 1 := by simp [oneList, normBound]
  have hP : ((List.finRange (cubicPart H).length).map fun j =>
      normBound (scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsList j)))).sum ≤
        (cubicPart H).length * (3 / 2 * t ^ 3) := by
    have := sum_map_const_le (List.finRange (cubicPart H).length)
      (f := fun j => normBound (scaleHam (t ^ 3 / 4) (tensorHam N oneList (pairsList j))))
      (a := 3 / 2 * t ^ 3) (fun j _ => by
        rw [normBound_scaleHam, normBound_tensorHam, hone,
          abs_of_nonneg (by positivity : (0 : ℚ) ≤ t ^ 3 / 4)]
        simp only [pairsList, normBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        norm_num
        linarith)
    simpa using this
  have hS : ((List.finRange (cubicPart H).length).map fun j =>
      normBound ((List.finRange 3).flatMap fun i =>
        scaleHam t (tensorHam N (bsqList (cubicPart H)[j.1] i) oneList))).sum ≤
        (cubicPart H).length * (3 * (t * tbBeta H ^ 2)) := by
    have := sum_map_const_le (List.finRange (cubicPart H).length)
      (f := fun j => normBound ((List.finRange 3).flatMap fun i =>
        scaleHam t (tensorHam N (bsqList (cubicPart H)[j.1] i) oneList)))
      (a := 3 * (t * tbBeta H ^ 2)) (fun j _ => by
        rw [normBound_flatMap]
        have := sum_map_const_le (List.finRange 3)
          (f := fun i => normBound
            (scaleHam t (tensorHam N (bsqList (cubicPart H)[j.1] i) oneList)))
          (a := t * tbBeta H ^ 2) (fun i _ => by
          rw [normBound_scaleHam, normBound_tensorHam, hone, mul_one, abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_left (normBound_bsqList_le j i) ht)
        simpa using this)
    simpa using this
  have hC : ((List.finRange (cubicPart H).length).map fun j =>
      normBound ((List.finRange 3).flatMap fun i =>
        scaleHam (-(t ^ 2)) (tensorHam N (bList (cubicPart H)[j.1] i) (xList (j, i))))).sum ≤
        (cubicPart H).length * (3 * (t ^ 2 * tbBeta H)) := by
    have hx1 : ∀ q : Fin (cubicPart H).length × Fin 3, normBound (xList q) = 1 := by
      intro q; simp [xList, normBound]
    have := sum_map_const_le (List.finRange (cubicPart H).length)
      (f := fun j => normBound ((List.finRange 3).flatMap fun i =>
        scaleHam (-(t ^ 2)) (tensorHam N (bList (cubicPart H)[j.1] i) (xList (j, i)))))
      (a := 3 * (t ^ 2 * tbBeta H)) (fun j _ => by
        rw [normBound_flatMap]
        have := sum_map_const_le (List.finRange 3)
          (f := fun i => normBound (scaleHam (-(t ^ 2))
            (tensorHam N (bList (cubicPart H)[j.1] i) (xList (j, i)))))
          (a := t ^ 2 * tbBeta H) (fun i _ => by
          rw [normBound_scaleHam, normBound_tensorHam, hx1, mul_one, abs_neg,
            abs_of_nonneg (sq_nonneg t)]
          exact mul_le_mul_of_nonneg_left (normBound_bList_le j i) (sq_nonneg t))
        simpa using this)
    simpa using this
  rw [hone, mul_one]
  linarith

/-- **Norm after the three-body reduction.** If $x \ge 1$ bounds the number of terms, the
coefficient norm and $1/\delta$ for $0 < \delta \le 1$, the output of the three-body reduction has
coefficient norm at most $2^{128} x^{52}$. -/
theorem threeBody_bound (N : ℕ) {H : PauliHam} {x δ : ℚ} (hx : 1 ≤ x)
    (hL : (H.length : ℚ) ≤ x) (hC : normBound H ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 1 / δ ≤ x) :
    normBound (threeBodyOut N (threeBodyParam H δ) H) ≤ tbC * x ^ 52 := by
  have hsplit := normBound_filter_add IsCubic H
  rw [← cubicPart, ← quadPart] at hsplit
  have hx0 : 0 ≤ x := by linarith
  set M := (cubicPart H).length with hMdef
  have hMx : (M : ℚ) ≤ x := le_trans (by exact_mod_cast length_cubicPart_le H) hL
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  set γ := normBound (yList H) with hγdef
  have hγ0 : 0 ≤ γ := normBound_nonneg _
  have hγx : γ ≤ 7 * x := by have := normBound_yList_le H; linarith
  set β := tbBeta H with hβdef
  have hq0 := normBound_nonneg (quadPart H)
  have hc0 := normBound_nonneg (cubicPart H)
  have hβ0 : 0 ≤ β := by rw [hβdef]; unfold tbBeta; linarith
  have hβx : β ≤ 3 * x := by rw [hβdef]; unfold tbBeta; linarith
  -- the norm constant
  have hβ2 : β ^ 2 ≤ (3 * x) ^ 2 := pow_le_pow_left₀ hβ0 hβx 2
  have hβ3 : β ^ 3 ≤ (3 * x) ^ 3 := pow_le_pow_left₀ hβ0 hβx 3
  have k1 : (M : ℚ) * β ≤ x * (3 * x) := mul_le_mul hMx hβx hβ0 hx0
  have k2 : (M : ℚ) * β ^ 2 ≤ x * (3 * x) ^ 2 := mul_le_mul hMx hβ2 (by positivity) hx0
  have k3 : (M : ℚ) * β ^ 3 ≤ x * (3 * x) ^ 3 := mul_le_mul hMx hβ3 (by positivity) hx0
  have r1 : x ≤ x ^ 4 := by simpa using pow_mono_of_one_le hx (by norm_num : 1 ≤ 4)
  have r2 : x ^ 2 ≤ x ^ 4 := pow_mono_of_one_le hx (by norm_num)
  have r3 : x ^ 3 ≤ x ^ 4 := pow_mono_of_one_le hx (by norm_num)
  have r0 : (1 : ℚ) ≤ x ^ 4 := one_le_pow₀ hx
  have hK : tbConst M γ β ≤ 206 * x ^ 4 := by
    unfold tbConst
    have e1 : 3 * (M : ℚ) * β = 3 * ((M : ℚ) * β) := by ring
    have e2 : 3 * (M : ℚ) * β ^ 2 = 3 * ((M : ℚ) * β ^ 2) := by ring
    have e3 : 6 * (M : ℚ) * β ^ 3 = 6 * ((M : ℚ) * β ^ 3) := by ring
    rw [e1, e2, e3]
    linarith
  have hK0 : 0 ≤ tbConst M γ β := by unfold tbConst; positivity
  have hK4 : tbConst M γ β ^ 4 ≤ (206 * x ^ 4) ^ 4 := pow_le_pow_left₀ hK0 hK 4
  set t := threeBodyParam H δ with htdef
  have ht : t = 2000 * tbConst M γ β ^ 4 / min δ 1 := rfl
  have hmin : min δ 1 = δ := min_eq_left hδ1
  have ht0 : 0 ≤ t := by rw [ht, hmin]; positivity
  have htk : t ≤ 2000 * 206 ^ 4 * x ^ 17 := by
    rw [ht, hmin, div_eq_mul_one_div]
    have := mul_le_mul (by linarith : 2000 * tbConst M γ β ^ 4 ≤ 2000 * (206 * x ^ 4) ^ 4) he
      (by positivity) (by positivity)
    have e : 2000 * (206 * x ^ 4) ^ 4 * x = 2000 * 206 ^ 4 * x ^ 17 := by ring
    linarith
  set kt : ℚ := 2000 * 206 ^ 4 with hkt
  have hkt0 : 0 ≤ kt := by positivity
  have ht2 : t ^ 2 ≤ (kt * x ^ 17) ^ 2 := pow_le_pow_left₀ ht0 htk 2
  have ht3 : t ^ 3 ≤ (kt * x ^ 17) ^ 3 := pow_le_pow_left₀ ht0 htk 3
  have hnb := normBound_threeBodyOut_le N ht0 H
  rw [← hMdef, ← hγdef, ← hβdef] at hnb
  have a1 : (M : ℚ) * (3 / 2 * t ^ 3) ≤ x * (3 / 2 * (kt * x ^ 17) ^ 3) :=
    mul_le_mul hMx (by linarith) (by positivity) hx0
  have a2 : (M : ℚ) * (3 * (t * β ^ 2)) ≤ x * (3 * ((kt * x ^ 17) * (3 * x) ^ 2)) :=
    mul_le_mul hMx (by linarith [mul_le_mul htk hβ2 (sq_nonneg β) (by positivity)])
      (by positivity) hx0
  have a3 : (M : ℚ) * (3 * (t ^ 2 * β)) ≤ x * (3 * ((kt * x ^ 17) ^ 2 * (3 * x))) :=
    mul_le_mul hMx (by linarith [mul_le_mul ht2 hβx hβ0 (by positivity)]) (by positivity) hx0
  have s1 : x ≤ x ^ 52 := by simpa using pow_mono_of_one_le hx (by norm_num : 1 ≤ 52)
  have s20 : x ^ 20 ≤ x ^ 52 := pow_mono_of_one_le hx (by norm_num)
  have s36 : x ^ 36 ≤ x ^ 52 := pow_mono_of_one_le hx (by norm_num)
  have hfin : x * (3 / 2 * (kt * x ^ 17) ^ 3) + 7 * x + x * (3 * ((kt * x ^ 17) * (3 * x) ^ 2)) +
      x * (3 * ((kt * x ^ 17) ^ 2 * (3 * x))) =
      3 / 2 * kt ^ 3 * x ^ 52 + 7 * x + 27 * kt * x ^ 20 + 9 * kt ^ 2 * x ^ 36 := by ring
  have hcoef : 3 / 2 * kt ^ 3 + 7 + 27 * kt + 9 * kt ^ 2 ≤ tbC := by
    rw [hkt]; unfold tbC; norm_num
  have g1 : 27 * kt * x ^ 20 ≤ 27 * kt * x ^ 52 :=
    mul_le_mul_of_nonneg_left s20 (by positivity)
  have g2 : 9 * kt ^ 2 * x ^ 36 ≤ 9 * kt ^ 2 * x ^ 52 :=
    mul_le_mul_of_nonneg_left s36 (by positivity)
  have g3 : (0 : ℚ) ≤ x ^ 52 := by positivity
  have hc52 := mul_le_mul_of_nonneg_right hcoef g3
  linarith

/-! ## The composed bounds -/

/-- **Norms along the stages.** If $x \ge 1$ bounds the number of terms and the coefficient norm
of $H$ and $1/\delta$ for $0 < \delta \le 1$, the first round leaves coefficient norm at most
$2^{32} x^{11}$ and the three-body reduction at most
$2^{128} (2^{32} (2^{32} x^{11})^{11})^{52}$. -/
theorem reduceStages_bound (n : ℕ) {H : PauliHam} {x δ : ℚ} (hx : 1 ≤ x)
    (hL : (H.length : ℚ) ≤ x) (hC : normBound H ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 1 / δ ≤ x) :
    normBound (reduceStage1 n δ H).2 ≤ subC * x ^ 11 ∧
      normBound (reduceStage3 n δ H).2 ≤ tbC * (subC * (subC * x ^ 11) ^ 11) ^ 52 := by
  have hsubC : (1 : ℚ) ≤ subC := by unfold subC; norm_num
  have b1 : ((reduceStage1 n δ H).2.length : ℚ) ≤ subC * x ^ 11 ∧
      normBound (reduceStage1 n δ H).2 ≤ subC * x ^ 11 :=
    subdivide_bound (n + 2) hx hL hC hδ hδ1 he
  have hx1 : x ≤ subC * x ^ 11 :=
    (by simpa using pow_mono_of_one_le hx (by norm_num : 1 ≤ 11) : x ≤ x ^ 11).trans
      (le_mul_of_one_le_left (pow_nonneg (by linarith only [hx]) 11) hsubC)
  have hx1' : 1 ≤ subC * x ^ 11 := hx.trans hx1
  have b2 : ((reduceStage2 n δ H).2.length : ℚ) ≤ subC * (subC * x ^ 11) ^ 11 ∧
      normBound (reduceStage2 n δ H).2 ≤ subC * (subC * x ^ 11) ^ 11 :=
    subdivide_bound (reduceStage1 n δ H).1 hx1' b1.1 b1.2 hδ hδ1 (he.trans hx1)
  have hx2 : subC * x ^ 11 ≤ subC * (subC * x ^ 11) ^ 11 :=
    (by simpa using pow_mono_of_one_le hx1' (by norm_num : 1 ≤ 11) :
        subC * x ^ 11 ≤ (subC * x ^ 11) ^ 11).trans
      (le_mul_of_one_le_left (pow_nonneg (by linarith only [hx1']) 11) hsubC)
  have b3 : normBound (reduceStage3 n δ H).2 ≤ tbC * (subC * (subC * x ^ 11) ^ 11) ^ 52 :=
    threeBody_bound (reduceStage2 n δ H).1 (hx1'.trans hx2) b2.1 b2.2 hδ hδ1
      ((he.trans hx1).trans hx2)
  exact ⟨b1.2, b3⟩

theorem abs_emitShift_le (L : PauliHam) : |emitShift L| ≤ normBound L := by
  induction L with
  | nil => simp [emitShift, normBound]
  | cons t L ih =>
    rw [emitShift_cons, normBound_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

theorem abs_subdivisionShift_le (H : PauliHam) : |subdivisionShift H| ≤ normBound H := by
  have hsplit := normBound_filter_add IsHeavy H
  rw [← heavyPart, ← lightPart] at hsplit
  have := normBound_nonneg (lightPart H)
  rw [subdivisionShift, abs_neg, abs_of_nonneg (normBound_nonneg _)]
  linarith only [hsplit, this]

/-- **Polynomial bounds on the scale and the shift.** For a Pauli Hamiltonian $H$ with $m$ terms
and coefficient norm $C$ and a rational $\varepsilon > 0$, let
$x = m + C + 4/\min(\varepsilon, 1) + 1$. The scale $\sigma$ and the shift $\tau$ of the
locality reduction satisfy
$\sigma \le 8 \cdot 2^{128} (2^{32} (2^{32} x^{11})^{11})^{52} + 1$ and
$|\tau| \le 2^{128} (2^{32} (2^{32} x^{11})^{11})^{52} + x + 2^{32} x^{11}$. -/
theorem reduce_scale_bound (n : ℕ) (H : PauliHam) {ε : ℚ} (hε : 0 < ε) {x : ℚ}
    (hx : x = (H.length : ℚ) + normBound H + 1 / reduceAcc ε + 1) :
    (reduce n ε H).2.2.1 ≤ 8 * (tbC * (subC * (subC * x ^ 11) ^ 11) ^ 52) + 1 ∧
      |(reduce n ε H).2.2.2| ≤ tbC * (subC * (subC * x ^ 11) ^ 11) ^ 52 + x +
        subC * x ^ 11 := by
  have hδ : 0 < reduceAcc ε := reduceAcc_pos hε
  have hδ1 : reduceAcc ε ≤ 1 := by
    unfold reduceAcc
    linarith only [min_le_right ε 1]
  have hnb0 := normBound_nonneg H
  have hlen0 : (0 : ℚ) ≤ H.length := Nat.cast_nonneg _
  have hinv : 0 < 1 / reduceAcc ε := by positivity
  obtain ⟨b1, b3⟩ := reduceStages_bound n (x := x) (by linarith only [hx, hnb0, hlen0, hinv])
    (by linarith only [hx, hnb0, hinv]) (by linarith only [hx, hlen0, hinv]) hδ hδ1
    (by linarith only [hx, hnb0, hlen0])
  have h1 := abs_emitShift_le (reduceStage3 n (reduceAcc ε) H).2
  have h2 := abs_subdivisionShift_le H
  have h3 := abs_subdivisionShift_le (reduceStage1 n (reduceAcc ε) H).2
  have h4 := abs_add_le (emitShift (reduceStage3 n (reduceAcc ε) H).2 + subdivisionShift H)
    (subdivisionShift (reduceStage1 n (reduceAcc ε) H).2)
  have h5 := abs_add_le (emitShift (reduceStage3 n (reduceAcc ε) H).2) (subdivisionShift H)
  have hCx : normBound H ≤ x := by linarith only [hx, hlen0, hinv]
  refine ⟨?_, ?_⟩
  · change 8 * normBound (reduceStage3 n (reduceAcc ε) H).2 + 1 ≤ _
    linarith only [b3]
  · change |emitShift (reduceStage3 n (reduceAcc ε) H).2 + subdivisionShift H +
      subdivisionShift (reduceStage1 n (reduceAcc ε) H).2| ≤ _
    linarith only [b1, b3, h1, h2, h3, h4, h5, hCx]

end Cslib.Complexity.Classes.QMA.LocalityReduction
