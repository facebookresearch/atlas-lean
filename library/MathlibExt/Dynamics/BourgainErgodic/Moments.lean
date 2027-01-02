/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Grid

/-! # Low-degree projections under matching cyclic moments

The degree counts active large-prime coordinates. Resampling at rate `1 - s` multiplies a
character of degree `j` by `s^j`. For the mixed moment of a degree `u` projection, the test
function has degree at most `(2k - 1)u`. On this range the cutoff is a fixed linear combination
of resampling operators. Moment matching through degree `2ku` bounds the pairing independently
of the number of coordinates or the sizes of the residue rings. -/

@[expose] public noncomputable section

open Filter Finset
open scoped BigOperators ComplexConjugate

namespace PolynomialAverages

variable {L : ℕ} [NeZero L]

def spectrum (E : Finset (ZMod L)) (g : Signal L) : Prop :=
  ∀ j ∉ E, ZMod.dft g j = 0

def project (E : Finset (ZMod L)) (ν : ZMod L → ℝ) (f : Signal L) : Signal L :=
  fun z => ∑ b ∈ E, ∑ y, ν y * f y * ZMod.stdAddChar (b * (z - y))

def Matches (E : Finset (ZMod L)) (ν : ZMod L → ℝ) : Prop :=
  (∀ y, 0 ≤ ν y) ∧ ∑ y, ν y = 1 ∧
    ∀ b ∈ E, b ≠ 0 → (∑ y, (ν y : ℂ) * ZMod.stdAddChar (b * y)) = 0

private theorem cutoff_coefficients (u d : ℕ) :
    ∃ s c : Fin (d + 1) → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ j ≤ d, ∑ i, c i * s i ^ j = if j ≤ u then 1 else 0 := by
  let s : Fin (d + 1) → ℝ := fun i => (i.val : ℝ) / (d + 1 : ℝ)
  have hpos : 0 < (d + 1 : ℝ) := by positivity
  have hs : Function.Injective s := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ hpos.ne').mp hij
  have hi : IsUnit (Matrix.vandermonde s) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hs))
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hi
    (fun j => if j.val ≤ u then (1 : ℝ) else 0)
  refine ⟨s, c, fun i => ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩, fun j hj => ?_⟩
  · exact (div_le_one hpos).mpr (by exact_mod_cast i.isLt.le)
  · simpa only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using
      congrFun hc (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (d + 1))

private theorem noise {e A t : ℕ}
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : ZMod L → ℝ, (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1 ∧ ∀ b : ZMod L,
      (∑ y, (w y : ℂ) * ZMod.stdAddChar (b * y)) = (s : ℂ) ^ degree e A t b := by
  let B (p : ℕ) := period A A t / powers A t p
  unfold degree
  generalize primes (t ^ A) \ primes (t ^ e) = J
  induction J using Finset.induction_on with
  | empty => exact ⟨fun y => if y = 0 then 1 else 0, by intro; simp; split <;> norm_num,
      by simp, by intro b; simp [apply_ite Complex.ofReal, ite_mul]⟩
  | @insert p J hp ih =>
    obtain ⟨w, hw, hw₁, hwF⟩ := ih
    let v (x : ZMod L) := (∑ y : ZMod L, w (x - B p • y)) / L
    have hv (b : ZMod L) :
        (∑ x, (v x : ℂ) * ZMod.stdAddChar (b * x)) =
          (if B p • b = 0 then 1 else 0) * (∑ x, (w x : ℂ) * ZMod.stdAddChar (b * x)) := by
      simp only [v, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
        div_mul_eq_mul_div, sum_mul, ← sum_div]
      rw [sum_comm]
      have hshift (y : ZMod L) :
          ∑ x, (w (x - B p • y) : ℂ) * ZMod.stdAddChar (b * x) =
            ZMod.stdAddChar ((B p • b) * y) * ∑ x, (w x : ℂ) * ZMod.stdAddChar (b * x) := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight (B p • y)) _ _ fun x => ?_
        simp only [Equiv.subRight_apply]
        rw [mul_left_comm, ← AddChar.map_add_eq_mul, smul_mul_assoc, mul_sub, mul_smul_comm,
          add_sub_cancel]
      simp_rw [hshift]
      rw [← sum_mul, char_sum]
      split <;> simp [NeZero.ne L]
    have hv₁ : ∑ x, v x = 1 := by
      apply Complex.ofReal_injective
      simpa [← Complex.ofReal_sum, hw₁] using hv 0
    refine ⟨fun x => s * w x + (1 - s) * v x, fun x => add_nonneg
      (mul_nonneg hs.1 (hw x)) (mul_nonneg (sub_nonneg.mpr hs.2)
        (div_nonneg (sum_nonneg fun _ _ => hw _) (Nat.cast_nonneg _))), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw₁, hv₁]; ring
    · intro b
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hv b, hwF b, filter_insert]
      by_cases hb : B p • b = 0
      · simp only [ite_eq_left hb, one_mul]
        simp only [B] at hb
        simp [hb]
        ring
      · simp only [ite_eq_right hb, zero_mul, mul_zero, add_zero]
        simp only [B] at hb
        simp only [ite_eq_left hb, card_insert_of_notMem (notMem_mono (filter_subset _ _) hp),
          pow_succ']

variable {e A t u v : ℕ} {b : ZMod L}

theorem grid_mem {b : ZMod L} :
    b ∈ grid e A t u L ↔ period A A t • b = 0 ∧ degree e A t b ≤ u := by
  simp [grid]

theorem grid_neg : -b ∈ grid e A t u L ↔ b ∈ grid e A t u L := by
  simp [grid, degree]

theorem grid_add {c : ZMod L} (hb : b ∈ grid e A t u L) (hc : c ∈ grid e A t v L) :
    b + c ∈ grid e A t (u + v) L := by
  obtain ⟨hb, hb'⟩ := grid_mem.mp hb
  obtain ⟨hc, hc'⟩ := grid_mem.mp hc
  refine grid_mem.mpr ⟨by rw [smul_add, hb, hc, zero_add], ?_⟩
  unfold degree at *
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add hb' hc'))
  intro p hp
  simp only [mem_filter, smul_add, mem_union] at hp ⊢
  by_cases h : (period A A t / powers A t p) • b = 0
  · exact Or.inr ⟨hp.1, fun h' => hp.2 (by rw [h, h', zero_add])⟩
  · exact Or.inl ⟨hp.1, h⟩

private inductive Low (e A t u : ℕ) : Signal L → Prop
  | atom {b : ZMod L} (hb : b ∈ grid e A t u L) (a : ℂ) :
      Low e A t u (fun x => a * ZMod.stdAddChar (b * x))
  | add {g h : Signal L} (hg : Low e A t u g) (hh : Low e A t u h) : Low e A t u (g + h)

variable {g h : Signal L}

private theorem Low.const (a : ℂ) : Low e A t u (fun _ : ZMod L => a) := by
  simpa using Low.atom (show (0 : ZMod L) ∈ grid e A t u L by simp [grid, degree]) a

private theorem Low.sum {ι : Type*} (s : Finset ι) (F : ι → Signal L)
    (hF : ∀ i ∈ s, Low e A t u (F i)) : Low e A t u (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (e := e) (A := A) (t := t) (u := u) (L := L) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact Low.add (hF i (mem_insert_self _ _)) (ih fun j hj => hF j (mem_insert_of_mem hj))

private theorem Low.mul (hg : Low e A t u g) (hh : Low e A t v h) : Low e A t (u + v) (g * h) := by
  induction hg with
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | @atom b hb a =>
    induction hh with
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | @atom c hc d =>
      convert Low.atom (grid_add hb hc) (a * d) using 1
      ext x
      simp only [Pi.mul_apply, add_mul, AddChar.map_add_eq_mul]
      ring

private theorem Low.conj (hg : Low e A t u g) : Low e A t u (fun x => star (g x)) := by
  induction hg with
  | @atom b hb a =>
    convert Low.atom (grid_neg.mpr hb) (star a) using 1
    ext x
    rw [neg_mul, AddChar.map_neg_eq_conj, star_mul, mul_comm]
    rfl
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, star_add]; exact h₁.add h₂

private theorem Low.pow (hg : Low e A t u g) (n : ℕ) : Low e A t (n * u) (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Low.const 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem low_project (ν : ZMod L → ℝ) (f : Signal L) :
    Low e A t u (project (grid e A t u L) ν f) := by
  unfold project
  apply Low.sum
  intro j hj
  apply Low.sum
  intro y _
  simp only [sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
  simp_rw [← mul_assoc, mul_right_comm _ (ZMod.stdAddChar (j * _)) (ZMod.stdAddChar (j * -y))]
  exact Low.atom hj _

private theorem low_integral {ν : ZMod L → ℝ} (hν : Matches (grid e A t u L) ν)
    (hg : Low e A t u g) (z : ZMod L) :
    (∑ y, (ν y : ℂ) * g (y + z)) = (∑ x, g x) / L := by
  induction hg with
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, mul_add, sum_add_distrib, h₁, h₂, add_div]
  | @atom j hj a =>
    by_cases hz : j = 0
    · subst j
      simp [← sum_mul, ← Complex.ofReal_sum, hν.2.1, ZMod.card, NeZero.ne L]
    have he (y : ZMod L) : (ν y : ℂ) * (a * ZMod.stdAddChar (j * (y + z))) =
        a * ZMod.stdAddChar (j * z) * ((ν y : ℂ) * ZMod.stdAddChar (j * y)) := by
      rw [mul_add, AddChar.map_add_eq_mul]
      ring
    simp_rw [he]
    rw [← mul_sum, ← mul_sum, hν.2.2 j hj hz, char_sum, ite_eq_right hz]
    simp

private theorem project_pair (ν : ZMod L → ℝ) (f : Signal L) (j : ZMod L) :
    (∑ x, project (grid e A t u L) ν f x * ZMod.stdAddChar (j * x)) / L =
      if j ∈ grid e A t u L then ∑ y, (ν y : ℂ) * f y * ZMod.stdAddChar (j * y) else 0 := by
  simp only [project, sum_mul]
  rw [sum_comm]
  have hinner (b y : ZMod L) :
      (∑ x, (ν y : ℂ) * f y * ZMod.stdAddChar (b * (x - y)) * ZMod.stdAddChar (j * x)) =
      if b = -j then (ν y : ℂ) * f y * ZMod.stdAddChar (j * y) * L else 0 := by
    have hsplit (x : ZMod L) :
        (ν y : ℂ) * f y * ZMod.stdAddChar (b * (x - y)) * ZMod.stdAddChar (j * x) =
        (ν y : ℂ) * f y * ZMod.stdAddChar (-(b * y)) * ZMod.stdAddChar ((b + j) * x) := by
      rw [mul_assoc ((ν y : ℂ) * f y), ← AddChar.map_add_eq_mul,
        mul_assoc ((ν y : ℂ) * f y), ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [hsplit]
    rw [← mul_sum, char_sum]
    by_cases hb : b = -j
    · simp [hb]
    · simp [add_eq_zero_iff_eq_neg, hb]
  conv_lhs =>
    arg 1; arg 2; ext b; rw [sum_comm]; simp only [hinner]
  simp only [← ite_sum_zero, sum_ite_eq', grid_neg, ← sum_mul]
  split <;> simp [NeZero.ne L]

private theorem interpolate_pair {d : ℕ} (ν : ZMod L → ℝ) (f : Signal L)
    (hg : Low e A t d g) {s c : Fin (d + 1) → ℝ}
    (hc : ∀ j ≤ d, ∑ i, c i * s i ^ j = if j ≤ u then 1 else 0)
    (w : Fin (d + 1) → ZMod L → ℝ) (hw : ∀ i, ∀ b : ZMod L,
      ∑ z, (w i z : ℂ) * ZMod.stdAddChar (b * z) = (s i : ℂ) ^ degree e A t b) :
    (∑ x, project (grid e A t u L) ν f x * g x) / L =
      ∑ i, (c i : ℂ) * ∑ z, (w i z : ℂ) * ∑ y, (ν y : ℂ) * f y * g (y + z) := by
  induction hg with
  | add _ _ h₁ h₂ => simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div, h₁, h₂]
  | @atom j hj a =>
    obtain ⟨hD, hj⟩ := grid_mem.mp hj
    have hh : ∑ i, (c i : ℂ) * (s i : ℂ) ^ degree e A t j =
        if degree e A t j ≤ u then 1 else 0 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
        apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one] using
        congrArg Complex.ofReal (hc _ hj)
    have hs (i : Fin (d + 1)) :
        (∑ z, (w i z : ℂ) * ∑ y, (ν y : ℂ) * f y * (a * ZMod.stdAddChar (j * (y + z)))) =
        (s i : ℂ) ^ degree e A t j * (a * ∑ y, (ν y : ℂ) * f y * ZMod.stdAddChar (j * y)) := by
      rw [← hw, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      simp only [mul_sum, mul_add, AddChar.map_add_eq_mul]
      refine sum_congr rfl fun y _ => ?_
      ring
    simp_rw [hs, ← mul_assoc (c _ : ℂ)]
    rw [← sum_mul, hh]
    simp_rw [mul_left_comm (project _ _ _ _) a, ← mul_sum, mul_div_assoc,
      project_pair, grid_mem, hD, true_and]
    split <;> simp

private theorem absorb {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) (m : ℕ) :
    x * y ^ m ≤ ε * y ^ (m + 1) + (ε⁻¹) ^ m * x ^ (m + 1) := by
  by_cases h : x ≤ ε * y
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · have h' : y ≤ ε⁻¹ * x := (le_inv_mul_iff₀ hε).mpr (le_of_not_ge h)
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h' m) hx).trans_eq ?_
    rw [mul_pow, pow_succ']; ring

private theorem pairing_bound {m : ℕ} {ν : ZMod L → ℝ} (hν : ∀ y, 0 ≤ ν y)
    {f g H : Signal L} (hg : ∀ y, ‖g y‖ = ‖H y‖ ^ m) {M : ℝ}
    (hh : ∀ z, ∑ y, ν y * ‖H (y + z)‖ ^ (m + 1) = M) {ε : ℝ} (hε : 0 < ε)
    {w : ZMod L → ℝ} (hw : ∀ y, 0 ≤ w y) (hw₁ : ∑ y, w y = 1) :
    ‖∑ z, (w z : ℂ) * ∑ y, (ν y : ℂ) * f y * g (y + z)‖ ≤
      ε * M + (ε⁻¹) ^ m * ∑ y, ν y * ‖f y‖ ^ (m + 1) := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ z, w z * (ε * M + (ε⁻¹) ^ m * ∑ y, ν y * ‖f y‖ ^ (m + 1)))
  · refine sum_le_sum fun z _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z)]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    rw [← hh z, mul_sum, mul_sum, ← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν y), hg, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (absorb (norm_nonneg _) (norm_nonneg _) hε m) (hν y))
    exact le_of_eq (by ring)
  · rw [← sum_mul, hw₁, one_mul]

theorem projection_moment {k : ℕ} (hk : 2 ≤ k) (u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e A t l : ℕ) [NeZero l],
      ∀ ν : ZMod l → ℝ, Matches (grid e A t (2 * k * u) l) ν → ∀ f : Signal l,
        (𝔼 z, ‖project (grid e A t u l) ν f z‖ ^ (2 * k)) ≤
          C * ∑ y, ν y * ‖f y‖ ^ (2 * k) := by
  let m := 2 * k - 1
  have hm : m + 1 = 2 * k := by unfold m; omega
  obtain ⟨s, c, hs, hc⟩ := cutoff_coefficients u (m * u)
  let D := ∑ i, |c i|
  have hD : 0 ≤ D := sum_nonneg fun i _ => abs_nonneg _
  let ε := (2 * (D + 1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨2 * (D + 1) * (ε⁻¹) ^ m, by positivity, ?_⟩
  intro e A t l hl ν hν f
  let H := project (grid e A t u l) ν f
  let g : Signal l := (fun x => star (H x)) * (H * (fun x => star (H x))) ^ (k - 1)
  have hh : Low e A t u H := low_project ν f
  have hg : Low e A t (m * u) g := by
    have hmu : m * u = u + (k - 1) * (u + u) := by
      rw [show m = 1 + (k - 1) * 2 by unfold m; omega]; ring
    rw [hmu]
    exact hh.conj.mul ((hh.mul hh.conj).pow _)
  have hg₁ (x : ZMod l) : ‖g x‖ = ‖H x‖ ^ m := by
    simp only [g, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_star, norm_pow, ← sq,
      ← pow_mul, ← pow_succ']
    rw [show 2 * (k - 1) + 1 = m by unfold m; omega]
  have hg₂ (x : ZMod l) : H x * g x = ((‖H x‖ ^ (2 * k) : ℝ) : ℂ) := by
    have hh' : H x * star (H x) = ((‖H x‖ ^ 2 : ℝ) : ℂ) := by
      exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
    simp only [g, Pi.mul_apply, Pi.pow_apply, ← mul_assoc, ← pow_succ', hh',
      Nat.sub_add_cancel (by omega : 1 ≤ k), Complex.ofReal_pow, pow_mul]
  let M := 𝔼 x, ‖H x‖ ^ (2 * k)
  have hM : 0 ≤ M := by unfold M; rw [expect_eq_sum_div_card]; positivity
  have hdeg : Low e A t (2 * k * u) (H * g) := by
    rw [← hm, Nat.succ_mul, add_comm]
    exact hh.mul hg
  have hshift (z : ZMod l) : ∑ y, ν y * ‖H (y + z)‖ ^ (m + 1) = M := by
    apply Complex.ofReal_injective
    have hi := low_integral hν hdeg z
    simp only [Pi.mul_apply, hg₂] at hi
    simpa only [M, hm, expect_eq_sum_div_card, card_univ, ZMod.card, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] using hi
  choose w hw hw₁ hwF using fun i => noise (e := e) (A := A) (t := t) (L := l) (hs i)
  let R := ∑ y, ν y * ‖f y‖ ^ (2 * k)
  have hR : 0 ≤ R := sum_nonneg fun y _ => mul_nonneg (hν.1 y) (by positivity)
  have hval : (M : ℂ) =
      ∑ i, (c i : ℂ) * ∑ z, (w i z : ℂ) * ∑ y, (ν y : ℂ) * f y * g (y + z) := by
    rw [← interpolate_pair ν f hg hc w hwF]
    change _ = (∑ x, H x * g x) / _
    simp only [hg₂, M, expect_eq_sum_div_card, card_univ, ZMod.card, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast]
  have hbound : M ≤ D * (ε * M + (ε⁻¹) ^ m * R) := by
    conv_lhs => rw [← Real.norm_of_nonneg hM, ← Complex.norm_real, hval]
    refine (norm_sum_le _ _).trans ?_
    rw [show D = ∑ i, |c i| from rfl, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [hm, R] using pairing_bound (f := f) hν.1 hg₁ hshift hε (hw i) (hw₁ i)
  have h' : D * (ε * M + (ε⁻¹) ^ m * R) ≤ (D + 1) * (ε * M + (ε⁻¹) ^ m * R) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcancel : (D + 1) * ε = 1 / 2 := by unfold ε; field_simp
  change M ≤ _ * R
  linarith only [hbound, h', congrArg (fun x : ℝ => x * M) hcancel]

end PolynomialAverages
