/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Valuation.CompleteExtension
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# Embeddings of valued fields in ultrapowers

Let `C` be an algebraically closed field and `V` a valuation subring of an extension `L` of `C`
that does not contain `C`. Then `L` embeds over `C` in an ultrapower of `C` that induces its
valuation.
-/

public section

open Filter Polynomial IntermediateField

universe u v

namespace ValuationSubring

section Ultrapower

variable {C I : Type*} [Field C] {F : Ultrafilter I} {U : ValuationSubring C}

private theorem valuation_ultrapower_le {f g : I → C} :
    (ultrapower F U).valuation f ≤ (ultrapower F U).valuation g ↔
      ∀ᶠ i in F, U.valuation (f i) ≤ U.valuation (g i) := by
  simp only [valuation_le_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    induction a using Germ.inductionOn with | _ a
    filter_upwards [coe_mem_ultrapower.1 ha, Germ.coe_eq.1 h] with i hi h using ⟨⟨a i, hi⟩, h⟩
  · intro h
    choose! a ha using fun i (hi : ∃ a : U, (a : C) * g i = f i) ↦ hi
    exact ⟨⟨((fun i ↦ (a i : C) : I → C) : (F : Filter I).Germ C),
      coe_mem_ultrapower.2 (.of_forall fun i ↦ (a i).2)⟩, Germ.coe_eq.2 (h.mono ha)⟩

private theorem coe_mem_nonunits_ultrapower {f : I → C} :
    (f : (F : Filter I).Germ C) ∈ (ultrapower F U).nonunits ↔ ∀ᶠ i in F, f i ∈ U.nonunits := by
  rw [mem_nonunits_iff, ← not_le, ← map_one (ultrapower F U).valuation]
  refine (valuation_ultrapower_le (f := 1)).not.trans ?_
  simp [mem_nonunits_iff]

end Ultrapower

section Cut

variable {C Γ : Type*} [Field C] [IsAlgClosed C] [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation C Γ)

/-- The values of a nontrivial valuation of an algebraically closed field are densely ordered. -/
private theorem exists_valuation_between {x a b : C} (hx : 1 < w x) (h : w a < w b) :
    ∃ e, w a < w e ∧ w e < w b := by
  obtain rfl | ha := eq_or_ne a 0
  · rw [map_zero] at h ⊢
    have hx' : 0 < w x := zero_lt_one.trans hx
    refine ⟨b / x, ?_, ?_⟩
    · rw [map_div₀]
      exact div_pos h hx'
    · rw [map_div₀, div_lt_iff₀ hx']
      exact lt_mul_of_one_lt_right h hx
  · obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (a * b) zero_lt_two
    have he' : w e ^ 2 = w a * w b := by rw [← map_pow, he, map_mul]
    have ha' : 0 < w a := w.pos_iff.2 ha
    refine ⟨e, lt_of_pow_lt_pow_left₀ 2 zero_le ?_, lt_of_pow_lt_pow_left₀ 2 zero_le ?_⟩
    · rw [he', sq]
      exact mul_lt_mul_of_pos_left h ha'
    · rw [he', sq]
      exact mul_lt_mul_of_pos_right h (ha'.trans h)

/-- Any element of a larger value group compares with finitely many values as some value does. -/
private theorem exists_valuation_cut {x : C} (hx : 1 < w x) (γ : Γ) (S : Finset C) :
    ∃ e, ∀ b ∈ S, (γ ≤ w b ↔ w e ≤ w b) ∧ (w b ≤ γ ↔ w b ≤ w e) := by
  classical
  by_cases h : ∃ e, w e = γ
  · obtain ⟨e, rfl⟩ := h
    exact ⟨e, fun _ _ ↦ ⟨.rfl, .rfl⟩⟩
  push Not at h
  have h0 : 0 < γ := zero_lt_iff.2 (map_zero w ▸ (h 0).symm)
  obtain ⟨a, ha, ha'⟩ := (insert 0 (S.filter (w · < γ))).exists_max_image w ⟨0, by simp⟩
  have haγ : w a < γ := by
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rwa [map_zero]
    · exact (Finset.mem_filter.1 ha).2
  suffices ∃ e, w a < w e ∧ ∀ b ∈ S, γ < w b → w e < w b by
    obtain ⟨e, he, he'⟩ := this
    refine ⟨e, fun b hb ↦ ?_⟩
    obtain hlt | hlt := (h b).lt_or_gt
    · have := (ha' b (by simp [hb, hlt])).trans_lt he
      exact ⟨iff_of_false hlt.not_ge this.not_ge, iff_of_true hlt.le this.le⟩
    · have := he' b hb hlt
      exact ⟨iff_of_true hlt.le this.le, iff_of_false hlt.not_ge this.not_ge⟩
  obtain hS | hS := (S.filter (γ < w ·)).eq_empty_or_nonempty
  · refine ⟨if a = 0 then 1 else a * x, ?_, fun b hb hlt ↦ ?_⟩
    · split_ifs with ha0
      · simp [ha0]
      · rw [map_mul]
        exact lt_mul_of_one_lt_right (w.pos_iff.2 ha0) hx
    · exact absurd hlt (Finset.filter_eq_empty_iff.1 hS hb)
  · obtain ⟨b, hb, hb'⟩ := (S.filter (γ < w ·)).exists_min_image w hS
    obtain ⟨e, he, he'⟩ := exists_valuation_between w hx (haγ.trans (Finset.mem_filter.1 hb).2)
    exact ⟨e, he, fun c hc hlt ↦ he'.trans_le (hb' c (Finset.mem_filter.2 ⟨hc, hlt⟩))⟩

/-- For a finite set `S`, some `c` satisfies `w (c + d) = max (w e) (w d)` for all `d` in `S`. -/
private theorem exists_valuation_add_eq_max (e : C) (S : Finset C) :
    ∃ c, ∀ d ∈ S, w (c + d) = max (w e) (w d) := by
  classical
  obtain rfl | he := eq_or_ne e 0
  · exact ⟨0, fun d _ ↦ by simp⟩
  have he' : 0 < w e := w.pos_iff.2 he
  let D := insert 0 (S.filter (w · ≤ w e))
  have hD : ∀ d ∈ D, w (d / e) ≤ 1 := by
    intro d hd
    rw [map_div₀, div_le_one₀ he']
    obtain rfl | hd := Finset.mem_insert.1 hd
    · simp
    · exact (Finset.mem_filter.1 hd).2
  let P : C[X] := ∏ d ∈ D, (X + Polynomial.C (d / e))
  have hP : P.degree = D.card := by
    simp [P, degree_prod]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (P + 1) (by
    rw [degree_add_eq_left_of_degree_lt, hP]
    · simp [D]
    · rw [hP, degree_one]
      simp [D])
  have hu : ∏ d ∈ D, w (u + d / e) = 1 := by
    have : P.eval u = -1 := by
      simpa [IsRoot, eval_add, add_eq_zero_iff_eq_neg] using hu
    simpa [P, eval_prod, map_prod] using congrArg w this
  have hu1 : w u ≤ 1 := by
    by_contra! h
    rw [Finset.prod_congr rfl fun d hd ↦ w.map_add_eq_of_lt_left ((hD d hd).trans_lt h),
      Finset.prod_const] at hu
    exact (one_lt_pow₀ h (Finset.card_ne_zero_of_mem (Finset.mem_insert_self 0 _))).ne' hu
  have hu2 := (Finset.prod_eq_one_iff_of_le_one fun d hd ↦
    (w.map_add u (d / e)).trans (max_le hu1 (hD d hd))).1 hu
  refine ⟨e * u, fun d hd ↦ ?_⟩
  obtain hde | hde := le_or_gt (w d) (w e)
  · rw [max_eq_left hde, show e * u + d = e * (u + d / e) by field_simp, map_mul,
      hu2 d (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hd, hde⟩)), mul_one]
  · rw [max_eq_right hde.le, w.map_add_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_right' hu1).trans_lt hde

variable {L : Type*} [Field L] (v : Valuation L Γ) (i : C →+* L)

omit [IsAlgClosed C] in
private theorem valuation_sub_eq_max {t : L} {a b : C} (h : v (i (a - b)) ≤ v (t - i b)) :
    v (t - i b) = max (v (t - i a)) (v (i (a - b))) := by
  rw [map_sub i] at h ⊢
  refine le_antisymm ?_ (max_le ?_ h)
  · simpa using v.map_add (t - i a) (i a - i b)
  · simpa [max_eq_left h] using v.map_sub (t - i b) (i a - i b)

omit [IsAlgClosed C] in
/-- An element of `S` closest to `t` is at least as close to every element of `S` as `t` is. -/
private theorem exists_closest (t : L) {S : Finset C} (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, v (i (a - b)) ≤ v (t - i b) := by
  obtain ⟨a, ha, ha'⟩ := S.exists_min_image (fun a ↦ v (t - i a)) hS
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  simpa [max_eq_left (ha' b hb)] using v.map_sub (t - i b) (t - i a)

/-- The position of an element of `L` relative to finitely many discs of `C` is also the position of
an element of `C`. -/
private theorem exists_approx {x : C} (hx : 1 < v (i x)) (t : L) (S : Finset C) :
    ∃ c, ∀ a ∈ S, ∀ b ∈ S, (v (t - i a) ≤ v (i b) ↔ v (i (c - a)) ≤ v (i b)) ∧
      (v (i b) ≤ v (t - i a) ↔ v (i b) ≤ v (i (c - a))) := by
  classical
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨a₀, -, ha₀⟩ := exists_closest v i t hS
  obtain ⟨e, he⟩ := exists_valuation_cut (v.comap i) hx (v (t - i a₀)) S
  obtain ⟨c, hc⟩ := exists_valuation_add_eq_max (v.comap i) e (S.image (a₀ - ·))
  refine ⟨a₀ + c, fun a ha b hb ↦ ?_⟩
  have h1 := hc _ (Finset.mem_image_of_mem _ ha)
  have h2 := he b hb
  simp only [Valuation.comap_apply] at h1 h2
  rw [show a₀ + c - a = c + (a₀ - a) by ring, h1, valuation_sub_eq_max v i (ha₀ a ha)]
  simp only [max_le_iff, le_max_iff, h2, and_self]

end Cut

section Polynomial

variable {C Γ Γ' : Type*} [Field C] [IsAlgClosed C] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {w : Valuation C Γ} {w' : Valuation C Γ'} {x : Γ} {x' : Γ'}

private theorem le_mul_pow_iff (h : ∀ a b, w a ≤ w b ↔ w' a ≤ w' b)
    (hx : ∀ b, w b ≤ x ↔ w' b ≤ x') (k l : C) (d : ℕ) :
    w k ≤ w l * x ^ d ↔ w' k ≤ w' l * x' ^ d := by
  obtain rfl | hd := eq_or_ne d 0
  · simpa using h k l
  obtain rfl | hl := eq_or_ne l 0
  · simp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (k / l) (Nat.pos_of_ne_zero hd)
  obtain rfl : k = l * b ^ d := by rw [hb, mul_div_cancel₀ _ hl]
  rw [map_mul, map_mul, map_pow, map_pow, mul_le_mul_iff_right₀ (w.pos_iff.2 hl),
    mul_le_mul_iff_right₀ (w'.pos_iff.2 hl), pow_le_pow_iff_left₀ zero_le zero_le hd,
    pow_le_pow_iff_left₀ zero_le zero_le hd, hx]

private theorem mul_pow_le_iff (h : ∀ a b, w a ≤ w b ↔ w' a ≤ w' b)
    (hx : ∀ b, x ≤ w b ↔ x' ≤ w' b) (k l : C) (d : ℕ) :
    w k * x ^ d ≤ w l ↔ w' k * x' ^ d ≤ w' l := by
  obtain rfl | hd := eq_or_ne d 0
  · simpa using h k l
  obtain rfl | hk := eq_or_ne k 0
  · simp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (l / k) (Nat.pos_of_ne_zero hd)
  obtain rfl : l = k * b ^ d := by rw [hb, mul_div_cancel₀ _ hk]
  rw [map_mul, map_mul, map_pow, map_pow, mul_le_mul_iff_right₀ (w.pos_iff.2 hk),
    mul_le_mul_iff_right₀ (w'.pos_iff.2 hk), pow_le_pow_iff_left₀ zero_le zero_le hd,
    pow_le_pow_iff_left₀ zero_le zero_le hd, hx]

private theorem mul_pow_le_mul_pow_iff (h : ∀ a b, w a ≤ w b ↔ w' a ≤ w' b)
    (hx : ∀ b, x ≤ w b ↔ x' ≤ w' b) (hx' : ∀ b, w b ≤ x ↔ w' b ≤ x') (k l : C) (n m : ℕ) :
    w k * x ^ n ≤ w l * x ^ m ↔ w' k * x' ^ n ≤ w' l * x' ^ m := by
  have h0 : x = 0 ↔ x' = 0 := by simpa using hx 0
  obtain rfl | hx0 := eq_or_ne x 0
  · obtain rfl := h0.1 rfl
    simpa using h (k * 0 ^ n) (l * 0 ^ m)
  have hx0' := h0.not.1 hx0
  obtain hnm | hnm := le_total n m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hx0) n),
      mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hx0') n)]
    exact le_mul_pow_iff h hx' k l d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hx0) m),
      mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hx0') m)]
    exact mul_pow_le_iff h hx k l d

variable {L L' : Type*} [Field L] [Field L'] {v : Valuation L Γ} {v' : Valuation L' Γ'}
  {i : C →+* L} {i' : C →+* L'} {t : L} {t' : L'}

private theorem exists_valuation_eval_eq
    (h : ∀ a b, v (t - i a) ≤ v (i b) ↔ v' (t' - i' a) ≤ v' (i' b))
    (h' : ∀ a b, v (i b) ≤ v (t - i a) ↔ v' (i' b) ≤ v' (t' - i' a)) {S : Finset C} {a : C}
    (ha : ∀ b ∈ S, v (i (a - b)) ≤ v (t - i b)) (p : C[X]) (hp : ∀ b ∈ p.roots, b ∈ S) :
    ∃ (k : C) (n : ℕ), v (p.eval₂ i t) = v (i k) * v (t - i a) ^ n ∧
      v' (p.eval₂ i' t') = v' (i' k) * v' (t' - i' a) ^ n := by
  let P (q : C[X]) : Prop := ∃ (k : C) (n : ℕ), v (q.eval₂ i t) = v (i k) * v (t - i a) ^ n ∧
      v' (q.eval₂ i' t') = v' (i' k) * v' (t' - i' a) ^ n
  have hC (c : C) : P (.C c) := ⟨c, 0, by simp⟩
  have hmul (q r : C[X]) : P q → P r → P (q * r) := by
    rintro ⟨k, n, h1, h2⟩ ⟨l, m, h3, h4⟩
    exact ⟨k * l, n + m, by simp only [eval₂_mul, map_mul, h1, h3, pow_add]; ac_rfl,
      by simp only [eval₂_mul, map_mul, h2, h4, pow_add]; ac_rfl⟩
  change P p
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  refine hmul _ _ (hC _) (Multiset.prod_induction P _ hmul (hC 1) fun q hq ↦ ?_)
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hq
  have hb := ha b (hp b hb)
  have hb' := (h' _ _).1 hb
  simp only [P, eval₂_sub, eval₂_X, eval₂_C, valuation_sub_eq_max v i hb,
    valuation_sub_eq_max v' i' hb']
  obtain hle | hle := le_total (v (t - i a)) (v (i (a - b)))
  · exact ⟨a - b, 0, by simpa using hle, by simpa using (h _ _).1 hle⟩
  · exact ⟨1, 1, by simpa using hle, by simpa using (h' _ _).1 hle⟩

/-- The comparison of the values of two polynomials at `t` is determined by the position of `t`
relative to the discs of `C`. -/
private theorem valuation_eval_le_iff (h₀ : ∀ a b, v (i a) ≤ v (i b) ↔ v' (i' a) ≤ v' (i' b))
    (h : ∀ a b, v (t - i a) ≤ v (i b) ↔ v' (t' - i' a) ≤ v' (i' b))
    (h' : ∀ a b, v (i b) ≤ v (t - i a) ↔ v' (i' b) ≤ v' (t' - i' a)) (p q : C[X]) :
    v (p.eval₂ i t) ≤ v (q.eval₂ i t) ↔ v' (p.eval₂ i' t') ≤ v' (q.eval₂ i' t') := by
  classical
  obtain ⟨a, -, ha⟩ := exists_closest v i t (S := insert 0 (p.roots + q.roots).toFinset) (by simp)
  obtain ⟨k, n, h1, h2⟩ := exists_valuation_eval_eq h h' ha p fun b hb ↦
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inl hb)))
  obtain ⟨l, m, h3, h4⟩ := exists_valuation_eval_eq h h' ha q fun b hb ↦
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (.inr hb)))
  rw [h1, h2, h3, h4]
  exact mul_pow_le_mul_pow_iff (w := v.comap i) (w' := v'.comap i') h₀ (h a) (h' a) k l n m

end Polynomial

/-- An algebraic extension of a valued field embeds in every algebraically closed extension. -/
private theorem exists_algHom_comap_eq {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [Algebra.IsAlgebraic K L] [IsAlgClosed M] (V : ValuationSubring L)
    (W : ValuationSubring M) (h : V.comap (algebraMap K L) = W.comap (algebraMap K M)) :
    ∃ Φ : L →ₐ[K] M, W.comap (Φ : L →+* M) = V := by
  obtain ⟨E, _, i, j, Ω, hij, rfl, rfl⟩ := exists_common_extension V W h
  have hi (x : L) : ∃ y, j y = i x := by
    let := j.toAlgebra
    have hx : IsIntegral M (i x) := by
      refine ⟨(minpoly K x).map (algebraMap K M),
        (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _, ?_⟩
      rw [eval₂_map, RingHom.algebraMap_toAlgebra, ← hij, ← hom_eval₂, ← aeval_def, minpoly.aeval,
        map_zero]
    exact minpoly.mem_range_of_degree_eq_one M (i x)
      (IsAlgClosed.degree_eq_one_of_irreducible M (minpoly.irreducible hx))
  choose Φ hΦ using hi
  refine ⟨{ toFun := Φ
            map_one' := j.injective (by simp [hΦ])
            map_mul' := fun x y ↦ j.injective (by simp [hΦ])
            map_zero' := j.injective (by simp [hΦ])
            map_add' := fun x y ↦ j.injective (by simp [hΦ])
            commutes' := fun x ↦ j.injective ((hΦ _).trans congr($hij x)) }, ?_⟩
  ext x
  exact iff_of_eq (congrArg (· ∈ Ω) (hΦ x))

private theorem valuation_comap_le_iff {C L : Type*} [Field C] [Field L] (V : ValuationSubring L)
    (i : C →+* L) {a b : C} :
    (V.comap i).valuation a ≤ (V.comap i).valuation b ↔ V.valuation (i a) ≤ V.valuation (i b) := by
  have : (V.valuation.comap i).valuationSubring = V.comap i := by
    ext x
    exact V.valuation_le_one_iff _
  exact this ▸ ((V.valuation.comap i).isEquiv_valuation_valuationSubring.le_iff_le).symm

private theorem div_mem_iff {L : Type*} [Field L] (V : ValuationSubring L) {a b : L} (hb : b ≠ 0) :
    a / b ∈ V ↔ V.valuation a ≤ V.valuation b := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.2 hb)]

/-- A field isomorphic to `C(X)` maps to any field containing a transcendental element. -/
private theorem exists_ringHom_of_algEquiv {C K M : Type*} [Field C] [Field K] [Algebra C K]
    [Field M] (e : RatFunc C ≃ₐ[C] K) (i : C →+* M) (x : M)
    (hx : ∀ p : C[X], p.eval₂ i x = 0 → p = 0) :
    ∃ ψ : K →+* M, (∀ c, ψ (algebraMap C K c) = i c) ∧ ∀ y : K, ∃ p q : C[X], q ≠ 0 ∧
      y = e (algebraMap C[X] (RatFunc C) p) / e (algebraMap C[X] (RatFunc C) q) ∧
      ψ y = p.eval₂ i x / q.eval₂ i x := by
  have hinj : Function.Injective (eval₂RingHom i x) := (injective_iff_map_eq_zero _).2 hx
  let ψ : RatFunc C →+* M := IsFractionRing.lift hinj
  have hψ (p : C[X]) : ψ (algebraMap C[X] (RatFunc C) p) = p.eval₂ i x :=
    IsFractionRing.lift_algebraMap hinj p
  refine ⟨ψ.comp e.symm.toRingEquiv.toRingHom, fun c ↦ ?_, fun y ↦ ?_⟩
  · simpa using hψ (.C c)
  · obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) y
    exact ⟨p, q, nonZeroDivisors.ne_zero hq, by simp, by simp [hψ]⟩

/-- A valued extension of transcendence degree one of a nontrivially valued algebraically closed
field embeds in an ultrapower. -/
private theorem exists_ringHom_germ_of_algEquiv {C K L : Type*} [Field C] [IsAlgClosed C]
    [Field K] [Field L] [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    [Algebra.IsAlgebraic K L] (e : RatFunc C ≃ₐ[C] K) (V : ValuationSubring L)
    (hV : ∃ c : C, algebraMap C L c ∉ V) :
    ∃ (F : Ultrafilter (Finset C)) (Φ : L →+* (F : Filter (Finset C)).Germ C),
      (∀ c : C, Φ (algebraMap C L c) = Germ.const c) ∧
      (ultrapower F (V.comap (algebraMap C L))).comap Φ = V := by
  classical
  let i := algebraMap C L
  let f : C[X] →ₐ[C] L := ((IsScalarTower.toAlgHom C K L).comp e.toAlgHom).comp
    (IsScalarTower.toAlgHom C C[X] (RatFunc C))
  let t := f X
  have ht (p : C[X]) : p.eval₂ i t = f p := by
    rw [← aeval_def, aeval_algHom_apply, aeval_X_left_apply]
  have hf (p : C[X]) (hp : f p = 0) : p = 0 := by
    simpa [f] using hp
  obtain ⟨x, hx⟩ := hV
  choose c hc using exists_approx V.valuation i (not_le.1 ((V.valuation_le_one_iff _).not.2 hx)) t
  let F : Ultrafilter (Finset C) := .of atTop
  have hF (a b : C) : ∀ᶠ S : Finset C in F, a ∈ S ∧ b ∈ S :=
    Ultrafilter.of_le _ ((eventually_ge_atTop {a, b}).mono fun S hS ↦
      ⟨hS (by simp), hS (by simp)⟩)
  let W := ultrapower F (V.comap i)
  let j : C →+* (F : Filter (Finset C)).Germ C := algebraMap _ _
  have h₀ (a b : C) : V.valuation (i a) ≤ V.valuation (i b) ↔
      W.valuation (j a) ≤ W.valuation (j b) :=
    (valuation_comap_le_iff V i).symm.trans (eventually_const.symm.trans
      valuation_ultrapower_le.symm)
  have h (a b : C) : V.valuation (t - i a) ≤ V.valuation (i b) ↔
      W.valuation (c - j a) ≤ W.valuation (j b) := by
    refine .trans ?_ (valuation_ultrapower_le (f := fun S ↦ c S - a) (g := fun _ ↦ b)).symm
    refine eventually_const.symm.trans (eventually_congr ?_)
    filter_upwards [hF a b] with S hS
    exact (hc S a hS.1 b hS.2).1.trans (valuation_comap_le_iff V i).symm
  have h' (a b : C) : V.valuation (i b) ≤ V.valuation (t - i a) ↔
      W.valuation (j b) ≤ W.valuation (c - j a) := by
    refine .trans ?_ (valuation_ultrapower_le (f := fun _ ↦ b) (g := fun S ↦ c S - a)).symm
    refine eventually_const.symm.trans (eventually_congr ?_)
    filter_upwards [hF a b] with S hS
    exact (hc S a hS.1 b hS.2).2.trans (valuation_comap_le_iff V i).symm
  have key := valuation_eval_le_iff h₀ h h'
  have h0 (p : C[X]) (hp : p.eval₂ j (c : (F : Filter (Finset C)).Germ C) = 0) : p = 0 :=
    hf p (by simpa [ht, hp] using key p 0)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_ringHom_of_algEquiv e j (c : (F : Filter (Finset C)).Germ C) h0
  let := ψ.toAlgebra
  have := Germ.isAlgClosed (K := C) (F := F)
  obtain ⟨Φ, hΦ⟩ := exists_algHom_comap_eq (K := K) V W (by
    ext y
    obtain ⟨p, q, hq, h1, h2⟩ := hψ' y
    change algebraMap K L y ∈ V ↔ ψ y ∈ W
    rw [h2, h1, map_div₀]
    refine (div_mem_iff V (a := f p) fun h ↦ hq (hf q h)).trans ?_
    rw [div_mem_iff _ fun h ↦ hq (h0 q h), ← ht, ← ht]
    exact key p q)
  refine ⟨F, Φ, fun a ↦ ?_, hΦ⟩
  rw [IsScalarTower.algebraMap_apply C K L]
  exact (Φ.commutes _).trans (hψ a)

/-- The family `a` of elements of `L` specializes to a family of elements of `C`: it satisfies the
algebraic relations of `a` over `C`, and values at most `1` or less than `1` remain so. -/
private def Specializes (C : Type*) {L ι : Type*} [Field C] [Field L] [Algebra C L]
    (V : ValuationSubring L) (a : ι → L) : Prop :=
  ∃ b : ι → C, (∀ p : MvPolynomial ι C, p.aeval a = 0 → p.aeval b = 0) ∧
    ∀ i, (a i ∈ V → algebraMap C L (b i) ∈ V) ∧
      (a i ∈ V.nonunits → algebraMap C L (b i) ∈ V.nonunits)

private theorem mem_nonunits_comap_iff {K L : Type*} [Field K] [Field L] {V : ValuationSubring L}
    {i : K →+* L} {x : K} : x ∈ (V.comap i).nonunits ↔ i x ∈ V.nonunits := by
  simp [mem_nonunits_iff_or, map_inv₀]

private theorem Specializes.of_mem_range {C L ι : Type*} [Field C] [Field L] [Algebra C L]
    {V : ValuationSubring L} {a : ι → L} (ha : ∀ i, a i ∈ (algebraMap C L).range) :
    Specializes C V a := by
  choose b hb using ha
  obtain rfl : algebraMap C L ∘ b = a := funext hb
  exact ⟨b, fun p hp ↦ by simpa [MvPolynomial.aeval_algebraMap_apply] using hp,
    fun i ↦ ⟨id, id⟩⟩

private theorem Specializes.trans {C K L ι : Type*} [Field C] [Field K] [Field L] [Algebra C K]
    [Algebra C L] [Algebra K L] [IsScalarTower C K L] {V : ValuationSubring L} {a : ι → L}
    (ha : Specializes K V a)
    (h : ∀ b : ι → K, Specializes C (V.comap (algebraMap K L)) b) : Specializes C V a := by
  obtain ⟨b, hb, hb'⟩ := ha
  obtain ⟨c, hc, hc'⟩ := h b
  refine ⟨c, fun p hp ↦ hc p ?_, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · rw [← MvPolynomial.aeval_map_algebraMap K]
    exact hb _ ((MvPolynomial.aeval_map_algebraMap K a p).trans hp)
  · rw [IsScalarTower.algebraMap_apply C K L]
    exact (hc' i).1 ((hb' i).1 hi)
  · rw [IsScalarTower.algebraMap_apply C K L]
    exact mem_nonunits_comap_iff.1 ((hc' i).2 (mem_nonunits_comap_iff.2 ((hb' i).2 hi)))

/-- Finite families specialize along an embedding in an ultrapower. -/
private theorem Specializes.of_germ {C L ι I : Type*} [Finite ι] [Field C] [Field L] [Algebra C L]
    {V : ValuationSubring L} {F : Ultrafilter I} (Φ : L →+* (F : Filter I).Germ C)
    (hΦ : ∀ c, Φ (algebraMap C L c) = Germ.const c)
    (hV : (ultrapower F (V.comap (algebraMap C L))).comap Φ = V) (a : ι → L) :
    Specializes C V a := by
  choose g hg using fun i ↦ Quot.exists_rep (Φ (a i))
  have hp (p : MvPolynomial ι C) :
      Φ (p.aeval a) = ((fun ω ↦ p.aeval (g · ω) : I → C) : (F : Filter I).Germ C) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact hΦ c
    | add p q hp hq => simp only [map_add, hp, hq]; rfl
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, ← hg]; rfl
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance
    (RingHom.ker (MvPolynomial.aeval a : MvPolynomial ι C →ₐ[C] L))
  have h1 : ∀ᶠ ω in F, ∀ p ∈ s, p.aeval (g · ω) = 0 := by
    refine (eventually_all_finset s).2 fun p hps ↦ Germ.coe_eq.1 ((hp p).symm.trans ?_)
    rw [show p.aeval a = 0 from hs.le (Ideal.subset_span hps), map_zero]
    rfl
  have h2 (i : ι) : ∀ᶠ ω in F, (a i ∈ V → algebraMap C L (g i ω) ∈ V) ∧
      (a i ∈ V.nonunits → algebraMap C L (g i ω) ∈ V.nonunits) := by
    refine .and ?_ ?_
    · refine eventually_imp_distrib_left.2 fun hi ↦ ?_
      rw [← hV, mem_comap, ← hg] at hi
      exact (coe_mem_ultrapower (V := V.comap (algebraMap C L))).1 hi
    · refine eventually_imp_distrib_left.2 fun hi ↦ ?_
      rw [← hV, mem_nonunits_comap_iff, ← hg] at hi
      exact (coe_mem_nonunits_ultrapower.1 hi).mono fun _ ↦ mem_nonunits_comap_iff.1
  obtain ⟨ω, h1, h2⟩ := (h1.and (eventually_all.2 h2)).exists
  refine ⟨(g · ω), fun p hp ↦ ?_, h2⟩
  exact (Ideal.span_le.2 h1 : _ ≤ RingHom.ker (MvPolynomial.aeval (g · ω))) (hs.ge hp)

/-- Finite families of the algebraic closure of `C(x)` specialize. -/
private theorem specializes_algebraicClosure {C : Type v} {L : Type u} {ι : Type*} [Finite ι]
    [Field C] [IsAlgClosed C] [Field L] [Algebra C L] {V : ValuationSubring L}
    (hV : ∃ c : C, algebraMap C L c ∉ V) (x : L) (a : ι → algebraicClosure C⟮x⟯ L) :
    Specializes C (V.comap (algebraMap (algebraicClosure C⟮x⟯ L) L)) a := by
  by_cases hx : Transcendental C x
  · obtain ⟨F, Φ, hΦ, hΦ'⟩ := exists_ringHom_germ_of_algEquiv
      (RatFunc.algEquivOfTranscendental x hx) (V.comap (algebraMap (algebraicClosure C⟮x⟯ L) L))
      hV
    exact .of_germ Φ hΦ hΦ' a
  · have : Algebra.IsAlgebraic C C⟮x⟯ :=
      isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.1 (not_not.1 hx))
    have : Algebra.IsIntegral C (algebraicClosure C⟮x⟯ L) :=
      (Algebra.IsAlgebraic.trans C C⟮x⟯ _).isIntegral
    exact .of_mem_range fun i ↦ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C)).2 (a i)

/-- The induction step: `x` is specialized last. -/
private theorem specializes_of_insert {C : Type v} {L : Type u} {ι : Type*} [Finite ι]
    [Field C] [IsAlgClosed C] [Field L] [IsAlgClosed L] [Algebra C L] {V : ValuationSubring L}
    (hV : ∃ c : C, algebraMap C L c ∉ V) (x : L) {s : Set L} {a : ι → L}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra K L], (∃ c : K, algebraMap K L c ∉ V) →
      (∀ i, a i ∈ (algebraMap K L).range ∨ a i ∈ s) → Specializes K V a)
    (ha : ∀ i, a i ∈ (algebraMap C L).range ∨ a i ∈ insert x s) : Specializes C V a := by
  have := (algebraicClosure.isAlgClosure C⟮x⟯ L).isAlgClosed
  have : IsScalarTower C (algebraicClosure C⟮x⟯ L) L := .of_algebraMap_eq fun _ ↦ rfl
  refine (h (algebraicClosure C⟮x⟯ L) ?_ fun i ↦ ?_).trans (specializes_algebraicClosure hV x)
  · obtain ⟨c, hc⟩ := hV
    exact ⟨algebraMap C _ c, hc⟩
  · obtain ⟨c, hc⟩ | rfl | hi := ha i
    · exact .inl ⟨algebraMap C _ c, hc⟩
    · refine .inl ⟨⟨a i, ?_⟩, rfl⟩
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (AdjoinSimple.gen C (a i)))
    · exact .inr hi

private theorem specializes_of_finset {L : Type u} {ι : Type*} [Finite ι] [Field L] [IsAlgClosed L]
    {V : ValuationSubring L} (s : Finset L) {a : ι → L} (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra C L] (hV : ∃ c : C, algebraMap C L c ∉ V)
    (ha : ∀ i, a i ∈ (algebraMap C L).range ∨ a i ∈ s) : Specializes C V a := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => exact .of_mem_range fun i ↦ by simpa using ha i
  | insert x s _ ih =>
    exact specializes_of_insert hV x (fun K _ _ _ hK hK' ↦ ih K hK hK') (by simpa using ha)

/-- Finite families of a valued extension of a nontrivially valued algebraically closed field
specialize. -/
private theorem specializes {C : Type v} {L : Type u} {ι : Type*} [Finite ι] [Field C]
    [IsAlgClosed C] [Field L] [Algebra C L] (V : ValuationSubring L)
    (hV : ∃ c : C, algebraMap C L c ∉ V) (a : ι → L) : Specializes C V a := by
  classical
  cases nonempty_fintype ι
  obtain ⟨W, rfl⟩ := V.exists_comap_eq (algebraMap L (AlgebraicClosure L))
  obtain ⟨b, hb, hb'⟩ := specializes_of_insert (C := C) (V := W)
    (a := algebraMap L (AlgebraicClosure L) ∘ a) hV 0
    (fun K _ _ _ hK hK' ↦ specializes_of_finset
      (Finset.univ.image (algebraMap L (AlgebraicClosure L) ∘ a)) K hK hK')
    fun i ↦ .inr (.inr (by simp))
  refine ⟨b, fun p hp ↦ hb p ?_, fun i ↦ ⟨(hb' i).1, fun hi ↦ ?_⟩⟩
  · rw [MvPolynomial.aeval_algebraMap_apply, hp, map_zero]
  · exact mem_nonunits_comap_iff.2 ((hb' i).2 (mem_nonunits_comap_iff.1 hi))

-- Let `C` be an algebraically closed field and `V` a valuation subring of an extension `L` of `C`
-- that does not contain `C`. Then `L` embeds over `C` in an ultrapower of `C` in such a way that
-- `V` consists of the elements whose germ eventually lies in `V`. The ultrafilter can be chosen so
-- that some map to `ℕ` tends to infinity along it.
/-- If `V` does not contain `C`, then `L` embeds in an ultrapower of `C` compatibly with `V`. -/
theorem exists_germ_embedding {C : Type v} {L : Type u} [Field C] [IsAlgClosed C] [Field L]
    [Algebra C L] (V : ValuationSubring L) (hV : ∃ c : C, algebraMap C L c ∉ V) :
    ∃ (I : Type u) (F : Ultrafilter I) (n : I → ℕ) (Φ : L →ₐ[C] (F : Filter I).Germ C),
      Tendsto n F atTop ∧ ∀ a : L, a ∈ V ↔ (Φ a).LiftPred fun c ↦ algebraMap C L c ∈ V := by
  classical
  choose b hb hb' using fun s : Finset L ↦ specializes V hV ((↑) : s → L)
  let F : Ultrafilter (Finset L × ℕ) := .of atTop
  have hF : (F : Filter (Finset L × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have hmem (a : L) : ∀ᶠ i in (F : Filter (Finset L × ℕ)), a ∈ i.1 :=
    hF ((eventually_ge_atTop ({a}, 0)).mono fun i hi ↦ hi.1 (by simp))
  let g (a : L) (i : Finset L × ℕ) : C := if h : a ∈ i.1 then b i.1 ⟨a, h⟩ else 0
  have hg {a : L} {i : Finset L × ℕ} (h : a ∈ i.1) : g a i = b i.1 ⟨a, h⟩ := dite_eq_left h
  have hmul (x y : L) : ∀ᶠ i in (F : Filter (Finset L × ℕ)), g (x * y) i = g x i * g y i := by
    filter_upwards [hmem x, hmem y, hmem (x * y)] with i hx hy hxy
    rw [hg hx, hg hy, hg hxy, ← sub_eq_zero]
    simpa using hb i.1 (.X ⟨_, hxy⟩ - .X ⟨_, hx⟩ * .X ⟨_, hy⟩) (by simp)
  have hadd (x y : L) : ∀ᶠ i in (F : Filter (Finset L × ℕ)), g (x + y) i = g x i + g y i := by
    filter_upwards [hmem x, hmem y, hmem (x + y)] with i hx hy hxy
    rw [hg hx, hg hy, hg hxy, ← sub_eq_zero]
    simpa using hb i.1 (.X ⟨_, hxy⟩ - (.X ⟨_, hx⟩ + .X ⟨_, hy⟩)) (by simp)
  have hC (c : C) : ∀ᶠ i in (F : Filter (Finset L × ℕ)), g (algebraMap C L c) i = c := by
    filter_upwards [hmem (algebraMap C L c)] with i hc
    rw [hg hc, ← sub_eq_zero]
    simpa using hb i.1 (.X ⟨_, hc⟩ - .C c) (by simp)
  let Φ : L →ₐ[C] (F : Filter (Finset L × ℕ)).Germ C :=
    { toFun := fun a ↦ g a
      map_one' := Germ.coe_eq.2 (by simpa using! hC 1)
      map_zero' := Germ.coe_eq.2 (by simpa using! hC 0)
      map_mul' := fun x y ↦ Germ.coe_eq.2 (hmul x y)
      map_add' := fun x y ↦ Germ.coe_eq.2 (hadd x y)
      commutes' := fun c ↦ Germ.coe_eq.2 (hC c) }
  refine ⟨Finset L × ℕ, F, Prod.snd, Φ, ?_, fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ by_contra fun haV ↦ ?_⟩⟩
  · exact (tendsto_snd.mono_left (prod_atTop_atTop_eq (α := Finset L) (β := ℕ)).ge).mono_left hF
  · filter_upwards [hmem a] with i hi
    rw [hg hi]
    exact (hb' i.1 ⟨a, hi⟩).1 ha
  · obtain ⟨i, hi, h1, h2, hai⟩ :=
      ((hmem a⁻¹).and ((hmul a a⁻¹).and ((hC 1).and ha))).exists
    have ha0 : a ≠ 0 := fun h ↦ haV (h ▸ V.zero_mem)
    have h3 := (hb' i.1 ⟨_, hi⟩).2 (V.inv_mem_nonunits_iff.2 (.inr haV))
    rw [← hg hi] at h3
    rw [mul_inv_cancel₀ ha0, ← map_one (algebraMap C L), h2] at h1
    refine ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hai)).trans_lt h3).ne ?_
    rw [← map_mul, ← map_mul, ← h1, map_one, map_one]

end ValuationSubring
