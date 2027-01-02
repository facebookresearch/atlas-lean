/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Quadrics
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Medium

open MvPolynomial Jets Finset

variable {d n : ℕ}

section Ring

variable {R : Type} [CommRing R]

/-- Over a commutative ring, scaling the point by `c` scales a degree-`d` form's value by `c^d`. -/
lemma valAt_smul (a : Co d n R) (c : R) (x : Pt n R) :
    valAt a (c • x) = c ^ d * valAt a x := by
  have hf : (poly a).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ i.property
  exact hf.eval_smul c x

private lemma val_single_shift (hd : 1 ≤ d) (k : Fin (n + 1)) (z : Pt n R) (t : R) :
    valAt (shift hd k (Pi.single k t)) z = t * z k ^ d := by
  classical
  rw [valAt, poly_shift, map_sum, Finset.sum_eq_single k]
  · simp only [Pi.single_eq_same, map_mul, map_pow, eval_C, eval_X]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

end Ring

section Field

variable {F : Type} [Field F]

/-- A coordinate where a point does not vanish (if it is nonzero). -/
noncomputable def piv (x : Pt n F) : Fin (n + 1) := by
  classical
  exact if h : ∃ j, x j ≠ 0 then h.choose else 0

/-- A nonzero vector over a field has a nonzero pivot coordinate. -/
lemma piv_ne {x : Pt n F} (hx : x ≠ 0) : x (piv x) ≠ 0 := by
  have h : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  unfold piv; rw [dite_eq_left h]; exact h.choose_spec

/-- A nonzero point scaled to have coordinate `1` at its pivot, with zero mapped to zero. -/
noncomputable def nrm (x : Pt n F) : Pt n F := (x (piv x))⁻¹ • x

/-- Normalising a nonzero vector over a field sets its pivot coordinate to one. -/
lemma nrm_piv {x : Pt n F} (hx : x ≠ 0) : nrm x (piv x) = 1 := by
  simp [nrm, inv_mul_cancel₀ (piv_ne hx)]

private lemma val_smul_eq_zero {a : Co d n F} {c : F} (hc : c ≠ 0) (x : Pt n F) :
    valAt a (c • x) = 0 ↔ valAt a x = 0 := by
  rw [valAt_smul]
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)
  · intro h; rw [h, mul_zero]

/-- A form over a field vanishes at a nonzero point exactly when it vanishes at its
normalisation. -/
lemma val_nrm_eq_zero {a : Co d n F} {x : Pt n F} (hx : x ≠ 0) :
    valAt a (nrm x) = 0 ↔ valAt a x = 0 :=
  val_smul_eq_zero (inv_ne_zero (piv_ne hx)) x

private lemma surj_one (hd : 1 ≤ d) {x : Pt n F} {j : Fin (n + 1)} (hx : x j = 1) :
    Function.Surjective fun a : Co d n F => valAt a x := by
  intro r
  refine ⟨shift hd j (Pi.single j r), ?_⟩
  simp only [val_single_shift, hx, one_pow, mul_one]

private lemma surj_two (hd : 1 ≤ d) {x y : Pt n F} {j : Fin (n + 1)} (hx : x j = 1)
    (hy : y j = 1) (hne : x ≠ y) :
    Function.Surjective fun a : Co d n F => (valAt a x, valAt a y) := by
  classical
  rintro ⟨r, s⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hij : i ≠ j := by rintro rfl; exact hi (hx.trans hy.symm)
  set b := (r - s) / (x i - y i)
  set c := s - b * y i
  have hh : b * (x i - y i) = r - s := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
  have hv (z : Pt n F) (hz : z j = 1) :
      valAt (shift hd j (Pi.single j c) + shift hd j (Pi.single i b)) z = c + b * z i := by
    rw [val_add, val_single_shift, val_shift hd z hz]
    simp [Pi.single_apply, hz]
  refine ⟨shift hd j (Pi.single j c) + shift hd j (Pi.single i b), Prod.ext ?_ ?_⟩
  · change valAt _ x = r
    rw [hv x hx]; linear_combination hh
  · change valAt _ y = s
    rw [hv y hy]; ring

private lemma surj_two' (hd : 1 ≤ d) {x y : Pt n F} {j l : Fin (n + 1)} (hx : x j = 1)
    (hyj : y j = 0) (hyl : y l = 1) :
    Function.Surjective fun a : Co d n F => (valAt a x, valAt a y) := by
  rintro ⟨r, s⟩
  refine ⟨shift hd j (Pi.single j (r - s * x l ^ d)) + shift hd l (Pi.single l s),
    Prod.ext ?_ ?_⟩
  · change valAt _ x = r
    rw [val_add, val_single_shift, val_single_shift, hx, one_pow]; ring
  · change valAt _ y = s
    rw [val_add, val_single_shift, val_single_shift, hyj, hyl, one_pow,
      zero_pow (by omega)]; ring

variable [Fintype F] [DecidableEq F]

private lemma one_point (hd : 1 ≤ d) {x : Pt n F} (hx : x ≠ 0) :
    (∑ a : Co d n F, if valAt a x = 0 then (1 : ℝ) else 0) =
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) := by
  have h := kernel_size (fun a : Co d n F => valAt a (nrm x)) (fun a b => val_add _ _ _)
    (surj_one hd (nrm_piv hx))
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : valAt a x = 0
  · rw [ite_eq_left h1, ite_eq_left ((val_nrm_eq_zero hx).mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((val_nrm_eq_zero hx).mp h2))]

private lemma two_point (hd : 1 ≤ d) {x y : Pt n F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ∀ c : F, y ≠ c • x) :
    (∑ a : Co d n F, (if valAt a x = 0 then (1 : ℝ) else 0) *
      (if valAt a y = 0 then (1 : ℝ) else 0)) =
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) ^ 2 := by
  set j := piv x
  have hx' : nrm x j = 1 := nrm_piv hx
  have hsurj : ∃ y' : Pt n F, (∀ a : Co d n F, valAt a y' = 0 ↔ valAt a y = 0) ∧
      Function.Surjective fun a : Co d n F => (valAt a (nrm x), valAt a y') := by
    by_cases hyj : y j = 0
    · refine ⟨nrm y, fun a => val_nrm_eq_zero hy, surj_two' hd hx' ?_ (nrm_piv hy)⟩
      simp [nrm, hyj]
    · refine ⟨(y j)⁻¹ • y, fun a => val_smul_eq_zero (inv_ne_zero hyj) y,
        surj_two hd hx' (by simp [inv_mul_cancel₀ hyj]) ?_⟩
      intro h
      apply hxy (y j * (x j)⁻¹)
      funext i
      have h1 := congrFun h i
      simp only [nrm, Pi.smul_apply, smul_eq_mul] at h1
      simp only [Pi.smul_apply, smul_eq_mul]
      calc y i = y j * ((y j)⁻¹ * y i) := by rw [← mul_assoc, mul_inv_cancel₀ hyj, one_mul]
        _ = y j * ((x j)⁻¹ * x i) := by rw [h1]
        _ = y j * (x j)⁻¹ * x i := by ring
  obtain ⟨y', hy', hs⟩ := hsurj
  have hk := kernel_size _ (fun a b => Prod.ext (val_add _ _ _) (val_add _ _ _)) hs
  rw [Fintype.card_prod, Nat.cast_mul, ← sq] at hk
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hk
  have e1 := val_nrm_eq_zero (a := a) hx
  have e2 := hy' a
  by_cases h1 : valAt a x = 0 <;> by_cases h2 : valAt a y = 0 <;>
    simp [Prod.ext_iff, h1, h2, e1.mpr, e2.mpr, mt e1.mp, mt e2.mp]

omit [DecidableEq F] in
private lemma jet_moment_at (hd : 1 ≤ d) {x : Pt n F} {j : Fin (n + 1)}
    [DecidablePred fun a : Co d n F => singular a x j] :
    (∑ a : Co d n F, if singular a x j then (1 : ℝ) else 0) ≤
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) ^ (n + 1) := by
  let K := {a : Co d n F // singular a x j}
  let f : K × Pt n F → Co d n F := fun z => z.1.val + shift hd j z.2
  have hi : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    obtain ⟨hab, huv⟩ := recover hd a.property b.property (u := u) (v := v) h
    exact Prod.ext (Subtype.ext hab) huv
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, show Fintype.card (Pt n F) = Fintype.card F ^ (n + 1) by
    simp [Pt]] at hc
  rw [Finset.sum_boole, ← Fintype.card_subtype, le_div_iff₀ (by positivity)]
  exact_mod_cast hc

/-!
### Zeros at nonzero points over a finite field
-/

/-- Nonzero points. -/
noncomputable def nz (n : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Finset (Pt n F) := univ.filter (· ≠ 0)

/-- Number of nonzero points at which the form vanishes. -/
noncomputable def zc (a : Co d n F) : ℝ := ((nz n F).filter fun x => valAt a x = 0).card

/-- Number of nonzero points whose normalisation is a singular zero in the pivot chart. -/
noncomputable def sc (a : Co d n F) : ℝ := by
  classical
  exact (((nz n F).filter fun x => singular a (nrm x) (piv x)).card : ℝ)

private lemma card_nz : ((nz n F).card : ℝ) = (Fintype.card F : ℝ) ^ (n + 1) - 1 := by
  rw [nz, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  have h1 : 1 ≤ Fintype.card (Pt n F) := Fintype.card_pos
  rw [Nat.cast_sub h1]
  simp [Pt]

private lemma zc_eq (a : Co d n F) : zc a = ∑ x ∈ nz n F, if valAt a x = 0 then (1 : ℝ) else 0 := by
  rw [zc, Finset.sum_boole]

private lemma sum_zc (hd : 1 ≤ d) : ∑ a : Co d n F, zc a =
    ((Fintype.card F : ℝ) ^ (n + 1) - 1) * Fintype.card (Co d n F) / Fintype.card F := by
  simp_rw [zc_eq]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x hx => one_point (F := F) (d := d) hd
    (by simpa [nz] using hx)]
  rw [sum_const, nsmul_eq_mul, card_nz]
  ring

private lemma card_line (x : Pt n F) :
    (((nz n F).filter fun y => ∃ c : F, y = c • x).card : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
  have hsub : ((nz n F).filter fun y => ∃ c : F, y = c • x) ⊆
      (univ.filter fun c : F => c ≠ 0).image fun c => c • x := by
    intro y hy
    obtain ⟨hy0, c, rfl⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, fun hc => ?_⟩, rfl⟩
    rw [hc, zero_smul] at hy0
    exact (mem_filter.mp hy0).2 rfl
  have h := (card_le_card hsub).trans card_image_le
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ] at h
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h2 : ((Fintype.card F - 1 : ℕ) : ℝ) = Fintype.card F - 1 := by
    rw [Nat.cast_sub h1]; simp
  rw [← h2]; exact_mod_cast h

private lemma sum_zc_sq (hd : 1 ≤ d) : ∑ a : Co d n F, zc a ^ 2 ≤
    ((Fintype.card F : ℝ) ^ (n + 1) - 1) *
      (((Fintype.card F : ℝ) - 1) * Fintype.card (Co d n F) / Fintype.card F +
        ((Fintype.card F : ℝ) ^ (n + 1) - 1) * Fintype.card (Co d n F) /
          (Fintype.card F : ℝ) ^ 2) := by
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  set C : ℝ := (Fintype.card (Co d n F) : ℝ) with hCdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hC : 0 ≤ C := by positivity
  simp_rw [zc_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hx : ∀ x ∈ nz n F, ∑ a : Co d n F, ∑ y ∈ nz n F,
      (if valAt a x = 0 then (1 : ℝ) else 0) * (if valAt a y = 0 then (1 : ℝ) else 0) ≤
      (q - 1) * C / q + (q ^ (n + 1) - 1) * C / q ^ 2 := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_filter.mp hx).2
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not (nz n F)
      (fun y => ∃ c : F, y = c • x)]
    have hA : ∑ y ∈ (nz n F).filter (fun y => ∃ c : F, y = c • x), ∑ a : Co d n F,
        (if valAt a x = 0 then (1 : ℝ) else 0) * (if valAt a y = 0 then (1 : ℝ) else 0) ≤
        (q - 1) * (C / q) := by
      calc _ ≤ ∑ _y ∈ (nz n F).filter (fun y => ∃ c : F, y = c • x), C / q := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← one_point hd hx0]
            exact Finset.sum_le_sum fun a _ => by split_ifs <;> norm_num
        _ = _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (q - 1) * (C / q) := mul_le_mul_of_nonneg_right (card_line x) (by positivity)
    have hB : ∑ y ∈ (nz n F).filter (fun y => ¬ ∃ c : F, y = c • x), ∑ a : Co d n F,
        (if valAt a x = 0 then (1 : ℝ) else 0) * (if valAt a y = 0 then (1 : ℝ) else 0) ≤
        (q ^ (n + 1) - 1) * (C / q ^ 2) := by
      have hy2 : ∀ y ∈ (nz n F).filter (fun y => ¬ ∃ c : F, y = c • x), ∑ a : Co d n F,
          (if valAt a x = 0 then (1 : ℝ) else 0) * (if valAt a y = 0 then (1 : ℝ) else 0) =
          C / q ^ 2 := by
        intro y hy
        have hy' := mem_filter.mp hy
        have hy0 : y ≠ 0 := by simpa [nz] using hy'.1
        exact two_point hd hx0 hy0 (fun c h => hy'.2 ⟨c, h⟩)
      rw [Finset.sum_congr rfl hy2, sum_const, nsmul_eq_mul, ← card_nz (n := n) (F := F)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
        (by positivity)
    calc _ ≤ (q - 1) * (C / q) + (q ^ (n + 1) - 1) * (C / q ^ 2) := add_le_add hA hB
      _ = _ := by ring
  calc _ ≤ ∑ _x ∈ nz n F, ((q - 1) * C / q + (q ^ (n + 1) - 1) * C / q ^ 2) :=
        Finset.sum_le_sum hx
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_nz, sq]

private lemma sum_dev_sq (hd : 1 ≤ d) : ∑ a : Co d n F, (zc a / (Fintype.card F : ℝ) ^ n - 1) ^ 2 ≤
    2 * Fintype.card (Co d n F) * Fintype.card F / (Fintype.card F : ℝ) ^ n := by
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  set C : ℝ := (Fintype.card (Co d n F) : ℝ) with hCdef
  have hq1 : 1 ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hq : 0 < q := by linarith
  have hC : 0 ≤ C := by positivity
  set u := q ^ n with hu
  have hu1 : 1 ≤ u := one_le_pow₀ hq1
  have hu0 : 0 < u := by linarith
  have hpow : q ^ (n + 1) = q * u := by rw [pow_succ, hu]; ring
  have h1 := sum_zc (F := F) (d := d) (n := n) hd
  have h2 := sum_zc_sq (F := F) (d := d) (n := n) hd
  rw [hpow] at h1 h2
  have hexp : ∑ a : Co d n F, (zc a / u - 1) ^ 2 =
      (∑ a : Co d n F, zc a ^ 2) / u ^ 2 - 2 * (∑ a : Co d n F, zc a) / u + C := by
    have : ∀ a : Co d n F, (zc a / u - 1) ^ 2 = zc a ^ 2 / u ^ 2 - 2 * zc a / u + 1 := by
      intro a; field_simp; ring
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
  rw [hexp, h1]
  have hV : 0 ≤ q * u - 1 := by nlinarith
  calc (∑ a : Co d n F, zc a ^ 2) / u ^ 2 - 2 * ((q * u - 1) * C / q) / u + C
      ≤ (q * u - 1) * ((q - 1) * C / q + (q * u - 1) * C / q ^ 2) / u ^ 2 -
          2 * ((q * u - 1) * C / q) / u + C := by gcongr
    _ = C * ((q * u - 1) * (q - 1) / (q * u ^ 2) + 1 / (q ^ 2 * u ^ 2)) := by
        field_simp; ring
    _ ≤ C * (q / u + q / u) := by
        have i1 : (q * u - 1) * (q - 1) / (q * u ^ 2) ≤ q / u := by
          rw [div_le_div_iff₀ (by positivity) hu0]
          have e1 : (q * u - 1) * (q - 1) ≤ (q * u) * q :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
          nlinarith
        have i2 : 1 / (q ^ 2 * u ^ 2) ≤ q / u := by
          rw [div_le_div_iff₀ (by positivity) hu0]
          have e1 : 1 ≤ q ^ 2 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) hu1
          nlinarith
        exact mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
    _ = 2 * C * q / u := by ring

/-- For `d ≥ 1` over a finite field of size `q` with decidable equality, the sum of
`|zc a / q^n - 1|` over all coefficient vectors is at most their number times `√(2q/q^n)`. -/
lemma sum_dev_abs (hd : 1 ≤ d) : ∑ a : Co d n F, |zc a / (Fintype.card F : ℝ) ^ n - 1| ≤
    Fintype.card (Co d n F) * √(2 * Fintype.card F / (Fintype.card F : ℝ) ^ n) := by
  set C : ℝ := (Fintype.card (Co d n F) : ℝ) with hCdef
  have hC : 0 ≤ C := by positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Co d n F)))
    (f := fun a => |zc a / (Fintype.card F : ℝ) ^ n - 1|)
  simp only [sq_abs, card_univ] at hcs
  have h2 := sum_dev_sq (F := F) (d := d) (n := n) hd
  have h3 : (∑ a : Co d n F, |zc a / (Fintype.card F : ℝ) ^ n - 1|) ^ 2 ≤
      (C * √(2 * Fintype.card F / (Fintype.card F : ℝ) ^ n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ C * ∑ a : Co d n F, (zc a / (Fintype.card F : ℝ) ^ n - 1) ^ 2 := hcs
      _ ≤ C * (2 * C * Fintype.card F / (Fintype.card F : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = C ^ 2 * (2 * Fintype.card F / (Fintype.card F : ℝ) ^ n) := by ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity) (by norm_num)).mp h3

/-- For `d ≥ 1` over a finite field with decidable equality, the sum of `sc a` over all coefficient
vectors is at most their number. -/
lemma sum_sc (hd : 1 ≤ d) : ∑ a : Co d n F, sc a ≤ Fintype.card (Co d n F) := by
  classical
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have e : ∀ a : Co d n F, sc a = ∑ x ∈ nz n F,
      if singular a (nrm x) (piv x) then (1 : ℝ) else 0 := by
    intro a; rw [sc, Finset.sum_boole]
  simp_rw [e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _x ∈ nz n F, (Fintype.card (Co d n F) : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum fun x _ => jet_moment_at hd
    _ = ((Fintype.card F : ℝ) ^ (n + 1) - 1) *
          ((Fintype.card (Co d n F) : ℝ) / (Fintype.card F : ℝ) ^ (n + 1)) := by
        rw [sum_const, nsmul_eq_mul, card_nz]
    _ ≤ (Fintype.card F : ℝ) ^ (n + 1) *
          ((Fintype.card (Co d n F) : ℝ) / (Fintype.card F : ℝ) ^ (n + 1)) := by
        gcongr; linarith
    _ = _ := by field_simp

end Field

end Medium

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
