/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Reciprocal gaps in finite sets

The first half of a cluster contributes at every lag by Cauchy–Schwarz. For product sets we
control gaps by reducing modulo a factor present at only one endpoint.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps
open Finset
open scoped NNReal

/-- Reciprocal of a positive gap, zero for a reversed or repeated pair. -/
@[expose] public noncomputable def weight (x y : ℕ) : ℝ≥0 := (((y - x : ℕ) : ℝ≥0))⁻¹

/-- As a real number the pair weight is the reciprocal of the natural-number difference. -/
@[simp] public theorem weight_coe (x y : ℕ) : (weight x y : ℝ) = ((y - x : ℕ) : ℝ)⁻¹ := by
  simp only [weight, NNReal.coe_inv, NNReal.coe_natCast]

/-- All-pairs reciprocal energy, with reversed pairs receiving weight zero. -/
@[expose] public noncomputable def energy (S : Finset ℕ) : ℝ := ∑ v ∈ S ×ˢ S, (weight v.1 v.2 : ℝ)

/-- Maximum weight at a given right endpoint. -/
@[expose] public noncomputable def charge (S : Finset ℕ) (y : ℕ) : ℝ≥0 := S.sup (fun x ↦ weight x y)

/-- Upper bound on the sum over consecutive pairs. -/
@[expose] public noncomputable def budget (S : Finset ℕ) : ℝ := ∑ y ∈ S, (charge S y : ℝ)

/-- The energy of a set containing two disjoint subsets dominates the sum of their energies. -/
public theorem energy_add_le {A B S : Finset ℕ} (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B) :
    energy A + energy B ≤ energy S := by
  unfold energy
  have hdis : Disjoint (A ×ˢ A) (B ×ˢ B) := disjoint_left.mpr fun v ha hb ↦
    disjoint_left.mp hd (mem_product.mp ha).1 (mem_product.mp hb).1
  rw [← sum_union hdis]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (product_subset_product hA hA)
    (product_subset_product hB hB)) (fun v _ _ ↦ (weight v.1 v.2).coe_nonneg)

/-- If `A` contains every member of `S` below `y`, its charge at `y` dominates that of `S`. -/
public theorem charge_old {A S : Finset ℕ} {y : ℕ} (h : ∀ x ∈ S, x < y → x ∈ A) :
    charge S y ≤ charge A y := by
  apply Finset.sup_le
  intro x hx
  by_cases hxy : x < y
  · exact le_sup (f := fun a ↦ weight a y) (h x hx hxy)
  · have he : weight x y = 0 := by simp [weight, Nat.sub_eq_zero_of_le (le_of_not_gt hxy)]
    rw [he]; exact zero_le


private theorem sum_lag (a : ℕ → ℝ) (k h : ℕ) :
    (∑ i ∈ range k, (a (i + h) - a i)) = ∑ i ∈ range h, (a (i + k) - a i) := by
  have e := Finset.sum_range_add a h k
  have e' := Finset.sum_range_add a k h
  rw [Nat.add_comm h k] at e
  simp only [Finset.sum_sub_distrib]
  simp_rw [Nat.add_comm h _] at e
  simp_rw [Nat.add_comm k _] at e'
  rw [Nat.add_comm h k] at e'
  linarith

/-- A fixed lag among the first `k` starting positions contributes at least `k²/(hL)`,
where `L` bounds the diameter of the `k+h` points. -/
private theorem fixed_lag_lower (a : ℕ → ℝ) {k h : ℕ} (hk : 0 < k) (hh : 0 < h)
    (ha : StrictMono a) {L : ℝ} (hL : a (k + h - 1) - a 0 ≤ L) :
    (k : ℝ) ^ 2 / (h * L) ≤ ∑ i ∈ range k, 1 / (a (i + h) - a i) := by
  let g := fun i ↦ a (i + h) - a i
  have hg (i : ℕ) : 0 < g i := sub_pos.mpr (ha (by omega))
  have ht : (∑ i ∈ range k, g i) ≤ h * L := by
    change (∑ i ∈ range k, (a (i + h) - a i)) ≤ _
    rw [sum_lag]
    calc
      _ ≤ ∑ _i ∈ range h, L := Finset.sum_le_sum fun i hi ↦ by
        have hi' := mem_range.mp hi
        exact (sub_le_sub (ha.monotone (show i + k ≤ k + h - 1 by omega))
          (ha.monotone (Nat.zero_le i))).trans hL
      _ = _ := by simp
  have hp : 0 < ∑ i ∈ range k, g i := Finset.sum_pos (fun i _ ↦ hg i) ⟨0, mem_range.mpr hk⟩
  have hc := Finset.sq_sum_div_le_sum_sq_div (range k) (fun _ ↦ (1 : ℝ)) (fun i _ ↦ hg i)
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hp ht).trans (by simpa [g] using hc)

/-- For `2*k` increasing points of diameter at most `L`, a subfamily of distinct
pairs (start `< k`, lag between `1` and `k`) already gives the harmonic lower bound. -/
public theorem harmonic_cluster_lower (a : ℕ → ℝ) {k : ℕ} (hk : 0 < k)
    (ha : StrictMono a) {L : ℝ} (hL : a (2 * k - 1) - a 0 ≤ L) :
    (∑ j ∈ range k, (k : ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ) * L)) ≤
      ∑ j ∈ range k, ∑ i ∈ range k, 1 / (a (i + (j + 1)) - a i) := by
  refine sum_le_sum fun j hj ↦ fixed_lag_lower a hk (Nat.succ_pos j) ha ?_
  have hj' := mem_range.mp hj
  exact (sub_le_sub_right (ha.monotone (show k + (j + 1) - 1 ≤ 2 * k - 1 by omega)) _).trans hL


private theorem abs_le_abs_of_centered_modEq {p z r : ℤ} (h : z ≡ r [ZMOD p])
    (hp : 2 * |r| ≤ p) : |r| ≤ |z| := by
  by_contra! hlt
  have hbound : |r - z| < p := (abs_sub r z).trans_lt (by omega)
  obtain ⟨k, hk⟩ := h.dvd
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hk' : k ≤ -1 := by omega
    have hp' : 0 ≤ p := by linarith [abs_nonneg r]
    have hprod := mul_le_mul_of_nonneg_left hk' hp'
    rw [hk] at hbound
    exact (not_le_of_gt (abs_lt.mp hbound).1) (by linarith)
  · have heq : r = z := by linarith [show r - z = 0 by simpa using hk]
    exact (lt_irrefl _) (heq ▸ hlt)
  · have hk' : 1 ≤ k := by omega
    have hp' : 0 ≤ p := by linarith [abs_nonneg r]
    have hprod := mul_le_mul_of_nonneg_left hk' hp'
    rw [hk] at hbound
    exact (not_le_of_gt (abs_lt.mp hbound).2) (by linarith)

/-- The old positive cofactor may be included in the centered residue. This is the
case needed when adding a new prime block to an already constructed integer. -/
private theorem scaled_power_gap {p a u D L : ℤ} (s : Finset ℤ) (hpa : p ∣ a) (hu : 0 < u)
    (hD : 0 ≤ D) (hL : ∀ b ∈ s, |b - p| ≤ L) (hsep : ∀ b ∈ s, D ≤ |b - p|)
    (hshort : 2 * (u * L ^ s.card) ≤ p) :
    u * D ^ s.card ≤ |u * (∏ b ∈ s, b) - a| := by
  have hc (b : ℤ) : b ≡ b - p [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show b - p - b = -p by omega]
    exact dvd_neg.mpr (dvd_refl p)
  have he := ((Int.ModEq.prod (s := s) (fun b _ ↦ hc b)).mul_left u).sub hpa.modEq_zero_int
  rw [sub_zero] at he
  have lo := Finset.prod_le_prod₀ (s := s) (fun _ _ ↦ hD) hsep
  have hi := Finset.prod_le_prod₀ (s := s) (fun b _ ↦ abs_nonneg (b - p)) hL
  simp only [Finset.prod_const, ← Finset.abs_prod] at lo hi
  have habs : |u * ∏ b ∈ s, (b - p)| = u * |∏ b ∈ s, (b - p)| := by
    rw [abs_mul, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left lo hu.le).trans ?_
  rw [← habs]
  apply abs_le_abs_of_centered_modEq he
  rw [habs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hu.le) (by decide)).trans hshort

private theorem member_le_product {s : Finset ℤ} {p : ℤ} (hp : p ∈ s)
    (hs : ∀ q ∈ s, 1 ≤ q) : p ≤ ∏ q ∈ s, q := by
  rw [← Finset.mul_prod_erase s (fun q ↦ q) hp]
  have he : 1 ≤ ∏ q ∈ s.erase p, q := Finset.one_le_prod₀ fun q hq ↦
    hs q (Finset.mem_of_mem_erase hq)
  simpa using mul_le_mul_of_nonneg_left he (show 0 ≤ p by linarith [hs p hp])

private theorem nested_gap {u v D : ℤ} {s t : Finset ℤ} (ht : t ⊂ s) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hbig : ∀ q ∈ s, 2 * v ≤ q ∧ 2 * D ≤ q) :
    D ^ s.card ≤ |u * (∏ q ∈ s, q) - v * (∏ q ∈ t, q)| := by
  obtain ⟨p, hp, hpt⟩ := Finset.exists_of_ssubset ht
  have hq (q) (hq : q ∈ s) : 1 ≤ q := by linarith [(hbig q hq).1]
  have hmiss := member_le_product (Finset.mem_sdiff.mpr ⟨hp, hpt⟩)
    (fun q h ↦ hq q (Finset.mem_sdiff.mp h).1)
  have hfac := Finset.prod_sdiff (f := id) ht.le
  have htpos : 0 ≤ ∏ q ∈ t, q := Finset.prod_nonneg fun q h ↦ by linarith [hq q (ht.le h)]
  have hspos : 0 ≤ ∏ q ∈ s, q := Finset.prod_nonneg fun q h ↦ by linarith [hq q h]
  have hv' := mul_le_mul_of_nonneg_right ((hbig p hp).1.trans hmiss) htpos
  have hu' := mul_le_mul_of_nonneg_right hu hspos
  have hpow := Finset.prod_le_prod₀ (s := s) (f := fun _ ↦ 2 * D)
    (fun _ _ ↦ by omega) (fun q h ↦ (hbig q h).2)
  simp only [Finset.prod_const, mul_pow] at hpow
  have hs : 1 ≤ s.card := Finset.card_pos.mpr ⟨p, hp⟩
  have htwo : (2 : ℤ) ^ 1 ≤ 2 ^ s.card := pow_le_pow_right₀ (by decide) hs
  have hp2 := mul_le_mul_of_nonneg_right htwo (pow_nonneg (show 0 ≤ D by omega) s.card)
  simp only [id_eq] at hfac
  exact le_trans (by nlinarith [hfac] : D ^ s.card ≤ u * (∏ q ∈ s, q) - v * (∏ q ∈ t, q))
    (le_abs_self _)

/-- Let `s` and `t` be subsets of a finite set `S` of integers, with integer cofactors
`1 ≤ u, v ≤ M` and bounds `D, L ≥ 1`. Suppose every `p ∈ S` is at least `2M`, `2D`, and
`2 M L^|S|`, and every two distinct elements of `S` differ in absolute value by between `D`
and `L`, inclusive. If `(u, s) ≠ (v, t)`, the products `u ∏_{q ∈ s} q` and `v ∏_{q ∈ t} q`
differ in absolute value by at least `D^|s|`. -/
public theorem block_gap {S s t : Finset ℤ} {u v M D L : ℤ} (hs : s ⊆ S) (ht : t ⊆ S)
    (hu : 1 ≤ u) (huM : u ≤ M) (hv : 1 ≤ v) (hvM : v ≤ M) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hbig : ∀ p ∈ S, 2 * M ≤ p ∧ 2 * D ≤ p ∧ 2 * (M * L ^ S.card) ≤ p)
    (hmesh : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → D ≤ |q - p| ∧ |q - p| ≤ L)
    (hne : u ≠ v ∨ s ≠ t) : D ^ s.card ≤ |u * (∏ q ∈ s, q) - v * (∏ q ∈ t, q)| := by
  by_cases hsub : t ⊆ s
  · by_cases heq : s = t
    · subst t
      have huv : u ≠ v := hne.resolve_right (not_not.mpr rfl)
      have hd : 1 ≤ |u - v| := by
        have h := abs_pos.mpr (sub_ne_zero.mpr huv)
        omega
      have hs' := Finset.prod_le_prod₀ (s := s) (f := fun _ ↦ D) (fun _ _ ↦ by omega)
        (fun q h ↦ (show D ≤ q by linarith [(hbig q (hs h)).2.1]))
      simp only [Finset.prod_const] at hs'
      rw [← sub_mul, abs_mul]
      have hprod : 0 ≤ ∏ q ∈ s, q := (pow_nonneg (show 0 ≤ D by omega) _).trans hs'
      rw [abs_of_nonneg hprod]
      exact hs'.trans (by simpa using mul_le_mul_of_nonneg_right hd hprod)
    · exact nested_gap (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩) hu hv hD
        (fun q h ↦ ⟨(by linarith [(hbig q (hs h)).1]), (hbig q (hs h)).2.1⟩)
  · obtain ⟨p, hpt, hps⟩ := Finset.not_subset.mp hsub
    have hdiv : p ∣ v * (∏ q ∈ t, q) :=
      (Finset.dvd_prod_of_mem (fun q : ℤ ↦ q) hpt).trans (dvd_mul_left _ _)
    have hsize := pow_le_pow_right₀ hL (Finset.card_le_card hs)
    have hb := mul_le_mul huM hsize (pow_nonneg (show 0 ≤ L by omega) _) (show 0 ≤ M by omega)
    have hbound : 2 * (u * L ^ s.card) ≤ p := by linarith [(hbig p (ht hpt)).2.2]
    have hpq (q) (hq : q ∈ s) := hmesh p (ht hpt) q (hs hq) (by rintro rfl; exact hps hq)
    have hh := scaled_power_gap s hdiv (show 0 < u by omega) (show 0 ≤ D by omega)
      (fun q h ↦ (hpq q h).2) (fun q h ↦ (hpq q h).1) hbound
    exact (by simpa using mul_le_mul_of_nonneg_right hu (pow_nonneg (show 0 ≤ D by omega) s.card) :
      D ^ s.card ≤ u * D ^ s.card).trans hh

/-- Total reciprocal-gap allowance over all nonempty subsets of a block. -/
public theorem block_allowance {ι : Type*} [DecidableEq ι] (S : Finset ι) (D : ℝ) :
    (∑ t ∈ S.powerset.erase ∅, (D ^ t.card)⁻¹) = (1 + D⁻¹) ^ S.card - 1 := by
  have h := Finset.prod_one_add (f := fun _ : ι ↦ D⁻¹) S
  simp only [Finset.prod_const, inv_pow] at h
  have he : (∅ : Finset ι) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hx := Finset.sum_erase_add (s := S.powerset) (f := fun t ↦ (D ^ t.card)⁻¹) he
  simp only [Finset.card_empty, pow_zero, inv_one] at hx
  linarith

end MathlibExt.NumberTheory.ReciprocalDivisorGaps
