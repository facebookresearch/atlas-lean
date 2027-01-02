/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The short - vector argument adapts the prime - norm pigeonhole argument in
`MathlibExt/NumberTheory/EisensteinNormRepresentations.lean`. The two-root count adapts
the simple - root argument in
`MathlibExt/NumberTheory/QuadraticForms/SquareRootsOfDiscriminantCount.lean`.
Both files: Copyright (c) Meta Platforms, Inc. and affiliates, Apache License 2.0.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Reducibility of the quadratic with coefficients in arithmetic progression

The two cross - products in a linear factorization are positive integers `x, y` with
`x + y = a + d` and `x² + xy + y² = d²`. Ordered primitive positive representations of
`d²` correspond to the roots of `r² + r + 1` modulo `d²`: the congruence is `x = r y`.
An elementary lattice pigeonhole argument supplies one representative in the positive sector.
Interchanging the two coordinates identifies exactly the representations giving the same `a`.
-/

open Polynomial

namespace MetaMathlibExt

private noncomputable abbrev poly (a d : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i)

private lemma poly_expand (a d : ℕ) : poly a d =
    C (a : ℤ) * X ^ 2 + C ((a : ℤ) + d) * X + C ((a : ℤ) + 2 * d) := by
  simp [poly, Finset.sum_range_succ]

private lemma poly_coeff (a d : ℕ) : (poly a d).coeff 2 = a ∧
    (poly a d).coeff 1 = (a : ℤ) + d ∧ (poly a d).coeff 0 = (a : ℤ) + 2 * d := by
  simp [poly, Finset.sum_range_succ]

private lemma poly_degree {a d : ℕ} (ha : 0 < a) : (poly a d).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le 2 i)
  · rw [(poly_coeff a d).1]; exact_mod_cast ha.ne'

private abbrev normE {R : Type*} [CommSemiring R] (x y : R) := x ^ 2 + x * y + y ^ 2

private lemma poly_criterion {a d : ℕ} (ha : 0 < a) (hc : a.Coprime d) :
    ¬ Irreducible (poly a d) ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = a + d ∧ normE x y = d ^ 2 := by
  have hdg := poly_degree (d := d) ha
  obtain ⟨h2, h1, h0⟩ := poly_coeff a d
  have hn : poly a d ≠ 0 := fun h ↦ by simp [h] at hdg
  constructor
  · intro h
    obtain ⟨g, j, he, hg, hj⟩ : ∃ g j, poly a d = g * j ∧ ¬ IsUnit g ∧ ¬ IsUnit j := by
      by_contra! hfac
      exact h ⟨not_isUnit_of_natDegree_pos _ (by omega), fun g j he ↦ by
        by_cases hu : IsUnit g
        · exact Or.inl hu
        · exact Or.inr (hfac g j he hu)⟩
    have constUnit (q : ℤ[X]) (hq : q ∣ poly a d) (hq0 : q.natDegree = 0) : IsUnit q := by
      rw [eq_C_of_natDegree_eq_zero hq0] at hq ⊢
      have hdiv := (C_dvd_iff_dvd_coeff _ _).1 hq
      have hca := hdiv 2; rw [h2] at hca
      have hcad := hdiv 1; rw [h1] at hcad
      exact isUnit_C.2 (hc.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca))
    have hn' : g * j ≠ 0 := he ▸ hn
    have hs := natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')
    rw [← he, hdg] at hs
    have hg1 : g.natDegree = 1 := by
      have g0 := mt (constUnit g (he ▸ dvd_mul_right _ _)) hg
      have j0 := mt (constUnit j (he ▸ dvd_mul_left _ _)) hj
      omega
    have hj1 : j.natDegree = 1 := by omega
    let x := g.coeff 1 * j.coeff 0
    let y := g.coeff 0 * j.coeff 1
    have hs1 : x + y = (a : ℤ) + d := by
      rw [← h1, he, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, x, y, add_comm]
    have hl : g.coeff 1 * j.coeff 1 = (a : ℤ) := by
      rw [show g.coeff 1 = g.leadingCoeff by simp [leadingCoeff, hg1],
        show j.coeff 1 = j.leadingCoeff by simp [leadingCoeff, hj1]]
      rw [← leadingCoeff_mul, ← he, leadingCoeff, hdg, h2]
    have ht : g.coeff 0 * j.coeff 0 = (a : ℤ) + 2 * d := by rw [← h0, he, mul_coeff_zero]
    have hm : x * y = (a : ℤ) * (a + 2 * d) := calc
      _ = (g.coeff 1 * j.coeff 1) * (g.coeff 0 * j.coeff 0) := by dsimp [x, y]; ring
      _ = _ := by rw [hl, ht]
    have hmpos : 0 < x * y := by rw [hm]; positivity
    obtain ⟨hx, hy⟩ : 0 < x ∧ 0 < y := (mul_pos_iff.mp hmpos).resolve_right (by omega)
    refine ⟨x.toNat, y.toNat, by omega, by omega, by omega, ?_⟩
    have hz : normE x y = (d : ℤ) ^ 2 := by
      dsimp [normE]; linear_combination (x + y + (a + d)) * hs1 - hm
    dsimp [normE]; zify
    simpa [normE, Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le] using hz
  · rintro ⟨x, y, _, _, hs, he⟩ hi
    have hs' : (x : ℤ) + y = (a : ℤ) + d := by exact_mod_cast hs
    have he' : normE (x : ℤ) y = (d : ℤ) ^ 2 := by
      dsimp [normE] at he ⊢; exact_mod_cast he
    have hm : (x : ℤ) * y = a * ((a : ℤ) + 2 * d) := by
      dsimp [normE] at he'; linear_combination (x + y + (a + d : ℤ)) * hs' - he'
    let L (z : ℕ) : ℤ[X] := C (a : ℤ) * X + C (z : ℤ)
    have hf : L x * L y = C (a : ℤ) * poly a d := by
      rw [poly_expand]; dsimp [L]
      have hS := congrArg (C (R := ℤ)) hs'; have hM := congrArg (C (R := ℤ)) hm
      simp only [map_add, map_mul, map_ofNat] at hS hM ⊢
      linear_combination C (a : ℤ) * X * hS + hM
    have hnd (z : ℕ) : ¬ poly a d ∣ L z := by
      intro hdiv
      have hcoeff : (L z).coeff 1 = a := by simp [L]
      have hne : L z ≠ 0 := fun h ↦ by simp [h] at hcoeff; omega
      have hle := natDegree_le_of_dvd hdiv hne
      have hdeg : (L z).natDegree ≤ 1 := natDegree_add_le_of_degree_le
        (by simpa using natDegree_C_mul_X_pow_le (R := ℤ) (a : ℤ) 1) (by simp)
      omega
    exact (hi.prime.dvd_mul.mp (hf ▸ dvd_mul_left _ _)).elim (hnd x) (hnd y)

private abbrev Good (d : ℕ) := {a : ℕ // 0 < a ∧ a.Coprime d ∧ ¬ Irreducible (poly a d)}
private abbrev Pts (d : ℕ) := {u : ℕ × ℕ // 0 < u.1 ∧ 0 < u.2 ∧
    normE u.1 u.2 = d ^ 2 ∧ u.2.Coprime d}
private abbrev Roots (n : ℕ) := {r : ZMod n // r ^ 2 + r + 1 = 0}

-- Coprimality is unchanged if either coordinate, or their sum, is used.
private lemma coord_coprime {x y d : ℕ} (h : normE x y = d ^ 2) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ d) : (p ∣ x ↔ p ∣ y) ∧ (p ∣ x + y ↔ p ∣ y) := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd
  have he := congrArg (fun t : ℕ ↦ (t : ZMod p)) h
  simp only [normE, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, hz,
    zero_pow (by decide : 2 ≠ 0)] at he
  have zero (u : ZMod p) (hu : u ^ 2 = 0) : u = 0 := by simpa using hu
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  have hxy : (x : ZMod p) = 0 ↔ (y : ZMod p) = 0 :=
    ⟨fun hx ↦ by simpa [hx] using he, fun hy ↦ by simpa [hy] using he⟩
  refine ⟨hxy, fun hs ↦ zero _ ?_, fun hy ↦ by simp [hy, hxy.2 hy]⟩
  linear_combination he - (x : ZMod p) * hs

private lemma sum_cop {x y d : ℕ} (h : normE x y = d ^ 2) :
    (x + y).Coprime d ↔ y.Coprime d := by
  contrapose!; simp only [Nat.Prime.not_coprime_iff_dvd]
  exact ⟨fun ⟨p, hp, hs, hd⟩ ↦ ⟨p, hp, (coord_coprime h hp hd).2.1 hs, hd⟩,
    fun ⟨p, hp, hy, hd⟩ ↦ ⟨p, hp, (coord_coprime h hp hd).2.2 hy, hd⟩⟩

private lemma pt_swap {x y d : ℕ} (h : normE x y = d ^ 2) (hc : y.Coprime d) : x.Coprime d := by
  by_contra hn
  obtain ⟨p, hp, hx, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, (coord_coprime h hp hd).1.1 hx, hd⟩ hc

private lemma pt_distinct {x y d : ℕ} (h : normE x y = d ^ 2) (hc : y.Coprime d) :
    x ≠ y := by
  rintro rfl
  have h3 : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ d ^ 2 from
    ⟨x ^ 2, by dsimp [normE] at h; nlinarith⟩)
  obtain ⟨k, hk⟩ := h3
  have hx3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 from
    ⟨k ^ 2, by rw [hk] at h; dsimp [normE] at h; nlinarith⟩)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, hx3, ⟨k, hk⟩⟩ hc

-- Swapping the two coordinates preserves the sum and is the only possible ambiguity.
private lemma pts_card (d : ℕ) : Nat.card (Pts d) = Nat.card (Good d) * 2 := by
  classical
  let go (u : Pts d) : Good d × Bool := by
    obtain ⟨⟨x, y⟩, hx, hy, h, hc⟩ := u
    have hlt : d < x + y := by dsimp [normE] at h; nlinarith [Nat.mul_pos hx hy]
    have hs : x + y = (x + y - d) + d := by omega
    have hcop : (x + y - d).Coprime d := by
      have H := (sum_cop h).2 hc
      rw [hs] at H
      simpa using H
    exact (⟨x + y - d, by omega, hcop, (poly_criterion (by omega) hcop).2
      ⟨x, y, hx, hy, hs, h⟩⟩, decide (x < y))
  have inj : Function.Injective go := by
    rintro ⟨⟨x, y⟩, hx, hy, h, hc⟩ ⟨⟨z, w⟩, hz, hw, h', hc'⟩ he
    have H := congrArg (fun t : Good d × Bool ↦ t.1.val) he
    change x + y - d = z + w - d at H
    have B := congrArg Prod.snd he
    change decide (x < y) = decide (z < w) at B
    have b : x < y ↔ z < w := by simpa using B
    dsimp [normE] at h h'
    have hlt : d < x + y := by nlinarith [Nat.mul_pos hx hy]
    have hlt' : d < z + w := by nlinarith [Nat.mul_pos hz hw]
    have hs : (x : ℤ) + y = z + w := by omega
    have hn : normE (x : ℤ) y = normE (z : ℤ) w := by
      dsimp [normE]; exact_mod_cast h.trans h'.symm
    have hf : ((x : ℤ) - z) * (x - w) = 0 := by
      dsimp [normE] at hn; linear_combination hn - (y + z + w : ℤ) * hs
    rcases mul_eq_zero.mp hf with eq | eq <;>
      apply Subtype.ext <;> apply Prod.ext <;> dsimp <;> omega
  have surj : Function.Surjective go := by
    rintro ⟨⟨a, ha, hc, h⟩, b⟩
    obtain ⟨x, y, hx, hy, hs, he⟩ := (poly_criterion ha hc).1 h
    have hc' : y.Coprime d := (sum_cop he).1 (by simpa [hs] using hc)
    have hne := pt_distinct he hc'
    have hrev : normE y x = d ^ 2 := by rw [← he]; dsimp [normE]; ring
    let u : Pts d := ⟨(x, y), hx, hy, he, hc'⟩
    let v : Pts d := ⟨(y, x), hy, hx, hrev, pt_swap he hc'⟩
    cases b <;> by_cases hl : x < y
    · exact ⟨v, Prod.ext (Subtype.ext (show y + x - d = a by omega))
        (show decide (y < x) = false by simp [show ¬ y < x by omega])⟩
    · exact ⟨u, Prod.ext (Subtype.ext (show x + y - d = a by omega))
        (show decide (x < y) = false by simp [hl])⟩
    · exact ⟨u, Prod.ext (Subtype.ext (show x + y - d = a by omega))
        (show decide (x < y) = true by simp [hl])⟩
    · exact ⟨v, Prod.ext (Subtype.ext (show y + x - d = a by omega))
        (show decide (y < x) = true by simp [show y < x by omega])⟩
  rw [Nat.card_congr (Equiv.ofBijective go ⟨inj, surj⟩), Nat.card_prod]
  simp

private abbrev Rel {d : ℕ} (r : ZMod (d ^ 2)) (u : Pts d) : Prop :=
  (u.val.1 : ZMod (d ^ 2)) = r * u.val.2

private lemma root_for_pt {d : ℕ} (u : Pts d) : ∃! r : Roots (d ^ 2), Rel r.val u := by
  obtain ⟨⟨x, y⟩, hx, hy, h, hc⟩ := u
  let v := ZMod.unitOfCoprime y (hc.pow_right 2)
  have hv : (v : ZMod (d ^ 2)) = y := ZMod.coe_unitOfCoprime ..
  let r : ZMod (d ^ 2) := x * (v⁻¹ : (ZMod (d ^ 2))ˣ)
  have hr : r * y = x := by rw [← hv]; simp [r, mul_assoc]
  have cancel (s t : ZMod (d ^ 2))
      (h : s * (y : ZMod (d ^ 2)) = t * (y : ZMod (d ^ 2))) : s = t := by
    rw [← hv] at h
    simpa [mul_assoc] using congrArg (· * (↑v⁻¹ : ZMod (d ^ 2))) h
  have he : normE (x : ZMod (d ^ 2)) y = 0 := by
    have h' := congrArg (fun z : ℕ ↦ (z : ZMod (d ^ 2))) h
    have hz : ((d ^ 2 : ℕ) : ZMod (d ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff ..).2 dvd_rfl
    rw [hz] at h'; simpa [normE] using h'
  have hr0 : r ^ 2 + r + 1 = 0 := by
    apply cancel; apply cancel
    rw [← hr] at he; dsimp [normE] at he; linear_combination he
  refine ⟨⟨r, hr0⟩, hr.symm, fun z hz ↦ Subtype.ext (cancel _ _ ?_)⟩
  exact (show (x : ZMod (d ^ 2)) = z.val * y from hz).symm.trans hr.symm

-- The determinant of two positive representatives of the same residue is divisible by d²,
-- but both of its products are strictly less than d².
private lemma unique_pt {d : ℕ} {r : ZMod (d ^ 2)} (u v : Pts d)
    (hu : Rel r u) (hv : Rel r v) : u = v := by
  obtain ⟨⟨x, y⟩, hx, hy, he, _⟩ := u
  obtain ⟨⟨z, w⟩, hz, hw, hf, _⟩ := v
  change (x : ZMod (d ^ 2)) = r * y at hu
  change (z : ZMod (d ^ 2)) = r * w at hv
  have hc : ((x * w : ℕ) : ZMod (d ^ 2)) = ((z * y : ℕ) : ZMod (d ^ 2)) := by
    push_cast; rw [hu, hv]; ring
  dsimp [normE] at he hf
  have hxd : x < d := by nlinarith [Nat.mul_pos hx hy]
  have hyd : y < d := by nlinarith [Nat.mul_pos hx hy]
  have hzd : z < d := by nlinarith [Nat.mul_pos hz hw]
  have hwd : w < d := by nlinarith [Nat.mul_pos hz hw]
  have det : x * w = z * y := by
    have : NeZero (d ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
    have h' := congrArg ZMod.val hc
    rwa [ZMod.val_cast_of_lt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_le hxd hwd.le (by omega)),
      ZMod.val_cast_of_lt (by
        rw [sq]; exact Nat.mul_lt_mul_of_lt_of_le hzd hyd.le (by omega))] at h'
  have key : x = z := by
    rcases lt_trichotomy x z with h | h | h
    · have h' : w < y := by by_contra! hh; nlinarith [Nat.mul_le_mul h.le hh]
      nlinarith [Nat.mul_lt_mul_of_lt_of_le h h'.le hy]
    · exact h
    · have h' : y < w := by by_contra! hh; nlinarith [Nat.mul_le_mul h.le hh]
      nlinarith [Nat.mul_lt_mul_of_lt_of_le h h'.le hw]
  subst z
  have : w = y := Nat.eq_of_mul_eq_mul_left hx det
  subst w; rfl

private abbrev cyc {R : Type*} [CommSemiring R] (r : R) := r ^ 2 + r + 1

private lemma sector {n : ℕ} (r : ZMod n) (hr : cyc r = 0) (x y : ℤ)
    (h : (x : ZMod n) = r * y) : ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
      normE u v = normE x y ∧ (u : ZMod n) = r * v := by
  have rot : ∀ s t : ℤ, (s : ZMod n) = r * t → ((-t : ℤ) : ZMod n) = r * (s + t : ℤ) := by
    intro s t hst; push_cast; rw [hst]; dsimp [cyc] at hr; linear_combination - (t : ZMod n) * hr
  have step {s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : normE s t = normE x y)
      (hrel : (s : ZMod n) = r * t) : ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
        normE u v = normE x y ∧ (u : ZMod n) = r * v := ⟨s, t, hs, ht, he, hrel⟩
  have h1 := rot x y h
  have h2 : ((-(x + y) : ℤ) : ZMod n) = r * x := by simpa using rot (-y) (x + y) h1
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hs : 0 ≤ x + y
  all_goals first
    | exact step (s := x) (t := y) (by omega) (by omega) rfl h
    | exact step (s := -y) (t := x + y) (by omega) (by omega) (by dsimp [normE]; ring) h1
    | exact step (s := -(x + y)) (t := x) (by omega) (by omega) (by dsimp [normE]; ring) h2
    | exact step (s := -x) (t := -y) (by omega) (by omega) (by dsimp [normE]; ring)
        (by push_cast; linear_combination - h)
    | exact step (s := y) (t := -(x + y)) (by omega) (by omega) (by dsimp [normE]; ring)
        (by push_cast at h1 ⊢; linear_combination - h1)
    | exact step (s := x + y) (t := -x) (by omega) (by omega) (by dsimp [normE]; ring)
        (by push_cast at h2 ⊢; linear_combination - h2)

-- A (d+1)-by-d box has two points in the same residue. Their difference has norm
-- strictly between zero and 3 d², divisible by d²; an even norm is divisible by four.
private lemma short_vector {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) (r : Roots (d ^ 2)) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ normE u v = (d : ℤ) ^ 2 ∧
      (u : ZMod (d ^ 2)) = r.val * (v : ZMod (d ^ 2)) := by
  have : NeZero (d ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  let f (z : Fin (d + 1) × Fin d) : ZMod (d ^ 2) := z.1.val - r.val * z.2.val
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp [Fintype.card_prod, ZMod.card]; nlinarith)
  let x : ℤ := (a.1.val : ℤ) - b.1.val
  let y : ℤ := (a.2.val : ℤ) - b.2.val
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x, y] at hh <;> omega
  have hr : (x : ZMod (d ^ 2)) = r.val * y := by
    dsimp [x, y, f] at *; push_cast; linear_combination he
  have hdiv : ((d ^ 2 : ℕ) : ℤ) ∣ normE x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    dsimp [normE]; push_cast; rw [hr]; linear_combination (y : ZMod (d ^ 2)) ^ 2 * r.property
  obtain ⟨k, hk⟩ := hdiv
  push_cast at hk
  have hx : |x| ≤ (d : ℤ) := by
    apply abs_le.mpr; dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : |y| < (d : ℤ) := by
    apply abs_lt.mpr; dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hx2 := mul_self_le_mul_self (abs_nonneg x) hx
  have hy2 := mul_self_lt_mul_self (abs_nonneg y) hy
  rw [abs_mul_abs_self] at hx2 hy2
  have hpos : 0 < normE x y := by
    rcases hxy with H | H <;> dsimp [normE] <;> nlinarith [sq_pos_of_ne_zero H, sq_nonneg (x + y)]
  have hlt : normE x y < 3 * (d : ℤ) ^ 2 := by dsimp [normE]; nlinarith [sq_nonneg (x - y)]
  have hd' : 0 < (d : ℤ) ^ 2 := by positivity
  have hk0 : 0 < k := pos_of_mul_pos_right (hk ▸ hpos) hd'.le
  have hk3 : k < 3 := by apply lt_of_mul_lt_mul_left (a := (d : ℤ) ^ 2) _ hd'.le; linarith
  have hk2 : k ≠ 2 := by
    rintro rfl
    have h4 := congrArg (Int.castRingHom (ZMod 4)) hk
    obtain ⟨j, hj⟩ := ho
    have hd4 : (d : ZMod 4) ^ 2 * 2 = 2 := by
      rw [hj]; push_cast; exact (show ∀ t : ZMod 4, (2 * t + 1) ^ 2 * 2 = 2 by decide) _
    exact (show ∀ a b : ZMod 4, normE a b ≠ 2 by decide) x y (by simpa [normE, hd4] using h4)
  have hnorm : normE x y = (d : ℤ) ^ 2 := by simpa [show k = 1 by omega] using hk
  obtain ⟨u, v, hu, hv, hn, hr'⟩ := sector r.val r.property x y hr
  exact ⟨u, v, hu, hv, hn.trans hnorm, hr'⟩

private lemma point_for_root {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) (r : Roots (d ^ 2)) :
    ∃ u : Pts d, Rel r.val u := by
  obtain ⟨x, y, hx, hy, hn, hrel⟩ := short_vector hd ho r
  obtain ⟨R, hR⟩ := ZMod.intCast_surjective r.val
  have hr : ((d ^ 2 : ℕ) : ℤ) ∣ cyc R := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
    simp [cyc, hR, r.property])
  have hl : ((d ^ 2 : ℕ) : ℤ) ∣ x - R * y := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
    push_cast; rw [hR, hrel, sub_self])
  obtain ⟨s, hs⟩ := hr; obtain ⟨t, ht⟩ := hl
  push_cast at hs ht
  have he : x = R * y + (d : ℤ) ^ 2 * t := by linarith
  -- Substitution into the norm and cancellation of d² gives a Bézout identity.
  have bez : y * (s * y + (2 * R + 1) * t) + (d : ℤ) ^ 2 * t ^ 2 = 1 := by
    apply mul_left_cancel₀ (a := (d : ℤ) ^ 2) (by positivity)
    rw [mul_one]; calc
      _ = normE (R * y + (d : ℤ) ^ 2 * t) y := by
        dsimp [cyc, normE] at hs ⊢; linear_combination - y ^ 2 * hs
      _ = _ := by rw [← he, hn]
  have hycop : y.toNat.Coprime d := by
    by_contra hbad
    obtain ⟨p, hp, hpy, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have : Fact p.Prime := ⟨hp⟩
    have hpy' : (y : ZMod p) = 0 := by
      have H := (ZMod.natCast_eq_zero_iff ..).2 hpy
      rwa [← Int.toNat_of_nonneg hy, Int.cast_natCast]
    have hpd' := (ZMod.natCast_eq_zero_iff ..).2 hpd
    have H := congrArg (Int.castRingHom (ZMod p)) bez
    simp [hpy', hpd'] at H
  have hnat : normE x.toNat y.toNat = d ^ 2 := by
    dsimp [normE]; zify
    simpa [normE, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] using hn
  have ypos : 0 < y.toNat := by by_contra! H; simp [show y.toNat = 0 by omega] at hycop; omega
  have xpos : 0 < x.toNat := by
    have hc := pt_swap hnat hycop
    by_contra! H; simp [show x.toNat = 0 by omega] at hc; omega
  refine ⟨⟨(x.toNat, y.toNat), xpos, ypos, hnat, hycop⟩, ?_⟩
  change (x.toNat : ZMod (d ^ 2)) = r.val * y.toNat
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hx, ← Int.cast_natCast (R := ZMod (d ^ 2)) y.toNat,
    Int.toNat_of_nonneg hy]
  exact hrel

private lemma count_points {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) :
    Nat.card (Pts d) = Nat.card (Roots (d ^ 2)) := by
  classical
  choose f hf using fun u : Pts d ↦ (root_for_pt u).exists
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro u v he; exact unique_pt u v (hf u) (he ▸ hf v)
  · intro r; obtain ⟨u, hu⟩ := point_for_root hd ho r
    exact ⟨u, (root_for_pt u).unique (hf u) hu⟩

private lemma prime_root {p : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) : Nonempty (Roots p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega)
  have hne : (g : ZMod p) ≠ 1 := by
    intro h; have he : g = 1 := Units.ext h; simp [he] at hg
  have h3 : (g : ZMod p) ^ 3 = 1 := by
    have H := pow_orderOf_eq_one g; rw [hg] at H
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val H
  exact ⟨⟨g, (mul_eq_zero.mp (show ((g : ZMod p) - 1) * cyc (g : ZMod p) = 0 by
    dsimp [cyc]; linear_combination h3)).resolve_left (sub_ne_zero.mpr hne)⟩⟩

private lemma simple_root {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {k : ℕ} (hk : 0 < k)
    {r : ℤ} (hr : (p : ℤ) ^ k ∣ cyc r) : ¬ (p : ℤ) ∣ 2 * r + 1 := by
  intro hd
  have h1 := (dvd_pow_self (p : ℤ) hk.ne').trans hr
  have h3 : (p : ℤ) ∣ 3 := by
    convert dvd_sub (dvd_mul_of_dvd_right h1 4) (dvd_pow hd two_ne_zero) using 1
    dsimp [cyc]; ring
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast h3))

-- Correct a root modulo p^k using an inverse of its derivative modulo p.
private lemma lift_root {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) (k : ℕ) (hk : 0 < k) :
    ∃ r : ℤ, (p : ℤ) ^ k ∣ cyc r := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      obtain ⟨r⟩ := prime_root hp h1
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective r.val
      exact ⟨z, by simpa only [zero_add, pow_one] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (show ((cyc z : ℤ) : ZMod p) = 0 by
          simp [cyc, hz, r.property])⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      have hsimple := simple_root hp (by omega) (by omega : 0 < k) hr
      have hu : IsCoprime (p : ℤ) (2 * r + 1) :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hsimple
      obtain ⟨u, v, huv⟩ := hu
      obtain ⟨t, ht⟩ := hr
      obtain ⟨j, hj⟩ := dvd_pow_self (p : ℤ) hk0
      refine ⟨r - v * cyc r, (u * t + v ^ 2 * t ^ 2 * j), ?_⟩
      rw [pow_succ]; dsimp [cyc] at *
      calc
        _ = cyc r * (1 - v * (2 * r + 1) + v ^ 2 * cyc r) := by dsimp [cyc]; ring
        _ = _ := by
          rw [show 1 - v * (2 * r + 1) = u * p by linarith]; dsimp [cyc]; rw [ht, hj]; ring

private lemma root_count_pp {p k : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) (hk : 0 < k) :
    Nat.card (Roots (p ^ k)) = 2 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨r, hr⟩ := lift_root hp h1 k hk
  have hsimple := simple_root hp (by omega) hk hr
  have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ hk.ne'
  have prime := Nat.prime_iff_prime_int.mp hp
  have sol (z : ℤ) : (p : ℤ) ^ k ∣ cyc z ↔ cyc (z : ZMod (p ^ k)) = 0 := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [cyc]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_two]
  refine ⟨(r : ZMod (p ^ k)), ((-r - 1 : ℤ) : ZMod (p ^ k)), ?_, ?_⟩
  · intro he
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at he
    apply hsimple; convert hpk.trans (dvd_neg.2 he) using 1; ring
  · ext z
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    change cyc (z : ZMod (p ^ k)) = 0 ↔ _
    rw [← sol, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub,
      Nat.cast_pow]
    constructor
    · intro hz
      have hprod : (p : ℤ) ^ k ∣ (r - z) * (-r - 1 - z) := by
        convert dvd_sub hz hr using 1; dsimp [cyc]; ring
      by_cases hdiv : (p : ℤ) ∣ r - z
      · left
        have hnd : ¬ (p : ℤ) ∣ -r - 1 - z := fun hh ↦ hsimple (by
          convert dvd_sub hdiv hh using 1; ring)
        exact ((prime.coprime_iff_not_dvd.2 hnd).pow_left).dvd_of_dvd_mul_right hprod
      · right; exact ((prime.coprime_iff_not_dvd.2 hdiv).pow_left).dvd_of_dvd_mul_left hprod
    · rintro (hz | hz)
      · convert dvd_add hr (dvd_mul_of_dvd_left hz (-r - 1 - z)) using 1; dsimp [cyc]; ring
      · convert dvd_add hr (dvd_mul_of_dvd_right hz (r - z)) using 1; dsimp [cyc]; ring

private lemma root_count_mul {m n : ℕ} (hc : m.Coprime n) :
    Nat.card (Roots (m * n)) = Nat.card (Roots m) * Nat.card (Roots n) := by
  let e := ZMod.chineseRemainder hc
  have h (x : ZMod (m * n)) : cyc x = 0 ↔ cyc (e x).1 = 0 ∧ cyc (e x).2 = 0 := by
    rw [← map_eq_zero_iff e e.injective, Prod.ext_iff]
    simp [cyc]
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact (e.toEquiv.subtypeEquiv (q := fun y ↦ cyc y.1 = 0 ∧ cyc y.2 = 0) h).trans
    (Equiv.subtypeProdEquivProd (p := fun x ↦ cyc x = 0) (q := fun x ↦ cyc x = 0))

private abbrev Split (d : ℕ) := ∀ p ∈ d.primeFactors, p % 3 = 1

private lemma root_count {d : ℕ} (hd : 0 < d) (h : Split d) :
    Nat.card (Roots (d ^ 2)) = 2 ^ d.primeFactors.card := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have : Unique (Roots 1) := ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp
  | prime_pow p k hp hk =>
    have hf := Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp
    have hp1 := h p (by simp [hf])
    rw [hf, Finset.card_singleton, pow_one, ← pow_mul]
    exact root_count_pp hp hp1 (by omega)
  | coprime a b ha hb hc ia ib =>
    have hf := hc.primeFactors_mul
    have ha' := ia (by omega) (fun p hp ↦ h p (hf ▸ Finset.mem_union_left _ hp))
    have hb' := ib (by omega) (fun p hp ↦ h p (hf ▸ Finset.mem_union_right _ hp))
    rw [mul_pow, root_count_mul ((hc.pow_left _).pow_right _), ha', hb', hf,
      Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]

private lemma split_of_root {d : ℕ} (r : Roots (d ^ 2)) : Split d := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective r.val
  have hdiv : ((d ^ 2 : ℕ) : ℤ) ∣ cyc z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
    simp [cyc, hz, r.property])
  intro p hp
  obtain ⟨hprime, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  have hd : (p : ℤ) ∣ d := by exact_mod_cast hpd
  have hpz : (p : ℤ) ^ 2 ∣ cyc z := (pow_dvd_pow_of_dvd hd 2).trans (by simpa using hdiv)
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h9 : (9 : ℤ) ∣ cyc z := by norm_num at hpz; exact hpz
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).2 h9
    exact (show ∀ s : ZMod 9, cyc s ≠ 0 by decide) z (by simpa [cyc] using he)
  have : Fact p.Prime := ⟨hprime⟩
  have hr : cyc (z : ZMod p) = 0 := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((dvd_pow_self _ two_ne_zero).trans hpz)
    simpa [cyc] using h'
  have h3 : (z : ZMod p) ^ 3 = 1 := by dsimp [cyc] at hr; linear_combination ((z : ZMod p) - 1) * hr
  have h1 : (z : ZMod p) ≠ 1 := by
    intro h
    have hh : ((3 : ℕ) : ZMod p) = 0 := by
      dsimp [cyc] at hr; rw [h] at hr; linear_combination hr
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).1
      ((ZMod.natCast_eq_zero_iff ..).1 hh))
  have horder : orderOf (z : ZMod p) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3)).resolve_left
      (fun H ↦ h1 (orderOf_eq_one_iff.mp H))
  have hh := ZMod.orderOf_dvd_card_sub_one (a := (z : ZMod p)) (by rintro H; simp [H] at h3)
  rw [horder] at hh; have := hprime.two_le; omega

/-- **Reducible quadratics with coefficients in an arithmetic progression.** Let $d \ge 2$ be an
integer and, for a positive integer $a$, let $A_2(x) = ax^2 + (a + d)x + (a + 2d)$ in
$\mathbb{Z}[x]$. There is a positive integer $a$ coprime to $d$ for which $A_2$ is not
irreducible in $\mathbb{Z}[x]$ if and only if every prime divisor of $d$ is congruent to $1$
modulo $3$. In that case the number of positive integers $a$ coprime to $d$ for which $A_2$ is
not irreducible is exactly $2^{n-1}$, where $n$ is the number of distinct prime divisors of $d$.

Both hypotheses matter: without coprimality, $a = d = 7$ gives $A_2(x) = 7(x^2 + 2x + 3)$, which
is not irreducible in $\mathbb{Z}[x]$; and for $d = 1$ the prime condition holds vacuously while
$A_2$ is irreducible for every $a \ge 1$, its discriminant $-3a^2 - 6a + 1$ being negative.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 3
(`integers-2026-A92-thm-3`). -/
public theorem arithProgPoly_two_reducible_iff {d : ℕ} (hd : 2 ≤ d) :
    ((∃ a : ℕ, 0 < a ∧ Nat.Coprime a d ∧
        ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i))) ↔
      ∀ p ∈ d.primeFactors, p % 3 = 1) ∧
    ((∀ p ∈ d.primeFactors, p % 3 = 1) →
      {a : ℕ | 0 < a ∧ Nat.Coprime a d ∧
        ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * d) * X ^ (2 - i))}.ncard =
        2 ^ (d.primeFactors.card - 1)) := by
  have forward {a : ℕ} (ha : 0 < a) (hc : a.Coprime d)
      (hn : ¬ Irreducible (poly a d)) : Split d := by
    obtain ⟨x, y, hx, hy, hs, he⟩ := (poly_criterion ha hc).1 hn
    have hyc : y.Coprime d := (sum_cop he).1 (by
      simpa [hs] using hc)
    obtain ⟨r, _⟩ := (root_for_pt (⟨(x, y), hx, hy, he, hyc⟩ : Pts d)).exists
    exact split_of_root r
  have count (hs : Split d) : Nat.card (Good d) = 2 ^ (d.primeFactors.card - 1) := by
    have ho : Odd d := by
      rw [Nat.odd_iff]; by_contra! h
      have h2 : 2 ∣ d := by omega
      have H := hs 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩); omega
    have hcard := pts_card d
    rw [count_points hd ho, root_count (by omega) hs] at hcard
    have hp := Nat.minFac_prime (by omega : d ≠ 1)
    have hnon : d.primeFactors.Nonempty :=
      ⟨d.minFac, Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, by omega⟩⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hnon).ne'
    rw [hk, pow_succ] at hcard
    simp only [hk, Nat.add_one_sub_one]; omega
  refine ⟨⟨fun ⟨a, ha, hc, hn⟩ ↦ forward ha hc hn, ?_⟩, fun hs ↦ ?_⟩
  · intro hs
    have H := count hs
    by_contra h
    have : IsEmpty (Good d) := ⟨fun ⟨a, ha, hc, hn⟩ ↦ h ⟨a, ha, hc, hn⟩⟩
    simp at H
    exact (pow_ne_zero _ (by decide : 2 ≠ 0)) H.symm
  · change Nat.card (Good d) = _
    exact count hs

end MetaMathlibExt
