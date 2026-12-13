/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib

/-! # The fourth moment of an incomplete Kloosterman sum -/

namespace MetaMathlibExt

open Finset
open scoped ComplexConjugate

private abbrev F (p : ℕ) :=
  ZMod p

private abbrev Q (p : ℕ) :=
  (F p × F p) × (F p × F p)

private def box {p : ℕ} (s : Finset (F p)) :=
  (s ×ˢ s) ×ˢ (s ×ˢ s)

private def delta {p : ℕ} (f : F p → F p) (q : Q p) :=
  f q.1.1 + f q.1.2 - f q.2.1 - f q.2.2

private abbrev E {p : ℕ} (s : Finset (F p)) (f : F p → F p) :=
  ((box s).filter fun q ↦ delta f q = 0).card

private abbrev both {p : ℕ} [Fact p.Prime] (s : Finset (F p)) :=
  ((box s).filter fun q ↦ delta id q = 0 ∧ delta Inv.inv q = 0).card

private noncomputable def mom {p : ℕ} [Fact p.Prime] (s : Finset (F p)) (a b : F p) : ℂ :=
  ∑ x ∈ s, ZMod.stdAddChar (a * x + b * x⁻¹)

private theorem expand {p : ℕ} [Fact p.Prime] (s : Finset (F p)) (a b : F p) :
    (‖mom s a b‖ ^ 4 : ℝ) =
      (∑ q ∈ box s, ZMod.stdAddChar (a * delta id q + b * delta Inv.inv q) : ℂ) := by
  let ψ := (ZMod.stdAddChar : AddChar (F p) ℂ)
  have neg (t : F p) : conj (ψ t) = ψ (-t) := by
    rw [ψ.map_neg_eq_inv]
    exact (Complex.inv_eq_conj (z := ψ t) (Circle.norm_coe (ZMod.toCircle t))).symm
  have term (q : Q p) :
    ZMod.stdAddChar (a * delta id q + b * delta Inv.inv q) =
      (ψ (a * q.1.1 + b * q.1.1⁻¹) * ψ (a * q.1.2 + b * q.1.2⁻¹)) *
        (conj (ψ (a * q.2.1 + b * q.2.1⁻¹)) * conj (ψ (a * q.2.2 + b * q.2.2⁻¹))) := by
    rw [neg, neg, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul];
    apply congrArg ψ; dsimp [delta]; ring
  simp only [term, box, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  change _ = (mom s a b * mom s a b) * (conj (mom s a b) * conj (mom s a b))
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ←
    Complex.mul_conj'];
  ring

private theorem ortho {p : ℕ} [Fact p.Prime] (t : F p) :
    ∑ a ∈ (univ.erase 0 : Finset (F p)), ZMod.stdAddChar (a * t) =
      (if t = 0 then (p : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F p)), zero_mul, AddChar.map_zero_eq_one,
    ZMod.card] at h
  push_cast at h; linear_combination h

private theorem spectral {p : ℕ} [Fact p.Prime] (s : Finset (F p)) :
    (∑ a ∈ (univ.erase 0 : Finset (F p)),
        ∑ b ∈ (univ.erase 0 : Finset (F p)), ‖mom s a b‖ ^ 4) =
      (p : ℝ) ^ 2 * both s - p * (E s id + E s Inv.inv) + s.card ^ 4 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp_rw [expand s]
  let u := (univ.erase 0 : Finset (F p))
  have swap (f : F p → F p → Q p → ℂ) :
    (∑ a ∈ u, ∑ b ∈ u, ∑ q ∈ box s, f a b q) = ∑ q ∈ box s, ∑ a ∈ u, ∑ b ∈ u, f a b q := by
    simp_rw [Finset.sum_comm (s := u) (t := box s)]
  have product (x y : F p) :
    (∑ a ∈ u, ∑ b ∈ u, ZMod.stdAddChar (a * x + b * y)) =
      ((if x = 0 then (p : ℂ) else 0) - 1) * ((if y = 0 then (p : ℂ) else 0) - 1) :=
    by simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, ortho, ortho]
  rw [swap]; simp_rw [product]
  have iden (q : Q p) :
    ((if delta id q = 0 then (p : ℂ) else 0) - 1) *
        ((if delta Inv.inv q = 0 then (p : ℂ) else 0) - 1) =
      (p : ℂ) ^ 2 * (if delta id q = 0 ∧ delta Inv.inv q = 0 then 1 else 0) -
          (p : ℂ) *
            ((if delta id q = 0 then 1 else 0) + (if delta Inv.inv q = 0 then 1 else 0)) +
        1 := by
    by_cases hx : delta id q = 0 <;> by_cases hy : delta Inv.inv q = 0 <;> simp [hx, hy] <;>
      ring
  simp_rw [iden];
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one, E, both, box,
    Finset.card_product];
  push_cast; ring

private def fiber {p : ℕ} [Fact p.Prime] (s : Finset (F p)) (x y : F p) :=
  (s ×ˢ s).filter fun t ↦ x + y = t.1 + t.2 ∧ x⁻¹ + y⁻¹ = t.1⁻¹ + t.2⁻¹

private theorem ordered {K : Type*} [Field K] {x y u v : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (nz : x + y ≠ 0) (h : x + y = u + v)
    (k : x⁻¹ + y⁻¹ = u⁻¹ + v⁻¹) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have prod : x * y = u * v := by
    apply mul_left_cancel₀ nz
    field_simp [hx, hy, hu, hv] at k
    linear_combination -k + (x * y) * h
  have E : (u - x) * (u - y) = 0 := by linear_combination u * (-h) + prod
  rcases mul_eq_zero.mp E with e | e
  · left; constructor; · linear_combination -e
    linear_combination h + e
  · right;
    constructor <;>
      first
      | linear_combination -e
      | linear_combination h + e

private theorem fibers {p : ℕ} [Fact p.Prime] (s : Finset (F p)) (hs : 0 ∉ s) (x y : F p)
    (hx : x ∈ s) (hy : y ∈ s) :
    (fiber s x y).card =
      if x + y = 0 then (s.filter fun a ↦ -a ∈ s).card else if x = y then 1 else 2 := by
  have nz (a : F p) (ha : a ∈ s) : a ≠ 0 := fun e ↦ hs (e ▸ ha)
  split_ifs with h e
  · have yy : y = -x := by linear_combination h
    apply card_bij (fun t _ ↦ t.1)
    · intro t ht; obtain ⟨hm, eq, _⟩ := mem_filter.mp ht; obtain ⟨h1, h2⟩ := mem_product.mp hm
      have t2 : -t.1 = t.2 := by linear_combination eq - h
      exact mem_filter.mpr ⟨h1, t2.symm ▸ h2⟩
    · rintro ⟨u, v⟩ h1 ⟨w, z⟩ h2 eq; obtain ⟨_, a, _⟩ := mem_filter.mp h1;
      obtain ⟨_, b, _⟩ := mem_filter.mp h2
      change u = w at eq; apply Prod.ext eq; change x + y = u + v at a;
      change x + y = w + z at b; linear_combination b - a - eq
    · intro u hu; obtain ⟨h1, h2⟩ := mem_filter.mp hu;
      refine ⟨(u, -u), mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, ?_⟩, rfl⟩
      simp [yy]
  · subst y;
    have eq : fiber s x x = {(x, x)} := by
      ext t; constructor
      · rintro ht; obtain ⟨hm, h1, h2⟩ := mem_filter.mp ht;
        obtain ⟨t1, t2⟩ := mem_product.mp hm
        rcases ordered (nz x hx) (nz x hx) (nz _ t1) (nz _ t2) h h1 h2 with H | H <;>
          simp [← H.1, ← H.2, Prod.ext_iff]
      · intro ht; obtain rfl := mem_singleton.mp ht;
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, rfl, rfl⟩
    rw [eq, card_singleton]
  · have eq : fiber s x y = {(x, y), (y, x)} := by
      ext t; constructor
      · intro ht; obtain ⟨hm, a, b⟩ := mem_filter.mp ht; obtain ⟨h1, h2⟩ := mem_product.mp hm
        rcases ordered (nz _ hx) (nz _ hy) (nz _ h1) (nz _ h2) h a b with H | H
        · exact mem_insert.mpr (Or.inl (Prod.ext H.1.symm H.2.symm))
        · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext H.2.symm H.1.symm))
      · intro ht; rcases mem_insert.mp ht with rfl | ht
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl, rfl⟩
        · obtain rfl := mem_singleton.mp ht;
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, add_comm _ _, add_comm _ _⟩
    rw [eq, card_pair (fun k ↦ e (congrArg Prod.fst k))]

private theorem countBoth {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (s : Finset (F p))
    (hs : 0 ∉ s) :
    let z := (s.filter fun x ↦ -x ∈ s).card
    (both s : ℤ) = 2 * (s.card : ℤ) ^ 2 - s.card - 2 * z + z ^ 2 := by
  intro z
  have n2 : (2 : F p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).not.mpr odd)
  have row (x : F p) (hx : x ∈ s) :
    (∑ y ∈ s, ((fiber s x y).card : ℤ)) =
      2 * s.card - 1 + (if -x ∈ s then (z : ℤ) - 2 else 0) := by
    have n : x ≠ -x := by
      intro e; apply hs; have t : 2 * x = 0 := by linear_combination e
      exact (mul_eq_zero.mp t).resolve_left n2 ▸ hx
    have pt (y : F p) (hy : y ∈ s) :
      ((fiber s x y).card : ℤ) =
        2 - (if y = x then 1 else 0) + (if y = -x then (z : ℤ) - 2 else 0) := by
      rw [fibers s hs x y hx hy];
      have E : x + y = 0 ↔ y = -x := by constructor <;> intro h <;> linear_combination h
      by_cases e : y = x <;> by_cases u : y = -x <;> simp_all [eq_comm, z]
    rw [sum_congr rfl pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'];
    simp [hx]; ring
  have e : both s = ∑ x ∈ s, ∑ y ∈ s, (fiber s x y).card := by
    simp only [both, box, Finset.card_filter, Finset.sum_product, delta, id_eq, sub_sub,
      sub_eq_zero, fiber]
  rw [e]; push_cast; rw [sum_congr rfl row];
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite];
  dsimp [z]; ring

/-- **The fourth moment of a seven-step Kloosterman segment modulo eleven**

For an odd prime $p$, put $e_p(t)=\exp(2\pi i t/p)$ and
$S_I(a,b)=\sum_{x\in I}e_p(ax+b/x)$ for a set of nonzero residues. Write $E(I)$ for
the number of ordered quadruples with equal pair sums,
$m=|I|$, and $z=|I\cap(-I)|$. The number of quadruples with equal pair sums and equal
reciprocal pair sums is $C=2m^2-m-2z+z^2$. Over the nonzero frequencies the fourth moment
is $\sum_{a,b\ne0}|S_I(a,b)|^4=p^2C-p(E(I)+E(I^{-1}))+m^4$. For $I=\{1,2,3,4,5,6,7\}$
in $\mathbb F_{11}$ the values are $C=99$, $E(I)=239$ and $E(I^{-1})=227$. The sum is
9254, or $9254/12100$ for the mean after dividing each sum by $\sqrt{11}$.

Source: Emmanuel Kowalski, [Arithmetic Randonnée](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf#page=109),
§6.2, pp. 104–105, (6.9). Keeping the two correction terms gives the finite identity here;
no limiting law is needed. -/
public theorem fourth_moment_of_a_seven_step_kloosterman_path_at_eleven :
    let totalMoment (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) :=
      ∑ a ∈ (univ.erase 0 : Finset (ZMod p)),
        ∑ b ∈ (univ.erase 0 : Finset (ZMod p)),
          ‖∑ x ∈ s, ZMod.stdAddChar (a * x + b * x⁻¹)‖ ^ 4
    let counts (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) :=
      let q := (s ×ˢ s) ×ˢ (s ×ˢ s)
      let d (f : ZMod p → ZMod p) (u : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
        f u.1.1 + f u.1.2 - f u.2.1 - f u.2.2
      ((s.filter fun x ↦ -x ∈ s).card, (q.filter fun u ↦ d id u = 0).card,
        (q.filter fun u ↦ d Inv.inv u = 0).card,
        (q.filter fun u ↦ d id u = 0 ∧ d Inv.inv u = 0).card)
    (∀ (p : ℕ) [Fact p.Prime],
        p ≠ 2 →
          ∀ s : Finset (ZMod p),
            0 ∉ s →
              let (z, A, B, C) := counts p s
              (C : ℤ) = 2 * (s.card : ℤ) ^ 2 - s.card - 2 * z + z ^ 2 ∧
                totalMoment p s = (p : ℝ) ^ 2 * C - p * ((A : ℝ) + B) + s.card ^ 4) ∧
      (letI elevenPrimeForMoment : Fact (Nat.Prime 11) := ⟨by decide⟩
      let s : Finset (ZMod 11) := { 1, 2, 3, 4, 5, 6, 7 }
      counts 11 s = (4, 239, 227, 99) ∧ totalMoment 11 s = 9254) := by
  intro total counts
  constructor
  · intro p inst ho s hs; exact ⟨countBoth ho s hs, spectral s⟩
  · let prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
    let s : Finset (ZMod 11) := { 1, 2, 3, 4, 5, 6, 7 }
    refine ⟨by decide +kernel, ?_⟩
    have h := spectral s
    rw [show both s = 99 by decide +kernel, show E s id = 239 by decide +kernel,
      show E s Inv.inv = 227 by decide +kernel, show s.card = 7 by decide] at h
    exact h.trans (by norm_num)

end MetaMathlibExt
