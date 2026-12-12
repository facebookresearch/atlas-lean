/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.HalfPeriodValues
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariant
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The branched j-map in the half-period coordinate

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §3, pp. 46–47.
-/
open Polynomial Finset
namespace PeriodPair
private noncomputable abbrev q (x : ℂ) :=
  x ^ 2 - x + 1

private noncomputable abbrev den (x : ℂ) :=
  x ^ 2 * (1 - x) ^ 2

private noncomputable abbrev j (x : ℂ) :=
  256 * (q x) ^ 3 / den x

private noncomputable abbrev orb (t : ℂ) : Finset ℂ :=
  {t, 1 - t, 1 / t, 1 / (1 - t), (t - 1) / t, t / (t - 1)}

private abbrev good (x : ℂ) :=
  x ≠ 0 ∧ x ≠ 1

private noncomputable abbrev f (y : ℂ) : ℂ[X] :=
  256 * (X ^ 2 - X + 1) ^ 3 - C y * X ^ 2 * (1 - X) ^ 2

private lemma dx {x : ℂ} (h : good x) : den x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ (sub_ne_zero.mpr h.2.symm))

private lemma trans {a b c : ℂ} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    let t := (c - a) / (b - a)
    good t ∧
      orb t =
        {(c - a) / (b - a), (b - a) / (c - a), (c - b) / (a - b), (a - b) / (c - b),
          (b - c) / (a - c), (a - c) / (b - c)} := by
  classical
  intro t; have z := sub_ne_zero.mpr ba
  have h : good t :=
    ⟨div_ne_zero (sub_ne_zero.mpr ca) z, fun e =>
      cb (by have u := (div_eq_iff z).mp e; linear_combination u)⟩
  refine ⟨h, ?_⟩; have e1 : 1 - t = (c - b) / (a - b) := by dsimp [t]; field_simp; ring
  have e2 : 1 / t = (b - a) / (c - a) := by dsimp [t]; field_simp
  have e3 : 1 / (1 - t) = (a - b) / (c - b) := by rw [e1, one_div, inv_div]
  have e4 : (t - 1) / t = (b - c) / (a - c) := by dsimp [t]; field_simp; ring
  have e5 : t / (t - 1) = (a - c) / (b - c) := by
    rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div], e4, inv_div]
  ext z'; simp only [orb, mem_insert, mem_singleton, e1, e2, e4, e5, one_div, inv_div, t]
  tauto

private lemma roots {a b c g h : ℂ} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (ea : 4 * a ^ 3 - g * a - h = 0) (eb : 4 * b ^ 3 - g * b - h = 0)
    (ec : 4 * c ^ 3 - g * c - h = 0) :
    let t := (c - a) / (b - a)
    1728 * g ^ 3 / (g ^ 3 - 27 * h ^ 2) = j t := by
  intro t
  have eq (x y : ℂ) (ne : x ≠ y) (ex : 4 * x ^ 3 - g * x - h = 0)
    (ey : 4 * y ^ 3 - g * y - h = 0) : g = 4 * (x ^ 2 + x * y + y ^ 2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination ey - ex
  have gb := eq b a ba eb ea; have gc := eq c a ca ec ea
  have sum : a + b + c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr cb)
    linear_combination (gb - gc) / 4
  let k := b - a; have kn : k ≠ 0 := sub_ne_zero.mpr ba
  have ce : c - a = t * k := (div_mul_cancel₀ _ kn).symm
  have ab : a = -(1 + t) * k / 3 := by
    dsimp [k] at ce ⊢
    linear_combination (sum - ce) / 3
  have be : b = a + k := by dsimp [k]; ring
  have cv : c = a + t * k := by linear_combination ce
  have ge : g = (4 / 3) * k ^ 2 * q t := by rw [gb, be, ab]; dsimp [q]; ring
  have he : h = -(4 / 27) * k ^ 3 * (1 + t) * (2 - t) * (2 * t - 1) := by
    rw [ge, ab] at ea; dsimp [q] at ea; linear_combination -ea
  have dg : g ^ 3 - 27 * h ^ 2 = 16 * k ^ 6 * den t := by
    rw [ge, he]; dsimp [q, den]
    ring
  have nz := dx (trans ba ca cb).1; rw [dg, ge]; dsimp only [j]; field_simp [kn, nz]; ring

private lemma half (L : PeriodPair) :
    let a := L.weierstrassP (L.ω₁ / 2)
    let b := L.weierstrassP (L.ω₂ / 2)
    let c := L.weierstrassP ((L.ω₁ + L.ω₂) / 2)
    b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ L.jInvariant = j ((c - a) / (b - a)) := by
  intro a b c; let x := L.ω₁ / 2; let y := L.ω₂ / 2; let z := (L.ω₁ + L.ω₂) / 2
  have hx := L.half_period_values x (by simp [x])
  have hy := L.half_period_values y (by simp [y])
  have hz := L.half_period_values z (by simp [z])
  have non (u v : ℚ) (h : ¬(u.den = 1 ∧ v.den = 1)) :
    (u : ℂ) * L.ω₁ + (v : ℂ) * L.ω₂ ∉ L.lattice :=
    (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := u) (β := v)).not.mpr h
  have ba : b ≠ a := by
    intro e; rcases (L.weierstrassP_eq_weierstrassP_iff hy.1 hx.1).mp e with t | t
    · apply non (1 / 2) (-1 / 2) (by norm_num); convert t using 1; dsimp [x, y]
      push_cast; ring
    · apply non (1 / 2) (1 / 2) (by norm_num); convert t using 1; dsimp [x, y]; push_cast
      ring
  have ca : c ≠ a := by
    intro e; rcases (L.weierstrassP_eq_weierstrassP_iff hz.1 hx.1).mp e with t | t
    · apply non 0 (-1 / 2) (by norm_num); convert t using 1; dsimp [x, z]; push_cast; ring
    · apply non 1 (1 / 2) (by norm_num); convert t using 1; dsimp [x, z]; push_cast; ring
  have cb : c ≠ b := by
    intro e; rcases (L.weierstrassP_eq_weierstrassP_iff hz.1 hy.1).mp e with t | t
    · apply non (-1 / 2) 0 (by norm_num); convert t using 1; dsimp [y, z]; push_cast; ring
    · apply non (1 / 2) 1 (by norm_num); convert t using 1; dsimp [y, z]; push_cast; ring
  exact ⟨ba, ca, cb, roots ba ca cb hx.2.2 hy.2.2 hz.2.2⟩

private lemma fac (t : ℂ) (h : good t) :
    f (j t) =
      256 * (X - C t) * (X - C (1 - t)) * (X - C (1 / t)) * (X - C (1 / (1 - t))) *
          (X - C ((t - 1) / t)) *
        (X - C (t / (t - 1))) := by
  apply Polynomial.funext; intro z
  simp only [f, eval_mul, eval_sub, eval_pow, eval_add, eval_C, eval_X, eval_one,
    eval_ofNat]
  dsimp only [j, den, q]; field_simp [h.1, sub_ne_zero.mpr h.2, sub_ne_zero.mpr h.2.symm]
  ring

private lemma fiber {z t : ℂ} (hz : good z) (ht : good t) : j z = j t ↔ z ∈ orb t := by
  classical
  have root : j z = j t ↔ (f (j t)).eval z = 0 := by
    simp only [f, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C,
      eval_ofNat]
    rw [div_eq_iff (dx hz), sub_eq_zero, mul_assoc]
  rw [root, fac t ht]
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_ofNat, mul_eq_zero, sub_eq_zero,
    orb, mem_insert, mem_singleton]
  norm_num; tauto

private lemma special (y : ℂ) (hy : y = 0 ∨ y = 1728) :
    f y =
      (if y = 0 then 256 * (X ^ 2 - X + 1) ^ 3
      else 64 * (X + 1) ^ 2 * (X - 2) ^ 2 * (2 * X - 1) ^ 2) :=
  by rcases hy with rfl | rfl <;> norm_num [f, map_ofNat]; ring

private lemma degreeFiber (y : ℂ) : (f y).natDegree = 6 := by
  dsimp only [f]
  have a : (256 * (X ^ 2 - X + 1) ^ 3 : ℂ[X]).natDegree = 6 := by
    rw [show (256 : ℂ[X]) = C (256 : ℂ) by rw [map_ofNat], natDegree_C_mul (by norm_num),
      natDegree_pow]
    have qd : (X ^ 2 - X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    rw [qd]
  have b : (C y * X ^ 2 * (1 - X) ^ 2 : ℂ[X]).natDegree ≤ 4 := by compute_degree
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), a]

private lemma critical (y : ℂ) (hy : y ≠ 0 ∧ y ≠ 1728) : (f y).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr; intro z
  by_contra! both; obtain ⟨v, d⟩ := both; change (f y).eval z = 0 at v
  simp only [f, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one,
    eval_ofNat] at v
  have der :
    (f y).derivative.eval z =
      256 * 3 * (q z) ^ 2 * (2 * z - 1) -
        y * (2 * z * (1 - z) ^ 2 - 2 * z ^ 2 * (1 - z)) := by
    simp [f, q, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow]
    ring
  change (f y).derivative.eval z = 0 at d; rw [der] at d
  have nz : z ≠ 0 := by intro e; simp [e] at v
  have no : z ≠ 1 := by intro e; simp [e] at v
  have qn : q z ≠ 0 := by
    intro eq
    change 256 * (q z) ^ 3 - y * z ^ 2 * (1 - z) ^ 2 = 0 at v; rw [eq] at v
    apply (mul_ne_zero hy.1 (dx ⟨nz, no⟩)); dsimp only [den]; linear_combination -v
  have prod : (z + 1) * (z - 2) * (2 * z - 1) = 0 := by
    apply
      mul_left_cancel₀ (mul_ne_zero (show (256 : ℂ) ≠ 0 by norm_num) (pow_ne_zero 2 qn))
    dsimp only [q] at *
    linear_combination (norm := ring_nf) z * (z - 1) * d - (4 * z - 2) * v
  rcases mul_eq_zero.mp prod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have e : z = -1 := by linear_combination h
      rw [e] at v; apply hy.2; linear_combination -v / 4
    · have e : z = 2 := sub_eq_zero.mp h; rw [e] at v; apply hy.2
      linear_combination -v / 4
  · have e : z = 1 / 2 := by linear_combination h / 2
    rw [e] at v; apply hy.2; linear_combination -16 * v

private lemma poles (y : ℂ) (z : ℂ) : (f y).IsRoot z ↔ good z ∧ j z = y := by
  by_cases h : good z
  · rw [and_iff_right h, Polynomial.IsRoot.def, (div_eq_iff (dx h))]
    simp only [f, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_add, eval_one, eval_X,
      eval_C, sub_eq_zero, mul_assoc]
  · simp only [h, false_and, iff_false, Polynomial.IsRoot.def]
    rcases not_and_or.mp h with h | h <;> simp only [not_not] at h <;> subst z <;>
      norm_num [f]

private lemma full (y : ℂ) (hy : y ≠ 0 ∧ y ≠ 1728) : (f y).roots.toFinset.card = 6 := by
  classical
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (critical y hy)),
    IsAlgClosed.card_roots_eq_natDegree, degreeFiber]

private lemma quad : (X ^ 2 - X + 1 : ℂ[X]).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr; intro z
  by_contra! v; obtain ⟨h, k⟩ := v; change (X ^ 2 - X + 1 : ℂ[X]).eval z = 0 at h
  change (X ^ 2 - X + 1 : ℂ[X]).derivative.eval z = 0 at k; simp [derivative_pow] at h k
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  linear_combination (norm := ring_nf) (4 / 3) * h - ((2 * z - 1) / 3) * k

/-- **The half-period cross-ratio and the three branch values of the j-map.**
Let $e_1,e_2,e_3$ be the values of $\wp$ at the three nonzero half-periods, and
$\lambda=(e_3-e_1)/(e_2-e_1)$. Then $j=256(\lambda^2-\lambda+1)^3/(\lambda^2(\lambda-1)^2)$, and the
six values $\lambda,1-\lambda,1/\lambda,\dots$ obtained by reordering are exactly the complex
parameters other than 0 and 1 with the same $j$. On the projective parameter line, zero has two
preimages of multiplicity three; 1728 has three of multiplicity two. Infinity has double preimages
at zero, one and infinity. All other fibers have six distinct simple points.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §3, pp. 46–47, especially
the curve attached to a lattice and its invariant, p. 47. The cross-ratio and branch fibers
are derived from that model.
-/
public theorem half_period_cross_ratio_j_fibers_and_ramification (L : PeriodPair) :
    let a := L.weierstrassP (L.ω₁ / 2)
    let b := L.weierstrassP (L.ω₂ / 2)
    let c := L.weierstrassP ((L.ω₁ + L.ω₂) / 2)
    let t := (c - a) / (b - a)
    let J (x : ℂ) := 256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (1 - x) ^ 2)
    let Xc := (Polynomial.X : ℂ[X])
    let B := Xc ^ 2 * (1 - Xc) ^ 2
    let P (y : ℂ) := 256 * (Xc ^ 2 - Xc + 1) ^ 3 - C y * B
    a ≠ b ∧
      a ≠ c ∧
        b ≠ c ∧
          t ≠ 0 ∧
            t ≠ 1 ∧
              L.jInvariant = J t ∧
                ({t, 1 - t, 1 / t, 1 / (1 - t), (t - 1) / t, t / (t - 1)} : Finset ℂ) =
                    {(c - a) / (b - a), (b - a) / (c - a), (c - b) / (a - b),
                      (a - b) / (c - b), (b - c) / (a - c), (a - c) / (b - c)} ∧
                  (∀ x u : ℂ,
                      x ≠ 0 →
                        x ≠ 1 →
                          u ≠ 0 →
                            u ≠ 1 →
                              (J x = J u ↔
                                x ∈
                                  ({u, 1 - u, 1 / u, 1 / (1 - u), (u - 1) / u,
                                      u / (u - 1)} :
                                    Finset ℂ))) ∧
                    (∀ y : ℂ,
                        (P y).natDegree = 6 ∧
                          ∀ z : ℂ, (P y).IsRoot z ↔ (z ≠ 0 ∧ z ≠ 1) ∧ J z = y) ∧
                      P 0 = 256 * (Xc ^ 2 - Xc + 1) ^ 3 ∧
                        (Xc ^ 2 - Xc + 1).Separable ∧
                          (Xc ^ 2 - Xc + 1).roots.toFinset.card = 2 ∧
                            P 1728 = 64 * (Xc + 1) ^ 2 * (Xc - 2) ^ 2 * (2 * Xc - 1) ^ 2 ∧
                              (∀ y : ℂ,
                                  y ≠ 0 →
                                    y ≠ 1728 →
                                      (P y).Separable ∧ (P y).roots.toFinset.card = 6) ∧
                                B.natDegree = 4 ∧
                                  B = Xc ^ 2 * (Xc - 1) ^ 2 ∧
                                    ∀ x u : ℂ,
                                      u ^ 6 * ((x / u) ^ 2 * (1 - x / u) ^ 2) =
                                        x ^ 2 * (u - x) ^ 2 * u ^ 2 := by
  classical
  intro a b c t J Xc B P; obtain ⟨ba, ca, cb, eq⟩ := half L
  obtain ⟨ok, e⟩ := trans ba ca cb
  have p (y : ℂ) : P y = f y := by dsimp [P, B, Xc, f]; ring
  simp only [p]
  refine
    ⟨ba.symm, ca.symm, cb.symm, ok.1, ok.2, eq, e, fun x u h k h' k' =>
      fiber ⟨h, k⟩ ⟨h', k'⟩, fun y => ⟨degreeFiber y, poles y⟩, ?_, quad, ?_, ?_,
      fun y h k => ⟨critical y ⟨h, k⟩, full y ⟨h, k⟩⟩, ?_, ?_, ?_⟩
  · change f 0 = 256 * (X ^ 2 - X + 1) ^ 3; simp [f]
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots quad),
      IsAlgClosed.card_roots_eq_natDegree]
    compute_degree!
  · simpa only [ite_eq_right (by norm_num : (1728 : ℂ) ≠ 0), Xc] using
      special 1728 (Or.inr rfl)
  · dsimp [B, Xc]; compute_degree!
  · dsimp [B]; ring
  · intro x u; by_cases z : u = 0
    · simp [z]
    · field_simp [z]


end PeriodPair
