/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Element divisors and ideal sums in a quadratic order -/

namespace MetaMathlibExt
open Ideal
private abbrev R :=
  Zsqrtd (-14)

private instance minusFourteenNoZeroDivisors : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y}
    H := by
    have V := congrArg Zsqrtd.norm H; rw [Zsqrtd.norm_mul] at V;
    rcases mul_eq_zero.mp V with v | v <;>
      first
      | exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by decide) _).mp v)
      | exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by decide) _).mp v)

private instance minusFourteenDomain : IsDomain R :=
  NoZeroDivisors.to_isDomain _

private abbrev s : R :=
  ⟨0, 1⟩

private abbrev a : R :=
  ⟨2, 3⟩

private abbrev b : R :=
  ⟨7, 3⟩

private abbrev g : R :=
  ⟨11, -6⟩

private abbrev pair {S : Type*} [CommRing S] (a b : S) :=
  Ideal.span ({ a, b } : Set S)

private abbrev P :=
  pair (5 : R) (s - 1)

private lemma leftM {S : Type*} [CommRing S] (x y : S) : x ∈ pair x y :=
  subset_span (by simp)

private lemma rightM {S : Type*} [CommRing S] (x y : S) : y ∈ pair x y :=
  subset_span (by simp)

private lemma spanLe {S : Type*} [CommRing S] {x y : S} {I : Ideal S} (X : x ∈ I)
    (Y : y ∈ I) : pair x y ≤ I :=
  Ideal.span_le.mpr
    (by
      intro a h
      rcases h with rfl | h
      · exact X
      · exact (Set.mem_singleton_iff.mp h) ▸ Y)

private lemma changePair {S : Type*} [CommRing S] (m z w c u v q : S) (W : w = c * z + m * q)
    (V : u * c + v * m = 1) : pair m z = pair m w := by
  apply le_antisymm
  · apply spanLe (leftM m w);
    have E : z = u * w + (v * z - u * q) * m := by linear_combination -z * V - u * W
    rw [E];
    exact
      (pair m w).add_mem ((pair m w).mul_mem_left u (rightM m w))
        ((pair m w).mul_mem_left _ (leftM m w))
  · apply spanLe (leftM m z); rw [W];
    exact
      (pair m z).add_mem ((pair m z).mul_mem_left _ (rightM m z))
        ((pair m z).mul_mem_right _ (leftM m z))

private lemma squarePair {S : Type*} [CommRing S] (m z d A u v : S)
    (Z : z ^ 2 = d * z + m ^ 2 * A) (D : u * m + v * d = 1) :
    (pair m z) ^ 2 = pair (m ^ 2) z := by
  rw [pow_two, Ideal.span_pair_mul_span_pair];
  let J := span ({m * m, m * z, z * m, z * z} : Set S); apply le_antisymm
  · apply Ideal.span_le.mpr; rintro w (rfl | rfl | rfl | H)
    · exact (show m * m ∈ pair (m ^ 2) z by rw [← pow_two]; exact leftM (m ^ 2) z)
    · exact (pair (m ^ 2) z).mul_mem_left m (rightM (m ^ 2) z)
    · exact (pair (m ^ 2) z).mul_mem_right m (rightM (m ^ 2) z)
    · obtain rfl := Set.mem_singleton_iff.mp H; rw [← pow_two, Z];
      exact
        (pair (m ^ 2) z).add_mem ((pair (m ^ 2) z).mul_mem_left d (rightM _ _))
          ((pair (m ^ 2) z).mul_mem_right A (leftM _ _))
  · apply spanLe
    · simpa [pow_two] using (show m * m ∈ J from subset_span (by simp))
    · have E : z = u * (m * z) + v * (z * z) - v * A * (m * m) := by
        linear_combination -z * D - v * Z
      change z ∈ J; rw [E];
      exact
        J.sub_mem
          (J.add_mem (J.mul_mem_left u (show m * z ∈ J from subset_span (by simp)))
            (J.mul_mem_left v (show z * z ∈ J from subset_span (by simp))))
          (J.mul_mem_left _ (show m * m ∈ J from subset_span (by simp)))

private lemma pTwo : P ^ 2 = pair (25 : R) (s - 6) := by
  rw [show P = pair (5 : R) (s - 6) from changePair _ _ _ 1 1 0 (-1) (by decide) (by decide),
    squarePair (5 : R) (s - 6) (-12) (-2) 5 2 (by decide) (by decide)];
  rfl

private lemma pFour : P ^ 4 = span { g } := by
  rw [show 4 = 2 * 2 by decide, pow_mul, pTwo,
    changePair (25 : R) (s - 6) (s - 106) 1 1 0 (-4) (by decide) (by decide),
    squarePair (25 : R) (s - 106) (-212) (-18) 17 2 (by decide) (by decide)];
  change pair (625 : R) (s - 106) = span { g }
  rw [changePair (625 : R) (s - 106) g (-6) 104 1 (-1) (by decide) (by decide)];
  apply
    le_antisymm
      (spanLe (Ideal.mem_span_singleton.mpr ⟨⟨11, 6⟩, by decide⟩) (subset_span (by simp)));
  exact Ideal.span_le.mpr (by simpa using rightM (625 : R) g)

private lemma splitPrincipal {S : Type*} [CommRing S] (x m n : S) (H : IsCoprime m n)
    (D : x ∣ m * n) : pair m x * pair n x = span { x } := by
  obtain ⟨u, v, V⟩ := H; rw [Ideal.span_pair_mul_span_pair];
  let J := span ({m * n, m * x, x * n, x * x} : Set S); apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ (rfl | rfl | rfl | h)
    · exact Ideal.mem_span_singleton.mpr D
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left ..)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
    · obtain rfl := Set.mem_singleton_iff.mp h;
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr; change x ∈ J;
    have E : x = u * (m * x) + v * (x * n) := by linear_combination -x * V
    rw [E];
    exact
      J.add_mem (J.mul_mem_left u (show m * x ∈ J from subset_span (by simp)))
        (J.mul_mem_left v (show x * n ∈ J from subset_span (by simp)))

private abbrev A :=
  pair (26 : R) a

private abbrev B :=
  pair (7 : R) b

private lemma factors : span { a } = P * A ∧ span { b } = P ^ 2 * B := by
  constructor
  · rw [show P = pair (5 : R) a from changePair _ _ _ 3 2 (-1) 1 (by decide) (by decide)];
    exact (splitPrincipal _ _ _ ⟨-5, 1, by decide⟩ ⟨⟨2, -3⟩, by decide⟩).symm
  · rw [pTwo, changePair (25 : R) (s - 6) b 3 (-8) 1 1 (by decide) (by decide)];
    exact (splitPrincipal _ _ _ ⟨2, -7, by decide⟩ ⟨⟨7, -3⟩, by decide⟩).symm

private lemma cp (r t x y u v : R) (C : u * r + v * t = 1) :
    IsCoprime (pair r x) (pair t y) :=
  isCoprime_iff_exists.mpr
    ⟨_, (pair r x).mul_mem_left u (leftM r x), _, (pair t y).mul_mem_left v (leftM t y), C⟩

private lemma sumPow (m n : ℕ) : pair (a ^ m) (b ^ n) = P ^ min m (2 * n) := by
  have H : IsCoprime A B := cp 26 7 a b 3 (-11) (show (3 : R) * 26 + (-11) * 7 = 1 by decide);
  have J : IsCoprime P B :=
    cp 5 7 (s - 1) b 3 (-2) (show (3 : R) * 5 + (-2) * 7 = 1 by decide);
  have V : IsCoprime A P :=
    cp 26 5 a (s - 1) 1 (-5) (show (1 : R) * 26 + (-5) * 5 = 1 by decide)
  rw [pair, Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
    factors.1, factors.2, mul_pow, mul_pow, ← pow_mul];
  rcases le_total m (2 * n) with L | L
  · rw [min_eq_left L,
      show P ^ (2 * n) = P ^ m * P ^ (2 * n - m) by rw [← pow_add, Nat.add_sub_of_le L],
      mul_assoc, ← Ideal.mul_sup,
      Ideal.isCoprime_iff_sup_eq.mp (V.pow_left.pow_right.mul_right H.pow_left.pow_right),
      Ideal.mul_top]
  · rw [min_eq_right L,
      show P ^ m = P ^ (2 * n) * P ^ (m - 2 * n) by rw [← pow_add, Nat.add_sub_of_le L],
      mul_assoc, ← Ideal.mul_sup,
      Ideal.isCoprime_iff_sup_eq.mp (J.pow_left.pow_right.mul_left H.pow_left.pow_right),
      Ideal.mul_top]

private abbrev ev :=
  Zsqrtd.lift (d := (-14)) (R := ZMod 5) ⟨1, by decide⟩

private lemma maximal : P.IsMaximal := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have E : P = RingHom.ker ev := by
    apply
      le_antisymm
        (spanLe (show (5 : R) ∈ RingHom.ker ev by change ev 5 = 0; decide)
          (show s - 1 ∈ RingHom.ker ev by change ev (s - 1) = 0; decide));
    intro x X; change (x.re : ZMod 5) + x.im * 1 = 0 at X;
    rw [mul_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd] at X; obtain ⟨k, K⟩ := X;
    apply Ideal.mem_span_pair.mpr; refine ⟨⟨k, 0⟩, ⟨x.im, 0⟩, ?_⟩;
    apply Zsqrtd.ext <;> simp [s, Zsqrtd.re_mul, Zsqrtd.im_mul]; omega
  rw [E]; exact RingHom.ker_isMaximal_of_surjective ev (ZMod.ringHom_surjective ev)

private lemma canc {S : Type*} [CommRing S] [IsDomain S] {u : S} (U : u ≠ 0) {I J : Ideal S}
    (H : span { u } * I ≤ span { u } * J) : I ≤ J := by
  intro x X;
  obtain ⟨a, A, E⟩ :=
    Ideal.mem_span_singleton_mul.mp
      (H (Ideal.mul_mem_mul (subset_span (Set.mem_singleton _)) X));
  exact mul_left_cancel₀ U E ▸ A

private lemma pCancel (n : ℕ) (N : n ≤ 4) {I J : Ideal R} (H : P ^ n * I ≤ P ^ n * J) :
    I ≤ J := by
  have C := Ideal.mul_mono (le_refl (P ^ (4 - n))) H;
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel N, pFour] at C;
  exact canc (by decide : g ≠ 0) C

private lemma divideIdeal {J : Ideal R} (H : J ≤ P) : ∃ D : Ideal R, J = P * D := by
  let K := P ^ 3 * J;
  let D : Ideal R :=
    { carrier := {z | g * z ∈ K}, zero_mem' := by simp,
      add_mem' := fun {x y} X Y ↦ by
        change g * (x + y) ∈ K; rw [mul_add];
        exact K.add_mem X Y,
      smul_mem' := fun a {x} X ↦ by
        change g * (a * x) ∈ K; rw [mul_left_comm];
        exact K.mul_mem_left a X }
  have V : K ≤ span { g } := by
    rw [← pFour, show 4 = 3 + 1 by decide, pow_succ];
    exact Ideal.mul_mono le_rfl H
  have W : K = span { g } * D := by
    ext x; constructor
    · intro X; obtain ⟨q, Q⟩ := Ideal.mem_span_singleton.mp (V X);
      exact Ideal.mem_span_singleton_mul.mpr ⟨q, show g * q ∈ K from Q ▸ X, Q.symm⟩
    · intro X; obtain ⟨q, Q, rfl⟩ := Ideal.mem_span_singleton_mul.mp X; exact Q
  use D;
  have E : P ^ 3 * J = P ^ 3 * (P * D) := by rw [← mul_assoc, ← pow_succ, pFour]; exact W
  exact le_antisymm (pCancel 3 (by decide) E.le) (pCancel 3 (by decide) E.ge)

private lemma above (n : ℕ) (J : Ideal R) (H : P ^ n ≤ J) : ∃ j ≤ n, J = P ^ j := by
  induction n generalizing J with
  | zero => exact ⟨0, le_rfl, le_antisymm (by simp) H⟩
  | succ n ih =>
    by_cases E : J = ⊤; · exact ⟨0, by omega, by simpa using E⟩
    obtain ⟨M, Mx, L⟩ := J.exists_le_maximal E;
    have T : P ≤ M := (Ideal.IsPrime.pow_le_iff (Nat.succ_ne_zero n)).mp (H.trans L);
    have D := maximal.eq_of_le Mx.ne_top T; obtain ⟨K, W⟩ := divideIdeal (L.trans_eq D.symm);
    have V : P ^ n ≤ K :=
      pCancel 1 (by decide) (by simpa only [pow_one, ← pow_succ', ← W] using H)
    obtain ⟨j, J, E⟩ := ih K V; exact ⟨j + 1, by omega, by rw [W, E, pow_succ']⟩

private lemma notP2 : ¬(P ^ 2).IsPrincipal := by
  rintro ⟨x, E⟩; rw [pTwo] at E; have M := leftM (25 : R) (s - 6);
  have N := rightM (25 : R) (s - 6); rw [E, Ideal.mem_span_singleton] at M N;
  have H : x ∈ pair (25 : R) (s - 6) := E ▸ subset_span (Set.mem_singleton _)
  let ρ := Zsqrtd.lift (d := (-14)) (R := ZMod 25) ⟨6, by decide⟩;
  have K : pair (25 : R) (s - 6) ≤ RingHom.ker ρ :=
    spanLe (by change ρ 25 = 0; decide) (by change ρ (s - 6) = 0; decide);
  have Kx := K H; change (x.re : ZMod 25) + x.im * 6 = 0 at Kx;
  have J : (25 : ℤ) ∣ x.re + 6 * x.im := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp;
    push_cast; linear_combination Kx
  have S : (25 : ℤ) ∣ x.norm := by
    obtain ⟨q, Q⟩ := J;
    use q * (x.re - 6 * x.im) + 2 * x.im ^ 2; change x.re * x.re - (-14) * x.im * x.im = _;
    linear_combination (x.re - 6 * x.im) * Q
  have V := map_dvd Zsqrtd.normMonoidHom M; have W := map_dvd Zsqrtd.normMonoidHom N;
  change x.norm ∣ (625 : ℤ) at V; change x.norm ∣ (50 : ℤ) at W;
  have F : x.norm = 25 := by
    have U : x.norm ∣ 25 := by convert dvd_sub V (dvd_mul_of_dvd_right W 12) using 1; norm_num
    exact Int.dvd_antisymm (Zsqrtd.norm_nonneg (by decide) x) (by decide) U S
  have L : x.im = 0 := by
    change x.re * x.re - (-14) * x.im * x.im = 25 at F;
    have I : -1 ≤ x.im ∧ x.im ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg (x.im - 1), sq_nonneg (x.im + 1)]
    have V := Int.sq_emod_four x.re; rw [sq] at V; obtain ⟨i0, i1⟩ := I;
    interval_cases h : x.im <;> omega
  have T : x.re = 5 ∨ x.re = -5 := by
    change x.re * x.re - (-14) * x.im * x.im = 25 at F; rw [L] at F;
    have : (x.re - 5) * (x.re + 5) = 0 := by nlinarith [F]
    rcases mul_eq_zero.mp this with W | W <;> omega
  obtain ⟨w, W⟩ := N; have V := congrArg Zsqrtd.im W;
  change 1 = x.re * w.im + x.im * w.re at V; rw [L, zero_mul, add_zero] at V;
  rcases T with T | T <;> rw [T] at V <;> omega

private lemma desc {S : Type*} [CommRing S] [IsDomain S] {u : S} (U : u ≠ 0) {J : Ideal S}
    (H : (span { u } * J).IsPrincipal) : J.IsPrincipal := by
  obtain ⟨x, E⟩ := H;
  have C : x ∈ span { u } * J := E ▸ subset_span (Set.mem_singleton _);
  obtain ⟨t, T, V⟩ := Ideal.mem_span_singleton_mul.mp C;
  change span { u } * J = span { x } at E;
  rw [← V, ← Ideal.span_singleton_mul_span_singleton] at E;
  exact ⟨t, le_antisymm (canc U E.le) (canc U E.ge)⟩

private lemma pClass (n : ℕ) : (P ^ n).IsPrincipal ↔ 4 ∣ n := by
  have N : ¬P.IsPrincipal := by
    rintro ⟨x, X⟩; apply notP2; rw [X, Ideal.span_singleton_pow];
    infer_instance
  have N3 : ¬(P ^ 3).IsPrincipal := by
    rintro ⟨x, X⟩; apply notP2;
    apply desc (by decide : g ≠ 0);
    rw [← pFour, ← pow_add, show 4 + 2 = 3 * 2 by decide, pow_mul, X,
      Ideal.span_singleton_pow];
    infer_instance
  have V {n : ℕ} (H : (P ^ n).IsPrincipal) : (P ^ (n % 4)).IsPrincipal := by
    apply desc (pow_ne_zero (n / 4) (by decide : g ≠ 0));
    rw [← Ideal.span_singleton_pow, ← pFour, ← pow_mul, ← pow_add, Nat.div_add_mod]; exact H
  constructor
  · intro H; have W := V H; have L := Nat.mod_lt n (by decide : 0 < 4);
    rw [Nat.dvd_iff_mod_eq_zero];
    have cases4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases cases4 with h | h | h | h
    · exact h
    · rw [h, pow_one] at W; exact (N W).elim
    · rw [h] at W; exact (notP2 W).elim
    · rw [h] at W; exact (N3 W).elim
  · rintro ⟨j, rfl⟩; rw [pow_mul, pFour, Ideal.span_singleton_pow]; infer_instance

private lemma gIdeal (n : ℕ) : span {g ^ (n / 4)} = P ^ (4 * (n / 4)) := by
  rw [pow_mul, pFour, Ideal.span_singleton_pow]

private lemma duality (m n : ℕ) (x : R) :
    x ∣ a ^ m ∧ x ∣ b ^ n ↔ P ^ min m (2 * n) ≤ span { x } := by
  rw [← sumPow]; constructor
  · rintro ⟨A, B⟩;
    exact spanLe (Ideal.mem_span_singleton.mpr A) (Ideal.mem_span_singleton.mpr B)
  · intro H;
    exact
      ⟨Ideal.mem_span_singleton.mp (H (leftM (a ^ m) (b ^ n))),
        Ideal.mem_span_singleton.mp (H (rightM (a ^ m) (b ^ n)))⟩

/-- **Greatest common divisors without a Bézout identity.**

In the integer ring of the field of radicand $-14$, put $s=\sqrt{-14}$, $a=2+3s$, $b=7+3s$
and $P=(5,s-1)$. For $d=\min(m,2n)$ the ideal generated by $a^m,b^n$ is $P^d$. The ideal
$P$ has order four in the class group, and $P^4=(11-6s)$. The element $(11-6s)^{\lfloor d/4\rfloor}$
is a greatest common divisor. It can be written as an integral linear combination over this
ring of $a^m,b^n$ exactly when $4$ divides $d$.

Source: Keith Conrad, [Factoring in Quadratic Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf#page=23),
Examples 9.3–9.4, pp. 23–24. The all-power gcd and Bézout criterion are derived here. -/
public theorem greatest_common_divisors_in_the_minus_fourteen_order (m n : ℕ) :
    let R := Zsqrtd (-14);
    let s : R := ⟨0, 1⟩;
    let a := 2 + 3 * s;
    let b := 7 + 3 * s
    let P := Ideal.span ({(5 : R), s - 1} : Set R);
    let g := 11 - 6 * s;
    let d := min m (2 * n);
    let w := g ^ (d / 4)
    (∀ j : ℕ, (P ^ j).IsPrincipal ↔ 4 ∣ j) ∧
      P ^ 4 = Ideal.span { g } ∧
        Ideal.span ({a ^ m, b ^ n} : Set R) = P ^ d ∧
          (w ∣ a ^ m ∧ w ∣ b ^ n) ∧
            (∀ u : R, u ∣ a ^ m → u ∣ b ^ n → u ∣ w) ∧
              ((∃ x y : R, x * a ^ m + y * b ^ n = w) ↔ 4 ∣ d) := by
  let d := min m (2 * n); let w := g ^ (d / 4);
  have H : P ^ d ≤ span { w } := (gIdeal d) ▸ Ideal.pow_le_pow_right (by dsimp [d]; omega);
  refine ⟨pClass, pFour, sumPow m n, (duality m n w).mpr H, ?_, ?_⟩
  · intro u A B; obtain ⟨j, L, J⟩ := above d (span { u }) ((duality m n u).mp ⟨A, B⟩);
    have D : 4 ∣ j := (pClass j).mp (J ▸ inferInstanceAs (span { u }).IsPrincipal);
    apply Ideal.span_singleton_le_span_singleton.mp; change span {g ^ (d / 4)} ≤ span { u };
    rw [gIdeal, J];
    exact Ideal.pow_le_pow_right (by change j ≤ d at L; omega)
  · change (∃ x y : R, x * a ^ m + y * b ^ n = w) ↔ _;
    rw [← Ideal.mem_span_pair,
      show Ideal.span ({a ^ m, b ^ n} : Set R) = P ^ d from sumPow m n];
    constructor
    · intro M; have E := le_antisymm H ((Ideal.span_singleton_le_iff_mem _).mpr M);
      exact (pClass d).mp (E ▸ inferInstanceAs (span { w }).IsPrincipal)
    · intro D
      have J : 4 * (d / 4) = d := by omega
      have E := gIdeal d; rw [J] at E; exact E ▸ (subset_span (Set.mem_singleton _))

end MetaMathlibExt
