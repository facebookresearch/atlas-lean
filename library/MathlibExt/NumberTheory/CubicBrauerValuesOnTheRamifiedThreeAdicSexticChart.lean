/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Cubic evaluations in the ramified chart of a degree-one sextic
-/

namespace RamifiedSexticChart
open Finset TrivSqZeroExt
private abbrev D :=
  DualNumber (ZMod 3)

private instance instChartDualDecidableEq : DecidableEq D :=
  inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))

private instance instChartDualFintype : Fintype D :=
  inferInstanceAs (Fintype (ZMod 3 × ZMod 3))

private def ze : D :=
  -1 + DualNumber.eps

private def num {R : Type*} [CommRing R] (y w : R) :=
  w + 4 * y ^ 3

private def den {R : Type*} [CommRing R] (u x y z w : R) :=
  w + (2 * u + 2) * z * y + (4 - 8 * u) * y ^ 3 + 12 * x ^ 3

private def surf {R : Type*} [CommRing R] (x y z w : R) : Prop :=
  w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16 * y ^ 6

private abbrev OTrip :=
  D × D × D

private def tube (a : OTrip) : Bool :=
  decide
    (a.2.2 ^ 2 = a.2.1 ^ 3 + 16 * a.1 ^ 6 + 16 ∧
      (num 1 a.2.2).fst ≠ 0 ∧ (den ze a.1 1 a.2.1 a.2.2).fst ≠ 0)

private lemma finiteChart :
    (∀ a : OTrip, tube a = true ↔ a.2.2 = 1 ∧ a.2.1.fst = -a.1.fst ^ 2) ∧
      (∀ a : OTrip,
          tube a = true →
            num 1 a.2.2 =
              (if a.1.fst = 0 then ze else ze ^ 5) * den ze a.1 1 a.2.1 a.2.2) ∧
        ((univ : Finset OTrip).filter fun a => tube a = true ∧ a.1.fst = 0).card = 9 ∧
          ((univ : Finset OTrip).filter fun a => tube a = true ∧ a.1.fst ≠ 0).card = 18 :=
  by decide +kernel

private lemma cycl {K : Type*} [Field K] [CharZero K] (u : K) (h : u ^ 2 - u + 1 = 0) :
    u ^ 3 = -1 ∧
      u ^ 6 = 1 ∧
        (1 + u) ^ 2 = 3 * u ∧ (1 + u) ^ 6 = -27 ∧ u * (1 - u) = 1 ∧ (1 - u) ^ 2 = -u := by
  have cu : u ^ 3 = -1 := by linear_combination (u + 1) * h
  have p : (1 + u) ^ 2 = 3 * u := by linear_combination h
  refine ⟨cu, ?_, p, ?_, ?_, ?_⟩
  · rw [show 6 = 3 * 2 by decide, pow_mul, cu]; ring
  · rw [show 6 = 2 * 3 by decide, pow_mul, p, mul_pow, cu]; ring
  · linear_combination -h
  · linear_combination h

private lemma algebra {K : Type*} [Field K] [CharZero K] (u s : K) (h : u ^ 2 - u + 1 = 0)
    (hs : s ^ 3 = 2) :
    let p := 1 + u
    let l := (s + 1) ^ 2 / p
    l ^ 3 - (3 / p) * l ^ 2 - (9 / p ^ 2) * l - 9 / p ^ 3 = 0 ∧
      (⟨1, -(3 / p), -(9 / p ^ 2), -(9 / p ^ 3)⟩ : Cubic K).discr = 144 ∧
        3 / p = p * (1 - u) ∧
          9 / p ^ 2 = p ^ 2 * (1 - u) ^ 2 ∧ 9 / p ^ 3 = p * (1 - u) ^ 2 := by
  intro p l; have c := cycl u h
  have n : p ≠ 0 := by
    intro z; have v := c.2.2.2.1; change p ^ 6 = -27 at v; rw [z] at v
    norm_num at v
  have hu : u ≠ 0 := by intro z; rw [z] at h; norm_num at h
  have eq : p ^ 2 = 3 * u := c.2.2.1; have inv := c.2.2.2.2.1
  have d : 3 / p = p * (1 - u) := by
    apply (div_eq_iff n).mpr
    linear_combination -(1 - u) * eq - 3 * inv
  have a : 9 / p ^ 2 = p ^ 2 * (1 - u) ^ 2 := by
    calc
      _ = (3 / p) ^ 2 := by ring
      _ = _ := by rw [d, mul_pow]
  refine ⟨?_, ?_, d, a, ?_⟩
  · dsimp [l]; field_simp; linear_combination (s ^ 3 + 6 * s ^ 2 + 12 * s + 10) * hs
  · unfold Cubic.discr; field_simp; have v : p ^ 6 = -27 := c.2.2.2.1
    linear_combination -144 * v
  · apply (div_eq_iff (pow_ne_zero 3 n)).mpr
    calc
      _ = (3 / p) ^ 2 * p ^ 2 := by field_simp; norm_num
      _ = _ := by rw [d]; ring

private lemma exponent {K : Type*} [Field K] [CharZero K] (v : K → ℤ)
    (mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) (u : K)
    (h : u ^ 2 - u + 1 = 0) (vp : v (1 + u) = 1) (v2 : v 2 = 0) :
    v 144 = 4 ∧ v (3 / (1 + u)) = 1 ∧ v (9 / (1 + u) ^ 2) = 2 ∧ v (9 / (1 + u) ^ 3) = 1 := by
  have c := cycl u h; let p := 1 + u
  have pn : p ≠ 0 := by
    intro z; have a := c.2.2.2.1; change p ^ 6 = -27 at a
    rw [z] at a; norm_num at a
  have un : u ≠ 0 := by intro z; rw [z] at h; norm_num at h
  have vo : v 1 = 0 := by
    have a := mul 1 1 one_ne_zero one_ne_zero
    simp only [mul_one] at a; omega
  have pw (a : K) (ha : a ≠ 0) (n : ℕ) : v (a ^ n) = n * v a := by
    induction n with
    | zero => simp [vo]
    | succ n ih => rw [pow_succ, mul _ _ (pow_ne_zero _ ha) ha, ih]; push_cast; ring
  have vu := pw u un 6; rw [c.2.1, vo] at vu
  have e := pw p pn 2
  rw [show p ^ 2 = 3 * u from c.2.2.1, mul 3 u (by norm_num) un] at e
  change v p = 1 at vp; rw [vp] at e; have three : v 3 = 2 := by norm_num at e vu; omega
  have nine : v 9 = 4 := by
    rw [show (9 : K) = 3 ^ 2 by norm_num, pw _ (by norm_num), three]; decide
  have frac (a b : K) (an : a ≠ 0) (bn : b ≠ 0) : v (a / b) = v a - v b := by
    have q := mul (a / b) b (div_ne_zero an bn) bn; rw [div_mul_cancel₀ _ bn] at q; omega
  change v 144 = 4 ∧ v (3 / p) = 1 ∧ v (9 / p ^ 2) = 2 ∧ v (9 / p ^ 3) = 1
  rw [show (144 : K) = 2 ^ 4 * 9 by norm_num, mul _ _ (by norm_num) (by norm_num),
    pw _ (by norm_num), v2, nine, frac 3 p (by norm_num) pn, three, vp,
    frac 9 _ (by norm_num) (pow_ne_zero _ pn), frac 9 _ (by norm_num) (pow_ne_zero _ pn),
    nine, pw _ pn, pw _ pn, vp]
  decide

private lemma basePts {K : Type*} [Field K] [CharZero K] (u : K) (h : u ^ 2 - u + 1 = 0) :
    surf (1 : K) 0 0 4 ∧
      surf (0 : K) 1 0 4 ∧
        num (0 : K) 4 / den u 1 0 0 4 = 1 / 4 ∧ num (1 : K) 4 / den u 0 1 0 4 = u := by
  have z : 1 - u ≠ 0 := by
    intro e; have := (cycl u h).2.2.2.2.1
    rw [e, mul_zero] at this; exact zero_ne_one this
  have d : den u 0 1 0 4 = 8 * (1 - u) := by dsimp [den]; ring
  rw [d]; refine ⟨by norm_num [surf], by norm_num [surf], by norm_num [num, den], ?_⟩
  apply (div_eq_iff (mul_ne_zero (by norm_num) z)).mpr; dsimp [num]
  linear_combination 8 * h

private lemma sqrtPoint : ∃ w : ℤ_[3], w ^ 2 = 31 ∧ ‖w - 1‖ < 1 := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - 31
  have a : Polynomial.aeval (1 : ℤ_[3]) F = -3 * 10 := by norm_num [F, map_ofNat]
  have b : Polynomial.aeval (1 : ℤ_[3]) F.derivative = 2 := by
    norm_num [F, Polynomial.derivative_pow, map_ofNat]
  have c : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p
  have d : ‖(2 : ℤ_[3])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
  obtain ⟨w, e, cl, _⟩ :=
    hensels_lemma (F := F) (a := (1 : ℤ_[3]))
      (by
        rw [a, b, norm_mul, norm_neg, c, d]
        have z := PadicInt.norm_le_one (10 : ℤ_[3]); norm_num; linarith)
  rw [b, d] at cl; refine ⟨w, ?_, cl⟩
  have z : w ^ 2 - 31 = 0 := by simpa [F, map_ofNat] using e
  exact sub_eq_zero.mp z

/-- **Conditional residue and coefficient calculations for cubic Brauer values, assuming the
local model and reciprocity.**
On $w^2=z^3+16x^6+16y^6$ put $\zeta^2-\zeta+1=0$, $\pi=1+\zeta$ and
$s^3=2$. The cyclic class for this cubic extension has parameter
$f=(w+4y^3)/(w+(2\zeta+2)zy+(4-8\zeta)y^3+12x^3)$. Put
$L=(s+1)^2/\pi$. Its equation is $L^3-(3/\pi)L^2-(9/\pi^2)L-9/\pi^3=0$,
with discriminant $144$. The coefficient valuations are taken in a base field
$K$ of characteristic zero that contains $\zeta$ and need not contain $s$. Let
$v:K\to\mathbf Z$ be additive on products of nonzero elements, with $v(\pi)=1$
and $v(2)=0$; the normalized valuation of $\mathbf Q_3(\zeta)$ is such a map.
Then $3/\pi$, $9/\pi^2$ and $9/\pi^3$ have valuations $1,2,1$, and the
discriminant has valuation four. Assume the Eisenstein power basis computes the
local discriminant and that the cubic conductor–discriminant formula gives
twice the conductor exponent. Thus the conductor exponent is two.

Use $\mathcal O/(\pi^2)=\mathbf F_3[\epsilon]/(\epsilon^2)$, with
$\zeta=-1+\epsilon$. On $y=1$ require the numerator and denominator of $f$
to be units. Exactly $27$ triples $(x,z,w)$ remain. They satisfy $w=1$
and $\bar z=-\bar x^2$. For $\bar x=0$ the nine residues give $f=\zeta$;
for $\bar x=1,-1$ the eighteen residues give $f=\zeta^5$. Here the
equalities for $f$ are modulo $\pi^2$. Assume smooth Hensel lifting in $w$
and local reciprocity: the invariant is additive on products, vanishes
on norms, and is trivial on principal units of conductor depth. With the
orientation $\operatorname{inv}(\zeta)=1/3$, the two values are $1/3$ and
$2/3$ modulo one. The points $(1:0:0:4)$ and $(0:1:0:4)$ give $1/4$ and
$\zeta$. The first is the norm of $s^{-2}$. A point of the second invariant
type is $(1:1:-1:\sqrt{31})$, taking the root congruent to one modulo three.

Source: A. Várilly-Alvarado, [Arithmetic of del Pezzo surfaces](https://math.rice.edu/~av15/Files/LeidenLectures.pdf#page=19),
§3.5, pp. 16–19. The surface, cyclic parameter and first two evaluations
are from the notes. The residue counts and the third point are derived. -/
public theorem cubic_brauer_values_on_the_ramified_three_adic_sextic_chart :
    let zeta : DualNumber (ZMod 3) := -1 + DualNumber.eps
    let D := DualNumber (ZMod 3)
    let good (a : D × D × D) :=
      a.2.2 ^ 2 = a.2.1 ^ 3 + 16 * a.1 ^ 6 + 16 ∧
        (a.2.2 + 4).fst ≠ 0 ∧
          TrivSqZeroExt.fst
              (a.2.2 + (2 * zeta + 2) * a.2.1 + (4 - 8 * zeta) + 12 * a.1 ^ 3) ≠
            0
    (∀ (K : Type) [Field K] [CharZero K] (u s : K),
        u ^ 2 - u + 1 = 0 →
          s ^ 3 = 2 →
            let p := 1 + u
            let l := (s + 1) ^ 2 / p
            l ^ 3 - 3 / p * l ^ 2 - 9 / p ^ 2 * l - 9 / p ^ 3 = 0 ∧
              (⟨1, -(3 / p), -(9 / p ^ 2), -(9 / p ^ 3)⟩ : Cubic K).discr = 144 ∧
                (4 : K) / (4 + 12) = 1 / 4 ∧ (4 + 4 : K) / (4 + (4 - 8 * u)) = u) ∧
      (∀ (K : Type) [Field K] [CharZero K] (u : K),
        u ^ 2 - u + 1 = 0 →
          let p := 1 + u
          ∀ v : K → ℤ,
            (∀ a b : K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) →
              v p = 1 →
                v 2 = 0 →
                  v (3 / p) = 1 ∧
                    v (9 / p ^ 2) = 2 ∧
                      v (9 / p ^ 3) = 1 ∧ v 144 = 4 ∧ ∀ c : ℤ, 2 * c = v 144 → c = 2) ∧
      (∀ a, good a ↔ a.2.2 = 1 ∧ a.2.1.fst = -a.1.fst ^ 2) ∧
        Nat.card { a // good a ∧ a.1.fst = 0 } = 9 ∧
          Nat.card { a // good a ∧ a.1.fst ≠ 0 } = 18 ∧
            (∀ (a : D × D × D),
                good a →
                  let n := a.2.2 + 4
                  let d := a.2.2 + (2 * zeta + 2) * a.2.1 + (4 - 8 * zeta) + 12 * a.1 ^ 3
                  n = (if a.1.fst = 0 then zeta else zeta ^ 5) * d ∧
                    ∀ (I : D → ZMod 3),
                      I zeta = 1 →
                        (∀ x y : D, x.fst ≠ 0 → y.fst ≠ 0 → I (x * y) = I x + I y) →
                          I n - I d = (if a.1.fst = 0 then 1 else 2)) ∧
              (∀ (R : Type) [CommRing R] (r : R →+* D),
                  Function.Surjective r →
                    (∀ t b : R,
                        (r b) ^ 2 = r t →
                          TrivSqZeroExt.fst (2 * r b) ≠ 0 →
                            ∃ w : R, w ^ 2 = t ∧ r w = r b) →
                      ∀ a : D × D × D,
                        good a →
                          ∃ x z w : R,
                            w ^ 2 = z ^ 3 + 16 * x ^ 6 + 16 ∧ (r x, r z, r w) = a) ∧
                (∃ w : ℤ_[3], w ^ 2 = (-1) ^ 3 + 16 * 1 ^ 6 + 16 * 1 ^ 6 ∧ ‖w - 1‖ < 1) := by
  intro u D good
  have e (a : OTrip) : good a ↔ tube a = true := by
    unfold tube; rw [decide_eq_true_eq]
    simp only [good, num, den, one_pow, mul_one, u, ze]
  refine ⟨?_, ?_, fun a => (e a).trans (finiteChart.1 a), ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ r s h hs p l; have a := algebra r s h hs; have z := basePts r h
    exact ⟨a.1, a.2.1, by norm_num, by simpa [num, den] using z.2.2.2⟩
  · intro K _ _ r h p v hm vp v2; have z := exponent v hm r h vp v2
    exact ⟨z.2.1, z.2.2.1, z.2.2.2, z.1, fun c eq => by omega⟩
  · classical
      let E :=
      Equiv.subtypeEquivRight
        (fun a : OTrip => and_congr (e a) ((Iff.rfl : a.1.fst = 0 ↔ _)))
    rw [Nat.card_congr E]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact finiteChart.2.2.1
  · classical
      let E :=
      Equiv.subtypeEquivRight
        (fun a : OTrip => and_congr (e a) ((Iff.rfl : a.1.fst ≠ 0 ↔ _)))
    rw [Nat.card_congr E]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact finiteChart.2.2.2
  · intro a g n d; have t := (finiteChart.2.1 a) ((e a).mp g)
    have z : n = (if a.1.fst = 0 then u else u ^ 5) * d := by
      simpa only [n, d, u, num, den, ze, one_pow, mul_one, mul_assoc] using t
    refine ⟨z, ?_⟩; intro I cal add; have dn : d.fst ≠ 0 := g.2.2
    have nn : TrivSqZeroExt.fst u ≠ 0 := by decide
    have val (k : ℕ) (hk : 0 < k) : I (u ^ k) = k * I u := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases h : k = 0
        · subst k; simp
        · have nu : TrivSqZeroExt.fst (u ^ k) ≠ 0 := by
            rw [TrivSqZeroExt.fst_pow]
            exact pow_ne_zero _ nn
          rw [pow_succ, add _ _ nu nn, ih (by omega)]; push_cast; ring
    rw [z]; by_cases h : a.1.fst = 0
    · simp only [h, ite_true, add _ _ nn dn, cal, add_sub_cancel_right]
    · simp only [h, ite_false,
        add _ _
            (by change TrivSqZeroExt.fst (ze ^ 5) ≠ 0; decide :
              TrivSqZeroExt.fst (u ^ 5) ≠ 0)
            dn,
        val 5 (by decide), cal]
      ring_nf; decide
  · rintro R _ r onto lift ⟨x, z, w⟩ h; obtain ⟨xx, hx⟩ := onto x
    obtain ⟨zz, hz⟩ := onto z; obtain ⟨bb, hb⟩ := onto w
    have one : w = 1 := ((finiteChart.1 _).mp ((e _).mp h)).1
    obtain ⟨ww, hw, eq⟩ :=
      lift (zz ^ 3 + 16 * xx ^ 6 + 16) bb
        (by
          rw [map_add, map_add, map_mul, map_pow, map_pow, map_ofNat, hb, hx, hz]
          exact h.1)
        (by rw [hb, one, mul_one]; decide)
    exact ⟨xx, zz, ww, hw, by rw [hx, hz, eq, hb]⟩
  · obtain ⟨w, h, p⟩ := sqrtPoint; refine ⟨w, ?_, p⟩; rw [h]; norm_num

end RamifiedSexticChart
