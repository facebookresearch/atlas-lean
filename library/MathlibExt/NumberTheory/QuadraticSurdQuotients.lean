/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Complete quotients, pure periodicity and the period of a square root

## References

* MIT 18.781, [*Lecture 20: Periodic Continued Fractions, Quadratic Irrationalities*](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/8ff6ae31a851874a11c508ddfa4b754c_MIT18_781S12_lec20.pdf),
  Spring 2012, Steps 1–4 and Theorem 71, pp. 1–4.
* A. S. Nimbran and P. Levrie, [*Patterns in Continued Fractions of Square Roots*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=2),
  JIS 26 (2023), Article 23.2.8, §1.1, p. 2.
-/

namespace GenContFract

/-- **Quadratic-surd update.** For the current pair $(P,Q)$ representing $(P+\sqrt D)/Q$,
let $a=\lfloor(P+\sqrt D)/Q\rfloor$. The next pair is $(aQ-P,(D-(aQ-P)^2)/Q)$,
using integer quotient in the second coordinate.

Source: MIT 18.781, [Lecture 20](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/8ff6ae31a851874a11c508ddfa4b754c_MIT18_781S12_lec20.pdf#page=1),
Spring 2012, Step 1, p. 1. -/
@[expose] public noncomputable def surdCFStep (D : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  let P := ⌊((s.1 : ℝ) + √(D : ℝ)) / s.2⌋ * s.2 - s.1
  (P, (D - P ^ 2) / s.2)

/-- **Exact quadratic-surd update.** Suppose $D$ is positive and nonsquare and $Q\ne0$ divides
$D-P^2$. The updated pair $(P',Q')$ has $Q'\ne0$ and $QQ'=D-P'^2$. Subtracting the original
digit $a$ and inverting carries $(P+s)/Q$ to $(P'+s)/Q'$ for either square root $s$ of $D$.

Source: MIT 18.781, [Lecture 20](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/8ff6ae31a851874a11c508ddfa4b754c_MIT18_781S12_lec20.pdf#page=1),
Spring 2012, Steps 1–3, pp. 1–2, and Step 4 for conjugation.
The MIT 18.781 notes assume $D > 0$; dropping $D > 0$ here is derived here, since the algebraic
update only needs the nonsquare hypothesis once $r^2 = D$ is given. -/
public theorem surdCFStep_spec {D : ℤ} (hsq : ¬IsSquare D) (s : ℤ × ℤ)
    (hQ : s.2 ≠ 0) (hdiv : s.2 ∣ D - s.1 ^ 2) :
    let t := surdCFStep D s
    let a := ⌊((s.1 : ℝ) + √(D : ℝ)) / s.2⌋
    t.2 ≠ 0 ∧ t.2 * s.2 = D - t.1 ^ 2 ∧ ∀ r : ℝ, r ^ 2 = D →
      (((s.1 + r) / s.2) - a)⁻¹ = (t.1 + r) / t.2 := by
  intro t a
  have ht : t.1 = a * s.2 - s.1 := rfl
  have hm : t.2 * s.2 = D - t.1 ^ 2 := Int.ediv_mul_cancel <| by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k + 2 * a * s.1 - a ^ 2 * s.2, ?_⟩
    change D - (a * s.2 - s.1) ^ 2 = _
    linear_combination hk
  have ht₀ : t.2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact hsq ⟨t.1, by linarith only [hm, sq t.1]⟩
  refine ⟨ht₀, hm, fun r hr ↦ ?_⟩
  have e : (t.1 : ℝ) = a * (s.2 : ℝ) - s.1 := by exact_mod_cast ht
  have f : (t.2 : ℝ) * (s.2 : ℝ) = (D : ℝ) - (t.1 : ℝ) ^ 2 := by exact_mod_cast hm
  have q₀ : (s.2 : ℝ) ≠ 0 := by exact_mod_cast hQ
  have q₁ : (t.2 : ℝ) ≠ 0 := by exact_mod_cast ht₀
  have H : (((s.1 + r) / s.2) - a) * ((t.1 + r) / t.2) = 1 := by
    field_simp
    linear_combination hr - f + (t.1 + r : ℝ) * e
  exact inv_eq_of_mul_eq_one_right H

/-- **Complete quotients from integer coordinates.** For a positive nonsquare $D$ and a pair
$(P,Q)$ with $Q\ne0$ dividing $D-P^2$, every updated denominator is nonzero and divides
$D-P_n^2$. The $n$th complete quotient is $(P_n+\sqrt D)/Q_n$.

Source: MIT 18.781, [Lecture 20](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/8ff6ae31a851874a11c508ddfa4b754c_MIT18_781S12_lec20.pdf#page=1),
Spring 2012, Steps 1–3, pp. 1–2. -/
public theorem surdCFStep_iterate {D : ℤ} (hD : 0 < D) (hsq : ¬IsSquare D) (s : ℤ × ℤ)
    (hQ : s.2 ≠ 0) (hdiv : s.2 ∣ D - s.1 ^ 2) (n : ℕ) :
    let t := (surdCFStep D)^[n] s
    t.2 ≠ 0 ∧ t.2 ∣ D - t.1 ^ 2 ∧
      (fun z : ℝ ↦ (Int.fract z)⁻¹)^[n] ((s.1 + √(D : ℝ)) / s.2) = (t.1 + √(D : ℝ)) / t.2 := by
  induction n with
  | zero => exact ⟨hQ, hdiv, rfl⟩
  | succ n ih =>
    obtain ⟨hq, hd, he⟩ := ih
    obtain ⟨hq', hd', he'⟩ := surdCFStep_spec hsq _ hq hd
    simp only [Function.iterate_succ_apply', he]
    exact ⟨hq', ⟨_, hd'.symm⟩, he' _ (Real.sq_sqrt (by exact_mod_cast hD.le))⟩

end GenContFract

namespace GenContFract.SurdPeriod

private noncomputable abbrev X (D : ℤ) (s : ℤ × ℤ) : ℝ := (s.1 + √(D : ℝ)) / s.2
private noncomputable abbrev Y (D : ℤ) (s : ℤ × ℤ) : ℝ := (s.1 - √(D : ℝ)) / s.2
private abbrev Valid (D : ℤ) (s : ℤ × ℤ) := s.2 ≠ 0 ∧ s.2 ∣ D - s.1 ^ 2
private abbrev Red (D : ℤ) (s : ℤ × ℤ) := 1 < X D s ∧ -1 < Y D s ∧ Y D s < 0
private noncomputable abbrev T (z : ℝ) := (Int.fract z)⁻¹

variable {D : ℤ} (hd : 0 < D) (hn : ¬IsSquare D)

include hd hn

private theorem irr (s : ℤ × ℤ) (v : Valid D s) : Irrational (X D s) :=
  (((irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hn).intCast_add _).div_intCast v.1

private theorem step_spec (s : ℤ × ℤ) (v : Valid D s) :
    Valid D (surdCFStep D s) ∧ X D (surdCFStep D s) = T (X D s) ∧
    Y D (surdCFStep D s) = (Y D s - ⌊X D s⌋)⁻¹ := by
  obtain ⟨h₀, he, h⟩ := surdCFStep_spec hn s v.1 v.2
  have hsq := Real.sq_sqrt (show 0 ≤ (D : ℝ) by exact_mod_cast hd.le)
  exact ⟨⟨h₀, ⟨_, he.symm⟩⟩, (h _ hsq).symm, by simpa [X, Y, sub_eq_add_neg] using
    (h (-√(D : ℝ)) (by simpa using hsq)).symm⟩

omit hd hn in
private theorem one_lt_T {z : ℝ} (hz : Irrational z) : 1 < T z := by
  apply one_lt_inv_iff₀.mpr
  refine ⟨(Int.fract_nonneg z).lt_of_ne' (fun he ↦ ?_), Int.fract_lt_one z⟩
  obtain ⟨i, hi⟩ := Int.fract_eq_zero_iff.mp he
  exact hz ⟨i, by simpa using hi⟩

omit hd hn in
private theorem next_bar {y z : ℝ} (hy : y < 0) (hz : 1 < z) :
    -1 < (y - ⌊z⌋)⁻¹ ∧ (y - ⌊z⌋)⁻¹ < 0 := by
  have ha : (1 : ℝ) ≤ ⌊z⌋ := by
    exact_mod_cast (Int.le_floor.mpr (by simpa using hz.le) : (1 : ℤ) ≤ ⌊z⌋)
  have H : 1 < (⌊z⌋ : ℝ) - y := by linarith
  have he : (y - ⌊z⌋)⁻¹ = -((⌊z⌋ : ℝ) - y)⁻¹ := by rw [← inv_neg]; congr 1; ring
  rw [he]
  have := inv_lt_one_of_one_lt₀ H
  have := inv_pos.mpr (zero_lt_one.trans H)
  constructor <;> linarith

private theorem red_step {s : ℤ × ℤ} (v : Valid D s) (h : Red D s) : Red D (surdCFStep D s) := by
  obtain ⟨_, hx, hy⟩ := step_spec hd hn s v
  exact ⟨hx ▸ one_lt_T (irr hd hn s v), hy ▸ next_bar h.2.2 h.1⟩

private theorem recover_floor {s : ℤ × ℤ} (v : Valid D s) (h : Red D s) :
    ⌊-(Y D (surdCFStep D s))⁻¹⌋ = ⌊X D s⌋ := by
  rw [(step_spec hd hn s v).2.2, inv_inv]
  apply Int.floor_eq_iff.mpr
  obtain ⟨_, hl, hu⟩ := h
  constructor <;> linarith

private theorem eq_of_X {s u : ℤ × ℤ} (vs : Valid D s) (vu : Valid D u)
    (he : X D s = X D u) : s = u := by
  have hs : (s.2 : ℝ) ≠ 0 := by exact_mod_cast vs.1
  have hu : (u.2 : ℝ) ≠ 0 := by exact_mod_cast vu.1
  have H := (div_eq_div_iff hs hu).mp he
  have hq : s.2 = u.2 := by
    by_contra h
    have hne : ((s.2 - u.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
    apply ((irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hn).ne_rational
      (s.1 * u.2 - u.1 * s.2) (s.2 - u.2)
    rw [eq_div_iff hne]; push_cast; linarith only [H]
  refine Prod.ext ?_ hq
  rw [hq] at H
  have := (mul_right_cancel₀ hu H)
  exact_mod_cast add_right_cancel this

-- The reduced pairs form a finite set. The conjugate recovers the previous digit,
-- so the update is injective there and no transient segment is possible.
private theorem red_return {s : ℤ × ℤ} (v : Valid D s) (h : Red D s) :
    ∃ l : ℕ, 0 < l ∧ (surdCFStep D)^[l] s = s := by
  let A := {u : ℤ × ℤ | Valid D u ∧ Red D u}
  have hfin : A.Finite := by
    apply ((Set.finite_Icc (-D) D).prod (Set.finite_Icc 0 (2 * D))).subset
    rintro ⟨P, Q⟩ ⟨⟨hq, _⟩, hx, hy, hy'⟩
    have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < D by exact_mod_cast hd)
    change 1 < ((P : ℝ) + √(D : ℝ)) / Q at hx
    change -1 < ((P : ℝ) - √(D : ℝ)) / Q at hy
    change ((P : ℝ) - √(D : ℝ)) / Q < 0 at hy'
    have hq' : 0 < (Q : ℝ) := by
      by_contra! H
      have H' : (Q : ℝ) < 0 := H.lt_of_ne (by exact_mod_cast hq)
      have h₁ := (lt_div_iff_of_neg H').mp hx
      have h₂ := (div_lt_iff_of_neg H').mp hy'
      linarith
    have h₁ := (lt_div_iff₀ hq').mp hx
    have h₂ := (div_lt_iff₀ hq').mp hy'
    have hsD : √(D : ℝ) ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hd))
    change (-D ≤ P ∧ P ≤ D) ∧ (0 ≤ Q ∧ Q ≤ 2 * D)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact_mod_cast (show -(D : ℝ) ≤ (P : ℝ) by linarith)
    · exact_mod_cast (show (P : ℝ) ≤ D by linarith)
    · exact_mod_cast hq'.le
    · exact_mod_cast (show (Q : ℝ) ≤ 2 * D by linarith)
  let := hfin.fintype
  let F (u : A) : A := ⟨surdCFStep D u, (step_spec hd hn _ u.2.1).1, red_step hd hn u.2.1 u.2.2⟩
  have inj : Function.Injective F := by
    intro u w he
    have E : surdCFStep D u = surdCFStep D w := congrArg Subtype.val he
    have ha := (recover_floor hd hn u.2.1 u.2.2).symm.trans
      ((congrArg (fun t ↦ ⌊-(Y D t)⁻¹⌋) E).trans (recover_floor hd hn w.2.1 w.2.2))
    have ht := (step_spec hd hn _ u.2.1).2.1.symm.trans
      ((congrArg (X D) E).trans (step_spec hd hn _ w.2.1).2.1)
    have hf := inv_injective ht
    exact Subtype.ext (eq_of_X hd hn u.2.1 w.2.1 (by
      change Int.fract (X D u) = Int.fract (X D w) at hf
      rw [Int.fract, Int.fract, ha] at hf; linarith))
  obtain ⟨l, hl, hre⟩ := Function.mem_periodicPts.mp (inj.mem_periodicPts (⟨s, v, h⟩ : A))
  have hsem : Function.Semiconj (Subtype.val : A → ℤ × ℤ) F (surdCFStep D) := fun _ ↦ rfl
  exact ⟨l, hl, ((hsem.iterate_right l) _).symm.trans (congrArg Subtype.val hre.eq)⟩


private theorem return_red {s : ℤ × ℤ} (v : Valid D s) {l : ℕ} (hl : 0 < l)
    (ret : (surdCFStep D)^[l] s = s) : Red D s := by
  let u (i : ℕ) := (surdCFStep D)^[i] s
  let x (i : ℕ) := X D (u i)
  let y (i : ℕ) := Y D (u i)
  have hv (i : ℕ) : Valid D (u i) := by
    have h := surdCFStep_iterate hd hn s v.1 v.2 i
    exact ⟨h.1, h.2.1⟩
  have period (i : ℕ) : u (i + l) = u i := by simp only [u, Function.iterate_add_apply, ret]
  have hxs (i : ℕ) : x (i + 1) = T (x i) := by
    simpa only [x, u, Function.iterate_succ_apply'] using (step_spec hd hn _ (hv i)).2.1
  have hys (i : ℕ) : y (i + 1) = (y i - ⌊x i⌋)⁻¹ := by
    simpa only [x, y, u, Function.iterate_succ_apply'] using (step_spec hd hn _ (hv i)).2.2
  have hx (i : ℕ) : 1 < x i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    change 1 < X D (u i)
    rw [← period i, hk]
    change 1 < x (i + k + 1)
    rw [hxs]
    exact one_lt_T (irr hd hn _ (hv _))
  have hdig (i : ℕ) : (1 : ℝ) ≤ ⌊x i⌋ := by
    exact_mod_cast (Int.le_floor.mpr (by simpa using (hx i).le) : (1 : ℤ) ≤ ⌊x i⌋)
  have hsqrt := Real.sqrt_pos.mpr (show (0 : ℝ) < D by exact_mod_cast hd)
  have hdiff (i : ℕ) : x i ≠ y i := by
    intro H
    have hq : ((u i).2 : ℝ) ≠ 0 := by exact_mod_cast (hv i).1
    change _ / ((u i).2 : ℝ) = _ / _ at H
    have := (div_left_inj₀ hq).mp H
    linarith
  -- If both conjugates stayed positive, their separation would increase strictly
  -- at each step, contradicting return to the starting pair.
  have hnon : ∃ i, y i ≤ 0 := by
    by_contra! H
    have hy (i : ℕ) : 1 < y i := by
      have h := congrArg Inv.inv (hys i)
      rw [inv_inv] at h
      linarith [inv_pos.mpr (H (i + 1)), hdig i]
    have hinc : StrictMono (fun i ↦ |x i - y i|) := by
      apply strictMono_nat_of_lt_succ
      intro i
      have qx := congrArg Inv.inv (hxs i)
      change (x (i + 1))⁻¹ = ((x i - ⌊x i⌋)⁻¹)⁻¹ at qx
      rw [inv_inv] at qx
      have qy := congrArg Inv.inv (hys i)
      rw [inv_inv] at qy
      have ex : (x i - y i) * (x (i + 1) * y (i + 1)) = -(x (i + 1) - y (i + 1)) := by
        have h₁ := qx.symm
        have h₂ := qy.symm
        rw [← one_div, eq_div_iff (zero_lt_one.trans (hx _)).ne'] at h₁
        rw [← one_div, eq_div_iff (zero_lt_one.trans (hy _)).ne'] at h₂
        linear_combination y (i + 1) * h₁ - x (i + 1) * h₂
      have H' := congrArg abs ex
      simp only [abs_mul, abs_of_pos (zero_lt_one.trans (hx _)),
        abs_of_pos (zero_lt_one.trans (hy _)), abs_neg] at H'
      have hprod := one_lt_mul_of_lt_of_le (hx (i + 1)) (hy (i + 1)).le
      linarith [mul_pos (abs_pos.mpr (sub_ne_zero.mpr (hdiff i))) (sub_pos.mpr hprod)]
    have hi := hinc hl
    simp [x, y, u, ret] at hi
  obtain ⟨i, hi⟩ := hnon
  have hseed : y (i + 1) < 0 := by rw [hys, inv_lt_zero]; linarith [hdig i]
  have hafter (j : ℕ) : -1 < y (i + 1 + j + 1) ∧ y (i + 1 + j + 1) < 0 := by
    induction j with
    | zero => simpa only [Nat.add_zero, hys (i + 1)] using next_bar hseed (hx (i + 1))
    | succ j ih => rw [hys]; exact next_bar ih.2 (hx _)
  have hret : Function.IsPeriodicPt (surdCFStep D) l s := ret
  have hit (m : ℕ) : u (m*l) = s := (hret.const_mul m).eq
  have hle : i + 2 ≤ (i + 2)*l := Nat.le_mul_of_pos_right _ hl
  have H := hafter ((i + 2)*l - (i + 2))
  rw [show i + 1 + ((i + 2)*l - (i + 2)) + 1 = (i + 2)*l by omega] at H
  exact ⟨hx 0, by simpa only [y, hit] using H⟩

omit hd hn

/-- **Galois's pure periodicity criterion.** Let $D>0$ be nonsquare and let $P,Q$ be integers
with $Q\ne0$ and $Q\mid D-P^2$. Put $x=(P+\sqrt D)/Q$ and $y=(P-\sqrt D)/Q$.
The regular continued fraction of $x$ returns to its initial complete quotient after a positive
number of steps if and only if $x>1$ and $-1<y<0$.

Source: MIT 18.781, [Lecture 20](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/8ff6ae31a851874a11c508ddfa4b754c_MIT18_781S12_lec20.pdf#page=3),
Spring 2012, Theorem 71, pp. 3–4; the integral coordinates are those of Step 0, p. 1. -/
public theorem _root_.GenContFract.purely_periodic_surd_iff {D P Q : ℤ} (hd : 0 < D)
    (hn : ¬IsSquare D) (hq : Q ≠ 0) (hv : Q ∣ D - P ^ 2) :
    let x := (P + √(D : ℝ)) / Q
    let y := (P - √(D : ℝ)) / Q
    (∃ l : ℕ, 0 < l ∧ (fun z : ℝ ↦ (Int.fract z)⁻¹)^[l] x = x) ↔
      1 < x ∧ -1 < y ∧ y < 0 := by
  intro x y
  let s := (P, Q)
  have v : Valid D s := ⟨hq, hv⟩
  constructor
  · rintro ⟨l, hl, h⟩
    have he := surdCFStep_iterate hd hn s hq hv l
    exact return_red hd hn v hl (eq_of_X hd hn ⟨he.1, he.2.1⟩ v (he.2.2.symm.trans h))
  · intro h
    obtain ⟨l, hl, hret⟩ := red_return hd hn v h
    exact ⟨l, hl, by simpa only [hret] using (surdCFStep_iterate hd hn s hq hv l).2.2⟩


/-- **Palindromic period of a square root.** For positive nonsquare $D$, write $a_n$ for the
successive partial quotients of $\sqrt D$. Starting with $a_1$, the complete quotients are
periodic. If $L$ is their least period, then $a_L=2a_0$ and $a_i=a_{L-i}$ for $0<i<L$.

Source: A. S. Nimbran and P. Levrie, [*Patterns in Continued Fractions of Square Roots*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.pdf#page=2),
JIS 26 (2023), Article 23.2.8, §1.1, p. 2. -/
public theorem _root_.GenContFract.sqrt_period_palindrome {D : ℤ} (hd : 0 < D) (hn : ¬IsSquare D) :
    let z := √(D : ℝ)
    let f := fun x : ℝ ↦ (Int.fract x)⁻¹
    let a := fun i : ℕ ↦ ⌊f^[i] z⌋
    let L := Function.minimalPeriod f (f z)
    0 < L ∧ a L = 2 * a 0 ∧ ∀ i : ℕ, 0 < i → i < L → a i = a (L - i) := by
  intro z f a L
  let s : ℤ × ℤ := (⌊z⌋, 1)
  let u (i : ℕ) := (surdCFStep D)^[i] s
  let x (i : ℕ) := X D (u i)
  let y (i : ℕ) := Y D (u i)
  have h₀ : X D s = ⌊z⌋ + z := by simp [X, s, z]
  have h₁ : Y D s = ⌊z⌋ - z := by simp [Y, s, z]
  have hir : Irrational z := (irrational_sqrt_intCast_iff_of_nonneg hd.le).mpr hn
  have hlt : (⌊z⌋ : ℝ) < z := (Int.floor_le z).lt_of_ne fun H ↦ hir ⟨⌊z⌋, by simpa using H⟩
  have hv : Valid D s := ⟨one_ne_zero, one_dvd _⟩
  have hr : Red D s := by
    rw [Red, h₀, h₁]
    have hz : 1 ≤ z := (Real.le_sqrt (by norm_num) (by exact_mod_cast hd.le)).mpr (by
      norm_num; exact_mod_cast hd)
    have ha : (1 : ℝ) ≤ ⌊z⌋ := by
      exact_mod_cast (Int.le_floor.mpr (by simpa using hz) : (1 : ℤ) ≤ ⌊z⌋)
    have := Int.lt_floor_add_one z
    exact ⟨by linarith, by linarith, by linarith⟩
  have forward (i : ℕ) := surdCFStep_iterate hd hn s hv.1 hv.2 i
  have valid (i : ℕ) : Valid D (u i) := ⟨(forward i).1, (forward i).2.1⟩
  have red (i : ℕ) : Red D (u i) := by
    induction i with
    | zero => exact hr
    | succ i ih => simpa only [u, Function.iterate_succ_apply'] using red_step hd hn (valid i) ih
  have fx : f (X D s) = f z := by simp only [h₀, f, Int.fract_intCast_add]
  have hex (i : ℕ) : f^[i] (X D s) = x i := (forward i).2.2
  have hxpos (i : ℕ) (hi : 0 < i) : f^[i] z = x i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    simpa only [Function.iterate_succ_apply, fx] using hex (j + 1)
  obtain ⟨m, hm, hm'⟩ := red_return hd hn hv hr
  have hp : Function.IsPeriodicPt f m (X D s) := (hex m).trans (congrArg (X D) hm')
  have hmper := Function.mem_periodicPts.mpr ⟨m, hm, hp⟩
  have hL : L = Function.minimalPeriod f (X D s) := by
    change Function.minimalPeriod f (f z) = _
    rw [← fx, Function.minimalPeriod_apply hmper]
  have hLpos : 0 < L := hL ▸ hp.minimalPeriod_pos hm
  have ret : u L = s := eq_of_X hd hn (valid L) hv ((hex L).symm.trans
    (hL ▸ (Function.isPeriodicPt_minimalPeriod f (X D s)).eq))
  have hfloor : ⌊X D s⌋ = 2 * ⌊z⌋ := by rw [h₀, Int.floor_intCast_add]; ring
  have hy (i : ℕ) : y (i + 1) = (y i - ⌊x i⌋)⁻¹ := by
    simpa only [x, y, u, Function.iterate_succ_apply'] using (step_spec hd hn _ (valid i)).2.2
  -- The negated reciprocal conjugates trace the same cycle backwards.
  let w (i : ℕ) := -(y (i + 1))⁻¹
  have hw (i : ℕ) : w i = (⌊x i⌋ : ℝ) - y i := by simp only [w, hy i, inv_inv]; ring
  have hwf (i : ℕ) : ⌊w i⌋ = ⌊x i⌋ := by
    rw [hw, Int.floor_eq_iff]; obtain ⟨_, hl', hu'⟩ := red i
    change -1 < y i at hl'; change y i < 0 at hu'; constructor <;> linarith
  have hback (i : ℕ) : f (w (i + 1)) = w i := by
    change (w (i + 1) - ⌊w (i + 1)⌋)⁻¹ = _
    rw [hwf, hw, sub_sub_cancel_left, inv_neg]
  have seed : w L = X D s := by
    rw [hw]; change (⌊X D (u L)⌋ : ℝ) - Y D (u L) = X D s
    rw [ret, hfloor, h₀, h₁]; push_cast; ring
  have rev (i : ℕ) (hi : i ≤ L) : x i = w (L - i) := by
    induction i with
    | zero => change X D s = w (L - 0); simpa only [Nat.sub_zero] using seed.symm
    | succ i ih =>
      rw [← hex, Function.iterate_succ_apply', hex, ih (by omega),
        show L - i = (L - (i + 1)) + 1 by omega, hback]
  refine ⟨hLpos, ?_, fun i hi hiL ↦ ?_⟩
  · change ⌊f^[L] z⌋ = 2 * ⌊z⌋
    rw [hxpos _ hLpos]; change ⌊X D (u L)⌋ = _; rwa [ret]
  · change ⌊f^[i] z⌋ = ⌊f^[L - i] z⌋
    rw [hxpos _ hi, hxpos _ (by omega), rev i hiL.le, hwf]

end GenContFract.SurdPeriod
