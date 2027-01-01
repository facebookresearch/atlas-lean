/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regular extensions of a Diophantine triple

## References

* M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining smaller
  elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, pp. 1–2, equation (1.1).
-/

namespace MetaMathlibExt

private lemma first_sq (a b c r s t : ℤ) (hr : r ^ 2 = a * b + 1)
    (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    a * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1 = (a * t + r * s) ^ 2 := by
  linear_combination -(a ^ 2) * ht - (s ^ 2) * hr - (a * b + 1) * hs

private lemma three_sq (a b c r s t : ℤ) (hr : r ^ 2 = a * b + 1)
    (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    let d := a + b + c + 2 * a * b * c + 2 * r * s * t
    a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 := by
  dsimp only; refine ⟨first_sq a b c r s t hr hs ht,?_,?_⟩
  · linear_combination -(b ^ 2) * hs - (t ^ 2) * hr - (a * b + 1) * ht
  · linear_combination -(c ^ 2) * hr - (t ^ 2) * hs - (a * c + 1) * ht

private lemma regular_poly (a b c r s t X : ℤ) (hr : r ^ 2 = a * b + 1)
    (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    let A := a + b + c + 2 * a * b * c
    (X + c - a - b) ^ 2 - 4 * (a * b + 1) * (c * X + 1) =
      (X - (A + 2 * r * s * t)) * (X - (A - 2 * r * s * t)) := by
  dsimp only
  calc
    _ = (X - (a + b + c + 2 * a * b * c)) ^ 2 -
        4 * ((a * b + 1) * (a * c + 1) * (b * c + 1)) := by ring
    _ = _ := by rw [← hr,← hs,← ht]; ring

/-- **The upper regular extension of a Diophantine triple.** Let $a,b,c \in \mathbb{N}$ satisfy
$0 < a < b$, and let $r,s,t \in \mathbb{N}$ satisfy $r^2=ab+1$, $s^2=ac+1$, and $t^2=bc+1$.
Put $d=a+b+c+2abc+2rst$. Then $c<d$, $ad+1=(at+rs)^2$, $bd+1=(bs+rt)^2$, and $cd+1=(cr+st)^2$.

Cipu, Dujella and Fujita assume $b < c$; the statement without $b < c$ and the displayed square
witnesses are derived here.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, pp. 1–2,
formula preceding (1.1). -/
public theorem diophantine_triple_upper_extension {a b c r s t : ℕ} (ha : 0 < a)
    (hab : a < b) (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    let d := a + b + c + 2 * a * b * c + 2 * r * s * t
    c < d ∧ a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 := by
  dsimp only; refine ⟨by omega,?_⟩
  have H := three_sq a b c r s t (by exact_mod_cast hr) (by exact_mod_cast hs)
    (by exact_mod_cast ht)
  dsimp only at H
  exact_mod_cast H

/-- **Every positive Diophantine triple extends.** Let $a,b,c \in \mathbb{N}$ satisfy $0 < a < b$
such that $ab+1$, $ac+1$, and $bc+1$ are squares. Then there is $d > c$ such that $ad+1$, $bd+1$,
and $cd+1$ are squares. Dujella states this for $b < c$; the case without $b < c$ is proved here.

Source: A. Dujella,
[*Diophantine m-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/congo2024.pdf),
printed slide 9, Arkin–Hoggatt–Straus extension. -/
public theorem exists_larger_diophantine_fourth {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a * b + 1)) (hs : IsSquare (a * c + 1))
    (ht : IsSquare (b * c + 1)) :
    ∃ d : ℕ, c < d ∧ IsSquare (a * d + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1) := by
  obtain ⟨r,hr⟩ := hr; obtain ⟨s,hs⟩ := hs; obtain ⟨t,ht⟩ := ht
  obtain ⟨hd,h₁,h₂,h₃⟩ := diophantine_triple_upper_extension ha hab
    (by simpa [sq] using hr.symm) (by simpa [sq] using hs.symm) (by simpa [sq] using ht.symm)
  exact ⟨_,hd,⟨a * t + r * s,by simpa [sq] using h₁⟩,⟨b * s + r * t,by simpa [sq] using h₂⟩,
    ⟨c * r + s * t,by simpa [sq] using h₃⟩⟩

/-- **The two roots of the regularity equation.** Suppose $ab+1=r^2$, $ac+1=s^2$ and
$bc+1=t^2$ in the integers. The integer solutions of $(X+c-a-b)^2=4(ab+1)(cX+1)$ are
precisely $X=a+b+c+2abc\pm2rst$.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, (1.1), pp. 1–2. The
source treats positive triples with positive $r,s,t$; the root formula for arbitrary integers is
derived here. -/
public theorem diophantine_regularity_roots {a b c r s t : ℤ} (hr : r ^ 2 = a * b + 1)
    (hs : s ^ 2 = a * c + 1) (ht : t ^ 2 = b * c + 1) (X : ℤ) :
    (X + c - a - b) ^ 2 = 4 * (a * b + 1) * (c * X + 1) ↔
      X = a + b + c + 2 * a * b * c + 2 * r * s * t ∨
      X = a + b + c + 2 * a * b * c - 2 * r * s * t := by
  rw [← sub_eq_zero,regular_poly a b c r s t X hr hs ht,mul_eq_zero,sub_eq_zero,sub_eq_zero]

private lemma no_self_square {x : ℤ} (hx : 0 < x) (z : ℤ) : x*x+1 ≠ z^2 := by
  intro h
  have hz : |z|^2 = z^2 := sq_abs z
  by_cases hl : |z| ≤ x
  · nlinarith [mul_self_le_mul_self (abs_nonneg z) hl]
  · have ht : x+1 ≤ |z| := by omega
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ x+1) ht]

/-- **Descent by the lower regular root.** Let $a,b,c$ be integers with $0<a<b<c$, and let
$r,s,t$ be positive integers with $r^2=ab+1$, $s^2=ac+1$ and $t^2=bc+1$. Put
$e=a+b+c+2abc-2rst$. Then $0\le e<c$, $e\ne a$, $e\ne b$, $ae+1=(at-rs)^2$,
$be+1=(bs-rt)^2$ and $ce+1=(cr-st)^2$. Moreover $c\ge a+b+2r$, with equality exactly when
$e=0$.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, p. 2,
paragraph describing the other root of (1.1). The inequality $c\ge a+b+2r$, the relations
$e\ne a$ and $e\ne b$, and the displayed square witnesses are derived here. -/
public theorem diophantine_lower_regular_descent {a b c r s t : ℤ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hr₀ : 0 < r) (hs₀ : 0 < s) (ht₀ : 0 < t) (hr : r ^ 2 = a * b + 1)
    (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    let e := a + b + c + 2 * a * b * c - 2 * r * s * t
    0 ≤ e ∧ e < c ∧ a + b + 2 * r ≤ c ∧ (e = 0 ↔ c = a + b + 2 * r) ∧ e ≠ a ∧ e ≠ b ∧
      a * e + 1 = (a * t - r * s) ^ 2 ∧ b * e + 1 = (b * s - r * t) ^ 2 ∧
      c * e + 1 = (c * r - s * t) ^ 2 := by
  let e := a + b + c + 2 * a * b * c - 2 * r * s * t
  let D := a + b + c + 2 * a * b * c + 2 * r * s * t
  have hD : c < D := by
    have hb₀ := ha.trans hab; have hc₀ := hb₀.trans hbc
    have h1 : 0 < 2 * a * b * c := by positivity
    have h2 : 0 < 2 * r * s * t := by positivity
    dsimp [D]; linarith
  have hsq := three_sq a b c r s (-t) hr hs (by simpa using ht)
  dsimp only at hsq
  have H : a * e + 1 = (a * t - r * s) ^ 2 ∧ b * e + 1 = (b * s - r * t) ^ 2 ∧
      c * e + 1 = (c * r - s * t) ^ 2 := by
    dsimp [e]; constructor <;> first | linear_combination hsq.1 | constructor
    · linear_combination hsq.2.1
    · linear_combination hsq.2.2
  have he : 0 ≤ e := by
    by_contra! h; nlinarith [mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) (by omega : 0 ≤ b),
      sq_nonneg (b * s - r * t),H.2.1]
  have hc := regular_poly a b c r s t c hr hs ht
  change _ = (c - D) * (c - e) at hc
  have hneg : (c - D) * (c - e) < 0 := by
    rw [← hc]
    have h₁ : (b - a) ^ 2 ≤ c ^ 2 := by
      nlinarith [sq_le_sq' (by omega : -c ≤ b - a) (by omega : b - a ≤ c)]
    have hab₁ : 1 ≤ a * b := Int.mul_pos ha (by omega)
    have h₂ : c ^ 2 ≤ a * b * c ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hab₁ (sq_nonneg c)
    nlinarith [mul_pos (show 0 < a + b by omega) (show 0 < c by omega)]
  have hel : e < c := by
    by_contra! hn; exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
  have hP := regular_poly a b c r s t 0 hr hs ht
  change _ = (0 - D) * (0 - e) at hP
  have hfac : (c - a - b - 2 * r) * (c - a - b + 2 * r) = D * e := by linear_combination hP - 4 * hr
  have har : a < 2 * r := by
    have hh := mul_le_mul_of_nonneg_left hab.le ha.le
    by_contra! h; have hl : r ≤ a := by omega
    nlinarith [mul_self_le_mul_self hr₀.le hl]
  have hpos : 0 < c - a - b + 2 * r := by omega
  have hge : 0 ≤ c - a - b - 2 * r := by
    by_contra! h; apply (mul_neg_of_neg_of_pos h hpos).not_ge
    rw [hfac]; exact mul_nonneg (by omega : 0 ≤ D) he
  refine ⟨he,hel,by omega,⟨?_,?_⟩,?_,?_,H⟩
  · intro h; change e = 0 at h
    have := (mul_eq_zero.mp (hfac.trans (by rw [h,mul_zero]))).resolve_right hpos.ne'; omega
  · intro h; have hzero : D * e = 0 := by rw [← hfac,show c - a - b - 2 * r = 0 by omega,zero_mul]
    exact (mul_eq_zero.mp hzero).resolve_left (by omega)
  · intro h; change e = a at h
    exact no_self_square ha _ (h ▸ H.1)
  · intro h; change e = b at h
    exact no_self_square (ha.trans hab) _ (h ▸ H.2.1)

end MetaMathlibExt
