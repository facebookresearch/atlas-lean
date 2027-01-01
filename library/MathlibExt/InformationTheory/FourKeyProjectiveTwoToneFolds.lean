/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Projective readouts of two-tone folds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups consecutive multiplicative translates into folded
symbols. The real positive sparse-word ratio inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FourKeyProjectiveTwoToneFolds

/-- **Projective folded-increment reading for two positive monomials.** Assume
$r>1$, $c>0$ and positive integers $m,d$. Normalize the word to $x^m+c x^{m+d}$
and fold at $x,rx,r^2x$. At $x=2^j$, divide the second successive increment by
the first. Expansion yields this expression; an offset and a nonzero multiplier
applied to all three symbols at one key cancel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups multiplicative translates into folded symbols
over a finite field. The real two-tone projective comparison is defined here. -/
noncomputable def reading (r c : ℝ) (m d j : ℕ) :=
  let l := r^m; let h := r^(m+d); let u := c*(h-1)/(l-1); let z := (2:ℝ)^d
  (l+h*u*z^j)/(1+u*z^j)

private theorem isolate (A B C D x y z w : ℝ)
    (e : ∀ j < 4, A * x ^ j + B * y ^ j + C * z ^ j + D * w ^ j = 0) :
    A * (x - y) * (x - z) * (x - w) = 0 := by
  linear_combination e 3 (by decide)-(y+z+w)*e 2 (by decide)+
    (y*z+y*w+z*w)*e 1 (by decide)-y*z*w*e 0 (by decide)

private theorem identifyCurve (l h u z L H U Z : ℝ) (pu : 0 < u) (pU : 0 < U)
    (pz : 1 < z) (pZ : 1 < Z) (order : l < h)
    (obs : ∀ j < 4, (l + h * u * z ^ j) / (1 + u * z ^ j) =
      (L + H * U * Z ^ j) / (1 + U * Z ^ j)) :
    l = L ∧ h = H ∧ u = U ∧ z = Z := by
  have nz : 0<z := zero_lt_one.trans pz; have nZ := zero_lt_one.trans pZ
  let a := l-L; let b := u*(h-L); let c := U*(l-H); let d := u*U*(h-H)
  have eq j (hj : j<4) : a*1^j+b*z^j+c*Z^j+d*(z*Z)^j=0 := by
    have e := (div_eq_div_iff (by positivity : 1+u*z^j≠0) (by positivity : 1+U*Z^j≠0)).mp (obs j hj)
    dsimp only [a,b,c,d]; rw [one_pow,mul_pow]; linear_combination e
  have big : 1<z*Z := one_lt_mul_of_lt_of_le pz pZ.le
  have a0 := isolate a b c d 1 z Z (z*Z) eq
  have av := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp a0).resolve_right
    (sub_ne_zero.mpr big.ne))).resolve_right (sub_ne_zero.mpr pZ.ne))).resolve_right
      (sub_ne_zero.mpr pz.ne)
  have top := isolate d a b c (z*Z) 1 z Z (fun j hj ↦ by linear_combination eq j hj)
  have zz : z<z*Z := by nlinarith only [mul_pos nz (sub_pos.mpr pZ)]
  have ZZ : Z<z*Z := by nlinarith only [mul_pos nZ (sub_pos.mpr pz)]
  have dv := ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp top).resolve_right
    (sub_ne_zero.mpr ZZ.ne'))).resolve_right (sub_ne_zero.mpr zz.ne'))).resolve_right
      (sub_ne_zero.mpr big.ne'))
  have lh := sub_eq_zero.mp av
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp dv).resolve_left (mul_pos pu pU).ne')
  subst L; subst H; have e := eq 0 (by decide); have f := eq 1 (by decide)
  simp only [a,b,c,d,sub_self,mul_zero,zero_mul,add_zero,zero_add,pow_zero,pow_one,mul_one] at e f
  have uu : u=U := by apply mul_right_cancel₀ (sub_ne_zero.mpr order.ne'); linear_combination e
  subst U
  have ze : z=Z := by
    apply mul_left_cancel₀ (mul_ne_zero pu.ne' (sub_ne_zero.mpr order.ne'))
    linear_combination f
  exact ⟨rfl,rfl,rfl,ze⟩

/-- **Four geometric keys identify the dilation, both integer powers and relative coefficient.**
Both words have two different positive integer powers and positive coefficients;
the lower coefficient has been normalized to one. The four projective readings at
$1,2,4,8$ agree precisely for identical normalized words and identical dilation
factors greater than one. Neither the powers nor their gap is supplied as data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses folded polynomial evaluations. This blind four-key
inverse from within-block increment ratios is derived here. -/
theorem identify (r R c C : ℝ) (m M d D : ℕ) (pr : 1 < r) (pR : 1 < R) (pc : 0 < c) (pC : 0 < C)
    (pm : 0 < m) (pM : 0 < M) (pd : 0 < d) (pD : 0 < D) :
    (∀ j<4,reading r c m d j=reading R C M D j) ↔ r=R ∧ m=M ∧ d=D ∧ c=C := by
  constructor
  · intro obs; have l := one_lt_pow₀ pr pm.ne'; have L := one_lt_pow₀ pR pM.ne'
    have h := pow_right_strictMono₀ pr (show m<m+d by omega)
    have H := pow_right_strictMono₀ pR (show M<M+D by omega)
    obtain ⟨eq,high,ratio,z⟩ := identifyCurve _ _ _ _ _ _ _ _
      (div_pos (mul_pos pc (sub_pos.mpr (l.trans h))) (sub_pos.mpr l))
      (div_pos (mul_pos pC (sub_pos.mpr (L.trans H))) (sub_pos.mpr L))
      (one_lt_pow₀ (by norm_num : (1:ℝ)<2) pd.ne') (one_lt_pow₀ (by norm_num) pD.ne') h obs
    have gap := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective z; subst D
    change r^(m+d)=R^(M+d) at high; change r^m=R^M at eq
    rw [pow_add,pow_add,eq] at high
    have base := (pow_left_inj₀ (zero_lt_one.trans pr).le (zero_lt_one.trans pR).le pd.ne').mp
      (mul_left_cancel₀ (zero_lt_one.trans L).ne' high)
    subst R; have exponent := (pow_right_strictMono₀ pr).injective eq; subst M
    have cEq := (div_left_inj₀ (sub_ne_zero.mpr l.ne')).mp ratio
    exact ⟨rfl,rfl,rfl,mul_right_cancel₀ (sub_ne_zero.mpr (l.trans h).ne') cEq⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.InformationTheory.FourKeyProjectiveTwoToneFolds
