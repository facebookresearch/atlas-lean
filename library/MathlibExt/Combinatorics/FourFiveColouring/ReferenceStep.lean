/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.InitialState
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local truncation errors of the deterministic normalized trajectory. Selections arrive
with normalized coefficient $\theta=\eta/d$; survival has coefficient $z=\eta\beta$.
The error in each coordinate is quadratic, including at either initially empty grade. -/

@[expose] public section

namespace FourFiveColouring

namespace ExposureSchedule

/-- **Uniform coefficient for reference truncation.** For a density cap $L$ take $12(1+L)(8+3L)^2$
as the coefficient of the squared mesh width.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def defect (L : ℝ) := 12 * (1 + L) * (8 + 3*L)^2

private theorem defects {ℓ L a u s z η : ℝ} (l0 : 0 ≤ ℓ) (lL : ℓ ≤ L)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (p : 0 ≤ η) (v : η ≤ z) (z1 : z ≤ 1) :
    let b := a*(1-z)
    let r := s+η*u
    let E := 12 * (1+L)*z^2
    |ℓ*b^3 - (1-3*z)*(ℓ*a^3)| ≤ E ∧
    |3*ℓ*r*b^2 - ((1-2*z)*(3*ℓ*s*a^2)+3*ℓ*η*u*a^2)| ≤ E ∧
    |3*ℓ*r^2*b - ((1-z)*(3*ℓ*s^2*a)+6*ℓ*s*a*η*u)| ≤ E := by
  intro b r E
  let h := η*u
  have z0 := p.trans v
  have h0 : 0 ≤ h := mul_nonneg p u0
  have hz : h ≤ z := (mul_le_of_le_one_right p u1).trans v
  have haz : h*z ≤ z^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hz z0
  have hb := sub_nonneg.mpr z1
  have hL := l0.trans lL
  have A (n : ℕ) : ℓ*a^n ≤ L := (mul_le_of_le_one_right l0 (pow_le_one₀ a0 a1)).trans lL
  have absbound {X : ℝ} (hx : |X| ≤ 4*z^2) (m : ℕ) (hm : m ≤ 3) (n : ℕ) :
      |(m:ℝ)*ℓ*a^n*X| ≤ E := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h := mul_le_mul (by exact_mod_cast hm : (m:ℝ) ≤ 3) (A n) (by positivity) (by norm_num)
    calc
      _ ≤ (3*L)*(4*z^2) := mul_le_mul ((by linarith only [h] : (m:ℝ)*ℓ*a^n ≤ 3*L)) hx
        (abs_nonneg _) (by positivity)
      _ ≤ _ := by dsimp [E]; nlinarith only [sq_nonneg z]
  constructor
  · have eq : ℓ*b^3-(1-3*z)*(ℓ*a^3) = (1:ℕ)*ℓ*a^3*(z^2*(3-z)) := by dsimp [b]; ring
    rw [eq]; apply absbound _ 1 (by decide)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    nlinarith only [sq_nonneg z, mul_nonneg (sq_nonneg z) z0]
  constructor
  · have eq : 3*ℓ*r*b^2-((1-2*z)*(3*ℓ*s*a^2)+3*ℓ*η*u*a^2) =
        (3:ℕ)*ℓ*a^2*(s*z^2 - h*z*(2-z)) := by dsimp [b,r,h]; ring
    rw [eq]; apply absbound _ 3 (by decide)
    have h1 := mul_le_mul_of_nonneg_right s1 (sq_nonneg z)
    have h2 := mul_le_mul haz (show 2-z ≤ 2 by linarith) (by linarith) (sq_nonneg z)
    apply abs_le.mpr; constructor <;> nlinarith only [h1, h2, sq_nonneg z,
      mul_nonneg s0 (sq_nonneg z), mul_nonneg (mul_nonneg h0 z0) (by linarith : 0 ≤ 2-z)]
  · have eq : 3*ℓ*r^2*b-((1-z)*(3*ℓ*s^2*a)+6*ℓ*s*a*η*u) =
        (3:ℕ)*ℓ*a^1*(h^2*(1-z) - 2*s*(h*z)) := by dsimp [b,r,h]; ring
    rw [eq]; apply absbound _ 3 (by decide)
    have h1 := mul_le_mul (pow_le_pow_left₀ h0 hz 2) (sub_le_self 1 z0) hb (sq_nonneg z)
    have h2 := mul_le_mul s1 haz (mul_nonneg h0 z0) zero_le_one
    apply abs_le.mpr; constructor <;> nlinarith only [h1,h2,sq_nonneg z,
      mul_nonneg (sq_nonneg h) hb, mul_nonneg s0 (mul_nonneg h0 z0)]

/-- **First-order updates of four reference quantities.** If $0\leq\ell\leq L$, $0<\eta\leq1/2$,
$\eta(8+3L)\leq1/2$ and $i\leq2m$, let $z=\eta\beta_i$ and $\theta=\eta/d_i$. The next star and
three strata differ from $(1-z+\eta)d_i$, $(1-3z)y_0$, $(1-2z)y_1+3\theta y_0$, $(1-z)y_2+2\theta
y_1$, respectively, by at most $12(1+L)(8+3L)^2\eta^2$, with all right-hand values at time $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem reference_step {ℓ L η : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ L) (p : 0 < η) (p' : η ≤ 1 / 2)
    (small : η * (8 + 3 * L) ≤ 1 / 2) (m i : ℕ) (time : i ≤ 2 * m) :
    let d := star ℓ η i
    let z := η*beta ℓ η i
    let θ := η/d
    let E := defect L * η^2
    |star ℓ η (i+1) - (d - (z-η)*d)| ≤ E ∧
    |y₀ ℓ η (i+1) - (1-3*z)*y₀ ℓ η i| ≤ E ∧
    |y₁ ℓ η (i+1) - ((1-2*z)*y₁ ℓ η i + 3*θ*y₀ ℓ η i)| ≤ E ∧
    |y₂ ℓ η (i+1) - ((1-z)*y₂ ℓ η i + 2*θ*y₁ ℓ η i)| ≤ E := by
  intro d z θ E
  let a := availability ℓ η i
  let h := u η i
  let b := 8+3*L
  have eta : η < 1 := by linarith
  have hu : 0 < h := pow_pos (sub_pos.mpr eta) _
  have hu1 : h ≤ 1 := pow_le_one₀ (sub_pos.mpr eta).le (sub_le_self _ p.le)
  obtain ⟨fa, fd, du⟩ := floor_bound hl hl' p.le eta small m i time
  have ha : 0 < a := (Real.exp_pos _).trans_le fa
  have hd : 0 < d := (Real.exp_pos _).trans_le fd
  have drel : d * h = a := div_mul_cancel₀ _ hu.ne'
  have au : a ≤ 1 := drel ▸ (mul_le_of_le_one_right hd.le hu1).trans du
  have bet := beta_bounds hl hl' p.le eta.le i
  have zz : z ≤ η*b := mul_le_mul_of_nonneg_left bet.2 p.le
  have ze : η ≤ z := le_mul_of_one_le_right p.le (by linarith only [bet.1])
  have z1 : z ≤ 1 := by dsimp [b] at zz; linarith only [zz, small]
  have hL := hl.trans hl'
  have mag : 12*(1+L)*z^2 ≤ E := by
    have bnd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.le.trans ze) zz 2)
      (show 0 ≤ 12*(1+L) by positivity)
    dsimp only [E,defect,b] at bnd ⊢; linarith only [bnd]
  have next : u η (i+1) = h*(1-η) := pow_succ ..
  have inc : 1-u η (i+1) = (1-h)+η*h := by rw [next]; ring
  have av : availability ℓ η (i+1) = a*(1-z) := rfl
  have per := defects hl hl' ha.le au hu.le hu1 (sub_nonneg.mpr hu1) (sub_le_self _ hu.le)
    p.le ze z1
  have θa : θ * a = η * h := by rw [← drel]; dsimp only [θ]; field_simp [hd.ne']
  constructor
  · have eq : star ℓ η (i+1) - (d-(z-η)*d) = -(d*(z-η)*η)/(1-η) := by
      rw [star, next, av, ← drel]; field_simp [hu.ne', (sub_pos.mpr eta).ne']; ring
    rw [eq, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr ze)) p.le),
      abs_of_pos (sub_pos.mpr eta)]
    apply le_trans (b := 12*(1+L)*z^2) _ mag
    apply (div_le_iff₀ (sub_pos.mpr eta)).mpr
    have num := mul_le_mul (mul_le_mul du (sub_le_self z p.le) (sub_nonneg.mpr ze) zero_le_one)
      ze p.le (by linarith only [p,ze] : 0 ≤ 1*z)
    have den := mul_le_mul (show (1:ℝ) ≤ 1+L by linarith) (show (1:ℝ)/2 ≤ 1-η by linarith)
      (by norm_num) (by positivity)
    nlinarith only [num, mul_le_mul_of_nonneg_right den (sq_nonneg z), sq_nonneg z]
  constructor
  · simpa only [y₀,av] using per.1.trans mag
  constructor
  · have eq : 3*θ*(ℓ*a^3) = 3*ℓ*η*h*a^2 := by linear_combination 3*ℓ*a^2*θa
    simpa only [y₀,y₁,inc,av,← eq, a,h] using per.2.1.trans mag
  · have eq : 2*θ*(3*ℓ*(1-h)*a^2) = 6*ℓ*(1-h)*a*η*h := by linear_combination 6*ℓ*(1-h)*a*θa
    simpa only [y₁,y₂,inc,av,← eq, a,h] using per.2.2.trans mag

end ExposureSchedule

end FourFiveColouring
