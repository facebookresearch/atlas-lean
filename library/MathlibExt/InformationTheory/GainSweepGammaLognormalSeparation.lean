/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A two-gain cumulant ratio separates Gamma and lognormal signals despite readout noise.**
For each instrument take a positive base gain $g$ (possibly different between instruments);
at gains $g$ and $2g$ add independent electronics noise whose cumulants are unchanged. Let
$D_j$ be the second reading's cumulant of order $j$ minus the first reading's. Form
$49D_2D_4/(45D_3^2)$. For a positive-mean Gamma signal its value is $3/2$ at every positive
shape. For a lognormal signal with squared coefficient of variation $z>0$, it exceeds the
Gamma value by more than $5/18$ and strictly orders $z$. The signal means, gains and noise
cumulants need not agree between the two instruments. The model uses the respective raw
moments through order four; the noise itself need not be Gaussian.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.18, p. 333, poses a testing question for Gamma observations.
Proved here: the separation and shape ordering of the two-gain contrast.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gain_sweep_gamma_lognormal_separation (g G m M y : ℝ) (gp : 0 < g) (Gp : 0 < G)
    (mp : 0 < m) (Mp : 0 < M) (yp : 0 < y) (e E : ℕ → ℝ) :
    let sweep := fun (t : ℝ) (b : ℕ → ℝ) (j : ℕ) (v : ℝ) => (b j+(2*t)^j*v)-(b j+t^j*v)
    let score := fun t b (p q r s : ℝ) =>
      let d2 := sweep t b 2 (q-p^2)
      let d3 := sweep t b 3 (r-3*p*q+2*p^3)
      let d4 := sweep t b 4 (s-4*p*r-3*q^2+12*p^2*q-6*p^4)
      49*d2*d4/(45*d3^2)
    let gamma := score g e m (m^2*(1+y)) (m^3*(1+y)*(1+2*y)) (m^4*(1+y)*(1+2*y)*(1+3*y))
    let logn := fun z : ℝ => score G E M (M^2*(1+z)) (M^3*(1+z)^3) (M^4*(1+z)^6)
    gamma=3/2 ∧ ∀ z>0,gamma+5/18<logn z ∧ ∀ w>0,(logn w<logn z ↔ w<z) := by
  intro sweep score gamma logn
  have gam : gamma=3/2 := by
    dsimp only [gamma,score,sweep]
    rw [show e 3+(2*g)^3*(m^3*(1+y)*(1+2*y)-3*m*(m^2*(1+y))+2*m^3)-
      (e 3+g^3*(m^3*(1+y)*(1+2*y)-3*m*(m^2*(1+y))+2*m^3))=14*g^3*m^3*y^2 by ring]
    field_simp; ring
  let H := fun z : ℝ => (z^3+6*z^2+15*z+16)/(z+3)^2
  have logval z (zp : 0<z) : logn z=H z := by
    dsimp only [logn,H,score,sweep]
    rw [show E 3+(2*G)^3*(M^3*(1+z)^3-3*M*(M^2*(1+z))+2*M^3)-
      (E 3+G^3*(M^3*(1+z)^3-3*M*(M^2*(1+z))+2*M^3))=7*G^3*M^3*z^2*(z+3) by ring]
    field_simp; ring
  have mono (w z : ℝ) (wp : 0≤w) (lt : w<z) : H w<H z := by
    let d := z-w; have dp : 0<d := sub_pos.mpr lt; have eq : z=w+d := by dsimp only [d]; ring
    dsimp only [H]; rw [eq,div_lt_div_iff₀ (by positivity) (by positivity)]
    apply sub_pos.mp; ring_nf; positivity
  refine ⟨gam,?_⟩; intro z zp; rw [gam,logval _ zp]; refine ⟨?_,?_⟩
  · have e := mono 0 z le_rfl zp; convert e using 1; norm_num [H]
  · intro w wp; rw [logval _ wp]; refine ⟨?_,mono _ _ wp.le⟩
    intro h; by_contra! n; rcases n.lt_or_eq with l|l
    · exact h.not_gt (mono _ _ zp.le l)
    · rw [l] at h; exact (lt_irrefl _ h)

end InformationTheory
