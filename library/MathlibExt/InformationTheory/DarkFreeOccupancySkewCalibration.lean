/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Mean spacing, three illuminated variances and one skew contrast replace dark calibration.**
At each setting a detector counts occupied sites in a common positive population of
independent Bernoulli sites. Multiply the count by an unknown positive gain $g$ and add
independent readout noise with common mean, common variance $v$ and common third cumulant.
Neither the noise variance nor its third cumulant is given. At three settings the occupancy
probabilities are $p,p+d,p+2d$ with $d>0$, giving equally spaced output means with spacing
$h=ngd>0$, where $n$ is the population size. Denote the three variances by
$A,B,C$ and the second minus first third cumulant by $z$. Put $c=(2B-A-C)/2$,
$L=(B-A+c)/h$ and $J=2c/h$. Then $v=[z-(B-A)L+BJ]/J$ and
$g=\sqrt{L^2+4c(A-v)/h^2}$. No observation at zero occupancy is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses repeated conditionally iid Bernoulli readings.
Proved here: the analog gain and readout variance from illuminated second and third moments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dark_free_occupancy_skew_calibration (n : ℕ) (hn : 0 < n) (p d g v e : ℝ)
    (hd : 0 < d) (hg : 0 < g) :
    let h := (n:ℝ)*g*d
    let V := fun u : ℝ => v+(n:ℝ)*g^2*u*(1-u)
    let Q := fun u : ℝ => e+(n:ℝ)*g^3*u*(1-u)*(1-2*u)
    let A := V p; let B := V (p+d); let C := V (p+2*d)
    let z := Q (p+d)-Q p; let c := (2*B-A-C)/2; let L := (B-A+c)/h; let J := 2*c/h
    let floor := (z-(B-A)*L+B*J)/J
    floor=v ∧ sqrt (L^2+4*c*(A-floor)/h^2)=g := by
  intro h V Q A B C z c L J floor
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have hp : 0<h := mul_pos (mul_pos np hg) hd
  have curve : c=(n:ℝ)*g^2*d^2 := by dsimp only [c,A,B,C,V]; ring
  have slope : L=g*(1-2*p) := by dsimp only [L]; rw [curve]; dsimp only [A,B,V,h]; field_simp; ring
  have step : J=2*g*d := by dsimp only [J]; rw [curve]; dsimp only [h]; field_simp
  have skew : z=(B-v)*(L-J)-(A-v)*L := by rw [slope,step]; dsimp only [z,Q,A,B,V]; ring
  have jp : 0<J := by rw [step]; positivity
  have nf : floor=v := (div_eq_iff jp.ne').mpr (by linarith only [skew])
  refine ⟨nf,?_⟩; rw [nf,slope,curve]; dsimp only [A,V,h]
  rw [show (g*(1-2*p))^2+4*((n:ℝ)*g^2*d^2)*(v+n*g^2*p*(1-p)-v)/(n*g*d)^2=g^2 by
    field_simp; ring,sqrt_sq hg.le]

end InformationTheory
