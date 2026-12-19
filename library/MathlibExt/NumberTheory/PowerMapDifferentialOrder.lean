/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Ramification of a meromorphic differential under a power map

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Example 4.10.
-/

namespace Complex
open Filter
open scoped Topology

/-- **Order of a meromorphic differential pulled back along a power map.**
If $w=z^e$ with $e\ge1$, the pullback of $f(w)(dw)^k$ has coefficient
$e^k z^{k(e-1)} f(z^e)$ in the coordinate $(dz)^k$. If the meromorphic coefficient $f$
has finite order $m$ at zero (possibly negative), the new order is $em+k(e-1)$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, Example 4.10, p. 52. -/
public theorem power_map_pullback_differential_order (e k : ℕ) (he : 0 < e) {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (m : ℤ) (hm : meromorphicOrderAt f 0 = m) :
    let w := fun z : ℂ => z^e
    let g := fun z : ℂ => f (w z) * (deriv w z)^k
    (∀ z, g z = (e:ℂ)^k*z^(k*(e-1))*f (z^e)) ∧
      meromorphicOrderAt g 0 = ((e:ℤ)*m + (k*(e-1):ℕ) : ℤ) := by
  intro w g
  have w0 : w 0=0 := zero_pow he.ne'
  have wOrd : analyticOrderAt (fun z => w z-w 0) 0 = e := by
    simp only [w0,sub_zero]; change analyticOrderAt ((id : ℂ → ℂ)^e) 0 = _
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]; simp
  have nc : ¬EventuallyConst w (𝓝 0) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,wOrd]; simp
  have hfw : MeromorphicAt f (w 0) := by rwa [w0]
  have wa : AnalyticAt ℂ w 0 := analyticAt_id.pow e
  have hcomp := hfw.meromorphicOrderAt_comp wa nc
  rw [wOrd,w0,hm] at hcomp
  have ordComp : meromorphicOrderAt (f ∘ w) 0 = ((m * (e:ℤ) : ℤ) : WithTop ℤ) := by
    simpa using hcomp
  have dw (z : ℂ) : deriv w z = e*z^(e-1) := by exact deriv_pow_field e
  have eqn (z : ℂ) : g z = (e:ℂ)^k*z^(k*(e-1))*f (z^e) := by
    dsimp only [g]; rw [dw,mul_pow,←pow_mul]; dsimp [w]; ring_nf
  refine ⟨eqn,?_⟩
  let A : ℂ → ℂ := fun _ => (e:ℂ)^k
  have hA : MeromorphicAt A 0 := MeromorphicAt.const _ _
  have oA : meromorphicOrderAt A 0=0 := by simp [A,meromorphicOrderAt_const,he.ne']
  let B : ℂ → ℂ := id ^ (k*(e-1))
  have hB : MeromorphicAt B 0 := (analyticAt_id.pow _).meromorphicAt
  have oB : meromorphicOrderAt B 0 = (k*(e-1):ℕ) := by
    dsimp only [B]
    rw [meromorphicOrderAt_pow analyticAt_id.meromorphicAt,meromorphicOrderAt_id,mul_one]
  have C := hfw.comp_analyticAt wa
  rw [show g = (A*B)*(f ∘ w) from funext eqn,meromorphicOrderAt_mul (hA.mul hB) C,
    meromorphicOrderAt_mul hA hB,oA,oB,ordComp,zero_add]
  rw [←WithTop.coe_natCast,←WithTop.coe_add,WithTop.coe_inj]; ring

end Complex
