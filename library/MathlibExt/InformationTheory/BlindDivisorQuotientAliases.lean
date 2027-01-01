/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
# Blind division of polynomial messages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations of polynomial messages. The two quotient
readouts and the divisor ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlindDivisorQuotientAliases
open Polynomial

/-- **Two consecutive polynomial quotient reports.** The same monic polynomial is
used at each division. Both quotients are recorded as polynomials and neither remainder
is retained. Given a known degree bound $B$ for a report and more than $B$ distinct available
field points, its evaluations there determine that polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes messages by evaluating polynomials. This
two-stage division reader is defined here. -/
noncomputable def reports {F : Type*} [Field F] (p D : F[X]) := (p /ₘ D,(p /ₘ D) /ₘ D)

/-- **The second quotient degree cuts off all invisible divisor perturbations.**
Over a field compare monic divisors of the same known degree and nonzero observed
second quotient. A competing divisor either coincides with the first or differs by a
polynomial whose degree plus the second quotient degree is strictly below the divisor
degree. The competing message must equal its divisor times the recorded first quotient
up to an arbitrary remainder of smaller degree. These conditions prescribe the whole
fiber, not only an upper bound on the number of possible divisors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation messages. The sharp
divisor perturbation range for two quotient observations is derived here. -/
theorem fibers {F : Type*} [Field F] (p q D E : F[X]) (md : D.Monic) (me : E.Monic)
    (same : E.natDegree = D.natDegree) (nz : (p /ₘ D) /ₘ D ≠ 0) :
    let Q := p /ₘ D; let R := Q /ₘ D
    reports p D=reports q E ↔
      (E=D ∨ (E-D).natDegree+R.natDegree<D.natDegree) ∧
      ∃ w : F[X], w.degree<D.degree ∧ q=E*Q+w := by
  intro Q R
  change R≠0 at nz
  have deg : E.degree=D.degree := by
    rw [degree_eq_natDegree me.ne_zero,degree_eq_natDegree md.ne_zero,same]
  have base : (Q-D*R).degree<D.degree := by
    rw [← modByMonic_eq_sub_mul_div]; exact degree_modByMonic_lt _ md
  have quotient (f d z : F[X]) (hm : d.Monic) : f /ₘ d=z ↔ (f-d*z).degree<d.degree := by
    constructor
    · rintro rfl; rw [← modByMonic_eq_sub_mul_div]; exact degree_modByMonic_lt _ hm
    · intro h; exact (div_modByMonic_unique z (f-d*z) hm ⟨by ring,h⟩).1
  have invis : Q /ₘ E=R ↔ (E-D).degree+R.degree<D.degree := by
    rw [quotient _ _ _ me,deg,← degree_mul]; constructor
    · intro h; have id : (E-D)*R=(Q-D*R)-(Q-E*R) := by ring
      rw [id]; exact (degree_sub_le ..).trans_lt (max_lt base h)
    · intro h; have id : Q-E*R=(Q-D*R)-(E-D)*R := by ring
      rw [id]; exact (degree_sub_le ..).trans_lt (max_lt base h)
  have mask : (E-D).degree+R.degree<D.degree ↔ E=D ∨ (E-D).natDegree+R.natDegree<D.natDegree := by
    by_cases e : E=D
    · simp [e,degree_eq_natDegree md.ne_zero]
    · simp only [e,false_or,degree_eq_natDegree (sub_ne_zero.mpr e),degree_eq_natDegree nz,
        degree_eq_natDegree md.ne_zero]
      exact_mod_cast Iff.rfl
  change (Q,R)=(q /ₘ E,(q /ₘ E) /ₘ E) ↔ _
  constructor
  · intro h; obtain ⟨a,b⟩ := Prod.mk.inj h; rw [← a] at b
    refine ⟨mask.mp (invis.mp b.symm),q-E*Q,?_,by ring⟩
    rw [← deg]; exact (quotient q E Q me).mp a.symm
  · rintro ⟨e,w,hw,hq⟩; have a : q /ₘ E=Q := (quotient q E Q me).mpr (by simpa [hq,deg] using hw)
    rw [a,(invis.mpr (mask.mpr e))]

end MathlibExt.InformationTheory.BlindDivisorQuotientAliases
