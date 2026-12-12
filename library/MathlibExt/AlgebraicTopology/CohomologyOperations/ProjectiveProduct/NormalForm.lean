/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CohomologyOperations.ProjectiveProduct.Bockstein
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-!
# The square-coefficient normal form and the integral augmentation

A polynomial cycle has a unique even-even part and a unique mixed part. The integral
coordinate ring retains the integer constant; replacing it by a mod-two constant loses information.
-/

public noncomputable section

open MvPolynomial

namespace ProjectiveProduct

abbrev Normal := QuadraticAlgebra P mixed 0

/-- **Multiplication in the normal form of polynomial cycles.** Map the two coordinates
$(a,b)$ to $a^2+(x^2y+xy^2)b^2$. This is a ring homomorphism from the quadratic algebra
with generator $w$ satisfying $w^2=u^2v+uv^2$: the coefficient variables $u,v$ map to
$x^2,y^2$, respectively, and $w$ maps to the mixed cubic.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the generators and
quadratic relation. The normal-coordinate homomorphism is derived here. -/
def assemble : Normal →+* P :=
  let F := frobenius P 2
  let root : {w : P // w * w = F mixed • 1 + F 0 • w} := ⟨mixed, by
    simp [F, frobenius_def, pow_two]⟩
  ((QuadraticAlgebra.lift root).toRingHom.comp (QuadraticAlgebra.mapRingHom F mixed 0)).copy
    (fun q => q.re ^ 2 + mixed * q.im ^ 2) (by
      funext q; change _ = F q.re * 1 + F q.im * mixed; simp [F, frobenius_def, mul_comm])

lemma assemble_apply (a b : P) : assemble ⟨a, b⟩ = a ^ 2 + mixed * b ^ 2 := by rfl

lemma assemble_injective : Function.Injective assemble := by
  apply (injective_iff_map_eq_zero _).mpr; rintro ⟨a, b⟩ h
  obtain ⟨ha, hb⟩ := (normal_zero a b).mp h; rw [ha, hb]; rfl

lemma cycle_range (f : P) : f ∈ assemble.range ↔ beta f = 0 := by
  rw [closed_iff]; constructor
  · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨⟨a, b⟩, rfl⟩

/-- **Unique quadratic coordinates on the Bockstein kernel.** The ring of closed
polynomials is isomorphic to a quadratic algebra over the two-variable polynomial ring.
Under this isomorphism the two coefficients are the unique square roots in the normal form.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. The explicit isomorphism
in these coordinates is derived from the polynomial calculation. -/
def cycleEquiv : Normal ≃+* assemble.range := RingEquiv.ofBijective assemble.rangeRestrict
  ⟨fun _ _ h => assemble_injective (congrArg Subtype.val h), assemble.rangeRestrict_surjective⟩

private abbrev modConst : ℤ × P →+* K := (Int.castRingHom K).comp (RingHom.fst ℤ P)
private abbrev polyConst : ℤ × P →+* K := constantCoeff.comp (RingHom.snd ℤ P)

/-- **Restoring the integer degree-zero coordinate.** Take pairs $(n,f)$ consisting of
an integer and a mod-two polynomial cycle with constant coefficient $n$ modulo two. With
componentwise operations they form a ring. Projection to the first component records the
integral augmentation; projection to the second records the mod-two reduction.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for integral constants
and mod-two reduction on positive classes. The ring of pairs is the model used here. -/
def integral : Subring (ℤ × P) :=
  modConst.eqLocus polyConst ⊓ assemble.range.comap (RingHom.snd ℤ P)

lemma mem_integral (n : ℤ) (f : P) : (n, f) ∈ integral ↔ (n : K) = constantCoeff f ∧ beta f = 0 :=
  and_congr_right fun _ => cycle_range f

/-- **Two kills precisely the augmentation ideal.** A class in the integral
coordinate ring is killed by two exactly when its integer coordinate vanishes. Reduction
therefore identifies its positive part with the nonunital image of the polynomial Bockstein.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. -/
theorem twice_eq_zero (a : integral) : 2 • a = 0 ↔ a.val.1 = 0 := by
  constructor
  · intro h; have e := congrArg (fun z : integral => z.val.1) h
    change (2 : ℕ) • (a.val.1 : ℤ) = 0 at e; rw [two_nsmul] at e; omega
  · intro h; apply Subtype.ext; apply Prod.ext
    · change (2 : ℕ) • a.val.1 = 0; rw [h, nsmul_zero]
    · exact CharTwo.two_nsmul a.val.2

lemma torsion_read (f : P) : (0, f) ∈ integral ↔ ∃ g, beta g = f := by
  rw [mem_integral, boundary_iff]; simp only [Int.cast_zero, eq_comm (a := (0 : K)), and_comm]

end ProjectiveProduct
