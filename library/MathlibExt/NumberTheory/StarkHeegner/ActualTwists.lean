/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.TwistNormalization
import MathlibExt.NumberTheory.StarkHeegner.BoundaryValue
import MathlibExt.NumberTheory.StarkHeegner.PositiveLimits
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank

/-!
# The two conductor estimates for an imaginary quadratic field of class number one

Only the untwisted discriminant is assumed to have class number one. Both twisted class numbers
are the actual numbers of primitive reduced forms, and both are positive.
-/

namespace MetaMathlibExt.StarkHeegner

open Real Filter
open scoped Topology

private lemma actual_estimate {p k : ℕ} (hk : k = 21 ∨ k = 33) (hp : p.Prime)
    (hl : 33 < p) (hr : p % 24 = 19) (hone : gaussClassNumber (-(p : ℤ)) = 1) :
    let U := if k = 21 then log ((5 + sqrt 21) / 2) else log (23 + 4 * sqrt 33)
    let r := exp (-π * sqrt p / k)
    |gaussClassNumber (-((k * p : ℕ) : ℤ)) * U -
      (if k = 21 then (32 / 21 : ℝ) else 80 / 33) * π * sqrt p| ≤ 2 * k * r / (1 - r) ^ 2 := by
  intro U r
  apply twist_estimate_of_boundary_agreement hk hp hl hr U
  · rcases hk with rfl | rfl
    · simpa only [U, ite_true, Nat.cast_ofNat] using positive_limit_21
    · simpa only [U, ite_false, Nat.cast_ofNat, show (33 : ℕ) ≠ 21 by decide] using
        positive_limit_33
  · let c := (p + 1) / 4
    let m := k / 3
    have hD : 1 - 4 * (c : ℤ) = -(p : ℤ) := by dsimp only [c]; omega
    have hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)) := by
      rw [hD]
      exact Or.inl ⟨Int.squarefree_natAbs.mp (by simpa using hp.squarefree), by omega⟩
    have hm : m = 7 ∨ m = 11 := by rcases hk with rfl | rfl <;> decide
    have hmp : ¬m ∣ p := fun h ↦ by rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
    have hbad : 4 * c % m ≠ 1 := by rcases hm with h | h <;> rw [h] at hmp ⊢ <;> omega
    have h := boundary_agreement hm (by rcases hk with rfl | rfl <;> decide : k = 3 * m)
      (by omega : 1 < c) (by omega) hbad hf (hD ▸ hone)
    simpa only [hD, Nat.cast_mul, mul_neg] using h

private lemma twist_class_pos {d : ℕ} (hd : 3 ≤ d) (h : d % 4 = 3) :
    0 < gaussClassNumber (-(d : ℤ)) := by
  let c : ℤ := ((d : ℤ) + 1) / 4
  have hc : 1 ≤ c := by dsimp [c]; omega
  have he : 1 - 4 * c = -(d : ℤ) := by dsimp [c]; omega
  rw [← card_primitiveReducedForms, Finset.card_pos]
  refine ⟨(1, 1, c), mem_primitiveReducedForms.mpr ?_⟩
  norm_num [BinaryQuadraticForm.IsGaussReduced_iff, discrim]
  omega

/-- **Twisted class-number estimates at conductors 21 and 33.** Let $p>33$ be a prime congruent
to $19$ modulo $24$, with $h(-p)=1$. Put $s=\sqrt p$, $r_k=e^{-\pi s/k}$,
$E=\log((5+\sqrt{21})/2)$ and $H=\log(23+4\sqrt{33})$. The integers $h(-21p),h(-33p)$ are
positive and their products with $E,H$ approximate $32\pi s/21,80\pi s/33$, respectively, with
errors at most $2kr_k/(1-r_k)^2$.

Source: [OpenMaths, *Class numbers II: class number one (and two)*
(§2, Proposition 18.2)][openmaths2026classnumbersii]. -/
public theorem actual_twisted_estimates {p : ℕ} (hp : p.Prime) (hl : 33 < p) (hr : p % 24 = 19)
    (hone : gaussClassNumber (-(p : ℤ)) = 1) :
    let h := gaussClassNumber (-(21 * (p : ℤ)))
    let h' := gaussClassNumber (-(33 * (p : ℤ)))
    let s := sqrt p
    let r := fun k : ℝ ↦ exp (-π * s / k)
    0 < h ∧ 0 < h' ∧
      |h * log ((5 + sqrt 21) / 2) - (32 / 21) * π * s| ≤ 42 * r 21 / (1 - r 21) ^ 2 ∧
      |h' * log (23 + 4 * sqrt 33) - (80 / 33) * π * s| ≤ 66 * r 33 / (1 - r 33) ^ 2 := by
  intro h h' s r
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast twist_class_pos (d := 21 * p) (by omega) (by omega)
  · exact_mod_cast twist_class_pos (d := 33 * p) (by omega) (by omega)
  · convert actual_estimate (k := 21) (Or.inl rfl) hp hl hr hone using 1 <;> norm_num [h, r, s]
  · convert actual_estimate (k := 33) (Or.inr rfl) hp hl hr hone using 1 <;> norm_num [h', r, s]

end MetaMathlibExt.StarkHeegner
