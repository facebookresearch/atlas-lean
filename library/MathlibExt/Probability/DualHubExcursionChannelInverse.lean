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
# Duration measurements for two hidden excursion channels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and loops in finite walks, pp. 35–37. Vadhan discusses finite walks and loops.
The two-channel measurement and its reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DualHubExcursionChannelInverse

/-- **Excursion mass after extra hidden holding steps.** Two hidden sites have
holding probabilities $h$ and $k$. Their masses at the shortest duration for the specified
visible endpoint pair are $a$ and $b$. Each extra step contributes the corresponding hold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and loops in finite walks, pp. 35–37. Vadhan uses loops in finite walks. This
two-channel duration measurement is defined here. -/
def mass (a b h k : ℝ) (t : ℕ) := a*h^t+b*k^t

/-- **Four durations at one mixed pair identify the ordered hidden channels.**
The holding probabilities are different and labelled in increasing order. At one reference
pair both shortest-duration contributions are positive. Its values at $t=0,1,2,3$ fix both
rates; the values at $t=0,1$ at each other pair then fix both contributions, even when
one of them is zero.
The formulas identify channel products at visible pairs, not arbitrary hidden factorizations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and loops in finite walks, pp. 35–37. Vadhan describes multigraph walks. The
mixed-pair condition and duration formulas separating two hidden holding sites are proved here.
-/
theorem recover {I : Type*} (a b : I → ℝ) (z : I) (h k : ℝ) (ord : h < k)
    (left : 0 < a z) (right : 0 < b z) :
    let M := fun i ↦ mass (a i) (b i) h k
    let d := M z 0*M z 2-(M z 1)^2
    0 < d ∧ (M z 0*M z 3-M z 1*M z 2)/d=h+k ∧ (M z 1*M z 3-(M z 2)^2)/d=h*k ∧
      (∀ i,(k*M i 0-M i 1)/(k-h)=a i ∧ (M i 1-h*M i 0)/(k-h)=b i) ∧
      ∀ (u v : I → ℝ) (r s : ℝ),r < s →
        (∀ t,t < 4 → M z t=mass (u z) (v z) r s t) →
        (∀ i t,t < 2 → M i t=mass (u i) (v i) r s t) → h=r ∧ k=s ∧ a=u ∧ b=v := by
  intro M d
  have D : d=a z*b z*(k-h)^2 := by dsimp [d,M,mass]; ring
  have pd : 0 < d := D ▸ mul_pos (mul_pos left right) (sq_pos_of_pos (sub_pos.mpr ord))
  have sums x y (N : ℕ → ℝ) (eq : ∀ t,t < 4 → M z t=N t)
      (c e : ℝ) (rep : ∀ t,N t=mass c e x y t) :
      (M z 0*M z 3-M z 1*M z 2)/d=x+y ∧ (M z 1*M z 3-(M z 2)^2)/d=x*y := by
    constructor <;> apply (div_eq_iff pd.ne').mpr <;> dsimp only [d] <;>
      rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)] <;>
      simp_rw [rep] <;> dsimp [mass] <;> ring
  have orig := sums h k (M z) (fun _ _ ↦ rfl) (a z) (b z) (fun _ ↦ rfl)
  refine ⟨pd,orig.1,orig.2,?_,?_⟩
  · intro i; dsimp [M,mass]; constructor <;>
      apply (div_eq_iff (sub_ne_zero.mpr ord.ne')).mpr <;> ring
  · intro u v r s rs ref allPairs
    have other := sums r s _ ref (u z) (v z) (fun _ ↦ rfl)
    have sum := orig.1.symm.trans other.1; have prod := orig.2.symm.trans other.2
    have roots : (h-r)*(h-s)=0 := by linear_combination h*sum-prod
    have first : h=r := by rcases mul_eq_zero.mp roots with e|e <;> linarith only [e,sum,rs,ord]
    subst r
    have second : k=s := by linarith only [sum]
    subst s
    have vals i : a i=u i ∧ b i=v i := by
      have e := allPairs i 0 (by decide); have f := allPairs i 1 (by decide)
      simp only [M,mass,pow_zero,pow_one,mul_one] at e f
      have z' : (a i-u i)*(k-h)=0 := by linear_combination k*e-f
      have one := (mul_eq_zero.mp z').resolve_right (sub_ne_zero.mpr ord.ne')
      exact ⟨sub_eq_zero.mp one,by linarith only [e,one]⟩
    exact ⟨rfl,rfl,funext (fun i ↦ (vals i).1),funext (fun i ↦ (vals i).2)⟩

end MathlibExt.Probability.DualHubExcursionChannelInverse
