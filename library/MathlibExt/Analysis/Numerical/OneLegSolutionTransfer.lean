/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.DissipativeSystem
public import MathlibExt.Analysis.Numerical.GStability

/-!
# From one-leg solutions to multistep solutions

For an autonomous field and a fixed step, suppose a sequence satisfies the one-leg
relation at every index. Write `s = σ(1) ≠ 0`. The normalized weighted states
`zₙ = σ(E)yₙ / s`, where `E` shifts the sequence forward by one place, satisfy the
ordinary multistep recurrence at every index. Its right side weights the individual
field values at the shifted states of `z`. The starting values of `z` can differ from
those of `y`.

Süli writes `zₙ = σ(E)yₙ`. The convention in `LinearMultistepData.IsOneLegStep`
divides both coefficient lists by `s` before applying the one-leg formula.
It allows either sign of `s` and recovers the printed map when `s = 1`.

Contractivity need not carry over. In the roadmap example, the scalar field
`f(x) = -max(x, 0)` is dissipative. The implicit midpoint rule has G-stability
witness `G = [1]`, yet a trapezium step of size 6 takes 1 to −2 and 0 to 0,
doubling the distance.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of
  Oxford, 2 March 2022, §5, (93) and (95)–(96) on p. 60, the unnumbered calculation
  after the operator form of (96) and Definition 17 on p. 61, and Exercise 29 on
  p. 77 for the unit G witness][suli2022numerical].
-/

namespace MathlibExt.Analysis.Numerical

open LinearMultistepData

/-- **Transfer of one-leg solutions and failure of contractivity to transfer.**
Fix a real linear $k$-step method with $k > 0$, $\alpha_k \ne 0$, at least one of
$\alpha_0,\beta_0$ nonzero and $s = \sum_j \beta_j \ne 0$. On a real module let $f$
be any autonomous field and $h$ any fixed real step. Suppose $y$ satisfies
$\rho(E)y_n = h s f(\sigma(E)y_n/s)$ for every $n \ge 0$, where $E$ is the forward
shift. The nonzero sum is part of `IsOneLegStep`. Then $z_n = \sigma(E)y_n/s$
satisfies $\sum_j \alpha_j z_{n+j} = h \sum_j \beta_j f(z_{n+j})$ at every index.

On the real line $f(x) = -\max(x,0)$ is dissipative for $t \ge 0$. For the coefficients
$(-1,1)$ and $(1/2,1/2)$ the identity matrix $G=[1]$ satisfies the full `gStable`
witness condition for the implicit midpoint twin. Yet at step size 6 the ordinary
trapezium updates from 1 and 0 are uniquely $-2$ and 0, twice as far apart.

Süli's calculation uses $z_n = \sigma(E)y_n$. We derive the real-module version for
arbitrary $h$ using the library's common normalization by $s$. Exercise 29 asks for the
unit witness. The scalar counterexample is from the roadmap and is verified here.

Source: [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of
Oxford (2 March 2022, §5, (93), (95)–(96), the unnumbered calculation after the operator
form of (96) and Definition 17, pp. 60–61, and Exercise 29, p. 77)][suli2022numerical]. -/
public theorem oneLeg_to_multistep_and_trapezium_expansion :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} {hk : 0 < k}
        {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
        {f : V → V} {h : ℝ} {y : ℕ → V},
        (∀ n, (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h y n) →
        let z := fun n : ℕ => (∑ j, β j)⁻¹ • ∑ j, β j • y (n + j.val)
        ∀ n, (∑ j, α j • z (n + j.val)) = h • ∑ j, β j • f (z (n + j.val))) ∧
    (let f := fun x : ℝ => -max x 0
     let step := fun x y : ℝ => y - x = 6 * ((f x + f y) / 2)
     let m := linearMultistepMethod 1 one_pos ![-1, 1] ![1 / 2, 1 / 2]
       (by norm_num) (Or.inl (by norm_num))
     let G : Matrix (Fin 1) (Fin 1) ℝ := 1
     IsDissipativeSystem (m := 1) 0 (fun _ x => EuclideanSpace.single 0 (f (x 0))) ∧
     (G.PosDef ∧ ∀ (u : ℕ → EuclideanSpace ℝ (Fin 1)) (n : ℕ),
       gNorm 1 1 G (fun i => u (n + 1 + (1 - 1 - i.val))) ^ 2 -
         gNorm 1 1 G (fun i => u (n + (1 - 1 - i.val))) ^ 2 ≤
       2 * inner ℝ
         (m.rho.sum fun j a => a • u (n + j))
         (m.sigma.sum fun j b => b • u (n + j)) / (m.sigma.eval 1) ^ 2) ∧
     (∀ b, step 1 b ↔ b = -2) ∧ (∀ b, step 0 b ↔ b = 0) ∧
     dist (-2 : ℝ) 0 = 2 * dist (1 : ℝ) 0) := by
  constructor
  · intro V _ _ k hk α β hα h₀ f h y hy
    let s := ∑ j, β j
    let z := fun n : ℕ => s⁻¹ • ∑ j, β j • y (n + j.val)
    have hs : s ≠ 0 := (isOneLegStep_iff_coefficients.mp (hy 0)).1
    have step (r : ℕ) : (∑ i, α i • y (r + i.val)) = (h * s) • f (z r) :=
      (isOneLegStep_iff_coefficients.mp (hy r)).2
    change ∀ n, (∑ i, α i • z (n + i.val)) = h • ∑ j, β j • f (z (n + j.val))
    intro n
    -- Exchange the two finite shifts before using the one-leg equation at n + j.
    calc
      _ = ∑ j, β j • (s⁻¹ • ∑ i, α i • y (n + j.val + i.val)) := by
        simp only [z, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_right_comm n i.val j.val, smul_comm (α i) s⁻¹,
          smul_comm (α i) (β j), smul_comm s⁻¹ (β j)]
      _ = _ := by
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [step, mul_smul, smul_comm h s, inv_smul_smul₀ hs, smul_comm h (β j)]
  · dsimp only
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro _ _ x y
      simp only [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, PiLp.sub_apply,
        EuclideanSpace.single, PiLp.single_eq_same]
      rcases le_total (x 0) (y 0) with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (neg_le_neg (max_le_max h le_rfl))) (sub_nonpos.mpr h)
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (neg_le_neg (max_le_max h le_rfl))) (sub_nonneg.mpr h)
    · let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
      exact Matrix.PosDef.one
    · intro u n
      -- Read the two characteristic sums in the single real coordinate.
      have coord (c : Fin 2 → ℝ) :
          ((Polynomial.ofFn 2 c).sum fun j a => a • u (n + j)) 0 =
            c 0 * u n 0 + c 1 * u (n + 1) 0 := by
        rw [Polynomial.sum_over_range' (f := fun j a => a • u (n + j)) _
          (fun _ => zero_smul ℝ _) 2 (Polynomial.ofFn_natDegree_lt (by decide) c)]
        simp [Finset.sum_range_succ, Polynomial.ofFn_coeff_eq_val_of_lt, smul_eq_mul]
      have block (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
          gNorm 1 1 1 v ^ 2 = (v 0 0) ^ 2 := by
        rw [gNorm, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
          real_inner_self_eq_norm_sq, Real.sq_sqrt (sq_nonneg _),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      apply le_of_eq
      rw [block, block, PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply,
        sigma_eval_one, Fin.sum_univ_two]
      simp only [linearMultistepMethod, coord]
      change (u (n + 1) 0) ^ 2 - (u n 0) ^ 2 =
        2 * ((-1 * u n 0 + 1 * u (n + 1) 0) *
          (1 / 2 * u n 0 + 1 / 2 * u (n + 1) 0)) / (1 / 2 + 1 / 2) ^ 2
      ring1
    · -- Moving the implicit term to the left gives a strictly increasing function.
      let φ := fun b : ℝ => b + 3 * max b 0
      have inc : StrictMono φ := fun _ _ h =>
        add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (max_le_max h.le le_rfl)
          (by norm_num : (0 : ℝ) ≤ 3))
      have solve (a b : ℝ) :
          b - a = 6 * ((-max a 0 + -max b 0) / 2) ↔ φ b = a - 3 * max a 0 := by
        dsimp [φ]
        constructor <;> intro e <;> linear_combination e
      have h₁ : φ (-2) = 1 - 3 * max 1 0 := by norm_num [φ, max_def]
      have h₀ : φ 0 = 0 - 3 * max 0 0 := by norm_num [φ]
      refine ⟨fun b => ?_, fun b => ?_, ?_⟩
      · rw [solve, ← h₁, inc.injective.eq_iff]
      · rw [solve, ← h₀, inc.injective.eq_iff]
      · norm_num [Real.dist_eq, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]

end MathlibExt.Analysis.Numerical
