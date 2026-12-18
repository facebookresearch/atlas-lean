/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorVolumeConservation.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators

/-!
# Volume conservation of replicator dynamics characterizes zero-sum games

A graphical polymatrix game with self-loops (`PolymatrixGame`) gives replicator dynamics on a
product of simplices. On the interior, the map `f⁻¹` (`fromCumulative`) from cumulative-payoff
space conjugates them to the vector field `cumulativeVectorField`, the payoff difference between
each action and the reference action. The game is volume conservative when the divergence of
this vector field, the trace of its Fréchet derivative (`vectorDivergence`), vanishes everywhere
(`IsVolumeConservative`). This holds if and only if every diagonal game is equivalent to a
zero-sum game, antisymmetric up to constant columns (`EquivalentToZeroSum`), and vanishing of
the divergence on a nonempty open set forces it everywhere
(`isVolumeConservative_iff_diagonal_equivZeroSum`).

The definitions are in `Domains.Biology.Dynamics.ReplicatorVolumeConservation.Defs`.

## Main results

* `isVolumeConservative_iff_diagonal_equivZeroSum`: volume conservation characterizes the games
  whose diagonal games are equivalent to zero-sum games.

## Implementation notes

The undocumented results, which the main theorem collects:

* `vectorDivergence_cumulativeVectorField`: the divergence at `y` is
  `∑ i, (∑ a, x_{i,a} A^{i,i}_{a,a} - ∑ a, ∑ b, x_{i,a} x_{i,b} A^{i,i}_{a,b})` at `x = f⁻¹(y)`
  (`selfLoopDivergence`), the source's Lemma 7. The divergence is computed as the sum of the
  diagonal partial derivatives of the vector field, each the derivative along a coordinate line;
  the partial derivatives of `f⁻¹` are `∂x_{i,a}/∂y_{i,k} = x_{i,a} (δ_{a,k+1} - x_{i,k+1})`,
  and a player's own coordinates enter its payoffs only through its diagonal game.
* For a diagonal game equivalent to a zero-sum game, `A = B + 𝟙 cᵀ` with `B` antisymmetric,
  both sums equal `c ⬝ᵥ x` on the simplex, so each term vanishes
  (`selfLoopDivergence_eq_zero_of_equivalentToZeroSum`).
* Conversely, if the divergence vanishes on a nonempty open set `U`, then for a point `y ∈ U`,
  a player `i`, two actions `a ≠ b` and a small `s`, the points of cumulative-payoff space whose
  image under `f⁻¹` moves player `i`'s strategy from `x_i` to `x_i ± s (e_a - e_b)` lie in `U`.
  The second difference of the divergence then gives
  `A_{a,a} + A_{b,b} - A_{a,b} - A_{b,a} = 0` for `A = A^{i,i}`, which is the decomposition
  `A = B + 𝟙 (A_{1,1}, …, A_{n,n})` with `B_{a,b} = A_{a,b} - A_{b,b}` antisymmetric. This
  replaces the source's appeal to polynomials vanishing on open sets.

## References

* V. Boone, G. Piliouras, "From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory", in Web and Internet Economics (WINE 2019),
  LNCS 11920, Springer, 2019, pp. 85–99; numbering as in arXiv:1910.01334 (the version read):
  Section 4 (Theorems 2, 3 and 4) and Appendix A (Lemma 7).
-/

@[expose] public section

open scoped Topology
open Matrix

namespace Domains.Biology.Dynamics.ReplicatorVolumeConservation

/-! ### The map `f⁻¹` -/

section Inverse

variable {V : Type*} {m : V → ℕ}

-- The normalizing factor is positive.
theorem normFactor_pos (y : CumulativePayoff V m) (i : V) : 0 < normFactor y i := by
  unfold normFactor
  positivity

-- The reference action.
theorem fromCumulative_zero (y : CumulativePayoff V m) (i : V) :
    fromCumulative y i 0 = 1 / normFactor y i := by
  simp [fromCumulative]

-- The other actions.
theorem fromCumulative_succ (y : CumulativePayoff V m) (i : V) (k : Fin (m i)) :
    fromCumulative y i k.succ = Real.exp (y ⟨i, k⟩) / normFactor y i := by
  simp [fromCumulative]

-- `f⁻¹(y)` lies in the interior of the simplex.
theorem fromCumulative_pos (y : CumulativePayoff V m) (i : V) (a : Fin (m i + 1)) :
    0 < fromCumulative y i a := by
  induction a using Fin.cases with
  | zero => rw [fromCumulative_zero]; exact div_pos one_pos (normFactor_pos y i)
  | succ k => rw [fromCumulative_succ]; exact div_pos (Real.exp_pos _) (normFactor_pos y i)

-- `f⁻¹(y)` lies in the simplex.
theorem sum_fromCumulative (y : CumulativePayoff V m) (i : V) :
    ∑ a, fromCumulative y i a = 1 := by
  rw [Fin.sum_univ_succ, fromCumulative_zero]
  simp only [fromCumulative_succ]
  rw [← Finset.sum_div, ← add_div]
  exact div_self (normFactor_pos y i).ne'

-- Player `i`'s strategy depends only on player `i`'s coordinates.
theorem normFactor_congr {y y' : CumulativePayoff V m} {i : V}
    (h : ∀ k, y ⟨i, k⟩ = y' ⟨i, k⟩) : normFactor y i = normFactor y' i := by
  simp only [normFactor, h]

theorem fromCumulative_congr {y y' : CumulativePayoff V m} {i : V}
    (h : ∀ k, y ⟨i, k⟩ = y' ⟨i, k⟩) : fromCumulative y i = fromCumulative y' i := by
  funext a
  induction a using Fin.cases with
  | zero => rw [fromCumulative_zero, fromCumulative_zero, normFactor_congr h]
  | succ k => rw [fromCumulative_succ, fromCumulative_succ, normFactor_congr h, h]

-- A positive point of the simplex is the image of its log-ratios.
theorem fromCumulative_eq_of_log {y : CumulativePayoff V m} {i : V} {p : Fin (m i + 1) → ℝ}
    (hp : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1)
    (hy : ∀ k, y ⟨i, k⟩ = Real.log (p k.succ / p 0)) : fromCumulative y i = p := by
  have h0 := hp 0
  have he : ∀ k, Real.exp (y ⟨i, k⟩) = p k.succ / p 0 := fun k => by
    rw [hy, Real.exp_log (div_pos (hp _) h0)]
  have hS : normFactor y i = 1 / p 0 := by
    rw [Fin.sum_univ_succ] at hsum
    rw [normFactor]
    simp only [he]
    rw [← Finset.sum_div]
    field_simp
    linarith
  funext a
  induction a using Fin.cases with
  | zero =>
    rw [fromCumulative_zero, hS]
    field_simp
  | succ k =>
    rw [fromCumulative_succ, hS, he]
    field_simp

end Inverse

/-! ### Differentiability -/

section Smooth

variable {V : Type*} {m : V → ℕ}

-- The normalizing factor is differentiable.
theorem differentiable_normFactor [Finite V] (i : V) :
    Differentiable ℝ fun y : CumulativePayoff V m => normFactor y i := by
  have := Fintype.ofFinite V
  unfold normFactor
  fun_prop

-- The map `f⁻¹` is differentiable.
theorem differentiable_fromCumulative [Finite V] (i : V) (a : Fin (m i + 1)) :
    Differentiable ℝ fun y : CumulativePayoff V m => fromCumulative y i a := by
  have := Fintype.ofFinite V
  have hinv : Differentiable ℝ fun y : CumulativePayoff V m => (normFactor y i)⁻¹ :=
    (differentiable_normFactor i).fun_inv fun y => (normFactor_pos y i).ne'
  induction a using Fin.cases with
  | zero =>
    simp only [fromCumulative_zero, one_div]
    exact hinv
  | succ k =>
    simp only [fromCumulative_succ, div_eq_mul_inv]
    exact ((differentiable_apply (𝕜 := ℝ) (F' := fun _ : Σ i, Fin (m i) => ℝ)
      (⟨i, k⟩ : Σ i, Fin (m i))).exp).fun_mul hinv

-- The vector field in cumulative-payoff space is differentiable.
theorem differentiable_cumulativeVectorField [Fintype V] (G : PolymatrixGame V m) :
    Differentiable ℝ (cumulativeVectorField G) := by
  rw [differentiable_pi]
  rintro ⟨i, k⟩
  have h : ∀ a : Fin (m i + 1), Differentiable ℝ fun y : CumulativePayoff V m =>
      actionPayoff G (fromCumulative y) i a := fun a =>
    Differentiable.fun_sum fun j _ => Differentiable.fun_sum fun b _ =>
      (differentiable_fromCumulative j b).const_mul _
  exact (h k.succ).sub (h 0)

end Smooth

/-! ### Derivatives along coordinate lines -/

section Line

variable {V : Type*} [DecidableEq V] {m : V → ℕ}

-- Moving along the coordinate `⟨i, k⟩` leaves the other players' coordinates.
private theorem add_smul_single_apply_of_ne (y : CumulativePayoff V m) {i j : V} (hij : j ≠ i)
    (k : Fin (m i)) (k' : Fin (m j)) (t : ℝ) :
    (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ) : CumulativePayoff V m) ⟨j, k'⟩ =
      y ⟨j, k'⟩ := by
  have hne : (⟨j, k'⟩ : Σ i, Fin (m i)) ≠ ⟨i, k⟩ := fun h => hij (congrArg Sigma.fst h)
  simp [Pi.single_eq_of_ne hne]

theorem fromCumulative_add_smul_single_of_ne (y : CumulativePayoff V m) {i j : V}
    (hij : j ≠ i) (k : Fin (m i)) (t : ℝ) :
    fromCumulative (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) j =
      fromCumulative y j :=
  fromCumulative_congr fun k' => add_smul_single_apply_of_ne y hij k k' t

-- The exponential of a coordinate along a coordinate line.
private theorem hasDerivAt_exp_line (y : CumulativePayoff V m) (c c' : Σ i, Fin (m i)) :
    HasDerivAt (fun t : ℝ => Real.exp ((y + t • Pi.single c (1 : ℝ) : CumulativePayoff V m) c'))
      (if c' = c then Real.exp (y c) else 0) 0 := by
  by_cases h : c' = c
  · subst h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
    have := ((hasDerivAt_id (0 : ℝ)).const_add (y c')).exp
    simpa using this
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero, h,
      ite_false]
    exact hasDerivAt_const _ _

theorem hasDerivAt_normFactor_line (y : CumulativePayoff V m) (i : V) (k : Fin (m i)) :
    HasDerivAt (fun t : ℝ => normFactor (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) i)
      (Real.exp (y ⟨i, k⟩)) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (k' : Fin (m i)) _ =>
    hasDerivAt_exp_line y ⟨i, k⟩ ⟨i, k'⟩
  have hsum : (∑ k' : Fin (m i), if (⟨i, k'⟩ : Σ i, Fin (m i)) = ⟨i, k⟩ then
      Real.exp (y ⟨i, k⟩) else 0) = Real.exp (y ⟨i, k⟩) := by
    simp
  rw [hsum] at h
  exact h.const_add 1

-- The partial derivatives `∂x_{i,b}/∂y_{i,k} = x_{i,b} (δ_{b,k+1} - x_{i,k+1})`.
theorem hasDerivAt_fromCumulative_line (y : CumulativePayoff V m) (i : V) (k : Fin (m i))
    (b : Fin (m i + 1)) :
    HasDerivAt
      (fun t : ℝ => fromCumulative (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) i b)
      (fromCumulative y i b * ((if b = k.succ then 1 else 0) - fromCumulative y i k.succ)) 0 := by
  have hS := hasDerivAt_normFactor_line y i k
  have hpos := normFactor_pos y i
  induction b using Fin.cases with
  | zero =>
    simp only [fromCumulative_zero]
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hS (by simpa using hpos.ne')
    simp only [zero_smul, add_zero] at h
    convert h using 1
    simp only [(Fin.succ_ne_zero k).symm, ↓reduceIte, fromCumulative_succ]
    field_simp
  | succ k' =>
    simp only [fromCumulative_succ]
    have h := (hasDerivAt_exp_line y ⟨i, k⟩ ⟨i, k'⟩).div hS (by simpa using hpos.ne')
    simp only [Pi.add_apply, Pi.smul_apply, zero_smul, add_zero, Pi.zero_apply] at h
    convert h using 1
    by_cases hk : k' = k
    · subst hk
      simp only [ite_true]
      field_simp
    · have hne : (⟨i, k'⟩ : Σ i, Fin (m i)) ≠ ⟨i, k⟩ := by simpa using hk
      have hk' : k'.succ ≠ k.succ := fun h => hk (Fin.succ_inj.1 h)
      simp only [hk', hne, ↓reduceIte]
      field_simp
      ring

-- The diagonal partial derivative of the vector field at the coordinate `⟨i, k⟩`.
theorem hasDerivAt_cumulativeVectorField_line [Fintype V] (G : PolymatrixGame V m)
    (y : CumulativePayoff V m) (i : V) (k : Fin (m i)) :
    HasDerivAt (fun t : ℝ => cumulativeVectorField G
        (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) ⟨i, k⟩)
      (∑ b, (G.payoffs i i k.succ b - G.payoffs i i 0 b) *
        (fromCumulative y i b * ((if b = k.succ then 1 else 0) - fromCumulative y i k.succ)))
      0 := by
  have hv : ∀ z : CumulativePayoff V m, cumulativeVectorField G z ⟨i, k⟩ =
      ∑ j, ∑ b, (G.payoffs i j k.succ b - G.payoffs i j 0 b) * fromCumulative z j b := by
    intro z
    simp only [cumulativeVectorField, actionPayoff, sub_mul, Finset.sum_sub_distrib]
  have hsplit : ∀ t : ℝ, cumulativeVectorField G
      (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) ⟨i, k⟩ =
      (∑ j ∈ Finset.univ.erase i, ∑ b,
        (G.payoffs i j k.succ b - G.payoffs i j 0 b) * fromCumulative y j b) +
      ∑ b, (G.payoffs i i k.succ b - G.payoffs i i 0 b) *
        fromCumulative (y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) i b := by
    intro t
    rw [hv, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [fromCumulative_add_smul_single_of_ne y (Finset.ne_of_mem_erase hj) k t]
  simp only [hsplit]
  refine HasDerivAt.const_add _ ?_
  exact HasDerivAt.fun_sum fun b _ => (hasDerivAt_fromCumulative_line y i k b).const_mul _

end Line

/-! ### The divergence -/

-- The trace of a linear map on `ι → ℝ` is the sum of its diagonal entries.
private theorem trace_eq_sum_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] ι → ℝ) : LinearMap.trace ℝ (ι → ℝ) f = ∑ c, f (Pi.single c 1) c := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix']
  rfl

-- The contribution `∑ a, x_a A_{a,a} - ∑ a, ∑ b, x_a x_b A_{a,b}` of a diagonal game `A` at the
-- strategy `x` to the divergence.
def selfLoopDivergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ Matrix.diag A - x ⬝ᵥ (A *ᵥ x)

-- The sum of a player's diagonal partial derivatives, on the simplex.
theorem sum_lineDerivative_eq_selfLoopDivergence {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : ∑ a, x a = 1) :
    ∑ k : Fin n, ∑ b, (A k.succ b - A 0 b) * (x b * ((if b = k.succ then 1 else 0) - x k.succ)) =
      selfLoopDivergence A x := by
  have hFa : ∀ a, ∑ b, (A a b - A 0 b) * (x b * ((if b = a then 1 else 0) - x a)) =
      (A a a - A 0 a) * x a - (x a * ∑ b, A a b * x b - x a * ∑ b, A 0 b * x b) := by
    intro a
    calc ∑ b, (A a b - A 0 b) * (x b * ((if b = a then 1 else 0) - x a))
        = ∑ b, ((if b = a then (A a a - A 0 a) * x a else 0) -
            (x a * (A a b * x b) - x a * (A 0 b * x b))) :=
          Finset.sum_congr rfl fun b _ => by
            split_ifs with h
            · subst h; ring
            · ring
      _ = (A a a - A 0 a) * x a - (x a * ∑ b, A a b * x b - x a * ∑ b, A 0 b * x b) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  have h0 : ∑ b, (A 0 b - A 0 b) * (x b * ((if b = 0 then 1 else 0) - x 0)) = 0 := by simp
  have h1 : ∑ k : Fin n, ∑ b, (A k.succ b - A 0 b) * (x b * ((if b = k.succ then 1 else 0) -
      x k.succ)) = ∑ a, ∑ b, (A a b - A 0 b) * (x b * ((if b = a then 1 else 0) - x a)) := by
    rw [Fin.sum_univ_succ (f := fun a => ∑ b, (A a b - A 0 b) *
      (x b * ((if b = a then 1 else 0) - x a))), h0, zero_add]
  rw [h1]
  calc ∑ a, ∑ b, (A a b - A 0 b) * (x b * ((if b = a then 1 else 0) - x a))
      = ∑ a, (x a * A a a - x a * ∑ b, A a b * x b +
          ((∑ b, A 0 b * x b) * x a - A 0 a * x a)) :=
        Finset.sum_congr rfl fun a _ => by rw [hFa a]; ring
    _ = (∑ a, x a * A a a - ∑ a, x a * ∑ b, A a b * x b) +
          ((∑ b, A 0 b * x b) * ∑ a, x a - ∑ a, A 0 a * x a) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = selfLoopDivergence A x := by
        rw [hx, mul_one, sub_self, add_zero]
        rfl

-- **The divergence of the vector field in cumulative-payoff space** (the source's Lemma 7): at
-- `y`, with `x = f⁻¹(y)`, it is `∑ i, (∑ a, x_{i,a} A^{i,i}_{a,a} - ∑ a, ∑ b, x_{i,a} x_{i,b}
-- A^{i,i}_{a,b})`.
theorem vectorDivergence_cumulativeVectorField {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) (y : CumulativePayoff V m) :
    vectorDivergence (cumulativeVectorField G) y =
      ∑ i, selfLoopDivergence (G.payoffs i i) (fromCumulative y i) := by
  classical
  rw [vectorDivergence, trace_eq_sum_apply_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_lineDerivative_eq_selfLoopDivergence _ _ (sum_fromCumulative y i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hline : HasDerivAt (fun t : ℝ => y + t • Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ))
      (Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (⟨i, k⟩ : Σ i, Fin (m i)) (1 : ℝ))).const_add y
  have h1 := (differentiable_cumulativeVectorField G y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)
  have h2 := hasDerivAt_pi.1 h1 ⟨i, k⟩
  exact h2.unique (hasDerivAt_cumulativeVectorField_line G y i k)

/-! ### Diagonal games equivalent to zero-sum games -/

section ZeroSum

variable {d : ℕ}

-- A diagonal game equivalent to a zero-sum game contributes nothing to the divergence.
theorem selfLoopDivergence_eq_zero_of_equivalentToZeroSum {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : EquivalentToZeroSum A) {x : Fin d → ℝ} (hx : ∑ a, x a = 1) :
    selfLoopDivergence A x = 0 := by
  obtain ⟨B, c, hB, hAB⟩ := hA
  have hBx : x ⬝ᵥ (B *ᵥ x) = 0 := by
    have hT : Bᵀ = -B := by
      ext a b
      simp [hB b a]
    have h1 : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [hT, Matrix.neg_mulVec, dotProduct_neg] at h1
    linarith
  have hdiag : Matrix.diag A = c := by
    funext a
    simp only [Matrix.diag, hAB, show B a a = 0 by linarith [hB a a], zero_add]
  have hAx : A *ᵥ x = B *ᵥ x + fun _ => c ⬝ᵥ x := by
    funext a
    simp only [Matrix.mulVec, dotProduct, hAB, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  unfold selfLoopDivergence
  rw [hdiag, hAx, dotProduct_add, hBx, zero_add]
  have hconst : x ⬝ᵥ (fun _ => c ⬝ᵥ x) = c ⬝ᵥ x := by
    simp only [dotProduct, ← Finset.sum_mul, hx, one_mul]
  rw [hconst, dotProduct_comm, sub_self]

-- The second difference of a diagonal game's contribution along `v`.
theorem selfLoopDivergence_add_sub (A : Matrix (Fin d) (Fin d) ℝ) (x v : Fin d → ℝ) (s : ℝ) :
    selfLoopDivergence A (x + s • v) + selfLoopDivergence A (x - s • v) -
      2 * selfLoopDivergence A x = -2 * s ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [selfLoopDivergence, add_dotProduct, sub_dotProduct, smul_dotProduct,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

private theorem single_sub_single_dotProduct_mulVec (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    (Pi.single a 1 - Pi.single b 1) ⬝ᵥ (A *ᵥ (Pi.single a 1 - Pi.single b 1)) =
      A a a + A b b - A a b - A b a := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct, dotProduct_sub,
    single_one_dotProduct, Matrix.col_apply]
  ring

-- The pair conditions give the decomposition `A = B + 𝟙 (A_{1,1}, …, A_{n,n})`.
theorem equivalentToZeroSum_of_forall {A : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ a b, A a a + A b b - A a b - A b a = 0) : EquivalentToZeroSum A :=
  ⟨Matrix.of fun a b => A a b - A b b, fun b => A b b,
    fun a b => by simp only [Matrix.of_apply]; linarith [h a b],
    fun a b => by simp only [Matrix.of_apply]; ring⟩

end ZeroSum

/-! ### Volume conservation on an open set -/

-- If the divergence vanishes on an open set `U`, then every diagonal game satisfies the pair
-- conditions.
theorem payoffs_add_sub_eq_zero_of_isOpen {V : Type*} [Fintype V] {m : V → ℕ}
    (G : PolymatrixGame V m) {U : Set (CumulativePayoff V m)} (hU : IsOpen U)
    {y₀ : CumulativePayoff V m} (hy₀ : y₀ ∈ U) (hcons : ∀ y ∈ U, VolumeConservativeAt G y)
    (i : V) (a b : Fin (m i + 1)) :
    G.payoffs i i a a + G.payoffs i i b b - G.payoffs i i a b - G.payoffs i i b a = 0 := by
  classical
  by_cases hab : a = b
  · subst hab
    ring
  obtain ⟨x, hx⟩ : ∃ x, x = fromCumulative y₀ i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (m i + 1) → ℝ, v = Pi.single a 1 - Pi.single b 1 := ⟨_, rfl⟩
  have hxpos : ∀ c, 0 < x c := fun c => hx ▸ fromCumulative_pos y₀ i c
  have hxsum : ∑ c, x c = 1 := hx ▸ sum_fromCumulative y₀ i
  have hvsum : ∑ c, v c = 0 := by
    simp [hv, Finset.sum_sub_distrib]
  have hpsum : ∀ s : ℝ, ∑ c, (x + s • v) c = 1 := fun s => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hvsum, hxsum, mul_zero, add_zero]
  -- the points of cumulative-payoff space that move player `i`'s strategy to `x + s • v`
  obtain ⟨g, hg_self, hg_ne⟩ : ∃ g : ℝ → CumulativePayoff V m,
      (∀ (s : ℝ) (k : Fin (m i)), g s ⟨i, k⟩ = Real.log ((x + s • v) k.succ / (x + s • v) 0)) ∧
      ∀ (s : ℝ) (j : V), j ≠ i → ∀ k : Fin (m j), g s ⟨j, k⟩ = y₀ ⟨j, k⟩ :=
    ⟨fun s => Sigma.uncurry (γ := fun _ _ => ℝ) (Function.update
        (Sigma.curry (γ := fun _ _ => ℝ) y₀) i
        fun k : Fin (m i) => Real.log ((x + s • v) k.succ / (x + s • v) 0)),
      fun s k => by simp [Sigma.uncurry],
      fun s j hj k => by simp [Sigma.uncurry, Sigma.curry, Function.update_of_ne hj]⟩
  have hg0 : g 0 = y₀ := by
    funext c
    obtain ⟨j, k⟩ := c
    by_cases hj : j = i
    · subst j
      rw [hg_self, zero_smul, add_zero, hx, fromCumulative_succ, fromCumulative_zero]
      have hS := (normFactor_pos y₀ i).ne'
      rw [div_div_div_cancel_right₀ hS, div_one, Real.log_exp]
    · exact hg_ne 0 j hj k
  have hpc : ∀ c, Continuous fun s : ℝ => (x + s • v) c := fun c => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hgc : ContinuousAt g 0 := by
    rw [continuousAt_pi]
    intro c
    obtain ⟨j, k⟩ := c
    by_cases hj : j = i
    · subst j
      simp only [hg_self]
      refine ContinuousAt.log ((hpc _).continuousAt.div (hpc _).continuousAt ?_) ?_
      · simpa using (hxpos 0).ne'
      · simpa using (div_pos (hxpos k.succ) (hxpos 0)).ne'
    · simp only [hg_ne _ j hj k]
      exact continuousAt_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ U ∧ ∀ c, 0 < (x + s • v) c := by
    refine Filter.Eventually.and (hgc.preimage_mem_nhds (by rw [hg0]; exact hU.mem_nhds hy₀)) ?_
    refine Filter.eventually_all.2 fun c => ?_
    exact continuousAt_const.eventually_lt (hpc c).continuousAt (by simpa using hxpos c)
  have hev' : ∀ᶠ s in 𝓝 (0 : ℝ), g (-s) ∈ U ∧ ∀ c, 0 < (x + (-s) • v) c :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev
  obtain ⟨s, ⟨⟨hgs, hps⟩, ⟨hgs', hps'⟩⟩, hs0⟩ :=
    (((hev.and hev').filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have hs0' : s ≠ 0 := hs0
  have hdiv : ∀ y ∈ U, ∑ j, selfLoopDivergence (G.payoffs j j) (fromCumulative y j) = 0 :=
    fun y hy => by
      rw [← vectorDivergence_cumulativeVectorField]
      exact hcons y hy
  have hself : ∀ t : ℝ, (∀ c, 0 < (x + t • v) c) → fromCumulative (g t) i = x + t • v :=
    fun t ht => fromCumulative_eq_of_log ht (hpsum t) (hg_self t)
  have hother : ∀ t : ℝ, ∀ j, j ≠ i → fromCumulative (g t) j = fromCumulative y₀ j :=
    fun t j hj => fromCumulative_congr (hg_ne t j hj)
  have hsum : ∑ j, (selfLoopDivergence (G.payoffs j j) (fromCumulative (g s) j) +
      selfLoopDivergence (G.payoffs j j) (fromCumulative (g (-s)) j) -
      2 * selfLoopDivergence (G.payoffs j j) (fromCumulative y₀ j)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv _ hgs,
      hdiv _ hgs', hdiv _ hy₀]
    ring
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hother s j hj, hother (-s) j hj]; ring)
    (fun h => absurd (Finset.mem_univ i) h), hself s hps, hself (-s) hps', ← hx, neg_smul,
    ← sub_eq_add_neg, selfLoopDivergence_add_sub, hv, single_sub_single_dotProduct_mulVec] at hsum
  have hs2 : (-2 * s ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0')
  exact (mul_eq_zero.1 hsum).resolve_left hs2


/-- **Volume conservation of replicator dynamics characterizes zero-sum games
(Boone–Piliouras 2019, Theorem 4).** A polymatrix game with self-loops is volume
conservative in cumulative-payoff space if and only if each of its diagonal games is
equivalent to a zero-sum game. In particular, volume conservation on a nonempty open set
forces volume conservation everywhere.

Volume conservation (at a point) is the vanishing of the divergence of the conjugate
vector field `v(y)_{i,k} = u_{i,k+1}(f⁻¹(y)) - u_{i,0}(f⁻¹(y))`, the infinitesimal form of
preservation of Lebesgue volume by the conjugate flow `ψ` (Liouville's formula). Actions
are `Fin (m i + 1)` with reference action `0` (the source's action `1`); every player has
a self-loop block `G.payoffs i i`, and off-edge blocks may be zero.

For a one-population game (Theorem 3 of the source) the conclusion reads
`A a b = B a b + A b b` with `B` antisymmetric: antisymmetry gives `B b b = 0`, so the
column constant satisfies `c b = A b b`.

Source: V. Boone, G. Piliouras, "From Darwin to Poincaré and von Neumann: recurrence and
cycles in evolutionary and algorithmic game theory", in Web and Internet Economics (WINE
2019), LNCS 11920, Springer, 2019, pp. 85–99, https://doi.org/10.1007/978-3-030-35389-6_7;
numbering as in arXiv:1910.01334, Section 4 (Theorems 2, 3, 4) and Appendix A (divergence
formula, Lemma 7), https://doi.org/10.48550/arXiv.1910.01334. -/
theorem isVolumeConservative_iff_diagonal_equivZeroSum
    {V : Type*} [Fintype V] {m : V → ℕ} (G : PolymatrixGame V m) :
    (IsVolumeConservative G ↔ ∀ i, EquivalentToZeroSum (G.payoffs i i)) ∧
      ((∃ U : Set (CumulativePayoff V m), IsOpen U ∧ U.Nonempty ∧
        ∀ y ∈ U, VolumeConservativeAt G y) → IsVolumeConservative G) := by
  classical
  have hif : (∀ i, EquivalentToZeroSum (G.payoffs i i)) → IsVolumeConservative G := by
    intro h y
    rw [VolumeConservativeAt, vectorDivergence_cumulativeVectorField]
    exact Finset.sum_eq_zero fun i _ =>
      selfLoopDivergence_eq_zero_of_equivalentToZeroSum (h i) (sum_fromCumulative y i)
  have honly : ∀ U : Set (CumulativePayoff V m), IsOpen U → U.Nonempty →
      (∀ y ∈ U, VolumeConservativeAt G y) → ∀ i, EquivalentToZeroSum (G.payoffs i i) := by
    rintro U hU ⟨y₀, hy₀⟩ hcons i
    exact equivalentToZeroSum_of_forall fun a b =>
      payoffs_add_sub_eq_zero_of_isOpen G hU hy₀ hcons i a b
  refine ⟨⟨fun h => honly Set.univ isOpen_univ Set.univ_nonempty fun y _ => h y, hif⟩, ?_⟩
  rintro ⟨U, hU, hne, hcons⟩
  exact hif (honly U hU hne hcons)

end Domains.Biology.Dynamics.ReplicatorVolumeConservation
