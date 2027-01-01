/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The Bini–Capovani–Romani–Lotti bound on the square exponent

`biniCapovaniRomaniLotti1979Upper` proves that, over every field $F$, the square matrix
multiplication circuit exponent satisfies $\omega(F) \le 3 \log_{12} 10$.

The proof follows [BCRL1979] and [B1980]. An approximate decomposition is a list of rank-one
terms whose factors are polynomials in an indeterminate $\varepsilon$ and whose sum is
$\varepsilon^h T + O(\varepsilon^{h + 1})$. The partial $2 \times 2$ product with one zero entry
has an approximate decomposition with five terms and $h = 1$; two copies give ten terms for the
$3 \times 2$ by $2 \times 2$ product. Cyclic rotations and Kronecker products give $1000$ terms
with $h = 3$ for the $12 \times 12$ product, and $1000^s$ terms with $h = 3 s$ for its $s$-th
power. Reading off the coefficient of $\varepsilon^h$ turns an approximate decomposition with
$r$ terms into an exact one with at most $r (h + 1)^2$ terms, over every field. The recursive
circuit bound `squareMatrixMultiplicationCircuitExponent_le_logb` then gives
$\omega(F) \le \log_{12^s} (1000^s (3 s + 1)^2)$, which tends to $3 \log_{12} 10$.

## References

* [BCRL1979] D. Bini, M. Capovani, F. Romani and G. Lotti, *$O(n^{2.7799})$ complexity for
  $n \times n$ approximate matrix multiplication*, Inform. Process. Lett. 8 (1979), 234–235.
* [B1980] D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*,
  Calcolo 17 (1980), 87–97.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent Polynomial Filter Topology

universe u v

section Border

variable {F : Type u} [Field F]

-- An approximate decomposition: the sum of the terms is `X ^ h * (T + X * E)`.
private def HasBorderRank {A B D : Type} (T : A → B → D → F) (r h : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → A → F[X]) (v : ι → B → F[X]) (w : ι → D → F[X])
    (E : A → B → D → F[X]), Fintype.card ι ≤ r ∧
      ∀ a b c, ∑ s, u s a * v s b * w s c = X ^ h * (C (T a b c) + X * E a b c)

private theorem HasBorderRank.restrict {A B C A' B' C' : Type} {T : A → B → C → F} {r h : ℕ}
    (H : HasBorderRank T r h) (T' : A' → B' → C' → F) (fa : A' → A) (fb : B' → B)
    (fc : C' → C) (hT : ∀ a b c, T' a b c = T (fa a) (fb b) (fc c)) :
    HasBorderRank T' r h := by
  obtain ⟨ι, _, u, v, w, E, hcard, hsum⟩ := H
  exact ⟨ι, inferInstance, fun s a => u s (fa a), fun s b => v s (fb b), fun s c => w s (fc c),
    fun a b c => E (fa a) (fb b) (fc c), hcard, fun a b c => by rw [hT, hsum]⟩

private theorem HasBorderRank.rotate {A B C : Type} {T : A → B → C → F} {r h : ℕ}
    (H : HasBorderRank T r h) : HasBorderRank (fun (b : B) (c : C) (a : A) => T a b c) r h := by
  obtain ⟨ι, _, u, v, w, E, hcard, hsum⟩ := H
  refine ⟨ι, inferInstance, v, w, u, fun b c a => E a b c, hcard, fun b c a => ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem HasBorderRank.kron {A₁ B₁ C₁ A₂ B₂ C₂ : Type} {T₁ : A₁ → B₁ → C₁ → F}
    {T₂ : A₂ → B₂ → C₂ → F} {r₁ r₂ h₁ h₂ : ℕ} (H₁ : HasBorderRank T₁ r₁ h₁)
    (H₂ : HasBorderRank T₂ r₂ h₂) :
    HasBorderRank (fun (a : A₁ × A₂) (b : B₁ × B₂) (c : C₁ × C₂) =>
      T₁ a.1 b.1 c.1 * T₂ a.2 b.2 c.2) (r₁ * r₂) (h₁ + h₂) := by
  obtain ⟨ι₁, _, u₁, v₁, w₁, E₁, hc₁, hs₁⟩ := H₁
  obtain ⟨ι₂, _, u₂, v₂, w₂, E₂, hc₂, hs₂⟩ := H₂
  refine ⟨ι₁ × ι₂, inferInstance, fun s a => u₁ s.1 a.1 * u₂ s.2 a.2,
    fun s b => v₁ s.1 b.1 * v₂ s.2 b.2, fun s c => w₁ s.1 c.1 * w₂ s.2 c.2,
    fun a b c => C (T₁ a.1 b.1 c.1) * E₂ a.2 b.2 c.2 + E₁ a.1 b.1 c.1 * C (T₂ a.2 b.2 c.2) +
      X * E₁ a.1 b.1 c.1 * E₂ a.2 b.2 c.2, ?_, fun a b c => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc₁ hc₂
  · calc ∑ s : ι₁ × ι₂, u₁ s.1 a.1 * u₂ s.2 a.2 * (v₁ s.1 b.1 * v₂ s.2 b.2) *
          (w₁ s.1 c.1 * w₂ s.2 c.2)
        = (∑ s, u₁ s a.1 * v₁ s b.1 * w₁ s c.1) * (∑ s, u₂ s a.2 * v₂ s b.2 * w₂ s c.2) := by
          rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [hs₁, hs₂, map_mul]
          ring

private theorem hasBorderRank_of_linear {A B D ι : Type} [Fintype ι] (T : A → B → D → F)
    (u₀ u₁ : ι → A → F) (v₀ v₁ : ι → B → F) (w₀ w₁ : ι → D → F)
    (h₀ : ∀ a b c, ∑ s, u₀ s a * v₀ s b * w₀ s c = 0)
    (h₁ : ∀ a b c, ∑ s, (u₁ s a * v₀ s b * w₀ s c + u₀ s a * v₁ s b * w₀ s c +
      u₀ s a * v₀ s b * w₁ s c) = T a b c) :
    HasBorderRank T (Fintype.card ι) 1 := by
  refine ⟨ι, inferInstance, fun s a => C (u₀ s a) + X * C (u₁ s a),
    fun s b => C (v₀ s b) + X * C (v₁ s b), fun s c => C (w₀ s c) + X * C (w₁ s c),
    fun a b c => ∑ s, (C (u₁ s a * v₁ s b * w₀ s c + u₁ s a * v₀ s b * w₁ s c +
      u₀ s a * v₁ s b * w₁ s c) + X * C (u₁ s a * v₁ s b * w₁ s c)), le_rfl, fun a b c => ?_⟩
  rw [← h₁ a b c, pow_one]
  calc ∑ s, (C (u₀ s a) + X * C (u₁ s a)) * (C (v₀ s b) + X * C (v₁ s b)) *
        (C (w₀ s c) + X * C (w₁ s c))
      = ∑ s, (C (u₀ s a * v₀ s b * w₀ s c) + X * (C (u₁ s a * v₀ s b * w₀ s c +
          u₀ s a * v₁ s b * w₀ s c + u₀ s a * v₀ s b * w₁ s c) +
          X * (C (u₁ s a * v₁ s b * w₀ s c + u₁ s a * v₀ s b * w₁ s c +
            u₀ s a * v₁ s b * w₁ s c) + X * C (u₁ s a * v₁ s b * w₁ s c)))) :=
        Finset.sum_congr rfl fun s _ => by
          simp only [map_add, map_mul]
          ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← map_sum, h₀ a b c, map_zero, zero_add, ← Finset.mul_sum,
          Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum]

private theorem rank_congr {A B C : Type} {T T' : A → B → C → F} {r : ℕ}
    (h : ∀ a b c, T a b c = T' a b c) (H : HasTrilinearRankAtMost T' r) :
    HasTrilinearRankAtMost T r := by
  obtain ⟨l, hl, he⟩ := H
  exact ⟨l, hl, fun a b c => (h a b c).trans (he a b c)⟩

private theorem rank_one {A B C : Type} (f : A → F) (g : B → F) (k : C → F) :
    HasTrilinearRankAtMost (fun a b c => f a * g b * k c) 1 :=
  ⟨[⟨f, g, k⟩], le_rfl, fun a b c => by simp [RankOneTrilinearTerm.eval]⟩

private theorem rank_add {A B C : Type} {T₁ T₂ : A → B → C → F} {r₁ r₂ : ℕ}
    (H₁ : HasTrilinearRankAtMost T₁ r₁) (H₂ : HasTrilinearRankAtMost T₂ r₂) :
    HasTrilinearRankAtMost (fun a b c => T₁ a b c + T₂ a b c) (r₁ + r₂) := by
  obtain ⟨l₁, hl₁, he₁⟩ := H₁
  obtain ⟨l₂, hl₂, he₂⟩ := H₂
  refine ⟨l₁ ++ l₂, ?_, fun a b c => ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.map_append, List.sum_append, ← he₁, ← he₂]

private theorem rank_sum {A B C ι : Type} (S : Finset ι) (T : ι → A → B → C → F) (r : ι → ℕ)
    (H : ∀ i ∈ S, HasTrilinearRankAtMost (T i) (r i)) :
    HasTrilinearRankAtMost (fun a b c => ∑ i ∈ S, T i a b c) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], le_rfl, fun a b c => by simp⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact rank_congr (fun a b c => Finset.sum_insert hi)
      (rank_add (H i (Finset.mem_insert_self i S))
        (ih fun j hj => H j (Finset.mem_insert_of_mem hj)))

-- The coefficient of `X ^ h` of an approximate decomposition is an exact one.
private theorem HasBorderRank.rank {A B D : Type} {T : A → B → D → F} {r h : ℕ}
    (H : HasBorderRank T r h) : HasTrilinearRankAtMost T (r * ((h + 1) * (h + 1))) := by
  obtain ⟨ι, _, u, v, w, E, hcard, hsum⟩ := H
  have key : ∀ a b c, T a b c = ∑ s, ∑ x ∈ Finset.antidiagonal h,
      ∑ y ∈ Finset.antidiagonal x.1, (u s a).coeff y.1 * (v s b).coeff y.2 * (w s c).coeff x.2 := by
    intro a b c
    have hc : (∑ s, u s a * v s b * w s c).coeff h =
        (X ^ h * (C (T a b c) + X * E a b c)).coeff h := by
      rw [hsum]
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero,
      Polynomial.finsetSum_coeff] at hc
    rw [← hc]
    simp only [Polynomial.coeff_mul, Finset.sum_mul]
  refine (rank_congr key (rank_sum Finset.univ _ _ fun s _ =>
    rank_sum (Finset.antidiagonal h) _ _ fun x _ =>
      rank_sum (Finset.antidiagonal x.1) _ (fun _ => 1) fun y _ =>
        rank_one (fun a => (u s a).coeff y.1) (fun b => (v s b).coeff y.2)
          (fun c => (w s c).coeff x.2))).mono ?_
  calc ∑ _s : ι, ∑ x ∈ Finset.antidiagonal h, ∑ _y ∈ Finset.antidiagonal x.1, 1
      = ∑ _s : ι, ∑ x ∈ Finset.antidiagonal h, (x.1 + 1) := by
        simp [Finset.Nat.card_antidiagonal]
    _ ≤ ∑ _s : ι, ∑ _x ∈ Finset.antidiagonal h, (h + 1) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun x hx => by
          have := Finset.mem_antidiagonal.mp hx
          omega
    _ = Fintype.card ι * ((h + 1) * (h + 1)) := by
        simp [Finset.Nat.card_antidiagonal]
    _ ≤ r * ((h + 1) * (h + 1)) := Nat.mul_le_mul_right _ hcard

end Border

section MatrixMultiplication

variable {F : Type u} [Field F]

private def splitCoordinate {m₁ m₂ n₁ n₂ : ℕ} (a : MatrixCoordinate (m₁ * m₂) (n₁ * n₂)) :
    MatrixCoordinate m₁ n₁ × MatrixCoordinate m₂ n₂ :=
  (((finProdFinEquiv.symm a.1).1, (finProdFinEquiv.symm a.2).1),
    ((finProdFinEquiv.symm a.1).2, (finProdFinEquiv.symm a.2).2))

private theorem HasBorderRank.mm_mul {m₁ n₁ p₁ m₂ n₂ p₂ r₁ r₂ h₁ h₂ : ℕ}
    (H₁ : HasBorderRank (matrixMultiplicationTensor F m₁ n₁ p₁) r₁ h₁)
    (H₂ : HasBorderRank (matrixMultiplicationTensor F m₂ n₂ p₂) r₂ h₂) :
    HasBorderRank (matrixMultiplicationTensor F (m₁ * m₂) (n₁ * n₂) (p₁ * p₂))
      (r₁ * r₂) (h₁ + h₂) := by
  refine (H₁.kron H₂).restrict _ splitCoordinate splitCoordinate splitCoordinate
    fun a b c => ?_
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective a₁
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective a₂
  obtain ⟨⟨k, k'⟩, rfl⟩ := finProdFinEquiv.surjective b₁
  obtain ⟨⟨l, l'⟩, rfl⟩ := finProdFinEquiv.surjective b₂
  obtain ⟨⟨q, q'⟩, rfl⟩ := finProdFinEquiv.surjective c₁
  obtain ⟨⟨t, t'⟩, rfl⟩ := finProdFinEquiv.surjective c₂
  simp only [matrixMultiplicationTensor, splitCoordinate, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp only [mul_one, mul_zero] <;> tauto

private theorem HasBorderRank.mm_rotate {m n p r h : ℕ}
    (H : HasBorderRank (matrixMultiplicationTensor F m n p) r h) :
    HasBorderRank (matrixMultiplicationTensor F n p m) r h := by
  refine H.rotate.restrict _ id id id fun a b c => ?_
  simp only [matrixMultiplicationTensor, id]
  exact if_congr (by tauto) rfl rfl

private theorem hasBorderRank_mm_one :
    HasBorderRank (matrixMultiplicationTensor F 1 1 1) 1 0 := by
  refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ _ => 0,
    by simp, fun a b c => ?_⟩
  have hT : a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  simp [matrixMultiplicationTensor, hT]

private def bcrlA (x₀₀ x₀₁ x₁₀ x₁₁ x₂₀ x₂₁ : ℤ) : MatrixCoordinate 3 2 → ℤ :=
  fun a => ![![x₀₀, x₀₁], ![x₁₀, x₁₁], ![x₂₀, x₂₁]] a.1 a.2

private def bcrlB (x₀₀ x₀₁ x₁₀ x₁₁ : ℤ) : MatrixCoordinate 2 2 → ℤ :=
  fun a => ![![x₀₀, x₀₁], ![x₁₀, x₁₁]] a.1 a.2

private def bcrlC (x₀₀ x₀₁ x₀₂ x₁₀ x₁₁ x₁₂ : ℤ) : MatrixCoordinate 2 3 → ℤ :=
  fun a => ![![x₀₀, x₀₁, x₀₂], ![x₁₀, x₁₁, x₁₂]] a.1 a.2

-- Two copies of the five-term approximate algorithm for the partial `2 × 2` product: the first
-- on rows `0, 1` of the `3 × 2` factor, the second on rows `2, 1` with the columns swapped.
private def bcrlU₀ : Fin 10 → MatrixCoordinate 3 2 → ℤ :=
  ![bcrlA 0 1 0 0 0 0,
    bcrlA 0 0 1 0 0 0,
    bcrlA 0 (-1) 0 0 0 0,
    bcrlA 0 0 (-1) 0 0 0,
    bcrlA 0 1 1 0 0 0,
    bcrlA 0 0 0 0 1 0,
    bcrlA 0 0 0 1 0 0,
    bcrlA 0 0 0 0 (-1) 0,
    bcrlA 0 0 0 (-1) 0 0,
    bcrlA 0 0 0 1 1 0]

private def bcrlU₁ : Fin 10 → MatrixCoordinate 3 2 → ℤ :=
  ![bcrlA 1 0 0 0 0 0,
    bcrlA 1 0 0 0 0 0,
    bcrlA 0 0 0 0 0 0,
    bcrlA 0 0 0 0 0 0,
    bcrlA 0 0 0 0 0 0,
    bcrlA 0 0 0 0 0 1,
    bcrlA 0 0 0 0 0 1,
    bcrlA 0 0 0 0 0 0,
    bcrlA 0 0 0 0 0 0,
    bcrlA 0 0 0 0 0 0]

private def bcrlV₀ : Fin 10 → MatrixCoordinate 2 2 → ℤ :=
  ![bcrlB 0 1 0 0,
    bcrlB 1 0 0 0,
    bcrlB 0 1 0 0,
    bcrlB 1 1 0 0,
    bcrlB 0 1 0 0,
    bcrlB 0 0 0 1,
    bcrlB 0 0 1 0,
    bcrlB 0 0 0 1,
    bcrlB 0 0 1 1,
    bcrlB 0 0 0 1]

private def bcrlV₁ : Fin 10 → MatrixCoordinate 2 2 → ℤ :=
  ![bcrlB 0 0 0 1,
    bcrlB 0 0 0 0,
    bcrlB 0 0 0 0,
    bcrlB 0 0 1 0,
    bcrlB 0 0 1 0,
    bcrlB 0 1 0 0,
    bcrlB 0 0 0 0,
    bcrlB 0 0 0 0,
    bcrlB 1 0 0 0,
    bcrlB 1 0 0 0]

private def bcrlW₀ : Fin 10 → MatrixCoordinate 2 3 → ℤ :=
  ![bcrlC 0 0 0 1 0 0,
    bcrlC 1 0 0 0 0 0,
    bcrlC 1 0 0 1 0 0,
    bcrlC 1 0 0 0 0 0,
    bcrlC 1 0 0 0 0 0,
    bcrlC 0 0 0 0 0 1,
    bcrlC 0 0 1 0 0 0,
    bcrlC 0 0 1 0 0 1,
    bcrlC 0 0 1 0 0 0,
    bcrlC 0 0 1 0 0 0]

private def bcrlW₁ : Fin 10 → MatrixCoordinate 2 3 → ℤ :=
  ![bcrlC 0 0 0 0 0 0,
    bcrlC 0 1 0 0 0 0,
    bcrlC 0 0 0 0 1 0,
    bcrlC 0 0 0 0 0 0,
    bcrlC 0 0 0 0 1 0,
    bcrlC 0 0 0 0 0 0,
    bcrlC 0 1 0 0 0 0,
    bcrlC 0 0 0 0 1 0,
    bcrlC 0 0 0 0 0 0,
    bcrlC 0 0 0 0 1 0]

private theorem bcrl_constant : ∀ a b c,
    ∑ s, bcrlU₀ s a * bcrlV₀ s b * bcrlW₀ s c = 0 := by
  decide

private theorem bcrl_linear : ∀ a b c,
    ∑ s, (bcrlU₁ s a * bcrlV₀ s b * bcrlW₀ s c + bcrlU₀ s a * bcrlV₁ s b * bcrlW₀ s c +
      bcrlU₀ s a * bcrlV₀ s b * bcrlW₁ s c) =
      if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0 := by
  decide

private theorem hasBorderRank_mm_three_two_two :
    HasBorderRank (matrixMultiplicationTensor F 3 2 2) 10 1 := by
  have h := hasBorderRank_of_linear (matrixMultiplicationTensor F 3 2 2)
    (fun s a => (bcrlU₀ s a : F)) (fun s a => (bcrlU₁ s a : F))
    (fun s b => (bcrlV₀ s b : F)) (fun s b => (bcrlV₁ s b : F))
    (fun s c => (bcrlW₀ s c : F)) (fun s c => (bcrlW₁ s c : F))
    (fun a b c => by exact_mod_cast congrArg (Int.cast : ℤ → F) (bcrl_constant a b c))
    (fun a b c => by
      have := congrArg (Int.cast : ℤ → F) (bcrl_linear a b c)
      push_cast at this
      rw [this, matrixMultiplicationTensor])
  simpa using h

private theorem hasBorderRank_mm_twelve :
    HasBorderRank (matrixMultiplicationTensor F 12 12 12) 1000 3 := by
  have h₁ := hasBorderRank_mm_three_two_two (F := F)
  have h₂ := h₁.mm_rotate
  have h₃ := h₂.mm_rotate
  exact (h₁.mm_mul h₃).mm_mul h₂

private theorem hasBorderRank_mm_twelve_pow (s : ℕ) :
    HasBorderRank (matrixMultiplicationTensor F (12 ^ s) (12 ^ s) (12 ^ s)) (1000 ^ s) (3 * s) := by
  induction s with
  | zero => exact hasBorderRank_mm_one
  | succ s ih =>
    have h := ih.mm_mul (hasBorderRank_mm_twelve (F := F))
    rwa [← pow_succ, ← pow_succ, show 3 * s + 3 = 3 * (s + 1) by ring] at h

private theorem rank_mm_twelve_pow (s : ℕ) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (12 ^ s))
      (1000 ^ s * ((3 * s + 1) * (3 * s + 1))) :=
  (hasBorderRank_mm_twelve_pow s).rank

end MatrixMultiplication

private theorem exponent_le_of_pos (F : Type u) [Field F] {N : ℕ} (hN : 1 ≤ N) :
    squareMatrixMultiplicationCircuitExponent F ≤
      ENNReal.ofReal (3 * (Real.log 10 / Real.log 12) + 8 / Real.log 12 / N) := by
  set s := N ^ 2 with hs
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ hN
  have hM : (3 * s + 1) * (3 * s + 1) ≤ (2 * N) ^ 4 := by
    have h1 : 3 * s + 1 ≤ (2 * N) ^ 2 := by
      rw [hs, mul_pow]
      nlinarith
    calc (3 * s + 1) * (3 * s + 1) ≤ (2 * N) ^ 2 * (2 * N) ^ 2 := Nat.mul_le_mul h1 h1
      _ = (2 * N) ^ 4 := by ring
  have hrank := (rank_mm_twelve_pow (F := F) s).mono (Nat.mul_le_mul_left (1000 ^ s) hM)
  have hq : 2 ≤ 12 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs1)
  have hqr : (12 ^ s) ^ 2 < 1000 ^ s * (2 * N) ^ 4 := by
    have h144 : (12 ^ s) ^ 2 < 1000 ^ s := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h1 : 1 ≤ (2 * N) ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc (12 ^ s) ^ 2 < 1000 ^ s := h144
      _ ≤ 1000 ^ s * (2 * N) ^ 4 := Nat.le_mul_of_pos_right _ h1
  refine (squareMatrixMultiplicationCircuitExponent_le_logb hq hqr hrank).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hlog1000 : Real.log 1000 = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h2N : Real.log (2 * N) ≤ 2 * N := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * N by positivity)
    linarith
  rw [Real.logb]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    hlog1000, hs]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hexp : 3 * (Real.log 10 / Real.log 12) * ((N : ℝ) ^ 2 * Real.log 12) =
      (N : ℝ) ^ 2 * (3 * Real.log 10) := by
    field_simp
  have hexp2 : 8 / Real.log 12 / N * ((N : ℝ) ^ 2 * Real.log 12) = 8 * N := by
    field_simp
  rw [add_mul, hexp, hexp2]
  nlinarith

/-- **Bini–Capovani–Romani–Lotti bound on the square exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 3 \log_{12} 10$.

Source: C15a [BCRL1979, B1980], the `3 log₁₂ 10` approximate-algorithm bound. -/
public theorem biniCapovaniRomaniLotti1979Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal (3 * (Real.log 10 / Real.log 12))
    := by
  intro F _
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal
      (3 * (Real.log 10 / Real.log 12) + 8 / Real.log 12 / N)) atTop
      (𝓝 (ENNReal.ofReal (3 * (Real.log 10 / Real.log 12)))) := by
    have h := (tendsto_const_nhds (x := 3 * (Real.log 10 / Real.log 12))).add
      (tendsto_const_div_atTop_nhds_zero_nat (8 / Real.log 12))
    rw [add_zero] at h
    exact (ENNReal.continuous_ofReal.tendsto _).comp h
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun N hN => exponent_le_of_pos F hN⟩)

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
