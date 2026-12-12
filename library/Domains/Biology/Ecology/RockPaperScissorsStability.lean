/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Domains.Biology.Dynamics.ReplicatorStability
public import Domains.Biology.Ecology.BoundaryESSStability
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
public import Domains.Biology.Ecology.RockPaperScissors
import MathlibExt.Analysis.Convex.ConstrainedOptimization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rock–paper–scissors: Zeeman's stability theorem

For losses `aᵢ > 0` and wins `bᵢ > 0`, let `A = rpsMatrix a b` and let `z` be the interior rest
point of the replicator equation `xᵢ' = xᵢ ((A x)ᵢ - xᵀ A x)` on the simplex `S₃`. After Zeeman
(1980), Hofbauer and Sigmund (2003, Theorem 2) state that the following are equivalent: (a) `z` is
asymptotically stable; (b) `z` is globally stable; (c) `det A > 0`; (d) `zᵀ A z > 0`. This module
proves these equivalences for the solutions on `[0, ∞)` of the library's replicator equation.

Stability is in the sense of Hofbauer and Sigmund (2003, §2.2, p. 482), relative to the simplex,
with the library's predicates: Lyapunov stability is
`WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsLyapunovStable` and asymptotic stability
is `Domains.Biology.Ecology.BoundaryESSStability.IsAsymptoticallyStable`. They state the replicator
equation as `IsReplicatorSolution A`, which asserts the same coordinate derivatives as
`Replicator.IsSolution (fun y => A *ᵥ y)`
(`BoundaryESSStabilityWanted.isReplicatorSolution_iff_isSolution_mulVec`), and the simplex as
`simplex`, the same set as `IsMixed`. A rest point `z` is globally stable (`IsGloballyStable`) when
it is stable and every solution starting in the simplex with `xᵢ(0) > 0` for every `i` with
`zᵢ > 0` converges to `z`; for an interior `z` these are the solutions starting in the interior of
`S₃`.

## Main definitions

* `IsGloballyStable A z`: `z` is a globally stable rest point (Hofbauer and Sigmund 2003, §2.2).
* `lyapunovFunction a b`: the function `V` of the implementation notes.

## Main results

* `hasDerivAt_lyapunovFunction`: for `aᵢ, bᵢ > 0`, along every solution, at each time `t ≥ 0` at
  which every `xᵢ(t) > 0`, `V` changes at the rate `-(det A / 2) (∑ⱼ xⱼ / uⱼ) ∑ᵢ (T(x)ᵢ - T(n)ᵢ)²`.
* `tendsto_of_det_pos`: for `aᵢ, bᵢ > 0` and `det A > 0`, every solution starting in the interior
  of `S₃` converges to `z`.
* `not_tendsto_of_det_nonpos`: for `aᵢ, bᵢ > 0` and `det A ≤ 0`, no solution starting in the
  interior of `S₃` at a point other than `z` converges to `z`.
* `zeeman_tfae`: for `aᵢ, bᵢ > 0`, Zeeman's equivalences (a) ⇔ (b) ⇔ (c) ⇔ (d).

## Implementation notes

The power product `∏ xᵢ ^ zᵢ` changes along interior solutions at the rate `zᵀ A x - xᵀ A x`
(Hofbauer and Sigmund 2003, (5)), which for some of these games takes both signs: the tests give a
game with `det A > 0` and two interior points where it is `1/64` and `-1/64`. Instead, for all
real `a` and `b`, the weights
`u = (b₂ b₃ + a₂ b₃ + a₂ a₃, b₃ b₁ + a₃ b₁ + a₃ a₁, b₁ b₂ + a₁ b₂ + a₁ a₂)` satisfy
`bᵢ uᵢ - aᵢ₊₁ uᵢ₊₁ = det A` (indices mod 3), so the game `B = A diag(u)` has `Bᵢⱼ + Bⱼᵢ = det A`
for `i ≠ j`. For `aᵢ, bᵢ > 0`, `T(x) = (xᵢ / uᵢ)ᵢ / ∑ⱼ xⱼ / uⱼ` and `n = restWeight a b`, the
function `V(x) = ∑ᵢ T(n)ᵢ log (T(n)ᵢ / T(x)ᵢ)` vanishes at `z`, is positive at every other interior
point of `S₃`, and changes at the rate above. So for `det A > 0` it is a strict Lyapunov function,
and compactness of `S₃` and the intermediate value theorem give Lyapunov stability and global
attraction, as in `Domains.Biology.Dynamics.ReplicatorStability`; for `det A ≤ 0` it does not
decrease, so no other interior orbit converges to `z`. Solutions exist from every point of `S₃`
(`Replicator.exists_isSolution_mulVec`). Hofbauer and Sigmund (2003) state the theorem without
proof, citing Zeeman (1980), which was not read; this Lyapunov function and the proof are derived
here.

## References

* E. C. Zeeman, *Population dynamics from game theory*, in *Global Theory of Dynamical Systems*,
  Lecture Notes in Math. 819, Springer (1980).
* J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40
  (2003), 479–519, doi:10.1090/S0273-0979-03-00988-1, §2.2, §2.4 and Theorem 2.
-/

@[expose] public section

namespace Domains.Biology.Ecology.RockPaperScissors

open Matrix Filter Topology Set
open MathlibExt.Biology.Dynamics

variable {a b : Fin 3 → ℝ}

-- For all real `a` and `b`, the weights
-- `u = (b₂ b₃ + a₂ b₃ + a₂ a₃, b₃ b₁ + a₃ b₁ + a₃ a₁, b₁ b₂ + a₁ b₂ + a₁ a₂)` of the Lyapunov
-- function, with `bᵢ uᵢ - aᵢ₊₁ uᵢ₊₁ = det A` (indices mod 3).
def lyapunovWeight (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![b 1 * b 2 + a 1 * b 2 + a 1 * a 2, b 2 * b 0 + a 2 * b 0 + a 2 * a 0,
    b 0 * b 1 + a 0 * b 1 + a 0 * a 1]

-- For all real `a`, `b` and `x`, the point `T(x)` with `T(x)ᵢ = (xᵢ / uᵢ) / ∑ⱼ xⱼ / uⱼ`.
noncomputable def lyapunovPoint (a b x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i / lyapunovWeight a b i / ∑ j, x j / lyapunovWeight a b j

/-- **Reweighted relative entropy of the rock–paper–scissors game.** For losses `a`, wins `b` and
a state `x`, the value `V(x) = ∑ᵢ wᵢ (log wᵢ - log T(x)ᵢ)` (`Replicator.relEntropy w (T x)`),
where `T(y)ᵢ = (yᵢ / uᵢ) / ∑ⱼ yⱼ / uⱼ` for the weights
`u = (b₂ b₃ + a₂ b₃ + a₂ a₃, b₃ b₁ + a₃ b₁ + a₃ a₁, b₁ b₂ + a₁ b₂ + a₁ a₂)`, and `w = T(n)` for
`n = restWeight a b`, with Lean indices `0, 1, 2` for strategies `1, 2, 3`. Here `y / 0 = 0`,
`log 0 = 0` and `log y = log |y|`.

Source: derived here. -/
noncomputable def lyapunovFunction (a b x : Fin 3 → ℝ) : ℝ :=
  Replicator.relEntropy (lyapunovPoint a b (restWeight a b)) (lyapunovPoint a b x)

-- For `aᵢ > 0` and `bᵢ > 0`, every weight `uᵢ` is positive.
lemma lyapunovWeight_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin 3) :
    0 < lyapunovWeight a b i := by
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  fin_cases i
  · change 0 < b 1 * b 2 + a 1 * b 2 + a 1 * a 2
    positivity
  · change 0 < b 2 * b 0 + a 2 * b 0 + a 2 * a 0
    positivity
  · change 0 < b 0 * b 1 + a 0 * b 1 + a 0 * a 1
    positivity

-- For `aᵢ, bᵢ > 0` and `x` with every `xᵢ > 0`, `∑ⱼ xⱼ / uⱼ > 0`.
lemma sum_div_lyapunovWeight_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < ∑ j, x j / lyapunovWeight a b j :=
  Finset.sum_pos (fun j _ => div_pos (hx j) (lyapunovWeight_pos ha hb j)) Finset.univ_nonempty

-- For `aᵢ, bᵢ > 0` and `x` in `S₃`, `∑ⱼ xⱼ / uⱼ > 0`.
lemma sum_div_lyapunovWeight_pos_of_mem (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    0 < ∑ j, x j / lyapunovWeight a b j := by
  have hu := lyapunovWeight_pos ha hb
  obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
    by_contra h
    push Not at h
    have : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  exact Finset.sum_pos' (fun i _ => div_nonneg (hx0 i) (hu i).le)
    ⟨j, Finset.mem_univ j, div_pos hj (hu j)⟩

-- For all real `a`, `b` and `x` with `∑ⱼ xⱼ / uⱼ ≠ 0`, the coordinates of `T(x)` sum to `1`.
lemma sum_lyapunovPoint {x : Fin 3 → ℝ} (hS : ∑ j, x j / lyapunovWeight a b j ≠ 0) :
    ∑ i, lyapunovPoint a b x i = 1 := by
  simp only [lyapunovPoint, ← Finset.sum_div, div_self hS]

-- For `aᵢ, bᵢ > 0` and `x` with every `xᵢ > 0`, every `T(x)ᵢ` is positive.
lemma lyapunovPoint_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) (i : Fin 3) : 0 < lyapunovPoint a b x i :=
  div_pos (div_pos (hx i) (lyapunovWeight_pos ha hb i)) (sum_div_lyapunovWeight_pos ha hb hx)

-- For all real `a`, `b`, `x` and `c ≠ 0`, `T(x / c) = T(x)`.
lemma lyapunovPoint_div (x : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    lyapunovPoint a b (fun i => x i / c) = lyapunovPoint a b x := by
  ext i
  simp only [lyapunovPoint]
  have hsum : ∑ j, x j / c / lyapunovWeight a b j = (∑ j, x j / lyapunovWeight a b j) / c := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  rcases eq_or_ne (∑ j, x j / lyapunovWeight a b j) 0 with hS | hS
  · simp [hS]
  · field_simp

-- For `aᵢ, bᵢ > 0` and `x` with `∑ xᵢ = 1` and `∑ⱼ xⱼ / uⱼ ≠ 0`, `T(x) = T(n)` forces
-- `x = n / ∑ⱼ nⱼ`.
lemma eq_of_lyapunovPoint_eq (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx1 : ∑ i, x i = 1) (hS : ∑ j, x j / lyapunovWeight a b j ≠ 0)
    (h : lyapunovPoint a b x = lyapunovPoint a b (restWeight a b)) :
    x = fun i => restWeight a b i / ∑ j, restWeight a b j := by
  have hu := lyapunovWeight_pos ha hb
  have hn := restWeight_pos ha hb
  have hSn := sum_div_lyapunovWeight_pos ha hb hn
  have hs : 0 < ∑ j, restWeight a b j := Finset.sum_pos (fun j _ => hn j) Finset.univ_nonempty
  have hxi : ∀ i, x i = (∑ j, x j / lyapunovWeight a b j) /
      (∑ j, restWeight a b j / lyapunovWeight a b j) * restWeight a b i := by
    intro i
    have hi : x i / lyapunovWeight a b i / ∑ j, x j / lyapunovWeight a b j =
        restWeight a b i / lyapunovWeight a b i /
          ∑ j, restWeight a b j / lyapunovWeight a b j := congrFun h i
    have hui := (hu i).ne'
    field_simp at hi
    field_simp
    linear_combination hi
  have hc : (∑ j, x j / lyapunovWeight a b j) / (∑ j, restWeight a b j / lyapunovWeight a b j) *
      ∑ j, restWeight a b j = 1 := by
    rw [Finset.mul_sum, ← hx1]
    exact Finset.sum_congr rfl fun j _ => (hxi j).symm
  ext i
  rw [hxi i, eq_div_iff hs.ne']
  linear_combination restWeight a b i * hc

-- For `aᵢ, bᵢ > 0`, `w = T(n)` has positive coordinates summing to `1`.
lemma lyapunovPoint_restWeight_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin 3) :
    0 < lyapunovPoint a b (restWeight a b) i :=
  lyapunovPoint_pos ha hb (restWeight_pos ha hb) i

lemma sum_lyapunovPoint_restWeight (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∑ i, lyapunovPoint a b (restWeight a b) i = 1 :=
  sum_lyapunovPoint (sum_div_lyapunovWeight_pos ha hb (restWeight_pos ha hb)).ne'

-- For `aᵢ, bᵢ > 0`, `V` vanishes at the interior rest point `n / ∑ⱼ nⱼ`.
lemma lyapunovFunction_restWeight_div (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    lyapunovFunction a b (fun i => restWeight a b i / ∑ j, restWeight a b j) = 0 := by
  have hs : (∑ j, restWeight a b j) ≠ 0 :=
    (Finset.sum_pos (fun j _ => restWeight_pos ha hb j) Finset.univ_nonempty).ne'
  rw [lyapunovFunction, lyapunovPoint_div _ hs, Replicator.relEntropy_self]

-- For `aᵢ, bᵢ > 0`, `V` is positive at every interior point of `S₃` other than `n / ∑ⱼ nⱼ`.
lemma lyapunovFunction_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1)
    (hne : x ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) :
    0 < lyapunovFunction a b x :=
  Replicator.relEntropy_pos (lyapunovPoint_restWeight_pos ha hb)
    (sum_lyapunovPoint_restWeight ha hb) (lyapunovPoint_pos ha hb hx)
    (sum_lyapunovPoint (sum_div_lyapunovWeight_pos ha hb hx).ne')
    fun h => hne (eq_of_lyapunovPoint_eq ha hb hx1 (sum_div_lyapunovWeight_pos ha hb hx).ne' h)

-- For `aᵢ, bᵢ > 0`, `V` is nonnegative on the interior of `S₃`.
lemma lyapunovFunction_nonneg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1) : 0 ≤ lyapunovFunction a b x := by
  by_cases hxz : x = fun i => restWeight a b i / ∑ j, restWeight a b j
  · rw [hxz, lyapunovFunction_restWeight_div ha hb]
  · exact (lyapunovFunction_pos ha hb hx hx1 hxz).le

-- For all real `a` and `b`, `T` is continuous where `∑ⱼ xⱼ / uⱼ ≠ 0`.
lemma continuousOn_lyapunovPoint :
    ContinuousOn (lyapunovPoint a b) {x | ∑ j, x j / lyapunovWeight a b j ≠ 0} := by
  refine continuousOn_pi.2 fun i => ?_
  exact ContinuousOn.div ((continuous_apply i).div_const _).continuousOn
    (continuous_finsetSum _ fun j _ => (continuous_apply j).div_const _).continuousOn
    fun x hx => hx

-- For `aᵢ, bᵢ > 0`, `V` is continuous on the positive orthant.
lemma continuousOn_lyapunovFunction (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ContinuousOn (lyapunovFunction a b) {x | ∀ i, 0 < x i} :=
  (Replicator.continuousOn_relEntropy _).comp
    (continuousOn_lyapunovPoint.mono fun _ hx => (sum_div_lyapunovWeight_pos ha hb hx).ne')
    fun _ hx i => (lyapunovPoint_pos ha hb hx i).ne'

-- For `aᵢ, bᵢ > 0`, `V` is continuous at every point of the positive orthant.
lemma continuousAt_lyapunovFunction (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) : ContinuousAt (lyapunovFunction a b) x := by
  refine (continuousOn_lyapunovFunction ha hb).continuousAt (IsOpen.mem_nhds ?_ hx)
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

-- For all real `a`, `b`, `w`, `y` and `c` with `∑ wᵢ = 1` and every `(A (u ⊙ w))ᵢ = c`, and
-- `s = ∑ yᵢ`: `s wᵀ A (u ⊙ y) - yᵀ A (u ⊙ y) = (det A / 2) ∑ᵢ (yᵢ - s wᵢ)²`. The proof uses
-- `bᵢ uᵢ - aᵢ₊₁ uᵢ₊₁ = det A`, that is, `Bᵢⱼ + Bⱼᵢ = det A` for `i ≠ j` and `B = A diag(u)`.
private lemma key_identity (a b w y : Fin 3 → ℝ) (c : ℝ) (hw : ∑ i, w i = 1)
    (hB : ∀ i, (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * w j) i = c) :
    (∑ i, y i) * ∑ i, w i * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i -
        ∑ i, y i * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i =
      (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / 2 * ∑ i, (y i - (∑ j, y j) * w i) ^ 2 := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  simp only [rpsMatrix_mulVec, lyapunovWeight, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 hw ⊢
  linear_combination
    ((y 0 + y 1 + y 2) ^ 2 * c - (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / 2 * (y 0 + y 1 + y 2) ^ 2 *
        (w 0 + w 1 + w 2 - 1)) * hw +
      ((y 0 + y 1 + y 2) ^ 2 * w 0 - (y 0 + y 1 + y 2) * y 0) * h0 +
      ((y 0 + y 1 + y 2) ^ 2 * w 1 - (y 0 + y 1 + y 2) * y 1) * h1 +
      ((y 0 + y 1 + y 2) ^ 2 * w 2 - (y 0 + y 1 + y 2) * y 2) * h2

-- The same identity divided by `s ≠ 0`, in the form the derivative of `V` takes.
private lemma rate_identity (a b w y : Fin 3 → ℝ) (c : ℝ) (hw : ∑ i, w i = 1)
    (hB : ∀ i, (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * w j) i = c)
    (hy : ∑ j, y j ≠ 0) :
    ∑ i, w i * ((rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i -
        (∑ j, y j * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) j) / ∑ j, y j) =
      (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / 2 * (∑ j, y j) *
        ∑ i, (y i / ∑ j, y j - w i) ^ 2 := by
  have hk := key_identity a b w y c hw hB
  have hL : ∑ i, w i * ((rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i -
        (∑ j, y j * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) j) / ∑ j, y j) =
      ((∑ i, y i) * (∑ i, w i * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i) -
        ∑ i, y i * (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * y j) i) / ∑ j, y j := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    field_simp
  have hR : ∑ i, (y i / ∑ j, y j - w i) ^ 2 =
      (∑ i, (y i - (∑ j, y j) * w i) ^ 2) / (∑ j, y j) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [hL, hR, hk]
  field_simp

-- For `aᵢ, bᵢ > 0`, every coordinate of `A (u ⊙ T(n))` is `(b₁ b₂ b₃ - a₁ a₂ a₃) / ∑ⱼ nⱼ / uⱼ`.
private lemma rpsMatrix_mulVec_lyapunovWeight_mul (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (i : Fin 3) :
    (rpsMatrix a b *ᵥ fun j => lyapunovWeight a b j * lyapunovPoint a b (restWeight a b) j) i =
      (b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ j, restWeight a b j / lyapunovWeight a b j := by
  have hu := lyapunovWeight_pos ha hb
  have hfun : (fun j => lyapunovWeight a b j * lyapunovPoint a b (restWeight a b) j) =
      (∑ j, restWeight a b j / lyapunovWeight a b j)⁻¹ • restWeight a b := by
    ext j
    have huj := (hu j).ne'
    simp only [lyapunovPoint, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, rpsMatrix_mulVec_restWeight, smul_eq_mul,
    inv_mul_eq_div]

/-- **Rate of change of the rock–paper–scissors reweighted relative entropy.** For losses `aᵢ > 0`
and wins `bᵢ > 0`, let `x` solve the replicator equation of `A = rpsMatrix a b` for `t ≥ 0`, and let
`t ≥ 0` with every `xᵢ(t) > 0`. Then `s ↦ V(x(s))` (`lyapunovFunction a b`) has derivative
`-(det A / 2) (∑ⱼ xⱼ(t) / uⱼ) ∑ᵢ (T(x(t))ᵢ - T(n)ᵢ)²` at `t`, for the weights `u`, the map `T` and
the rest-point weights `n = restWeight a b` of `lyapunovFunction`.

Source: derived here. -/
theorem hasDerivAt_lyapunovFunction (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x) {t : ℝ}
    (ht : 0 ≤ t) (hpos : ∀ i, 0 < x t i) :
    HasDerivAt (fun s => lyapunovFunction a b (x s))
      (-((rpsMatrix a b).det / 2 * (∑ j, x t j / lyapunovWeight a b j) *
        ∑ i, (lyapunovPoint a b (x t) i - lyapunovPoint a b (restWeight a b) i) ^ 2)) t := by
  have hu := lyapunovWeight_pos ha hb
  set u := lyapunovWeight a b
  set w := lyapunovPoint a b (restWeight a b)
  set m := Replicator.meanFitness (fun y => rpsMatrix a b *ᵥ y) (x t)
  have hxd : ∀ i, HasDerivAt (fun s => x s i) (x t i * ((rpsMatrix a b *ᵥ x t) i - m)) t :=
    fun i => hx.hasDerivAt i t ht
  have hS : HasDerivAt (fun s => ∑ j, x s j / u j)
      (∑ j, x t j * ((rpsMatrix a b *ᵥ x t) j - m) / u j) t :=
    HasDerivAt.fun_sum fun j _ => (hxd j).div_const (u j)
  have hSpos : 0 < ∑ j, x t j / u j := sum_div_lyapunovWeight_pos ha hb hpos
  have hT : ∀ i, HasDerivAt (fun s => x s i / u i / ∑ j, x s j / u j)
      ((x t i * ((rpsMatrix a b *ᵥ x t) i - m) / u i * (∑ j, x t j / u j) -
          x t i / u i * ∑ j, x t j * ((rpsMatrix a b *ᵥ x t) j - m) / u j) /
        (∑ j, x t j / u j) ^ 2) t :=
    fun i => ((hxd i).div_const (u i)).div hS hSpos.ne'
  have hTne : ∀ i, x t i / u i / ∑ j, x t j / u j ≠ 0 := fun i =>
    (div_pos (div_pos (hpos i) (hu i)) hSpos).ne'
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hT i).log (hTne i)).const_sub (Real.log (w i))).const_mul (w i)
  refine hsum.congr_deriv ?_
  -- The rate of `S = ∑ⱼ xⱼ / uⱼ` is `∑ⱼ (xⱼ / uⱼ) (A x)ⱼ - m S`.
  have hSd : ∑ j, x t j * ((rpsMatrix a b *ᵥ x t) j - m) / u j =
      ∑ j, x t j / u j * (rpsMatrix a b *ᵥ x t) j - m * ∑ j, x t j / u j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hDi : ∀ i, (x t i * ((rpsMatrix a b *ᵥ x t) i - m) / u i * (∑ j, x t j / u j) -
          x t i / u i * ∑ j, x t j * ((rpsMatrix a b *ᵥ x t) j - m) / u j) /
        (∑ j, x t j / u j) ^ 2 / (x t i / u i / ∑ j, x t j / u j) =
      (rpsMatrix a b *ᵥ x t) i -
        (∑ j, x t j / u j * (rpsMatrix a b *ᵥ x t) j) / ∑ j, x t j / u j := by
    intro i
    have hxi := (hpos i).ne'
    have hui := (hu i).ne'
    rw [hSd]
    field_simp
    ring
  simp only [hDi]
  -- The rate identity at `y = x(t) / u`, for which `u ⊙ y = x(t)`.
  have hxy : (fun j => u j * (x t j / u j)) = x t := by
    ext j
    have huj := (hu j).ne'
    field_simp
  have hr := rate_identity a b w (fun j => x t j / u j)
    ((b 0 * b 1 * b 2 - a 0 * a 1 * a 2) / ∑ j, restWeight a b j / u j)
    (sum_lyapunovPoint_restWeight ha hb) (rpsMatrix_mulVec_lyapunovWeight_mul ha hb)
    hSpos.ne'
  rw [hxy] at hr
  simp only [mul_neg, Finset.sum_neg_distrib, det_rpsMatrix, neg_inj]
  exact hr

-- For all real `a`, `b` and `x`, the expression `-V'` of `hasDerivAt_lyapunovFunction` at the
-- state `x`; for `aᵢ, bᵢ > 0` it is the rate of decrease of `V` along a solution in the positive
-- orthant.
noncomputable def lyapunovRate (a b x : Fin 3 → ℝ) : ℝ :=
  (rpsMatrix a b).det / 2 * (∑ j, x j / lyapunovWeight a b j) *
    ∑ i, (lyapunovPoint a b x i - lyapunovPoint a b (restWeight a b) i) ^ 2

-- For `aᵢ, bᵢ > 0`, the rate is continuous on `S₃`.
lemma continuousOn_lyapunovRate (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ContinuousOn (lyapunovRate a b) {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} := by
  have hS : Continuous fun y : Fin 3 → ℝ => ∑ j, y j / lyapunovWeight a b j :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).div_const _
  have hT : ContinuousOn (lyapunovPoint a b) {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} :=
    continuousOn_lyapunovPoint.mono fun y hy =>
      (sum_div_lyapunovWeight_pos_of_mem ha hb hy.1 hy.2).ne'
  refine (continuousOn_const.mul hS.continuousOn).mul
    (continuousOn_finsetSum _ fun i _ => ?_)
  exact (((continuous_apply i).comp_continuousOn hT).sub continuousOn_const).pow 2

-- For `aᵢ, bᵢ > 0` and `x ∈ S₃` other than `n / ∑ⱼ nⱼ`, the factor of the rate that does not
-- involve `det A` is positive: `(∑ⱼ xⱼ / uⱼ) ∑ᵢ (T(x)ᵢ - T(n)ᵢ)² > 0`.
private lemma sum_div_lyapunovWeight_mul_sum_sq_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hne : x ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) :
    0 < (∑ j, x j / lyapunovWeight a b j) *
      ∑ i, (lyapunovPoint a b x i - lyapunovPoint a b (restWeight a b) i) ^ 2 := by
  have hS := sum_div_lyapunovWeight_pos_of_mem ha hb hx0 hx1
  obtain ⟨i, hi⟩ : ∃ i, lyapunovPoint a b x i ≠ lyapunovPoint a b (restWeight a b) i := by
    by_contra h
    push Not at h
    exact hne (eq_of_lyapunovPoint_eq ha hb hx1 hS.ne' (funext h))
  exact mul_pos hS (Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.2 hi)⟩)

-- For `aᵢ, bᵢ > 0` and `det A > 0`, the rate is positive at every point of `S₃` other than
-- `n / ∑ⱼ nⱼ`.
private lemma lyapunovRate_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : 0 < (rpsMatrix a b).det) {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hne : x ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) : 0 < lyapunovRate a b x := by
  rw [lyapunovRate, mul_assoc]
  exact mul_pos (half_pos hdet) (sum_div_lyapunovWeight_mul_sum_sq_pos ha hb hx0 hx1 hne)

-- For `aᵢ, bᵢ > 0` and `det A < 0`, the rate is negative at every point of `S₃` other than
-- `n / ∑ⱼ nⱼ`.
lemma lyapunovRate_neg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det < 0) {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hne : x ≠ fun i => restWeight a b i / ∑ j, restWeight a b j) : lyapunovRate a b x < 0 := by
  rw [lyapunovRate, mul_assoc]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdet two_pos)
    (sum_div_lyapunovWeight_mul_sum_sq_pos ha hb hx0 hx1 hne)

-- For `aᵢ, bᵢ > 0` and `det A ≥ 0`, the rate is nonnegative on `S₃`.
private lemma lyapunovRate_nonneg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : 0 ≤ (rpsMatrix a b).det) {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) : 0 ≤ lyapunovRate a b x :=
  mul_nonneg (mul_nonneg (div_nonneg hdet zero_le_two)
    (sum_div_lyapunovWeight_pos_of_mem ha hb hx0 hx1).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- For `aᵢ, bᵢ > 0`, along a solution in the positive orthant on `[0, ∞)`, at every time `s ≥ 0` and
-- for every `c`, `V(x(s)) + c s` has derivative `-lyapunovRate a b (x s) + c`.
private lemma hasDerivAt_lyapunovFunction_add (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s => lyapunovFunction a b (x s) + c * s) (-lyapunovRate a b (x s) + c) s := by
  have := (hasDerivAt_lyapunovFunction ha hb hx hs (hpos s hs)).fun_add
    ((hasDerivAt_id' s).const_mul c)
  convert this using 1
  simp only [lyapunovRate]
  ring

-- For `aᵢ, bᵢ > 0`, along a solution in the positive orthant on `[0, ∞)`, if the rate is at least
-- `c` at all times `s ≥ 0`, then `V(x(s)) + c s` is nonincreasing on `[0, ∞)`.
private lemma antitoneOn_lyapunovFunction_add (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i) (c : ℝ)
    (hc : ∀ s, 0 ≤ s → c ≤ lyapunovRate a b (x s)) :
    AntitoneOn (fun s => lyapunovFunction a b (x s) + c * s) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hasDerivAt_lyapunovFunction_add ha hb hx hpos c hs).continuousAt
      |>.continuousWithinAt)
    (fun s hs => (hasDerivAt_lyapunovFunction_add ha hb hx hpos c (interior_subset hs))
      |>.hasDerivWithinAt) fun s hs => ?_
  have := hc s (interior_subset hs)
  linarith

-- For `aᵢ, bᵢ > 0`, along a solution in the positive orthant on `[0, ∞)`, if the rate is at most
-- `c` at all times `s ≥ 0`, then `V(x(s)) + c s` is nondecreasing on `[0, ∞)`.
lemma monotoneOn_lyapunovFunction_add (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin 3 → ℝ} (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i) (c : ℝ)
    (hc : ∀ s, 0 ≤ s → lyapunovRate a b (x s) ≤ c) :
    MonotoneOn (fun s => lyapunovFunction a b (x s) + c * s) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s hs => (hasDerivAt_lyapunovFunction_add ha hb hx hpos c hs).continuousAt
      |>.continuousWithinAt)
    (fun s hs => (hasDerivAt_lyapunovFunction_add ha hb hx hpos c (interior_subset hs))
      |>.hasDerivWithinAt) fun s hs => ?_
  have := hc s (interior_subset hs)
  linarith

-- For `aᵢ, bᵢ > 0` and `det A ≤ 0`, along a solution in the positive orthant on `[0, ∞)`,
-- `V(x(s))` is nondecreasing on `[0, ∞)`.
lemma monotoneOn_lyapunovFunction (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det ≤ 0) {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x)
    (hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i) :
    MonotoneOn (fun s => lyapunovFunction a b (x s)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s hs => (hasDerivAt_lyapunovFunction ha hb hx hs (hpos s hs)).continuousAt
      |>.continuousWithinAt)
    (fun s hs => (hasDerivAt_lyapunovFunction ha hb hx (interior_subset hs)
      (hpos s (interior_subset hs))).hasDerivWithinAt) fun s hs => ?_
  have hS := sum_div_lyapunovWeight_pos ha hb (hpos s (interior_subset hs))
  have hQ : 0 ≤ ∑ i, (lyapunovPoint a b (x s) i - lyapunovPoint a b (restWeight a b) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hdet zero_le_two) hS.le) hQ
  linarith

-- An interior point of `S₃` has a ball around it in the positive orthant.
private lemma exists_ball_pos {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    ∃ r > 0, ∀ y : Fin 3 → ℝ, ‖y - z‖ < r → ∀ i, 0 < y i := by
  have hopen : IsOpen {y : Fin 3 → ℝ | ∀ i, 0 < y i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z hz
  exact ⟨r, hr, fun y hy => hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩

-- For `aᵢ, bᵢ > 0` and `det A > 0`, the interior rest point is Lyapunov stable on `S₃`.
private lemma lyapunovStable_of_det_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : 0 < (rpsMatrix a b).det) {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
      Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x →
      (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1 → ‖x 0 - z‖ < δ → ∀ t, 0 ≤ t → ‖x t - z‖ < ε := by
  intro ε hε
  have hzeq := eq_restWeight_div_of_isRestPoint ha hb hz hrest
  have hVz : lyapunovFunction a b z = 0 := by
    rw [hzeq]
    exact lyapunovFunction_restWeight_div ha hb
  obtain ⟨r, hr, hrz⟩ := exists_ball_pos hz.1
  set e := min ε (r / 2)
  have he : 0 < e := lt_min hε (half_pos hr)
  have hball : ∀ y : Fin 3 → ℝ, ‖y - z‖ ≤ e → ∀ i, 0 < y i := fun y hy =>
    hrz y (hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
  -- `V` has a positive lower bound `m` on the sphere `‖y - z‖ = e` of `S₃`.
  have hK : IsCompact ({y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩ {y | ‖y - z‖ = e}) :=
    (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).inter_right
      (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
  obtain ⟨m, hm, hmV⟩ := hK.exists_forall_le'
    ((continuousOn_lyapunovFunction ha hb).mono fun y hy => hball y hy.2.le) fun y hy =>
      lyapunovFunction_pos ha hb (hball y hy.2.le) hy.1.2 fun h => by
        have hye : ‖y - z‖ = e := hy.2
        rw [h, ← hzeq, sub_self, norm_zero] at hye
        exact he.ne hye
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1 (continuousAt_lyapunovFunction ha hb hz.1) m hm
  refine ⟨min δ e, lt_min hδ he, fun x hx hx0 hd t ht => ?_⟩
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i =>
    hx.pos_of_pos hf (hball _ (hd.le.trans (min_le_right _ _)) i) hs
  have hsimp : ∀ s, 0 ≤ s → (∀ i, 0 ≤ x s i) ∧ ∑ i, x s i = 1 := fun s hs =>
    hx.mem_simplex hf hx0.1 hx0.2 hs
  have hanti := antitoneOn_lyapunovFunction_add ha hb hx hpos 0 fun s hs =>
    lyapunovRate_nonneg ha hb hdet.le (hsimp s hs).1 (hsimp s hs).2
  simp only [zero_mul, add_zero] at hanti
  have hV0 : lyapunovFunction a b (x 0) < m := by
    have := hδV (x := x 0) (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
    rw [hVz, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (fun s => ‖x s - z‖) (Icc 0 t) := fun s hs =>
    ((continuousAt_pi.2 fun i => (hx.hasDerivAt i s hs.1).continuousAt).sub
      continuousAt_const).norm.continuousWithinAt
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht hcont
    ⟨(hd.trans_le (min_le_right _ _)).le, (min_le_left _ _).trans hge⟩
  have h1 := hmV (x s) ⟨hsimp s hs.1, hse⟩
  have h2 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1) hs.1
  linarith

/-- **Global attraction in the rock–paper–scissors game when `det A > 0`.** For losses `aᵢ > 0`
and wins `bᵢ > 0` with `det A > 0` (`A = rpsMatrix a b`), let `z` be the interior rest point of
the replicator equation of `A`. Then every solution `x` of that equation on `[0, ∞)` with `x(0)`
in the interior of `S₃` converges to `z`.

Source: Hofbauer and Sigmund (2003), Theorem 2, (c) ⇒ (b), after Zeeman (1980); the proof, by
the Lyapunov function `lyapunovFunction a b`, is derived here. -/
theorem tendsto_of_det_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : 0 < (rpsMatrix a b).det) {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x) (hx0 : InInterior (x 0)) :
    Tendsto x atTop (𝓝 z) := by
  have hzeq := eq_restWeight_div_of_isRestPoint ha hb hz hrest
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i => hx.pos_of_pos hf (hx0.1 i) hs
  have hsimp : ∀ s, 0 ≤ s → (∀ i, 0 ≤ x s i) ∧ ∑ i, x s i = 1 := fun s hs =>
    hx.mem_simplex hf (fun i => (hx0.1 i).le) hx0.2 hs
  -- The solution enters every ball around `z`: away from `z` the rate has a positive lower bound
  -- on the compact set `S₃`, while `V ≥ 0`.
  have henter : ∀ ρ > 0, ∃ T, 0 ≤ T ∧ ‖x T - z‖ < ρ := by
    intro ρ hρ
    by_contra hno
    push Not at hno
    have hK : IsCompact ({y : Fin 3 → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} ∩ {y | ρ ≤ ‖y - z‖}) :=
      (MathlibExt.Analysis.Convex.ConstrainedOptimization.isCompact_simplex 3).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le'
      ((continuousOn_lyapunovRate ha hb).mono inter_subset_left) fun y hy =>
        lyapunovRate_pos ha hb hdet hy.1.1 hy.1.2 fun h => by
          have hyρ : ρ ≤ ‖y - z‖ := hy.2
          rw [h, ← hzeq, sub_self, norm_zero] at hyρ
          exact hρ.not_ge hyρ
    have hanti := antitoneOn_lyapunovFunction_add ha hb hx hpos η fun s hs =>
      hηK (x s) ⟨hsimp s hs, hno s hs⟩
    have hV0 := lyapunovFunction_nonneg ha hb (hpos 0 le_rfl) (hsimp 0 le_rfl).2
    set T := lyapunovFunction a b (x 0) / η + 1 with hT_def
    have hT : 0 ≤ T := by positivity
    have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hT) hT
    have hVT := lyapunovFunction_nonneg ha hb (hpos T hT) (hsimp T hT).2
    have hηT : η * T = lyapunovFunction a b (x 0) + η := by
      rw [hT_def]
      field_simp
    simp only [mul_zero, add_zero] at h1
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := lyapunovStable_of_det_pos ha hb hdet hz hrest ε hε
  obtain ⟨T, hT, hxT⟩ := henter δ hδ
  refine ⟨T, fun s hs => ?_⟩
  -- Restart the solution at time `T`.
  have hy : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) fun t => x (t + T) :=
    ⟨fun i t ht => HasDerivAt.comp_add_const t T (hx.hasDerivAt i (t + T) (by linarith))⟩
  have := hstab (fun t => x (t + T)) hy (by simpa using hsimp T hT) (by simpa using hxT) (s - T)
    (by linarith)
  rw [dist_eq_norm]
  simpa using this

/-- **No convergence to the rock–paper–scissors rest point when `det A ≤ 0`.** For losses
`aᵢ > 0` and wins `bᵢ > 0` with `det A ≤ 0` (`A = rpsMatrix a b`), let `z` be the interior rest
point of the replicator equation of `A`. Then no solution `x` of that equation on `[0, ∞)` with
`x(0)` in the interior of `S₃` and `x(0) ≠ z` converges to `z`.

Source: derived here, by the function `lyapunovFunction a b`; it follows from Theorem 2
of Hofbauer and Sigmund (2003), after Zeeman (1980), by which for `det A = 0` the interior orbits
are closed orbits around `z` and for `det A < 0` they converge to the boundary of `S₃`. -/
theorem not_tendsto_of_det_nonpos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hdet : (rpsMatrix a b).det ≤ 0) {z : Fin 3 → ℝ} (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) {x : ℝ → Fin 3 → ℝ}
    (hx : Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x) (hx0 : InInterior (x 0))
    (hne : x 0 ≠ z) : ¬ Tendsto x atTop (𝓝 z) := by
  intro hlim
  have hzeq := eq_restWeight_div_of_isRestPoint ha hb hz hrest
  have hf := Replicator.continuous_mulVec_fitness (rpsMatrix a b)
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i => hx.pos_of_pos hf (hx0.1 i) hs
  have hmono := monotoneOn_lyapunovFunction ha hb hdet hx hpos
  have hV0 : 0 < lyapunovFunction a b (x 0) :=
    lyapunovFunction_pos ha hb hx0.1 hx0.2 (hzeq ▸ hne)
  have hlimV : Tendsto (fun s => lyapunovFunction a b (x s)) atTop
      (𝓝 (lyapunovFunction a b z)) :=
    (continuousAt_lyapunovFunction ha hb hz.1).tendsto.comp hlim
  rw [hzeq, lyapunovFunction_restWeight_div ha hb] at hlimV
  have : lyapunovFunction a b (x 0) ≤ 0 := ge_of_tendsto hlimV
    (eventually_atTop.2 ⟨0, fun s hs => hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs⟩)
  linarith

-- Every interior point `z` of `S₃` has interior points `x₀ ≠ z` arbitrarily close to it.
private lemma exists_near {z : Fin 3 → ℝ} (hz : InInterior z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : Fin 3 → ℝ, InInterior x₀ ∧ x₀ ≠ z ∧ ‖x₀ - z‖ < δ := by
  set s := min δ 1 / 2
  have hs0 : 0 < s := half_pos (lt_min hδ one_pos)
  have hs1 : s < 1 := (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_right _ _)
  have hsδ : s < δ := (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_left _ _)
  have hz1 : ∀ i, z i ≤ 1 := fun i => hz.2 ▸
    Finset.single_le_sum (fun j _ => (hz.1 j).le) (Finset.mem_univ i)
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have he : ∀ i, 0 ≤ e i ∧ e i ≤ 1 := fun i => by
    fin_cases i <;> simp [e]
  have hesum : ∑ i, e i = 1 := by simp [e, Fin.sum_univ_three]
  refine ⟨fun i => (1 - s) * z i + s * e i, ⟨fun i => ?_, ?_⟩, fun h => ?_, ?_⟩
  · have := hz.1 i
    have := (he i).1
    nlinarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz.2, hesum]
    ring
  · have h1 : (1 - s) * z 1 + s * e 1 = z 1 := congrFun h 1
    have he1 : e 1 = 0 := rfl
    have := hz.1 1
    rw [he1] at h1
    nlinarith
  · have hxz : (fun i => (1 - s) * z i + s * e i) - z = s • (e - z) := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hez : ‖e - z‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
      constructor <;> linarith [hz.1 i, hz1 i, (he i).1, (he i).2]
    rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖e - z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hez hs0.le
      _ < δ := by linarith

open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

/-- **Global stability.** `z` is a globally stable rest point (Hofbauer and Sigmund 2003, §2.2,
p. 482): `z` is a rest point of the replicator equation, it is Lyapunov stable on the simplex
(`EvolutionaryFolkTheoremWanted.IsLyapunovStable`, which includes that `z` lies in the simplex),
and every solution on `[0, ∞)` starting in the simplex (`IsMixed (x 0)`) with `xᵢ(0) > 0` for
every `i` with `zᵢ > 0` converges to `z`. For an interior `z` these are the solutions starting in
the interior of `S₃`. -/
def IsGloballyStable (A : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) : Prop :=
  Replicator.IsRestPoint (fun y => A *ᵥ y) z ∧
    WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsLyapunovStable A z ∧
    ∀ x : ℝ → Fin 3 → ℝ, Replicator.IsSolution (fun y => A *ᵥ y) x → IsMixed (x 0) →
      (∀ i, 0 < z i → 0 < x 0 i) → Tendsto x atTop (𝓝 z)

/-- **Zeeman's equivalences.** Let `aᵢ > 0`, `bᵢ > 0`, and let `z` be the interior rest point of
the rock–paper–scissors replicator equation with matrix `A`. Then the following are equivalent:
(a) `z` is asymptotically stable (`BoundaryESSStability.IsAsymptoticallyStable`); (b) `z` is
globally stable; (c) `det A > 0`; (d) `zᵀ A z > 0`.

Sources: Zeeman (1980); Hofbauer and Sigmund (2003), Theorem 2; the proof, by the function
`lyapunovFunction a b`, is derived here. -/
theorem zeeman_tfae (a b : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (z : Fin 3 → ℝ) (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix a b *ᵥ y) z) :
    (Domains.Biology.Ecology.BoundaryESSStability.IsAsymptoticallyStable (rpsMatrix a b) z ↔
        IsGloballyStable (rpsMatrix a b) z) ∧
      (IsGloballyStable (rpsMatrix a b) z ↔ 0 < (rpsMatrix a b).det) ∧
      (0 < (rpsMatrix a b).det ↔ 0 < z ⬝ᵥ (rpsMatrix a b *ᵥ z)) := by
  have hzs : z ∈ WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.simplex (Fin 3) :=
    ⟨fun i => (hz.1 i).le, hz.2⟩
  have hsol : ∀ x : ℝ → Fin 3 → ℝ,
      WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsReplicatorSolution (rpsMatrix a b) x ↔
        Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x := fun x =>
    WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.isReplicatorSolution_iff_isSolution_mulVec
  obtain ⟨r, hr, hrz⟩ := exists_ball_pos hz.1
  -- (c) ⇔ (d): `zᵀ A z = det A / ∑ⱼ nⱼ` with `∑ⱼ nⱼ > 0`.
  have hcd : 0 < (rpsMatrix a b).det ↔ 0 < z ⬝ᵥ (rpsMatrix a b *ᵥ z) := by
    rw [(payoff_of_isRestPoint ha hb hz hrest).2.2, det_rpsMatrix]
    exact (div_pos_iff_of_pos_right
      (Finset.sum_pos (fun j _ => restWeight_pos ha hb j) Finset.univ_nonempty)).symm
  -- For `det A > 0`: Lyapunov stability, global attraction and local attraction.
  have hlyap : 0 < (rpsMatrix a b).det →
      WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.IsLyapunovStable
        (rpsMatrix a b) z := by
    intro hdet
    refine ⟨hzs, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h⟩ := lyapunovStable_of_det_pos ha hb hdet hz hrest ε hε
    exact ⟨δ, hδ, fun x hx hx0 hd t ht => h x ((hsol x).1 hx) hx0 hd t ht⟩
  have hcb : 0 < (rpsMatrix a b).det → IsGloballyStable (rpsMatrix a b) z := fun hdet =>
    ⟨hrest, hlyap hdet, fun x hx hx0 hpos0 =>
      tendsto_of_det_pos ha hb hdet hz hrest hx ⟨fun i => hpos0 i (hz.1 i), hx0.2⟩⟩
  have hca : 0 < (rpsMatrix a b).det →
      Domains.Biology.Ecology.BoundaryESSStability.IsAsymptoticallyStable (rpsMatrix a b) z := by
    intro hdet
    refine ⟨hzs, fun x₀ hx₀ => ?_, (hlyap hdet).2, r, hr, fun x hx hx0 hd =>
      tendsto_of_det_pos ha hb hdet hz hrest ((hsol x).1 hx) ⟨hrz _ hd, hx0.2⟩⟩
    obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec (rpsMatrix a b) hx₀
    exact ⟨x, hx0, (hsol x).2 hx⟩
  -- For `det A ≤ 0`: arbitrarily close to `z` there are interior solutions not converging to `z`.
  have hbad : (rpsMatrix a b).det ≤ 0 → ∀ δ > 0, ∃ x : ℝ → Fin 3 → ℝ,
      Replicator.IsSolution (fun y => rpsMatrix a b *ᵥ y) x ∧ InInterior (x 0) ∧
        ‖x 0 - z‖ < δ ∧ ¬ Tendsto x atTop (𝓝 z) := by
    intro hdet δ hδ
    obtain ⟨x₀, hx₀, hne, hd⟩ := exists_near hz hδ
    obtain ⟨x, hx0, hx⟩ :=
      Replicator.exists_isSolution_mulVec (rpsMatrix a b) ⟨fun i => (hx₀.1 i).le, hx₀.2⟩
    rw [← hx0] at hx₀ hne hd
    exact ⟨x, hx, hx₀, hd, not_tendsto_of_det_nonpos ha hb hdet hz hrest hx hx₀ hne⟩
  have hbc : IsGloballyStable (rpsMatrix a b) z → 0 < (rpsMatrix a b).det := by
    intro h
    by_contra hdet
    push Not at hdet
    obtain ⟨x, hx, hx0, -, hno⟩ := hbad hdet 1 one_pos
    exact hno (h.2.2 x hx ⟨fun i => (hx0.1 i).le, hx0.2⟩ fun i _ => hx0.1 i)
  have hac : Domains.Biology.Ecology.BoundaryESSStability.IsAsymptoticallyStable (rpsMatrix a b) z →
      0 < (rpsMatrix a b).det := by
    intro h
    by_contra hdet
    push Not at hdet
    obtain ⟨δ, hδ, hatt⟩ := h.2.2.2
    obtain ⟨x, hx, hx0, hd, hno⟩ := hbad hdet δ hδ
    exact hno (hatt x ((hsol x).2 hx) ⟨fun i => (hx0.1 i).le, hx0.2⟩ hd)
  exact ⟨⟨fun h => hcb (hac h), fun h => hca (hbc h)⟩, ⟨hbc, hcb⟩, hcd⟩

end Domains.Biology.Ecology.RockPaperScissors
