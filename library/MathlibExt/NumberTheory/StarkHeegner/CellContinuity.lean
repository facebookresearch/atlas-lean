/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.CellOscillation
public import MathlibExt.NumberTheory.StarkHeegner.TwistCharacters
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Cancellation and uniform convergence of complete residue cells

The form is positive on the upper half-lattice. Grouping by both coordinates of a full character
period gains a power of decay which is not available from the individual summands at one.
-/

namespace MetaMathlibExt.StarkHeegner

/-- **Twisted form summand on the upper half-lattice.** With $Q=x^2+xy+cy^2$, this is
$(Q/k)Q^{-t}$ for integral $x,y$, with real powers and the Jacobi symbol.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, (17.11))][openmaths2026classnumbersi]. -/
@[expose] public noncomputable def upperTerm (c k : ℕ) (t : ℝ) (x y : ℤ) : ℝ :=
  let Q := x ^ 2 + x * y + c * y ^ 2
  (jacobiSym Q k : ℝ) * (Q : ℝ) ^ (-t)

/-- **Complete period cell.** For $i\in\mathbb Z$ and $j\ge0$, sum the twisted form summand
on $ki\le x<k(i+1)$, $kj<y\le k(j+1)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§5, (17.23))][openmaths2026classnumbersi]. -/
@[expose] public noncomputable def epsteinCell (c k : ℕ) (z : ℤ × ℕ) (t : ℝ) : ℝ :=
  ∑ b : Fin k, ∑ a : Fin k, upperTerm c k t (z.1 * k + a.val) (z.2 * k + 1 + b.val)

private def weight (c k : ℕ) (x y : ℤ) := jacobiSym (x ^ 2 + x * y + c * y ^ 2) k

private lemma weight_period (c k : ℕ) (i j a b : ℤ) :
    weight c k (i * k + a) (j * k + 1 + b) = weight c k a (1 + b) := by
  apply jacobiSym.mod_left'
  have hx : i * k + a ≡ a [ZMOD k] := by simp [Int.ModEq]
  have hy : j * k + 1 + b ≡ 1 + b [ZMOD k] := by rw [add_assoc]; simp [Int.ModEq]
  exact ((hx.pow 2).add (hx.mul hy)).add ((hy.pow 2).mul_left _)

private lemma weight_sum_zero {c k m : ℕ} (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) (i : ℤ) (j : ℕ) :
    ∑ b : Fin k, ∑ a : Fin k, (weight c k (i * k + a.val) (j * k + 1 + b.val) : ℝ) = 0 := by
  subst k
  simp_rw [weight_period]
  have hrow (b : Fin (3 * m)) : (∑ a : Fin (3 * m), (weight c (3 * m) a (1 + b.val) : ℝ)) =
      (rowCharacterSum c (3 * m) (b.val + 1) : ℝ) := by
    delta rowCharacterSum
    push_cast
    simp [weight, add_comm]
  simp_rw [hrow, row_character_sum_two_primes hm h3 hm']
  have hzero : (∑ b : Fin (3 * m), (1 - (if 3 ∣ b.val + 1 then 3 else 0) -
      (if m ∣ b.val + 1 then (m : ℤ) else 0) + (if 3 * m ∣ b.val + 1 then (3 * m : ℤ) else 0))) =
      0 := by rcases hm with rfl | rfl <;> decide +kernel
  exact_mod_cast hzero

private abbrev radius (z : ℤ × ℕ) : ℝ := max |(z.1 : ℝ)| (z.2 + 1)

private lemma summable_radius : Summable fun z : ℤ × ℕ ↦ ((radius z) ^ 3)⁻¹ := by
  let f := fun z : ℤ × ℕ ↦ ![z.1, (z.2 : ℤ) + 1]
  have hi : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact Prod.ext (by simpa [f] using h0) (by simpa [f] using h1)
  have h := (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).comp_injective hi
  apply h.congr
  intro z
  rw [Function.comp_apply, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat,
    EisensteinSeries.norm_eq_max_natAbs]
  simp [f, radius, Nat.cast_max, abs_of_nonneg (by positivity : 0 ≤ (z.2 : ℝ) + 1)]

/-- **Uniform control of the Epstein cell sum at one.** Put $k=3m$ with $m=7$ or $11$. If
$3,m$ do not divide $4c-1$ and $c\ge1$, the complete cell sums are absolutely summable for
every $t\in[1,2]$, and their sum is continuous on that interval.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.19)–(17.29))][openmaths2026classnumbersi]. -/
public theorem cell_sum_continuous {c k m : ℕ} (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (hc : 0 < c) (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) :
    (∀ t ∈ Set.Icc (1 : ℝ) 2, Summable fun z ↦ epsteinCell c k z t) ∧
      ContinuousOn (fun t ↦ ∑' z, epsteinCell c k z t) (Set.Icc 1 2) := by
  have hk : 0 < k := by omega
  let U (z : ℤ × ℕ) := (k : ℝ) ^ 2 * (32 * (c + 2) * (k : ℝ) ^ 2) * ((radius z) ^ 3)⁻¹
  have hsum : Summable U := summable_radius.mul_left _
  have hbnd (z : ℤ × ℕ) (t : ℝ) (ht : t ∈ Set.Icc 1 2) : ‖epsteinCell c k z t‖ ≤ U z := by
    let x := fun a : Fin k ↦ z.1 * k + (a.val : ℤ)
    let y := fun b : Fin k ↦ (z.2 : ℤ) * k + 1 + (b.val : ℤ)
    let h := fun x y : ℤ ↦ ((x ^ 2 + x * y + c * y ^ 2 : ℤ) : ℝ) ^ (-t)
    let H := h (z.1 * k) ((z.2 : ℤ) * k + 1)
    let w := fun a b ↦ (weight c k (x a) (y b) : ℝ)
    let M := 32 * (c + 2) * (k : ℝ) ^ 2 / (radius z) ^ 3
    have hw : ∑ b, ∑ a, w a b = 0 := weight_sum_zero hm he h3 hm' _ _
    have hzero : (∑ b, ∑ a, w a b * H) = 0 := by simp_rw [← Finset.sum_mul]; rw [hw, zero_mul]
    have herr (a b : Fin k) : |w a b * (h (x a) (y b) - H)| ≤ M := by
      have hnorm : |w a b| ≤ 1 := by
        dsimp only [w, weight]
        rcases jacobiSym.trichotomy ((x a)^2 + x a * y b + c * (y b)^2) k with e | e | e <;>
          rw [e] <;> norm_num
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hnorm).trans (cell_oscillation hk hc _ _ a b ht)
    change |∑ b, ∑ a, w a b * h (x a) (y b)| ≤ _
    rw [← sub_zero (∑ b, ∑ a, _), ← hzero, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ b, |∑ a, w a b * (h (x a) (y b) - H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin k, ∑ _a : Fin k, M := Finset.sum_le_sum fun b _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ herr a b)
      _ = _ := by simp [M, U, div_eq_mul_inv]; ring
  refine ⟨fun t ht ↦ hsum.of_norm_bounded (fun z ↦ hbnd z t ht), ?_⟩
  apply continuousOn_tsum _ hsum hbnd
  intro z
  delta epsteinCell
  apply continuousOn_finsetSum
  intro b hb
  apply continuousOn_finsetSum
  intro a ha
  let X := z.1 * k + (a.val : ℤ)
  let Y := (z.2 : ℤ) * k + 1 + (b.val : ℤ)
  let A := X ^ 2 + X * Y + c * Y ^ 2
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hA : 0 < A := by
    dsimp [A]
    nlinarith [sq_nonneg (2 * X + Y), mul_pos (by omega : 0 < 4 * (c : ℤ) - 1)
      (sq_pos_of_pos hY)]
  change ContinuousOn (fun t : ℝ ↦ (jacobiSym A k : ℝ) * (A : ℝ) ^ (-t)) _
  have hpos : 0 < (A : ℝ) := by exact_mod_cast hA
  fun_prop (disch := positivity)

end MetaMathlibExt.StarkHeegner
