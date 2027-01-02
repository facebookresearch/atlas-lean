/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Algorithm
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Khachiyan's ellipsoid method: number of steps and sizes of the numbers

Bounds for the polynomial-time analysis of the decision procedure `lpAlgo`. The ellipsoid method
runs $N$ steps (`iterCount`). Every state it visits consists of a centre with $d$ integer entries
and a $d \times d$ matrix of integers, all of absolute value at most $2^{\tau + p}$, where $\tau$
and $p$ are the exponents of the box and the precision (`ellipsoidDecide_state_bound`). Such an
integer has at most $\tau + p + 1$ binary digits (`size_natAbs_le_of_abs_le_pow2`). With
$L = d + m + \beta$ for $d$ unknowns, $m$ rows and size parameter $\beta$, the number of steps is
at most $232 (L + 1)^4$ and $\tau + p + 1 \le 3000 (L + 1)^4$ (`iterCount_le`,
`boxExp_add_precision_le`).

The finite-precision method of Grötschel, Lovász and Schrijver keeps its numbers of polynomial
encoding length through bounds on the norms of its centres and matrices; here the box test of
each step gives the bound directly.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, Lemma (3.2.8) and the remark after Lemma (3.2.10), p. 88)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

/-! ### Shape and box of the states -/

/-- **Shape and box of a state.** A state of the method, made of a flag, a stored centre and a
stored matrix, is in the box of bound $B$ when its centre has exactly $d$ entries, its matrix has
exactly $d$ rows of exactly $d$ entries each, and every one of these integers has absolute value at
most $B$. -/
def StateInBox (d : ℕ) (B : ℤ) (s : Bool × List ℤ × List (List ℤ)) : Prop :=
  s.2.1.length = d ∧ s.2.2.length = d ∧ (∀ row ∈ s.2.2, row.length = d) ∧
    (∀ x ∈ s.2.1, |x| ≤ B) ∧ ∀ row ∈ s.2.2, ∀ x ∈ row, |x| ≤ B

private theorem inBox_iff (B x : ℤ) : inBox B x = true ↔ |x| ≤ B := by
  simp [inBox, abs_le, and_comm]

private theorem stateOK_spec {d : ℕ} {B : ℤ} {u : List ℤ} {Q : List (List ℤ)}
    (h : stateOK d B u Q = true) :
    (∀ i < d, |u.getD i 0| ≤ B) ∧ ∀ i < d, ∀ j < d, |(Q.getD i []).getD j 0| ≤ B := by
  simp only [stateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨fun i hi => (inBox_iff _ _).mp (h.1 i hi),
    fun i hi j hj => (inBox_iff _ _).mp (h.2 i hi j hj)⟩

private theorem mem_map_range_getD {d : ℕ} {f : ℕ → ℤ} {x : ℤ}
    (hx : x ∈ (List.range d).map f) : ∃ i < d, ((List.range d).map f).getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩

private theorem cutStep_inBox {d p : ℕ} {B : ℤ} {u c : List ℤ} {Q : List (List ℤ)}
    (h : stateOK d B (cutStep d p u Q c).1 (cutStep d p u Q c).2 = true) :
    StateInBox d B (false, (cutStep d p u Q c).1, (cutStep d p u Q c).2) := by
  obtain ⟨hu, hQ⟩ := stateOK_spec h
  refine ⟨by simp [cutStep, nextCenterD], by simp [cutStep, nextMatrixD], ?_, ?_, ?_⟩
  · intro row hrow
    simp only [cutStep, nextMatrixD, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map_range_getD hx
    exact hu i hi
  · intro row hrow x hx
    simp only [cutStep, nextMatrixD, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    obtain ⟨j, hj, rfl⟩ := mem_map_range_getD hx
    have := hQ i hi j hj
    simpa [cutStep, nextMatrixD, List.getD_eq_getElem?_getD, hi] using this

-- A step keeps the shape and the box of a state.
private theorem step_inBox {d p e : ℕ} {B : ℤ} {A : List (List ℤ)} {b : List ℤ}
    {s : Bool × List ℤ × List (List ℤ)} (hs : StateInBox d B s) :
    StateInBox d B (step d p e B A b s) := by
  unfold step
  split_ifs with h1 h2 h3
  · exact hs
  · exact cutStep_inBox h3
  · exact hs
  · exact hs

-- The initial state is in the box of bound `B` when `2 ^ k ≤ B`.
private theorem initState_inBox {d k : ℕ} {B : ℤ} (hB : pow2 k ≤ B) :
    StateInBox d B (initState d k) := by
  have h0 : (0 : ℤ) ≤ pow2 k := by unfold pow2; positivity
  refine ⟨by simp [initState], by simp [initState], ?_, ?_, ?_⟩
  · intro row hrow
    simp only [initState, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp
  · intro x hx
    simp only [initState, List.mem_replicate] at hx
    rw [hx.2]; simp; linarith
  · intro row hrow x hx
    simp only [initState, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, _, rfl⟩ := hx
    split_ifs
    · rw [abs_of_nonneg h0]; exact hB
    · simp; linarith

-- Every state reached from a state in the box is in the box.
private theorem iterate_step_inBox {d p e k : ℕ} {B : ℤ} {A : List (List ℤ)} {b : List ℤ}
    {s : Bool × List ℤ × List (List ℤ)} (hs : StateInBox d B s) :
    StateInBox d B ((step d p e B A b)^[k] s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (step_inBox hs)

private theorem two_mul_boundExp_le_boxExp (d m β : ℕ) : 2 * boundExp d m β ≤ boxExp d m β := by
  unfold boxExp; omega

private theorem pow2_le_pow2 {k l : ℕ} (h : k ≤ l) : pow2 k ≤ pow2 l := by
  unfold pow2
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

/-- **Every state of the method is in the box.** For every system, all $d$, $m$, $\beta$ and every
number $k$ of steps, the state reached by the ellipsoid method on the system after $k$ steps from
its initial state has a centre with $d$ entries and a $d \times d$ matrix, all of absolute value at
most $2^{\tau + p}$, where $\tau$ and $p$ are the exponents of the box and the precision at
$(d, m, \beta)$. -/
theorem ellipsoidDecide_state_bound (A : List (List ℤ)) (b : List ℤ) (d m β k : ℕ) :
    StateInBox d (pow2 (boxExp d m β + precision d m β))
      ((step d (precision d m β) (slackExp d m β) (pow2 (boxExp d m β + precision d m β)) A b)^[k]
        (initState d (2 * boundExp d m β + precision d m β))) :=
  iterate_step_inBox (initState_inBox (pow2_le_pow2 (by
    have := two_mul_boundExp_le_boxExp d m β; omega)))

/-- **Binary digits of a bounded integer.** If an integer $x$ satisfies $|x| \le 2^k$, then $|x|$
has at most $k + 1$ binary digits. -/
theorem size_natAbs_le_of_abs_le_pow2 {x : ℤ} {k : ℕ} (h : |x| ≤ pow2 k) :
    Nat.size x.natAbs ≤ k + 1 := by
  rw [Nat.size_le]
  have h1 : (x.natAbs : ℤ) ≤ pow2 k := by rw [Int.natCast_natAbs]; exact h
  have h2 : x.natAbs ≤ 2 ^ k := by unfold pow2 at h1; exact_mod_cast h1
  calc x.natAbs ≤ 2 ^ k := h2
    _ < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-! ### Polynomial bounds on the parameters -/

-- Monotonicity of the exponent of the initial radius in each argument.
private theorem boundExp_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    boundExp d m β ≤ boundExp d' m' β' := by
  unfold boundExp; gcongr

-- Monotonicity of the exponent of the relaxation in each argument.
private theorem slackExp_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    slackExp d m β ≤ slackExp d' m' β' := by
  unfold slackExp; gcongr

-- Monotonicity of the exponent of the inner radius in each argument.
private theorem radiusExp_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    radiusExp d m β ≤ radiusExp d' m' β' := by
  unfold radiusExp; have := slackExp_mono hd hm hβ; omega

-- Monotonicity of the number of steps in each argument.
private theorem iterCount_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    iterCount d m β ≤ iterCount d' m' β' := by
  unfold iterCount
  have := boundExp_mono hd hm hβ
  have := radiusExp_mono hd hm hβ
  gcongr

-- Monotonicity of the exponent of the box in each argument.
private theorem boxExp_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    boxExp d m β ≤ boxExp d' m' β' := by
  unfold boxExp
  have := boundExp_mono hd hm hβ
  have := iterCount_mono hd hm hβ
  omega

-- Monotonicity of the precision in each argument.
private theorem precision_mono {d m β d' m' β' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hβ : β ≤ β') :
    precision d m β ≤ precision d' m' β' := by
  unfold precision
  have := boxExp_mono hd hm hβ
  have := radiusExp_mono hd hm hβ
  have := iterCount_mono hd hm hβ
  omega

private theorem boundExp_diag (L : ℕ) : boundExp L L L ≤ 23 * (L + 1) ^ 2 := by
  unfold boundExp; nlinarith

private theorem radiusExp_diag (L : ℕ) : radiusExp L L L ≤ 5 * (L + 1) ^ 2 := by
  unfold radiusExp slackExp; nlinarith

private theorem iterCount_diag (L : ℕ) : iterCount L L L ≤ 232 * (L + 1) ^ 4 := by
  have h1 := boundExp_diag L
  have h2 := radiusExp_diag L
  unfold iterCount
  have h3 : 8 * L * L ≤ 8 * (L + 1) ^ 2 := by nlinarith
  calc 8 * L * L * (boundExp L L L + radiusExp L L L + 1)
      ≤ 8 * (L + 1) ^ 2 * (29 * (L + 1) ^ 2) := by
        gcongr; nlinarith
    _ = 232 * (L + 1) ^ 4 := by ring

private theorem boxExp_diag (L : ℕ) : boxExp L L L ≤ 520 * (L + 1) ^ 4 := by
  have h1 := boundExp_diag L
  have h2 := iterCount_diag L
  have h4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : L + 1 ≤ (L + 1) ^ 4 := by
    calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold boxExp
  linarith

private theorem precision_diag (L : ℕ) : precision L L L ≤ 2400 * (L + 1) ^ 4 := by
  have h1 := boxExp_diag L
  have h2 := radiusExp_diag L
  have h3 := iterCount_diag L
  have h4 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : L + 1 ≤ (L + 1) ^ 4 := by
    calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold precision
  linarith

/-- **Number of steps.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the ellipsoid method
takes at most $232 (d + m + \beta + 1)^4$ steps. -/
theorem iterCount_le (d m β : ℕ) : iterCount d m β ≤ 232 * (d + m + β + 1) ^ 4 :=
  (iterCount_mono (by omega) (by omega) (by omega)).trans (iterCount_diag (d + m + β))

/-- **Precision.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the precision is at most
$2400 (d + m + \beta + 1)^4$. -/
theorem precision_le (d m β : ℕ) : precision d m β ≤ 2400 * (d + m + β + 1) ^ 4 :=
  (precision_mono (by omega) (by omega) (by omega)).trans (precision_diag (d + m + β))

-- The exponent of the box is at most `520 (d + m + β + 1) ^ 4`.
private theorem boxExp_le (d m β : ℕ) : boxExp d m β ≤ 520 * (d + m + β + 1) ^ 4 :=
  (boxExp_mono (by omega) (by omega) (by omega)).trans (boxExp_diag (d + m + β))

/-- **Binary digits of the stored numbers.** For $d$ unknowns, $m$ rows and size parameter $\beta$,
the exponents $\tau$ of the box and $p$ of the precision satisfy
$\tau + p + 1 \le 3000 (d + m + \beta + 1)^4$. -/
theorem boxExp_add_precision_le (d m β : ℕ) :
    boxExp d m β + precision d m β + 1 ≤ 3000 * (d + m + β + 1) ^ 4 := by
  have h1 := boxExp_le d m β
  have h2 := precision_le d m β
  have : 1 ≤ (d + m + β + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
