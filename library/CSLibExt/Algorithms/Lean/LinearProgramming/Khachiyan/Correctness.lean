/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Run
public import MathlibExt.Analysis.Convex.LinearFeasibility.FeasibilityBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khachiyan's ellipsoid method: correctness of the decision procedure

The decision procedure `lpAlgo` accepts an instance $(A, b)$ of rational linear feasibility exactly
when every row of $A$ has the length $n$ of the first row, $b$ has one entry per row, and some
$x \in \mathbb{Q}^n$ satisfies $\sum_{j<n} A_{rj} x_j \le b_r$ for every row $r$ (`lpAlgo_iff`,
and `lpAlgo_eq_decide` as a boolean equation). Entries are magnitude–sign pairs, decoded to
integers.

Let $K$ be one more than the largest magnitude and $\beta$ the number of binary digits of $K$, so
that every entry has absolute value below $K \le 2^{\beta}$.

* If the system is feasible, it has a rational solution with
  $|x_j| \le \bigl((2n + m)(m K^2 + 1)\bigr)^{2n+m}$ (`exists_rat_le_bounded`). Padded by two zero
  coordinates, it is a real solution $z$ of the padded system with $|z| + 1 \le 2^{\sigma}$, where
  $\sigma$ is the exponent of the initial radius, so the method accepts
  (`ellipsoidDecide_complete`).
* If the method accepts, the padded system relaxed by $2^{-e}$, with $e$ the exponent of the
  relaxation, has a real solution (`ellipsoidDecide_sound`, `Satisfies.real`). Since
  $2^{-e} m \bigl(m((n + 1) K^2 + 1)\bigr)^m < 1$, the system itself has a real solution
  (`exists_le_of_exists_le_add`), hence a rational one (`exists_rat_le_bounded`).

Grötschel, Lovász and Schrijver bound the solutions of a rational system through quotients of
subdeterminants, and prove that linear programs are solvable in polynomial time, a theorem they
credit to L. G. Khachiyan (1979).

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§6.2, Lemma (6.2.4)(a) and its proof, p. 164)][grotschel1988geometric]
* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§6.4, Theorem (6.4.12), p. 180; §6.1, p. 158)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

open scoped Matrix
open MathlibExt.Analysis.Convex.LinearFeasibility

/-! ### Magnitudes -/

private theorem le_foldl_max (l : List (ℕ × Bool)) (a : ℕ) :
    a ≤ l.foldl (fun a x => max a x.1) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons y l ih => exact (le_max_left a y.1).trans (ih _)

private theorem mem_le_foldl_max {l : List (ℕ × Bool)} {x : ℕ × Bool} (hx : x ∈ l) (a : ℕ) :
    x.1 ≤ l.foldl (fun a x => max a x.1) a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a x.1).trans (le_foldl_max l _)
    · exact ih hx _

private theorem le_foldl_rows (L : List (List (ℕ × Bool))) (a : ℕ) :
    a ≤ L.foldl (fun acc row => row.foldl (fun a x => max a x.1) acc) a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons row L ih => exact (le_foldl_max row a).trans (ih _)

private theorem mem_le_foldl_rows {L : List (List (ℕ × Bool))} {row : List (ℕ × Bool)}
    (hrow : row ∈ L) {x : ℕ × Bool} (hx : x ∈ row) (a : ℕ) :
    x.1 ≤ L.foldl (fun acc row => row.foldl (fun a x => max a x.1) acc) a := by
  induction L generalizing a with
  | nil => simp at hrow
  | cons r L ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact (mem_le_foldl_max hx a).trans (le_foldl_rows L _)
    · exact ih hrow _

private theorem getD_mem_or {α : Type*} (l : List α) (k : ℕ) (x : α) :
    l.getD k x ∈ l ∨ l.getD k x = x := by
  rcases lt_or_ge k l.length with h | h
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · exact Or.inr (List.getD_eq_default _ _ h)

private theorem mag_row_le (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) (r j : ℕ) :
    ((i.1.getD r []).getD j (0, true)).1 ≤ maxMag i := by
  unfold maxMag
  rcases getD_mem_or (i.1.getD r []) j (0, true) with hx | hx
  · rcases getD_mem_or i.1 r [] with hrow | hrow
    · exact mem_le_foldl_rows hrow hx _
    · rw [hrow] at hx
      simp at hx
  · rw [hx]
    exact Nat.zero_le _

private theorem mag_rhs_le (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) (r : ℕ) :
    (i.2.getD r (0, true)).1 ≤ maxMag i := by
  unfold maxMag
  rcases getD_mem_or i.2 r (0, true) with hx | hx
  · exact (mem_le_foldl_max hx 0).trans (le_foldl_rows _ _)
  · rw [hx]
    exact Nat.zero_le _

private theorem abs_decodeInt (p : ℕ × Bool) : |decodeInt p| = p.1 := by
  unfold decodeInt
  split <;> simp

/-! ### The padded system -/

private theorem getD_map_decodeInt (bs : List (ℕ × Bool)) (r : ℕ) :
    (bs.map decodeInt).getD r 0 = decodeInt (bs.getD r (0, true)) :=
  List.getD_map bs (0, true) decodeInt

private theorem padded_getD {L : List (List (ℕ × Bool))} {n : ℕ}
    (hL : ∀ row ∈ L, row.length = n) {r : ℕ} (hr : r < L.length) (j : ℕ) :
    ((L.map fun row => row.map decodeInt ++ [0, 0]).getD r []).getD j 0 =
      if j < n then decodeInt ((L.getD r []).getD j (0, true)) else 0 := by
  have hlen : r < (L.map fun row => row.map decodeInt ++ [0, 0]).length := by simpa using hr
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getD_eq_getElem _ _ hr]
  have hn : L[r].length = n := hL _ (List.getElem_mem hr)
  split_ifs with hj
  · have hj' : j < L[r].length := hn ▸ hj
    rw [List.getD_append _ _ _ _ (by simpa using hj'),
      List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      List.getD_eq_getElem _ _ hj']
  · rw [List.getD_append_right _ _ _ _ (by simp [hn]; omega)]
    rcases getD_mem_or [(0 : ℤ), 0] (j - (L[r].map decodeInt).length) 0 with h | h
    · simpa using h
    · exact h

private theorem sum_padded {L : List (List (ℕ × Bool))} {n : ℕ}
    (hL : ∀ row ∈ L, row.length = n) {r : ℕ} (hr : r < L.length) (z : Fin (n + 2) → ℝ) :
    ∑ j : Fin (n + 2),
        ((((L.map fun row => row.map decodeInt ++ [0, 0]).getD r []).getD j 0 : ℤ) : ℝ) * z j =
      ∑ j : Fin n, (decodeInt ((L.getD r []).getD j (0, true)) : ℝ) * z (Fin.castAdd 2 j) := by
  have h1 : ∀ j : Fin n,
      ((((L.map fun row => row.map decodeInt ++ [0, 0]).getD r []).getD (Fin.castAdd 2 j : ℕ) 0 :
        ℤ) : ℝ) * z (Fin.castAdd 2 j) =
        (decodeInt ((L.getD r []).getD j (0, true)) : ℝ) * z (Fin.castAdd 2 j) := fun j => by
    rw [padded_getD hL hr]
    simp
  have h2 : ∀ k : Fin 2,
      ((((L.map fun row => row.map decodeInt ++ [0, 0]).getD r []).getD (Fin.natAdd n k : ℕ) 0 :
        ℤ) : ℝ) * z (Fin.natAdd n k) = 0 := fun k => by
    rw [padded_getD hL hr]
    simp
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

/-! ### Numerical bounds -/

private theorem mul_sq_add_one_le (m β K : ℕ) (hK : K ≤ 2 ^ β) :
    m * K ^ 2 + 1 ≤ 2 ^ (m + 2 * β) := by
  have h4 : K ^ 2 ≤ 4 ^ β := by
    calc K ^ 2 ≤ (2 ^ β) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 4 ^ β := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have h1 : 1 ≤ 4 ^ β := Nat.one_le_pow _ _ (by norm_num)
  calc m * K ^ 2 + 1 ≤ m * 4 ^ β + 4 ^ β := Nat.add_le_add (Nat.mul_le_mul_left _ h4) h1
    _ = (m + 1) * 4 ^ β := by ring
    _ ≤ 2 ^ m * 4 ^ β := Nat.mul_le_mul_right _ hm
    _ = 2 ^ (m + 2 * β) := by rw [pow_add, pow_mul]; norm_num

private theorem complete_bridge (n m β K : ℕ) (hK : K ≤ 2 ^ β) :
    (n + 2) * ((2 * n + m) * (m * K ^ 2 + 1)) ^ (2 * n + m) + 1 ≤
      2 ^ boundExp (n + 2) m β := by
  have hq : 2 * n + m ≤ 2 * (n + 2) + m := by omega
  have hbase : (2 * n + m) * (m * K ^ 2 + 1) ≤ 2 ^ ((2 * (n + 2) + m) + (m + 2 * β)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (hq.trans Nat.lt_two_pow_self.le) (mul_sq_add_one_le m β K hK)
  have hpow : ((2 * n + m) * (m * K ^ 2 + 1)) ^ (2 * n + m) ≤
      2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) := by
    calc _ ≤ (2 ^ ((2 * (n + 2) + m) + (m + 2 * β))) ^ (2 * n + m) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ ((2 * (n + 2) + m) + (m + 2 * β))) ^ (2 * (n + 2) + m) :=
          Nat.pow_le_pow_right Nat.one_le_two_pow hq
      _ = _ := by rw [← pow_mul, mul_comm]
  have hn3 : n + 3 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self
  have hY : 1 ≤ 2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) := Nat.one_le_two_pow
  calc (n + 2) * ((2 * n + m) * (m * K ^ 2 + 1)) ^ (2 * n + m) + 1
      ≤ (n + 2) * 2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) +
          2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hpow) hY
    _ = (n + 3) * 2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) := by ring
    _ ≤ 2 ^ (n + 2) * 2 ^ ((2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) :=
        Nat.mul_le_mul_right _ hn3
    _ = 2 ^ (n + 2 + (2 * (n + 2) + m) * ((2 * (n + 2) + m) + (m + 2 * β))) := by
        rw [← pow_add]
    _ ≤ 2 ^ boundExp (n + 2) m β :=
        Nat.pow_le_pow_right (by norm_num) (by unfold boundExp; nlinarith)

private theorem sound_bridge (n m β K : ℕ) (hK : K ≤ 2 ^ β) :
    m * (m * ((n + 1) * K ^ 2 + 1)) ^ m < 2 ^ slackExp (n + 2) m β := by
  have h1 : (n + 1) * K ^ 2 + 1 ≤ 2 ^ (n + 1 + 2 * β) := mul_sq_add_one_le (n + 1) β K hK
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hbase : m * ((n + 1) * K ^ 2 + 1) ≤ 2 ^ (m + (n + 1 + 2 * β)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hm h1
  have hpow : (m * ((n + 1) * K ^ 2 + 1)) ^ m ≤ 2 ^ (m * (m + (n + 1 + 2 * β))) := by
    calc _ ≤ (2 ^ (m + (n + 1 + 2 * β))) ^ m := Nat.pow_le_pow_left hbase _
      _ = _ := by rw [← pow_mul, mul_comm]
  calc m * (m * ((n + 1) * K ^ 2 + 1)) ^ m ≤ 2 ^ m * 2 ^ (m * (m + (n + 1 + 2 * β))) :=
        Nat.mul_le_mul hm hpow
    _ = 2 ^ (m + m * (m + (n + 1 + 2 * β))) := by rw [← pow_add]
    _ < 2 ^ slackExp (n + 2) m β :=
        Nat.pow_lt_pow_right (by norm_num) (by unfold slackExp; nlinarith)

/-! ### Correctness -/

private theorem wellFormed_iff (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    wellFormed i = true ↔
      (∀ row ∈ i.1, row.length = (i.1.getD 0 []).length) ∧ i.2.length = i.1.length := by
  simp [wellFormed, List.all_eq_true]

private theorem getD_ofFn {n : ℕ} (f : Fin n → ℚ) (j : Fin n) : (List.ofFn f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **Correctness of the decision procedure.** The decision procedure accepts an instance, given by
a sequence of rows of magnitude–sign pairs and a sequence of right-hand-side pairs, exactly when
three conditions hold: every row has the length $n$ of the first row ($n = 0$ when there are no
rows), the right-hand side has one entry per row, and some $x \in \mathbb{Q}^n$ satisfies
$\sum_{j<n} A_{rj} x_j \le b_r$ for every row $r$. Here $A_{rj}$ is the integer given by the $j$-th
entry of the $r$-th row and $b_r$ the integer given by the $r$-th entry of the right-hand side. -/
theorem lpAlgo_iff {i : List (List (ℕ × Bool)) × List (ℕ × Bool)} :
    lpAlgo i = true ↔ ((∀ row ∈ i.1, row.length = (i.1.getD 0 []).length) ∧
      i.2.length = i.1.length ∧
      ∃ x : List ℚ, x.length = (i.1.getD 0 []).length ∧
        ∀ r < i.1.length,
          (Finset.range (i.1.getD 0 []).length).sum (fun j =>
            (decodeInt ((i.1.getD r []).getD j (0, true)) : ℚ) * x.getD j 0) ≤
              (decodeInt (i.2.getD r (0, true)) : ℚ)) := by
  classical
  obtain ⟨L, bs⟩ := i
  unfold lpAlgo
  rw [Bool.and_eq_true, wellFormed_iff]
  dsimp only
  set n := (L.getD 0 []).length with hn
  set m := L.length with hm
  set K := maxMag (L, bs) + 1 with hK
  have hKβ : K < 2 ^ K.size := Nat.lt_size_self K
  have hK1 : 1 ≤ K := by omega
  -- the instance as an integer matrix
  let a : Matrix (Fin m) (Fin n) ℤ := fun r j => decodeInt ((L.getD r []).getD j (0, true))
  let c : Fin m → ℤ := fun r => decodeInt (bs.getD r (0, true))
  have ha : ∀ r j, |a r j| ≤ (K : ℤ) := fun r j => by
    have := mag_row_le (L, bs) r j
    dsimp only at this
    simp only [a, abs_decodeInt]
    omega
  have hc : ∀ r, |c r| ≤ (K : ℤ) := fun r => by
    have := mag_rhs_le (L, bs) r
    dsimp only at this
    simp only [c, abs_decodeInt]
    omega
  -- the frozen existential in matrix form
  have hex : (∃ x : List ℚ, x.length = n ∧ ∀ r < m,
      (Finset.range n).sum (fun j =>
        (decodeInt ((L.getD r []).getD j (0, true)) : ℚ) * x.getD j 0) ≤
          (decodeInt (bs.getD r (0, true)) : ℚ)) ↔
      ∃ x : Fin n → ℚ, ∀ r, ∑ j, (a r j : ℚ) * x j ≤ c r := by
    constructor
    · rintro ⟨x, -, hx⟩
      refine ⟨fun j => x.getD j 0, fun r => ?_⟩
      have := hx r r.isLt
      rw [← Fin.sum_univ_eq_sum_range] at this
      exact this
    · rintro ⟨x, hx⟩
      refine ⟨List.ofFn x, List.length_ofFn, fun r hr => ?_⟩
      rw [← Fin.sum_univ_eq_sum_range]
      have := hx ⟨r, hr⟩
      simpa only [getD_ofFn] using this
  rw [hex]
  constructor
  · -- soundness
    rintro ⟨⟨hrow, hlen⟩, hrun⟩
    refine ⟨hrow, hlen, ?_⟩
    obtain ⟨u, hu⟩ := ellipsoidDecide_sound hrun
    have hreal := hu.real (slackExp_le_precision _ _ _)
    set e := slackExp (n + 2) m K.size with he
    set ε : ℝ := ((2 : ℝ) ^ e)⁻¹ with hε
    let x : Fin n → ℝ := fun j => toVec (n + 2) (precision (n + 2) m K.size) u (Fin.castAdd 2 j)
    have hrelax : ∀ r, ∑ j, (a r j : ℝ) * x j ≤ c r + ε := by
      intro r
      have h := hreal r (by simp [m])
      rw [sum_padded hrow r.isLt, getD_map_decodeInt] at h
      exact h
    have hεb : ε * m * (((m * ((n + 1) * K ^ 2 + 1)) ^ m : ℕ) : ℝ) < 1 := by
      have hnat := sound_bridge n m K.size K hKβ.le
      have hreal : ((m * (m * ((n + 1) * K ^ 2 + 1)) ^ m : ℕ) : ℝ) < ((2 ^ e : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      rw [hε, mul_assoc, inv_mul_lt_iff₀ (by positivity), mul_one]
      exact_mod_cast hreal
    obtain ⟨x3, hx3⟩ := exists_le_of_exists_le_add a c K hK1 ha hc ε (by positivity) hεb
      ⟨x, hrelax⟩
    obtain ⟨x4, hx4, -⟩ := exists_rat_le_bounded a c K hK1 ha hc ⟨x3, hx3⟩
    exact ⟨x4, hx4⟩
  · -- completeness
    rintro ⟨hrow, hlen, x, hx⟩
    refine ⟨⟨hrow, hlen⟩, ?_⟩
    have hxr : ∃ x : Fin n → ℝ, ∀ r, ∑ j, (a r j : ℝ) * x j ≤ c r :=
      ⟨fun j => (x j : ℝ), fun r => by
        have := hx r
        beta_reduce
        exact_mod_cast this⟩
    obtain ⟨x2, hx2, hbound⟩ := exists_rat_le_bounded a c K hK1 ha hc hxr
    set D : ℕ := ((2 * n + m) * (m * K ^ 2 + 1)) ^ (2 * n + m) with hD
    let z : Fin (n + 2) → ℝ := fun j => if h : (j : ℕ) < n then (x2 ⟨j, h⟩ : ℝ) else 0
    have hz : ∀ j, |z j| ≤ D := by
      intro j
      simp only [z]
      split_ifs
      · exact_mod_cast hbound _
      · simp
    refine ellipsoidDecide_complete (by omega) (by simp [m]) ?_ z ?_ ?_
    · intro r hr j hj
      rw [padded_getD hrow hr]
      have hK2 : ((K : ℕ) : ℤ) < (2 : ℤ) ^ K.size := by exact_mod_cast hKβ
      split_ifs
      · have := mag_row_le (L, bs) r j
        dsimp only at this
        rw [abs_decodeInt]
        omega
      · simp only [abs_zero]
        positivity
    · intro r hr
      rw [sum_padded hrow hr, getD_map_decodeInt]
      have h : (∑ j, (a ⟨r, hr⟩ j : ℝ) * (x2 j : ℝ)) ≤ (c ⟨r, hr⟩ : ℝ) := by
        exact_mod_cast hx2 ⟨r, hr⟩
      have hzc : ∀ j : Fin n, z (Fin.castAdd 2 j) = (x2 j : ℝ) := fun j => by simp [z]
      simp only [hzc]
      exact h
    · have hdot : z ⬝ᵥ z ≤ ((n + 2 : ℕ) * (D : ℝ)) * ((n + 2 : ℕ) * (D : ℝ)) := by
        have hD0 : (0 : ℝ) ≤ D := by positivity
        calc z ⬝ᵥ z = ∑ j, z j * z j := rfl
          _ ≤ ∑ _j : Fin (n + 2), (D : ℝ) * D := Finset.sum_le_sum fun j _ => by
              rw [← abs_mul_abs_self]
              exact mul_le_mul (hz j) (hz j) (abs_nonneg _) hD0
          _ = (n + 2 : ℕ) * ((D : ℝ) * D) := by simp
          _ ≤ ((n + 2 : ℕ) * (D : ℝ)) * ((n + 2 : ℕ) * (D : ℝ)) := by
              have h1 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
              nlinarith [mul_nonneg hD0 hD0]
      have hsqrt : √(z ⬝ᵥ z) ≤ (n + 2 : ℕ) * (D : ℝ) := by
        calc √(z ⬝ᵥ z) ≤ √(((n + 2 : ℕ) * (D : ℝ)) * ((n + 2 : ℕ) * (D : ℝ))) :=
              Real.sqrt_le_sqrt hdot
          _ = (n + 2 : ℕ) * (D : ℝ) := Real.sqrt_mul_self (by positivity)
      have hnat := complete_bridge n m K.size K hKβ.le
      have hnat' : (((n + 2) * D + 1 : ℕ) : ℝ) ≤ ((2 ^ boundExp (n + 2) m K.size : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hsqrt hnat'
      linarith

open Classical in
/-- **Correctness of the decision procedure, as a boolean equation.** For every instance, the
decision procedure returns the truth value of the three conditions of the correctness theorem: every
row has the length $n$ of the first row, the right-hand side has one entry per row, and some
$x \in \mathbb{Q}^n$ satisfies $\sum_{j<n} A_{rj} x_j \le b_r$ for every row $r$. -/
theorem lpAlgo_eq_decide (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    lpAlgo i = decide (
      (∀ row ∈ i.1, row.length = (i.1.getD 0 []).length) ∧
      i.2.length = i.1.length ∧
      ∃ x : List ℚ, x.length = (i.1.getD 0 []).length ∧
        ∀ r < i.1.length,
          (Finset.range (i.1.getD 0 []).length).sum (fun j =>
            (decodeInt ((i.1.getD r []).getD j (0, true)) : ℚ) * x.getD j 0) ≤
              (decodeInt (i.2.getD r (0, true)) : ℚ)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact lpAlgo_iff

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
