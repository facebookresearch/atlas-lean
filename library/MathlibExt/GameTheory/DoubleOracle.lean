/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CumulativeBestResponse
public import MathlibExt.GameTheory.ZeroSumLP

/-!
# Double oracle for zero-sum matrix games

A zero-sum game may have too many strategies to be solved at once. The double oracle method solves
the game restricted to a few rows and columns, adds a best response of each player, in the full
game, to the equilibrium of the restricted game, and starts again. This module shows when the
method stops, what it returns and how long it can take.

* **Bounds.** For any pair of mixed strategies, in particular for the restricted equilibrium at
  every step, the guarantees of the two strategies, the least payoff of the row strategy against a
  column and the largest payoff of a row against the column strategy, bracket the value of the
  full game; their difference bounds what each player can gain by deviating.
* **Stopping.** When both best responses are already in the restricted sets, the restricted
  equilibrium is an equilibrium of the full game. Each step that does not stop adds a strategy, so
  the method stops after at most $m + n - |X_0| - |Y_0|$ steps.
* **All strategies may be visited.** In the ladder game, where each strategy beats every lower one
  and wins most against the one just below it, the method started from the first strategy adds the
  strategies one by one, although the last strategy, played by both players, is an equilibrium.

## Main statements

* `double_oracle_bounds`: for any pair of mixed strategies, the payoff and the value lie between
  the two guarantees, and their difference bounds the gain of a deviation.
* `double_oracle`: existence of restricted equilibria, the stopping test and the number of steps.
* `double_oracle_ladder`: in the ladder game the method can be run and visits every strategy.

## Proof

* **Existence.** The restricted game is the matrix game of a submatrix, which has a saddle point
  by the minimax theorem; pushing its strategies along the inclusions gives the restricted
  equilibrium.
* **Bounds and stopping.** Averages of payoffs lie between their least and largest entries; at a
  best response in the restricted set, the largest payoff against the column strategy is at most
  the restricted value.
* **Steps.** If the stopping test fails, the sum of the sizes of the two sets grows by at least
  one, and it is at most $m + n$.
* **Ladder.** In the game restricted to the strategies $0, \dots, k$, the strategy $k$ wins against
  every lower strategy, which forces both players to play $k$; against $k$ the only best response
  is $k + 1$.

## References

* H. B. McMahan, G. J. Gordon and A. Blum, *Planning in the Presence of Cost Functions Controlled
  by an Adversary*, ICML 2003 (not read; unverified).
-/

@[expose] public section

open Matrix Convexity Finset

namespace MathlibExt.GameTheory.DoubleOracle

variable {m n : ℕ}

/-! ### Restricted games -/

-- `(p, q)` is an equilibrium of the game `A` restricted to the rows `X` and the columns `Y`: `p`
-- is supported on `X`, `q` on `Y`, no row of `X` does better against `q` and no column of `Y`
-- does better against `p`.
@[nolint docBlame]
def IsRestrictedEquilibrium (A : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) : Prop :=
  (∀ i ∉ X, p.weights i = 0) ∧ (∀ j ∉ Y, q.weights j = 0) ∧
    (∀ i ∈ X, (A *ᵥ q.weights) i ≤ p.weights ⬝ᵥ (A *ᵥ q.weights)) ∧
    ∀ j ∈ Y, p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ (p.weights ᵥ* A) j

-- An average of the entries of a vector is at most their largest entry.
private theorem dotProduct_le_iSup (p : StdSimplex ℝ (Fin m)) (v : Fin m → ℝ) :
    p.weights ⬝ᵥ v ≤ ⨆ i, v i :=
  CumulativeBestResponse.sum_weights_mul_le p fun i ↦ le_ciSup (Set.finite_range v).bddAbove i

-- An average of the entries of a vector is at least their smallest entry.
private theorem iInf_le_dotProduct (q : StdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ⨅ j, v j ≤ v ⬝ᵥ q.weights := by
  rw [dotProduct_comm]
  exact CumulativeBestResponse.le_sum_weights_mul q fun j ↦
    ciInf_le (Set.finite_range v).bddBelow j

-- The payoff against a pure column.
private theorem dotProduct_mulVec_single (p : StdSimplex ℝ (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) = (p.weights ᵥ* A) j := by
  rw [dotProduct_mulVec, dotProduct_comm, ZeroSumBestResponse.single_weights_dotProduct]

-- Pushing a mixed strategy along a map composes the vector with the map.
private theorem map_dotProduct {k l : ℕ} (g : Fin k → Fin l) (p : StdSimplex ℝ (Fin k))
    (v : Fin l → ℝ) : (p.map g).weights ⬝ᵥ v = p.weights ⬝ᵥ fun a ↦ v (g a) := by
  have hw : (p.map g).weights = p.weights.mapDomain g := rfl
  simp only [dotProduct, hw]
  rw [← Finsupp.sum_fintype (p.weights.mapDomain g) (fun i r ↦ r * v i) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
    Finsupp.sum_fintype _ _ (by simp)]

-- Every game restricted to nonempty sets of rows and columns has an equilibrium.
private theorem exists_restrictedEquilibrium (A : Matrix (Fin m) (Fin n) ℝ)
    {X : Finset (Fin m)} {Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ p q, IsRestrictedEquilibrium A X Y p q := by
  classical
  set gX : Fin X.card → Fin m := fun a ↦ (X.equivFin.symm a : Fin m) with hgX
  set gY : Fin Y.card → Fin n := fun b ↦ (Y.equivFin.symm b : Fin n) with hgY
  set B : Matrix (Fin X.card) (Fin Y.card) ℝ := fun a b ↦ A (gX a) (gY b) with hB
  obtain ⟨p₀, q₀, hp₀, hq₀⟩ :=
    matrixGame_exists_isSaddlePointOn (Finset.card_pos.2 hX) (Finset.card_pos.2 hY) B
  have hAq : ∀ a, (A *ᵥ (q₀.map gY).weights) (gX a) = (B *ᵥ q₀.weights) a := by
    intro a
    have h1 : (A *ᵥ (q₀.map gY).weights) (gX a) =
        (q₀.map gY).weights ⬝ᵥ fun j ↦ A (gX a) j := by
      rw [dotProduct_comm]
      rfl
    rw [h1, map_dotProduct, dotProduct_comm]
    rfl
  have hval : (p₀.map gX).weights ⬝ᵥ (A *ᵥ (q₀.map gY).weights) =
      p₀.weights ⬝ᵥ (B *ᵥ q₀.weights) := by
    rw [map_dotProduct]
    congr 1
    funext a
    exact hAq a
  have hpA : ∀ b, ((p₀.map gX).weights ᵥ* A) (gY b) = (p₀.weights ᵥ* B) b := by
    intro b
    have h1 : ((p₀.map gX).weights ᵥ* A) (gY b) =
        (p₀.map gX).weights ⬝ᵥ fun i ↦ A i (gY b) := rfl
    rw [h1, map_dotProduct]
    rfl
  refine ⟨p₀.map gX, q₀.map gY, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hw : (p₀.map gX).weights = p₀.weights.mapDomain gX := rfl
    rw [hw]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, rfl⟩
    exact hi (X.equivFin.symm a).2
  · have hw : (q₀.map gY).weights = q₀.weights.mapDomain gY := rfl
    rw [hw]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨b, rfl⟩
    exact hj (Y.equivFin.symm b).2
  · obtain ⟨a, rfl⟩ : ∃ a, gX a = i := ⟨X.equivFin ⟨i, hi⟩, by simp [hgX]⟩
    rw [hAq, hval]
    have := hp₀ (StdSimplex.single a)
    rwa [ZeroSumBestResponse.single_weights_dotProduct] at this
  · obtain ⟨b, rfl⟩ : ∃ b, gY b = j := ⟨Y.equivFin ⟨j, hj⟩, by simp [hgY]⟩
    rw [hpA, hval]
    have := hq₀ (StdSimplex.single b)
    rwa [dotProduct_mulVec_single] at this

/-! ### Bounds and the stopping test -/

-- The value of the full game lies between the guarantees of the two strategies: they give feasible
-- points of the two linear programs of the game.
private theorem iInf_le_value (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) :
    ⨅ j, (p.weights ᵥ* A) j ≤ ZeroSumLP.matrixGameValue A ∧
      ZeroSumLP.matrixGameValue A ≤ ⨆ i, (A *ᵥ q.weights) i := by
  have hm : 0 < m := Fin.pos_iff_nonempty.2 (StdSimplex.nonempty p)
  have hn : 0 < n := Fin.pos_iff_nonempty.2 (StdSimplex.nonempty q)
  have hrow := ZeroSumLP.rowObjective_le_value hm hn
    (ZeroSumLP.isRowLPFeasible_splitLift A p fun j ↦ ciInf_le (Set.finite_range _).bddBelow j)
  have hcol := ZeroSumLP.value_le_colObjective hm hn
    (ZeroSumLP.isColLPFeasible_splitLift A q fun i ↦ le_ciSup (Set.finite_range _).bddAbove i)
  rw [ZeroSumLP.splitObjective_dotProduct_splitLift] at hrow hcol
  exact ⟨hrow, hcol⟩

-- The payoff lies between the guarantees of the two strategies.
private theorem iInf_le_payoff (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) :
    ⨅ j, (p.weights ᵥ* A) j ≤ p.weights ⬝ᵥ (A *ᵥ q.weights) ∧
      p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ ⨆ i, (A *ᵥ q.weights) i :=
  ⟨by rw [dotProduct_mulVec]; exact iInf_le_dotProduct q _, dotProduct_le_iSup p _⟩

-- Deviating from `(p, q)` gains at most the gap `u(q) - ℓ(p)` for either player.
private theorem deviation_le (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) :
    (∀ p' : StdSimplex ℝ (Fin m), p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤
      p.weights ⬝ᵥ (A *ᵥ q.weights) + ((⨆ i, (A *ᵥ q.weights) i) - ⨅ j, (p.weights ᵥ* A) j)) ∧
    ∀ q' : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) -
      ((⨆ i, (A *ᵥ q.weights) i) - ⨅ j, (p.weights ᵥ* A) j) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
  obtain ⟨h1, h2⟩ := iInf_le_payoff A p q
  refine ⟨fun p' ↦ ?_, fun q' ↦ ?_⟩
  · have := dotProduct_le_iSup p' (A *ᵥ q.weights)
    linarith
  · have := iInf_le_dotProduct q' (p.weights ᵥ* A)
    rw [← dotProduct_mulVec] at this
    linarith

-- If a best response to `q` lies in `X` and a best response to `p` lies in `Y`, the restricted
-- equilibrium is an equilibrium of the full game.
private theorem isSaddle_of_mem {A : Matrix (Fin m) (Fin n) ℝ} {X : Finset (Fin m)}
    {Y : Finset (Fin n)} {p : StdSimplex ℝ (Fin m)} {q : StdSimplex ℝ (Fin n)}
    (h : IsRestrictedEquilibrium A X Y p q) {a : Fin m} (ha : a ∈ X)
    (hba : ∀ i, (A *ᵥ q.weights) i ≤ (A *ᵥ q.weights) a) {b : Fin n} (hb : b ∈ Y)
    (hbb : ∀ j, (p.weights ᵥ* A) b ≤ (p.weights ᵥ* A) j) :
    (∀ p' : StdSimplex ℝ (Fin m),
      p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q.weights)) ∧
    ∀ q' : StdSimplex ℝ (Fin n),
      p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
  obtain ⟨-, -, hrow, hcol⟩ := h
  refine ⟨fun p' ↦ ?_, fun q' ↦ ?_⟩
  · exact (CumulativeBestResponse.sum_weights_mul_le p' hba).trans (hrow a ha)
  · calc p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ (p.weights ᵥ* A) b := hcol b hb
      _ ≤ ∑ j, q'.weights j * (p.weights ᵥ* A) j :=
          CumulativeBestResponse.le_sum_weights_mul q' hbb
      _ = p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
          rw [dotProduct_mulVec, dotProduct_comm]
          rfl

/-! ### The number of steps -/

-- If the stopping test fails at every step `k ≤ N`, the sets gain a strategy at each step.
private theorem exists_stop {X : ℕ → Finset (Fin m)} {Y : ℕ → Finset (Fin n)}
    {a : ℕ → Fin m} {b : ℕ → Fin n} (hX : ∀ k, insert (a k) (X k) ⊆ X (k + 1))
    (hY : ∀ k, insert (b k) (Y k) ⊆ Y (k + 1)) :
    ∃ k ≤ m + n - #(X 0) - #(Y 0), a k ∈ X k ∧ b k ∈ Y k := by
  classical
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ k ≤ m + n - #(X 0) - #(Y 0), #(X 0) + #(Y 0) + (k + 1) ≤
      #(X (k + 1)) + #(Y (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := hcon 0 (Nat.zero_le _)
      have h1 := Finset.card_le_card (hX 0)
      have h2 := Finset.card_le_card (hY 0)
      by_cases ha : a 0 ∈ X 0
      · have hb := h ha
        rw [Finset.card_insert_of_notMem hb] at h2
        rw [Finset.insert_eq_of_mem ha] at h1
        omega
      · rw [Finset.card_insert_of_notMem ha] at h1
        have := Finset.card_le_card ((Finset.subset_insert (b 0) (Y 0)).trans (hY 0))
        omega
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h := hcon (k + 1) hk
      have h1 := Finset.card_le_card (hX (k + 1))
      have h2 := Finset.card_le_card (hY (k + 1))
      by_cases ha : a (k + 1) ∈ X (k + 1)
      · have hb := h ha
        rw [Finset.card_insert_of_notMem hb] at h2
        rw [Finset.insert_eq_of_mem ha] at h1
        omega
      · rw [Finset.card_insert_of_notMem ha] at h1
        have := Finset.card_le_card ((Finset.subset_insert (b (k + 1)) (Y (k + 1))).trans
          (hY (k + 1)))
        omega
  have h := hgrow (m + n - #(X 0) - #(Y 0)) le_rfl
  have hXm := Finset.card_le_univ (X (m + n - #(X 0) - #(Y 0) + 1))
  have hYn := Finset.card_le_univ (Y (m + n - #(X 0) - #(Y 0) + 1))
  have hX0 := Finset.card_le_univ (X 0)
  have hY0 := Finset.card_le_univ (Y 0)
  simp only [Fintype.card_fin] at hXm hYn hX0 hY0
  omega

/-! ### The ladder game -/

-- The ladder game on the strategies `0, …, n`: `0` on the diagonal; the strategy `i` wins `1`
-- against `i - 1` and `1/2` against every strategy below `i - 1`; antisymmetric.
@[nolint docBlame]
noncomputable def ladderGame (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j ↦
  if (i : ℕ) = j then 0 else if (i : ℕ) = j + 1 then 1 else if (j : ℕ) = i + 1 then -1
  else if (j : ℕ) < i then 1 / 2 else -(1 / 2)

-- An entry on or above the diagonal of the ladder game is at most `0`.
private theorem ladderGame_le_zero {n : ℕ} {i j : Fin (n + 1)} (h : (i : ℕ) ≤ j) :
    ladderGame n i j ≤ 0 := by
  simp only [ladderGame]
  split_ifs <;> first | omega | norm_num

-- An entry on or below the diagonal of the ladder game is at least `0`.
private theorem ladderGame_nonneg {n : ℕ} {i j : Fin (n + 1)} (h : (j : ℕ) ≤ i) :
    0 ≤ ladderGame n i j := by
  simp only [ladderGame]
  split_ifs <;> first | omega | norm_num

-- An entry above the diagonal of the ladder game is at most `-1/2`.
private theorem ladderGame_le_neg_half {n : ℕ} {i j : Fin (n + 1)} (h : (i : ℕ) < j) :
    ladderGame n i j ≤ -(1 / 2) := by
  simp only [ladderGame]
  split_ifs <;> first | omega | norm_num

-- An entry below the diagonal of the ladder game is at least `1/2`.
private theorem half_le_ladderGame {n : ℕ} {i j : Fin (n + 1)} (h : (j : ℕ) < i) :
    1 / 2 ≤ ladderGame n i j := by
  simp only [ladderGame]
  split_ifs <;> first | omega | norm_num

-- The entries of the ladder game are at most `1`, with `1` only just below the diagonal.
private theorem ladderGame_le_one {n : ℕ} (i j : Fin (n + 1)) :
    ladderGame n i j ≤ 1 ∧ (ladderGame n i j = 1 → (i : ℕ) = j + 1) := by
  simp only [ladderGame]
  split_ifs <;> first | omega | (constructor <;> intros <;> first | omega | norm_num at *)

-- The entries of the ladder game are at least `-1`, with `-1` only just above the diagonal.
private theorem neg_one_le_ladderGame {n : ℕ} (i j : Fin (n + 1)) :
    -1 ≤ ladderGame n i j ∧ (ladderGame n i j = -1 → (j : ℕ) = i + 1) := by
  simp only [ladderGame]
  split_ifs <;> first | omega | (constructor <;> intros <;> first | omega | norm_num at *)

-- The entry just below the diagonal is `1`.
private theorem ladderGame_succ_left {n : ℕ} {i j : Fin (n + 1)} (h : (i : ℕ) = j + 1) :
    ladderGame n i j = 1 := by
  simp only [ladderGame]
  split_ifs <;> first | rfl | omega

-- The entry just above the diagonal is `-1`.
private theorem ladderGame_succ_right {n : ℕ} {i j : Fin (n + 1)} (h : (j : ℕ) = i + 1) :
    ladderGame n i j = -1 := by
  simp only [ladderGame]
  split_ifs <;> first | rfl | omega

-- In the ladder game restricted to the strategies `0, …, k`, both players play `k`.
private theorem ladder_restricted {n k : ℕ} (hkn : k ≤ n) {p q : StdSimplex ℝ (Fin (n + 1))}
    (h : IsRestrictedEquilibrium (ladderGame n) (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k)
      (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) p q) :
    (∀ i : Fin (n + 1), (i : ℕ) ≠ k → p.weights i = 0) ∧
      ∀ j : Fin (n + 1), (j : ℕ) ≠ k → q.weights j = 0 := by
  obtain ⟨hp0, hq0, hrow, hcol⟩ := h
  set kk : Fin (n + 1) := ⟨k, by omega⟩ with hkk
  have hkS : kk ∈ (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) := by simp [hkk]
  -- the payoffs of the strategy `k`
  have hAq : 0 ≤ (ladderGame n *ᵥ q.weights) kk := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hj : (j : ℕ) ≤ k
    · exact mul_nonneg (ladderGame_nonneg (by simpa [hkk] using hj)) (q.weights_nonneg j)
    · rw [hq0 j (by simpa using hj), mul_zero]
  have hpA : (p.weights ᵥ* ladderGame n) kk ≤ 0 := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : (i : ℕ) ≤ k
    · exact mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg i)
        (ladderGame_le_zero (by simpa [hkk] using hi))
    · rw [hp0 i (by simpa using hi), zero_mul]
  have h1 := hrow kk hkS
  have h2 := hcol kk hkS
  constructor
  · intro i hik
    by_cases hi : (i : ℕ) ≤ k
    · have hlt : (i : ℕ) < kk := by simp only [hkk]; omega
      have hzero : (p.weights ᵥ* ladderGame n) kk = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonpos (s := univ)
        (f := fun i ↦ p.weights i * ladderGame n i kk) (fun i _ ↦ by
          by_cases hi : (i : ℕ) ≤ k
          · exact mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg i)
              (ladderGame_le_zero (by simpa [hkk] using hi))
          · rw [hp0 i (by simpa using hi), zero_mul])).1 hzero i (Finset.mem_univ i)
      have hL := ladderGame_le_neg_half hlt
      rcases mul_eq_zero.1 hterm with h | h
      · exact h
      · linarith
    · exact hp0 i (by simpa using hi)
  · intro j hjk
    by_cases hj : (j : ℕ) ≤ k
    · have hlt : (j : ℕ) < kk := by simp only [hkk]; omega
      have hzero : (ladderGame n *ᵥ q.weights) kk = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
        (f := fun j ↦ ladderGame n kk j * q.weights j) (fun j _ ↦ by
          by_cases hj : (j : ℕ) ≤ k
          · exact mul_nonneg (ladderGame_nonneg (by simpa [hkk] using hj)) (q.weights_nonneg j)
          · rw [hq0 j (by simpa using hj), mul_zero])).1 hzero j (Finset.mem_univ j)
      have hL := half_le_ladderGame hlt
      rcases mul_eq_zero.1 hterm with h | h
      · linarith
      · exact h
    · exact hq0 j (by simpa using hj)

-- A strategy whose weights vanish except at `k` puts weight `1` on `k`.
private theorem weights_eq_of_zero {l : ℕ} (w : StdSimplex ℝ (Fin l)) (k : Fin l)
    (h : ∀ i, i ≠ k → w.weights i = 0) (v : Fin l → ℝ) : w.weights ⬝ᵥ v = v k := by
  have hk : w.weights k = 1 := by
    have := StdSimplex.total_of_fintype w
    rwa [Finset.sum_eq_single k (fun i _ hi ↦ h i hi) (by simp)] at this
  rw [dotProduct, Finset.sum_eq_single k (fun i _ hi ↦ by rw [h i hi, zero_mul]) (by simp), hk,
    one_mul]

-- In an exact run of the ladder game from `{0}`, the sets after `k` steps are `{0, …, k}` and
-- the best responses are new.
private theorem ladder_run {n : ℕ} {X Y : ℕ → Finset (Fin (n + 1))}
    {p q : ℕ → StdSimplex ℝ (Fin (n + 1))} {a b : ℕ → Fin (n + 1)} (hX0 : X 0 = {0})
    (hY0 : Y 0 = {0}) (heq : ∀ k, IsRestrictedEquilibrium (ladderGame n) (X k) (Y k) (p k) (q k))
    (ha : ∀ k i, (ladderGame n *ᵥ (q k).weights) i ≤ (ladderGame n *ᵥ (q k).weights) (a k))
    (hb : ∀ k j, ((p k).weights ᵥ* ladderGame n) (b k) ≤ ((p k).weights ᵥ* ladderGame n) j)
    (hX : ∀ k, X (k + 1) = insert (a k) (X k)) (hY : ∀ k, Y (k + 1) = insert (b k) (Y k)) :
    (∀ k ≤ n, X k = (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) ∧
      Y k = univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) ∧
      ∀ k < n, a k ∉ X k ∧ b k ∉ Y k := by
  -- at a step where the sets are `{0, …, k}`, both best responses are `k + 1`
  have hstep : ∀ k < n, X k = (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) →
      Y k = (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) →
      (a k : ℕ) = k + 1 ∧ (b k : ℕ) = k + 1 := by
    intro k hk hXk hYk
    have h := heq k
    rw [hXk, hYk] at h
    obtain ⟨hp, hq⟩ := ladder_restricted hk.le h
    set kk : Fin (n + 1) := ⟨k, by omega⟩ with hkk
    set k1 : Fin (n + 1) := ⟨k + 1, by omega⟩ with hk1
    have hAq : ∀ i, (ladderGame n *ᵥ (q k).weights) i = ladderGame n i kk := by
      intro i
      have e : (ladderGame n *ᵥ (q k).weights) i = (q k).weights ⬝ᵥ fun j ↦ ladderGame n i j := by
        rw [dotProduct_comm]
        rfl
      rw [e, weights_eq_of_zero (q k) kk (fun j hj ↦ hq j (fun h' ↦ hj (Fin.ext h')))]
    have hpA : ∀ j, ((p k).weights ᵥ* ladderGame n) j = ladderGame n kk j := by
      intro j
      have e : ((p k).weights ᵥ* ladderGame n) j = (p k).weights ⬝ᵥ fun i ↦ ladderGame n i j :=
        rfl
      rw [e, weights_eq_of_zero (p k) kk (fun i hi ↦ hp i (fun h' ↦ hi (Fin.ext h')))]
    have ha1 := ha k k1
    rw [hAq, hAq, ladderGame_succ_left (i := k1) (j := kk) (by simp [hk1, hkk])] at ha1
    have hb1 := hb k k1
    rw [hpA, hpA, ladderGame_succ_right (i := kk) (j := k1) (by simp [hk1, hkk])] at hb1
    obtain ⟨hle, heq1⟩ := ladderGame_le_one (a k) kk
    obtain ⟨hge, heqm⟩ := neg_one_le_ladderGame kk (b k)
    exact ⟨by simpa [hkk] using heq1 (le_antisymm hle ha1),
      by simpa [hkk] using heqm (le_antisymm hb1 hge)⟩
  have hsets : ∀ k ≤ n, X k = (univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) ∧
      Y k = univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hX0, hY0]
      constructor <;> ext i <;> simp only [Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero] <;> omega
    | succ k ih =>
      intro hk
      obtain ⟨hXk, hYk⟩ := ih (by omega)
      obtain ⟨hak, hbk⟩ := hstep k (by omega) hXk hYk
      rw [hX, hY, hXk, hYk]
      constructor <;> ext i <;> simp only [Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff] <;> omega
  refine ⟨hsets, fun k hk ↦ ?_⟩
  obtain ⟨hXk, hYk⟩ := hsets k hk.le
  obtain ⟨hak, hbk⟩ := hstep k hk hXk hYk
  rw [hXk, hYk]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

-- In the ladder game the last strategies form an equilibrium.
private theorem ladder_saddle (n : ℕ) :
    (∀ p' : StdSimplex ℝ (Fin (n + 1)),
      p'.weights ⬝ᵥ (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights) ≤
        (StdSimplex.single (R := ℝ) (Fin.last n)).weights ⬝ᵥ
          (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights)) ∧
    ∀ q' : StdSimplex ℝ (Fin (n + 1)),
      (StdSimplex.single (R := ℝ) (Fin.last n)).weights ⬝ᵥ
          (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights) ≤
        (StdSimplex.single (R := ℝ) (Fin.last n)).weights ⬝ᵥ (ladderGame n *ᵥ q'.weights) := by
  have hcol : ∀ i, (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights) i =
      ladderGame n i (Fin.last n) := by
    intro i
    have e : (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights) i =
        (StdSimplex.single (R := ℝ) (Fin.last n)).weights ⬝ᵥ fun j ↦ ladderGame n i j := by
      rw [dotProduct_comm]
      rfl
    rw [e, ZeroSumBestResponse.single_weights_dotProduct]
  have hdiag : (StdSimplex.single (R := ℝ) (Fin.last n)).weights ⬝ᵥ
      (ladderGame n *ᵥ (StdSimplex.single (R := ℝ) (Fin.last n)).weights) = 0 := by
    rw [ZeroSumBestResponse.single_weights_dotProduct, hcol]
    simp [ladderGame]
  rw [hdiag]
  refine ⟨fun p' ↦ ?_, fun q' ↦ ?_⟩
  · simp only [dotProduct, hcol]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (p'.weights_nonneg i)
      (ladderGame_le_zero (by simpa using Nat.lt_succ_iff.1 i.2))
  · rw [ZeroSumBestResponse.single_weights_dotProduct]
    simp only [mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (ladderGame_nonneg (by simpa using Nat.lt_succ_iff.1 j.2))
      (q'.weights_nonneg j)

-- The payoffs against a pure column are the entries of that column.
private theorem mulVec_single {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (j i : Fin l) :
    (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) i = A i j := by
  have e : (A *ᵥ (StdSimplex.single (R := ℝ) j).weights) i =
      (StdSimplex.single (R := ℝ) j).weights ⬝ᵥ fun j' ↦ A i j' := by
    rw [dotProduct_comm]
    rfl
  rw [e, ZeroSumBestResponse.single_weights_dotProduct]

-- The payoffs of a pure row are the entries of that row.
private theorem single_vecMul {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (i j : Fin l) :
    ((StdSimplex.single (R := ℝ) i).weights ᵥ* A) j = A i j := by
  have e : ((StdSimplex.single (R := ℝ) i).weights ᵥ* A) j =
      (StdSimplex.single (R := ℝ) i).weights ⬝ᵥ fun i' ↦ A i' j := rfl
  rw [e, ZeroSumBestResponse.single_weights_dotProduct]

-- In the ladder game restricted to the strategies `0, …, j`, the pure pair `(j, j)` is an
-- equilibrium.
private theorem ladder_single_restricted {l j : ℕ} (hj : j ≤ l) :
    IsRestrictedEquilibrium (ladderGame l) (univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ j)
      (univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ j)
      (StdSimplex.single (R := ℝ) ⟨j, Nat.lt_succ_of_le hj⟩)
      (StdSimplex.single (R := ℝ) ⟨j, Nat.lt_succ_of_le hj⟩) := by
  have hzero : ∀ i : Fin (l + 1), i ∉ (univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ j) →
      (StdSimplex.single (R := ℝ) (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (l + 1))).weights i = 0 := by
    intro i hi
    have hne : i ≠ ⟨j, Nat.lt_succ_of_le hj⟩ := by
      rintro rfl
      simp at hi
    simp [StdSimplex.single, hne.symm]
  have hval : (StdSimplex.single (R := ℝ) (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (l + 1))).weights ⬝ᵥ
      (ladderGame l *ᵥ (StdSimplex.single (R := ℝ) ⟨j, Nat.lt_succ_of_le hj⟩).weights) = 0 := by
    rw [ZeroSumBestResponse.single_weights_dotProduct, mulVec_single]
    simp [ladderGame]
  refine ⟨hzero, hzero, fun i hi ↦ ?_, fun j' hj' ↦ ?_⟩
  · rw [hval, mulVec_single]
    exact ladderGame_le_zero (by simpa using hi)
  · rw [hval, single_vecMul]
    exact ladderGame_nonneg (by simpa using hj')

-- A run of the ladder game: the sets `{0, …, min(k, l)}`, the pure pairs at `min(k, l)` and the
-- best responses `min(k + 1, l)`.
private theorem ladder_exists_run (l : ℕ) :
    ∃ (X Y : ℕ → Finset (Fin (l + 1))) (p q : ℕ → StdSimplex ℝ (Fin (l + 1)))
      (a b : ℕ → Fin (l + 1)), X 0 = {0} ∧ Y 0 = {0} ∧
      (∀ k, IsRestrictedEquilibrium (ladderGame l) (X k) (Y k) (p k) (q k)) ∧
      (∀ k i, (ladderGame l *ᵥ (q k).weights) i ≤ (ladderGame l *ᵥ (q k).weights) (a k)) ∧
      (∀ k j, ((p k).weights ᵥ* ladderGame l) (b k) ≤ ((p k).weights ᵥ* ladderGame l) j) ∧
      (∀ k, X (k + 1) = insert (a k) (X k)) ∧ ∀ k, Y (k + 1) = insert (b k) (Y k) := by
  refine ⟨fun k ↦ univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ min k l,
    fun k ↦ univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ min k l,
    fun k ↦ StdSimplex.single ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩,
    fun k ↦ StdSimplex.single ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩,
    fun k ↦ ⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩,
    fun k ↦ ⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩, ?_, ?_,
    fun k ↦ ladder_single_restricted (min_le_right k l), fun k i ↦ ?_, fun k j ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · ext i
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_zero]
    omega
  · ext i
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_zero]
    omega
  · simp only [mulVec_single]
    rcases Nat.lt_or_ge k l with hk | hk
    · rw [ladderGame_succ_left (i := ⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩)
        (j := ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩) (by simp only []; omega)]
      exact (ladderGame_le_one _ _).1
    · have e : (⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩ : Fin (l + 1)) =
          ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩ := Fin.ext (by simp only []; omega)
      rw [e]
      have h0 : ladderGame l ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩
          ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩ = 0 := by simp [ladderGame]
      rw [h0]
      exact ladderGame_le_zero (by have := i.isLt; simp only []; omega)
  · simp only [single_vecMul]
    rcases Nat.lt_or_ge k l with hk | hk
    · rw [ladderGame_succ_right (i := ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩)
        (j := ⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩) (by simp only []; omega)]
      exact (neg_one_le_ladderGame _ _).1
    · have e : (⟨min (k + 1) l, Nat.lt_succ_of_le (min_le_right _ l)⟩ : Fin (l + 1)) =
          ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩ := Fin.ext (by simp only []; omega)
      rw [e]
      have h0 : ladderGame l ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩
          ⟨min k l, Nat.lt_succ_of_le (min_le_right k l)⟩ = 0 := by simp [ladderGame]
      rw [h0]
      exact ladderGame_nonneg (by have := j.isLt; simp only []; omega)
  all_goals
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega

/-! ### The theorems -/

/-- **Bounds for any pair of mixed strategies.** The row player of the matrix game $A$ with $m$
rows and $n$ columns receives $p^\top A q$ for mixed strategies $p$ and $q$. Let $w = p^\top A q$,
and let $\ell(p) = \min_j (p^\top A)_j$ and $u(q) = \max_i (A q)_i$ be the payoff that $p$
guarantees to the row player and the payoff that $q$ concedes to it. The value of the game is the
largest payoff that a row strategy guarantees against every column strategy.

1. $\ell(p) \le w \le u(q)$.
2. The value of the game lies between $\ell(p)$ and $u(q)$.
3. The gap $u(q) - \ell(p)$ bounds what each player can gain by deviating: every row strategy
   $p'$ has $p'^\top A q \le w + u(q) - \ell(p)$, and every column strategy $q'$ has
   $p^\top A q' \ge w - (u(q) - \ell(p))$.

Source: derived here. Background: H. B. McMahan, G. J. Gordon and A. Blum, *Planning in the
Presence of Cost Functions Controlled by an Adversary*, ICML 2003 (not read; unverified). -/
theorem double_oracle_bounds (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (q : StdSimplex ℝ (Fin n)) :
    (⨅ j, (p.weights ᵥ* A) j ≤ p.weights ⬝ᵥ (A *ᵥ q.weights) ∧
      p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ ⨆ i, (A *ᵥ q.weights) i) ∧
    (⨅ j, (p.weights ᵥ* A) j ≤ ZeroSumLP.matrixGameValue A ∧
      ZeroSumLP.matrixGameValue A ≤ ⨆ i, (A *ᵥ q.weights) i) ∧
    (∀ p' : StdSimplex ℝ (Fin m), p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤
      p.weights ⬝ᵥ (A *ᵥ q.weights) + ((⨆ i, (A *ᵥ q.weights) i) - ⨅ j, (p.weights ᵥ* A) j)) ∧
    ∀ q' : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) -
      ((⨆ i, (A *ᵥ q.weights) i) - ⨅ j, (p.weights ᵥ* A) j) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights) :=
  ⟨iInf_le_payoff A p q, iInf_le_value A p q, (deviation_le A p q).1, (deviation_le A p q).2⟩

/-- **The double oracle method finds an equilibrium of a zero-sum matrix game after at most $m + n$
steps.** The row player of the matrix game $A$ with $m$ rows and $n$ columns receives $p^\top A q$
for mixed strategies $p$ and $q$. For sets $X$ of rows and $Y$ of columns, an equilibrium of the
restricted game is a pair $(p, q)$ with $p$ supported on $X$ and $q$ on $Y$ such that no row of $X$
does better against $q$ and no column of $Y$ does better against $p$. A run consists of restricted
equilibria $(p_k, q_k)$ of the games on $(X_k, Y_k)$, a best response $a_k$ to $q_k$ (a row of
largest payoff against $q_k$) and a best response $b_k$ to $p_k$ (a column of least payoff against
$p_k$) in the full game, and sets with $X_{k+1} \supseteq X_k \cup \{a_k\}$ and
$Y_{k+1} \supseteq Y_k \cup \{b_k\}$, for all $k \in \mathbb{N}$. The stopping test at step $k$ is
$a_k \in X_k$ and $b_k \in Y_k$.

1. Every game restricted to nonempty sets has an equilibrium.
2. If some best response to $q$ lies in $X$ and some best response to $p$ lies in $Y$, the
   restricted equilibrium $(p, q)$ is an equilibrium of the full game.
3. Every run passes the stopping test after at most $m + n - |X_0| - |Y_0|$ steps, a natural number
   since $|X_0| \le m$ and $|Y_0| \le n$, and then $(p_k, q_k)$ is an equilibrium of the full
   game.

Source: derived here. Background: H. B. McMahan, G. J. Gordon and A. Blum, *Planning in the
Presence of Cost Functions Controlled by an Adversary*, ICML 2003 (not read; unverified). -/
theorem double_oracle (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)), X.Nonempty → Y.Nonempty →
      ∃ p q, IsRestrictedEquilibrium A X Y p q) ∧
    (∀ X Y p q, IsRestrictedEquilibrium A X Y p q →
      (∃ a ∈ X, ∀ i, (A *ᵥ q.weights) i ≤ (A *ᵥ q.weights) a) →
      (∃ b ∈ Y, ∀ j, (p.weights ᵥ* A) b ≤ (p.weights ᵥ* A) j) →
      (∀ p' : StdSimplex ℝ (Fin m),
        p'.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q.weights)) ∧
      ∀ q' : StdSimplex ℝ (Fin n),
        p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ p.weights ⬝ᵥ (A *ᵥ q'.weights)) ∧
    (∀ (X : ℕ → Finset (Fin m)) (Y : ℕ → Finset (Fin n)) (p : ℕ → StdSimplex ℝ (Fin m))
      (q : ℕ → StdSimplex ℝ (Fin n)) (a : ℕ → Fin m) (b : ℕ → Fin n),
      (∀ k, IsRestrictedEquilibrium A (X k) (Y k) (p k) (q k)) →
      (∀ k i, (A *ᵥ (q k).weights) i ≤ (A *ᵥ (q k).weights) (a k)) →
      (∀ k j, ((p k).weights ᵥ* A) (b k) ≤ ((p k).weights ᵥ* A) j) →
      (∀ k, insert (a k) (X k) ⊆ X (k + 1)) → (∀ k, insert (b k) (Y k) ⊆ Y (k + 1)) →
      ∃ k ≤ m + n - #(X 0) - #(Y 0), a k ∈ X k ∧ b k ∈ Y k ∧
        (∀ p' : StdSimplex ℝ (Fin m),
          p'.weights ⬝ᵥ (A *ᵥ (q k).weights) ≤ (p k).weights ⬝ᵥ (A *ᵥ (q k).weights)) ∧
        ∀ q' : StdSimplex ℝ (Fin n),
          (p k).weights ⬝ᵥ (A *ᵥ (q k).weights) ≤ (p k).weights ⬝ᵥ (A *ᵥ q'.weights)) := by
  refine ⟨fun X Y hX hY ↦ exists_restrictedEquilibrium A hX hY,
    fun X Y p q h ⟨a, ha, hba⟩ ⟨b, hb, hbb⟩ ↦ isSaddle_of_mem h ha hba hb hbb,
    fun X Y p q a b heq ha hb hX hY ↦ ?_⟩
  obtain ⟨k, hk, hak, hbk⟩ := exists_stop hX hY
  exact ⟨k, hk, hak, hbk, isSaddle_of_mem (heq k) hak (ha k) hbk (hb k)⟩

/-- **The double oracle method may have to visit every strategy.** The ladder game on the
strategies $0, \dots, l$ is the zero-sum game in which the row player receives $A_{ij}$, with
$A_{ii} = 0$, $A_{j+1,\,j} = 1$, $A_{ij} = \frac12$ for $i > j + 1$ and $A_{ij} = -A_{ji}$: a
strategy wins against every lower one, and wins most against the one just below it. The double
oracle method starts from the sets $X_0 = Y_0 = \{0\}$ of rows and columns. At every step
$k \in \mathbb{N}$ it takes an equilibrium $(p_k, q_k)$ of the game restricted to $X_k$ and $Y_k$:
mixed strategies $p_k$ supported on $X_k$ and $q_k$ supported on $Y_k$ such that no row of $X_k$
does better against $q_k$ and no column of $Y_k$ does better against $p_k$. It adds a best response
of each player in the full game: $X_{k+1} = X_k \cup \{a_k\}$ and $Y_{k+1} = Y_k \cup \{b_k\}$,
where $a_k$ is a row of largest payoff against $q_k$ and $b_k$ a column of least payoff against
$p_k$. Once $a_k \in X_k$ and $b_k \in Y_k$, the sets no longer change. Then:

1. the last strategy $l$, played by both players, is an equilibrium of the full game;
2. the method can be run: the sets $X_k = Y_k = \{0, \dots, \min(k, l)\}$, the strategies $p_k$
   and $q_k$ that play $\min(k, l)$ and the best responses $a_k = b_k = \min(k + 1, l)$ form such
   a run, which stays at $\{0, \dots, l\}$ from step $l$ on;
3. whatever the choices of the restricted equilibria and of the best responses,
   $X_k = Y_k = \{0, \dots, k\}$ for every $k \le l$;
4. $a_k \notin X_k$ and $b_k \notin Y_k$ for every $k < l$: the method adds the strategies one by
   one and visits all of them.

Source: derived here. Background: H. B. McMahan, G. J. Gordon and A. Blum, *Planning in the
Presence of Cost Functions Controlled by an Adversary*, ICML 2003 (not read; unverified). -/
theorem double_oracle_ladder (l : ℕ) :
    ((∀ p' : StdSimplex ℝ (Fin (l + 1)),
      p'.weights ⬝ᵥ (ladderGame l *ᵥ (StdSimplex.single (R := ℝ) (Fin.last l)).weights) ≤
        (StdSimplex.single (R := ℝ) (Fin.last l)).weights ⬝ᵥ
          (ladderGame l *ᵥ (StdSimplex.single (R := ℝ) (Fin.last l)).weights)) ∧
    ∀ q' : StdSimplex ℝ (Fin (l + 1)),
      (StdSimplex.single (R := ℝ) (Fin.last l)).weights ⬝ᵥ
          (ladderGame l *ᵥ (StdSimplex.single (R := ℝ) (Fin.last l)).weights) ≤
        (StdSimplex.single (R := ℝ) (Fin.last l)).weights ⬝ᵥ (ladderGame l *ᵥ q'.weights)) ∧
    (∃ (X Y : ℕ → Finset (Fin (l + 1))) (p q : ℕ → StdSimplex ℝ (Fin (l + 1)))
      (a b : ℕ → Fin (l + 1)), X 0 = {0} ∧ Y 0 = {0} ∧
      (∀ k, IsRestrictedEquilibrium (ladderGame l) (X k) (Y k) (p k) (q k)) ∧
      (∀ k i, (ladderGame l *ᵥ (q k).weights) i ≤ (ladderGame l *ᵥ (q k).weights) (a k)) ∧
      (∀ k j, ((p k).weights ᵥ* ladderGame l) (b k) ≤ ((p k).weights ᵥ* ladderGame l) j) ∧
      (∀ k, X (k + 1) = insert (a k) (X k)) ∧ ∀ k, Y (k + 1) = insert (b k) (Y k)) ∧
    ∀ (X Y : ℕ → Finset (Fin (l + 1))) (p q : ℕ → StdSimplex ℝ (Fin (l + 1)))
      (a b : ℕ → Fin (l + 1)), X 0 = {0} → Y 0 = {0} →
      (∀ k, IsRestrictedEquilibrium (ladderGame l) (X k) (Y k) (p k) (q k)) →
      (∀ k i, (ladderGame l *ᵥ (q k).weights) i ≤ (ladderGame l *ᵥ (q k).weights) (a k)) →
      (∀ k j, ((p k).weights ᵥ* ladderGame l) (b k) ≤ ((p k).weights ᵥ* ladderGame l) j) →
      (∀ k, X (k + 1) = insert (a k) (X k)) → (∀ k, Y (k + 1) = insert (b k) (Y k)) →
      (∀ k ≤ l, X k = (univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ k) ∧
        Y k = univ.filter fun i : Fin (l + 1) ↦ (i : ℕ) ≤ k) ∧
      ∀ k < l, a k ∉ X k ∧ b k ∉ Y k :=
  ⟨ladder_saddle l, ladder_exists_run l,
    fun _ _ _ _ _ _ hX0 hY0 heq ha hb hX hY ↦ ladder_run hX0 hY0 heq ha hb hX hY⟩

end MathlibExt.GameTheory.DoubleOracle
