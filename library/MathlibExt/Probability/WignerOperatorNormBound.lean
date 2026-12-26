/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.WignerMatrix
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.StrongLaw
import MathlibExt.Analysis.FunctionalAnalysis.SchurTest
import MathlibExt.Probability.WignerSemicircle.MomentProduct
import MathlibExt.Probability.WignerSemicircle.SpectralMoments

/-!
# Strong Bai–Yin theorem, upper bound

For the Wigner matrices `M_n` of a real symmetric array whose entries `X i j` (`i ≤ j`) are
i.i.d. with mean `0`, variance `1` and finite fourth moment, almost surely `‖M_n‖ ≤ (2 + ε)√n`
for every `ε > 0` and all large `n` (`wigner_opNorm_le_two_add`).

## Proof

Fix `ε > 0`, set `L = n ^ (3 / 8)` and split `M_n` into three Wigner matrices.

* The entries truncated to `(-L, L]` (`ProbabilityTheory.truncation`) and recentred are
  independent, centred, of variance at most `1` and bounded by `2L`. The `2k`-th power of the
  norm of their Wigner matrix is at most the sum, over the closed walks of length `2k` on
  `{0, …, n - 1}`, of the products of the entries along the walk, which is the sum of the
  `2k`-th powers of the eigenvalues
  (`MathlibExt.Probability.WignerSemicircle.inv_mul_sum_eigenvalues_pow_eq_traceMoment`). The
  expectation of each product factorises over the edges of the walk
  (`MathlibExt.Probability.WignerSemicircle.integral_prod_eq_prod_integral_pow`), and the sum of
  the expectations is at most `n (2√n + (2k)² 2L)^(2k)`. With `k` of order `log n`, Markov's
  inequality and the Borel–Cantelli lemma bound the norm by `(2 + ε / 2)√n` for all large `n`,
  almost surely.
* The constant matrix of the means of the truncated entries has norm at most `E (X 0 0)⁴`, as
  `L³ ≥ n`, and so at most `ε√n / 4` for all large `n`.
* By the fourth moment, almost surely, for all large `n` every entry `X a b` with `a ≤ b < n` is
  at most `ε√n / 20` in absolute value and every row has at most four entries of absolute value
  at least `L`, so Schur's test
  (`MathlibExt.Analysis.FunctionalAnalysis.SchurTest.norm_toEuclideanCLM_le`) bounds the norm of
  the matrix of the parts of the entries that the truncation removes by `ε√n / 5`.

The bound on the expectations follows each closed walk step by step, as a path that returns to
its start: a step enters a new vertex, follows an open tree edge (an edge traversed only once so
far, by the step into its newer end), or is of a third kind. A weight with a potential on the
open tree edges pays for the steps along open tree edges that have several candidates, so the
three kinds cost `√n`, `√n` and `(2k)² 2L`. A walk that traverses some edge only once contributes
`0`.

## Implementation notes

`wigner_opNorm_le_two_add` keeps the full name it had in
`WantedExt/Probability/WignerOperatorNormWanted.lean`, so it lives in the namespace
`MathlibExt.Probability.WignerOperatorNormWanted`.
-/

public section

namespace MathlibExt.Probability.WignerOperatorNormWanted

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
  (wignerMatrix wignerMatrix_isHermitian)
open MathlibExt.Probability.WignerSemicircle
  (walkEdge walkEdges edgeMult walkEdge_fst_le_snd traceMoment integral_prod_eq_prod_integral_pow
    inv_mul_sum_eigenvalues_pow_eq_traceMoment)

open Finset

/-- The state reached while exploring a walk on `Fin n` step by step: the visited vertices, the
open tree edges (traversed once, the first time into a new vertex), the current vertex and the
number of steps that neither enter a new vertex nor close an open tree edge. -/
private structure WalkState (n : ℕ) where
  V : Finset (Fin n)
  O : Finset (Sym2 (Fin n))
  x : Fin n
  b : ℕ

/-- One step of the exploration, to `y`: a step to a new vertex adds it with the tree edge that
enters it, which is open; a step along an open tree edge closes it; any other step adds `1` to
`b`. -/
private def walkStep {n : ℕ} (σ : WalkState n) (y : Fin n) : WalkState n :=
  if y ∈ σ.V then
    if s(σ.x, y) ∈ σ.O then ⟨σ.V, σ.O.erase s(σ.x, y), y, σ.b⟩
    else ⟨σ.V, σ.O, y, σ.b + 1⟩
  else ⟨insert y σ.V, insert s(σ.x, y) σ.O, y, σ.b⟩

/-- The state reached by exploring the path `γ` step by step from `γ 0`. -/
private def walkState {n : ℕ} : (L : ℕ) → (Fin (L + 1) → Fin n) → WalkState n
  | 0, γ => ⟨{γ 0}, ∅, γ 0, 0⟩
  | L + 1, γ => walkStep (walkState L (Fin.init γ)) (γ (Fin.last (L + 1)))

/-- The number of edges of `O` at `y`. -/
private def odeg {n : ℕ} (O : Finset (Sym2 (Fin n))) (y : Fin n) : ℕ := #{e ∈ O | y ∈ e}

/-- The potential of the open tree edges `O` at the current vertex `x`: the sum over the
vertices `y` of `odeg O y - 2` (truncated at `0`), plus `1` if at least two of them meet at
`x`. -/
private def pot {n : ℕ} (O : Finset (Sym2 (Fin n))) (x : Fin n) : ℕ :=
  (∑ y, (odeg O y - 2)) + if 2 ≤ odeg O x then 1 else 0

/-- The weight `B ^ pot · K ^ b / r ^ #O` of a state. -/
private noncomputable def weight {n : ℕ} (r B K : ℝ) (σ : WalkState n) : ℝ :=
  B ^ pot σ.O σ.x * K ^ σ.b / r ^ #σ.O

private lemma odeg_insert {n : ℕ} {O : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∉ O)
    (y : Fin n) : odeg (insert e O) y = odeg O y + if y ∈ e then 1 else 0 := by
  unfold odeg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · rfl

private lemma odeg_erase {n : ℕ} {O : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ O)
    (y : Fin n) : odeg (O.erase e) y = odeg O y - if y ∈ e then 1 else 0 := by
  unfold odeg
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_of_mem (mem_filter.2 ⟨he, h⟩)]
  · rw [erase_eq_of_notMem (s := {e' ∈ O | y ∈ e'}) (a := e)
      (fun h' => h (mem_filter.1 h').2)]
    simp

private lemma sum_two_point {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (f g : Fin n → ℕ)
    (hfg : ∀ w, w ≠ x → w ≠ y → f w = g w) :
    (∑ w, f w) + g x + g y = (∑ w, g w) + f x + f y := by
  have hy : y ∈ (univ : Finset (Fin n)).erase x := mem_erase.2 ⟨hxy.symm, mem_univ y⟩
  rw [← add_sum_erase _ f (mem_univ x), ← add_sum_erase _ f hy,
    ← add_sum_erase _ g (mem_univ x), ← add_sum_erase _ g hy]
  have hrest : ∑ w ∈ ((univ : Finset (Fin n)).erase x).erase y, f w =
      ∑ w ∈ ((univ : Finset (Fin n)).erase x).erase y, g w := by
    apply sum_congr rfl
    intro w hw
    simp only [mem_erase] at hw
    exact hfg w hw.2.1 hw.1
  rw [hrest]
  ring

private lemma pot_insert {n : ℕ} {O : Finset (Sym2 (Fin n))} {x y : Fin n} (hxy : x ≠ y)
    (he : s(x, y) ∉ O) (hy : odeg O y = 0) : pot (insert s(x, y) O) y = pot O x := by
  have hd (w : Fin n) : odeg (insert s(x, y) O) w = odeg O w + if w = x ∨ w = y then 1 else 0 := by
    rw [odeg_insert he]
    simp [Sym2.mem_iff]
  have h2 := sum_two_point hxy (fun w => odeg (insert s(x, y) O) w - 2) (fun w => odeg O w - 2)
    (fun w hx hy' => by simp only [hd, hx, hy', or_self, ite_false, add_zero])
  have hdx : odeg (insert s(x, y) O) x = odeg O x + 1 := by rw [hd]; simp
  have hdy : odeg (insert s(x, y) O) y = 1 := by rw [hd, hy]; simp
  rw [hdx, hdy, hy] at h2
  unfold pot
  rw [hdy]
  split_ifs <;> omega

private lemma pot_erase {n : ℕ} {O : Finset (Sym2 (Fin n))} {x y : Fin n} (hxy : x ≠ y)
    (he : s(x, y) ∈ O) :
    pot (O.erase s(x, y)) y + (if 2 ≤ odeg O x then 1 else 0) ≤ pot O x := by
  have hd (w : Fin n) : odeg (O.erase s(x, y)) w = odeg O w - if w = x ∨ w = y then 1 else 0 := by
    rw [odeg_erase he]
    simp [Sym2.mem_iff]
  have h2 := sum_two_point hxy (fun w => odeg (O.erase s(x, y)) w - 2) (fun w => odeg O w - 2)
    (fun w hx hy' => by simp only [hd, hx, hy', or_self, ite_false, Nat.sub_zero])
  have hdx : odeg (O.erase s(x, y)) x = odeg O x - 1 := by rw [hd]; simp
  have hdy : odeg (O.erase s(x, y)) y = odeg O y - 1 := by rw [hd]; simp
  have hx1 : 1 ≤ odeg O x := card_pos.2 ⟨s(x, y), mem_filter.2 ⟨he, Sym2.mem_mk_left x y⟩⟩
  have hy1 : 1 ≤ odeg O y := card_pos.2 ⟨s(x, y), mem_filter.2 ⟨he, Sym2.mem_mk_right x y⟩⟩
  rw [hdx, hdy] at h2
  unfold pot
  rw [hdy]
  split_ifs <;> omega

private lemma pot_le_succ {n : ℕ} (O : Finset (Sym2 (Fin n))) (x y : Fin n) :
    pot O y ≤ pot O x + 1 := by
  unfold pot
  split_ifs <;> omega

private lemma weight_nonneg {n : ℕ} {r B K : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (σ : WalkState n) : 0 ≤ weight r B K σ := by
  unfold weight
  positivity

private lemma card_close_le {n : ℕ} (V : Finset (Fin n)) (O : Finset (Sym2 (Fin n))) (x : Fin n) :
    #{y | y ∈ V ∧ s(x, y) ∈ O} ≤ odeg O x := by
  unfold odeg
  apply card_le_card_of_injOn (fun y => s(x, y))
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hy.2, Sym2.mem_mk_left x y⟩
  · intro y _ z _ h
    exact Sym2.congr_right.1 h

private lemma walkStep_new {n : ℕ} (σ : WalkState n) {y : Fin n} (hy : y ∉ σ.V) :
    walkStep σ y = ⟨insert y σ.V, insert s(σ.x, y) σ.O, y, σ.b⟩ := by
  simp [walkStep, hy]

private lemma walkStep_close {n : ℕ} (σ : WalkState n) {y : Fin n} (hy : y ∈ σ.V)
    (he : s(σ.x, y) ∈ σ.O) : walkStep σ y = ⟨σ.V, σ.O.erase s(σ.x, y), y, σ.b⟩ := by
  simp [walkStep, hy, he]

private lemma walkStep_other {n : ℕ} (σ : WalkState n) {y : Fin n} (hy : y ∈ σ.V)
    (he : s(σ.x, y) ∉ σ.O) : walkStep σ y = ⟨σ.V, σ.O, y, σ.b + 1⟩ := by
  simp [walkStep, hy, he]

/-- One step of the exploration multiplies the total weight by at most `2r + B²K`: entering a
new vertex costs `n / r ≤ r`, closing an open tree edge costs `r` (a closing step with several
candidates lowers the potential), and any other step costs `B²K`. -/
private lemma sum_weight_walkStep {n : ℕ} (σ : WalkState n) {r B K : ℝ} (hr : 0 ≤ r)
    (hrn : (n : ℝ) ≤ r ^ 2) (hB : 1 ≤ B) (hK : 0 ≤ K) (hxV : σ.x ∈ σ.V)
    (hOV : ∀ e ∈ σ.O, ∀ y ∈ e, y ∈ σ.V) (hOd : ∀ e ∈ σ.O, ¬ e.IsDiag) (hOc : #σ.O < #σ.V)
    (hVB : (#σ.V : ℝ) ≤ B) :
    ∑ y, weight r B K (walkStep σ y) ≤ (2 * r + B ^ 2 * K) * weight r B K σ := by
  obtain ⟨V, O, x, b⟩ := σ
  dsimp only at hxV hOV hOd hOc hVB
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos x
  have hr0 : 0 < r := by nlinarith
  have hw0 : 0 ≤ weight r B K ⟨V, O, x, b⟩ := weight_nonneg hr (by linarith) hK _
  set w := weight r B K ⟨V, O, x, b⟩ with hw
  set p := pot O x - if 2 ≤ odeg O x then 1 else 0 with hp
  set q := B ^ p * K ^ b / r ^ #O with hq
  set N := #{y | y ∈ V ∧ s(x, y) ∈ O}
  have hterm : ∀ y, weight r B K (walkStep ⟨V, O, x, b⟩ y) ≤
      w / r + (if y ∈ V ∧ s(x, y) ∈ O then r * q else 0) + (if y ∈ V then B * K * w else 0) := by
    intro y
    have h2 : 0 ≤ w / r := div_nonneg hw0 hr0.le
    have h3 : 0 ≤ B * K * w := by positivity
    by_cases hyV : y ∈ V
    · by_cases hyO : s(x, y) ∈ O
      · have hpot := pot_erase (fun h => hOd _ hyO (Sym2.mk_isDiag_iff.2 h)) hyO
        have hO1 : 1 ≤ #O := card_pos.2 ⟨_, hyO⟩
        rw [walkStep_close ⟨V, O, x, b⟩ hyV hyO, ite_eq_left ⟨hyV, hyO⟩, ite_eq_left hyV]
        have h1 : weight r B K ⟨V, O.erase s(x, y), y, b⟩ ≤ r * q := by
          unfold weight
          dsimp only
          rw [card_erase_of_mem hyO, hq, show r ^ #O = r ^ (#O - 1) * r by
            rw [← pow_succ, Nat.sub_add_cancel hO1]]
          rw [show r * (B ^ p * K ^ b / (r ^ (#O - 1) * r)) = B ^ p * K ^ b / r ^ (#O - 1) by
            field_simp]
          gcongr
          omega
        linarith
      · rw [walkStep_other ⟨V, O, x, b⟩ hyV hyO, ite_eq_right (fun h => hyO h.2), ite_eq_left hyV]
        have h1 : weight r B K ⟨V, O, y, b + 1⟩ ≤ B * K * w := by
          rw [hw]
          unfold weight
          calc B ^ pot O y * K ^ (b + 1) / r ^ #O ≤ B ^ (pot O x + 1) * K ^ (b + 1) / r ^ #O := by
                gcongr
                exact pot_le_succ O x y
            _ = B * K * (B ^ pot O x * K ^ b / r ^ #O) := by ring
        linarith
    · have hyO : s(x, y) ∉ O := fun h => hyV (hOV _ h y (Sym2.mem_mk_right x y))
      have hdy : odeg O y = 0 := by
        unfold odeg
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e he hye => hyV (hOV e he y hye)
      rw [walkStep_new ⟨V, O, x, b⟩ hyV, ite_eq_right (fun h => hyV h.1), ite_eq_right hyV]
      have h1 : weight r B K ⟨insert y V, insert s(x, y) O, y, b⟩ = w / r := by
        rw [hw]
        unfold weight
        dsimp only
        rw [pot_insert (fun h : x = y => hyV (h ▸ hxV)) hyO hdy, card_insert_of_notMem hyO,
          pow_succ]
        field_simp
      linarith
  have hcount : (N : ℝ) * B ^ p ≤ B ^ pot O x := by
    have hc : N ≤ odeg O x := card_close_le V O x
    have hdO : odeg O x ≤ #O := card_filter_le _ _
    by_cases h2 : 2 ≤ odeg O x
    · have hpos : 1 ≤ pot O x := by
        unfold pot
        rw [ite_eq_left h2]
        omega
      have hp' : p + 1 = pot O x := by
        rw [hp, ite_eq_left h2]
        omega
      have hcB : (N : ℝ) ≤ B := le_trans (by exact_mod_cast hc.trans (hdO.trans hOc.le)) hVB
      rw [← hp', pow_succ, mul_comm (B ^ p)]
      gcongr
    · have hp' : p = pot O x := by
        rw [hp, ite_eq_right h2]
        omega
      have hc1 : (N : ℝ) ≤ 1 := by exact_mod_cast hc.trans (by omega)
      rw [hp']
      nlinarith [pow_pos (by linarith : (0 : ℝ) < B) (pot O x)]
  calc ∑ y, weight r B K (walkStep ⟨V, O, x, b⟩ y)
      ≤ ∑ y, (w / r + (if y ∈ V ∧ s(x, y) ∈ O then r * q else 0) +
          (if y ∈ V then B * K * w else 0)) := sum_le_sum fun y _ => hterm y
    _ = n * (w / r) + N * (r * q) + #V * (B * K * w) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, sum_ite_mem, univ_inter,
          sum_const, nsmul_eq_mul]
    _ ≤ r * w + r * w + B * (B * K * w) := by
        gcongr ?_ + ?_ + ?_
        · rw [mul_div_assoc', div_le_iff₀ hr0]
          nlinarith
        · rw [hw, hq]
          unfold weight
          calc (N : ℝ) * (r * (B ^ p * K ^ b / r ^ #O)) = r * ((N * B ^ p) * K ^ b / r ^ #O) := by
                ring
            _ ≤ r * (B ^ pot O x * K ^ b / r ^ #O) := by gcongr
        · exact mul_le_mul_of_nonneg_right hVB (by positivity)
    _ = (2 * r + B ^ 2 * K) * w := by ring

private lemma walkState_succ {n L : ℕ} (γ : Fin (L + 2) → Fin n) :
    walkState (L + 1) γ = walkStep (walkState L (Fin.init γ)) (γ (Fin.last (L + 1))) := rfl

private lemma walkState_x {n : ℕ} : ∀ (L : ℕ) (γ : Fin (L + 1) → Fin n),
    (walkState L γ).x = γ (Fin.last L)
  | 0, _ => rfl
  | L + 1, γ => by
    rw [walkState_succ]
    unfold walkStep
    split_ifs <;> rfl

/-- The invariants of the exploration: the current vertex and the ends of the open tree edges
are visited, no open tree edge is a loop, there are fewer open tree edges than visited vertices,
and at most `L + 1` vertices are visited after `L` steps. -/
private lemma walkState_inv {n : ℕ} : ∀ (L : ℕ) (γ : Fin (L + 1) → Fin n),
    (walkState L γ).x ∈ (walkState L γ).V ∧
    (∀ e ∈ (walkState L γ).O, ∀ y ∈ e, y ∈ (walkState L γ).V) ∧
    (∀ e ∈ (walkState L γ).O, ¬ e.IsDiag) ∧
    #(walkState L γ).O < #(walkState L γ).V ∧
    #(walkState L γ).V ≤ L + 1
  | 0, γ => by simp [walkState]
  | L + 1, γ => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := walkState_inv L (Fin.init γ)
    rw [walkState_succ]
    generalize walkState L (Fin.init γ) = σ at h1 h2 h3 h4 h5
    generalize γ (Fin.last (L + 1)) = y
    by_cases hyV : y ∈ σ.V
    · by_cases hyO : s(σ.x, y) ∈ σ.O
      · rw [walkStep_close σ hyV hyO]
        exact ⟨hyV, fun e he => h2 e (mem_of_mem_erase he),
          fun e he => h3 e (mem_of_mem_erase he), lt_of_le_of_lt card_erase_le h4,
          by dsimp only; omega⟩
      · rw [walkStep_other σ hyV hyO]
        exact ⟨hyV, h2, h3, h4, by dsimp only; omega⟩
    · have hyO : s(σ.x, y) ∉ σ.O := fun h => hyV (h2 _ h y (Sym2.mem_mk_right _ _))
      rw [walkStep_new σ hyV]
      refine ⟨mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
      · intro e he z hz
        rw [mem_insert] at he
        rcases he with rfl | he
        · rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact mem_insert_of_mem h1
          · exact mem_insert_self _ _
        · exact mem_insert_of_mem (h2 e he z hz)
      · intro e he
        rw [mem_insert] at he
        rcases he with rfl | he
        · rw [Sym2.mk_isDiag_iff]
          intro h
          exact hyV (h ▸ h1)
        · exact h3 e he
      · rw [card_insert_of_notMem hyO, card_insert_of_notMem hyV]
        omega
      · rw [card_insert_of_notMem hyV]
        omega

/-- The weights of the states reached by all the paths of length `L ≤ B` add up to at most
`n (2r + B²K)^L`. -/
private lemma sum_weight_walkState {n : ℕ} {r B K : ℝ} (hr : 0 ≤ r) (hrn : (n : ℝ) ≤ r ^ 2)
    (hB : 1 ≤ B) (hK : 0 ≤ K) (L : ℕ) (hLB : (L : ℝ) ≤ B) :
    ∑ γ : Fin (L + 1) → Fin n, weight r B K (walkState L γ) ≤ n * (2 * r + B ^ 2 * K) ^ L := by
  induction L with
  | zero =>
    have h (γ : Fin 1 → Fin n) : weight r B K (walkState 0 γ) = 1 := by
      have h0 (y : Fin n) : odeg (∅ : Finset (Sym2 (Fin n))) y = 0 := by
        unfold odeg
        rw [filter_empty, card_empty]
      simp [walkState, weight, pot, h0]
    simp [h]
  | succ L ih =>
    have ih := ih (by push_cast at hLB; linarith)
    rw [← (Fin.snocEquiv (fun _ => Fin n)).sum_comp]
    simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type, walkState_succ, Fin.init_snoc,
      Fin.snoc_last]
    rw [sum_comm]
    calc ∑ γ : Fin (L + 1) → Fin n, ∑ y, weight r B K (walkStep (walkState L γ) y)
        ≤ ∑ γ : Fin (L + 1) → Fin n, (2 * r + B ^ 2 * K) * weight r B K (walkState L γ) := by
          apply sum_le_sum
          intro γ _
          obtain ⟨h1, h2, h3, h4, h5⟩ := walkState_inv L γ
          apply sum_weight_walkStep _ hr hrn hB hK h1 h2 h3 h4
          calc (#(walkState L γ).V : ℝ) ≤ (L + 1 : ℕ) := by exact_mod_cast h5
            _ ≤ B := hLB
      _ = (2 * r + B ^ 2 * K) * ∑ γ : Fin (L + 1) → Fin n, weight r B K (walkState L γ) := by
          rw [mul_sum]
      _ ≤ (2 * r + B ^ 2 * K) * (n * (2 * r + B ^ 2 * K) ^ L) := by gcongr
      _ = n * (2 * r + B ^ 2 * K) ^ (L + 1) := by ring

/-- The edge `{γ s, γ (s + 1)}` of step `s` of the path `γ`. -/
private def pathEdge {n L : ℕ} (γ : Fin (L + 1) → Fin n) (s : Fin L) : Sym2 (Fin n) :=
  s(γ s.castSucc, γ s.succ)

/-- The number of steps of the path `γ` along the edge `e`. -/
private def pathMult {n L : ℕ} (γ : Fin (L + 1) → Fin n) (e : Sym2 (Fin n)) : ℕ :=
  ∑ s : Fin L, if pathEdge γ s = e then 1 else 0

private lemma pathMult_succ {n L : ℕ} (γ : Fin (L + 2) → Fin n) (e : Sym2 (Fin n)) :
    pathMult γ e = pathMult (Fin.init γ) e +
      if s(Fin.init γ (Fin.last L), γ (Fin.last (L + 1))) = e then 1 else 0 := by
  unfold pathMult
  rw [Fin.sum_univ_castSucc]
  congr 1

private lemma pathMult_eq_zero {n L : ℕ} (γ : Fin (L + 1) → Fin n) (V : Finset (Fin n))
    (hV : ∀ s, γ s ∈ V) {x y : Fin n} (hy : y ∉ V) : pathMult γ s(x, y) = 0 := by
  unfold pathMult
  apply sum_eq_zero
  intro s _
  refine ite_eq_right (fun h => ?_)
  apply hy
  have hmem : y ∈ pathEdge γ s := by
    rw [h]
    exact Sym2.mem_mk_right _ _
  unfold pathEdge at hmem
  rw [Sym2.mem_iff] at hmem
  rcases hmem with h' | h' <;> rw [h'] <;> exact hV _

/-- The exploration visits every vertex of the path, its open tree edges are traversed once, and
`L` steps plus the open tree edges number at most twice the edges traversed plus `b`. -/
private lemma walkState_mult {n : ℕ} : ∀ (L : ℕ) (γ : Fin (L + 1) → Fin n),
    (∀ s, γ s ∈ (walkState L γ).V) ∧
    (∀ e ∈ (walkState L γ).O, pathMult γ e = 1) ∧
    L + #(walkState L γ).O ≤ 2 * #{e | 0 < pathMult γ e} + (walkState L γ).b
  | 0, γ => by
    refine ⟨fun s => ?_, by simp [walkState], by simp [walkState]⟩
    obtain rfl := Fin.fin_one_eq_zero s
    simp [walkState]
  | L + 1, γ => by
    obtain ⟨h1, h2, h3⟩ := walkState_mult L (Fin.init γ)
    obtain ⟨-, i2, -, -, -⟩ := walkState_inv L (Fin.init γ)
    have hx := walkState_x L (Fin.init γ)
    have hm := pathMult_succ γ
    rw [← hx] at hm
    have hT : #{e | 0 < pathMult (Fin.init γ) e} ≤ #{e | 0 < pathMult γ e} := by
      apply card_le_card
      intro e
      simp only [mem_filter, mem_univ, true_and, hm]
      omega
    rw [walkState_succ]
    generalize walkState L (Fin.init γ) = σ at h1 h2 h3 i2 hm
    generalize hy : γ (Fin.last (L + 1)) = y at hm
    by_cases hyV : y ∈ σ.V
    · by_cases hyO : s(σ.x, y) ∈ σ.O
      · rw [walkStep_close σ hyV hyO]
        refine ⟨fun s => ?_, ?_, ?_⟩
        · induction s using Fin.lastCases with
          | last => rw [hy]; exact hyV
          | cast s => simpa [Fin.init] using h1 s
        · intro e he
          rw [mem_erase] at he
          rw [hm, h2 e he.2, ite_eq_right (fun h : s(σ.x, y) = e => he.1 h.symm)]
        · dsimp only
          rw [card_erase_of_mem hyO]
          have : 1 ≤ #σ.O := card_pos.2 ⟨_, hyO⟩
          omega
      · rw [walkStep_other σ hyV hyO]
        refine ⟨fun s => ?_, ?_, ?_⟩
        · induction s using Fin.lastCases with
          | last => rw [hy]; exact hyV
          | cast s => simpa [Fin.init] using h1 s
        · intro e he
          rw [hm, h2 e he, ite_eq_right (fun h : s(σ.x, y) = e => hyO (h ▸ he))]
        · dsimp only
          omega
    · have hyO : s(σ.x, y) ∉ σ.O := fun h => hyV (i2 _ h y (Sym2.mem_mk_right _ _))
      have hzero : pathMult (Fin.init γ) s(σ.x, y) = 0 := pathMult_eq_zero _ σ.V h1 hyV
      rw [walkStep_new σ hyV]
      refine ⟨fun s => ?_, ?_, ?_⟩
      · induction s using Fin.lastCases with
        | last => rw [hy]; exact mem_insert_self _ _
        | cast s => exact mem_insert_of_mem (by simpa [Fin.init] using h1 s)
      · intro e he
        rw [mem_insert] at he
        rcases he with rfl | he
        · rw [hm, hzero, ite_eq_left rfl]
        · have hne : s(σ.x, y) ≠ e := by
            rintro rfl
            exact hyV (i2 _ he y (Sym2.mem_mk_right _ _))
          rw [hm, h2 e he, ite_eq_right hne]
      · dsimp only
        have hT' : #{e | 0 < pathMult (Fin.init γ) e} + 1 ≤ #{e | 0 < pathMult γ e} := by
          have hins : insert s(σ.x, y) ({e | 0 < pathMult (Fin.init γ) e} : Finset (Sym2 (Fin n))) ⊆
              ({e | 0 < pathMult γ e} : Finset (Sym2 (Fin n))) := by
            intro e
            simp only [mem_insert, mem_filter, mem_univ, true_and, hm]
            rintro (rfl | h) <;> simp_all
          have hnot : s(σ.x, y) ∉ ({e | 0 < pathMult (Fin.init γ) e} : Finset (Sym2 (Fin n))) := by
            simp [hzero]
          have := card_le_card hins
          rw [card_insert_of_notMem hnot] at this
          exact this
        rw [card_insert_of_notMem hyO]
        omega

/-- The bound on the expected product of the entries along a path, given its multiplicities,
is at most the weight of the state the path reaches. -/
private lemma prod_mult_le_weight {n : ℕ} {r B K : ℝ} (hr : 0 ≤ r) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (L : ℕ) (γ : Fin (L + 1) → Fin n) :
    ∏ e, (if pathMult γ e = 1 then (0 : ℝ) else K ^ (pathMult γ e - 2)) ≤
      weight r B K (walkState L γ) := by
  obtain ⟨-, hO, hL⟩ := walkState_mult L γ
  by_cases h1 : ∃ e, pathMult γ e = 1
  · obtain ⟨e, he⟩ := h1
    rw [prod_eq_zero (mem_univ e) (by simp [he])]
    exact weight_nonneg hr (by linarith) (by linarith) _
  · simp only [not_exists] at h1
    have hO0 : (walkState L γ).O = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      exact h1 e (hO e he)
    have hsum : ∑ e, pathMult γ e = L := by
      unfold pathMult
      rw [sum_comm]
      simp
    have hkey' : ∑ e, (pathMult γ e - 2) + 2 * #{e | 0 < pathMult γ e} = ∑ e, pathMult γ e := by
      rw [card_filter, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      have := h1 e
      split_ifs <;> omega
    have hkey := hkey'.trans hsum
    rw [hO0, card_empty, add_zero] at hL
    rw [prod_congr rfl (fun e _ => ite_eq_right (h1 e)), prod_pow_eq_pow_sum]
    unfold weight
    rw [hO0, card_empty, pow_zero, div_one]
    calc K ^ (∑ e, (pathMult γ e - 2)) ≤ K ^ (walkState L γ).b := pow_le_pow_right₀ hK (by omega)
      _ ≤ B ^ pot ∅ (walkState L γ).x * K ^ (walkState L γ).b :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)

/-- The moments of a centred random variable of variance at most `1`, bounded by `K ≥ 1`:
`|E Y ^ m| ≤ K ^ (m - 2)`, and the first moment vanishes. -/
private lemma abs_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hmean : ∫ ω, Y ω ∂μ = 0)
    (hvar : ∫ ω, Y ω ^ 2 ∂μ ≤ 1) {K : ℝ} (hK : 1 ≤ K) (hbdd : ∀ ω, |Y ω| ≤ K) (m : ℕ) :
    |∫ ω, Y ω ^ m ∂μ| ≤ if m = 1 then 0 else K ^ (m - 2) := by
  rcases m with _ | _ | m
  · simp
  · simp [hmean]
  · rw [ite_eq_right (by omega), show m + 1 + 1 - 2 = m by omega]
    have hint2 : Integrable (fun ω => Y ω ^ 2) μ := by
      refine Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (K ^ 2)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2
    have hintm : Integrable (fun ω => |Y ω ^ (m + 1 + 1)|) μ := by
      refine Integrable.of_bound (hY.pow_const _).abs.aestronglyMeasurable (K ^ (m + 1 + 1))
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) _
    calc |∫ ω, Y ω ^ (m + 1 + 1) ∂μ| ≤ ∫ ω, |Y ω ^ (m + 1 + 1)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, K ^ m * Y ω ^ 2 ∂μ := by
          refine integral_mono hintm (hint2.const_mul _) fun ω => ?_
          dsimp only
          rw [abs_pow, show |Y ω| ^ (m + 1 + 1) = |Y ω| ^ m * |Y ω| ^ 2 by ring, sq_abs]
          gcongr
          exact hbdd ω
      _ = K ^ m * ∫ ω, Y ω ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ K ^ m * 1 := by gcongr
      _ = K ^ m := mul_one _

/-! ### Closed walks as closed paths -/

/-- The closed path `w 0, w 1, …, w (L - 1), w 0` of the closed walk `w : Fin L → Fin n`. -/
private def closePath {n L : ℕ} [NeZero L] (w : Fin L → Fin n) : Fin (L + 1) → Fin n :=
  Fin.snoc w (w 0)

private lemma closePath_castSucc {n L : ℕ} [NeZero L] (w : Fin L → Fin n) (s : Fin L) :
    closePath w s.castSucc = w s :=
  Fin.snoc_castSucc (α := fun _ => Fin n) _ _ _

private lemma closePath_succ {n L : ℕ} [NeZero L] (w : Fin L → Fin n) (s : Fin L) :
    closePath w s.succ = w (finRotate L s) := by
  have hrot : ((finRotate L s : Fin L) : ℕ) = ((s : ℕ) + 1) % L := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.lt_or_ge ((s : ℕ) + 1) L with hs | hs
  · rw [Nat.mod_eq_of_lt hs] at hrot
    rw [show s.succ = (finRotate L s).castSucc from
      Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, hrot]), closePath_castSucc]
  · have hL : (s : ℕ) + 1 = L := le_antisymm s.isLt hs
    rw [hL, Nat.mod_self] at hrot
    rw [show s.succ = Fin.last L from Fin.ext (by rw [Fin.val_succ, Fin.val_last, hL]),
      closePath, Fin.snoc_last]
    exact congrArg w (Fin.ext (by rw [hrot]; simp))

/-- The edge `{i, j}` written as the pair `(min i j, max i j)` of natural numbers, as
`walkEdge` writes the edges of a closed walk. -/
private def edgePair {n : ℕ} : Sym2 (Fin n) → ℕ × ℕ :=
  Sym2.lift ⟨fun i j => (min (i : ℕ) j, max (i : ℕ) j), fun _ _ => Prod.ext (min_comm _ _)
    (max_comm _ _)⟩

private lemma edgePair_injective {n : ℕ} : Function.Injective (edgePair (n := n)) := by
  intro e e'
  induction e using Sym2.ind with | mk i j => ?_
  induction e' using Sym2.ind with | mk i' j' => ?_
  intro h
  simp only [edgePair, Sym2.lift_mk, Prod.mk.injEq] at h
  rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

private lemma walkEdge_eq_edgePair {n L : ℕ} [NeZero L] (w : Fin L → Fin n) (s : Fin L) :
    walkEdge (fun t => (w t : ℕ)) s = edgePair (pathEdge (closePath w) s) := by
  simp only [walkEdge, pathEdge, edgePair, Sym2.lift_mk, closePath_castSucc, closePath_succ]

private lemma edgeMult_edgePair {n L : ℕ} [NeZero L] (w : Fin L → Fin n) (e : Sym2 (Fin n)) :
    edgeMult (fun t => (w t : ℕ)) (edgePair e) = pathMult (closePath w) e := by
  simp only [edgeMult, pathMult, walkEdge_eq_edgePair, edgePair_injective.eq_iff, card_filter]

/-- For `g` with `g 0 = 1`, the product of `g` of the multiplicities over the edges of a closed
walk is the product of `g` of the multiplicities in its closed path over all edges. -/
private lemma prod_walkEdges_eq {n L : ℕ} [NeZero L] (w : Fin L → Fin n) {g : ℕ → ℝ}
    (hg : g 0 = 1) :
    ∏ p ∈ walkEdges (fun t => (w t : ℕ)), g (edgeMult (fun t => (w t : ℕ)) p) =
      ∏ e, g (pathMult (closePath w) e) := by
  have himage : walkEdges (fun t => (w t : ℕ)) =
      (univ.image (pathEdge (closePath w))).image edgePair := by
    rw [image_image]
    exact image_congr fun s _ => walkEdge_eq_edgePair w s
  rw [himage, prod_image fun e _ e' _ h => edgePair_injective h]
  simp_rw [edgeMult_edgePair]
  refine prod_subset (subset_univ _) fun e _ he => ?_
  rw [show pathMult (closePath w) e = 0 from
    sum_eq_zero fun s _ => ite_eq_right fun h => he (mem_image.2 ⟨s, mem_univ s, h⟩), hg]

/-- A sum of nonnegative terms over the closed paths of the closed walks is at most the sum over
all paths. -/
private lemma sum_closePath_le {n L : ℕ} [NeZero L] (f : (Fin (L + 1) → Fin n) → ℝ)
    (hf : ∀ γ, 0 ≤ f γ) : ∑ w : Fin L → Fin n, f (closePath w) ≤ ∑ γ, f γ := by
  rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, sum_comm]
  exact sum_le_sum fun w _ =>
    single_le_sum (f := fun y => f (Fin.snocEquiv (fun _ => Fin n) (y, w))) (fun y _ => hf _)
      (mem_univ (w 0))

/-! ### The expected trace moment -/

private lemma integrable_prod_walk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (Y i j)) {K : ℝ}
    (hbdd : ∀ i j ω, |Y i j ω| ≤ K) {n L : ℕ} (w : Fin L → Fin n) :
    Integrable (fun ω => ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
      (walkEdge (fun s => (w s : ℕ)) u).2 ω) μ := by
  refine Integrable.of_bound ?_ (K ^ L) (ae_of_all _ fun ω => ?_)
  · exact (Finset.measurable_prod _ fun u _ => hmeas _ _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ u, |Y (walkEdge (fun s => (w s : ℕ)) u).1 (walkEdge (fun s => (w s : ℕ)) u).2 ω|
        ≤ ∏ _u : Fin L, K := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hbdd _ _ _
      _ = K ^ L := by simp

/-- **The moment bound.** Let the entries `Y i j` (`i ≤ j`) of an array be independent, centred
and of variance at most `1`, and let every entry be bounded by `K ≥ 1`. For `1 ≤ L ≤ B`, the
expected sum, over the closed walks of length `L` on `Fin n`, of the products of the entries
along the walk is at most `n (2√n + B²K)^L`. -/
private theorem integral_sum_walk_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (Y i j))
    (hind : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => Y ij.val.1 ij.val.2) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, Y i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, Y i j ω ^ 2 ∂μ ≤ 1) {K : ℝ} (hK : 1 ≤ K)
    (hbdd : ∀ i j ω, |Y i j ω| ≤ K) {B : ℝ} (hB : 1 ≤ B) (n L : ℕ) [NeZero L]
    (hLB : (L : ℝ) ≤ B) :
    ∫ ω, ∑ w : Fin L → Fin n, ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
        (walkEdge (fun s => (w s : ℕ)) u).2 ω ∂μ ≤
      n * (2 * √(n : ℝ) + B ^ 2 * K) ^ L := by
  rw [integral_finsetSum _ fun w _ => integrable_prod_walk hmeas hbdd w]
  calc ∑ w : Fin L → Fin n, ∫ ω, ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
        (walkEdge (fun s => (w s : ℕ)) u).2 ω ∂μ
      ≤ ∑ w : Fin L → Fin n, weight √(n : ℝ) B K (walkState L (closePath w)) := by
        refine sum_le_sum fun w _ => ?_
        rw [integral_prod_eq_prod_integral_pow μ Y hmeas hind _ (walkEdge_fst_le_snd _)]
        have hle (p : ℕ × ℕ) (hp : p ∈ walkEdges (fun s => (w s : ℕ))) : p.1 ≤ p.2 := by
          obtain ⟨u, -, rfl⟩ := mem_image.1 hp
          exact walkEdge_fst_le_snd _ u
        calc ∏ p ∈ walkEdges (fun s => (w s : ℕ)),
              ∫ ω, Y p.1 p.2 ω ^ edgeMult (fun s => (w s : ℕ)) p ∂μ
            ≤ |∏ p ∈ walkEdges (fun s => (w s : ℕ)),
                ∫ ω, Y p.1 p.2 ω ^ edgeMult (fun s => (w s : ℕ)) p ∂μ| := le_abs_self _
          _ = ∏ p ∈ walkEdges (fun s => (w s : ℕ)),
                |∫ ω, Y p.1 p.2 ω ^ edgeMult (fun s => (w s : ℕ)) p ∂μ| := abs_prod _ _
          _ ≤ ∏ p ∈ walkEdges (fun s => (w s : ℕ)),
                (if edgeMult (fun s => (w s : ℕ)) p = 1 then (0 : ℝ)
                  else K ^ (edgeMult (fun s => (w s : ℕ)) p - 2)) :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                abs_integral_pow_le (hmeas _ _) (hmean _ _ (hle p hp)) (hvar _ _ (hle p hp)) hK
                  (hbdd _ _) _
          _ = ∏ e, (if pathMult (closePath w) e = 1 then (0 : ℝ)
                else K ^ (pathMult (closePath w) e - 2)) :=
              prod_walkEdges_eq w (g := fun m => if m = 1 then (0 : ℝ) else K ^ (m - 2)) (by simp)
          _ ≤ weight √(n : ℝ) B K (walkState L (closePath w)) :=
              prod_mult_le_weight (Real.sqrt_nonneg _) hB hK L _
    _ ≤ ∑ γ : Fin (L + 1) → Fin n, weight √(n : ℝ) B K (walkState L γ) :=
        sum_closePath_le _ fun γ =>
          weight_nonneg (Real.sqrt_nonneg _) (by linarith) (by linarith) _
    _ ≤ n * (2 * √(n : ℝ) + B ^ 2 * K) ^ L :=
        sum_weight_walkState (Real.sqrt_nonneg _) (Real.sq_sqrt (Nat.cast_nonneg n)).ge hB
          (by linarith) L hLB

/-! ### Operator norms of Wigner matrices -/

open scoped Matrix.Norms.L2Operator in
/-- For `n, k ≥ 1`, the `2k`-th power of the operator norm of the Wigner matrix of `Y` is at most
the sum, over the closed walks of length `2k` on `Fin n`, of the products of the entries along
the walk: that sum is the sum of the `2k`-th powers of the eigenvalues. -/
private lemma norm_pow_le_sum_walk {Ω : Type*} (Y : ℕ → ℕ → Ω → ℝ) {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (ω : Ω) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix Y n ω)‖ ^ (2 * k) ≤
      ∑ w : Fin (2 * k) → Fin n, ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
        (walkEdge (fun s => (w s : ℕ)) u).2 ω := by
  set hA := wignerMatrix_isHermitian Y n ω
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix Y n ω)‖ =
      ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ := by
    rw [← Matrix.cstar_norm_def]
    calc
      ‖wignerMatrix Y n ω‖ = ‖((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ))
          hA.eigenvectorUnitary) (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))‖ :=
        congrArg norm hA.spectral_theorem
      _ = ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ := by
        rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
          CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
          Matrix.l2_opNorm_diagonal]
        rfl
  have hsum : ∑ i, hA.eigenvalues i ^ (2 * k) =
      ∑ w : Fin (2 * k) → Fin n, ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
        (walkEdge (fun s => (w s : ℕ)) u).2 ω := by
    have h := inv_mul_sum_eigenvalues_pow_eq_traceMoment Y n (by omega : 0 < 2 * k) ω
    rw [traceMoment] at h
    have h1 : (n : ℝ)⁻¹ * ∑ i, (hA.eigenvalues i / √(n : ℝ)) ^ (2 * k) =
        ((n : ℝ) * √(n : ℝ) ^ (2 * k))⁻¹ * ∑ i, hA.eigenvalues i ^ (2 * k) := by
      simp_rw [div_pow, ← Finset.sum_div]
      ring
    have hpos : (0 : ℝ) < n * √(n : ℝ) ^ (2 * k) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    exact mul_left_cancel₀ (inv_ne_zero hpos.ne') (h1.symm.trans h)
  rw [hnorm, ← hsum]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image univ (fun i => |hA.eigenvalues i|)
    univ_nonempty
  have hle : ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ ≤ |hA.eigenvalues i₀| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hi₀ i (mem_univ i)
  calc ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ ^ (2 * k) ≤ |hA.eigenvalues i₀| ^ (2 * k) := by
        gcongr
    _ = hA.eigenvalues i₀ ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ ∑ i, hA.eigenvalues i ^ (2 * k) := by
        apply single_le_sum (f := fun i => hA.eigenvalues i ^ (2 * k)) _ (mem_univ i₀)
        intro i _
        rw [pow_mul]
        positivity

/-- Schur's test for a Wigner matrix: if the absolute values of the entries of each row add up to
at most `R`, its operator norm is at most `R`. -/
private lemma norm_wignerMatrix_le {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {R : ℝ}
    (hR : 0 ≤ R) (hrow : ∀ i : Fin n, ∑ j : Fin n, |Z (min (i : ℕ) j) (max (i : ℕ) j) ω| ≤ R) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix Z n ω)‖ ≤ R := by
  have hrow' (i : Fin n) : ∑ j, ‖wignerMatrix Z n ω i j‖ ≤ R := by
    simpa only [wignerMatrix, Complex.norm_real, Real.norm_eq_abs] using hrow i
  have hcol' (j : Fin n) : ∑ i, ‖wignerMatrix Z n ω i j‖ ≤ R := by
    convert hrow' j using 2 with i
    simp only [wignerMatrix, min_comm (i : ℕ), max_comm (i : ℕ)]
  calc _ ≤ √(R * R) :=
        MathlibExt.Analysis.FunctionalAnalysis.SchurTest.norm_toEuclideanCLM_le _ hR hR hrow'
          hcol'
    _ = R := Real.sqrt_mul_self hR

/-- The Borel–Cantelli lemma for events whose probabilities are eventually bounded by a summable
sequence. -/
private lemma ae_eventually_notMem_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : ℕ → Set Ω} {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f)
    (hs : ∀ᶠ n in atTop, μ.real (s n) ≤ f n) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ s n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  let s' : ℕ → Set Ω := fun n => if N ≤ n then s n else ∅
  have hle : ∀ n, μ (s' n) ≤ ENNReal.ofReal (f n) := by
    intro n
    by_cases h : N ≤ n
    · simp only [s', h, ite_true]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hN n h)
    · simp [s', h]
  have hsum : ∑' n, μ (s' n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hNn
  simpa [s', hNn] using hn

private lemma tsum_ite_le_sq (z : ℝ) (hz : 0 ≤ z) :
    ∑' b : ℕ, (if (b : ℝ) + 1 < z then ENNReal.ofReal ((b : ℝ) + 1) else 0) ≤
      ENNReal.ofReal (z ^ 2) := by
  have h0 : ∀ b ∉ range ⌊z⌋₊,
      (if (b : ℝ) + 1 < z then ENNReal.ofReal ((b : ℝ) + 1) else 0) = 0 := by
    intro b hb
    rw [mem_range, not_lt] at hb
    refine ite_eq_right fun h => ?_
    have h1 := Nat.lt_floor_add_one z
    have h2 : (⌊z⌋₊ : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [tsum_eq_sum h0]
  calc ∑ b ∈ range ⌊z⌋₊, (if (b : ℝ) + 1 < z then ENNReal.ofReal ((b : ℝ) + 1) else 0)
      ≤ ∑ _b ∈ range ⌊z⌋₊, ENNReal.ofReal (⌊z⌋₊ : ℝ) := by
        apply sum_le_sum
        intro b hb
        split_ifs
        · apply ENNReal.ofReal_le_ofReal
          have := mem_range.1 hb
          exact_mod_cast this
        · exact zero_le
    _ = ENNReal.ofReal ((⌊z⌋₊ : ℝ) * ⌊z⌋₊) := by
        rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (z ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [sq]
        have := Nat.floor_le hz
        exact mul_le_mul this this (Nat.cast_nonneg _) hz

/-- By the fourth moment, almost surely, eventually every entry `X a b` with `a ≤ b < n` is at
most `δ√n` in absolute value. -/
private lemma ae_eventually_entry_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (X i j))
    (hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ)
    (h4 : Integrable (fun ω => X 0 0 ω ^ 4) μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ a b, a ≤ b → b < n → |X a b ω| ≤ δ * √(n : ℝ) := by
  let Z : Ω → ℝ := fun ω => X 0 0 ω ^ 2 / δ ^ 2
  have hZmeas : Measurable Z := ((hmeas 0 0).pow_const 2).div_const _
  have hZ2 : Integrable (fun ω => Z ω ^ 2) μ := by
    have : (fun ω => Z ω ^ 2) = fun ω => (1 / δ ^ 4) * X 0 0 ω ^ 4 := by
      ext ω
      simp only [Z]
      field_simp
    rw [this]
    exact h4.const_mul _
  let E : ℕ → Set Ω := fun b => ⋃ a ∈ range (b + 1), {ω | δ * √((b : ℝ) + 1) < |X a b ω|}
  have hkey (b : ℕ) (x : ℝ) : δ * √((b : ℝ) + 1) < |x| ↔ (b : ℝ) + 1 < x ^ 2 / δ ^ 2 := by
    rw [lt_div_iff₀ (by positivity), ← pow_lt_pow_iff_left₀ (by positivity) (abs_nonneg x)
      two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    constructor <;> intro h <;> linarith
  have hset (a b : ℕ) (hab : a ≤ b) :
      μ {ω | δ * √((b : ℝ) + 1) < |X a b ω|} = μ {ω | (b : ℝ) + 1 < Z ω} := by
    have h1 : {ω | δ * √((b : ℝ) + 1) < |X a b ω|} =
        X a b ⁻¹' {x | δ * √((b : ℝ) + 1) < |x|} := rfl
    rw [h1, (hiid a b hab).measure_mem_eq (measurableSet_lt measurable_const measurable_abs)]
    congr 1
    ext ω
    exact hkey b (X 0 0 ω)
  have hE : ∀ b, μ (E b) ≤ ENNReal.ofReal ((b : ℝ) + 1) * μ {ω | (b : ℝ) + 1 < Z ω} := by
    intro b
    calc μ (E b) ≤ ∑ a ∈ range (b + 1), μ {ω | δ * √((b : ℝ) + 1) < |X a b ω|} :=
          measure_biUnion_finset_le _ _
      _ = ∑ _a ∈ range (b + 1), μ {ω | (b : ℝ) + 1 < Z ω} :=
          sum_congr rfl fun a ha => hset a b (Nat.lt_succ_iff.1 (mem_range.1 ha))
      _ = ENNReal.ofReal ((b : ℝ) + 1) * μ {ω | (b : ℝ) + 1 < Z ω} := by
          rw [sum_const, card_range, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
  have hsum : ∑' b, μ (E b) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    have hlint : ∑' b : ℕ, ENNReal.ofReal ((b : ℝ) + 1) * μ {ω | (b : ℝ) + 1 < Z ω} =
        ∫⁻ ω, ∑' b : ℕ, (if (b : ℝ) + 1 < Z ω then ENNReal.ofReal ((b : ℝ) + 1) else 0) ∂μ := by
      rw [lintegral_tsum]
      · congr 1
        ext b
        rw [← lintegral_indicator_const (measurableSet_lt measurable_const hZmeas)]
        congr 1
      · intro b
        exact (Measurable.ite (measurableSet_lt measurable_const hZmeas) measurable_const
          measurable_const).aemeasurable
    rw [hlint]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ ω, Z ω ^ 2 ∂μ)) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hZ2 (ae_of_all _ fun ω => sq_nonneg _)]
    exact lintegral_mono fun ω => tsum_ite_le_sq (Z ω) (by positivity)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hω
  set C := ∑ a ∈ range b₀, ∑ b ∈ range b₀, |X a b ω|
  have hC : ∀ a b, a ≤ b → b < b₀ → |X a b ω| ≤ C := by
    intro a b hab hb
    calc |X a b ω| ≤ ∑ b' ∈ range b₀, |X a b' ω| :=
          single_le_sum (f := fun b' => |X a b' ω|) (fun _ _ => abs_nonneg _) (mem_range.2 hb)
      _ ≤ C := single_le_sum (f := fun a' => ∑ b' ∈ range b₀, |X a' b' ω|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.2 (lt_of_le_of_lt hab hb))
  have hev : ∀ᶠ n : ℕ in atTop, C ≤ δ * √(n : ℝ) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hδ).eventually_ge_atTop C
  filter_upwards [hev] with n hn a b hab hbn
  by_cases hb : b < b₀
  · exact (hC a b hab hb).trans hn
  · have hnot := hb₀ b (not_lt.1 hb)
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, mem_range, not_exists, not_lt] at hnot
    have h1 := hnot a (by omega)
    calc |X a b ω| ≤ δ * √((b : ℝ) + 1) := h1
      _ ≤ δ * √(n : ℝ) := by
          gcongr
          exact_mod_cast hbn

/-- Markov's inequality for the fourth moment. -/
private lemma measureReal_le_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (h4 : Integrable (fun ω => ξ ω ^ 4) μ) {c : ℝ}
    (hc : 0 < c) : μ.real {ω | c ≤ |ξ ω|} ≤ (∫ ω, ξ ω ^ 4 ∂μ) / c ^ 4 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) h4 (c ^ 4)
  have hsub : {ω | c ≤ |ξ ω|} ⊆ {ω | c ^ 4 ≤ ξ ω ^ 4} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (pow_le_pow_left₀ hc.le hω 4).trans_eq (Even.pow_abs (by decide) _)
  rw [le_div_iff₀ (by positivity)]
  calc μ.real {ω | c ≤ |ξ ω|} * c ^ 4 ≤ μ.real {ω | c ^ 4 ≤ ξ ω ^ 4} * c ^ 4 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) (by positivity)
    _ = c ^ 4 * μ.real {ω | c ^ 4 ≤ ξ ω ^ 4} := mul_comm _ _
    _ ≤ ∫ ω, ξ ω ^ 4 ∂μ := hm

/-- By independence and the fourth moment, almost surely, eventually every row of the `n × n`
matrix has at most four entries of absolute value at least `n ^ (3 / 8)`. -/
private lemma ae_eventually_row_count_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ)
    (h4 : Integrable (fun ω => X 0 0 ω ^ 4) μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      #{j : Fin n | (n : ℝ) ^ (3 / 8 : ℝ) ≤ |X (min (i : ℕ) j) (max (i : ℕ) j) ω|} ≤ 4 := by
  set C := ∫ ω, X 0 0 ω ^ 4 ∂μ
  have hC0 : 0 ≤ C := integral_nonneg fun ω => by positivity
  let A : (n : ℕ) → Fin n → Fin n → Set Ω := fun n i j =>
    {ω | (n : ℝ) ^ (3 / 8 : ℝ) ≤ |X (min (i : ℕ) j) (max (i : ℕ) j) ω|}
  let H : ℕ → Set Ω := fun n => {ω | ∃ i : Fin n, 5 ≤ #{j : Fin n | ω ∈ A n i j}}
  have hbound (n : ℕ) (hn : 1 ≤ n) : μ.real (H n) ≤ C ^ 5 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < (n : ℝ) ^ (3 / 8 : ℝ) := by positivity
    set p := μ.real {ω | (n : ℝ) ^ (3 / 8 : ℝ) ≤ |X 0 0 ω|}
    have hp : p ≤ C / ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 4 := measureReal_le_abs_le h4 hc
    have hsub : H n ⊆ ⋃ i ∈ (univ : Finset (Fin n)),
        ⋃ S ∈ powersetCard 5 (univ : Finset (Fin n)), ⋂ j ∈ S, A n i j := by
      rintro ω ⟨i, hi⟩
      obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hi
      simp only [Set.mem_iUnion, Set.mem_iInter, mem_powersetCard]
      exact ⟨i, mem_univ _, S, ⟨subset_univ _, hcard⟩, fun j hj => (mem_filter.1 (hS hj)).2⟩
    have hinter (i : Fin n) (S : Finset (Fin n)) : μ.real (⋂ j ∈ S, A n i j) = p ^ #S := by
      let g : Fin n → {q : ℕ × ℕ // q.1 ≤ q.2} :=
        fun j => ⟨(min (i : ℕ) j, max (i : ℕ) j), min_le_max⟩
      have hg : Function.Injective g := fun j j' h => by
        have h1 := congrArg (fun q => q.val.1) h
        have h2 := congrArg (fun q => q.val.2) h
        simp only [g] at h1 h2
        exact Fin.ext (by omega)
      rw [show (⋂ j ∈ S, A n i j) = ⋂ j ∈ S, (fun ij : {q : ℕ × ℕ // q.1 ≤ q.2} =>
          X ij.val.1 ij.val.2) (g j) ⁻¹' {x : ℝ | (n : ℝ) ^ (3 / 8 : ℝ) ≤ |x|} from rfl,
        measureReal_def, (hindep.precomp hg).measure_inter_preimage_eq_mul S
          (fun _ _ => measurableSet_le measurable_const measurable_abs), ENNReal.toReal_prod]
      refine (prod_congr rfl fun j _ => ?_).trans (prod_const _)
      change (μ (X (min (i : ℕ) j) (max (i : ℕ) j) ⁻¹'
        {x | (n : ℝ) ^ (3 / 8 : ℝ) ≤ |x|})).toReal = p
      rw [(hiid _ _ min_le_max).measure_mem_eq (measurableSet_le measurable_const measurable_abs)]
      rfl
    calc μ.real (H n) ≤ ∑ i ∈ (univ : Finset (Fin n)),
          ∑ S ∈ powersetCard 5 (univ : Finset (Fin n)), μ.real (⋂ j ∈ S, A n i j) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans
            ((measureReal_biUnion_finset_le _ _).trans
              (sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _))
      _ = n * (n.choose 5) * p ^ 5 := by
          rw [sum_congr rfl fun i _ => sum_congr rfl fun S hS => by
            rw [hinter, (mem_powersetCard.1 hS).2]]
          simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ n * n ^ 5 * (C / ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 4) ^ 5 := by
          gcongr
          exact_mod_cast Nat.choose_le_pow n 5
      _ = C ^ 5 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          have h15 : (((n : ℝ) ^ (3 / 8 : ℝ)) ^ 4) ^ 5 = (n : ℝ) ^ 6 * (n : ℝ) ^ (3 / 2 : ℝ) := by
            simp only [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
            norm_num
          rw [div_pow, h15]
          field_simp
  filter_upwards [ae_eventually_notMem_of_summable
    (fun n => mul_nonneg (pow_nonneg hC0 _) (by positivity))
    ((Real.summable_nat_rpow_inv.2 (by norm_num)).mul_left _)
    (eventually_atTop.2 ⟨1, hbound⟩)] with ω hω
  filter_upwards [hω] with n hn i
  simp only [H, Set.mem_ofPred_eq, not_exists, not_le] at hn
  exact Nat.lt_succ_iff.1 (hn i)

private lemma rpow_one_div_64_facts (n : ℕ) :
    ((n : ℝ) ^ (1 / 64 : ℝ)) ^ 64 = n ∧ √(n : ℝ) = ((n : ℝ) ^ (1 / 64 : ℝ)) ^ 32 ∧
      (n : ℝ) ^ (3 / 8 : ℝ) = ((n : ℝ) ^ (1 / 64 : ℝ)) ^ 24 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num

private lemma tendsto_rpow_one_div_64 :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 64 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The choice of moment order: with `k n` of order `log n`, the moment bound beats `n⁻²`. -/
private lemma exists_moment_order {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧ ∀ᶠ n : ℕ in atTop,
      (2 * (k n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (3 / 8 : ℝ)) ≤ ε / 4 * √(n : ℝ) ∧
      (n : ℝ) * ((2 + ε / 4) / (2 + ε / 2)) ^ (2 * k n) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  set ρ := (2 + ε / 4) / (2 + ε / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  set l := -Real.log ρ with hl
  have hl0 : 0 < l := by rw [hl, neg_pos]; exact Real.log_neg hρ0 hρ1
  set c := 3 / (2 * l) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun n => ⌈c * Real.log n⌉₊ + 1, fun n => Nat.le_add_left 1 _, ?_⟩
  set D := 64 * c + 2 with hD
  have hev1 : ∀ᶠ n : ℕ in atTop, 32 * D ^ 2 / ε ≤ ((n : ℝ) ^ (1 / 64 : ℝ)) ^ 6 :=
    ((tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp
      tendsto_rpow_one_div_64).eventually_ge_atTop _
  filter_upwards [hev1, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨h64, hsq, h38⟩ := rpow_one_div_64_facts n
  have hy1 : 1 ≤ (n : ℝ) ^ (1 / 64 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y, y = (n : ℝ) ^ (1 / 64 : ℝ) := ⟨_, rfl⟩
  rw [← hy] at h64 hsq h38 hn hy1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : Real.log n = 64 * Real.log y := by
    rw [← h64, Real.log_pow]
    push_cast
    ring
  have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈c * Real.log n⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : (k : ℝ) ≤ D * y := by
    have h1 : (⌈c * Real.log n⌉₊ : ℝ) < c * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (k : ℝ) = ⌈c * Real.log n⌉₊ + 1 := by rw [hk]; push_cast; ring
    have hcl : c * Real.log y ≤ c * y := mul_le_mul_of_nonneg_left hlogy hc0.le
    have h3 : D * y = 64 * (c * y) + 2 * y := by rw [hD]; ring
    have h4 : c * Real.log n = 64 * (c * Real.log y) := by rw [hlog]; ring
    linarith
  have hk2 : c * Real.log n ≤ k := by
    have := Nat.le_ceil (c * Real.log n)
    rw [hk]
    push_cast
    linarith
  constructor
  · rw [hsq, h38]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (2 * (k : ℝ)) ^ 2 * (2 * y ^ 24) ≤ (2 * (D * y)) ^ 2 * (2 * y ^ 24) := by gcongr
      _ = 8 * D ^ 2 * y ^ 26 := by ring
      _ ≤ ε / 4 * y ^ 32 := by
          have hy6 : 32 * D ^ 2 ≤ ε * y ^ 6 := by
            rw [div_le_iff₀ hε] at hn
            linarith
          calc 8 * D ^ 2 * y ^ 26 = (32 * D ^ 2) * y ^ 26 / 4 := by ring
            _ ≤ (ε * y ^ 6) * y ^ 26 / 4 := by gcongr
            _ = ε / 4 * y ^ 32 := by ring
  · have hexp : ρ ^ (2 * k) * (n : ℝ) ^ 3 ≤ 1 := by
      rw [← Real.exp_log hρ0, ← Real.exp_log hnpos, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, Real.exp_le_one_iff]
      have : (3 : ℝ) * Real.log n ≤ 2 * k * l := by
        calc (3 : ℝ) * Real.log n = 2 * (c * Real.log n) * l := by
              rw [hc]
              field_simp
          _ ≤ 2 * k * l := by gcongr
      push_cast
      rw [hl] at this
      linarith
    calc (n : ℝ) * ρ ^ (2 * k) = ρ ^ (2 * k) * (n : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
          field_simp
      _ ≤ 1 / (n : ℝ) ^ 2 := by gcongr
      _ = ((n : ℝ) ^ 2)⁻¹ := one_div _

private lemma measurable_truncation {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    (hY : Measurable Y) (L : ℝ) : Measurable (truncation Y L) :=
  (measurable_id.indicator measurableSet_Ioc).comp hY

private lemma abs_truncation_le {Ω : Type*} {L : ℝ} (hL : 0 ≤ L) (Y : Ω → ℝ) (ω : Ω) :
    |truncation Y L ω| ≤ L :=
  (abs_truncation_le_bound Y L ω).trans_eq (abs_of_nonneg hL)

/-- Outside the truncation window `(-L, L]` a value is at least `L` in absolute value, so the
part of `Y` that the truncation removes is at most `Y ^ 4 / L ^ 3`. -/
private lemma abs_sub_truncation_le {Ω : Type*} {L : ℝ} (hL : 0 < L) (Y : Ω → ℝ) (ω : Ω) :
    |Y ω - truncation Y L ω| ≤ Y ω ^ 4 / L ^ 3 := by
  simp only [truncation, Function.comp_apply, Set.indicator, id]
  split_ifs with h
  · rw [sub_self, abs_zero]
    positivity
  · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
    have hY : L ≤ |Y ω| := le_abs.2 (h.elim (fun h => Or.inr (by linarith)) fun h => Or.inl h.le)
    rw [sub_zero, le_div_iff₀ (by positivity)]
    calc |Y ω| * L ^ 3 ≤ |Y ω| * |Y ω| ^ 3 := by gcongr
      _ = Y ω ^ 4 := by rw [← pow_succ', Even.pow_abs (by decide)]

private lemma abs_integral_truncation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {L : ℝ} (hL : 0 ≤ L) :
    |∫ ω, truncation Y L ω ∂μ| ≤ L := by
  calc |∫ ω, truncation Y L ω ∂μ| ≤ ∫ ω, |truncation Y L ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, L ∂μ :=
        integral_mono hY.aestronglyMeasurable.integrable_truncation.abs (integrable_const L)
          fun ω => abs_truncation_le hL Y ω
    _ = L := by simp

/-- Recentring the truncation at its mean `m` does not increase the second moment. -/
private lemma integral_truncation_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ) {L : ℝ} (hL : 0 ≤ L) {m : ℝ}
    (hm : ∫ ω, truncation Y L ω ∂μ = m) :
    ∫ ω, (truncation Y L ω - m) ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  have hT : Integrable (truncation Y L) μ := hY.aestronglyMeasurable.integrable_truncation
  have hT2 : Integrable (fun ω => truncation Y L ω ^ 2) μ := by
    refine Integrable.of_bound ((measurable_truncation hY L).pow_const 2).aestronglyMeasurable
      (L ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le hL Y ω) 2
  have hexp : ∫ ω, (truncation Y L ω - m) ^ 2 ∂μ = ∫ ω, truncation Y L ω ^ 2 ∂μ - m ^ 2 := by
    have : (fun ω => (truncation Y L ω - m) ^ 2) =
        fun ω => (truncation Y L ω ^ 2 + m ^ 2) - 2 * m * truncation Y L ω := by
      ext ω
      ring
    have h1 : Integrable (fun ω => truncation Y L ω ^ 2 + m ^ 2) μ :=
      hT2.add (integrable_const _)
    have h2 : Integrable (fun ω => 2 * m * truncation Y L ω) μ := hT.const_mul _
    rw [this, integral_sub h1 h2, integral_add hT2 (integrable_const _), integral_const_mul, hm,
      integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [hexp]
  have : ∫ ω, truncation Y L ω ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ :=
    integral_mono hT2 hY2 fun ω => sq_le_sq.2 (abs_truncation_le_abs_self Y L ω)
  nlinarith [sq_nonneg m]

/-- The part of the entries outside the truncation window: Schur's test with at most four nonzero
entries in each row, each at most `δ√n`. -/
private lemma norm_wignerMatrix_tail_le {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {L δ : ℝ} (hδ : 0 ≤ δ) (hbig : ∀ a b, a ≤ b → b < n → |X a b ω| ≤ δ * √(n : ℝ))
    (hrow : ∀ i : Fin n, #{j : Fin n | L ≤ |X (min (i : ℕ) j) (max (i : ℕ) j) ω|} ≤ 4) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (wignerMatrix (fun a b ω => X a b ω - truncation (X a b) L ω) n ω)‖ ≤
        4 * δ * √(n : ℝ) := by
  refine norm_wignerMatrix_le _ n ω (by positivity) fun i => ?_
  calc _ ≤ ∑ j : Fin n,
        (if L ≤ |X (min (i : ℕ) j) (max (i : ℕ) j) ω| then δ * √(n : ℝ) else 0) := by
        refine sum_le_sum fun j _ => ?_
        simp only [truncation, Function.comp_apply, Set.indicator, id]
        split_ifs with h1 h2 h2
        · rw [sub_self, abs_zero]
          positivity
        · rw [sub_self, abs_zero]
        · rw [sub_zero]
          exact hbig _ _ min_le_max (max_lt i.2 j.2)
        · exact absurd (Set.mem_Ioc.2 ⟨(abs_lt.1 (not_le.1 h2)).1, (abs_lt.1 (not_le.1 h2)).2.le⟩)
            h1
    _ = #{j : Fin n | L ≤ |X (min (i : ℕ) j) (max (i : ℕ) j) ω|} * (δ * √(n : ℝ)) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ 4 * (δ * √(n : ℝ)) := by
        gcongr
        exact_mod_cast hrow i
    _ = 4 * δ * √(n : ℝ) := by ring

private lemma norm_wignerMatrix_const_le {Ω : Type*} (n : ℕ) (ω : Ω) (m : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (wignerMatrix (fun _ _ (_ : Ω) => m) n ω)‖ ≤ n * |m| :=
  norm_wignerMatrix_le _ n ω (by positivity) fun _ => by simp

/-- The entries truncated to `(-n ^ (3 / 8), n ^ (3 / 8)]` and recentred. -/
private noncomputable def truncArray {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) : ℕ → ℕ → Ω → ℝ :=
  fun a b ω => truncation (X a b) ((n : ℝ) ^ (3 / 8 : ℝ)) ω -
    ∫ ω', truncation (X 0 0) ((n : ℝ) ^ (3 / 8 : ℝ)) ω' ∂μ

/-- Markov's inequality for the `2k`-th moment of the norm of the truncated part. -/
private lemma measureReal_norm_truncArray_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c < ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (wignerMatrix (truncArray μ X n) n ω)‖} ≤
      n * (2 * √(n : ℝ) + (2 * (k : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (3 / 8 : ℝ))) ^ (2 * k) /
        c ^ (2 * k) := by
  have hL1 : 1 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  set L := (n : ℝ) ^ (3 / 8 : ℝ)
  set m := ∫ ω', truncation (X 0 0) L ω' ∂μ
  set Y := truncArray μ X n with hY
  have hYapply (a b : ℕ) (ω : Ω) : Y a b ω = truncation (X a b) L ω - m := rfl
  have hint (i j : ℕ) (hij : i ≤ j) : ∫ ω, truncation (X i j) L ω ∂μ = m :=
    (hiid _ _ hij).truncation.integral_eq
  have hYmeas (i j : ℕ) : Measurable (Y i j) :=
    (measurable_truncation (hmeas _ _) L).sub_const m
  have hYind : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => Y ij.val.1 ij.val.2) μ :=
    hindep.comp (fun _ x => Set.indicator (Set.Ioc (-L) L) id x - m) fun _ =>
      (measurable_id.indicator measurableSet_Ioc).sub_const m
  have hYmean (i j : ℕ) (hij : i ≤ j) : ∫ ω, Y i j ω ∂μ = 0 := by
    simp only [hYapply]
    rw [integral_sub (hmeas _ _).aestronglyMeasurable.integrable_truncation (integrable_const m),
      hint i j hij, integral_const]
    simp
  have hYvar (i j : ℕ) (hij : i ≤ j) : ∫ ω, Y i j ω ^ 2 ∂μ ≤ 1 :=
    (integral_truncation_sub_sq_le (hmeas _ _) (hsq _ _ hij) (by linarith)
      (hint i j hij)).trans_eq (hvar _ _ hij)
  have hm_le : |m| ≤ L := abs_integral_truncation_le (hmeas 0 0) (by linarith)
  have hYbdd (i j : ℕ) (ω : Ω) : |Y i j ω| ≤ 2 * L := by
    rw [hYapply]
    linarith [abs_sub (truncation (X i j) L ω) m,
      abs_truncation_le (by linarith : (0 : ℝ) ≤ L) (X i j) ω]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : NeZero (2 * k) := ⟨by omega⟩
  have hmom := integral_sum_walk_le μ Y hYmeas hYind hYmean hYvar (K := 2 * L) (by linarith)
    hYbdd (B := 2 * (k : ℝ)) (by linarith) n (2 * k) (by push_cast; exact le_rfl)
  have hnorm (ω : Ω) := norm_pow_le_sum_walk Y (by omega : 0 < n) hk ω
  calc μ.real {ω | c < ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix Y n ω)‖}
      ≤ μ.real {ω | c ^ (2 * k) ≤ ∑ w : Fin (2 * k) → Fin n,
          ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1 (walkEdge (fun s => (w s : ℕ)) u).2 ω} :=
        measureReal_mono (fun ω hω => (pow_le_pow_left₀ hc.le (le_of_lt hω) _).trans (hnorm ω))
          (measure_ne_top _ _)
    _ ≤ (∫ ω, ∑ w : Fin (2 * k) → Fin n, ∏ u, Y (walkEdge (fun s => (w s : ℕ)) u).1
          (walkEdge (fun s => (w s : ℕ)) u).2 ω ∂μ) / c ^ (2 * k) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω => (pow_nonneg (norm_nonneg _) _).trans (hnorm ω))
          (integrable_finsetSum _ fun w _ => integrable_prod_walk hYmeas hYbdd w) _
    _ ≤ _ := by gcongr

/-- Almost surely, eventually the norm of the truncated part is at most `(2 + ε / 2)√n`. -/
private lemma ae_eventually_norm_truncArray_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix (truncArray μ X n) n ω)‖ ≤
        (2 + ε / 2) * √(n : ℝ) := by
  obtain ⟨k, hk1, hk⟩ := exists_moment_order hε
  have hbound : ∀ᶠ n : ℕ in atTop,
      μ.real {ω | (2 + ε / 2) * √(n : ℝ) < ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (wignerMatrix (truncArray μ X n) n ω)‖} ≤ ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hk, eventually_ge_atTop 1] with n hkn hn1
    have hsqrt : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    refine (measureReal_norm_truncArray_le hmeas hindep hiid hsq hvar hn1 (hk1 n)
      (by positivity)).trans ?_
    calc (n : ℝ) * (2 * √(n : ℝ) + (2 * (k n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (3 / 8 : ℝ))) ^ (2 * k n) /
          ((2 + ε / 2) * √(n : ℝ)) ^ (2 * k n)
        ≤ n * ((2 + ε / 4) * √(n : ℝ)) ^ (2 * k n) / ((2 + ε / 2) * √(n : ℝ)) ^ (2 * k n) := by
          gcongr
          linarith [hkn.1]
      _ = (n : ℝ) * ((2 + ε / 4) / (2 + ε / 2)) ^ (2 * k n) := by
          rw [mul_pow, mul_pow, div_pow]
          field_simp
      _ ≤ ((n : ℝ) ^ 2)⁻¹ := hkn.2
  filter_upwards [ae_eventually_notMem_of_summable (fun n => by positivity)
    (Real.summable_nat_pow_inv.2 one_lt_two) hbound] with ω hω
  filter_upwards [hω] with n hn
  simpa using hn

/-- The mean of the truncation of a centred variable is at most `E Y⁴ / L³`. -/
private lemma abs_integral_truncation_le_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY1 : Integrable Y μ)
    (hY0 : ∫ ω, Y ω ∂μ = 0) (hY4 : Integrable (fun ω => Y ω ^ 4) μ) {L : ℝ} (hL : 0 < L) :
    |∫ ω, truncation Y L ω ∂μ| ≤ (∫ ω, Y ω ^ 4 ∂μ) / L ^ 3 := by
  have hT : Integrable (truncation Y L) μ := hY.aestronglyMeasurable.integrable_truncation
  have h : ∫ ω, truncation Y L ω ∂μ = -∫ ω, (Y ω - truncation Y L ω) ∂μ := by
    rw [integral_sub hY1 hT, hY0]
    ring
  rw [h, abs_neg]
  calc |∫ ω, (Y ω - truncation Y L ω) ∂μ| ≤ ∫ ω, |Y ω - truncation Y L ω| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, Y ω ^ 4 / L ^ 3 ∂μ :=
        integral_mono (hY1.sub hT).abs (hY4.div_const _) fun ω => abs_sub_truncation_le hL Y ω
    _ = (∫ ω, Y ω ^ 4 ∂μ) / L ^ 3 := integral_div _ _

private lemma eventually_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (hY1 : Integrable Y μ)
    (hY0 : ∫ ω, Y ω ∂μ = 0) (hY4 : Integrable (fun ω => Y ω ^ 4) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |∫ ω, truncation Y ((n : ℝ) ^ (3 / 8 : ℝ)) ω ∂μ| ≤ ε / 4 * √(n : ℝ) := by
  set C := ∫ ω, Y ω ^ 4 ∂μ
  have hC0 : 0 ≤ C := integral_nonneg fun ω => by positivity
  have hev : ∀ᶠ n : ℕ in atTop, C ≤ ε / 4 * √(n : ℝ) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)).eventually_ge_atTop C
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨h64, -, h38⟩ := rpow_one_div_64_facts n
  have hy1 : 1 ≤ (n : ℝ) ^ (1 / 64 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hL : 0 < (n : ℝ) ^ (3 / 8 : ℝ) := by positivity
  have hm := abs_integral_truncation_le_moment hY hY1 hY0 hY4 hL
  have hnL : (n : ℝ) ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 3 := by
    rw [h38, ← pow_mul]
    conv_lhs => rw [← h64]
    exact pow_le_pow_right₀ hy1 (by norm_num)
  calc (n : ℝ) * |∫ ω, truncation Y ((n : ℝ) ^ (3 / 8 : ℝ)) ω ∂μ|
      ≤ (n : ℝ) * (C / ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 3) := by gcongr
    _ ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 3 * (C / ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 3) := by gcongr
    _ = C := by field_simp
    _ ≤ ε / 4 * √(n : ℝ) := hn

/-- The theorem for a fixed `ε > 0`. -/
private lemma ae_eventually_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ)
    (hint : Integrable (X 0 0) μ) (hmean : ∫ ω, X 0 0 ω ∂μ = 0)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (h4 : Integrable (fun ω => X 0 0 ω ^ 4) μ)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ ≤
        (2 + ε) * √(n : ℝ) := by
  filter_upwards [ae_eventually_norm_truncArray_le hmeas hindep hiid hsq hvar hε,
    ae_eventually_entry_le hmeas hiid h4 (δ := ε / 20) (by positivity),
    ae_eventually_row_count_le hindep hiid h4] with ω hAω hG1ω hG2ω
  filter_upwards [hAω, hG1ω, hG2ω, eventually_mean_le (hmeas 0 0) hint hmean h4 hε]
    with n hAn hG1n hG2n hDn
  set L := (n : ℝ) ^ (3 / 8 : ℝ)
  set m := ∫ ω', truncation (X 0 0) L ω' ∂μ
  have hdecomp : wignerMatrix X n ω = wignerMatrix (truncArray μ X n) n ω +
      wignerMatrix (fun _ _ (_ : Ω) => m) n ω +
      wignerMatrix (fun a b ω => X a b ω - truncation (X a b) L ω) n ω := by
    ext i j
    simp only [wignerMatrix, truncArray, Matrix.add_apply]
    push_cast
    ring
  rw [hdecomp, map_add, map_add]
  calc _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix (truncArray μ X n) n ω)‖ +
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix (fun _ _ (_ : Ω) => m) n ω)‖ +
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (wignerMatrix (fun a b ω => X a b ω - truncation (X a b) L ω) n ω)‖ := norm_add₃_le
    _ ≤ (2 + ε / 2) * √(n : ℝ) + ε / 4 * √(n : ℝ) + 4 * (ε / 20) * √(n : ℝ) :=
        add_le_add_three hAn ((norm_wignerMatrix_const_le n ω m).trans hDn)
          (norm_wignerMatrix_tail_le X n ω (by positivity) hG1n hG2n)
    _ ≤ (2 + ε) * √(n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- **Strong Bai–Yin theorem, upper bound** (Tao, *Topics in Random Matrix Theory*,
Theorem 2.3.24; Bai and Yin 1988). Let the entries `X i j` (`i ≤ j`) of a real symmetric array
be i.i.d. with mean `0`, variance `1` and finite fourth moment. Then almost surely, for every
`ε > 0`, the `n × n` Wigner matrices satisfy `‖M_n‖ ≤ (2 + ε)√n` for all large `n`, that is
`limsup ‖M_n‖ / √n ≤ 2`. -/
theorem wigner_opNorm_le_two_add
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ)
    (_hX_meas : ∀ i j, Measurable (X i j))
    (_hX_indep : iIndepFun
      (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hX_iid : ∀ i j i' j', i ≤ j → i' ≤ j' →
      ProbabilityTheory.IdentDistrib (X i j) (X i' j') μ μ)
    (_hX_int : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (_hX_sq_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (_hX_four_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 4) μ)
    (_hX_mean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (_hX_var : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ ≤ (2 + ε) * √n := by
  have hiid : ∀ i j, i ≤ j → IdentDistrib (X i j) (X 0 0) μ μ :=
    fun i j h => _hX_iid i j 0 0 h le_rfl
  have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ ≤
        (2 + 1 / ((m : ℝ) + 1)) * √(n : ℝ) :=
    ae_all_iff.2 fun m => ae_eventually_norm_le _hX_meas _hX_indep hiid (_hX_int 0 0 le_rfl)
      (_hX_mean 0 0 le_rfl) _hX_sq_int (_hX_four_int 0 0 le_rfl) _hX_var (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with n hn
  calc _ ≤ (2 + 1 / ((m : ℝ) + 1)) * √(n : ℝ) := hn
    _ ≤ (2 + ε) * √(n : ℝ) := by gcongr

end MathlibExt.Probability.WignerOperatorNormWanted
