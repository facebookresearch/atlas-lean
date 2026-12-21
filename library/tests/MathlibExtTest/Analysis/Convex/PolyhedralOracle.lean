/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.PolyhedralOracle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Exact and approximate geometric oracle contracts on small rational instances -/

namespace PolyhedralOracleTest

open MathlibExt.Analysis.Convex.ConvexOracle Set Metric
open scoped RealInnerProductSpace

local notation "QVec" => (fun n : ℕ ↦ Fin n → ℚ)
local notation "Space" => (fun n : ℕ ↦ EuclideanSpace ℝ (Fin n))

private def full (n : ℕ) (pos : 0 < n) : WellDescribed n where
  carrier := univ
  facetBits := n + 1
  posDim := pos
  dim_le := le_rfl
  description := ⟨[], by simp⟩

private def e₁ : QVec 2 := ![1, 0]
private def e₂ : QVec 2 := ![0, 1]
private noncomputable def half := (full 2 (by decide)).above e₁ (-1 / 3)
private noncomputable def line := half.above (-e₁) (1 / 3)

private theorem first (x : Space 2) : ⟪point e₁, x⟫ = x.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, point, e₁, Fin.sum_univ_two]
private theorem minus_first (x : Space 2) : ⟪point (-e₁), x⟫ = -x.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, point, e₁, Fin.sum_univ_two]
private theorem second (x : Space 2) : ⟪point e₂, x⟫ = x.ofLp 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, point, e₂, Fin.sum_univ_two]
private theorem on_line (x : Space 2) : x ∈ line.carrier ↔ x.ofLp 0 = -1 / 3 := by
  change ((x ∈ (Set.univ : Set (Space 2)) ∧ _) ∧ _) ↔ _
  rw [first, minus_first]; norm_num; constructor
  · rintro ⟨h, k⟩; linarith
  · intro eq; constructor <;> linarith

-- A whole affine line, with negative first coordinate, has no vertices. It has both
-- a rational maximizer for a constant objective and an increasing rational recession ray
-- for a different objective. A ray is not itself required to lie on the affine line.
private def base : QVec 2 := ![-1 / 3, 0]
private theorem base_mem : point base ∈ line.carrier := (on_line _).mpr (by norm_num [point, base])
example : (Query.optimize line e₁).Accepts (.maximizer base) ∧
    (Query.optimize line e₂).Accepts (.ray e₂) ∧ point e₂ ∉ line.carrier := by
  refine ⟨⟨base_mem, fun x hx ↦ ?_⟩, ⟨⟨_, base_mem⟩, ?_, ?_⟩, ?_⟩
  · rw [first, first, (on_line _).mp hx, (on_line _).mp base_mem]
  · rw [second]; norm_num [e₂, point]
  · intro x hx t _; rw [on_line]
    simp [PiLp.add_apply, PiLp.smul_apply, point, e₂, (on_line _).mp hx]
  · rw [on_line]; norm_num [point, e₂]

-- Contradictory rows return emptiness, not a vacuous certificate of unboundedness.
example : let K := line.above e₁ 0
    (Query.optimize K e₂).Accepts .empty ∧ ¬ (Query.optimize K e₂).Accepts (.ray e₂) := by
  intro K
  have empty : K.carrier = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
    obtain ⟨mem, pos⟩ := hx; have eq := (on_line x).mp mem
    rw [first] at pos; norm_num at pos; linarith
  exact ⟨empty, fun h ↦ h.1.ne_empty empty⟩

-- Whole-row length, unlike a bound on each individual coefficient, sees the two entries
-- and right-hand side; the cut scan returns the first violated normal, not the last.
example : vecBits e₁ + ratBits 3 > ratBits 3 ∧
    separateRows (![2, 2] : QVec 2) [(e₁, 0), (e₂, 0)] = some e₁ ∧
    separateRows (![0, 2] : QVec 2) [(e₁, 0), (e₂, 0)] = some e₂ ∧
    separateRows (![0, 0] : QVec 2) [(e₁, 0), (e₂, 0)] = none := by
  refine ⟨by decide, ?_⟩
  norm_num [separateRows, e₁, e₂, dotProduct, Fin.sum_univ_two]

private def scalar (x : ℝ) : Space 1 := WithLp.toLp 2 (fun _ ↦ x)
private theorem distance (a b : Space 1) : dist a b = |a.ofLp 0 - b.ofLp 0| := by
  simp [dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private theorem score (x : Space 1) : ⟪point (fun _ ↦ 1 : QVec 1), x⟫ = x.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, point]
private noncomputable def interval : CenteredBody 1 where
  body := ⟨closedBall (scalar 1) 1, convex_closedBall .., isCompact_closedBall ..,
    ⟨_, mem_closedBall_self (by norm_num)⟩⟩
  center := fun _ ↦ 1
  r := 1
  R := 2
  r_pos := by norm_num
  R_pos := by norm_num
  inner_ball := by change closedBall _ _ ⊆ closedBall _ _; norm_num [scalar, point]
  outer_ball := by
    intro x hx; have h : dist x (scalar 1) ≤ 1 := hx
    change dist x 0 ≤ ((2 : ℚ) : ℝ)
    rw [distance] at h ⊢; simp [scalar] at h; norm_num
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h]))

private theorem eroded_score {x : Space 1}
    (hx : x ∈ erosion (interval.body : Set (Space 1)) (1 / 2)) :
    x.ofLp 0 ≤ 3 / 2 := by
  let y := scalar (x.ofLp 0 + 1 / 2)
  have close : y ∈ closedBall x (1 / 2) := by
    rw [mem_closedBall, distance]; dsimp [y, scalar]; norm_num
  have h : dist y (scalar 1) ≤ 1 := hx close
  rw [distance] at h; dsimp [scalar, y] at h; linarith [le_abs_self (x.ofLp 0 + 1 / 2 - 1)]

-- With K=[0,2], r=1, delta=1/2, objective +1: the theorem's score interval is [1,5/2].
-- Both endpoints really are accepted. The upper endpoint lies strictly outside K and both
-- membership oracle replies at it are valid.
example : let δ : ℚ := 1 / 2
    let c : QVec 1 := fun _ ↦ 1
    let out : QVec 1 := fun _ ↦ 5 / 2
    let opt := Query.weakOpt interval c δ (by norm_num)
    let mem := Query.weakMem interval out δ (by norm_num)
    opt.Accepts (some c) ∧ opt.Accepts (some out) ∧ mem.Accepts true ∧ mem.Accepts false ∧
      point out ∉ interval.body ∧ ¬ opt.Accepts none := by
  intro δ c out opt mem
  have hd : 0 ≤ (δ : ℝ) := by norm_num [δ]
  have tol : (δ : ℝ) = 1 / 2 := by norm_num [δ]
  have upper : point out ∈ cthickening (δ : ℝ) (interval.body : Set (Space 1)) := by
    apply closedBall_subset_cthickening (x := scalar 2) (show scalar 2 ∈ interval.body by
      change dist _ _ ≤ _; rw [distance]; norm_num [scalar]) _
    rw [mem_closedBall, distance]; norm_num [scalar, point, out, δ]
  have lower : point c ∈ interval.body := by
    change dist _ _ ≤ _; rw [distance]; norm_num [scalar, point, c]
  have outside : point out ∉ interval.body := by
    change ¬ dist _ _ ≤ _; rw [distance]; norm_num [point, out, scalar]
  refine ⟨⟨closedBall_subset_cthickening lower _ (mem_closedBall_self hd), ?_⟩, ⟨upper, ?_⟩, upper,
    fun inside ↦ outside (inside (mem_closedBall_self hd)), outside, ?_⟩
  · intro x hx; rw [tol] at hx; rw [score, score, tol]; change x.ofLp 0 ≤ ((1 : ℚ) : ℝ) + 1 / 2
    norm_num; linarith [eroded_score hx]
  · intro x hx; rw [tol] at hx; rw [score, score]; have h := eroded_score hx
    dsimp [out, point]; norm_num [tol]; linarith
  · exact (weak_score_bounds interval c δ (by norm_num [δ]) (by norm_num [δ, interval])).1

-- At twice the inradius, no center of a tolerance ball survives in the interval. Both the
-- empty flag and a point answer are possible, not evidence that the original body is empty.
example : let q := Query.weakOpt interval (fun _ ↦ 0) 2 (by decide)
    q.Accepts none ∧ ∃ y : QVec 1, q.Accepts (some y) := by
  intro q; refine ⟨?_, rational_weak_optimizer interval (fun _ ↦ 0) 2 (by decide)⟩
  change erosion (interval.body : Set (Space 1)) (2 : ℚ) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
  have atEnd (d : ℝ) (hd : |d| ≤ 2) : |x.ofLp 0 + d - 1| ≤ 1 := by
    have z : scalar (x.ofLp 0 + d) ∈ closedBall x ((2 : ℚ) : ℝ) := by
      rw [mem_closedBall, distance]; simpa [scalar] using hd
    have near : dist (scalar (x.ofLp 0 + d)) (scalar 1) ≤ 1 := hx z
    rw [distance] at near; exact near
  have lo := (abs_le.mp (atEnd (-2) (by norm_num))).1
  have hi := (abs_le.mp (atEnd 2 (by norm_num))).2; linarith

-- The ambient ball is Euclidean: (3/4, 3/4) is inside the unit coordinate box but not
-- the unit ball. Replacing the Euclidean norm by the product sup norm would fail this test.
example : point (![3 / 4, 3 / 4] : QVec 2) ∉ closedBall 0 1 := by
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  rw [Fin.sum_univ_two]
  change ¬ Real.sqrt (‖((3 / 4 : ℚ) : ℝ)‖ ^ 2 + ‖((3 / 4 : ℚ) : ℝ)‖ ^ 2) ≤ 1
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs]; norm_num

-- Infinite running time is rejected even when the machine never calls an oracle.
example : ¬ OraclePolynomial (fun _ _ (_ : Unit) ↦ ⊤) (fun _ _ _ ↦ 0) := by
  rintro ⟨C, d, h⟩
  have bad := h 1 (.separate (full 1 (by decide)) 0) ()
  rw [add_zero] at bad; exact (ENat.natCast_lt_top _).not_ge bad

-- On the triangle, the half-vector obeys every edge constraint. Only the three-vertex
-- clique can separate it using a violated clique inequality.
example : let G : SimpleGraph (Fin 3) := ⊤
    let y : QVec 3 := fun _ ↦ 1 / 2
    ∃ P : WellDescribed 3, P.carrier = {x | x.ofLp ∈
      MathlibExt.Combinatorics.SimpleGraph.LovaszTheta.qstab G} ∧ P.facetBits = 12 ∧
      (Query.separate P y).Accepts (some (fun _ ↦ 1)) := by
  intro G y; obtain ⟨P, carrier, size, test⟩ := clique_relaxation_oracle G (by decide)
  have out : point y ∉ P.carrier := by
    rw [carrier]; intro mem
    have h := mem.2 Finset.univ (show G.IsClique (Finset.univ : Finset (Fin 3)) by
      intro i _ j _ ne; exact ne)
    norm_num [point, y] at h
  rcases (test y).mp out with ⟨i, h⟩ | ⟨S, _, heavy, answer⟩
  · norm_num [y] at h
  · have eq : S = Finset.univ := by
      by_contra ne
      have small : S.card ≤ 2 := by
        have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)
        have : S.card < 3 := by simpa using h
        omega
      have rational : (S.card : ℚ) ≤ 2 := by exact_mod_cast small
      simp only [y, Finset.sum_const, nsmul_eq_mul] at heavy; linarith
    exact ⟨P, carrier, size, by simpa [eq] using answer⟩

end PolyhedralOracleTest
