/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse expanders cannot have non-negative curvature

`nonnegativelyCurvedExpandersExist_refuted` rules out arbitrarily large connected graphs with
uniformly bounded degree, a uniform positive lazy-walk spectral gap, and non-negative
Ollivier–Ricci curvature.

A coupling with a uniform chance of shortening the distance bounds the variation of the walk's
occupation counts across each edge. We apply the Rayleigh inequality to the square roots of
these counts. Each column is supported in a ball of bounded size, so on a sufficiently large
graph its variance forces more edge variation than the coupling allows.

## References

- Y. Ollivier, *Discrete Ricci curvature: open problems* (2008), Problem T.
- J. Salez, *Sparse expanders have negative curvature*, Geom. Funct. Anal. 32 (2022),
  arXiv:2101.08242, §1.1 (lazy simple random walk, Ollivier–Ricci curvature, and
  spectral-gap definitions) and Theorem 2 (arXiv:2101.08242 is distributed under CC BY 4.0).


## Attribution
Source: Y. Ollivier, Discrete Ricci curvature: open problems (2008), Problem T,
https://www.yann-ollivier.org/rech/publs/problems_curvmarkov.pdf. UnsolvedMath record UM-04000020
(`AMR-039-0020`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020Wanted

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The kernel of the lazy simple random walk on `G`: `1/2` on the diagonal and `1 / (2 deg x)`
from `x` to each neighbour, so the walk stays with probability `1/2` and otherwise moves to a
uniform random neighbour. It is a transition matrix (every row sums to `1`) exactly when `G` has no
isolated vertex: at an isolated vertex the row is `1/2` on the diagonal and `0` elsewhere. -/
noncomputable def lazyWalk (x y : V) : ℝ :=
  if x = y then 1 / 2 else if G.Adj x y then 1 / (2 * G.degree x) else 0

/-- A coupling inequality for the lazy-walk rows at `x` and `y`: some nonnegative `π` with row
sums `lazyWalk G x` and column sums `lazyWalk G y` has `∑ u, ∑ v, π u v * G.dist u v ≤ 1`.
Unreachable pairs have distance `0` (`SimpleGraph.dist`) and the rows need not be probability
vectors (at an isolated vertex the row sums to `1/2`), so this means `W₁(P(x, ·), P(y, ·)) ≤ 1`
for the graph distance only when `x` and `y` lie in one component that has no isolated vertices,
as the two ends of an edge do (on a finite graph the infimum over couplings is attained). -/
def WassersteinStepAtMostOne (x y : V) : Prop :=
  ∃ π : V → V → ℝ, (∀ u v, 0 ≤ π u v) ∧ (∀ u, ∑ v, π u v = lazyWalk G x u) ∧
    (∀ v, ∑ u, π u v = lazyWalk G y v) ∧ ∑ u, ∑ v, π u v * G.dist u v ≤ 1

/-- Non-negative Ollivier-Ricci curvature: `κ(x, y) = 1 - W₁(P(x, ·), P(y, ·)) ≥ 0` on every
edge. -/
def IsNonnegativelyCurved : Prop :=
  ∀ x y, G.Adj x y → WassersteinStepAtMostOne G x y

/-- A degree-weighted quadratic-form bound for the lazy walk `P`: `⟨f, P f⟩_deg ≤ ρ ⟨f, f⟩_deg`
for every `f` orthogonal to the constants in `ℓ²(deg)`. For a connected graph on at least two
vertices, where `P` is a transition matrix that is self-adjoint for the degree measure, this is
the Rayleigh-quotient form of `λ₂(P) ≤ ρ` for the second largest eigenvalue. Vertices of degree
`0` drop out of every sum, so on an edgeless graph it holds for every `ρ`. -/
def SecondEigenvalueAtMost (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, (G.degree x : ℝ) * f x = 0 →
    ∑ x, (G.degree x : ℝ) * f x * ∑ y, lazyWalk G x y * f y ≤ ρ * ∑ x, (G.degree x : ℝ) * f x ^ 2

/-- Naor-Milman's question (Ollivier's Problem T), with a positive answer: there are bounded-degree
non-negatively curved expanders, that is, `Δ` and `ρ < 1` such that arbitrarily large connected
graphs have maximum degree at most `Δ`, second lazy-walk eigenvalue at most `ρ` and non-negative
Ollivier-Ricci curvature. -/
def nonnegativelyCurvedExpandersExist : Prop :=
  ∃ (Δ : ℕ) (ρ : ℝ), ρ < 1 ∧ ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), N ≤ Fintype.card V ∧ G.Connected ∧
      (∀ x, G.degree x ≤ Δ) ∧ SecondEigenvalueAtMost G ρ ∧ IsNonnegativelyCurved G

open Finset

noncomputable section

private theorem walk_nonneg (x y : V) : 0 ≤ lazyWalk G x y := by
  unfold lazyWalk
  split_ifs <;> positivity

private theorem walk_sum (hdeg : ∀ x, 0 < G.degree x) (x : V) :
    ∑ y, lazyWalk G x y = 1 := by
  have h (y : V) : lazyWalk G x y =
      (if y = x then 1 / 2 else 0) + (if G.Adj x y then 1 / (2 * (G.degree x : ℝ)) else 0) := by
    by_cases hxy : y = x
    · subst y
      simp [lazyWalk]
    · simp [lazyWalk, hxy, Ne.symm hxy]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_filter]
  rw [← G.neighborFinset_eq_filter]
  rw [sum_const, ← SimpleGraph.degree, nsmul_eq_mul]
  have hp : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (hdeg x).ne'
  field_simp
  ring

private theorem walk_reversible (x y : V) :
    (G.degree x : ℝ) * lazyWalk G x y = (G.degree y : ℝ) * lazyWalk G y x := by
  by_cases he : x = y
  · subst y
    rfl
  by_cases ha : G.Adj x y
  · have hx : (G.degree x : ℝ) ≠ 0 := by
      exact_mod_cast ha.degree_pos_left.ne'
    have hy : (G.degree y : ℝ) ≠ 0 := by
      exact_mod_cast ha.degree_pos_right.ne'
    simp only [lazyWalk, he, Ne.symm he, ha, ha.symm, ite_false, ite_true]
    field_simp
  · have hb : ¬ G.Adj y x := fun h ↦ ha h.symm
    simp [lazyWalk, he, Ne.symm he, ha, hb]

private structure WalkCoupling (x y : V) where
  weight : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  left : ∀ i, ∑ j, weight i j = lazyWalk G x i
  right : ∀ j, ∑ i, weight i j = lazyWalk G y j

private def cost {x y : V} (c : WalkCoupling G x y) (f : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, c.weight i j * f i j

private def step (f : V → ℝ) (x : V) : ℝ := ∑ y, lazyWalk G x y * f y

private theorem cost_diff {x y : V} (c : WalkCoupling G x y) (f : V → ℝ) :
    cost G c (fun i j ↦ f i - f j) = step G f x - step G f y := by
  simp only [cost, mul_sub, sum_sub_distrib]
  congr 1
  · simp only [step, ← sum_mul, c.left]
  · rw [sum_comm]
    simp only [step, ← sum_mul, c.right]

private theorem cost_mono {x y : V} (c : WalkCoupling G x y) {f g : V → V → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : cost G c f ≤ cost G c g :=
  sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h i j) (c.nonneg i j)

private abbrev distance (x y : V) : ℝ := G.dist x y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem distance_triangle (hc : G.Connected) (x y z : V) :
    distance G x z ≤ distance G x y + distance G y z := by
  exact_mod_cast (hc.dist_triangle (u := x) (v := y) (w := z))

private def diagonalCoupling (x : V) : WalkCoupling G x x where
  weight i j := if i = j then lazyWalk G x i else 0
  nonneg i j := by split_ifs <;> first | exact walk_nonneg G _ _ | rfl
  left i := by simp
  right j := by simp

private theorem diagonal_cost (x : V) :
    cost G (diagonalCoupling G x) (distance G) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst j
    simp [distance]
  · simp [diagonalCoupling, hij]

private def glueWeight {x y z : V} (a : WalkCoupling G x y) (b : WalkCoupling G y z)
    (i j k : V) : ℝ :=
  a.weight i j * b.weight j k / lazyWalk G y j

private theorem glue_zero {x y z : V} (a : WalkCoupling G x y) (b : WalkCoupling G y z)
    {j : V} (hj : lazyWalk G y j = 0) (i k : V) :
    a.weight i j = 0 ∧ b.weight j k = 0 := by
  constructor
  · refine le_antisymm ?_ (a.nonneg i j)
    rw [← hj, ← a.right]
    exact single_le_sum (fun r _ ↦ a.nonneg r j) (mem_univ i)
  · refine le_antisymm ?_ (b.nonneg j k)
    rw [← hj, ← b.left]
    exact single_le_sum (fun r _ ↦ b.nonneg j r) (mem_univ k)

private theorem glue_left {x y z : V} (a : WalkCoupling G x y) (b : WalkCoupling G y z)
    (i j : V) : ∑ k, glueWeight G a b i j k = a.weight i j := by
  simp only [glueWeight]
  rw [← sum_div, ← mul_sum, b.left]
  by_cases hj : lazyWalk G y j = 0
  · simp [hj, (glue_zero G a b hj i j).1]
  · exact mul_div_cancel_right₀ _ hj

private theorem glue_right {x y z : V} (a : WalkCoupling G x y) (b : WalkCoupling G y z)
    (j k : V) : ∑ i, glueWeight G a b i j k = b.weight j k := by
  simp only [glueWeight]
  rw [← sum_div, ← sum_mul, a.right]
  by_cases hj : lazyWalk G y j = 0
  · simp [hj, (glue_zero G a b hj j k).2]
  · rw [mul_comm, mul_div_cancel_right₀ _ hj]

private def glue {x y z : V} (a : WalkCoupling G x y) (b : WalkCoupling G y z) :
    WalkCoupling G x z where
  weight i k := ∑ j, glueWeight G a b i j k
  nonneg i k := sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg (a.nonneg i j) (b.nonneg j k)) (walk_nonneg G y j)
  left i := by rw [sum_comm]; simp only [glue_left, a.left]
  right k := by rw [sum_comm]; simp only [glue_right, b.right]

private theorem glue_cost (hc : G.Connected) {x y z : V} (a : WalkCoupling G x y)
    (b : WalkCoupling G y z) :
    cost G (glue G a b) (distance G) ≤ cost G a (distance G) + cost G b (distance G) := by
  have h₁ : (∑ i, ∑ j, ∑ k, glueWeight G a b i j k * distance G i j) =
      cost G a (distance G) := by
    simp only [cost, ← sum_mul, glue_left]
  have h₂ : (∑ i, ∑ j, ∑ k, glueWeight G a b i j k * distance G j k) =
      cost G b (distance G) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp only [← sum_mul, glue_right]
  rw [← h₁, ← h₂, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [glue, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (distance_triangle G hc i j k)
      (div_nonneg (mul_nonneg (a.nonneg i j) (b.nonneg j k)) (walk_nonneg G y j))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem exists_shorter_neighbor (hc : G.Connected) {x y : V} (hxy : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ hxz p =>
    refine ⟨z, hxz, ?_⟩
    have ht := hc.dist_triangle (u := x) (v := z) (w := y)
    have hz := G.dist_le p
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxz] at ht
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

private theorem exists_distance_coupling (hc : G.Connected) (hcurv : IsNonnegativelyCurved G)
    (x y : V) : ∃ c : WalkCoupling G x y, cost G c (distance G) ≤ distance G x y := by
  suffices h : ∀ n : ℕ, ∀ x y : V, G.dist x y = n →
      ∃ c : WalkCoupling G x y, cost G c (distance G) ≤ distance G x y from
    h _ x y rfl
  intro n
  induction n with
  | zero =>
    intro x y hxy
    have he : x = y := (hc x y).dist_eq_zero_iff.mp hxy
    subst y
    exact ⟨diagonalCoupling G x, by simp [diagonal_cost, distance]⟩
  | succ n ih =>
    intro x y hxy
    have hne : x ≠ y := by
      rintro rfl
      simp at hxy
    obtain ⟨z, hxz, hz⟩ := exists_shorter_neighbor G hc hne
    have hzy : G.dist z y = n := by omega
    obtain ⟨a, han, hal, har, hac⟩ := hcurv x z hxz
    obtain ⟨b, hbc⟩ := ih z y hzy
    refine ⟨glue G ⟨a, han, hal, har⟩ b, (glue_cost G hc _ _).trans ?_⟩
    have ha' : cost G (⟨a, han, hal, har⟩ : WalkCoupling G x z) (distance G) ≤ 1 := hac
    simp only [distance, hzy, hxy, Nat.cast_succ] at hbc ⊢
    linarith

private theorem sum_except (f : V → ℝ) (y : V) :
    ∑ j ∈ univ.erase y, f j = (∑ j, f j) - f y :=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ y))

private theorem coupling_entry_le_one (hdeg : ∀ x, 0 < G.degree x) {x y : V}
    (a : WalkCoupling G x y) (i j : V) : a.weight i j ≤ 1 := by
  calc
    _ ≤ ∑ k, a.weight i k := single_le_sum (fun k _ ↦ a.nonneg i k) (mem_univ j)
    _ = lazyWalk G x i := a.left i
    _ ≤ ∑ k, lazyWalk G x k := single_le_sum (fun k _ ↦ walk_nonneg G x k) (mem_univ i)
    _ = 1 := walk_sum G hdeg x

-- Move mass from (x,y) and (z,j) to (z,y) and (x,j) for j ≠ y.
private theorem improve_coupling (hc : G.Connected) (hdeg : ∀ x, 0 < G.degree x)
    {x y z : V} (hxz : G.Adj x z) (hz : distance G z y + 1 = distance G x y)
    (a : WalkCoupling G x y) {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hw : p ≤ lazyWalk G x z) :
    ∃ b : WalkCoupling G x y, cost G b (distance G) ≤ cost G a (distance G) ∧
      (p / 2) ^ 2 ≤ b.weight z y := by
  by_cases ha : p / 2 ≤ a.weight z y
  · exact ⟨a, le_rfl, (by nlinarith : (p / 2) ^ 2 ≤ p / 2).trans ha⟩
  have hn : z ≠ x := hxz.ne.symm
  let m := a.weight x y
  let w := fun j ↦ m * a.weight z j
  let S := univ.erase y
  let q := ∑ j ∈ S, w j
  have hm : 0 ≤ m := a.nonneg x y
  have hw₀ : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg hm (a.nonneg z j)
  have hq₀ : 0 ≤ q := sum_nonneg fun j _ ↦ hw₀ j
  have hmass : ∑ j ∈ S, a.weight z j = lazyWalk G x z - a.weight z y := by
    rw [sum_except, a.left]
  have hq : q = m * (lazyWalk G x z - a.weight z y) := by
    simp only [q, w, ← mul_sum, hmass]
  have hq₁ : q ≤ m := by
    have hle : lazyWalk G x z ≤ 1 := by
      rw [← walk_sum G hdeg x]
      exact single_le_sum (fun j _ ↦ walk_nonneg G x j) (mem_univ z)
    rw [hq]
    exact mul_le_of_le_one_right hm (by linarith [a.nonneg z y])
  have hrow : ∑ j ∈ S, (a.weight x j + a.weight z j) ≤ ∑ j ∈ S, lazyWalk G y j := by
    apply sum_le_sum
    intro j _
    rw [← a.right j, ← sum_erase_add _ _ (mem_univ x), add_comm]
    gcongr
    exact single_le_sum (fun i _ ↦ a.nonneg i j) (mem_erase.mpr ⟨hn, mem_univ z⟩)
  have hhalf : (∑ j ∈ S, lazyWalk G y j) = 1 / 2 := by
    rw [sum_except, walk_sum G hdeg]
    norm_num [lazyWalk]
  have hrest : p / 2 ≤ m := by
    rw [sum_add_distrib, hmass, hhalf, sum_except, a.left] at hrow
    rw [show lazyWalk G x x = 1 / 2 by simp [lazyWalk]] at hrow
    dsimp [m]
    linarith
  let s := fun j ↦ if j = y then q else -w j
  have hs : ∑ j, s j = 0 := by
    rw [← sum_erase_add _ _ (mem_univ y)]
    have he : ∑ j ∈ S, s j = -q := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
    rw [he]
    simp [s]
  let b : WalkCoupling G x y :=
    { weight := fun i j ↦ a.weight i j + ((if i = z then s j else 0) -
          (if i = x then s j else 0))
      nonneg := by
        intro i j
        by_cases hj : j = y
        · subst j
          by_cases hi : i = x
          · subst i
            simpa [s, hxz.ne, m] using sub_nonneg.mpr hq₁
          · split_ifs <;> simp_all only [add_zero, sub_zero, s, ite_eq_left rfl]
            · exact add_nonneg (a.nonneg _ _) hq₀
            · exact a.nonneg _ _
        · by_cases hi : i = z
          · subst i
            have hle := mul_le_of_le_one_left (a.nonneg z j)
              (coupling_entry_le_one G hdeg a x y)
            simpa [hj, s, hn, w, m, sub_eq_add_neg] using sub_nonneg.mpr hle
          · split_ifs <;> simp_all only [zero_sub, s, ite_eq_right hj, neg_neg, sub_zero, add_zero]
            · exact add_nonneg (a.nonneg _ _) (hw₀ _)
            · exact a.nonneg _ _
      left i := by
        simp only [sum_add_distrib, sum_sub_distrib, a.left]
        split_ifs <;> simp [hs]
      right j := by
        simp [sum_add_distrib, sum_sub_distrib, a.right] }
  refine ⟨b, ?_, ?_⟩
  · have hchange : cost G b (distance G) =
        cost G a (distance G) + ∑ j, s j * (distance G z j - distance G x j) := by
      simp only [cost, b, add_mul, sum_add_distrib, sub_mul, sum_sub_distrib]
      rw [sum_comm (f := fun i j ↦ (if i = z then s j else 0) * distance G i j),
        sum_comm (f := fun i j ↦ (if i = x then s j else 0) * distance G i j)]
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ← sum_sub_distrib,
        ← mul_sub]
    rw [hchange, add_le_iff_nonpos_right, ← sum_erase_add _ _ (mem_univ y)]
    have hle : ∑ j ∈ S, s j * (distance G z j - distance G x j) ≤ q := by
      refine (sum_le_sum fun j hj ↦ ?_).trans_eq rfl
      have ht := distance_triangle G hc x z j
      have h₁ : distance G x z = 1 := by simp [hxz]
      rw [h₁] at ht
      have hj := (mem_erase.mp hj).1
      simp only [s, ite_eq_right hj, neg_mul]
      linarith [mul_le_mul_of_nonneg_left (show distance G x j - distance G z j ≤ 1 by
        linarith) (hw₀ j)]
    simp only [s, ite_eq_left rfl]
    nlinarith
  · have hprod := mul_le_mul hrest (show p / 2 ≤ lazyWalk G x z - a.weight z y by linarith)
      (by positivity) hm
    simp only [b, ite_eq_right hn, s, sub_zero, ite_true, eq_self]
    rw [hq]
    nlinarith [a.nonneg z y]

private theorem exists_contracting_coupling (hc : G.Connected) (hdeg : ∀ x, 0 < G.degree x)
    (hcurv : IsNonnegativelyCurved G) {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    {x y : V} (hxy : x ≠ y) :
    ∃ (z : V) (a : WalkCoupling G x y), distance G z y + 1 = distance G x y ∧
      cost G a (distance G) ≤ distance G x y ∧
      (1 / (4 * (Δ + 1 : ℝ))) ^ 2 ≤ a.weight z y := by
  obtain ⟨z, hxz, hz⟩ := exists_shorter_neighbor G hc hxy
  have hz' : distance G z y + 1 = distance G x y := by exact_mod_cast hz
  obtain ⟨a, ha⟩ := exists_distance_coupling G hc hcurv x y
  have hp : 0 < 1 / (2 * (Δ + 1 : ℝ)) := by positivity
  have hp₁ : 1 / (2 * (Δ + 1 : ℝ)) ≤ 1 := by
    have : 0 ≤ (Δ : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hw : 1 / (2 * (Δ + 1 : ℝ)) ≤ lazyWalk G x z := by
    simp only [lazyWalk, ite_eq_right hxz.ne, ite_eq_left hxz]
    apply one_div_le_one_div_of_le
    · have : (0 : ℝ) < G.degree x := by exact_mod_cast hdeg x
      positivity
    · have : (G.degree x : ℝ) ≤ Δ := by exact_mod_cast hΔ x
      linarith
  obtain ⟨b, hb, hmass⟩ := improve_coupling G hc hdeg hxz hz' a hp hp₁ hw
  refine ⟨z, b, hz', hb.trans ha, ?_⟩
  rwa [div_div, show 2 * (↑Δ + 1 : ℝ) * 2 = 4 * (↑Δ + 1) by ring] at hmass

-- The occupation kernel counts the first n positions of the walk in expectation.
private def occupation : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | n + 1, x, z => (if z = x then 1 else 0) + step G (fun y ↦ occupation n y z) x

private theorem occupation_nonneg (n : ℕ) (x z : V) : 0 ≤ occupation G n x z := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    apply add_nonneg (by split_ifs <;> norm_num)
    exact sum_nonneg fun y _ ↦ mul_nonneg (walk_nonneg G x y) (ih y)

private def visit (n : ℕ) (f : V → ℝ) (x : V) : ℝ := ∑ z, occupation G n x z * f z

private theorem visit_succ (n : ℕ) (f : V → ℝ) (x : V) :
    visit G (n + 1) f x = f x + step G (visit G n f) x := by
  simp only [visit, occupation, step, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, sum_mul]
  congr 1
  rw [sum_comm]
  simp only [mul_assoc, mul_sum]

private theorem occupation_sum (hdeg : ∀ x, 0 < G.degree x) (n : ℕ) (x : V) :
    ∑ z, occupation G n x z = n := by
  induction n generalizing x with
  | zero => simp [occupation]
  | succ n ih =>
    have h := visit_succ G n (fun _ ↦ 1) x
    simp only [visit, mul_one, step, ih, ← sum_mul, walk_sum G hdeg, one_mul] at h
    rw [h, Nat.cast_succ, add_comm]

private theorem visit_bound (hdeg : ∀ x, 0 < G.degree x) (n : ℕ) (f : V → ℝ)
    (hf : ∀ z, |f z| ≤ 1) (x : V) : |visit G n f x| ≤ n := by
  calc
    _ ≤ ∑ z, |occupation G n x z * f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, occupation G n x z := sum_le_sum fun z _ ↦ by
      rw [abs_mul, abs_of_nonneg (occupation_nonneg G n x z)]
      exact mul_le_of_le_one_right (occupation_nonneg G n x z) (hf z)
    _ = n := occupation_sum G hdeg n x

-- This concave modulus is constant beyond r and has unit quadratic deficit on a shortening step.
private def modulus (r d : ℝ) : ℝ := r ^ 2 - (max (r - d) 0) ^ 2

private theorem modulus_nonneg {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) : 0 ≤ modulus r d := by
  unfold modulus
  apply sub_nonneg.mpr
  exact pow_le_pow_left₀ (le_max_right ..) (max_le (by linarith) hr) 2

private theorem modulus_tangent {r d : ℝ} (hd : d ≤ r) (u : ℝ) :
    modulus r u ≤ modulus r d + 2 * (r - d) * (u - d) := by
  unfold modulus
  rw [max_eq_left (sub_nonneg.mpr hd)]
  rcases le_total u r with hu | hu
  · rw [max_eq_left (sub_nonneg.mpr hu)]
    nlinarith [sq_nonneg (u - d)]
  · rw [max_eq_right (sub_nonpos.mpr hu)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu), sq_nonneg (r - d)]

private theorem modulus_drift (hdeg : ∀ x, 0 < G.degree x) {x y z : V}
    (c : WalkCoupling G x y) (hz : distance G z y + 1 = distance G x y)
    (hc : cost G c (distance G) ≤ distance G x y) {r : ℝ} (hr : distance G x y ≤ r) :
    cost G c (fun i j ↦ modulus r (distance G i j)) ≤
      modulus r (distance G x y) - c.weight z y := by
  let d := distance G x y
  let k := 2 * (r - d)
  let b := modulus r d - k * d
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (sub_nonneg.mpr hr)
  have h (i j : V) : modulus r (distance G i j) ≤
      b + k * distance G i j - (if i = z then (if j = y then 1 else 0) else 0) := by
    by_cases hi : i = z <;> by_cases hj : j = y
    · subst i j
      simp only [eq_self, ite_true]
      have hu : distance G z y ≤ r := by linarith
      dsimp [b, k, d, modulus]
      rw [max_eq_left (sub_nonneg.mpr hr), max_eq_left (sub_nonneg.mpr hu)]
      rw [← hz]
      exact le_of_eq (by ring)
    all_goals
      have he : (if i = z then (if j = y then (1 : ℝ) else 0) else 0) = 0 := by simp [*]
      rw [he, sub_zero]
      dsimp [b, k, d]
      linarith [modulus_tangent hr (distance G i j)]
  have h' := cost_mono G c h
  have he : cost G c (fun i j ↦ b + k * distance G i j -
        (if i = z then (if j = y then 1 else 0) else 0)) =
      b + cost G c (distance G) * k - c.weight z y := by
    have hmul (i j : V) : c.weight i j * (k * distance G i j) =
        c.weight i j * distance G i j * k := by ring
    simp only [cost, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hmul, mul_ite, mul_one,
      mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true, ← sum_mul,
      c.left, walk_sum G hdeg, one_mul]
  rw [he] at h'
  dsimp [b] at h'
  linarith [mul_le_mul_of_nonneg_right hc hk]

private def scale (Δ : ℕ) : ℝ := 2 * (4 * ((Δ : ℝ) + 1)) ^ 2

private theorem visit_smoothing (hc : G.Connected) (hdeg : ∀ x, 0 < G.degree x)
    (hcurv : IsNonnegativelyCurved G) {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    (r n : ℕ) (hn : n ≤ r ^ 2) (f : V → ℝ) (hf : ∀ z, |f z| ≤ 1) (x y : V) :
    visit G n f x - visit G n f y ≤ scale Δ * modulus r (distance G x y) := by
  have hA : 0 ≤ scale Δ := by unfold scale; positivity
  have hB (i j : V) : 0 ≤ modulus r (distance G i j) :=
    modulus_nonneg (by positivity) (by exact Nat.cast_nonneg _)
  induction n generalizing x y with
  | zero => simpa [visit, occupation] using mul_nonneg hA (hB x y)
  | succ n ih =>
    by_cases hxy : x = y
    · subst y
      simpa using mul_nonneg hA (hB x x)
    by_cases hr : distance G x y ≤ (r : ℝ)
    · obtain ⟨z, c, hz, hcost, hp⟩ := exists_contracting_coupling G hc hdeg hcurv hΔ hxy
      have h₁ := cost_mono G c (fun i j ↦ ih (by omega) i j)
      have hscale : cost G c (fun i j ↦ scale Δ * modulus r (distance G i j)) =
          scale Δ * cost G c (fun i j ↦ modulus r (distance G i j)) := by
        simp only [cost, mul_left_comm (c.weight _ _) (scale Δ), mul_sum]
      rw [cost_diff, hscale] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (modulus_drift G hdeg c hz hcost hr) hA
      have h₃ := mul_le_mul_of_nonneg_left hp hA
      have hid : scale Δ * (1 / (4 * (Δ + 1 : ℝ))) ^ 2 = 2 := by
        unfold scale
        field_simp
      rw [hid] at h₃
      rw [visit_succ, visit_succ]
      linarith [(abs_le.mp (hf x)).2, (abs_le.mp (hf y)).1]
    · have hb₁ := (abs_le.mp (visit_bound G hdeg (n + 1) f hf x)).2
      have hb₂ := (abs_le.mp (visit_bound G hdeg (n + 1) f hf y)).1
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hn
      have hA' : 2 ≤ scale Δ := by
        unfold scale
        nlinarith [Nat.cast_nonneg (α := ℝ) Δ, sq_nonneg (Δ : ℝ)]
      rw [modulus, max_eq_right (by linarith : (r : ℝ) - distance G x y ≤ 0)]
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
      linarith [mul_le_mul_of_nonneg_right hA' (sq_nonneg (r : ℝ))]

private theorem variation_bound (hc : G.Connected) (hdeg : ∀ x, 0 < G.degree x)
    (hcurv : IsNonnegativelyCurved G) {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    (r : ℕ) (hr : 1 ≤ r) {x y : V} (hxy : G.Adj x y) :
    ∑ z, |occupation G (r ^ 2) x z - occupation G (r ^ 2) y z| ≤ 2 * scale Δ * r := by
  let f := fun z ↦ if occupation G (r ^ 2) y z ≤ occupation G (r ^ 2) x z then (1 : ℝ) else -1
  have hf (z : V) : |f z| ≤ 1 := by dsimp [f]; split <;> norm_num
  have he (z : V) : |occupation G (r ^ 2) x z - occupation G (r ^ 2) y z| =
      occupation G (r ^ 2) x z * f z - occupation G (r ^ 2) y z * f z := by
    dsimp [f]
    split
    · next h => simp [abs_of_nonneg (sub_nonneg.mpr h)]
    · next h => simp [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring
  rw [sum_congr rfl (fun z _ ↦ he z), sum_sub_distrib]
  have h := visit_smoothing G hc hdeg hcurv hΔ r (r ^ 2) le_rfl f hf x y
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [distance, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, modulus,
    max_eq_left (sub_nonneg.mpr hr')] at h
  have hA : 0 ≤ scale Δ := by unfold scale; positivity
  change visit G (r ^ 2) f x - visit G (r ^ 2) f y ≤ _
  linarith

private theorem occupation_local {Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ) (n : ℕ) (z : V) :
    ∃ s : Finset V, z ∈ s ∧ s.card ≤ (Δ + 1) ^ n ∧ ∀ x ∉ s, occupation G n x z = 0 := by
  induction n with
  | zero => exact ⟨{z}, by simp, by simp, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨s, hzs, hs, hzero⟩ := ih
    let t := fun y ↦ insert y (G.neighborFinset y)
    have ht (y : V) : (t y).card ≤ Δ + 1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (hΔ y))
    have hsub (y : V) (hy : y ∈ s) : y ∈ s.biUnion t :=
      mem_biUnion.mpr ⟨y, hy, mem_insert_self ..⟩
    refine ⟨s.biUnion t, hsub z hzs, ?_, ?_⟩
    · calc
        _ ≤ ∑ y ∈ s, (t y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ s, (Δ + 1) := sum_le_sum fun y _ ↦ ht y
        _ ≤ (Δ + 1) ^ (n + 1) := by simpa [pow_succ] using Nat.mul_le_mul_right (Δ + 1) hs
    · intro x hx
      have hne : z ≠ x := fun he ↦ hx (he ▸ hsub z hzs)
      rw [occupation, ite_eq_right hne, zero_add]
      apply sum_eq_zero
      intro y _
      by_cases hy : y ∈ s
      · have hxt : x ∉ t y := fun h ↦ hx (mem_biUnion.mpr ⟨y, hy, h⟩)
        have hxy : x ≠ y := fun he ↦ hxt (he ▸ mem_insert_self ..)
        have ha : ¬ G.Adj x y := fun h ↦ hxt (mem_insert_of_mem (by simpa using h.symm))
        simp [lazyWalk, hxy, ha]
      · simp only [hzero y hy, mul_zero]

private abbrev weight (x : V) : ℝ := G.degree x

private def volume : ℝ := ∑ x, weight G x

private def flow (x y : V) : ℝ := weight G x * lazyWalk G x y

private theorem flow_sum (hdeg : ∀ x, 0 < G.degree x) (x : V) :
    ∑ y, flow G x y = weight G x := by simp [flow, ← mul_sum, walk_sum G hdeg]

private theorem energy_identity (hdeg : ∀ x, 0 < G.degree x) (f : V → ℝ) :
    ∑ x, ∑ y, flow G x y * (f x - f y) ^ 2 =
      2 * (∑ x, weight G x * f x ^ 2) - 2 * ∑ x, weight G x * f x * step G f x := by
  have h (x y : V) : flow G x y * (f x - f y) ^ 2 =
      flow G x y * f x ^ 2 + flow G y x * f y ^ 2 -
        2 * (weight G x * f x * (lazyWalk G x y * f y)) := by
    rw [show flow G y x = flow G x y from walk_reversible G y x]
    unfold flow
    ring
  have hy : (∑ x, ∑ y, flow G y x * f y ^ 2) = ∑ y, weight G y * f y ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, flow_sum G hdeg]
  simp only [h, sum_sub_distrib, sum_add_distrib, ← sum_mul, flow_sum G hdeg, hy, step,
    ← mul_sum]
  ring

-- Centering a function supported on at most half the volume retains half its squared norm.
private theorem sparse_energy {ρ : ℝ} (hρ : ρ < 1) (hgap : SecondEigenvalueAtMost G ρ)
    (hdeg : ∀ x, 0 < G.degree x) (hv : 0 < volume G) (s : Finset V)
    (hs : 2 * (∑ x ∈ s, weight G x) ≤ volume G) (f : V → ℝ) (hf : ∀ x ∉ s, f x = 0) :
    (1 - ρ) * (∑ x, weight G x * f x ^ 2) ≤ ∑ x, ∑ y, flow G x y * (f x - f y) ^ 2 := by
  let m := (∑ x, weight G x * f x) / volume G
  let g := fun x ↦ f x - m
  have hmean : ∑ x, weight G x * g x = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul]
    change _ - volume G * ((_ : ℝ) / volume G) = 0
    field_simp
    ring
  have h₁ := hgap g hmean
  change _ ≤ ρ * ∑ x, weight G x * g x ^ 2 at h₁
  have h₂ := energy_identity G hdeg g
  have he (x y : V) : g x - g y = f x - f y := by dsimp [g]; ring
  simp only [he] at h₂
  have hpoint (x : V) : weight G x * f x ^ 2 ≤ 2 * (weight G x * g x ^ 2) +
      (2 * (if x ∈ s then weight G x else 0) - weight G x) * (2 * m ^ 2) := by
    dsimp only [g]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.degree x)) (sq_nonneg (f x - 2 * m))]
    · rw [ite_eq_right hx, hf x hx]
      ring_nf
      exact le_rfl
  have hs' : (∑ x, if x ∈ s then weight G x else 0) = ∑ x ∈ s, weight G x := by
    rw [← sum_filter]
    simp
  have hsum := sum_le_sum (s := univ) (fun x _ ↦ hpoint x)
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, hs'] at hsum
  have hcor : (2 * (∑ x ∈ s, weight G x) - volume G) * (2 * m ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)
  have hvar : (∑ x, weight G x * f x ^ 2) ≤ 2 * ∑ x, weight G x * g x ^ 2 := by
    change _ ≤ _ + (_ - volume G) * _ at hsum
    linarith
  change (∑ x, weight G x * g x * step G g x) ≤ _ at h₁
  linarith [mul_le_mul_of_nonneg_left hvar (sub_nonneg.mpr hρ.le)]

private theorem sqrt_diff_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg b)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

-- Summing the column energy inequalities measures the total mass of the occupation kernel.
private theorem expansion_bound {Δ : ℕ} {ρ : ℝ} (hρ : ρ < 1) (hgap : SecondEigenvalueAtMost G ρ)
    (hc : G.Connected) (hdeg : ∀ x, 0 < G.degree x) (hΔ : ∀ x, G.degree x ≤ Δ)
    (hcurv : IsNonnegativelyCurved G) (r : ℕ) (hr : 1 ≤ r)
    (hsize : 2 * (Δ + 1) ^ (r ^ 2) * Δ + 2 ≤ Fintype.card V) :
    (1 - ρ) * (r : ℝ) ^ 2 ≤ 2 * scale Δ * r := by
  let n := r ^ 2
  let B := 2 * scale Δ * (r : ℝ)
  let f := fun z x ↦ Real.sqrt (occupation G n x z)
  have hcard : (Fintype.card V : ℝ) ≤ volume G := by
    have h := sum_le_sum (s := (univ : Finset V)) (f := fun _ ↦ (1 : ℝ))
      (g := weight G) (fun x _ ↦ by exact_mod_cast hdeg x)
    simpa [volume] using h
  have hv : 0 < volume G := by
    have h : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    exact h.trans_le hcard
  have hnorm (x : V) : ∑ z, (f z x) ^ 2 = (n : ℝ) := by
    simp only [f, Real.sq_sqrt (occupation_nonneg G ..), occupation_sum G hdeg]
  have hcol (z : V) : (1 - ρ) * (∑ x, weight G x * (f z x) ^ 2) ≤
      ∑ x, ∑ y, flow G x y * (f z x - f z y) ^ 2 := by
    obtain ⟨s, _, hs, hz⟩ := occupation_local G hΔ n z
    apply sparse_energy G hρ hgap hdeg hv s
    · have hs' : (∑ x ∈ s, weight G x) ≤ (s.card : ℝ) * Δ := by
        simpa using sum_le_sum (s := s) (f := weight G) (g := fun _ ↦ (Δ : ℝ))
          (fun x _ ↦ by exact_mod_cast hΔ x)
      have hsmall : 2 * s.card * Δ ≤ Fintype.card V := by
        calc
          _ ≤ 2 * (Δ + 1) ^ n * Δ := by gcongr
          _ ≤ Fintype.card V := by dsimp [n]; omega
      have hs'' : 2 * (s.card : ℝ) * Δ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsmall
      linarith
    · exact fun x hx ↦ by simp [f, hz x hx]
  have hB : 0 ≤ B := by dsimp [B, scale]; positivity
  have hedge (x y : V) : (∑ z, flow G x y * (f z x - f z y) ^ 2) ≤ flow G x y * B := by
    rw [← mul_sum]
    by_cases he : x = y
    · subst y
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (walk_nonneg G x x)) hB
    by_cases ha : G.Adj x y
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (walk_nonneg G x y))
      exact (sum_le_sum fun z _ ↦ sqrt_diff_sq (occupation_nonneg G n x z)
        (occupation_nonneg G n y z)).trans (variation_bound G hc hdeg hcurv hΔ r hr ha)
    · simp [flow, lazyWalk, he, ha]
  have htotal : (1 - ρ) * (volume G * (n : ℝ)) ≤ volume G * B := calc
    _ = ∑ z, (1 - ρ) * (∑ x, weight G x * (f z x) ^ 2) := by
      rw [← mul_sum, sum_comm]
      simp only [← mul_sum, hnorm, ← sum_mul, volume]
    _ ≤ ∑ z, ∑ x, ∑ y, flow G x y * (f z x - f z y) ^ 2 := sum_le_sum fun z _ ↦ hcol z
    _ = ∑ x, ∑ y, ∑ z, flow G x y * (f z x - f z y) ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ x, ∑ y, flow G x y * B := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hedge x y
    _ = volume G * B := by simp only [← sum_mul, flow_sum G hdeg, volume]
  rw [mul_left_comm, mul_le_mul_iff_right₀ hv] at htotal
  simpa only [n, Nat.cast_pow] using htotal

/--
Resolved false: Salez proves that bounded-degree expanders with non-negative Ollivier-Ricci
curvature do not exist: for fixed `Δ` and `ρ < 1` no arbitrarily large graphs have maximum degree at
most `Δ`, `λ₂ ≤ ρ` and `κ ≥ 0` (Theorem 2, answering Question 1; a graph with these three properties
meets none of the three alternatives of Theorem 2 once `|V| > 1/ε`). Source: Y. Ollivier, Discrete
Ricci curvature: open problems (2008), Problem T,
https://www.yann-ollivier.org/rech/publs/problems_curvmarkov.pdf; resolution: J. Salez, Sparse
expanders have negative curvature, Geom. Funct. Anal. 32 (2022); arXiv:2101.08242, Question 1
(Problem T) answered negatively by Theorem 2: for Δ ≥ 1 and ρ ∈ (0, 1) there is ε > 0 such that
every finite graph G has ∑ₓ deg(x) log deg(x) > (Δ log Δ)|V|, or at least ε|V| eigenvalues of the
lazy walk P_G above ρ, or at least ε|E| edges with κ < -ε; abstract: bounded-degree expanders with
non-negative Ollivier-Ricci curvature do not exist, https://doi.org/10.1007/s00039-022-00618-3.
-/
public theorem nonnegativelyCurvedExpandersExist_refuted :
    ¬ nonnegativelyCurvedExpandersExist := by
  rintro ⟨Δ, ρ, hρ, family⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (max (2 * scale Δ / (1 - ρ)) 1)
  have hr₁ : (1 : ℝ) < r := (le_max_right ..).trans_lt hr
  have hr₂ : 2 * scale Δ < (r : ℝ) * (1 - ρ) :=
    (div_lt_iff₀ (sub_pos.mpr hρ)).mp ((le_max_left ..).trans_lt hr)
  obtain ⟨V, iV, dV, G, dG, hsize, hc, hΔ, hgap, hcurv⟩ :=
    family (2 * (Δ + 1) ^ (r ^ 2) * Δ + 2)
  have instNontrivial : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg (x : V) : 0 < G.degree x := hc.preconnected.degree_pos_of_nontrivial x
  have h := expansion_bound G hρ hgap hc hdeg hΔ hcurv r (by exact_mod_cast hr₁.le) hsize
  linarith [mul_lt_mul_of_pos_right hr₂ (by linarith : (0 : ℝ) < r)]

end

end MathlibExt.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020Wanted
