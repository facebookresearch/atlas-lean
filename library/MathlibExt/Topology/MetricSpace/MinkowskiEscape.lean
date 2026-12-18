/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic

/-! # Closed Minkowski sums and differences failing to be closed -/

public section

open Set Filter Metric
open scoped Topology Pointwise

namespace MathlibExt.Topology.MinkowskiEscape

variable {E : Type*} [NormedAddCommGroup E]

/-- **Compact summands and uniform escape near an omitted difference.**
For a compact set $G$ and a closed set $H$ in a normed abelian group, their pointwise sum
$G+H$ is closed. In a proper normed abelian group (closed balls are compact), let $A,B$ be
closed and let $z$ be any point outside $A-B=\{a-b:a\in A,\ b\in B\}$. For every real $R$
there is an $\varepsilon>0$ such that every pair from $A,B$ whose difference is within
$\varepsilon$ of $z$ has both norms strictly greater than $R$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.19, p. 53, asks for the Euclidean sum assertion; Appendix D, p. 350, supplies a
subsequence argument. The uniform assertion for differences in proper groups is derived here
using the library's compact-plus-closed theorem. -/
theorem closed_sum_and_escape :
    (∀ {G H : Set E}, IsCompact G → IsClosed H → IsClosed (G + H)) ∧
    (∀ [ProperSpace E] {A B : Set E}, IsClosed A → IsClosed B →
      ∀ z ∉ A - B, ∀ R : ℝ, ∃ ε > 0, ∀ a ∈ A, ∀ b ∈ B,
        dist (a - b) z < ε → R < ‖a‖ ∧ R < ‖b‖) := by
  refine ⟨fun hg hh => hh.add_left_of_isCompact hg, ?_⟩
  intro _ A B hA hB z hz R
  let D := closedBall (0 : E) R
  let S := ((A ∩ D) - B) ∪ (A - (B ∩ D))
  have hD : IsCompact D := isCompact_closedBall ..
  have hS : IsClosed S := by
    dsimp [S]; simp only [sub_eq_add_neg]
    exact (hB.neg.add_left_of_isCompact (hD.inter_left hA)).union
      (hA.add_right_of_isCompact (hD.inter_left hB).neg)
  have hnot : z ∉ S := by
    rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact hz (sub_mem_sub ha.1 hb)
    · exact hz (sub_mem_sub ha hb.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl z hnot
  refine ⟨ε, hε, fun a ha b hb h => ?_⟩
  have notin := hball (mem_ball.mpr h)
  constructor <;> by_contra! hnorm
  · exact notin (Or.inl (sub_mem_sub ⟨ha, mem_closedBall_zero_iff.mpr hnorm⟩ hb))
  · exact notin (Or.inr (sub_mem_sub ha ⟨hb, mem_closedBall_zero_iff.mpr hnorm⟩))

/-- **A missing Minkowski difference is approached only at infinity.**
Let $A,B$ be closed subsets of a proper normed abelian group. A point $z$ belongs to the
closure of their pointwise difference but not the difference itself exactly under these two
conditions: at least one sequence of pairs $(a_n,b_n)\in A\times B$ has $a_n-b_n\to z$;
and for every such sequence, both $\|a_n\|$ and $\|b_n\|$ tend to infinity.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 2.19–2.20, p. 53, concern closedness of sums and differences in Euclidean space.
Appendix D, p. 350, gives a compactness argument and a planar example. The equivalence for
all approximating sequences in a proper group is derived here. -/
theorem missing_difference_iff [ProperSpace E] {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (z : E) :
    let approximates := fun (a b : ℕ → E) => (∀ n, a n ∈ A ∧ b n ∈ B) ∧
      Tendsto (fun n => a n - b n) atTop (𝓝 z)
    z ∈ closure (A - B) ∧ z ∉ A - B ↔ (∃ a b, approximates a b) ∧
      ∀ a b, approximates a b →
        Tendsto (fun n => ‖a n‖) atTop atTop ∧ Tendsto (fun n => ‖b n‖) atTop atTop := by
  dsimp only
  constructor
  · rintro ⟨hcl, hz⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    choose a ha b hb he using fun n => mem_sub.mp (hu n)
    refine ⟨⟨a, b, fun n => ⟨ha n, hb n⟩, hlim.congr (fun n => (he n).symm)⟩, ?_⟩
    rintro v w ⟨mem, lim⟩
    have both (R : ℝ) : ∀ᶠ n in atTop, R < ‖v n‖ ∧ R < ‖w n‖ := by
      obtain ⟨ε, hε, h⟩ := closed_sum_and_escape.2 hA hB z hz R
      exact (Metric.tendsto_nhds.mp lim ε hε).mono fun n hn => h _ (mem n).1 _ (mem n).2 hn
    exact ⟨Filter.tendsto_atTop.mpr fun R => (both R).mono fun _ h => h.1.le,
      Filter.tendsto_atTop.mpr fun R => (both R).mono fun _ h => h.2.le⟩
  · rintro ⟨⟨a, b, mem, lim⟩, escape⟩
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨_, fun n => sub_mem_sub (mem n).1 (mem n).2, lim⟩, ?_⟩
    rintro ⟨v, hv, w, hw, rfl⟩
    exact not_tendsto_const_atTop ‖v‖ atTop
      (escape (fun _ => v) (fun _ => w) ⟨fun _ => ⟨hv, hw⟩, tendsto_const_nhds⟩).1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem horizontal_dist (x y t : ℝ) :
    dist (!₂[x, t] : Plane) !₂[y, t] = |x - y| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem point_repr (p : Plane) : (!₂[p 0, p 1] : Plane) = p := by
  ext i; fin_cases i <;> rfl

private theorem first_nonzero {c : ℝ} (hc : 0 < c) {p : Plane} (hp : c ≤ p 0 * p 1) : p 0 ≠ 0 := by
  intro h; rw [h, zero_mul] at hp; linarith

/-- **The hyperbolic example has an entire line of missing differences.**
In the real Euclidean plane fix $c>0$. The region $F=\{(x,y):xy\ge c\}$ and the vertical
axis $H$ are disjoint closed sets. Their pointwise difference is exactly the complement of
$H$, hence dense and not closed. The Euclidean distances between pairs from $F,H$ have
infimum zero and none is zero. Both signs of the first coordinate occur in the difference.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.20, p. 53, asks for two closed planar sets whose difference is not closed. Appendix D,
p. 350, proposes the product superlevel set at level one and the vertical axis. The exact
difference for every positive level, its density and the nonattained distance are proved here. -/
theorem hyperbolic_missing_line {c : ℝ} (hc : 0 < c) :
    let F := {p : EuclideanSpace ℝ (Fin 2) | c ≤ p 0 * p 1}
    let H := {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0}
    let D := {r : ℝ | ∃ a ∈ F, ∃ b ∈ H, dist a b = r}
    IsClosed F ∧ IsClosed H ∧ Disjoint F H ∧ F - H = Hᶜ ∧
      Dense (F - H) ∧ ¬IsClosed (F - H) ∧ IsGLB D 0 ∧ 0 ∉ D := by
  intro F H D
  have coord (i : Fin 2) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have dis : Disjoint F H := disjoint_left.mpr fun _ ha hb => first_nonzero hc ha hb
  have diff : F - H = Hᶜ := by
    ext z; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      change a 0 - b 0 ≠ 0; change b 0 = 0 at hb; simp [hb, first_nonzero hc ha]
    · intro hz; change z 0 ≠ 0 at hz
      let t := c / z 0
      refine ⟨!₂[z 0, t], ?_, !₂[0, t - z 1], rfl, ?_⟩
      · change c ≤ z 0 * (c / z 0); field_simp; linarith
      · ext i; fin_cases i
        · change z 0 - 0 = z 0; simp
        · change t - (t - z 1) = z 1; ring
  have dense : Dense (F - H) := by
    intro z; apply Metric.mem_closure_iff.mpr
    intro ε hε; rw [diff]; by_cases hz : z 0 = 0
    · refine ⟨!₂[ε/2, z 1], show ε/2 ≠ 0 by positivity, ?_⟩
      calc
        dist z !₂[ε/2, z 1] = dist (!₂[z 0, z 1] : Plane) !₂[ε/2, z 1] := by rw [point_repr]
        _ = |z 0 - ε/2| := horizontal_dist ..
        _ < ε := by rw [hz, zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith
    · exact ⟨z, hz, by simpa using hε⟩
  have positive : ∀ v ∈ D, 0 < v := by
    rintro _ ⟨a, ha, b, hb, rfl⟩; apply dist_pos.mpr; rintro rfl; exact disjoint_left.mp dis ha hb
  refine ⟨isClosed_le continuous_const ((coord 0).mul (coord 1)),
    isClosed_eq (coord 0) continuous_const, dis, diff, dense, ?_, ?_, ?_⟩
  · intro h; have h0 := dense (0 : Plane); rw [h.closure_eq, diff] at h0; exact h0 rfl
  · refine ⟨fun v hv => (positive v hv).le, fun b low => ?_⟩
    by_contra! hb
    let x := b/2
    have hx : x ≠ 0 := (by dsimp [x]; positivity : 0 < x).ne'
    have near : x ∈ D := by
      refine ⟨!₂[x, c/x], ?_, !₂[0, c/x], rfl, ?_⟩
      · change c ≤ x * (c/x); rw [mul_comm, div_mul_cancel₀ _ hx]
      · rw [horizontal_dist, sub_zero, abs_of_pos (by dsimp [x]; positivity)]
    have := low near; dsimp [x] at this; linarith
  · intro h; exact lt_irrefl _ (positive 0 h)

/-- **Sharp distance to the vertical axis under a height cap.**
For $c>0$ and $R>0$ in the real Euclidean plane, restrict the region $xy\ge c$ to points
with $|y|\le R$. Among all pairs consisting of a point in this restricted region and any
point on the vertical axis, the least Euclidean distance is exactly $c/R$ and is attained.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.20, p. 53; Appendix D, p. 350, gives the untruncated level-one product region and
axis as a witness for nonclosedness. The height restriction and exact minimum are derived here. -/
theorem truncated_axis_gap {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    IsLeast {r : ℝ | ∃ p q : EuclideanSpace ℝ (Fin 2), c ≤ p 0 * p 1 ∧
      |p 1| ≤ R ∧ q 0 = 0 ∧ dist p q = r} (c / R) := by
  constructor
  · refine ⟨!₂[c/R, R], !₂[0, R], ?_, ?_, rfl, ?_⟩
    · change c ≤ c/R * R; rw [div_mul_cancel₀ _ hR.ne']
    · exact (abs_of_pos hR).le
    · rw [horizontal_dist, sub_zero, abs_of_pos (div_pos hc hR)]
  · rintro _ ⟨p, q, hp, cap, hq, rfl⟩
    have proj : |p 0| ≤ dist p q := by simpa [Real.dist_eq, hq] using PiLp.dist_apply_le p q 0
    apply (div_le_iff₀ hR).mpr
    calc
      c ≤ |p 0 * p 1| := hp.trans (le_abs_self _)
      _ = |p 0| * |p 1| := abs_mul ..
      _ ≤ dist p q * R := mul_le_mul proj cap (abs_nonneg _) dist_nonneg

end MathlibExt.Topology.MinkowskiEscape
