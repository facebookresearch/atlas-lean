/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # A student can be better than its teacher

A strong model is trained on the answers of a weaker one. Can the student be better than its
teacher, although it never sees the truth? It can, when the truth is one of its possible answers
and the set of its possible answers is convex. It is then not farther from the truth than the
teacher, and in squared loss the gain is at least the squared disagreement between the two, which
is positive when the teacher is not a possible student.

The student is the possible answer nearest to the teacher's: the nearest point in squared loss, and
in log-loss a point $s$ of least divergence $\mathrm{KL}(w \| s)$ from the teacher's law $w$.

* `norm_truth_sub_student_sq_le`: in squared loss, for a nonempty complete convex set of students
  and a truth $t$ in it, $\|t - s\|^2 + \|s - w\|^2 \le \|t - w\|^2$; for a truth at distance
  $\varepsilon$ from the set, the same bound holds up to $2\varepsilon\|s - w\|$.
* `klDiv_truth_student_le`: in log-loss, for a convex set of positive laws, a student $s$ of least
  divergence is characterized by $\sum_y w(y)q(y)/s(y) \le 1$ for every possible $q$, and for a
  positive teacher it is not farther than the teacher from any possible truth $p$:
  $\mathrm{KL}(p \| s) \le \mathrm{KL}(p \| w)$. The statement also allows positive functions of
  other total masses, with the same sums.
* `nonconvex_student_worse`: without convexity the student can be farther from the truth than the
  teacher, in both losses.
* `reversed_divergence_can_grow`: for a convex set, the divergence with the truth as its second
  argument can be larger for the student, $\mathrm{KL}(s \| p) > \mathrm{KL}(w \| p)$.

**Reading.** In squared loss the gain is at least the squared disagreement between the student and
the teacher. The two conditions are that the truth is a possible student and that averages of
possible students are possible students. Nothing is claimed on real networks, on finite samples or
on early stopping.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011 (not read; unverified)
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024 (not read; unverified)
* M. Charikar, C. Pabbaraju and K. Shiragur, *Quantifying the Gain in Weak-to-Strong
  Generalization*, NeurIPS 2024 (not read; unverified)
* C. Burns et al., *Weak-to-Strong Generalization: Eliciting Strong Capabilities With Weak
  Supervision*, ICML 2024 (not read; unverified)
-/

@[expose] public section

open Finset Real
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection (convexProjection)

namespace Cslib.MachineLearning.StudentAndWeakTeacher

/-! ### Squared loss -/

section Squared

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **In a real inner product space, for a nonempty complete convex set $C$ of students, a teacher
$w$ and the student $s$ nearest to $w$ in $C$, every truth $t$ satisfies
$\|t - s\|^2 \le \|t - w\|^2 - \|s - w\|^2 + 2\varepsilon \|s - w\|$, with $\varepsilon$ the
distance from $t$ to $C$; for a truth in the set, $\|t - s\|^2 + \|s - w\|^2 \le \|t - w\|^2$.**
This is the squared loss: the loss of a student $x$ is $\|t - x\|^2$, and the student is the point
$s$ of $C$ with $\|w - s\| = \inf_{x \in C} \|w - x\|$. For a truth in the set the student is not
farther from the truth than the teacher, and the gain is at least the squared disagreement
$\|s - w\|^2$, which is positive exactly when the teacher is not in the set; a teacher in the set
is its own student.

Source: for a truth in the set, the second inequality, by which the student gains at least its
squared disagreement with the teacher, is from M. Charikar, C. Pabbaraju and K. Shiragur,
*Quantifying the Gain in Weak-to-Strong Generalization*, NeurIPS 2024 (not read; unverified); it
follows from the characterization of the nearest-point projection by a variational inequality, see
e.g. H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
2011, Theorem 5.2 (not read; unverified), and it is a case of the firm nonexpansiveness of this
projection. Derived here, with its proof: the first inequality, for a truth at any distance from the
set. Training a strong model on the labels of a weaker one is studied in C. Burns et al.,
*Weak-to-Strong Generalization: Eliciting Strong Capabilities With Weak Supervision*, ICML 2024 (not
read; unverified). -/
theorem norm_truth_sub_student_sq_le {C : Set F} (hne : C.Nonempty) (hc : IsComplete C)
    (hv : Convex ℝ C) (t w : F) :
    let s := convexProjection C w
    ‖t - s‖ ^ 2 ≤ ‖t - w‖ ^ 2 - ‖s - w‖ ^ 2 + 2 * Metric.infDist t C * ‖s - w‖ ∧
    (t ∈ C → ‖t - s‖ ^ 2 + ‖s - w‖ ^ 2 ≤ ‖t - w‖ ^ 2) := by
  intro s
  open MathlibExt.Analysis.InnerProductSpace.ConvexProjection in
  -- The point `u` of `C` nearest to the truth is at distance `infDist t C`.
  have hu : ‖t - convexProjection C t‖ = Metric.infDist t C := by
    rw [convexProjection_norm_eq_iInf hne hc hv t, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]
  have huC : convexProjection C t ∈ C :=
    MathlibExt.Analysis.InnerProductSpace.ConvexProjection.convexProjection_mem hne hc hv t
  set u := convexProjection C t
  -- The variational inequality of the student, tested at `u`.
  have hvar : inner ℝ (w - s) (u - s) ≤ 0 :=
    MathlibExt.Analysis.InnerProductSpace.ConvexProjection.convexProjection_variational
      hne hc hv w u huC
  have hexp : ‖t - w‖ ^ 2 = ‖t - s‖ ^ 2 + 2 * inner ℝ (t - s) (s - w) + ‖s - w‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have hsplit : inner ℝ (t - s) (s - w) =
      inner ℝ (t - u) (s - w) - inner ℝ (w - s) (u - s) := by
    have h1 : t - s = (t - u) + (u - s) := by abel
    have h2 : s - w = -(w - s) := by abel
    rw [h1, inner_add_left, h2, inner_neg_right, inner_neg_right,
      real_inner_comm (w - s) (u - s)]
    ring
  have hcs : -(‖t - u‖ * ‖s - w‖) ≤ inner ℝ (t - u) (s - w) :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have hbound : ‖t - s‖ ^ 2 ≤ ‖t - w‖ ^ 2 - ‖s - w‖ ^ 2 + 2 * Metric.infDist t C * ‖s - w‖ := by
    rw [← hu]
    nlinarith
  refine ⟨hbound, fun ht ↦ ?_⟩
  -- For a truth in the set, this is the firm nonexpansiveness of the projection.
  have h := open MathlibExt.Analysis.InnerProductSpace.ConvexProjection in
    convexProjection_firmly_nonexpansive hne hc hv t w
  rw [MathlibExt.Analysis.InnerProductSpace.ConvexProjection.convexProjection_eq_self_of_mem
    hne hc hv ht, sub_self, zero_sub, norm_neg, norm_sub_rev w] at h
  exact h

end Squared

/-! ### Log-loss -/

section LogLoss

variable {Y : Type*} [Fintype Y]

/-- **On a finite set of answers, for a convex set $C$ of positive functions and a teacher
$w \ge 0$ of total mass $1$, a point $s$ of $C$ has the least divergence $\mathrm{KL}(w \| \cdot)$
on $C$ exactly when $\sum_y w(y)\, q(y)/s(y) \le 1$ for every $q \in C$; then, for a positive
teacher, the student $s$ is not farther than the teacher from any truth $p \in C$ of total mass
$1$: $\mathrm{KL}(p \| s) \le \mathrm{KL}(p \| w)$.** Let $Y$ be a finite set and write
$\mathrm{KL}(u \| v) = \sum_y u(y) \log(u(y)/v(y))$ for functions $u \ge 0$ and $v > 0$ on $Y$,
with $0 \log 0 = 0$ and the natural logarithm. Let $C$ be a convex set of functions with positive
values. When they are laws, these sums are divergences of laws. For functions $v$ of another total
mass the sum only extends the formula: it can be negative, and nothing is said on the laws obtained
by normalizing them. The existence of a point of least divergence is not claimed. Let $w$ be a law
on $Y$, the teacher, and $s \in C$. Then:

1. $\mathrm{KL}(w \| s) \le \mathrm{KL}(w \| q)$ for every $q \in C$ if and only if
   $\sum_y w(y)\, q(y)/s(y) \le 1$ for every $q \in C$;
2. if $\mathrm{KL}(w \| s) \le \mathrm{KL}(w \| q)$ for every $q \in C$ and $w(y) > 0$ for every
   $y$, then $\mathrm{KL}(p \| s) \le \mathrm{KL}(p \| w)$ for every $p \in C$ with
   $\sum_y p(y) = 1$.

The teacher is taken positive in the second item, where it is the second argument of a divergence;
the first item allows zeros.

Source: derived here, except the if part of item 1 when $C$ is the set of the mixtures of finitely
many positive laws: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, §5.6, (5.31)–(5.32), p. 104 (not read; unverified). Training a strong
model on the labels of a weaker one is studied in C. Burns et al., *Weak-to-Strong Generalization:
Eliciting Strong Capabilities With Weak Supervision*, ICML 2024 (not read; unverified). -/
theorem klDiv_truth_student_le {C : Set (Y → ℝ)} (hC : Convex ℝ C)
    (hpos : ∀ q ∈ C, ∀ y, 0 < q y) {w : Y → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    {s : Y → ℝ} (hs : s ∈ C) :
    ((∀ q ∈ C, ∑ y, w y * log (w y / s y) ≤ ∑ y, w y * log (w y / q y)) ↔
      ∀ q ∈ C, ∑ y, w y * q y / s y ≤ 1) ∧
    ((∀ q ∈ C, ∑ y, w y * log (w y / s y) ≤ ∑ y, w y * log (w y / q y)) → (∀ y, 0 < w y) →
      ∀ p ∈ C, ∑ y, p y = 1 → ∑ y, p y * log (p y / s y) ≤ ∑ y, p y * log (p y / w y)) := by
  have hs0 : ∀ y, 0 < s y := hpos s hs
  -- The first-order condition of a minimizer.
  have hfo : (∀ q ∈ C, ∑ y, w y * log (w y / s y) ≤ ∑ y, w y * log (w y / q y)) →
      ∀ q ∈ C, ∑ y, w y * q y / s y ≤ 1 := by
    intro hmin q hq
    set g : ℝ → ℝ := fun h ↦ ∑ y, w y * (q y - s y) / ((1 - h) * s y + h * q y) with hg
    -- For `0 < h < 1` the mixture is a possible student, so `g h ≤ 0`.
    have hle : ∀ h ∈ Set.Ioo (0 : ℝ) 1, g h ≤ 0 := by
      intro h ⟨h0, h1⟩
      have hmix : (1 - h) • s + h • q ∈ C := hC hs hq (by linarith) h0.le (by ring)
      have hmpos : ∀ y, 0 < (1 - h) * s y + h * q y := fun y ↦ by
        simpa using hpos _ hmix y
      have hm := hmin _ hmix
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
      -- Each term of the gap is `w log (mixture / s) ≥ w h (q - s) / mixture`.
      have hterm : ∀ y, h * (w y * (q y - s y) / ((1 - h) * s y + h * q y)) ≤
          w y * log (w y / ((1 - h) * s y + h * q y)) * (-1) + w y * log (w y / s y) * (-1) *
            (-1) := by
        intro y
        rcases (hw0 y).eq_or_lt with hwy | hwy
        · rw [← hwy]; simp
        have hlog : 1 - s y / ((1 - h) * s y + h * q y) ≤
            log (((1 - h) * s y + h * q y) / s y) := by
          have := one_sub_inv_le_log_of_pos (div_pos (hmpos y) (hs0 y))
          rwa [inv_div] at this
        rw [log_div hwy.ne' (hmpos y).ne', log_div hwy.ne' (hs0 y).ne']
        rw [log_div (hmpos y).ne' (hs0 y).ne'] at hlog
        have hfrac : h * (w y * (q y - s y) / ((1 - h) * s y + h * q y)) =
            w y * (1 - s y / ((1 - h) * s y + h * q y)) := by
          rw [one_sub_div (hmpos y).ne']
          ring
        rw [hfrac]
        nlinarith [mul_le_mul_of_nonneg_left hlog hwy.le]
      have hsum := sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y
      rw [← mul_sum] at hsum
      simp only [sum_add_distrib, ← sum_mul] at hsum
      have : h * g h ≤ 0 := by rw [hg]; linarith
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) h0
    -- Letting `h` decrease to `0`.
    have hcont : ContinuousAt g 0 := by
      rw [hg]
      have hy : ∀ y ∈ (univ : Finset Y),
          ContinuousAt (fun h : ℝ ↦ w y * (q y - s y) / ((1 - h) * s y + h * q y)) 0 := by
        intro y _
        refine continuousAt_const.div (by fun_prop) ?_
        simp [(hs0 y).ne']
      exact tendsto_finsetSum _ hy
    have hg0 : g 0 ≤ 0 := by
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh using hle h hh
    have hval : g 0 = ∑ y, w y * q y / s y - 1 := by
      simp only [hg, sub_zero, one_mul, zero_mul, add_zero]
      rw [← hw1, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sub, sub_div, mul_div_assoc (w y) (s y), div_self (hs0 y).ne', mul_one]
    linarith
  -- The converse, through `log x ≥ 1 - 1/x`.
  have hconv : (∀ q ∈ C, ∑ y, w y * q y / s y ≤ 1) →
      ∀ q ∈ C, ∑ y, w y * log (w y / s y) ≤ ∑ y, w y * log (w y / q y) := by
    intro hcond q hq
    have hq0 : ∀ y, 0 < q y := hpos q hq
    have hterm : ∀ y, w y - w y * q y / s y ≤ w y * log (w y / q y) - w y * log (w y / s y) := by
      intro y
      rcases (hw0 y).eq_or_lt with hwy | hwy
      · rw [← hwy]; simp
      have hlog : 1 - q y / s y ≤ log (s y / q y) := by
        have := one_sub_inv_le_log_of_pos (div_pos (hs0 y) (hq0 y))
        rwa [inv_div] at this
      rw [log_div hwy.ne' (hq0 y).ne', log_div hwy.ne' (hs0 y).ne']
      rw [log_div (hs0 y).ne' (hq0 y).ne'] at hlog
      have := mul_le_mul_of_nonneg_left hlog hwy.le
      have e : w y * (1 - q y / s y) = w y - w y * q y / s y := by ring
      nlinarith
    have hsum := sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y
    rw [sum_sub_distrib, sum_sub_distrib, hw1] at hsum
    linarith [hcond q hq]
  refine ⟨⟨hfo, hconv⟩, fun hmin hw p hp hp1 ↦ ?_⟩
  have hp0 : ∀ y, 0 < p y := hpos p hp
  have hcond := hfo hmin p hp
  -- The gap is `∑ p log (w / s) ≤ ∑ p (w / s - 1) ≤ 0`.
  have hterm : ∀ y, p y * log (p y / s y) - p y * log (p y / w y) ≤ p y * (w y / s y) - p y := by
    intro y
    rw [log_div (hp0 y).ne' (hs0 y).ne', log_div (hp0 y).ne' (hw y).ne']
    have hlog : log (w y / s y) ≤ w y / s y - 1 := log_le_sub_one_of_pos (div_pos (hw y) (hs0 y))
    rw [log_div (hw y).ne' (hs0 y).ne'] at hlog
    nlinarith [mul_le_mul_of_nonneg_left hlog (hp0 y).le]
  have hsum := sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y
  rw [sum_sub_distrib, sum_sub_distrib, hp1] at hsum
  have e : ∑ y, p y * (w y / s y) = ∑ y, w y * p y / s y :=
    sum_congr rfl fun y _ ↦ by ring
  linarith

end LogLoss

/-! ### Examples -/

/-- **Without convexity the student can be farther from the truth than the teacher: for the students
$\{0, 1\}$ on the line, the truth $0$ and the teacher $3/5$, the student is $1$; for the two laws
$p = (2/5, 1/10, 1/2)$, the truth, and $q = (1/2, 2/5, 1/10)$ and the teacher
$w = (2/5, 3/10, 3/10)$, $\mathrm{KL}(w \| q) < \mathrm{KL}(w \| p)$ and
$\mathrm{KL}(p \| q) > 3\, \mathrm{KL}(p \| w)$.** Write
$\mathrm{KL}(u \| v) = \sum_y u(y) \log(u(y)/v(y))$ for laws on three answers, with the natural
logarithm. In squared loss, $1$ is the only point of $\{0, 1\}$ nearest to $3/5$, and
$|0 - 3/5| < |0 - 1|$. In log-loss, for the set $\{p, q\}$ of two laws the student of least
divergence from the teacher is $q$, since $\mathrm{KL}(w \| q) < \mathrm{KL}(w \| p)$, and its
divergence from the truth is more than three times that of the teacher.

Source: derived here. -/
theorem nonconvex_student_worse :
    let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    let p : Fin 3 → ℝ := ![2 / 5, 1 / 10, 1 / 2]
    let q : Fin 3 → ℝ := ![1 / 2, 2 / 5, 1 / 10]
    let w : Fin 3 → ℝ := ![2 / 5, 3 / 10, 3 / 10]
    (∀ x : ℝ, x ∈ ({0, 1} : Set ℝ) → ‖(3 / 5 : ℝ) - 1‖ ≤ ‖(3 / 5 : ℝ) - x‖ ∧
      (‖(3 / 5 : ℝ) - x‖ = ‖(3 / 5 : ℝ) - 1‖ → x = 1)) ∧
    ‖(0 : ℝ) - 3 / 5‖ < ‖(0 : ℝ) - 1‖ ∧
    D w q < D w p ∧ 3 * D p w < D p q := by
  intro D p q w
  refine ⟨fun x hx ↦ ?_, by norm_num, ?_, ?_⟩
  · rcases hx with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  · simp only [D, p, q, w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    -- Ten times both sides are logarithms of rational numbers.
    have h : log ((4 / 5) ^ 4 * (3 / 4) ^ 3 * 3 ^ 3) < log (3 ^ 3 * (3 / 5) ^ 3 : ℝ) :=
      log_lt_log (by norm_num) (by norm_num)
    simp (disch := norm_num) only [log_mul, log_pow] at h
    push_cast at h
    linarith
  · simp only [D, p, q, w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    -- Ten times both sides are logarithms of rational numbers.
    have h : log ((1 / 3) ^ 3 * (5 / 3) ^ 15) < log ((4 / 5) ^ 4 * (1 / 4) * 5 ^ 5 : ℝ) :=
      log_lt_log (by norm_num) (by norm_num)
    simp (disch := norm_num) only [log_mul, log_pow] at h
    push_cast at h
    linarith

/-- **For the segment between $a = (2/5, 1/10, 1/2)$ and the truth $p = (2/5, 1/2, 1/10)$ and the
teacher $w = (3/5, 1/10, 3/10)$, the point $s = (2/5, 3/20, 9/20)$ of the segment has the least
divergence $\mathrm{KL}(w \| \cdot)$ on it, and $\mathrm{KL}(s \| p) > \mathrm{KL}(w \| p)$ although
$\mathrm{KL}(p \| s) < \mathrm{KL}(p \| w)$.** Write
$\mathrm{KL}(u \| v) = \sum_y u(y) \log(u(y)/v(y))$ for laws on three answers, with the natural
logarithm. The segment is a convex set of positive laws that contains the truth. So the student is
nearer to the truth than the teacher when the truth is the first argument of the divergence, and
farther when it is the second.

Source: derived here. -/
theorem reversed_divergence_can_grow :
    let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    let a : Fin 3 → ℝ := ![2 / 5, 1 / 10, 1 / 2]
    let p : Fin 3 → ℝ := ![2 / 5, 1 / 2, 1 / 10]
    let w : Fin 3 → ℝ := ![3 / 5, 1 / 10, 3 / 10]
    let s : Fin 3 → ℝ := ![2 / 5, 3 / 20, 9 / 20]
    s ∈ segment ℝ a p ∧ (∀ q ∈ segment ℝ a p, D w s ≤ D w q) ∧
    D w p < D s p ∧ D p s < D p w := by
  intro D a p w s
  have hseg : ∀ q ∈ segment ℝ a p, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ q = α • a + β • p :=
    fun q ⟨α, β, hα, hβ, hαβ, hq⟩ ↦ ⟨α, β, hα, hβ, hαβ, hq.symm⟩
  -- Every point of the segment is a positive law.
  have hpos : ∀ q ∈ segment ℝ a p, ∀ y, 0 < q y := by
    intro q hq y
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hseg q hq
    fin_cases y <;> simp [a, p] <;> nlinarith
  have hsC : s ∈ segment ℝ a p := by
    refine ⟨7 / 8, 1 / 8, by norm_num, by norm_num, by norm_num, ?_⟩
    funext y
    fin_cases y <;> simp [a, p, s] <;> norm_num
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by fin_cases y <;> simp [w] <;> norm_num
  have hw1 : ∑ y, w y = 1 := by simp [w, Fin.sum_univ_three]; norm_num
  have hmin : ∀ q ∈ segment ℝ a p, D w s ≤ D w q := by
    refine (klDiv_truth_student_le (convex_segment a p) hpos hw0 hw1 hsC).1.2 fun q hq ↦ ?_
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hseg q hq
    simp only [w, s, a, p, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linarith
  refine ⟨hsC, hmin, ?_, ?_⟩
  · simp only [D, p, w, s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    -- Twenty times both sides are logarithms of rational numbers.
    have h : log ((3 / 2) ^ 12 * (1 / 5) ^ 2 * 3 ^ 6) < log ((3 / 10) ^ 3 * (9 / 2) ^ 9 : ℝ) :=
      log_lt_log (by norm_num) (by norm_num)
    simp (disch := norm_num) only [log_mul, log_pow] at h
    push_cast at h
    linarith
  · simp only [D, p, w, s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    -- Ten times both sides are logarithms of rational numbers.
    have h : log ((10 / 3) ^ 5 * (2 / 9)) < log ((2 / 3) ^ 4 * 5 ^ 5 * (1 / 3) : ℝ) :=
      log_lt_log (by norm_num) (by norm_num)
    simp (disch := norm_num) only [log_mul, log_pow] at h
    push_cast at h
    linarith

end Cslib.MachineLearning.StudentAndWeakTeacher
