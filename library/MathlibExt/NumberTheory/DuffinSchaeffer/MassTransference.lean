/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A mass transference principle on the real line

The mass transference principle of V. Beresnevich and S. Velani (*A mass transference principle
and the Duffin–Schaeffer conjecture for Hausdorff measures*, Ann. of Math. 164 (2006), 971–992,
arXiv:math/0412141, Theorem 2) transfers full Lebesgue measure statements about limsup sets of
enlarged balls into Hausdorff measure statements about the limsup set of the original balls.
This file proves the consequence for Hausdorff dimension on the real line with the dimension
function $r \mapsto r^s$, $0 < s \le 1$.

## Main statements

* `MassTransferenceDimStatement`: if almost every point of $[0, 1]$ lies in infinitely many of
  the closed balls $B(x_i, r_i^s)$, where $r_i \to 0$, then the set of points of $[0, 1]$ lying
  in infinitely many of the balls $B(x_i, r_i)$ has Hausdorff dimension at least $s$.
* `massTransferenceDimStatement`: the proof of this statement.

## Proof

Fix $0 < t < s < 1$. A Cantor-type construction builds a tree of closed balls: the root is
$[0, 1]$, and the children of a ball $J$ of radius $\ell$ are balls $B(x_i, r_i)$ with
$r_i$ small, whose enlargements $B(x_i, r_i^s)$ are disjoint, lie in $J$ and have total length at
least $\ell / 5$ (Vitali covering lemma and the full measure hypothesis). Weights are
distributed from a parent to its children proportionally to $r_i^s$. Every set of diameter $d$
meets nodes of total weight at most $100 d^t$ at every deep enough level, and every node meets
the intersection $K$ of all levels, so a compactness argument shows that the outer measure built
from these weights is at least $1$ on $K$ while it is at most $100 \operatorname{diam}^t$ on
small sets. Hence $\mu_H^t(K) > 0$, and $K$ lies in the limsup set of the balls $B(x_i, r_i)$.
This is a simplified form of the argument of Beresnevich and Velani, sufficient for the
dimension statement.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Filter Set Metric NNReal ENNReal
open scoped Topology

/-- **Mass transference principle, Hausdorff dimension form, on the real line** (after
Beresnevich–Velani, *A mass transference principle and the Duffin–Schaeffer conjecture for
Hausdorff measures*, Theorem 2, with $f(r) = r^s$ and $k = 1$). For a countable family of closed
balls $B(x_i, r_i)$ in $\mathbb{R}$ with $r_i \ge 0$ and $r_i \to 0$ along the cofinite filter,
and $0 < s \le 1$: if almost every $y \in [0, 1]$ lies in $B(x_i, r_i^s)$ for infinitely many
$i$, then the set of $y \in [0, 1]$ lying in $B(x_i, r_i)$ for infinitely many $i$ has
Hausdorff dimension at least $s$. -/
def MassTransferenceDimStatement : Prop :=
  ∀ (ι : Type) [Countable ι] (x r : ι → ℝ) (s : ℝ≥0), (∀ i, 0 ≤ r i) →
    Tendsto r cofinite (𝓝 0) → 0 < s → s ≤ 1 →
    (∀ᵐ y ∂MeasureTheory.volume,
      y ∈ Icc (0 : ℝ) 1 → {i | y ∈ closedBall (x i) (r i ^ (s : ℝ))}.Infinite) →
    (s : ℝ≥0∞) ≤ dimH (Icc (0 : ℝ) 1 ∩ {y | {i | y ∈ closedBall (x i) (r i)}.Infinite})

end MathlibExt.NumberTheory.DuffinSchaeffer

namespace MathlibExt.NumberTheory.DuffinSchaeffer.MassTransference

open Filter Set Metric NNReal ENNReal _root_.MeasureTheory
open scoped Topology

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- The data of the Cantor construction: balls $B(x_i, r_i)$, exponents $0 < t < s < 1$ and
the hypothesis that almost every point of $[0,1]$ lies in infinitely many enlarged balls
$B(x_i, r_i^s)$ of positive radius. -/
structure Data (ι : Type*) where
  /-- The centres $x_i$ of the balls. -/
  x : ι → ℝ
  /-- The radii $r_i$ of the balls. -/
  r : ι → ℝ
  /-- The exponent $s$ of the enlarged balls $B(x_i, r_i^s)$. -/
  s : ℝ
  /-- The target exponent $t < s$ of the Cantor construction. -/
  t : ℝ
  t_pos : 0 < t
  t_lt_s : t < s
  s_lt_one : s < 1
  r_nonneg : ∀ i, 0 ≤ r i
  tendsto_r : Tendsto r cofinite (𝓝 0)
  ae_mem : ∀ᵐ y ∂volume, y ∈ Icc (0 : ℝ) 1 →
    {i | 0 < r i ∧ y ∈ closedBall (x i) (r i ^ s)}.Infinite

namespace Data

variable {ι : Type*} (D : Data ι)

private lemma s_pos : 0 < D.s := D.t_pos.trans D.t_lt_s

private lemma t_le_one : D.t ≤ 1 := (D.t_lt_s.trans D.s_lt_one).le

/-- A radius below which children are small enough. -/
private noncomputable def rho (ℓ : ℝ) : ℝ :=
  min (ℓ / 2) (min ((1 / 2) ^ (1 - D.s)⁻¹) ((1 / (10 * ℓ ^ (D.t - 1))) ^ (D.s - D.t)⁻¹))

private lemma rho_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < D.rho ℓ := by
  have h1 : 0 < 10 * ℓ ^ (D.t - 1) := by positivity
  unfold rho
  refine lt_min (by positivity) (lt_min (by positivity) ?_)
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma rho_spec {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hρℓ : ρ ≤ D.rho ℓ) :
    ρ ≤ ℓ / 2 ∧ ρ ≤ 1 ∧ 2 * ρ ≤ ρ ^ D.s ∧ 10 * ℓ ^ (D.t - 1) * ρ ^ (D.s - D.t) ≤ 1 := by
  have hs1 : 0 < 1 - D.s := by linarith [D.s_lt_one]
  have hst : 0 < D.s - D.t := by linarith [D.t_lt_s]
  have hL : 0 < 10 * ℓ ^ (D.t - 1) := by positivity
  have h1 : ρ ≤ ℓ / 2 := hρℓ.trans (min_le_left _ _)
  have h2 : ρ ≤ (1 / 2) ^ (1 - D.s)⁻¹ := hρℓ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ρ ≤ (1 / (10 * ℓ ^ (D.t - 1))) ^ (D.s - D.t)⁻¹ :=
    hρℓ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2' : ρ ^ (1 - D.s) ≤ 1 / 2 := by
    calc ρ ^ (1 - D.s) ≤ ((1 / 2 : ℝ) ^ (1 - D.s)⁻¹) ^ (1 - D.s) :=
          Real.rpow_le_rpow hρ.le h2 hs1.le
      _ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hs1.ne'
  have h3' : ρ ^ (D.s - D.t) ≤ 1 / (10 * ℓ ^ (D.t - 1)) := by
    calc ρ ^ (D.s - D.t) ≤ ((1 / (10 * ℓ ^ (D.t - 1))) ^ (D.s - D.t)⁻¹) ^ (D.s - D.t) :=
          Real.rpow_le_rpow hρ.le h3 hst.le
      _ = 1 / (10 * ℓ ^ (D.t - 1)) := Real.rpow_inv_rpow (by positivity) hst.ne'
  refine ⟨h1, ?_, ?_, ?_⟩
  · calc ρ ≤ (1 / 2) ^ (1 - D.s)⁻¹ := h2
      _ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (inv_nonneg.2 hs1.le)
  · have hsplit : ρ = ρ ^ D.s * ρ ^ (1 - D.s) := by
      rw [← Real.rpow_add hρ]; simp
    have hpos : 0 ≤ ρ ^ D.s := by positivity
    calc 2 * ρ = 2 * (ρ ^ D.s * ρ ^ (1 - D.s)) := by rw [← hsplit]
      _ ≤ 2 * (ρ ^ D.s * (1 / 2)) := by gcongr
      _ = ρ ^ D.s := by ring
  · calc 10 * ℓ ^ (D.t - 1) * ρ ^ (D.s - D.t) ≤ 10 * ℓ ^ (D.t - 1) * (1 / (10 * ℓ ^ (D.t - 1))) :=
          by gcongr
      _ = 1 := by field_simp

/-- **Vitali step.** Inside a closed ball $J = B(c, \ell) \subseteq [0, 1]$ there are finitely
many indices $i$ with $0 < r_i \le \rho$, whose enlarged balls $B(x_i, r_i^s)$ are disjoint,
contained in $J$, and of total length at least $\ell / 5$. -/
private lemma exists_children [Countable ι] {c ℓ : ℝ} (hℓ : 0 < ℓ)
    (hJ : closedBall c ℓ ⊆ Icc 0 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset ι, (∀ i ∈ F, 0 < D.r i ∧ D.r i ≤ ρ ∧
        closedBall (D.x i) (D.r i ^ D.s) ⊆ closedBall c ℓ) ∧
      (F : Set ι).PairwiseDisjoint (fun i => closedBall (D.x i) (D.r i ^ D.s)) ∧
      ℓ / 5 ≤ ∑ i ∈ F, 2 * D.r i ^ D.s := by
  set T : Set ι := {i | 0 < D.r i ∧ D.r i ≤ ρ ∧
    closedBall (D.x i) (D.r i ^ D.s) ⊆ closedBall c ℓ} with hT
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T D.x (fun i => D.r i ^ D.s) (ρ ^ D.s)
    (fun i hi => Real.rpow_le_rpow (D.r_nonneg i) hi.2.1 D.s_pos.le) 5 (by norm_num)
  have hcover : ∀ᵐ y ∂volume, y ∈ ball c ℓ →
      y ∈ ⋃ b ∈ u, closedBall (D.x b) (5 * D.r b ^ D.s) := by
    filter_upwards [D.ae_mem] with y hy hyb
    have hyI : y ∈ Icc (0 : ℝ) 1 := hJ (ball_subset_closedBall hyb)
    have hyc : dist y c < ℓ := mem_ball.1 hyb
    set η := (ℓ - dist y c) / 2 with hη_def
    have hη : 0 < η := by rw [hη_def]; linarith
    set δ := min ρ (η ^ D.s⁻¹) with hδ_def
    have hδ : 0 < δ := lt_min hρ (Real.rpow_pos_of_pos hη _)
    have hfin : {i | ¬ D.r i < δ}.Finite := D.tendsto_r.eventually (gt_mem_nhds hδ)
    obtain ⟨i, ⟨hri, hyi⟩, hiδ⟩ := ((hy hyI).sdiff hfin).nonempty
    have hiδ' : D.r i < δ := by simpa using hiδ
    have hrs : D.r i ^ D.s ≤ η := by
      calc D.r i ^ D.s ≤ (η ^ D.s⁻¹) ^ D.s :=
            Real.rpow_le_rpow (D.r_nonneg i) (hiδ'.le.trans (min_le_right _ _)) D.s_pos.le
        _ = η := Real.rpow_inv_rpow hη.le D.s_pos.ne'
    have hiT : i ∈ T := by
      refine ⟨hri, hiδ'.le.trans (min_le_left _ _), ?_⟩
      intro z hz
      rw [mem_closedBall] at hz hyi ⊢
      have h4 := dist_triangle4 z (D.x i) y c
      rw [dist_comm (D.x i) y] at h4
      linarith
    obtain ⟨b, hbu, hb⟩ := hcov i hiT
    exact mem_biUnion hbu (hb hyi)
  have hvol : volume (ball c ℓ) ≤ ∑' b : u, volume (closedBall (D.x b) (5 * D.r b ^ D.s)) :=
    (measure_mono_ae hcover).trans (measure_biUnion_le volume u.to_countable _)
  simp only [Real.volume_ball, Real.volume_closedBall] at hvol
  have hvol' : ENNReal.ofReal (2 * ℓ) ≤ 5 * ∑' b : u, ENNReal.ofReal (2 * D.r b ^ D.s) := by
    rw [← ENNReal.tsum_mul_left]
    refine hvol.trans (le_of_eq (tsum_congr fun b => ?_))
    rw [show 2 * (5 * D.r b ^ D.s) = 5 * (2 * D.r b ^ D.s) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    simp
  have hlt : ENNReal.ofReal (ℓ / 5) < ∑' b : u, ENNReal.ofReal (2 * D.r b ^ D.s) := by
    by_contra hle
    push Not at hle
    have h5 : 5 * ∑' b : u, ENNReal.ofReal (2 * D.r b ^ D.s) ≤ ENNReal.ofReal ℓ := by
      calc 5 * ∑' b : u, ENNReal.ofReal (2 * D.r b ^ D.s) ≤ 5 * ENNReal.ofReal (ℓ / 5) := by
            gcongr
        _ = ENNReal.ofReal ℓ := by
            rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have h6 : ENNReal.ofReal ℓ < ENNReal.ofReal (2 * ℓ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    exact absurd (hvol'.trans h5) (not_le.2 h6)
  rw [tsum_eq_iSup_sum] at hlt
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hlt
  refine ⟨S.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hi
    exact huT b.2
  · refine hdisj.subset ?_
    intro i hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hi)
    exact b.2
  · rw [Finset.sum_map]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by have := D.r_nonneg b; positivity)] at hS
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hS).le

/-! ### The tree of balls -/

/-- Radius of the ball of a node. -/
private noncomputable def rad : List ι → ℝ
  | [] => 1 / 2
  | i :: _ => D.r i

/-- Center of the ball of a node. -/
private noncomputable def ctr : List ι → ℝ
  | [] => 1 / 2
  | i :: _ => D.x i

/-- A node is good when its ball has positive radius and lies in $[0, 1]$. -/
private def Good (p : List ι) : Prop :=
  0 < D.rad p ∧ closedBall (D.ctr p) (D.rad p) ⊆ Icc 0 1

open scoped Classical in
/-- Children of a node. -/
private noncomputable def ch [Countable ι] (p : List ι) : Finset ι :=
  if h : D.Good p then (D.exists_children h.1 h.2 (D.rho_pos h.1)).choose else ∅

/-- Total $s$-length of the children of a node. -/
private noncomputable def S [Countable ι] (p : List ι) : ℝ :=
  ∑ i ∈ D.ch p, 2 * D.r i ^ D.s

/-- Weight of a node. -/
private noncomputable def w [Countable ι] : List ι → ℝ
  | [] => 1
  | i :: p => w p * (2 * D.r i ^ D.s) / D.S p

open scoped Classical in
/-- Nodes `n` levels below `v`. -/
private noncomputable def lvl [Countable ι] (v : List ι) : ℕ → Finset (List ι)
  | 0 => {v}
  | n + 1 => (lvl v n).biUnion fun p => (D.ch p).image (· :: p)

open scoped Classical in
/-- Total weight of the nodes of level `n` whose balls meet `A`. -/
private noncomputable def nu [Countable ι] (n : ℕ) (A : Set ℝ) : ℝ :=
  ∑ p ∈ (D.lvl [] n).filter (fun p => (closedBall (D.ctr p) (D.rad p) ∩ A).Nonempty), D.w p

/-- The invariant of nodes: good, with weight at most $2 \cdot \mathrm{rad}^t$. -/
private def Inv [Countable ι] (p : List ι) : Prop :=
  D.Good p ∧ D.w p ≤ 2 * D.rad p ^ D.t

variable [Countable ι]

private lemma ch_spec {p : List ι} (h : D.Good p) :
    (∀ i ∈ D.ch p, 0 < D.r i ∧ D.r i ≤ D.rho (D.rad p) ∧
        closedBall (D.x i) (D.r i ^ D.s) ⊆ closedBall (D.ctr p) (D.rad p)) ∧
      (↑(D.ch p) : Set ι).PairwiseDisjoint (fun i => closedBall (D.x i) (D.r i ^ D.s)) ∧
      D.rad p / 5 ≤ D.S p := by
  have := (D.exists_children h.1 h.2 (D.rho_pos h.1)).choose_spec
  unfold S ch
  simp only [h, ↓reduceDIte]
  exact this

private lemma child_props {p : List ι} (h : D.Good p) {i : ι} (hi : i ∈ D.ch p) :
    0 < D.r i ∧ D.r i ≤ D.rad p / 2 ∧ D.r i ≤ 1 ∧ 2 * D.r i ≤ D.r i ^ D.s ∧
      10 * D.rad p ^ (D.t - 1) * D.r i ^ (D.s - D.t) ≤ 1 ∧
      closedBall (D.x i) (D.r i ^ D.s) ⊆ closedBall (D.ctr p) (D.rad p) := by
  obtain ⟨hr, hρ, hU⟩ := (D.ch_spec h).1 i hi
  obtain ⟨h1, h2, h3, h4⟩ := D.rho_spec h.1 hr hρ
  exact ⟨hr, h1, h2, h3, h4, hU⟩

private lemma r_le_rpow {p : List ι} (h : D.Good p) {i : ι} (hi : i ∈ D.ch p) :
    D.r i ≤ D.r i ^ D.s := by
  have := D.child_props h hi
  linarith [this.1]

private lemma ball_cons_subset {p : List ι} (h : D.Good p) {i : ι} (hi : i ∈ D.ch p) :
    closedBall (D.x i) (D.r i) ⊆ closedBall (D.ctr p) (D.rad p) :=
  (closedBall_subset_closedBall (D.r_le_rpow h hi)).trans (D.child_props h hi).2.2.2.2.2

private lemma good_cons {p : List ι} (h : D.Good p) {i : ι} (hi : i ∈ D.ch p) :
    D.Good (i :: p) :=
  ⟨(D.child_props h hi).1, (D.ball_cons_subset h hi).trans h.2⟩

private lemma S_pos {p : List ι} (h : D.Good p) : 0 < D.S p :=
  lt_of_lt_of_le (by linarith [h.1]) (D.ch_spec h).2.2

private lemma ch_nonempty {p : List ι} (h : D.Good p) : (D.ch p).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have := D.S_pos h
  simp [S, he] at this

private lemma S_nonneg (p : List ι) : 0 ≤ D.S p :=
  Finset.sum_nonneg fun i _ => by have := D.r_nonneg i; positivity

private lemma w_nonneg (p : List ι) : 0 ≤ D.w p := by
  induction p with
  | nil => simp [w]
  | cons i p ih =>
    have := D.r_nonneg i
    have := D.S_nonneg p
    simp only [w]
    positivity

private lemma sum_w_children {p : List ι} (h : D.Good p) :
    ∑ i ∈ D.ch p, D.w (i :: p) = D.w p := by
  simp only [w]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc,
    show (∑ i ∈ D.ch p, 2 * D.r i ^ D.s) = D.S p from rfl, div_self (D.S_pos h).ne', mul_one]

omit [Countable ι] in
private lemma good_nil : D.Good ([] : List ι) := by
  refine ⟨by simp [rad], ?_⟩
  simp only [ctr, rad, Real.closedBall_eq_Icc]
  norm_num

private lemma inv_nil : D.Inv ([] : List ι) := by
  refine ⟨D.good_nil, ?_⟩
  simp only [w, rad]
  have : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ D.t :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) D.t_le_one
  rw [Real.rpow_one] at this
  linarith

private lemma inv_cons {p : List ι} (h : D.Inv p) {i : ι} (hi : i ∈ D.ch p) :
    D.Inv (i :: p) := by
  refine ⟨D.good_cons h.1 hi, ?_⟩
  obtain ⟨hr, -, -, -, hcond, -⟩ := D.child_props h.1 hi
  have hℓ := h.1.1
  have hS := (D.ch_spec h.1).2.2
  set ℓ := D.rad p
  have hwp := D.w_nonneg p
  calc D.w (i :: p) = D.w p * (2 * D.r i ^ D.s) / D.S p := rfl
    _ ≤ (2 * ℓ ^ D.t) * (2 * D.r i ^ D.s) / (ℓ / 5) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hS
        exact mul_le_mul_of_nonneg_right h.2 (by positivity)
    _ = 2 * D.r i ^ D.t * (10 * ℓ ^ (D.t - 1) * D.r i ^ (D.s - D.t)) := by
        have hsplit : D.r i ^ D.s = D.r i ^ D.t * D.r i ^ (D.s - D.t) := by
          rw [← Real.rpow_add hr]; ring_nf
        rw [Real.rpow_sub_one hℓ.ne', hsplit]
        field_simp
        ring
    _ ≤ 2 * D.r i ^ D.t * 1 := by gcongr
    _ = 2 * D.rad (i :: p) ^ D.t := by simp [rad]

open scoped Classical in
private lemma lvl_succ_top (v : List ι) (n : ℕ) :
    D.lvl v (n + 1) = (D.ch v).biUnion fun i => D.lvl (i :: v) n := by
  induction n with
  | zero =>
    simp only [lvl, Finset.singleton_biUnion]
    exact Finset.biUnion_singleton.symm
  | succ n ih =>
    rw [show D.lvl v (n + 1 + 1) = (D.lvl v (n + 1)).biUnion fun p => (D.ch p).image (· :: p)
      from rfl, ih, Finset.biUnion_biUnion]
    rfl

open scoped Classical in
private lemma mem_lvl {v : List ι} (hv : D.Inv v) {n : ℕ} {p : List ι} (hp : p ∈ D.lvl v n) :
    D.Inv p ∧ closedBall (D.ctr p) (D.rad p) ⊆ closedBall (D.ctr v) (D.rad v) ∧
      D.rad p ≤ D.rad v / 2 ^ n := by
  induction n generalizing p with
  | zero =>
    rw [show D.lvl v 0 = {v} from rfl, Finset.mem_singleton] at hp
    subst hp
    simp [hv]
  | succ n ih =>
    rw [show D.lvl v (n + 1) = (D.lvl v n).biUnion fun p => (D.ch p).image (· :: p)
      from rfl] at hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hpq
    obtain ⟨hqi, hqs, hqr⟩ := ih hq
    refine ⟨D.inv_cons hqi hi, (D.ball_cons_subset hqi.1 hi).trans hqs, ?_⟩
    have := (D.child_props hqi.1 hi).2.1
    calc D.rad (i :: q) = D.r i := rfl
      _ ≤ D.rad q / 2 := this
      _ ≤ D.rad v / 2 ^ n / 2 := by gcongr
      _ = D.rad v / 2 ^ (n + 1) := by rw [pow_succ]; ring

open scoped Classical in
private lemma sum_lvl {v : List ι} (hv : D.Inv v) (n : ℕ) :
    ∑ p ∈ D.lvl v n, D.w p = D.w v := by
  induction n with
  | zero => simp [lvl]
  | succ n ih =>
    rw [show D.lvl v (n + 1) = (D.lvl v n).biUnion fun p => (D.ch p).image (· :: p) from rfl]
    rw [Finset.sum_biUnion]
    · rw [← ih]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_image (fun i _ j _ hij => (List.cons_eq_cons.1 hij).1)]
      exact D.sum_w_children (D.mem_lvl hv hp).1.1
    · intro p _ q _ hpq
      refine Finset.disjoint_left.2 fun a ha hb => hpq ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hb
      exact ((List.cons_eq_cons.1 hj).2).symm

private lemma sum_filter_le_w {v : List ι} (hv : D.Inv v) (n : ℕ) (P : List ι → Prop)
    [DecidablePred P] :
    ∑ p ∈ (D.lvl v n).filter P, D.w p ≤ D.w v := by
  rw [← D.sum_lvl hv n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => D.w_nonneg p

open scoped Classical in
/-- **The mass bound.** For a node `v` and a set `A` of diameter at most `d`, the nodes
`n` levels below `v` that meet `A` have total weight at most $100 d^t$, provided
$\mathrm{rad}(v) \le 2^n d$. -/
private lemma nu_le_aux (n : ℕ) : ∀ v : List ι, D.Inv v → ∀ (A : Set ℝ) (d : ℝ), 0 < d →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ d) → D.rad v ≤ 2 ^ n * d →
    ∑ p ∈ (D.lvl v n).filter (fun p => (closedBall (D.ctr p) (D.rad p) ∩ A).Nonempty),
      D.w p ≤ 100 * d ^ D.t := by
  have hcase1 : ∀ (m : ℕ) (v : List ι), D.Inv v → ∀ (A : Set ℝ) (d : ℝ), 0 < d →
      D.rad v ≤ d →
      ∑ p ∈ (D.lvl v m).filter (fun p => (closedBall (D.ctr p) (D.rad p) ∩ A).Nonempty),
        D.w p ≤ 100 * d ^ D.t := by
    intro m v hv A d hd h1
    have hdt : 0 ≤ d ^ D.t := Real.rpow_nonneg hd.le _
    calc _ ≤ D.w v := D.sum_filter_le_w hv m _
      _ ≤ 2 * D.rad v ^ D.t := hv.2
      _ ≤ 2 * d ^ D.t := by
          have := Real.rpow_le_rpow hv.1.1.le h1 D.t_pos.le
          linarith
      _ ≤ 100 * d ^ D.t := by linarith
  induction n with
  | zero =>
    intro v hv A d hd _ hvd
    exact hcase1 0 v hv A d hd (by simpa using hvd)
  | succ m ih =>
    intro v hv A d hd hA hvd
    by_cases h1 : D.rad v ≤ d
    · exact hcase1 (m + 1) v hv A d hd h1
    push Not at h1
    have spec := D.ch_spec hv.1
    rw [D.lvl_succ_top, Finset.filter_biUnion]
    refine (sum_biUnion_le_of_nonneg _ _ _ D.w_nonneg).trans ?_
    by_cases h2 : ∃ i ∈ D.ch v, (closedBall (D.x i) (D.r i) ∩ A).Nonempty ∧
        d < D.r i ^ D.s - D.r i
    · obtain ⟨i0, hi0, ⟨p0, hp0J, hp0A⟩, hdi⟩ := h2
      have hAU : A ⊆ closedBall (D.x i0) (D.r i0 ^ D.s) := by
        intro a ha
        rw [mem_closedBall] at hp0J ⊢
        have := hA a ha p0 hp0A
        linarith [dist_triangle a p0 (D.x i0)]
      rw [Finset.sum_eq_single i0]
      · refine ih (i0 :: v) (D.inv_cons hv hi0) A d hd hA ?_
        have := (D.child_props hv.1 hi0).2.1
        calc D.rad (i0 :: v) = D.r i0 := rfl
          _ ≤ D.rad v / 2 := this
          _ ≤ 2 ^ (m + 1) * d / 2 := by gcongr
          _ = 2 ^ m * d := by rw [pow_succ]; ring
      · intro j hj hji
        refine Finset.sum_eq_zero fun p hp => ?_
        exfalso
        obtain ⟨hpl, z, hzJ, hzA⟩ := Finset.mem_filter.1 hp
        have hsub := (D.mem_lvl (D.inv_cons hv hj) hpl).2.1
        have hzU : z ∈ closedBall (D.x j) (D.r j ^ D.s) :=
          closedBall_subset_closedBall (D.r_le_rpow hv.1 hj) (hsub hzJ)
        exact Set.disjoint_left.1 (spec.2.1 (Finset.mem_coe.2 hj) (Finset.mem_coe.2 hi0) hji)
          hzU (hAU hzA)
      · intro h
        exact absurd hi0 h
    · push Not at h2
      have hinner : ∀ i ∈ D.ch v,
          ∑ p ∈ (D.lvl (i :: v) m).filter
              (fun p => (closedBall (D.ctr p) (D.rad p) ∩ A).Nonempty), D.w p ≤
            if (closedBall (D.x i) (D.r i) ∩ A).Nonempty then D.w (i :: v) else 0 := by
        intro i hi
        split_ifs with hne
        · exact D.sum_filter_le_w (D.inv_cons hv hi) m _
        · refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
          exfalso
          obtain ⟨hpl, z, hzJ, hzA⟩ := Finset.mem_filter.1 hp
          exact hne ⟨z, (D.mem_lvl (D.inv_cons hv hi) hpl).2.1 hzJ, hzA⟩
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [← Finset.sum_filter]
      set M := (D.ch v).filter (fun i => (closedBall (D.x i) (D.r i) ∩ A).Nonempty) with hM
      have hw : ∑ i ∈ M, D.w (i :: v) = D.w v / D.S v * ∑ i ∈ M, 2 * D.r i ^ D.s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w]
        ring
      have hlen : ∑ i ∈ M, 2 * D.r i ^ D.s ≤ 10 * d := by
        rcases A.eq_empty_or_nonempty with hAe | ⟨a0, ha0⟩
        · have hMe : M = ∅ := by
            rw [hM, Finset.filter_eq_empty_iff]
            intro i _
            simp [hAe]
          rw [hMe, Finset.sum_empty]
          positivity
        · have hsub : ∀ i ∈ M, closedBall (D.x i) (D.r i ^ D.s) ⊆ closedBall a0 (5 * d) := by
            intro i hi z hz
            obtain ⟨hich, p, hpJ, hpA⟩ := Finset.mem_filter.1 hi
            have hrd := h2 i hich ⟨p, hpJ, hpA⟩
            have h2r := (D.child_props hv.1 hich).2.2.2.1
            have hr0 := D.r_nonneg i
            rw [mem_closedBall] at hz hpJ ⊢
            have hpa := hA p hpA a0 ha0
            have h4 := dist_triangle4 z (D.x i) p a0
            rw [dist_comm (D.x i) p] at h4
            linarith
          have hdisjM : (↑M : Set ι).PairwiseDisjoint
              (fun i => closedBall (D.x i) (D.r i ^ D.s)) :=
            spec.2.1.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
          have hvol := measure_biUnion_finset (μ := volume) hdisjM
            (fun i _ => measurableSet_closedBall)
          have hle : volume (⋃ i ∈ M, closedBall (D.x i) (D.r i ^ D.s)) ≤
              volume (closedBall a0 (5 * d)) := measure_mono (iUnion₂_subset hsub)
          rw [hvol, Real.volume_closedBall] at hle
          simp only [Real.volume_closedBall] at hle
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have := D.r_nonneg i; positivity)] at hle
          have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
          linarith
      rw [hw]
      have hℓ := hv.1.1
      have hS := spec.2.2
      have hwv := hv.2
      have hsum0 : 0 ≤ ∑ i ∈ M, 2 * D.r i ^ D.s :=
        Finset.sum_nonneg fun i _ => by have := D.r_nonneg i; positivity
      calc D.w v / D.S v * ∑ i ∈ M, 2 * D.r i ^ D.s
          ≤ (2 * D.rad v ^ D.t) / (D.rad v / 5) * (10 * d) := by
            apply mul_le_mul _ hlen hsum0 (by positivity)
            exact div_le_div₀ (by positivity) hwv (by positivity) hS
        _ = 100 * d * D.rad v ^ (D.t - 1) := by
            rw [Real.rpow_sub_one hℓ.ne']
            field_simp
            ring
        _ ≤ 100 * d * d ^ (D.t - 1) := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hd h1.le (by linarith [D.t_le_one])) (by positivity)
        _ = 100 * d ^ D.t := by
            rw [Real.rpow_sub_one hd.ne']
            field_simp

private lemma nu_nonneg (n : ℕ) (A : Set ℝ) : 0 ≤ D.nu n A :=
  Finset.sum_nonneg fun p _ => D.w_nonneg p

open scoped Classical in
private lemma nu_succ_le (n : ℕ) (A : Set ℝ) : D.nu (n + 1) A ≤ D.nu n A := by
  unfold nu
  rw [show D.lvl [] (n + 1) = (D.lvl [] n).biUnion fun p => (D.ch p).image (· :: p) from rfl,
    Finset.filter_biUnion]
  refine (sum_biUnion_le_of_nonneg _ _ _ D.w_nonneg).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  have hinv := (D.mem_lvl D.inv_nil hp).1
  split_ifs with hmet
  · calc _ ≤ ∑ q ∈ (D.ch p).image (· :: p), D.w q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun q _ _ => D.w_nonneg q
      _ = ∑ i ∈ D.ch p, D.w (i :: p) :=
          Finset.sum_image fun i _ j _ hij => (List.cons_eq_cons.1 hij).1
      _ = D.w p := D.sum_w_children hinv.1
  · refine le_of_eq (Finset.sum_eq_zero fun q hq => ?_)
    exfalso
    obtain ⟨hqi, z, hzJ, hzA⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hqi
    exact hmet ⟨z, D.ball_cons_subset hinv.1 hi hzJ, hzA⟩

private lemma nu_antitone (A : Set ℝ) : Antitone fun n => D.nu n A :=
  antitone_nat_of_succ_le fun n => D.nu_succ_le n A

/-! ### The Cantor set -/

/-- Union of the balls of level `n`. -/
private noncomputable def Kset (n : ℕ) : Set ℝ :=
  ⋃ p ∈ D.lvl [] n, closedBall (D.ctr p) (D.rad p)

/-- The Cantor set: intersection of all levels. -/
private noncomputable def K : Set ℝ := ⋂ n, D.Kset n

open scoped Classical in
private lemma Kset_succ_subset (n : ℕ) : D.Kset (n + 1) ⊆ D.Kset n := by
  intro y hy
  simp only [Kset, mem_iUnion] at hy ⊢
  obtain ⟨p, hp, hyp⟩ := hy
  rw [show D.lvl [] (n + 1) = (D.lvl [] n).biUnion fun p => (D.ch p).image (· :: p)
    from rfl] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hpq
  exact ⟨q, hq, D.ball_cons_subset (D.mem_lvl D.inv_nil hq).1.1 hi hyp⟩

private lemma Kset_anti : Antitone D.Kset :=
  antitone_nat_of_succ_le D.Kset_succ_subset

private lemma isCompact_K : IsCompact D.K := by
  have hK0 : IsCompact (D.Kset 0) :=
    (D.lvl [] 0).isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have hcl : ∀ n, IsClosed (D.Kset n) := fun n =>
    ((D.lvl [] n).isCompact_biUnion fun p _ => isCompact_closedBall _ _).isClosed
  exact hK0.of_isClosed_subset (isClosed_iInter hcl) (iInter_subset _ 0)

open scoped Classical in
private lemma exists_mem_K {n : ℕ} {p : List ι} (hp : p ∈ D.lvl [] n) :
    (closedBall (D.ctr p) (D.rad p) ∩ D.K).Nonempty := by
  let next : List ι → List ι := fun q =>
    if h : (D.ch q).Nonempty then h.choose :: q else q
  let seq : ℕ → List ι := fun k => next^[k] p
  have hseq_succ : ∀ k, seq (k + 1) = next (seq k) := fun k =>
    Function.iterate_succ_apply' next k p
  have hmem : ∀ k, seq k ∈ D.lvl [] (n + k) := by
    intro k
    induction k with
    | zero => simpa [seq] using hp
    | succ k ih =>
      have hinv := (D.mem_lvl D.inv_nil ih).1
      have hne := D.ch_nonempty hinv.1
      rw [hseq_succ, show next (seq k) = hne.choose :: seq k from
          dite_eq_left_of_eq_true (eq_true hne),
        show n + (k + 1) = n + k + 1 by ring,
        show D.lvl [] (n + k + 1) = (D.lvl [] (n + k)).biUnion
          fun p => (D.ch p).image (· :: p) from rfl]
      exact Finset.mem_biUnion.2 ⟨seq k, ih, Finset.mem_image.2 ⟨_, hne.choose_spec, rfl⟩⟩
  set T : ℕ → Set ℝ := fun k => closedBall (D.ctr (seq k)) (D.rad (seq k)) with hT
  have htd : ∀ k, T (k + 1) ⊆ T k := by
    intro k
    have hinv := (D.mem_lvl D.inv_nil (hmem k)).1
    have hne := D.ch_nonempty hinv.1
    simp only [hT]
    rw [hseq_succ, show next (seq k) = hne.choose :: seq k from
      dite_eq_left_of_eq_true (eq_true hne)]
    exact D.ball_cons_subset hinv.1 hne.choose_spec
  have htn : ∀ k, (T k).Nonempty := fun k =>
    ⟨D.ctr (seq k), mem_closedBall_self (D.mem_lvl D.inv_nil (hmem k)).1.1.1.le⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T htd htn
    (isCompact_closedBall _ _) fun k => isClosed_closedBall
  rw [mem_iInter] at hy
  refine ⟨y, hy 0, mem_iInter.2 fun m => ?_⟩
  refine D.Kset_anti (Nat.le_add_left m n) ?_
  exact mem_biUnion (hmem m) (hy m)

open scoped Classical in
private lemma K_subset {y : ℝ} (hy : y ∈ D.K) :
    y ∈ Icc (0 : ℝ) 1 ∧ {i | y ∈ closedBall (D.x i) (D.r i)}.Infinite := by
  have hyK : ∀ n, y ∈ D.Kset n := mem_iInter.1 hy
  refine ⟨?_, ?_⟩
  · have h0 := hyK 0
    simp only [Kset, mem_iUnion] at h0
    obtain ⟨p, hp, hyp⟩ := h0
    rw [show D.lvl [] 0 = {[]} from rfl, Finset.mem_singleton] at hp
    subst hp
    exact D.good_nil.2 hyp
  · have hsmall : ∀ k : ℕ, ∃ i, (0 < D.r i ∧ y ∈ closedBall (D.x i) (D.r i)) ∧
        D.r i ≤ (1 / 2) ^ k := by
      intro k
      have hk := hyK (k + 1)
      simp only [Kset, mem_iUnion] at hk
      obtain ⟨p, hp, hyp⟩ := hk
      have hpl := D.mem_lvl D.inv_nil hp
      rw [show D.lvl [] (k + 1) = (D.lvl [] k).biUnion fun p => (D.ch p).image (· :: p)
        from rfl] at hp
      obtain ⟨q, -, hpq⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hpq
      refine ⟨i, ⟨hpl.1.1.1, hyp⟩, ?_⟩
      have hrad := hpl.2.2
      calc D.r i = D.rad (i :: q) := rfl
        _ ≤ D.rad [] / 2 ^ (k + 1) := hrad
        _ ≤ (1 / 2) ^ k := by
            simp only [rad]
            rw [pow_succ, one_div_pow]
            have : (0 : ℝ) < 2 ^ k := by positivity
            rw [div_le_div_iff₀ (by positivity) this]
            nlinarith
    set Sy := {i | 0 < D.r i ∧ y ∈ closedBall (D.x i) (D.r i)}
    refine Set.Infinite.mono (s := Sy) (fun i (hi : i ∈ Sy) => hi.2) ?_
    intro hfin
    have hne : hfin.toFinset.Nonempty := by
      obtain ⟨i, hi, -⟩ := hsmall 0
      exact ⟨i, hfin.mem_toFinset.2 hi⟩
    set m := hfin.toFinset.inf' hne D.r
    have hm : 0 < m := (Finset.lt_inf'_iff hne).2 fun i hi => (hfin.mem_toFinset.1 hi).1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨i, hi, hik⟩ := hsmall k
    have := Finset.inf'_le D.r (hfin.mem_toFinset.2 hi)
    linarith

/-! ### The outer measure -/

/-- The set function behind the outer measure. -/
private noncomputable def mfun (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨅ n : ℕ, ENNReal.ofReal (D.nu n (thickening δ A))

private lemma mfun_empty : D.mfun ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf₂_le_of_le 1 one_pos (iInf_le_of_le 0 ?_)
  simp [nu, thickening_empty]

private lemma exists_lt_of_mfun_lt {A : Set ℝ} {c : ℝ≥0∞} (h : D.mfun A < c) :
    ∃ δ, 0 < δ ∧ ∃ n, ENNReal.ofReal (D.nu n (thickening δ A)) < c := by
  simp only [mfun, iInf_lt_iff] at h
  obtain ⟨δ, hδ, n, hn⟩ := h
  exact ⟨δ, hδ, n, hn⟩

private lemma mfun_le (A : Set ℝ) (hA : ediam A ≤ 1) : D.mfun A ≤ 100 * ediam A ^ D.t := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [D.mfun_empty]
    exact zero_le
  have hfin : ediam A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA
  set Dm := (ediam A).toReal with hDm
  have hDm0 : 0 ≤ Dm := ENNReal.toReal_nonneg
  have hEA : ediam A = ENNReal.ofReal Dm := (ENNReal.ofReal_toReal hfin).symm
  have hdist : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ Dm := fun a ha b hb => by
    rw [dist_edist]
    exact ENNReal.toReal_mono hfin (edist_le_ediam_of_mem ha hb)
  have hkey : ∀ δ : ℝ, 0 < δ → D.mfun A ≤ ENNReal.ofReal (100 * (Dm + 2 * δ) ^ D.t) := by
    intro δ hδ
    have hd : 0 < Dm + 2 * δ := by linarith
    have hthick : ∀ y ∈ thickening δ A, ∀ z ∈ thickening δ A, dist y z ≤ Dm + 2 * δ := by
      intro y hy z hz
      obtain ⟨a, ha, hya⟩ := mem_thickening_iff.1 hy
      obtain ⟨b, hb, hzb⟩ := mem_thickening_iff.1 hz
      have h4 := dist_triangle4 y a b z
      have hab := hdist a ha b hb
      rw [dist_comm b z] at h4
      linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2) / (Dm + 2 * δ)) (by norm_num : (1 : ℝ) < 2)
    have hrad : D.rad ([] : List ι) ≤ 2 ^ n * (Dm + 2 * δ) := by
      simp only [rad]
      rw [div_lt_iff₀ hd] at hn
      linarith
    calc D.mfun A ≤ ENNReal.ofReal (D.nu n (thickening δ A)) :=
          iInf₂_le_of_le δ hδ (iInf_le _ n)
      _ ≤ ENNReal.ofReal (100 * (Dm + 2 * δ) ^ D.t) :=
          ENNReal.ofReal_le_ofReal (D.nu_le_aux n [] D.inv_nil _ _ hd hthick hrad)
  have htarget : ENNReal.ofReal (100 * Dm ^ D.t) = 100 * ediam A ^ D.t := by
    rw [hEA, ENNReal.ofReal_rpow_of_nonneg hDm0 D.t_pos.le, ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [← htarget]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ := ((ε : ℝ) / 100) ^ D.t⁻¹ / 2 with hδ_def
  have hε' : (0 : ℝ) < ε := hε
  have hδ : 0 < δ := by positivity
  have h2δ : (2 * δ) ^ D.t = (ε : ℝ) / 100 := by
    rw [hδ_def, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.rpow_inv_rpow (by positivity) D.t_pos.ne'
  calc D.mfun A ≤ ENNReal.ofReal (100 * (Dm + 2 * δ) ^ D.t) := hkey δ hδ
    _ ≤ ENNReal.ofReal (100 * Dm ^ D.t + ε) := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.rpow_add_le_add_rpow hDm0 (by positivity : 0 ≤ 2 * δ) D.t_pos.le
          D.t_le_one
        rw [h2δ] at this
        linarith
    _ = ENNReal.ofReal (100 * Dm ^ D.t) + ε := by
        rw [ENNReal.ofReal_add (by positivity) hε'.le, ENNReal.ofReal_coe_nnreal]

open scoped Classical in
private lemma one_le_sum_nu {T : Finset ℕ} {O : ℕ → Set ℝ} (hK : D.K ⊆ ⋃ n ∈ T, O n) (k : ℕ) :
    1 ≤ ∑ n ∈ T, D.nu k (O n) := by
  have h1 : ∑ p ∈ D.lvl [] k, D.w p = 1 := by rw [D.sum_lvl D.inv_nil k]; rfl
  rw [← h1]
  calc ∑ p ∈ D.lvl [] k, D.w p
      ≤ ∑ p ∈ D.lvl [] k, ∑ n ∈ T,
          if (closedBall (D.ctr p) (D.rad p) ∩ O n).Nonempty then D.w p else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨y, hyJ, hyK⟩ := D.exists_mem_K hp
        obtain ⟨n, hn, hyO⟩ := mem_iUnion₂.1 (hK hyK)
        have hsingle : (if (closedBall (D.ctr p) (D.rad p) ∩ O n).Nonempty then D.w p else 0) ≤
            ∑ n ∈ T, if (closedBall (D.ctr p) (D.rad p) ∩ O n).Nonempty then D.w p else 0 :=
          Finset.single_le_sum (f := fun n =>
            if (closedBall (D.ctr p) (D.rad p) ∩ O n).Nonempty then D.w p else 0)
            (fun n _ => by split_ifs <;> simp [D.w_nonneg p]) hn
        have hc : (closedBall (D.ctr p) (D.rad p) ∩ O n).Nonempty := ⟨y, hyJ, hyO⟩
        simpa only [hc, ↓reduceIte] using hsingle
    _ = ∑ n ∈ T, D.nu k (O n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [nu, Finset.sum_filter]

private lemma one_le_ofFunction : 1 ≤ OuterMeasure.ofFunction D.mfun D.mfun_empty D.K := by
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf₂ fun f hf => ?_
  by_contra hlt
  push Not at hlt
  set tot := ∑' n, D.mfun (f n) with htot
  have hε : (1 : ℝ≥0∞) - tot ≠ 0 := (tsub_pos_of_lt hlt).ne'
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  have hfinite : ∀ n, D.mfun (f n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (hlt.trans ENNReal.one_lt_top).ne
      (by rw [htot]; exact le_tsum (fun n => D.mfun (f n)) n)
  have hex : ∀ n, ∃ δ, 0 < δ ∧ ∃ k, ENNReal.ofReal (D.nu k (thickening δ (f n))) <
      D.mfun (f n) + ε' n := fun n =>
    D.exists_lt_of_mfun_lt (ENNReal.lt_add_right (hfinite n) (by simpa using (hε'pos n).ne'))
  choose δ hδ k hk using hex
  set O : ℕ → Set ℝ := fun n => thickening (δ n) (f n) with hO
  have hKO : D.K ⊆ ⋃ n, O n := fun y hy => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hf hy)
    exact mem_iUnion.2 ⟨n, self_subset_thickening (hδ n) _ hn⟩
  obtain ⟨T, hT⟩ := D.isCompact_K.elim_finite_subcover O (fun n => isOpen_thickening) hKO
  set k0 := T.sup k
  have hone := D.one_le_sum_nu hT k0
  have hcontra : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (∑ n ∈ T, D.nu k0 (O n)) := ENNReal.ofReal_le_ofReal hone
      _ = ∑ n ∈ T, ENNReal.ofReal (D.nu k0 (O n)) :=
          ENNReal.ofReal_sum_of_nonneg fun n _ => D.nu_nonneg _ _
      _ ≤ ∑ n ∈ T, ENNReal.ofReal (D.nu (k n) (O n)) := by
          refine Finset.sum_le_sum fun n hn => ENNReal.ofReal_le_ofReal ?_
          exact D.nu_antitone _ (Finset.le_sup hn)
      _ ≤ ∑ n ∈ T, (D.mfun (f n) + ε' n) := Finset.sum_le_sum fun n _ => (hk n).le
      _ ≤ ∑' n, (D.mfun (f n) + ε' n) := sum_le_tsum T
      _ = tot + ∑' n, (ε' n : ℝ≥0∞) := tsum_add
      _ < tot + (1 - tot) := ENNReal.add_lt_add_left (hlt.trans ENNReal.one_lt_top).ne hε'sum
      _ = 1 := add_tsub_cancel_of_le hlt.le
  exact lt_irrefl _ hcontra

private lemma hausdorffMeasure_K_ne_zero : μH[D.t] D.K ≠ 0 := by
  have h2 : OuterMeasure.ofFunction D.mfun D.mfun_empty ≤
      OuterMeasure.mkMetric (fun r : ℝ≥0∞ => 100 * r ^ D.t) :=
    OuterMeasure.le_mkMetric _ _ 1 one_pos fun A hA =>
      (OuterMeasure.ofFunction_le A).trans (D.mfun_le A hA)
  have h3 : (OuterMeasure.mkMetric (fun r : ℝ≥0∞ => 100 * r ^ D.t) : OuterMeasure ℝ) ≤
      (100 : ℝ≥0∞) • OuterMeasure.mkMetric (fun r : ℝ≥0∞ => r ^ D.t) :=
    OuterMeasure.mkMetric_mono_smul (by norm_num) (by norm_num)
      (Eventually.of_forall fun r => by simp)
  have h4 : μH[D.t] D.K = OuterMeasure.mkMetric (fun r : ℝ≥0∞ => r ^ D.t) D.K := by
    rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
  intro h0
  have h5 := (D.one_le_ofFunction.trans (h2 D.K)).trans (h3 D.K)
  have h6 : (1 : ℝ≥0∞) ≤ 100 * OuterMeasure.mkMetric (fun r : ℝ≥0∞ => r ^ D.t) D.K := h5
  rw [← h4, h0, mul_zero] at h6
  exact absurd h6 (by norm_num)

private lemma le_dimH : ENNReal.ofReal D.t ≤
    dimH (Icc (0 : ℝ) 1 ∩ {y | {i | y ∈ closedBall (D.x i) (D.r i)}.Infinite}) := by
  have h := le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨D.t, D.t_pos.le⟩)
    D.hausdorffMeasure_K_ne_zero
  rw [ENNReal.ofReal_eq_coe_nnreal D.t_pos.le]
  exact h.trans (dimH_mono fun y hy => D.K_subset hy)

end Data

end MathlibExt.NumberTheory.DuffinSchaeffer.MassTransference

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Filter Set Metric NNReal ENNReal _root_.MeasureTheory
open scoped Topology

/-- **Mass transference principle, Hausdorff dimension form, on the real line** (after
Beresnevich–Velani, *A mass transference principle and the Duffin–Schaeffer conjecture for
Hausdorff measures*, arXiv:math/0412141, Theorem 2): proof of `MassTransferenceDimStatement`. -/
theorem massTransferenceDimStatement : MassTransferenceDimStatement := by
  intro ι _ x r s hr0 hr hs0 hs1 hfull
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht0 | ht0
  · rw [← ht0]
    simp
  have hts : t < s := ENNReal.coe_lt_coe.1 ht
  have hts' : (t : ℝ) < s := hts
  have ht0' : (0 : ℝ) < t := ht0
  have hs1' : (s : ℝ) ≤ 1 := hs1
  set s' : ℝ := ((t : ℝ) + s) / 2 with hs'
  have hcount : volume (Set.range x) = 0 := (countable_range x).measure_zero volume
  have hae : ∀ᵐ y ∂volume, y ∈ Icc (0 : ℝ) 1 →
      {i | 0 < r i ∧ y ∈ closedBall (x i) (r i ^ s')}.Infinite := by
    filter_upwards [hfull, measure_eq_zero_iff_ae_notMem.1 hcount] with y hy hyx hyI
    have hfin1 : {i | ¬ r i < 1}.Finite := hr.eventually (gt_mem_nhds one_pos)
    refine ((hy hyI).sdiff hfin1).mono ?_
    rintro i ⟨hiI, hi1⟩
    have hi1' : r i < 1 := by simpa using hi1
    have hri : 0 < r i := by
      refine (hr0 i).lt_of_ne fun h0 => hyx ⟨i, ?_⟩
      have hiI' : y ∈ closedBall (x i) (r i ^ (s : ℝ)) := hiI
      rw [← h0, Real.zero_rpow (by positivity), closedBall_zero, mem_singleton_iff] at hiI'
      exact hiI'.symm
    refine ⟨hri, closedBall_subset_closedBall ?_ hiI⟩
    exact Real.rpow_le_rpow_of_exponent_ge hri hi1'.le (by rw [hs']; linarith)
  let D : MassTransference.Data ι :=
    { x := x, r := r, s := s', t := t, t_pos := ht0', t_lt_s := by rw [hs']; linarith,
      s_lt_one := by rw [hs']; linarith, r_nonneg := hr0, tendsto_r := hr, ae_mem := hae }
  have h := D.le_dimH
  rwa [ENNReal.ofReal_coe_nnreal] at h

end MathlibExt.NumberTheory.DuffinSchaeffer
