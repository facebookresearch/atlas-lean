/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Abstract projection games and their collision value

A projection game on edges `E` has a left endpoint `eu e`, a right endpoint `ev e` and a
projection `proj e : A → B`; edges are drawn uniformly. For a nonnegative function `f` on left
vertices and labels, the game operator averages, at a right vertex `v`, the pushforwards of `f`
along the edges at `v`, and the collision value `coll f` is the mean over edges of the squared
`ℓ²` norm of the operator at the edge's right endpoint. We prove that the value bounds the
collision value of labelings, and that fractional assignments can be derandomized without
decreasing the collision value.

`ProjGame` is a type-indexed form of the indexed games `IGame` of
`CSLibExt.Complexity.Hastad.Game`: vertices, labels and edges are arbitrary types, so the product
of two games is literally the product of their types, which keeps the analytic argument free of
the number encodings that `IGame` needs for its polynomial-time construction
(`IGame.toPG` translates). Unlike `Cslib.Complexity.PCP.TwoProverGame`, the constraints are
projections and the question law is uniform on the edges, the setting of the analytic bound.

## References

* [I. Dinur and D. Steurer, *Analytical approach to parallel repetition* (§2.1, §2.3, Claim
  2.3)][dinur2014analytical]: games as linear operators and the collision value.
* [I. Dinur and D. Steurer, *Analytical approach to parallel repetition* (Lemma
  4.1)][dinur2014analytical]: making a vector assignment deterministic.
-/

@[expose] public section

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

/-- **Abstract projection game.** A finite family of edges `E`, each edge `e` carrying a left
endpoint `eu e : U`, a right endpoint `ev e : V` and a projection `proj e : A → B` from left labels
to right labels; the game draws an edge uniformly at random. -/
structure ProjGame (U V A B E : Type*) where
  /-- Left endpoint of an edge. -/
  eu : E → U
  /-- Right endpoint of an edge. -/
  ev : E → V
  /-- Projection of an edge, from left labels to right labels. -/
  proj : E → A → B

namespace ProjGame

variable {U V A B E : Type*} [Fintype E] [DecidableEq V] [Fintype A] [DecidableEq B]
  (G : ProjGame U V A B E)

/-- **Degree** of a right vertex: `deg v = #{e | ev e = v}`, as a real number. -/
noncomputable def deg (v : V) : ℝ := ∑ e, if G.ev e = v then (1 : ℝ) else 0

/-- **Pushforward along an edge.** `push f e b = ∑ a with proj e a = b, f (eu e) a`. -/
noncomputable def push (f : U → A → ℝ) (e : E) (b : B) : ℝ :=
  ∑ a, if G.proj e a = b then f (G.eu e) a else 0

/-- **Game operator.** `op f v b = (deg v)⁻¹ * ∑ e with ev e = v, push f e b`: the average over the
edges at `v` of the pushforwards of `f`. -/
noncomputable def op (f : U → A → ℝ) (v : V) (b : B) : ℝ :=
  (G.deg v)⁻¹ * ∑ e, if G.ev e = v then G.push f e b else 0

/-- **Collision value.** `coll f = |E|⁻¹ * ∑ e, ∑ b, (op f (ev e) b)²`, the squared norm of `op f`
for the distribution of right endpoints of a uniform edge. -/
noncomputable def coll [Fintype B] (f : U → A → ℝ) : ℝ :=
  (Fintype.card E : ℝ)⁻¹ * ∑ e, ∑ b, (G.op f (G.ev e) b) ^ 2

/-- **Number of passing edges** under labelings `σ` and `τ`:
`pass σ τ = #{e | proj e (σ (eu e)) = τ (ev e)}`, as a real number. -/
noncomputable def pass (σ : U → A) (τ : V → B) : ℝ :=
  ∑ e, if G.proj e (σ (G.eu e)) = τ (G.ev e) then (1 : ℝ) else 0

omit [Fintype A] [DecidableEq B] in
/-- The degree of the right endpoint of an edge is positive: `0 < deg (ev e)`. -/
lemma deg_pos (e : E) : 0 < G.deg (G.ev e) := by
  unfold deg
  have : (if G.ev e = G.ev e then (1:ℝ) else 0) ≤ ∑ e', if G.ev e' = G.ev e then (1 : ℝ) else 0 :=
    single_le_sum (f := fun e' => if G.ev e' = G.ev e then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (mem_univ e)
  simp only [↓reduceIte] at this
  linarith

omit [Fintype A] [DecidableEq B] in
/-- Degrees are nonnegative: `0 ≤ deg v`. -/
lemma deg_nonneg (v : V) : 0 ≤ G.deg v :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [DecidableEq B] [Fintype A] in
/-- Averaging over the edges at each right endpoint recovers the sum:
`∑ e, (deg (ev e))⁻¹ * ∑ e2 with ev e2 = ev e, φ e2 = ∑ e2, φ e2`. -/
lemma sum_inv_deg (φ : E → ℝ) :
    ∑ e, (G.deg (G.ev e))⁻¹ * ∑ e2, (if G.ev e2 = G.ev e then φ e2 else 0) = ∑ e2, φ e2 := by
  have h1 : ∀ e, (G.deg (G.ev e))⁻¹ * ∑ e2, (if G.ev e2 = G.ev e then φ e2 else 0) =
      ∑ e2, if G.ev e = G.ev e2 then (G.deg (G.ev e2))⁻¹ * φ e2 else 0 := by
    intro e
    rw [mul_sum]
    refine sum_congr rfl fun e2 _ => ?_
    by_cases h : G.ev e2 = G.ev e
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun e2 _ => ?_
  have h2 : ∑ e, (if G.ev e = G.ev e2 then (G.deg (G.ev e2))⁻¹ * φ e2 else 0) =
      (G.deg (G.ev e2))⁻¹ * φ e2 * G.deg (G.ev e2) := by
    unfold deg
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [h2]
  have := G.deg_pos e2
  field_simp

omit [Fintype E] [DecidableEq V] in
/-- Pushing the indicator of a labeling `σ` along edge `e` gives the indicator of
`proj e (σ (eu e)) = b`. -/
lemma push_delta (σ : U → A) [DecidableEq A] (e : E) (b : B) :
    G.push (fun u a => if a = σ u then 1 else 0) e b =
      if G.proj e (σ (G.eu e)) = b then 1 else 0 := by
  unfold push
  rw [sum_eq_single (σ (G.eu e))]
  · simp
  · intro a _ ha; simp [ha]
  · simp

/-- The number of passing edges is `pass σ τ = ∑ e, op δ_σ (ev e) (τ (ev e))`, where
`δ_σ u a = [a = σ u]`. -/
lemma pass_eq_sum_op [DecidableEq A] (σ : U → A) (τ : V → B) :
    G.pass σ τ = ∑ e, G.op (fun u a => if a = σ u then 1 else 0) (G.ev e) (τ (G.ev e)) := by
  unfold op pass
  simp_rw [push_delta]
  rw [← G.sum_inv_deg]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine sum_congr rfl fun e2 _ => ?_
  by_cases h : G.ev e2 = G.ev e
  · simp [h]
  · simp [h]

omit [Fintype E] [DecidableEq V] in
/-- The pushforward of a nonnegative function is nonnegative. -/
lemma push_nonneg {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) (e : E) (b : B) : 0 ≤ G.push f e b :=
  sum_nonneg fun _ _ => by split_ifs <;> simp [hf]

/-- The game operator maps nonnegative functions to nonnegative functions. -/
lemma op_nonneg {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) (v : V) (b : B) : 0 ≤ G.op f v b :=
  mul_nonneg (inv_nonneg.2 (G.deg_nonneg v))
    (sum_nonneg fun _ _ => by split_ifs <;> simp [G.push_nonneg hf])

omit [Fintype E] [DecidableEq V] in
/-- The pushforward preserves row mass: `∑ b, push f e b = ∑ a, f (eu e) a`. -/
lemma sum_push [Fintype B] (f : U → A → ℝ) (e : E) : ∑ b, G.push f e b = ∑ a, f (G.eu e) a := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp

/-- Row mass of the operator: `∑ b, op f v b = (deg v)⁻¹ * ∑ e with ev e = v, ∑ a, f (eu e) a`. -/
lemma sum_op [Fintype B] (f : U → A → ℝ) (v : V) :
    ∑ b, G.op f v b = (G.deg v)⁻¹ * ∑ e, if G.ev e = v then ∑ a, f (G.eu e) a else 0 := by
  unfold op
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · exact G.sum_push f e
  · simp

section Fin
variable [Fintype B]

private lemma sum_sq_le_sq_sum {ι : Type*} (t : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ t, 0 ≤ x i) :
    ∑ i ∈ t, x i ^ 2 ≤ (∑ i ∈ t, x i) ^ 2 := by
  rw [sq (∑ i ∈ t, x i), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum hx hi) (hx i hi)

/-- If every row of `f` has mass at most `1`, so does every row of `op f`:
`∑ b, op f v b ≤ 1`. -/
lemma sum_op_le_one {f : U → A → ℝ} (hf1 : ∀ u, ∑ a, f u a ≤ 1)
    (v : V) : ∑ b, G.op f v b ≤ 1 := by
  rw [sum_op]
  rcases (G.deg_nonneg v).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [inv_mul_le_iff₀ h, mul_one, deg]
    refine sum_le_sum fun e _ => ?_
    split_ifs
    · exact hf1 _
    · rfl

/-- Fractional assignments (nonnegative, row mass at most `1`) have collision value at most `1`. -/
lemma coll_le_one {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) (hf1 : ∀ u, ∑ a, f u a ≤ 1) :
    G.coll f ≤ 1 := by
  unfold coll
  have h : ∀ e, ∑ b, G.op f (G.ev e) b ^ 2 ≤ 1 := fun e =>
    (sum_sq_le_sq_sum _ _ fun b _ => G.op_nonneg hf _ b).trans
      (pow_le_one₀ (sum_nonneg fun b _ => G.op_nonneg hf _ b) (G.sum_op_le_one hf1 _))
  calc (Fintype.card E : ℝ)⁻¹ * ∑ e, ∑ b, G.op f (G.ev e) b ^ 2
      ≤ (Fintype.card E : ℝ)⁻¹ * ∑ _e : E, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h e) (by positivity)
    _ ≤ 1 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | h0
        · simp [h0]
        · rw [inv_mul_cancel₀ (by exact_mod_cast h0.ne')]

/-- Cauchy–Schwarz bound: `(pass σ τ)² ≤ |E|² · coll δ_σ`, where `δ_σ u a = [a = σ u]`. -/
lemma sq_pass_le [DecidableEq A] (σ : U → A) (τ : V → B) :
    G.pass σ τ ^ 2 ≤ (Fintype.card E : ℝ) ^ 2 *
      G.coll (fun u a => if a = σ u then 1 else 0) := by
  set δ : U → A → ℝ := fun u a => if a = σ u then 1 else 0
  have hδ : ∀ u a, 0 ≤ δ u a := fun u a => by simp only [δ]; split_ifs <;> norm_num
  rw [pass_eq_sum_op]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E))
    (f := fun e => G.op δ (G.ev e) (τ (G.ev e)))
  have h2 : ∀ e, G.op δ (G.ev e) (τ (G.ev e)) ^ 2 ≤ ∑ b, G.op δ (G.ev e) b ^ 2 := fun e =>
    single_le_sum (f := fun b => G.op δ (G.ev e) b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | h0
  · have : IsEmpty E := Fintype.card_eq_zero_iff.1 h0
    simp
  have hc : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold coll
  rw [card_univ] at h1
  calc _ ≤ (Fintype.card E : ℝ) * ∑ e, G.op δ (G.ev e) (τ (G.ev e)) ^ 2 := h1
    _ ≤ (Fintype.card E : ℝ) * ∑ e, ∑ b, G.op δ (G.ev e) b ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h2 e) (by positivity)
    _ = _ := by field_simp

/-- **Value at most `v`.** Every pair of labelings passes at most `v * |E|` edges. -/
def ValLe (v : ℝ) : Prop := ∀ (σ : U → A) (τ : V → B), G.pass σ τ ≤ v * Fintype.card E

/-- **Collision value is at most the value.** If every pair of labelings passes at most
`v · |E|` edges (`0 ≤ v`), then every labeling `y` has `coll δ_y ≤ v`. -/
lemma coll_delta_le [DecidableEq A] {v : ℝ} (hv : 0 ≤ v) (hval : G.ValLe v) (y : U → A) :
    G.coll (fun u a => if a = y u then 1 else 0) ≤ v := by
  set δ : U → A → ℝ := fun u a => if a = y u then 1 else 0
  have hδ : ∀ u a, 0 ≤ δ u a := fun u a => by simp only [δ]; split_ifs <;> norm_num
  have hδ1 : ∀ u, ∑ a, δ u a ≤ 1 := fun u => by simp [δ]
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e0⟩⟩
  · simp [coll, hv]
  have : Nonempty B := ⟨G.proj e0 (y (G.eu e0))⟩
  have hmax : ∀ w : V, ∃ b0, ∀ b, G.op δ w b ≤ G.op δ w b0 := fun w => by
    obtain ⟨b0, -, hb0⟩ := exists_max_image univ (G.op δ w) univ_nonempty
    exact ⟨b0, fun b => hb0 b (mem_univ b)⟩
  choose τ hτ using hmax
  have h1 : ∀ e, ∑ b, G.op δ (G.ev e) b ^ 2 ≤ G.op δ (G.ev e) (τ (G.ev e)) := fun e => by
    calc ∑ b, G.op δ (G.ev e) b ^ 2 ≤ ∑ b, G.op δ (G.ev e) b * G.op δ (G.ev e) (τ (G.ev e)) :=
          sum_le_sum fun b _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hτ _ b) (G.op_nonneg hδ _ b)
      _ = (∑ b, G.op δ (G.ev e) b) * G.op δ (G.ev e) (τ (G.ev e)) := by rw [sum_mul]
      _ ≤ 1 * G.op δ (G.ev e) (τ (G.ev e)) :=
          mul_le_mul_of_nonneg_right (G.sum_op_le_one hδ1 _) (G.op_nonneg hδ _ _)
      _ = _ := one_mul _
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos_iff.2 ⟨e0⟩
  unfold coll
  calc (Fintype.card E : ℝ)⁻¹ * ∑ e, ∑ b, G.op δ (G.ev e) b ^ 2
      ≤ (Fintype.card E : ℝ)⁻¹ * ∑ e, G.op δ (G.ev e) (τ (G.ev e)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h1 e) (by positivity)
    _ = (Fintype.card E : ℝ)⁻¹ * G.pass y τ := by rw [pass_eq_sum_op]
    _ ≤ (Fintype.card E : ℝ)⁻¹ * (v * Fintype.card E) :=
        mul_le_mul_of_nonneg_left (hval y τ) (by positivity)
    _ = v := by field_simp

/-- **Symmetrized weights.** `symw e1 e2 = [ev e1 = ev e2] / (|E| * deg (ev e1))`: the
probability of the pair `(e1, e2)` when a uniform edge `e1` is followed by a uniform edge at its
right endpoint. -/
noncomputable def symw (e1 e2 : E) : ℝ :=
  if G.ev e1 = G.ev e2 then ((Fintype.card E : ℝ) * G.deg (G.ev e1))⁻¹ else 0

omit [Fintype B] [DecidableEq B] [Fintype A] in
/-- The symmetrized weights are nonnegative. -/
lemma symw_nonneg (e1 e2 : E) : 0 ≤ G.symw e1 e2 := by
  unfold symw; split_ifs
  · exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (G.deg_nonneg _))
  · rfl

omit [Fintype A] [DecidableEq B] [Fintype B] in
/-- The symmetrized weights are symmetric: `symw e1 e2 = symw e2 e1`. -/
lemma symw_comm (e1 e2 : E) : G.symw e1 e2 = G.symw e2 e1 := by
  unfold symw
  by_cases h : G.ev e1 = G.ev e2
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype B] [DecidableEq B] [Fintype A] in
/-- Each edge has total symmetrized weight `∑ e2, symw e1 e2 = |E|⁻¹`. -/
lemma sum_symw (e1 : E) : ∑ e2, G.symw e1 e2 = (Fintype.card E : ℝ)⁻¹ := by
  have hd := G.deg_pos e1
  set c : ℝ := ((Fintype.card E : ℝ) * G.deg (G.ev e1))⁻¹
  have h1 : ∀ e2, G.symw e1 e2 = c * (if G.ev e2 = G.ev e1 then 1 else 0) := by
    intro e2
    unfold symw
    by_cases h : G.ev e1 = G.ev e2
    · simp [h, c]
    · simp [h, Ne.symm h]
  simp_rw [h1]
  rw [← mul_sum]
  change c * G.deg (G.ev e1) = _
  simp only [c]
  field_simp

/-- **Collision indicator.** `collide x e1 e2 = [proj e1 (x (eu e1)) = proj e2 (x (eu e2))]`. -/
def collide (x : U → A) (e1 e2 : E) : ℝ :=
  if G.proj e1 (x (G.eu e1)) = G.proj e2 (x (G.eu e2)) then 1 else 0

omit [Fintype E] [DecidableEq V] [Fintype A] [Fintype B] in
/-- The collision indicator is nonnegative. -/
lemma collide_nonneg (x : U → A) (e1 e2 : E) : 0 ≤ G.collide x e1 e2 := by
  unfold collide; split_ifs <;> norm_num

omit [Fintype E] [DecidableEq V] [Fintype A] [Fintype B] in
/-- The collision indicator is at most `1`. -/
lemma collide_le_one (x : U → A) (e1 e2 : E) : G.collide x e1 e2 ≤ 1 := by
  unfold collide; split_ifs <;> norm_num

/-- **Collision value of a deterministic fractional assignment.** For `g u a = α u · [a = x u]`,
`coll g = ∑ e1, ∑ e2, symw e1 e2 · α (eu e1) · α (eu e2) · collide x e1 e2`. -/
lemma coll_det [DecidableEq A] (α : U → ℝ) (x : U → A) :
    G.coll (fun u a => if a = x u then α u else 0) =
      ∑ e1, ∑ e2, G.symw e1 e2 * (α (G.eu e1) * α (G.eu e2) * G.collide x e1 e2) := by
  set g : U → A → ℝ := fun u a => if a = x u then α u else 0
  have hpush : ∀ e b, G.push g e b = if G.proj e (x (G.eu e)) = b then α (G.eu e) else 0 := by
    intro e b
    unfold push
    rw [sum_eq_single (x (G.eu e))]
    · simp [g]
    · intro a _ ha; simp [g, ha]
    · simp
  -- the square of the operator at a vertex
  have hsq : ∀ w, ∑ b, G.op g w b ^ 2 = (G.deg w)⁻¹ ^ 2 * ∑ e1, ∑ e2,
      (if G.ev e1 = w then (if G.ev e2 = w then α (G.eu e1) * α (G.eu e2) * G.collide x e1 e2
        else 0) else 0) := by
    intro w
    have h0 : ∀ b, G.op g w b ^ 2 = (G.deg w)⁻¹ ^ 2 * ∑ e1, ∑ e2,
        ((if G.ev e1 = w then G.push g e1 b else 0) * (if G.ev e2 = w then G.push g e2 b else 0))
        := by
      intro b
      unfold op
      rw [mul_pow, sq (∑ e, _), sum_mul_sum]
    rw [Finset.sum_congr rfl (fun b _ => h0 b), ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun e1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e2 _ => ?_
    by_cases h1 : G.ev e1 = w <;> by_cases h2 : G.ev e2 = w <;> simp only [h1, h2, ↓reduceIte,
      zero_mul, mul_zero, sum_const_zero]
    simp_rw [hpush]
    unfold collide
    by_cases hc : G.proj e1 (x (G.eu e1)) = G.proj e2 (x (G.eu e2))
    · rw [sum_eq_single (G.proj e1 (x (G.eu e1)))]
      · simp [hc]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp only [hc, ↓reduceIte, mul_zero]
      refine sum_eq_zero fun b _ => ?_
      by_cases hb : G.proj e1 (x (G.eu e1)) = b
      · subst hb; simp [Ne.symm hc]
      · simp [hb]
  unfold coll
  simp_rw [hsq]
  -- collapse the outer sum over `e`
  have hcol : ∀ e, (G.deg (G.ev e))⁻¹ ^ 2 * ∑ e1, ∑ e2,
      (if G.ev e1 = G.ev e then (if G.ev e2 = G.ev e then α (G.eu e1) * α (G.eu e2) *
        G.collide x e1 e2 else 0) else 0) =
      (G.deg (G.ev e))⁻¹ * ∑ e1, if G.ev e1 = G.ev e then (G.deg (G.ev e1))⁻¹ *
        ∑ e2, (if G.ev e2 = G.ev e1 then α (G.eu e1) * α (G.eu e2) * G.collide x e1 e2
          else 0) else 0 := by
    intro e
    rw [sq, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun e1 _ => ?_
    by_cases h1 : G.ev e1 = G.ev e
    · simp only [h1, ↓reduceIte]
    · simp [h1]
  simp_rw [hcol]
  rw [G.sum_inv_deg (fun e1 => (G.deg (G.ev e1))⁻¹ *
        ∑ e2, (if G.ev e2 = G.ev e1 then α (G.eu e1) * α (G.eu e2) * G.collide x e1 e2
          else 0)), mul_sum]
  refine sum_congr rfl fun e1 _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun e2 _ => ?_
  unfold symw
  by_cases h : G.ev e1 = G.ev e2
  · simp only [h, ↓reduceIte, mul_inv]; ring
  · simp [h, Ne.symm h]

/-- The collision value depends only on the rows at left endpoints of edges. -/
lemma coll_congr {f g : U → A → ℝ} (h : ∀ e a, f (G.eu e) a = g (G.eu e) a) :
    G.coll f = G.coll g := by
  simp only [coll, op, push, h]

omit [Fintype E] [DecidableEq V] [Fintype B] in
/-- The pushforward is linear: `push (s f + t g) = s push f + t push g`. -/
lemma push_lin (s t : ℝ) (f g : U → A → ℝ) (e : E) (b : B) :
    G.push (fun u a => s * f u a + t * g u a) e b = s * G.push f e b + t * G.push g e b := by
  unfold push
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

omit [Fintype B] in
/-- The game operator is linear: `op (s f + t g) = s op f + t op g`. -/
lemma op_lin (s t : ℝ) (f g : U → A → ℝ) (v : V) (b : B) :
    G.op (fun u a => s * f u a + t * g u a) v b = s * G.op f v b + t * G.op g v b := by
  unfold op
  simp_rw [push_lin]
  rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- The collision value `f ↦ coll f` is convex. -/
lemma coll_convexOn : ConvexOn ℝ Set.univ (G.coll : (U → A → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun f _ g _ s t hs ht hst => ?_⟩
  have hfun : s • f + t • g = fun u a => s * f u a + t * g u a := by
    funext u a; simp
  rw [hfun, smul_eq_mul, smul_eq_mul]
  unfold coll
  simp_rw [op_lin]
  have key : ∑ e, ∑ b, (s * G.op f (G.ev e) b + t * G.op g (G.ev e) b) ^ 2 ≤
      s * ∑ e, ∑ b, G.op f (G.ev e) b ^ 2 + t * ∑ e, ∑ b, G.op g (G.ev e) b ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith [mul_nonneg hs ht, sq_nonneg (G.op f (G.ev e) b - G.op g (G.ev e) b)]
  calc _ ≤ (Fintype.card E : ℝ)⁻¹ * (s * ∑ e, ∑ b, G.op f (G.ev e) b ^ 2 +
        t * ∑ e, ∑ b, G.op g (G.ev e) b ^ 2) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **Derandomizing one row.** For nonnegative `g` and a vertex `u`, some label `a₀` makes
the collision value no smaller when row `u` is replaced by `(∑ a, g u a) · [a = a₀]`. -/
lemma exists_row_det [DecidableEq U] [DecidableEq A] [Nonempty A] (g : U → A → ℝ)
    (hg : ∀ u a, 0 ≤ g u a) (u : U) :
    ∃ a0, G.coll g ≤
      G.coll (fun u' a => if u' = u then (if a = a0 then ∑ a', g u a' else 0) else g u' a) := by
  set z := ∑ a', g u a'
  by_cases hz : z = 0
  · have hrow : ∀ a, g u a = 0 := fun a =>
      (sum_eq_zero_iff_of_nonneg (fun a _ => hg u a)).1 hz a (mem_univ a)
    refine ⟨Classical.arbitrary A, le_of_eq (congrArg G.coll ?_)⟩
    funext u' a
    by_cases h : u' = u
    · subst h; simp [hz, hrow]
    · simp [h]
  have hzpos : 0 < z := lt_of_le_of_ne (sum_nonneg fun a _ => hg u a) (Ne.symm hz)
  set p : A → U → A → ℝ :=
    fun a0 u' a => if u' = u then (if a = a0 then z else 0) else g u' a
  set lam : A → ℝ := fun a0 => g u a0 / z
  have hlam0 : ∀ a0 ∈ (univ : Finset A), 0 ≤ lam a0 := fun a0 _ => div_nonneg (hg u a0) hzpos.le
  have hlam1 : ∑ a0, lam a0 = 1 := by
    simp only [lam, ← sum_div]; exact div_self hz
  have hcomb : ∑ a0, lam a0 • p a0 = g := by
    funext u' a
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases h : u' = u
    · subst h
      simp only [p, lam, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      rw [sum_eq_single a]
      · simp only [↓reduceIte]; field_simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp only [p, Pi.smul_apply, smul_eq_mul, h, ↓reduceIte]
      rw [← sum_mul, hlam1, one_mul]
  have hJ := G.coll_convexOn.map_sum_le (p := p) hlam0 hlam1 (fun _ _ => Set.mem_univ _)
  rw [hcomb] at hJ
  set S := (univ : Finset A).filter (fun a => 0 < g u a)
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS
    apply hz
    exact sum_eq_zero fun a _ => le_antisymm (not_lt.1 (hS (mem_univ a))) (hg u a)
  have hfilt : ∀ φ : A → ℝ, ∑ a ∈ S, lam a * φ a = ∑ a, lam a * φ a := by
    intro φ
    refine sum_filter_of_ne fun a _ ha => ?_
    rcases (hg u a).eq_or_lt with h | h
    · exfalso; apply ha; simp [lam, ← h]
    · exact h
  have hle : ∑ a ∈ S, lam a * G.coll g ≤ ∑ a ∈ S, lam a * G.coll (p a) := by
    rw [hfilt, hfilt, ← sum_mul, hlam1, one_mul]
    simpa [smul_eq_mul] using hJ
  obtain ⟨a0, ha0S, ha0⟩ := exists_le_of_sum_le hS hle
  have hpos : 0 < lam a0 := div_pos (mem_filter.1 ha0S).2 hzpos
  exact ⟨a0, le_of_mul_le_mul_left ha0 hpos⟩

/-- **Derandomization.** Every nonnegative `f` has a labeling `x` with
`coll f ≤ coll (fun u a => (∑ a', f u a') · [a = x u])`. -/
theorem exists_det_ge [DecidableEq A] [Nonempty A] (f : U → A → ℝ)
    (hf : ∀ u a, 0 ≤ f u a) :
    ∃ x : U → A, G.coll f ≤ G.coll (fun u a => if a = x u then ∑ a', f u a' else 0) := by
  classical
  have key : ∀ S : Finset U, ∃ x : U → A, G.coll f ≤
      G.coll (fun u a => if u ∈ S then (if a = x u then ∑ a', f u a' else 0) else f u a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary A, by simp⟩
    | insert u S hu ih =>
      obtain ⟨x0, hx0⟩ := ih
      set g : U → A → ℝ :=
        fun u a => if u ∈ S then (if a = x0 u then ∑ a', f u a' else 0) else f u a
      have hg : ∀ u a, 0 ≤ g u a := fun u a => by
        simp only [g]; split_ifs
        · exact sum_nonneg fun a _ => hf u a
        · rfl
        · exact hf u a
      obtain ⟨a0, ha0⟩ := G.exists_row_det g hg u
      refine ⟨Function.update x0 u a0, hx0.trans (ha0.trans (le_of_eq (congrArg G.coll ?_)))⟩
      funext u' a
      by_cases h : u' = u
      · subst h; simp [g, hu]
      · simp [g, h]
  obtain ⟨x, hx⟩ := key (univ.image G.eu)
  refine ⟨x, hx.trans (le_of_eq (G.coll_congr fun e a => ?_))⟩
  simp

end Fin

end ProjGame

end Cslib.Complexity.Hastad.ParallelRepetition
