/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Harmonic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Small integral weights for harmonic drawings

The last three rows of a weighted difference matrix evaluate a function
at three prescribed labels. Rigidity is equivalent to nonsingularity for
every choice of three distinct labels. Changing one directed weight changes
only one row. Starting with rigid weights, each determinant for three
distinct labels then excludes at most one value of that weight.
Rounding successively preserves all the tests.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph (WithFrame V)} {w : V → WithFrame V → ℝ}

/-- A weighted difference matrix with three evaluation rows. The first
rows compute sums of weighted differences from the original vertices,
and row `inr i` evaluates at `k i`. -/
def system {R : Type*} [CommRing R] (w : V → WithFrame V → R) (k : Fin 3 → WithFrame V) :
    Matrix (WithFrame V) (WithFrame V) R :=
  Matrix.of fun i u => match i with
    | .inl v => w v u - if u = .inl v then ∑ z, w v z else 0
    | .inr j => if u = k j then 1 else 0

/-- The interior rows evaluate the weighted differences. -/
theorem system_interior (w : V → WithFrame V → ℝ) (k : Fin 3 → WithFrame V)
    (x : WithFrame V → ℝ) (v : V) :
    (system w k *ᵥ x) (.inl v) = ∑ u, w v u * (x u - x (.inl v)) := by
  simp [system, mulVec, dotProduct, sub_mul, mul_sub, ite_mul, sum_sub_distrib, ← sum_mul]

/-- The three remaining rows read the prescribed labels. -/
theorem system_eval (w : V → WithFrame V → ℝ) (k : Fin 3 → WithFrame V)
    (x : WithFrame V → ℝ) (i : Fin 3) :
    (system w k *ᵥ x) (.inr i) = x (k i) := by
  simp [system, mulVec, dotProduct, ite_mul]

private theorem zero_eq (k : Fin 3 → WithFrame V) (x : WithFrame V → ℝ) :
    system w k *ᵥ x = 0 ↔ Harmonic w x ∧ ∀ i, x (k i) = 0 := by
  constructor
  · intro e
    exact ⟨fun v => by rw [← system_interior _ k, e]; rfl,
      fun i => by rw [← system_eval w k x i, e]; rfl⟩
  rintro ⟨hx, h⟩
  funext i
  rcases i with v | i
  · exact (system_interior _ _ _ _).trans (hx v)
  exact (system_eval _ _ _ _).trans (h i)

/-- For rigid weights the matrix with evaluations at three distinct
labels has nonzero determinant. -/
theorem Rigid.det_ne (h : Rigid w) (k : Fin 3 → WithFrame V) (hk : Function.Injective k) :
    (system w k).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  have hz : system w k *ᵥ (x - y) = 0 := by rw [mulVec_sub, e, sub_self]
  obtain ⟨hx, hi⟩ := (zero_eq _ _).mp hz
  exact sub_eq_zero.mp (h (hk.ne (by decide : (0 : Fin 3) ≠ 1)) (hk.ne (by decide))
    (hk.ne (by decide)) _ hx (hi 0) (hi 1) (hi 2))

/-- Nonsingular evaluation matrices for every ordered triple of distinct
labels imply rigidity of the weights. -/
theorem rigid_of_det (h : ∀ k : Fin 3 → WithFrame V, Function.Injective k →
    (system w k).det ≠ 0) : Rigid w := by
  intro a b c ab ac bc x hx ha hb hc
  let k : Fin 3 → WithFrame V := ![a,b,c]
  have hk : Function.Injective k := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [k] at * <;> grind
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h k hk)))
  apply hi
  rw [Matrix.mulVec_zero, zero_eq]
  exact ⟨hx, fun i => by fin_cases i <;> simp [k, ha, hb, hc]⟩

section Rounding

private def replace (w : V → WithFrame V → ℝ) (v : V) (i : WithFrame V) (t : ℝ)
    (a : V) (b : WithFrame V) := if a = v ∧ b = i then t else w a b

omit [Fintype V] in
private theorem original (v : V) (i : WithFrame V) : replace w v i (w v i) = w := by
  funext a b
  unfold replace
  split
  · rename_i h
    rw [h.1, h.2]
  rfl

private theorem row_sum (w : V → WithFrame V → ℝ) (v : V) (i : WithFrame V) (t : ℝ) :
    ∑ u, replace w v i t v u = ∑ u, replace w v i 0 v u + t := by
  have e (u) : replace w v i t v u = replace w v i 0 v u + (if u = i then t else 0) := by
    by_cases he : u = i <;> simp [replace, he]
  simp_rw [e, sum_add_distrib]
  simp

private theorem affine_det (w : V → WithFrame V → ℝ) (v : V) (i : WithFrame V)
    (k : Fin 3 → WithFrame V) :
    ∃ a b : ℝ, ∀ t, (system (replace w v i t) k).det = a + t*b := by
  let M := system (replace w v i 0) k
  let r (j : WithFrame V) : ℝ := (if j = i then 1 else 0) -
    (if j = .inl v then 1 else 0)
  refine ⟨(M.updateRow (.inl v) (M (.inl v))).det, (M.updateRow (.inl v) r).det, fun t => ?_⟩
  have e : system (replace w v i t) k = M.updateRow (.inl v) (M (.inl v) + t • r) := by
    ext a b
    by_cases ha : a = Sum.inl v
    · subst a
      rw [updateRow_self]
      simp only [M, system, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
      rw [row_sum w v i t]
      by_cases hb : b = i <;> by_cases h : b = Sum.inl v <;>
        simp [replace, hb, h] <;> split_ifs <;> ring
    rw [updateRow_ne ha]
    rcases a with a | a
    · simp [M, system, replace, show a ≠ v from fun h => ha (congrArg _ h)]
    rfl
  rw [e, det_updateRow_add, det_updateRow_smul]

/-- If each member of a finite family forbids at most one positive
integer, there is an allowed positive integer at most the family size plus one. -/
theorem small_choice {J : Type*} [Fintype J] (bad : J → ℕ → Prop)
    (h : ∀ j m n, 0 < m → 0 < n → bad j m → bad j n → m = n) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card J + 1 ∧ ∀ j, ¬ bad j n := by
  classical
  let s := range (Fintype.card J + 1)
  let t (j) := s.filter fun n => bad j (n+1)
  have hc (j) : (t j).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => Nat.succ.inj ?_
    exact h j _ _ (Nat.succ_pos _) (Nat.succ_pos _) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hk : (univ.biUnion t).card < s.card := by
    calc
      _ ≤ ∑ j, (t j).card := card_biUnion_le
      _ ≤ ∑ _j : J, 1 := sum_le_sum fun j _ => hc j
      _ < s.card := by simp [s]
  obtain ⟨n, hn, he⟩ := exists_mem_notMem_of_card_lt_card hk
  exact ⟨n+1, Nat.succ_pos n, mem_range.mp hn, fun j hj =>
    he (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hn, hj⟩⟩)⟩

/-- An upper bound for weights obtained by avoiding singularity on
all ordered triples of distinct labels in the finite framed vertex set. -/
def weightBound (V : Type*) [Fintype V] := Fintype.card (WithFrame V) ^ 3 + 1

private theorem choose_entry (hr : Rigid w) (v : V) (i : WithFrame V) :
    ∃ n : ℕ, 0 < n ∧ n ≤ weightBound V ∧ Rigid (replace w v i n) := by
  let bad (k : Fin 3 → WithFrame V) (n : ℕ) :=
    Function.Injective k ∧ (system (replace w v i n) k).det = 0
  have single (k) (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (hm : bad k m) (hn : bad k n) : m = n := by
    obtain ⟨a, b, eq⟩ := affine_det w v i k
    have he := hr.det_ne k hm.1
    have h0 := eq (w v i)
    rw [original] at h0
    have hi := (eq m).symm.trans hm.2
    have hj := (eq n).symm.trans hn.2
    have hb : b ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at h0 hi
      exact he (h0.trans hi)
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hb (by linarith))
  obtain ⟨n, hn, hb, hk⟩ := small_choice bad single
  refine ⟨n, hn, by simpa [Fintype.card_fun, weightBound] using hb, rigid_of_det ?_⟩
  exact fun k e hz => hk k ⟨e, hz⟩

end Rounding

omit [DecidableEq V] in
private theorem round_set (hw : Supported G w) (hr : Rigid w)
    (s : Finset (V × WithFrame V)) :
    ∃ z, Supported G z ∧ Rigid z ∧ ∀ e ∈ s, ∃ n : ℕ, n ≤ weightBound V ∧ z e.1 e.2 = n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, hr, by simp⟩
  | @insert e s he ih =>
    obtain ⟨z, hz, ht, hk⟩ := ih
    rcases e with ⟨v, i⟩
    by_cases ha : G.Adj (.inl v) i
    · obtain ⟨n, hn, hb, hnew⟩ := choose_entry ht v i
      refine ⟨replace z v i n, ⟨?_, ?_⟩, hnew, ?_⟩
      · intro a b ab
        unfold replace
        split
        · exact_mod_cast hn
        exact hz.pos a b ab
      · intro a b ab
        unfold replace
        split
        · rename_i e
          rw [e.1, e.2] at ab
          exact (ab ha).elim
        exact hz.zero a b ab
      rintro ⟨a, b⟩ h
      rcases mem_insert.mp h with eq | hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨n, hb, by simp [replace]⟩
      obtain ⟨m, hm, eq⟩ := hk _ hab
      have ne : ¬(a = v ∧ b = i) := fun e => he (by rwa [e.1, e.2] at hab)
      exact ⟨m, hm, by simpa [replace, ne] using eq⟩
    refine ⟨z, hz, ht, fun e h => ?_⟩
    rcases mem_insert.mp h with rfl | h
    · exact ⟨0, Nat.zero_le _, by simpa using hz.zero v i ha⟩
    exact hk e h

omit [DecidableEq V] in
/-- On a finite graph with three corner labels, existence of rigid supported
weights implies existence of rigid supported natural weights at most the cube
of the number of labels plus one. The weights are interpreted over the reals
in the averaging equations. -/
theorem small_weights (hw : Supported G w) (hr : Rigid w) :
    ∃ n : V → WithFrame V → ℕ, (∀ v i, n v i ≤ weightBound V) ∧
      Supported G (fun v i => (n v i : ℝ)) ∧ Rigid (fun v i => (n v i : ℝ)) := by
  obtain ⟨z, hz, ht, hk⟩ := round_set hw hr univ
  choose n hn he using fun v i => hk (v, i) (mem_univ _)
  have e : z = fun v i => (n v i : ℝ) := funext fun v => funext fun i => he v i
  rw [e] at hz ht
  exact ⟨n, hn, hz, ht⟩

omit [DecidableEq V] in
private theorem solve (h : Rigid w) (f : Fin 3 → ℝ) :
    ∃ x, Harmonic w x ∧ ∀ i, x (.inr i) = f i := by
  classical
  have hd := h.det_ne .inr Sum.inr_injective
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨x, hx⟩ := surj (Sum.elim (fun _ => 0) f)
  refine ⟨x, fun v => ?_, fun i => ?_⟩
  · rw [← system_interior w .inr x, hx]
    rfl
  rw [← system_eval w .inr x i, hx]
  rfl

omit [DecidableEq V] in
/-- On a finite framed vertex set, rigid real weights admit a balanced
placement in general position with the three prescribed corner positions. -/
theorem Rigid.placement (h : Rigid w) :
    ∃ q : WithFrame V → Point, Balanced w q ∧ General q ∧ ∀ i, q (.inr i) = corner i := by
  obtain ⟨x, hx, ex⟩ := solve h (fun i => (corner i).1)
  obtain ⟨y, hy, ey⟩ := solve h (fun i => (corner i).2)
  let q (v) : Point := (x v, y v)
  have eq (i) : q (.inr i) = corner i := Prod.ext (ex i) (ey i)
  exact ⟨q, ⟨hx, hy⟩, h.general ⟨hx, hy⟩ eq, eq⟩

end SimpleGraph.PlanarGrid
