/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Shears
import Mathlib.Tactic.Group

/-!
# Ordered products with connectors

Insert an invertible connector before each invertible factor. An effective
frame uses the partial product before a factor, its connector, and the fixed
eigenframe. Over an algebraically closed field in positive dimension, choose
determinant-one connectors successively to prescribe the conjugation of every
effective frame on a list of distinct indices.

On a list of distinct indices with fixed connectors, suppose each factor ratio
is a nonzero scalar matrix plus a diagonal variation in a common frame. Expand
the product ratio using both lists of effective frames. Scalar factors from
later slots multiply earlier variations.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups

variable {E I J G : Type*} [Field E] [Fintype I] [DecidableEq I] [DecidableEq J]

/-- Product in list order, inserting the connector immediately before
the corresponding factor. -/
def ordered [Monoid G] (l : List J) (g x : J → G) : G :=
  (l.map fun j => g j * x j).prod

/-- Multiply `S` on the left by the product before the first occurrence of `i`
followed by connector `g i`. For an absent index use the entire list before
that connector. -/
def effective (l : List J) (g x : J → GL I E) (S : GL I E) (i : J) : GL I E :=
  ordered (l.takeWhile fun j => decide (j ≠ i)) g x * g i * S

private theorem first (i : J) (l : List J) (g x : J → GL I E) (S : GL I E) :
    effective (i :: l) g x S i = g i * S := by simp [effective, ordered]

private theorem later {i j : J} (ne : i ≠ j) (l : List J)
    (g x : J → GL I E) (S : GL I E) :
    effective (i :: l) g x S j = g i * x i * effective l g x S j := by
  simp [effective, ne, ordered, mul_assoc]

private theorem updated {j : J} (l : List J) (out : j ∉ l)
    (g x : J → GL I E) (S a : GL I E) {i : J} (hi : i ∈ l) :
    effective l (Function.update g j a) x S i = effective l g x S i := by
  unfold effective ordered
  rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
  congr 3
  apply List.map_congr_left
  intro k hk
  rw [Function.update_of_ne (show k ≠ j by
    rintro rfl
    exact out (List.IsPrefix.mem hk (List.takeWhile_prefix _)))]

/-- Prescribe the conjugations of effective frames along a list without
repetitions over an algebraically closed field in positive dimension.
The initial product `P` is arbitrary and all connectors have determinant one. -/
theorem prescribe [IsAlgClosed E] [Nonempty I] (x F : J → GL I E)
    (S P : GL I E) (l : List J) (nd : l.Nodup) :
    ∃ g : J → GL I E, (∀ j, (g j).val.det = 1) ∧
      ∀ j ∈ l, ∀ Z : Matrix I I E, (P * effective l g x S j).val * Z *
        ((P * effective l g x S j)⁻¹).val = (F j).val * Z * ((F j)⁻¹).val := by
  induction l generalizing P with
  | nil => exact ⟨fun _ => 1, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a, det, ha⟩ := align P S (F i)
    obtain ⟨g, gd, h⟩ := ih (P * (a * x i)) nd
    refine ⟨Function.update g i a, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · simpa [e] using det
      · rw [Function.update_of_ne e, gd]
    intro j hj Z
    rcases List.mem_cons.mp hj with rfl | mem
    · rw [first, Function.update_self, ← mul_assoc, ha]
    · have ne : i ≠ j := by rintro rfl; contradiction
      rw [later ne, Function.update_self, updated l out _ _ _ _ mem, ← mul_assoc, h j mem]

omit [DecidableEq J] in
private theorem prefix_degree (l : List J) (x : J → GL I E) :
    ∀ j, Low (entries paired) l.length
      (fun g : J → GL I E => paired (ordered l g x) j) := by
  induction l with
  | nil =>
    simp only [ordered, List.map_nil, List.prod_nil]
    exact fun _ => .const _
  | cons i l ih =>
    obtain ⟨a,b⟩ := paired_iff.mp ih
    have t : ∀ j, Low (entries paired) 1 (fun g : J → GL I E => paired (g i) j) :=
      fun j => .coord (i,j)
    obtain ⟨u,v⟩ := paired_iff.mp t
    apply paired_iff.mpr
    simp only [show ∀ g : J → GL I E, ordered (i :: l) g x =
      g i * x i * ordered l g x from fun _ => rfl, _root_.mul_inv_rev, Units.val_mul,
      List.length_cons]
    exact ⟨by simpa only [add_comm 1] using (u.right (x i).val).mul a,
      b.mul (v.left ((x i)⁻¹).val)⟩

/-- As functions of paired connector entries, entries of effective frames
and their inverses have degree at most the list length plus one. -/
theorem effective_degree (l : List J) (x : J → GL I E) (S : GL I E) (i : J) :
    ∀ j, Low (entries paired) (l.length + 1)
      (fun g : J → GL I E => paired (effective l g x S i) j) := by
  let p := l.takeWhile fun j => decide (j ≠ i)
  have le : p.length ≤ l.length := (List.takeWhile_prefix _).length_le
  obtain ⟨a,b⟩ := paired_iff.mp (prefix_degree p x)
  have t : ∀ j, Low (entries paired) 1 (fun g : J → GL I E => paired (g i) j) :=
    fun j => .coord (i,j)
  obtain ⟨u,v⟩ := paired_iff.mp t
  apply paired_iff.mpr
  simp only [effective, _root_.mul_inv_rev, Units.val_mul]
  exact ⟨fun j k => (((a.mul u).right S.val) j k).mono (by omega),
    fun j k => (((v.mul b).left (S⁻¹).val) j k).mono (by omega)⟩

private theorem scalar_term (g x y S : GL I E) (r t : E) (v : I → E)
    (h : (y * x⁻¹).val = r • (1 : Matrix I I E) + S.val * diagonal v * (S⁻¹).val) :
    (g * y).val * (t • (1 : Matrix I I E)) * ((g * x)⁻¹).val =
      (t * r) • (1 : Matrix I I E) + (g * S).val * diagonal (t • v) * ((g * S)⁻¹).val := by
  have e : g * y * (g * x)⁻¹ = g * (y * x⁻¹) * g⁻¹ := by group
  rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, ← Units.val_mul, e, Units.val_mul,
    Units.val_mul, h, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Units.mul_inv, smul_add, smul_smul, Matrix.diagonal_smul, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Expand the ratio of two products on the same list of distinct indices
with the same connectors. If each factor ratio is a nonzero scalar matrix
plus a diagonal variation in frame `S`, the product ratio is a nonzero
scalar matrix plus the variations between the effective frames, rescaled
by nonzero factors. -/
theorem product_expansion (l : List J) (nd : l.Nodup) (g x y : J → GL I E) (S : GL I E)
    (r : J → E) (v : J → I → E) (nr : ∀ j, r j ≠ 0)
    (h : ∀ j, (y j * (x j)⁻¹).val = r j • (1 : Matrix I I E) +
      S.val * diagonal (v j) * (S⁻¹).val) :
    ∃ t : E, t ≠ 0 ∧ ∃ w : J → I → E, (∀ j ∈ l, ∃ a : E, a ≠ 0 ∧ w j = a • v j) ∧
      (ordered l g y * (ordered l g x)⁻¹).val = t • (1 : Matrix I I E) +
        ∑ j ∈ l.toFinset, (effective l g y S j).val * diagonal (w j) *
          ((effective l g x S j)⁻¹).val := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, v, by simp, by simp [ordered]⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨t, nt, w, hw, eq⟩ := ih nd
    refine ⟨t * r i, mul_ne_zero nt (nr i), Function.update w i (t • v i), ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨t, nt, Function.update_self ..⟩
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hw j hj
    have head (u : J → GL I E) : ordered (i :: l) g u = g i * u i * ordered l g u := rfl
    rw [head, head, _root_.mul_inv_rev, ← mul_assoc, mul_assoc _ (ordered l g y),
      Units.val_mul, Units.val_mul, eq, mul_add, add_mul, scalar_term _ _ _ _ _ _ _ (h i),
      Matrix.mul_sum, Matrix.sum_mul, List.toFinset_cons, sum_insert (by simpa using out),
      first, first, Function.update_self, add_assoc]
    rw [add_right_inj, add_right_inj]
    refine sum_congr rfl fun j hj => ?_
    have ne : i ≠ j := by rintro rfl; exact out (List.mem_toFinset.mp hj)
    rw [later ne, later ne, Function.update_of_ne ne.symm]
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

open scoped Pointwise

omit [DecidableEq J] in
/-- Concatenating a connector word of length `L` and a factor word of
length `v` in every slot gives a word of length `l.length * (L + v)`. -/
theorem ordered_mem [Group G] [DecidableEq G] (A : Finset G) (l : List J) (g x : J → G)
    {L v : ℕ} (hg : ∀ j, g j ∈ A ^ L) (hx : ∀ j, x j ∈ A ^ v) :
    ordered l g x ∈ A ^ (l.length * (L + v)) := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm, pow_add, pow_add]
    exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, hg i, _, hx i, rfl⟩, _, ih, rfl⟩

end MetaMathlibExt.SpecialLinearGrowth
