/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.TreeWeight
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators

/-!
# The inverse of a perturbed directed Laplacian

Pinning one row of a row Laplacian gives a determinant expansion over parent maps.
Only spanning trees contribute. Applying this expansion to a completion and a one-vertex
extension identifies the numerator and denominator of an inverse entry.

## References

* [I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*
  (§§4.1–4.2)][mirzaev2015laplacian] (not read; unverified).
* [I. Mirzaev and D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with
  Synthesis and Degradation* (§§4.1–4.2, Eqs. (4.1)–(4.4))][mirzaev2014equilibrium].
-/

namespace WantedExt.Biology.PerturbedLaplacianInverseWanted

open Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology
open Finset

@[expose] public section

/-- A strongly connected column-convention Laplacian agreeing with `P` outside row `j`
and column `i`. -/
def IsCofactorCompletion {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (i j : ι)
    (H : Matrix ι ι ℝ) : Prop :=
  IsRateMatrix Hᵀ ∧ IsIrreducible Hᵀ ∧
    ∀ a b, a ≠ j → b ≠ i → H a b = P a b

/-- A strongly connected column-convention Laplacian on the original vertices and one
additional vertex `none`, with original block `P`. Outgoing edges from `none` are
permitted, subject to strong connectivity. -/
def IsPerturbationExtension {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (K : Matrix (Option ι) (Option ι) ℝ) : Prop :=
  IsRateMatrix Kᵀ ∧ IsIrreducible Kᵀ ∧
    ∀ a b, K (some a) (some b) = P a b

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The root row reads the root coordinate; each other row takes a difference along an edge.
private noncomputable def edgeRow (r a b : ι) : ι → ℝ :=
  if a = r then Pi.single r 1 else Pi.single a 1 - Pi.single b 1

private theorem edge_det_of_tree {r : ι} {t : ι → ι} (ht : IsInTree r t) :
    (of fun a => edgeRow r a (t a)).det = 1 := by
  classical
  let d (a : ι) := Nat.find (ht.2 a)
  have decreases (a : ι) (ha : a ≠ r) : d (t a) < d a := by
    have h := Nat.find_spec (ht.2 a)
    change t^[d a] a = r at h
    cases hd : d a with
    | zero => simp [hd, ha] at h
    | succ n =>
      rw [hd, Function.iterate_succ_apply] at h
      exact Nat.lt_succ_of_le (Nat.find_min' _ h)
  let M := of fun a => edgeRow r a (t a)
  let level (a : ι) : ℕᵒᵈ := OrderDual.toDual (d a)
  have entry (a b : ι) (h : d a ≤ d b) : M a b = (1 : Matrix ι ι ℝ) a b := by
    rw [Matrix.one_apply]
    by_cases ha : a = r
    · subst a
      simp [M, edgeRow, Pi.single_apply, eq_comm]
    · have hb : b ≠ t a := fun he => (decreases a ha).not_ge (he ▸ h)
      simp only [M, of_apply, edgeRow, ite_eq_right ha, Pi.sub_apply, Pi.single_apply,
        ite_eq_right hb, sub_zero]
      simp only [eq_comm]
  have tri : M.BlockTriangular level := by
    intro a b hab
    change d a < d b at hab
    rw [entry _ _ hab.le, one_apply_ne (fun he => hab.ne (congrArg d he))]
  rw [show (of fun a => edgeRow r a (t a)) = M from rfl, tri.det]
  apply Finset.prod_eq_one
  intro k _
  suffices M.toSquareBlock level k = 1 by rw [this, det_one]
  ext a b
  have he : d a = d b := congrArg OrderDual.ofDual (a.property.trans b.property.symm)
  change M a b = _
  rw [entry _ _ he.le]
  simp only [Matrix.one_apply, Subtype.ext_iff]

-- If a component misses the root, its indicator is killed by every difference row.
private theorem edge_det_of_not_tree {r : ι} {t : ι → ι} (hr : t r = r)
    (ht : ¬ IsInTree r t) : (of fun a => edgeRow r a (t a)).det = 0 := by
  classical
  let reaches (a : ι) := ∃ n, t^[n] a = r
  have root : reaches r := ⟨0, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, ¬ reaches z := by
    by_contra! h
    exact ht ⟨hr, h⟩
  let v (a : ι) : ℝ := if reaches a then 0 else 1
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := z)
  · funext a
    change (edgeRow r a (t a)) ⬝ᵥ v = 0
    by_cases ha : a = r
    · subst a
      simp [edgeRow, single_dotProduct, v, root]
    · have step : reaches a ↔ reaches (t a) := by
        constructor
        · rintro ⟨_ | n, hn⟩
          · exact (ha hn).elim
          · exact ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
        · rintro ⟨n, hn⟩
          exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
      simp [edgeRow, ha, sub_dotProduct, single_dotProduct, v, step]
  · simp [v, hz]

private noncomputable def edgeCoeff (Q : Matrix ι ι ℝ) (r a b : ι) : ℝ :=
  if a = r then (Pi.single r 1 : ι → ℝ) b else Q a b

private theorem pinned_row_sum {Q : Matrix ι ι ℝ} (rows : ∀ a, ∑ b, Q a b = 0) (r a : ι) :
    (-Q).updateRow r (Pi.single r 1) a = ∑ b, edgeCoeff Q r a b • edgeRow r a b := by
  by_cases ha : a = r
  · subst a
    simp [edgeCoeff, edgeRow, Pi.single_apply, ite_smul]
  · funext k
    simp only [updateRow_ne ha, Matrix.neg_apply, Finset.sum_apply, Pi.smul_apply,
      edgeCoeff, edgeRow, ite_eq_right ha, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, rows, zero_mul]
    simp [Pi.single_apply, mul_ite]

-- Multilinearity selects a parent at each vertex. A nonzero term fixes the root,
-- and its remaining determinant detects whether all vertices reach that root.
private theorem pinned_det {Q : Matrix ι ι ℝ} (rows : ∀ a, ∑ b, Q a b = 0) (r : ι) :
    ((-Q).updateRow r (Pi.single r 1)).det = treeWeight Q r := by
  classical
  let D := (detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap
  change D ((-Q).updateRow r (Pi.single r 1)) = _
  rw [funext (pinned_row_sum rows r), D.map_sum, treeWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (of fun a b => edgeCoeff Q r a (t a) * edgeRow r a (t a) b).det = _
  refine (det_mul_column (fun a => edgeCoeff Q r a (t a)) (of fun a => edgeRow r a (t a))).trans ?_
  by_cases ht : IsInTree r t
  · rw [ite_eq_left ht, edge_det_of_tree ht, mul_one,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [edgeCoeff, ht.1, ↓reduceIte, Pi.single_eq_same, one_mul]
    exact Finset.prod_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)
  · rw [ite_eq_right ht]
    by_cases hr : t r = r
    · rw [edge_det_of_not_tree hr ht, mul_zero]
    · rw [Finset.prod_eq_zero (mem_univ r) (by simp [edgeCoeff, hr]), zero_mul]

-- Two pins give the same determinant: their difference restores zero row sums.
private theorem repin_det {Q : Matrix ι ι ℝ} (rows : ∀ a, ∑ b, Q a b = 0) (r j : ι) :
    ((-Q).updateRow r (Pi.single j 1)).det = treeWeight Q r := by
  let u : ι → ℝ := Pi.single j 1 - Pi.single r 1
  have hz : ((-Q).updateRow r u).det = 0 := by
    apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := 1) (i := r) _ (by simp)
    funext a
    by_cases ha : a = r
    · subst a
      change ((-Q).updateRow r u r) ⬝ᵥ 1 = 0
      rw [updateRow_self]
      simp [u, sub_dotProduct, single_dotProduct]
    · simp [mulVec, dotProduct, updateRow_ne ha, rows]
  have hpin : Pi.single j (1 : ℝ) = u + Pi.single r 1 := (sub_add_cancel ..).symm
  calc
    _ = ((-Q).updateRow r (u + Pi.single r 1)).det :=
      congrArg (fun v => ((-Q).updateRow r v).det) hpin
    _ = _ := by rw [det_updateRow_add, hz, zero_add, pinned_det rows]

-- When the pinned row is a coordinate vector, changes elsewhere in its column
-- are just additions of multiples of that row.
private theorem cofactor_congr (A B : Matrix ι ι ℝ) (i j : ι)
    (agree : ∀ a b, a ≠ i → b ≠ j → A a b = B a b) :
    (A.updateRow i (Pi.single j 1)).det = (B.updateRow i (Pi.single j 1)).det := by
  let c (a : ι) := if a = i then 0 else A a j - B a j
  apply det_eq_of_forall_row_eq_smul_add_const c i (by simp [c])
  intro a b
  by_cases ha : a = i
  · simp [ha, c]
  · rw [updateRow_ne ha, updateRow_ne ha, updateRow_self]
    by_cases hb : b = j
    · simp [hb, c, ha]
    · simp [Pi.single_eq_of_ne hb, agree a b ha hb]

-- Deleting the added vertex gives the entire original block, with no cofactor sign.
private theorem extension_tree_det {K : Matrix (Option ι) (Option ι) ℝ} {P : Matrix ι ι ℝ}
    (rate : IsRateMatrix Kᵀ) (block : ∀ a b, K (some a) (some b) = P a b) :
    treeWeight Kᵀ none = (-P).det := by
  rw [← pinned_det rate.sum_row]
  let e := Equiv.optionEquivSumPUnit.{0} ι
  let A := (-Kᵀ).updateRow none (Pi.single none 1)
  let B : Matrix ι Unit ℝ := of fun a _ => -K none (some a)
  have h : A.reindex e e = fromBlocks (-Pᵀ) B 0 1 := by
    ext a b
    cases a with
    | inl a => cases b <;> simp [A, B, e, reindex_apply, block]
    | inr a => cases b <;> simp [A, e, reindex_apply]
  calc
    A.det = (A.reindex e e).det := (det_reindex_self e A).symm
    _ = _ := by rw [h, det_fromBlocks_zero₂₁, det_one, mul_one, ← transpose_neg, det_transpose]

private theorem completion_tree_adj {H P : Matrix ι ι ℝ} (rate : IsRateMatrix Hᵀ) (i j : ι)
    (agree : ∀ a b, a ≠ j → b ≠ i → H a b = P a b) :
    treeWeight Hᵀ i = (-P).adjugate i j := by
  change _ = (-P).adjugateᵀ j i
  rw [adjugate_transpose, transpose_neg, adjugate_apply, ← repin_det rate.sum_row i j]
  exact cofactor_congr _ _ i j fun a b ha hb => congrArg Neg.neg (agree b a hb ha)

private theorem tree_nonneg {Q : Matrix ι ι ℝ} (h : IsRateMatrix Q) (r : ι) :
    0 ≤ treeWeight Q r := by
  classical
  apply Finset.sum_nonneg
  intro t ht
  have tree : IsInTree r t := (Finset.mem_filter.mp ht).2
  apply Finset.prod_nonneg
  intro a ha
  apply h.nonneg_of_ne
  intro he
  obtain ⟨n, hn⟩ := tree.2 a
  rw [Function.iterate_fixed he.symm] at hn
  exact Finset.ne_of_mem_erase ha hn

private theorem inverse_entry {P H : Matrix ι ι ℝ} {K : Matrix (Option ι) (Option ι) ℝ}
    (unit : IsUnit P) (i j : ι) (hr : IsRateMatrix Hᵀ) (kr : IsRateMatrix Kᵀ)
    (agree : ∀ a b, a ≠ j → b ≠ i → H a b = P a b)
    (block : ∀ a b, K (some a) (some b) = P a b) :
    P⁻¹ i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none := by
  have hneg : (-P)⁻¹ = -P⁻¹ := by
    simpa using P.inv_smul' (-1) (P.isUnit_iff_isUnit_det.mp unit)
  rw [completion_tree_adj hr i j agree, extension_tree_det kr block]
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) hneg
  simp only [inv_def (-P), Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.neg_apply] at he
  rw [div_eq_mul_inv, neg_mul, mul_comm]
  exact neg_eq_iff_eq_neg.mp he.symm

-- Redirect the missing mass in each column to vertex j. This preserves every old edge.
private noncomputable def completion (P : Matrix ι ι ℝ) (δ : ι → ℝ) (j : ι) : Matrix ι ι ℝ :=
  of fun a b => P a b + if a = j then δ b else 0

-- Each old vertex leaks to none at rate δ; none has a unit edge back to each old vertex.
private noncomputable def extension (P : Matrix ι ι ℝ) (δ : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ := of fun a b => match a, b with
  | none, none => -(Fintype.card ι : ℝ)
  | none, some b => δ b
  | some _, none => 1
  | some a, some b => P a b

private theorem completion_rate {P : Matrix ι ι ℝ} {δ : ι → ℝ} (j : ι)
    (off : ∀ a b, a ≠ b → 0 ≤ P a b) (hδ : ∀ a, 0 ≤ δ a)
    (cols : ∀ b, ∑ a, P a b = -δ b) : IsRateMatrix (completion P δ j)ᵀ := by
  constructor
  · intro a b hab
    exact add_nonneg (off b a hab.symm) (by split <;> simp [hδ])
  · intro b
    simp [completion, Finset.sum_add_distrib, cols]

omit [DecidableEq ι] in
private theorem extension_rate {P : Matrix ι ι ℝ} {δ : ι → ℝ}
    (off : ∀ a b, a ≠ b → 0 ≤ P a b) (hδ : ∀ a, 0 ≤ δ a)
    (cols : ∀ b, ∑ a, P a b = -δ b) : IsRateMatrix (extension P δ)ᵀ := by
  constructor
  · intro a b hab
    cases a with
    | none => cases b with
      | none => exact (hab rfl).elim
      | some _ => exact zero_le_one
    | some a => cases b with
      | none => exact hδ a
      | some b => exact off b a (fun he => hab (congrArg some he.symm))
  · intro b
    cases b <;> simp [Fintype.sum_option, extension, cols]

omit [Fintype ι] in
private theorem completion_irreducible {P L : Matrix ι ι ℝ} {δ : ι → ℝ}
    (irr : IsIrreducible Lᵀ) (off : ∀ a b, a ≠ b → P a b = L a b) (hδ : ∀ a, 0 ≤ δ a)
    (j : ι) : IsIrreducible (completion P δ j)ᵀ := by
  intro a b
  refine Relation.ReflTransGen.mono ?_ a b (irr a b)
  intro u v huv
  refine ⟨huv.1, ?_⟩
  change 0 < P v u + _
  rw [off v u huv.1.symm]
  exact add_pos_of_pos_of_nonneg huv.2 (by split <;> simp [hδ])

-- On a nonempty state space, zero leakage in every column would put the ones
-- vector in the left kernel. The explicit vertex also covers the empty-index case.
private theorem exists_leak {P : Matrix ι ι ℝ} {δ : ι → ℝ} (unit : IsUnit P)
    (hδ : ∀ a, 0 ≤ δ a) (cols : ∀ b, ∑ a, P a b = -δ b) (a : ι) : ∃ b, 0 < δ b := by
  by_contra! h
  have zero (b : ι) : δ b = 0 := le_antisymm (h b) (hδ b)
  have kernel : (1 : ι → ℝ) ᵥ* P = (0 : ι → ℝ) ᵥ* P := by
    ext b
    simp [vecMul, dotProduct, cols, zero]
  have := congrFun (vecMul_injective_iff_isUnit.mpr unit kernel) a
  simp at this

omit [DecidableEq ι] in
private theorem extension_irreducible {P L : Matrix ι ι ℝ} {δ : ι → ℝ}
    (irr : IsIrreducible Lᵀ) (off : ∀ a b, a ≠ b → P a b = L a b)
    (leak : ∀ _ : ι, ∃ b, 0 < δ b) : IsIrreducible (extension P δ)ᵀ := by
  let E (a b : Option ι) := a ≠ b ∧ 0 < (extension P δ)ᵀ a b
  have path (a b : ι) : Relation.ReflTransGen E (some a) (some b) := by
    refine Relation.ReflTransGen.lift some ?_ a b (irr a b)
    intro u v h
    refine ⟨fun he => h.1 (Option.some.inj he), ?_⟩
    change 0 < P v u
    rw [off v u h.1.symm]
    exact h.2
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact .refl
    | some b => exact .single ⟨by simp, one_pos⟩
  | some a =>
    cases b with
    | none =>
      obtain ⟨k, hk⟩ := leak a
      exact (path a k).tail ⟨by simp, hk⟩
    | some b => exact path a b

/-- Every nonsingular perturbed directed Laplacian `P = L - diagonal δ`, with nonnegative
perturbations, has an entrywise nonpositive inverse. Here `IsRateMatrix Lᵀ` expresses
nonnegative off-diagonal entries and zero column sums; strong connectivity is not required
for this conclusion.

If the positive-weight digraph of `L` is strongly connected, the inverse is strictly negative.
Strongly connected auxiliary Laplacians exist, and for every admissible choice the entry
`(P⁻¹) i j` is minus the spanning in-tree weight at `i` in a completion outside row `j` and
column `i`, divided by the spanning in-tree weight at the added vertex in an extension of `P`.
The transposes in `treeWeight` convert the column convention to its row convention.

Source: I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*,
Bull. Math. Biol. 77(6) (2015) 1013–1045, https://doi.org/10.1007/s11538-015-0075-7, §4.1,
Eqs. (32)–(34) and the display after (34) (strongly connected case), and §4.2, Eq. (35)
(general case); preprint arXiv:1404.6477, https://doi.org/10.48550/arXiv.1404.6477. The
numerator rebuilds row `j`, the row that the minor of `(P⁻¹) i j` deletes, where the display
after (34) rebuilds row `i`.
-/
public theorem inverse_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) :
    (∀ i j, (P⁻¹) i j ≤ 0) ∧
      (IsIrreducible Lᵀ →
        (∃ K : Matrix (Option ι) (Option ι) ℝ, IsPerturbationExtension P K) ∧
        ∀ i j,
          (∃ H : Matrix ι ι ℝ, IsCofactorCompletion P i j H) ∧
          (P⁻¹) i j < 0 ∧
          ∀ (H : Matrix ι ι ℝ) (K : Matrix (Option ι) (Option ι) ℝ),
            IsCofactorCompletion P i j H → IsPerturbationExtension P K →
              (P⁻¹) i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none) := by
  have off (a b : ι) (hab : a ≠ b) : P a b = L a b := by simp [hP, hab]
  have nonneg (a b : ι) (hab : a ≠ b) : 0 ≤ P a b := by
    rw [off a b hab]
    exact hL.nonneg_of_ne hab.symm
  have cols (b : ι) : ∑ a, P a b = -δ b := by
    have h := hL.sum_row b
    simp only [transpose_apply] at h
    simp [hP, Finset.sum_sub_distrib, h, diagonal_apply]
  let K := extension P δ
  have kr : IsRateMatrix Kᵀ := extension_rate nonneg hδ cols
  have block (a b : ι) : K (some a) (some b) = P a b := rfl
  let H := completion P δ
  have hr (j : ι) : IsRateMatrix (H j)ᵀ := completion_rate j nonneg hδ cols
  have agree (j a b : ι) (ha : a ≠ j) : H j a b = P a b := by simp [H, completion, ha]
  have entry (i j : ι) := inverse_entry hnonsingular i j (hr j) kr
    (fun a b ha _ => agree j a b ha) block
  constructor
  · intro i j
    rw [entry]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tree_nonneg (hr j) i)) (tree_nonneg kr _)
  · intro irr
    have ki : IsIrreducible Kᵀ := extension_irreducible irr off (exists_leak hnonsingular hδ cols)
    refine ⟨⟨K, kr, ki, block⟩, fun i j => ?_⟩
    have hi : IsIrreducible (H j)ᵀ := completion_irreducible irr off hδ j
    refine ⟨⟨H j, hr j, hi, fun a b ha _ => agree j a b ha⟩, ?_, ?_⟩
    · rw [entry]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (treeWeight_pos (hr j) hi i))
        (treeWeight_pos kr ki none)
    · intro H' K' hc he
      exact inverse_entry hnonsingular i j hc.1 he.1 hc.2.2 he.2.2

end WantedExt.Biology.PerturbedLaplacianInverseWanted
