/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.BracketBoundaryRecursion
public import Mathlib.Data.List.OfFn

/-!
# Ordered deletion in the Chevalley–Eilenberg boundary

Let R be commutative and L an R-Lie algebra. For an ordered tuple
v=(v_0,…,v_n), the bracket boundary, included in ExteriorAlgebra_R(L),
is
∑_{0≤i<j≤n}(−1)^{i+j} ι([v_i,v_j])
  · ∏_{ℓ≠i,j, in increasing order} ι(v_ℓ).

The list expression deletes the higher index j before the lower i,
so the remaining factors keep their given order. Each bracket is the
first factor. For a one-entry tuple the pair sum is empty and the
boundary is zero; in degree two the value is −[x,y].
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Let R be a commutative ring and L a Lie algebra over R.
Write E=ExteriorAlgebra_R(L), ι:L→E for its generator map,
and β_n for the bracket boundary on ordered (n+1)-tuples.
For v:Fin(n+2)→L, the image of β_{n+1}(v) in E is
∑_{0≤i<j≤n+1}(−1)^{i+j} ι([v_i,v_j]) times the ordered
product of all remaining generators. In list coordinates, erase j
before i to retain the positions of the remaining entries. -/
theorem bracketBoundary_succ_coe_eq_sum_pairs (n : ℕ) (v : Fin (n + 2) → L) :
    (bracketBoundary R L (n + 1) v : ExteriorAlgebra R L) =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        if i.val < j.val then
          ((-1 : R) ^ (i.val + j.val)) •
            (ExteriorAlgebra.ι R ⁅v i, v j⁆ *
              ((((List.ofFn v).eraseIdx j.val).eraseIdx i.val).map
                (ExteriorAlgebra.ι R)).prod)
        else 0 := by
  classical
  let t (i j : Fin (n + 2)) : ExteriorAlgebra R L :=
    if i.val < j.val then
      ((-1 : R) ^ (i.val + j.val)) •
        (ExteriorAlgebra.ι R ⁅v i, v j⁆ *
          ((((List.ofFn v).eraseIdx j.val).eraseIdx i.val).map
            (ExteriorAlgebra.ι R)).prod)
    else 0
  have hsum (i : Fin (n + 2)) :
      (∑ j : Fin (n + 2), t i j) =
        ∑ j : Fin (n + 1), t i (i.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [t, lt_self_iff_false, ite_false, zero_add]
  have hsumAll : (∑ i, ∑ j, t i j) =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), t i (i.succAbove j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsum i
  change (bracketBoundary R L (n + 1) v : ExteriorAlgebra R L) = ∑ i, ∑ j, t i j
  rw [bracketBoundary_succ_coe R L n, hsumAll, Fin.sum_sum_eq_sum_triangle_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ici] at hj
  have hforward : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_castSucc_of_le i j hj
  have hbackward : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_succ_of_le j i hj
  have hlt : i.val < j.val + 1 := Nat.lt_succ_of_le hj
  have hnlt : ¬ j.val + 1 < i.val := not_lt.mpr (Nat.le_succ_of_le hj)
  simp only [hforward, hbackward, t, Fin.val_castSucc, Fin.val_succ,
    ite_eq_left hlt, ite_eq_right hnlt, add_zero]
  have herase :
      ((List.ofFn v).eraseIdx (j.val + 1)).eraseIdx i.val =
        List.ofFn (j.removeNth (i.castSucc.removeNth v)) := by
    have hremove {m : ℕ} (w : Fin (m + 1) → L) (k : Fin (m + 1)) :
        (List.ofFn w).eraseIdx k.val = List.ofFn (k.removeNth w) := by
      apply List.ext_getElem
      · rw [List.length_eraseIdx_of_lt (by simpa only [List.length_ofFn] using k.isLt)]
        simp only [List.length_ofFn, Nat.add_sub_cancel]
      · intro a _ ha
        rw [List.getElem_eraseIdx]
        simp only [List.getElem_ofFn, Fin.removeNth_apply]
        split_ifs with hak
        · rw [Fin.succAbove_of_castSucc_lt k ⟨a, by simpa using ha⟩
            (by change a < k.val; exact hak)]
          rfl
        · rw [Fin.succAbove_of_le_castSucc k ⟨a, by simpa using ha⟩
            (by change k.val ≤ a; exact Nat.le_of_not_lt hak)]
          rfl
    change ((List.ofFn v).eraseIdx j.succ.val).eraseIdx i.val =
      List.ofFn (j.removeNth (i.castSucc.removeNth v))
    rw [hremove v j.succ, hremove (j.succ.removeNth v) i]
    congr 1
    rw [Fin.removeNth_removeNth_eq_swap,
      Fin.predAbove_succ_of_le _ _ hj,
      Fin.succAbove_succ_of_le _ _ hj]
  have hprod :
      (List.ofFn ((ExteriorAlgebra.ι R) ∘
        j.removeNth (i.castSucc.removeNth v))).prod =
          ExteriorAlgebra.ιMulti R n (j.removeNth (i.castSucc.removeNth v)) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext k
    rfl
  rw [herase, List.map_ofFn, hprod]
  rw [ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.tail_cons,
    Nat.add_assoc]

/-- Let R be a commutative ring and L a Lie algebra over R.
Write E=ExteriorAlgebra_R(L), ι:L→E for its generator map,
and β_n for the bracket boundary on ordered (n+1)-tuples.
For v:Fin(n+1)→L, the image of β_n(v) is the strict-pair
sum ∑_{i<j}(−1)^{i+j} ι([v_i,v_j]) times the ordered product
with entries j and then i removed. This includes n=0, where the sum
and boundary are zero. -/
theorem bracketBoundary_coe_eq_sum_pairs (n : ℕ) (v : Fin (n + 1) → L) :
    (bracketBoundary R L n v : ExteriorAlgebra R L) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val < j.val then
          ((-1 : R) ^ (i.val + j.val)) •
            (ExteriorAlgebra.ι R ⁅v i, v j⁆ *
              ((((List.ofFn v).eraseIdx j.val).eraseIdx i.val).map
                (ExteriorAlgebra.ι R)).prod)
        else 0 := by
  cases n with
  | zero => simp [bracketBoundary]
  | succ n => exact bracketBoundary_succ_coe_eq_sum_pairs R L n v

end ChevalleyEilenberg
