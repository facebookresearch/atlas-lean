/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Tauto

/-!
# Entries of the additive compound of a complex matrix

Differentiate each ordered minor of the identity pencil. On a principal index set this gives
the trace of the selected block. Off the diagonal, a cofactor can contribute only if deleting
one row and one column leaves the same set. This determines both the oriented entry of the
original matrix and the sign from its two positions.
-/

open Matrix Finset Set.powersetCard
open scoped Matrix.Norms.Elementwise

/-- **Additive compound of a complex matrix.** Its $(S,T)$ entry is the derivative at zero of
the corresponding entry of the degree-$k$ multiplicative compound of $I+zA$.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, Definition 6, Eq. (22), p. 12](https://arxiv.org/pdf/2204.00676v1#page=12).
The empty minor is constant, giving the degree-zero convention used here. -/
@[expose] public noncomputable def Matrix.additiveCompound {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℂ :=
  fun s t ↦ deriv (fun z : ℂ ↦ Matrix.compound k (1 + z • A) s t) 0

namespace AdditiveMinors

private abbrev Subsets (n k : ℕ) := Set.powersetCard (Fin n) k
private abbrev idx {n k : ℕ} (s : Subsets n k) := ofFinEmbEquiv.symm s

private lemma sub_pencil {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s t : Subsets n k) :
    (fun z : ℂ ↦ Matrix.compound k (1 + z • A) s t) = fun z : ℂ ↦
      ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (idx s) (idx t) +
        z • A.submatrix (idx s) (idx t)).det := by
  rfl

private lemma diag_deriv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Subsets n k) :
    HasDerivAt (fun z : ℂ ↦ Matrix.compound k (1 + z • A) s s) (∑ i ∈ s.val, A i i) 0 := by
  let r := idx s
  have htrace : (A.submatrix r r).trace = ∑ i ∈ s.val, A i i := by
    rw [Matrix.trace, ← Finset.sum_coe_sort s.val (fun i ↦ A i i)]
    exact (orderIsoOfFin s).toEquiv.sum_comp (fun x : s.val ↦ A x.val x.val)
  have hunit : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix r r = 1 :=
    Matrix.submatrix_one_embedding r.toEmbedding
  rw [sub_pencil, ← htrace]
  change HasDerivAt (fun z : ℂ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix r r +
    z • A.submatrix r r).det) _ 0
  rw [hunit]
  exact Matrix.hasDerivAt_det_one_add_smul _

/- The complex derivative of a determinant pencil at zero is the sum of the entries of its
linear term weighted by the corresponding cofactors of its constant term. -/
private theorem pencil_deriv {k : ℕ} (M B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    HasDerivAt (fun z : ℂ ↦ (M + z • B).det)
      (∑ p, ∑ q, (-1 : ℂ) ^ (p.val + q.val) * B p q * (M.submatrix p.succAbove q.succAbove).det)
      0 := by
  let d : ContinuousMultilinearMap ℂ (fun _ : Fin (k + 1) ↦ Fin (k + 1) → ℂ) ℂ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  let m := fun i j ↦ M i j
  let b := fun i j ↦ B i j
  have h : HasDerivAt (fun z : ℂ ↦ m + z • b) b 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℂ)).smul_const b).const_add m)
  have hd := (d.hasFDerivAt m).comp_hasDerivAt_of_eq 0 h (by simp)
  refine hd.congr_deriv ?_
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro p _
  change (M.updateRow p (B p)).det = _
  rw [Matrix.det_succ_row _ p]
  simp only [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove]

/- An ordered minor of the identity after one row and one column deletion is one
exactly when the surviving index sets agree, and zero otherwise. -/
private theorem deleted_det_one {n k : ℕ} (s t : Subsets n (k + 1)) (p q : Fin (k + 1)) :
    (((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (idx s) (idx t)).submatrix
      p.succAbove q.succAbove).det =
      if s.val.erase (idx s p) = t.val.erase (idx t q) then 1 else 0 := by
  let drop (u : Subsets n (k + 1)) (r : Fin (k + 1)) : Subsets n k :=
    ofFinEmbEquiv (r.succAboveOrderEmb.comp (idx u))
  have drop_val (u : Subsets n (k + 1)) (r : Fin (k + 1)) :
      (drop u r).val = u.val.erase (idx u r) := by
    ext x
    rw [Finset.mem_erase]
    change x ∈ drop u r ↔ x ≠ idx u r ∧ x ∈ u
    rw [← mem_range_ofFinEmbEquiv_symm_iff_mem (drop u r) x,
      ← mem_range_ofFinEmbEquiv_symm_iff_mem u x]
    simp only [drop, Equiv.symm_apply_apply]
    change (∃ i, idx u (r.succAbove i) = x) ↔ x ≠ idx u r ∧ ∃ j, idx u j = x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(idx u).injective.ne (r.succAbove_ne i), ⟨r.succAbove i, rfl⟩⟩
    · rintro ⟨hne, j, rfl⟩
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h : j = r ↦ hne (congrArg (idx u) h))
      exact ⟨i, congrArg (idx u) hi⟩
  calc
    _ = Matrix.compound k (1 : Matrix (Fin n) (Fin n) ℂ) (drop s p) (drop t q) := by
      rw [Matrix.compound_apply]
      simp only [drop, Equiv.symm_apply_apply]
      rfl
    _ = _ := by simp only [Matrix.compound_one, Matrix.one_apply, Subtype.ext_iff, drop_val]

private theorem sdiff_subset_of_erase_eq {α : Type*} [DecidableEq α] {s t : Finset α} {a b : α}
    (he : s.erase a = t.erase b) : s \ t ⊆ {a} := by
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hx
  apply Finset.mem_singleton.mpr
  by_contra hne
  have hx' : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hs⟩
  rw [he] at hx'
  exact ht (Finset.mem_of_mem_erase hx')

private theorem erase_eq_inter_of_sdiff_singleton {α : Type*} [DecidableEq α]
    {s t : Finset α} {a : α} (h : s \ t = {a}) : s.erase a = s ∩ t := by
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
  simp only [Finset.mem_erase, Finset.mem_inter]
  tauto

private theorem erase_eq_exchange_iff {n k : ℕ} (s t : Subsets n k) (p q : Fin k)
    (hr : s.val \ t.val = {idx s p}) (hc : t.val \ s.val = {idx t q}) (u v : Fin k) :
    s.val.erase (idx s u) = t.val.erase (idx t v) ↔ u = p ∧ v = q := by
  constructor
  · intro he
    have hs := sdiff_subset_of_erase_eq he
    have ht := sdiff_subset_of_erase_eq he.symm
    rw [hr, Finset.singleton_subset_singleton] at hs
    rw [hc, Finset.singleton_subset_singleton] at ht
    exact ⟨(idx s).injective hs.symm, (idx t).injective ht.symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [erase_eq_inter_of_sdiff_singleton hr, erase_eq_inter_of_sdiff_singleton hc,
      Finset.inter_comm]

/- When the sets exchange one element, only the two exchanged indices contribute. -/
private theorem erase_sum_exchange {n k : ℕ} (s t : Subsets n k) (B : Fin k → Fin k → ℂ)
    (p q : Fin k) (hr : s.val \ t.val = {idx s p}) (hc : t.val \ s.val = {idx t q}) :
    (∑ u, ∑ v, B u v * (if s.val.erase (idx s u) = t.val.erase (idx t v) then (1 : ℂ) else 0)) =
      B p q := by
  simp_rw [erase_eq_exchange_iff s t p q hr hc]
  rw [Finset.sum_eq_single p]
  · simp [mul_ite]
  · intro u _ hu
    simp [hu]
  · simp

/- If two or more elements of the first set are missing from the second, no pair contributes. -/
private theorem erase_sum_far {n k : ℕ} (s t : Subsets n k) (B : Fin k → Fin k → ℂ)
    (h : 2 ≤ (s.val \ t.val).card) :
    (∑ u, ∑ v, B u v * (if s.val.erase (idx s u) = t.val.erase (idx t v) then (1 : ℂ) else 0)) =
      0 := by
  have hne (u v : Fin k) : s.val.erase (idx s u) ≠ t.val.erase (idx t v) := by
    intro he
    have hle := Finset.card_le_card (sdiff_subset_of_erase_eq he)
    rw [Finset.card_singleton] at hle
    omega
  simp [hne]

private lemma master_deriv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s t : Subsets n (k + 1)) :
    HasDerivAt (fun z : ℂ ↦ Matrix.compound (k + 1) (1 + z • A) s t)
      (∑ p, ∑ q, ((-1 : ℂ) ^ (p.val + q.val) * A (idx s p) (idx t q)) *
        (if s.val.erase (idx s p) = t.val.erase (idx t q) then 1 else 0)) 0 := by
  rw [sub_pencil]
  simpa only [Matrix.submatrix_apply, deleted_det_one] using
    pencil_deriv ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (idx s) (idx t))
      (A.submatrix (idx s) (idx t))

end AdditiveMinors

open AdditiveMinors in
/-- **Differentiability of the compound entries at the identity.**
Every entry of the multiplicative compound of $I+zA$ has the corresponding additive-compound
entry as its complex derivative at zero.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, Definition 6, p. 12](https://arxiv.org/pdf/2204.00676v1#page=12).
Immediately after Eq. (22) the authors note that the derivative exists because every entry is a
polynomial in the parameter. The empty-minor case is derived here. -/
public theorem Matrix.hasDerivAt_compound_one_add_smul {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (s t : Set.powersetCard (Fin n) k) :
    HasDerivAt (fun z : ℂ ↦ Matrix.compound k (1 + z • A) s t)
      (Matrix.additiveCompound k A s t) 0 := by
  unfold Matrix.additiveCompound
  apply DifferentiableAt.hasDerivAt
  rw [sub_pencil]
  apply DifferentiableAt.matrix_det
  intro i j
  change DifferentiableAt ℂ (fun z : ℂ ↦ _ + z * _) 0
  fun_prop

open AdditiveMinors in
/-- **Entry formula for the additive compound.** The diagonal entry indexed by $S$ is
$\sum_{i\in S} A_{ii}$. If $S\setminus T=\{i\}$ and $T\setminus S=\{j\}$, the entry is
$(-1)^{p+q} A_{ij}$, where $p$ is the position of $i$ in the increasing enumeration of $S$
and $q$ is the position of $j$ in that of $T$. If at least two indices of $S$ are absent
from $T$, the entry is zero. Counting both positions from zero gives the same parity as
counting them from one.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, Prop. 7, p. 13](https://arxiv.org/pdf/2204.00676v1#page=13). The source
states the general formula and works out the case $k=2$; the all-orders cofactor proof and the
degree-zero case are derived here. -/
public theorem Matrix.additiveCompound_entry_formula {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (s t : Set.powersetCard (Fin n) k) :
    let r := Set.powersetCard.ofFinEmbEquiv.symm s
    let c := Set.powersetCard.ofFinEmbEquiv.symm t
    let d := Matrix.additiveCompound k A s t
    (s = t → d = ∑ i ∈ s.val, A i i) ∧
      (∀ p q : Fin k, s.val \ t.val = {r p} → t.val \ s.val = {c q} →
        d = (-1 : ℂ) ^ (p.val + q.val) * A (r p) (c q)) ∧
      (2 ≤ (s.val \ t.val).card → d = 0) := by
  simp only [Matrix.additiveCompound]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact (diag_deriv A s).deriv
  · intro p q hr hc
    cases k with
    | zero => exact p.elim0
    | succ k =>
      let B (i j : Fin (k + 1)) := (-1 : ℂ) ^ (i.val + j.val) * A (idx s i) (idx t j)
      exact (master_deriv A s t).deriv.trans (erase_sum_exchange s t B p q hr hc)
  · intro hfar
    cases k with
    | zero => simp [Finset.card_eq_zero.mp s.prop] at hfar
    | succ k =>
      let B (i j : Fin (k + 1)) := (-1 : ℂ) ^ (i.val + j.val) * A (idx s i) (idx t j)
      exact (master_deriv A s t).deriv.trans (erase_sum_far s t B hfar)
