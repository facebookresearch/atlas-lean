/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# TENSOR RANK over a prime field is NP-hard

`satDec_polyManyOneRed_tensorRankPrimeField` gives, for every prime `p`, a polynomial-time
many-one reduction from SAT to TENSOR RANK over `ZMod p`. It passes through 3-COLOR.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

section Completion

/-! ### Rank of a tensor whose slices complete a matrix -/

variable {K : Type*} [Field K] {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- A matrix is a sum of at most `ρ` outer products. -/
def MatrixRankLE (M : α → β → K) (ρ : ℕ) : Prop :=
  ∃ L : List ((α → K) × (β → K)), L.length ≤ ρ ∧
    ∀ a b, M a b = (L.map fun t => t.1 a * t.2 b).sum

/-- The tensor whose slice `none` is `A` and whose slice `some i` is the unit matrix at
`pos i`. -/
def slices (A : α → β → K) (pos : ι → α × β) : Option ι → α → β → K
  | none => A
  | some i => fun a b => if pos i = (a, b) then 1 else 0

omit [Fintype α] [Fintype β] [DecidableEq ι] in
theorem rank_slices_of_completion (A : α → β → K) (pos : ι → α × β)
    (hpos : Function.Injective pos) (ρ : ℕ) (M : α → β → K)
    (hM : ∀ a b, (∀ i, pos i ≠ (a, b)) → M a b = A a b) (hr : MatrixRankLE M ρ) :
    HasTrilinearRankAtMost (slices A pos) (Fintype.card ι + ρ) := by
  classical
  obtain ⟨L, hL, hML⟩ := hr
  let δ : ι → K := fun i => A (pos i).1 (pos i).2 - M (pos i).1 (pos i).2
  let tL : List (RankOneTrilinearTerm K (Option ι) α β) :=
    L.map fun t => ⟨fun s => if s = none then 1 else 0, t.1, t.2⟩
  let tI : List (RankOneTrilinearTerm K (Option ι) α β) :=
    (Finset.univ : Finset ι).toList.map fun i =>
      ⟨fun s => if s = none then δ i else if s = some i then 1 else 0,
        fun a => if a = (pos i).1 then 1 else 0, fun b => if b = (pos i).2 then 1 else 0⟩
  refine ⟨tL ++ tI, ?_, fun s a b => ?_⟩
  · simp only [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ, tL,
      tI]
    omega
  have hcell (i : ι) : ((if a = (pos i).1 then (1 : K) else 0) *
      if b = (pos i).2 then 1 else 0) = if pos i = (a, b) then 1 else 0 := by
    by_cases h₁ : a = (pos i).1 <;> by_cases h₂ : b = (pos i).2 <;>
      simp [h₁, h₂, Prod.ext_iff, eq_comm]
  have hI : (tI.map fun t => t.eval s a b).sum = ∑ i, (if s = none then δ i else
      if s = some i then 1 else 0) * if pos i = (a, b) then 1 else 0 := by
    simp only [tI, List.map_map, Finset.sum_map_toList, Function.comp_def,
      RankOneTrilinearTerm.eval, mul_assoc, hcell]
  have hLs : (tL.map fun t => t.eval s a b).sum = (if s = none then 1 else 0) * M a b := by
    simp only [tL, List.map_map, Function.comp_def, RankOneTrilinearTerm.eval, mul_assoc,
      List.sum_map_mul_left, hML]
  rw [List.map_append, List.sum_append, hI, hLs]
  by_cases hab : ∃ j, pos j = (a, b)
  · obtain ⟨j, hj⟩ := hab
    rw [Finset.sum_eq_single j (fun i _ hi => mul_eq_zero_of_right _
      (ite_eq_right (fun h => hi (hpos (h.trans hj.symm))))) (by simp), ite_eq_left hj, mul_one]
    cases s with
    | none => simp [slices, δ, hj]
    | some i =>
      simp only [slices, reduceCtorEq, ite_false, zero_mul, Option.some.injEq]
      rw [← hj]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, hpos.ne hij]
  · push Not at hab
    rw [Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (ite_eq_right (hab i))), add_zero]
    cases s with
    | none => simp [slices, hM a b hab]
    | some i => simp [slices, hab i]

omit [Fintype α] [Fintype β] [DecidableEq ι] in
theorem completion_of_rank_slices [Finite α] [Finite β] (A : α → β → K) (pos : ι → α × β)
    (hpos : Function.Injective pos) (ρ : ℕ)
    (h : HasTrilinearRankAtMost (slices A pos) (Fintype.card ι + ρ)) :
    ∃ M : α → β → K, (∀ a b, (∀ i, pos i ≠ (a, b)) → M a b = A a b) ∧ MatrixRankLE M ρ := by
  classical
  obtain ⟨terms, hlen, heval⟩ := h
  let R : RankOneTrilinearTerm K (Option ι) α β → α → β → K :=
    fun t a b => t.middle a * t.right b
  let S : Finset (α → β → K) := (terms.map R).toFinset
  have hmem (s : Option ι) : slices A pos s ∈ Submodule.span K (S : Set (α → β → K)) := by
    have he : slices A pos s = (terms.map fun t => t.left s • R t).sum := by
      funext a b
      rw [heval s a b, Pi.list_sum_apply, Pi.list_sum_apply, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp [R, RankOneTrilinearTerm.eval, mul_assoc]
    rw [he]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem ht))))
  let E : ι → α → β → K := fun i => slices A pos (some i)
  have hE : LinearIndependent K E := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have h := congrFun (congrFun hg (pos i).1) (pos i).2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rwa [Finset.sum_eq_single i (fun j _ hj => by
      simp only [E, slices, ite_eq_right (fun h => hj (hpos h)), mul_zero]) (by simp),
      show E i (pos i).1 (pos i).2 = 1 by simp [E, slices], mul_one] at h
  let s : Set (α → β → K) := Set.range E
  have hs : LinearIndepOn K id s := (linearIndepOn_id_range_iff hE.injective).mpr hE
  obtain ⟨b, hbt, hsb, htb, hbi⟩ := exists_linearIndepOn_extension (v := id) hs
    (Set.subset_union_left (t := (S : Set (α → β → K))))
  simp only [Set.image_id] at htb
  have hbS : b ⊆ Submodule.span K (S : Set (α → β → K)) := by
    intro z hz
    rcases hbt hz with ⟨i, rfl⟩ | hz
    · exact hmem (some i)
    · exact Submodule.subset_span hz
  have hfin : b.Finite := ((Set.finite_range E).union S.finite_toSet).subset hbt
  let := hfin.fintype
  have hcard : b.toFinset.card ≤ terms.length := by
    rw [← finrank_span_set_eq_card hbi]
    calc Module.finrank K (Submodule.span K b)
        ≤ Module.finrank K (Submodule.span K (S : Set (α → β → K))) :=
          Submodule.finrank_mono (Submodule.span_le.mpr hbS)
      _ ≤ S.card := finrank_span_finset_le_card S
      _ ≤ (terms.map R).length := List.toFinset_card_le _
      _ = terms.length := List.length_map _
  have hsc : s.toFinset.card = Fintype.card ι := by
    simp only [s, Set.toFinset_range]
    exact Finset.card_image_of_injective _ hE.injective
  let b' : Set (α → β → K) := b \ s
  have hb'c : b'.toFinset.card + Fintype.card ι ≤ terms.length := by
    have h₁ : b'.toFinset = b.toFinset \ s.toFinset := by
      ext z
      simp [b']
    rw [h₁, Finset.card_sdiff_of_subset (Set.toFinset_subset_toFinset.mpr hsb), ← hsc]
    have := Finset.card_le_card (Set.toFinset_subset_toFinset.mpr hsb)
    omega
  have hA : A ∈ Submodule.span K b := by
    refine Submodule.span_le.mpr (fun z hz => htb (Or.inr hz)) (hmem none)
  rw [← Set.union_sdiff_cancel hsb, Submodule.span_union] at hA
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hA
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  refine ⟨y, fun a b hab => ?_, ?_⟩
  · have hx0 : x a b = 0 := by
      rw [← hc]
      simp [E, slices, Finset.sum_apply, hab]
    have := congrFun (congrFun hxy a) b
    simp only [Pi.add_apply, hx0, zero_add] at this
    exact this
  · have hy' : y ∈ Submodule.span K (b'.toFinset : Set (α → β → K)) := by
      rw [Set.coe_toFinset]
      exact hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy'
    have hterm (z : α → β → K) (hz : z ∈ b'.toFinset) : ∃ t ∈ terms, R t = z := by
      have hz' := Set.mem_toFinset.mp hz
      rcases hbt hz'.1 with hs' | hS
      · exact absurd hs' hz'.2
      · exact List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hS))
    refine ⟨b'.toFinset.attach.toList.map fun z =>
      (fun a => f z.1 * (Classical.choose (hterm z.1 z.2)).middle a,
        (Classical.choose (hterm z.1 z.2)).right), ?_, fun a b => ?_⟩
    · simp only [List.length_map, Finset.length_toList, Finset.card_attach]
      omega
    · rw [← hf, Finset.sum_apply, Finset.sum_apply, List.map_map, Function.comp_def,
        Finset.sum_map_toList, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun z _ => ?_
      obtain ⟨-, hz⟩ := Classical.choose_spec (hterm z.1 z.2)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (z : α → β → K) a b = _ from (congrFun (congrFun hz a) b).symm]
      simp only [R, mul_assoc]

omit [Fintype α] [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq β] in
/-- A matrix with an identity block on `Q` has rank at most `|Q|` exactly when its remaining
block is the product of the two blocks beside the identity. -/
theorem matrixRankLE_iff (M : α → α → K) (Q : Finset α)
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, M q q' = if q = q' then 1 else 0) :
    MatrixRankLE M Q.card ↔ ∀ a b, a ∉ Q → b ∉ Q → M a b = ∑ q ∈ Q, M a q * M q b := by
  constructor
  · rintro ⟨L, hL, hM⟩ a b - -
    let L' := L ++ List.replicate (Q.card - L.length) ((0 : α → K), (0 : α → K))
    have hL' : L'.length = Q.card := by simp [L']; omega
    have hM' (a b : α) : M a b = ∑ k : Fin Q.card, (L'[k]).1 a * (L'[k]).2 b := by
      rw [hM a b]
      have : (L.map fun t => t.1 a * t.2 b).sum = (L'.map fun t => t.1 a * t.2 b).sum := by
        simp [L', List.sum_replicate]
      rw [this, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hL'])
      intro k h₁ h₂
      simp
    let e : Fin Q.card ≃ Q := Q.equivFin.symm
    let P : Matrix (Fin Q.card) (Fin Q.card) K := fun i k => (L'[k]).1 (e i)
    let P' : Matrix (Fin Q.card) (Fin Q.card) K := fun k i => (L'[k]).2 (e i)
    have hPP : P * P' = 1 := by
      ext i i'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [P, P']
      rw [← hM', hQ _ (e i).2 _ (e i').2]
      simp [Subtype.ext_iff.symm, e.injective.eq_iff]
    have hP'P := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hPP
    have hdual (k k' : Fin Q.card) :
        ∑ q ∈ Q, (L'[k]).2 q * (L'[k']).1 q = if k = k' then 1 else 0 := by
      have h := congrFun (congrFun hP'P k) k'
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h, ← Finset.sum_coe_sort Q]
      exact (Fintype.sum_equiv e _ _ (fun i => rfl)).symm
    calc M a b = ∑ k : Fin Q.card, (L'[k]).1 a * (L'[k]).2 b := hM' a b
      _ = ∑ k : Fin Q.card, ∑ k' : Fin Q.card,
          (L'[k]).1 a * (L'[k']).2 b * ∑ q ∈ Q, (L'[k]).2 q * (L'[k']).1 q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k (fun k' _ hk => by rw [hdual, ite_eq_right hk.symm, mul_zero])
          (by simp), hdual, ite_eq_left rfl, mul_one]
      _ = ∑ k : Fin Q.card, ∑ k' : Fin Q.card, ∑ q ∈ Q,
          (L'[k]).1 a * (L'[k]).2 q * ((L'[k']).1 q * (L'[k']).2 b) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ k : Fin Q.card, ∑ q ∈ Q, ∑ k' : Fin Q.card,
          (L'[k]).1 a * (L'[k]).2 q * ((L'[k']).1 q * (L'[k']).2 b) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ q ∈ Q, ∑ k : Fin Q.card, ∑ k' : Fin Q.card,
          (L'[k]).1 a * (L'[k]).2 q * ((L'[k']).1 q * (L'[k']).2 b) := Finset.sum_comm
      _ = ∑ q ∈ Q, M a q * M q b := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hM' a q, hM' q b, Finset.sum_mul_sum]
  · intro h
    classical
    refine ⟨Q.toList.map fun q => (fun a => M a q, fun b => M q b), by simp, fun a b => ?_⟩
    rw [List.map_map, Function.comp_def, Finset.sum_map_toList]
    dsimp only
    by_cases ha : a ∈ Q
    · rw [Finset.sum_eq_single a
        (fun q hq hne => by rw [hQ a ha q hq, ite_eq_right hne.symm, zero_mul])
        (fun h => absurd ha h), hQ a ha a ha, ite_eq_left rfl, one_mul]
    by_cases hb : b ∈ Q
    · rw [Finset.sum_eq_single b (fun q hq hne => by rw [hQ q hq b hb, ite_eq_right hne, mul_zero])
        (fun h => absurd hb h), hQ b hb b hb, ite_eq_left rfl, mul_one]
    exact h a b ha hb

end Completion

/-- Trilinear rank bounds are unchanged by renaming the three index sets. -/
theorem hasTrilinearRankAtMost_equiv {F A B C A' B' C' : Type*} [Semiring F]
    (T : A → B → C → F) (e₁ : A' ≃ A) (e₂ : B' ≃ B) (e₃ : C' ≃ C) (r : ℕ) :
    HasTrilinearRankAtMost (fun a b c => T (e₁ a) (e₂ b) (e₃ c)) r ↔
      HasTrilinearRankAtMost T r := by
  constructor
  · rintro ⟨terms, hl, he⟩
    refine ⟨terms.map fun t => ⟨t.left ∘ e₁.symm, t.middle ∘ e₂.symm, t.right ∘ e₃.symm⟩,
      by simpa using hl, fun a b c => ?_⟩
    have h := he (e₁.symm a) (e₂.symm b) (e₃.symm c)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, List.map_map]
    rfl
  · rintro ⟨terms, hl, he⟩
    refine ⟨terms.map fun t => ⟨t.left ∘ e₁, t.middle ∘ e₂, t.right ∘ e₃⟩,
      by simpa using hl, fun a b c => ?_⟩
    change T (e₁ a) (e₂ b) (e₃ c) = _
    rw [he, List.map_map]
    rfl

/-! ### The matrix of a graph

An index is a triple `(t, v, k)`. Type `0` is the unit coordinate and type `1` the coordinate of
vertex `v` and colour `k`; these index the identity block. Types `2`, `3` and `4` index the other
rows and columns: one per vertex and colour, one per vertex, and one more. -/

abbrev Index := ℕ × ℕ × ℕ

/-- The coordinates: the indices of the identity block. -/
def coords (n : ℕ) : List Index :=
  (0, 0, 0) :: (List.range n).flatMap fun v => (List.range 3).map fun k => (1, v, k)

/-- The other indices. -/
def lower (n : ℕ) : List Index :=
  ((List.range n).flatMap fun v => (List.range 3).map fun k => (2, v, k)) ++
    ((List.range n).map fun v => (3, v, 0)) ++ [(4, 0, 0)]

/-- All indices, used for the rows and for the columns. -/
def rows (n : ℕ) : List Index := coords n ++ lower n

/-- The known entries equal to one, below or on the diagonal of the pattern. -/
def oneEntry (r c : Index) : Bool :=
  (decide (r.1 ≤ 1) && r == c) || (r.1 == 2 && c == (1, r.2.1, r.2.2)) ||
    (r.1 == 3 && c == (0, 0, 0)) || (r.1 == 4 && (c.1 == 1 || c.1 == 3))

/-- The known entries equal to one. -/
def unit (r c : Index) : Bool := oneEntry r c || oneEntry c r

/-- The known entries of the lower right block that do not depend on the edges. -/
def linked (r c : Index) : Bool :=
  (r.1 == 2 && c.1 == 3 && r.2.1 == c.2.1) || (r.1 == 4 && c.1 == 3) ||
    (r.1 == 3 && c.1 == 2 && r.2.1 == c.2.1) || (r.1 == 3 && c.1 == 4) ||
    (r.1 == 2 && c.1 == 2 && r.2.1 == c.2.1 && r.2.2 != c.2.2)

/-- The unknown entries. -/
def unknown (es : List (ℕ × ℕ)) (r c : Index) : Bool :=
  (r.1 == 2 && c == (0, 0, 0)) || (r == (0, 0, 0) && c.1 == 2) ||
    (r.1 == 3 && c.1 == 1 && r.2.1 == c.2.1) || (r.1 == 1 && c.1 == 3 && r.2.1 == c.2.1) ||
    (decide (2 ≤ r.1) && decide (2 ≤ c.1) && !linked r c &&
      !(r.1 == 2 && c.1 == 2 && r.2.2 == c.2.2 && decide ((r.2.1, c.2.1) ∈ es)))

/-- The unknown positions, row by row. -/
def unknowns (n : ℕ) (es : List (ℕ × ℕ)) : List (Index × Index) :=
  (rows n).flatMap fun r => ((rows n).filter (unknown es r)).map fun c => (r, c)

/-- A matrix over the indices, as a list of rows. -/
def grid (n : ℕ) (f : Index → Index → ℕ) : List (List ℕ) :=
  (rows n).map fun r => (rows n).map (f r)

/-- The TENSOR RANK instance of a graph. -/
def target (n : ℕ) (es : List (ℕ × ℕ)) : TensorRankPrimeFieldInstance :=
  (grid n (fun r c => if unit r c then 1 else 0) ::
      (unknowns n es).map (fun q => grid n fun r c => if (r, c) = q then 1 else 0),
    (unknowns n es).length + (coords n).length)

/-! ### Completions and colourings -/

theorem mem_rows {n : ℕ} {r : Index} : r ∈ rows n ↔ r = (0, 0, 0) ∨
    (r.1 = 1 ∧ r.2.1 < n ∧ r.2.2 < 3) ∨ (r.1 = 2 ∧ r.2.1 < n ∧ r.2.2 < 3) ∨
    (r.1 = 3 ∧ r.2.1 < n ∧ r.2.2 = 0) ∨ r = (4, 0, 0) := by
  obtain ⟨t, v, k⟩ := r
  simp only [rows, coords, lower, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_range, List.mem_map, List.not_mem_nil, Prod.mk.injEq]
  constructor
  · rintro ((h | ⟨w, hw, j, hj, rfl, rfl, rfl⟩) | ((⟨w, hw, j, hj, rfl, rfl, rfl⟩ |
      ⟨w, hw, rfl, rfl, rfl⟩) | h | h)) <;> simp_all
  · rintro (h | ⟨rfl, hv, hk⟩ | ⟨rfl, hv, hk⟩ | ⟨rfl, hv, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨v, hv, k, hk, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨v, hv, k, hk, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨v, hv, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem mem_lower {n : ℕ} {r : Index} : r ∈ lower n ↔ (r.1 = 2 ∧ r.2.1 < n ∧ r.2.2 < 3) ∨
    (r.1 = 3 ∧ r.2.1 < n ∧ r.2.2 = 0) ∨ r = (4, 0, 0) := by
  obtain ⟨t, v, k⟩ := r
  simp only [lower, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.mem_map, List.not_mem_nil, Prod.mk.injEq]
  constructor
  · rintro ((⟨w, hw, j, hj, rfl, rfl, rfl⟩ | ⟨w, hw, rfl, rfl, rfl⟩) | h | h) <;> simp_all
  · rintro (⟨rfl, hv, hk⟩ | ⟨rfl, hv, rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨v, hv, k, hk, rfl, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl h)

theorem sum_map_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_flatMap_range {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → List M) :
    ((List.range m).flatMap g).sum = ∑ i ∈ Finset.range m, (g i).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_coords {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Index → M) :
    ((coords n).map f).sum =
      f (0, 0, 0) + ∑ v ∈ Finset.range n, ∑ k ∈ Finset.range 3, f (1, v, k) := by
  simp only [coords, List.map_cons, List.sum_cons, List.map_flatMap, sum_flatMap_range,
    List.map_map, sum_map_range, Function.comp_def]

section Entries

variable {K : Type*} [Field K] {n : ℕ} {es : List (ℕ × ℕ)} {M : Index → Index → K}
  (hfix : ∀ r ∈ rows n, ∀ c ∈ rows n, unknown es r c = false →
    M r c = if unit r c then 1 else 0)
include hfix

private theorem fix_apply {r c : Index} (hr : r ∈ rows n) (hc : c ∈ rows n)
    (hu : unknown es r c = false) : M r c = if unit r c then 1 else 0 :=
  hfix r hr c hc hu

theorem entry_y_coord {v w j k : ℕ} (hv : v < n) (hw : w < n) (hj : j < 3) (hk : k < 3) :
    M (2, v, k) (1, w, j) = if w = v ∧ j = k then 1 else 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hv, hk])) (mem_rows.mpr (by simp [hw, hj]))
    (by simp [unknown, linked])]
  by_cases h : w = v ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h
    simp [unit, oneEntry]
  · rw [ite_eq_right h, ite_eq_right]
    simp only [unit, oneEntry]
    simp
    tauto

theorem entry_coord_x {v w j k : ℕ} (hv : v < n) (hw : w < n) (hj : j < 3) (hk : k < 3) :
    M (1, w, j) (2, v, k) = if w = v ∧ j = k then 1 else 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hw, hj])) (mem_rows.mpr (by simp [hv, hk]))
    (by simp [unknown, linked])]
  by_cases h : w = v ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h
    simp [unit, oneEntry]
  · rw [ite_eq_right h, ite_eq_right]
    simp only [unit, oneEntry]
    simp
    tauto

theorem entry_unit_s {v : ℕ} (hv : v < n) : M (0, 0, 0) (3, v, 0) = 1 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp)) (mem_rows.mpr (by simp [hv]))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

theorem entry_s_unit {v : ℕ} (hv : v < n) : M (3, v, 0) (0, 0, 0) = 1 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hv])) (mem_rows.mpr (by simp))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

theorem entry_coord_s {v w j : ℕ} (hv : v < n) (hw : w < n) (hj : j < 3) (hwv : w ≠ v) :
    M (1, w, j) (3, v, 0) = 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hw, hj])) (mem_rows.mpr (by simp [hv]))
    (by simp [unknown, linked, hwv])]
  simp [unit, oneEntry]

theorem entry_s_coord {v w j : ℕ} (hv : v < n) (hw : w < n) (hj : j < 3) (hwv : w ≠ v) :
    M (3, v, 0) (1, w, j) = 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hv])) (mem_rows.mpr (by simp [hw, hj]))
    (by simp [unknown, linked, Ne.symm hwv])]
  simp [unit, oneEntry]

theorem entry_last_unit : M (4, 0, 0) (0, 0, 0) = 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp)) (mem_rows.mpr (by simp))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

theorem entry_unit_last : M (0, 0, 0) (4, 0, 0) = 0 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp)) (mem_rows.mpr (by simp))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

theorem entry_last_coord {w j : ℕ} (hw : w < n) (hj : j < 3) : M (4, 0, 0) (1, w, j) = 1 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp)) (mem_rows.mpr (by simp [hw, hj]))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

theorem entry_coord_last {w j : ℕ} (hw : w < n) (hj : j < 3) : M (1, w, j) (4, 0, 0) = 1 := by
  rw [fix_apply hfix (mem_rows.mpr (by simp [hw, hj])) (mem_rows.mpr (by simp))
    (by simp [unknown, linked])]
  simp [unit, oneEntry]

/-- The product of row `(2, v, k)` with column `(3, v, 0)` through the identity block. -/
theorem prod_y_s {v k : ℕ} (hv : v < n) (hk : k < 3) :
    ((coords n).map fun q => M (2, v, k) q * M q (3, v, 0)).sum =
      M (2, v, k) (0, 0, 0) + M (1, v, k) (3, v, 0) := by
  rw [sum_coords, entry_unit_s hfix hv, mul_one]
  congr 1
  rw [Finset.sum_eq_single v (fun w hw hwv => Finset.sum_eq_zero fun j hj => by
      rw [entry_y_coord hfix hv (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hk,
        ite_eq_right (fun h => hwv h.1), zero_mul]) (by simp [hv]),
    Finset.sum_eq_single k (fun j hj hjk => by
      rw [entry_y_coord hfix hv hv (Finset.mem_range.mp hj) hk, ite_eq_right (fun h => hjk h.2),
        zero_mul]) (by simp [hk]),
    entry_y_coord hfix hv hv hk hk, ite_eq_left ⟨rfl, rfl⟩, one_mul]

/-- The product of row `(4, 0, 0)` with column `(3, v, 0)` through the identity block. -/
theorem prod_last_s {v : ℕ} (hv : v < n) :
    ((coords n).map fun q => M (4, 0, 0) q * M q (3, v, 0)).sum =
      ∑ j ∈ Finset.range 3, M (1, v, j) (3, v, 0) := by
  rw [sum_coords, entry_last_unit hfix, zero_mul, zero_add,
    Finset.sum_eq_single v (fun w hw hwv => Finset.sum_eq_zero fun j hj => by
      rw [entry_coord_s hfix hv (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hwv,
        mul_zero]) (by simp [hv])]
  exact Finset.sum_congr rfl fun j hj => by
    rw [entry_last_coord hfix hv (Finset.mem_range.mp hj), one_mul]

/-- The product of row `(3, v, 0)` with column `(2, v, l)` through the identity block. -/
theorem prod_s_x {v l : ℕ} (hv : v < n) (hl : l < 3) :
    ((coords n).map fun q => M (3, v, 0) q * M q (2, v, l)).sum =
      M (0, 0, 0) (2, v, l) + M (3, v, 0) (1, v, l) := by
  rw [sum_coords, entry_s_unit hfix hv, one_mul]
  congr 1
  rw [Finset.sum_eq_single v (fun w hw hwv => Finset.sum_eq_zero fun j hj => by
      rw [entry_coord_x hfix hv (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hl,
        ite_eq_right (fun h => hwv h.1), mul_zero]) (by simp [hv]),
    Finset.sum_eq_single l (fun j hj hjl => by
      rw [entry_coord_x hfix hv hv (Finset.mem_range.mp hj) hl, ite_eq_right (fun h => hjl h.2),
        mul_zero]) (by simp [hl]),
    entry_coord_x hfix hv hv hl hl, ite_eq_left ⟨rfl, rfl⟩, mul_one]

/-- The product of row `(3, v, 0)` with column `(4, 0, 0)` through the identity block. -/
theorem prod_s_last {v : ℕ} (hv : v < n) :
    ((coords n).map fun q => M (3, v, 0) q * M q (4, 0, 0)).sum =
      ∑ j ∈ Finset.range 3, M (3, v, 0) (1, v, j) := by
  rw [sum_coords, entry_unit_last hfix, mul_zero, zero_add,
    Finset.sum_eq_single v (fun w hw hwv => Finset.sum_eq_zero fun j hj => by
      rw [entry_s_coord hfix hv (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hwv,
        zero_mul]) (by simp [hv])]
  exact Finset.sum_congr rfl fun j hj => by
    rw [entry_coord_last hfix hv (Finset.mem_range.mp hj), mul_one]

/-- The product of row `(2, u, k)` with column `(2, v, l)` through the identity block. -/
theorem prod_y_x {u v k l : ℕ} (hu : u < n) (hv : v < n) (hk : k < 3) (hl : l < 3) :
    ((coords n).map fun q => M (2, u, k) q * M q (2, v, l)).sum =
      M (2, u, k) (0, 0, 0) * M (0, 0, 0) (2, v, l) + if u = v ∧ k = l then 1 else 0 := by
  rw [sum_coords]
  congr 1
  by_cases h : u = v ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩,
      Finset.sum_eq_single u (fun w hw hwu => Finset.sum_eq_zero fun j hj => by
        rw [entry_y_coord hfix hu (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hk,
          ite_eq_right (fun h => hwu h.1), zero_mul]) (by simp [hu]),
      Finset.sum_eq_single k (fun j hj hjk => by
        rw [entry_y_coord hfix hu hu (Finset.mem_range.mp hj) hk, ite_eq_right (fun h => hjk h.2),
          zero_mul]) (by simp [hk]),
      entry_y_coord hfix hu hu hk hk, entry_coord_x hfix hu hu hk hk, ite_eq_left ⟨rfl, rfl⟩,
      one_mul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun j hj => ?_
    rw [entry_y_coord hfix hu (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hk,
      entry_coord_x hfix hv (Finset.mem_range.mp hw) (Finset.mem_range.mp hj) hl]
    by_cases h₁ : w = u ∧ j = k
    · rw [ite_eq_left h₁, ite_eq_right (fun h₂ => h ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩),
        mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

end Entries

/-- Three values summing to `-1`, three more summing to `-1`, and the products of values at
different places vanishing: both triples are supported at one common place. -/
theorem common_support {K : Type*} [Field K] (a b : ℕ → K)
    (ha : ∑ k ∈ Finset.range 3, a k = -1) (hb : ∑ k ∈ Finset.range 3, b k = -1)
    (hab : ∀ k < 3, ∀ l < 3, k ≠ l → a k * b l = 0) :
    ∃ c < 3, a c ≠ 0 ∧ b c ≠ 0 ∧ ∀ k < 3, k ≠ c → a k = 0 ∧ b k = 0 := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨l, hl, hbl⟩ : ∃ l < 3, b l ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero (fun l hl => h l (Finset.mem_range.mp hl))] at hb
    exact hne hb.symm
  have hak (k : ℕ) (hk : k < 3) (hkl : k ≠ l) : a k = 0 :=
    (mul_eq_zero.mp (hab k hk l hl hkl)).resolve_right hbl
  have hal : a l ≠ 0 := by
    rwa [← ha, Finset.sum_eq_single l (fun k hk hkl => hak k (Finset.mem_range.mp hk) hkl)
      (fun h => absurd (Finset.mem_range.mpr hl) h)] at hne
  exact ⟨l, hl, hal, hbl, fun k hk hkl =>
    ⟨hak k hk hkl, (mul_eq_zero.mp (hab l hl k hk (Ne.symm hkl))).resolve_left hal⟩⟩

/-- The completion of a colouring: its entries outside the lower right block. -/
def part {K : Type*} [Field K] (col : ℕ → Fin 3) (r c : Index) : K :=
  if r.1 = 2 ∧ c = (0, 0, 0) then (if (col r.2.1 : ℕ) = r.2.2 then -1 else 0)
  else if r = (0, 0, 0) ∧ c.1 = 2 then (if (col c.2.1 : ℕ) = c.2.2 then -1 else 0)
  else if r.1 = 3 ∧ c.1 = 1 ∧ r.2.1 = c.2.1 then (if (col r.2.1 : ℕ) = c.2.2 then 1 else 0)
  else if r.1 = 1 ∧ c.1 = 3 ∧ r.2.1 = c.2.1 then (if (col r.2.1 : ℕ) = r.2.2 then 1 else 0)
  else if unit r c then 1 else 0

/-- A completion of the matrix of a graph, with the identity block, solves the bilinear equations
exactly when the graph has a proper 3-colouring. -/
theorem completion_iff {K : Type*} [Field K] {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ M : Index → Index → K,
      (∀ r ∈ rows n, ∀ c ∈ rows n, unknown es r c = false →
        M r c = if unit r c then 1 else 0) ∧
      ∀ r ∈ lower n, ∀ c ∈ lower n, M r c = ((coords n).map fun q => M r q * M q c).sum) ↔
      ∃ col, Cslib.Complexity.Karp.ColProper col es := by
  classical
  have low2 {v k : ℕ} (hv : v < n) (hk : k < 3) : (2, v, k) ∈ lower n :=
    mem_lower.mpr (by simp [hv, hk])
  have low3 {v : ℕ} (hv : v < n) : (3, v, 0) ∈ lower n := mem_lower.mpr (by simp [hv])
  have low4 : (4, 0, 0) ∈ lower n := mem_lower.mpr (by simp)
  have row {r : Index} (hr : r ∈ lower n) : r ∈ rows n := List.mem_append_right _ hr
  constructor
  · rintro ⟨M, hfix, hsch⟩
    have fixed {r c : Index} (hr : r ∈ lower n) (hc : c ∈ lower n)
        (hu : unknown es r c = false) : M r c = if unit r c then 1 else 0 :=
      hfix r (row hr) c (row hc) hu
    have hA (v : ℕ) (hv : v < n) : ∑ k ∈ Finset.range 3, M (2, v, k) (0, 0, 0) = -1 := by
      have h₁ (k : ℕ) (hk : k ∈ Finset.range 3) :
          M (2, v, k) (0, 0, 0) = -M (1, v, k) (3, v, 0) := by
        have hk' := Finset.mem_range.mp hk
        have h := hsch _ (low2 hv hk') _ (low3 hv)
        have hu : unit (2, v, k) (3, v, 0) = false := by simp [unit, oneEntry]
        rw [fixed (low2 hv hk') (low3 hv) (by simp [unknown, linked]),
          prod_y_s hfix hv hk'] at h
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      have h₂ := hsch _ low4 _ (low3 hv)
      have hu : unit (4, 0, 0) (3, v, 0) = true := by simp [unit, oneEntry]
      rw [fixed low4 (low3 hv) (by simp [unknown, linked]), prod_last_s hfix hv] at h₂
      simp only [hu, ↓reduceIte] at h₂
      rw [Finset.sum_congr rfl h₁, Finset.sum_neg_distrib, ← h₂]
    have hB (v : ℕ) (hv : v < n) : ∑ l ∈ Finset.range 3, M (0, 0, 0) (2, v, l) = -1 := by
      have h₁ (l : ℕ) (hl : l ∈ Finset.range 3) :
          M (0, 0, 0) (2, v, l) = -M (3, v, 0) (1, v, l) := by
        have hl' := Finset.mem_range.mp hl
        have h := hsch _ (low3 hv) _ (low2 hv hl')
        have hu : unit (3, v, 0) (2, v, l) = false := by simp [unit, oneEntry]
        rw [fixed (low3 hv) (low2 hv hl') (by simp [unknown, linked]),
          prod_s_x hfix hv hl'] at h
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      have h₂ := hsch _ (low3 hv) _ low4
      have hu : unit (3, v, 0) (4, 0, 0) = true := by simp [unit, oneEntry]
      rw [fixed (low3 hv) low4 (by simp [unknown, linked]), prod_s_last hfix hv] at h₂
      simp only [hu, ↓reduceIte] at h₂
      rw [Finset.sum_congr rfl h₁, Finset.sum_neg_distrib, ← h₂]
    have hX (v : ℕ) (hv : v < n) (k : ℕ) (hk : k < 3) (l : ℕ) (hl : l < 3) (hkl : k ≠ l) :
        M (2, v, k) (0, 0, 0) * M (0, 0, 0) (2, v, l) = 0 := by
      have h := hsch _ (low2 hv hk) _ (low2 hv hl)
      rw [fixed (low2 hv hk) (low2 hv hl) (by simp [unknown, linked, hkl]),
        prod_y_x hfix hv hv hk hl] at h
      have hu : unit (2, v, k) (2, v, l) = false := by simp [unit, oneEntry]
      simp only [hu, Bool.false_eq_true, ite_false, true_and, ite_eq_right hkl, add_zero] at h
      exact h.symm
    have hE (e : ℕ × ℕ) (he : e ∈ es) (k : ℕ) (hk : k < 3) :
        M (2, e.1, k) (0, 0, 0) * M (0, 0, 0) (2, e.2, k) = 0 := by
      obtain ⟨h₁, h₂, hne⟩ := hb e he
      have h := hsch _ (low2 h₁ hk) _ (low2 h₂ hk)
      rw [fixed (low2 h₁ hk) (low2 h₂ hk) (by simp [unknown, linked, he]),
        prod_y_x hfix h₁ h₂ hk hk] at h
      have hu : unit (2, e.1, k) (2, e.2, k) = false := by simp [unit, oneEntry]
      simp only [hu, Bool.false_eq_true, ite_false, and_true, ite_eq_right hne, add_zero] at h
      exact h.symm
    have hc (v : ℕ) (hv : v < n) := common_support (fun k => M (2, v, k) (0, 0, 0))
      (fun l => M (0, 0, 0) (2, v, l)) (hA v hv) (hB v hv) (hX v hv)
    choose! cv hcv using hc
    refine ⟨fun v => ⟨cv v % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he heq => ?_⟩
    obtain ⟨h₁, h₂, -⟩ := hb e he
    obtain ⟨hc₁, ha₁, -, -⟩ := hcv e.1 h₁
    obtain ⟨hc₂, -, hb₂, -⟩ := hcv e.2 h₂
    have heq' : cv e.1 = cv e.2 := by
      have := congrArg Fin.val heq
      simpa [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] using this
    have h0 := hE e he (cv e.1) hc₁
    rw [heq'] at ha₁ h0
    exact mul_ne_zero ha₁ hb₂ h0
  · rintro ⟨col, hcol⟩
    let P : Index → Index → K := part col
    let M : Index → Index → K := fun r c =>
      if 2 ≤ r.1 ∧ 2 ≤ c.1 ∧ unknown es r c = true then
        ((coords n).map fun q => P r q * P q c).sum
      else P r c
    have hPfix (r c : Index) (hu : unknown es r c = false) :
        P r c = if unit r c then 1 else 0 := by
      obtain ⟨t, v, k⟩ := r
      obtain ⟨t', w, l⟩ := c
      simp only [P, part]
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
      · rintro ⟨h₁, h₂, h₃⟩
        simp_all [unknown]
      · rintro ⟨h₁, h₂, h₃⟩
        simp_all [unknown]
      · rintro ⟨h₁, h₂⟩
        simp_all [unknown]
      · rintro ⟨h₁, h₂⟩
        simp_all [unknown]
    have hMfix (r c : Index) (hu : unknown es r c = false) :
        M r c = if unit r c then 1 else 0 := by
      simp only [M, hu, Bool.false_eq_true, and_false, ite_false]
      exact hPfix r c hu
    have hPfix' : ∀ r ∈ rows n, ∀ c ∈ rows n, unknown es r c = false →
        P r c = if unit r c then 1 else 0 := fun r _ c _ => hPfix r c
    refine ⟨M, fun r _ c _ hu => hMfix r c hu, fun r hr c hc => ?_⟩
    have hcs : ((coords n).map fun q => M r q * M q c).sum =
        ((coords n).map fun q => P r q * P q c).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      have hq1 : q.1 ≤ 1 := by
        simp only [coords, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hq
        rcases hq with rfl | ⟨w, -, j, -, rfl⟩ <;> simp
      simp only [M]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hcs]
    by_cases hu : unknown es r c = true
    · have h2 (d : Index) (hd : d ∈ lower n) : 2 ≤ d.1 := by
        rcases mem_lower.mp hd with ⟨h, -⟩ | ⟨h, -⟩ | rfl
        · omega
        · omega
        · simp
      simp only [M]
      rw [ite_eq_left ⟨h2 r hr, h2 c hc, hu⟩]
    rw [Bool.not_eq_true] at hu
    rw [hMfix r c hu]
    obtain ⟨t, v, k⟩ := r
    obtain ⟨t', w, l⟩ := c
    have hy (v k : ℕ) : P (2, v, k) (0, 0, 0) = if (col v : ℕ) = k then -1 else 0 := by
      simp [P, part]
    have hx (v k : ℕ) : P (0, 0, 0) (2, v, k) = if (col v : ℕ) = k then -1 else 0 := by
      simp [P, part]
    have ht (v k : ℕ) : P (1, v, k) (3, v, 0) = if (col v : ℕ) = k then 1 else 0 := by
      simp [P, part]
    have ht' (v k : ℕ) : P (3, v, 0) (1, v, k) = if (col v : ℕ) = k then 1 else 0 := by
      simp [P, part]
    have hone (v : ℕ) : ∑ j ∈ Finset.range 3, (if (col v : ℕ) = j then (1 : K) else 0) = 1 := by
      rw [Finset.sum_ite_eq]
      simp
    rcases mem_lower.mp hr with ⟨h₁, hv, hk⟩ | ⟨h₁, hv, hk⟩ | h₁
    · simp only at h₁ hv hk
      subst h₁
      rcases mem_lower.mp hc with ⟨h₂, hw, hl⟩ | ⟨h₂, hw, hl⟩ | h₂
      · -- two rows of colour unknowns
        simp only at h₂ hw hl
        subst h₂
        rw [prod_y_x hPfix' hv hw hk hl, hy, hx]
        have key : ¬v = w ∨ k = l → k = l ∧ (v, w) ∈ es := by simpa [unknown, linked] using hu
        have hcase : (v = w ∧ k ≠ l) ∨ (k = l ∧ (v, w) ∈ es) := by
          by_cases h' : v = w ∧ k ≠ l
          · exact Or.inl h'
          · exact Or.inr (key (by tauto))
        have hu' : unit (2, v, k) (2, w, l) = false := by simp [unit, oneEntry]
        rw [hu']
        rcases hcase with ⟨rfl, hkl⟩ | ⟨rfl, he⟩
        · rw [ite_eq_right (fun h : v = v ∧ k = l => hkl h.2)]
          by_cases h₁ : (col v : ℕ) = k
          · rw [ite_eq_right (fun h => hkl (h₁.symm.trans h)), mul_zero]
            simp
          · simp [h₁]
        · obtain ⟨-, -, hne⟩ := hb (v, w) he
          rw [ite_eq_right (fun h : v = w ∧ k = k => hne h.1)]
          by_cases h₁ : (col v : ℕ) = k
          · have : (col w : ℕ) ≠ k := fun h => hcol (v, w) he (Fin.ext (h₁.trans h.symm))
            simp [h₁, this]
          · simp [h₁]
      · simp only at h₂ hw hl
        subst h₂ hl
        have hvw : v = w := by simpa [unknown, linked] using hu
        subst hvw
        rw [prod_y_s hPfix' hv hk, hy, ht]
        have hu' : unit (2, v, k) (3, v, 0) = false := by simp [unit, oneEntry]
        rw [hu']
        by_cases h : (col v : ℕ) = k <;> simp [h]
      · simp only [Prod.mk.injEq] at h₂
        obtain ⟨rfl, rfl, rfl⟩ := h₂
        simp [unknown, linked] at hu
    · simp only at h₁ hv hk
      subst h₁ hk
      rcases mem_lower.mp hc with ⟨h₂, hw, hl⟩ | ⟨h₂, hw, hl⟩ | h₂
      · simp only at h₂ hw hl
        subst h₂
        have hvw : v = w := by simpa [unknown, linked] using hu
        subst hvw
        rw [prod_s_x hPfix' hv hl, hx, ht']
        have hu' : unit (3, v, 0) (2, v, l) = false := by simp [unit, oneEntry]
        rw [hu']
        by_cases h : (col v : ℕ) = l <;> simp [h]
      · simp only at h₂ hw hl
        subst h₂ hl
        simp [unknown, linked] at hu
      · simp only [Prod.mk.injEq] at h₂
        obtain ⟨rfl, rfl, rfl⟩ := h₂
        rw [prod_s_last hPfix' hv, Finset.sum_congr rfl fun j _ => ht' v j, hone]
        simp [unit, oneEntry]
    · simp only [Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl, rfl⟩ := h₁
      rcases mem_lower.mp hc with ⟨h₂, hw, hl⟩ | ⟨h₂, hw, hl⟩ | h₂
      · simp only at h₂ hw hl
        subst h₂
        simp [unknown, linked] at hu
      · simp only at h₂ hw hl
        subst h₂ hl
        rw [prod_last_s hPfix' hw, Finset.sum_congr rfl fun j _ => ht w j, hone]
        simp [unit, oneEntry]
      · simp only [Prod.mk.injEq] at h₂
        obtain ⟨rfl, rfl, rfl⟩ := h₂
        simp [unknown, linked] at hu

theorem fst_le_of_mem_coords {n : ℕ} {q : Index} (hq : q ∈ coords n) : q.1 ≤ 1 := by
  simp only [coords, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hq
  rcases hq with rfl | ⟨w, -, j, -, rfl⟩ <;> simp

theorem le_fst_of_mem_lower {n : ℕ} {r : Index} (hr : r ∈ lower n) : 2 ≤ r.1 := by
  rcases mem_lower.mp hr with ⟨h, -⟩ | ⟨h, -⟩ | rfl
  · omega
  · omega
  · simp

theorem nodup_flatMap_map {n m : ℕ} {f : ℕ → ℕ → Index}
    (hf : ∀ v k v' k', f v k = f v' k' → v = v' ∧ k = k') :
    ((List.range n).flatMap fun v => (List.range m).map (f v)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_range).map fun k k' h => (hf v k v k' h).2, ?_⟩
  refine (List.nodup_range).imp fun {v w} hvw => ?_
  simp only [List.disjoint_left, List.mem_map, List.mem_range]
  rintro x ⟨k, -, rfl⟩ ⟨k', -, h⟩
  exact hvw (hf w k' v k h).1.symm

theorem nodup_coords (n : ℕ) : (coords n).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, nodup_flatMap_map (by simp)⟩
  simp

theorem nodup_rows (n : ℕ) : (rows n).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_coords n, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nodup_flatMap_map (by simp),
      (List.nodup_range).map (fun v w h => by simpa using h), ?_⟩, List.nodup_singleton _, ?_⟩
    · intro x hx y hy hxy
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
      obtain ⟨v, -, k, -, rfl⟩ := hx
      obtain ⟨w, -, rfl⟩ := hy
      simp at hxy
    · intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy hxy
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨v, -, k, -, h⟩ | ⟨v, -, h⟩ <;> simp at h
  · intro x hx y hy hxy
    subst hxy
    have := fst_le_of_mem_coords hx
    have := le_fst_of_mem_lower hy
    omega

theorem mem_unknowns {n : ℕ} {es : List (ℕ × ℕ)} {q : Index × Index} :
    q ∈ unknowns n es ↔ q.1 ∈ rows n ∧ q.2 ∈ rows n ∧ unknown es q.1 q.2 = true := by
  obtain ⟨r, c⟩ := q
  simp only [unknowns, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c', ⟨hc', hu⟩, rfl, rfl⟩
    exact ⟨hr', hc', hu⟩
  · rintro ⟨hr, hc, hu⟩
    exact ⟨r, hr, c, ⟨hc, hu⟩, rfl, rfl⟩

theorem nodup_unknowns (n : ℕ) (es : List (ℕ × ℕ)) : (unknowns n es).Nodup := by
  rw [unknowns, List.nodup_flatMap]
  refine ⟨fun r _ => ((nodup_rows n).filter _).map fun c c' h => by simpa using h, ?_⟩
  refine (nodup_rows n).imp fun {r r'} hrr => ?_
  simp only [List.disjoint_left, List.mem_map, List.mem_filter]
  rintro x ⟨c, -, rfl⟩ ⟨c', -, h⟩
  exact hrr (congrArg Prod.fst h).symm

/-- The coordinates, as indices of the rows. -/
def coordSet (n : ℕ) : Finset {d // d ∈ rows n} := Finset.univ.filter fun d => d.1 ∈ coords n

theorem sum_coordSet {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Index → M) :
    ∑ q ∈ coordSet n, f q.1 = ((coords n).map f).sum := by
  classical
  rw [← List.sum_toFinset f (nodup_coords n)]
  refine Finset.sum_bij' (fun q _ => q.1) (fun x hx => ⟨x, List.mem_append_left _
    (List.mem_toFinset.mp hx)⟩) (fun q hq => ?_) (fun x hx => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · exact List.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩

theorem card_coordSet (n : ℕ) : (coordSet n).card = (coords n).length := by
  have h := sum_coordSet (M := ℕ) n fun _ => 1
  simpa using h

theorem dim₁_target (n : ℕ) (es : List (ℕ × ℕ)) :
    dim₁ (target n es) = (unknowns n es).length + 1 := by
  simp [dim₁_eq, target]

theorem dim₂_target (n : ℕ) (es : List (ℕ × ℕ)) : dim₂ (target n es) = (rows n).length := by
  simp [dim₂_eq, target, grid]

theorem dim₃_target (n : ℕ) (es : List (ℕ × ℕ)) : dim₃ (target n es) = (rows n).length := by
  simp [dim₃_eq, target, grid, rows, coords]

theorem wellFormed_target {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed p (target n es) := by
  rw [wellFormed_iff, dim₂_target, dim₃_target]
  have hg (f : Index → Index → ℕ) (hf : ∀ r c, f r c < p) :
      (grid n f).length = (rows n).length ∧ ∀ row ∈ grid n f,
        row.length = (rows n).length ∧ ∀ x ∈ row, x < p := by
    refine ⟨by simp [grid], fun row hrow => ?_⟩
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact hf r c
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hg _ fun r c => by split_ifs <;> omega
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
    exact hg _ fun r c => by split_ifs <;> omega

theorem getD_grid {n : ℕ} (f : Index → Index → ℕ) {b : ℕ} (hb : b < (rows n).length) :
    (grid n f).getD b [] = (rows n).map (f ((rows n).getD b (0, 0, 0))) := by
  rw [grid, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map,
    List.getD_eq_getElem _ _ hb]

theorem getD_row {n : ℕ} (g : Index → ℕ) {c : ℕ} (hc : c < (rows n).length) :
    ((rows n).map g).getD c 0 = g ((rows n).getD c (0, 0, 0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map,
    List.getD_eq_getElem _ _ hc]

theorem tensor_target {p : ℕ} (n : ℕ) (es : List (ℕ × ℕ)) (a : Fin (dim₁ (target n es)))
    (b : Fin (dim₂ (target n es))) (c : Fin (dim₃ (target n es))) :
    tensor p (target n es) a b c =
      if (a : ℕ) = 0 then
        (if unit ((rows n).getD b (0, 0, 0)) ((rows n).getD c (0, 0, 0)) then 1 else 0)
      else
        (if (unknowns n es).getD ((a : ℕ) - 1) ((0, 0, 0), (0, 0, 0)) =
          ((rows n).getD b (0, 0, 0), (rows n).getD c (0, 0, 0)) then 1 else 0) := by
  have hb : (b : ℕ) < (rows n).length := by simpa [dim₂_target] using b.2
  have hc : (c : ℕ) < (rows n).length := by simpa [dim₃_target] using c.2
  rw [tensor_apply, entry_eq]
  obtain ⟨a, ha⟩ := a
  rw [dim₁_target] at ha
  cases a with
  | zero =>
    rw [show (target n es).1.getD 0 [] = grid n (fun r c => if unit r c then 1 else 0) from rfl,
      getD_grid _ hb, getD_row _ hc]
    split_ifs <;> simp_all
  | succ a =>
    have ha' : a < (unknowns n es).length := by omega
    rw [show (target n es).1.getD (a + 1) [] = grid n (fun r c =>
        if (r, c) = (unknowns n es).getD a ((0, 0, 0), (0, 0, 0)) then 1 else 0) by
      rw [target, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using ha'),
        List.getElem_map, List.getD_eq_getElem _ _ ha'],
      getD_grid _ hb, getD_row _ hc]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> simp_all [eq_comm]

/-- The decision on the instance of a graph is the existence of a proper 3-colouring. -/
theorem dec_target_iff {p : ℕ} (hp : p.Prime) {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    tensorRankPrimeFieldDec p (MetaMathlibExt.BitstringEncoding.bitEncode (target n es)) =
      true ↔ ∃ col, Cslib.Complexity.Karp.ColProper col es := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [dec_iff]
  simp only [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, Option.some.injEq,
    exists_eq_left']
  rw [and_iff_right (wellFormed_target hp.two_le n es), feasible_iff]
  let U := {d // d ∈ rows n}
  let F := {q // q ∈ unknowns n es}
  let eR : Fin (rows n).length ≃ U := List.Nodup.getEquiv (rows n) (nodup_rows n)
  let eF : Fin (unknowns n es).length ≃ F :=
    List.Nodup.getEquiv (unknowns n es) (nodup_unknowns n es)
  let e₁ : Fin (dim₁ (target n es)) ≃ Option F :=
    (finCongr (dim₁_target n es)).trans ((finSuccEquiv _).trans (Equiv.optionCongr eF))
  let e₂ : Fin (dim₂ (target n es)) ≃ U := (finCongr (dim₂_target n es)).trans eR
  let e₃ : Fin (dim₃ (target n es)) ≃ U := (finCongr (dim₃_target n es)).trans eR
  let A : U → U → ZMod p := fun r c => if unit r.1 c.1 then 1 else 0
  let pos : F → U × U := fun q => (⟨q.1.1, (mem_unknowns.mp q.2).1⟩,
    ⟨q.1.2, (mem_unknowns.mp q.2).2.1⟩)
  have hpos : Function.Injective pos := by
    intro q q' h
    simp only [pos, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2))
  have hpos_eq (q : F) (x y : U) : pos q = (x, y) ↔ (q : Index × Index) = (x.1, y.1) := by
    constructor
    · intro h
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h))
    · intro h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hT : tensor p (target n es) = fun a b c => slices A pos (e₁ a) (e₂ b) (e₃ c) := by
    funext a b c
    rw [tensor_target]
    obtain ⟨a, ha⟩ := a
    have ha' := ha
    rw [dim₁_target] at ha'
    have hb : (b : ℕ) < (rows n).length := by simpa [dim₂_target] using b.2
    have hc : (c : ℕ) < (rows n).length := by simpa [dim₃_target] using c.2
    have h₂ : (e₂ b).1 = (rows n).getD b (0, 0, 0) := by
      rw [List.getD_eq_getElem _ _ hb]
      simp only [e₂, eR, Equiv.trans_apply, finCongr_apply]
      rw [List.Nodup.getEquiv_apply_coe]
      simp
    have h₃ : (e₃ c).1 = (rows n).getD c (0, 0, 0) := by
      rw [List.getD_eq_getElem _ _ hc]
      simp only [e₃, eR, Equiv.trans_apply, finCongr_apply]
      rw [List.Nodup.getEquiv_apply_coe]
      simp
    cases a with
    | zero =>
      simp only [↓reduceIte]
      have h₁ : e₁ ⟨0, ha⟩ = none := by
        simp only [e₁, Equiv.trans_apply, finCongr_apply]
        rw [show Fin.cast (dim₁_target n es) ⟨0, ha⟩ = 0 from rfl, finSuccEquiv_zero]
        rfl
      rw [h₁]
      simp only [slices, A, h₂, h₃]
    | succ a =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h₁ : e₁ ⟨a + 1, ha⟩ = some (eF ⟨a, by omega⟩) := by
        simp only [e₁, Equiv.trans_apply, finCongr_apply]
        rw [show Fin.cast (dim₁_target n es) ⟨a + 1, ha⟩ = Fin.succ ⟨a, by omega⟩ from rfl,
          finSuccEquiv_succ]
        rfl
      rw [h₁]
      have hq : ((eF ⟨a, by omega⟩ : F) : Index × Index) =
          (unknowns n es).getD a ((0, 0, 0), (0, 0, 0)) := by
        rw [List.getD_eq_getElem _ _ (show a < _ by omega)]
        simp only [eF]
        rw [List.Nodup.getEquiv_apply_coe]
        simp
      simp only [slices]
      by_cases hx : (unknowns n es).getD a ((0, 0, 0), (0, 0, 0)) =
          ((rows n).getD b (0, 0, 0), (rows n).getD c (0, 0, 0))
      · rw [ite_eq_left hx, ite_eq_left ((hpos_eq _ _ _).mpr (by rw [hq, h₂, h₃]; exact hx))]
      · rw [ite_eq_right hx, ite_eq_right
          (fun h => hx (by rw [← hq, ← h₂, ← h₃]; exact (hpos_eq _ _ _).mp h))]
  have hcardF : Fintype.card F = (unknowns n es).length := by
    rw [← Fintype.card_fin (unknowns n es).length]
    exact Fintype.card_congr eF.symm
  have hR : (target n es).2 = Fintype.card F + (coords n).length := by
    rw [hcardF]
    rfl
  rw [hR, hT, hasTrilinearRankAtMost_equiv (slices A pos) e₁ e₂ e₃,
    ← completion_iff hb (K := ZMod p)]
  have hcoord (q q' : U) (hq : q ∈ coordSet n) (hq' : q' ∈ coordSet n) :
      unknown es q.1 q'.1 = false ∧ unit q.1 q'.1 = (q.1 == q'.1) := by
    obtain ⟨⟨t, v, k⟩, hq₀⟩ := q
    obtain ⟨⟨t', w, l⟩, hq₀'⟩ := q'
    have h₁ : t ≤ 1 := fst_le_of_mem_coords (Finset.mem_filter.mp hq).2
    have h₂ : t' ≤ 1 := fst_le_of_mem_coords (Finset.mem_filter.mp hq').2
    constructor
    · simp only [unknown, linked]
      simp
      omega
    · simp only [unit, oneEntry]
      interval_cases t <;> interval_cases t' <;> simp <;> omega
  have hnot (r c : U) (hu : unknown es r.1 c.1 = false) : ∀ q : F, pos q ≠ (r, c) := by
    intro q hq
    have := (mem_unknowns.mp q.2).2.2
    rw [hpos_eq] at hq
    rw [hq, hu] at this
    exact Bool.false_ne_true this
  constructor
  · intro h
    obtain ⟨M, hM, hr⟩ := completion_of_rank_slices A pos hpos _ h
    let M' : Index → Index → ZMod p := fun r c =>
      if h : r ∈ rows n ∧ c ∈ rows n then M ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
    have hQ : ∀ q ∈ coordSet n, ∀ q' ∈ coordSet n, M q q' = if q = q' then 1 else 0 := by
      intro q hq q' hq'
      obtain ⟨hu, hunit⟩ := hcoord q q' hq hq'
      rw [hM q q' (hnot q q' hu)]
      simp only [A, hunit, beq_iff_eq, Subtype.ext_iff]
    rw [← card_coordSet n, matrixRankLE_iff M _ hQ] at hr
    refine ⟨M', fun r hr' c hc' hu => ?_, fun r hr' c hc' => ?_⟩
    · have hrc : r ∈ rows n ∧ c ∈ rows n := ⟨hr', hc'⟩
      simp only [M', dite_eq_left hrc]
      exact hM _ _ (hnot ⟨r, hr'⟩ ⟨c, hc'⟩ hu)
    · have hr'' : r ∈ rows n := List.mem_append_right _ hr'
      have hc'' : c ∈ rows n := List.mem_append_right _ hc'
      have hnq (d : U) (hd : d.1 ∈ lower n) : d ∉ coordSet n := fun hq => by
        have := fst_le_of_mem_coords (Finset.mem_filter.mp hq).2
        have := le_fst_of_mem_lower hd
        omega
      simp only [M', dite_eq_left (And.intro hr'' hc'')]
      rw [hr ⟨r, hr''⟩ ⟨c, hc''⟩ (hnq ⟨r, hr''⟩ hr') (hnq ⟨c, hc''⟩ hc'),
        ← sum_coordSet n (fun q => M' r q * M' q c)]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [M', dite_eq_left (And.intro hr'' q.2), dite_eq_left (And.intro q.2 hc'')]
      rfl
  · rintro ⟨M', hM', hsch⟩
    let M : U → U → ZMod p := fun r c => M' r.1 c.1
    have hfixU (r c : U) (h : ∀ q : F, pos q ≠ (r, c)) : unknown es r.1 c.1 = false := by
      by_contra hu
      rw [Bool.not_eq_false] at hu
      exact h ⟨(r.1, c.1), mem_unknowns.mpr ⟨r.2, c.2, hu⟩⟩ rfl
    refine rank_slices_of_completion A pos hpos _ M (fun r c h => hM' _ r.2 _ c.2 (hfixU r c h))
      ?_
    have hQ : ∀ q ∈ coordSet n, ∀ q' ∈ coordSet n, M q q' = if q = q' then 1 else 0 := by
      intro q hq q' hq'
      obtain ⟨hu, hunit⟩ := hcoord q q' hq hq'
      simp only [M, hM' _ q.2 _ q'.2 hu, hunit, beq_iff_eq, Subtype.ext_iff]
    rw [← card_coordSet n, matrixRankLE_iff M _ hQ]
    intro r c hr hc
    have hlow (d : U) (hd : d ∉ coordSet n) : d.1 ∈ lower n := by
      rcases List.mem_append.mp d.2 with h | h
      · exact absurd (show d ∈ coordSet n from Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩) hd
      · exact h
    simp only [M]
    rw [hsch _ (hlow r hr) _ (hlow c hc), ← sum_coordSet n (fun q => M' r.1 q * M' q c.1)]

/-! ### Writing the instance in polynomial time -/

section Writing

open MetaMathlibExt.BitstringEncoding Computability MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, List.map_map, Function.comp_def]

theorem bitEncode_index (d : Index) :
    bitEncode d = delimit (encodeNat d.1) ++ (delimit (encodeNat d.2.1) ++ encodeNat d.2.2) :=
  rfl

/-- The three fields of an encoded index. -/
def index (b : List Bool) : Index :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

theorem index_bitEncode (d : Index) : index (bitEncode d) = d := by
  simp [index, bitEncode_index]

theorem polyLength {x : List Bool → List Bool} (hx : IsPolyTime x) :
    IsPolyTime fun s => encodeNat (x s).length := by
  have hf (l : List Bool) : firstFrame (delimit l) = l := by simpa using firstFrame_delimit l []
  simpa only [Function.comp_def, hf] using
    (hx.comp MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength).comp
      polyFirstFrame

/-- Replace every bit by `false`. -/
def zeros : List Bool → List Bool := scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

theorem zeros_eq (b : List Bool) : zeros b = List.replicate b.length false := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    change [false] ++ zeros b = _
    rw [ih, List.length_cons, List.replicate_succ]
    rfl

theorem polyZeros : IsPolyTime zeros := polyScan _ _ _

theorem polyEqConst {a : List Bool → List Bool} (ha : IsPolyTime a) (m : ℕ) :
    IsPolyTime fun s => decide (decodeNat (a s) = m) := by
  simpa using polyNatEq ha (polyConst (encodeNat m))

theorem polyLeConst {a : List Bool → List Bool} (ha : IsPolyTime a) (m : ℕ) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ m) := by
  simpa [Nat.lt_succ_iff] using polyNatLt ha (polyConst (encodeNat (m + 1)))

theorem polyGeConst {a : List Bool → List Bool} (ha : IsPolyTime a) (m : ℕ) :
    IsPolyTime fun s => decide (m ≤ decodeNat (a s)) := by
  convert polyNotB (polyNatLt ha (polyConst (encodeNat m))) using 2 with s
  rw [Bool.eq_iff_iff]
  simp [decode_encodeNat]

/-- The fields of a computed index. -/
structure Fields (f : List Bool → List Bool) : Prop where
  t : IsPolyTime fun s => firstFrame (f s)
  v : IsPolyTime fun s => firstFrame (afterFrame (f s))
  k : IsPolyTime fun s => afterFrame (afterFrame (f s))

theorem fields {f : List Bool → List Bool} (hf : IsPolyTime f) : Fields f :=
  ⟨hf.comp polyFirstFrame, (hf.comp polyAfterFrame).comp polyFirstFrame,
    (hf.comp polyAfterFrame).comp polyAfterFrame⟩

theorem polyIndexEq {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (index (f s) = index (g s)) := by
  have a := fields hf
  have b := fields hg
  convert combine Bool.and (polyNatEq a.t b.t) (combine Bool.and (polyNatEq a.v b.v)
    (polyNatEq a.k b.k)) using 2 with s
  simp [index, Prod.ext_iff]

theorem polyOneEntry {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => oneEntry (index (f s)) (index (g s)) := by
  have a := fields hf
  have b := fields hg
  have hle : IsPolyTime fun s => decide ((index (f s)).1 ≤ 1) := polyLeConst a.t 1
  have h := combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.and hle (polyIndexEq hf hg))
      (combine Bool.and (polyEqConst a.t 2) (combine Bool.and (polyEqConst b.t 1)
        (combine Bool.and (polyNatEq b.v a.v) (polyNatEq b.k a.k)))))
      (combine Bool.and (polyEqConst a.t 3) (combine Bool.and (polyEqConst b.t 0)
        (combine Bool.and (polyEqConst b.v 0) (polyEqConst b.k 0)))))
    (combine Bool.and (polyEqConst a.t 4) (combine Bool.or (polyEqConst b.t 1)
      (polyEqConst b.t 3)))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [oneEntry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Prod.ext_iff]
  simp only [index]

theorem polyUnit {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => unit (index (f s)) (index (g s)) :=
  combine Bool.or (polyOneEntry hf hg) (polyOneEntry hg hf)

theorem polyLinked {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => linked (index (f s)) (index (g s)) := by
  have a := fields hf
  have b := fields hg
  have h := combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.and (polyEqConst a.t 2) (combine Bool.and (polyEqConst b.t 3)
        (polyNatEq a.v b.v)))
      (combine Bool.and (polyEqConst a.t 4) (polyEqConst b.t 3)))
      (combine Bool.and (polyEqConst a.t 3) (combine Bool.and (polyEqConst b.t 2)
        (polyNatEq a.v b.v))))
      (combine Bool.and (polyEqConst a.t 3) (polyEqConst b.t 4)))
    (combine Bool.and (polyEqConst a.t 2) (combine Bool.and (polyEqConst b.t 2)
      (combine Bool.and (polyNatEq a.v b.v) (polyNotB (polyNatEq a.k b.k)))))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [linked, index, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

/-- The edges, each a frame holding its two endpoints in unary. -/
def edgeBits (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e => delimit (delimit (List.replicate e.1 false) ++ List.replicate e.2 false)

/-- Whether the edge bits list the pair of binary numbers `u` and `v`. -/
def edgeTest (E u v : List Bool) : Bool :=
  anyF (fun q p =>
    decide (decodeNat (firstFrame q) = decodeNat (encodeNat (firstFrame p).length)) &&
      decide (decodeNat (afterFrame q) = decodeNat (encodeNat (afterFrame p).length)))
    (delimit u ++ v) E

theorem edgeTest_spec (es : List (ℕ × ℕ)) (u v : ℕ) :
    edgeTest (edgeBits es) (encodeNat u) (encodeNat v) = decide ((u, v) ∈ es) := by
  have he : edgeBits es = ((es.map fun e => delimit (List.replicate e.1 false) ++
      List.replicate e.2 false).map delimit).flatten := by
    simp [edgeBits, List.flatMap, List.map_map, Function.comp_def]
  rw [edgeTest, he, anyF, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨e, he, h⟩
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq, decode_encodeNat, List.length_replicate] at h
    rw [h.1, h.2]
    exact he
  · intro h
    exact ⟨(u, v), h, by simp⟩

theorem polyEdgeTest {E u v : List Bool → List Bool} (hE : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => edgeTest (E s) (u s) (v s) :=
  polyAnyF (combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyLength (polyAfterFrame.comp polyFirstFrame)))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyLength (polyAfterFrame.comp polyAfterFrame))))
    (polyPack hu hv) hE

theorem polyBeqFst {f : List Bool → List Bool} (hf : IsPolyTime f) (m : ℕ) :
    IsPolyTime fun s => (index (f s)).1 == m := by
  convert polyEqConst (fields hf).t m using 2 with s
  rw [Bool.eq_iff_iff]
  simp [index]

theorem polyBeqSnd {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (index (f s)).2.1 == (index (g s)).2.1 := by
  convert polyNatEq (fields hf).v (fields hg).v using 2 with s
  rw [Bool.eq_iff_iff]
  simp [index]

theorem polyBeqThd {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (index (f s)).2.2 == (index (g s)).2.2 := by
  convert polyNatEq (fields hf).k (fields hg).k using 2 with s
  rw [Bool.eq_iff_iff]
  simp [index]

theorem polyBeqZero {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => index (f s) == (0, 0, 0) := by
  have a := fields hf
  convert combine Bool.and (polyEqConst a.t 0) (combine Bool.and (polyEqConst a.v 0)
    (polyEqConst a.k 0)) using 2 with s
  rw [Bool.eq_iff_iff]
  simp [index]

/-- The unknown positions outside the lower right block. -/
def unknownOuter (r c : Index) : Bool :=
  (r.1 == 2 && c == (0, 0, 0)) || (r == (0, 0, 0) && c.1 == 2) ||
    (r.1 == 3 && c.1 == 1 && r.2.1 == c.2.1) || (r.1 == 1 && c.1 == 3 && r.2.1 == c.2.1)

/-- The unknown positions of the lower right block, given whether the pair is an edge. -/
def unknownInner (r c : Index) (edge : Bool) : Bool :=
  decide (2 ≤ r.1) && decide (2 ≤ c.1) && !linked r c &&
    !(r.1 == 2 && c.1 == 2 && r.2.2 == c.2.2 && edge)

theorem unknown_eq (es : List (ℕ × ℕ)) (r c : Index) :
    unknown es r c = (unknownOuter r c || unknownInner r c (decide ((r.2.1, c.2.1) ∈ es))) :=
  rfl

/-- The unknown positions, read from the edge bits and two encoded indices. -/
def unknownBits (E rb cb : List Bool) : Bool :=
  unknownOuter (index rb) (index cb) ||
    unknownInner (index rb) (index cb)
      (edgeTest E (firstFrame (afterFrame rb)) (firstFrame (afterFrame cb)))

theorem unknownBits_spec (es : List (ℕ × ℕ)) (r c : Index) :
    unknownBits (edgeBits es) (bitEncode r) (bitEncode c) = unknown es r c := by
  rw [unknown_eq, unknownBits, index_bitEncode, index_bitEncode, bitEncode_index r,
    bitEncode_index c]
  simp only [afterFrame_delimit, firstFrame_delimit, edgeTest_spec]

theorem polyUnknownBits {E f g : List Bool → List Bool} (hE : IsPolyTime E) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => unknownBits (E s) (f s) (g s) := by
  have a := fields hf
  have b := fields hg
  have hout : IsPolyTime fun s => unknownOuter (index (f s)) (index (g s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.and (polyBeqFst hf 2) (polyBeqZero hg))
      (combine Bool.and (polyBeqZero hf) (polyBeqFst hg 2)))
      (combine Bool.and (combine Bool.and (polyBeqFst hf 3) (polyBeqFst hg 1)) (polyBeqSnd hf hg)))
      (combine Bool.and (combine Bool.and (polyBeqFst hf 1) (polyBeqFst hg 3)) (polyBeqSnd hf hg))
  have hin : IsPolyTime fun s => unknownInner (index (f s)) (index (g s))
      (edgeTest (E s) (firstFrame (afterFrame (f s))) (firstFrame (afterFrame (g s)))) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (show IsPolyTime fun s => decide (2 ≤ (index (f s)).1) from polyGeConst a.t 2)
      (show IsPolyTime fun s => decide (2 ≤ (index (g s)).1) from polyGeConst b.t 2))
      (polyNotB (polyLinked hf hg)))
      (polyNotB (combine Bool.and (combine Bool.and (combine Bool.and (polyBeqFst hf 2)
        (polyBeqFst hg 2)) (polyBeqThd hf hg)) (polyEdgeTest hE a.v b.v)))
  exact combine Bool.or hout hin

theorem rows_flatMap {β : Type*} (n : ℕ) (G : Index → List β) :
    (rows n).flatMap G = G (0, 0, 0) ++
      ((List.range n).flatMap fun v => (List.range 3).flatMap fun k => G (1, v, k)) ++
      (((List.range n).flatMap fun v => (List.range 3).flatMap fun k => G (2, v, k)) ++
        ((List.range n).flatMap fun v => G (3, v, 0)) ++ G (4, 0, 0)) := by
  simp [rows, coords, lower, List.flatMap_append, List.flatMap_assoc, List.flatMap_map,
    List.append_assoc]

/-- Looping over the indices of the rows takes polynomial time. -/
theorem polyRowsLoop {N : List Bool → ℕ} {ctx : List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hN : IsPolyTime fun x => List.replicate (N x) false) (hctx : IsPolyTime ctx)
    (hF : IsPolyTime fun s => F (firstFrame s) (afterFrame s)) :
    IsPolyTime fun x => (rows (N x)).flatMap fun d => F (bitEncode d) (ctx x) := by
  have hpoint {t : ℕ} {v k c : List Bool → List Bool} (hv : IsPolyTime v) (hk : IsPolyTime k)
      (hc : IsPolyTime c) :
      IsPolyTime fun s => F (delimit (encodeNat t) ++ (delimit (v s) ++ k s)) (c s) := by
    have := (polyPack (polyPack (polyConst (encodeNat t)) (polyPack hv hk)) hc).comp hF
    simpa [Function.comp_def] using this
  have hdouble (t : ℕ) : IsPolyTime fun x => (List.range (N x)).flatMap fun v =>
      (List.range 3).flatMap fun k => F (bitEncode ((t, v, k) : Index)) (ctx x) := by
    apply polyFlatMapRange hN
    apply polyFlatMapRange (n := fun _ => 3) (polyConst (List.replicate 3 false))
    simp only [bitEncode_index]
    exact hpoint (polyLength (polyAfterFrame.comp polyFirstFrame)) (polyLength polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp hctx)
  have hsingle : IsPolyTime fun x => (List.range (N x)).flatMap fun v =>
      F (bitEncode ((3, v, 0) : Index)) (ctx x) := by
    apply polyFlatMapRange hN
    simp only [bitEncode_index]
    exact hpoint (polyLength polyFirstFrame) (polyConst (encodeNat 0)) (polyAfterFrame.comp hctx)
  have hconst (d : Index) : IsPolyTime fun x => F (bitEncode d) (ctx x) := by
    have := (polyPack (polyConst (bitEncode d)) hctx).comp hF
    simpa [Function.comp_def] using this
  simp only [rows_flatMap]
  exact polyAppend (polyAppend (hconst _) (hdouble 1))
    (polyAppend (polyAppend (hdouble 2) hsingle) (hconst _))

theorem bitEncode_grid (n : ℕ) (f : Index → Index → ℕ) :
    bitEncode (grid n f) = (rows n).flatMap fun r =>
      delimit ((rows n).flatMap fun c => delimit (encodeNat (f r c))) := by
  rw [grid, bitEncode_list, List.flatMap_map]
  congr 1
  funext r
  rw [bitEncode_list, List.flatMap_map]
  rfl

theorem flatMap_filter_map {α β : Type*} (l : List α) (p : α → Bool) (g : α → List β) :
    ((l.filter p).flatMap g) = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split <;> simp_all

theorem bitEncode_target (n : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (target n es) =
      delimit (delimit (bitEncode (grid n fun r c => if unit r c then 1 else 0)) ++
        (rows n).flatMap fun r => (rows n).flatMap fun c => if unknown es r c then
          delimit (bitEncode (grid n fun r' c' => if (r', c') = (r, c) then 1 else 0)) else []) ++
      encodeNat (((rows n).flatMap fun r => (rows n).flatMap fun c =>
        if unknown es r c then [false] else []).length + (coords n).length) := by
  have hfilter {α : Type} (l : List α) (p : α → Bool) :
      (l.filter p).length = (l.flatMap fun a => if p a then [false] else []).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons, List.flatMap_cons]
      split <;> simp_all
  have hcount : (unknowns n es).length = ((rows n).flatMap fun r => (rows n).flatMap fun c =>
      if unknown es r c then [false] else []).length := by
    simp only [unknowns, List.length_flatMap, List.length_map]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [← List.length_flatMap]
    exact hfilter _ _
  rw [show bitEncode (target n es) = delimit (delimit (bitEncode
      (grid n fun r c => if unit r c then 1 else 0)) ++ bitEncode ((unknowns n es).map
        fun q => grid n fun r c => if (r, c) = q then 1 else 0)) ++
      encodeNat ((unknowns n es).length + (coords n).length) from rfl]
  rw [hcount, bitEncode_list (List.map _ (unknowns n es)), List.flatMap_map, unknowns,
    List.flatMap_assoc]
  simp only [List.flatMap_map, flatMap_filter_map]

/-! #### Reading the graph -/

/-- Rewrite a graph code as frames: the vertex count, then each edge. -/
def parseStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

/-- The frames of a graph code. -/
def parse : List Bool → List Bool := scan parseStep (fun _ => []) 0

/-- The bits of a payload, each preceded by a marker. -/
def pairs (p : List Bool) : List Bool := p.flatMap fun b => [true, b]

theorem delimit_append (p q : List Bool) : delimit (p ++ q) = pairs p ++ delimit q := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change true :: b :: delimit (p ++ q) = _
    rw [ih]
    rfl

theorem scan_count (n : ℕ) (rest : List Bool) :
    scan parseStep (fun _ => []) 0 (List.replicate n true ++ false :: rest) =
      delimit (List.replicate n false) ++ scan parseStep (fun _ => []) 1 rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    change [true, false] ++ scan parseStep (fun _ => []) 0 _ = _
    rw [ih]
    rfl

theorem scan_second (v : ℕ) (rest : List Bool) :
    scan parseStep (fun _ => []) 2 (List.replicate v true ++ false :: rest) =
      delimit (List.replicate v false) ++ scan parseStep (fun _ => []) 1 rest := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    change [true, false] ++ scan parseStep (fun _ => []) 2 _ = _
    rw [ih]
    rfl

theorem scan_first (u : ℕ) (rest : List Bool) :
    scan parseStep (fun _ => []) 1 (List.replicate u true ++ false :: rest) =
      pairs (delimit (List.replicate u false)) ++ scan parseStep (fun _ => []) 2 rest := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    change [true, true, true, false] ++ scan parseStep (fun _ => []) 1 _ = _
    rw [ih]
    rfl

theorem scan_edges (es : List (ℕ × ℕ)) :
    scan parseStep (fun _ => []) 1 (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      edgeBits es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.append_assoc, List.cons_append, List.append_assoc,
      List.singleton_append, scan_first, scan_second, ih]
    change _ = delimit (delimit (List.replicate e.1 false) ++ List.replicate e.2 false) ++
      edgeBits es
    rw [delimit_append, List.append_assoc]

theorem parse_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parse (Cslib.Complexity.Karp.encodeE n es) =
      delimit (List.replicate n false) ++ edgeBits es := by
  rw [parse, Cslib.Complexity.Karp.encodeE, scan_count, scan_edges]

theorem polyParse : IsPolyTime parse := polyScan _ _ _

/-! #### Writing the slices -/

/-- The vertex count of the frames of a graph. -/
def count (y : List Bool) : ℕ := (firstFrame y).length

/-- An entry of the slice of the known entries. -/
def knownEntry (cb s : List Bool) : List Bool :=
  delimit (encodeNat (if unit (index (firstFrame s)) (index cb) then 1 else 0))

/-- A row of the slice of the known entries. -/
def knownRow (rb y : List Bool) : List Bool :=
  delimit ((rows (count y)).flatMap fun c => knownEntry (bitEncode c) (delimit rb ++ y))

/-- The slice of the known entries. -/
def knownSlice (y : List Bool) : List Bool :=
  (rows (count y)).flatMap fun r => knownRow (bitEncode r) y

/-- An entry of the unit slice of an unknown position; the context holds the entry's row, the
position's column and row, then the graph. -/
def unitEntry (cb s : List Bool) : List Bool :=
  delimit (encodeNat (if (index (firstFrame s), index cb) =
    (index (firstFrame (afterFrame (afterFrame s))), index (firstFrame (afterFrame s)))
    then 1 else 0))

/-- A row of the unit slice of an unknown position. -/
def unitRow (rb s : List Bool) : List Bool :=
  delimit ((rows (count (afterFrame (afterFrame s)))).flatMap fun c =>
    unitEntry (bitEncode c) (delimit rb ++ s))

/-- The unit slice of an unknown position, whose column and row the context holds. -/
def unitSlice (s : List Bool) : List Bool :=
  (rows (count (afterFrame (afterFrame s)))).flatMap fun r => unitRow (bitEncode r) s

/-- The unit slice of a position, if it is unknown; the context holds its row and the graph. -/
def unitCell (cb s : List Bool) : List Bool :=
  if unknownBits (afterFrame (afterFrame s)) (firstFrame s) cb then
    delimit (unitSlice (delimit cb ++ s)) else []

/-- The unit slices of the unknown positions of a row. -/
def unitLine (rb y : List Bool) : List Bool :=
  (rows (count y)).flatMap fun c => unitCell (bitEncode c) (delimit rb ++ y)

/-- The unit slices of the unknown positions. -/
def unitSlices (y : List Bool) : List Bool :=
  (rows (count y)).flatMap fun r => unitLine (bitEncode r) y

/-- One bit for a position, if it is unknown. -/
def tallyCell (cb s : List Bool) : List Bool :=
  if unknownBits (afterFrame (afterFrame s)) (firstFrame s) cb then [false] else []

/-- One bit for each unknown position of a row. -/
def tallyLine (rb y : List Bool) : List Bool :=
  (rows (count y)).flatMap fun c => tallyCell (bitEncode c) (delimit rb ++ y)

/-- The rank bound, in binary. -/
def bound (y : List Bool) : List Bool :=
  encodeNat (((rows (count y)).flatMap fun r => tallyLine (bitEncode r) y) ++
    (zeros (firstFrame y) ++ zeros (firstFrame y) ++ zeros (firstFrame y) ++ [false])).length

/-- The instance, written from the frames of a graph. -/
def write (y : List Bool) : List Bool :=
  delimit (delimit (knownSlice y) ++ unitSlices y) ++ bound y

theorem length_coords (n : ℕ) : (coords n).length = 3 * n + 1 := by
  simp [coords, List.length_flatMap]
  ring

theorem write_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    write (delimit (List.replicate n false) ++ edgeBits es) = bitEncode (target n es) := by
  have hc : count (delimit (List.replicate n false) ++ edgeBits es) = n := by
    simp [count]
  have hs (rb : List Bool) : afterFrame (afterFrame (delimit rb ++
      (delimit (List.replicate n false) ++ edgeBits es))) = edgeBits es := by
    simp only [afterFrame_delimit]
  have hknown : knownSlice (delimit (List.replicate n false) ++ edgeBits es) =
      bitEncode (grid n fun r c => if unit r c then 1 else 0) := by
    rw [knownSlice, hc, bitEncode_grid]
    refine List.flatMap_congr fun r _ => ?_
    rw [knownRow, hc]
    refine congrArg delimit (List.flatMap_congr fun c _ => ?_)
    simp only [knownEntry, firstFrame_delimit, index_bitEncode]
  have hunit (r c : Index) : unitSlice (delimit (bitEncode c) ++ (delimit (bitEncode r) ++
      (delimit (List.replicate n false) ++ edgeBits es))) =
      bitEncode (grid n fun r' c' => if (r', c') = (r, c) then 1 else 0) := by
    rw [unitSlice, afterFrame_delimit, afterFrame_delimit, hc, bitEncode_grid]
    refine List.flatMap_congr fun r' _ => ?_
    rw [unitRow, afterFrame_delimit, afterFrame_delimit, hc]
    refine congrArg delimit (List.flatMap_congr fun c' _ => ?_)
    simp only [unitEntry, firstFrame_delimit, afterFrame_delimit, index_bitEncode]
  have hunits : unitSlices (delimit (List.replicate n false) ++ edgeBits es) =
      (rows n).flatMap fun r => (rows n).flatMap fun c => if unknown es r c then
        delimit (bitEncode (grid n fun r' c' => if (r', c') = (r, c) then 1 else 0)) else [] := by
    rw [unitSlices, hc]
    refine List.flatMap_congr fun r _ => ?_
    rw [unitLine, hc]
    refine List.flatMap_congr fun c _ => ?_
    rw [unitCell, hs, firstFrame_delimit, unknownBits_spec, hunit]
  have htally : ((rows (count (delimit (List.replicate n false) ++ edgeBits es))).flatMap
      fun r => tallyLine (bitEncode r) (delimit (List.replicate n false) ++ edgeBits es)) =
      (rows n).flatMap fun r => (rows n).flatMap fun c =>
        if unknown es r c then [false] else [] := by
    rw [hc]
    refine List.flatMap_congr fun r _ => ?_
    rw [tallyLine, hc]
    refine List.flatMap_congr fun c _ => ?_
    rw [tallyCell, hs, firstFrame_delimit, unknownBits_spec]
  rw [bitEncode_target, write, hknown, hunits, bound, htally, firstFrame_delimit, zeros_eq,
    length_coords]
  congr 2
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  ring

theorem polyCount : IsPolyTime fun y => List.replicate (count y) false := by
  simpa [count, Function.comp_def, zeros_eq] using polyFirstFrame.comp polyZeros

theorem polyId : IsPolyTime fun x : List Bool => x := ⟨Turing.idComputableInPolyTime _⟩

theorem polyCtx : IsPolyTime fun s => delimit (firstFrame s) ++ afterFrame s :=
  polyPack polyFirstFrame polyAfterFrame

theorem polyCount₁ : IsPolyTime fun s => List.replicate (count (afterFrame s)) false :=
  polyAfterFrame.comp polyCount

theorem polyKnownEntry : IsPolyTime fun s => knownEntry (firstFrame s) (afterFrame s) := by
  have h := polyIte (polyUnit (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
    (polyConst (delimit (encodeNat 1))) (polyConst (delimit (encodeNat 0)))
  refine (congrArg IsPolyTime (funext fun s => ?_)).mpr h
  simp only [knownEntry, Function.comp_apply]
  split_ifs <;> rfl

theorem polyKnownSlice : IsPolyTime knownSlice := by
  have hrow : IsPolyTime fun s => knownRow (firstFrame s) (afterFrame s) :=
    (polyRowsLoop (N := fun s => count (afterFrame s))
      (ctx := fun s => delimit (firstFrame s) ++ afterFrame s) (F := knownEntry)
      polyCount₁ polyCtx polyKnownEntry).comp polyDelimit
  exact polyRowsLoop (N := count) (ctx := fun y => y) (F := knownRow) polyCount polyId hrow

theorem polyUnitEntry : IsPolyTime fun s => unitEntry (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have h := polyIte (combine Bool.and (polyIndexEq (r.comp f) (((r.comp r).comp r).comp f))
    (polyIndexEq f ((r.comp r).comp f))) (polyConst (delimit (encodeNat 1)))
    (polyConst (delimit (encodeNat 0)))
  refine (congrArg IsPolyTime (funext fun s => ?_)).mpr h
  simp only [unitEntry, Function.comp_apply, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

theorem polyUnitSlice : IsPolyTime unitSlice := by
  have r := polyAfterFrame
  have hrow : IsPolyTime fun s => unitRow (firstFrame s) (afterFrame s) :=
    (polyRowsLoop (N := fun s => count (afterFrame (afterFrame (afterFrame s))))
      (ctx := fun s => delimit (firstFrame s) ++ afterFrame s) (F := unitEntry)
      (((r.comp r).comp r).comp polyCount) polyCtx polyUnitEntry).comp polyDelimit
  exact polyRowsLoop (N := fun s => count (afterFrame (afterFrame s))) (ctx := fun s => s)
    (F := unitRow) ((r.comp r).comp polyCount) polyId hrow

theorem polyUnitSlices : IsPolyTime unitSlices := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hcell : IsPolyTime fun s => unitCell (firstFrame s) (afterFrame s) :=
    polyIte (polyUnknownBits ((r.comp r).comp r) (r.comp f) f)
      ((polyCtx.comp polyUnitSlice).comp polyDelimit) (polyConst [])
  have hline : IsPolyTime fun s => unitLine (firstFrame s) (afterFrame s) :=
    polyRowsLoop (N := fun s => count (afterFrame s))
      (ctx := fun s => delimit (firstFrame s) ++ afterFrame s) (F := unitCell) polyCount₁ polyCtx
      hcell
  exact polyRowsLoop (N := count) (ctx := fun y => y) (F := unitLine) polyCount polyId hline

theorem polyBound : IsPolyTime bound := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hcell : IsPolyTime fun s => tallyCell (firstFrame s) (afterFrame s) :=
    polyIte (polyUnknownBits ((r.comp r).comp r) (r.comp f) f) (polyConst _) (polyConst _)
  have hline : IsPolyTime fun s => tallyLine (firstFrame s) (afterFrame s) :=
    polyRowsLoop (N := fun s => count (afterFrame s))
      (ctx := fun s => delimit (firstFrame s) ++ afterFrame s) (F := tallyCell) polyCount₁ polyCtx
      hcell
  have hz : IsPolyTime fun y => zeros (firstFrame y) := f.comp polyZeros
  exact polyLength (polyAppend
    (polyRowsLoop (N := count) (ctx := fun y => y) (F := tallyLine) polyCount polyId hline)
    (polyAppend (polyAppend (polyAppend hz hz) hz) (polyConst [false])))

theorem write_eq :
    write = fun y => delimit (delimit (knownSlice y) ++ unitSlices y) ++ bound y := by
  funext y
  simp only [write]

theorem polyWrite : IsPolyTime write := by
  have h₀ := polyPack polyKnownSlice polyUnitSlices
  have h₁ := h₀.comp polyDelimit
  have h₂ := polyAppend h₁ polyBound
  simp only [Function.comp_def] at h₂
  rw [write_eq]
  exact h₂

theorem exists_convert : ∃ g : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime g ∧
      ∀ n es, g (Cslib.Complexity.Karp.encodeE n es) =
        MetaMathlibExt.BitstringEncoding.bitEncode (target n es) :=
  ⟨write ∘ parse, polyParse.comp polyWrite, fun n es => by
    rw [Function.comp_apply, parse_encodeE, write_spec]⟩

end Writing

/-- **SAT reduces to TENSOR RANK over the prime field `ZMod p`, for every prime `p`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Håstad (1990); Hillar and Lim (2013), Section 8. -/
public theorem satDec_polyManyOneRed_tensorRankPrimeField (p : ℕ) (hp : p.Prime) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (tensorRankPrimeFieldDec p) := by
  classical
  obtain ⟨g, hg, h⟩ := exists_convert
  refine ⟨g ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp hg, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e hy => ⟨(hb e hy).1, (hb e hy).2.1⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, h,
    Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, and_iff_right hr,
    Cslib.Complexity.Karp.colorable_iff_exists_colProper hb, dec_target_iff hp hb]

end MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField
