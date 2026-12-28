/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP

This module proves `partialLatinSquareAnotherCompletion_mem_NP`. Method: the certificate is the
other completion with the list of indices `0, …, n - 1`, checked on the raw input with the loops
over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (length_encode_list_le)
open MinimumEquivalentDigraph (decode_tail_append)

/-! ### The check on decoded instances -/

/-- The matrix `A` has `n` rows of length `n`. -/
private def shapeB (n : ℕ) (A : List (List ℕ)) : Bool :=
  decide (A.length = n) && A.all fun R => decide (R.length = n)

/-- Every entry of `A` is at most `n`. -/
private def boundB (n : ℕ) (A : List (List ℕ)) : Bool :=
  A.all fun R => R.all fun e => !decide (n < e)

/-- No entry of `A` is `0`. -/
private def posB (A : List (List ℕ)) : Bool := A.all fun R => R.all fun e => !decide (e = 0)

/-- `A` has the shape of `M` and agrees with `M` on the nonzero entries of `M`. -/
private def agreeB (M A : List (List ℕ)) : Bool :=
  decide (M.length = A.length) && (M.zip A).all fun p =>
    decide (p.1.length = p.2.length) && (p.1.zip p.2).all fun q =>
      decide (q.1 = 0) || decide (q.1 = q.2)

/-- In each row of `A`, the entries at two distinct positions of `I` differ. -/
private def rowB (I : List ℕ) (A : List (List ℕ)) : Bool :=
  A.all fun R => I.all fun c₁ => I.all fun c₂ =>
    decide (c₁ = c₂) || !decide (R.getD c₁ 0 = R.getD c₂ 0)

/-- Two rows of `A` at distinct positions of `I` have the same length and differ at every
position. -/
private def colB (I : List ℕ) (A : List (List ℕ)) : Bool :=
  I.all fun r₁ => I.all fun r₂ => decide (r₁ = r₂) ||
    (decide ((A.getD r₁ []).length = (A.getD r₂ []).length) &&
      ((A.getD r₁ []).zip (A.getD r₂ [])).all fun p => !decide (p.1 = p.2))

/-- A statement about the pairs of two lists of equal length, read entrywise. -/
private theorem forall_mem_zip_iff {α β : Type} {l₁ : List α} {l₂ : List β} {Q : α × β → Prop}
    (h : l₁.length = l₂.length) :
    (∀ p ∈ l₁.zip l₂, Q p) ↔ ∀ i (h₁ : i < l₁.length), Q (l₁[i], l₂[i]'(h ▸ h₁)) := by
  constructor
  · intro hall i h₁
    have hz : i < (l₁.zip l₂).length := by simp [h₁, ← h]
    simpa using hall _ (List.getElem_mem hz)
  · intro hall p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, lt_min_iff] at hi
    simpa using hall i hi.1

/-- **Completions, as checks.** For a well-formed `(n, M)`, the matrix `A` completes `M`
exactly when the shape, bound, nonzero, agreement and Latin checks pass, the Latin checks over
the indices `0, …, n - 1`. -/
private theorem isCompletion_iff_check {n : ℕ} {M A : List (List ℕ)}
    (hM : LatinSquareCompletion.WellFormed (n, M)) :
    IsCompletion (n, M) A ↔
      (shapeB n A && boundB n A && posB A && agreeB M A && rowB (List.range n) A &&
        colB (List.range n) A) = true := by
  obtain ⟨hn, hMl, hMr, -⟩ := hM
  dsimp only at hn hMl hMr
  rw [isCompletion_iff]
  simp only [entry_eq_getD]
  simp only [Bool.and_eq_true, shapeB, boundB, posB, agreeB, rowB, colB, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨-, hAl, hAr, hAb⟩, hA0, hagree, comp, hcl, hcr, hca, hrow, hcol⟩
    dsimp only at hAl hAr hAb hA0 hagree hcl hcr hca hrow hcol
    have hAmem : ∀ r < n, A.getD r [] ∈ A := fun r hr => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    -- `A` is full, so it agrees with `comp` below `n`
    have hrowA : ∀ r < n, A.getD r [] = comp.getD r [] := by
      intro r hr
      have hr1 := hAr _ (hAmem r hr)
      have hr2 : (comp.getD r []).length = n := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcr _ (List.getElem_mem _)
      refine List.ext_getElem (by omega) fun c h1 h2 => ?_
      have := hca r hr c (by omega)
      have h0 := hA0 r hr c (by omega)
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
      exact this.resolve_left h0
    have hnd : ∀ {l : List ℕ}, l.Perm ((List.range n).map (· + 1)) → l.Nodup := fun h =>
      h.nodup_iff.mpr ((List.nodup_range).map fun a b h => by simpa using h)
    refine ⟨⟨⟨⟨⟨⟨hAl, hAr⟩, fun R hR e he => by have := hAb R hR e he; omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro R hR e he
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hR
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp he
      have hrl := hAr _ (List.getElem_mem hr)
      have := hA0 r (by omega) c (by omega)
      simp only [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc] at this
      exact this
    · refine ⟨by omega, (forall_mem_zip_iff (by omega)).mpr fun r hr => ?_⟩
      dsimp only
      have hMr' := hMr _ (List.getElem_mem hr)
      have hAr' := hAr _ (List.getElem_mem (show r < A.length by omega))
      refine ⟨by omega, (forall_mem_zip_iff (by omega)).mpr fun c hc => ?_⟩
      dsimp only
      have := hagree r (by omega) c (by omega)
      simp only [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc,
        List.getD_eq_getElem _ _ (show r < A.length by omega),
        List.getD_eq_getElem _ _ (show c < A[r].length by omega)] at this
      exact this
    · intro R hR c₁ hc₁ c₂ hc₂
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hR
      have hnR := hnd (hrowA r (by omega) ▸ hrow r (by omega))
      rw [List.getD_eq_getElem _ _ hr] at hnR
      have hl := hAr _ (List.getElem_mem hr)
      by_cases h : c₁ = c₂
      · exact Or.inl h
      · right
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        intro he
        exact h ((List.Nodup.getElem_inj_iff hnR).mp he)
    · intro r₁ hr₁ r₂ hr₂
      by_cases h : r₁ = r₂
      · exact Or.inl h
      · right
        have hl₁ := hAr _ (hAmem r₁ hr₁)
        have hl₂ := hAr _ (hAmem r₂ hr₂)
        refine ⟨by omega, (forall_mem_zip_iff (by omega)).mpr fun c hc => ?_⟩
        dsimp only
        have hnC := hnd (hcol c (by omega))
        rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, hrowA r₁ hr₁,
          hrowA r₂ hr₂]
        intro he
        have h₁ : (List.map (fun r => (comp.getD r []).getD c 0) (List.range n))[r₁]'(by simpa) =
            (List.map (fun r => (comp.getD r []).getD c 0) (List.range n))[r₂]'(by simpa) := by
          simpa using he
        exact h (by simpa using (List.Nodup.getElem_inj_iff hnC).mp h₁)
  · rintro ⟨⟨⟨⟨⟨⟨hAl, hAr⟩, hAb⟩, hA0⟩, ⟨hMAl, hag⟩⟩, hrowB⟩, hcolB⟩
    have hAmem : ∀ r < n, A.getD r [] ∈ A := fun r hr => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hmemA : ∀ r < n, ∀ c < n, (A.getD r []).getD c 0 ≠ 0 ∧
        (A.getD r []).getD c 0 ≤ n := by
      intro r hr c hc
      have hR := hAmem r hr
      have hl := hAr _ hR
      have he : (A.getD r []).getD c 0 ∈ A.getD r [] := by
        rw [List.getD_eq_getElem (A.getD r []) 0 (show c < (A.getD r []).length by omega)]
        exact List.getElem_mem _
      exact ⟨hA0 _ hR _ he, by have := hAb _ hR _ he; omega⟩
    -- `n` distinct numbers in `1, …, n` are a permutation of `1, …, n`
    have hperm : ∀ {l : List ℕ}, l.length = n → (∀ x ∈ l, x ≠ 0 ∧ x ≤ n) → l.Nodup →
        l.Perm ((List.range n).map (· + 1)) := fun hlen hval hnd =>
      (hnd.subperm fun x hx => by
        obtain ⟨h0, hn⟩ := hval x hx
        simp only [List.mem_map, List.mem_range]
        exact ⟨x - 1, by omega, by omega⟩).perm_of_length_le (by simp [hlen])
    refine ⟨⟨hn, hAl, hAr, fun R hR e he => by have := hAb R hR e he; omega⟩,
      fun r hr c hc => (hmemA r hr c hc).1, fun r hr c hc => ?_,
      A, hAl, hAr, fun r hr c hc => Or.inr rfl, fun r hr => ?_, fun c hc => ?_⟩
    · have hMr' := hMr _ (List.getElem_mem (show r < M.length by omega))
      have hAr' := hAr _ (List.getElem_mem (show r < A.length by omega))
      have h1 := (forall_mem_zip_iff hMAl).mp hag r (by omega)
      dsimp only at h1
      have h2 := (forall_mem_zip_iff h1.1).mp h1.2 c (by omega)
      dsimp only at h2
      simp only [List.getD_eq_getElem _ _ (show r < M.length by omega),
        List.getD_eq_getElem _ _ (show c < M[r].length by omega),
        List.getD_eq_getElem _ _ (show r < A.length by omega),
        List.getD_eq_getElem _ _ (show c < A[r].length by omega)]
      exact h2
    · have hl := hAr _ (hAmem r hr)
      refine hperm hl (fun x hx => ?_) (List.nodup_iff_injective_get.mpr fun i j hij => ?_)
      · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
        have := hmemA r hr c (by omega)
        rwa [List.getD_eq_getElem _ _ hc] at this
      · by_contra hne
        have h := (hrowB _ (hAmem r hr) i (by have := i.2; omega) j
          (by have := j.2; omega)).resolve_left fun h => hne (Fin.ext h)
        rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h
        exact h (by simpa [List.get_eq_getElem] using hij)
    · refine hperm (by simp) (fun x hx => ?_) ?_
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hmemA r (List.mem_range.mp hr) c hc
      · refine List.Nodup.map_on (fun r₁ hr₁ r₂ hr₂ he => ?_) List.nodup_range
        rw [List.mem_range] at hr₁ hr₂
        by_contra hne
        have h := (hcolB r₁ hr₁ r₂ hr₂).resolve_left hne
        have hl₁ := hAr _ (hAmem r₁ hr₁)
        have h3 := (forall_mem_zip_iff h.1).mp h.2 c (by omega)
        dsimp only at h3
        rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0] at h3
        exact h3 he

/-- **The index list.** For `n > 0`, a list of `n` numbers, each below the next and the last below
`n`, is `0, …, n - 1`: comparing the list with its tail followed by `n` tests that it is
`0, …, n - 1`. -/
private theorem increasing_eq_range {n : ℕ} (hn : 0 < n) (I : List ℕ) :
    (decide (I.length = n) && (decide (I.length = (I.tail ++ [n]).length) &&
      (I.zip (I.tail ++ [n])).all fun p => decide (p.1 < p.2))) = decide (I = List.range n) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, hl', hall⟩
    have hlt := (forall_mem_zip_iff (Q := fun p => p.1 < p.2) hl').mp hall
    -- consecutive entries increase, and the last is below `n`
    have hstep : ∀ k (hk : k + 1 < n), I[k]'(by omega) < I[k + 1]'(by omega) := by
      intro k hk
      have := hlt k (by omega)
      rwa [List.getElem_append_left (by simp; omega), List.getElem_tail] at this
    have hlast : I[n - 1]'(by omega) < n := by
      have := hlt (n - 1) (by omega)
      rw [List.getElem_append_right (by simp; omega)] at this
      simpa [List.length_tail, hl] using this
    have hge : ∀ k (hk : k < n), k ≤ I[k]'(by omega) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih => intro hk; have := ih (by omega); have := hstep k hk; omega
    have hle : ∀ j (hj : j < n), I[n - 1 - j]'(by omega) + j < n := by
      intro j
      induction j with
      | zero => intro _; simpa using hlast
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstep (n - 1 - (j + 1)) (by omega)
        have h3 : n - 1 - (j + 1) + 1 = n - 1 - j := by omega
        simp only [h3] at h2
        omega
    refine List.ext_getElem (by simpa using hl) fun k h1 h2 => ?_
    have := hge k (by omega)
    have := hle (n - 1 - k) (by omega)
    have h4 : n - 1 - (n - 1 - k) = k := by omega
    simp only [h4] at this
    simp only [List.getElem_range]
    omega
  · rintro rfl
    have hl : (List.range n).length = ((List.range n).tail ++ [n]).length := by
      simp only [List.length_append, List.length_tail, List.length_range, List.length_singleton]
      omega
    refine ⟨by simp, hl, (forall_mem_zip_iff (Q := fun p => p.1 < p.2) hl).mpr fun k hk => ?_⟩
    simp only [List.length_range] at hk
    simp only [List.getElem_range]
    by_cases h : k + 1 < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_range]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp
      omega

/-- Equal lengths and equal entries: equality of lists. -/
private theorem zip_all_eq {α : Type} [DecidableEq α] (a b : List α) :
    (decide (a.length = b.length) && (a.zip b).all fun q => decide (q.1 = q.2)) =
      decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      have := ih b
      simp only [List.length_cons, add_left_inj, List.zip_cons_cons, List.all_cons,
        List.cons.injEq] at this ⊢
      cases h : decide (a.length = b.length) <;> cases h' : decide (x = y) <;>
        simp_all [Bool.and_comm]

/-- The check of a certificate `(C, I)` against an instance `((n, M), L)`: `n > 0`, `(n, M)` is
well formed, `L` and `C` pass the completion checks over the indices `I`, `I` is
`0, …, n - 1`, and `C ≠ L`. -/
private def check (i : PartialLatinSquareAnotherCompletionInstance)
    (w : List (List ℕ) × List ℕ) : Bool :=
  !decide (i.1.1 = 0) && (shapeB i.1.1 i.1.2 && boundB i.1.1 i.1.2) &&
    (shapeB i.1.1 i.2 && boundB i.1.1 i.2 && posB i.2 && agreeB i.1.2 i.2 && rowB w.2 i.2 &&
      colB w.2 i.2) &&
    (shapeB i.1.1 w.1 && boundB i.1.1 w.1 && posB w.1 && agreeB i.1.2 w.1 && rowB w.2 w.1 &&
      colB w.2 w.1) &&
    decide (w.2 = List.range i.1.1) && !decide (w.1 = i.2)

/-- `(n, M)` is well formed exactly when `n > 0` and the shape and bound checks pass. -/
private theorem latinWellFormed_iff_check {n : ℕ} {M : List (List ℕ)} :
    LatinSquareCompletion.WellFormed (n, M) ↔
      (!decide (n = 0) && (shapeB n M && boundB n M)) = true := by
  simp only [LatinSquareCompletion.WellFormed, shapeB,
    boundB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, not_lt]
  constructor
  · rintro ⟨h0, hl, hr, hb⟩; exact ⟨by omega, ⟨hl, hr⟩, hb⟩
  · rintro ⟨h0, ⟨hl, hr⟩, hb⟩; exact ⟨by omega, hl, hr, hb⟩

/-- A passing certificate gives a well-formed instance with another completion. -/
private theorem check_sound {i : PartialLatinSquareAnotherCompletionInstance}
    {w : List (List ℕ) × List ℕ} (h : check i w = true) :
    WellFormed i ∧ PartialLatinSquareAnotherCompletionFeasible i := by
  obtain ⟨⟨n, M⟩, L⟩ := i
  obtain ⟨C, I⟩ := w
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hM⟩, hL⟩, hC⟩, hI⟩, hne⟩ := h
  have hwf : LatinSquareCompletion.WellFormed (n, M) :=
    latinWellFormed_iff_check.mpr (by simp only [Bool.and_eq_true]; exact ⟨hn, hM⟩)
  rw [decide_eq_true_eq] at hI
  subst hI
  refine ⟨(wellFormed_iff _).mpr ⟨hwf, (isCompletion_iff_check hwf).mpr ?_⟩,
    (partialLatinSquareAnotherCompletionFeasible_iff _).mpr
      ⟨C, (isCompletion_iff_check hwf).mpr ?_, ?_⟩⟩
  · simpa only [Bool.and_eq_true] using hL
  · simpa only [Bool.and_eq_true] using hC
  · simpa using hne

/-- A well-formed instance with another completion `C` passes the certificate
`(C, (0, …, n - 1))`. -/
private theorem check_complete {i : PartialLatinSquareAnotherCompletionInstance} {C : List (List ℕ)}
    (hw : WellFormed i) (hC : IsCompletion i.1 C) (hne : C ≠ i.2) :
    check i (C, List.range i.1.1) = true := by
  obtain ⟨⟨n, M⟩, L⟩ := i
  obtain ⟨hwf, hL⟩ := (wellFormed_iff _).mp hw
  have h1 := latinWellFormed_iff_check.mp hwf
  have h2 := (isCompletion_iff_check hwf).mp hL
  have h3 := (isCompletion_iff_check hwf).mp hC
  simp only [Bool.and_eq_true] at h1 h2 h3
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h1.1, h1.2⟩, h2⟩, h3⟩, by simp⟩, by simpa using hne⟩

/-! ### The check on bit strings -/

/-- Past the last frame of a decoded list, the payload at an index is empty. -/
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := length_eq_of_mapM_eq_some bitDecode hm
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

/-- The number at an index of a decoded list of numbers (`0` past its end). -/
private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · have := frameAt_decode h hj
    rw [List.getD_eq_getElem _ _ hj]
    exact Option.some.inj this
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

/-- The row at an index of a decoded list of rows (empty past its end). -/
private theorem decode_frameAt_rows {x : List Bool} {as : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some as) (j : List Bool) :
    bitDecode (α := List ℕ) (frameAt j x) = some (as.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < as.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

/-- `shapeB` on raw frames: the number `n` and the rows of `A`. -/
private def shapeR (n A : List Bool) : Bool :=
  frameCountEq n A && allF (fun n R => frameCountEq n R) n A

/-- `boundB` on raw frames. -/
private def boundR (n A : List Bool) : Bool :=
  allF (fun n R => allF (fun n e => !decide (decodeNat n < decodeNat e)) n R) n A

/-- `posB` on raw frames: no entry payload is empty. -/
private def posR (A : List Bool) : Bool := allF (fun _ R => allF (fun _ e => !e.isEmpty) [] R) [] A

/-- `agreeB` on raw frames. -/
private def agreeR (M A : List Bool) : Bool :=
  all2 (fun _ Mr Ar => all2 (fun _ m a => m.isEmpty || decide (decodeNat m = decodeNat a)) [] Mr Ar)
    [] M A

/-- `rowB` on raw frames. The inner loops carry the row and the first index in front of the
index list. -/
private def rowR (I A : List Bool) : Bool :=
  allF (fun c R => allF (fun c c₁ => allF (fun d c₂ =>
    decide (decodeNat (firstFrame d) = decodeNat c₂) ||
      !decide (decodeNat (frameAt (firstFrame d) (firstFrame (afterFrame d))) =
        decodeNat (frameAt c₂ (firstFrame (afterFrame d)))))
    (delimit c₁ ++ c) (afterFrame c)) (delimit R ++ c) c) I A

/-- `colB` on raw frames. The inner loop carries the first index and the matrix in front of the
index list. -/
private def colR (I A : List Bool) : Bool :=
  allF (fun c r₁ => allF (fun d r₂ =>
    decide (decodeNat (firstFrame d) = decodeNat r₂) ||
      all2 (fun _ a b => !decide (decodeNat a = decodeNat b)) []
        (frameAt (firstFrame d) (firstFrame (afterFrame d)))
        (frameAt r₂ (firstFrame (afterFrame d))))
    (delimit r₁ ++ c) (afterFrame c)) (delimit A ++ I) I

/-- The raw matrices `C` and `L` differ. -/
private def neR (C L : List Bool) : Bool :=
  !all2 (fun _ a b => all2 (fun _ x y => decide (decodeNat x = decodeNat y)) [] a b) [] C L

section Decoded

variable {nR A M I C L : List Bool} {n : ℕ} {Av Mv Cv Lv : List (List ℕ)} {Iv : List ℕ}

/-- On decoded fields, `shapeR` is `shapeB`. -/
private theorem shapeR_eq (hn : decodeNat nR = n) (hA : bitDecode A = some Av) :
    shapeR nR A = shapeB n Av := by
  simp only [shapeR, shapeB, frameCountEq_decode hA, hn]
  congr 1
  exact allF_decode hA fun b a hb => by rw [frameCountEq_decode hb, hn]

/-- On decoded fields, `boundR` is `boundB`. -/
private theorem boundR_eq (hn : decodeNat nR = n) (hA : bitDecode A = some Av) :
    boundR nR A = boundB n Av :=
  allF_decode hA fun b a hb => allF_decode hb fun e en he => by
    rw [← Option.some.inj he, hn]

/-- On a decoded matrix, `posR` is `posB`. -/
private theorem posR_eq (hA : bitDecode A = some Av) : posR A = posB Av :=
  allF_decode hA fun b a hb => allF_decode hb fun e en he => by
    rw [← Option.some.inj he]
    cases e <;> simp [decodeNat_eq_zero_iff]

/-- On decoded matrices, `agreeR` is `agreeB`. -/
private theorem agreeR_eq (hM : bitDecode M = some Mv) (hA : bitDecode A = some Av) :
    agreeR M A = agreeB Mv Av := by
  unfold agreeR agreeB
  exact all2_decode (Q := fun (Mr Ar : List ℕ) => decide (Mr.length = Ar.length) &&
      (Mr.zip Ar).all fun q => decide (q.1 = 0) || decide (q.1 = q.2)) hM hA fun x y a b hx hy =>
    all2_decode (Q := fun (m e : ℕ) => decide (m = 0) || decide (m = e)) hx hy
      fun m e mv ev hm he => by
        rw [← Option.some.inj hm, ← Option.some.inj he]
        cases m <;> simp [decodeNat_eq_zero_iff]

/-- On decoded fields, `rowR` is `rowB`. -/
private theorem rowR_eq (hI : bitDecode I = some Iv) (hA : bitDecode A = some Av) :
    rowR I A = rowB Iv Av :=
  allF_decode hA fun R Rv hR =>
    allF_decode hI fun c₁ v₁ h₁ => by
      simp only [afterFrame_delimit]
      exact allF_decode hI fun c₂ v₂ h₂ => by
        simp only [firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hR]
        rw [← Option.some.inj h₁, ← Option.some.inj h₂]

/-- On decoded fields, `colR` is `colB`. -/
private theorem colR_eq (hI : bitDecode I = some Iv) (hA : bitDecode A = some Av) :
    colR I A = colB Iv Av :=
  allF_decode hI fun r₁ v₁ h₁ => by
    simp only [afterFrame_delimit]
    exact allF_decode hI fun r₂ v₂ h₂ => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [all2_decode (Q := fun a b => !decide (a = b)) (decode_frameAt_rows hA r₁)
        (decode_frameAt_rows hA r₂) fun x y a b hx hy => by
          rw [← Option.some.inj hx, ← Option.some.inj hy]]
      rw [← Option.some.inj h₁, ← Option.some.inj h₂]

/-- On decoded fields with `n > 0`, the raw index test, which compares the index list with its
tail followed by `n`, tests that the list is `0, …, n - 1`. -/
private theorem idx_eq (hn : decodeNat nR = n) (h0 : 0 < n) (hI : bitDecode I = some Iv) :
    (frameCountEq nR I &&
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] I (afterFrame I ++ delimit nR)) =
      decide (Iv = List.range n) := by
  rw [frameCountEq_decode hI, hn, all2_decode (Q := fun (a b : ℕ) => decide (a < b)) hI
    (decode_tail_append hI nR) fun x y a b hx hy => by
      rw [← Option.some.inj hx, ← Option.some.inj hy], hn, increasing_eq_range h0]

/-- On decoded matrices, `neR` tests that they differ. -/
private theorem neR_eq (hC : bitDecode C = some Cv) (hL : bitDecode L = some Lv) :
    neR C L = !decide (Cv = Lv) := by
  unfold neR
  rw [all2_decode (Q := fun (a b : List ℕ) => decide (a = b)) hC hL fun x y a b hx hy => by
    rw [all2_decode (Q := fun (a b : ℕ) => decide (a = b)) hx hy fun u v c d hu hv => by
      rw [← Option.some.inj hu, ← Option.some.inj hv], zip_all_eq], zip_all_eq]

end Decoded

/-- The raw check, on the raw fields `n`, `M`, `L` of the instance and `C`, `I` of the
certificate. -/
private def checkFields (nR MR LR CR IR : List Bool) : Bool :=
  !nR.isEmpty && (shapeR nR MR && boundR nR MR) &&
    (shapeR nR LR && boundR nR LR && posR LR && agreeR MR LR && rowR IR LR && colR IR LR) &&
    (shapeR nR CR && boundR nR CR && posR CR && agreeR MR CR && rowR IR CR && colR IR CR) &&
    (frameCountEq nR IR &&
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] IR (afterFrame IR ++ delimit nR)) &&
    neR CR LR

/-- On decoded fields, the raw check is the check. -/
private theorem checkFields_eq {nR MR LR CR IR : List Bool} {n : ℕ} {Mv Lv Cv : List (List ℕ)}
    {Iv : List ℕ} (hn : decodeNat nR = n) (hM : bitDecode MR = some Mv)
    (hL : bitDecode LR = some Lv) (hC : bitDecode CR = some Cv) (hI : bitDecode IR = some Iv) :
    checkFields nR MR LR CR IR = check ((n, Mv), Lv) (Cv, Iv) := by
  have h0 : nR.isEmpty = decide (n = 0) := by
    rw [← hn]
    cases nR <;> simp [decodeNat_eq_zero_iff]
  by_cases hn0 : n = 0
  · simp [checkFields, check, h0, hn0]
  simp only [checkFields, check, h0, shapeR_eq hn hM, boundR_eq hn hM, shapeR_eq hn hL,
    boundR_eq hn hL, posR_eq hL, agreeR_eq hM hL, rowR_eq hI hL, colR_eq hI hL,
    shapeR_eq hn hC, boundR_eq hn hC, posR_eq hC, agreeR_eq hM hC, rowR_eq hI hC,
    colR_eq hI hC, idx_eq hn (Nat.pos_of_ne_zero hn0) hI, neR_eq hC hL]

/-- The verifier: the instance and the certificate decode, and the raw check passes on their
fields. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartialLatinSquareAnotherCompletionInstance) q.1).isSome &&
    (bitDecode (α := List (List ℕ) × List ℕ) q.2).isSome &&
      checkFields (firstFrame (firstFrame q.1)) (afterFrame (firstFrame q.1)) (afterFrame q.1)
        (firstFrame q.2) (afterFrame q.2)

/-- The verifier runs the check on the decoded instance and certificate, and rejects otherwise. -/
private theorem verify_eq (x w : List Bool) : verify (x, w) =
    match bitDecode (α := PartialLatinSquareAnotherCompletionInstance) x,
      bitDecode (α := List (List ℕ) × List ℕ) w with
    | some i, some c => check i c
    | _, _ => false := by
  cases hx : bitDecode (α := PartialLatinSquareAnotherCompletionInstance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := List (List ℕ) × List ℕ) w with
    | none => simp [verify, hw]
    | some c =>
      obtain ⟨⟨n, Mv⟩, Lv⟩ := i
      obtain ⟨Cv, Iv⟩ := c
      obtain ⟨hnM, hL⟩ := decode_pair_fields hx
      obtain ⟨hn, hM⟩ := decode_pair_fields hnM
      obtain ⟨hC, hI⟩ := decode_pair_fields hw
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
      exact checkFields_eq (Option.some.inj hn) hM hL hC hI

/-! ### The verifier is polynomial-time -/

/-- The raw check is polynomial-time in its fields. -/
private theorem polyCheckFields {n M L C I : List Bool → List Bool} (hn : IsPolyTime n)
    (hM : IsPolyTime M) (hL : IsPolyTime L) (hC : IsPolyTime C) (hI : IsPolyTime I) :
    IsPolyTime fun s => checkFields (n s) (M s) (L s) (C s) (I s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyConst []
  have shape : ∀ {A : List Bool → List Bool}, IsPolyTime A →
      IsPolyTime fun s => shapeR (n s) (A s) := fun hA' =>
    combine Bool.and (polyFrameCountEq hn hA')
      (polyAllF (P := fun n R => frameCountEq n R) (polyFrameCountEq hF hA) hn hA')
  have bound : ∀ {A : List Bool → List Bool}, IsPolyTime A →
      IsPolyTime fun s => boundR (n s) (A s) := fun hA' =>
    polyAllF (P := fun n R => allF (fun n e => !decide (decodeNat n < decodeNat e)) n R)
      (polyAllF (P := fun n e => !decide (decodeNat n < decodeNat e))
        (polyNotB (polyNatLt hF hA)) hF hA) hn hA'
  have pos : ∀ {A : List Bool → List Bool}, IsPolyTime A → IsPolyTime fun s => posR (A s) :=
    fun hA' => polyAllF (P := fun _ R => allF (fun _ e => !e.isEmpty) [] R)
      (polyAllF (P := fun _ e => !e.isEmpty) (polyNotB (hA.comp polyIsEmpty)) hE hA) hE hA'
  have agree : ∀ {A : List Bool → List Bool}, IsPolyTime A →
      IsPolyTime fun s => agreeR (M s) (A s) := fun hA' =>
    polyAll2 (P := fun _ Mr Ar => all2 (fun _ m a => m.isEmpty ||
        decide (decodeNat m = decodeNat a)) [] Mr Ar)
      (polyAll2 (P := fun _ m a => m.isEmpty || decide (decodeNat m = decodeNat a))
        (combine Bool.or ((hA.comp hF).comp polyIsEmpty) (polyNatEq (hA.comp hF) (hA.comp hA)))
        hE (hA.comp hF) (hA.comp hA)) hE hM hA'
  have row : ∀ {A : List Bool → List Bool}, IsPolyTime A →
      IsPolyTime fun s => rowR (I s) (A s) := fun hA' => by
    have h₃ : IsPolyTime fun d =>
        (decide (decodeNat (firstFrame (firstFrame d)) = decodeNat (afterFrame d)) ||
          !decide (decodeNat (frameAt (firstFrame (firstFrame d))
            (firstFrame (afterFrame (firstFrame d)))) =
            decodeNat (frameAt (afterFrame d) (firstFrame (afterFrame (firstFrame d)))))) :=
      combine Bool.or (polyNatEq (hF.comp hF) hA)
        (polyNotB (polyNatEq (polyFrameAt (hF.comp hF) ((hF.comp hA).comp hF))
          (polyFrameAt hA ((hF.comp hA).comp hF))))
    have h₂ := polyAllF (P := fun d c₂ =>
      decide (decodeNat (firstFrame d) = decodeNat c₂) ||
        !decide (decodeNat (frameAt (firstFrame d) (firstFrame (afterFrame d))) =
          decodeNat (frameAt c₂ (firstFrame (afterFrame d))))) h₃ (polyPack hA hF) (hF.comp hA)
    have h₁ := polyAllF (P := fun c c₁ => allF (fun d c₂ =>
      decide (decodeNat (firstFrame d) = decodeNat c₂) ||
        !decide (decodeNat (frameAt (firstFrame d) (firstFrame (afterFrame d))) =
          decodeNat (frameAt c₂ (firstFrame (afterFrame d)))))
      (delimit c₁ ++ c) (afterFrame c)) h₂ (polyPack hA hF) hF
    exact polyAllF h₁ hI hA'
  have col : ∀ {A : List Bool → List Bool}, IsPolyTime A →
      IsPolyTime fun s => colR (I s) (A s) := fun hA' => by
    have h₂ : IsPolyTime fun d =>
        (decide (decodeNat (firstFrame (firstFrame d)) = decodeNat (afterFrame d)) ||
          all2 (fun _ a b => !decide (decodeNat a = decodeNat b)) []
            (frameAt (firstFrame (firstFrame d)) (firstFrame (afterFrame (firstFrame d))))
            (frameAt (afterFrame d) (firstFrame (afterFrame (firstFrame d))))) :=
      combine Bool.or (polyNatEq (hF.comp hF) hA)
        (polyAll2 (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))) hE
          (polyFrameAt (hF.comp hF) ((hF.comp hA).comp hF))
          (polyFrameAt hA ((hF.comp hA).comp hF)))
    have h₁ := polyAllF (P := fun d r₂ =>
      decide (decodeNat (firstFrame d) = decodeNat r₂) ||
        all2 (fun _ a b => !decide (decodeNat a = decodeNat b)) []
          (frameAt (firstFrame d) (firstFrame (afterFrame d)))
          (frameAt r₂ (firstFrame (afterFrame d)))) h₂ (polyPack hA hF) (hF.comp hA)
    exact polyAllF h₁ (polyPack hA' hI) hI
  have idx : IsPolyTime fun s => frameCountEq (n s) (I s) &&
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (I s)
        (afterFrame (I s) ++ delimit (n s)) :=
    combine Bool.and (polyFrameCountEq hn hI)
      (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
        (polyNatLt (hA.comp hF) (hA.comp hA)) hE hI
        (polyAppend (hI.comp hA) (hn.comp polyDelimit)))
  have ne : IsPolyTime fun s => neR (C s) (L s) :=
    polyNotB (polyAll2 (P := fun _ a b => all2 (fun _ x y => decide (decodeNat x = decodeNat y))
        [] a b)
      (polyAll2 (P := fun _ x y => decide (decodeNat x = decodeNat y))
        (polyNatEq (hA.comp hF) (hA.comp hA)) hE (hA.comp hF) (hA.comp hA)) hE hC hL)
  unfold checkFields
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (hn.comp polyIsEmpty)) (combine Bool.and (shape hM) (bound hM)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (shape hL) (bound hL)) (pos hL)) (agree hL)) (row hL)) (col hL)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (shape hC) (bound hC)) (pos hC)) (agree hC)) (row hC)) (col hC)))
    idx) ne

/-- The verifier is polynomial-time. -/
private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx : IsPolyTime fun s => unframeBits (firstFrame s) := hF.comp (polyBlocks _ _ _)
  have hw : IsPolyTime fun s => unframeBits (afterFrame s) := hA.comp (polyBlocks _ _ _)
  have hrows : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat hrows) hrows _ hx)
    (polyDecodable_prod hrows (polyDecodable_list polyDecodable_nat) _ hw))
    (polyCheckFields ((hx.comp hF).comp hF) ((hx.comp hF).comp hA) (hx.comp hA) (hw.comp hF)
      (hw.comp hA))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate
of a completion has at most `8 (|x| + 1)³` bits. -/
private theorem length_cert_le {x : List Bool} {i : PartialLatinSquareAnotherCompletionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {C : List (List ℕ)}
    (hC : IsCompletion i.1 C) :
    (bitEncode ((C, List.range i.1.1) : List (List ℕ) × List ℕ)).length ≤
      8 * (x.length + 1) ^ 3 := by
  obtain ⟨⟨n, M⟩, L⟩ := i
  have hLn : L.length = n := ((isCompletion_iff _ _).mp ((wellFormed_iff _).mp hw).2).1.2.1
  have hn : n ≤ x.length := hLn ▸ decoded_snd_list_length_le hx
  obtain ⟨⟨-, hCl, hCr, hCb⟩, -⟩ := (isCompletion_iff _ _).mp hC
  dsimp only at hCl hCr hCb ⊢
  have hrow : ∀ R ∈ C, (bitEncode R).length ≤ n * (2 * n + 1) := fun R hR => by
    have := list_nat_encode_length_le R n fun a ha =>
      Nat.size_le.mpr ((hCb R hR a ha).trans_lt Nat.lt_two_pow_self)
    rwa [hCr R hR] at this
  have hI := bounded_nat_list_encode_length_le (List.range n) n (by simp) (by simp)
  have hC' := length_encode_list_le (n * (2 * n + 1)) C hrow
  rw [hCl] at hC'
  have hmono : (n + 1) ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  change (delimit (bitEncode C) ++ bitEncode (List.range n)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partialLatinSquareAnotherCompletion_mem_NP :
    partialLatinSquareAnotherCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  rw [partialLatinSquareAnotherCompletionDec_eq_true_iff]
  constructor
  · rintro ⟨i, hx, hw, hf⟩
    obtain ⟨C, hC, hne⟩ := (partialLatinSquareAnotherCompletionFeasible_iff _).mp hf
    refine ⟨bitEncode ((C, List.range i.1.1) : List (List ℕ) × List ℕ), ?_, ?_⟩
    · simpa using length_cert_le hx hw hC
    · rw [verify_eq, hx, bitDecode_bitEncode]
      exact check_complete hw hC hne
  · rintro ⟨w, -, hv⟩
    rw [verify_eq] at hv
    cases hx : bitDecode (α := PartialLatinSquareAnotherCompletionInstance) x with
    | none => simp [hx] at hv
    | some i =>
      cases hw : bitDecode (α := List (List ℕ) × List ℕ) w with
      | none => simp [hx, hw] at hv
      | some c =>
        rw [hx, hw] at hv
        exact ⟨i, rfl, check_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
