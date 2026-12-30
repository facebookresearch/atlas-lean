/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.AlignedCuts
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Refining a cut equation

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

Words are substituted for the unknowns of a cut equation, and a solution of the new cut equation in
the coordinate group gives one of the old (`coordCut_of_substCuts`). The substitution `refine3`
replaces each unknown that counts as long by three new ones, for a prefix, a middle part and a
suffix of its value or of the inverse of its value.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup (norm norm_mk_le)

variable {r : ℕ}

/-! ### Values and spellings -/

theorem spelling_append (z : Env r) (v w : Equation r) :
    spelling z (v ++ w) = spelling z v ++ spelling z w := by
  simp [spelling, List.flatMap_append]

theorem spelling_single (z : Env r) (l : (Fin r ⊕ ℕ) × Bool) :
    spelling z [l] = (value z [l]).toWord := by
  simp [spelling]

-- The value of a constant letter.
private theorem value_const (z : Env r) (t : Fin r × Bool) :
    value z [(Sum.inl t.1, t.2)] = FreeGroup.mk [t] := by
  obtain ⟨a, _ | _⟩ := t <;> simp [value, FreeGroup.lift_mk, FreeGroup.inv_mk, FreeGroup.invRev,
    FreeGroup.of]

-- The value of an unknown with its sign.
theorem value_var (z : Env r) (k : ℕ) (b : Bool) :
    value z [(Sum.inr k, b)] = bif b then z k else (z k)⁻¹ := by
  cases b <;> simp [value, FreeGroup.lift_mk]

/-! ### Substitution -/

-- The word `w` with the words `rw k` for the unknowns `k`.
def substVars (rw : ℕ → Equation r) (w : Equation r) : Equation r :=
  w.flatMap fun t => Sum.elim (fun c => [(Sum.inl c, t.2)])
    (fun k => bif t.2 then rw k else FreeGroup.invRev (rw k)) t.1

-- The cut equation with these words for the unknowns in its intervals. The outputs do not change.
def substCuts (rw : ℕ → Equation r) (C : Cuts r) : Cuts r :=
  ⟨C.intervals.map fun e => (e.1, e.2.1, substVars rw e.2.2), C.outputs⟩

private theorem spelling_invRev (z : Env r) (w : Equation r) :
    spelling z (FreeGroup.invRev w) = FreeGroup.invRev (spelling z w) := by
  induction w with
  | nil => simp [spelling, FreeGroup.invRev]
  | cons t w ih =>
    have e1 : FreeGroup.invRev (t :: w) = FreeGroup.invRev w ++ [(t.1, !t.2)] := by
      simp [FreeGroup.invRev]
    have e2 : spelling z (t :: w) = (value z [t]).toWord ++ spelling z w := by simp [spelling]
    rw [e1, spelling_append, ih, e2, FreeGroup.invRev_append]
    congr 1
    have hv : value z [(t.1, !t.2)] = (value z [t])⁻¹ := by
      obtain ⟨a | k, _ | _⟩ := t <;> simp [value, FreeGroup.lift_mk]
    simp [spelling, hv, FreeGroup.toWord_inv]

-- If the old cut equation holds without cancellation, and the words `rw k` spell the values of its
-- unknowns, then the new cut equation holds without cancellation for the same parameters.
theorem literalCut_substCuts {C : Cuts r} {u z z' : Env r} (rw : ℕ → Equation r)
    (hz : LiteralCut C u z) (hrw : ∀ k, spelling z' (rw k) = (z k).toWord) :
    LiteralCut (substCuts rw C) u z' := by
  have hw : ∀ w : Equation r, spelling z' (substVars rw w) = spelling z w := by
    intro w
    induction w with
    | nil => rfl
    | cons t w ih =>
      have e1 : substVars rw (t :: w) = Sum.elim (fun c => [(Sum.inl c, t.2)])
          (fun k => bif t.2 then rw k else FreeGroup.invRev (rw k)) t.1 ++ substVars rw w := by
        simp [substVars]
      have e2 : spelling z (t :: w) = (value z [t]).toWord ++ spelling z w := by simp [spelling]
      rw [e1, spelling_append, ih, e2]
      congr 1
      obtain ⟨c | k, _ | _⟩ := t
      · simp [spelling, value, FreeGroup.lift_mk]
      · simp [spelling, value, FreeGroup.lift_mk]
      · simp only [Sum.elim_inr, Bool.cond_false, spelling_invRev, hrw]
        simp [value, FreeGroup.lift_mk, FreeGroup.toWord_inv]
      · simp only [Sum.elim_inr, Bool.cond_true, hrw]
        simp [value, FreeGroup.lift_mk]
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
  rw [hz e₀ he₀]
  exact (hw e₀.2.2).symm

-- A solution of the new cut equation in the coordinate group gives one of the old.
theorem coordCut_of_substCuts {d : FreeGroup (Fin r)} {C : Cuts r} (rw : ℕ → Equation r)
    {Z : ℕ → FreeGroup (Fin r ⊕ Fin 2)} (h : CoordCut d (substCuts rw C) Z) :
    CoordCut d C fun k => valG Z (rw k) := by
  have hw : ∀ w : Equation r, valG Z (substVars rw w) = valG (fun k => valG Z (rw k)) w := by
    intro w
    induction w with
    | nil => simp [substVars, valG]
    | cons t w ih =>
      have e1 : substVars rw (t :: w) = Sum.elim (fun c => [(Sum.inl c, t.2)])
          (fun k => bif t.2 then rw k else FreeGroup.invRev (rw k)) t.1 ++ substVars rw w := by
        simp [substVars]
      have split : ∀ (Y : ℕ → FreeGroup (Fin r ⊕ Fin 2)) (v v' : Equation r),
          valG Y (v ++ v') = valG Y v * valG Y v' := fun Y v v' => by
        simp only [valG, ← _root_.map_mul, FreeGroup.mul_mk]
      rw [e1, split, ih, show t :: w = [t] ++ w from rfl, split _ [t]]
      congr 1
      obtain ⟨c | k, _ | _⟩ := t
      · simp [valG, FreeGroup.lift_mk]
      · simp [valG, FreeGroup.lift_mk]
      · simp [valG, FreeGroup.lift_mk, ← FreeGroup.inv_mk]
      · simp [valG, FreeGroup.lift_mk]
  intro e he
  have := h _ (List.mem_map.2 ⟨e, he, rfl⟩)
  rw [show labelG (e.1, e.2.1, substVars rw e.2.2) = labelG e from rfl, hw] at this
  exact this

/-! ### Three parts of a long unknown -/

-- The three parts of the unknown `k`, in order, or their inverses in the opposite order.
def grp (k : ℕ) (b : Bool) : Equation r :=
  bif b then [(Sum.inr (3 * k), true), (Sum.inr (3 * k + 1), true), (Sum.inr (3 * k + 2), true)]
  else [(Sum.inr (3 * k + 2), false), (Sum.inr (3 * k + 1), false), (Sum.inr (3 * k), false)]

-- A long unknown `k` becomes its three parts, in the orientation `σ k`. Another unknown `k` becomes
-- `3 k`.
def refine3 (isLong σ : ℕ → Bool) (k : ℕ) : Equation r :=
  if isLong k then grp k (σ k) else [(Sum.inr (3 * k), true)]

-- The values of the new unknowns: the word `W k` is cut at `q₁ k` and `q₂ k` if `k` is long.
def pieces (isLong : ℕ → Bool) (z : Env r) (W : ℕ → List (Fin r × Bool))
    (q₁ q₂ : ℕ → ℕ) (k' : ℕ) : FreeGroup (Fin r) :=
  if isLong (k' / 3) then
    FreeGroup.mk (if k' % 3 = 0 then (W (k' / 3)).take (q₁ (k' / 3))
      else if k' % 3 = 1 then ((W (k' / 3)).drop (q₁ (k' / 3))).take (q₂ (k' / 3) - q₁ (k' / 3))
      else (W (k' / 3)).drop (q₂ (k' / 3)))
  else if k' % 3 = 0 then z (k' / 3) else 1

private theorem invRev_grp (k : ℕ) (b : Bool) :
    FreeGroup.invRev (grp (r := r) k b) = grp k (!b) := by
  cases b <;> simp [grp, FreeGroup.invRev]

private theorem expand_refine3 (isLong σ : ℕ → Bool) (k : ℕ) (b : Bool) :
    (bif b then refine3 (r := r) isLong σ k else FreeGroup.invRev (refine3 isLong σ k)) =
      if isLong k then grp k (b == σ k) else [(Sum.inr (3 * k), b)] := by
  unfold refine3
  by_cases hk : isLong k = true
  · rw [ite_eq_left hk, ite_eq_left hk]
    cases b
    · simp [invRev_grp]
    · simp
  · rw [ite_eq_right hk, ite_eq_right hk]
    cases b <;> simp [FreeGroup.invRev]

private theorem reduced_piece {W w : List (Fin r × Bool)} (hW : FreeGroup.IsReduced W)
    (h : w <:+: W) : (FreeGroup.mk w).toWord = w := by
  rw [FreeGroup.toWord_mk]
  exact (hW.infix h).reduce_eq

-- The reduced words of the three parts.
theorem pieces_toWord (isLong : ℕ → Bool) (z : Env r)
    (W : ℕ → List (Fin r × Bool)) (q₁ q₂ : ℕ → ℕ) {k : ℕ} (hk : isLong k = true)
    (hW : FreeGroup.IsReduced (W k)) :
    (pieces isLong z W q₁ q₂ (3 * k)).toWord = (W k).take (q₁ k) ∧
      (pieces isLong z W q₁ q₂ (3 * k + 1)).toWord = ((W k).drop (q₁ k)).take (q₂ k - q₁ k) ∧
      (pieces isLong z W q₁ q₂ (3 * k + 2)).toWord = (W k).drop (q₂ k) := by
  have d0 : 3 * k / 3 = k := by omega
  have d1 : (3 * k + 1) / 3 = k := by omega
  have d2 : (3 * k + 2) / 3 = k := by omega
  have m0 : 3 * k % 3 = 0 := by omega
  have m1 : (3 * k + 1) % 3 = 1 := by omega
  have m2 : (3 * k + 2) % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [pieces, d0, m0, hk, ite_true]
    exact reduced_piece hW (List.take_prefix _ _).isInfix
  · simp only [pieces, d1, m1, hk, ite_true, one_ne_zero, ite_false]
    exact reduced_piece hW ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
  · simp only [pieces, d2, m2, hk, ite_true, two_ne_zero, ite_false,
      show (2 : ℕ) ≠ 1 by decide]
    exact reduced_piece hW (List.drop_suffix _ _).isInfix

-- The three parts spell the word `W k`, or its inverse.
theorem spelling_grp (isLong : ℕ → Bool) (z : Env r) (W : ℕ → List (Fin r × Bool))
    (q₁ q₂ : ℕ → ℕ) {k : ℕ} (hk : isLong k = true) (hW : FreeGroup.IsReduced (W k))
    (h : q₁ k ≤ q₂ k) (b : Bool) :
    spelling (pieces isLong z W q₁ q₂) (grp k b) = bif b then W k else FreeGroup.invRev (W k) := by
  obtain ⟨p0, p1, p2⟩ := pieces_toWord isLong z W q₁ q₂ hk hW
  have hsplit : (W k).take (q₁ k) ++ ((W k).drop (q₁ k)).take (q₂ k - q₁ k) ++
      (W k).drop (q₂ k) = W k := by
    rw [← List.take_add, Nat.add_sub_cancel' h, List.take_append_drop]
  cases b
  · simp only [grp, Bool.cond_false, spelling, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      value_var, FreeGroup.toWord_inv, p0, p1, p2]
    conv_rhs => rw [← hsplit]
    rw [FreeGroup.invRev_append, FreeGroup.invRev_append]
  · simp only [grp, Bool.cond_true, spelling, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      value_var, p0, p1, p2]
    rw [← List.append_assoc, hsplit]

-- The new unknowns spell the values of the old ones.
theorem spelling_refine3 (isLong σ : ℕ → Bool) (z : Env r) (q₁ q₂ : ℕ → ℕ)
    (hq : ∀ k, isLong k = true → q₁ k ≤ q₂ k) (k : ℕ) :
    spelling (pieces isLong z (fun k => bif σ k then (z k).toWord
        else FreeGroup.invRev (z k).toWord) q₁ q₂) (refine3 isLong σ k) = (z k).toWord := by
  by_cases hk : isLong k = true
  · unfold refine3
    rw [ite_eq_left hk]
    have hW : FreeGroup.IsReduced
        (bif σ k then (z k).toWord else FreeGroup.invRev (z k).toWord) := by
      cases σ k
      · rw [Bool.cond_false, ← FreeGroup.toWord_inv]
        exact FreeGroup.isReduced_toWord
      · exact FreeGroup.isReduced_toWord
    rw [spelling_grp isLong z _ q₁ q₂ hk hW (hq k hk)]
    cases σ k <;> simp [FreeGroup.invRev_invRev]
  · unfold refine3
    rw [ite_eq_right hk]
    have d0 : 3 * k / 3 = k := by omega
    have m0 : 3 * k % 3 = 0 := by omega
    simp [spelling, value_var, pieces, d0, m0, hk]

-- Every middle part in the new word lies between the other two parts of its unknown.
theorem group_of_middle (isLong σ : ℕ → Bool) :
    ∀ (w : Equation r) (m k : ℕ) (b : Bool),
      (substVars (refine3 isLong σ) w)[m]? = some (Sum.inr (3 * k + 1), b) →
      isLong k = true ∧ ∃ A B : Equation r,
        substVars (refine3 isLong σ) w = A ++ grp k b ++ B ∧ m = A.length + 1
  | [], m, k, b, h => by simp [substVars] at h
  | t :: w, m, k, b, h => by
    have hsplit : substVars (refine3 isLong σ) (t :: w) =
        Sum.elim (fun c => [(Sum.inl c, t.2)]) (fun k => bif t.2 then refine3 isLong σ k
          else FreeGroup.invRev (refine3 isLong σ k)) t.1 ++ substVars (refine3 isLong σ) w := by
      simp [substVars]
    rw [hsplit] at h ⊢
    by_cases hm : m < (Sum.elim (fun c => [(Sum.inl c, t.2)]) (fun k => bif t.2 then
        refine3 (r := r) isLong σ k else FreeGroup.invRev (refine3 isLong σ k)) t.1).length
    · rw [List.getElem?_append_left hm] at h
      obtain ⟨c | k₀, b₀⟩ := t
      · simp only [Sum.elim_inl, List.length_singleton, Nat.lt_one_iff] at hm h
        subst hm
        simp at h
      · simp only [Sum.elim_inr, expand_refine3] at hm h ⊢
        by_cases hl : isLong k₀ = true
        · rw [ite_eq_left hl] at hm h ⊢
          have hlen : (grp (r := r) k₀ (b₀ == σ k₀)).length = 3 := by
            cases (b₀ == σ k₀) <;> rfl
          rw [hlen] at hm
          rcases m with _ | _ | _ | m
          · cases hb : (b₀ == σ k₀) <;> simp [grp, hb] at h <;> omega
          · have hk : k₀ = k ∧ (b₀ == σ k₀) = b := by
              revert h
              cases (b₀ == σ k₀) <;> cases b <;> simp [grp]
            obtain ⟨rfl, hb⟩ := hk
            exact ⟨hl, [], substVars (refine3 isLong σ) w, by rw [hb]; simp, by simp⟩
          · cases hb : (b₀ == σ k₀) <;> simp [grp, hb] at h <;> omega
          · omega
        · rw [ite_eq_right hl] at hm h
          simp only [List.length_singleton, Nat.lt_one_iff] at hm
          subst hm
          simp at h
          omega
    · push Not at hm
      rw [List.getElem?_append_right hm] at h
      obtain ⟨hl, A, B, hAB, hm'⟩ := group_of_middle isLong σ w _ k b h
      refine ⟨hl, Sum.elim (fun c => [(Sum.inl c, t.2)]) (fun k => bif t.2 then
        refine3 isLong σ k else FreeGroup.invRev (refine3 isLong σ k)) t.1 ++ A, B, ?_, ?_⟩
      · rw [hAB]
        simp
      · simp only [List.length_append]
        omega

private theorem length_substVars_refine3 (isLong σ : ℕ → Bool) :
    ∀ w : Equation r, (substVars (refine3 isLong σ) w).length ≤ 3 * w.length
  | [] => by simp [substVars]
  | t :: w => by
    have ih := length_substVars_refine3 isLong σ w
    have hsplit : substVars (refine3 isLong σ) (t :: w) =
        Sum.elim (fun c => [(Sum.inl c, t.2)]) (fun k => bif t.2 then refine3 isLong σ k
          else FreeGroup.invRev (refine3 isLong σ k)) t.1 ++ substVars (refine3 isLong σ) w := by
      simp [substVars]
    rw [hsplit, List.length_append, List.length_cons]
    have : (Sum.elim (fun c => [(Sum.inl c, t.2)]) (fun k => bif t.2 then
        refine3 (r := r) isLong σ k else FreeGroup.invRev (refine3 isLong σ k)) t.1).length ≤
        3 := by
      obtain ⟨c | k, b⟩ := t
      · simp
      · simp only [Sum.elim_inr, expand_refine3]
        split_ifs
        · cases (b == σ k) <;> simp [grp]
        · simp
    omega

-- A new unknown comes from an old one in the word, and it is its first part if the old one is not
-- long.
private theorem mem_substVars_refine3 (isLong σ : ℕ → Bool) {w : Equation r} {k' : ℕ} {b : Bool}
    (h : (Sum.inr k', b) ∈ substVars (refine3 isLong σ) w) :
    ∃ b₀, (Sum.inr (k' / 3), b₀) ∈ w ∧ (isLong (k' / 3) = false → k' % 3 = 0) := by
  simp only [substVars, List.mem_flatMap] at h
  obtain ⟨⟨c | k₀, b₀⟩, ht, hmem⟩ := h
  · simp at hmem
  · simp only [Sum.elim_inr, expand_refine3] at hmem
    have hk0 : k' / 3 = k₀ ∧ (isLong k₀ = false → k' % 3 = 0) := by
      split_ifs at hmem with hk
      · generalize (b₀ == σ k₀) = bb at hmem
        have hk' : k' / 3 = k₀ := by
          cases bb <;> simp only [grp, Bool.cond_true, Bool.cond_false, List.mem_cons,
            Prod.mk.injEq, Sum.inr.injEq, List.not_mem_nil, or_false] at hmem <;>
            rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        exact ⟨hk', fun h => absurd hk (by simp [h])⟩
      · simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq] at hmem
        exact ⟨by omega, fun _ => by omega⟩
    obtain ⟨h1, h2⟩ := hk0
    exact ⟨b₀, h1 ▸ ht, h1 ▸ h2⟩

/-! ### Sizes -/

-- For `S ≥ 1`, letters other than middle parts have values of length at most `S`, if the long
-- unknowns are cut at most `S` letters from their ends and the other unknowns have length at most
-- `S`.
theorem norm_short_atom {C : Cuts r} {z : Env r} (isLong σ : ℕ → Bool)
    (W : ℕ → List (Fin r × Bool)) (q₁ q₂ : ℕ → ℕ) {S : ℕ} (hS : 1 ≤ S)
    (hWred : ∀ k, FreeGroup.IsReduced (W k))
    (hq : ∀ k, isLong k = true → q₁ k ≤ S ∧ q₁ k ≤ q₂ k ∧ q₂ k ≤ (W k).length ∧
      (W k).length ≤ q₂ k + S)
    (hshort : ∀ e ∈ C.intervals, ∀ k b, (Sum.inr k, b) ∈ e.2.2 → isLong k = false →
      norm (z k) ≤ S)
    {e : Interval r} (he : e ∈ (substCuts (refine3 isLong σ) C).intervals)
    {t : (Fin r ⊕ ℕ) × Bool} (ht : t ∈ e.2.2)
    (hshortT : isLongAtom (fun k' => decide (k' % 3 = 1) && isLong (k' / 3)) t = false) :
    norm (value (pieces isLong z W q₁ q₂) [t]) ≤ S := by
  obtain ⟨c | k, b⟩ := t
  · rw [value_const _ (c, b)]
    exact norm_mk_le.trans hS
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨b₀, hb₀, hmod⟩ := mem_substVars_refine3 isLong σ (w := e₀.2.2) ht
  have hn : norm (pieces isLong z W q₁ q₂ k) ≤ S := by
    cases hk : isLong (k / 3) with
    | false =>
      simp only [pieces, hk, Bool.false_eq_true, ↓reduceIte, hmod hk]
      exact hshort e₀ he₀ _ _ hb₀ hk
    | true =>
      have hne : k % 3 ≠ 1 := by simpa [isLongAtom, hk] using hshortT
      obtain ⟨hl, -, -, hr⟩ := hq _ hk
      obtain ⟨h₀, -, h₂⟩ := pieces_toWord isLong z W q₁ q₂ hk (hWred _)
      rcases (by omega : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 2) with h | h
      · rw [norm, h, h₀, List.length_take]
        exact (min_le_left _ _).trans hl
      · rw [norm, h, h₂, List.length_drop]
        omega
  cases b <;> simpa [value_var] using hn

-- The number of intervals, plus the number of their letters.
def cutSize (C : Cuts r) : ℕ :=
  C.intervals.length + (C.intervals.map fun e => e.2.2.length).sum

-- A bound for the number of vertices that the new cut equation needs.
theorem refined_size (isLong σ : ℕ → Bool) (C : Cuts r) {K S N : ℕ}
    (hK : (cutSize C + 4) * (N + 4) ≤ K) :
    1 + ((substCuts (refine3 isLong σ) C).intervals.map
      fun e => (e.2.2.length + 1) * (S + 1)).sum ≤ K * K * (S + 2) := by
  have hsum (L : List (Interval r)) :
      (L.map fun e => ((substVars (refine3 isLong σ) e.2.2).length + 1) * (S + 1)).sum ≤
        3 * (L.length + (L.map fun e => e.2.2.length).sum) * (S + 1) := by
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h := length_substVars_refine3 isLong σ e.2.2
      refine le_trans (Nat.add_le_add_left ih _) ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : 4 * (cutSize C + 4) ≤ K := by
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (by omega : 4 ≤ N + 4)) hK
  have h₂ : 1 + 3 * cutSize C ≤ K * K :=
    le_trans (by omega : 1 + 3 * cutSize C ≤ K) (Nat.le_mul_of_pos_right K (by omega))
  simp only [substCuts, List.map_map]
  refine le_trans (Nat.add_le_add_left (hsum C.intervals) 1) ?_
  refine le_trans ?_ (Nat.mul_le_mul_right (S + 2) h₂)
  change 1 + 3 * cutSize C * (S + 1) ≤ _
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
