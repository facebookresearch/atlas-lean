/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.BrandtMonoid
import MathlibExt.Combinatorics.Words.AdjacentPairProjectionRecovery

/-!
# Rigid words for the Brandt monoid

Let `x`, `z`, `s`, `s'` and the letters of `Y₁` and `Y₂` be distinct. Then the word
`x Y₁ s Y₂ x z Y₂ʳ s' Y₁ʳ z`, where `Yʳ` is the reversed word, is determined by its values in the
Brandt monoid: no other word has the same value at all assignments.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

/-! ### Restrictions to pairs of letters -/

-- The words `u` and `v` have the same restriction to `c` and `d`.
private def Agree (u v : List ℕ) (c d : ℕ) : Prop := v ∩ [c, d] = u ∩ [c, d]

private theorem Agree.symm {u v : List ℕ} {c d : ℕ} (h : Agree u v c d) : Agree u v d c := by
  have h1 : ∀ w : List ℕ, w ∩ [d, c] = w ∩ [c, d] := fun w => List.inter_reverse (ys := [c, d])
  rw [Agree, h1, h1]
  exact h

private theorem agree_of_inter {u v A : List ℕ} (h : v ∩ A = u ∩ A) {c d : ℕ} (hc : c ∈ A)
    (hd : d ∈ A) : Agree u v c d := by
  have h1 : ∀ w : List ℕ, w ∩ [c, d] = w ∩ A ∩ [c, d] := fun w => by
    simp only [List.inter_def, List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases h2 : i = c
    · simp [h2, hc]
    · by_cases h3 : i = d
      · simp [h3, hd]
      · simp [h2, h3]
  rw [Agree, h1 v, h1 u, h]

-- A rearrangement of `u` that has the same restriction as `u` to each pair of letters of `u` is
-- equal to `u`.
private theorem eq_of_agree {u v : List ℕ} (hp : v.Perm u)
    (h : ∀ c ∈ u, ∀ d ∈ u, c ≠ d → Agree u v c d) : v = u := by
  have hcov : ∀ w : List ℕ, (∀ i ∈ w, i ∈ u) →
      LetterViews.Covered (fun c d => c ∈ u ∧ d ∈ u ∧ c ≠ d) w := by
    intro w
    induction w with
    | nil => exact fun _ => trivial
    | cons c w ih =>
      intro hw
      cases w with
      | nil => trivial
      | cons d w =>
        exact ⟨fun hcd => ⟨hw c (by simp), hw d (by simp), hcd⟩,
          ih fun i hi => hw i (List.mem_cons_of_mem _ hi)⟩
  have hview : ∀ (c d : ℕ) (w : List ℕ), LetterViews.view c d w = w ∩ [c, d] := fun c d w => by
    simp [LetterViews.view, List.inter_def]
  refine ((LetterViews.recovery _ (fun c d h => ⟨h.2.1, h.1, h.2.2.symm⟩) u).2
    (hcov u fun _ hi => hi) v hp.symm fun c d hcd => ?_).symm
  rw [hview, hview]
  exact Eq.symm (h c hcd.1 d hcd.2.1 hcd.2.2)

/-! ### The word -/

-- The word `x Y₁ s Y₂ x z Y₂ʳ s' Y₁ʳ z`, where `Yʳ` is the word `Y` reversed.
def splitWord (x z s s' : ℕ) (Y₁ Y₂ : List ℕ) : List ℕ :=
  [x] ++ Y₁ ++ [s] ++ Y₂ ++ [x] ++ [z] ++ Y₂.reverse ++ [s'] ++ Y₁.reverse ++ [z]

private theorem splitWord_inter {x z s s' : ℕ} {Y₁ Y₂ A lx lz ls ls' l₁ l₂ : List ℕ}
    (hx : [x] ∩ A = lx) (hz : [z] ∩ A = lz) (hs : [s] ∩ A = ls) (hs' : [s'] ∩ A = ls')
    (h₁ : Y₁ ∩ A = l₁) (h₂ : Y₂ ∩ A = l₂) :
    splitWord x z s s' Y₁ Y₂ ∩ A =
      lx ++ l₁ ++ ls ++ l₂ ++ lx ++ lz ++ l₂.reverse ++ ls' ++ l₁.reverse ++ lz := by
  subst hx hz hs hs' h₁ h₂
  simp only [List.inter_def, splitWord, List.filter_append, List.filter_reverse]

private theorem inter_eq_nil {A Y : List ℕ} (h : ∀ i ∈ A, i ∉ Y) : Y ∩ A = [] :=
  List.inter_eq_nil_iff_disjoint.2 fun i hY hA => h i hA hY

private theorem inter_eq_single {A Y : List ℕ} (hY : Y.Nodup) {y : ℕ} (hy : y ∈ Y) (hA : y ∈ A)
    (h : ∀ i ∈ A, i ∈ Y → i = y) : Y ∩ A = [y] := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hy
  have h1 := List.nodup_append.1 hY
  have h2 := List.nodup_cons.1 h1.2.1
  have h3 : P ∩ A = [] := inter_eq_nil fun i hi hP => by
    have := h i hi (by simp [hP])
    subst this
    exact h1.2.2 i hP i List.mem_cons_self rfl
  have h4 : Q ∩ A = [] := inter_eq_nil fun i hi hQ => by
    have := h i hi (by simp [hQ])
    subst this
    exact h2.1 hQ
  rw [List.inter_def] at h3 h4 ⊢
  rw [List.filter_append, h3, List.filter_cons_of_pos (by simpa using hA), h4]
  rfl

-- If `P y Q y' R` has no repeated letters and `y`, `y'` are its only letters in `A`, then its
-- letters in `A` form the word `y y'`.
theorem inter_eq_pair {A P Q R : List ℕ} {y y' : ℕ} (hY : (P ++ y :: Q ++ y' :: R).Nodup)
    (hA : y ∈ A) (hA' : y' ∈ A) (h : ∀ i ∈ A, i ∈ P ++ y :: Q ++ y' :: R → i = y ∨ i = y') :
    (P ++ y :: Q ++ y' :: R) ∩ A = [y, y'] := by
  have h1 := List.nodup_append.1 hY
  have h2 : (P ++ y :: Q) ∩ A = [y] := inter_eq_single h1.1 (by simp) hA fun i hi hi' => by
    refine (h i hi (List.mem_append_left _ hi')).resolve_right ?_
    rintro rfl
    exact h1.2.2 i hi' i List.mem_cons_self rfl
  have h3 : (y' :: R) ∩ A = [y'] := inter_eq_single h1.2.1 (by simp) hA' fun i hi hi' => by
    refine (h i hi (List.mem_append_right _ hi')).resolve_left ?_
    rintro rfl
    exact h1.2.2 i (by simp) i hi' rfl
  rw [List.inter_def] at h2 h3 ⊢
  rw [List.filter_append, h2, h3]
  rfl

private theorem inter_of_mem {A : List ℕ} {c : ℕ} (h : c ∈ A) : [c] ∩ A = [c] := by
  rw [List.inter_cons_of_mem _ h, List.inter_nil]

private theorem inter_of_notMem {A : List ℕ} {c : ℕ} (h : c ∉ A) : [c] ∩ A = [] := by
  rw [List.inter_cons_of_notMem _ h, List.inter_nil]

/-! ### Short rigid words -/

-- The assignment that gives the letters `0, …, k - 1` the values in `l`, and the unit `5` if `l` is
-- too short.
private def assign (k : ℕ) (l : List BrandtMonoid) (i : Fin k) : BrandtMonoid := l.getD i.val 5

private theorem short₁ : ∀ w ∈ ([0, 1, 0, 2, 3, 2] : List (Fin 4)).permutations',
    (∀ z ∈ [assign 4 [1, 2, 2, 1], assign 4 [1, 2, 4, 4], assign 4 [1, 2, 5, 2]],
      value 5 z w = value 5 z [0, 1, 0, 2, 3, 2]) → w = [0, 1, 0, 2, 3, 2] := by
  decide +kernel

private theorem short₂ : ∀ w ∈ ([0, 1, 2, 0, 3, 1] : List (Fin 4)).permutations',
    (∀ z ∈ [assign 4 [1, 2, 3, 4], assign 4 [1, 4, 2, 4], assign 4 [1, 5, 2, 2]],
      value 5 z w = value 5 z [0, 1, 2, 0, 3, 1]) → w = [0, 1, 2, 0, 3, 1] := by
  decide +kernel

private theorem short₃ : ∀ w ∈ ([0, 1, 2, 0, 1] : List (Fin 3)).permutations',
    (∀ z ∈ [assign 3 [1, 2, 3], assign 3 [1, 4, 2]],
      value 5 z w = value 5 z [0, 1, 2, 0, 1]) → w = [0, 1, 2, 0, 1] := by
  decide +kernel

private theorem short₄ : ∀ w ∈ ([0, 1, 2, 0, 2, 3] : List (Fin 4)).permutations',
    (∀ z ∈ [assign 4 [1, 4, 2, 3], assign 4 [1, 2, 5, 4]],
      value 5 z w = value 5 z [0, 1, 2, 0, 2, 3]) → w = [0, 1, 2, 0, 2, 3] := by
  decide +kernel

private theorem short₅ : ∀ w ∈ ([0, 1, 0, 2, 1] : List (Fin 3)).permutations',
    (∀ z ∈ [assign 3 [1, 2, 4], assign 3 [3, 5, 1]],
      value 5 z w = value 5 z [0, 1, 0, 2, 1]) → w = [0, 1, 0, 2, 1] := by
  decide +kernel

private theorem short₆ : ∀ w ∈ ([0, 1, 2, 1, 0] : List (Fin 3)).permutations',
    (∀ z ∈ [assign 3 [1, 2, 1], assign 3 [1, 5, 2]],
      value 5 z w = value 5 z [0, 1, 2, 1, 0]) → w = [0, 1, 2, 1, 0] := by
  decide +kernel

private theorem short₇ : ∀ w ∈ ([0, 1, 2, 3, 0, 3, 2] : List (Fin 4)).permutations',
    (∀ z ∈ [assign 4 [1, 2, 1, 2], assign 4 [1, 4, 2, 5], assign 4 [1, 2, 5, 5]],
      value 5 z w = value 5 z [0, 1, 2, 3, 0, 3, 2]) → w = [0, 1, 2, 3, 0, 3, 2] := by
  have h : ∀ v ∈ ([1, 2, 3, 0, 3, 2] : List (Fin 4)).permutations',
      ∀ w ∈ List.permutations'Aux 0 v,
        (∀ z ∈ [assign 4 [1, 2, 1, 2], assign 4 [1, 4, 2, 5], assign 4 [1, 2, 5, 5]],
          value 5 z w = value 5 z [0, 1, 2, 3, 0, 3, 2]) → w = [0, 1, 2, 3, 0, 3, 2] := by
    decide +kernel
  intro w hw
  obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
  exact h v hv w hw

private theorem short₈ : ∀ w ∈ ([0, 1, 2, 2, 3, 0] : List (Fin 4)).permutations',
    (∀ z ∈ [assign 4 [3, 1, 4, 2], assign 4 [1, 2, 3, 3]],
      value 5 z w = value 5 z [0, 1, 2, 2, 3, 0]) → w = [0, 1, 2, 2, 3, 0] := by
  decide +kernel

-- Let `U` be a word over the nonempty alphabet `Fin k`. Suppose no other rearrangement of `U`
-- agrees with it at all assignments in `T`. If the restriction of `u` to `A` is the image of `U`
-- under an injective renaming, then every rearrangement of `u` with the same values as `u` in the
-- Brandt monoid has the same restriction to `A`.
private theorem inter_eq_of_short {k : ℕ} [NeZero k] {U : List (Fin k)}
    {T : List (Fin k → BrandtMonoid)}
    (h : ∀ w ∈ U.permutations', (∀ z ∈ T, value 5 z w = value 5 z U) → w = U) {g : Fin k → ℕ}
    (hg : Function.Injective g) {u v A : List ℕ} (hu : u ∩ A = U.map g) (hp : v.Perm u)
    (hv : BrandtEq u v) : v ∩ A = u ∩ A :=
  eq_of_short h hg hu (hp.filter _) (hv.filter _)

/-! ### Rigidity -/

-- The letters `x`, `z`, `s`, `s'` and the letters of `Y₁` and `Y₂` are distinct.
structure Distinct (x z s s' : ℕ) (Y₁ Y₂ : List ℕ) : Prop where
  -- `x` and `z` are different.
  xz : x ≠ z
  -- `x` and `s` are different.
  xs : x ≠ s
  -- `x` and `s'` are different.
  xs' : x ≠ s'
  -- `z` and `s` are different.
  zs : z ≠ s
  -- `z` and `s'` are different.
  zs' : z ≠ s'
  -- `s` and `s'` are different.
  ss' : s ≠ s'
  -- `x` is not a letter of `Y₁`.
  x₁ : x ∉ Y₁
  -- `x` is not a letter of `Y₂`.
  x₂ : x ∉ Y₂
  -- `z` is not a letter of `Y₁`.
  z₁ : z ∉ Y₁
  -- `z` is not a letter of `Y₂`.
  z₂ : z ∉ Y₂
  -- `s` is not a letter of `Y₁`.
  s₁ : s ∉ Y₁
  -- `s` is not a letter of `Y₂`.
  s₂ : s ∉ Y₂
  -- `s'` is not a letter of `Y₁`.
  s'₁ : s' ∉ Y₁
  -- `s'` is not a letter of `Y₂`.
  s'₂ : s' ∉ Y₂
  -- `Y₁` has no repeated letters.
  nodup₁ : Y₁.Nodup
  -- `Y₂` has no repeated letters.
  nodup₂ : Y₂.Nodup
  -- `Y₁` and `Y₂` have no common letters.
  disj : ∀ y ∈ Y₁, y ∉ Y₂

section

variable {x z s s' : ℕ} {Y₁ Y₂ w : List ℕ}

private theorem Distinct.mem_splitWord {c : ℕ} : c ∈ splitWord x z s s' Y₁ Y₂ ↔
    c = x ∨ c = z ∨ c = s ∨ c = s' ∨ c ∈ Y₁ ∨ c ∈ Y₂ := by
  simp only [splitWord, List.mem_append, List.mem_singleton, List.mem_reverse]
  tauto

-- If the letters `x`, `z`, `s`, `s'` and those of `Y₁` and `Y₂` are distinct, then a word with the
-- same values as `splitWord x z s s' Y₁ Y₂` in the Brandt monoid is a rearrangement of it.
private theorem Distinct.perm (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) : w.Perm (splitWord x z s s' Y₁ Y₂) := by
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  -- letters with alternating restrictions
  have key : ∀ {c d : ℕ} {l : List ℕ}, c ≠ d → splitWord x z s s' Y₁ Y₂ ∩ [c, d] = l →
      (l = [c] ∨ l = [c, d, c] ∨ l = [d, c, d, c]) →
        (w.count c : ℤ) - w.count d = (splitWord x z s s' Y₁ Y₂).count c -
          (splitWord x z s s' Y₁ Y₂).count d := by
    intro c d l hcd hl hl'
    refine hw.count_sub hcd ?_
    rw [value_filter (p := (List.elem · [c, d])) brandt_unit (fun i hi => by
      simp only [List.elem_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_false_iff_not, not_or] at hi
      simp [hi.1, hi.2]) (fun _ _ => rfl)]
    change value 5 _ (splitWord x z s s' Y₁ Y₂ ∩ [c, d]) ≠ 0
    rw [hl]
    have hdc := Ne.symm hcd
    rcases hl' with rfl | rfl | rfl
    · simp only [value, List.foldr_cons, List.foldr_nil, ite_true]
      decide +kernel
    · simp only [value, List.foldr_cons, List.foldr_nil, hdc, ite_true, ite_false]
      decide +kernel
    · simp only [value, List.foldr_cons, List.foldr_nil, hdc, ite_true, ite_false]
      decide +kernel
  have hmem : ∀ c, c ∉ splitWord x z s s' Y₁ Y₂ → w.count c = (splitWord x z s s' Y₁ Y₂).count c :=
    fun c hc => by
      rw [List.count_eq_zero.2 hc, List.count_eq_zero.2 fun h => hc (hw.mem_of_mem h)]
  -- a letter that does not occur
  obtain ⟨t, ht⟩ : ∃ t, t ∉ splitWord x z s s' Y₁ Y₂ := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (splitWord x z s s' Y₁ Y₂).toFinset
    exact ⟨t, by simpa using ht⟩
  have ht0 := hmem t ht
  rw [Distinct.mem_splitWord] at ht
  simp only [not_or] at ht
  obtain ⟨tx, tz, ts, ts', t₁, t₂⟩ := ht
  have cs : w.count s = (splitWord x z s s' Y₁ Y₂).count s := by
    have h1 := key (Ne.symm ts)
      (splitWord_inter (A := [s, t]) (inter_of_notMem (by simp [xs, Ne.symm tx]))
      (inter_of_notMem (by simp [zs, Ne.symm tz])) (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm ss', Ne.symm ts'])) (inter_eq_nil (by simp [s₁, t₁]))
      (inter_eq_nil (by simp [s₂, t₂]))) (Or.inl rfl)
    omega
  have cs' : w.count s' = (splitWord x z s s' Y₁ Y₂).count s' := by
    have h1 := key (Ne.symm ts') (splitWord_inter (A := [s', t])
      (inter_of_notMem (by simp [xs', Ne.symm tx]))
      (inter_of_notMem (by simp [zs', Ne.symm tz]))
      (inter_of_notMem (by simp [ss', Ne.symm ts])) (inter_of_mem (by simp))
      (inter_eq_nil (by simp [s'₁, t₁])) (inter_eq_nil (by simp [s'₂, t₂]))) (Or.inl rfl)
    omega
  have cx : w.count x = (splitWord x z s s' Y₁ Y₂).count x := by
    have h1 := key xs (splitWord_inter (A := [x, s]) (inter_of_mem (by simp))
      (inter_of_notMem (by simp [zs, Ne.symm xz])) (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm ss', Ne.symm xs'])) (inter_eq_nil (by simp [s₁, x₁]))
      (inter_eq_nil (by simp [s₂, x₂]))) (Or.inr (Or.inl rfl))
    omega
  have cz : w.count z = (splitWord x z s s' Y₁ Y₂).count z := by
    have h1 := key zs'
      (splitWord_inter (A := [z, s']) (inter_of_notMem (by simp [xz, xs']))
      (inter_of_mem (by simp)) (inter_of_notMem (by simp [ss', Ne.symm zs]))
      (inter_of_mem (by simp)) (inter_eq_nil (by simp [s'₁, z₁]))
      (inter_eq_nil (by simp [s'₂, z₂]))) (Or.inr (Or.inl rfl))
    omega
  rw [List.perm_iff_count]
  intro c
  by_cases hc : c ∈ splitWord x z s s' Y₁ Y₂
  · rw [Distinct.mem_splitWord] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc | hc
    · exact cx
    · exact cz
    · exact cs
    · exact cs'
    · have h1 : c ≠ x := by rintro rfl; exact x₁ hc
      have h2 : c ≠ z := by rintro rfl; exact z₁ hc
      have h3 : c ≠ s := by rintro rfl; exact s₁ hc
      have h4 : c ≠ s' := by rintro rfl; exact s'₁ hc
      have h5 := key h3
        (splitWord_inter (A := [c, s]) (inter_of_notMem (by simp [Ne.symm h1, xs]))
        (inter_of_notMem (by simp [Ne.symm h2, zs])) (inter_of_mem (by simp))
        (inter_of_notMem (by simp [Ne.symm h4, Ne.symm ss']))
        (inter_eq_single n₁ hc (by simp) (by simp [s₁])) (inter_eq_nil (by simp [hd c hc, s₂])))
        (Or.inr (Or.inl rfl))
      omega
    · have h1 : c ≠ x := by rintro rfl; exact x₂ hc
      have h2 : c ≠ z := by rintro rfl; exact z₂ hc
      have h3 : c ≠ s := by rintro rfl; exact s₂ hc
      have h4 : c ≠ s' := by rintro rfl; exact s'₂ hc
      have h0 : c ∉ Y₁ := fun h => hd c h hc
      have h5 := key h1 (splitWord_inter (A := [c, x]) (inter_of_mem (by simp))
        (inter_of_notMem (by simp [Ne.symm h2, Ne.symm xz]))
        (inter_of_notMem (by simp [Ne.symm h3, Ne.symm xs]))
        (inter_of_notMem (by simp [Ne.symm h4, Ne.symm xs'])) (inter_eq_nil (by simp [h0, x₁]))
        (inter_eq_single n₂ hc (by simp) (by simp [x₂]))) (Or.inr (Or.inr rfl))
      omega
  · exact hmem c hc

private theorem Distinct.ne₁ (h : Distinct x z s s' Y₁ Y₂) {y : ℕ} (hy : y ∈ Y₁) :
    y ≠ x ∧ y ≠ z ∧ y ≠ s ∧ y ≠ s' ∧ y ∉ Y₂ :=
  ⟨by rintro rfl; exact h.x₁ hy, by rintro rfl; exact h.z₁ hy, by rintro rfl; exact h.s₁ hy,
    by rintro rfl; exact h.s'₁ hy, h.disj y hy⟩

private theorem Distinct.ne₂ (h : Distinct x z s s' Y₁ Y₂) {y : ℕ} (hy : y ∈ Y₂) :
    y ≠ x ∧ y ≠ z ∧ y ≠ s ∧ y ≠ s' ∧ y ∉ Y₁ :=
  ⟨by rintro rfl; exact h.x₂ hy, by rintro rfl; exact h.z₂ hy, by rintro rfl; exact h.s₂ hy,
    by rintro rfl; exact h.s'₂ hy, fun h' => h.disj y h' hy⟩

private theorem Distinct.agree_fixed (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ c ∈ [x, s, z, s'], ∀ d ∈ [x, s, z, s'], Agree (splitWord x z s s' Y₁ Y₂) w c d := by
  have hp := h.perm hw
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro c hc d hd'
  exact agree_of_inter (inter_eq_of_short short₁
    (List.Nodup.injective_get (l := [x, s, z, s']) (by simp [xs, xz, xs', Ne.symm zs, ss', zs']))
    (splitWord_inter (inter_of_mem (by simp)) (inter_of_mem (by simp))
      (inter_of_mem (by simp)) (inter_of_mem (by simp))
      (inter_eq_nil (by simp [x₁, s₁, z₁, s'₁])) (inter_eq_nil (by simp [x₂, s₂, z₂, s'₂])))
    hp hw) hc hd'

private theorem Distinct.agree_left (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ y ∈ Y₁, ∀ c ∈ [x, y, s, s'], Agree (splitWord x z s s' Y₁ Y₂) w y c := by
  have hp := h.perm hw
  have ne₁ := @h.ne₁
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro y hy c hc
  obtain ⟨yx, yz, ys, ys', y₂⟩ := ne₁ hy
  exact agree_of_inter (inter_eq_of_short short₂
    (List.Nodup.injective_get (l := [x, y, s, s']) (by simp [xs, xs', Ne.symm yx, ys, ys', ss']))
    (splitWord_inter (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm xz, Ne.symm yz, zs, zs'])) (inter_of_mem (by simp))
      (inter_of_mem (by simp)) (inter_eq_single n₁ hy (by simp) (by simp [x₁, s₁, s'₁]))
      (inter_eq_nil (by simp [x₂, s₂, y₂, s'₂]))) hp hw) (by simp) hc

private theorem Distinct.agree_left_z (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ y ∈ Y₁, Agree (splitWord x z s s' Y₁ Y₂) w y z := by
  have hp := h.perm hw
  have ne₁ := @h.ne₁
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro y hy
  obtain ⟨yx, yz, ys, ys', y₂⟩ := ne₁ hy
  exact agree_of_inter (inter_eq_of_short short₃
    (List.Nodup.injective_get (l := [y, z, s']) (by simp [yz, ys', zs']))
    (splitWord_inter (A := [y, z, s']) (inter_of_notMem (by simp [Ne.symm yx, xz, xs']))
      (inter_of_mem (by simp)) (inter_of_notMem (by simp [Ne.symm ys, Ne.symm zs, ss']))
      (inter_of_mem (by simp)) (inter_eq_single n₁ hy (by simp) (by simp [z₁, s'₁]))
      (inter_eq_nil (by simp [y₂, z₂, s'₂]))) hp hw) (by simp) (by simp)

private theorem Distinct.agree_right (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ y ∈ Y₂, ∀ c ∈ [x, s, y, s'], Agree (splitWord x z s s' Y₁ Y₂) w y c := by
  have hp := h.perm hw
  have ne₂ := @h.ne₂
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro y hy c hc
  obtain ⟨yx, yz, ys, ys', y₁⟩ := ne₂ hy
  exact agree_of_inter (inter_eq_of_short short₄
    (List.Nodup.injective_get (l := [x, s, y, s'])
      (by simp [xs, xs', Ne.symm yx, Ne.symm ys, ys', ss']))
    (splitWord_inter (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm xz, Ne.symm yz, zs, zs'])) (inter_of_mem (by simp))
      (inter_of_mem (by simp)) (inter_eq_nil (by simp [x₁, s₁, y₁, s'₁]))
      (inter_eq_single n₂ hy (by simp) (by simp [x₂, s₂, s'₂]))) hp hw) (by simp) hc

private theorem Distinct.agree_right_z (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ y ∈ Y₂, Agree (splitWord x z s s' Y₁ Y₂) w y z := by
  have hp := h.perm hw
  have ne₂ := @h.ne₂
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro y hy
  obtain ⟨yx, yz, ys, ys', y₁⟩ := ne₂ hy
  exact agree_of_inter (inter_eq_of_short short₅
    (List.Nodup.injective_get (l := [y, z, s']) (by simp [yz, ys', zs']))
    (splitWord_inter (A := [y, z, s']) (inter_of_notMem (by simp [Ne.symm yx, xz, xs']))
      (inter_of_mem (by simp)) (inter_of_notMem (by simp [Ne.symm ys, Ne.symm zs, ss']))
      (inter_of_mem (by simp)) (inter_eq_nil (by simp [y₁, z₁, s'₁]))
      (inter_eq_single n₂ hy (by simp) (by simp [z₂, s'₂]))) hp hw) (by simp) (by simp)

private theorem Distinct.agree_left_left (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ P y Q y' R, Y₁ = P ++ y :: Q ++ y' :: R → Agree (splitWord x z s s' Y₁ Y₂) w y y' := by
  have hp := h.perm hw
  have ne₁ := @h.ne₁
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  rintro P y Q y' R rfl
  obtain ⟨yx, yz, ys, ys', y₂⟩ := ne₁ (y := y) (by simp)
  obtain ⟨yx', yz', yt, yt', y₂'⟩ := ne₁ (y := y') (by simp)
  have hyy : y ≠ y' := by
    rintro rfl
    exact (List.nodup_append.1 n₁).2.2 y (by simp) y List.mem_cons_self rfl
  exact agree_of_inter (inter_eq_of_short short₆
    (List.Nodup.injective_get (l := [y, y', s]) (by simp [hyy, ys, yt]))
    (splitWord_inter (A := [y, y', s])
      (inter_of_notMem (by simp [Ne.symm yx, Ne.symm yx', xs]))
      (inter_of_notMem (by simp [Ne.symm yz, Ne.symm yz', zs])) (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm ys', Ne.symm yt', Ne.symm ss']))
      (inter_eq_pair n₁ (by simp) (by simp) fun i hi hi' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi | hi
        · exact Or.inl hi
        · exact Or.inr hi
        · exact absurd (hi ▸ hi') s₁)
      (inter_eq_nil (by simp [y₂, y₂', s₂]))) hp hw) (by simp) (by simp)

private theorem Distinct.agree_right_right (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ P y Q y' R, Y₂ = P ++ y :: Q ++ y' :: R → Agree (splitWord x z s s' Y₁ Y₂) w y y' := by
  have hp := h.perm hw
  have ne₂ := @h.ne₂
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  rintro P y Q y' R rfl
  obtain ⟨yx, yz, ys, ys', y₁⟩ := ne₂ (y := y) (by simp)
  obtain ⟨yx', yz', yt, yt', y₁'⟩ := ne₂ (y := y') (by simp)
  have hyy : y ≠ y' := by
    rintro rfl
    exact (List.nodup_append.1 n₂).2.2 y (by simp) y List.mem_cons_self rfl
  exact agree_of_inter (inter_eq_of_short short₇
    (List.Nodup.injective_get (l := [x, s, y, y'])
      (by simp [hyy, xs, Ne.symm yx, Ne.symm yx', Ne.symm ys, Ne.symm yt]))
    (splitWord_inter (A := [x, s, y, y']) (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm yz, Ne.symm yz', zs, Ne.symm xz]))
      (inter_of_mem (by simp))
      (inter_of_notMem (by simp [Ne.symm ys', Ne.symm yt', Ne.symm ss', Ne.symm xs']))
      (inter_eq_nil (by simp [y₁, y₁', s₁, x₁]))
      (inter_eq_pair n₂ (by simp) (by simp) fun i hi hi' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi | hi | hi
        · exact absurd (hi ▸ hi') x₂
        · exact absurd (hi ▸ hi') s₂
        · exact Or.inl hi
        · exact Or.inr hi)) hp hw) (by simp) (by simp)

private theorem Distinct.agree_left_right (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) :
    ∀ y ∈ Y₁, ∀ y' ∈ Y₂, Agree (splitWord x z s s' Y₁ Y₂) w y y' := by
  have hp := h.perm hw
  have ne₂ := @h.ne₂
  have ne₁ := @h.ne₁
  obtain ⟨xz, xs, xs', zs, zs', ss', x₁, x₂, z₁, z₂, s₁, s₂, s'₁, s'₂, n₁, n₂, hd⟩ := h
  intro y hy y' hy'
  obtain ⟨yx, yz, ys, ys', y₂⟩ := ne₁ hy
  obtain ⟨yx', yz', yt, yt', y₁'⟩ := ne₂ hy'
  have hyy : y ≠ y' := by rintro rfl; exact y₂ hy'
  exact agree_of_inter (inter_eq_of_short short₈
    (List.Nodup.injective_get (l := [y, s, y', s']) (by simp [hyy, ys, ys', Ne.symm yt, ss', yt']))
    (splitWord_inter (A := [y, s, y', s'])
      (inter_of_notMem (by simp [Ne.symm yx, Ne.symm yx', xs, xs']))
      (inter_of_notMem (by simp [Ne.symm yz, Ne.symm yz', zs, zs'])) (inter_of_mem (by simp))
      (inter_of_mem (by simp)) (inter_eq_single n₁ hy (by simp) (by simp [s₁, y₁', s'₁]))
      (inter_eq_single n₂ hy' (by simp) (by simp [y₂, s₂, s'₂]))) hp hw) (by simp) (by simp)

-- If the letters `x`, `z`, `s`, `s'` and those of `Y₁` and `Y₂` are distinct, then a word with the
-- same values as `splitWord x z s s' Y₁ Y₂` in the Brandt monoid is equal to
-- `splitWord x z s s' Y₁ Y₂`.
theorem Distinct.eq_splitWord (h : Distinct x z s s' Y₁ Y₂)
    (hw : BrandtEq (splitWord x z s s' Y₁ Y₂) w) : w = splitWord x z s s' Y₁ Y₂ := by
  have h1 := h.agree_fixed hw
  have h2 := h.agree_left hw
  have h3 := h.agree_left_z hw
  have h4 := h.agree_right hw
  have h5 := h.agree_right_z hw
  have h6 := h.agree_left_left hw
  have h7 := h.agree_right_right hw
  have h8 := h.agree_left_right hw
  -- two letters in one of the lists
  have two : ∀ {Y : List ℕ} {c d : ℕ}, c ∈ Y → d ∈ Y → c ≠ d →
      (∀ P y Q y' R, Y = P ++ y :: Q ++ y' :: R → Agree (splitWord x z s s' Y₁ Y₂) w y y') →
        Agree (splitWord x z s s' Y₁ Y₂) w c d := by
    intro Y c d hc hd hcd h
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hc
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hd
      exact (h P₁ d P₂ c Q (by simp)).symm
    · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hd).resolve_left (Ne.symm hcd))
      exact h P c Q₁ d Q₂ (by simp)
  refine eq_of_agree (h.perm hw) fun c hc d hd hcd => ?_
  rw [Distinct.mem_splitWord] at hc hd
  have hc' : c ∈ [x, s, z, s'] ∨ c ∈ Y₁ ∨ c ∈ Y₂ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hd' : d ∈ [x, s, z, s'] ∨ d ∈ Y₁ ∨ d ∈ Y₂ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have mix : ∀ {y e : ℕ}, y ∈ Y₁ ∨ y ∈ Y₂ → e ∈ [x, s, z, s'] →
      Agree (splitWord x z s s' Y₁ Y₂) w y e := by
    intro y e hy he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases hy with hy | hy
    · rcases he with rfl | rfl | rfl | rfl
      · exact h2 y hy _ (by simp)
      · exact h2 y hy _ (by simp)
      · exact h3 y hy
      · exact h2 y hy _ (by simp)
    · rcases he with rfl | rfl | rfl | rfl
      · exact h4 y hy _ (by simp)
      · exact h4 y hy _ (by simp)
      · exact h5 y hy
      · exact h4 y hy _ (by simp)
  rcases hc' with hc' | hc' | hc'
  · rcases hd' with hd' | hd'
    · exact h1 c hc' d hd'
    · exact (mix hd' hc').symm
  · rcases hd' with hd' | hd' | hd'
    · exact mix (Or.inl hc') hd'
    · exact two hc' hd' hcd h6
    · exact h8 c hc' d hd'
  · rcases hd' with hd' | hd' | hd'
    · exact mix (Or.inr hc') hd'
    · exact (h8 d hd' c hc').symm
    · exact two hc' hd' hcd h7

end

end MathlibExt.Algebra.SemigroupIdentities.Internal
