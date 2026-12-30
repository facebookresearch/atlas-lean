/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Linked

/-!
# Identities that respect cuts

A cut of a word is a factorisation into two words without common letters. This file treats
semigroups that tell from the value of a word where its cuts are, or at least which letters are cut
off on both sides. If a nonempty word and another word have the same value after every idempotent of
such a semigroup, then they start with factors that have the same letters and are the same single
letter or both linked. If the semigroup only tells which letters are cut off, then linked words are
meant in the second version of their definition.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- `u` and `v` have the same value in `S` after every idempotent.
def EpsL (S : Type) [Semigroup S] (u v : List ℕ) : Prop :=
  ∀ e : S, e * e = e → ∀ z : ℕ → S, (e : WithOne S) * ev z u = e * ev z v

-- If `u` and `v` have the same value after every idempotent, then so have `v` and `u`.
theorem EpsL.symm {u v : List ℕ} (h : EpsL S u v) : EpsL S v u := fun e he z => (h e he z).symm

-- The two sides of an identity of `S` have the same value after every idempotent.
theorem Sat.epsL {u v : List ℕ} (h : Sat S u v) : EpsL S u v := fun e _ z => by rw [h z]

-- There are idempotents `e`, `f` and a set `I` that contains `f * e` but not `e * f` and is closed
-- under products with `e` and `f` on both sides.
def DetectsCuts (S : Type) [Semigroup S] : Prop :=
  ∃ (e f : S) (I : Set S), e * e = e ∧ f * f = f ∧ f * e ∈ I ∧ e * f ∉ I ∧
    ∀ i ∈ I, e * i ∈ I ∧ i * e ∈ I ∧ f * i ∈ I ∧ i * f ∈ I

-- There are idempotents `e`, `f`, an element `a` with `a = e * a = a * f` and a set `I` that does
-- not contain `a`, contains `e * f`, `f * e`, `f * a`, `a * e` and `a * a`, and is closed under
-- products with `e`, `f` and `a` on both sides.
def DetectsLetters (S : Type) [Semigroup S] : Prop :=
  ∃ (e f a : S) (I : Set S), e * e = e ∧ f * f = f ∧ e * a = a ∧ a * f = a ∧ a ∉ I ∧
    e * f ∈ I ∧ f * e ∈ I ∧ f * a ∈ I ∧ a * e ∈ I ∧ a * a ∈ I ∧
    ∀ i ∈ I, e * i ∈ I ∧ i * e ∈ I ∧ f * i ∈ I ∧ i * f ∈ I ∧ a * i ∈ I ∧ i * a ∈ I

-- Let `e` be idempotent, and let `I` contain `f * e` and be closed under products with `e` and `f`
-- on both sides. Read the letters with the property `p` as `e` and all others as `f`. Then in `v`
-- all letters with the property `p` come before all others, or the value of `v` lies in `I`.
private theorem split_or_mem {e f : S} {I : Set S} (he : e * e = e) (hfe : f * e ∈ I)
    (hI : ∀ i ∈ I, e * i ∈ I ∧ i * e ∈ I ∧ f * i ∈ I ∧ i * f ∈ I) (p : ℕ → Prop) [DecidablePred p]
    (v : List ℕ) :
    (∃ C D, v = C ++ D ∧ (∀ i ∈ C, p i) ∧ ∀ i ∈ D, ¬ p i) ∨
      ∃ i ∈ I, ev (fun j => if p j then e else f) v = i := by
  have hmul : ∀ (i : S), i ∈ I → ∀ D : List ℕ, ∃ j ∈ I,
      (i : WithOne S) * ev (fun j => if p j then e else f) D = j := by
    intro i hi D
    induction D generalizing i with
    | nil => exact ⟨i, hi, by simp⟩
    | cons x D ih =>
      by_cases hx : p x
      · obtain ⟨j, hj, hj'⟩ := ih (i * e) (hI i hi).2.1
        exact ⟨j, hj, by rw [← hj', ev_cons, ite_eq_left hx, WithOne.coe_mul, mul_assoc]⟩
      · obtain ⟨j, hj, hj'⟩ := ih (i * f) (hI i hi).2.2.2
        exact ⟨j, hj, by rw [← hj', ev_cons, ite_eq_right hx, WithOne.coe_mul, mul_assoc]⟩
  induction v with
  | nil => exact Or.inl ⟨[], [], rfl, by simp, by simp⟩
  | cons x v ih =>
    rcases ih with ⟨C, D, rfl, hC, hD⟩ | ⟨i, hi, hi'⟩
    · by_cases hx : p x
      · exact Or.inl ⟨x :: C, D, rfl, by simpa [hx] using hC, hD⟩
      · cases C with
        | nil => exact Or.inl ⟨[], x :: D, rfl, by simp, by simpa [hx] using hD⟩
        | cons c C =>
          right
          have h1 : (f : WithOne S) * ev (fun j => if p j then e else f) (c :: C) =
              (f * e : S) := by
            rw [ev_cons, ite_eq_left (hC c List.mem_cons_self),
              mul_ev_eq he fun i hi => ite_eq_left (hC i (List.mem_cons_of_mem _ hi)),
              WithOne.coe_mul]
          obtain ⟨j, hj, hj'⟩ := hmul _ hfe D
          exact ⟨j, hj, by rw [← hj', ← h1, ev_cons, ite_eq_right hx, ev_append, mul_assoc]⟩
    · right
      by_cases hx : p x
      · exact ⟨e * i, (hI i hi).1, by rw [ev_cons, ite_eq_left hx, hi', WithOne.coe_mul]⟩
      · exact ⟨f * i, (hI i hi).2.2.1, by rw [ev_cons, ite_eq_right hx, hi', WithOne.coe_mul]⟩

-- If `S` satisfies `DetectsCuts` and `u`, `v` have the same value after every idempotent, then
-- every letter of `u` is a letter of `v`.
theorem DetectsCuts.mem (h : DetectsCuts S) {u v : List ℕ} (huv : EpsL S u v) {i : ℕ}
    (hi : i ∈ u) : i ∈ v := by
  by_contra hv
  obtain ⟨e, f, I, he, hf, hfe, hef, hI⟩ := h
  have h1 := huv e he fun j => if j ≠ i then e else f
  rw [mul_ev_eq he (w := v) (fun j hj => ite_eq_left (by rintro rfl; exact hv hj))] at h1
  have heI : e ∉ I := fun h => hef (hI e h).2.2.2
  rcases split_or_mem he hfe hI (· ≠ i) u with ⟨C, D, rfl, hC, hD⟩ | ⟨j, hj, hj'⟩
  · have hD0 : D ≠ [] := by
      rintro rfl
      exact hC i (by simpa using hi) rfl
    obtain ⟨d, D, rfl⟩ := List.exists_cons_of_ne_nil hD0
    rw [ev_append, ← mul_assoc, mul_ev_eq he (w := C) (fun j hj => ite_eq_left (hC j hj)),
      ev_cons, ite_eq_right (hD d List.mem_cons_self), mul_ev_eq hf (w := D)
      (fun j hj => ite_eq_right (hD j (List.mem_cons_of_mem _ hj)))] at h1
    have h2 : e * f = e := by exact_mod_cast h1
    have h3 := (hI _ hfe).1
    rw [← mul_assoc, h2, he] at h3
    exact heI h3
  · rw [hj'] at h1
    have h2 : e * j = e := by exact_mod_cast h1
    exact heI (h2 ▸ (hI j hj).1)

-- If `S` satisfies `DetectsCuts`, `v` has the same value as `C D` after every idempotent, and `D`
-- is nonempty and has no letter in common with `C`, then `v = C' D'`, where `C'` has the same
-- letters as `C` and `D'` the same letters as `D`.
private theorem DetectsCuts.cut (h : DetectsCuts S) {C D v : List ℕ} (huv : EpsL S (C ++ D) v)
    (hD : D ≠ []) (hCD : ∀ i ∈ C, i ∉ D) :
    ∃ C' D', v = C' ++ D' ∧ (∀ i, i ∈ C ↔ i ∈ C') ∧ ∀ i, i ∈ D ↔ i ∈ D' := by
  classical
  have hmem := fun i => h.mem huv (i := i)
  have hmem' := fun i => h.mem huv.symm (i := i)
  obtain ⟨e, f, I, he, hf, hfe, hef, hI⟩ := h
  have h1 := huv e he fun j => if j ∈ C then e else f
  obtain ⟨d, D, rfl⟩ := List.exists_cons_of_ne_nil hD
  have hD' : ∀ j ∈ d :: D, j ∉ C := fun j hj hj' => hCD j hj' hj
  rw [ev_append, ← mul_assoc, mul_ev_eq he (w := C) (fun j hj => ite_eq_left hj), ev_cons,
    ite_eq_right (hD' d List.mem_cons_self), mul_ev_eq hf (w := D)
    (fun j hj => ite_eq_right (hD' j (List.mem_cons_of_mem _ hj)))] at h1
  rcases split_or_mem he hfe hI (· ∈ C) v with ⟨C', D', rfl, hC', hD''⟩ | ⟨j, hj, hj'⟩
  · refine ⟨C', D', rfl, fun i => ⟨fun hi => ?_, hC' i⟩, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · exact (List.mem_append.1 (hmem i (List.mem_append_left _ hi))).resolve_right
        fun h => hD'' i h hi
    · exact (List.mem_append.1 (hmem i (List.mem_append_right _ hi))).resolve_left
        fun h => hD' i hi (hC' i h)
    · exact (List.mem_append.1 (hmem' i (List.mem_append_right _ hi))).resolve_left (hD'' i hi)
  · rw [hj'] at h1
    have h2 : e * f = e * j := by exact_mod_cast h1
    exact absurd (h2 ▸ (hI j hj).1) hef

-- Let `e`, `f`, `a` and `I` satisfy the conditions listed here, which are among those of
-- `DetectsLetters`. Read the letters with the property `p` as `e`, a letter `t` without this
-- property as `a` and all others as `f`. Then all letters of `v` have the property `p`, or `v` is
-- nonempty and all its letters are read as `f`, or `v = C t D` where the letters of `C` are read as
-- `e` and those of `D` as `f`, or the value of `v` lies in `I`.
private theorem form_or_mem {e f a : S} {I : Set S} (he : e * e = e) (hf : f * f = f)
    (hea : e * a = a) (haf : a * f = a) (hef : e * f ∈ I) (hfe : f * e ∈ I) (hfa : f * a ∈ I)
    (hae : a * e ∈ I) (haa : a * a ∈ I) (hI : ∀ i ∈ I, e * i ∈ I ∧ f * i ∈ I ∧ a * i ∈ I)
    (p : ℕ → Prop) [DecidablePred p] {t : ℕ} (ht : ¬ p t) (v : List ℕ) :
    (∀ i ∈ v, p i) ∨ (v ≠ [] ∧ ∀ i ∈ v, ¬ p i ∧ i ≠ t) ∨
      (∃ C D, v = C ++ t :: D ∧ (∀ i ∈ C, p i) ∧ ∀ i ∈ D, ¬ p i ∧ i ≠ t) ∨
      ∃ i ∈ I, ev (fun j => if p j then e else if j = t then a else f) v = i := by
  set z : ℕ → S := fun j => if p j then e else if j = t then a else f with hz
  have hze : ∀ i, p i → z i = e := fun i hi => by simp [hz, hi]
  have hzf : ∀ i, ¬ p i ∧ i ≠ t → z i = f := fun i hi => by simp [hz, hi.1, hi.2]
  have ha : z t = a := by simp [hz, ht]
  induction v with
  | nil => exact Or.inl (by simp)
  | cons x v ih =>
    rcases ih with h | ⟨h0, h⟩ | ⟨C, D, rfl, hC, hD⟩ | ⟨i, hi, hi'⟩
    · -- only `e`
      by_cases hx : p x
      · exact Or.inl (by simpa [hx] using h)
      · cases v with
        | nil =>
          by_cases hxt : x = t
          · exact Or.inr (Or.inr (Or.inl ⟨[], [], by simp [hxt], by simp, by simp⟩))
          · exact Or.inr (Or.inl ⟨by simp, by simp [hx, hxt]⟩)
        | cons c v =>
          have h1 : ∀ b : S, (b : WithOne S) * ev z (c :: v) = (b * e : S) := fun b => by
            rw [ev_cons, hze c (h c List.mem_cons_self),
              mul_ev_eq he fun i hi => hze i (h i (List.mem_cons_of_mem _ hi)),
              WithOne.coe_mul]
          by_cases hxt : x = t
          · subst hxt
            exact Or.inr (Or.inr (Or.inr ⟨a * e, hae, by rw [ev_cons, ha, h1]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨f * e, hfe, by rw [ev_cons, hzf x ⟨hx, hxt⟩, h1]⟩))
    · -- only `f`
      by_cases hx : p x
      · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil h0
        refine Or.inr (Or.inr (Or.inr ⟨e * f, hef, ?_⟩))
        rw [ev_cons, hze x hx, ev_cons, hzf c (h c List.mem_cons_self),
          mul_ev_eq hf fun i hi => hzf i (h i (List.mem_cons_of_mem _ hi)), WithOne.coe_mul]
      · by_cases hxt : x = t
        · subst hxt
          exact Or.inr (Or.inr (Or.inl ⟨[], v, rfl, by simp, h⟩))
        · exact Or.inr (Or.inl ⟨by simp, by simpa [hx, hxt] using h⟩)
    · -- the wanted form
      by_cases hx : p x
      · exact Or.inr (Or.inr (Or.inl ⟨x :: C, D, rfl, by simpa [hx] using hC, hD⟩))
      · have h1 : ev z (C ++ t :: D) = a := by
          rw [ev_append, ev_cons, ha, ← mul_assoc, ev_mul_of_forall fun i hi => by
            rw [hze i (hC i hi), hea],
            mul_ev_eq haf fun i hi => hzf i (hD i hi)]
        by_cases hxt : x = t
        · subst hxt
          exact Or.inr (Or.inr (Or.inr ⟨a * a, haa, by rw [ev_cons, ha, h1, WithOne.coe_mul]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨f * a, hfa, by
            rw [ev_cons, hzf x ⟨hx, hxt⟩, h1, WithOne.coe_mul]⟩))
    · right; right; right
      by_cases hx : p x
      · exact ⟨e * i, (hI i hi).1, by rw [ev_cons, hze x hx, hi', WithOne.coe_mul]⟩
      · by_cases hxt : x = t
        · subst hxt
          exact ⟨a * i, (hI i hi).2.2, by rw [ev_cons, ha, hi', WithOne.coe_mul]⟩
        · exact ⟨f * i, (hI i hi).2.1, by rw [ev_cons, hzf x ⟨hx, hxt⟩, hi', WithOne.coe_mul]⟩

-- If `S` satisfies `DetectsLetters` and `u`, `v` have the same value after every idempotent, then
-- every letter of `u` is a letter of `v`.
theorem DetectsLetters.mem (h : DetectsLetters S) {u v : List ℕ} (huv : EpsL S u v) {i : ℕ}
    (hi : i ∈ u) : i ∈ v := by
  by_contra hv
  obtain ⟨e, f, a, I, he, hf, hea, haf, ha, hef, hfe, hfa, hae, haa, hI⟩ := h
  have heI : e ∉ I := fun h => ha (hea ▸ (hI e h).2.2.2.2.2)
  -- a letter that does not occur
  obtain ⟨t, ht⟩ : ∃ t, t ∉ i :: u := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (i :: u).toFinset
    exact ⟨t, by simpa using ht⟩
  have htu : t ∉ u := fun h => ht (List.mem_cons_of_mem _ h)
  let z : ℕ → S := fun j => if j ≠ i ∧ j ≠ t then e else if j = t then a else f
  have h1 := huv e he fun j => if j ≠ i then e else f
  rw [mul_ev_eq he (w := v) (fun j hj => ite_eq_left (by rintro rfl; exact hv hj))] at h1
  have h2 : ev z u = ev (fun j => if j ≠ i then e else f) u := ev_congr fun j hj => by
    have : j ≠ t := by rintro rfl; exact htu hj
    simp [z, this]
  rcases form_or_mem he hf hea haf hef hfe hfa hae haa (fun i hi => ⟨(hI i hi).1, (hI i hi).2.2.1,
      (hI i hi).2.2.2.2.1⟩) (fun j => j ≠ i ∧ j ≠ t) (t := t) (by simp) u with
    h | ⟨h0, h⟩ | ⟨C, D, rfl, -, -⟩ | ⟨j, hj, hj'⟩
  · exact (h i hi).1 rfl
  · obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil h0
    have h3 : ∀ j ∈ c :: u, (if j ≠ i then e else f) = f := by
      intro j hj
      have := (h j hj).1
      have h4 : j ≠ t := by rintro rfl; exact htu hj
      simp only [h4, ne_eq, not_false_eq_true, and_true, not_not] at this
      simp [this]
    rw [ev_cons, h3 c List.mem_cons_self,
      mul_ev_eq hf fun j hj => h3 j (List.mem_cons_of_mem _ hj)] at h1
    have h5 : e * f = e := by exact_mod_cast h1
    exact heI (h5 ▸ hef)
  · exact htu (by simp)
  · change ev z u = j at hj'
    rw [← h2, hj'] at h1
    have h5 : e * j = e := by exact_mod_cast h1
    exact heI (h5 ▸ (hI j hj).1)

-- If `S` satisfies `DetectsLetters`, `v` has the same value as `C t D` after every idempotent, `t`
-- is not a letter of `C` or `D`, and `C` and `D` have no letter in common, then `v = C' t D'`,
-- where `C'` has the same letters as `C` and `D'` the same letters as `D`.
private theorem DetectsLetters.cut (h : DetectsLetters S) {C D v : List ℕ} {t : ℕ}
    (huv : EpsL S (C ++ t :: D) v) (htC : t ∉ C) (htD : t ∉ D) (hCD : ∀ i ∈ C, i ∉ D) :
    ∃ C' D', v = C' ++ t :: D' ∧ (∀ i, i ∈ C ↔ i ∈ C') ∧ ∀ i, i ∈ D ↔ i ∈ D' := by
  classical
  have hmem := fun i => h.mem huv (i := i)
  have hmem' := fun i => h.mem huv.symm (i := i)
  obtain ⟨e, f, a, I, he, hf, hea, haf, ha, hef, hfe, hfa, hae, haa, hI⟩ := h
  have h1 := huv e he fun j => if j ∈ C then e else if j = t then a else f
  have hDf : ∀ i ∈ D, (if i ∈ C then e else if i = t then a else f) = f := by
    intro i hi
    have h2 : i ∉ C := fun h => hCD i h hi
    have h3 : i ≠ t := by rintro rfl; exact htD hi
    simp [h2, h3]
  rw [ev_append, ev_cons, ite_eq_right htC, ite_eq_left rfl, ← mul_assoc (ev _ C),
    ev_mul_of_forall (fun i hi => by rw [ite_eq_left hi, hea]), mul_ev_eq haf hDf, ←
      WithOne.coe_mul, hea] at h1
  rcases form_or_mem he hf hea haf hef hfe hfa hae haa (fun i hi => ⟨(hI i hi).1, (hI i hi).2.2.1,
      (hI i hi).2.2.2.2.1⟩) (· ∈ C) (t := t) htC v with
    h | ⟨h0, h⟩ | ⟨C', D', rfl, hC', hD'⟩ | ⟨j, hj, hj'⟩
  · exfalso
    rw [mul_ev_eq he fun i hi => ite_eq_left (h i hi)] at h1
    have h5 : a = e := by exact_mod_cast h1
    rw [h5, he] at haa
    exact ha (h5 ▸ haa)
  · exfalso
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil h0
    have h3 : ∀ j ∈ c :: v, (if j ∈ C then e else if j = t then a else f) = f := by
      intro j hj
      simp [(h j hj).1, (h j hj).2]
    rw [ev_cons, h3 c List.mem_cons_self,
      mul_ev_eq hf fun j hj => h3 j (List.mem_cons_of_mem _ hj)] at h1
    have h5 : a = e * f := by exact_mod_cast h1
    exact ha (h5 ▸ hef)
  · refine ⟨C', D', rfl, fun i => ⟨fun hi => ?_, hC' i⟩, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h2 := hmem i (by simp [hi])
      simp only [List.mem_append, List.mem_cons] at h2
      rcases h2 with h2 | rfl | h2
      · exact h2
      · exact absurd hi htC
      · exact absurd hi (hD' i h2).1
    · have h2 := hmem i (by simp [hi])
      simp only [List.mem_append, List.mem_cons] at h2
      rcases h2 with h2 | rfl | h2
      · exact absurd hi (hCD i (hC' i h2))
      · exact absurd hi htD
      · exact h2
    · have h2 := hmem' i (by simp [hi])
      simp only [List.mem_append, List.mem_cons] at h2
      rcases h2 with h2 | rfl | h2
      · exact absurd h2 (hD' i hi).1
      · exact absurd rfl (hD' i hi).2
      · exact h2
  · exfalso
    rw [hj'] at h1
    have h5 : a = e * j := by exact_mod_cast h1
    exact ha (h5 ▸ (hI j hj).1)

-- If `P` is linked and `C` and `D` have a common letter whenever `P R = C D` with `D` nonempty and
-- `C` at least as long as `P`, then `P R` is linked.
private theorem linked_of_forall_cut {β : Prop} (n : ℕ) :
    ∀ (P R : List ℕ), R.length ≤ n → Linked β P →
      (∀ C D, P ++ R = C ++ D → P.length ≤ C.length → D ≠ [] → ∃ g ∈ C, g ∈ D) →
      Linked β (P ++ R) := by
  induction n with
  | zero =>
    intro P R hn hP _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), List.append_nil]
    exact hP
  | succ n ih =>
    intro P R hn hP h
    by_cases hR : R = []
    · rw [hR, List.append_nil]
      exact hP
    · obtain ⟨g, hg, hg'⟩ := h P R rfl le_rfl hR
      obtain ⟨B, R', rfl⟩ := List.append_of_mem hg'
      have h1 := ih (P ++ B ++ [g]) R' (by simp at hn; omega) (Linked.old B g hP hg) (by
        intro C D hCD hlen hD
        refine h C D (by simpa using hCD) ?_ hD
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega)
      simpa using h1

-- If `β` holds, `P` is linked, and `C` and `D` have a common letter whenever `P R = C y D`, where
-- `C` is at least as long as `P` and `y` is not a letter of `C` or `D`, then `P R` is linked.
private theorem linked_of_forall_letter {β : Prop} (hβ : β) (n : ℕ) :
    ∀ (P R : List ℕ), R.length ≤ n → Linked β P →
      (∀ C y D, P ++ R = C ++ y :: D → P.length ≤ C.length → y ∉ C → y ∉ D → ∃ g ∈ C, g ∈ D) →
      Linked β (P ++ R) := by
  induction n with
  | zero =>
    intro P R hn hP _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), List.append_nil]
    exact hP
  | succ n ih =>
    intro P R hn hP h
    cases R with
    | nil =>
      rw [List.append_nil]
      exact hP
    | cons y R =>
      by_cases hg : ∃ g ∈ P, g ∈ y :: R
      · obtain ⟨g, hg, hg'⟩ := hg
        obtain ⟨B, R', hR'⟩ := List.append_of_mem hg'
        rw [hR'] at hn h ⊢
        have h1 := ih (P ++ B ++ [g]) R' (by simp at hn; omega) (Linked.old B g hP hg) (by
          intro C y D hCD hlen hy hy'
          refine h C y D (by simpa using hCD) ?_ hy hy'
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega)
        simpa using h1
      · have hyR : y ∈ R := by
          by_contra hyR
          obtain ⟨g, hg1, hg2⟩ := h P y R rfl le_rfl
            (fun hy => hg ⟨y, hy, List.mem_cons_self⟩) hyR
          exact hg ⟨g, hg1, List.mem_cons_of_mem _ hg2⟩
        obtain ⟨B, R', rfl⟩ := List.append_of_mem hyR
        have h1 := ih (P ++ y :: B ++ [y]) R' (by simp at hn; omega) (Linked.new B y hβ hP) (by
          intro C y' D hCD hlen hy hy'
          refine h C y' D (by simpa using hCD) ?_ hy hy'
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega)
        simpa using h1

private theorem letter_or_linked_of_cut {β : Prop} {A : List ℕ} (hA : A ≠ [])
    (h : ∀ C D, A = C ++ D → C ≠ [] → D ≠ [] → ∃ g ∈ C, g ∈ D) :
    (∃ x, A = [x]) ∨ Linked β A := by
  obtain ⟨x, R, rfl⟩ := List.exists_cons_of_ne_nil hA
  by_cases hR : R = []
  · exact Or.inl ⟨x, by rw [hR]⟩
  · right
    obtain ⟨g, hg, hg'⟩ := h [x] R rfl (by simp) hR
    obtain rfl := List.mem_singleton.1 hg
    obtain ⟨B, R', rfl⟩ := List.append_of_mem hg'
    have := linked_of_forall_cut R'.length (g :: B ++ [g]) R' le_rfl (Linked.base g B) (β := β)
      (fun C D hCD hlen hD => h C D (by simpa using hCD) (by rintro rfl; simp at hlen) hD)
    simpa using this

private theorem linked_of_letter {β : Prop} (hβ : β) {A : List ℕ} (hA : A ≠ [])
    (h : ∀ C y D, A = C ++ y :: D → y ∉ C → y ∉ D → ∃ g ∈ C, g ∈ D) : Linked β A := by
  obtain ⟨x, R, rfl⟩ := List.exists_cons_of_ne_nil hA
  have hx : x ∈ R := by
    by_contra hx
    obtain ⟨g, hg, -⟩ := h [] x R rfl (by simp) hx
    exact absurd hg (by simp)
  obtain ⟨B, R', rfl⟩ := List.append_of_mem hx
  have := linked_of_forall_letter hβ R'.length (x :: B ++ [x]) R' le_rfl (Linked.base x B)
    (fun C y D hCD _ hy hy' => h C y D (by simpa using hCD) hy hy')
  simpa using this

-- `u = A B` and `v = A' B'`, where `A` is nonempty and shares no letter with `B`, `A` has the same
-- letters as `A'` and `B` the same letters as `B'`, and `A`, `A'` are the same single letter or
-- both linked.
def Step (β : Prop) (u v : List ℕ) : Prop :=
  ∃ A B A' B', u = A ++ B ∧ v = A' ++ B' ∧ A ≠ [] ∧ (∀ i, i ∈ A ↔ i ∈ A') ∧ (∀ i, i ∈ B ↔ i ∈ B') ∧
    (∀ i ∈ A, i ∉ B) ∧ ((∃ x, A = [x] ∧ A' = [x]) ∨ (Linked β A ∧ Linked β A'))

-- If `S` satisfies `DetectsCuts` and `x` is not a letter of `B`, then `x B` and a word that starts
-- with `x x` have different values after some idempotent at some assignment.
private theorem DetectsCuts.not_square (h : DetectsCuts S) {x : ℕ} {B R : List ℕ} (hx : x ∉ B) :
    ¬ EpsL S (x :: B) (x :: x :: R) := by
  intro huv
  obtain ⟨e, f, I, he, hf, hfe, hef, hI⟩ := h
  have h1 := huv e he fun j => if j = x then e * f else f
  have h2 : e * f * (e * f) ∈ I := by
    have := (hI _ (hI _ hfe).1).2.2.2
    simpa only [mul_assoc] using this
  have h3 : ∀ (R : List ℕ) (i : S), i ∈ I → ∃ j ∈ I,
      (i : WithOne S) * ev (fun j => if j = x then e * f else f) R = j := by
    intro R
    induction R with
    | nil => exact fun i hi => ⟨i, hi, by simp⟩
    | cons c R ih =>
      intro i hi
      by_cases hc : c = x
      · obtain ⟨j, hj, hj'⟩ := ih (i * (e * f)) (by
          rw [← mul_assoc]
          exact (hI _ (hI i hi).2.1).2.2.2)
        exact ⟨j, hj, by rw [← hj', ev_cons, ite_eq_left hc, WithOne.coe_mul i, mul_assoc]⟩
      · obtain ⟨j, hj, hj'⟩ := ih (i * f) (hI i hi).2.2.2
        exact ⟨j, hj, by rw [← hj', ev_cons, ite_eq_right hc, WithOne.coe_mul, mul_assoc]⟩
  obtain ⟨j, hj, hj'⟩ := h3 R _ h2
  have h4 : (e : WithOne S) * ((e * f : S) : WithOne S) = (e * f : S) := by
    rw [← WithOne.coe_mul, ← mul_assoc, he]
  rw [ev_cons, ite_eq_left rfl, ← mul_assoc, h4, mul_ev_eq (by rw [mul_assoc, hf])
    (fun i hi => ite_eq_right (by rintro rfl; exact hx hi)), ev_cons, ev_cons, ite_eq_left rfl,
    ← mul_assoc, h4, ← mul_assoc, ← WithOne.coe_mul, hj'] at h1
  have h5 : e * f = j := by exact_mod_cast h1
  exact hef (h5 ▸ hj)

-- If `S` satisfies `DetectsCuts` and `u`, `v` have the same value after every idempotent, with `u`
-- nonempty, then `Step β u v` holds.
theorem DetectsCuts.step (h : DetectsCuts S) (β : Prop) {u v : List ℕ} (huv : EpsL S u v)
    (hu : u ≠ []) : Step β u v := by
  classical
  have hmem := fun i => h.mem huv (i := i)
  have hmem' := fun i => h.mem huv.symm (i := i)
  have hex : ∃ k, 0 < k ∧ ∀ i ∈ u.take k, i ∉ u.drop k :=
    ⟨u.length, List.length_pos_iff.2 hu, by simp⟩
  set k := Nat.find hex with hk
  obtain ⟨hk0, hcut⟩ := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → (∀ i ∈ u.take m, i ∉ u.drop m) → k ≤ m :=
    fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  rw [← hk] at hk0 hcut
  set A := u.take k with hA
  set B := u.drop k with hB
  have huAB : u = A ++ B := (List.take_append_drop k u).symm
  have hkl : k ≤ u.length := hmin _ (List.length_pos_iff.2 hu) (by simp)
  have hA0 : A ≠ [] := by
    rw [hA, ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hu⟩
  -- the factors of `v`
  obtain ⟨A', B', hv, hAA, hBB⟩ : ∃ A' B', v = A' ++ B' ∧ (∀ i, i ∈ A ↔ i ∈ A') ∧
      ∀ i, i ∈ B ↔ i ∈ B' := by
    by_cases hB0 : B = []
    · refine ⟨v, [], by simp, fun i => ⟨fun hi => hmem i ?_, fun hi => ?_⟩, by simp [hB0]⟩
      · rw [huAB]; exact List.mem_append_left _ hi
      · have := hmem' i hi
        rw [huAB, hB0] at this
        simpa using this
    · exact h.cut (huAB ▸ huv) hB0 hcut
  have hA'B' : ∀ i ∈ A', i ∉ B' := fun i hi hi' => hcut i ((hAA i).2 hi) ((hBB i).2 hi')
  have hA0' : A' ≠ [] := by
    obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA0
    exact List.ne_nil_of_mem ((hAA x).1 (by rw [hx]; exact List.mem_cons_self))
  -- no proper cuts
  have h1 : ∀ C D, A = C ++ D → C ≠ [] → D ≠ [] → ∃ g ∈ C, g ∈ D := by
    intro C D hCD hC hD
    by_contra hg
    have h2 : u = C ++ (D ++ B) := by rw [huAB, hCD, List.append_assoc]
    have h3 := hmin C.length (List.length_pos_iff.2 hC) (by
      rw [h2, List.take_left, List.drop_left]
      intro i hi hi'
      rcases List.mem_append.1 hi' with hi' | hi'
      · exact hg ⟨i, hi, hi'⟩
      · exact hcut i (by rw [hCD]; exact List.mem_append_left _ hi) hi')
    have h4 : A.length = k := by rw [hA, List.length_take, min_eq_left hkl]
    rw [hCD, List.length_append] at h4
    have := List.length_pos_iff.2 hD
    omega
  have h1' : ∀ C D, A' = C ++ D → C ≠ [] → D ≠ [] → ∃ g ∈ C, g ∈ D := by
    intro C D hCD hC hD
    by_contra hg
    have h2 : v = C ++ (D ++ B') := by rw [hv, hCD, List.append_assoc]
    obtain ⟨C', D', hu', hCC, hDD⟩ := h.cut (h2 ▸ huv.symm) (by simp [hD]) (by
      intro i hi hi'
      rcases List.mem_append.1 hi' with hi' | hi'
      · exact hg ⟨i, hi, hi'⟩
      · exact hA'B' i (by rw [hCD]; exact List.mem_append_left _ hi) hi')
    obtain ⟨c, C₁, hc⟩ := List.exists_cons_of_ne_nil hC
    have hC' : C' ≠ [] := List.ne_nil_of_mem ((hCC c).1 (by rw [hc]; exact List.mem_cons_self))
    have h3 := hmin C'.length (List.length_pos_iff.2 hC') (by
      rw [hu', List.take_left, List.drop_left]
      intro i hi hi'
      rcases List.mem_append.1 ((hDD i).2 hi') with hi'' | hi''
      · exact hg ⟨i, (hCC i).2 hi, hi''⟩
      · exact hA'B' i (by rw [hCD]; exact List.mem_append_left _ ((hCC i).2 hi)) hi'')
    obtain ⟨d, D₁, hd⟩ := List.exists_cons_of_ne_nil hD
    have h4 : d ∈ A := (hAA d).2 (by rw [hCD, hd]; simp)
    have h5 : d ∈ C' := by
      have : A = C'.take k := by
        rw [hA, hu', List.take_append_of_le_length h3]
      rw [this] at h4
      exact List.mem_of_mem_take h4
    exact hg ⟨d, (hCC d).2 h5, by rw [hd]; exact List.mem_cons_self⟩
  refine ⟨A, B, A', B', huAB, hv, hA0, hAA, hBB, hcut, ?_⟩
  -- a single letter on one side
  have hsingle : ∀ {A A' B B' : List ℕ}, EpsL S (A ++ B) (A' ++ B') → (∀ i, i ∈ A ↔ i ∈ A') →
      (∀ i ∈ A, i ∉ B) → A' ≠ [] → ∀ x, A = [x] → A' = [x] := by
    intro A A' B B' huv hAA hcut hA0' x hx
    subst hx
    obtain ⟨y, R, rfl⟩ := List.exists_cons_of_ne_nil hA0'
    obtain rfl : y = x := List.mem_singleton.1 ((hAA y).2 List.mem_cons_self)
    cases R with
    | nil => rfl
    | cons z R =>
      obtain rfl : z = y := List.mem_singleton.1 ((hAA z).2 (by simp))
      exact absurd huv (h.not_square (hcut z (by simp)))
  rw [huAB, hv] at huv
  rcases letter_or_linked_of_cut hA0 h1 (β := β) with ⟨x, hx⟩ | hL
  · exact Or.inl ⟨x, hx, hsingle huv hAA hcut hA0' x hx⟩
  · rcases letter_or_linked_of_cut hA0' h1' (β := β) with ⟨x, hx⟩ | hL'
    · exact Or.inl ⟨x, hsingle huv.symm (fun i => (hAA i).symm) hA'B' hA0 x hx, hx⟩
    · exact Or.inr ⟨hL, hL'⟩

-- The word `u` has the form `C y D`, where `y` is not a letter of `C` or `D`, and `C` and `D` have
-- no letter in common.
private def CutLetter (u C : List ℕ) : Prop :=
  ∃ y D, u = C ++ y :: D ∧ y ∉ C ∧ y ∉ D ∧ ∀ i ∈ C, i ∉ D

-- If `β` holds, `S` satisfies `DetectsLetters` and `u`, `v` have the same value after every
-- idempotent, with `u` nonempty, then `Step β u v` holds.
theorem DetectsLetters.step (h : DetectsLetters S) {β : Prop} (hβ : β) {u v : List ℕ}
    (huv : EpsL S u v) (hu : u ≠ []) : Step β u v := by
  classical
  have hmem := fun i => h.mem huv (i := i)
  have hmem' := fun i => h.mem huv.symm (i := i)
  by_cases hex : ∃ k, CutLetter u (u.take k)
  · set k := Nat.find hex with hk
    obtain ⟨t, D, huD, htC, htD, hCD⟩ := Nat.find_spec hex
    have hmin : ∀ C, CutLetter u C → (∃ E, u = C ++ E) → k ≤ C.length := by
      rintro C hC ⟨E, hE⟩
      exact Nat.find_min' hex (by rw [hE, List.take_left, ← hE]; exact hC)
    rw [← hk] at huD htC hCD
    set A := u.take k with hA
    obtain ⟨A', D', hv, hAA, hDD⟩ := h.cut (huD ▸ huv) htC htD hCD
    by_cases hA0 : A = []
    · -- the first letter is cut off
      have hA0' : A' = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro i hi
        have := (hAA i).2 hi
        rw [hA0] at this
        exact absurd this (by simp)
      rw [hA0, List.nil_append] at huD
      rw [hA0', List.nil_append] at hv
      exact ⟨[t], D, [t], D', huD, hv, by simp, fun _ => Iff.rfl, hDD, by simpa using htD,
        Or.inl ⟨t, rfl, rfl⟩⟩
    · have hA0' : A' ≠ [] := by
        obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA0
        exact List.ne_nil_of_mem ((hAA x).1 (by rw [hx]; exact List.mem_cons_self))
      have hAB : ∀ i ∈ A, i ∉ t :: D := by
        intro i hi hi'
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact htC hi
        · exact hCD i hi hi'
      have hBB : ∀ i, i ∈ t :: D ↔ i ∈ t :: D' := by
        intro i
        rw [List.mem_cons, List.mem_cons, hDD]
      have hAB' : ∀ i ∈ A', i ∉ t :: D' := fun i hi hi' => hAB i ((hAA i).2 hi) ((hBB i).2 hi')
      refine ⟨A, t :: D, A', t :: D', huD, hv, hA0, hAA, hBB, hAB, Or.inr ⟨?_, ?_⟩⟩
      · refine linked_of_letter hβ hA0 fun C y E hCE hy hy' => ?_
        by_contra hg
        have h2 : u = C ++ y :: (E ++ t :: D) := by rw [huD, hCE]; simp
        have h3 := hmin C ⟨y, _, h2, hy, ?_, ?_⟩ ⟨_, h2⟩
        · have h4 := congrArg List.length hCE
          have h5 : A.length ≤ k := by rw [hA, List.length_take]; exact min_le_left _ _
          simp only [List.length_append, List.length_cons] at h4
          omega
        · intro h4
          rcases List.mem_append.1 h4 with h4 | h4
          · exact hy' h4
          · exact hAB y (by rw [hCE]; simp) h4
        · intro i hi h4
          rcases List.mem_append.1 h4 with h4 | h4
          · exact hg ⟨i, hi, h4⟩
          · exact hAB i (by rw [hCE]; simp [hi]) h4
      · refine linked_of_letter hβ hA0' fun C y E hCE hy hy' => ?_
        by_contra hg
        have h2 : v = C ++ y :: (E ++ t :: D') := by rw [hv, hCE]; simp
        have hyA : y ∈ A := (hAA y).2 (by rw [hCE]; simp)
        obtain ⟨C', E', hu', hCC, hEE⟩ := h.cut (h2 ▸ huv.symm) hy (by
          intro h4
          rcases List.mem_append.1 h4 with h4 | h4
          · exact hy' h4
          · exact hAB' y (by rw [hCE]; simp) h4) (by
          intro i hi h4
          rcases List.mem_append.1 h4 with h4 | h4
          · exact hg ⟨i, hi, h4⟩
          · exact hAB' i (by rw [hCE]; simp [hi]) h4)
        have h3 := hmin C' ⟨y, E', hu', fun h4 => hy ((hCC y).2 h4), fun h4 => by
          rcases List.mem_append.1 ((hEE y).2 h4) with h4 | h4
          · exact hy' h4
          · exact hAB y hyA ((hBB y).2 h4), fun i hi h4 => by
          rcases List.mem_append.1 ((hEE i).2 h4) with h5 | h5
          · exact hg ⟨i, (hCC i).2 hi, h5⟩
          · exact hAB' i (by rw [hCE]; simp [(hCC i).2 hi]) h5⟩ ⟨_, hu'⟩
        have h5 : y ∈ C' := by
          have : A = C'.take k := by
            rw [hA, hu', List.take_append_of_le_length h3]
          rw [this] at hyA
          exact List.mem_of_mem_take hyA
        exact hy ((hCC y).2 h5)
  · -- no letter is cut off
    have hv : v ≠ [] := by
      obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hu
      exact List.ne_nil_of_mem (hmem x (by rw [hx]; exact List.mem_cons_self))
    refine ⟨u, [], v, [], by simp, by simp, hu, fun i => ⟨hmem i, hmem' i⟩, by simp, by simp,
      Or.inr ⟨?_, ?_⟩⟩
    · refine linked_of_letter hβ hu fun C y E hCE hy hy' => ?_
      by_contra hg
      refine hex ⟨C.length, ?_⟩
      have : u.take C.length = C := by rw [hCE, List.take_left]
      rw [this]
      exact ⟨y, E, hCE, hy, hy', fun i hi h4 => hg ⟨i, hi, h4⟩⟩
    · refine linked_of_letter hβ hv fun C y E hCE hy hy' => ?_
      by_contra hg
      obtain ⟨C', E', hu', hCC, hEE⟩ := h.cut (hCE ▸ huv.symm) hy hy' fun i hi h4 => hg ⟨i, hi, h4⟩
      refine hex ⟨C'.length, ?_⟩
      have : u.take C'.length = C' := by rw [hu', List.take_left]
      rw [this]
      exact ⟨y, E', hu', fun h4 => hy ((hCC y).2 h4), fun h4 => hy' ((hEE y).2 h4),
        fun i hi h4 => hg ⟨i, (hCC i).2 hi, (hEE i).2 h4⟩⟩

end MathlibExt.Algebra.SemigroupIdentities.Internal
