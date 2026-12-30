/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.RunsBasis

/-!
# Labellings of the ends of letters

Each letter `x` has a left end, coded by `2 * x`, and a right end, coded by `2 * x + 1`. A word
identifies the ends that meet inside it. If a semigroup satisfies `DetectsMatch`, then the two sides
of each of its identities identify the same ends.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- Whenever `c d` is a factor of `w`, the labelling `χ` agrees on the right end `2 c + 1` of `c` and
-- the left end `2 d` of `d`.
def Compat (χ : ℕ → Bool) (w : List ℕ) : Prop :=
  w.IsChain fun c d => χ (2 * c + 1) = χ (2 * d)

-- The ends `a` and `b` have the same label in every labelling that is compatible with `w`.
def Same (w : List ℕ) (a b : ℕ) : Prop := ∀ χ, Compat χ w → χ a = χ b

-- The relation `Same w` is reflexive.
theorem Same.refl (w : List ℕ) (a : ℕ) : Same w a a := fun _ _ => rfl

-- The relation `Same w` is symmetric.
theorem Same.symm {w : List ℕ} {a b : ℕ} (h : Same w a b) : Same w b a := fun χ hχ => (h χ hχ).symm

-- The relation `Same w` is transitive.
theorem Same.trans {w : List ℕ} {a b c : ℕ} (h : Same w a b) (h' : Same w b c) : Same w a c :=
  fun χ hχ => (h χ hχ).trans (h' χ hχ)

-- If `c d` is a factor of `w`, then the right end of `c` and the left end of `d` have the same
-- label in every labelling that is compatible with `w`.
theorem Same.of_infix {w : List ℕ} {c d : ℕ} (h : [c, d] <:+: w) : Same w (2 * c + 1) (2 * d) :=
  fun _ hχ => (List.isChain_cons_cons.1 (hχ.infix h)).1

-- There are a zero `z` and four distinct elements `e i j ≠ z` that multiply like matrix units:
-- `e i j * e k l` is `e i l` if `j = k`, and `z` otherwise.
def DetectsMatch (S : Type) [Semigroup S] : Prop :=
  ∃ (z : S) (e : Bool → Bool → S), (∀ s, z * s = z ∧ s * z = z) ∧
    (∀ i j k l, e i j * e k l = if j = k then e i l else z) ∧ (∀ i j, e i j ≠ z) ∧
      ∀ i j k l, e i j = e k l → i = k ∧ j = l

private theorem ev_match {z : S} {e : Bool → Bool → S} (hz : ∀ s, z * s = z ∧ s * z = z)
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else z) (χ : ℕ → Bool) (w : List ℕ) :
    ∀ x b, (x :: w).getLast? = some b →
      (Compat χ (x :: w) → ev (fun x => e (χ (2 * x)) (χ (2 * x + 1))) (x :: w) =
        e (χ (2 * x)) (χ (2 * b + 1))) ∧
      (¬ Compat χ (x :: w) → ev (fun x => e (χ (2 * x)) (χ (2 * x + 1))) (x :: w) = z) := by
  induction w with
  | nil =>
    intro x b hb
    obtain rfl : x = b := by simpa using hb
    exact ⟨fun _ => by simp, fun h => absurd (List.IsChain.singleton x) h⟩
  | cons y w ih =>
    intro x b hb
    rw [List.getLast?_cons_cons] at hb
    obtain ⟨h1, h2⟩ := ih y b hb
    have hc : Compat χ (x :: y :: w) ↔ χ (2 * x + 1) = χ (2 * y) ∧ Compat χ (y :: w) :=
      List.isChain_cons_cons
    rw [hc]
    constructor
    · rintro ⟨h3, h4⟩
      rw [ev_cons, h1 h4, ← WithOne.coe_mul, he, ite_eq_left h3]
    · intro h3
      by_cases h4 : Compat χ (y :: w)
      · have h5 : ¬ χ (2 * x + 1) = χ (2 * y) := fun h => h3 ⟨h, h4⟩
        rw [ev_cons, h1 h4, ← WithOne.coe_mul, he, ite_eq_right h5]
      · rw [ev_cons, h2 h4, ← WithOne.coe_mul, (hz _).2]

-- If `S` satisfies `DetectsMatch` and the labelling `χ` is compatible with the side `u` of an
-- identity `u = v` of `S`, then `χ` is also compatible with `v`. If moreover both sides are
-- nonempty, then `χ` agrees on the left ends of their first letters and on the right ends of their
-- last letters.
theorem DetectsMatch.compat (h : DetectsMatch S) {u v : List ℕ} (hS : Sat S u v) {χ : ℕ → Bool}
    (hχ : Compat χ u) : Compat χ v ∧ ∀ a a' b b', u.head? = some a → v.head? = some a' →
      u.getLast? = some b → v.getLast? = some b' →
        χ (2 * a) = χ (2 * a') ∧ χ (2 * b + 1) = χ (2 * b' + 1) := by
  obtain ⟨z, e, hz, he, hne, hinj⟩ := h
  have : Nonempty S := ⟨z⟩
  cases u with
  | nil =>
    rw [(Sat.nil_iff hS).1 rfl]
    exact ⟨hχ, fun a a' b b' h => by simp at h⟩
  | cons x u =>
    cases v with
    | nil => exact absurd ((Sat.nil_iff hS).2 rfl) (by simp)
    | cons y v =>
      have hu := List.getLast?_eq_some_getLast (List.cons_ne_nil x u)
      have hv := List.getLast?_eq_some_getLast (List.cons_ne_nil y v)
      have h1 := (ev_match hz he χ u x _ hu).1 hχ
      have h2 := ev_match hz he χ v y _ hv
      have h3 := hS fun x => e (χ (2 * x)) (χ (2 * x + 1))
      rw [h1] at h3
      have h4 : Compat χ (y :: v) := by
        by_contra h4
        rw [h2.2 h4] at h3
        exact hne _ _ (WithOne.coe_injective h3)
      refine ⟨h4, fun a a' b b' ha ha' hb hb' => ?_⟩
      rw [h2.1 h4] at h3
      obtain ⟨h5, h6⟩ := hinj _ _ _ _ (WithOne.coe_injective h3)
      obtain rfl : x = a := by simpa using ha
      obtain rfl : y = a' := by simpa using ha'
      rw [hu, Option.some.injEq] at hb
      rw [hv, Option.some.injEq] at hb'
      rw [← hb, ← hb']
      exact ⟨h5, h6⟩

-- If `S` satisfies `DetectsMatch`, then the relations `Same u` and `Same v` agree for each identity
-- `u = v` of `S`.
theorem DetectsMatch.same_iff (h : DetectsMatch S) {u v : List ℕ} (hS : Sat S u v) (a b : ℕ) :
    Same u a b ↔ Same v a b :=
  ⟨fun h1 χ hχ => h1 χ (h.compat (Sat.symm hS) hχ).1, fun h1 χ hχ => h1 χ (h.compat hS hχ).1⟩

-- If `S` satisfies `DetectsMatch`, then the two sides of an identity of `S` have the same letters.
theorem DetectsMatch.mem_iff (h : DetectsMatch S) {u v : List ℕ} (hS : Sat S u v) (x : ℕ) :
    x ∈ u ↔ x ∈ v := by
  obtain ⟨z, e, hz, he, hne, -⟩ := h
  have hee : e true true * e true true = e true true := by rw [he, ite_eq_left rfl]
  have key : ∀ {u v : List ℕ}, Sat S u v → x ∈ u → x ∈ v := by
    intro u v hS hx
    by_contra hv
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    have h1 := hS fun j => if j = x then z else e true true
    obtain ⟨p, hp⟩ := exists_mul_coe (ev (fun j => if j = x then z else e true true) A) z
    obtain ⟨q, hq⟩ := exists_coe_mul z (ev (fun j => if j = x then z else e true true) B)
    have h2 : ev (fun j => if j = x then z else e true true) (A ++ x :: B) = z := by
      have h3 : p = z := by
        have := congrArg (· * (z : WithOne S)) hp
        simp only [mul_assoc, ← WithOne.coe_mul, (hz _).2] at this
        rw [hp] at this
        exact WithOne.coe_injective this
      have h4 : q = z := by
        have := congrArg ((z : WithOne S) * ·) hq
        simp only [← mul_assoc, ← WithOne.coe_mul, (hz _).1] at this
        rw [hq] at this
        exact WithOne.coe_injective this
      rw [ev_append, ev_cons, ite_eq_left rfl, ← mul_assoc, hp, h3, hq, h4]
    rw [h2] at h1
    rcases ev_eq_one_or hee (x := fun j => if j = x then z else e true true) (w := v) fun j hj =>
      ite_eq_right (by rintro rfl; exact hv hj) with h | h <;> rw [h] at h1
    · exact WithOne.coe_ne_one h1
    · exact hne _ _ (WithOne.coe_injective h1).symm
  exact ⟨key hS, key (Sat.symm hS)⟩

/-! ### Replacing letters by words -/

-- If all words `ψ c` are nonempty, then the first letter of `w.flatMap ψ` is the first letter of
-- `ψ c`, where `c` is the first letter of `w`; if `w` is empty, then `w.flatMap ψ` has no first
-- letter.
theorem head?_flatMap_of_ne_nil {ψ : ℕ → List ℕ} (hψ : ∀ c, ψ c ≠ []) (w : List ℕ) :
    (w.flatMap ψ).head? = w.head?.bind fun c => (ψ c).head? := by
  rw [List.head?_flatMap]
  cases w with
  | nil => rfl
  | cons c w => simp [List.head?_eq_some_head (hψ c)]

-- If all words `ψ c` are nonempty, then the last letter of `w.flatMap ψ` is the last letter of
-- `ψ c`, where `c` is the last letter of `w`; if `w` is empty, then `w.flatMap ψ` has no last
-- letter.
theorem getLast?_flatMap_of_ne_nil {ψ : ℕ → List ℕ} (hψ : ∀ c, ψ c ≠ []) (w : List ℕ) :
    (w.flatMap ψ).getLast? = w.getLast?.bind fun c => (ψ c).getLast? := by
  rw [List.getLast?_flatMap, ← List.head?_reverse]
  cases w.reverse with
  | nil => rfl
  | cons c w => simp [List.getLast?_eq_some_getLast (hψ c)]

-- If all words `ψ c` are nonempty, then `x y` is a factor of `w.flatMap ψ` if and only if it is a
-- factor of `ψ c` for some letter `c` of `w`, or `x` is the last letter of `ψ c` and `y` the first
-- letter of `ψ d` for some factor `c d` of `w`.
theorem pair_infix_flatMap_iff {ψ : ℕ → List ℕ} (hψ : ∀ c, ψ c ≠ []) {w : List ℕ} {x y : ℕ} :
    [x, y] <:+: w.flatMap ψ ↔ (∃ c ∈ w, [x, y] <:+: ψ c) ∨
      ∃ c d, [c, d] <:+: w ∧ (ψ c).getLast? = some x ∧ (ψ d).head? = some y := by
  induction w with
  | nil =>
    constructor
    · rintro ⟨A, B, h⟩
      simp at h
    · rintro (⟨c, hc, -⟩ | ⟨c, d, ⟨A, B, h⟩, -⟩)
      · simp at hc
      · simp at h
  | cons e w ih =>
    rw [List.flatMap_cons]
    constructor
    · intro h
      rcases pair_infix_append_iff.1 h with h | h | ⟨h1, h2⟩
      · exact Or.inl ⟨e, List.mem_cons_self, h⟩
      · rcases ih.1 h with ⟨c, hc, h⟩ | ⟨c, d, h, h'⟩
        · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, h⟩
        · exact Or.inr ⟨c, d, h.trans (List.suffix_append [e] _).isInfix, h'⟩
      · rw [head?_flatMap_of_ne_nil hψ] at h2
        cases w with
        | nil => simp at h2
        | cons d w => exact Or.inr ⟨e, d, ⟨[], w, rfl⟩, h1, by simpa using h2⟩
    · rintro (⟨c, hc, h⟩ | ⟨c, d, h, h1, h2⟩)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact h.trans (List.prefix_append _ _).isInfix
        · exact (ih.2 (Or.inl ⟨c, hc, h⟩)).trans (List.suffix_append _ _).isInfix
      · rcases pair_infix_cons_iff.1 h with ⟨rfl, h3⟩ | h3
        · refine pair_infix_append_iff.2 (Or.inr (Or.inr ⟨h1, ?_⟩))
          rw [head?_flatMap_of_ne_nil hψ, h3]
          simpa using h2
        · exact (ih.2 (Or.inr ⟨c, d, h3, h1, h2⟩)).trans (List.suffix_append _ _).isInfix

-- In a semigroup that satisfies `LoopLaws`, the words `w.flatMap ψ` and `w.flatMap ψ'` have the
-- same value under the following conditions: all words `ψ c` and `ψ' c` start and end with `c`; for
-- `c` in `w`, each factor of length two of `ψ c` is a factor of `w` or of `ψ' d` for some letter
-- `d` of `w`, and each factor of length two of `ψ' c` is a factor of `w` or of `ψ d` for some
-- letter `d` of `w`.
theorem LoopLaws.ev_flatMap_eq (h : LoopLaws T) (t : ℕ → T) {ψ ψ' : ℕ → List ℕ} {w : List ℕ}
    (hψ : ∀ c, (ψ c).head? = some c ∧ (ψ c).getLast? = some c)
    (hψ' : ∀ c, (ψ' c).head? = some c ∧ (ψ' c).getLast? = some c)
    (h1 : ∀ c ∈ w, ∀ x y, [x, y] <:+: ψ c → [x, y] <:+: w ∨ ∃ d ∈ w, [x, y] <:+: ψ' d)
    (h2 : ∀ c ∈ w, ∀ x y, [x, y] <:+: ψ' c → [x, y] <:+: w ∨ ∃ d ∈ w, [x, y] <:+: ψ d) :
    ev t (w.flatMap ψ) = ev t (w.flatMap ψ') := by
  have hne : ∀ {ψ : ℕ → List ℕ}, (∀ c, (ψ c).head? = some c ∧ (ψ c).getLast? = some c) →
      ∀ c, ψ c ≠ [] := by
    intro ψ hψ c hc
    have := (hψ c).1
    rw [hc] at this
    simp at this
  have hfac : ∀ {ψ : ℕ → List ℕ}, (∀ c, (ψ c).head? = some c ∧ (ψ c).getLast? = some c) →
      ∀ x y, [x, y] <:+: w.flatMap ψ ↔ (∃ c ∈ w, [x, y] <:+: ψ c) ∨ [x, y] <:+: w := by
    intro ψ hψ x y
    rw [pair_infix_flatMap_iff (hne hψ)]
    refine or_congr_right ⟨?_, fun hF => ⟨x, y, hF, (hψ x).2, (hψ y).1⟩⟩
    rintro ⟨c, d, hF, h3, h4⟩
    rw [(hψ c).2, Option.some.injEq] at h3
    rw [(hψ d).1, Option.some.injEq] at h4
    rwa [← h3, ← h4]
  refine h.ev_eq t _ _ _ le_rfl ?_ ?_ fun x y => ?_
  · rw [head?_flatMap_of_ne_nil (hne hψ), head?_flatMap_of_ne_nil (hne hψ')]
    simp [hψ, hψ']
  · rw [getLast?_flatMap_of_ne_nil (hne hψ), getLast?_flatMap_of_ne_nil (hne hψ')]
    simp [hψ, hψ']
  · rw [hfac hψ, hfac hψ']
    constructor
    · rintro (⟨c, hc, h3⟩ | h3)
      · exact (h1 c hc x y h3).symm
      · exact Or.inr h3
    · rintro (⟨c, hc, h3⟩ | h3)
      · exact (h2 c hc x y h3).symm
      · exact Or.inr h3

end MathlibExt.Algebra.SemigroupIdentities.Internal
