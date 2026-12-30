/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic

/-!
# Monoids whose identities are decided by pairs of letters

A monoid that satisfies `TwoLetterLaws` has a basis of identities in few letters. In such a monoid
the middle one or the last one of three equal letters can be left out, and the unit, `s` and `s * s`
are distinct for some `s`. Moreover, certain pairs of words in two letters with the same values show
that these letters commute in all contexts of the same kind.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The law `p a b q = p b a q` for all `p` that have the form `c a d` if `f₁` is true and the form
-- `c b d` if `f₂` is true, and all `q` that have the form `c a d` if `f₃` is true and the form
-- `c b d` if `f₄` is true.
def LawF (S : Type) [Semigroup S] (f₁ f₂ f₃ f₄ : Bool) : Prop :=
  ∀ a b p q : S, (f₁ = true → ∃ c d, p = c * a * d) → (f₂ = true → ∃ c d, p = c * b * d) →
    (f₃ = true → ∃ c d, q = c * a * d) → (f₄ = true → ∃ c d, q = c * b * d) →
      p * a * b * q = p * b * a * q

-- The law `x a x b x = x a b x`: the middle one of three equal letters can be left out.
def DropsMiddle (S : Type) [Semigroup S] : Prop :=
  ∀ (x : S) (a b : WithOne S), (x : WithOne S) * a * x * b * x = x * a * b * x

-- The law `x a x b x = x a x b`: the last one of three equal letters can be left out.
def DropsLast (S : Type) [Semigroup S] : Prop :=
  ∀ (x : S) (a b : WithOne S), (x : WithOne S) * a * x * b * x = x * a * x * b

-- The conditions that `o` is a unit, that `DropsMiddle` or `DropsLast` holds, that `o`, `s` and
-- `s * s` are distinct for some `s`, and that certain pairs of words in two letters with the same
-- values give instances of the law `LawF`.
structure TwoLetterLaws (S : Type) [Semigroup S] (o : S) : Prop where
  -- The element `o` is a unit.
  unit : ∀ a : S, o * a = a ∧ a * o = a
  -- The law `DropsMiddle` or the law `DropsLast` holds.
  drops : DropsMiddle S ∨ DropsLast S
  -- For some `s` the elements `o`, `s` and `s * s` are distinct.
  counts : ∃ s : S, s ≠ o ∧ s * s ≠ o ∧ s * s ≠ s
  -- If `π₁ true ρ₁` and `π false true ρ` contain each letter at most twice and have the same
  -- values, and `π` contains `true` as often as `π₁` and `false` at least as often, then `LawF`
  -- holds with the flags that tell whether `false` and `true` occur in `π` and in `ρ`.
  swaps : ∀ π₁ ρ₁ π ρ : List Bool,
    (∀ c, (π₁ ++ true :: ρ₁).count c ≤ 2) → (∀ c, (π ++ false :: true :: ρ).count c ≤ 2) →
    π₁.count true = π.count true → π₁.count false ≤ π.count false →
    (∀ z : Bool → S, value o z (π₁ ++ true :: ρ₁) = value o z (π ++ false :: true :: ρ)) →
      LawF S (false ∈ π) (true ∈ π) (false ∈ ρ) (true ∈ ρ)

private theorem letters_lt {A B : List ℕ} (hA : ∀ i ∈ A, i < 3) (hB : ∀ i ∈ B, i < 3) :
    ∀ i ∈ 0 :: A ++ 0 :: B ++ [0], i < 3 := by
  intro i hi
  simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hi
  rcases hi with rfl | hi | rfl | hi | rfl
  · omega
  · exact hA i hi
  · omega
  · exact hB i hi
  · omega

-- The law `x a x b x = x a b x` passes from `S` to `T` if `T` satisfies the identities of `S` in
-- three letters.
theorem DropsMiddle.of_follows (h : DropsMiddle S) (hT : Follows 3 S T) : DropsMiddle T := by
  intro x a b
  obtain ⟨t, A, B, rfl, rfl, rfl, ht⟩ := Follows.sat_slots hT (fun A B => 0 :: A ++ 0 :: B ++ [0])
    (fun A B => 0 :: A ++ B ++ [0]) (fun _ _ => letters_lt) (by
      intro A B hA hB i hi
      simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hi
      rcases hi with rfl | hi | hi | rfl
      · omega
      · exact hA i hi
      · exact hB i hi
      · omega)
    (fun A B z => by simpa [mul_assoc] using h (z 0) (ev z A) (ev z B)) x a b
  simpa [mul_assoc] using ht

private theorem DropsLast.of_follows (h : DropsLast S) (hT : Follows 3 S T) : DropsLast T := by
  intro x a b
  obtain ⟨t, A, B, rfl, rfl, rfl, ht⟩ := Follows.sat_slots hT (fun A B => 0 :: A ++ 0 :: B ++ [0])
    (fun A B => 0 :: A ++ 0 :: B) (fun _ _ => letters_lt) (by
      intro A B hA hB i hi
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hi
      rcases hi with rfl | hi | rfl | hi
      · omega
      · exact hA i hi
      · omega
      · exact hB i hi)
    (fun A B z => by simpa [mul_assoc] using h (z 0) (ev z A) (ev z B)) x a b
  simpa [mul_assoc] using ht

-- A word in which `i` occurs at least three times has the form `A i B i C i D`.
private theorem exists_three {i : ℕ} {w : List ℕ} (h : 3 ≤ w.count i) :
    ∃ A B C D, w = A ++ i :: B ++ i :: C ++ i :: D := by
  obtain ⟨A, E, rfl, hA⟩ :=
    List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega : 0 < w.count i))
  have h1 : 2 ≤ E.count i := by
    simp [List.count_append, List.count_eq_zero.2 hA] at h
    omega
  obtain ⟨B, C, D, rfl⟩ := exists_append_of_two_le_count h1
  exact ⟨A, B, C, D, by simp⟩

-- If each word that contains a letter at least three times has the same values in `S` and in `T` as
-- some shorter word, then every word has the same values in `S` and in `T` as some word that
-- contains each letter at most twice.
private theorem exists_reduced (step : ∀ (A B C D : List ℕ) (i : ℕ), ∃ w' : List ℕ,
      w'.length < (A ++ i :: B ++ i :: C ++ i :: D).length ∧
        (∀ z : ℕ → S, ev z (A ++ i :: B ++ i :: C ++ i :: D) = ev z w') ∧
          ∀ t : ℕ → T, ev t (A ++ i :: B ++ i :: C ++ i :: D) = ev t w') (n : ℕ) :
    ∀ w : List ℕ, w.length ≤ n → ∃ w' : List ℕ, (∀ i, w'.count i ≤ 2) ∧
      (∀ z : ℕ → S, ev z w = ev z w') ∧ ∀ t : ℕ → T, ev t w = ev t w' := by
  induction n with
  | zero =>
    intro w hw
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact ⟨[], by simp, fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    intro w hw
    by_cases h : ∀ i, w.count i ≤ 2
    · exact ⟨w, h, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h
      obtain ⟨A, B, C, D, rfl⟩ := exists_three (i := i) (w := w) (by omega)
      obtain ⟨w', hl, hS, hT⟩ := step A B C D i
      obtain ⟨w'', h1, h2, h3⟩ := ih w' (by omega)
      exact ⟨w'', h1, fun z => (hS z).trans (h2 z), fun t => (hT t).trans (h3 t)⟩

private theorem exists_reduced_middle (hS : DropsMiddle S) (hT : DropsMiddle T) (w : List ℕ) :
    ∃ w' : List ℕ, (∀ i, w'.count i ≤ 2) ∧ (∀ z : ℕ → S, ev z w = ev z w') ∧
      ∀ t : ℕ → T, ev t w = ev t w' := by
  refine exists_reduced (fun A B C D i => ⟨A ++ i :: B ++ C ++ i :: D, by simp, fun z => ?_,
    fun t => ?_⟩) w.length w le_rfl
  · have := congrArg (ev z A * · * ev z D) (hS (z i) (ev z B) (ev z C))
    simpa [mul_assoc] using this
  · have := congrArg (ev t A * · * ev t D) (hT (t i) (ev t B) (ev t C))
    simpa [mul_assoc] using this

private theorem exists_reduced_last (hS : DropsLast S) (hT : DropsLast T) (w : List ℕ) :
    ∃ w' : List ℕ, (∀ i, w'.count i ≤ 2) ∧ (∀ z : ℕ → S, ev z w = ev z w') ∧
      ∀ t : ℕ → T, ev t w = ev t w' := by
  refine exists_reduced (fun A B C D i => ⟨A ++ i :: B ++ i :: C ++ D, by simp, fun z => ?_,
    fun t => ?_⟩) w.length w le_rfl
  · have := congrArg (ev z A * · * ev z D) (hS (z i) (ev z B) (ev z C))
    simpa [mul_assoc] using this
  · have := congrArg (ev t A * · * ev t D) (hT (t i) (ev t B) (ev t C))
    simpa [mul_assoc] using this

/-! ### Restriction to two letters -/

-- Keep the letters `i` and `j`, encoding `j` as `true` and every other retained letter as `false`.
private def restrict (i j : ℕ) (w : List ℕ) : List Bool :=
  (w.filter fun k => decide (k = i ∨ k = j)).map fun k => decide (k = j)

private theorem restrict_append (i j : ℕ) (u v : List ℕ) :
    restrict i j (u ++ v) = restrict i j u ++ restrict i j v := by
  simp [restrict]

private theorem restrict_cons_left {i j : ℕ} (hij : i ≠ j) (w : List ℕ) :
    restrict i j (i :: w) = false :: restrict i j w := by
  simp [restrict, hij]

private theorem restrict_cons_right (i j : ℕ) (w : List ℕ) :
    restrict i j (j :: w) = true :: restrict i j w := by
  simp [restrict]

private theorem restrict_cons_of_ne {i j k : ℕ} (hi : k ≠ i) (hj : k ≠ j) (w : List ℕ) :
    restrict i j (k :: w) = restrict i j w := by
  simp [restrict, hi, hj]

private theorem count_restrict {i j : ℕ} (hij : i ≠ j) (w : List ℕ) :
    (restrict i j w).count false = w.count i ∧ (restrict i j w).count true = w.count j := by
  induction w with
  | nil => simp [restrict]
  | cons k w ih =>
    by_cases hi : k = i
    · subst hi
      rw [restrict_cons_left hij]
      simp [ih.1, ih.2, hij]
    · by_cases hj : k = j
      · subst hj
        rw [restrict_cons_right]
        simp [ih.1, ih.2, hi]
      · rw [restrict_cons_of_ne hi hj]
        simp [ih.1, ih.2, hi, hj]

-- Let `o` be a unit and `i ≠ j`. If all letters other than `i` and `j` are read as `o`, then the
-- value of `w`, multiplied by `o` on the right, is that of the word that `w` leaves on `i` and `j`.
private theorem ev_restrict {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a) {i j : ℕ} (hij : i ≠ j)
    (z : Bool → S) (w : List ℕ) :
    ev (fun k => if k = i then z false else if k = j then z true else o) w * (o : WithOne S) =
      value o z (restrict i j w) := by
  rw [ev_mul_unit_eq_value, value_filter (z' := fun k => z (decide (k = j)))
    (p := fun k => decide (k = i ∨ k = j)) ho (fun k hk => ?_) fun k hk => ?_, value, value,
    restrict, List.foldr_map]
  · simp only [decide_eq_false_iff_not, not_or] at hk
    rw [ite_eq_right hk.1, ite_eq_right hk.2]
  · by_cases hi : k = i
    · simp [hi, hij]
    · have hj : k = j := by simpa [hi] using hk
      simp [hj, Ne.symm hij]

private theorem exists_factor {o : S} (z : ℕ → S) {P : List ℕ} {i : ℕ} (hi : i ∈ P) {p : S}
    (hp : (o : WithOne S) * ev z P * o = p) : ∃ c d, p = c * z i * d := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
  obtain ⟨c, hc⟩ := exists_coe_mul o (ev z A)
  obtain ⟨d, hd⟩ := exists_mul_coe (ev z B) o
  refine ⟨c, d, WithOne.coe_injective ?_⟩
  rw [← hp, WithOne.coe_mul, WithOne.coe_mul, ← hc, ← hd]
  simp [mul_assoc]

-- If the law `LawF` with the flags `f₁, …, f₄` holds in a semigroup with a unit, then neighbouring
-- letters `i` and `j` between `P` and `Q` can be exchanged, provided that `P` and `Q` contain the
-- letters that the flags ask for.
private theorem LawF.swap {f₁ f₂ f₃ f₄ : Bool} (h : LawF S f₁ f₂ f₃ f₄) {o : S}
    (ho : ∀ a : S, o * a = a ∧ a * o = a) (z : ℕ → S) {P Q : List ℕ} {i j : ℕ}
    (h₁ : f₁ = true → i ∈ P) (h₂ : f₂ = true → j ∈ P) (h₃ : f₃ = true → i ∈ Q)
    (h₄ : f₄ = true → j ∈ Q) : ev z (P ++ i :: j :: Q) = ev z (P ++ j :: i :: Q) := by
  obtain ⟨p', hp'⟩ := exists_coe_mul o (ev z P)
  obtain ⟨p, hp⟩ := exists_mul_coe ((o : WithOne S) * ev z P) o
  obtain ⟨q', hq'⟩ := exists_coe_mul o (ev z Q)
  obtain ⟨q, hq⟩ := exists_mul_coe ((o : WithOne S) * ev z Q) o
  have h5 := h (z i) (z j) p q (fun hf => exists_factor z (h₁ hf) hp)
    (fun hf => exists_factor z (h₂ hf) hp) (fun hf => exists_factor z (h₃ hf) hq)
    (fun hf => exists_factor z (h₄ hf) hq)
  have hoo : ∀ a : S, (o : WithOne S) * a = a ∧ (a : WithOne S) * o = a := fun a =>
    ⟨by rw [← WithOne.coe_mul, (ho a).1], by rw [← WithOne.coe_mul, (ho a).2]⟩
  have key : ∀ a b : S, ev z P * a * b * ev z Q = (p * a * b * q : S) := by
    intro a b
    rw [WithOne.coe_mul, WithOne.coe_mul, WithOne.coe_mul, ← hp, ← hq]
    obtain ⟨c, hc⟩ := exists_mul_coe (ev z P) a
    obtain ⟨d, hd⟩ := exists_coe_mul b (ev z Q)
    calc ev z P * a * b * ev z Q = c * d := by rw [hc, mul_assoc, hd]
      _ = (o * c) * (d * o) := by rw [(hoo c).1, (hoo d).2]
      _ = o * (ev z P * (o * a)) * ((b * o) * ev z Q * o) := by
          rw [← hc, ← hd, (hoo a).1, (hoo b).2]
      _ = _ := by simp only [mul_assoc]
  have h6 := key (z i) (z j)
  have h7 := key (z j) (z i)
  rw [h5] at h6
  simp only [ev_append, ev_cons, ← mul_assoc]
  rw [h6, h7]

-- Given an assignment `t` and `d ≠ x`, there are a word `Q` over `0`, `1`, `k`, `k + 1`, `k + 2`
-- and values `a`, `b`, `c` such that `Q` contains `0` if `P` contains `d` and `1` if `P` contains
-- `x`, and every assignment of these five indices to `t d`, `t x`, `a`, `b`, `c` respectively gives
-- `Q` the value of `P` at `t`.
private theorem exists_short (t : ℕ → T) (P : List ℕ) {d x : ℕ} (hdx : d ≠ x) (k : ℕ) :
    ∃ (Q : List ℕ) (a b c : T), (∀ i ∈ Q, i = 0 ∨ i = 1 ∨ i = k ∨ i = k + 1 ∨ i = k + 2) ∧
      (d ∈ P → 0 ∈ Q) ∧ (x ∈ P → 1 ∈ Q) ∧ ∀ t' : ℕ → T, t' 0 = t d → t' 1 = t x → t' k = a →
        t' (k + 1) = b → t' (k + 2) = c → ev t' Q = ev t P := by
  have two : ∀ (i j m n : ℕ) (A B C : List ℕ), P = A ++ i :: B ++ j :: C →
      ∃ (Q : List ℕ) (a b c : T),
        (∀ l ∈ Q, l = m ∨ l = n ∨ l = k ∨ l = k + 1 ∨ l = k + 2) ∧ m ∈ Q ∧ n ∈ Q ∧
          ∀ t' : ℕ → T, t' m = t i → t' n = t j → t' k = a → t' (k + 1) = b → t' (k + 2) = c →
            ev t' Q = ev t P := by
    intro i j m n A B C hP
    obtain ⟨A', a, hA, ha⟩ := exists_slot (ev t A) (t i) k
    obtain ⟨B', b, hB, hb⟩ := exists_slot (ev t B) (t i) (k + 1)
    obtain ⟨C', c, hC, hc⟩ := exists_slot (ev t C) (t i) (k + 2)
    refine ⟨A' ++ m :: B' ++ n :: C', a, b, c, ?_, by simp, by simp, ?_⟩
    · intro l hl
      simp only [List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hl
      rcases hl with hl | hl | hl | hl | hl
      · exact Or.inr (Or.inr (Or.inl (hA l hl)))
      · exact Or.inl hl
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hB l hl))))
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hC l hl))))
    · intro t' h1 h2 h3 h4 h5
      rw [hP]
      simp only [ev_append, ev_cons, h1, h2, ha t' h3, hb t' h4, hc t' h5]
  have one : ∀ (i m : ℕ) (A B : List ℕ), P = A ++ i :: B → ∃ (Q : List ℕ) (a b c : T),
      (∀ l ∈ Q, l = m ∨ l = k ∨ l = k + 1 ∨ l = k + 2) ∧ m ∈ Q ∧
        ∀ t' : ℕ → T, t' m = t i → t' k = a → t' (k + 1) = b → t' (k + 2) = c →
          ev t' Q = ev t P := by
    intro i m A B hP
    obtain ⟨A', a, hA, ha⟩ := exists_slot (ev t A) (t i) k
    obtain ⟨B', b, hB, hb⟩ := exists_slot (ev t B) (t i) (k + 1)
    refine ⟨A' ++ m :: B', a, b, t i, ?_, by simp, ?_⟩
    · intro l hl
      simp only [List.mem_append, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · exact Or.inr (Or.inl (hA l hl))
      · exact Or.inl hl
      · exact Or.inr (Or.inr (Or.inl (hB l hl)))
    · intro t' h1 h2 h3 _
      rw [hP]
      simp only [ev_append, ev_cons, h1, ha t' h2, hb t' h3]
  by_cases hd : d ∈ P
  · obtain ⟨A, B, hP⟩ := List.append_of_mem hd
    by_cases hxA : x ∈ A
    · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hxA
      obtain ⟨Q, a, b, c, h1, h2, h3, h4⟩ := two x d 1 0 A₁ A₂ B (by rw [hP])
      exact ⟨Q, a, b, c, fun i hi => by have := h1 i hi; tauto, fun _ => h3, fun _ => h2,
        fun t' e0 e1 => h4 t' e1 e0⟩
    · by_cases hxB : x ∈ B
      · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hxB
        obtain ⟨Q, a, b, c, h1, h2, h3, h4⟩ := two d x 0 1 A B₁ B₂ (by rw [hP]; simp)
        exact ⟨Q, a, b, c, h1, fun _ => h2, fun _ => h3, h4⟩
      · obtain ⟨Q, a, b, c, h1, h2, h3⟩ := one d 0 A B hP
        refine ⟨Q, a, b, c, fun i hi => by have := h1 i hi; tauto, fun _ => h2, fun hx => ?_,
          fun t' e0 _ => h3 t' e0⟩
        rw [hP] at hx
        simp [hxA, hxB, Ne.symm hdx] at hx
  · by_cases hx : x ∈ P
    · obtain ⟨A, B, hP⟩ := List.append_of_mem hx
      obtain ⟨Q, a, b, c, h1, h2, h3⟩ := one x 1 A B hP
      exact ⟨Q, a, b, c, fun i hi => by have := h1 i hi; tauto, fun h => absurd h hd, fun _ => h2,
        fun t' _ e1 => h3 t' e1⟩
    · obtain ⟨Q, a, hQ, ha⟩ := exists_slot (ev t P) (t d) k
      exact ⟨Q, a, a, a, fun i hi => Or.inr (Or.inr (Or.inl (hQ i hi))), fun h => absurd h hd,
        fun h => absurd h hx, fun t' _ _ e2 _ _ => ha t' e2⟩

private theorem LawF.swap_of_follows {f₁ f₂ f₃ f₄ : Bool} (h : LawF S f₁ f₂ f₃ f₄) {o : S}
    (ho : ∀ a : S, o * a = a ∧ a * o = a) (hT : Follows 8 S T) (t : ℕ → T) {P Q : List ℕ}
    {i j : ℕ} (hij : i ≠ j) (h₁ : f₁ = true → i ∈ P) (h₂ : f₂ = true → j ∈ P)
    (h₃ : f₃ = true → i ∈ Q) (h₄ : f₄ = true → j ∈ Q) :
    ev t (P ++ i :: j :: Q) = ev t (P ++ j :: i :: Q) := by
  obtain ⟨P', a, b, c, hP, hP0, hP1, hPt⟩ := exists_short t P hij 2
  obtain ⟨Q', a', b', c', hQ, hQ0, hQ1, hQt⟩ := exists_short t Q hij 5
  let t' : ℕ → T := fun l => match l with
    | 0 => t i | 1 => t j | 2 => a | 3 => b | 4 => c | 5 => a' | 6 => b' | _ => c'
  have hS : Sat S (P' ++ 0 :: 1 :: Q') (P' ++ 1 :: 0 :: Q') := fun z =>
    h.swap ho z (fun hf => hP0 (h₁ hf)) (fun hf => hP1 (h₂ hf)) (fun hf => hQ0 (h₃ hf))
      fun hf => hQ1 (h₄ hf)
  have := Follows.sat hT hS (by
    intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl | hl | hl | hl
    · have := hP l hl; omega
    · omega
    · omega
    · have := hQ l hl; omega) (by
    intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl | hl | hl | hl
    · have := hP l hl; omega
    · omega
    · omega
    · have := hQ l hl; omega) t'
  simp only [ev_append, ev_cons, hPt t' rfl rfl rfl rfl rfl, hQt t' rfl rfl rfl rfl rfl] at this ⊢
  exact this

-- If `S` satisfies `TwoLetterLaws` and the identity `u = v`, then a letter that occurs at most
-- twice in `u` and in `v` occurs equally often in both.
private theorem TwoLetterLaws.count_eq {o : S} (h : TwoLetterLaws S o) {u v : List ℕ}
    (huv : Sat S u v) {i : ℕ} (hu : u.count i ≤ 2) (hv : v.count i ≤ 2) :
    u.count i = v.count i := by
  obtain ⟨s, h1, h2, h3⟩ := h.counts
  have key : ∀ w : List ℕ, w.count i ≤ 2 →
      ev (fun j => if j = i then s else o) w * (o : WithOne S) =
        ((if w.count i = 0 then o else if w.count i = 1 then s else s * s : S) : WithOne S) := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
      intro hw
      by_cases hj : j = i
      · subst hj
        rw [List.count_cons_self] at hw ⊢
        rw [ev_cons, ite_eq_left rfl, mul_assoc, ih (by omega), ← WithOne.coe_mul]
        congr 1
        by_cases h4 : w.count j = 0
        · simp [h4, (h.unit s).2]
        · have h5 : w.count j = 1 := by omega
          simp [h5]
      · rw [List.count_cons_of_ne hj] at hw ⊢
        rw [ev_cons, ite_eq_right hj, mul_assoc, ih hw, ← WithOne.coe_mul, (h.unit _).1]
  have h4 := congrArg (· * (o : WithOne S)) (huv fun j => if j = i then s else o)
  simp only [key u hu, key v hv, WithOne.coe_inj] at h4
  have h5 : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 → (if a = 0 then o else if a = 1 then s else s * s) =
      (if b = 0 then o else if b = 1 then s else s * s) → a = b := by
    intro a b ha hb hab
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      · rfl
      · exact absurd (show o = s from hab).symm h1
      · exact absurd (show o = s * s from hab).symm h2
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      · exact absurd (show s = o from hab) h1
      · rfl
      · exact absurd (show s = s * s from hab).symm h3
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      · exact absurd (show s * s = o from hab) h2
      · exact absurd (show s * s = s from hab) h3
      · rfl
  exact h5 _ _ hu hv h4

private theorem mem_restrict {i j : ℕ} (hij : i ≠ j) (w : List ℕ) :
    (false ∈ restrict i j w ↔ i ∈ w) ∧ (true ∈ restrict i j w ↔ j ∈ w) := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff,
    (count_restrict hij w).1, (count_restrict hij w).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

-- Let `S` satisfy `TwoLetterLaws` and an identity `p x u = p A d x C`, where `d ≠ x`, `x` is not a
-- letter of `A`, and both sides contain each letter at most twice. Then `S` satisfies `LawF` with
-- the flags that tell whether `d` and `x` are letters of `p A` and of `C`.
private theorem TwoLetterLaws.law {o : S} (h : TwoLetterLaws S o) {p u A C : List ℕ} {d x : ℕ}
    (hdx : d ≠ x) (hA : x ∉ A) (h1 : ∀ i, (p ++ x :: u).count i ≤ 2)
    (h2 : ∀ i, (p ++ A ++ d :: x :: C).count i ≤ 2)
    (hS : Sat S (p ++ x :: u) (p ++ A ++ d :: x :: C)) :
    LawF S (decide (d ∈ p ++ A)) (decide (x ∈ p ++ A)) (decide (d ∈ C)) (decide (x ∈ C)) := by
  have e1 : restrict d x (p ++ x :: u) = restrict d x p ++ true :: restrict d x u := by
    rw [restrict_append, restrict_cons_right]
  have e2 : restrict d x (p ++ A ++ d :: x :: C) =
      restrict d x (p ++ A) ++ false :: true :: restrict d x C := by
    rw [restrict_append, restrict_cons_left hdx, restrict_cons_right]
  have h3 := h.swaps (restrict d x p) (restrict d x u) (restrict d x (p ++ A)) (restrict d x C)
    (by
      rw [← e1]
      intro c
      cases c
      · rw [(count_restrict hdx _).1]; exact h1 _
      · rw [(count_restrict hdx _).2]; exact h1 _)
    (by
      rw [← e2]
      intro c
      cases c
      · rw [(count_restrict hdx _).1]; exact h2 _
      · rw [(count_restrict hdx _).2]; exact h2 _)
    (by
      rw [(count_restrict hdx _).2, (count_restrict hdx _).2, List.count_append,
        List.count_eq_zero.2 hA, add_zero])
    (by
      rw [(count_restrict hdx _).1, (count_restrict hdx _).1, List.count_append]
      exact Nat.le_add_right _ _)
    (by
      intro z
      rw [← e1, ← e2]
      apply WithOne.coe_injective
      rw [← ev_restrict h.unit hdx, ← ev_restrict h.unit hdx, hS])
  simpa only [decide_eq_decide.2 (mem_restrict hdx (p ++ A)).1,
    decide_eq_decide.2 (mem_restrict hdx (p ++ A)).2, decide_eq_decide.2 (mem_restrict hdx C).1,
    decide_eq_decide.2 (mem_restrict hdx C).2] using h3

-- Let `S` satisfy `TwoLetterLaws` and an identity `p x u = p A x C`, where `x` is not a letter of
-- `A` and both sides contain each letter at most twice, and let `T` satisfy the identities of `S`
-- in eight letters. Then `p A x C` and `p x A C` have the same value in `T`, and `S` satisfies
-- `p x u = p x A C`.
private theorem TwoLetterLaws.move {o : S} (h : TwoLetterLaws S o) (hT : Follows 8 S T) (t : ℕ → T)
    {p u : List ℕ} {x : ℕ} (h1 : ∀ i, (p ++ x :: u).count i ≤ 2) (A : List ℕ) : ∀ C : List ℕ,
    x ∉ A → (∀ i, (p ++ A ++ x :: C).count i ≤ 2) → Sat S (p ++ x :: u) (p ++ A ++ x :: C) →
      ev t (p ++ A ++ x :: C) = ev t (p ++ x :: (A ++ C)) ∧
        Sat S (p ++ x :: u) (p ++ x :: (A ++ C)) := by
  induction A using List.reverseRecOn with
  | nil => intro C _ _ hS; simpa using hS
  | append_singleton A d ih =>
    intro C hA h2 hS
    have hdx : d ≠ x := by rintro rfl; exact hA (by simp)
    have hA' : x ∉ A := fun hx => hA (by simp [hx])
    have e : p ++ (A ++ [d]) ++ x :: C = p ++ A ++ d :: x :: C := by simp
    rw [e] at h2 hS ⊢
    have hF := h.law hdx hA' h1 h2 hS
    have hswap : Sat S (p ++ A ++ d :: x :: C) (p ++ A ++ x :: d :: C) := fun z =>
      hF.swap h.unit z (by simp) (by simp) (by simp) (by simp)
    have h3 := hF.swap_of_follows h.unit hT t hdx (P := p ++ A) (Q := C) (by simp) (by simp)
      (by simp) (by simp)
    have h4 := ih (d :: C) hA' (by
      intro i
      have := h2 i
      have e2 : (p ++ A ++ x :: d :: C).Perm (p ++ A ++ d :: x :: C) :=
        (List.Perm.swap _ _ _).append_left _
      rwa [e2.count_eq]) (Sat.trans hS hswap)
    rw [h3]
    simpa using h4

private theorem TwoLetterLaws.main {o : S} (h : TwoLetterLaws S o) (hT : Follows 8 S T) (t : ℕ → T)
    (n : ℕ) : ∀ p u v : List ℕ, u.length ≤ n → (∀ i, (p ++ u).count i ≤ 2) →
      (∀ i, (p ++ v).count i ≤ 2) → Sat S (p ++ u) (p ++ v) → ev t (p ++ u) = ev t (p ++ v) := by
  induction n with
  | zero =>
    intro p u v hn h1 h2 hS
    have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst hu
    have hv : v = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro i hi
      have h3 := h.count_eq hS (h1 i) (h2 i)
      have h4 := List.count_pos_iff.2 hi
      rw [List.count_append, List.count_append, List.count_nil] at h3
      omega
    rw [hv]
  | succ n ih =>
    intro p u v hn h1 h2 hS
    cases u with
    | nil => exact ih p [] v (by simp) h1 h2 hS
    | cons x u =>
      have hx : x ∈ v := by
        have h3 := h.count_eq hS (h1 x) (h2 x)
        rw [List.count_append, List.count_append, List.count_cons_self] at h3
        exact List.count_pos_iff.1 (by omega)
      obtain ⟨A, C, rfl, hA⟩ := List.eq_append_cons_of_mem hx
      rw [← List.append_assoc] at h2 hS ⊢
      obtain ⟨h3, h4⟩ := h.move hT t h1 A C hA h2 hS
      rw [h3]
      have e1 : ∀ w : List ℕ, p ++ x :: w = (p ++ [x]) ++ w := fun w => by simp
      have h5 : ∀ i, (p ++ x :: (A ++ C)).count i ≤ 2 := by
        intro i
        have e2 : (p ++ x :: (A ++ C)).Perm (p ++ A ++ x :: C) := by
          rw [List.append_assoc]
          exact List.perm_middle.symm.append_left p
        rw [e2.count_eq]
        exact h2 i
      rw [e1 u, e1 (A ++ C)]
      rw [e1 (A ++ C)] at h4 h5
      rw [e1 u] at h1 h4
      exact ih (p ++ [x]) u (A ++ C) (by simp at hn; omega) h1 h5 h4

-- A monoid that satisfies `TwoLetterLaws` has a basis of identities in few letters.
theorem TwoLetterLaws.fewLetterBased {o : S} (h : TwoLetterLaws S o) : FewLetterBased S := by
  refine ⟨8, fun T _ hT u v huv t => ?_⟩
  have key : ∀ w : List ℕ, ∃ w' : List ℕ, (∀ i, w'.count i ≤ 2) ∧ (∀ z : ℕ → S, ev z w = ev z w') ∧
      ∀ t : ℕ → T, ev t w = ev t w' := by
    intro w
    rcases h.drops with hd | hd
    · exact exists_reduced_middle hd (hd.of_follows (Follows.mono (by omega) hT)) w
    · exact exists_reduced_last hd (hd.of_follows (Follows.mono (by omega) hT)) w
  obtain ⟨u', hu1, hu2, hu3⟩ := key u
  obtain ⟨v', hv1, hv2, hv3⟩ := key v
  rw [hu3, hv3]
  exact h.main hT t _ [] u' v' le_rfl hu1 hv1 fun z => by
    rw [List.nil_append, List.nil_append, ← hu2, ← hv2, huv]

end MathlibExt.Algebra.SemigroupIdentities.Internal
