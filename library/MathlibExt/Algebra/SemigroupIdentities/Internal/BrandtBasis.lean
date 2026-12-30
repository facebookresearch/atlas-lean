/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Matching

/-!
# A basis of identities for the Brandt semigroup of order five

A semigroup that satisfies `BrandtLaws` and `DetectsMatch` has a basis of identities in few letters.
The conditions are modelled on the semigroup of `2 × 2` matrix units with zero, which has order
five.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The laws `LoopLaws`, the law that squares commute, four laws by which a square next to one of two
-- equal letters can be copied to the same side of the other one, and the law that the square of
-- `a f f b` absorbs the square of `a b` on its right.
structure BrandtLaws (S : Type) [Semigroup S] : Prop where
  -- The laws `LoopLaws` hold.
  loops : LoopLaws S
  -- Squares commute.
  comm : ∀ x y : S, x * x * (y * y) = y * y * (x * x)
  -- A square before the first one of two letters `d` can be copied before the second one.
  copy₁ : ∀ (g d : S) (m : WithOne S),
    (g : WithOne S) * g * d * m * d = g * g * d * m * g * g * d
  -- A square before the second one of two letters `d` can be copied before the first one.
  copy₂ : ∀ (g d : S) (m : WithOne S),
    (d : WithOne S) * m * g * g * d = g * g * d * m * g * g * d
  -- A square after the second one of two letters `d` can be copied after the first one.
  copy₃ : ∀ (g d : S) (m : WithOne S),
    (d : WithOne S) * m * d * g * g = d * g * g * m * d * g * g
  -- A square after the first one of two letters `d` can be copied after the second one.
  copy₄ : ∀ (g d : S) (m : WithOne S),
    (d : WithOne S) * g * g * m * d = d * g * g * m * d * g * g
  -- The square of `a f f b` absorbs the square of `a b` on its right.
  drop : ∀ (f : S) (a b : WithOne S), a * f * f * b * (a * f * f * b) =
    a * f * f * b * (a * f * f * b) * (a * b * (a * b))

private theorem BrandtLaws.of_follows (h : BrandtLaws S) (hT : Follows 4 S T) : BrandtLaws T := by
  refine ⟨h.loops.of_follows (Follows.mono (by omega) hT), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hS : Sat S [0, 0, 1, 1] [1, 1, 0, 0] := fun z => by
      simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc]
        using h.comm (z 0) (z 1)
    have := Follows.sat hT hS (by simp) (by simp) fun i => if i = 0 then x else y
    simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc, ite_true,
      one_ne_zero, ite_false] using this
  · intro g d m
    obtain ⟨t, A, -, rfl, rfl, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun A _ => 0 :: 0 :: 1 :: A ++ [1]) (fun A _ => 0 :: 0 :: 1 :: A ++ [0, 0, 1])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.copy₁ (z 0) (z 1) (ev z A)) g d m 1
    simpa [mul_assoc] using ht
  · intro g d m
    obtain ⟨t, A, -, rfl, rfl, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun A _ => 1 :: A ++ [0, 0, 1]) (fun A _ => 0 :: 0 :: 1 :: A ++ [0, 0, 1])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.copy₂ (z 0) (z 1) (ev z A)) g d m 1
    simpa [mul_assoc] using ht
  · intro g d m
    obtain ⟨t, A, -, rfl, rfl, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun A _ => 1 :: A ++ [1, 0, 0]) (fun A _ => 1 :: 0 :: 0 :: A ++ [1, 0, 0])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.copy₃ (z 0) (z 1) (ev z A)) g d m 1
    simpa [mul_assoc] using ht
  · intro g d m
    obtain ⟨t, A, -, rfl, rfl, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun A _ => 1 :: 0 :: 0 :: A ++ [1]) (fun A _ => 1 :: 0 :: 0 :: A ++ [1, 0, 0])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.copy₄ (z 0) (z 1) (ev z A)) g d m 1
    simpa [mul_assoc] using ht
  · intro f a b
    obtain ⟨t, A, B, rfl, -, rfl, rfl, ht⟩ := Follows.sat_slots₂ hT
      (fun A B => A ++ 0 :: 0 :: B ++ (A ++ 0 :: 0 :: B))
      (fun A B => A ++ 0 :: 0 :: B ++ (A ++ 0 :: 0 :: B) ++ (A ++ B ++ (A ++ B)))
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.drop (z 0) (ev z A) (ev z B)) f f a b
    simpa [mul_assoc] using ht

private theorem BrandtLaws.sq_mul_sq (h : BrandtLaws T) (x : T) : x * x * (x * x) = x * x := by
  have h1 := h.loops.loop x 1
  simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at h1
  rw [← mul_assoc, ← h1, ← h1]

-- At `s` each letter `x` has its value at `t`, multiplied by the values of `G` at its two ends.
private def Filled (t : ℕ → T) (G : ℕ → WithOne T) (s : ℕ → T) : Prop :=
  ∀ x, (s x : WithOne T) = G (2 * x) * t x * G (2 * x + 1)

private theorem exists_filled (t : ℕ → T) (G : ℕ → WithOne T) : ∃ s, Filled t G s := by
  have h1 : ∀ x, ∃ s : T, G (2 * x) * t x * G (2 * x + 1) = s := by
    intro x
    obtain ⟨a, ha⟩ := exists_mul_coe (G (2 * x)) (t x)
    obtain ⟨b, hb⟩ := exists_coe_mul a (G (2 * x + 1))
    exact ⟨b, by rw [ha, hb]⟩
  choose s hs using h1
  exact ⟨s, fun x => (hs x).symm⟩

/-! ### Copying idempotents along the word -/

section Copy

variable {s s' : ℕ → T} {g : T} {u : List ℕ}

private theorem BrandtLaws.insert_left_eq (h : BrandtLaws T) (s : ℕ → T) (g : T) (d : ℕ)
    (P M Q : List ℕ) :
    ev s P * (g * g) * s d * ev s (M ++ d :: Q) = ev s (P ++ d :: M) * (g * g) * s d * ev s Q := by
  have h1 := h.copy₁ g (s d) (ev s M)
  have h2 := h.copy₂ g (s d) (ev s M)
  have h3 := congrArg (ev s P * · * ev s Q) (h1.trans h2.symm)
  simpa [mul_assoc] using h3

private theorem BrandtLaws.insert_right_eq (h : BrandtLaws T) (s : ℕ → T) (g : T) (d : ℕ)
    (P M Q : List ℕ) :
    ev s P * s d * (g * g) * ev s (M ++ d :: Q) = ev s (P ++ d :: M) * s d * (g * g) * ev s Q := by
  have h1 := h.copy₃ g (s d) (ev s M)
  have h2 := h.copy₄ g (s d) (ev s M)
  have h3 := congrArg (ev s P * · * ev s Q) (h2.trans h1.symm)
  simpa [mul_assoc] using h3

-- If `P d Q = P' d Q'`, then the two letters `d` in between are the same occurrence, or the first
-- one stands before the second one, or after it.
private theorem occurrences {P Q P' Q' : List ℕ} {d : ℕ} (h : P ++ d :: Q = P' ++ d :: Q') :
    (P = P' ∧ Q = Q') ∨ (∃ M, P' = P ++ d :: M ∧ Q = M ++ d :: Q') ∨
      ∃ M, P = P' ++ d :: M ∧ Q' = M ++ d :: Q := by
  rcases List.append_eq_append_iff.1 h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · cases C with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at h1 h2
      exact Or.inl ⟨h1.symm, h2⟩
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inr (Or.inl ⟨C, h1, h2⟩)
  · cases C with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at h1 h2
      exact Or.inl ⟨h1, h2.symm⟩
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inr (Or.inr ⟨C, h1, h2⟩)

-- The square of `g` can be inserted before each occurrence of `d` in `u` without changing the value
-- of `u` at `s`.
private def AdmLeft (s : ℕ → T) (g : T) (u : List ℕ) (d : ℕ) : Prop :=
  ∀ P Q, u = P ++ d :: Q → ev s P * (g * g) * s d * ev s Q = ev s u

-- The square of `g` can be inserted after each occurrence of `d` in `u` without changing the value
-- of `u` at `s`.
private def AdmRight (s : ℕ → T) (g : T) (u : List ℕ) (d : ℕ) : Prop :=
  ∀ P Q, u = P ++ d :: Q → ev s P * s d * (g * g) * ev s Q = ev s u

private theorem BrandtLaws.admLeft_of (h : BrandtLaws T) {P Q : List ℕ} {d : ℕ}
    (hu : u = P ++ d :: Q) (h1 : ev s P * (g * g) * s d * ev s Q = ev s u) : AdmLeft s g u d := by
  intro P' Q' hu'
  rw [hu] at hu'
  rcases occurrences hu' with ⟨rfl, rfl⟩ | ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
  · exact h1
  · rw [← h.insert_left_eq s g d P M Q', h1]
  · rw [h.insert_left_eq s g d P' M Q, h1]

private theorem BrandtLaws.admRight_of (h : BrandtLaws T) {P Q : List ℕ} {d : ℕ}
    (hu : u = P ++ d :: Q) (h1 : ev s P * s d * (g * g) * ev s Q = ev s u) : AdmRight s g u d := by
  intro P' Q' hu'
  rw [hu] at hu'
  rcases occurrences hu' with ⟨rfl, rfl⟩ | ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
  · exact h1
  · rw [← h.insert_right_eq s g d P M Q', h1]
  · rw [h.insert_right_eq s g d P' M Q, h1]

private theorem BrandtLaws.adm_iff (h : BrandtLaws T) {c d : ℕ} (hF : [c, d] <:+: u) :
    AdmRight s g u c ↔ AdmLeft s g u d := by
  obtain ⟨A, B, hF⟩ := hF
  have hu : u = A ++ c :: d :: B := by rw [← hF]; simp
  have hu' : u = (A ++ [c]) ++ d :: B := by rw [hu]; simp
  constructor
  · intro h1
    refine h.admLeft_of hu' ?_
    rw [← h1 A (d :: B) hu]
    simp [mul_assoc]
  · intro h1
    refine h.admRight_of hu ?_
    rw [← h1 (A ++ [c]) B hu']
    simp [mul_assoc]

-- Let `BrandtLaws` hold. If the square of `g` can be inserted before each single occurrence of `d`
-- in `u`, then it can also be inserted before all of them at once.
private theorem BrandtLaws.ev_eq_of_admLeft (h : BrandtLaws T) {d : ℕ} (hd : AdmLeft s g u d)
    (hsd : (s' d : WithOne T) = g * g * s d) (hs : ∀ x, x ≠ d → s' x = s x) :
    ev s u = ev s' u := by
  have key : ∀ P Q, u = P ++ Q → ev s' P * ev s Q = ev s u := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro Q hu; rw [hu]; simp
    | append_singleton P x ih =>
      intro Q hu
      have h1 := ih (x :: Q) (by rw [hu]; simp)
      by_cases hx : x = d
      · subst hx
        rw [ev_append, ev_cons, ev_nil, mul_one, hsd]
        by_cases hxP : x ∈ P
        · obtain ⟨A, B, rfl⟩ := List.append_of_mem hxP
          rw [← h1]
          have h2 := congrArg (ev s' A * · * ev s Q) (h.copy₁ g (s x) (ev s' B))
          simp only [ev_append, ev_cons, hsd, mul_assoc] at h2 ⊢
          exact h2.symm
        · have h2 : ev s' P = ev s P := ev_congr fun i hi => hs i (by rintro rfl; exact hxP hi)
          rw [h2, ← hd P Q (by rw [hu]; simp)]
          simp [mul_assoc]
      · rw [← h1, ev_append, ev_cons, ev_nil, mul_one, hs x hx, ev_cons, mul_assoc]
  simpa using (key u [] (by simp)).symm

private theorem BrandtLaws.ev_eq_of_admRight (h : BrandtLaws T) {d : ℕ} (hd : AdmRight s g u d)
    (hsd : (s' d : WithOne T) = s d * (g * g)) (hs : ∀ x, x ≠ d → s' x = s x) :
    ev s u = ev s' u := by
  have key : ∀ P Q, u = P ++ Q → ev s' P * ev s Q = ev s u := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro Q hu; rw [hu]; simp
    | append_singleton P x ih =>
      intro Q hu
      have h1 := ih (x :: Q) (by rw [hu]; simp)
      by_cases hx : x = d
      · subst hx
        rw [ev_append, ev_cons, ev_nil, mul_one, hsd]
        by_cases hxP : x ∈ P
        · obtain ⟨A, B, rfl⟩ := List.append_of_mem hxP
          rw [← h1]
          have h2 := congrArg (ev s' A * · * ev s Q) (h.copy₄ g (s x) (ev s' B))
          simp only [ev_append, ev_cons, hsd, mul_assoc] at h2 ⊢
          exact h2.symm
        · have h2 : ev s' P = ev s P := ev_congr fun i hi => hs i (by rintro rfl; exact hxP hi)
          rw [h2, ← hd P Q (by rw [hu]; simp)]
          simp [mul_assoc]
      · rw [← h1, ev_append, ev_cons, ev_nil, mul_one, hs x hx, ev_cons, mul_assoc]
  simpa using (key u [] (by simp)).symm

-- Let `BrandtLaws` hold, and let the square of `g` commute with all values of `G` and be absorbed
-- by `G a`. Then multiplying `G` by this square at an end that `u` identifies with `a` does not
-- change the value of `u`.
private theorem BrandtLaws.copy (h : BrandtLaws T) {t : ℕ → T} {G : ℕ → WithOne T} {a b : ℕ}
    (hab : Same u a b) (hG : ∀ c, G c * (g * g) = g * g * G c) (ha : G a * (g * g) = G a)
    (hs : Filled t G s) (hs' : Filled t (fun c => if c = b then G c * (g * g) else G c) s') :
    ev s u = ev s' u := by
  classical
  let χ : ℕ → Bool := fun c =>
    if c % 2 = 0 then decide (AdmLeft s g u (c / 2)) else decide (AdmRight s g u (c / 2))
  have hχ₁ : ∀ d, χ (2 * d) = decide (AdmLeft s g u d) := by
    intro d
    have h1 : 2 * d % 2 = 0 := by omega
    have h2 : 2 * d / 2 = d := by omega
    simp only [χ, h1, h2, ite_true]
  have hχ₂ : ∀ d, χ (2 * d + 1) = decide (AdmRight s g u d) := by
    intro d
    have h1 : ¬ (2 * d + 1) % 2 = 0 := by omega
    have h2 : (2 * d + 1) / 2 = d := by omega
    simp only [χ, h1, h2, ite_false]
  have hχ : Compat χ u := (List.isChain_isInfix u).imp fun c d hF => by
    rw [hχ₁, hχ₂, decide_eq_decide]
    exact h.adm_iff hF
  have hχa : χ a = true := by
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1
    · obtain ⟨d, rfl⟩ : ∃ d, a = 2 * d := ⟨a / 2, by omega⟩
      rw [hχ₁, decide_eq_true_iff]
      intro P Q hu
      have h2 : (g : WithOne T) * g * s d = s d := by
        rw [hs d, ← mul_assoc, ← mul_assoc, ← hG, ha]
      rw [mul_assoc (ev s P), h2, hu]
      simp [mul_assoc]
    · obtain ⟨d, rfl⟩ : ∃ d, a = 2 * d + 1 := ⟨a / 2, by omega⟩
      rw [hχ₂, decide_eq_true_iff]
      intro P Q hu
      have h2 : (s d : WithOne T) * (g * g) = s d := by
        rw [hs d, mul_assoc, ha]
      rw [mul_assoc (ev s P), h2, hu]
      simp [mul_assoc]
  have hχb := hab χ hχ
  rw [hχa] at hχb
  rcases Nat.mod_two_eq_zero_or_one b with h1 | h1
  · obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
    rw [hχ₁] at hχb
    refine h.ev_eq_of_admLeft (of_decide_eq_true hχb.symm) ?_ fun x hx => ?_
    · have h2 : ¬ 2 * d + 1 = 2 * d := by omega
      rw [hs' d, hs d]
      simp only [h2, ite_true, ite_false]
      rw [hG]
      simp [mul_assoc]
    · have h2 : ¬ 2 * x = 2 * d := by omega
      have h3 : ¬ 2 * x + 1 = 2 * d := by omega
      apply WithOne.coe_injective
      rw [hs' x, hs x]
      simp only [h2, h3, ite_false]
  · obtain ⟨d, rfl⟩ : ∃ d, b = 2 * d + 1 := ⟨b / 2, by omega⟩
    rw [hχ₂] at hχb
    refine h.ev_eq_of_admRight (of_decide_eq_true hχb.symm) ?_ fun x hx => ?_
    · have h2 : ¬ 2 * d = 2 * d + 1 := by omega
      rw [hs' d, hs d]
      simp only [h2, ite_true, ite_false]
      simp [mul_assoc]
    · have h2 : ¬ 2 * x = 2 * d + 1 := by omega
      have h3 : ¬ 2 * x + 1 = 2 * d + 1 := by omega
      apply WithOne.coe_injective
      rw [hs' x, hs x]
      simp only [h2, h3, ite_false]

-- Under the same conditions, multiplying `G` by the square of `g` at all ends that `u` identifies
-- with `a` does not change the value of `u`.
private theorem BrandtLaws.spread (h : BrandtLaws T) {t : ℕ → T} {G G' : ℕ → WithOne T} {a : ℕ}
    (hG : ∀ c, G c * (g * g) = g * g * G c) (ha : G a * (g * g) = G a)
    (hG₁ : ∀ c, Same u a c → G' c = G c * (g * g)) (hG₂ : ∀ c, ¬ Same u a c → G' c = G c)
    (hs : Filled t G s) (hs' : Filled t G' s') : ev s u = ev s' u := by
  classical
  have hgg : (g : WithOne T) * g * (g * g) = g * g := by
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, h.sq_mul_sq]
  have key : ∀ (B : List ℕ), (∀ b ∈ B, Same u a b) → ∀ s'' : ℕ → T,
      Filled t (fun c => if c ∈ B then G c * (g * g) else G c) s'' → ev s u = ev s'' u := by
    intro B
    induction B with
    | nil =>
      intro _ s'' hs''
      refine ev_congr fun x _ => WithOne.coe_injective ?_
      rw [hs x, hs'' x]
      simp
    | cons b B ih =>
      intro hB s'' hs''
      obtain ⟨s₁, hs₁⟩ := exists_filled t fun c => if c ∈ B then G c * (g * g) else G c
      have h1 := ih (fun c hc => hB c (List.mem_cons_of_mem _ hc)) s₁ hs₁
      rw [h1]
      by_cases hb : b ∈ B
      · refine ev_congr fun x _ => WithOne.coe_injective ?_
        have h2 : ∀ c, (c ∈ b :: B ↔ c ∈ B) := fun c => by
          rw [List.mem_cons, or_iff_right_iff_imp]
          rintro rfl
          exact hb
        rw [hs₁ x, hs'' x]
        simp only [h2]
      · refine h.copy (g := g) (hB b List.mem_cons_self) (s' := s'') (fun c => ?_) ?_ hs₁
          fun x => ?_
        · split
          · rw [mul_assoc, hgg, hG, ← mul_assoc, hgg]
          · exact hG c
        · split
          · rw [mul_assoc, hgg]
          · exact ha
        · rw [hs'' x]
          have h2 : ∀ c, (if c ∈ b :: B then G c * ((g : WithOne T) * g) else G c) =
              if c = b then (if c ∈ B then G c * ((g : WithOne T) * g) else G c) * (g * g)
                else if c ∈ B then G c * (g * g) else G c := by
            intro c
            by_cases hc : c = b
            · subst hc
              simp [hb]
            · simp [hc]
          simp only [h2]
  let B : List ℕ := (u.flatMap fun x => [2 * x, 2 * x + 1]).filter fun c => decide (Same u a c)
  obtain ⟨s₁, hs₁⟩ := exists_filled t fun c => if c ∈ B then G c * (g * g) else G c
  rw [key B (fun b hb => by simpa using (List.mem_filter.1 hb).2) s₁ hs₁]
  refine ev_congr fun x hx => WithOne.coe_injective ?_
  have h2 : ∀ c, (c = 2 * x ∨ c = 2 * x + 1) →
      (if c ∈ B then G c * ((g : WithOne T) * g) else G c) = G' c := by
    intro c hc
    have h3 : c ∈ B ↔ Same u a c := by
      simp only [B, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      intro _
      refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
      simpa using hc
    by_cases h4 : Same u a c
    · rw [ite_eq_left (h3.2 h4), hG₁ c h4]
    · rw [ite_eq_right (fun h => h4 (h3.1 h)), hG₂ c h4]
  rw [hs₁ x, hs' x]
  simp only [h2 _ (Or.inl rfl), h2 _ (Or.inr rfl)]

end Copy

/-! ### Products of squares over the class of an end -/

open Classical in
-- The product of the squares of `g e` for the ends `e` in `E` that `u` identifies with `c`.
private noncomputable def classProd (u : List ℕ) (g : ℕ → T) (E : List ℕ) (c : ℕ) : WithOne T :=
  ((E.filter fun e => decide (Same u e c)).map fun e => (g e : WithOne T) * g e).prod

private theorem classProd_nil (u : List ℕ) (g : ℕ → T) (c : ℕ) : classProd u g [] c = 1 := rfl

private theorem classProd_cons_of_same {u : List ℕ} (g : ℕ → T) {e c : ℕ} (E : List ℕ)
    (h : Same u e c) : classProd u g (e :: E) c = g e * g e * classProd u g E c := by
  unfold classProd
  rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons]

private theorem classProd_cons_of_not {u : List ℕ} (g : ℕ → T) {e c : ℕ} (E : List ℕ)
    (h : ¬ Same u e c) : classProd u g (e :: E) c = classProd u g E c := by
  unfold classProd
  rw [List.filter_cons_of_neg (by simpa using h)]

private theorem classProd_congr {u : List ℕ} (g : ℕ → T) {c d : ℕ} (E : List ℕ) (h : Same u c d) :
    classProd u g E c = classProd u g E d := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    by_cases h1 : Same u e c
    · rw [classProd_cons_of_same g E h1, classProd_cons_of_same g E (h1.trans h), ih]
    · rw [classProd_cons_of_not g E h1, classProd_cons_of_not g E (fun h2 => h1 (h2.trans h.symm)),
        ih]

private theorem BrandtLaws.comm' (h : BrandtLaws T) (x y : T) :
    (x : WithOne T) * x * (y * y) = y * y * (x * x) := by
  simp only [← WithOne.coe_mul, h.comm]

private theorem BrandtLaws.sq_mul_sq' (h : BrandtLaws T) (x : T) :
    (x : WithOne T) * x * (x * x) = x * x := by
  simp only [← WithOne.coe_mul, h.sq_mul_sq]

private theorem BrandtLaws.classProd_comm (h : BrandtLaws T) (u : List ℕ) (g : ℕ → T) (E : List ℕ)
    (c : ℕ) (x : T) : classProd u g E c * (x * x) = x * x * classProd u g E c := by
  induction E with
  | nil => simp [classProd_nil]
  | cons e E ih =>
    by_cases h1 : Same u e c
    · rw [classProd_cons_of_same g E h1, mul_assoc, ih, ← mul_assoc, h.comm', mul_assoc]
    · rw [classProd_cons_of_not g E h1, ih]

private theorem BrandtLaws.classProd_absorb (h : BrandtLaws T) {u : List ℕ} (g : ℕ → T) {E : List ℕ}
    {c e : ℕ} (he : e ∈ E) (hec : Same u e c) :
    g e * g e * classProd u g E c = classProd u g E c := by
  induction E with
  | nil => simp at he
  | cons d E ih =>
    by_cases h1 : Same u d c
    · rw [classProd_cons_of_same g E h1]
      rcases List.mem_cons.1 he with rfl | he
      · rw [← mul_assoc, h.sq_mul_sq']
      · rw [← mul_assoc, h.comm', mul_assoc, ih he]
    · rw [classProd_cons_of_not g E h1]
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hec h1
      · exact ih he

private theorem classProd_eq_one {u : List ℕ} (g : ℕ → T) {E : List ℕ} {c : ℕ}
    (h : ∀ e ∈ E, ¬ Same u e c) : classProd u g E c = 1 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [classProd_cons_of_not g E (h e List.mem_cons_self)]
    exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)

private theorem BrandtLaws.sq_mul_sq_eq (h : BrandtLaws T) (x y : T) :
    (x : WithOne T) * x * (y * y) =
      ((x * x * (y * y) : T) : WithOne T) * (x * x * (y * y) : T) := by
  simp only [WithOne.coe_mul]
  calc (x : WithOne T) * x * (y * y) = (x * x * (x * x)) * (y * y * (y * y)) := by
        rw [h.sq_mul_sq', h.sq_mul_sq']
    _ = x * x * ((x * x) * (y * y)) * (y * y) := by simp only [mul_assoc]
    _ = x * x * (y * y * (x * x)) * (y * y) := by rw [h.comm']
    _ = _ := by simp only [mul_assoc]

private theorem BrandtLaws.classProd_sq (h : BrandtLaws T) {u : List ℕ} (g : ℕ → T) {E : List ℕ}
    {c : ℕ} (hE : ∃ e ∈ E, Same u e c) : ∃ x : T, classProd u g E c = x * x := by
  induction E with
  | nil => obtain ⟨e, he, -⟩ := hE; simp at he
  | cons d E ih =>
    by_cases h1 : ∃ e ∈ E, Same u e c
    · obtain ⟨x, hx⟩ := ih h1
      by_cases h2 : Same u d c
      · rw [classProd_cons_of_same g E h2, hx]
        exact ⟨_, h.sq_mul_sq_eq (g d) x⟩
      · rw [classProd_cons_of_not g E h2]
        exact ⟨x, hx⟩
    · have h2 : Same u d c := by
        obtain ⟨e, he, hec⟩ := hE
        rcases List.mem_cons.1 he with rfl | he
        · exact hec
        · exact absurd ⟨e, he, hec⟩ h1
      rw [classProd_cons_of_same g E h2, classProd_eq_one g fun e he hec => h1 ⟨e, he, hec⟩,
        mul_one]
      exact ⟨g d, rfl⟩

-- Let `BrandtLaws` hold, let all squares commute with the values of `G`, and let `G e` absorb the
-- square of `g e` for each `e` in `E`. Then multiplying `G` by the products `classProd u g E` does
-- not change the value of `u`.
private theorem BrandtLaws.spread_list (h : BrandtLaws T) {t : ℕ → T} {u : List ℕ} (g : ℕ → T)
    (E : List ℕ) : ∀ (G : ℕ → WithOne T) (s s' : ℕ → T),
      (∀ c (x : T), G c * (x * x) = x * x * G c) → (∀ e ∈ E, G e * (g e * g e) = G e) →
      Filled t G s → Filled t (fun c => G c * classProd u g E c) s' → ev s u = ev s' u := by
  classical
  induction E with
  | nil =>
    intro G s s' _ _ hs hs'
    refine ev_congr fun x _ => WithOne.coe_injective ?_
    rw [hs x, hs' x]
    simp [classProd_nil]
  | cons e E ih =>
    intro G s s' hG hE hs hs'
    let G₁ : ℕ → WithOne T := fun c => if Same u e c then G c * (g e * g e) else G c
    obtain ⟨s₁, hs₁⟩ := exists_filled t G₁
    have h1 : ∀ c, Same u e c → G₁ c = G c * (g e * g e) := fun c hc => ite_eq_left hc
    have h2 : ∀ c, ¬ Same u e c → G₁ c = G c := fun c hc => ite_eq_right hc
    rw [h.spread (hG · (g e)) (hE e List.mem_cons_self) h1 h2 hs hs₁]
    refine ih G₁ s₁ s' (fun c x => ?_) (fun d hd => ?_) hs₁ fun x => ?_
    · by_cases hc : Same u e c
      · rw [h1 c hc, mul_assoc, h.comm', ← mul_assoc, hG, mul_assoc]
      · rw [h2 c hc, hG]
    · by_cases hc : Same u e d
      · rw [h1 d hc, mul_assoc, h.comm', ← mul_assoc, hE d (List.mem_cons_of_mem _ hd)]
      · rw [h2 d hc, hE d (List.mem_cons_of_mem _ hd)]
    · have h3 : ∀ c, G c * classProd u g (e :: E) c = G₁ c * classProd u g E c := by
        intro c
        by_cases hc : Same u e c
        · rw [h1 c hc, classProd_cons_of_same g E hc, mul_assoc (G c)]
        · rw [h2 c hc, classProd_cons_of_not g E hc]
      rw [hs' x]
      simp only [h3]

/-! ### Walks -/

-- A nonempty word in the letters of `u` whose consecutive letters meet in ends that `u` identifies,
-- from the end `a` to the end `b`.
private structure Walk (u l : List ℕ) (a b : ℕ) : Prop where
  ne : l ≠ []
  mem : ∀ x ∈ l, x ∈ u
  fac : ∀ c d, [c, d] <:+: l → Same u (2 * c + 1) (2 * d)
  first : ∀ x, l.head? = some x → Same u a (2 * x)
  last : ∀ x, l.getLast? = some x → Same u (2 * x + 1) b

-- There is a closed walk at the end `a`.
private def ClosedAt (u : List ℕ) (a : ℕ) : Prop := ∃ l, Walk u l a a

private theorem ClosedAt.congr {u : List ℕ} {a b : ℕ} (hab : Same u a b) (h : ClosedAt u a) :
    ClosedAt u b := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, h.ne, h.mem, h.fac, fun x hx => hab.symm.trans (h.first x hx),
    fun x hx => (h.last x hx).trans hab⟩

-- The letter `x` lies on a cycle of factors of `u`.
private def Cyclic (u : List ℕ) (x : ℕ) : Prop :=
  ∃ M, ∀ c d, [c, d] <:+: x :: M ++ [x] → [c, d] <:+: u

private theorem Cyclic.of_segment {A M B : List ℕ} {x : ℕ} : Cyclic (A ++ x :: M ++ x :: B) x := by
  refine ⟨M, fun c d h => ?_⟩
  have e : A ++ x :: M ++ x :: B = A ++ (x :: M ++ [x]) ++ B := by simp
  rw [e]
  exact h.trans (List.infix_append A _ B)

-- The first letter of a closed walk lies on a cycle of factors of `u`.
private theorem Walk.cyclic {u l : List ℕ} {a y : ℕ} (h : Walk u l a a) (hy : l.head? = some y) :
    Cyclic u y := by
  classical
  by_contra hcyc
  obtain ⟨P, Q, hu⟩ := List.append_of_mem (h.mem y (List.mem_of_head? hy))
  have hyP : y ∉ P := fun hP => by
    obtain ⟨A, M, rfl⟩ := List.append_of_mem hP
    exact hcyc (hu ▸ Cyclic.of_segment)
  have hyQ : y ∉ Q := fun hQ => by
    obtain ⟨M, B, rfl⟩ := List.append_of_mem hQ
    have e : P ++ y :: (M ++ y :: B) = P ++ y :: M ++ y :: B := by simp
    rw [e] at hu
    exact hcyc (hu ▸ Cyclic.of_segment)
  have hPQ : ∀ z ∈ P, z ∉ Q := by
    intro z hP hQ
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hP
    obtain ⟨C, D, rfl⟩ := List.append_of_mem hQ
    refine hcyc ⟨C ++ z :: B, fun c d hF => ?_⟩
    have e : y :: (C ++ z :: B) ++ [y] = (y :: C) ++ z :: (B ++ [y]) := by simp
    rw [e] at hF
    rw [hu]
    rcases pair_infix_append_cons_iff.1 hF with hF | hF
    · have e2 : A ++ z :: B ++ y :: (C ++ z :: D) = (A ++ z :: B) ++ (y :: C ++ [z]) ++ D := by simp
      rw [e2]
      exact hF.trans (List.infix_append _ _ _)
    · have e2 : A ++ z :: B ++ y :: (C ++ z :: D) = A ++ (z :: (B ++ [y])) ++ (C ++ z :: D) := by
        simp
      rw [e2]
      exact hF.trans (List.infix_append _ _ _)
  -- the ends after `y` get the label `true`
  let χ : ℕ → Bool := fun c => decide (c = 2 * y + 1 ∨ c / 2 ∈ Q)
  have hχ₁ : ∀ x, χ (2 * x) = decide (x ∈ Q) := by
    intro x
    have h1 : ¬ 2 * x = 2 * y + 1 := by omega
    have h2 : 2 * x / 2 = x := by omega
    simp only [χ, h1, h2, false_or]
  have hχ₂ : ∀ x, χ (2 * x + 1) = decide (x = y ∨ x ∈ Q) := by
    intro x
    have h1 : (2 * x + 1 = 2 * y + 1) ↔ x = y := by omega
    have h2 : (2 * x + 1) / 2 = x := by omega
    simp only [χ, h1, h2]
  have hχ : Compat χ u := by
    refine (List.isChain_isInfix u).imp fun c d hF => ?_
    rw [hχ₁, hχ₂, decide_eq_decide]
    rw [hu] at hF
    rcases pair_infix_append_cons_iff.1 hF with hF | hF
    · have hc : c ∈ P := by
        rcases pair_infix_append_iff.1 hF with h1 | h1 | ⟨h1, -⟩
        · exact (h1.mem (.head _))
        · exact absurd h1.length_le (by simp)
        · exact List.mem_of_getLast? h1
      have hd : d ∉ Q := by
        rcases List.mem_append.1 (hF.mem (.tail _ (.head _))) with h1 | h1
        · exact hPQ d h1
        · rw [List.mem_singleton.1 h1]
          exact hyQ
      refine iff_of_false ?_ hd
      rintro (rfl | h1)
      · exact hyP hc
      · exact hPQ c hc h1
    · rcases pair_infix_cons_iff.1 hF with ⟨rfl, h1⟩ | h1
      · exact iff_of_true (Or.inl rfl) (List.mem_of_head? h1)
      · exact iff_of_true (Or.inr (h1.mem (.head _))) (h1.mem (.tail _ (.head _)))
  -- the label `true` is kept along the walk
  have key : ∀ (l : List ℕ) (c b : ℕ), χ (2 * c + 1) = true →
      (∀ x z, [x, z] <:+: c :: l → Same u (2 * x + 1) (2 * z)) → (c :: l).getLast? = some b →
        χ (2 * b + 1) = true := by
    intro l
    induction l with
    | nil =>
      intro c b hc _ hb
      obtain rfl : c = b := by simpa using hb
      exact hc
    | cons d l ih =>
      intro c b hc hF hb
      refine ih d b ?_ (fun x z hxz => hF x z (hxz.trans (List.suffix_append [c] _).isInfix)) (by
        rwa [List.getLast?_cons_cons] at hb)
      have h1 := hF c d ⟨[], l, rfl⟩ χ hχ
      rw [hc, hχ₁] at h1
      rw [hχ₂, decide_eq_true_iff]
      exact Or.inr (of_decide_eq_true h1.symm)
  cases l with
  | nil => simp at hy
  | cons c l =>
    obtain rfl : c = y := by simpa using hy
    have hb := List.getLast?_eq_some_getLast (List.cons_ne_nil c l)
    have h1 := key l c _ (by rw [hχ₂]; simp) h.fac hb
    rw [h.last _ hb χ hχ, h.first c rfl χ hχ, hχ₁, decide_eq_true_iff] at h1
    exact hyQ h1

/-! ### Idempotents for the classes with closed walks -/

-- Let `BrandtLaws` hold. For each word `u` there is a list `E` of ends with closed walks, whose
-- values at `t` are `g e` for `e` in `E`, such that `u` identifies every end with a closed walk
-- with an end in `E`, and multiplying the letters by the products `classProd u g E` at their two
-- ends does not change the value of `u`.
private theorem BrandtLaws.exists_family (h : BrandtLaws T) (t : ℕ → T) (u : List ℕ) :
    ∃ (E : List ℕ) (W : ℕ → List ℕ) (g : ℕ → T),
      (∀ e ∈ E, Walk u (W e) e e ∧ ev t (W e) = g e) ∧
      (∀ a, ClosedAt u a → ∃ e ∈ E, Same u e a) ∧
      ∀ s, Filled t (classProd u g E) s → ev t u = ev s u := by
  classical
  have h1 : ∀ x, ∃ M, Cyclic u x → ∀ c d, [c, d] <:+: x :: M ++ [x] → [c, d] <:+: u := by
    intro x
    by_cases hx : Cyclic u x
    · obtain ⟨M, hM⟩ := hx
      exact ⟨M, fun _ => hM⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose M hM using h1
  let W : ℕ → List ℕ := fun e =>
    if e % 2 = 0 then e / 2 :: M (e / 2) else M (e / 2) ++ [e / 2]
  have hW₁ : ∀ x, W (2 * x) = x :: M x := by
    intro x
    have h2 : 2 * x % 2 = 0 := by omega
    have h3 : 2 * x / 2 = x := by omega
    simp only [W, h2, h3, ite_true]
  have hW₂ : ∀ x, W (2 * x + 1) = M x ++ [x] := by
    intro x
    have h2 : ¬ (2 * x + 1) % 2 = 0 := by omega
    have h3 : (2 * x + 1) / 2 = x := by omega
    simp only [W, h2, h3, ite_false]
  have h2 : ∀ e, ∃ a : T, ev t (W e) = a := fun e => exists_ev_eq t (by
    simp only [W]
    split <;> simp)
  choose g hg using h2
  let E : List ℕ := (u.filter fun x => decide (Cyclic u x)).flatMap fun x => [2 * x, 2 * x + 1]
  have hE : ∀ e, e ∈ E ↔ ∃ x ∈ u, Cyclic u x ∧ (e = 2 * x ∨ e = 2 * x + 1) := by
    intro e
    simp only [E, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, ⟨hx, hc⟩, h⟩; exact ⟨x, hx, hc, h⟩
    · rintro ⟨x, hx, hc, h⟩; exact ⟨x, ⟨hx, hc⟩, h⟩
  refine ⟨E, W, g, fun e he => ⟨?_, hg e⟩, fun a ha => ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx, hc, he⟩ := (hE e).1 he
    have hF := hM x hc
    have hmem : ∀ z ∈ M x, z ∈ u := by
      intro z hz
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hz
      have h3 : [z, ((B ++ [x]).head (by simp))] <:+: x :: M x ++ [x] := by
        rw [hAB]
        cases B with
        | nil => exact ⟨x :: A, [], by simp⟩
        | cons b B => exact ⟨x :: A, B ++ [x], by simp⟩
      exact (hF _ _ h3).mem (.head _)
    rcases he with rfl | rfl
    · rw [hW₁]
      refine ⟨by simp, fun z hz => ?_, fun c d hcd =>
          Same.of_infix (hF c d (hcd.trans (List.prefix_append _ [x]).isInfix)),
        fun z hz => ?_, fun z hz => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hx
        · exact hmem z hz
      · obtain rfl : x = z := by simpa using hz
        exact Same.refl _ _
      · exact Same.of_infix (hF z x (pair_infix_append_iff.2 (Or.inr (Or.inr ⟨hz, rfl⟩))))
    · rw [hW₂]
      refine ⟨by simp, fun z hz => ?_, fun c d hcd =>
          Same.of_infix (hF c d (hcd.trans (List.suffix_append [x] _).isInfix)),
        fun z hz => ?_, fun z hz => ?_⟩
      · rcases List.mem_append.1 hz with hz | hz
        · exact hmem z hz
        · rw [List.mem_singleton.1 hz]
          exact hx
      · exact Same.of_infix (hF x z (by
          have h3 := (pair_infix_append_iff (U := [x])).2 (Or.inr (Or.inr ⟨rfl, hz⟩))
          simpa using h3))
      · obtain rfl : x = z := by simpa using hz
        exact Same.refl _ _
  · obtain ⟨l, hl⟩ := ha
    obtain ⟨y, l', hl'⟩ := List.exists_cons_of_ne_nil hl.ne
    have hy : l.head? = some y := by rw [hl']; rfl
    exact ⟨2 * y, (hE _).2 ⟨y, hl.mem y (List.mem_of_head? hy), hl.cyclic hy, Or.inl rfl⟩,
      (hl.first y hy).symm⟩
  · -- first the squares are put at the ends of their letters
    let G : ℕ → WithOne T := fun c => if Cyclic u (c / 2) then g c * g c else 1
    obtain ⟨s₀, hs₀⟩ := exists_filled t G
    have hG₁ : ∀ x, G (2 * x) = if Cyclic u x then (g (2 * x) : WithOne T) * g (2 * x) else 1 := by
      intro x
      have h3 : 2 * x / 2 = x := by omega
      simp only [G, h3]
    have hG₂ : ∀ x, G (2 * x + 1) =
        if Cyclic u x then (g (2 * x + 1) : WithOne T) * g (2 * x + 1) else 1 := by
      intro x
      have h3 : (2 * x + 1) / 2 = x := by omega
      simp only [G, h3]
    let ψ : ℕ → List ℕ := fun x => if Cyclic u x then
      x :: M x ++ x :: (M x ++ x :: (M x ++ x :: (M x ++ [x]))) else [x]
    have hψ : ∀ x, ev t (ψ x) = s₀ x := by
      intro x
      rw [hs₀ x, hG₁, hG₂]
      by_cases hx : Cyclic u x
      · have h3 := hg (2 * x)
        have h4 := hg (2 * x + 1)
        rw [hW₁] at h3
        rw [hW₂] at h4
        simp only [ψ, hx, ite_true, ← h3, ← h4]
        simp [mul_assoc]
      · simp [ψ, hx]
    have h3 : ev t u = ev s₀ u := by
      rw [← ev_flatMap hψ]
      have h4 : u = u.flatMap fun x => [x] := by simp
      nth_rewrite 1 [h4]
      refine h.loops.ev_flatMap_eq t (fun c => by simp) (fun c => ?_) (fun c _ x y hF => ?_)
        fun c _ x y hF => Or.inl ?_
      · by_cases hc : Cyclic u c
        · have e : ψ c = c :: (M c ++ c :: (M c ++ c :: (M c ++ c :: M c))) ++ [c] := by
            simp [ψ, hc]
          rw [e]
          exact ⟨rfl, by rw [List.getLast?_append]; rfl⟩
        · simp [ψ, hc]
      · exact absurd hF.length_le (by simp)
      · by_cases hc : Cyclic u c
        · simp only [ψ, hc, ite_true] at hF
          have hs : ∀ {R : List ℕ}, (∀ x y, [x, y] <:+: c :: R → [x, y] <:+: u) →
              ∀ x y, [x, y] <:+: c :: (M c ++ c :: R) → [x, y] <:+: u := by
            intro R hR x y hF
            rcases (pair_infix_append_cons_iff (u := c :: M c)).1 hF with h5 | h5
            · exact hM c hc x y h5
            · exact hR x y h5
          exact hs (hs (hs (hM c hc))) x y hF
        · simp only [ψ, hc, ite_false] at hF
          exact absurd hF.length_le (by simp)
    rw [h3]
    obtain ⟨s₁, hs₁⟩ := exists_filled t fun c => G c * classProd u g E c
    rw [h.spread_list g E G s₀ s₁ (fun c x => ?_) (fun e he => ?_) hs₀ hs₁]
    · refine ev_congr fun x hx => WithOne.coe_injective ?_
      have h5 : ∀ c, (c = 2 * x ∨ c = 2 * x + 1) → G c * classProd u g E c = classProd u g E c := by
        intro c hc
        have h6 : c / 2 = x := by omega
        by_cases hx' : Cyclic u x
        · simp only [G, h6, hx', ite_true]
          exact h.classProd_absorb g ((hE c).2 ⟨x, hx, hx', hc⟩) (Same.refl _ _)
        · simp only [G, h6, hx', ite_false, one_mul]
      rw [hs₁ x, hs x]
      simp only [h5 _ (Or.inl rfl), h5 _ (Or.inr rfl)]
    · simp only [G]
      split
      · exact h.comm' _ _
      · simp
    · obtain ⟨x, hx, hc, he⟩ := (hE e).1 he
      have h6 : e / 2 = x := by omega
      simp only [G, h6, hc, ite_true]
      exact h.sq_mul_sq' _

-- The function `F` has the same value at ends that `u` identifies. This value is a square if there
-- is a closed walk at the end, and `1` otherwise.
private structure Filler (u : List ℕ) (F : ℕ → WithOne T) : Prop where
  same : ∀ a b, Same u a b → F a = F b
  sq : ∀ a, ClosedAt u a → ∃ g : T, F a = g * g
  one : ∀ a, ¬ ClosedAt u a → F a = 1

private theorem Filler.mul_self (h : BrandtLaws T) {u : List ℕ} {F : ℕ → WithOne T}
    (hF : Filler u F) (a : ℕ) : F a * F a = F a := by
  by_cases ha : ClosedAt u a
  · obtain ⟨g, hg⟩ := hF.sq a ha
    rw [hg, h.sq_mul_sq']
  · rw [hF.one a ha, one_mul]

private theorem Filler.comm (h : BrandtLaws T) {u : List ℕ} {F : ℕ → WithOne T} (hF : Filler u F)
    (a : ℕ) (x : T) : F a * (x * x) = x * x * F a := by
  by_cases ha : ClosedAt u a
  · obtain ⟨g, hg⟩ := hF.sq a ha
    rw [hg, h.comm']
  · rw [hF.one a ha, one_mul, mul_one]

private theorem BrandtLaws.filler_classProd (h : BrandtLaws T) {u : List ℕ} (g : ℕ → T) {E : List ℕ}
    (hE : ∀ e ∈ E, ClosedAt u e) (hE' : ∀ a, ClosedAt u a → ∃ e ∈ E, Same u e a) :
    Filler u (classProd u g E) where
  same _ _ hab := classProd_congr g E hab
  sq a ha := h.classProd_sq g (hE' a ha)
  one _ ha := classProd_eq_one g fun e he hea => ha ((hE e he).congr hea)

-- Let `BrandtLaws` hold, let `F` be a `Filler`, and let `s` be `t` with the values of `F` inserted.
-- If `p` absorbs the square of `(a * ev s l)` on its right, then it also absorbs the square of
-- `(a * ev t l)`.
private theorem BrandtLaws.absorb_walk (h : BrandtLaws T) {u : List ℕ} {F : ℕ → WithOne T}
    (hF : Filler u F) {t s : ℕ → T} (hs : Filled t F s) (p : WithOne T) (l : List ℕ) :
    ∀ a : WithOne T, p * (a * ev s l * (a * ev s l)) = p →
      p * (a * ev t l * (a * ev t l)) = p := by
  have hdrop : ∀ (c : ℕ) (a b : WithOne T), p * (a * F c * b * (a * F c * b)) = p →
      p * (a * b * (a * b)) = p := by
    intro c a b hp
    by_cases hc : ClosedAt u c
    · obtain ⟨g, hg⟩ := hF.sq c hc
      rw [hg, ← mul_assoc a] at hp
      have h1 := congrArg (p * ·) (h.drop g a b)
      rw [hp, ← mul_assoc p, hp] at h1
      exact h1.symm
    · rwa [hF.one c hc, mul_one] at hp
  induction l with
  | nil => intro a ha; simpa using ha
  | cons x l ih =>
    intro a ha
    have h1 := hdrop (2 * x) a (t x * F (2 * x + 1) * ev s l) (by
      rw [ev_cons, hs x] at ha
      simpa [mul_assoc] using ha)
    have h2 := hdrop (2 * x + 1) (a * t x) (ev s l) (by simpa [mul_assoc] using h1)
    have h3 := ih (a * t x) h2
    simpa [mul_assoc] using h3

/-! ### Words with letters for the idempotents -/

section Hat

variable {u : List ℕ} {rep : ℕ → ℕ}

private theorem exists_rep (u : List ℕ) : ∃ rep : ℕ → ℕ, (∀ a, Same u a (rep a)) ∧
    ∀ a b, Same u a b → rep a = rep b := by
  let st : Setoid ℕ := ⟨Same u, Same.refl u, Same.symm, Same.trans⟩
  refine ⟨fun a => (Quotient.mk st a).out, fun a => ?_, fun a b hab => ?_⟩
  · exact (Quotient.exact (Quotient.out_eq (Quotient.mk st a))).symm
  · have h1 : Quotient.mk st a = Quotient.mk st b := Quotient.sound hab
    simp only [h1]

open Classical in
-- Two copies of the letter for the class of `a` if there is a closed walk at `a`, and the empty
-- word otherwise.
private noncomputable def mark (u : List ℕ) (rep : ℕ → ℕ) (a : ℕ) : List ℕ :=
  if ClosedAt u a then [3 * rep a + 1, 3 * rep a + 1] else []

-- The letter `x`, coded by `3 * x`, between the words `mark` for its two ends.
private noncomputable def hat (u : List ℕ) (rep : ℕ → ℕ) (x : ℕ) : List ℕ :=
  mark u rep (2 * x) ++ 3 * x :: mark u rep (2 * x + 1)

private theorem mark_of_closed {a : ℕ} (h : ClosedAt u a) :
    mark u rep a = [3 * rep a + 1, 3 * rep a + 1] := ite_eq_left h

private theorem mark_of_not {a : ℕ} (h : ¬ ClosedAt u a) : mark u rep a = [] := ite_eq_right h

private theorem hat_ne_nil (x : ℕ) : hat u rep x ≠ [] := by simp [hat]

private theorem head?_hat (x : ℕ) :
    (ClosedAt u (2 * x) → (hat u rep x).head? = some (3 * rep (2 * x) + 1)) ∧
      (¬ ClosedAt u (2 * x) → (hat u rep x).head? = some (3 * x)) := by
  constructor
  · intro h
    simp [hat, mark_of_closed h]
  · intro h
    simp [hat, mark_of_not h]

private theorem getLast?_hat (x : ℕ) :
    (ClosedAt u (2 * x + 1) → (hat u rep x).getLast? = some (3 * rep (2 * x + 1) + 1)) ∧
      (¬ ClosedAt u (2 * x + 1) → (hat u rep x).getLast? = some (3 * x)) := by
  constructor
  · intro h
    simp [hat, mark_of_closed h]
  · intro h
    simp [hat, mark_of_not h]

private theorem infix_hat (x : ℕ) :
    (ClosedAt u (2 * x) → [(3 * rep (2 * x) + 1), (3 * rep (2 * x) + 1)] <:+: hat u rep x) ∧
      (ClosedAt u (2 * x + 1) →
        [(3 * rep (2 * x + 1) + 1), (3 * rep (2 * x + 1) + 1)] <:+: hat u rep x) := by
  constructor
  · intro h
    refine ⟨[], 3 * x :: mark u rep (2 * x + 1), ?_⟩
    rw [hat, mark_of_closed h]
    rfl
  · intro h
    refine ⟨mark u rep (2 * x) ++ [3 * x], [], ?_⟩
    rw [hat, mark_of_closed h]
    simp

-- Let `BrandtLaws` hold, let `F` be a `Filler`, and let `u` identify each end `a` with `rep a`.
-- Then some assignment gives `3 * x` the value `t x`, gives `2` the value `k`, gives the letters
-- for the classes with closed walks the values of `F`, and gives `hat u rep x` the value of `x`
-- with the values of `F` inserted.
private theorem exists_assignment (h : BrandtLaws T) (t : ℕ → T) {F : ℕ → WithOne T}
    (hF : Filler u F) (k : T) (hrep : ∀ a, Same u a (rep a)) :
    ∃ r : ℕ → T, (∀ x, r (3 * x) = t x) ∧ r 2 = k ∧
      (∀ a, ClosedAt u a → (r (3 * rep a + 1) : WithOne T) = F a) ∧
      ∀ s, Filled t F s → ∀ x, ev r (hat u rep x) = s x := by
  have h1 : ∀ a, ∃ b : T, ClosedAt u a → F a = b := by
    intro a
    by_cases ha : ClosedAt u a
    · obtain ⟨g, hg⟩ := hF.sq a ha
      exact ⟨g * g, fun _ => hg⟩
    · exact ⟨k, fun h => absurd h ha⟩
  choose f hf using h1
  let r : ℕ → T := fun n => if n % 3 = 0 then t (n / 3) else if n % 3 = 1 then f (n / 3) else k
  have hr₀ : ∀ x, r (3 * x) = t x := by
    intro x
    have h2 : 3 * x % 3 = 0 := by omega
    have h3 : 3 * x / 3 = x := by omega
    simp only [r, h2, h3, ite_true]
  have hr₁ : ∀ a, ClosedAt u a → (r (3 * rep a + 1) : WithOne T) = F a := by
    intro a ha
    have h3 : (3 * rep a + 1) % 3 = 1 := by omega
    have h4 : (3 * rep a + 1) / 3 = rep a := by omega
    simp only [r, h3, h4, one_ne_zero, ite_true, ite_false]
    rw [← hf _ (ha.congr (hrep a)), hF.same _ _ (hrep a)]
  have hmark : ∀ a, ev r (mark u rep a) = F a := by
    intro a
    by_cases ha : ClosedAt u a
    · rw [mark_of_closed ha, ev_cons, ev_cons, ev_nil, mul_one, hr₁ a ha, hF.mul_self h]
    · rw [mark_of_not ha, hF.one a ha, ev_nil]
  refine ⟨r, hr₀, ?_, hr₁, fun s hs x => ?_⟩
  · simp [r]
  · rw [hat, ev_append, ev_cons, hmark, hmark, hr₀, hs x, mul_assoc]

-- If `c d` is a factor of a closed walk, then there is a closed walk at the right end of `c`.
private theorem Walk.closedAt_mid {l : List ℕ} {a c d : ℕ} (h : Walk u l a a) (hF : [c, d] <:+: l) :
    ClosedAt u (2 * c + 1) := by
  obtain ⟨A, B, rfl⟩ := hF
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  refine ⟨d :: B ++ (A ++ [c]), by simp, fun x hx => h.mem x ?_, fun x y hxy => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    tauto
  · rcases pair_infix_append_iff.1 hxy with h1 | h1 | ⟨h1, h2⟩
    · refine h.fac x y ?_
      have := h1.trans (List.suffix_append (A ++ [c]) _).isInfix
      simpa using this
    · refine h.fac x y ?_
      have := h1.trans (List.prefix_append _ (d :: B)).isInfix
      simpa using this
    · refine (h.last x ?_).trans (h.first y ?_)
      · rw [List.getLast?_append, List.getLast?_cons_cons, h1]
        rfl
      · cases A with
        | nil => simpa using h2
        | cons e A => simpa using h2
  · obtain rfl : d = x := by simpa using hx
    exact h.fac c d ⟨A, B, by simp⟩
  · obtain rfl : c = x := by simpa [List.getLast?_append, List.getLast?_cons] using hx
    exact Same.refl _ _

-- If `rep` agrees at ends that `u` identifies, then the factors of length two of the word that
-- `hat u rep` makes from a closed walk are factors of the word that it makes from `u`.
private theorem Walk.infix_flatMap_hat {l : List ℕ} {a : ℕ} (h : Walk u l a a)
    (hrep : ∀ a b, Same u a b → rep a = rep b) {x y : ℕ} (hF : [x, y] <:+: l.flatMap (hat u rep)) :
    [x, y] <:+: u.flatMap (hat u rep) := by
  rw [pair_infix_flatMap_iff hat_ne_nil] at hF ⊢
  rcases hF with ⟨c, hc, h1⟩ | ⟨c, d, h1, h2, h3⟩
  · exact Or.inl ⟨c, h.mem c hc, h1⟩
  · have h4 := h.closedAt_mid h1
    have h5 := h.fac c d h1
    rw [(getLast?_hat c).1 h4, Option.some.injEq] at h2
    rw [(head?_hat d).1 (h4.congr h5), ← hrep _ _ h5, Option.some.injEq] at h3
    rw [← h2, ← h3]
    exact Or.inl ⟨c, h.mem c (h1.mem (.head _)), (infix_hat c).2 h4⟩

-- Let `BrandtLaws` hold, let `F` be a `Filler`, and let `g` be the value of a closed walk at `a`.
-- Then multiplying `F` by the square of `g` at all ends that `u` identifies with `a` gives a
-- `Filler` again and does not change the value of `u`.
private theorem BrandtLaws.insert_walk (h : BrandtLaws T) {t s s' : ℕ → T} {F F' : ℕ → WithOne T}
    (hF : Filler u F) {l : List ℕ} {a : ℕ} (hl : Walk u l a a) {g : T} (hg : ev t l = g)
    (hF₁ : ∀ c, Same u a c → F' c = F c * (g * g)) (hF₂ : ∀ c, ¬ Same u a c → F' c = F c)
    (hs : Filled t F s) (hs' : Filled t F' s') : Filler u F' ∧ ev s u = ev s' u := by
  classical
  have ha : ClosedAt u a := ⟨l, hl⟩
  refine ⟨⟨fun b c hbc => ?_, fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · by_cases hb : Same u a b
    · rw [hF₁ b hb, hF₁ c (hb.trans hbc), hF.same b c hbc]
    · rw [hF₂ b hb, hF₂ c fun h => hb (h.trans hbc.symm), hF.same b c hbc]
  · obtain ⟨f, hf⟩ := hF.sq c hc
    by_cases hac : Same u a c
    · rw [hF₁ c hac, hf]
      exact ⟨_, h.sq_mul_sq_eq f g⟩
    · rw [hF₂ c hac]
      exact ⟨f, hf⟩
  · rw [hF₂ c fun hac => hc (ha.congr hac), hF.one c hc]
  · obtain ⟨rep, hrep₁, hrep₂⟩ := exists_rep u
    obtain ⟨r, hr₀, hr₂, hr₁, hrs⟩ := exists_assignment h t hF (g * g) hrep₁
    let m := 3 * rep a + 1
    let w := u.flatMap (hat u rep)
    let p := l.flatMap (hat u rep)
    have hp : ev r p = ev s l := ev_flatMap (hrs s hs) l
    have hm : (r m : WithOne T) = F a := hr₁ a ha
    -- the closed walk as a word starts and ends with the letter `m`
    have hp₁ : p.head? = some m := by
      obtain ⟨y, l', hl'⟩ := List.exists_cons_of_ne_nil hl.ne
      have hy : l.head? = some y := by rw [hl']; rfl
      have h1 := hl.first y hy
      simp only [p]
      rw [head?_flatMap_of_ne_nil hat_ne_nil, hy]
      simp only [Option.bind_some]
      rw [(head?_hat y).1 (ha.congr h1), ← hrep₂ _ _ h1]
    have hp₂ : p.getLast? = some m := by
      have hy := List.getLast?_eq_some_getLast hl.ne
      have h1 := hl.last _ hy
      simp only [p]
      rw [getLast?_flatMap_of_ne_nil hat_ne_nil, hy]
      simp only [Option.bind_some]
      rw [(getLast?_hat _).1 (ha.congr h1.symm), hrep₂ _ _ h1]
    have hmm : [m, m] <:+: w := by
      obtain ⟨y, l', hl'⟩ := List.exists_cons_of_ne_nil hl.ne
      have hy : l.head? = some y := by rw [hl']; rfl
      have h1 := hl.first y hy
      have h2 := (infix_hat (rep := rep) y).1 (ha.congr h1)
      rw [← hrep₂ _ _ h1] at h2
      exact (pair_infix_flatMap_iff hat_ne_nil).2 (Or.inl ⟨y, hl.mem y (List.mem_of_head? hy), h2⟩)
    have hpw : ∀ x y, [x, y] <:+: m :: (p ++ p) → [x, y] <:+: w := by
      intro x y hF
      rcases pair_infix_cons_iff.1 hF with ⟨rfl, h1⟩ | h1
      · rw [List.head?_append, hp₁] at h1
        obtain rfl : m = y := by simpa using h1
        exact hmm
      · rcases pair_infix_append_iff.1 h1 with h1 | h1 | ⟨h1, h2⟩
        · exact hl.infix_flatMap_hat hrep₂ h1
        · exact hl.infix_flatMap_hat hrep₂ h1
        · rw [hp₂, Option.some.injEq] at h1
          rw [hp₁, Option.some.injEq] at h2
          rw [← h1, ← h2]
          exact hmm
    let ψ₀ : ℕ → List ℕ := fun c => [c]
    let ψ₁ : ℕ → List ℕ := fun c => if c = m then m :: (p ++ p) else [c]
    let ψ₂ : ℕ → List ℕ := fun c => if c = m then m :: 2 :: m :: (p ++ p) else [c]
    let ψ₃ : ℕ → List ℕ := fun c => if c = m then [m, 2, m] else [c]
    have hone : ∀ c x y : ℕ, ¬ [x, y] <:+: [c] := fun c x y hF => absurd hF.length_le (by simp)
    have hlast : ∀ q : List ℕ, (q ++ (p ++ p)).getLast? = some m := by
      intro q
      rw [← List.append_assoc, List.getLast?_append, hp₂]
      rfl
    have hends₀ : ∀ c, (ψ₀ c).head? = some c ∧ (ψ₀ c).getLast? = some c := fun c => ⟨rfl, rfl⟩
    have hends₁ : ∀ c, (ψ₁ c).head? = some c ∧ (ψ₁ c).getLast? = some c := by
      intro c
      by_cases hc : c = m
      · simp only [ψ₁, hc, ite_true]
        exact ⟨rfl, hlast [m]⟩
      · simp [ψ₁, hc]
    have hends₂ : ∀ c, (ψ₂ c).head? = some c ∧ (ψ₂ c).getLast? = some c := by
      intro c
      by_cases hc : c = m
      · simp only [ψ₂, hc, ite_true]
        exact ⟨rfl, hlast [m, 2, m]⟩
      · simp [ψ₂, hc]
    have hends₃ : ∀ c, (ψ₃ c).head? = some c ∧ (ψ₃ c).getLast? = some c := by
      intro c
      by_cases hc : c = m
      · simp [ψ₃, hc]
      · simp [ψ₃, hc]
    have h1 : ev r (w.flatMap ψ₀) = ev r (w.flatMap ψ₁) := by
      refine h.loops.ev_flatMap_eq r hends₀ hends₁ (fun c _ x y hF => absurd hF (hone c x y))
        fun c _ x y hF => Or.inl ?_
      by_cases hc : c = m
      · simp only [ψ₁, hc, ite_true] at hF
        exact hpw x y hF
      · simp only [ψ₁, hc, ite_false] at hF
        exact absurd hF (hone c x y)
    have h2 : ev r (w.flatMap ψ₂) = ev r (w.flatMap ψ₃) := by
      refine h.loops.ev_flatMap_eq r hends₂ hends₃ (fun c hcw x y hF => ?_) fun c hcw x y hF => ?_
      · by_cases hc : c = m
        · simp only [ψ₂, hc, ite_true] at hF
          rcases (pair_infix_append_cons_iff (u := [m, 2])).1 hF with h3 | h3
          · exact Or.inr ⟨c, hcw, by simp only [ψ₃, hc, ite_true]; exact h3⟩
          · exact Or.inl (hpw x y h3)
        · simp only [ψ₂, hc, ite_false] at hF
          exact absurd hF (hone c x y)
      · by_cases hc : c = m
        · simp only [ψ₃, hc, ite_true] at hF
          refine Or.inr ⟨c, hcw, ?_⟩
          simp only [ψ₂, hc, ite_true]
          exact hF.trans (List.prefix_append _ (p ++ p)).isInfix
        · simp only [ψ₃, hc, ite_false] at hF
          exact absurd hF (hone c x y)
    -- the value does not change when the new letter is inserted
    have hEE := hF.mul_self h a
    have hEg := hF.comm h a g
    have h3 : ∀ c, ev r (ψ₁ c) = ev r (ψ₂ c) := by
      intro c
      by_cases hc : c = m
      · obtain ⟨q, hq⟩ := exists_ev_eq s hl.ne
        have h4 := h.absorb_walk hF hs (q * q) l 1 (by
          rw [one_mul, hq, h.sq_mul_sq'])
        rw [one_mul, hg] at h4
        have h5 : ev r (ψ₁ c) = F a * (q * q) := by
          simp only [ψ₁, hc, ite_true]
          rw [ev_cons, ev_append, hm, hp, hq]
        have h6 : ev r (ψ₂ c) = F a * (g * g) * F a * (q * q) := by
          simp only [ψ₂, hc, ite_true]
          rw [ev_cons, ev_cons, ev_cons, ev_append, hm, hp, hq, hr₂, WithOne.coe_mul]
          simp only [mul_assoc]
        rw [h5, h6]
        symm
        calc F a * ((g : WithOne T) * g) * F a * (q * q) = g * g * (F a * F a) * (q * q) := by
              rw [hEg, mul_assoc ((g : WithOne T) * g)]
          _ = F a * (q * q * (g * g)) := by rw [hEE, ← hEg, mul_assoc, h.comm' g q]
          _ = F a * (q * q) := by rw [h4]
      · simp [ψ₁, ψ₂, hc]
    have h4 : ev r (w.flatMap ψ₁) = ev r (w.flatMap ψ₂) := by
      have h5 : ∀ c, ∃ b : T, ev r (ψ₂ c) = b := fun c => exists_ev_eq r fun h0 => by
        have := (hends₂ c).1
        rw [h0] at this
        simp at this
      choose r' hr' using h5
      rw [ev_flatMap hr', ev_flatMap fun c => (h3 c).trans (hr' c)]
    -- the value of the last word
    have h5 : ev r (w.flatMap ψ₃) = ev s' u := by
      have h6 : ∀ c, ∃ b : T, ev r (ψ₃ c) = b := fun c => exists_ev_eq r fun h0 => by
        have := (hends₃ c).1
        rw [h0] at this
        simp at this
      choose r' hr' using h6
      rw [ev_flatMap hr']
      refine ev_flatMap (fun x => ?_) u
      have h7 : ∀ c, c ≠ m → r' c = r c := by
        intro c hc
        apply WithOne.coe_injective
        rw [← hr']
        simp [ψ₃, hc]
      have h8 : (r' m : WithOne T) = F a * (g * g) := by
        rw [← hr']
        simp only [ψ₃, ite_true]
        rw [ev_cons, ev_cons, ev_cons, ev_nil, mul_one, hm, hr₂, WithOne.coe_mul, ← hEg,
          ← mul_assoc, hEE]
      have h9 : ∀ c, ev r' (mark u rep c) = F' c := by
        intro c
        by_cases hc : ClosedAt u c
        · rw [mark_of_closed hc, ev_cons, ev_cons, ev_nil, mul_one]
          by_cases hac : Same u a c
          · rw [← hrep₂ a c hac, h8, hF₁ c hac, ← hF.same a c hac, mul_assoc, ← mul_assoc _ (F a),
              ← hEg, mul_assoc, h.sq_mul_sq', ← mul_assoc, hEE]
          · have h10 : 3 * rep c + 1 ≠ m := by
              intro h11
              have h12 : rep c = rep a := by simp only [m] at h11; omega
              exact hac ((hrep₁ a).trans (h12 ▸ (hrep₁ c).symm))
            rw [h7 _ h10, hr₁ c hc, hF.mul_self h, hF₂ c hac]
        · rw [mark_of_not hc, ev_nil, hF₂ c fun h => hc (ha.congr h), hF.one c hc]
      have h10 : 3 * x ≠ m := by simp only [m]; omega
      rw [hat, ev_append, ev_cons, h9, h9, h7 _ h10, hr₀, hs' x, mul_assoc]
    have h6 : ev r (w.flatMap ψ₀) = ev s u := by
      have h7 : w.flatMap ψ₀ = w := by simp [ψ₀]
      rw [h7]
      exact ev_flatMap (hrs s hs) u
    rw [← h6, h1, h4, h2, h5]

-- Let `BrandtLaws` hold, and let `u` and `v` identify the same ends, have the same letters, and be
-- both empty or both nonempty. If moreover `u` identifies the left ends of their first letters and
-- the right ends of their last letters, then `u` and `v` have the same value at every assignment
-- with the values of a `Filler` inserted.
private theorem BrandtLaws.ev_eq_of_same (h : BrandtLaws T) {v : List ℕ} {t s : ℕ → T}
    {F : ℕ → WithOne T} (hsame : ∀ a b, Same u a b ↔ Same v a b) (hmem : ∀ x, x ∈ u ↔ x ∈ v)
    (hnil : u = [] ↔ v = [])
    (hhead : ∀ x y, u.head? = some x → v.head? = some y → Same u (2 * x) (2 * y))
    (hlast : ∀ x y, u.getLast? = some x → v.getLast? = some y → Same u (2 * x + 1) (2 * y + 1))
    (hF : Filler u F) (hs : Filled t F s) : ev s u = ev s v := by
  obtain ⟨rep, hrep₁, hrep₂⟩ := exists_rep u
  by_cases hu0 : u = []
  · rw [hu0, hnil.1 hu0]
  have hv0 : v ≠ [] := fun h => hu0 (hnil.2 h)
  obtain ⟨x₀, u', hu'⟩ := List.exists_cons_of_ne_nil hu0
  obtain ⟨y₀, v', hv'⟩ := List.exists_cons_of_ne_nil hv0
  -- closed walks from parts of a word
  have hK : ∀ {w A R B : List ℕ} {x y : ℕ}, (∀ a b, Same w a b → Same u a b) →
      (∀ x ∈ w, x ∈ u) → w = A ++ y :: R ++ x :: B → Same u (2 * y) (2 * x) →
        ClosedAt u (2 * x) := by
    intro w A R B x y hw hwu e hyx
    subst e
    refine ⟨y :: R, by simp, fun z hz => hwu z (by simp at hz ⊢; tauto), fun c d hF => hw _ _ ?_,
      fun z hz => ?_, fun z hz => hw _ _ ?_⟩
    · exact Same.of_infix (hF.trans (List.infix_append A _ (x :: B)))
    · obtain rfl : y = z := by simpa using hz
      exact hyx.symm
    · have h1 := (pair_infix_append_iff (V := x :: B)).2 (Or.inr (Or.inr ⟨hz, rfl⟩))
      replace h1 := h1.trans (List.suffix_append A _).isInfix
      rw [← List.append_assoc] at h1
      exact Same.of_infix h1
  have hK' : ∀ {w A R B : List ℕ} {x y : ℕ}, (∀ a b, Same w a b → Same u a b) →
      (∀ x ∈ w, x ∈ u) → w = A ++ x :: R ++ y :: B → Same u (2 * x + 1) (2 * y + 1) →
        ClosedAt u (2 * x + 1) := by
    intro w A R B x y hw hwu e hyx
    subst e
    refine ⟨R ++ [y], by simp, fun z hz => hwu z (by simp at hz ⊢; tauto),
      fun c d hF => hw _ _ ?_, fun z hz => hw _ _ ?_, fun z hz => ?_⟩
    · have h1 := hF.trans (List.infix_append (A ++ [x]) _ B)
      simpa using Same.of_infix h1
    · have h1 := (pair_infix_append_iff (U := [x])).2 (Or.inr (Or.inr ⟨rfl, hz⟩))
      replace h1 := h1.trans (List.infix_append A _ B)
      simpa using Same.of_infix h1
    · obtain rfl : y = z := by simpa using hz
      exact hyx.symm
  have hK'' : ∀ {w A R B : List ℕ} {c d : ℕ}, (∀ a b, Same w a b → Same u a b) →
      (∀ x ∈ w, x ∈ u) → w = A ++ (d :: R ++ [c]) ++ B → Same u (2 * c + 1) (2 * d) →
        ClosedAt u (2 * c + 1) := by
    intro w A R B c d hw hwu e hcd
    subst e
    refine ⟨d :: R ++ [c], by simp, fun z hz => hwu z (by
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inr hz)),
      fun x y hF => hw _ _ (Same.of_infix (hF.trans (List.infix_append A _ B))),
      fun z hz => ?_, fun z hz => ?_⟩
    · obtain rfl : d = z := by simpa using hz
      exact hcd
    · rw [List.getLast?_append] at hz
      obtain rfl : c = z := by simpa using hz
      exact Same.refl _ _
  -- a factor at an end without closed walks
  have hfac : ∀ {w w' : List ℕ}, (∀ a b, Same w a b → Same u a b) →
      (∀ a b, Same w' a b → Same u a b) → (∀ x ∈ w, x ∈ w') → (∀ x ∈ w', x ∈ u) →
        ∀ c d, [c, d] <:+: w → ¬ ClosedAt u (2 * c + 1) → [c, d] <:+: w' := by
    intro w w' hw hw' hww hwu c d hF hc
    have hcd := hw _ _ (Same.of_infix hF)
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem (hww c (hF.mem (.head _)))
    rcases List.mem_append.1 (hww d (hF.mem (.tail _ (.head _)))) with hd | hd
    · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hd
      exact absurd (hK'' hw' hwu (A := P₁) (R := P₂) (B := Q) (by simp) hcd) hc
    · rcases List.mem_cons.1 hd with rfl | hd
      · refine absurd ⟨[d], by simp, fun z hz => ?_, fun x y hF => ?_, fun z hz => ?_,
          fun z hz => ?_⟩ hc
        · rw [List.mem_singleton.1 hz]
          exact hwu d (by simp)
        · exact absurd hF.length_le (by simp)
        · obtain rfl : d = z := by simpa using hz
          exact hcd
        · obtain rfl : d = z := by simpa using hz
          exact Same.refl _ _
      · cases Q with
        | nil => simp at hd
        | cons e Q =>
          have hce : Same u (2 * c + 1) (2 * e) := hw' _ _ (Same.of_infix ⟨P, Q, by simp⟩)
          rcases List.mem_cons.1 hd with rfl | hd
          · exact ⟨P, Q, by simp⟩
          · obtain ⟨R, R', rfl⟩ := List.append_of_mem hd
            have h1 := hK hw' hwu (A := P ++ [c]) (R := R) (B := R') (x := d) (y := e) (by simp)
              (hce.symm.trans hcd)
            exact absurd (h1.congr hcd.symm) hc
  have hus : ∀ a b, Same u a b → Same u a b := fun _ _ h => h
  have hvs : ∀ a b, Same v a b → Same u a b := fun a b => (hsame a b).2
  -- the words with letters for the idempotents
  obtain ⟨r, -, -, -, hrs⟩ := exists_assignment h t hF (t 0) hrep₁
  rw [← ev_flatMap (hrs s hs) u, ← ev_flatMap (hrs s hs) v]
  refine h.loops.ev_eq r _ _ _ le_rfl ?_ ?_ fun x y => ?_
  · have hx : u.head? = some x₀ := by rw [hu']; rfl
    have hy : v.head? = some y₀ := by rw [hv']; rfl
    have hxy := hhead x₀ y₀ hx hy
    rw [head?_flatMap_of_ne_nil hat_ne_nil, head?_flatMap_of_ne_nil hat_ne_nil, hx, hy]
    simp only [Option.bind_some]
    by_cases hc : ClosedAt u (2 * x₀)
    · rw [(head?_hat x₀).1 hc, (head?_hat y₀).1 (hc.congr hxy), hrep₂ _ _ hxy]
    · have hc' : ¬ ClosedAt u (2 * y₀) := fun h => hc (h.congr hxy.symm)
      rw [(head?_hat x₀).2 hc, (head?_hat y₀).2 hc']
      have hyu : y₀ ∈ u := (hmem y₀).2 (List.mem_of_head? hy)
      rw [hu'] at hyu
      rcases List.mem_cons.1 hyu with h1 | h1
      · rw [h1]
      · obtain ⟨A, B, rfl⟩ := List.append_of_mem h1
        exact absurd (hK hus (fun _ h => h) (A := []) (R := A) (B := B) (by rw [hu']; rfl) hxy) hc'
  · obtain ⟨u'', x₁, hu''⟩ : ∃ u'' x₁, u = u'' ++ [x₁] :=
      ⟨_, _, (List.dropLast_append_getLast hu0).symm⟩
    obtain ⟨v'', y₁, hv''⟩ : ∃ v'' y₁, v = v'' ++ [y₁] :=
      ⟨_, _, (List.dropLast_append_getLast hv0).symm⟩
    have hx : u.getLast? = some x₁ := by rw [hu'']; simp
    have hy : v.getLast? = some y₁ := by rw [hv'']; simp
    have hxy := hlast x₁ y₁ hx hy
    rw [getLast?_flatMap_of_ne_nil hat_ne_nil, getLast?_flatMap_of_ne_nil hat_ne_nil, hx, hy]
    simp only [Option.bind_some]
    by_cases hc : ClosedAt u (2 * x₁ + 1)
    · rw [(getLast?_hat x₁).1 hc, (getLast?_hat y₁).1 (hc.congr hxy), hrep₂ _ _ hxy]
    · have hc' : ¬ ClosedAt u (2 * y₁ + 1) := fun h => hc (h.congr hxy.symm)
      rw [(getLast?_hat x₁).2 hc, (getLast?_hat y₁).2 hc']
      have hyu : y₁ ∈ u := (hmem y₁).2 (List.mem_of_getLast? hy)
      rw [hu''] at hyu
      rcases List.mem_append.1 hyu with h1 | h1
      · obtain ⟨A, B, rfl⟩ := List.append_of_mem h1
        exact absurd
          (hK' hus (fun _ h => h) (A := A) (R := B) (B := []) (by rw [hu'']) hxy.symm) hc'
      · rw [List.mem_singleton.1 h1]
  · have hmid : ∀ {w w' : List ℕ}, (∀ a b, Same w a b → Same u a b) →
        (∀ a b, Same w' a b → Same u a b) → (∀ x ∈ w, x ∈ w') → (∀ x ∈ w', x ∈ u) →
          [x, y] <:+: w.flatMap (hat u rep) → [x, y] <:+: w'.flatMap (hat u rep) := by
      intro w w' hw hw' hww hwu hF
      rw [pair_infix_flatMap_iff hat_ne_nil] at hF ⊢
      rcases hF with ⟨c, hc, h1⟩ | ⟨c, d, h1, h2, h3⟩
      · exact Or.inl ⟨c, hww c hc, h1⟩
      · by_cases hc : ClosedAt u (2 * c + 1)
        · have h4 := hw _ _ (Same.of_infix h1)
          rw [(getLast?_hat c).1 hc, Option.some.injEq] at h2
          rw [(head?_hat d).1 (hc.congr h4), ← hrep₂ _ _ h4, Option.some.injEq] at h3
          rw [← h2, ← h3]
          exact Or.inl ⟨c, hww c (h1.mem (.head _)), (infix_hat c).2 hc⟩
        · exact Or.inr ⟨c, d, hfac hw hw' hww hwu c d h1 hc, h2, h3⟩
    exact ⟨hmid hus hvs (fun x => (hmem x).1) fun x => (hmem x).2,
      hmid hvs hus (fun x => (hmem x).2) fun _ h => h⟩

end Hat

-- Let `BrandtLaws` hold, let `F` be a `Filler`, and let `g e` be the value of a closed walk at `e`
-- for each `e` in `E`. Then multiplying `F` by the products `classProd u g E` does not change the
-- value of `u`.
private theorem BrandtLaws.insert_list (h : BrandtLaws T) {u : List ℕ} {t : ℕ → T} {W : ℕ → List ℕ}
    {g : ℕ → T} (E : List ℕ) : ∀ (F : ℕ → WithOne T) (s s' : ℕ → T),
      (∀ e ∈ E, Walk u (W e) e e ∧ ev t (W e) = g e) → Filler u F → Filled t F s →
        Filled t (fun c => F c * classProd u g E c) s' → ev s u = ev s' u := by
  classical
  induction E with
  | nil =>
    intro F s s' _ _ hs hs'
    refine ev_congr fun x _ => WithOne.coe_injective ?_
    rw [hs x, hs' x]
    simp [classProd_nil]
  | cons e E ih =>
    intro F s s' hE hF hs hs'
    let F₁ : ℕ → WithOne T := fun c => if Same u e c then F c * (g e * g e) else F c
    obtain ⟨s₁, hs₁⟩ := exists_filled t F₁
    have h1 : ∀ c, Same u e c → F₁ c = F c * (g e * g e) := fun c hc => ite_eq_left hc
    have h2 : ∀ c, ¬ Same u e c → F₁ c = F c := fun c hc => ite_eq_right hc
    obtain ⟨hw, hg⟩ := hE e List.mem_cons_self
    obtain ⟨h3, h4⟩ := h.insert_walk hF hw hg h1 h2 hs hs₁
    rw [h4]
    refine ih F₁ s₁ s' (fun d hd => hE d (List.mem_cons_of_mem _ hd)) h3 hs₁ fun x => ?_
    have h5 : ∀ c, F c * classProd u g (e :: E) c = F₁ c * classProd u g E c := by
      intro c
      by_cases hc : Same u e c
      · rw [h1 c hc, classProd_cons_of_same g E hc, mul_assoc (F c)]
      · rw [h2 c hc, classProd_cons_of_not g E hc]
    rw [hs' x]
    simp only [h5]

-- A semigroup that satisfies `BrandtLaws` and `DetectsMatch` has a basis of identities in few
-- letters.
theorem BrandtLaws.fewLetterBased (h : BrandtLaws S) (hd : DetectsMatch S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv t => ?_⟩
  have hB := h.of_follows hT
  have hsame := hd.same_iff huv
  have hmem := hd.mem_iff huv
  have : Nonempty S := Exists.nonempty hd
  have hnil := Sat.nil_iff huv
  have hsame' : Same u = Same v := by
    funext a b
    exact propext (hsame a b)
  have hwalk : ∀ l a b, Walk u l a b ↔ Walk v l a b := by
    intro l a b
    constructor
    · intro hw
      exact ⟨hw.ne, fun x hx => (hmem x).1 (hw.mem x hx), hsame' ▸ hw.fac, hsame' ▸ hw.first,
        hsame' ▸ hw.last⟩
    · intro hw
      exact ⟨hw.ne, fun x hx => (hmem x).2 (hw.mem x hx), hsame' ▸ hw.fac, hsame' ▸ hw.first,
        hsame' ▸ hw.last⟩
  have hprod : ∀ (g : ℕ → T) (E : List ℕ) (c : ℕ), classProd u g E c = classProd v g E c := by
    intro g E c
    unfold classProd
    rw [hsame']
  obtain ⟨E, W, g, hE, hE', hs⟩ := hB.exists_family t u
  obtain ⟨E₁, W₁, g₁, hE₁, hE₁', hs₁⟩ := hB.exists_family t v
  have hF := hB.filler_classProd g (fun e he => ⟨_, (hE e he).1⟩) hE'
  have hF₁ := hB.filler_classProd g₁ (fun e he => ⟨_, (hE₁ e he).1⟩) hE₁'
  obtain ⟨s, hsF⟩ := exists_filled t (classProd u g E)
  obtain ⟨s₁, hsF₁⟩ := exists_filled t (classProd v g₁ E₁)
  obtain ⟨s₂, hsF₂⟩ := exists_filled t fun c => classProd u g E c * classProd u g₁ E₁ c
  -- all closed walks for both words
  have h1 : ev s u = ev s₂ u := hB.insert_list (W := W₁) E₁ _ s s₂
    (fun e he => ⟨(hwalk _ _ _).2 (hE₁ e he).1, (hE₁ e he).2⟩) hF hsF hsF₂
  have hcomm : ∀ c, classProd u g E c * classProd u g₁ E₁ c =
      classProd v g₁ E₁ c * classProd v g E c := by
    intro c
    rw [← hprod, ← hprod]
    clear hsF₂ h1 hs₁ hF₁ hE₁ hE₁' hsF₁
    induction E₁ with
    | nil => simp [classProd_nil]
    | cons e E₁ ih =>
      by_cases hc : Same u e c
      · rw [classProd_cons_of_same g₁ E₁ hc, ← mul_assoc, hB.classProd_comm, mul_assoc, ih]
        simp only [mul_assoc]
      · rw [classProd_cons_of_not g₁ E₁ hc, ih]
  have h2 : ev s₁ v = ev s₂ v := hB.insert_list (W := W) E _ s₁ s₂
    (fun e he => ⟨(hwalk _ _ _).1 (hE e he).1, (hE e he).2⟩) hF₁ hsF₁ fun x => by
      rw [hsF₂ x]
      simp only [hcomm]
  have hF₂ : Filler u fun c => classProd u g E c * classProd u g₁ E₁ c := by
    refine ⟨fun a b hab => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · simp only [classProd_congr g E hab, classProd_congr g₁ E₁ hab]
    · obtain ⟨x, hx⟩ := hF.sq a ha
      obtain ⟨y, hy⟩ := hF₁.sq a (by
        obtain ⟨l, hl⟩ := ha
        exact ⟨l, (hwalk _ _ _).1 hl⟩)
      simp only [hx, hprod g₁, hy]
      exact ⟨_, hB.sq_mul_sq_eq x y⟩
    · simp only [hprod g₁]
      rw [hF.one a ha, hF₁.one a fun ⟨l, hl⟩ => ha ⟨l, (hwalk _ _ _).2 hl⟩, one_mul]
  rw [hs s hsF, h1, hs₁ s₁ hsF₁, h2]
  refine hB.ev_eq_of_same hsame hmem hnil (fun x y hx hy χ hχ => ?_) (fun x y hx hy χ hχ => ?_) hF₂
    hsF₂
  · have hu0 : u ≠ [] := by rintro rfl; simp at hx
    have hv0 : v ≠ [] := by rintro rfl; simp at hy
    exact ((hd.compat huv hχ).2 x y _ _ hx hy (List.getLast?_eq_some_getLast hu0)
      (List.getLast?_eq_some_getLast hv0)).1
  · obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl; simp at hx)
    obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp at hy)
    exact ((hd.compat huv hχ).2 a b x y rfl rfl hx hy).2

end MathlibExt.Algebra.SemigroupIdentities.Internal
