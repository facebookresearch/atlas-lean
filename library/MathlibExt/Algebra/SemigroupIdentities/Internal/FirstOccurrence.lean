/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Parity

/-!
# Semigroups that detect the order of first occurrences

A word is a sequence of letters that occur for the first time, with blocks of old letters between
them. This file treats semigroups that detect the new letters and for which a block of old letters
only counts by whether it is empty, by its last letter, or by whether the first letter of the word
occurs in it. A semigroup that satisfies `GapLaws`, `LastLaws` or `HeadLaws` has a basis of
identities in few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- There are an idempotent `e`, elements `z`, `y` and disjoint sets `P`, `Q` with `z ∈ P`,
-- `e * z ∈ P`, `y ∈ Q`, `e * y ∈ Q` and `e ∉ P` that are closed under products with `e`, `z` and
-- `y` on the right.
def DetectsNew (S : Type) [Semigroup S] : Prop :=
  ∃ (e z y : S) (P Q : Set S), e * e = e ∧ z ∈ P ∧ e * z ∈ P ∧ y ∈ Q ∧ e * y ∈ Q ∧ e ∉ P ∧
    (∀ s ∈ P, s ∉ Q) ∧ (∀ s ∈ P, s * e ∈ P ∧ s * z ∈ P ∧ s * y ∈ P) ∧
      ∀ s ∈ Q, s * e ∈ Q ∧ s * z ∈ Q ∧ s * y ∈ Q

private theorem mul_ev_mem {P : Set S} {f : ℕ → S} {W : List ℕ} (hP : ∀ s ∈ P, ∀ j ∈ W, s * f j ∈ P)
    {s : S} (hs : s ∈ P) : ∃ s' ∈ P, (s : WithOne S) * ev f W = s' := by
  induction W generalizing s with
  | nil => exact ⟨s, hs, by simp⟩
  | cons j W ih =>
    obtain ⟨s', h1, h2⟩ := ih (fun s hs k hk => hP s hs k (List.mem_cons_of_mem _ hk))
      (hP s hs j List.mem_cons_self)
    exact ⟨s', h1, by rw [← h2, ev_cons, WithOne.coe_mul, mul_assoc]⟩

-- Let `P` contain `z` and `e * z` and be closed under products with the values of the letters of
-- `u` on the right. If the letters of `p` are read as the idempotent `e` and `x` as `z`, then the
-- value of `p x u` lies in `P`.
private theorem ev_new_mem {e z : S} {P : Set S} (he : e * e = e) (hz : z ∈ P) (hez : e * z ∈ P)
    {f : ℕ → S} {p u : List ℕ} {x : ℕ} (hp : ∀ j ∈ p, f j = e) (hx : f x = z)
    (hP : ∀ s ∈ P, ∀ j ∈ u, s * f j ∈ P) : ∃ s ∈ P, ev f (p ++ x :: u) = s := by
  rw [ev_append, ev_cons, hx, ← mul_assoc]
  rcases ev_eq_one_or he hp with h | h <;> rw [h]
  · rw [one_mul]
    exact mul_ev_mem hP hz
  · rw [← WithOne.coe_mul]
    exact mul_ev_mem hP hez

private theorem DetectsNew.not_new (h : DetectsNew S) {p q u : List ℕ} {x : ℕ} (hxp : x ∉ p)
    (hxq : x ∉ q) : ¬ Sat S (p ++ x :: u) q := by
  intro hS
  obtain ⟨e, z, y, P, Q, he, hz, hez, hy, hey, heP, hPQ, hP, hQ⟩ := h
  have hne : ∀ {l : List ℕ}, x ∉ l → ∀ j ∈ l, (if j = x then z else e) = e := fun hl j hj =>
    ite_eq_right (by rintro rfl; exact hl hj)
  obtain ⟨s, hs, hs'⟩ := ev_new_mem (f := fun j => if j = x then z else e) (u := u) he hz hez
    (hne hxp) (ite_eq_left rfl) fun s hs j _ => by
      by_cases hj : j = x
      · simpa [hj] using (hP s hs).2.1
      · simpa [hj] using (hP s hs).1
  have h1 := hS fun j => if j = x then z else e
  rw [hs'] at h1
  rcases ev_eq_one_or he (hne hxq) with h2 | h2 <;> rw [h2] at h1
  · exact WithOne.coe_ne_one h1
  · exact heP ((WithOne.coe_injective h1) ▸ hs)

private theorem DetectsNew.new_eq (h : DetectsNew S) {p q u v : List ℕ} {x y : ℕ} (hxp : x ∉ p)
    (hyp : y ∉ p) (hxq : x ∉ q) (hyq : y ∉ q) (hS : Sat S (p ++ x :: u) (q ++ y :: v)) : x = y := by
  by_contra hxy
  obtain ⟨e, z, y', P, Q, he, hz, hez, hy, hey, heP, hPQ, hP, hQ⟩ := h
  let f : ℕ → S := fun j => if j = x then z else if j = y then y' else e
  have hl : ∀ j, f j = e ∨ f j = z ∨ f j = y' := by
    intro j
    by_cases hj : j = x
    · simp [f, hj]
    · by_cases hj' : j = y
      · subst hj'
        simp [f, hj]
      · simp [f, hj, hj']
  have hne : ∀ {l : List ℕ}, x ∉ l → y ∉ l → ∀ j ∈ l, f j = e := by
    intro l hx hy j hj
    have h1 : j ≠ x := by rintro rfl; exact hx hj
    have h2 : j ≠ y := by rintro rfl; exact hy hj
    simp [f, h1, h2]
  obtain ⟨s, hs, hs'⟩ := ev_new_mem (f := f) (u := u) (x := x) he hz hez (hne hxp hyp)
    (by simp [f])
    fun s hs j _ => by
      rcases hl j with hj | hj | hj <;> rw [hj]
      exacts [(hP s hs).1, (hP s hs).2.1, (hP s hs).2.2]
  obtain ⟨r, hr, hr'⟩ := ev_new_mem (f := f) (u := v) (x := y) he hy hey (hne hxq hyq)
    (by simp [f, Ne.symm hxy]) fun s hs j _ => by
      rcases hl j with hj | hj | hj <;> rw [hj]
      exacts [(hQ s hs).1, (hQ s hs).2.1, (hQ s hs).2.2]
  have h1 := hS f
  rw [hs', hr'] at h1
  exact hPQ s hs ((WithOne.coe_injective h1) ▸ hr)

-- Let `S` satisfy `DetectsNew`. Consider all words `p` whose last letter occurs only once in `p`,
-- and all words `D` and `E` in the letters of `p`, and suppose that both `S` and `T` satisfy
-- `p D = p E` whenever `S` satisfies this identity or some identity `p D x u = p E x v` where `x`
-- is not a letter of `p`. Then `T` satisfies every identity of `S`.
private theorem DetectsNew.sat (h : DetectsNew S)
    (block : ∀ p D E : List ℕ, (∃ p₀ l, p = p₀ ++ [l] ∧ l ∉ p₀) → (∀ i ∈ D, i ∈ p) →
      (∀ i ∈ E, i ∈ p) → ((∃ x u v, x ∉ p ∧ Sat S (p ++ D ++ x :: u) (p ++ E ++ x :: v)) ∨
        Sat S (p ++ D) (p ++ E)) → Sat S (p ++ D) (p ++ E) ∧ Sat T (p ++ D) (p ++ E))
    {u v : List ℕ} (huv : Sat S u v) : Sat T u v := by
  have main : ∀ (n : ℕ) (p u v : List ℕ), u.length ≤ n → (∃ p₀ l, p = p₀ ++ [l] ∧ l ∉ p₀) →
      Sat S (p ++ u) (p ++ v) → Sat T (p ++ u) (p ++ v) := by
    intro n
    induction n with
    | zero =>
      intro p u v hn hp hS
      have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
      subst hu
      obtain ⟨E, v₂, rfl, hE, hv₂⟩ := exists_split p v
      rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
      · exact (block p [] (E ++ []) hp (by simp) (by simpa using hE) (Or.inr hS)).2
      · refine absurd (fun z => ?_) (h.not_new (p := p ++ E) (q := p) (u := v₃) (x := y) ?_ hy)
        · simpa using (hS z).symm
        · rw [List.mem_append, not_or]
          exact ⟨hy, fun h => hy (hE y h)⟩
    | succ n ih =>
      intro p u v hn hp hS
      obtain ⟨D, u₂, rfl, hD, hu₂⟩ := exists_split p u
      obtain ⟨E, v₂, rfl, hE, hv₂⟩ := exists_split p v
      have hnew : ∀ {x : ℕ} {D : List ℕ}, x ∉ p → (∀ i ∈ D, i ∈ p) → x ∉ p ++ D := by
        intro x D hx hD
        rw [List.mem_append, not_or]
        exact ⟨hx, fun h => hx (hD x h)⟩
      rcases hu₂ with rfl | ⟨x, u₃, rfl, hx⟩
      · rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
        · exact (block p (D ++ []) (E ++ []) hp (by simpa using hD) (by simpa using hE)
            (Or.inr hS)).2
        · refine absurd (fun z => ?_) (h.not_new (p := p ++ E) (q := p ++ D) (u := v₃)
            (hnew hy hE) (hnew hy hD))
          simpa using (hS z).symm
      · rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
        · refine absurd (fun z => ?_) (h.not_new (p := p ++ D) (q := p ++ E) (u := u₃)
            (hnew hx hD) (hnew hx hE))
          simpa using hS z
        · rw [← List.append_assoc, ← List.append_assoc] at hS ⊢
          obtain rfl := h.new_eq (hnew hx hD) (hnew hy hD) (hnew hx hE) (hnew hy hE) hS
          obtain ⟨h1, h2⟩ := block p D E hp hD hE (Or.inl ⟨x, u₃, v₃, hx, hS⟩)
          have e : ∀ w : List ℕ, (p ++ D ++ [x]) ++ w = (p ++ D) ++ x :: w := fun w => by simp
          have h3 : Sat S ((p ++ D ++ [x]) ++ u₃) ((p ++ D ++ [x]) ++ v₃) := fun z => by
            rw [e, e, hS z, ev_append z (p ++ E), ev_append z (p ++ D), h1 z]
          have h4 := ih (p ++ D ++ [x]) u₃ v₃ (by simp at hn; omega) ⟨p ++ D, x, rfl, hnew hx hD⟩ h3
          intro t
          rw [← e, h4, e, ev_append t (p ++ D), ev_append t (p ++ E), h2]
  cases u with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons y v => exact absurd (Sat.symm huv) (h.not_new (p := []) (q := []) (by simp) (by simp))
  | cons x u =>
    cases v with
    | nil => exact absurd huv (h.not_new (p := []) (q := []) (by simp) (by simp))
    | cons y v =>
      obtain rfl : x = y := h.new_eq (p := []) (q := []) (by simp) (by simp) (by simp) (by simp) huv
      exact main _ [x] u v le_rfl ⟨[], x, rfl, by simp⟩ huv

/-! ### Blocks that only count as empty or nonempty -/

-- There are an idempotent `e`, elements `a = e * a` and `z`, and a set `B` without `a` such that
-- products with `e` and `a` on the right lead from `a` and `B` into `B`, and products with `z` on
-- the right lead from `a` into `C` and from `B` into `D`, where `C` and `D` are disjoint sets that
-- are closed under products with `e`, `a` and `z` on the right.
def DetectsGap (S : Type) [Semigroup S] : Prop :=
  ∃ (e a z : S) (B C D : Set S), e * e = e ∧ e * a = a ∧ a ∉ B ∧ a * e ∈ B ∧ a * a ∈ B ∧
    (∀ s ∈ B, s * e ∈ B ∧ s * a ∈ B ∧ s * z ∈ D) ∧ a * z ∈ C ∧ (∀ s ∈ C, s ∉ D) ∧
      (∀ s ∈ C, s * e ∈ C ∧ s * a ∈ C ∧ s * z ∈ C) ∧ ∀ s ∈ D, s * e ∈ D ∧ s * a ∈ D ∧ s * z ∈ D

-- The laws `x b y c x = x b y c y` and `x b x x = x b x`, and the conditions `DetectsNew` and
-- `DetectsGap`.
structure GapLaws (S : Type) [Semigroup S] : Prop where
  -- The law `x b y c x = x b y c y`.
  any : ∀ (x y : S) (b c : WithOne S), (x : WithOne S) * b * y * c * x = x * b * y * c * y
  -- The law `x b x x = x b x`.
  twice : ∀ (x : S) (b : WithOne S), (x : WithOne S) * b * x * x = x * b * x
  -- The condition `DetectsNew` holds.
  new : DetectsNew S
  -- The condition `DetectsGap` holds.
  gap : DetectsGap S

private theorem DetectsGap.eq_nil (h : DetectsGap S) {p₀ D E : List ℕ} {l : ℕ} (hl : l ∉ p₀)
    (hD : ∀ i ∈ D, i ∈ p₀ ++ [l]) (hE : ∀ i ∈ E, i ∈ p₀ ++ [l])
    (hS : (∃ x u v, x ∉ p₀ ++ [l] ∧
      Sat S (p₀ ++ [l] ++ D ++ x :: u) (p₀ ++ [l] ++ E ++ x :: v)) ∨
        Sat S (p₀ ++ [l] ++ D) (p₀ ++ [l] ++ E)) (hD0 : D = []) : E = [] := by
  obtain ⟨e, a, z, B, C, C', he, hea, haB, hae, haa, hB, haz, hCC, hC, hC'⟩ := h
  by_contra hE0
  subst hD0
  -- values of the two beginnings
  have key : ∀ f : ℕ → S, f l = a → (∀ i ∈ p₀, f i = e) →
      ev f (p₀ ++ [l]) = a ∧ ∃ s ∈ B, ev f (p₀ ++ [l] ++ E) = s := by
    intro f hfl hfp
    have h1 : ev f (p₀ ++ [l]) = a := by
      rw [ev_append, ev_cons, ev_nil, mul_one, hfl]
      rcases ev_eq_one_or he hfp with h | h <;> rw [h]
      · exact one_mul _
      · rw [← WithOne.coe_mul, hea]
    refine ⟨h1, ?_⟩
    have hf : ∀ i ∈ E, f i = e ∨ f i = a := by
      intro i hi
      rcases List.mem_append.1 (hE i hi) with h | h
      · exact Or.inl (hfp i h)
      · rw [List.mem_singleton.1 h]
        exact Or.inr hfl
    obtain ⟨j, E, rfl⟩ := List.exists_cons_of_ne_nil hE0
    have h2 : a * f j ∈ B := by
      rcases hf j List.mem_cons_self with h | h <;> rw [h]
      exacts [hae, haa]
    obtain ⟨s, hs, hs'⟩ := mul_ev_mem (f := f) (W := E) (P := B) (fun s hs k hk => by
      rcases hf k (List.mem_cons_of_mem _ hk) with h | h <;> rw [h]
      exacts [(hB s hs).1, (hB s hs).2.1]) h2
    exact ⟨s, hs, by rw [ev_append, h1, ev_cons, ← mul_assoc, ← WithOne.coe_mul, hs']⟩
  rcases hS with ⟨x, u, v, hx, hS⟩ | hS
  · have hxl : x ≠ l := by rintro rfl; exact hx (by simp)
    let f : ℕ → S := fun j => if j = l then a else if j = x then z else e
    have hf : ∀ j, f j = e ∨ f j = a ∨ f j = z := by
      intro j
      by_cases hj : j = l
      · simp [f, hj]
      · by_cases hj' : j = x
        · subst hj'
          simp [f, hj]
        · simp [f, hj, hj']
    obtain ⟨h1, s, hs, h2⟩ := key f (by simp [f]) fun i hi => by
      have h3 : i ≠ l := by rintro rfl; exact hl hi
      have h4 : i ≠ x := by rintro rfl; exact hx (by simp [hi])
      simp [f, h3, h4]
    have h3 := hS f
    have hfx : f x = z := by simp [f, hxl]
    rw [List.append_nil, ev_append, h1, ev_append, h2, ev_cons, ev_cons, hfx, ← mul_assoc,
      ← mul_assoc, ← WithOne.coe_mul, ← WithOne.coe_mul] at h3
    obtain ⟨r, hr, hr'⟩ := mul_ev_mem (f := f) (W := u) (P := C) (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC s hs).1, (hC s hs).2.1, (hC s hs).2.2]) haz
    obtain ⟨r', hr2, hr3⟩ := mul_ev_mem (f := f) (W := v) (P := C') (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC' s hs).1, (hC' s hs).2.1, (hC' s hs).2.2]) (hB s hs).2.2
    rw [hr', hr3] at h3
    exact hCC r hr ((WithOne.coe_injective h3) ▸ hr2)
  · obtain ⟨h1, s, hs, h2⟩ := key (fun j => if j = l then a else e) (by simp) fun i hi => by
      have h3 : i ≠ l := by rintro rfl; exact hl hi
      simp [h3]
    have h3 := hS fun j => if j = l then a else e
    rw [List.append_nil, h1, h2] at h3
    exact haB ((WithOne.coe_injective h3) ▸ hs)

-- If the laws `x b y c x = x b y c y` and `x b x x = x b x` hold and `D` is a nonempty word in the
-- letters of `p`, then `p D` has the same value as `p l` for every letter `l` of `p`.
private theorem ev_block_any (h₁ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * x =
      x * b * y * c * y) (h₂ : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x * x = x * b * x)
    (t : ℕ → T) {l : ℕ} (D : List ℕ) : ∀ p : List ℕ, l ∈ p → (∀ i ∈ D, i ∈ p) → D ≠ [] →
      ev t (p ++ D) = ev t (p ++ [l]) := by
  have hone : ∀ (p : List ℕ) (i : ℕ), l ∈ p → i ∈ p → ev t (p ++ [i]) = ev t (p ++ [l]) := by
    intro p i hl hi
    by_cases hil : i = l
    · rw [hil]
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hl
        have := congrArg (ev t A₁ * ·) (h₁ (t l) (t i) (ev t A₂) (ev t B))
        simpa [mul_assoc] using this.symm
      · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hl).resolve_left (Ne.symm hil))
        have := congrArg (ev t A * ·) (h₁ (t i) (t l) (ev t B₁) (ev t B₂))
        simpa [mul_assoc] using this
  induction D with
  | nil => exact fun _ _ _ h => absurd rfl h
  | cons i D ih =>
    intro p hl hD _
    have hi := hD i List.mem_cons_self
    by_cases hD0 : D = []
    · rw [hD0]
      exact hone p i hl hi
    · have h3 := ih (p ++ [i]) (by simp [hl]) (fun j hj => by simp [hD j (by simp [hj])]) hD0
      have h4 : ev t (p ++ [l] ++ [l]) = ev t (p ++ [l]) := by
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hl
        have := congrArg (ev t A * ·) (h₂ (t l) (ev t B))
        simpa [mul_assoc] using this
      have h5 : ev t (p ++ i :: D) = ev t (p ++ [i] ++ D) := by simp
      rw [h5, h3, ev_append, hone p i hl hi, ← ev_append, h4]

-- A semigroup that satisfies `GapLaws` has a basis of identities in few letters.
theorem GapLaws.fewLetterBased (h : GapLaws S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv => ?_⟩
  have h₁ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * x = x * b * y * c * y := by
    intro x y b c
    obtain ⟨t, B, C, rfl, rfl, rfl, rfl, ht⟩ := Follows.sat_slots₂ hT
      (fun B C => 0 :: B ++ 1 :: C ++ [0]) (fun B C => 0 :: B ++ 1 :: C ++ [1])
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.any (z 0) (z 1) (ev z B) (ev z C)) x y b c
    simpa [mul_assoc] using ht
  have h₂ : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x * x = x * b * x := by
    intro x b
    obtain ⟨t, B, -, rfl, -, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun B _ => 0 :: B ++ [0, 0]) (fun B _ => 0 :: B ++ [0])
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.twice (z 0) (ev z B)) x x b 1
    simpa [mul_assoc] using ht
  refine h.new.sat (T := T) (fun p D E hp hD hE hS => ?_) huv
  obtain ⟨p₀, l, rfl, hl⟩ := hp
  have hS' : (∃ x u v, x ∉ p₀ ++ [l] ∧
      Sat S (p₀ ++ [l] ++ E ++ x :: u) (p₀ ++ [l] ++ D ++ x :: v)) ∨
        Sat S (p₀ ++ [l] ++ E) (p₀ ++ [l] ++ D) :=
    hS.imp (fun ⟨x, u, v, hx, h⟩ => ⟨x, v, u, hx, Sat.symm h⟩) Sat.symm
  by_cases hD0 : D = []
  · have hE0 := h.gap.eq_nil hl hD hE hS hD0
    rw [hD0, hE0]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have hE0 : E ≠ [] := fun hE0 => hD0 (h.gap.eq_nil hl hE hD hS' hE0)
    exact ⟨fun z => by rw [ev_block_any (l := l) h.any h.twice z D _ (by simp) hD hD0,
        ev_block_any (l := l) h.any h.twice z E _ (by simp) hE hE0],
      fun z => by rw [ev_block_any (l := l) h₁ h₂ z D _ (by simp) hD hD0,
        ev_block_any (l := l) h₁ h₂ z E _ (by simp) hE hE0]⟩

/-! ### Blocks that only count by their last letter -/

-- There are distinct idempotents `a = e * a` and `e = a * e` and an element `z` such that `a * z`
-- lies in `C` and `e * z` in `D`, where `C` and `D` are disjoint sets that are closed under
-- products with `e`, `a` and `z` on the right.
def DetectsOldLast (S : Type) [Semigroup S] : Prop :=
  ∃ (a e z : S) (C D : Set S), a ≠ e ∧ a * a = a ∧ e * a = a ∧ a * e = e ∧ e * e = e ∧ a * z ∈ C ∧
    e * z ∈ D ∧ (∀ s ∈ C, s ∉ D) ∧ (∀ s ∈ C, s * e ∈ C ∧ s * a ∈ C ∧ s * z ∈ C) ∧
      ∀ s ∈ D, s * e ∈ D ∧ s * a ∈ D ∧ s * z ∈ D

-- The laws `x b y c x y = x b y c y`, `x b y c y x = x b y c x`, `x b x x = x b x` and `x x = x`,
-- and the conditions `DetectsNew` and `DetectsOldLast`.
structure LastLaws (S : Type) [Semigroup S] : Prop where
  -- The law `x b y c x y = x b y c y`.
  last : ∀ (x y : S) (b c : WithOne S), (x : WithOne S) * b * y * c * x * y = x * b * y * c * y
  -- The law `x b y c y x = x b y c x`.
  last' : ∀ (x y : S) (b c : WithOne S), (x : WithOne S) * b * y * c * y * x = x * b * y * c * x
  -- The law `x b x x = x b x`.
  twice : ∀ (x : S) (b : WithOne S), (x : WithOne S) * b * x * x = x * b * x
  -- All elements are idempotent.
  band : ∀ x : S, x * x = x
  -- The condition `DetectsNew` holds.
  new : DetectsNew S
  -- The condition `DetectsOldLast` holds.
  detect : DetectsOldLast S

-- Let `a a = e a = a` and `a e = e e = e`. If all letters are read as `a` or `e`, then the value of
-- a nonempty word is that of its last letter.
private theorem ev_right_zero {a e : S} (haa : a * a = a) (hea : e * a = a) (hae : a * e = e)
    (hee : e * e = e) {f : ℕ → S} {W : List ℕ} {k : ℕ} (hW : ∀ i ∈ W ++ [k], f i = a ∨ f i = e) :
    ev f (W ++ [k]) = f k := by
  induction W with
  | nil => simp
  | cons i W ih =>
    rw [List.cons_append, ev_cons, ih fun j hj => hW j (List.mem_cons_of_mem _ hj),
      ← WithOne.coe_mul]
    rcases hW i (by simp) with h | h <;> rcases hW k (by simp) with h' | h' <;> rw [h, h']
    exacts [congrArg _ haa, congrArg _ hae, congrArg _ hea, congrArg _ hee]

private theorem DetectsOldLast.last_eq (h : DetectsOldLast S) {p D E W W' : List ℕ} {i j : ℕ}
    (hD : ∀ i ∈ D, i ∈ p) (hE : ∀ i ∈ E, i ∈ p) (hW : p ++ D = W ++ [i]) (hW' : p ++ E = W' ++ [j])
    (hS : (∃ x u v, x ∉ p ∧ Sat S (p ++ D ++ x :: u) (p ++ E ++ x :: v)) ∨
      Sat S (p ++ D) (p ++ E)) : i = j := by
  by_contra hij
  obtain ⟨a, e, z, C, C', hne, haa, hea, hae, hee, haz, hez, hCC, hC, hC'⟩ := h
  have hip : ∀ k ∈ W ++ [i], k ∈ p := by
    intro k hk
    rw [← hW] at hk
    exact (List.mem_append.1 hk).elim id (hD k)
  have hjp : ∀ k ∈ W' ++ [j], k ∈ p := by
    intro k hk
    rw [← hW'] at hk
    exact (List.mem_append.1 hk).elim id (hE k)
  rcases hS with ⟨x, u, v, hx, hS⟩ | hS
  · let f : ℕ → S := fun k => if k = i then a else if k = x then z else e
    have hfi : f i = a := by simp [f]
    have hfj : f j = e := by
      have : j ≠ x := by rintro rfl; exact hx (hjp j (by simp))
      simp [f, Ne.symm hij, this]
    have hfx : f x = z := by
      have : x ≠ i := by rintro rfl; exact hx (hip x (by simp))
      simp [f, this]
    have hfp : ∀ k ∈ p, f k = a ∨ f k = e := by
      intro k hk
      by_cases hki : k = i
      · exact Or.inl (by rw [hki, hfi])
      · have : k ≠ x := by rintro rfl; exact hx hk
        exact Or.inr (by simp [f, hki, this])
    have hf : ∀ k, f k = e ∨ f k = a ∨ f k = z := by
      intro k
      by_cases hk : k = i
      · simp [f, hk]
      · by_cases hk' : k = x
        · exact Or.inr (Or.inr (by rw [hk', hfx]))
        · simp [f, hk, hk']
    have h1 := hS f
    rw [hW, hW', ev_append f (W ++ [i]), ev_append f (W' ++ [j]),
      ev_right_zero haa hea hae hee fun k hk => hfp k (hip k hk),
      ev_right_zero haa hea hae hee fun k hk => hfp k (hjp k hk), ev_cons, ev_cons, hfi, hfj, hfx,
      ← mul_assoc, ← mul_assoc, ← WithOne.coe_mul, ← WithOne.coe_mul] at h1
    obtain ⟨r, hr, hr'⟩ := mul_ev_mem (f := f) (W := u) (P := C) (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC s hs).1, (hC s hs).2.1, (hC s hs).2.2]) haz
    obtain ⟨r', hr2, hr3⟩ := mul_ev_mem (f := f) (W := v) (P := C') (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC' s hs).1, (hC' s hs).2.1, (hC' s hs).2.2]) hez
    rw [hr', hr3] at h1
    exact hCC r hr ((WithOne.coe_injective h1) ▸ hr2)
  · have h1 := hS fun k => if k = i then a else e
    have hf : ∀ k, (if k = i then a else e) = a ∨ (if k = i then a else e) = e := by
      intro k
      by_cases hk : k = i <;> simp [hk]
    rw [hW, hW', ev_right_zero haa hea hae hee fun k _ => hf k,
      ev_right_zero haa hea hae hee fun k _ => hf k, ite_eq_left rfl,
      ite_eq_right (Ne.symm hij)] at h1
    exact hne (WithOne.coe_injective h1)

-- If the four laws of `LastLaws` hold, `p` is nonempty and `D` is a word in the letters of `p`,
-- then `p D` has the same value as `p i`, where `i` is the last letter of `p D`.
private theorem ev_block_last
    (h₁ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * x * y = x * b * y * c * y)
    (h₂ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * y * x = x * b * y * c * x)
    (h₃ : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x * x = x * b * x)
    (h₄ : ∀ x : T, x * x = x) (t : ℕ → T) {p : List ℕ} (hp : p ≠ []) (D : List ℕ) :
    (∀ i ∈ D, i ∈ p) → ∀ (W : List ℕ) (i : ℕ), p ++ D = W ++ [i] →
      ev t (p ++ D) = ev t (p ++ [i]) := by
  have htwo : ∀ i ∈ p, ∀ j ∈ p, ev t (p ++ [i] ++ [j]) = ev t (p ++ [j]) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
      have := congrArg (ev t A * ·) (h₃ (t i) (ev t B))
      simpa [mul_assoc] using this
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hj
        have := congrArg (ev t A₁ * ·) (h₂ (t j) (t i) (ev t A₂) (ev t B))
        simpa [mul_assoc] using this
      · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hj).resolve_left (Ne.symm hij))
        have := congrArg (ev t A * ·) (h₁ (t i) (t j) (ev t B₁) (ev t B₂))
        simpa [mul_assoc] using this
  induction D using List.reverseRecOn with
  | nil =>
    intro _ W i hW
    rw [List.append_nil] at hW ⊢
    subst hW
    have := congrArg (WithOne.coe) (h₄ (t i))
    rw [WithOne.coe_mul] at this
    simp only [ev_append, ev_cons, ev_nil, mul_one, mul_assoc, this]
  | append_singleton D j ih =>
    intro hD W i hW
    rw [← List.append_assoc] at hW
    obtain ⟨h5, h6⟩ := List.append_inj' hW rfl
    obtain rfl : j = i := by simpa using h6
    -- the last letter of `p ++ D`
    obtain ⟨W', k, hW'⟩ : ∃ W' k, p ++ D = W' ++ [k] :=
      ⟨_, _, (List.dropLast_append_getLast (by simp [hp])).symm⟩
    have hk : k ∈ p := by
      have : k ∈ p ++ D := by rw [hW']; simp
      exact (List.mem_append.1 this).elim id fun h => hD k (by simp [h])
    have h7 := ih (fun i hi => hD i (by simp [hi])) W' k hW'
    rw [← List.append_assoc, ev_append t (p ++ D), h7, ← ev_append, htwo k hk j (hD j (by simp))]

-- A semigroup that satisfies `LastLaws` has a basis of identities in few letters.
theorem LastLaws.fewLetterBased (h : LastLaws S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv => ?_⟩
  have h₁ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * x * y =
      x * b * y * c * y := by
    intro x y b c
    obtain ⟨t, B, C, rfl, rfl, rfl, rfl, ht⟩ := Follows.sat_slots₂ hT
      (fun B C => 0 :: B ++ 1 :: C ++ [0, 1]) (fun B C => 0 :: B ++ 1 :: C ++ [1])
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.last (z 0) (z 1) (ev z B) (ev z C)) x y b c
    simpa [mul_assoc] using ht
  have h₂ : ∀ (x y : T) (b c : WithOne T), (x : WithOne T) * b * y * c * y * x =
      x * b * y * c * x := by
    intro x y b c
    obtain ⟨t, B, C, rfl, rfl, rfl, rfl, ht⟩ := Follows.sat_slots₂ hT
      (fun B C => 0 :: B ++ 1 :: C ++ [1, 0]) (fun B C => 0 :: B ++ 1 :: C ++ [0])
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.last' (z 0) (z 1) (ev z B) (ev z C)) x y b c
    simpa [mul_assoc] using ht
  have h₃ : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x * x = x * b * x := by
    intro x b
    obtain ⟨t, B, -, rfl, -, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun B _ => 0 :: B ++ [0, 0]) (fun B _ => 0 :: B ++ [0])
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.twice (z 0) (ev z B)) x x b 1
    simpa [mul_assoc] using ht
  have h₄ : ∀ x : T, x * x = x := by
    intro x
    have := Follows.sat hT (u := [0, 0]) (v := [0])
      (fun z => by simp [← WithOne.coe_mul, h.band]) (by simp) (by simp) fun _ => x
    simpa [← WithOne.coe_mul] using this
  refine h.new.sat (T := T) (fun p D E hp hD hE hS => ?_) huv
  have hp0 : p ≠ [] := by
    obtain ⟨p₀, l, rfl, -⟩ := hp
    simp
  obtain ⟨W, i, hW⟩ : ∃ W i, p ++ D = W ++ [i] :=
    ⟨_, _, (List.dropLast_append_getLast (by simp [hp0])).symm⟩
  obtain ⟨W', j, hW'⟩ : ∃ W' j, p ++ E = W' ++ [j] :=
    ⟨_, _, (List.dropLast_append_getLast (by simp [hp0])).symm⟩
  obtain rfl := h.detect.last_eq hD hE hW hW' hS
  exact ⟨fun z => by rw [ev_block_last h.last h.last' h.twice h.band z hp0 D hD W i hW,
      ev_block_last h.last h.last' h.twice h.band z hp0 E hE W' i hW'],
    fun z => by rw [ev_block_last h₁ h₂ h₃ h₄ z hp0 D hD W i hW,
      ev_block_last h₁ h₂ h₃ h₄ z hp0 E hE W' i hW']⟩

/-! ### Blocks that only count by the first letter of the word -/

-- There are elements `a`, `e`, `z` and disjoint sets `A`, `B` with `a ∈ A` such that on the right
-- `e` keeps both sets, `a` leads from both into `B`, and `z` leads from `A` into `C` and from `B`
-- into `D`, where `C` and `D` are disjoint sets that are closed under products with `e`, `a` and
-- `z` on the right.
def DetectsHead (S : Type) [Semigroup S] : Prop :=
  ∃ (a e z : S) (A B C D : Set S), a ∈ A ∧ (∀ s ∈ A, s * e ∈ A ∧ s * a ∈ B ∧ s * z ∈ C) ∧
    (∀ s ∈ B, s * e ∈ B ∧ s * a ∈ B ∧ s * z ∈ D) ∧ (∀ s ∈ A, s ∉ B) ∧ (∀ s ∈ C, s ∉ D) ∧
      (∀ s ∈ C, s * e ∈ C ∧ s * a ∈ C ∧ s * z ∈ C) ∧ ∀ s ∈ D, s * e ∈ D ∧ s * a ∈ D ∧ s * z ∈ D

-- The law `a x b x = a x b`, and the conditions `DetectsNew` and `DetectsHead`.
structure HeadLaws (S : Type) [Semigroup S] : Prop where
  -- The law `a x b x = a x b`.
  drop : ∀ (a x : S) (b : WithOne S), (a : WithOne S) * x * b * x = a * x * b
  -- The condition `DetectsNew` holds.
  new : DetectsNew S
  -- The condition `DetectsHead` holds.
  detect : DetectsHead S

private theorem DetectsHead.mem (h : DetectsHead S) {p D E : List ℕ} {l : ℕ} (hl : l ∉ p)
    (hD : ∀ i ∈ D, i ∈ l :: p) (hE : ∀ i ∈ E, i ∈ l :: p)
    (hS : (∃ x u v, x ∉ l :: p ∧ Sat S (l :: p ++ D ++ x :: u) (l :: p ++ E ++ x :: v)) ∨
      Sat S (l :: p ++ D) (l :: p ++ E)) (hlD : l ∈ D) : l ∈ E := by
  by_contra hlE
  obtain ⟨a, e, z, A, B, C, C', ha, hA, hB, hAB, hCC, hC, hC'⟩ := h
  -- the values of the two beginnings
  have key : ∀ f : ℕ → S, f l = a → (∀ i ∈ p, f i = e) →
      (∃ s ∈ B, ev f (l :: p ++ D) = s) ∧ ∃ s ∈ A, ev f (l :: p ++ E) = s := by
    intro f hfl hfp
    have hne : ∀ {W : List ℕ}, (∀ i ∈ W, i ∈ l :: p) → l ∉ W → ∀ i ∈ W, f i = e := by
      intro W hW hlW i hi
      refine hfp i ((List.mem_cons.1 (hW i hi)).resolve_left ?_)
      rintro rfl
      exact hlW hi
    have hEA : ∀ W : List ℕ, (∀ i ∈ W, f i = e) → ∀ s ∈ A,
        ∃ s' ∈ A, (s : WithOne S) * ev f W = s' :=
      fun W hW s hs => mul_ev_mem (fun s hs k hk => by rw [hW k hk]; exact (hA s hs).1) hs
    constructor
    · obtain ⟨D₁, D₂, rfl, hD₁⟩ := List.eq_append_cons_of_mem hlD
      obtain ⟨s, hs, hs'⟩ := hEA (p ++ D₁) (fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact hfp i hi
        · exact hne (fun i hi => hD i (by simp [hi])) hD₁ i hi) a ha
      obtain ⟨r, hr, hr'⟩ := mul_ev_mem (f := f) (W := D₂) (P := B) (fun s hs k hk => by
        rcases List.mem_cons.1 (hD k (by simp [hk])) with rfl | hk
        · rw [hfl]; exact (hB s hs).2.1
        · rw [hfp k hk]; exact (hB s hs).1) (hA s hs).2.1
      refine ⟨r, hr, ?_⟩
      rw [← hr', WithOne.coe_mul, ← hs']
      simp [hfl, mul_assoc]
    · obtain ⟨s, hs, hs'⟩ := hEA (p ++ E) (fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact hfp i hi
        · exact hne hE hlE i hi) a ha
      exact ⟨s, hs, by rw [← hs', List.cons_append, ev_cons, hfl]⟩
  rcases hS with ⟨x, u, v, hx, hS⟩ | hS
  · have hxl : x ≠ l := by rintro rfl; exact hx (by simp)
    let f : ℕ → S := fun j => if j = l then a else if j = x then z else e
    have hf : ∀ j, f j = e ∨ f j = a ∨ f j = z := by
      intro j
      by_cases hj : j = l
      · simp [f, hj]
      · by_cases hj' : j = x
        · subst hj'
          simp [f, hj]
        · simp [f, hj, hj']
    obtain ⟨⟨s, hs, h1⟩, r, hr, h2⟩ := key f (by simp [f]) fun i hi => by
      have h3 : i ≠ l := by rintro rfl; exact hl hi
      have h4 : i ≠ x := by rintro rfl; exact hx (by simp [hi])
      simp [f, h3, h4]
    have h3 := hS f
    have hfx : f x = z := by simp [f, hxl]
    rw [ev_append, h1, ev_append, h2, ev_cons, ev_cons, hfx, ← mul_assoc, ← mul_assoc,
      ← WithOne.coe_mul, ← WithOne.coe_mul] at h3
    obtain ⟨s', hs1, hs2⟩ := mul_ev_mem (f := f) (W := u) (P := C') (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC' s hs).1, (hC' s hs).2.1, (hC' s hs).2.2]) (hB s hs).2.2
    obtain ⟨r', hr1, hr2⟩ := mul_ev_mem (f := f) (W := v) (P := C) (fun s hs k _ => by
      rcases hf k with h | h | h <;> rw [h]
      exacts [(hC s hs).1, (hC s hs).2.1, (hC s hs).2.2]) (hA r hr).2.2
    rw [hs2, hr2] at h3
    exact hCC r' hr1 ((WithOne.coe_injective h3) ▸ hs1)
  · obtain ⟨⟨s, hs, h1⟩, r, hr, h2⟩ := key (fun j => if j = l then a else e) (by simp)
      fun i hi => by
        have h3 : i ≠ l := by rintro rfl; exact hl hi
        simp [h3]
    have h3 := hS fun j => if j = l then a else e
    rw [h1, h2] at h3
    exact hAB r hr ((WithOne.coe_injective h3) ▸ hs)

-- If the law `a x b x = a x b` holds, then a word whose letters all occur in `p` after its first
-- letter can be left out after `p`.
private theorem ev_drop_old
    (h : ∀ (a x : T) (b : WithOne T), (a : WithOne T) * x * b * x = a * x * b) (t : ℕ → T)
    {p : List ℕ} (D : List ℕ) : (∀ i ∈ D, i ∈ p.tail) → ev t (p ++ D) = ev t p := by
  induction D with
  | nil => intro _; simp
  | cons i D ih =>
    intro hD
    have h1 : ev t p * t i = ev t p := by
      have hi := hD i List.mem_cons_self
      cases p with
      | nil => simp at hi
      | cons k p =>
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
        obtain ⟨a, ha⟩ := exists_coe_mul (t k) (ev t A)
        rw [ev_cons, ev_append, ev_cons, ← mul_assoc, ha, ← mul_assoc]
        exact h a (t i) (ev t B)
    rw [ev_append, ev_cons, ← mul_assoc, h1, ← ev_append]
    exact ih fun j hj => hD j (List.mem_cons_of_mem _ hj)

-- If the law `a x b x = a x b` holds, `l` is not a letter of `p` and `D` is a word in the letters
-- of `l p`, then `l p D` has the same value as `l p` if `l` is not a letter of `D`, and as `l p l`
-- otherwise.
private theorem ev_block_head
    (h : ∀ (a x : T) (b : WithOne T), (a : WithOne T) * x * b * x = a * x * b) (t : ℕ → T) {l : ℕ}
    {p D : List ℕ} (hl : l ∉ p) (hD : ∀ i ∈ D, i ∈ l :: p) :
    (l ∉ D → ev t (l :: p ++ D) = ev t (l :: p)) ∧
      (l ∈ D → ev t (l :: p ++ D) = ev t (l :: p ++ [l])) := by
  have hdrop : ∀ W : List ℕ, (∀ i ∈ W, i ∈ l :: p) → l ∉ W →
      ev t (l :: p ++ W) = ev t (l :: p) := by
    intro W hW hlW
    refine ev_drop_old h t W fun i hi => (List.mem_cons.1 (hW i hi)).resolve_left ?_
    rintro rfl
    exact hlW hi
  refine ⟨hdrop D hD, fun hlD => ?_⟩
  obtain ⟨D₁, D₂, rfl, hD₁⟩ := List.eq_append_cons_of_mem hlD
  have h1 := hdrop D₁ (fun i hi => hD i (by simp [hi])) hD₁
  have h2 := ev_drop_old h t (p := l :: p ++ [l]) D₂ fun i hi => by
    rcases List.mem_cons.1 (hD i (by simp [hi])) with rfl | hi
    · simp
    · simp [hi]
  have h3 : l :: p ++ (D₁ ++ l :: D₂) = (l :: p ++ D₁) ++ ([l] ++ D₂) := by simp
  rw [h3, ev_append, h1, ← ev_append, ← List.append_assoc, h2]

-- A semigroup that satisfies `HeadLaws` has a basis of identities in few letters.
theorem HeadLaws.fewLetterBased (h : HeadLaws S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv => ?_⟩
  have h₁ : ∀ (a x : T) (b : WithOne T), (a : WithOne T) * x * b * x = a * x * b := by
    intro a x b
    obtain ⟨t, B, -, rfl, rfl, rfl, -, ht⟩ := Follows.sat_slots₂ hT
      (fun B _ => 0 :: 1 :: B ++ [1]) (fun B _ => 0 :: 1 :: B)
      (by intro B C i hi; simp at hi; tauto) (by intro B C i hi; simp at hi; tauto)
      (fun B C z => by simpa [mul_assoc] using h.drop (z 0) (z 1) (ev z B)) a x b 1
    simpa [mul_assoc] using ht
  refine h.new.sat (T := T) (fun p D E hp hD hE hS => ?_) huv
  have hp0 : p ≠ [] := by
    obtain ⟨p₀, l, rfl, -⟩ := hp
    simp
  obtain ⟨l, p, rfl⟩ := List.exists_cons_of_ne_nil hp0
  by_cases hl : l ∈ p
  · -- all letters occur after the first letter
    have hset : ∀ i ∈ l :: p, i ∈ (l :: p).tail := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hl
      · exact hi
    exact ⟨fun z => by rw [ev_drop_old h.drop z D fun i hi => hset i (hD i hi),
        ev_drop_old h.drop z E fun i hi => hset i (hE i hi)],
      fun z => by rw [ev_drop_old h₁ z D fun i hi => hset i (hD i hi),
        ev_drop_old h₁ z E fun i hi => hset i (hE i hi)]⟩
  · have hS' : (∃ x u v, x ∉ l :: p ∧
        Sat S (l :: p ++ E ++ x :: u) (l :: p ++ D ++ x :: v)) ∨
          Sat S (l :: p ++ E) (l :: p ++ D) :=
      hS.imp (fun ⟨x, u, v, hx, h⟩ => ⟨x, v, u, hx, Sat.symm h⟩) Sat.symm
    by_cases hlD : l ∈ D
    · have hlE := h.detect.mem hl hD hE hS hlD
      exact ⟨fun z => by rw [(ev_block_head h.drop z hl hD).2 hlD,
          (ev_block_head h.drop z hl hE).2 hlE],
        fun z => by rw [(ev_block_head h₁ z hl hD).2 hlD, (ev_block_head h₁ z hl hE).2 hlE]⟩
    · have hlE : l ∉ E := fun hlE => hlD (h.detect.mem hl hE hD hS' hlE)
      exact ⟨fun z => by rw [(ev_block_head h.drop z hl hD).1 hlD,
          (ev_block_head h.drop z hl hE).1 hlE],
        fun z => by rw [(ev_block_head h₁ z hl hD).1 hlD, (ev_block_head h₁ z hl hE).1 hlE]⟩

end MathlibExt.Algebra.SemigroupIdentities.Internal
