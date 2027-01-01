/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic

/-!
# Semigroups that detect parities

A semigroup that satisfies `ParityLaws` has a basis of identities in few letters. In such a
semigroup letters that have occurred before commute, and they cancel in pairs if they have occurred
after the first letter of the word.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- There are elements `o`, `g`, where `g * g = o` is a unit for both, and distinct elements `z`,
-- `z'` that absorb all four on the right and are fixed by `o` and exchanged by `g` on the left.
def DetectsParity (S : Type) [Semigroup S] : Prop :=
  ∃ o g z z' : S, z ≠ z' ∧ o * o = o ∧ o * g = g ∧ g * o = g ∧ g * g = o ∧ o * z = z ∧ o * z' = z' ∧
    g * z = z' ∧ g * z' = z ∧ (z * o = z ∧ z * g = z ∧ z * z = z ∧ z * z' = z) ∧
      z' * o = z' ∧ z' * g = z' ∧ z' * z = z' ∧ z' * z' = z'

-- There are elements `a`, `e` and disjoint sets `A`, `B` with `a ∈ A` such that products with `e`
-- on the right stay in `A` and in `B`, and products with `a` on the right lead from both into `B`.
def DetectsLinearHead (S : Type) [Semigroup S] : Prop :=
  ∃ (a e : S) (A B : Set S), a ∈ A ∧ (∀ s ∈ A, s * e ∈ A ∧ s * a ∈ B) ∧
    (∀ s ∈ B, s * e ∈ B ∧ s * a ∈ B) ∧ ∀ s ∈ A, s ∉ B

-- The law `x b y c x y = x b y c y x`: letters that have occurred before commute.
def OldComm (S : Type) [Semigroup S] : Prop :=
  ∀ (x y : S) (b c : WithOne S), (x : WithOne S) * b * y * c * x * y = x * b * y * c * y * x

-- The law `a x b x x = a x b`: letters that have occurred before, but not only at the front, cancel
-- in pairs.
def OldSquare (S : Type) [Semigroup S] : Prop :=
  ∀ (a x : S) (b : WithOne S), (a : WithOne S) * x * b * x * x = a * x * b

-- The laws `OldComm`, `OldSquare` and `x x x b x = x b x`, the law `x x x b = x b` or the condition
-- `DetectsLinearHead`, and the condition `DetectsParity`.
structure ParityLaws (S : Type) [Semigroup S] : Prop where
  -- The law `OldComm` holds.
  comm : OldComm S
  -- The law `OldSquare` holds.
  square : OldSquare S
  -- The law `x x x b x = x b x` holds.
  triple : ∀ (x : S) (b : WithOne S), (x : WithOne S) * x * x * b * x = x * b * x
  -- The law `x x x b = x b` holds for all `x`, `b` in `S`, or `DetectsLinearHead` holds.
  head : (∀ x b : S, x * x * x * b = x * b) ∨ DetectsLinearHead S
  -- The condition `DetectsParity` holds.
  detect : DetectsParity S

private theorem OldComm.of_follows (h : OldComm S) (hT : Follows 4 S T) : OldComm T := by
  intro x y b c
  obtain ⟨B, b', hB, hb⟩ := exists_slot b x 2
  obtain ⟨C, c', hC, hc⟩ := exists_slot c x 3
  let t : ℕ → T := fun i => match i with | 0 => x | 1 => y | 2 => b' | _ => c'
  have hl : ∀ i j : ℕ, i < 4 → j < 4 → ∀ l ∈ 0 :: B ++ 1 :: C ++ [i, j], l < 4 := by
    intro i j hi hj l hl
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl | hl | rfl | rfl
    · omega
    · rw [hB l hl]; omega
    · omega
    · rw [hC l hl]; omega
    · omega
    · omega
  have hS : Sat S (0 :: B ++ 1 :: C ++ [0, 1]) (0 :: B ++ 1 :: C ++ [1, 0]) := fun z => by
    simpa [mul_assoc] using h (z 0) (z 1) (ev z B) (ev z C)
  have := Follows.sat hT hS (hl 0 1 (by omega) (by omega)) (hl 1 0 (by omega) (by omega)) t
  simp only [List.cons_append, List.append_assoc, ev_cons, ev_append, ev_nil, hb t rfl, hc t rfl,
    mul_one] at this
  simp only [mul_assoc]
  exact this

private theorem OldSquare.of_follows (h : OldSquare S) (hT : Follows 3 S T) : OldSquare T := by
  intro a x b
  obtain ⟨B, b', hB, hb⟩ := exists_slot b x 2
  let t : ℕ → T := fun i => match i with | 0 => a | 1 => x | _ => b'
  have hS : Sat S (0 :: 1 :: B ++ [1, 1]) (0 :: 1 :: B) := fun z => by
    simpa [mul_assoc] using h (z 0) (z 1) (ev z B)
  have := Follows.sat hT hS (by
    intro l hl
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | hl | rfl | rfl
    · omega
    · omega
    · rw [hB l hl]; omega
    · omega
    · omega) (by
    intro l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · omega
    · omega
    · rw [hB l hl]; omega) t
  simp only [List.cons_append, ev_cons, ev_append, ev_nil, hb t rfl, mul_one] at this
  simp only [mul_assoc]
  exact this

private theorem OldComm.swap (h : OldComm T) (t : ℕ → T) {p : List ℕ} {i j : ℕ} (hi : i ∈ p)
    (hj : j ∈ p) (X : List ℕ) : ev t (p ++ i :: j :: X) = ev t (p ++ j :: i :: X) := by
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨C, D, rfl⟩ := List.append_of_mem hj
      have := congrArg (ev t C * · * ev t X) (h (t j) (t i) (ev t D) (ev t B))
      simpa [mul_assoc] using this.symm
    · obtain ⟨C, D, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hj).resolve_left (Ne.symm hij))
      have := congrArg (ev t A * · * ev t X) (h (t i) (t j) (ev t C) (ev t D))
      simpa [mul_assoc] using this

private theorem OldComm.move (h : OldComm T) (t : ℕ → T) {p : List ℕ} {i : ℕ} (hi : i ∈ p)
    (C : List ℕ) :
    ∀ X : List ℕ, (∀ j ∈ C, j ∈ p) → ev t (p ++ C ++ i :: X) = ev t (p ++ i :: (C ++ X)) := by
  induction C using List.reverseRecOn with
  | nil => intro X _; simp
  | append_singleton C j ih =>
    intro X hC
    have h1 := h.swap t (p := p ++ C) (i := j) (j := i) (List.mem_append_left _ (hC j (by simp)))
      (List.mem_append_left _ hi) X
    have h2 := ih (j :: X) fun k hk => hC k (by simp [hk])
    have e : p ++ (C ++ [j]) ++ i :: X = p ++ C ++ j :: i :: X := by simp
    rw [e, h1, h2]
    simp

private theorem OldSquare.cancel (h : OldSquare T) (t : ℕ → T) {p : List ℕ} {i : ℕ}
    (hi : i ∈ p.tail) (X : List ℕ) : ev t (p ++ i :: i :: X) = ev t (p ++ X) := by
  cases p with
  | nil => simp at hi
  | cons k p =>
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
    obtain ⟨a, ha⟩ := exists_coe_mul (t k) (ev t A)
    have := congrArg (· * ev t X) (h a (t i) (ev t B))
    simpa [← ha, mul_assoc] using this

-- Let `OldComm` and `OldSquare` hold. If all letters of `D` and `E` occur in `p` after its first
-- letter, and each letter occurs in `D` and in `E` with the same parity, then `p D` and `p E` have
-- the same value.
private theorem ev_eq_of_parity (hc : OldComm T) (hs : OldSquare T) (t : ℕ → T) (n : ℕ) :
    ∀ p D E : List ℕ, D.length + E.length ≤ n → (∀ i ∈ D, i ∈ p.tail) → (∀ i ∈ E, i ∈ p.tail) →
      (∀ i, D.count i % 2 = E.count i % 2) → ev t (p ++ D) = ev t (p ++ E) := by
  induction n with
  | zero =>
    intro p D E hn _ _ _
    rw [List.length_eq_zero_iff.1 (show D.length = 0 by omega),
      List.length_eq_zero_iff.1 (show E.length = 0 by omega)]
  | succ n ih =>
    -- Shorten the first block when its first letter occurs again, under the preceding parity and
    -- membership conditions.
    have hred : ∀ (p : List ℕ) (i : ℕ) (D E : List ℕ), (i :: D).length + E.length ≤ n + 1 → i ∈ D →
        (∀ j ∈ i :: D, j ∈ p.tail) → (∀ j ∈ E, j ∈ p.tail) →
          (∀ j, (i :: D).count j % 2 = E.count j % 2) → ev t (p ++ i :: D) = ev t (p ++ E) := by
      intro p i D E hn hi hD hE hpar
      obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hi
      have hip : i ∈ p := List.mem_of_mem_tail (hD i List.mem_cons_self)
      have h1 := hc.move t (p := p ++ [i]) (i := i) (by simp) D₁ D₂ fun j hj =>
        List.mem_append_left _ (List.mem_of_mem_tail (hD j (by simp [hj])))
      have h2 := hs.cancel t (hD i List.mem_cons_self) (D₁ ++ D₂)
      have h3 := ih p (D₁ ++ D₂) E (by simp at hn ⊢; omega)
        (fun j hj => hD j (by
          rcases List.mem_append.1 hj with hj | hj <;> simp [hj])) hE (by
        intro j
        rw [← hpar j]
        by_cases hij : i = j
        · subst hij
          simp [List.count_append]
          omega
        · simp [List.count_append, hij])
      rw [← h3, ← h2]
      simpa using h1
    intro p D E hn hD hE hpar
    cases D with
    | nil =>
      cases E with
      | nil => rfl
      | cons i E =>
        refine (hred p i E [] (by simpa using hn) ?_ hE (by simp) fun j => (hpar j).symm).symm
        have := hpar i
        rw [List.count_nil, List.count_cons_self] at this
        exact List.count_pos_iff.1 (by omega)
    | cons i D =>
      by_cases hi : i ∈ D
      · exact hred p i D E hn hi hD hE hpar
      · have hiE : i ∈ E := by
          have := hpar i
          rw [List.count_cons_self, List.count_eq_zero.2 hi] at this
          exact List.count_pos_iff.1 (by omega)
        obtain ⟨E₁, E₂, rfl⟩ := List.append_of_mem hiE
        have h1 := hc.move t (List.mem_of_mem_tail (hD i List.mem_cons_self)) E₁ E₂ fun j hj =>
          List.mem_of_mem_tail (hE j (by simp [hj]))
        have h2 := ih (p ++ [i]) D (E₁ ++ E₂) (by simp at hn ⊢; omega)
          (fun j hj =>
            (List.sublist_append_left p _).tail.subset (hD j (List.mem_cons_of_mem _ hj)))
          (fun j hj => (List.sublist_append_left p _).tail.subset (hE j (by
            rcases List.mem_append.1 hj with hj | hj <;> simp [hj]))) (by
          intro j
          have := hpar j
          by_cases hij : i = j
          · subst hij
            simp [List.count_append] at this ⊢
            omega
          · simpa [List.count_append, hij] using this)
        rw [← List.append_assoc, h1]
        simpa using h2

/-! ### Detection -/

-- If `o` fixes `z` and `z'` and `g` exchanges them on the left, then the value of a word whose
-- letter `i` is read as `g` and whose other letters are read as `o`, multiplied by `z` on the
-- right, is `z` if the word contains an even number of letters `i`, and `z'` otherwise.
theorem ev_mul_of_parity {o g z z' : S} (hoz : o * z = z) (hoz' : o * z' = z') (hgz : g * z = z')
    (hgz' : g * z' = z) {h : ℕ → S} {i : ℕ} (hi : h i = g) {W : List ℕ}
    (hW : ∀ j ∈ W, j ≠ i → h j = o) :
    ev h W * (z : WithOne S) = ((if W.count i % 2 = 0 then z else z' : S) : WithOne S) := by
  induction W with
  | nil => simp
  | cons j W ih =>
    have ih' := ih fun k hk => hW k (List.mem_cons_of_mem _ hk)
    rw [ev_cons, mul_assoc, ih', ← WithOne.coe_mul]
    by_cases hj : j = i
    · subst hj
      rw [hi, List.count_cons_self]
      by_cases h1 : W.count j % 2 = 0
      · have h2 : ¬ (W.count j + 1) % 2 = 0 := by omega
        simp [h1, h2, hgz]
      · have h2 : (W.count j + 1) % 2 = 0 := by omega
        simp [h1, h2, hgz']
    · rw [hW j List.mem_cons_self hj, List.count_cons_of_ne hj]
      by_cases h1 : W.count i % 2 = 0
      · simp [h1, hoz]
      · simp [h1, hoz']

-- Every word is a word in the letters of `p`, followed by a word that is empty or starts with a
-- letter not in `p`.
theorem exists_split (p u : List ℕ) : ∃ D u₂, u = D ++ u₂ ∧ (∀ i ∈ D, i ∈ p) ∧
    (u₂ = [] ∨ ∃ x u₃, u₂ = x :: u₃ ∧ x ∉ p) := by
  refine ⟨u.takeWhile (· ∈ p), u.dropWhile (· ∈ p), List.takeWhile_append_dropWhile.symm,
    fun i hi => by simpa using List.all_eq_true.1 List.all_takeWhile i hi, ?_⟩
  have h := List.head?_dropWhile_not (fun i => decide (i ∈ p)) u
  cases hu : u.dropWhile (· ∈ p) with
  | nil => exact Or.inl rfl
  | cons x u₃ => exact Or.inr ⟨x, u₃, rfl, by simpa [hu] using h⟩

private theorem DetectsParity.parity_new (h : DetectsParity S) {p q u v : List ℕ} {x : ℕ}
    (hp : x ∉ p) (hq : x ∉ q) (hS : Sat S (p ++ x :: u) (q ++ x :: v)) (i : ℕ) :
    p.count i % 2 = q.count i % 2 := by
  obtain ⟨o, g, z, z', hzz, hoo, hog, hgo, hgg, hoz, hoz', hgz, hgz', ⟨h1, h2, h3, h4⟩, h1', h2',
    h3', h4'⟩ := h
  by_cases hix : i = x
  · rw [hix, List.count_eq_zero.2 hp, List.count_eq_zero.2 hq]
  · let f : ℕ → S := fun j => if j = i then g else if j = x then z else o
    have hf : ∀ (P W : List ℕ), x ∉ P → ev f (P ++ x :: W) =
        ((if P.count i % 2 = 0 then z else z' : S) : WithOne S) := by
      intro P W hP
      have e1 : f x = z := by simp [f, Ne.symm hix]
      have e2 := ev_mul_of_parity hoz hoz' hgz hgz' (h := f) (i := i) (by simp [f]) (W := P)
        fun j hj hji => by
          have : j ≠ x := by rintro rfl; exact hP hj
          simp [f, hji, this]
      rw [ev_append, ev_cons, e1, ← mul_assoc, e2]
      have hl : ∀ j, f j = o ∨ f j = g ∨ f j = z := by
        intro j
        by_cases hj : j = i
        · simp [f, hj]
        · by_cases hj' : j = x
          · subst hj'
            simp [f, hj]
          · simp [f, hj, hj']
      refine mul_ev_of_forall fun j _ => ?_
      by_cases hc : P.count i % 2 = 0
      · rcases hl j with hj | hj | hj <;> simp [hc, hj, h1, h2, h3]
      · rcases hl j with hj | hj | hj <;> simp [hc, hj, h1', h2', h3']
    have h5 := hS f
    rw [hf p u hp, hf q v hq, WithOne.coe_inj] at h5
    by_cases hc : p.count i % 2 = 0
    · by_cases hc' : q.count i % 2 = 0
      · omega
      · simp only [hc, hc', ite_true, ite_false] at h5
        exact absurd h5 hzz
    · by_cases hc' : q.count i % 2 = 0
      · simp only [hc, hc', ite_true, ite_false] at h5
        exact absurd h5.symm hzz
      · omega

-- If `S` satisfies `DetectsParity` and an identity `p x u = q y v`, where neither `x` nor `y` is a
-- letter of `p` or `q`, then `x = y`.
private theorem DetectsParity.new_eq (h : DetectsParity S) {p q u v : List ℕ} {x y : ℕ}
    (hxp : x ∉ p) (hyp : y ∉ p) (hxq : x ∉ q) (hyq : y ∉ q)
    (hS : Sat S (p ++ x :: u) (q ++ y :: v)) : x = y := by
  by_contra hxy
  obtain ⟨o, g, z, z', hzz, hoo, hog, hgo, hgg, hoz, hoz', hgz, hgz', ⟨h1, h2, h3, h4⟩, h1', h2',
    h3', h4'⟩ := h
  let f : ℕ → S := fun j => if j = x then z else if j = y then z' else o
  have hl : ∀ j, f j = o ∨ f j = z ∨ f j = z' := by
    intro j
    by_cases hj : j = x
    · simp [f, hj]
    · by_cases hj' : j = y
      · subst hj'
        simp [f, hj]
      · simp [f, hj, hj']
  have hP : ∀ (P : List ℕ) (s : S), x ∉ P → y ∉ P → o * s = s → ev f P * (s : WithOne S) = s := by
    intro P s hx hy hs
    induction P with
    | nil => simp
    | cons j P ih =>
      have e1 : f j = o := by
        have h5 : j ≠ x := by rintro rfl; exact hx List.mem_cons_self
        have h6 : j ≠ y := by rintro rfl; exact hy List.mem_cons_self
        simp [f, h5, h6]
      rw [ev_cons, mul_assoc, ih (fun h => hx (List.mem_cons_of_mem _ h))
        (fun h => hy (List.mem_cons_of_mem _ h)), e1, ← WithOne.coe_mul, hs]
  have h5 := hS f
  have e1 : f x = z := by simp [f]
  have e2 : f y = z' := by simp [f, Ne.symm hxy]
  rw [ev_append, ev_append, ev_cons, ev_cons, ← mul_assoc, ← mul_assoc, e1, e2, hP p z hxp hyp hoz,
    hP q z' hxq hyq hoz',
    mul_ev_of_forall fun j _ => by rcases hl j with hj | hj | hj <;> simp [hj, h1, h3, h4],
    mul_ev_of_forall fun j _ => by rcases hl j with hj | hj | hj <;> simp [hj, h1', h3', h4'],
    WithOne.coe_inj] at h5
  exact hzz h5

-- If `g * g = o` is a unit for `o` and `g`, then the value of a word whose letter `i` is read as
-- `g` and whose other letters are read as `o`, multiplied by `o` on the right, is `o` if the word
-- contains an even number of letters `i`, and `g` otherwise.
theorem ev_mul_unit {o g : S} (hoo : o * o = o) (hog : o * g = g) (hgo : g * o = g)
    (hgg : g * g = o) (i : ℕ) (W : List ℕ) :
    ev (fun j => if j = i then g else o) W * (o : WithOne S) =
      ((if W.count i % 2 = 0 then o else g : S) : WithOne S) :=
  ev_mul_of_parity hoo hog hgo hgg (h := fun j => if j = i then g else o) (by simp)
    fun j _ hj => by simp [hj]

-- If `S` satisfies `DetectsParity` and `x` is not a letter of `p` or `q`, then `S` does not satisfy
-- `p x u = q`.
private theorem DetectsParity.not_new (h : DetectsParity S) {p q u : List ℕ} {x : ℕ} (hxp : x ∉ p)
    (hxq : x ∉ q) : ¬ Sat S (p ++ x :: u) q := by
  intro hS
  obtain ⟨o, g, z, z', hzz, hoo, hog, hgo, hgg, hoz, hoz', hgz, hgz', ⟨h1, h2, h3, h4⟩, h1', h2',
    h3', h4'⟩ := h
  have key : ∀ s : S, o * s = s → s * o = s → s * s = s →
      ev (fun j => if j = x then s else o) (p ++ x :: u) * (o : WithOne S) = s := by
    intro s hs hs' hss
    have e1 : ∀ P : List ℕ, x ∉ P →
        ev (fun j => if j = x then s else o) P * (s : WithOne S) = s := by
      intro P hP
      induction P with
      | nil => simp
      | cons j P ih =>
        have h5 : j ≠ x := by rintro rfl; exact hP List.mem_cons_self
        rw [ev_cons, mul_assoc, ih fun h => hP (List.mem_cons_of_mem _ h), ite_eq_right h5,
          ← WithOne.coe_mul, hs]
    rw [ev_append, ev_cons, ite_eq_left rfl, ← mul_assoc, e1 p hxp,
      mul_ev_of_forall fun j _ => by by_cases hj : j = x <;> simp [hj, hs', hss],
      ← WithOne.coe_mul, hs']
  have e2 : ∀ s : S, ev (fun j => if j = x then s else o) q * (o : WithOne S) = o := by
    intro s
    clear hS
    induction q with
    | nil => simp
    | cons j q ih =>
      have h5 : j ≠ x := by rintro rfl; exact hxq List.mem_cons_self
      rw [ev_cons, mul_assoc, ih fun h => hxq (List.mem_cons_of_mem _ h), ite_eq_right h5,
        ← WithOne.coe_mul, hoo]
  have e3 := congrArg (· * (o : WithOne S)) (hS fun j => if j = x then z else o)
  have e4 := congrArg (· * (o : WithOne S)) (hS fun j => if j = x then z' else o)
  simp only [key z hoz h1 h3, key z' hoz' h1' h4', e2, WithOne.coe_inj] at e3 e4
  exact hzz (e3.trans e4.symm)

private theorem DetectsParity.parity_old (h : DetectsParity S) {p q : List ℕ} (hS : Sat S p q)
    (i : ℕ) : p.count i % 2 = q.count i % 2 := by
  obtain ⟨o, g, z, z', hzz, hoo, hog, hgo, hgg, hoz, hoz', hgz, hgz', -, -⟩ := h
  have hne : o ≠ g := by
    rintro rfl
    exact hzz (hoz.symm.trans hgz)
  have h1 := congrArg (· * (o : WithOne S)) (hS fun j => if j = i then g else o)
  simp only [ev_mul_unit hoo hog hgo hgg, WithOne.coe_inj] at h1
  by_cases hc : p.count i % 2 = 0
  · by_cases hc' : q.count i % 2 = 0
    · omega
    · simp only [hc, hc', ite_true, ite_false] at h1
      exact absurd h1 hne
  · by_cases hc' : q.count i % 2 = 0
    · simp only [hc, hc', ite_true, ite_false] at h1
      exact absurd h1.symm hne
    · omega

-- Let `S` satisfy `ParityLaws`, and let `T` satisfy `OldComm` and `OldSquare`. If `S` satisfies
-- `p u = p v`, where `p` is nonempty and each letter of `p` that occurs in `u` or `v` also occurs
-- in `p` after its first letter, then `p u` and `p v` have the same value in `T`.
private theorem ParityLaws.main (h : ParityLaws S) (hc : OldComm T) (hs : OldSquare T) (t : ℕ → T)
    (n : ℕ) : ∀ p u v : List ℕ, u.length ≤ n → p ≠ [] → (∀ i, i ∈ u ∨ i ∈ v → i ∈ p → i ∈ p.tail) →
      Sat S (p ++ u) (p ++ v) → ev t (p ++ u) = ev t (p ++ v) := by
  induction n with
  | zero =>
    intro p u v hn hp0 hset hS
    have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst hu
    obtain ⟨E, v₂, rfl, hE, hv₂⟩ := exists_split p v
    rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
    · simp only [List.append_nil] at hS hset ⊢
      have hpar := h.detect.parity_old hS
      have := ev_eq_of_parity hc hs t _ p [] E le_rfl (by simp)
        (fun i hi => hset i (Or.inr hi) (hE i hi)) fun i => by
          have := hpar i
          rw [List.count_append] at this
          simp only [List.count_nil]
          omega
      simpa using this
    · exact absurd (fun z => by simpa using (hS z).symm)
        (h.detect.not_new (p := p ++ E) (q := p) (u := v₃) (x := y)
          (by rw [List.mem_append, not_or]; exact ⟨hy, fun h => hy (hE y h)⟩) hy)
  | succ n ih =>
    intro p u v hn hp0 hset hS
    obtain ⟨D, u₂, rfl, hD, hu₂⟩ := exists_split p u
    obtain ⟨E, v₂, rfl, hE, hv₂⟩ := exists_split p v
    have hDset : ∀ i ∈ D, i ∈ p.tail := fun i hi => hset i (Or.inl (by simp [hi])) (hD i hi)
    have hEset : ∀ i ∈ E, i ∈ p.tail := fun i hi => hset i (Or.inr (by simp [hi])) (hE i hi)
    have hnew : ∀ {x : ℕ} {D : List ℕ}, x ∉ p → (∀ i ∈ D, i ∈ p) → x ∉ p ++ D := by
      intro x D hx hD
      rw [List.mem_append, not_or]
      exact ⟨hx, fun h => hx (hD x h)⟩
    rcases hu₂ with rfl | ⟨x, u₃, rfl, hx⟩
    · rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
      · simp only [List.append_nil] at hS ⊢
        have hpar := h.detect.parity_old hS
        exact ev_eq_of_parity hc hs t _ p D E le_rfl hDset hEset fun i => by
          have := hpar i
          rw [List.count_append, List.count_append] at this
          omega
      · refine absurd (fun z => ?_) (h.detect.not_new (p := p ++ E) (q := p ++ D) (u := v₃)
          (hnew hy hE) (hnew hy hD))
        simpa using (hS z).symm
    · rcases hv₂ with rfl | ⟨y, v₃, rfl, hy⟩
      · refine absurd (fun z => ?_) (h.detect.not_new (p := p ++ D) (q := p ++ E) (u := u₃)
          (hnew hx hD) (hnew hx hE))
        simpa using hS z
      · rw [← List.append_assoc, ← List.append_assoc] at hS ⊢
        obtain rfl := h.detect.new_eq (hnew hx hD) (hnew hy hD) (hnew hx hE) (hnew hy hE) hS
        have hpar : ∀ i, D.count i % 2 = E.count i % 2 := fun i => by
          have := h.detect.parity_new (hnew hx hD) (hnew hx hE) hS i
          rw [List.count_append, List.count_append] at this
          omega
        have h1 : ev t (p ++ D) = ev t (p ++ E) :=
          ev_eq_of_parity hc hs t _ p D E le_rfl hDset hEset hpar
        have h2 : Sat S (p ++ D) (p ++ E) := fun z =>
          ev_eq_of_parity h.comm h.square z _ p D E le_rfl hDset hEset hpar
        have e : ∀ w : List ℕ, (p ++ D ++ [x]) ++ w = (p ++ D) ++ x :: w := fun w => by simp
        have h3 : Sat S ((p ++ D ++ [x]) ++ u₃) ((p ++ D ++ [x]) ++ v₃) := fun z => by
          rw [e, e, hS z, ev_append z (p ++ E), ev_append z (p ++ D), h2 z]
        have h4 := ih (p ++ D ++ [x]) u₃ v₃ (by simp at hn; omega) (by simp) (by
          intro i hi hip
          simp only [List.mem_append, List.mem_singleton] at hip
          rcases hip with (hip | hip) | rfl
          · rw [List.append_assoc]
            exact (List.sublist_append_left p _).tail.subset
              (hset i (by rcases hi with hi | hi <;> simp [hi]) hip)
          · rw [List.append_assoc]
            exact (List.sublist_append_left p _).tail.subset (hDset i hip)
          · rw [List.append_assoc, List.tail_append_of_ne_nil hp0]
            simp) h3
        rw [← e, h4, e, ev_append t (p ++ D), ev_append t (p ++ E), h1]

private theorem triple_of_follows (hT : Follows 3 S T)
    (h : ∀ (x : S) (b : WithOne S), (x : WithOne S) * x * x * b * x = x * b * x) (x : T)
    (b : WithOne T) : (x : WithOne T) * x * x * b * x = x * b * x := by
  obtain ⟨t, A, B, rfl, rfl, -, ht⟩ := Follows.sat_slots hT (fun A _ => 0 :: 0 :: 0 :: A ++ [0])
    (fun A _ => 0 :: A ++ [0]) (by
      intro A B hA hB i hi
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl | rfl | hi | rfl
      · omega
      · omega
      · omega
      · exact hA i hi
      · omega) (by
      intro A B hA hB i hi
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | hi | rfl
      · omega
      · exact hA i hi
      · omega)
    (fun A B z => by simpa [mul_assoc] using h (z 0) (ev z A)) x b 1
  simpa [mul_assoc] using ht

private theorem triple_head
    (h : ∀ (x : T) (b : WithOne T), (x : WithOne T) * x * x * b * x = x * b * x) (t : ℕ → T) {x : ℕ}
    {u : List ℕ} (hx : x ∈ u) : ev t (x :: u) = ev t ([x, x, x] ++ u) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have := congrArg (· * ev t B) (h (t x) (ev t A))
  simpa [mul_assoc] using this.symm

private theorem DetectsLinearHead.false_of_sat (h : DetectsLinearHead S) {x : ℕ} {u v : List ℕ}
    (hu : x ∈ u) (hv : x ∉ v) : ¬ Sat S (x :: u) (x :: v) := by
  intro hS
  obtain ⟨a, e, A, B, ha, hA, hB, hAB⟩ := h
  have h1 := hS fun j => if j = x then a else e
  have h2 : ∀ (W : List ℕ), x ∉ W → ∀ s ∈ A, ∃ s' ∈ A,
      (s : WithOne S) * ev (fun j => if j = x then a else e) W = s' := by
    intro W
    induction W with
    | nil => exact fun _ s hs => ⟨s, hs, by simp⟩
    | cons j W ih =>
      intro hW s hs
      have hj : j ≠ x := by rintro rfl; exact hW List.mem_cons_self
      obtain ⟨s', h3, h4⟩ := ih (fun h => hW (List.mem_cons_of_mem _ h)) (s * e) (hA s hs).1
      exact ⟨s', h3, by rw [← h4, ev_cons, ite_eq_right hj, WithOne.coe_mul, mul_assoc]⟩
  have h3 : ∀ (W : List ℕ), ∀ s ∈ B, ∃ s' ∈ B,
      (s : WithOne S) * ev (fun j => if j = x then a else e) W = s' := by
    intro W
    induction W with
    | nil => exact fun s hs => ⟨s, hs, by simp⟩
    | cons j W ih =>
      intro s hs
      by_cases hj : j = x
      · obtain ⟨s', h3, h4⟩ := ih (s * a) (hB s hs).2
        exact ⟨s', h3, by rw [← h4, ev_cons, ite_eq_left hj, WithOne.coe_mul, mul_assoc]⟩
      · obtain ⟨s', h3, h4⟩ := ih (s * e) (hB s hs).1
        exact ⟨s', h3, by rw [← h4, ev_cons, ite_eq_right hj, WithOne.coe_mul, mul_assoc]⟩
  obtain ⟨s, hs, hs'⟩ := h2 v hv a ha
  obtain ⟨C, D, rfl, hC⟩ := List.eq_append_cons_of_mem hu
  obtain ⟨r, hr, hr'⟩ := h2 C hC a ha
  obtain ⟨r', hr2, hr3⟩ := h3 D (r * a) (hA r hr).2
  rw [ev_cons, ev_cons, ite_eq_left rfl, hs', ev_append, ← mul_assoc, hr', ev_cons,
    ite_eq_left rfl, ← mul_assoc, ← WithOne.coe_mul, hr3, WithOne.coe_inj] at h1
  exact hAB s hs (h1 ▸ hr2)

-- A semigroup that satisfies `ParityLaws` has a basis of identities in few letters.
theorem ParityLaws.fewLetterBased (h : ParityLaws S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv => ?_⟩
  have hT3 : Follows 3 S T := Follows.mono (by omega) hT
  have hc := h.comm.of_follows hT
  have hs := h.square.of_follows hT3
  have h3 := triple_of_follows hT3 h.triple
  cases u with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons y v =>
      exact absurd (Sat.symm huv) (h.detect.not_new (p := []) (q := []) (by simp) (by simp))
  | cons x u =>
    cases v with
    | nil => exact absurd huv (h.detect.not_new (p := []) (q := []) (by simp) (by simp))
    | cons y v =>
      obtain rfl : x = y := h.detect.new_eq (p := []) (q := []) (by simp) (by simp) (by simp)
        (by simp) huv
      -- with three letters `x` in front
      have hthree : (∀ z : ℕ → S, ev z (x :: u) = ev z ([x, x, x] ++ u)) →
          (∀ z : ℕ → S, ev z (x :: v) = ev z ([x, x, x] ++ v)) →
          (∀ t : ℕ → T, ev t (x :: u) = ev t ([x, x, x] ++ u)) →
          (∀ t : ℕ → T, ev t (x :: v) = ev t ([x, x, x] ++ v)) → Sat T (x :: u) (x :: v) := by
        intro h4 h5 h6 h7 t
        rw [h6, h7]
        refine h.main hc hs t _ [x, x, x] u v le_rfl (by simp) (fun i _ hi => ?_) fun z => by
          rw [← h4, ← h5, huv]
        obtain rfl : i = x := by simpa using hi
        simp
      -- if `x` occurs again on one side only
      have hmixed : ∀ u v : List ℕ, x ∈ u → x ∉ v → Sat S (x :: u) (x :: v) →
          v = [] ∧ (∀ i ∈ u, i = x) ∨ v ≠ [] ∧ ∀ x b : S, x * x * x * b = x * b := by
        intro u v hu hv huv
        rcases h.head with hh | hh
        · by_cases hv0 : v = []
          · refine Or.inl ⟨hv0, ?_⟩
            obtain ⟨D, u₂, rfl, hD, hu₂⟩ := exists_split [x] u
            rcases hu₂ with rfl | ⟨y, u₃, rfl, hy⟩
            · intro i hi
              simpa using hD i (by simpa using hi)
            · refine absurd (fun z => ?_) (h.detect.not_new (p := [x] ++ D) (q := [x]) (u := u₃)
                (x := y) ?_ hy)
              · have := huv z
                rw [hv0] at this
                simpa using this
              · rw [List.mem_append, not_or]
                exact ⟨hy, fun h => hy (hD y h)⟩
          · exact Or.inr ⟨hv0, hh⟩
        · exact absurd huv (hh.false_of_sat hu hv)
      have hhead : (∀ x b : S, x * x * x * b = x * b) → ∀ v : List ℕ, v ≠ [] →
          (∀ z : ℕ → S, ev z (x :: v) = ev z ([x, x, x] ++ v)) ∧
            ∀ t : ℕ → T, ev t (x :: v) = ev t ([x, x, x] ++ v) := by
        intro hh v hv
        have hhT : ∀ x b : T, x * x * x * b = x * b := by
          intro x b
          have hS : Sat S [0, 0, 0, 1] [0, 1] := fun z => by
            simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc]
              using hh (z 0) (z 1)
          have := Follows.sat hT hS (by simp) (by simp) fun i => if i = 0 then x else b
          simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc,
            ite_true, one_ne_zero, ite_false] using this
        constructor
        · intro z
          obtain ⟨b, hb⟩ := exists_ev_eq z hv
          simp only [List.cons_append, List.nil_append, ev_cons, hb, ← WithOne.coe_mul]
          rw [← mul_assoc, ← mul_assoc, hh]
        · intro z
          obtain ⟨b, hb⟩ := exists_ev_eq z hv
          simp only [List.cons_append, List.nil_append, ev_cons, hb, ← WithOne.coe_mul]
          rw [← mul_assoc, ← mul_assoc, hhT]
      by_cases hu : x ∈ u
      · by_cases hv : x ∈ v
        · exact hthree (fun z => triple_head h.triple z hu) (fun z => triple_head h.triple z hv)
            (fun t => triple_head h3 t hu) fun t => triple_head h3 t hv
        · rcases hmixed u v hu hv huv with ⟨rfl, hu'⟩ | ⟨hv0, hh⟩
          · exact Follows.sat_of_letters hT [x] (by simp) (fun i hi => by
              rcases List.mem_cons.1 hi with rfl | hi
              · simp
              · simp [hu' i hi]) (fun i hi => hi) huv
          · exact hthree (fun z => triple_head h.triple z hu) (hhead hh v hv0).1
              (fun t => triple_head h3 t hu) (hhead hh v hv0).2
      · by_cases hv : x ∈ v
        · rcases hmixed v u hv hu (Sat.symm huv) with ⟨rfl, hv'⟩ | ⟨hu0, hh⟩
          · exact Follows.sat_of_letters hT [x] (by simp) (fun i hi => hi) (fun i hi => by
              rcases List.mem_cons.1 hi with rfl | hi
              · simp
              · simp [hv' i hi]) huv
          · exact hthree (hhead hh u hu0).1 (fun z => triple_head h.triple z hv)
              (hhead hh u hu0).2 fun t => triple_head h3 t hv
        · intro t
          refine h.main hc hs t _ [x] u v le_rfl (by simp) (fun i hi hix => ?_) huv
          obtain rfl : i = x := by simpa using hix
          exact absurd hi (by simp [hu, hv])

end MathlibExt.Algebra.SemigroupIdentities.Internal
