/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.RunsBasis

/-!
# Semigroups with central squares

A semigroup that satisfies `CentralLaws` has a basis of identities in few letters. In such a
semigroup squares are central, and before a letter that occurs once the two sides of an identity
have the same number of each letter modulo two.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- There are elements `o`, `g`, where `g * g = o` is a unit for both, and distinct elements `p`, `q`
-- that are fixed by `o` and exchanged by `g` on the left and fixed by both on the right.
def DetectsParityBefore (S : Type) [Semigroup S] : Prop :=
  ∃ o g p q : S, p ≠ q ∧ o * o = o ∧ o * g = g ∧ g * o = g ∧ g * g = o ∧ o * p = p ∧ o * q = q ∧
    g * p = q ∧ g * q = p ∧ p * o = p ∧ p * g = p ∧ q * o = q ∧ q * g = q

-- The laws that squares are central, that `x b x = x b x x x`, and that two elements commute before
-- the product of their squares, and the conditions `DetectsCount` and `DetectsParityBefore`.
structure CentralLaws (S : Type) [Semigroup S] : Prop where
  -- Squares are central.
  central : ∀ x y : S, x * x * y = y * (x * x)
  -- The law `x b x = x b x x x`.
  again : ∀ (x : S) (b : WithOne S), (x : WithOne S) * b * x = x * b * x * x * x
  -- Two elements commute before the product of their squares.
  comm : ∀ x y : S, x * y * (x * x * (y * y)) = y * x * (x * x * (y * y))
  -- The condition `DetectsCount` holds.
  count : DetectsCount S
  -- The condition `DetectsParityBefore` holds.
  detect : DetectsParityBefore S

private theorem central_ev (h : ∀ x y : T, x * x * y = y * (x * x)) (t : ℕ → T) (l : List ℕ)
    (a : WithOne T) : ev t (pairs l) * a = a * ev t (pairs l) := by
  have h1 : ∀ (x : T) (a : WithOne T), (x : WithOne T) * x * a = a * (x * x) := by
    intro x a
    induction a using WithOne.cases_on with
    | one => simp
    | coe a => rw [← WithOne.coe_mul, ← WithOne.coe_mul, h, WithOne.coe_mul]
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    rw [pairs_cons, ev_cons, ev_cons, ← mul_assoc, mul_assoc, ih, ← mul_assoc, h1, mul_assoc]

-- If squares are central and `x b x = x b x x x`, then the squares of letters that occur at least
-- twice in `w` can be put at the end of `w`.
private theorem ev_mul_pairs (h : ∀ x y : T, x * x * y = y * (x * x))
    (h' : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x = x * b * x * x * x) (t : ℕ → T)
    {w : List ℕ} (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ w.count i) :
    ev t w * ev t (pairs l) = ev t w := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    have h1 : ev t w * ev t (pairs [i]) = ev t w := by
      obtain ⟨A, B, C, rfl⟩ := exists_append_of_two_le_count (hl i List.mem_cons_self)
      have h2 := congrArg (ev t A * · * ev t C) (h' (t i) (ev t B))
      have h3 := central_ev h t [i] (ev t C)
      have h4 : ev t (pairs [i]) = t i * t i := by simp [pairs]
      rw [h4] at h3 ⊢
      simp only [List.cons_append, List.append_assoc, ev_append, ev_cons, mul_assoc] at h2 h3 ⊢
      rw [h2, h3]
    have h2 : pairs (i :: l) = pairs [i] ++ pairs l := rfl
    rw [h2, ev_append, ← mul_assoc, h1]
    exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)

section

variable {t : ℕ → T} {N : List ℕ} {Z : WithOne T}

-- Let `Z` be central, let it absorb the squares of the letters of `N`, and let any two letters of
-- `N` commute before `Z`. Then `Z` absorbs each word in the letters of `N` in which each letter
-- occurs an even number of times.
private theorem ev_mul_of_even (hsq : ∀ i ∈ N, (t i : WithOne T) * t i * Z = Z)
    (hcomm : ∀ i ∈ N, ∀ j ∈ N, (t i : WithOne T) * t j * Z = t j * t i * Z)
    (hZ : ∀ a : WithOne T, Z * a = a * Z) (n : ℕ) : ∀ w : List ℕ, w.length ≤ n → (∀ i ∈ w, i ∈ N) →
      (∀ i, w.count i % 2 = 0) → ev t w * Z = Z := by
  -- a letter of `N` can be moved to the front
  have hmove : ∀ (A : List ℕ) (i : ℕ), i ∈ N → (∀ j ∈ A, j ∈ N) → ∀ a : WithOne T,
      ev t A * t i * a * Z = t i * ev t A * a * Z := by
    intro A i hi
    induction A with
    | nil => intro _ a; simp
    | cons j A ih =>
      intro hA a
      have h1 := ih (fun k hk => hA k (List.mem_cons_of_mem _ hk)) a
      have h2 := hcomm j (hA j List.mem_cons_self) i hi
      calc ev t (j :: A) * t i * a * Z = t j * (ev t A * t i * a * Z) := by simp [mul_assoc]
        _ = (t j * t i * Z) * (ev t A * a) := by
          rw [h1, mul_assoc _ Z, hZ]
          simp [mul_assoc]
        _ = t i * ev t (j :: A) * a * Z := by
          rw [h2, mul_assoc _ Z, hZ]
          simp [mul_assoc]
  induction n with
  | zero =>
    intro w hn _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]
    simp
  | succ n ih =>
    intro w hn hw hc
    cases w with
    | nil => simp
    | cons i w =>
      have hi : i ∈ w := by
        have := hc i
        rw [List.count_cons_self] at this
        exact List.count_pos_iff.1 (by omega)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
      have hiN := hw i List.mem_cons_self
      have h1 := hmove A i hiN (fun j hj => hw j (by simp [hj])) (ev t B)
      have h2 := ih (A ++ B) (by simp at hn ⊢; omega) (fun j hj => hw j (by
        rcases List.mem_append.1 hj with hj | hj <;> simp [hj])) fun j => by
          have := hc j
          by_cases hij : i = j
          · subst hij
            simp [List.count_append] at this ⊢
            omega
          · simpa [List.count_append, hij] using this
      calc ev t (i :: (A ++ i :: B)) * Z = t i * (ev t A * t i * ev t B * Z) := by simp [mul_assoc]
        _ = (t i * t i * Z) * (ev t A * ev t B) := by
          rw [h1, mul_assoc _ Z, hZ]
          simp [mul_assoc]
        _ = ev t (A ++ B) * Z := by rw [hsq i hiN, hZ, ev_append]
        _ = Z := h2

-- Under the same conditions on `Z`, two words have the same value before `Z` if each letter occurs
-- with the same parity in both, each letter outside `N` occurs at most once in each of them, and
-- before a letter outside `N` that occurs in both each letter occurs with the same parity.
private theorem ev_mul_eq_of_parities (hsq : ∀ i ∈ N, (t i : WithOne T) * t i * Z = Z)
    (hcomm : ∀ i ∈ N, ∀ j ∈ N, (t i : WithOne T) * t j * Z = t j * t i * Z)
    (hZ : ∀ a : WithOne T, Z * a = a * Z) (u : List ℕ) : ∀ v : List ℕ,
      (∀ x, x ∉ N → u.count x ≤ 1 ∧ v.count x ≤ 1) → (∀ i, u.count i % 2 = v.count i % 2) →
      (∀ x, x ∉ N → ∀ A B C D, u = A ++ x :: B → v = C ++ x :: D →
        ∀ i, A.count i % 2 = C.count i % 2) → ev t u * Z = ev t v * Z := by
  -- If each letter outside `N` occurs at most once, even occurrence counts force every letter into
  -- `N`.
  have heven : ∀ w : List ℕ, (∀ x, x ∉ N → w.count x ≤ 1) → (∀ i, w.count i % 2 = 0) →
      ev t w * Z = Z := fun w h1 h2 => by
    refine ev_mul_of_even hsq hcomm hZ _ w le_rfl (fun i hi => ?_) h2
    by_contra hiN
    have h3 := h1 i hiN
    have h4 := h2 i
    have h5 := List.count_pos_iff.2 hi
    omega
  induction u with
  | nil =>
    intro v hc hpar _
    rw [ev_nil, one_mul, heven v (fun x hx => (hc x hx).2) fun i => by
      rw [← hpar i, List.count_nil]]
  | cons y u ih =>
    intro v hc hpar hsplit
    by_cases hy : y ∈ N
    · have h1 := ih (y :: v) (fun x hx => by
        have hxy : y ≠ x := by rintro rfl; exact hx hy
        have := hc x hx
        rw [List.count_cons_of_ne hxy] at this ⊢
        exact this) (fun i => by
        have := hpar i
        by_cases hij : y = i
        · subst hij
          rw [List.count_cons_self] at this ⊢
          omega
        · rw [List.count_cons_of_ne hij] at this ⊢
          exact this) fun x hx A B C D hu hv i => by
          have hxy : y ≠ x := by rintro rfl; exact hx hy
          cases C with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hv
            exact absurd hv.1 hxy
          | cons c C =>
            simp only [List.cons_append, List.cons.injEq] at hv
            obtain ⟨rfl, hv⟩ := hv
            have h2 := hsplit x hx (y :: A) B C D (by rw [hu]; rfl) hv i
            by_cases hij : y = i
            · subst hij
              rw [List.count_cons_self] at h2 ⊢
              omega
            · rw [List.count_cons_of_ne hij] at h2 ⊢
              exact h2
      rw [ev_cons, mul_assoc, h1, ev_cons]
      calc (t y : WithOne T) * (t y * ev t v * Z) = (t y * t y * Z) * ev t v := by
            rw [mul_assoc (t y * t y : WithOne T), hZ]
            simp [mul_assoc]
        _ = ev t v * Z := by rw [hsq y hy, hZ]
    · have hyv : y ∈ v := by
        have h1 := hpar y
        have h2 := hc y hy
        rw [List.count_cons_self] at h1 h2
        exact List.count_pos_iff.1 (by omega)
      obtain ⟨P, Q, rfl⟩ := List.append_of_mem hyv
      have hP : ∀ i, P.count i % 2 = 0 := fun i => by
        rw [← hsplit y hy [] u P Q rfl rfl i, List.count_nil]
      have hPZ : ev t P * Z = Z := heven P (fun x hx => by
        have := (hc x hx).2
        rw [List.count_append] at this
        omega) hP
      have h1 := ih Q (fun x hx => by
        have h2 := hc x hx
        rw [List.count_append] at h2
        have h3 : u.count x ≤ (y :: u).count x := (List.sublist_cons_self y u).count_le x
        have h4 : Q.count x ≤ (y :: Q).count x := (List.sublist_cons_self y Q).count_le x
        omega) (fun i => by
        have h2 := hpar i
        have h3 := hP i
        rw [List.count_append] at h2
        by_cases hij : y = i
        · subst hij
          rw [List.count_cons_self, List.count_cons_self] at h2
          omega
        · rw [List.count_cons_of_ne hij, List.count_cons_of_ne hij] at h2
          omega) fun x hx A B C D hu hv i => by
          have h2 := hsplit x hx (y :: A) B (P ++ y :: C) D (by rw [hu]; rfl)
            (by rw [hv]; simp) i
          have h3 := hP i
          rw [List.count_append] at h2
          by_cases hij : y = i
          · subst hij
            rw [List.count_cons_self, List.count_cons_self] at h2
            omega
          · rw [List.count_cons_of_ne hij, List.count_cons_of_ne hij] at h2
            omega
      calc ev t (y :: u) * Z = t y * (ev t u * Z) := by simp [mul_assoc]
        _ = (Z * t y) * ev t Q := by
          rw [h1, hZ (t y), mul_assoc, hZ (ev t Q)]
        _ = (ev t P * Z * t y) * ev t Q := by rw [hPZ]
        _ = ev t (P ++ y :: Q) * Z := by
          rw [mul_assoc (ev t P), hZ (t y), ev_append, ev_cons, mul_assoc, mul_assoc, mul_assoc,
            mul_assoc, hZ (ev t Q)]

end

private theorem DetectsParityBefore.before (h : DetectsParityBefore S) {A B C D : List ℕ} {x : ℕ}
    (hS : Sat S (A ++ x :: B) (C ++ x :: D)) (hA : x ∉ A) (hB : x ∉ B) (hC : x ∉ C) (hD : x ∉ D)
    (i : ℕ) : A.count i % 2 = C.count i % 2 := by
  obtain ⟨o, g, p, q, hpq, hoo, hog, hgo, hgg, hop, hoq, hgp, hgq, hpo, hpg, hqo, hqg⟩ := h
  by_cases hix : i = x
  · rw [hix, List.count_eq_zero.2 hA, List.count_eq_zero.2 hC]
  · let f : ℕ → S := fun j => if j = i then g else if j = x then p else o
    have hf : ∀ {P W : List ℕ}, x ∉ P → x ∉ W → ev f (P ++ x :: W) =
        ((if P.count i % 2 = 0 then p else q : S) : WithOne S) := by
      intro P W hP hW
      have e1 : f x = p := by simp [f, Ne.symm hix]
      have hl : ∀ {W : List ℕ}, x ∉ W → ∀ j ∈ W, f j = o ∨ f j = g := by
        intro W hW j hj
        by_cases h1 : j = i
        · simp [f, h1]
        · have h2 : j ≠ x := by rintro rfl; exact hW hj
          simp [f, h1, h2]
      have e2 := ev_mul_of_parity hop hoq hgp hgq (h := f) (i := i) (by simp [f]) (W := P)
        fun j hj hji => by
          have : j ≠ x := by rintro rfl; exact hP hj
          simp [f, hji, this]
      rw [ev_append, ev_cons, e1, ← mul_assoc, e2]
      refine mul_ev_of_forall fun j hj => ?_
      by_cases hc : P.count i % 2 = 0
      · rcases hl hW j hj with h | h <;> simp [hc, h, hpo, hpg]
      · rcases hl hW j hj with h | h <;> simp [hc, h, hqo, hqg]
    have h5 := hS f
    rw [hf hA hB, hf hC hD, WithOne.coe_inj] at h5
    by_cases hc : A.count i % 2 = 0
    · by_cases hc' : C.count i % 2 = 0
      · omega
      · simp only [hc, hc', ite_true, ite_false] at h5
        exact absurd h5 hpq
    · by_cases hc' : C.count i % 2 = 0
      · simp only [hc, hc', ite_true, ite_false] at h5
        exact absurd h5.symm hpq
      · omega

private theorem DetectsParityBefore.total (h : DetectsParityBefore S) {u v : List ℕ}
    (hS : Sat S u v) (i : ℕ) : u.count i % 2 = v.count i % 2 := by
  obtain ⟨o, g, p, q, hpq, hoo, hog, hgo, hgg, hop, -, hgp, -⟩ := h
  have hne : o ≠ g := by
    rintro rfl
    exact hpq (hop.symm.trans hgp)
  have h1 := congrArg (· * (o : WithOne S)) (hS fun j => if j = i then g else o)
  simp only [ev_mul_unit hoo hog hgo hgg, WithOne.coe_inj] at h1
  by_cases hc : u.count i % 2 = 0
  · by_cases hc' : v.count i % 2 = 0
    · omega
    · simp only [hc, hc', ite_true, ite_false] at h1
      exact absurd h1 hne
  · by_cases hc' : v.count i % 2 = 0
    · simp only [hc, hc', ite_true, ite_false] at h1
      exact absurd h1.symm hne
    · omega

-- A semigroup that satisfies `CentralLaws` has a basis of identities in few letters.
theorem CentralLaws.fewLetterBased (h : CentralLaws S) : FewLetterBased S := by
  refine ⟨3, fun T _ hT u v huv t => ?_⟩
  have h₁ : ∀ x y : T, x * x * y = y * (x * x) := by
    intro x y
    have hS : Sat S [0, 0, 1] [1, 0, 0] := fun z => by
      simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc]
        using h.central (z 0) (z 1)
    have := Follows.sat hT hS (by simp) (by simp) fun i => if i = 0 then x else y
    simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc, ite_true,
      one_ne_zero, ite_false] using this
  have h₂ : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x = x * b * x * x * x := by
    intro x b
    obtain ⟨t, A, -, rfl, rfl, -, ht⟩ := Follows.sat_slots hT (fun A _ => 0 :: A ++ [0])
      (fun A _ => 0 :: A ++ [0, 0, 0]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | hi | rfl
        exacts [by omega, hA i hi, by omega]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | hi | rfl | rfl | rfl
        exacts [by omega, hA i hi, by omega, by omega, by omega])
      (fun A B z => by simpa [mul_assoc] using h.again (z 0) (ev z A)) x b 1
    simpa [mul_assoc] using ht
  have h₃ : ∀ x y : T, x * y * (x * x * (y * y)) = y * x * (x * x * (y * y)) := by
    intro x y
    have hS : Sat S [0, 1, 0, 0, 1, 1] [1, 0, 0, 0, 1, 1] := fun z => by
      simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc]
        using h.comm (z 0) (z 1)
    have := Follows.sat hT hS (by simp) (by simp) fun i => if i = 0 then x else y
    simpa only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, mul_assoc, ite_true,
      one_ne_zero, ite_false] using this
  have hc := h.count.eq huv
  let N : List ℕ := u.filter fun i => decide (2 ≤ u.count i)
  have hN : ∀ i, i ∈ N ↔ 2 ≤ u.count i := fun i => by
    simp only [N, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun h => List.count_pos_iff.1 (by omega)
  have hZ : ∀ a : WithOne T, ev t (pairs N) * a = a * ev t (pairs N) := central_ev h₁ t N
  have hins : ∀ i ∈ N, ev t (pairs N) = t i * t i * ev t (pairs N) := by
    intro i hi
    have h4 := ev_mul_pairs h₁ h₂ t (w := pairs N) [i] fun j hj => by
      rw [List.mem_singleton.1 hj]
      exact two_le_count_pairs hi
    have h5 : ev t (pairs [i]) = t i * t i := by simp [pairs]
    rw [hZ, h5] at h4
    exact h4.symm
  rw [← ev_mul_pairs h₁ h₂ t N fun i hi => (hN i).1 hi,
    ← ev_mul_pairs h₁ h₂ t (w := v) N fun i hi => (hc i).2.1 ((hN i).1 hi)]
  refine ev_mul_eq_of_parities (N := N) (fun i hi => (hins i hi).symm) (fun i hi j hj => ?_) hZ u v
    (fun x hx => ?_) (h.detect.total huv) fun x hx A B C D hu hv i => ?_
  · have h4 := h₃ (t i) (t j)
    have h5 := congrArg (WithOne.coe : T → WithOne T) h4
    simp only [WithOne.coe_mul] at h5
    rw [hins i hi, hins j hj]
    have h6 := congrArg (· * ev t (pairs N)) h5
    simpa only [mul_assoc] using h6
  · rw [hN] at hx
    have := (hc x).2
    omega
  · rw [hN] at hx
    have h4 := (hc x).2
    rw [hu, hv] at h4
    rw [hu] at hx
    simp only [List.count_append, List.count_cons_self] at h4 hx
    have h5 : A.count x = 0 := by omega
    have h6 : B.count x = 0 := by omega
    have h7 : C.count x = 0 := by omega
    have h8 : D.count x = 0 := by omega
    exact h.detect.before (by rwa [← hu, ← hv]) (List.count_eq_zero.1 h5) (List.count_eq_zero.1 h6)
      (List.count_eq_zero.1 h7) (List.count_eq_zero.1 h8) i

end MathlibExt.Algebra.SemigroupIdentities.Internal
