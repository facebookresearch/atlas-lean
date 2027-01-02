/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.LinearRuns
public import MathlibExt.Algebra.SemigroupIdentities.Internal.CutsBasis
public import MathlibExt.Algebra.SemigroupIdentities.Internal.FirstOccurrence

/-!
# Semigroups that detect runs of linear letters

A letter is linear in a word if it occurs once. A semigroup that satisfies `RunLaws` and
`DetectsCount` has a basis of identities in few letters if it also satisfies `DetectsFirst` and
`DetectsNext`, or if its squares commute and it satisfies `DetectsAdjacent`.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The laws that the first and the last one of two equal letters can be doubled, that the square of
-- a letter `m` can be inserted after a square that stands after, between or before two letters `m`,
-- and that after a square two neighbouring factors that each end with a square can be exchanged.
structure RunLaws (S : Type) [Semigroup S] : Prop where
  -- The first one of two equal letters can be doubled.
  double : ∀ (x : S) (b : WithOne S), (x : WithOne S) * b * x = x * x * b * x
  -- The last one of two equal letters can be doubled.
  double' : ∀ (x : S) (b : WithOne S), (x : WithOne S) * b * x = x * b * x * x
  -- The square of a letter `m` can be inserted after a square that comes after two letters `m`.
  ins₁ : ∀ (m n : S) (a b : WithOne S),
    (m : WithOne S) * a * m * b * n * n = m * a * m * b * n * n * m * m
  -- The square of a letter `m` can be inserted after a square between two letters `m`.
  ins₂ : ∀ (m n : S) (a b : WithOne S),
    (m : WithOne S) * a * n * n * b * m = m * a * n * n * m * m * b * m
  -- The square of a letter `m` can be inserted after a square that comes before two letters `m`.
  ins₃ : ∀ (m n : S) (a b : WithOne S),
    (n : WithOne S) * n * a * m * b * m = n * n * m * m * a * m * b * m
  -- After a square, two neighbouring factors that each end with a square can be exchanged.
  swap : ∀ (x y z : S) (a b : WithOne S),
    (x : WithOne S) * x * a * y * y * b * z * z = x * x * b * z * z * a * y * y

private theorem RunLaws.of_follows (h : RunLaws S) (hT : Follows 5 S T) : RunLaws T := by
  constructor
  · intro x b
    obtain ⟨t, A, -, rfl, -, -, rfl, -, ht⟩ := Follows.sat_slots₃ hT (fun A _ => 0 :: A ++ [0])
      (fun A _ => 0 :: 0 :: A ++ [0]) (by intro A B i hi; simp at hi; tauto)
      (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.double (z 0) (ev z A)) x x x b 1
    simpa [mul_assoc] using ht
  · intro x b
    obtain ⟨t, A, -, rfl, -, -, rfl, -, ht⟩ := Follows.sat_slots₃ hT (fun A _ => 0 :: A ++ [0])
      (fun A _ => 0 :: A ++ [0, 0]) (by intro A B i hi; simp at hi; tauto)
      (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.double' (z 0) (ev z A)) x x x b 1
    simpa [mul_assoc] using ht
  · intro m n a b
    obtain ⟨t, A, B, rfl, rfl, -, rfl, rfl, ht⟩ := Follows.sat_slots₃ hT
      (fun A B => 0 :: A ++ 0 :: B ++ [1, 1]) (fun A B => 0 :: A ++ 0 :: B ++ [1, 1, 0, 0])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.ins₁ (z 0) (z 1) (ev z A) (ev z B)) m n n a b
    simpa [mul_assoc] using ht
  · intro m n a b
    obtain ⟨t, A, B, rfl, rfl, -, rfl, rfl, ht⟩ := Follows.sat_slots₃ hT
      (fun A B => 0 :: A ++ 1 :: 1 :: B ++ [0]) (fun A B => 0 :: A ++ 1 :: 1 :: 0 :: 0 :: B ++ [0])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.ins₂ (z 0) (z 1) (ev z A) (ev z B)) m n n a b
    simpa [mul_assoc] using ht
  · intro m n a b
    obtain ⟨t, A, B, rfl, rfl, -, rfl, rfl, ht⟩ := Follows.sat_slots₃ hT
      (fun A B => 1 :: 1 :: A ++ 0 :: B ++ [0]) (fun A B => 1 :: 1 :: 0 :: 0 :: A ++ 0 :: B ++ [0])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.ins₃ (z 0) (z 1) (ev z A) (ev z B)) m n n a b
    simpa [mul_assoc] using ht
  · intro x y z a b
    obtain ⟨t, A, B, rfl, rfl, rfl, rfl, rfl, ht⟩ := Follows.sat_slots₃ hT
      (fun A B => 0 :: 0 :: A ++ 1 :: 1 :: B ++ [2, 2])
      (fun A B => 0 :: 0 :: B ++ 2 :: 2 :: A ++ [1, 1])
      (by intro A B i hi; simp at hi; tauto) (by intro A B i hi; simp at hi; tauto)
      (fun A B z => by simpa [mul_assoc] using h.swap (z 0) (z 1) (z 2) (ev z A) (ev z B)) x y z a b
    simpa [mul_assoc] using ht

-- If `RunLaws` holds, then the square of a letter that occurs at least twice in a word can be
-- inserted after any square in this word.
private theorem RunLaws.insert (h : RunLaws T) (t : ℕ → T) {P R : List ℕ} {m n : ℕ}
    (hm : 2 ≤ (P ++ n :: n :: R).count m) :
    ev t (P ++ n :: n :: m :: m :: R) = ev t (P ++ n :: n :: R) := by
  by_cases hmn : m = n
  · subst hmn
    have h1 := h.double (t m) 1
    rw [mul_one, mul_one] at h1
    have h2 : (t m : WithOne T) * t m * t m * t m = t m * t m := by rw [← h1, ← h1]
    have h3 := congrArg (ev t P * · * ev t R) h2
    simpa [mul_assoc] using h3
  · have hc : 2 ≤ P.count m + R.count m := by
      rw [List.count_append, List.count_cons_of_ne (Ne.symm hmn),
        List.count_cons_of_ne (Ne.symm hmn)] at hm
      exact hm
    by_cases hP : 2 ≤ P.count m
    · obtain ⟨A, B, C, rfl⟩ := exists_append_of_two_le_count hP
      have h1 := congrArg (ev t A * · * ev t R) (h.ins₁ (t m) (t n) (ev t B) (ev t C))
      simpa [mul_assoc] using h1.symm
    · by_cases hR : 2 ≤ R.count m
      · obtain ⟨A, B, C, rfl⟩ := exists_append_of_two_le_count hR
        have h1 := congrArg (ev t P * · * ev t C) (h.ins₃ (t m) (t n) (ev t A) (ev t B))
        simpa [mul_assoc] using h1.symm
      · have h1 : m ∈ P := List.count_pos_iff.1 (by omega)
        have h2 : m ∈ R := List.count_pos_iff.1 (by omega)
        obtain ⟨A, B, rfl⟩ := List.append_of_mem h1
        obtain ⟨C, D, rfl⟩ := List.append_of_mem h2
        have h3 := congrArg (ev t A * · * ev t D) (h.ins₂ (t m) (t n) (ev t B) (ev t C))
        simpa [mul_assoc] using h3.symm

-- The word `l` with each letter doubled.
def pairs (l : List ℕ) : List ℕ := l.flatMap fun i => [i, i]

-- Doubling the letters of `i :: l` gives two letters `i`, followed by `pairs l`.
theorem pairs_cons (i : ℕ) (l : List ℕ) : pairs (i :: l) = i :: i :: pairs l := rfl

private theorem pairs_append (l l' : List ℕ) : pairs (l ++ l') = pairs l ++ pairs l' := by
  simp [pairs]

-- Every letter of `l` occurs at least twice in `pairs l`.
theorem two_le_count_pairs {i : ℕ} {l : List ℕ} (h : i ∈ l) : 2 ≤ (pairs l).count i := by
  simpa [pairs] using (List.infix_flatMap_of_mem h (fun j => [j, j])).count_le i

private theorem RunLaws.insert_pairs (h : RunLaws T) (t : ℕ → T) {R : List ℕ} (l : List ℕ) :
    ∀ (P : List ℕ) (n : ℕ), (∀ m ∈ l, 2 ≤ (P ++ n :: n :: R).count m) →
      ev t (P ++ n :: n :: (pairs l ++ R)) = ev t (P ++ n :: n :: R) := by
  induction l with
  | nil => intro P n _; rfl
  | cons m l ih =>
    intro P n hl
    have h1 := ih (P ++ [n, n]) m fun k hk => by
      refine (hl k (List.mem_cons_of_mem _ hk)).trans (List.Sublist.count_le _ ?_)
      have e : P ++ [n, n] ++ m :: m :: R = P ++ (n :: n :: m :: m :: R) := by simp
      rw [e]
      exact List.Sublist.append_left
        (((List.sublist_append_right [m, m] R).cons_cons n).cons_cons n) P
    have h2 := h.insert t (hl m List.mem_cons_self)
    rw [← h2]
    simpa [pairs_cons] using h1

-- The word that replaces the letter `i`: if `i` is in `N`, then `i i` followed by the letters of
-- `N`, each of them doubled, and `i` otherwise.
private def fill (N : List ℕ) (i : ℕ) : List ℕ := if i ∈ N then i :: i :: pairs N else [i]

private theorem count_le_flatMap_fill (N : List ℕ) (i : ℕ) (w : List ℕ) :
    w.count i ≤ (w.flatMap (fill N)).count i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.flatMap_cons, List.count_append]
    have h1 : [j].count i ≤ (fill N j).count i := by
      unfold fill
      split
      · exact List.Sublist.count_le _ (List.singleton_sublist.2 List.mem_cons_self)
      · exact le_rfl
    have h2 : (j :: w).count i = [j].count i + w.count i := by
      rw [← List.count_append]
      rfl
    omega

private theorem RunLaws.ev_fill (h : RunLaws T) (t : ℕ → T) {N w : List ℕ}
    (hN : ∀ i ∈ N, 2 ≤ w.count i) : ev t w = ev t (w.flatMap (fill N)) := by
  have key : ∀ P Q : List ℕ, w = P ++ Q → ev t w = ev t (P.flatMap (fill N) ++ Q) := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro Q hw; simp [hw]
    | append_singleton P i ih =>
      intro Q hw
      have h1 := ih (i :: Q) (by rw [hw]; simp)
      rw [h1, List.flatMap_append]
      by_cases hi : i ∈ N
      · have hcount : ∀ m ∈ N, 2 ≤ (P.flatMap (fill N) ++ i :: Q).count m := by
          intro m hm
          have h2 := hN m hm
          rw [hw, List.append_assoc, List.count_append] at h2
          rw [List.count_append]
          exact h2.trans (Nat.add_le_add_right (count_le_flatMap_fill N m P) _)
        have h2 : [i].flatMap (fill N) = i :: i :: pairs N := by simp [fill, hi]
        have h3 :
            ev t (P.flatMap (fill N) ++ i :: Q) = ev t (P.flatMap (fill N) ++ i :: i :: Q) := by
          have h4 := hcount i hi
          rw [List.count_append, List.count_cons_self] at h4
          by_cases h5 : i ∈ Q
          · obtain ⟨A, B, rfl⟩ := List.append_of_mem h5
            have := congrArg (ev t (P.flatMap (fill N)) * · * ev t B) (h.double (t i) (ev t A))
            simpa [mul_assoc] using this
          · have h6 : i ∈ P.flatMap (fill N) := by
              rw [List.count_eq_zero.2 h5] at h4
              exact List.count_pos_iff.1 (by omega)
            obtain ⟨A, B, h6⟩ := List.append_of_mem h6
            have := congrArg (ev t A * · * ev t Q) (h.double' (t i) (ev t B))
            rw [h6]
            simpa [mul_assoc] using this
        have h4 := h.insert_pairs t (R := Q) N (P.flatMap (fill N)) i fun m hm =>
          (hcount m hm).trans (List.Sublist.count_le _
            (List.Sublist.append_left (List.sublist_cons_self i (i :: Q)) _))
        rw [h2, h3, ← h4]
        simp
      · have h2 : [i].flatMap (fill N) = [i] := by simp [fill, hi]
        rw [h2]
        simp
  simpa using key w [] (by simp)

-- If each word `f i` has the value `t' i`, then the word that arises from `w` by replacing each
-- letter `i` by `f i` has the value of `w` at `t'`.
theorem ev_flatMap {t t' : ℕ → T} {f : ℕ → List ℕ} (h : ∀ i, ev t (f i) = t' i) (w : List ℕ) :
    ev t (w.flatMap f) = ev t' w := by
  unfold ev at *
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [Function.comp_def, h]

-- If `T` satisfies `RunLaws`, then some assignment `t'` gives each word that contains every letter
-- of `N` at least twice the same value as `t`, and the values of the letters of `N` at `t'` satisfy
-- the laws `n m = n` and `n a m b k = n b k a m`.
private theorem RunLaws.exists_fill (h : RunLaws T) (t : ℕ → T) (N : List ℕ) : ∃ t' : ℕ → T,
    (∀ w : List ℕ, (∀ i ∈ N, 2 ≤ w.count i) → ev t w = ev t' w) ∧
    (∀ n m, n ∈ N → m ∈ N → t' n * t' m = t' n) ∧
    ∀ n m k, n ∈ N → m ∈ N → k ∈ N → ∀ a b : WithOne T,
      (t' n : WithOne T) * a * t' m * b * t' k = t' n * b * t' k * a * t' m := by
  have h1 : ∀ i, ∃ s : T, ev t (fill N i) = s := fun i => exists_ev_eq t (by
    unfold fill
    split <;> simp)
  choose t' ht' using h1
  have h2 : ∀ n m, n ∈ N → m ∈ N → t' n * t' m = t' n := by
    intro n m hn hm
    apply WithOne.coe_injective
    rw [WithOne.coe_mul, ← ht', ← ht', ← ev_append]
    have e1 : fill N n = pairs (n :: N) := by simp [fill, hn, pairs_cons]
    have e2 : fill N m = pairs (m :: N) := by simp [fill, hm, pairs_cons]
    obtain ⟨N₀, k, hk⟩ : ∃ N₀ k, n :: N = N₀ ++ [k] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil n N)).symm⟩
    have e3 : pairs (n :: N) = pairs N₀ ++ [k, k] := by rw [hk, pairs_append]; rfl
    have h3 := h.insert_pairs t (R := []) (m :: N) (pairs N₀) k fun i hi => by
      rw [← e3]
      refine two_le_count_pairs (List.mem_cons_of_mem _ ?_)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hm
      · exact hi
    rw [e1, e2, e3]
    simpa using h3
  refine ⟨t', fun w hw => by rw [h.ev_fill t hw, ev_flatMap ht'], h2, fun n m k hn hm hk a b => ?_⟩
  have h3 := h.swap (t' n) (t' m) (t' k) a b
  have h4 : ∀ i ∈ N, ∀ c : WithOne T, c * t' i * t' i = c * t' i := fun i hi c => by
    rw [mul_assoc, ← WithOne.coe_mul, h2 i i hi hi]
  rw [h4 k hk, h4 m hm, h4 k hk, h4 m hm, ← WithOne.coe_mul, h2 n n hn hn] at h3
  exact h3

/-! ### Detection -/

-- There are distinct elements `e`, `c`, `z` with `e = e * e`, `c = e * c = c * e` and
-- `z = c * c = e * z = c * z`.
def DetectsCount (S : Type) [Semigroup S] : Prop :=
  ∃ e c z : S, e * e = e ∧ e * c = c ∧ c * e = c ∧ c * c = z ∧ e * z = z ∧ c * z = z ∧ c ≠ e ∧
    z ≠ e ∧ z ≠ c

-- If `S` satisfies `DetectsCount`, then for each identity of `S` a letter is absent from both sides
-- or from none, and it occurs at least twice on both sides or on none.
theorem DetectsCount.eq (h : DetectsCount S) {u v : List ℕ} (hS : Sat S u v) (i : ℕ) :
    (u.count i = 0 ↔ v.count i = 0) ∧ (2 ≤ u.count i ↔ 2 ≤ v.count i) := by
  obtain ⟨e, c, z, hee, hec, hce, hcc, hez, hcz, h1, h2, h3⟩ := h
  have key : ∀ w : List ℕ, ev (fun j => if j = i then c else e) w * (e : WithOne S) =
      ((if w.count i = 0 then e else if w.count i = 1 then c else z : S) : WithOne S) := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [ev_cons, mul_assoc, ih, ← WithOne.coe_mul]
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl, List.count_cons_self]
        obtain h0 | h0 | h0 : w.count j = 0 ∨ w.count j = 1 ∨ 2 ≤ w.count j := by omega
        · simp [h0, hce]
        · simp [h0, hcc]
        · have h4 : w.count j ≠ 0 := by omega
          have h5 : w.count j ≠ 1 := by omega
          simp [h4, h5, hcz]
      · rw [ite_eq_right hj, List.count_cons_of_ne hj]
        obtain h0 | h0 | h0 : w.count i = 0 ∨ w.count i = 1 ∨ 2 ≤ w.count i := by omega
        · simp [h0, hee]
        · simp [h0, hec]
        · have h4 : w.count i ≠ 0 := by omega
          have h5 : w.count i ≠ 1 := by omega
          simp [h4, h5, hez]
  have h4 := congrArg (· * (e : WithOne S)) (hS fun j => if j = i then c else e)
  simp only [key, WithOne.coe_inj] at h4
  have h5 : ∀ a b : ℕ, (if a = 0 then e else if a = 1 then c else z) =
      (if b = 0 then e else if b = 1 then c else z) → (a = 0 ↔ b = 0) ∧ (2 ≤ a ↔ 2 ≤ b) := by
    intro a b hab
    obtain rfl | rfl | ha : a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
    · obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
      · simp
      · exact absurd (show e = c from hab).symm h1
      · have h6 : b ≠ 0 := by omega
        have h7 : b ≠ 1 := by omega
        simp only [h6, h7, ite_true, ite_false] at hab
        exact absurd hab.symm h2
    · obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
      · exact absurd (show c = e from hab) h1
      · simp
      · have h6 : b ≠ 0 := by omega
        have h7 : b ≠ 1 := by omega
        simp only [h6, h7, one_ne_zero, ite_true, ite_false] at hab
        exact absurd hab.symm h3
    · have h6 : a ≠ 0 := by omega
      have h7 : a ≠ 1 := by omega
      obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
      · simp only [h6, h7, ite_true, ite_false] at hab
        exact absurd hab h2
      · simp only [h6, h7, one_ne_zero, ite_true, ite_false] at hab
        exact absurd hab h3
      · omega
  exact h5 _ _ h4

-- There are elements `e`, `f`, `a`, `c`, `z` with `e * a = f * a = a`, `a * e = z` and `a * f = c`
-- such that `c` and `z` absorb `e` and `f` on the right, `c ≠ a` and `z ≠ c`.
def DetectsNext (S : Type) [Semigroup S] : Prop :=
  ∃ e f a c z : S, e * a = a ∧ f * a = a ∧ a * e = z ∧ a * f = c ∧ c * e = c ∧ c * f = c ∧
    z * e = z ∧ z * f = z ∧ c ≠ a ∧ z ≠ c

-- A word in which `x` occurs exactly once has the form `A x B`, where `x` is not a letter of `A` or
-- `B`.
private theorem exists_linear {u : List ℕ} {x : ℕ} (h : u.count x = 1) :
    ∃ A B, u = A ++ x :: B ∧ x ∉ A ∧ x ∉ B := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < u.count x))
  refine ⟨A, B, rfl, fun hx => ?_, fun hx => ?_⟩
  · have := List.count_pos_iff.2 hx
    simp [List.count_append] at h
    omega
  · have := List.count_pos_iff.2 hx
    simp [List.count_append] at h
    omega

private theorem DetectsNext.fac (h : DetectsNext S) {u v : List ℕ} (hS : Sat S u v) {x y : ℕ}
    (hu : u.count x = 1) (hv : v.count x = 1) (hF : [x, y] <:+: u) : [x, y] <:+: v := by
  obtain ⟨e, f, a, c, z, hea, hfa, hae, haf, hce, hcf, hze, hzf, h1, h2⟩ := h
  have hxy : y ≠ x := by
    rintro rfl
    obtain ⟨A, B, rfl⟩ := hF
    simp [List.count_append] at hu
    omega
  let g : ℕ → S := fun j => if j = x then a else if j = y then f else e
  have hgx : g x = a := by simp [g]
  have hgy : g y = f := by simp [g, hxy]
  have hg : ∀ j, j ≠ x → g j = e ∨ g j = f := by
    intro j hj
    by_cases hj' : j = y
    · exact Or.inr (by rw [hj', hgy])
    · exact Or.inl (by simp [g, hj, hj'])
  have hg' : ∀ j, j ≠ x → j ≠ y → g j = e := by
    intro j hj hj'
    simp [g, hj, hj']
  -- the value of a word in which `x` is linear
  have key : ∀ {A B : List ℕ}, x ∉ A → x ∉ B → ev g (A ++ x :: B) =
      ((if B = [] then a else if B.head? = some y then c else z : S) : WithOne S) := by
    intro A B hA hB
    have h3 : ev g A * (a : WithOne S) = a := ev_mul_of_forall fun j hj => by
      rcases hg j (by rintro rfl; exact hA hj) with h | h <;> rw [h]
      exacts [hea, hfa]
    rw [ev_append, ev_cons, hgx, ← mul_assoc, h3]
    cases B with
    | nil => simp
    | cons j B =>
      have hB' : ∀ s : S, s * e = s → s * f = s → (s : WithOne S) * ev g B = s := fun s h4 h5 =>
        mul_ev_of_forall fun k hk => by
          rcases hg k (by rintro rfl; exact hB (List.mem_cons_of_mem _ hk)) with h | h <;> rw [h]
          exacts [h4, h5]
      rw [ev_cons, ← mul_assoc, ← WithOne.coe_mul]
      by_cases hj : j = y
      · subst hj
        rw [hgy, haf, hB' c hce hcf]
        simp
      · have hjx : j ≠ x := by rintro rfl; exact hB List.mem_cons_self
        rw [hg' j hjx hj, hae, hB' z hze hzf]
        simp [hj]
  obtain ⟨A, B, rfl, hA, hB⟩ := exists_linear hu
  obtain ⟨C, D, rfl, hC, hD⟩ := exists_linear hv
  rw [pair_infix_iff_head hu.le] at hF
  rw [pair_infix_iff_head hv.le]
  have h3 := hS g
  rw [key hA hB, key hC hD, WithOne.coe_inj, ite_eq_right (by rintro rfl; simp at hF),
    ite_eq_left hF] at h3
  by_cases hD0 : D = []
  · rw [ite_eq_left hD0] at h3
    exact absurd h3 h1
  · rw [ite_eq_right hD0] at h3
    by_contra hD1
    rw [ite_eq_right hD1] at h3
    exact h2 h3.symm

-- A semigroup that satisfies `RunLaws`, `DetectsCount`, `DetectsFirst` and `DetectsNext` has a
-- basis of identities in few letters.
theorem RunLaws.fewLetterBased_of_next (h : RunLaws S) (h₁ : DetectsCount S) (h₂ : DetectsFirst S)
    (h₃ : DetectsNext S) : FewLetterBased S := by
  refine ⟨5, fun T _ hT u v huv t => ?_⟩
  have : Nonempty S := Exists.nonempty h₁
  have hc := h₁.eq huv
  let N : List ℕ := u.filter fun i => decide (2 ≤ u.count i)
  have hN : ∀ i, i ∈ N ↔ 2 ≤ u.count i := fun i => by
    simp only [N, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun h => List.count_pos_iff.1 (by omega)
  obtain ⟨t', ht, h4, h5⟩ := (h.of_follows hT).exists_fill t N
  rw [ht u fun i hi => (hN i).1 hi, ht v fun i hi => (hc i).2.1 ((hN i).1 hi)]
  refine SameRuns.ev_eq (L := fun i => ¬ i ∈ N)
    (fun n m hn hm => h4 n m (not_not.1 hn) (not_not.1 hm))
    (fun n m k hn hm hk => h5 n m k (not_not.1 hn) (not_not.1 hm) (not_not.1 hk)) _ u v le_rfl
    (fun i hi => ?_) (fun i hi => ?_) ⟨?_, fun i hi => ?_, fun i j hi => ?_⟩
  · rw [hN] at hi
    omega
  · rw [hN, (hc i).2] at hi
    omega
  · cases u with
    | nil => rw [(Sat.nil_iff huv).1 rfl]
    | cons x u =>
      cases v with
      | nil => exact absurd ((Sat.nil_iff huv).2 rfl) (by simp)
      | cons y v => rw [h₂.head_eq huv]; rfl
  · rw [← List.count_pos_iff, ← List.count_pos_iff]
    have := (hc i).1
    omega
  · rw [hN] at hi
    constructor
    · intro hF
      have h6 := List.count_pos_iff.2 (hF.mem (.head _))
      have h7 := hc i
      exact h₃.fac huv (by omega) (by omega) hF
    · intro hF
      have h6 := List.count_pos_iff.2 (hF.mem (.head _))
      have h7 := hc i
      exact h₃.fac (Sat.symm huv) (by omega) (by omega) hF

/-! ### Semigroups that only detect linear letters next to each other -/

-- There are an idempotent `e` and elements `a = e * a ≠ a * e` and `b = b * e ≠ e * b` such that
-- `a * b` differs from an element `z = z * e` that is equal to `a * e * b`, `b * a` and
-- `e * b * a`.
def DetectsAdjacent (S : Type) [Semigroup S] : Prop :=
  ∃ e a b c z : S, e * e = e ∧ e * a = a ∧ b * e = b ∧ a * e ≠ a ∧ e * b ≠ b ∧ a * b = c ∧
    a * e * b = z ∧ b * a = z ∧ e * b * a = z ∧ z * e = z ∧ c ≠ z

private theorem DetectsAdjacent.head (h : DetectsAdjacent S) {u v : List ℕ} (hS : Sat S u v) {x : ℕ}
    (hu : u.count x = 1) (hv : v.count x = 1) (hx : u.head? = some x) : v.head? = some x := by
  obtain ⟨e, a, b, c, z, hee, -, hbe, -, heb, -⟩ := h
  have key : ∀ {A B : List ℕ}, x ∉ A → x ∉ B → ev (fun j => if j = x then b else e) (A ++ x :: B) =
      ((if A = [] then b else e * b : S) : WithOne S) := by
    intro A B hA hB
    have h1 : ∀ {W : List ℕ}, x ∉ W → ∀ j ∈ W, (if j = x then b else e) = e := fun hW j hj =>
      ite_eq_right (by rintro rfl; exact hW hj)
    rw [ev_append, ev_cons, ite_eq_left rfl, mul_ev_of_forall fun j hj => by rw [h1 hB j hj, hbe]]
    by_cases hA0 : A = []
    · rw [ite_eq_left hA0, hA0, ev_nil, one_mul]
    · rw [ite_eq_right hA0, ev_of_idem hee hA0 (h1 hA), WithOne.coe_mul]
  obtain ⟨A, B, rfl, hA, hB⟩ := exists_linear hu
  obtain ⟨C, D, rfl, hC, hD⟩ := exists_linear hv
  have hA0 : A = [] := by
    cases A with
    | nil => rfl
    | cons j A =>
      obtain rfl : j = x := by simpa using hx
      exact absurd List.mem_cons_self hA
  have h1 := hS fun j => if j = x then b else e
  rw [key hA hB, key hC hD, ite_eq_left hA0, WithOne.coe_inj] at h1
  by_cases hC0 : C = []
  · rw [hC0]
    rfl
  · rw [ite_eq_right hC0] at h1
    exact absurd h1.symm heb

private theorem DetectsAdjacent.last (h : DetectsAdjacent S) {A B C D : List ℕ} {x : ℕ}
    (hS : Sat S (A ++ x :: B) (C ++ x :: D)) (hA : x ∉ A) (hB : x ∉ B) (hC : x ∉ C) (hD : x ∉ D)
    (hB0 : B = []) : D = [] := by
  obtain ⟨e, a, b, c, z, hee, hea, -, hae, -⟩ := h
  have key : ∀ {A B : List ℕ}, x ∉ A → x ∉ B → ev (fun j => if j = x then a else e) (A ++ x :: B) =
      ((if B = [] then a else a * e : S) : WithOne S) := by
    intro A B hA hB
    have h1 : ∀ {W : List ℕ}, x ∉ W → ∀ j ∈ W, (if j = x then a else e) = e := fun hW j hj =>
      ite_eq_right (by rintro rfl; exact hW hj)
    rw [ev_append, ev_cons, ite_eq_left rfl, ← mul_assoc,
      ev_mul_of_forall fun j hj => by rw [h1 hA j hj, hea]]
    by_cases hB0 : B = []
    · rw [ite_eq_left hB0, hB0, ev_nil, mul_one]
    · rw [ite_eq_right hB0, ev_of_idem hee hB0 (h1 hB), WithOne.coe_mul]
  have h1 := hS fun j => if j = x then a else e
  rw [key hA hB, key hC hD, ite_eq_left hB0, WithOne.coe_inj] at h1
  by_contra hD0
  rw [ite_eq_right hD0] at h1
  exact hae h1.symm

private theorem DetectsAdjacent.fac (h : DetectsAdjacent S) {u v : List ℕ} (hS : Sat S u v)
    {x y : ℕ} (hu : u.count x = 1) (hv : v.count x = 1) (hy : u.count y = 1) (hy' : v.count y = 1)
    (hF : [x, y] <:+: u) : [x, y] <:+: v := by
  obtain ⟨e, a, b, c, z, hee, hea, hbe, -, -, hab, haeb, hba, heba, hze, hcz⟩ := h
  have hxy : y ≠ x := by
    rintro rfl
    obtain ⟨A, B, rfl⟩ := hF
    simp [List.count_append] at hu
    omega
  let g : ℕ → S := fun j => if j = x then a else if j = y then b else e
  have hgx : g x = a := by simp [g]
  have hgy : g y = b := by simp [g, hxy]
  have hg : ∀ {W : List ℕ}, x ∉ W → y ∉ W → ∀ j ∈ W, g j = e := by
    intro W hx hy j hj
    have h1 : j ≠ x := by rintro rfl; exact hx hj
    have h2 : j ≠ y := by rintro rfl; exact hy hj
    simp [g, h1, h2]
  have h3 := hS g
  -- the value of `u`
  have h4 : ev g u = c := by
    obtain ⟨A, B, rfl, hA, hB⟩ := exists_linear hu
    rw [pair_infix_iff_head hu.le] at hF
    cases B with
    | nil => simp at hF
    | cons j B =>
      obtain rfl : j = y := by simpa using hF
      have h5 : j ∉ A ∧ j ∉ B := by
        rw [List.count_append, List.count_cons_of_ne (Ne.symm hxy), List.count_cons_self] at hy
        exact ⟨List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega)⟩
      have h6 : x ∉ B := fun h => hB (List.mem_cons_of_mem _ h)
      rw [ev_append, ev_cons, ev_cons, hgx, hgy, ← mul_assoc,
        ev_mul_of_forall fun k hk => by rw [hg hA h5.1 k hk, hea],
        mul_ev_of_forall fun k hk => by rw [hg h6 h5.2 k hk, hbe], ← WithOne.coe_mul, hab]
  by_contra hv0
  have h5 : ev g v = z := by
    obtain ⟨C, D, rfl, hC, hD⟩ := exists_linear hv
    rw [pair_infix_iff_head hv.le] at hv0
    rw [List.count_append, List.count_cons_of_ne (Ne.symm hxy)] at hy'
    have h6 : y ∈ C ∨ y ∈ D := by
      by_contra h7
      rw [not_or] at h7
      rw [List.count_eq_zero.2 h7.1, List.count_eq_zero.2 h7.2] at hy'
      omega
    rcases h6 with h6 | h6
    · obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem h6
      rw [List.count_append, List.count_cons_self] at hy'
      have h7 : y ∉ C₁ := List.count_eq_zero.1 (by omega)
      have h8 : y ∉ C₂ := List.count_eq_zero.1 (by omega)
      have h9 : y ∉ D := List.count_eq_zero.1 (by omega)
      have h10 : x ∉ C₁ := fun h => hC (by simp [h])
      have h11 : x ∉ C₂ := fun h => hC (by simp [h])
      have h12 : ev g C₁ * (b : WithOne S) * a = z := by
        rcases ev_eq_one_or hee (hg h10 h7) with h | h <;> rw [h]
        · rw [one_mul, ← WithOne.coe_mul, hba]
        · rw [← WithOne.coe_mul, ← WithOne.coe_mul, heba]
      rw [ev_append, ev_append, ev_cons, ev_cons, hgx, hgy,
        mul_ev_of_forall fun k hk => by rw [hg h11 h8 k hk, hbe], ← mul_assoc, h12,
        mul_ev_of_forall fun k hk => by rw [hg hD h9 k hk, hze]]
    · obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem h6
      rw [List.count_append, List.count_cons_self] at hy'
      have h7 : y ∉ C := List.count_eq_zero.1 (by omega)
      have h8 : y ∉ D₁ := List.count_eq_zero.1 (by omega)
      have h9 : y ∉ D₂ := List.count_eq_zero.1 (by omega)
      have h10 : x ∉ D₁ := fun h => hD (by simp [h])
      have h11 : x ∉ D₂ := fun h => hD (by simp [h])
      have h12 : D₁ ≠ [] := by
        rintro rfl
        exact hv0 rfl
      rw [ev_append, ev_cons, ev_append, ev_cons, hgx, hgy, ← mul_assoc,
        ev_mul_of_forall fun k hk => by rw [hg hC h7 k hk, hea],
        mul_ev_of_forall fun k hk => by rw [hg h11 h9 k hk, hbe],
        ev_of_idem hee h12 (hg h10 h8), ← mul_assoc, ← WithOne.coe_mul, ← WithOne.coe_mul,
        haeb]
  rw [h4, h5, WithOne.coe_inj] at h3
  exact hcz h3

-- The word `x y` is a factor of `w.map f` if and only if `x = f i` and `y = f j` for some factor
-- `i j` of `w`.
private theorem pair_infix_map_iff {f : ℕ → ℕ} {w : List ℕ} {x y : ℕ} :
    [x, y] <:+: w.map f ↔ ∃ i j, [i, j] <:+: w ∧ f i = x ∧ f j = y := by
  rw [List.infix_map_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨i, l, rfl, hi, h⟩ := List.map_eq_cons_iff.1 h.symm
    obtain ⟨j, l, rfl, hj, h⟩ := List.map_eq_cons_iff.1 h
    obtain rfl := List.map_eq_nil_iff.1 h
    exact ⟨i, j, hl, hi, hj⟩
  · rintro ⟨i, j, h, rfl, rfl⟩
    exact ⟨_, h, rfl⟩

-- A semigroup with commuting squares that satisfies `RunLaws`, `DetectsCount` and `DetectsAdjacent`
-- has a basis of identities in few letters.
theorem RunLaws.fewLetterBased_of_adjacent (h : RunLaws S)
    (hcomm : ∀ x y : S, x * x * (y * y) = y * y * (x * x)) (h₁ : DetectsCount S)
    (h₂ : DetectsAdjacent S) : FewLetterBased S := by
  classical
  refine ⟨5, fun T _ hT u v huv t => ?_⟩
  have : Nonempty S := Exists.nonempty h₁
  have hc := h₁.eq huv
  let N : List ℕ := u.filter fun i => decide (2 ≤ u.count i)
  have hN : ∀ i, i ∈ N ↔ 2 ≤ u.count i := fun i => by
    simp only [N, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun h => List.count_pos_iff.1 (by omega)
  have hlin : ∀ i, i ∉ N → (i ∈ u → u.count i = 1 ∧ v.count i = 1) ∧
      (i ∈ v → u.count i = 1 ∧ v.count i = 1) := by
    intro i hi
    rw [hN] at hi
    have h3 := hc i
    exact ⟨fun h => by have := List.count_pos_iff.2 h; omega,
      fun h => by have := List.count_pos_iff.2 h; omega⟩
  obtain ⟨t', ht, h4, h5⟩ := (h.of_follows hT).exists_fill t N
  rw [ht u fun i hi => (hN i).1 hi, ht v fun i hi => (hc i).2.1 ((hN i).1 hi)]
  -- one letter for all letters of `N`
  have hcommT : ∀ x y : T, x * x * (y * y) = y * y * (x * x) := by
    intro x y
    have hS : Sat S [0, 0, 1, 1] [1, 1, 0, 0] := fun z => by
      simp only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, ← mul_assoc]
      have := hcomm (z 0) (z 1)
      simpa only [← mul_assoc] using this
    have := Follows.sat hT hS (by simp) (by simp) fun i => if i = 0 then x else y
    simp only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, WithOne.coe_inj, ite_true, one_ne_zero,
      ite_false] at this
    simpa only [mul_assoc] using this
  have heq : ∀ n m, n ∈ N → m ∈ N → t' n = t' m := by
    intro n m hn hm
    have h6 := hcommT (t' n) (t' m)
    rwa [h4 n n hn hn, h4 m m hm hm, h4 n m hn hm, h4 m n hm hn] at h6
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, i ∈ N → M ∈ N := by
    by_cases hN0 : ∃ M, M ∈ N
    · obtain ⟨M, hM⟩ := hN0
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hN0⟩
  let ρ : ℕ → ℕ := fun i => if i ∈ N then M else i
  have hρN : ∀ i, i ∈ N → ρ i = M := fun i hi => ite_eq_left hi
  have hρL : ∀ i, i ∉ N → ρ i = i := fun i hi => ite_eq_right hi
  have hρ : ∀ i x, x ∉ N → ρ i = x → i = x := by
    intro i x hx hi
    by_cases h6 : i ∈ N
    · rw [hρN i h6] at hi
      exact absurd (hi ▸ hM i h6) hx
    · rwa [hρL i h6] at hi
  have hev : ∀ w, ev t' w = ev t' (w.map ρ) := by
    intro w
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, ev_cons, ev_cons, ih]
      by_cases hi : i ∈ N
      · rw [hρN i hi, heq i M hi (hM i hi)]
      · rw [hρL i hi]
  have hcount : ∀ (w : List ℕ) (x : ℕ), x ∉ N → (w.map ρ).count x = w.count x := by
    intro w x hx
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.count_cons, List.count_cons, ih]
      by_cases hi : i = x
      · subst hi
        rw [hρL i hx]
      · have h6 : ρ i ≠ x := fun h => hi (hρ i x hx h)
        simp [hi, h6]
  -- factors that start with a linear letter
  have hfac : ∀ {u v : List ℕ}, Sat S u v →
      (∀ i, i ∉ N → (i ∈ u → u.count i = 1 ∧ v.count i = 1) ∧
        (i ∈ v → u.count i = 1 ∧ v.count i = 1)) →
      ∀ x y, x ∉ N → [x, y] <:+: u.map ρ → [x, y] <:+: v.map ρ := by
    intro u v huv hlin x y hx hF
    obtain ⟨i, j, hij, hi, hj⟩ := pair_infix_map_iff.1 hF
    obtain rfl := hρ i x hx hi
    obtain ⟨hu, hv⟩ := (hlin i hx).1 (hij.mem (.head _))
    by_cases hjN : j ∈ N
    · obtain ⟨A, B, rfl, hA, hB⟩ := exists_linear hu
      obtain ⟨C, D, rfl, hC, hD⟩ := exists_linear hv
      rw [pair_infix_iff_head hu.le] at hij
      cases D with
      | nil =>
        have h6 := h₂.last (Sat.symm huv) hC hD hA hB rfl
        rw [h6] at hij
        simp at hij
      | cons k D =>
        have hFk : [i, k] <:+: C ++ i :: k :: D := ⟨C, D, by simp⟩
        have hkN : k ∈ N := by
          by_contra hkN
          obtain ⟨h6, h7⟩ := (hlin k hkN).2 (by simp)
          have h8 := h₂.fac (Sat.symm huv) hv hu h7 h6 hFk
          rw [pair_infix_iff_head hu.le, hij] at h8
          obtain rfl : j = k := by simpa using h8
          exact hkN hjN
        exact pair_infix_map_iff.2 ⟨i, k, hFk, hi, by rw [hρN k hkN, ← hρN j hjN, hj]⟩
    · obtain ⟨h6, h7⟩ := (hlin j hjN).1 (hij.mem (.tail _ (.head _)))
      exact pair_infix_map_iff.2 ⟨i, j, h₂.fac huv hu hv h6 h7 hij, hi, hj⟩
  rw [hev u, hev v]
  refine SameRuns.ev_eq (L := fun i => ¬ i ∈ N)
    (fun n m hn hm => h4 n m (not_not.1 hn) (not_not.1 hm))
    (fun n m k hn hm hk => h5 n m k (not_not.1 hn) (not_not.1 hm) (not_not.1 hk)) _ _ _ le_rfl
    (fun i hi => ?_) (fun i hi => ?_) ⟨?_, fun i hi => ?_, fun i j hi => ?_⟩
  · rw [hcount u i hi]
    rw [hN] at hi
    omega
  · rw [hcount v i hi]
    rw [hN, (hc i).2] at hi
    omega
  · cases hu0 : u with
    | nil => rw [(Sat.nil_iff huv).1 hu0]
    | cons x u' =>
      cases hv0 : v with
      | nil => exact absurd ((Sat.nil_iff huv).2 hv0) (by rw [hu0]; simp)
      | cons y v' =>
        have hxu : x ∈ u := by rw [hu0]; simp
        have hyv : y ∈ v := by rw [hv0]; simp
        rw [List.map_cons, List.map_cons, List.head?_cons, List.head?_cons]
        by_cases hx : x ∈ N
        · by_cases hy : y ∈ N
          · rw [hρN x hx, hρN y hy]
          · obtain ⟨h6, h7⟩ := (hlin y hy).2 hyv
            have h8 := h₂.head (Sat.symm huv) h7 h6 (by rw [hv0]; rfl)
            rw [hu0] at h8
            obtain rfl : x = y := by simpa using h8
            rfl
        · obtain ⟨h6, h7⟩ := (hlin x hx).1 hxu
          have h8 := h₂.head huv h6 h7 (by rw [hu0]; rfl)
          rw [hv0] at h8
          obtain rfl : y = x := by simpa using h8
          rfl
  · rw [← List.count_pos_iff, ← List.count_pos_iff, hcount u i hi, hcount v i hi]
    have := (hc i).1
    omega
  · exact ⟨hfac huv hlin i j hi, hfac (Sat.symm huv) (fun i hi => by
      have := hlin i hi
      tauto) i j hi⟩

end MathlibExt.Algebra.SemigroupIdentities.Internal
