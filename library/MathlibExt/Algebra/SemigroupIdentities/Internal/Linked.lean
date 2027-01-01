/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.LocalMonoid

/-!
# Linked words

A word is linked if it is built from a factor `x B x` by adding, again and again, a factor that ends
with a letter which occurs before (or, in a second version, a factor `y B y`). In a semigroup that
satisfies `LinkLaws`, the value of a linked word that starts with `x` absorbs the power `x ^ w` on
both sides, and between two copies of `x ^ w` the value of a nonempty word can be computed in the
local monoid at this power.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The linked words: every word `x B x` is linked, and if `P` is linked, then so is `P B g` for each
-- letter `g` of `P` and, if `β` holds, also `P y B y`.
inductive Linked (β : Prop) : List ℕ → Prop
  -- A word that starts with `x` and ends with another letter `x` is linked.
  | base (x : ℕ) (B : List ℕ) : Linked β (x :: B ++ [x])
  -- If `P` is linked and `g` is a letter of `P`, then `P B g` is linked.
  | old {P : List ℕ} (B : List ℕ) (g : ℕ) : Linked β P → g ∈ P → Linked β (P ++ B ++ [g])
  -- If `β` holds and `P` is linked, then `P y B y` is linked.
  | new {P : List ℕ} (B : List ℕ) (y : ℕ) : β → Linked β P → Linked β (P ++ y :: B ++ [y])

-- The first letter of a linked word occurs in it again.
theorem Linked.exists_head {β : Prop} {P : List ℕ} (h : Linked β P) :
    ∃ x B C, P = x :: B ++ x :: C := by
  induction h with
  | base x B => exact ⟨x, B, [], rfl⟩
  | old B g _ _ ih =>
    obtain ⟨x, B', C, rfl⟩ := ih
    exact ⟨x, B', C ++ B ++ [g], by simp⟩
  | new B y _ _ ih =>
    obtain ⟨x, B', C, rfl⟩ := ih
    exact ⟨x, B', C ++ y :: B ++ [y], by simp⟩

-- The laws for linked words, with a positive exponent `w`: the powers `x ^ w` are idempotent, can
-- be inserted between two letters `x`, and are absorbed on the right by `g c x ^ w d g` and, if `β`
-- holds, by `x ^ w y d y`.
structure LinkLaws (β : Prop) (w : ℕ) (S : Type) [Semigroup S] : Prop where
  -- The exponent `w` is positive.
  pos : 0 < w
  -- The powers `x ^ w` are idempotent.
  idem : ∀ x : S, (x : WithOne S) ^ w * (x : WithOne S) ^ w = (x : WithOne S) ^ w
  -- The power `x ^ w` can be inserted between two letters `x`.
  insert : ∀ (x : S) (y z : WithOne S),
    (x : WithOne S) * y * z * x = x * y * (x : WithOne S) ^ w * z * x
  -- The word `g c x ^ w d g` absorbs `x ^ w` on its right.
  old : ∀ (g x : S) (c d : WithOne S), (g : WithOne S) * c * (x : WithOne S) ^ w * d * g =
    g * c * (x : WithOne S) ^ w * d * g * (x : WithOne S) ^ w
  -- If `β` holds, then the word `x ^ w y d y` absorbs `x ^ w` on its right.
  new : β → ∀ (x y : S) (d : WithOne S), (x : WithOne S) ^ w * y * d * y =
    (x : WithOne S) ^ w * y * d * y * (x : WithOne S) ^ w

-- The laws for linked words pass from `S` to `T` if `T` satisfies the identities of `S` in four
-- letters.
theorem LinkLaws.of_follows {β : Prop} {w : ℕ} (h : LinkLaws β w S) (hT : Follows 4 S T) :
    LinkLaws β w T where
  pos := h.pos
  idem x := by
    have := Follows.sat hT (u := List.replicate w 0 ++ List.replicate w 0) (v := List.replicate w 0)
      (fun z => by rw [ev_append, ev_replicate]; exact h.idem (z 0)) (by simp [List.mem_replicate])
      (by simp [List.mem_replicate]) fun _ => x
    rwa [ev_append, ev_replicate] at this
  insert x y z := by
    obtain ⟨Y, b, hY, hb⟩ := exists_slot y x 1
    obtain ⟨Z, c, hZ, hc⟩ := exists_slot z x 2
    let t : ℕ → T := fun i => match i with | 0 => x | 1 => b | _ => c
    have := Follows.sat hT (u := 0 :: Y ++ Z ++ [0]) (v := 0 :: Y ++ List.replicate w 0 ++ Z ++ [0])
      (fun z => by simpa [mul_assoc] using h.insert (z 0) (ev z Y) (ev z Z))
      (by
        intro i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | (hi | hi) | rfl
        · omega
        · rw [hY i hi]; omega
        · rw [hZ i hi]; omega
        · omega)
      (by
        intro i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, List.mem_replicate] at hi
        rcases hi with rfl | ((hi | hi) | hi) | rfl
        · omega
        · rw [hY i hi]; omega
        · omega
        · rw [hZ i hi]; omega
        · omega)
      t
    simp only [List.cons_append, ev_cons, ev_append, ev_nil, ev_replicate, hb t rfl, hc t rfl,
      mul_one, mul_assoc] at this
    simp only [mul_assoc]
    exact this
  old g x c d := by
    obtain ⟨Y, b, hY, hb⟩ := exists_slot c x 2
    obtain ⟨Z, e, hZ, he⟩ := exists_slot d x 3
    let t : ℕ → T := fun i => match i with | 0 => g | 1 => x | 2 => b | _ => e
    have := Follows.sat hT (u := 0 :: Y ++ List.replicate w 1 ++ Z ++ [0])
      (v := 0 :: Y ++ List.replicate w 1 ++ Z ++ [0] ++ List.replicate w 1)
      (fun z => by simpa [mul_assoc] using h.old (z 0) (z 1) (ev z Y) (ev z Z))
      (by
        intro i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, List.mem_replicate] at hi
        rcases hi with rfl | ((hi | hi) | hi) | rfl
        · omega
        · rw [hY i hi]; omega
        · omega
        · rw [hZ i hi]; omega
        · omega)
      (by
        intro i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, List.mem_replicate] at hi
        rcases hi with rfl | (((hi | hi) | hi) | rfl) | hi
        · omega
        · rw [hY i hi]; omega
        · omega
        · rw [hZ i hi]; omega
        · omega
        · omega)
      t
    simp only [List.cons_append, ev_cons, ev_append, ev_nil, ev_replicate, hb t rfl, he t rfl,
      mul_one, mul_assoc] at this
    simp only [mul_assoc]
    exact this
  new hβ x y d := by
    obtain ⟨Z, e, hZ, he⟩ := exists_slot d x 2
    let t : ℕ → T := fun i => match i with | 0 => x | 1 => y | _ => e
    have := Follows.sat hT (u := List.replicate w 0 ++ 1 :: Z ++ [1])
      (v := List.replicate w 0 ++ 1 :: Z ++ [1] ++ List.replicate w 0)
      (fun z => by simpa [mul_assoc] using h.new hβ (z 0) (z 1) (ev z Z))
      (by
        intro i hi
        simp only [List.append_assoc, List.cons_append, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, List.mem_replicate] at hi
        rcases hi with hi | rfl | hi | rfl
        · omega
        · omega
        · rw [hZ i hi]; omega
        · omega)
      (by
        intro i hi
        simp only [List.append_assoc, List.cons_append, List.mem_cons, List.mem_append,
          List.nil_append, List.mem_replicate] at hi
        rcases hi with hi | rfl | hi | rfl | hi
        · omega
        · omega
        · rw [hZ i hi]; omega
        · omega
        · omega)
      t
    simp only [ev_cons, ev_append, ev_nil, ev_replicate, he t rfl, mul_one, mul_assoc] at this
    simp only [mul_assoc]
    exact this

-- In a semigroup with the laws for linked words, the value of a linked word that starts with `x`
-- absorbs the power `x ^ w` on its right.
theorem Linked.absorb {β : Prop} {w : ℕ} (hL : LinkLaws β w T) (t : ℕ → T) {P : List ℕ}
    (h : Linked β P) : ∀ x C, P = x :: C → ev t P = ev t P * (t x : WithOne T) ^ w := by
  induction h with
  | base x B =>
    rintro y C hC
    obtain rfl : x = y := by simpa using congrArg (·.head?) hC
    have := hL.insert (t x) (ev t B) 1
    simp only [mul_one] at this
    simp only [List.cons_append, ev_cons, ev_append, ev_nil, mul_one, mul_assoc] at this ⊢
    rw [this, pow_mul_comm']
  | @old P B g hP hg ih =>
    rintro x C hC
    obtain ⟨y, D, D', rfl⟩ := hP.exists_head
    obtain rfl : y = x := by simpa using congrArg (·.head?) hC
    have h1 := ih y _ rfl
    obtain ⟨P₁, P₂, hP'⟩ := List.append_of_mem hg
    rw [hP'] at h1 ⊢
    have h2 := congrArg (ev t P₁ * ·) (hL.old (t g) (t y) (ev t P₂) (ev t B))
    have h3 : ev t (P₁ ++ g :: P₂) * (ev t B * t g) =
        ev t (P₁ ++ g :: P₂) * (ev t B * t g) * (t y : WithOne T) ^ w := by
      rw [h1]
      simpa [mul_assoc] using h2
    simpa [mul_assoc] using h3
  | @new P B y hβ hP ih =>
    rintro x C hC
    obtain ⟨z, D, D', rfl⟩ := hP.exists_head
    obtain rfl : z = x := by simpa using congrArg (·.head?) hC
    have h1 := ih z _ rfl
    have h2 := hL.new hβ (t z) (t y) (ev t B)
    rw [List.append_assoc, ev_append, h1, mul_assoc]
    have h3 : (t z : WithOne T) ^ w * ev t (y :: B ++ [y]) =
        (t z : WithOne T) ^ w * ev t (y :: B ++ [y]) * (t z : WithOne T) ^ w := by
      simpa [mul_assoc] using h2
    conv_lhs => rw [h3]
    simp only [mul_assoc]

-- In a semigroup with the laws for linked words, the value of a linked word that starts with `x`
-- absorbs the power `x ^ w` on its left.
theorem Linked.absorb_left {β : Prop} {w : ℕ} (hL : LinkLaws β w T) (t : ℕ → T) {P : List ℕ}
    (h : Linked β P) {x : ℕ} {C : List ℕ} (hP : P = x :: C) :
    ev t P = (t x : WithOne T) ^ w * ev t P := by
  obtain ⟨y, D, D', rfl⟩ := h.exists_head
  obtain rfl : y = x := by simpa using congrArg (·.head?) hP
  have := congrArg (· * ev t D') (hL.insert (t y) 1 (ev t D))
  simp only [List.cons_append, ev_cons, ev_append, mul_one, mul_assoc] at this ⊢
  calc _ = _ := this
    _ = _ := by rw [← mul_assoc, ← pow_mul_comm', mul_assoc]

-- In a semigroup with the laws for linked words, the value of a nonempty word between two copies of
-- `g = x ^ w` is its value with each letter `i` read as `g * t i * g`.
theorem LinkLaws.localize {β : Prop} {w : ℕ} (hL : LinkLaws β w T) {x g : T}
    (hg : (x : WithOne T) ^ w = g) (t : ℕ → T) {P : List ℕ} (hP : P ≠ []) :
    (g : WithOne T) * ev t P * g = ev (fun i => g * t i * g) P := by
  have hgg : (g : WithOne T) * g = g := by rw [← hg]; exact hL.idem x
  have key : ∀ a b : WithOne T, (g : WithOne T) * a * b * g = g * a * g * b * g := by
    intro a b
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.pos.ne'
    have h1 := congrArg ((x : WithOne T) ^ m * · * (x : WithOne T) ^ m) (hL.insert x a b)
    rw [hg] at h1
    have h2 : (x : WithOne T) ^ m * x = g := by rw [← hg, pow_succ]
    have h3 : (x : WithOne T) * (x : WithOne T) ^ m = g := by rw [← hg, pow_succ']
    have h4 : ∀ c : WithOne T, (x : WithOne T) ^ m * (x * c * x) * (x : WithOne T) ^ m =
        g * c * g := by
      intro c
      calc _ = ((x : WithOne T) ^ m * x) * c * (x * (x : WithOne T) ^ m) := by
            simp only [mul_assoc]
        _ = _ := by rw [h2, h3]
    have h5 := h4 (a * b)
    have h6 := h4 (a * g * b)
    simp only [mul_assoc] at h1 h5 h6 ⊢
    rw [← h5, h1, h6]
  induction P with
  | nil => exact absurd rfl hP
  | cons i P ih =>
    by_cases hP' : P = []
    · subst hP'
      simp
    · rw [ev_cons, ev_cons, ← ih hP', ← mul_assoc, key]
      simp only [WithOne.coe_mul, mul_assoc]
      rw [← mul_assoc (g : WithOne T) g, hgg]

end MathlibExt.Algebra.SemigroupIdentities.Internal
