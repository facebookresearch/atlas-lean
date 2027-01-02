/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Cuts

/-!
# Bases of identities that respect cuts

A nonempty semigroup that satisfies `CutLaws` has a basis of identities in few letters if the
product of its local monoids has one.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

open Subsemigroup (corner mem_corner_iff)

variable {S T : Type} [Semigroup S] [Semigroup T]

-- There are an idempotent `e`, elements `p`, `q` and disjoint sets `P`, `Q` with `e * p ∈ P` and
-- `e * q ∈ Q` that are closed under products with `p` and `q` on the right.
def DetectsFirstAfter (S : Type) [Semigroup S] : Prop :=
  ∃ (e p q : S) (P Q : Set S), e * e = e ∧ e * p ∈ P ∧ e * q ∈ Q ∧ (∀ a ∈ P, a ∉ Q) ∧
    (∀ a ∈ P, a * p ∈ P ∧ a * q ∈ P) ∧ ∀ a ∈ Q, a * p ∈ Q ∧ a * q ∈ Q

-- There are elements `p`, `q` and disjoint sets `P`, `Q` with `p ∈ P` and `q ∈ Q` that are closed
-- under products with `p` and `q` on the right.
def DetectsFirst (S : Type) [Semigroup S] : Prop :=
  ∃ (p q : S) (P Q : Set S), p ∈ P ∧ q ∈ Q ∧ (∀ a ∈ P, a ∉ Q) ∧
    (∀ a ∈ P, a * p ∈ P ∧ a * q ∈ P) ∧ ∀ a ∈ Q, a * p ∈ Q ∧ a * q ∈ Q

-- The laws `LinkLaws β w` for linked words, conditions on single letters and on the beginnings of
-- words, and the condition `DetectsCuts`, or `β` together with `DetectsLetters`.
structure CutLaws (β : Prop) (w : ℕ) (S : Type) [Semigroup S] : Prop where
  -- The laws `LinkLaws β w` hold.
  link : LinkLaws β w S
  -- If, for some `k`, `a ^ (k + 2) = a` for all elements `a` of all local monoids, then `s ^ w` can
  -- be inserted after a letter `s` that lies between two letters `y`.
  single : ∀ k : ℕ, (∀ e a : S, e * e = e → e * a = a → a * e = a →
      (a : WithOne S) ^ (k + 2) = a) → ∀ (y s : S) (c d : WithOne S),
        (y : WithOne S) * c * s * d * y = y * c * s * (s : WithOne S) ^ w * d * y
  -- The law `p y c x ^ w d y = p x ^ w y c x ^ w d y` holds, or `DetectsFirstAfter` holds.
  front : (∀ (p x y : S) (c d : WithOne S), (p : WithOne S) * y * c * (x : WithOne S) ^ w * d * y =
      p * (x : WithOne S) ^ w * y * c * (x : WithOne S) ^ w * d * y) ∨ DetectsFirstAfter S
  -- The law `y c x ^ w d y = x ^ w y c x ^ w d y` holds, or `DetectsFirst` holds.
  start : (∀ (x y : S) (c d : WithOne S), (y : WithOne S) * c * (x : WithOne S) ^ w * d * y =
      (x : WithOne S) ^ w * y * c * (x : WithOne S) ^ w * d * y) ∨ DetectsFirst S
  -- The condition `DetectsCuts` holds, or both `β` and `DetectsLetters` hold.
  detect : DetectsCuts S ∨ (β ∧ DetectsLetters S)

-- If `P` is closed under products with `p` and `q` on the right, then it contains the product of
-- each of its elements with the value of a word whose letter `x` is read as `p` and whose other
-- letters are all read as `q`.
theorem mem_of_first {p q : S} {P : Set S} (hP : ∀ a ∈ P, a * p ∈ P ∧ a * q ∈ P) (x : ℕ)
    (w : List ℕ) : ∀ a ∈ P, ∃ b ∈ P,
      (a : WithOne S) * ev (fun j => if j = x then p else q) w = b := by
  induction w with
  | nil => exact fun a ha => ⟨a, ha, by simp⟩
  | cons i w ih =>
    intro a ha
    by_cases hi : i = x
    · obtain ⟨b, hb, hb'⟩ := ih (a * p) (hP a ha).1
      exact ⟨b, hb, by rw [← hb', ev_cons, ite_eq_left hi, WithOne.coe_mul, mul_assoc]⟩
    · obtain ⟨b, hb, hb'⟩ := ih (a * q) (hP a ha).2
      exact ⟨b, hb, by rw [← hb', ev_cons, ite_eq_right hi, WithOne.coe_mul, mul_assoc]⟩

private theorem DetectsFirstAfter.head_eq (h : DetectsFirstAfter S) {x y : ℕ} {u v : List ℕ}
    (huv : EpsL S (x :: u) (y :: v)) : x = y := by
  by_contra hxy
  obtain ⟨e, p, q, P, Q, he, hp, hq, hPQ, hP, hQ⟩ := h
  have h1 := huv e he fun j => if j = x then p else q
  obtain ⟨a, ha, ha'⟩ := mem_of_first hP x u _ hp
  obtain ⟨b, hb, hb'⟩ := mem_of_first hQ x v _ hq
  rw [ev_cons, ev_cons, ite_eq_left rfl, ite_eq_right (Ne.symm hxy), ← mul_assoc, ← mul_assoc,
    ← WithOne.coe_mul, ← WithOne.coe_mul, ha', hb'] at h1
  have h2 : a = b := by exact_mod_cast h1
  exact hPQ a ha (h2 ▸ hb)

-- If `S` satisfies `DetectsFirst`, then the nonempty sides `x :: u` and `y :: v` of an identity of
-- `S` start with the same letter.
theorem DetectsFirst.head_eq (h : DetectsFirst S) {x y : ℕ} {u v : List ℕ}
    (huv : Sat S (x :: u) (y :: v)) : x = y := by
  by_contra hxy
  obtain ⟨p, q, P, Q, hp, hq, hPQ, hP, hQ⟩ := h
  have h1 := huv fun j => if j = x then p else q
  obtain ⟨a, ha, ha'⟩ := mem_of_first hP x u _ hp
  obtain ⟨b, hb, hb'⟩ := mem_of_first hQ x v _ hq
  rw [ev_cons, ev_cons, ite_eq_left rfl, ite_eq_right (Ne.symm hxy), ha', hb'] at h1
  have h2 : a = b := by exact_mod_cast h1
  exact hPQ a ha (h2 ▸ hb)

-- Let `A B` and `A' B'` have the same value after every idempotent of `S`, where `A` and `A'` are
-- nonempty and have the same letters, `B` and `B'` have the same letters, and `A` and `B` have no
-- letter in common. Then every local monoid of `S` satisfies `A = A'`.
private theorem EpsL.sat_corner {A B A' B' : List ℕ} (h : EpsL S (A ++ B) (A' ++ B')) (hA : A ≠ [])
    (hA' : A' ≠ []) (hAA : ∀ i, i ∈ A ↔ i ∈ A') (hBB : ∀ i, i ∈ B ↔ i ∈ B') (hAB : ∀ i ∈ A, i ∉ B)
    {e : S} (he : e * e = e) : Sat (corner e) A A' := by
  classical
  intro a
  let ι : corner e →ₙ* S := MulMemClass.subtype (corner e)
  have h1 := h e he fun i => if i ∈ A then (a i).1 else e
  have h2 : ∀ (C D : List ℕ), C ≠ [] → (∀ i ∈ C, i ∈ A) → (∀ i ∈ D, i ∉ A) →
      (e : WithOne S) * ev (fun i => if i ∈ A then (a i).1 else e) (C ++ D) =
        WithOne.mapMulHom ι (ev a C) := by
    intro C D hC hCA hDA
    obtain ⟨s, hs⟩ := exists_ev_eq a hC
    have h3 : ev (fun i => if i ∈ A then (a i).1 else e) C =
        WithOne.mapMulHom ι (ev a C) := by
      rw [← ev_mulHom]
      exact ev_congr fun i hi => ite_eq_left (hCA i hi)
    obtain ⟨h4, h5⟩ := (mem_corner_iff he).1 s.2
    rw [ev_append, h3, hs, WithOne.mapMulHom_coe, ← mul_assoc, ← WithOne.coe_mul,
      show e * ι s = ι s from h4]
    exact mul_ev_eq (show ι s * e = ι s from h5) fun i hi => ite_eq_right (hDA i hi)
  rw [h2 A B hA (fun _ => id) (fun i hi hi' => hAB i hi' hi),
    h2 A' B' hA' (fun i => (hAA i).2) (fun i hi hi' => hAB i hi' ((hBB i).2 hi))] at h1
  exact WithOne.mapMulHom_injective (f := ι) Subtype.val_injective h1

-- Under the same conditions on the letters, `B` and `B'` have the same value after every idempotent
-- of `S`.
private theorem EpsL.tail {A B A' B' : List ℕ} (h : EpsL S (A ++ B) (A' ++ B'))
    (hAA : ∀ i, i ∈ A ↔ i ∈ A') (hBB : ∀ i, i ∈ B ↔ i ∈ B') (hAB : ∀ i ∈ A, i ∉ B) :
    EpsL S B B' := by
  classical
  intro e he z
  have h1 := h e he fun i => if i ∈ A then e else z i
  have h2 : ∀ D : List ℕ, (∀ i ∈ D, i ∉ A) → ev (fun i => if i ∈ A then e else z i) D = ev z D :=
    fun D hD => ev_congr fun i hi => ite_eq_right (hD i hi)
  rwa [ev_append, ev_append, ← mul_assoc, ← mul_assoc, mul_ev_eq he fun i hi => ite_eq_left hi,
    mul_ev_eq he fun i hi => ite_eq_left ((hAA i).2 hi),
    h2 B fun i hi hi' => hAB i hi' hi, h2 B' fun i hi hi' => hAB i hi' ((hBB i).2 hi)] at h1

private theorem idem_mul_ev {e a : S} (he : e * e = e) (hae : a * e = a) (x : ℕ) (w : List ℕ) :
    (e : WithOne S) * ev (fun j => if j = x then a else e) w =
      e * (a : WithOne S) ^ w.count x := by
  have hae' : (a : WithOne S) * e = a := by exact_mod_cast congrArg WithOne.coe hae
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    rw [ev_append, ← mul_assoc, ih, ev_cons, ev_nil, mul_one, List.count_append]
    by_cases hi : i = x
    · subst hi
      simp [pow_succ, mul_assoc]
    · rw [ite_eq_right hi, List.count_singleton, ite_eq_right (by simpa using hi), add_zero]
      cases w.count x with
      | zero => simp only [pow_zero, mul_one, ← WithOne.coe_mul, he]
      | succ n => rw [pow_succ, mul_assoc, mul_assoc, hae', ← mul_assoc]

-- Let `T` satisfy `LinkLaws β w`. The value of a linked word that contains `x`, but starts with
-- another letter `y`, has the form `y c x ^ w d y`, if `x` occurs at least twice in the word or
-- `s ^ w` can be inserted after each letter `s` that lies between two letters `y`.
private theorem Linked.exists_form {β : Prop} {w : ℕ} (hL : LinkLaws β w T) (t : ℕ → T) {A : List ℕ}
    (h : Linked β A) {x y : ℕ} {C : List ℕ} (hA : A = y :: C) (hxy : x ≠ y) (hx : x ∈ A)
    (hs : 2 ≤ A.count x ∨ ∀ (y s : T) (c d : WithOne T), (y : WithOne T) * c * s * d * y =
      y * c * s * (s : WithOne T) ^ w * d * y) :
    ∃ c d : WithOne T, ev t A = t y * c * (t x : WithOne T) ^ w * d * t y := by
  have h1 := h.absorb hL t y C hA
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hL.pos.ne'
  subst hA
  have hx' : x ∈ C := (List.mem_cons.1 hx).resolve_left hxy
  obtain ⟨D, E, rfl⟩ := List.append_of_mem hx'
  have h2 : ev t (y :: (D ++ x :: E)) =
      t y * ev t D * t x * (ev t E * (t y : WithOne T) ^ m) * t y := by
    rw [h1]
    simp only [ev_cons, ev_append, mul_assoc, hm, pow_succ]
  rcases hs with hs | hs
  · -- the letter `x` occurs at least twice
    have hxE : x ∈ D ∨ x ∈ E := by
      by_contra hn
      obtain ⟨h3, h4⟩ := not_or.1 hn
      simp [List.count_append, List.count_eq_zero.2 h3, List.count_eq_zero.2 h4,
        Ne.symm hxy] at hs
    rcases hxE with hxD | hxE
    · obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hxD
      have h3 := hL.insert (t x) 1 (ev t D₂)
      simp only [mul_one] at h3
      refine ⟨ev t D₁ * t x, ev t D₂ * t x * (ev t E * (t y : WithOne T) ^ m), ?_⟩
      rw [h2]
      calc _ = t y * ev t D₁ * (t x * ev t D₂ * t x) * (ev t E * (t y : WithOne T) ^ m) * t y := by
            simp only [ev_append, ev_cons, mul_assoc]
        _ = _ := by
            rw [h3]
            simp only [mul_assoc]
    · obtain ⟨E₁, E₂, rfl⟩ := List.append_of_mem hxE
      have h3 := hL.insert (t x) 1 (ev t E₁)
      simp only [mul_one] at h3
      refine ⟨ev t D * t x, ev t E₁ * t x * (ev t E₂ * (t y : WithOne T) ^ m), ?_⟩
      rw [h2]
      calc _ = t y * ev t D * (t x * ev t E₁ * t x) * (ev t E₂ * (t y : WithOne T) ^ m) * t y := by
            simp only [ev_append, ev_cons, mul_assoc]
        _ = _ := by
            rw [h3]
            simp only [mul_assoc]
  · refine ⟨ev t D * t x, ev t E * (t y : WithOne T) ^ m, ?_⟩
    rw [h2, hs]
    simp only [mul_assoc]

private theorem Linked.two_le_count {β : Prop} {A : List ℕ} (h : Linked β A) {x : ℕ} {C : List ℕ}
    (hA : A = x :: C) : 2 ≤ A.count x := by
  obtain ⟨y, B, D, rfl⟩ := h.exists_head
  obtain rfl : y = x := by simpa using congrArg (·.head?) hA
  simp [List.count_append]
  omega

-- Let `S` satisfy `CutLaws β w` and `T` satisfy `LinkLaws β w`. Suppose that `hs`: if in `S` the
-- power `s ^ w` can be inserted after each `s` between two elements `y`, then also in `T`, and
-- `hloc`: identities of all local monoids of `S` hold in `T` for elements on which some power
-- `c ^ w` acts as a unit. Then two linked words with the same letters that agree in all local
-- monoids of `S` have the same value in `T` after `q`, if they start with the same letter or if,
-- after `q`, the power `x ^ w` can be inserted before each product `y c x ^ w d y`.
private theorem Linked.ev_eq {β : Prop} {w : ℕ} (hS : CutLaws β w S) (hT : LinkLaws β w T)
    (hs : (∀ (y s : S) (c d : WithOne S), (y : WithOne S) * c * s * d * y =
        y * c * s * (s : WithOne S) ^ w * d * y) →
      ∀ (y s : T) (c d : WithOne T), (y : WithOne T) * c * s * d * y =
        y * c * s * (s : WithOne T) ^ w * d * y)
    (hloc : ∀ u v, (∀ e : S, e * e = e → Sat (corner e) u v) → ∀ (c g : T),
      (c : WithOne T) ^ w = g → ∀ t : ℕ → T, (∀ i, g * t i = t i ∧ t i * g = t i) →
        ev t u = ev t v)
    {A A' : List ℕ} (hA : Linked β A) (hA' : Linked β A') (hAA : ∀ i, i ∈ A ↔ i ∈ A')
    (hE : ∀ e : S, e * e = e → Sat (corner e) A A') (t : ℕ → T) (q : WithOne T)
    (hq : A.head? = A'.head? ∨ ∀ (x y : T) (c d : WithOne T),
      q * y * c * (x : WithOne T) ^ w * d * y =
        q * (x : WithOne T) ^ w * y * c * (x : WithOne T) ^ w * d * y) :
    q * ev t A = q * ev t A' := by
  obtain ⟨x, B, D, hB⟩ := hA.exists_head
  have hx : A = x :: (B ++ x :: D) := hB
  obtain ⟨y, B', D', hB'⟩ := hA'.exists_head
  have hy : A' = y :: (B' ++ y :: D') := hB'
  have hA0 : A ≠ [] := by rw [hx]; simp
  have hA0' : A' ≠ [] := by rw [hy]; simp
  obtain ⟨g, hg⟩ := exists_pow_eq (t x) hT.pos
  have hgg : g * g = g := by
    have := hT.idem (t x)
    rw [hg] at this
    exact_mod_cast this
  -- the first word, read at `g`
  have h1 : ev t A = ev (fun i => g * t i * g) A := by
    rw [← hT.localize hg t hA0, ← hg, ← hA.absorb_left hT t hx, ← hA.absorb hT t x _ hx]
  have h2 : ev (fun i => g * t i * g) A = ev (fun i => g * t i * g) A' :=
    hloc A A' hE (t x) g hg _ fun i => ⟨by simp only [← mul_assoc, hgg], by
      simp only [mul_assoc, hgg]⟩
  rw [h1, h2, ← hT.localize hg t hA0']
  by_cases hxy : x = y
  · subst hxy
    rw [← hg, ← hA'.absorb_left hT t hy, ← hA'.absorb hT t x _ hy]
  · have hq' := hq.resolve_left (by rw [hx, hy]; simpa using hxy)
    have hxA' : x ∈ A' := (hAA x).1 (by rw [hx]; exact List.mem_cons_self)
    obtain ⟨c, d, hcd⟩ := hA'.exists_form hT t hy hxy hxA' (by
      by_cases hc : 2 ≤ A'.count x
      · exact Or.inl hc
      · right
        have hc1 : A'.count x = 1 := by
          have := List.count_pos_iff.2 hxA'
          omega
        have hc2 := hA.two_le_count hx
        refine hs (hS.single (A.count x - 2) fun e a he hea hae => ?_)
        let ι : corner e →ₙ* S := MulMemClass.subtype (corner e)
        let f : ℕ → corner e := fun j =>
          if j = x then ⟨a, (mem_corner_iff he).2 ⟨hea, hae⟩⟩
          else ⟨e, (mem_corner_iff he).2 ⟨he, he⟩⟩
        have h4 := congrArg (fun r => (e : WithOne S) * WithOne.mapMulHom ι r) (hE e he f)
        have h5 : ∀ r : List ℕ, WithOne.mapMulHom ι (ev f r) =
            ev (fun j => if j = x then a else e) r := by
          intro r
          rw [← ev_mulHom]
          refine ev_congr fun j _ => ?_
          by_cases hj : j = x <;> simp [f, ι, hj]
        rw [h5, h5, idem_mul_ev he hae, idem_mul_ev he hae, hc1, pow_one, ← WithOne.coe_mul,
          hea] at h4
        have h6 : A.count x - 2 + 2 = A.count x := by omega
        have h7 : (e : WithOne S) * (a : WithOne S) ^ A.count x = (a : WithOne S) ^ A.count x := by
          rw [← h6, pow_succ', ← mul_assoc, ← WithOne.coe_mul, hea]
        rw [h6, ← h7, h4])
    have h3 : ev t A' * (t x : WithOne T) ^ w = ev t A' := by
      rw [hcd]
      exact (hT.old (t y) (t x) c d).symm
    have h4 : q * ev t A' = q * (t x : WithOne T) ^ w * ev t A' := by
      rw [hcd]
      have := hq' (t x) (t y) c d
      simpa only [mul_assoc] using this
    rw [← hg, ← mul_assoc, ← mul_assoc, ← h4, mul_assoc, h3]

private theorem single_of_follows {w : ℕ} (hT : Follows 4 S T)
    (h : ∀ (y s : S) (c d : WithOne S), (y : WithOne S) * c * s * d * y =
      y * c * s * (s : WithOne S) ^ w * d * y) (y s : T) (c d : WithOne T) :
    (y : WithOne T) * c * s * d * y = y * c * s * (s : WithOne T) ^ w * d * y := by
  obtain ⟨Y, b, hY, hb⟩ := exists_slot c y 2
  obtain ⟨Z, e, hZ, he⟩ := exists_slot d y 3
  let t : ℕ → T := fun i => match i with | 0 => y | 1 => s | 2 => b | _ => e
  have hS : Sat S (0 :: Y ++ 1 :: Z ++ [0]) (0 :: Y ++ 1 :: List.replicate w 1 ++ Z ++ [0]) :=
    fun z => by simpa [mul_assoc] using h (z 0) (z 1) (ev z Y) (ev z Z)
  have := Follows.sat hT hS (by
    intro i hi
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | hi | rfl | hi | rfl
    · omega
    · rw [hY i hi]; omega
    · omega
    · rw [hZ i hi]; omega
    · omega) (by
    intro i hi
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, List.mem_replicate] at hi
    rcases hi with rfl | hi | rfl | hi | hi | rfl
    · omega
    · rw [hY i hi]; omega
    · omega
    · omega
    · rw [hZ i hi]; omega
    · omega) t
  simp only [List.cons_append, List.append_assoc, ev_cons, ev_append, ev_nil, ev_replicate,
    hb t rfl, he t rfl, mul_one] at this
  simp only [mul_assoc]
  exact this

private theorem front_of_follows {w : ℕ} (hT : Follows 5 S T) (P : List ℕ) (hP : ∀ i ∈ P, i = 4)
    (h : ∀ (z : ℕ → S) (x y : S) (c d : WithOne S), ev z P * y * c * (x : WithOne S) ^ w * d * y =
      ev z P * (x : WithOne S) ^ w * y * c * (x : WithOne S) ^ w * d * y) (p x y : T)
    (c d : WithOne T) :
    ev (fun _ => p) P * y * c * (x : WithOne T) ^ w * d * y =
      ev (fun _ => p) P * (x : WithOne T) ^ w * y * c * (x : WithOne T) ^ w * d * y := by
  obtain ⟨Y, b, hY, hb⟩ := exists_slot c y 2
  obtain ⟨Z, e, hZ, he⟩ := exists_slot d y 3
  let t : ℕ → T := fun i => match i with | 0 => y | 1 => x | 2 => b | 3 => e | _ => p
  have hS : Sat S (P ++ 0 :: Y ++ List.replicate w 1 ++ Z ++ [0])
      (P ++ List.replicate w 1 ++ 0 :: Y ++ List.replicate w 1 ++ Z ++ [0]) :=
    fun z => by simpa [mul_assoc] using h z (z 1) (z 0) (ev z Y) (ev z Z)
  have := Follows.sat hT hS (by
    intro i hi
    simp only [List.append_assoc, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, List.mem_replicate] at hi
    rcases hi with hi | rfl | hi | hi | hi | rfl
    · rw [hP i hi]; omega
    · omega
    · rw [hY i hi]; omega
    · omega
    · rw [hZ i hi]; omega
    · omega) (by
    intro i hi
    simp only [List.append_assoc, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, List.mem_replicate] at hi
    rcases hi with hi | hi | rfl | hi | hi | hi | rfl
    · rw [hP i hi]; omega
    · omega
    · omega
    · rw [hY i hi]; omega
    · omega
    · rw [hZ i hi]; omega
    · omega) t
  have hPt : ev t P = ev (fun _ => p) P := ev_congr fun i hi => by rw [hP i hi]; rfl
  simp only [List.append_assoc, List.cons_append, ev_cons, ev_append, ev_nil, ev_replicate,
    hb t rfl, he t rfl, mul_one, hPt] at this
  simp only [mul_assoc]
  exact this

-- A nonempty semigroup that satisfies `CutLaws` has a basis of identities in few letters if the
-- product of its local monoids has one.
theorem CutLaws.fewLetterBased [Nonempty S] {β : Prop} {w : ℕ} (h : CutLaws β w S)
    (hL : FewLetterBased (LocalProd S)) : FewLetterBased S := by
  have hpos := h.link.pos
  obtain ⟨N, hN⟩ := local_sat hpos h.link.idem hL
  have : Nonempty {e : S // e * e = e} := nonempty_idempotent hpos h.link.idem
  refine ⟨max N 5, fun T _ hT => ?_⟩
  have hT5 : Follows 5 S T := Follows.mono (le_max_right _ _) hT
  have hLT : LinkLaws β w T := h.link.of_follows (Follows.mono (by omega) hT5)
  have hloc : ∀ u v, (∀ e : S, e * e = e → Sat (corner e) u v) → ∀ (c g : T),
      (c : WithOne T) ^ w = g → ∀ t : ℕ → T, (∀ i, g * t i = t i ∧ t i * g = t i) →
        ev t u = ev t v :=
    fun u v huv => hN T (Follows.mono (le_max_left _ _) hT) u v (sat_pi fun e => huv e.1 e.2)
  have hsT := fun hs => single_of_follows (w := w) (Follows.mono (by omega) hT5) hs
  have hstep : ∀ {u v : List ℕ}, EpsL S u v → u ≠ [] → Step β u v := by
    intro u v huv hu
    rcases h.detect with hd | ⟨hβ, hd⟩
    · exact hd.step β huv hu
    · exact hd.step hβ huv hu
  have hmem : ∀ {u v : List ℕ}, EpsL S u v → ∀ i ∈ u, i ∈ v := by
    intro u v huv i hi
    rcases h.detect with hd | ⟨_, hd⟩
    · exact hd.mem huv hi
    · exact hd.mem huv hi
  -- inside a word
  have main : ∀ (n : ℕ) (u v : List ℕ), u.length ≤ n → EpsL S u v → ∀ (t : ℕ → T) (p : T),
      (p : WithOne T) * ev t u = p * ev t v := by
    intro n
    induction n with
    | zero =>
      intro u v hn huv t p
      have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
      have hv : v = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro i hi
        have := hmem huv.symm i hi
        rw [hu] at this
        exact absurd this (by simp)
      rw [hu, hv]
    | succ n ih =>
      intro u v hn huv t p
      by_cases hu : u = []
      · exact ih u v (by simp [hu]) huv t p
      · obtain ⟨A, B, A', B', rfl, rfl, hA, hAA, hBB, hAB, hform⟩ := hstep huv hu
        have hA' : A' ≠ [] := by
          obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA
          exact List.ne_nil_of_mem ((hAA x).1 (by rw [hx]; exact List.mem_cons_self))
        have h1 : (p : WithOne T) * ev t A = p * ev t A' := by
          rcases hform with ⟨x, rfl, rfl⟩ | ⟨hLA, hLA'⟩
          · rfl
          · refine hLA.ev_eq h hLT hsT hloc hLA' hAA
              (fun e he => huv.sat_corner hA hA' hAA hBB hAB he) t p ?_
            rcases h.front with hf | hf
            · right
              intro x y c d
              have := front_of_follows hT5 [4] (by simp)
                (fun z x y c d => by simpa using hf (z 4) x y c d) p x y c d
              simpa using this
            · left
              obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA
              obtain ⟨y, R', hy⟩ := List.exists_cons_of_ne_nil hA'
              rw [hx, hy] at huv
              rw [hx, hy, List.head?_cons, List.head?_cons, hf.head_eq huv]
        obtain ⟨q, hq⟩ : ∃ q : T, (p : WithOne T) * ev t A' = q := exists_coe_mul _ _
        have hlen : B.length ≤ n := by
          have := List.length_pos_iff.2 hA
          simp only [List.length_append] at hn
          omega
        rw [ev_append, ev_append, ← mul_assoc, ← mul_assoc, h1, hq,
          ih B B' hlen (huv.tail hAA hBB hAB) t q]
  -- whole words
  intro u v huv t
  by_cases hu : u = []
  · have hv : v = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro i hi
      have := hmem (Sat.epsL huv).symm i hi
      rw [hu] at this
      exact absurd this (by simp)
    rw [hu, hv]
  · have hE := Sat.epsL huv
    obtain ⟨A, B, A', B', rfl, rfl, hA, hAA, hBB, hAB, hform⟩ := hstep hE hu
    have hA' : A' ≠ [] := by
      obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA
      exact List.ne_nil_of_mem ((hAA x).1 (by rw [hx]; exact List.mem_cons_self))
    have h1 : ev t A = ev t A' := by
      rcases hform with ⟨x, rfl, rfl⟩ | ⟨hLA, hLA'⟩
      · rfl
      · have := hLA.ev_eq h hLT hsT hloc hLA' hAA
          (fun e he => hE.sat_corner hA hA' hAA hBB hAB he) t 1 (by
          rcases h.start with hf | hf
          · right
            intro x y c d
            have := front_of_follows hT5 [] (by simp)
              (fun z x y c d => by simpa using hf x y c d) x x y c d
            simpa using this
          · left
            obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil hA
            obtain ⟨y, R', hy⟩ := List.exists_cons_of_ne_nil hA'
            rw [hx, hy] at huv
            rw [hx, hy, List.head?_cons, List.head?_cons, hf.head_eq huv])
        simpa using this
    obtain ⟨q, hq⟩ := exists_ev_eq t hA'
    rw [ev_append, ev_append, h1, hq, main _ B B' le_rfl (hE.tail hAA hBB hAB) t q]

end MathlibExt.Algebra.SemigroupIdentities.Internal
