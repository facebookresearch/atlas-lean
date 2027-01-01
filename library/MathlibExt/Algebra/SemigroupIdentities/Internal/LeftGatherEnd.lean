/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.LeftGather

/-!
# Semigroups whose repeated letters gather to the left, up to the last letter

The local conditions of `MathlibExt.Algebra.SemigroupIdentities.Internal.LeftGather` with nonempty
right contexts, completed by conditions on the last letter of a word. A semigroup that satisfies
`EndGather w` for some `w` has a basis of identities in few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The conditions `0 < w` and `LocalGather False`, rules by which certain words that end with `x`
-- absorb `x ^ w` on their right, and a condition on the last letter of a word.
structure EndGather (w : ℕ) (S : Type) [Semigroup S] : Prop where
  -- The exponent `w` is positive.
  pos : 0 < w
  -- The conditions `LocalGather False` hold.
  loc : LocalGather False S
  -- For `b` in `S` the word `x b x` absorbs `x ^ w` on its right.
  absorb₁ : ∀ x b : S, (x : WithOne S) * b * x = x * b * x * (x : WithOne S) ^ w
  -- The word `a x x` absorbs `x ^ w` on its right.
  absorb₂ : ∀ a x : S, (a : WithOne S) * x * x = a * x * x * (x : WithOne S) ^ w
  -- If, for some `k`, `e x = e x ^ (k + 1) x` for all `x` and all idempotents `e`, or
  -- `e x = e x ^ (k + 1) e` for all of these, then the word `a b x` absorbs `x ^ w` on its right.
  absorb₃ : ∀ k : ℕ, ((∀ e x : S, e * e = e →
        (e : WithOne S) * x = e * (x : WithOne S) ^ (k + 1) * x) ∨
      (∀ e x : S, e * e = e → (e : WithOne S) * x = e * (x : WithOne S) ^ (k + 1) * e)) →
    ∀ a b x : S, (a : WithOne S) * b * x = a * b * x * (x : WithOne S) ^ w
  -- Some function `f` on `S` takes different values at two elements `x`, `y` and satisfies
  -- `f (x a) = f a = f (y a)` for all `a`, or the law `x a y b x ^ w y ^ w = x a y b y ^ w x ^ w`
  -- holds.
  last : (∃ (x y : S) (f : S → Bool), f x ≠ f y ∧ ∀ a, f (x * a) = f a ∧ f (y * a) = f a) ∨
    ∀ (x y : S) (a b : WithOne S),
      (x : WithOne S) * a * y * b * (x : WithOne S) ^ w * (y : WithOne S) ^ w =
        x * a * y * b * (y : WithOne S) ^ w * (x : WithOne S) ^ w

private theorem absorb₁_of_follows {w : ℕ} (hT : Follows 3 S T)
    (h : ∀ x b : S, (x : WithOne S) * b * x = x * b * x * (x : WithOne S) ^ w) (x b : T) :
    (x : WithOne T) * b * x = x * b * x * (x : WithOne T) ^ w := by
  have hS : Sat S [0, 1, 0] ([0, 1, 0] ++ List.replicate w 0) := fun z => by
    simpa [mul_assoc] using h (z 0) (z 1)
  have := Follows.sat hT hS (by simp) (by simp [List.mem_replicate])
    (fun i => if i = 0 then x else b)
  simpa [mul_assoc] using this

private theorem absorb₂_of_follows {w : ℕ} (hT : Follows 3 S T)
    (h : ∀ a x : S, (a : WithOne S) * x * x = a * x * x * (x : WithOne S) ^ w) (a x : T) :
    (a : WithOne T) * x * x = a * x * x * (x : WithOne T) ^ w := by
  have hS : Sat S [1, 0, 0] ([1, 0, 0] ++ List.replicate w 0) := fun z => by
    simpa [mul_assoc] using h (z 1) (z 0)
  have := Follows.sat hT hS (by simp) (by simp [List.mem_replicate])
    (fun i => if i = 0 then x else a)
  simpa [mul_assoc] using this

private theorem absorb₃_of_follows {w : ℕ} (hT : Follows 3 S T)
    (h : ∀ a b x : S, (a : WithOne S) * b * x = a * b * x * (x : WithOne S) ^ w) (a b x : T) :
    (a : WithOne T) * b * x = a * b * x * (x : WithOne T) ^ w := by
  have hS : Sat S [1, 2, 0] ([1, 2, 0] ++ List.replicate w 0) := fun z => by
    simpa [mul_assoc] using h (z 1) (z 2) (z 0)
  have := Follows.sat hT hS (by simp) (by simp [List.mem_replicate])
    (fun i => match i with | 0 => x | 1 => a | _ => b)
  simpa [mul_assoc] using this

-- If the words `x b x` and `a x x` absorb `x ^ w` on their right for all `a`, `b`, `x` in `T`, then
-- so does each word `u x` where `x` is a letter of `u` and `u` is not the word `x`.
private theorem absorb_of_mem {w : ℕ}
    (h₁ : ∀ x b : T, (x : WithOne T) * b * x = x * b * x * (x : WithOne T) ^ w)
    (h₂ : ∀ a x : T, (a : WithOne T) * x * x = a * x * x * (x : WithOne T) ^ w)
    (t : ℕ → T) {u : List ℕ} {i : ℕ} (hi : i ∈ u) (hu : u ≠ [i]) :
    ev t (u ++ [i]) = ev t (u ++ [i]) * (t i : WithOne T) ^ w := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
  by_cases hB : B = []
  · subst hB
    have hA : A ≠ [] := fun hA => hu (by simp [hA])
    obtain ⟨a, ha⟩ := exists_ev_eq t hA
    have := h₂ a (t i)
    simpa [ha, mul_assoc] using this
  · obtain ⟨b, hb⟩ := exists_ev_eq t hB
    have := congrArg (ev t A * ·) (h₁ (t i) b)
    simpa [hb, mul_assoc] using this

private theorem absorb_of_length {w : ℕ}
    (h : ∀ a b x : T, (a : WithOne T) * b * x = a * b * x * (x : WithOne T) ^ w)
    (t : ℕ → T) {u : List ℕ} (hu : 2 ≤ u.length) (i : ℕ) :
    ev t (u ++ [i]) = ev t (u ++ [i]) * (t i : WithOne T) ^ w := by
  match u, hu with
  | a :: b :: u, _ =>
    obtain ⟨c, hc⟩ := exists_ev_eq t (List.cons_ne_nil b u)
    have := h (t a) c (t i)
    rw [← hc] at this
    simpa [mul_assoc] using this

private theorem swap_end {w : ℕ}
    (h : ∀ (x y : T) (a b : WithOne T),
      (x : WithOne T) * a * y * b * (x : WithOne T) ^ w * (y : WithOne T) ^ w =
        x * a * y * b * (y : WithOne T) ^ w * (x : WithOne T) ^ w)
    (t : ℕ → T) {u : List ℕ} {i j : ℕ} (hij : i ≠ j) (hi : i ∈ u) (hj : j ∈ u) :
    ev t u * (t i : WithOne T) ^ w * (t j : WithOne T) ^ w =
      ev t u * (t j : WithOne T) ^ w * (t i : WithOne T) ^ w := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem hj
    have := congrArg (ev t C * ·) (h (t j) (t i) (ev t D) (ev t B))
    simpa [mul_assoc] using this.symm
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem ((List.mem_cons.1 hj).resolve_left (Ne.symm hij))
    have := congrArg (ev t A * ·) (h (t i) (t j) (ev t C) (ev t D))
    simpa [mul_assoc] using this

private theorem swap_end_of_follows {w : ℕ} (hT : Follows 4 S T)
    (h : ∀ (x y : S) (a b : WithOne S),
      (x : WithOne S) * a * y * b * (x : WithOne S) ^ w * (y : WithOne S) ^ w =
        x * a * y * b * (y : WithOne S) ^ w * (x : WithOne S) ^ w)
    (x y : T) (a b : WithOne T) :
    (x : WithOne T) * a * y * b * (x : WithOne T) ^ w * (y : WithOne T) ^ w =
      x * a * y * b * (y : WithOne T) ^ w * (x : WithOne T) ^ w := by
  -- the letters `2` and `3` may be missing
  have key : ∀ A B : List ℕ, (∀ i ∈ A, i < 4) → (∀ i ∈ B, i < 4) → ∀ t : ℕ → T,
      (t 0 : WithOne T) * ev t A * t 1 * ev t B * (t 0 : WithOne T) ^ w * (t 1 : WithOne T) ^ w =
        t 0 * ev t A * t 1 * ev t B * (t 1 : WithOne T) ^ w * (t 0 : WithOne T) ^ w := by
    intro A B hA hB t
    have hS : Sat S (0 :: A ++ 1 :: B ++ List.replicate w 0 ++ List.replicate w 1)
        (0 :: A ++ 1 :: B ++ List.replicate w 1 ++ List.replicate w 0) := fun z => by
      have := h (z 0) (z 1) (ev z A) (ev z B)
      simpa [mul_assoc] using this
    have hl : ∀ i ∈ 0 :: A ++ 1 :: B, i < 4 := by
      intro i hi
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hi
      rcases hi with rfl | hi | rfl | hi
      · omega
      · exact hA i hi
      · omega
      · exact hB i hi
    have := Follows.sat hT hS (by
      intro i hi
      simp only [List.mem_append (s := 0 :: A ++ 1 :: B ++ List.replicate w 0),
        List.mem_append (s := 0 :: A ++ 1 :: B), List.mem_replicate] at hi
      rcases hi with (hi | hi) | hi
      · exact hl i hi
      · omega
      · omega) (by
      intro i hi
      simp only [List.mem_append (s := 0 :: A ++ 1 :: B ++ List.replicate w 1),
        List.mem_append (s := 0 :: A ++ 1 :: B), List.mem_replicate] at hi
      rcases hi with (hi | hi) | hi
      · exact hl i hi
      · omega
      · omega) t
    simpa [mul_assoc] using this
  induction a using WithOne.cases_on with
  | one =>
    induction b using WithOne.cases_on with
    | one => simpa using key [] [] (by simp) (by simp) fun i => if i = 0 then x else y
    | coe b =>
      simpa using key [] [2] (by simp) (by simp)
        fun i => match i with | 0 => x | 1 => y | _ => b
  | coe a =>
    induction b using WithOne.cases_on with
    | one =>
      simpa using key [2] [] (by simp) (by simp)
        fun i => match i with | 0 => x | 1 => y | _ => a
    | coe b =>
      simpa using key [2] [3] (by simp) (by simp)
        fun i => match i with | 0 => x | 1 => y | 2 => a | _ => b

-- Let `GatherLaw False` hold and `e` be idempotent. If all letters of `u` except `i` are read as
-- `e`, and `i` as `x`, then between `e` and an element of `S` the value of `u` is the power of `x`
-- with the exponent `u.count i`.
private theorem eps_one_letter (hG : GatherLaw False S) {e : S} (he : e * e = e) (x : S) (i : ℕ)
    (u : List ℕ) (b : S) :
    (e : WithOne S) * ev (fun j => if j = i then x else e) u * b =
      e * (x : WithOne S) ^ u.count i * b := by
  have h := hG.eps_filter he (fun _ => x) (fun j => decide (j = i)) u b
    (Or.inl WithOne.coe_ne_one)
  have h2 : ∀ j ∈ u.filter (fun j => decide (j = i)), j = i := by
    intro j hj
    simpa using (List.mem_filter.1 hj).2
  rw [ev_eq_pow _ h2, List.count_filter (by simp)] at h
  simpa using h

-- Let `S` satisfy `EndGather w` and `T` the identities of `S` in four letters. If `S` satisfies an
-- identity `u i = v j` where `u` has at least two letters, and `i ≠ j` or `i` is a letter of `u` or
-- of `v`, then the value of `u i` in `T` absorbs the power with exponent `w` of the value of `i` on
-- its right.
private theorem EndGather.absorb_last {w : ℕ} (h : EndGather w S) (hT : Follows 4 S T)
    {u v : List ℕ} {i j : ℕ} (hu : 2 ≤ u.length) (huv : Sat S (u ++ [i]) (v ++ [j]))
    (hij : i = j → i ∈ u ∨ i ∈ v) (t : ℕ → T) :
    ev t (u ++ [i]) = ev t (u ++ [i]) * (t i : WithOne T) ^ w := by
  have hT3 : Follows 3 S T := Follows.mono (by omega) hT
  by_cases hi : i ∈ u
  · exact absorb_of_mem (absorb₁_of_follows hT3 h.absorb₁) (absorb₂_of_follows hT3 h.absorb₂) t hi
      fun hu' => by simp [hu'] at hu
  · have hc : u.count i = 0 := List.count_eq_zero.2 hi
    have hiv : i ∈ v := by
      by_cases hij' : i = j
      · exact (hij hij').resolve_left hi
      · have h1 := h.loc.mem_of_mem (F := False) (CSat.of_sat huv).epsSat (i := i) (by simp)
        simpa [hij'] using h1
    have hG := h.loc.gather
    refine absorb_of_length (absorb₃_of_follows hT3 (h.absorb₃ (v.count i - 1) ?_)) t hu i
    rw [Nat.sub_one_add_one_eq_of_pos (List.count_pos_iff.2 hiv)]
    by_cases hij' : i = j
    · subst hij'
      refine Or.inl fun e x he => ?_
      have h1 := congrArg ((e : WithOne S) * ·) (huv fun j => if j = i then x else e)
      simp only [ev_append, ev_cons, ev_nil, mul_one, ite_true, ← mul_assoc] at h1
      rwa [eps_one_letter hG he, eps_one_letter hG he, hc, pow_zero, mul_one] at h1
    · refine Or.inr fun e x he => ?_
      have h1 := congrArg ((e : WithOne S) * ·) (huv fun j => if j = i then x else e)
      simp only [ev_append, ev_cons, ev_nil, mul_one, ite_true, Ne.symm hij', ite_false,
        ← mul_assoc] at h1
      rwa [eps_one_letter hG he, eps_one_letter hG he, hc, pow_zero, mul_one] at h1

-- Let `f (x * a) = f (y * a) = f a` for all `a`. If all letters are read as `x` or `y`, then the
-- value `s` of a word with the last letter `i` lies in `S`, and `f s` is the value of `f` at the
-- value of `i`.
private theorem last_letter_value {x y : S} {f : S → Bool}
    (hf : ∀ a, f (x * a) = f a ∧ f (y * a) = f a) (z : ℕ → S) (hz : ∀ i, z i = x ∨ z i = y)
    (u : List ℕ) (i : ℕ) : ∃ s : S, ev z (u ++ [i]) = s ∧ f s = f (z i) := by
  induction u with
  | nil => exact ⟨z i, by simp, rfl⟩
  | cons j u ih =>
    obtain ⟨s, hs, hs'⟩ := ih
    refine ⟨z j * s, by rw [List.cons_append, ev_cons, hs]; rfl, ?_⟩
    rcases hz j with hj | hj
    · rw [hj, (hf s).1, hs']
    · rw [hj, (hf s).2, hs']

-- A semigroup that satisfies `EndGather w` has a basis of identities in few letters.
theorem EndGather.fewLetterBased {w : ℕ} (h : EndGather w S) : FewLetterBased S := by
  refine ⟨4, fun T _ hT u v huv => ?_⟩
  have hC : CSat False T u v := h.loc.csat hT (CSat.of_sat huv)
  have hmem := fun i => h.loc.mem_of_mem (F := False) (CSat.of_sat huv).epsSat (i := i)
  have hmem' := fun i => h.loc.mem_of_mem (F := False) (CSat.of_sat huv).symm.epsSat (i := i)
  -- words with at most two letters
  by_cases hu : u.length ≤ 2
  · exact Follows.sat_of_letters hT u (by omega) (fun _ hi => hi) (fun i hi => hmem' i hi) huv
  by_cases hv : v.length ≤ 2
  · exact Follows.sat_of_letters hT v (by omega) (fun i hi => hmem i hi) (fun _ hi => hi) huv
  obtain ⟨u, i, rfl⟩ : ∃ u' i, u = u' ++ [i] :=
    ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; simp at hu)).symm⟩
  obtain ⟨v, j, rfl⟩ : ∃ v' j, v = v' ++ [j] :=
    ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; simp at hv)).symm⟩
  have hu2 : 2 ≤ u.length := by simp at hu; omega
  have hv2 : 2 ≤ v.length := by simp at hv; omega
  intro t
  have hok : ∀ k : ℕ, Ok False ((t k : WithOne T) ^ w) := fun k => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    rw [pow_succ']
    obtain ⟨c, hc⟩ := exists_coe_mul (t k) ((t k : WithOne T) ^ m)
    rw [hc]
    exact Or.inl WithOne.coe_ne_one
  by_cases hij : i = j
  · subst hij
    by_cases h' : i ∈ u ∨ i ∈ v
    · rw [h.absorb_last hT hu2 huv (fun _ => h') t,
        h.absorb_last hT hv2 (Sat.symm huv) (fun _ => h'.symm) t, hC t _ (hok i)]
    · obtain ⟨hiu, hiv⟩ := not_or.1 h'
      have h1 : CSat False S u v := by
        intro z b hb
        obtain ⟨c, rfl⟩ := WithOne.ne_one_iff_exists.1 (hb.resolve_right id)
        have h2 := huv fun k => if k = i then c else z k
        have h3 : ∀ {w' : List ℕ}, i ∉ w' → ev (fun k => if k = i then c else z k) w' = ev z w' :=
          fun {w'} hw' => ev_congr fun k hk => by
            have : k ≠ i := fun hki => hw' (hki ▸ hk)
            simp [this]
        simpa [h3 hiu, h3 hiv] using h2
      simpa using h.loc.csat hT h1 t (t i) (Or.inl WithOne.coe_ne_one)
  · rcases h.last with ⟨x, y, f, hxy, hf⟩ | hsw
    · exfalso
      have hz : ∀ k : ℕ, (if k = i then x else y) = x ∨ (if k = i then x else y) = y := by
        intro k
        by_cases hk : k = i <;> simp [hk]
      obtain ⟨a, ha, ha'⟩ := last_letter_value hf _ hz u i
      obtain ⟨b, hb, hb'⟩ := last_letter_value hf _ hz v j
      have hab : a = b := WithOne.coe_injective (by rw [← ha, ← hb, huv])
      rw [hab, hb'] at ha'
      simp only [Ne.symm hij, ite_false, ite_true] at ha'
      exact hxy ha'.symm
    · have hsT := swap_end_of_follows hT hsw
      have h1 := h.absorb_last hT hu2 huv (fun h' => absurd h' hij) t
      have h2 := h.absorb_last hT hv2 (Sat.symm huv) (fun h' => absurd h'.symm hij) t
      have h3 := swap_end hsT t hij (i := i) (j := j) (u := u ++ [i]) (by simp)
        (hmem' j (by simp))
      calc ev t (u ++ [i]) = ev t (u ++ [i]) * (t i : WithOne T) ^ w := h1
        _ = ev t (v ++ [j]) * (t j : WithOne T) ^ w * (t i : WithOne T) ^ w := by
          rw [hC t _ (hok i), ← h2]
        _ = ev t (u ++ [i]) * (t i : WithOne T) ^ w * (t j : WithOne T) ^ w := by
          rw [← hC t _ (hok j), h3]
        _ = ev t (v ++ [j]) := by rw [← h1, hC t _ (hok j), ← h2]

end MathlibExt.Algebra.SemigroupIdentities.Internal
