/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic

/-!
# Words with the same factors of length two

In a semigroup satisfying `x b x = x b x b x` and `x b x c x = x c x b x` for every element `x` and
all possibly empty contexts `b` and `c`, the value of a word depends only on its first letter, its
last letter and its set of factors of length two. If the semigroup also satisfies `DetectsFactors`,
then it has a basis of identities in few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The laws `x b x = x b x b x` and `x b x c x = x c x b x`: loops at a letter are idempotent and
-- commute.
structure LoopLaws (T : Type) [Semigroup T] : Prop where
  -- Loops at a letter are idempotent.
  loop : ∀ (x : T) (b : WithOne T), (x : WithOne T) * b * x = x * b * x * b * x
  -- Loops at a letter commute.
  comm : ∀ (x : T) (b c : WithOne T), (x : WithOne T) * b * x * c * x = x * c * x * b * x

/-! ### Factors of length two -/

-- The word `c d` is a factor of `j w` if and only if `c = j` and `d` is the first letter of `w`, or
-- `c d` is a factor of `w`.
theorem pair_infix_cons_iff {j c d : ℕ} {w : List ℕ} :
    [c, d] <:+: j :: w ↔ (j = c ∧ w.head? = some d) ∨ [c, d] <:+: w := by
  rw [List.infix_cons_iff, List.cons_prefix_cons, List.singleton_prefix_iff_head?_eq_some,
    eq_comm]

-- The word `x y` is a factor of `U V` if and only if it is a factor of `U` or of `V`, or `x` is the
-- last letter of `U` and `y` the first letter of `V`.
theorem pair_infix_append_iff {U V : List ℕ} {x y : ℕ} : [x, y] <:+: U ++ V ↔
    [x, y] <:+: U ∨ [x, y] <:+: V ∨ (U.getLast? = some x ∧ V.head? = some y) := by
  rw [List.infix_append_iff_ne_nil, ← List.singleton_suffix_iff_getLast?_eq_some,
    ← List.singleton_prefix_iff_head?_eq_some]
  refine or_congr_right (or_congr_right
    ⟨?_, fun ⟨h1, h2⟩ => ⟨[x], [y], by simp, by simp, rfl, h1, h2⟩⟩)
  rintro ⟨_ | ⟨a, l₁⟩, _ | ⟨b, l₂⟩, h1, h2, h3, h4, h5⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h2
  · cases l₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨h4, h5⟩
    | cons c l₁ => simp at h3

-- The word `x y` is a factor of `u c v` if and only if it is a factor of `u c` or of `c v`.
theorem pair_infix_append_cons_iff {u v : List ℕ} {c x y : ℕ} :
    [x, y] <:+: u ++ c :: v ↔ [x, y] <:+: u ++ [c] ∨ [x, y] <:+: c :: v := by
  have h : ¬ [x, y] <:+: [c] := fun h => absurd h.length_le (by simp)
  rw [pair_infix_append_iff, pair_infix_append_iff (V := [c]), List.head?_cons, List.head?_cons]
  tauto

private theorem pair_infix_reverse_iff {w : List ℕ} {x y : ℕ} :
    [x, y] <:+: w.reverse ↔ [y, x] <:+: w :=
  List.reverse_infix (l₁ := [y, x])

/-! ### Loops -/

-- Fix an assignment `t : ℕ → T`, and let `T` satisfy `LoopLaws`. If `b` is the last letter of `W`
-- and all factors of length two of `b π` are factors of `W`, then for some `ρ` the word `W π ρ`
-- ends with `b` and has the same value as `W`.
private theorem LoopLaws.absorb_path (h : LoopLaws T) (t : ℕ → T) {W : List ℕ} {b : ℕ}
    (hb : W.getLast? = some b) (π : List ℕ) : (∀ x y, [x, y] <:+: b :: π → [x, y] <:+: W) →
      ∃ ρ, ev t (W ++ π ++ ρ) = ev t W ∧ (W ++ π ++ ρ).getLast? = some b := by
  induction π using List.reverseRecOn with
  | nil => exact fun _ => ⟨[], by simp, by simpa using hb⟩
  | append_singleton π d ih =>
    intro hπ
    obtain ⟨ρ, h1, h2⟩ := ih fun x y hxy => hπ x y (List.infix_append_of_infix_left hxy)
    -- the last letter `c` before `d`
    obtain ⟨Z, c, hZ⟩ : ∃ Z c, b :: π = Z ++ [c] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil b π)).symm⟩
    obtain ⟨α, β, hW⟩ := hπ c d ⟨Z, [], by rw [← List.cons_append, hZ]; simp⟩
    have hUc : (W ++ π).getLast? = some c := by
      by_cases hπ0 : π = []
      · subst hπ0
        have : b = c := by simpa using (List.append_inj' (s₁ := []) (s₂ := Z) hZ rfl).2
        rw [List.append_nil, hb, this]
      · have : π.getLast? = (b :: π).getLast? := by
          rw [List.getLast?_cons, List.getLast?_eq_some_getLast hπ0]
          simp
        rw [List.getLast?_append, this, hZ]
        simp
    set Y := d :: β ++ π with hY
    have hU : W ++ π = α ++ c :: Y := by rw [← hW, hY]; simp
    have hYc : Y.getLast? = some c := by
      rw [hU, List.getLast?_append, List.getLast?_cons] at hUc
      rw [List.getLast?_eq_some_getLast (by simp [hY])] at hUc ⊢
      simpa using hUc
    obtain ⟨Y', hY'⟩ := List.getLast?_eq_some_iff.1 hYc
    refine ⟨β ++ π ++ ρ, ?_, ?_⟩
    · have e : W ++ (π ++ [d]) ++ (β ++ π ++ ρ) = (W ++ π) ++ Y ++ ρ := by rw [hY]; simp
      have h3 : ev t ((W ++ π) ++ Y) = ev t (W ++ π) := by
        have := congrArg (ev t α * ·) (h.loop (t c) (ev t Y'))
        rw [hU, hY']
        simpa [mul_assoc] using this.symm
      rw [e, ev_append, h3, ← ev_append, h1]
    · have e : W ++ (π ++ [d]) ++ (β ++ π ++ ρ) = (W ++ π) ++ Y ++ ρ := by rw [hY]; simp
      rw [e, List.getLast?_append, List.getLast?_append, hYc]
      rw [List.getLast?_append, hUc] at h2
      simpa using h2

-- Let `T` satisfy `LoopLaws`. If `b` is the last letter of `W` and of `b ℓ`, and all factors of
-- length two of `b ℓ` are factors of `W`, then `W ℓ` has the same value as `W`.
private theorem LoopLaws.absorb_loop (h : LoopLaws T) (t : ℕ → T) {W ℓ : List ℕ} {b : ℕ}
    (hb : W.getLast? = some b) (hℓ : ∀ x y, [x, y] <:+: b :: ℓ → [x, y] <:+: W)
    (hℓb : (b :: ℓ).getLast? = some b) : ev t (W ++ ℓ) = ev t W := by
  obtain ⟨ρ, h1, h2⟩ := h.absorb_path t hb ℓ hℓ
  by_cases hℓ0 : ℓ = []
  · rw [hℓ0, List.append_nil]
  · by_cases hρ0 : ρ = []
    · rw [hρ0, List.append_nil] at h1
      exact h1
    · obtain ⟨W₀, rfl⟩ := List.getLast?_eq_some_iff.1 hb
      obtain ⟨ℓ₀, rfl⟩ : ∃ ℓ₀, ℓ = ℓ₀ ++ [b] := List.getLast?_eq_some_iff.1 (by
        rw [List.getLast?_cons, List.getLast?_eq_some_getLast hℓ0] at hℓb
        rw [List.getLast?_eq_some_getLast hℓ0]
        simpa using hℓb)
      obtain ⟨ρ₀, rfl⟩ : ∃ ρ₀, ρ = ρ₀ ++ [b] := List.getLast?_eq_some_iff.1 (by
        rw [List.getLast?_append, List.getLast?_eq_some_getLast hρ0] at h2
        rw [List.getLast?_eq_some_getLast hρ0]
        simpa using h2)
      have h3 := h.comm (t b) (ev t ρ₀) (ev t ℓ₀)
      have h4 := h.loop (t b) (ev t ℓ₀)
      rw [ev_append, ← h1, ← ev_append]
      have h5 := congrArg (fun a => ev t W₀ * t b * ev t ℓ₀ * a) h3
      have h6 := congrArg (fun a => ev t W₀ * a * ev t ρ₀ * t b) h4
      simp only [ev_append, ev_cons, ev_nil, mul_one, mul_assoc] at h5 h6 ⊢
      rw [h5, ← h6]

private theorem LoopLaws.op (h : LoopLaws T) : LoopLaws Tᵐᵒᵖ := by
  have key : ∀ c : WithOne Tᵐᵒᵖ, ∃ d : WithOne T, opHom T c = MulOpposite.op d := fun c =>
    ⟨(opHom T c).unop, rfl⟩
  constructor
  · intro x b
    apply opHom_injective
    obtain ⟨b', hb⟩ := key b
    have h1 := h.loop x.unop b'
    simp only [map_mul, hb, opHom_coe, ← MulOpposite.op_mul, mul_assoc] at h1 ⊢
    exact congrArg MulOpposite.op h1
  · intro x b c
    apply opHom_injective
    obtain ⟨b', hb⟩ := key b
    obtain ⟨c', hc⟩ := key c
    have h1 := h.comm x.unop c' b'
    simp only [map_mul, hb, hc, opHom_coe, ← MulOpposite.op_mul, mul_assoc] at h1 ⊢
    rw [h1]

-- Let `T` satisfy `LoopLaws`. If `a` is the first letter of `W` and of `ℓ a`, and all factors of
-- length two of `ℓ a` are factors of `W`, then `ℓ W` has the same value as `W`.
private theorem LoopLaws.absorb_loop_left (h : LoopLaws T) (t : ℕ → T) {W ℓ : List ℕ} {a : ℕ}
    (ha : W.head? = some a) (hℓ : ∀ x y, [x, y] <:+: ℓ ++ [a] → [x, y] <:+: W)
    (hℓa : (ℓ ++ [a]).head? = some a) : ev t (ℓ ++ W) = ev t W := by
  have h1 := h.op.absorb_loop (fun i => MulOpposite.op (t i)) (W := W.reverse) (ℓ := ℓ.reverse)
    (b := a) (by rw [List.getLast?_reverse, ha]) (fun x y hxy => by
      have e : a :: ℓ.reverse = (ℓ ++ [a]).reverse := by simp
      rw [e, pair_infix_reverse_iff] at hxy
      rw [pair_infix_reverse_iff]
      exact hℓ y x hxy) (by
      have e : a :: ℓ.reverse = (ℓ ++ [a]).reverse := by simp
      rw [e, List.getLast?_reverse, hℓa])
  have h2 := congrArg (opHom T) h1
  rw [← List.reverse_append, opHom_ev, opHom_ev, List.reverse_reverse, List.reverse_reverse] at h2
  exact MulOpposite.op_injective h2

/-! ### Strongly connected words -/

-- The letter `y` can be reached from `x` by a chain of factors of `W`.
private abbrev Reach (W : List ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun x y => [x, y] <:+: W

-- If `a` can be reached from `x`, then some word `x π` ends with `a`, and all its factors of length
-- two are factors of `W`.
private theorem exists_path {W : List ℕ} {x a : ℕ} (h : Reach W x a) :
    ∃ π, (x :: π).getLast? = some a ∧ ∀ y z, [y, z] <:+: x :: π → [y, z] <:+: W := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[], rfl, fun y z h => ?_⟩
    exact absurd h.length_le (by simp)
  | @head x c hxc _ ih =>
    obtain ⟨π, h1, h2⟩ := ih
    refine ⟨c :: π, by rw [List.getLast?_cons_cons, h1], fun y z h => ?_⟩
    rcases pair_infix_cons_iff.1 h with ⟨rfl, h3⟩ | h3
    · obtain rfl : c = z := by simpa using h3
      exact hxc
    · exact h2 y z h3

-- In the word `P y A x B` the letter `x` can be reached from `y`.
private theorem reach_of_append (P A B : List ℕ) (y x : ℕ) :
    Reach (P ++ y :: (A ++ x :: B)) y x := by
  induction A generalizing P y with
  | nil => exact Relation.ReflTransGen.single ⟨P, B, by simp⟩
  | cons c A ih =>
    refine Relation.ReflTransGen.head (b := c) ⟨P, A ++ x :: B, by simp⟩ ?_
    have := ih (P ++ [y]) c
    simpa using this

-- Let `T` satisfy `LoopLaws`, and let `W` and `W'` have the same first letter `a`, the same last
-- letter `b` and the same factors of length two. If `a` can be reached from `b`, then `W` and `W'`
-- have the same value.
private theorem LoopLaws.ev_eq_of_reach (h : LoopLaws T) (t : ℕ → T) {W W' : List ℕ} {a b : ℕ}
    (ha : W.head? = some a) (ha' : W'.head? = some a) (hb : W.getLast? = some b)
    (hb' : W'.getLast? = some b) (hF : ∀ x y, [x, y] <:+: W ↔ [x, y] <:+: W')
    (hr : Reach W b a) : ev t W = ev t W' := by
  obtain ⟨R, hR, hRF⟩ := exists_path hr
  obtain ⟨W₁, rfl⟩ : ∃ W₁, W' = a :: W₁ := by
    cases W' with
    | nil => simp at ha'
    | cons c W₁ => exact ⟨W₁, by simpa using ha'⟩
  obtain ⟨W₀, rfl⟩ := List.getLast?_eq_some_iff.1 hb
  obtain ⟨R₀, hR₀⟩ := List.getLast?_eq_some_iff.1 hR
  have e : W₀ ++ [b] ++ (R ++ W₁) = (W₀ ++ R₀) ++ a :: W₁ := by
    have : W₀ ++ [b] ++ (R ++ W₁) = W₀ ++ (b :: R) ++ W₁ := by simp
    rw [this, hR₀]
    simp
  have h1 := h.absorb_loop t hb (ℓ := R ++ W₁) (fun x y hxy => by
    have e2 : b :: (R ++ W₁) = R₀ ++ a :: W₁ := by rw [← List.cons_append, hR₀]; simp
    rw [e2] at hxy
    rcases pair_infix_append_cons_iff.1 hxy with hxy | hxy
    · exact hRF x y (by rwa [hR₀])
    · exact (hF x y).2 hxy) (by
    have e2 : b :: (R ++ W₁) = R₀ ++ a :: W₁ := by rw [← List.cons_append, hR₀]; simp
    rw [e2, List.getLast?_append, hb']
    rfl)
  have h2 := h.absorb_loop_left t ha' (ℓ := W₀ ++ R₀) (fun x y hxy => by
    have e2 : W₀ ++ R₀ ++ [a] = W₀ ++ b :: R := by rw [hR₀]; simp
    rw [e2] at hxy
    rcases pair_infix_append_cons_iff.1 hxy with hxy | hxy
    · exact (hF x y).1 hxy
    · exact (hF x y).1 (hRF x y hxy)) (by
    have e2 : W₀ ++ R₀ ++ [a] = W₀ ++ [b] ++ R := by rw [List.append_assoc, ← hR₀]; simp
    rw [e2, List.head?_append, ha]
    rfl)
  rw [← h1, ← h2, e]

-- Every word `W` is a product `U V`, where `a` can be reached from all letters of `U` and from no
-- letter of `V`.
private theorem exists_split_reach (W : List ℕ) (a : ℕ) : ∃ U V, W = U ++ V ∧
    (∀ x ∈ U, Reach W x a) ∧
      ∀ x ∈ V, ¬ Reach W x a := by
  classical
  let C : ℕ → Prop := fun x => Reach W x a
  refine ⟨W.takeWhile (fun x => decide (C x)), W.dropWhile (fun x => decide (C x)),
    List.takeWhile_append_dropWhile.symm, fun x hx => ?_, ?_⟩
  · simpa using List.all_eq_true.1 List.all_takeWhile x hx
  · have h0 : W.takeWhile (fun x => decide (C x)) ++ W.dropWhile (fun x => decide (C x)) = W :=
      List.takeWhile_append_dropWhile
    have h1 := List.head?_dropWhile_not (fun x => decide (C x)) W
    cases hV : W.dropWhile (fun x => decide (C x)) with
    | nil => simp
    | cons y V =>
      rw [hV] at h0 h1
      have hy : ¬ C y := by simpa using h1
      intro x hx hxC
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy hxC
      · obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
        have h2 := reach_of_append (W.takeWhile fun x => decide (C x)) A B y x
        rw [h0] at h2
        exact hy (h2.trans hxC)

-- In a semigroup that satisfies `LoopLaws`, two words have the same value if they are both empty or
-- have the same first and the same last letter, they have the same factors of length two, and the
-- first word has length at most `n`, where `n` is arbitrary.
theorem LoopLaws.ev_eq (h : LoopLaws T) (t : ℕ → T) (n : ℕ) : ∀ W W' : List ℕ, W.length ≤ n →
    W.head? = W'.head? → W.getLast? = W'.getLast? → (∀ x y, [x, y] <:+: W ↔ [x, y] <:+: W') →
      ev t W = ev t W' := by
  induction n with
  | zero =>
    intro W W' hn hh _ _
    obtain rfl : W = [] := List.length_eq_zero_iff.1 (by omega)
    cases W' with
    | nil => rfl
    | cons c W' => simp at hh
  | succ n ih =>
    intro W W' hn hh hl hF
    cases ha : W.head? with
    | none =>
      rw [List.head?_eq_none_iff] at ha
      subst ha
      cases W' with
      | nil => rfl
      | cons c W' => simp at hh
    | some a =>
      cases hb : W.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at hb
        subst hb
        simp at ha
      | some b =>
        by_cases hr : Reach W b a
        · exact h.ev_eq_of_reach t ha (hh ▸ ha) hb (hl ▸ hb) hF hr
        · have hFF : Reach W' = Reach W := by simp only [Reach, hF]
          obtain ⟨U, V, hW, hU, hV⟩ := exists_split_reach W a
          obtain ⟨U', V', hW', hU', hV'⟩ := exists_split_reach W' a
          rw [hFF] at hU' hV'
          have haU : ∀ {W U V : List ℕ}, W.head? = some a → W = U ++ V →
              (∀ x ∈ V, ¬ Reach W x a) → U.head? = some a := by
            intro W U V ha hW hV
            subst hW
            cases U with
            | nil => exact absurd Relation.ReflTransGen.refl (hV a (List.mem_of_head? ha))
            | cons c U => simpa using ha
          have hbV : ∀ {W₁ U V : List ℕ}, W₁.getLast? = some b → W₁ = U ++ V →
              (∀ x ∈ U, Reach W x a) → V.getLast? = some b := by
            intro W₁ U V hb hW hU
            subst hW
            by_cases hV0 : V = []
            · subst hV0
              rw [List.append_nil] at hb
              exact absurd (hU b (List.mem_of_getLast? hb)) hr
            · rw [List.getLast?_append, List.getLast?_eq_some_getLast hV0] at hb
              rw [List.getLast?_eq_some_getLast hV0]
              simpa using hb
          have h1 := haU ha hW hV
          have h1' := haU (W := W') (hh ▸ ha) hW' (by rwa [hFF])
          have h2 := hbV hb hW hU
          have h2' := hbV (hl ▸ hb) hW' hU'
          -- factors of the parts
          have hfU : ∀ {W₁ U V : List ℕ}, W₁ = U ++ V →
              (∀ x ∈ U, Reach W x a) →
              (∀ x ∈ V, ¬ Reach W x a) → ∀ x y, [x, y] <:+: U ↔
                [x, y] <:+: W₁ ∧ Reach W x a ∧
                  Reach W y a := by
            intro W₁ U V hW hU hV x y
            subst hW
            refine ⟨fun h => ⟨List.infix_append_of_infix_left h, hU x (h.mem (.head _)),
              hU y (h.mem (.tail _ (.head _)))⟩, fun ⟨h, hx, hy⟩ => ?_⟩
            rcases pair_infix_append_iff.1 h with h | h | ⟨-, h⟩
            · exact h
            · exact absurd hx (hV x (h.mem (.head _)))
            · exact absurd hy (hV y (List.mem_of_head? h))
          have hfV : ∀ {W₁ U V : List ℕ}, W₁ = U ++ V →
              (∀ x ∈ U, Reach W x a) →
              (∀ x ∈ V, ¬ Reach W x a) → ∀ x y, [x, y] <:+: V ↔
                [x, y] <:+: W₁ ∧ ¬ Reach W x a ∧
                  ¬ Reach W y a := by
            intro W₁ U V hW hU hV x y
            subst hW
            refine ⟨fun h => ⟨List.infix_append_of_infix_right h, hV x (h.mem (.head _)),
              hV y (h.mem (.tail _ (.head _)))⟩, fun ⟨h, hx, hy⟩ => ?_⟩
            rcases pair_infix_append_iff.1 h with h | h | ⟨h, -⟩
            · exact absurd (hU x (h.mem (.head _))) hx
            · exact h
            · exact absurd (hU x (List.mem_of_getLast? h)) hx
          have hUU : ∀ x y, [x, y] <:+: U ↔ [x, y] <:+: U' := fun x y => by
            rw [hfU hW hU hV, hfU hW' hU' hV', hF]
          have hVV : ∀ x y, [x, y] <:+: V ↔ [x, y] <:+: V' := fun x y => by
            rw [hfV hW hU hV, hfV hW' hU' hV', hF]
          -- the factor where the parts meet
          obtain ⟨c, hc⟩ : ∃ c, U.getLast? = some c := by
            cases hc : U.getLast? with
            | none => rw [List.getLast?_eq_none_iff] at hc; subst hc; simp at h1
            | some c => exact ⟨c, rfl⟩
          obtain ⟨d, hd⟩ : ∃ d, V.head? = some d := by
            cases hd : V.head? with
            | none => rw [List.head?_eq_none_iff] at hd; subst hd; simp at h2
            | some d => exact ⟨d, rfl⟩
          have hcd : [c, d] <:+: U' ++ V' := by
            rw [← hW', ← hF, hW]
            exact pair_infix_append_iff.2 (Or.inr (Or.inr ⟨hc, hd⟩))
          have hcU := hU c (List.mem_of_getLast? hc)
          have hdV := hV d (List.mem_of_head? hd)
          obtain ⟨hc', hd'⟩ : U'.getLast? = some c ∧ V'.head? = some d := by
            rcases pair_infix_append_iff.1 hcd with h | h | h
            · exact absurd (hU' d (h.mem (.tail _ (.head _)))) hdV
            · exact absurd hcU (hV' c (h.mem (.head _)))
            · exact h
          have hrU : Reach U c a := by
            clear hc hcd hc'
            induction hcU using Relation.ReflTransGen.head_induction_on with
            | refl => exact Relation.ReflTransGen.refl
            | head h3 h4 ih2 =>
              exact Relation.ReflTransGen.head ((hfU hW hU hV _ _).2
                ⟨h3, Relation.ReflTransGen.head h3 h4, h4⟩) ih2
          have h3 := h.ev_eq_of_reach t h1 h1' hc hc' hUU hrU
          have h4 := ih V V' (by
            have : U ≠ [] := by rintro rfl; simp at h1
            have := List.length_pos_of_ne_nil this
            rw [hW, List.length_append] at hn
            omega) (hd.trans hd'.symm) (h2.trans h2'.symm) hVV
          rw [hW, hW', ev_append, ev_append, h3, h4]

/-! ### Detection of the factors of length two -/

-- There are a zero `z` and elements `V i l ≠ z` such that `V i l * V j m` is `z` if `l` and `j` are
-- both true and `V i m` otherwise, and `V false false` differs from `V true false` and from
-- `V false true`.
def DetectsFactors (S : Type) [Semigroup S] : Prop :=
  ∃ (z : S) (V : Bool → Bool → S), (∀ s, z * s = z ∧ s * z = z) ∧
    (∀ i l j m, V i l * V j m = if (l && j) = true then z else V i m) ∧ (∀ i l, V i l ≠ z) ∧
      V true false ≠ V false false ∧ V false true ≠ V false false

open Classical in
-- Let `z` be a zero, and let `V i l * V j m` be `z` if `l` and `j` are both true and `V i m`
-- otherwise. Read each letter `j` as `V (j = d) (j = c)`. Then a nonempty word `w` has the value
-- `z` if `c d` is a factor of `w`, and otherwise the value `V i l`, where `i` tells whether `w`
-- starts with `d` and `l` whether it ends with `c`.
private theorem ev_factors {z : S} {V : Bool → Bool → S} (hz : ∀ s, z * s = z ∧ s * z = z)
    (hV : ∀ i l j m, V i l * V j m = if (l && j) = true then z else V i m) (c d : ℕ) (w : List ℕ)
    (hw : w ≠ []) : ev (fun j => V (decide (j = d)) (decide (j = c))) w =
      ((if [c, d] <:+: w then z else
        V (decide (w.head? = some d)) (decide (w.getLast? = some c)) : S) : WithOne S) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons j w ih =>
    by_cases hw0 : w = []
    · subst hw0
      have h1 : ¬ [c, d] <:+: [j] := fun h => absurd h.length_le (by simp)
      simp [h1]
    · obtain ⟨k, w', rfl⟩ := List.exists_cons_of_ne_nil hw0
      rw [ev_cons, ih hw0, ← WithOne.coe_mul]
      congr 1
      by_cases h1 : [c, d] <:+: k :: w'
      · rw [ite_eq_left h1, ite_eq_left (pair_infix_cons_iff.2 (Or.inr h1)), (hz _).2]
      · rw [ite_eq_right h1, hV]
        by_cases h2 : j = c ∧ k = d
        · obtain ⟨rfl, rfl⟩ := h2
          have h3 : [j, k] <:+: j :: k :: w' := ⟨[], w', rfl⟩
          rw [ite_eq_left h3]
          simp
        · have h3 : ¬ [c, d] <:+: j :: k :: w' := by
            rw [pair_infix_cons_iff]
            rintro (⟨h4, h5⟩ | h4)
            · exact h2 ⟨h4, by simpa using h5⟩
            · exact h1 h4
          have h4 : ¬ (decide (j = c) && decide ((k :: w').head? = some d)) = true := by
            simpa using h2
          rw [ite_eq_right h3, ite_eq_right h4, List.getLast?_cons_cons]
          simp

private theorem DetectsFactors.eq (h : DetectsFactors S) {u v : List ℕ} (hS : Sat S u v) :
    u.head? = v.head? ∧ u.getLast? = v.getLast? ∧ ∀ x y, [x, y] <:+: u ↔ [x, y] <:+: v := by
  classical
  obtain ⟨z, V, hz, hV, hne, hd, hc⟩ := h
  have : Nonempty S := ⟨z⟩
  by_cases hu : u = []
  · rw [(Sat.nil_iff hS).1 hu, hu]
    exact ⟨rfl, rfl, fun _ _ => Iff.rfl⟩
  · by_cases hv : v = []
    · exact absurd ((Sat.nil_iff hS).2 hv) hu
    · have key : ∀ c d,
          (if [c, d] <:+: u then z else
            V (decide (u.head? = some d)) (decide (u.getLast? = some c))) =
          if [c, d] <:+: v then z else
            V (decide (v.head? = some d)) (decide (v.getLast? = some c)) := fun c d => by
        have h1 := hS fun j => V (decide (j = d)) (decide (j = c))
        rwa [ev_factors hz hV c d u hu, ev_factors hz hV c d v hv, WithOne.coe_inj] at h1
      obtain ⟨n, hn⟩ : ∃ n, n ∉ u ++ v := by
        obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (u ++ v).toFinset
        exact ⟨n, by simpa using hn⟩
      have hnu : n ∉ u := fun h => hn (List.mem_append_left _ h)
      have hnv : n ∉ v := fun h => hn (List.mem_append_right _ h)
      refine ⟨?_, ?_, fun c d => ?_⟩
      · have h1 : ∀ d, u.head? = some d ↔ v.head? = some d := by
          intro d
          have h2 := key n d
          rw [ite_eq_right fun h => hnu (h.mem (.head _)),
            ite_eq_right fun h => hnv (h.mem (.head _))] at h2
          have h3 : u.getLast? ≠ some n := fun h => hnu (List.mem_of_getLast? h)
          have h4 : v.getLast? ≠ some n := fun h => hnv (List.mem_of_getLast? h)
          simp only [h3, h4, decide_false] at h2
          by_cases h5 : u.head? = some d <;> by_cases h6 : v.head? = some d
          · simp [h5, h6]
          · simp only [h5, h6, decide_true, decide_false] at h2
            exact absurd h2 hd
          · simp only [h5, h6, decide_true, decide_false] at h2
            exact absurd h2.symm hd
          · simp [h5, h6]
        obtain ⟨d, u', rfl⟩ := List.exists_cons_of_ne_nil hu
        exact ((h1 d).1 rfl).symm
      · have h1 : ∀ c, u.getLast? = some c ↔ v.getLast? = some c := by
          intro c
          have h2 := key c n
          rw [ite_eq_right fun h => hnu (h.mem (.tail _ (.head _))),
            ite_eq_right fun h => hnv (h.mem (.tail _ (.head _)))] at h2
          have h3 : u.head? ≠ some n := fun h => hnu (List.mem_of_head? h)
          have h4 : v.head? ≠ some n := fun h => hnv (List.mem_of_head? h)
          simp only [h3, h4, decide_false] at h2
          by_cases h5 : u.getLast? = some c <;> by_cases h6 : v.getLast? = some c
          · simp [h5, h6]
          · simp only [h5, h6, decide_true, decide_false] at h2
            exact absurd h2 hc
          · simp only [h5, h6, decide_true, decide_false] at h2
            exact absurd h2.symm hc
          · simp [h5, h6]
        have h2 := List.getLast?_eq_some_getLast hu
        rw [h2]
        exact ((h1 _).1 h2).symm
      · have h1 := key c d
        by_cases h2 : [c, d] <:+: u <;> by_cases h3 : [c, d] <:+: v
        · simp [h2, h3]
        · rw [ite_eq_left h2, ite_eq_right h3] at h1
          exact absurd h1.symm (hne _ _)
        · rw [ite_eq_right h2, ite_eq_left h3] at h1
          exact absurd h1 (hne _ _)
        · simp [h2, h3]

-- The laws `LoopLaws` pass from `S` to `T` if `T` satisfies the identities of `S` in three letters.
theorem LoopLaws.of_follows (h : LoopLaws S) (hT : Follows 3 S T) : LoopLaws T := by
  constructor
  · intro x b
    obtain ⟨t, A, -, rfl, rfl, -, ht⟩ := Follows.sat_slots hT (fun A _ => 0 :: A ++ [0])
      (fun A _ => 0 :: A ++ 0 :: A ++ [0]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | hi | rfl
        exacts [by omega, hA i hi, by omega]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi | rfl | hi | rfl
        exacts [by omega, hA i hi, by omega, hA i hi, by omega])
      (fun A B z => by simpa [mul_assoc] using h.loop (z 0) (ev z A)) x b 1
    simpa [mul_assoc] using ht
  · intro x b c
    obtain ⟨t, A, B, rfl, rfl, rfl, ht⟩ := Follows.sat_slots hT (fun A B => 0 :: A ++ 0 :: B ++ [0])
      (fun A B => 0 :: B ++ 0 :: A ++ [0]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi | rfl | hi | rfl
        exacts [by omega, hA i hi, by omega, hB i hi, by omega]) (by
        intro A B hA hB i hi
        simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hi
        rcases hi with rfl | hi | rfl | hi | rfl
        exacts [by omega, hB i hi, by omega, hA i hi, by omega])
      (fun A B z => by simpa [mul_assoc] using h.comm (z 0) (ev z A) (ev z B)) x b c
    simpa [mul_assoc] using ht

-- A semigroup that satisfies `LoopLaws` and `DetectsFactors` has a basis of identities in few
-- letters.
theorem LoopLaws.fewLetterBased (h : LoopLaws S) (hS : DetectsFactors S) : FewLetterBased S :=
  ⟨3, fun T _ hT u v huv t => by
    obtain ⟨h1, h2, h3⟩ := hS.eq huv
    exact (h.of_follows hT).ev_eq t _ u v le_rfl h1 h2 h3⟩

end MathlibExt.Algebra.SemigroupIdentities.Internal
