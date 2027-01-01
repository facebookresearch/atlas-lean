/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.TwoFactors

/-!
# Words cut into runs of linear letters

A letter is linear in a word if it occurs once. Under the two multiplication laws in
`SameRuns.ev_eq` for the values of letters outside `L`, two words have the same value if each letter
in `L` occurs at most once in each word, they have the same first letter, the same letters in `L`
and the same immediate successors of each letter in `L`.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- If `x` occurs only once in `C x R`, then `x z` is a factor of `C x R` if and only if `R` starts
-- with `z`.
theorem pair_infix_iff_head {C R : List ℕ} {x z : ℕ} (h : (C ++ x :: R).count x ≤ 1) :
    [x, z] <:+: C ++ x :: R ↔ R.head? = some z := by
  have hC : x ∉ C := fun hx => by
    have := List.count_pos_iff.2 hx
    simp [List.count_append] at h
    omega
  have hR : x ∉ R := fun hx => by
    have := List.count_pos_iff.2 hx
    simp [List.count_append] at h
    omega
  have h1 : ¬ [x, z] <:+: C := fun h => hC (h.mem (.head _))
  have h2 : ¬ [x, z] <:+: R := fun h => hR (h.mem (.head _))
  have h3 : ¬ C.getLast? = some x := fun h => hC (List.mem_of_getLast? h)
  rw [pair_infix_append_iff, pair_infix_cons_iff]
  tauto

-- `u` and `v` are both empty or start with the same letter, they have the same letters in `L`, and
-- each letter in `L` is followed by the same letters in `u` and in `v`.
structure SameRuns (L : ℕ → Prop) (u v : List ℕ) : Prop where
  -- Both words are empty, or both start with the same letter.
  head : u.head? = v.head?
  -- Both words have the same letters in `L`.
  mem : ∀ x, L x → (x ∈ u ↔ x ∈ v)
  -- Each letter in `L` is followed by the same letters in both words.
  fac : ∀ x y, L x → ([x, y] <:+: u ↔ [x, y] <:+: v)

variable {L : ℕ → Prop} {t : ℕ → T}

-- Let each letter in `L` occur at most once in `u` and in `v` and be followed by the same letters
-- in both. If `u = C x R` and `v = D x B`, where `x` and all letters of `B` are in `L`, then
-- `R = B`.
private theorem SameRuns.end_eq {B : List ℕ} : ∀ {u v C D R : List ℕ} {x : ℕ},
    (∀ x, L x → u.count x ≤ 1) → (∀ x, L x → v.count x ≤ 1) →
    (∀ x y, L x → ([x, y] <:+: u ↔ [x, y] <:+: v)) → u = C ++ x :: R → v = D ++ x :: B →
      (∀ i ∈ x :: B, L i) → R = B := by
  induction B with
  | nil =>
    intro u v C D R x hu hv hF hu' hv' hB
    have hx := hB x List.mem_cons_self
    cases R with
    | nil => rfl
    | cons d R =>
      have h1 : [x, d] <:+: u := by rw [hu']; exact ⟨C, R, by simp⟩
      have h2 := hv x hx
      rw [hF x d hx, hv'] at h1
      rw [hv'] at h2
      rw [pair_infix_iff_head h2] at h1
      simp at h1
  | cons z B ih =>
    intro u v C D R x hu hv hF hu' hv' hB
    have hx := hB x List.mem_cons_self
    have h1 : [x, z] <:+: v := by rw [hv']; exact ⟨D, B, by simp⟩
    have h2 := hu x hx
    rw [← hF x z hx, hu'] at h1
    rw [hu'] at h2
    rw [pair_infix_iff_head h2] at h1
    cases R with
    | nil => simp at h1
    | cons d R =>
      obtain rfl : d = z := by simpa using h1
      have h3 : R = B := ih (C := C ++ [x]) (D := D ++ [x]) (x := d) hu hv hF (by rw [hu']; simp)
        (by rw [hv']; simp) fun i hi => hB i (List.mem_cons_of_mem _ hi)
      rw [h3]

-- Let the values at `t` of the letters outside `L` satisfy `p q = p` and `p a q b r = p b r a q`
-- for all `a`, `b` in `WithOne T`, and let each letter in `L` occur at most once in `u` and at most
-- once in `v`. If `SameRuns L u v` holds and `u` has length at most `n`, where `n` is arbitrary,
-- then `u` and `v` have the same value at `t`.
theorem SameRuns.ev_eq (h₁ : ∀ n m, ¬ L n → ¬ L m → t n * t m = t n)
    (h₂ : ∀ n m k, ¬ L n → ¬ L m → ¬ L k → ∀ a b : WithOne T,
      (t n : WithOne T) * a * t m * b * t k = t n * b * t k * a * t m) (n : ℕ) :
    ∀ u v : List ℕ, u.length ≤ n → (∀ x, L x → u.count x ≤ 1) → (∀ x, L x → v.count x ≤ 1) →
      SameRuns L u v → ev t u = ev t v := by
  classical
  induction n with
  | zero =>
    intro u v hn _ _ h
    obtain rfl : u = [] := List.length_eq_zero_iff.1 (by omega)
    cases v with
    | nil => rfl
    | cons c v => exact absurd h.head (by simp)
  | succ n ih =>
    intro u v hn hu hv h
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons c v => exact absurd h.head (by simp)
    | cons y u =>
      cases v with
      | nil => exact absurd h.head (by simp)
      | cons c v =>
        obtain rfl : y = c := by simpa using h.head
        have hlen : u.length ≤ n := by simpa using hn
        have hu' : ∀ x, L x → u.count x ≤ 1 := fun x hx =>
          ((List.sublist_cons_self y u).count_le x).trans (hu x hx)
        have hv' : ∀ x, L x → v.count x ≤ 1 := fun x hx =>
          ((List.sublist_cons_self y v).count_le x).trans (hv x hx)
        by_cases hy : L y
        · -- the first letter is in `L`
          have hyu : y ∉ u := fun h => by
            have h1 := hu y hy
            rw [List.count_cons_self] at h1
            have := List.count_pos_iff.2 h
            omega
          have hyv : y ∉ v := fun h => by
            have h1 := hv y hy
            rw [List.count_cons_self] at h1
            have := List.count_pos_iff.2 h
            omega
          rw [ev_cons, ev_cons, ih u v hlen hu' hv' ⟨?_, fun x hx => ?_, fun x z hx => ?_⟩]
          · have h1 : ∀ z, u.head? = some z ↔ v.head? = some z := fun z => by
              have h2 := h.fac y z hy
              rwa [pair_infix_cons_iff, pair_infix_cons_iff,
                or_iff_left fun h : [y, z] <:+: u => hyu (h.mem (.head _)),
                or_iff_left fun h : [y, z] <:+: v => hyv (h.mem (.head _)), and_iff_right rfl,
                and_iff_right rfl] at h2
            exact Option.ext h1
          · by_cases hxy : x = y
            · subst hxy
              exact iff_of_false hyu hyv
            · simpa [hxy] using h.mem x hx
          · by_cases hxy : x = y
            · subst hxy
              exact iff_of_false (fun h => hyu (h.mem (.head _))) fun h => hyv (h.mem (.head _))
            · have h2 := h.fac x z hx
              rwa [pair_infix_cons_iff, pair_infix_cons_iff,
                or_iff_right fun h : y = x ∧ u.head? = some z => hxy h.1.symm,
                or_iff_right fun h : y = x ∧ v.head? = some z => hxy h.1.symm] at h2
        · -- factors that start with a letter in `L` do not see a first letter outside `L`
          have hskip : ∀ {c : ℕ} {w : List ℕ} {x z : ℕ}, ¬ L c → L x →
              ([x, z] <:+: c :: w ↔ [x, z] <:+: w) := by
            intro c w x z hc hx
            rw [pair_infix_cons_iff, or_iff_right fun h : c = x ∧ w.head? = some z => hc (h.1 ▸ hx)]
          have hmem : ∀ {c : ℕ} {w : List ℕ} {x : ℕ}, ¬ L c → L x → (x ∈ c :: w ↔ x ∈ w) := by
            intro c w x hc hx
            rw [List.mem_cons, or_iff_right fun h : x = c => hc (h ▸ hx)]
          cases u with
          | nil =>
            have h1 : ∀ i ∈ v, ¬ L i := fun i hi hL => by
              have := (h.mem i hL).2 (List.mem_cons_of_mem _ hi)
              rw [List.mem_singleton] at this
              exact hy (this ▸ hL)
            rw [ev_cons, ev_cons, mul_ev_of_forall fun i hi => h₁ y i hy (h1 i hi), ev_nil, mul_one]
          | cons x u =>
            by_cases hx : L x
            · have hxv : x ∈ v := by
                rw [← hmem hy hx, ← h.mem x hx]
                simp
              have hxu : x ∉ u := fun h => by
                have h1 := hu' x hx
                rw [List.count_cons_self] at h1
                have := List.count_pos_iff.2 h
                omega
              obtain ⟨A, B, rfl, hxA⟩ := List.eq_append_cons_of_mem hxv
              have hAv : ∀ i ∈ A, i ∈ y :: (A ++ x :: B) := fun i hi => by simp [hi]
              by_cases hA0 : A = []
              · subst hA0
                have h1 := ih (x :: u) (x :: B) (by simpa using hlen) hu' hv'
                  ⟨rfl, fun i hi => by
                    have := h.mem i hi
                    rwa [hmem hy hi, hmem hy hi] at this, fun i j hi => by
                    have := h.fac i j hi
                    rwa [hskip hy hi, hskip hy hi] at this⟩
                rw [ev_cons, h1]
                rfl
              · obtain ⟨A', m, rfl⟩ : ∃ A' m, A = A' ++ [m] :=
                  ⟨_, _, (List.dropLast_append_getLast hA0).symm⟩
                have hm : ¬ L m := by
                  intro hm
                  have h1 : [m, x] <:+: y :: (A' ++ [m] ++ x :: B) := ⟨y :: A', B, by simp⟩
                  rw [← h.fac m x hm, hskip hy hm, pair_infix_cons_iff] at h1
                  rcases h1 with ⟨-, h1⟩ | h1
                  · exact hxu (List.mem_of_head? h1)
                  · exact hxu (h1.mem (.tail _ (.head _)))
                -- the run of `x` ends with a letter outside `L`, or with the word
                by_cases hB : ∀ i ∈ B, L i
                · have hrun : ∀ i ∈ x :: B, L i := fun i hi => by
                    rcases List.mem_cons.1 hi with rfl | hi
                    · exact hx
                    · exact hB i hi
                  have h1 : u = B := SameRuns.end_eq (C := [y]) (D := y :: (A' ++ [m])) hu hv h.fac
                    rfl rfl hrun
                  subst h1
                  have h2 : ∀ i ∈ A' ++ [m], ¬ L i := by
                    intro i hi hL
                    have h3 := (h.mem i hL).2 (hAv i hi)
                    rw [hmem hy hL] at h3
                    have h4 := hv i hL
                    have h5 := List.count_pos_iff.2 hi
                    have h6 := List.count_pos_iff.2 h3
                    have h7 : (y :: (A' ++ [m] ++ x :: u)).count i =
                        [y].count i + ((A' ++ [m]).count i + (x :: u).count i) := by
                      rw [← List.count_append, ← List.count_append]
                      rfl
                    omega
                  rw [ev_cons t y (x :: u), ev_cons t y (A' ++ [m] ++ x :: u),
                    ev_append t (A' ++ [m]), ← mul_assoc, mul_ev_of_forall fun i hi => h₁ y i hy
                      (h2 i hi)]
                · obtain ⟨B₁, k, B₂, rfl, hB₁, hk⟩ : ∃ B₁ k B₂, B = B₁ ++ k :: B₂ ∧
                      (∀ i ∈ B₁, L i) ∧ ¬ L k := by
                    clear h hv hv' hxv hAv ih
                    induction B with
                    | nil => exact absurd (by simp) hB
                    | cons b B ihB =>
                      by_cases hb : L b
                      · obtain ⟨B₁, k, B₂, rfl, h1, h2⟩ := ihB fun h => hB fun i hi => by
                          rcases List.mem_cons.1 hi with rfl | hi
                          · exact hb
                          · exact h i hi
                        exact ⟨b :: B₁, k, B₂, rfl, fun i hi => by
                          rcases List.mem_cons.1 hi with rfl | hi
                          · exact hb
                          · exact h1 i hi, h2⟩
                      · exact ⟨[], b, B, rfl, by simp, hb⟩
                  have hev : ev t (y :: (A' ++ [m] ++ x :: (B₁ ++ k :: B₂))) =
                      ev t (y :: (x :: B₁ ++ k :: (A' ++ m :: B₂))) := by
                    have h1 := congrArg (· * ev t B₂) (h₂ y m k hy hm hk (ev t A') (ev t (x :: B₁)))
                    simpa [mul_assoc] using h1
                  have hperm : (A' ++ [m] ++ x :: (B₁ ++ k :: B₂)).Perm
                      (x :: B₁ ++ k :: (A' ++ m :: B₂)) := by
                    have e1 : A' ++ [m] ++ x :: (B₁ ++ k :: B₂) =
                        (A' ++ [m]) ++ (x :: B₁ ++ [k]) ++ B₂ := by simp
                    have e2 : x :: B₁ ++ k :: (A' ++ m :: B₂) =
                        (x :: B₁ ++ [k]) ++ (A' ++ [m]) ++ B₂ := by simp
                    rw [e1, e2]
                    exact List.perm_append_comm.append_right _
                  have h1 := ih (x :: u) (x :: B₁ ++ k :: (A' ++ m :: B₂)) (by simpa using hlen) hu'
                    (fun i hi => by rw [← hperm.count_eq]; exact hv' i hi)
                    ⟨rfl, fun i hi => by
                      have := h.mem i hi
                      rwa [hmem hy hi, hmem hy hi, hperm.mem_iff] at this, fun i j hi => by
                      have h2 := h.fac i j hi
                      rw [hskip hy hi, hskip hy hi] at h2
                      rw [h2]
                      have e1 : A' ++ [m] ++ x :: (B₁ ++ k :: B₂) =
                        A' ++ m :: (x :: B₁ ++ k :: B₂) := by simp
                      have hs := fun u v : List ℕ => fun c : ℕ =>
                        pair_infix_append_cons_iff (u := u) (v := v) (c := c) (x := i) (y := j)
                      have e2 := hs A' (x :: B₁ ++ k :: B₂) m
                      have e3 := hs (x :: B₁) B₂ k
                      have e4 := hs (x :: B₁) (A' ++ m :: B₂) k
                      have e5 := hs A' B₂ m
                      rw [hskip hm hi] at e2 e5
                      rw [hskip hk hi] at e3 e4
                      rw [e1, e2, e3, e4, e5]
                      exact or_left_comm⟩
                  rw [hev, ev_cons, h1]
                  rfl
            · -- two letters outside `L` in front
              have h1 := ih (y :: u) (y :: v) (by simpa using hlen) (fun i hi => ?_) hv
                ⟨rfl, fun i hi => by
                  rw [← h.mem i hi, hmem hy hi, hmem hy hi, hmem hx hi], fun i j hi => by
                  rw [← h.fac i j hi, hskip hy hi, hskip hy hi, hskip hx hi]⟩
              · rw [← h1, ev_cons, ev_cons, ev_cons, ← mul_assoc, ← WithOne.coe_mul, h₁ y x hy hx]
              · have h2 : (y :: u).Sublist (y :: x :: u) := (List.sublist_cons_self x u).cons_cons y
                exact (h2.count_le i).trans (hu i hi)

end MathlibExt.Algebra.SemigroupIdentities.Internal
