/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite semigroups in which inner factors commute

If letters commute between any two products of `k` factors of a finite semigroup, then its
identities in few letters imply all its identities.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- Two neighbouring letters can be exchanged between words of length `k`.
def PermLaw (k : ℕ) (S : Type) [Semigroup S] : Prop :=
  ∀ (z : ℕ → S) (P Q : List ℕ) (x y : ℕ), P.length = k → Q.length = k →
    ev z (P ++ x :: y :: Q) = ev z (P ++ y :: x :: Q)

private theorem PermLaw.of_follows {k : ℕ} (h : PermLaw k S) (hT : Follows (2 * k + 2) S T) :
    PermLaw k T := by
  intro z P Q x y hP hQ
  refine Follows.sat_of_letters hT (x :: y :: (P ++ Q)) (by simp; omega) ?_ ?_
    (fun z => h z P Q x y hP hQ) z
  all_goals
    intro i hi
    simp only [List.mem_append, List.mem_cons] at hi ⊢
    tauto

-- Factors commute between `p` and `q`.
private def Comm (p q : WithOne S) : Prop :=
  ∀ a u v b : WithOne S, p * a * u * v * b * q = p * a * v * u * b * q

private theorem Comm.mul_right {p q : WithOne S} (h : Comm p q) (c : WithOne S) :
    Comm (p * c) q := by
  intro a u v b
  simpa only [mul_assoc] using h (c * a) u v b

private theorem Comm.mul_left {p q : WithOne S} (h : Comm p q) (c : WithOne S) :
    Comm p (c * q) := by
  intro a u v b
  simpa only [mul_assoc] using h a u v (b * c)

-- If `PermLaw k` holds, then factors commute between the values of two words of length at least
-- `k`.
private theorem PermLaw.comm {k : ℕ} (h : PermLaw k S) (z : ℕ → S) {P Q : List ℕ}
    (hP : k ≤ P.length) (hQ : k ≤ Q.length) : Comm (ev z P) (ev z Q) := by
  -- first for elements `u` and `v` of `S`
  have key : ∀ (u v : S) (A B : WithOne S), ev z P * A * u * v * B * ev z Q =
      ev z P * A * v * u * B * ev z Q := by
    intro u v A B
    let z' : ℕ → S := fun i => match i with
      | 0 => u
      | 1 => v
      | 2 => A.unoneD u
      | 3 => B.unoneD u
      | i + 4 => z i
    have hz : ∀ w : List ℕ, ev z' (w.map (· + 4)) = ev z w := by
      intro w
      simp [ev, List.map_map, Function.comp_def, z']
    have hA : ∃ A' : List ℕ, ev z' A' = A := by
      induction A using WithOne.cases_on with
      | one => exact ⟨[], rfl⟩
      | coe a => exact ⟨[2], by simp [z']⟩
    have hB : ∃ B' : List ℕ, ev z' B' = B := by
      induction B using WithOne.cases_on with
      | one => exact ⟨[], rfl⟩
      | coe a => exact ⟨[3], by simp [z']⟩
    obtain ⟨A', hA'⟩ := hA
    obtain ⟨B', hB'⟩ := hB
    rw [← hA', ← hB']
    set P' := P.map (· + 4) ++ A' with hP'
    set Q' := B' ++ Q.map (· + 4) with hQ'
    have hlP : k ≤ P'.length := by simp [hP']; omega
    have hlQ : k ≤ Q'.length := by simp [hQ']; omega
    have h1 := h z' (P'.drop (P'.length - k)) (Q'.take k) 0 1 (by simp; omega) (by simp; omega)
    have h2 := congrArg (fun y => ev z' (P'.take (P'.length - k)) * y * ev z' (Q'.drop k)) h1
    simp only [← ev_append] at h2
    have h3 : ∀ a b : ℕ,
        P'.take (P'.length - k) ++ (P'.drop (P'.length - k) ++ a :: b :: Q'.take k) ++ Q'.drop k =
          P' ++ a :: b :: Q' := by
      intro a b
      rw [← List.append_assoc, List.take_append_drop, List.append_assoc, List.cons_append,
        List.cons_append, List.take_append_drop]
    rw [h3, h3, hP', hQ'] at h2
    simpa [hz, mul_assoc, z'] using h2
  intro A u v B
  induction u using WithOne.cases_on with
  | one => simp
  | coe u =>
    induction v using WithOne.cases_on with
    | one => simp
    | coe v => exact key u v A B

private theorem Comm.mul_pow {p q : WithOne S} (h : Comm p q) (u v : WithOne S) (e : ℕ) :
    ∀ X : WithOne S, p * (u * v) ^ e * X * q = p * u ^ e * v ^ e * X * q := by
  induction e with
  | zero => intro X; simp
  | succ e ih =>
    intro X
    have h1 := ih (u * v * X)
    have h2 := h (u ^ e) (v ^ e) u (v * X)
    simp only [pow_succ, mul_assoc] at h1 h2 ⊢
    rw [h1, h2]

-- If factors commute between `p` and `q`, then between them all letters `y` of `M` can be moved to
-- the front of `M`.
private theorem Comm.gather {p q : WithOne S} (h : Comm p q) (z : ℕ → S) (y : ℕ) (M : List ℕ) :
    p * ev z M * q = p * (z y : WithOne S) ^ M.count y * ev z (M.filter (· ≠ y)) * q := by
  induction M using List.reverseRecOn generalizing q with
  | nil => simp
  | append_singleton M i ih =>
    have h1 := ih (h.mul_left (z i))
    by_cases hi : i = y
    · subst hi
      have h2 := h ((z i : WithOne S) ^ M.count i) (ev z (M.filter (· ≠ i))) (z i) 1
      have h3 : (M ++ [i]).filter (· ≠ i) = M.filter (· ≠ i) := by simp
      rw [h3]
      simp only [ev_append, ev_cons, ev_nil, mul_one, List.count_append,
        List.count_singleton_self, pow_succ, mul_assoc] at h1 h2 ⊢
      rw [h1, h2]
    · simp only [ev_append, ev_cons, ev_nil, mul_one, List.count_append, List.filter_append,
        List.filter_singleton, mul_assoc] at h1 ⊢
      rw [h1]
      simp [hi]

private theorem ev_update_of_not_mem (z : ℕ → S) {y : ℕ} (s : S) {w : List ℕ} (h : y ∉ w) :
    ev (Function.update z y s) w = ev z w :=
  ev_congr fun i hi => Function.update_of_ne (by rintro rfl; exact h hi) _ _

-- The letter `y` does not occur in `w`, or `w` has at least `2 K` letters and `y` is neither among
-- the first `K` nor among the last `K` of them.
private def Inner (K : ℕ) (w : List ℕ) (y : ℕ) : Prop :=
  y ∉ w ∨ (2 * K ≤ w.length ∧ y ∉ w.take K ∧ y ∉ w.drop (w.length - K))

private theorem exists_not_inner (K : ℕ) (w : List ℕ) :
    ∃ D : Finset ℕ, D.card ≤ 2 * K ∧ ∀ y ∉ D, Inner K w y := by
  classical
  by_cases h : 2 * K ≤ w.length
  · refine ⟨(w.take K).toFinset ∪ (w.drop (w.length - K)).toFinset, ?_, fun y hy => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 := List.toFinset_card_le (w.take K)
      have h2 := List.toFinset_card_le (w.drop (w.length - K))
      simp only [List.length_take, List.length_drop] at h1 h2
      omega
    · simp only [Finset.mem_union, List.mem_toFinset, not_or] at hy
      exact Or.inr ⟨h, hy.1, hy.2⟩
  · refine ⟨w.toFinset, (List.toFinset_card_le w).trans (by omega), fun y hy => Or.inl ?_⟩
    simpa using hy

-- A word with at least `2 K` letters splits into its first `K` letters, a middle part and its last
-- `K` letters.
private theorem split_word {K : ℕ} {w : List ℕ} (h : 2 * K ≤ w.length) :
    w = w.take K ++ (w.drop K).take (w.length - 2 * K) ++ w.drop (w.length - K) := by
  have h1 : w.drop (w.length - K) = (w.drop K).drop (w.length - 2 * K) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h1, List.append_assoc, List.take_append_drop, List.take_append_drop]

-- Let `PermLaw k` hold and `k ≤ K`, let `w` have at least `2 K` letters, and let `y` be neither
-- among the first `K` nor among the last `K` of them. Then the value of `w` with the value `s` for
-- `y` is the product of the first `K` letters, the power of `s` with the exponent `w.count y`, the
-- middle part without `y` and the last `K` letters.
private theorem PermLaw.ev_update {k K : ℕ} (h : PermLaw k S) (hK : k ≤ K) (z : ℕ → S) {w : List ℕ}
    {y : ℕ} (hw : 2 * K ≤ w.length) (h1 : y ∉ w.take K) (h2 : y ∉ w.drop (w.length - K)) (s : S) :
    ev (Function.update z y s) w =
      ev z (w.take K) * (s : WithOne S) ^ w.count y *
        ev z (((w.drop K).take (w.length - 2 * K)).filter (· ≠ y)) *
          ev z (w.drop (w.length - K)) := by
  have hc := h.comm (Function.update z y s) (P := w.take K) (Q := w.drop (w.length - K))
    (by simp; omega) (by simp; omega)
  have h3 := hc.gather (Function.update z y s) y ((w.drop K).take (w.length - 2 * K))
  have h4 : ((w.drop K).take (w.length - 2 * K)).count y = w.count y := by
    conv_rhs => rw [split_word hw]
    simp [List.count_eq_zero.2 h1, List.count_eq_zero.2 h2]
  conv_lhs => rw [split_word hw]
  rw [ev_append, ev_append, h3, ev_update_of_not_mem z s h1, ev_update_of_not_mem z s h2, h4,
    Function.update_self, ev_update_of_not_mem z s (by simp)]

-- If `w` has at least `2 K` letters and `y` is neither among the first `K` nor among the last `K`
-- of them, then leaving out `y` changes only the middle part of `w`.
private theorem filter_split {K : ℕ} {w : List ℕ} {y : ℕ} (hw : 2 * K ≤ w.length)
    (h1 : y ∉ w.take K) (h2 : y ∉ w.drop (w.length - K)) (z : ℕ → S) :
    ev z (w.filter (· ≠ y)) =
      ev z (w.take K) * ev z (((w.drop K).take (w.length - 2 * K)).filter (· ≠ y)) *
        ev z (w.drop (w.length - K)) := by
  have h3 : ∀ l : List ℕ, y ∉ l → l.filter (· ≠ y) = l := fun l hl =>
    List.filter_bne_eq_self_of_not_mem hl
  conv_lhs => rw [split_word hw]
  rw [List.filter_append, List.filter_append, h3 _ h1, h3 _ h2, ev_append, ev_append]

-- Fix an assignment `z : ℕ → S`. Let `S` be finite and satisfy `PermLaw k`, and let
-- `K ≥ k + |S| + 1`. For words `P` and `Q` of length `K` there is an element `g` of `S` such that
-- all powers of `g` can be inserted after `P` in every product `P X Q` without changing its value.
private theorem exists_absorb [Finite S] {k K : ℕ} (h : PermLaw k S) (hK : k + Nat.card S + 1 ≤ K)
    (z : ℕ → S) {P Q : List ℕ} (hP : P.length = K) (hQ : Q.length = K) :
    ∃ g : S, ∀ (e : ℕ) (X : WithOne S),
      ev z P * (g : WithOne S) ^ e * X * ev z Q = ev z P * X * ev z Q := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  -- two prefixes with the same value
  have hcard : Fintype.card (WithOne S) < Fintype.card (Fin (Nat.card S + 2)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card,
      show Fintype.card (WithOne S) = Fintype.card S + 1 from Fintype.card_option]
    omega
  obtain ⟨i, j, hij, hv⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.card S + 2) => ev z (P.take (k + i))) hcard
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) hv.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))
  have hij' : (i : ℕ) < j := hlt
  have hj := j.2
  -- the factor between them
  set c := (P.take (k + j)).drop (k + i) with hc
  have hc0 : c ≠ [] := by
    rw [hc, ne_eq, List.drop_eq_nil_iff, not_le, List.length_take]
    omega
  obtain ⟨g, hg⟩ := exists_ev_eq z hc0
  have h1 : P.take (k + j) = P.take (k + i) ++ c := by
    rw [hc]
    conv_lhs => rw [← List.take_append_drop (k + i) (P.take (k + j))]
    rw [List.take_take, min_eq_left (by omega)]
  have h2 : ev z (P.take (k + i)) * g = ev z (P.take (k + i)) := by
    have h3 := congrArg (ev z) h1
    rw [ev_append, hg] at h3
    rw [← h3]
    exact hv.symm
  have h3 : ∀ (e : ℕ), ev z (P.take (k + i)) * (g : WithOne S) ^ e = ev z (P.take (k + i)) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', ← mul_assoc, h2, ih]
  have hC := h.comm z (P := P.take (k + i)) (Q := Q) (by simp; omega) (by omega)
  refine ⟨g, fun e X => ?_⟩
  have h4 := hC 1 (ev z (P.drop (k + i))) ((g : WithOne S) ^ e) X
  have h5 : ev z P = ev z (P.take (k + i)) * ev z (P.drop (k + i)) := by
    rw [← ev_append, List.take_append_drop]
  rw [h5]
  simp only [mul_one] at h4
  rw [h4, h3]

-- Fix an assignment `z : ℕ → S`. Let `S` be finite and satisfy `PermLaw k`, and let
-- `K ≥ k + |S| + 1`. If `Inner K w y` holds, then for some value `g` of `y` the word `w` has the
-- same value as without `y`. Moreover, for all `a`, `b`, `s` in `S` the values `g * s` and `s` of
-- `y` give `w` the same value, and so do `a * b` and `b * a`.
private theorem exists_erasing [Finite S] {k K : ℕ} (h : PermLaw k S) (hK : k + Nat.card S + 1 ≤ K)
    (z : ℕ → S) {w : List ℕ} {y : ℕ} (hw : Inner K w y) :
    ∃ g : S, ev (Function.update z y g) w = ev z (w.filter (· ≠ y)) ∧
      (∀ s : S, ev (Function.update z y (g * s)) w = ev (Function.update z y s) w) ∧
      ∀ a b : S, ev (Function.update z y (a * b)) w = ev (Function.update z y (b * a)) w := by
  rcases hw with hw | ⟨hw, h1, h2⟩
  · refine ⟨z y, ?_, fun s => ?_, fun a b => ?_⟩
    · rw [ev_update_of_not_mem _ _ hw]
      exact congrArg _ (List.filter_bne_eq_self_of_not_mem hw).symm
    · rw [ev_update_of_not_mem _ _ hw, ev_update_of_not_mem _ _ hw]
    · rw [ev_update_of_not_mem _ _ hw, ev_update_of_not_mem _ _ hw]
  · obtain ⟨g, hg⟩ := exists_absorb h hK z (P := w.take K) (Q := w.drop (w.length - K))
      (by simp; omega) (by simp; omega)
    have hc := h.comm z (P := w.take K) (Q := w.drop (w.length - K)) (by simp; omega)
      (by simp; omega)
    refine ⟨g, ?_, fun s => ?_, fun a b => ?_⟩
    · rw [h.ev_update (by omega) z hw h1 h2, filter_split hw h1 h2, hg]
    · rw [h.ev_update (by omega) z hw h1 h2, h.ev_update (by omega) z hw h1 h2, WithOne.coe_mul,
        hc.mul_pow]
      simpa only [mul_assoc] using hg (w.count y) ((s : WithOne S) ^ w.count y *
        ev z (((w.drop K).take (w.length - 2 * K)).filter (· ≠ y)))
    · rw [h.ev_update (by omega) z hw h1 h2, h.ev_update (by omega) z hw h1 h2, WithOne.coe_mul,
        WithOne.coe_mul, hc.mul_pow, hc.mul_pow]
      have := hc 1 ((a : WithOne S) ^ w.count y) ((b : WithOne S) ^ w.count y)
        (ev z (((w.drop K).take (w.length - 2 * K)).filter (· ≠ y)))
      simpa only [mul_one] using this

-- Let `S` be finite and satisfy `PermLaw k`, and let `K ≥ k + |S| + 1`. If `S` satisfies `u = v`,
-- and `Inner K u y` and `Inner K v y` hold, then `y` can be left out of this identity.
private theorem PermLaw.sat_filter [Finite S] {k K : ℕ} (h : PermLaw k S)
    (hK : k + Nat.card S + 1 ≤ K) {u v : List ℕ} {y : ℕ} (hu : Inner K u y) (hv : Inner K v y)
    (huv : Sat S u v) : Sat S (u.filter (· ≠ y)) (v.filter (· ≠ y)) := by
  intro z
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_erasing h hK z hu
  obtain ⟨g', hg₁', hg₂', -⟩ := exists_erasing h hK z hv
  rw [← hg₁, huv, ← hg₂' g, ← huv, hg₃, hg₂, huv, hg₁']

-- Let `PermLaw k` hold and `k ≤ K`, let `Inner K w x` and `Inner K w y` hold for `x ≠ y`, and let
-- the powers with the exponents `w.count x` and `w.count y` agree for all elements. Then `y` can be
-- left out of `w` if the value of `x` is multiplied by that of `y`.
private theorem PermLaw.merge {k K : ℕ} (h : PermLaw k T) (hK : k ≤ K) (t : ℕ → T) {w : List ℕ}
    {x y : ℕ} (hxy : x ≠ y) (hx : Inner K w x) (hy : Inner K w y)
    (hc : ∀ s : T, (s : WithOne T) ^ w.count x = (s : WithOne T) ^ w.count y) :
    ev t w = ev (Function.update t x (t x * t y)) (w.filter (· ≠ y)) := by
  have hmem : x ∈ w ↔ y ∈ w := by
    have h1 : ∀ n : ℕ, (t x : WithOne T) ^ (n + 1) ≠ 1 := fun n hn => by
      obtain ⟨c, hc⟩ := exists_coe_mul (t x) ((t x : WithOne T) ^ n)
      rw [pow_succ', hc] at hn
      exact WithOne.coe_ne_one hn
    have h2 := hc (t x)
    rw [← List.count_pos_iff, ← List.count_pos_iff]
    constructor
    · intro h3
      by_contra h4
      rw [Nat.eq_zero_of_not_pos h4, pow_zero, ← Nat.succ_pred_eq_of_pos h3] at h2
      exact h1 _ h2
    · intro h3
      by_contra h4
      rw [Nat.eq_zero_of_not_pos h4, pow_zero, ← Nat.succ_pred_eq_of_pos h3] at h2
      exact h1 _ h2.symm
  by_cases hyw : y ∈ w
  · obtain ⟨hw, h1, h2⟩ := hy.resolve_left (not_not.2 hyw)
    obtain ⟨-, h3, h4⟩ := hx.resolve_left (not_not.2 (hmem.2 hyw))
    have hcm := h.comm t (P := w.take K) (Q := w.drop (w.length - K)) (by simp; omega)
      (by simp; omega)
    set M := (w.drop K).take (w.length - 2 * K) with hM
    have hcx : (M.filter (· ≠ y)).count x = w.count x := by
      rw [List.count_filter (by simp [hxy])]
      conv_rhs => rw [split_word hw]
      simp [List.count_eq_zero.2 h3, List.count_eq_zero.2 h4, hM]
    have e1 : ev t w = ev t (w.take K) * (t y : WithOne T) ^ w.count y *
        ((t x : WithOne T) ^ w.count x * ev t ((M.filter (· ≠ y)).filter (· ≠ x))) *
          ev t (w.drop (w.length - K)) := by
      have h5 := h.ev_update hK t hw h1 h2 (t y)
      rw [Function.update_eq_self, ← hM] at h5
      rw [h5, (hcm.mul_right _).gather t x, hcx]
      simp only [mul_assoc]
    have e2 : ev (Function.update t x (t x * t y)) (w.filter (· ≠ y)) =
        ev t (w.take K) * (t x * t y : WithOne T) ^ w.count x *
          ev t ((M.filter (· ≠ y)).filter (· ≠ x)) * ev t (w.drop (w.length - K)) := by
      rw [filter_split hw h1 h2, ev_update_of_not_mem _ _ h3, ev_update_of_not_mem _ _ h4,
        hcm.gather (Function.update t x (t x * t y)) x, hcx, Function.update_self,
        ev_update_of_not_mem _ _ (by simp), WithOne.coe_mul]
    rw [e1, e2, hcm.mul_pow, hc (t y)]
    have := hcm 1 ((t y : WithOne T) ^ w.count y) ((t x : WithOne T) ^ w.count x)
      (ev t ((M.filter (· ≠ y)).filter (· ≠ x)))
    simpa only [mul_one, mul_assoc] using this
  · rw [ev_update_of_not_mem _ _ fun h => hyw (hmem.1 (List.mem_of_mem_filter h))]
    exact congrArg _ (List.filter_bne_eq_self_of_not_mem hyw).symm

-- A finite semigroup in which neighbouring letters can be exchanged between words of length `k` has
-- a basis of identities in few letters.
theorem PermLaw.fewLetterBased [Finite S] {k : ℕ} (h : PermLaw k S) : FewLetterBased S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  let : Fintype (S → WithOne S) := inferInstance
  set K := k + Nat.card S + 1 with hK
  set c := Fintype.card ((S → WithOne S) × (S → WithOne S)) with hc
  refine ⟨4 * K + c + 2, fun T _ hT => ?_⟩
  have hPT : PermLaw k T := h.of_follows (Follows.mono (by omega) hT)
  -- induction on the number of letters
  have main : ∀ (n : ℕ) (u v : List ℕ), (u ++ v).toFinset.card ≤ n → Sat S u v → Sat T u v := by
    intro n
    induction n with
    | zero =>
      intro u v hn huv
      exact Follows.sat_of_letters hT [] (by simp) (fun i hi => absurd (Finset.card_eq_zero.1
        (Nat.le_zero.1 hn)) (Finset.ne_empty_of_mem (a := i) (by simp [hi])))
        (fun i hi => absurd (Finset.card_eq_zero.1
        (Nat.le_zero.1 hn)) (Finset.ne_empty_of_mem (a := i) (by simp [hi]))) huv
    | succ n ih =>
      intro u v hn huv
      by_cases hs : (u ++ v).toFinset.card ≤ 4 * K + c + 2
      · exact Follows.sat_of_letters hT (u ++ v).toFinset.toList (by simpa using hs)
          (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) huv
      · obtain ⟨D, hD, hD'⟩ := exists_not_inner K u
        obtain ⟨E, hE, hE'⟩ := exists_not_inner K v
        -- two inner letters of the same type
        have h1 : c < ((u ++ v).toFinset \ (D ∪ E)).card := by
          have h2 := Finset.le_card_sdiff (D ∪ E) (u ++ v).toFinset
          have h3 := Finset.card_union_le D E
          omega
        obtain ⟨x, hx, y, hy, hxy, hxy'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (t := Finset.univ) (f := fun x => ((fun s : S => (s : WithOne S) ^ u.count x),
            fun s : S => (s : WithOne S) ^ v.count x)) (by simpa [hc] using h1)
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx hy
        have htype : ∀ {a b : ℕ}, (fun s : S => (s : WithOne S) ^ a) = (fun s : S =>
            (s : WithOne S) ^ b) → ∀ s : T, (s : WithOne T) ^ a = (s : WithOne T) ^ b := by
          intro a b hab s
          have := Follows.sat hT (u := List.replicate a 0) (v := List.replicate b 0)
            (fun z => by simpa using congrFun hab (z 0)) (by simp [List.mem_replicate])
            (by simp [List.mem_replicate]) (fun _ => s)
          simpa using this
        have h2 := h.sat_filter le_rfl (hD' y hy.2.1) (hE' y hy.2.2) huv
        have h3 : ((u.filter (· ≠ y)) ++ (v.filter (· ≠ y))).toFinset.card ≤ n := by
          have : ((u.filter (· ≠ y)) ++ (v.filter (· ≠ y))).toFinset =
              (u ++ v).toFinset.erase y := by
            ext i
            simp only [List.toFinset_append, List.toFinset_filter, Finset.mem_union,
              Finset.mem_filter, List.mem_toFinset, Finset.mem_erase, decide_eq_true_eq]
            tauto
          rw [this, Finset.card_erase_of_mem (by simpa using hy.1)]
          omega
        intro t
        rw [hPT.merge (by omega) t hxy (hD' x hx.2.1) (hD' y hy.2.1)
            (htype (congrArg Prod.fst hxy')),
          hPT.merge (by omega) t hxy (hE' x hx.2.2) (hE' y hy.2.2)
            (htype (congrArg Prod.snd hxy'))]
        exact ih _ _ h3 h2 _
  exact fun u v huv => main _ u v le_rfl huv

end MathlibExt.Algebra.SemigroupIdentities.Internal
