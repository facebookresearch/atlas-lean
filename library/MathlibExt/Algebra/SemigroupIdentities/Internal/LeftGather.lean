/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic

/-!
# Semigroups whose repeated letters gather to the left

Identities of a semigroup that satisfies `x y x b = x x y b`, compared in contexts. The flag `F`
says whether the right context `b` may be empty. A semigroup that satisfies `LocalGather True` has a
basis of identities in few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T] {F : Prop}

-- `b` is a right context allowed by `F`: an element of `S`, or also the adjoined unit if `F` holds.
def Ok (F : Prop) (b : WithOne S) : Prop := b ≠ 1 ∨ F

private theorem Ok.mul_left {b : WithOne S} (h : Ok F b) (a : WithOne S) : Ok F (a * b) := by
  refine h.imp (fun hb => ?_) id
  obtain ⟨c, rfl⟩ := WithOne.ne_one_iff_exists.1 hb
  obtain ⟨d, hd⟩ := exists_mul_coe a c
  rw [hd]
  exact WithOne.coe_ne_one

-- At every assignment, `u` and `v` have the same value in `S` before every right context allowed by
-- `F`.
def CSat (F : Prop) (S : Type) [Semigroup S] (u v : List ℕ) : Prop :=
  ∀ (x : ℕ → S) (b : WithOne S), Ok F b → ev x u * b = ev x v * b

-- If `u` and `v` have the same value before every right context allowed by `F`, then so have `v`
-- and `u`.
theorem CSat.symm {u v : List ℕ} (h : CSat F S u v) : CSat F S v u := fun x b hb => (h x b hb).symm

-- The two sides of an identity of `S` have the same value before every right context allowed by
-- `F`.
theorem CSat.of_sat {u v : List ℕ} (h : Sat S u v) : CSat F S u v := fun x b _ => by rw [h x]

private theorem csat_true_iff {u v : List ℕ} : CSat True S u v ↔ Sat S u v :=
  ⟨fun h x => by simpa using h x 1 (Or.inr trivial), CSat.of_sat⟩

-- If `T` satisfies the identities of `S` in `N + 1` letters, then words in `N` letters with the
-- same value in `S` before every right context allowed by `F` also have the same value in `T`
-- before every right context allowed by `F`.
private theorem Follows.csat {N : ℕ} (hT : Follows (N + 1) S T) {u v : List ℕ}
    (hu : ∀ i ∈ u, i < N) (hv : ∀ i ∈ v, i < N) (h : CSat F S u v) : CSat F T u v := by
  intro t b hb
  induction b using WithOne.cases_on with
  | one =>
    have hF : F := hb.resolve_left fun h => h rfl
    have hS : Sat S u v := fun x => by simpa using h x 1 (Or.inr hF)
    rw [hT u v (fun i hi => (hu i hi).trans (Nat.lt_succ_self N))
      (fun i hi => (hv i hi).trans (Nat.lt_succ_self N)) hS t]
  | coe b =>
    have hS : Sat S (u ++ [N]) (v ++ [N]) := fun x => by
      simpa using h x (x N) (Or.inl WithOne.coe_ne_one)
    have h1 := hT _ _ (by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (hu i hi).trans (Nat.lt_succ_self N)
      · rw [List.mem_singleton.1 hi]; exact Nat.lt_succ_self N) (by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (hv i hi).trans (Nat.lt_succ_self N)
      · rw [List.mem_singleton.1 hi]; exact Nat.lt_succ_self N) hS
      (fun i => if i = N then b else t i)
    have key : ∀ w : List ℕ, (∀ i ∈ w, i < N) → ev (fun i => if i = N then b else t i) w = ev t w :=
      fun w hw => ev_congr fun i hi => by simp [(hw i hi).ne]
    simpa [key u hu, key v hv] using h1

-- The law `x y x b = x x y b` for all right contexts `b` allowed by `F`.
def GatherLaw (F : Prop) (S : Type) [Semigroup S] : Prop :=
  ∀ (x : S) (y b : WithOne S), Ok F b → (x : WithOne S) * y * x * b = x * x * y * b

private theorem GatherLaw.of_follows (h : GatherLaw F S) (hT : Follows 3 S T) : GatherLaw F T := by
  intro x y b hb
  induction y using WithOne.cases_on with
  | one => simp
  | coe y =>
    have hS : CSat F S [0, 1, 0] [0, 0, 1] := fun z b hb => by
      simpa [mul_assoc] using h (z 0) (z 1) b hb
    have := Follows.csat hT (N := 2) (by simp) (by simp) hS (fun i => if i = 0 then x else y) b hb
    simpa [mul_assoc] using this

-- If `GatherLaw F` holds, then after a positive power of `x` and before a right context allowed by
-- `F` all letters `x` of `w` can be moved to the front.
private theorem GatherLaw.gather (h : GatherLaw F T) (t : ℕ → T) (x : ℕ) (w : List ℕ) :
    ∀ (k : ℕ) (b : WithOne T), Ok F b → (t x : WithOne T) ^ (k + 1) * ev t w * b =
      (t x : WithOne T) ^ (k + 1 + w.count x) * ev t (w.filter (· ≠ x)) * b := by
  induction w using List.reverseRecOn with
  | nil => intro k b _; simp
  | append_singleton w z ih =>
    intro k b hb
    by_cases hz : z = x
    · subst hz
      have h1 := h (t z) (ev t w) b hb
      have h2 := ih (k + 1) b hb
      have h3 : k + 1 + (w ++ [z]).count z = k + 1 + 1 + w.count z := by
        simp only [List.count_append, List.count_singleton_self]
        omega
      have h4 : (w ++ [z]).filter (· ≠ z) = w.filter (· ≠ z) := by simp
      rw [h3, h4, ← h2, ev_append, ev_cons, ev_nil, mul_one, pow_succ _ (k + 1), pow_succ _ k]
      simp only [mul_assoc] at h1 ⊢
      rw [h1]
    · have h2 := ih k _ (hb.mul_left (t z))
      simp only [ev_append, ev_cons, ev_nil, mul_one, List.count_append, List.filter_append,
        List.filter_singleton, mul_assoc] at h2 ⊢
      rw [h2]
      simp [hz]

-- If `GatherLaw F` holds, then before a right context allowed by `F` all letters `x` of a word that
-- starts with `x` can be moved to its front.
private theorem GatherLaw.cons (h : GatherLaw F T) (t : ℕ → T) (x : ℕ) (w : List ℕ) {b : WithOne T}
    (hb : Ok F b) : ev t (x :: w) * b =
      (t x : WithOne T) ^ ((x :: w).count x) * ev t ((x :: w).filter (· ≠ x)) * b := by
  have := h.gather t x w 0 b hb
  simpa [mul_assoc, Nat.add_comm] using this

-- At every assignment, `u` and `v` have the same value between every idempotent of `S` and every
-- right context allowed by `F`.
def EpsSat (F : Prop) (S : Type) [Semigroup S] (u v : List ℕ) : Prop :=
  ∀ e : S, e * e = e → ∀ (x : ℕ → S) (b : WithOne S), Ok F b →
    (e : WithOne S) * ev x u * b = e * ev x v * b

private theorem EpsSat.symm {u v : List ℕ} (h : EpsSat F S u v) : EpsSat F S v u :=
  fun e he x b hb => (h e he x b hb).symm

-- Words with the same value before every right context allowed by `F` also have the same value
-- between every idempotent and every such right context.
theorem CSat.epsSat {u v : List ℕ} (h : CSat F S u v) : EpsSat F S u v :=
  fun e _ x b hb => by rw [mul_assoc, h x b hb, mul_assoc]

-- If `S` satisfies `GatherLaw F` and the letters without the property `P` are read as an idempotent
-- `e`, then leaving these letters out does not change the value of a word between `e` and a right
-- context allowed by `F`.
theorem GatherLaw.eps_filter (h : GatherLaw F S) {e : S} (he : e * e = e) (x : ℕ → S)
    (P : ℕ → Bool) (w : List ℕ) : ∀ b : WithOne S, Ok F b →
    (e : WithOne S) * ev (fun i => if P i then x i else e) w * b =
      e * ev x (w.filter P) * b := by
  have he' : (e : WithOne S) * e = e := by exact_mod_cast congrArg WithOne.coe he
  induction w using List.reverseRecOn with
  | nil => intro b _; simp
  | append_singleton w z ih =>
    intro b hb
    by_cases hz : P z
    · have h2 := ih _ (hb.mul_left (x z))
      simp only [ev_append, ev_cons, ev_nil, mul_one, List.filter_append, List.filter_singleton,
        mul_assoc, hz] at h2 ⊢
      simpa [mul_assoc] using h2
    · have h1 := h e (ev (fun i => if P i then x i else e) w) b hb
      rw [he'] at h1
      simp only [ev_append, ev_cons, ev_nil, mul_one, List.filter_append, List.filter_singleton, hz]
      simpa [← mul_assoc, h1] using ih b hb

private theorem EpsSat.filter (hG : GatherLaw F S) {u v : List ℕ} (h : EpsSat F S u v)
    (P : ℕ → Bool) : EpsSat F S (u.filter P) (v.filter P) := by
  intro e he x b hb
  rw [← hG.eps_filter he x P u b hb, ← hG.eps_filter he x P v b hb]
  exact h e he _ b hb

-- If all letters of `w` equal `i`, then the value of `w` is the power of `x i` with exponent
-- `w.count i`.
theorem ev_eq_pow (x : ℕ → S) {w : List ℕ} {i : ℕ} (hw : ∀ j ∈ w, j = i) :
    ev x w = (x i : WithOne S) ^ w.count i :=
  List.prod_map_eq_pow_single (l := w) i (fun j => (x j : WithOne S))
    (fun j hj hmem => (hj (hw j hmem)).elim)

-- The law `GatherLaw F`, the existence of an idempotent `e` and elements `s`, `b` with
-- `e s ^ (k + 1) b ≠ e b` for all `k`, and the rule that positive powers which agree or commute
-- next to all idempotents, before all right contexts allowed by `F`, also do so next to all
-- elements.
structure LocalGather (F : Prop) (S : Type) [Semigroup S] : Prop where
  -- The law `x y x b = x x y b` holds for all right contexts `b` allowed by `F`.
  gather : GatherLaw F S
  -- For some `s`, `b` and some idempotent `e`, no product `e * s ^ (k + 1) * b` equals `e * b`.
  content : ∃ e s b : S, e * e = e ∧
    ∀ k : ℕ, (e : WithOne S) * (s : WithOne S) ^ (k + 1) * b ≠ e * b
  -- If `e x ^ (k + 1) b = e x ^ (l + 1) b` for all `x`, all idempotents `e` and all right contexts
  -- `b` allowed by `F`, then the same is true with any element in place of `e`.
  mult : ∀ k l : ℕ, (∀ (e x : S) (b : WithOne S), Ok F b → e * e = e →
      (e : WithOne S) * (x : WithOne S) ^ (k + 1) * b = e * (x : WithOne S) ^ (l + 1) * b) →
    ∀ (a x : S) (b : WithOne S), Ok F b →
      (a : WithOne S) * (x : WithOne S) ^ (k + 1) * b = a * (x : WithOne S) ^ (l + 1) * b
  -- If `e x ^ (k + 1) y ^ (l + 1) b = e y ^ (l + 1) x ^ (k + 1) b` for all `x`, `y`, all
  -- idempotents `e` and all right contexts `b` allowed by `F`, then the same is true with any
  -- element in place of `e`.
  swap : ∀ k l : ℕ, (∀ (e x y : S) (b : WithOne S), Ok F b → e * e = e →
      (e : WithOne S) * (x : WithOne S) ^ (k + 1) * (y : WithOne S) ^ (l + 1) * b =
        e * (y : WithOne S) ^ (l + 1) * (x : WithOne S) ^ (k + 1) * b) →
    ∀ (a x y : S) (b : WithOne S), Ok F b →
      (a : WithOne S) * (x : WithOne S) ^ (k + 1) * (y : WithOne S) ^ (l + 1) * b =
        a * (y : WithOne S) ^ (l + 1) * (x : WithOne S) ^ (k + 1) * b
  -- If `x ^ (k + 1) e b = x ^ (l + 1) e b` for all `x`, all idempotents `e` and all right contexts
  -- `b` allowed by `F`, then the same is true with any element in place of `e`.
  mult_left : ∀ k l : ℕ, (∀ (e x : S) (b : WithOne S), Ok F b → e * e = e →
      (x : WithOne S) ^ (k + 1) * e * b = (x : WithOne S) ^ (l + 1) * e * b) →
    ∀ (x c : S) (b : WithOne S), Ok F b →
      (x : WithOne S) ^ (k + 1) * c * b = (x : WithOne S) ^ (l + 1) * c * b
  -- If `x ^ (k + 1) y ^ (l + 1) e b = y ^ (l + 1) x ^ (k + 1) e b` for all `x`, `y`, all
  -- idempotents `e` and all right contexts `b` allowed by `F`, then the same is true with any
  -- element in place of `e`.
  swap_left : ∀ k l : ℕ, (∀ (e x y : S) (b : WithOne S), Ok F b → e * e = e →
      (x : WithOne S) ^ (k + 1) * (y : WithOne S) ^ (l + 1) * e * b =
        (y : WithOne S) ^ (l + 1) * (x : WithOne S) ^ (k + 1) * e * b) →
    ∀ (x y c : S) (b : WithOne S), Ok F b →
      (x : WithOne S) ^ (k + 1) * (y : WithOne S) ^ (l + 1) * c * b =
        (y : WithOne S) ^ (l + 1) * (x : WithOne S) ^ (k + 1) * c * b

-- If `S` satisfies `LocalGather F` and `u`, `v` have the same value between every idempotent and
-- every right context allowed by `F`, then every letter of `u` is a letter of `v`.
theorem LocalGather.mem_of_mem (h : LocalGather F S) {u v : List ℕ} (huv : EpsSat F S u v) {i : ℕ}
    (hi : i ∈ u) : i ∈ v := by
  by_contra hv
  obtain ⟨e, s, b, he, hs⟩ := h.content
  have h1 := huv.filter h.gather (fun j => decide (j = i)) e he (fun _ => s) b
    (Or.inl WithOne.coe_ne_one)
  have h2 : v.filter (fun j => decide (j = i)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    rintro j hj rfl
    exact hv hj
  have h3 : ∀ j ∈ u.filter (fun j => decide (j = i)), j = i := by
    intro j hj
    simpa using (List.mem_filter.1 hj).2
  rw [h2, ev_eq_pow _ h3, ev_nil, mul_one] at h1
  have h4 : 0 < (u.filter (fun j => decide (j = i))).count i := by
    rw [List.count_pos_iff]
    exact List.mem_filter.2 ⟨hi, by simp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
  rw [hk] at h1
  exact hs k h1

-- Let `S` satisfy `GatherLaw F`. If `u` and `v` have the same value between every idempotent and
-- every right context allowed by `F`, then so have the powers with the exponents `u.count i` and
-- `v.count i`.
private theorem EpsSat.pow (hG : GatherLaw F S) {u v : List ℕ} (h : EpsSat F S u v) (i : ℕ)
    (e x : S) (b : WithOne S) (hb : Ok F b) (he : e * e = e) :
    (e : WithOne S) * (x : WithOne S) ^ u.count i * b = e * (x : WithOne S) ^ v.count i * b := by
  have h1 := h.filter hG (fun j => decide (j = i)) e he (fun _ => x) b hb
  have h2 : ∀ (w : List ℕ), ∀ j ∈ w.filter (fun j => decide (j = i)), j = i := by
    intro w j hj
    simpa using (List.mem_filter.1 hj).2
  rwa [ev_eq_pow _ (h2 u), ev_eq_pow _ (h2 v), List.count_filter (by simp),
    List.count_filter (by simp)] at h1

-- If `GatherLaw F` holds and `i ≠ j`, then before a right context allowed by `F` a word starting
-- with `i` and containing only `i` and `j` has the value of `i` and `j` raised to their respective
-- occurrence counts, in that order.
private theorem GatherLaw.two_letters (hG : GatherLaw F T) (t : ℕ → T) {i j : ℕ} (hij : i ≠ j)
    {w : List ℕ} (hw : ∀ l ∈ w, l = i ∨ l = j) {b : WithOne T} (hb : Ok F b) :
    ev t (i :: w) * b =
      (t i : WithOne T) ^ ((i :: w).count i) * (t j : WithOne T) ^ ((i :: w).count j) * b := by
  have h1 := hG.cons t i w hb
  have h2 : ∀ l ∈ (i :: w).filter (· ≠ i), l = j := by
    intro l hl
    obtain ⟨h3, h4⟩ := List.mem_filter.1 hl
    rcases List.mem_cons.1 h3 with h3 | h3
    · exact absurd h3 (by simpa using h4)
    · exact (hw l h3).resolve_left (by simpa using h4)
  rwa [ev_eq_pow t h2, List.count_filter (by simp [Ne.symm hij])] at h1

private theorem count_eq_pred_add_one {z : ℕ} {w : List ℕ} (hz : z ∈ w) :
    w.count z = w.count z - 1 + 1 :=
  (Nat.sub_one_add_one_eq_of_pos (List.count_pos_iff.2 hz)).symm

-- Let `S` satisfy `LocalGather F`. If `u` and `v` have the same value between every idempotent and
-- every right context allowed by `F`, and `z` is a letter of `u`, then the powers with the
-- exponents `u.count z` and `v.count z` agree between every element of `S` and every such right
-- context.
private theorem LocalGather.pow_eq (h : LocalGather F S) {u v : List ℕ} (huv : EpsSat F S u v)
    {z : ℕ} (hz : z ∈ u) (a c : S) (d : WithOne S) (hd : Ok F d) :
    (a : WithOne S) * (c : WithOne S) ^ u.count z * d = a * (c : WithOne S) ^ v.count z * d := by
  have hz' := h.mem_of_mem huv hz
  rw [count_eq_pred_add_one hz, count_eq_pred_add_one hz']
  refine h.mult _ _ (fun e c d hd he => ?_) a c d hd
  rw [← count_eq_pred_add_one hz, ← count_eq_pred_add_one hz']
  exact huv.pow h.gather z e c d hd he

-- Let `S` satisfy `LocalGather F`. If words with different first letters `x` and `y` have the same
-- value between every idempotent and every right context allowed by `F`, then two powers commute
-- between every element of `S` and every such right context if their exponents are the number of
-- letters `x` in the first word and of letters `y` in the second one.
private theorem LocalGather.swap_eq (h : LocalGather F S) {u v : List ℕ} {x y : ℕ} (hxy : x ≠ y)
    (huv : EpsSat F S (x :: u) (y :: v)) (a c d : S) (f : WithOne S) (hf : Ok F f) :
    (a : WithOne S) * (c : WithOne S) ^ (x :: u).count x * (d : WithOne S) ^ (y :: v).count y * f =
      a * (d : WithOne S) ^ (y :: v).count y * (c : WithOne S) ^ (x :: u).count x * f := by
  have hG := h.gather
  have hx : x ∈ x :: u := List.mem_cons_self
  have hyV : y ∈ y :: v := List.mem_cons_self
  have hy : y ∈ x :: u := h.mem_of_mem huv.symm hyV
  rw [count_eq_pred_add_one hx, count_eq_pred_add_one hyV]
  refine h.swap _ _ (fun e c d f hf he => ?_) a c d f hf
  rw [← count_eq_pred_add_one hx, ← count_eq_pred_add_one hyV]
  have h1 := huv.filter hG (fun j => decide (j = x ∨ j = y)) e he
    (fun j => if j = x then c else d) f hf
  have h2 : ∀ w : List ℕ, ∀ l ∈ w.filter (fun j => decide (j = x ∨ j = y)),
      l = x ∨ l = y := by
    intro w l hl
    simpa using (List.mem_filter.1 hl).2
  have h3 : (x :: u).filter (fun j => decide (j = x ∨ j = y)) =
      x :: u.filter (fun j => decide (j = x ∨ j = y)) := by simp
  have h4 : (y :: v).filter (fun j => decide (j = x ∨ j = y)) =
      y :: v.filter (fun j => decide (j = x ∨ j = y)) := by simp
  rw [h3, h4, mul_assoc, mul_assoc, hG.two_letters _ hxy (h2 u) hf,
    hG.two_letters _ (Ne.symm hxy) (fun l hl => (h2 v l hl).symm) hf, ← h3, ← h4,
    List.count_filter (by simp), List.count_filter (by simp),
    List.count_filter (by simp), List.count_filter (by simp)] at h1
  simp only [ite_true, Ne.symm hxy, ite_false, ← mul_assoc] at h1
  obtain ⟨a, ha⟩ := exists_coe_mul e ((c : WithOne S) ^ (x :: u).count x)
  obtain ⟨a', ha'⟩ := exists_coe_mul e ((d : WithOne S) ^ (y :: v).count y)
  rw [ha, ← h.pow_eq huv hy a d f hf, ← ha, h1, ha', ← h.pow_eq huv hx a' c f hf]

private theorem LocalGather.pow_eq_of_follows (h : LocalGather F S) (hT : Follows 3 S T)
    {u v : List ℕ} (huv : EpsSat F S u v) {z : ℕ} (hz : z ∈ u) (a c : T) (d : WithOne T)
    (hd : Ok F d) :
    (a : WithOne T) * (c : WithOne T) ^ u.count z * d = a * (c : WithOne T) ^ v.count z * d := by
  have hS : CSat F S (0 :: List.replicate (u.count z) 1) (0 :: List.replicate (v.count z) 1) := by
    intro x b hb
    simpa using h.pow_eq huv hz (x 0) (x 1) b hb
  have := Follows.csat hT (N := 2) (by simp [List.mem_replicate]) (by simp [List.mem_replicate]) hS
    (fun i => if i = 0 then a else c) d hd
  simpa using this

private theorem LocalGather.swap_eq_of_follows (h : LocalGather F S) (hT : Follows 4 S T)
    {u v : List ℕ} {x y : ℕ} (hxy : x ≠ y) (huv : EpsSat F S (x :: u) (y :: v)) (a c d : T)
    (f : WithOne T) (hf : Ok F f) :
    (a : WithOne T) * (c : WithOne T) ^ (x :: u).count x * (d : WithOne T) ^ (y :: v).count y * f =
      a * (d : WithOne T) ^ (y :: v).count y * (c : WithOne T) ^ (x :: u).count x * f := by
  have hS : CSat F S
      (0 :: List.replicate ((x :: u).count x) 1 ++ List.replicate ((y :: v).count y) 2)
      (0 :: List.replicate ((y :: v).count y) 2 ++ List.replicate ((x :: u).count x) 1) := by
    intro z b hb
    simpa only [List.cons_append, ev_cons, ev_append, ev_replicate, ← mul_assoc] using
      h.swap_eq hxy huv (z 0) (z 1) (z 2) b hb
  have hl : ∀ m n : ℕ, ∀ i ∈ 0 :: List.replicate m 1 ++ List.replicate n 2, i < 3 := by
    intro m n i hi
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hi
    omega
  have hl' : ∀ m n : ℕ, ∀ i ∈ 0 :: List.replicate m 2 ++ List.replicate n 1, i < 3 := by
    intro m n i hi
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hi
    omega
  have := Follows.csat hT (N := 3) (hl _ _) (hl' _ _) hS
    (fun i => match i with | 0 => a | 1 => c | _ => d) f hf
  simpa only [List.cons_append, ev_cons, ev_append, ev_replicate, ← mul_assoc] using this

-- Leaving out a letter that occurs in `w` makes `w` shorter.
private theorem filter_filter_ne_length_lt {x : ℕ} {w : List ℕ} (hx : x ∈ w) :
    (w.filter (· ≠ x)).length < w.length := by
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨x, hx, by simp⟩

-- Let `S` satisfy `LocalGather F`, and let `T` satisfy the identities of `S` in four letters. Two
-- words with the same value between every idempotent of `S` and every right context allowed by `F`
-- also have the same value between every element of `T` and every such right context.
private theorem LocalGather.main (h : LocalGather F S) (hT : Follows 4 S T) :
    ∀ (n : ℕ) (u v : List ℕ), u.length + v.length ≤ n → EpsSat F S u v →
      ∀ (t : ℕ → T) (p : T) (b : WithOne T), Ok F b →
        (p : WithOne T) * ev t u * b = p * ev t v * b := by
  have hG := h.gather
  have hGT := hG.of_follows (Follows.mono (by omega) hT)
  intro n
  induction n with
  | zero =>
    intro u v hn _ t p b _
    have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
    have hv : v = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hu, hv]
  | succ n ih =>
    intro u v hn huv t p b hb
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons y v => exact absurd (h.mem_of_mem huv.symm (List.mem_cons_self)) List.not_mem_nil
    | cons x u =>
      cases v with
      | nil => exact absurd (h.mem_of_mem huv (List.mem_cons_self)) List.not_mem_nil
      | cons y v =>
        -- drop one letter
        have hdrop : ∀ z : ℕ, z ∈ x :: u → ∀ q : T,
            (q : WithOne T) * ev t ((x :: u).filter (· ≠ z)) * b =
              q * ev t ((y :: v).filter (· ≠ z)) * b := by
          intro z hz q
          refine ih _ _ ?_ (huv.filter hG fun j => decide (j ≠ z)) t q b hb
          have h1 := filter_filter_ne_length_lt hz
          have h2 := List.length_filter_le (fun j => decide (j ≠ z)) (y :: v)
          omega
        -- gather the first letter
        have hgather : ∀ (z : ℕ) (w : List ℕ) (q : T), (q : WithOne T) * ev t (z :: w) * b =
            q * (t z : WithOne T) ^ ((z :: w).count z) * ev t ((z :: w).filter (· ≠ z)) * b := by
          intro z w q
          rw [mul_assoc, hGT.cons t z w hb]
          simp only [mul_assoc]
        have hx : x ∈ x :: u := List.mem_cons_self
        have hyV : y ∈ y :: v := List.mem_cons_self
        have hy : y ∈ x :: u := h.mem_of_mem huv.symm hyV
        rw [hgather x u p, hgather y v p]
        obtain ⟨q, hq⟩ := exists_coe_mul p ((t x : WithOne T) ^ (x :: u).count x)
        rw [hq, hdrop x hx q, ← hq]
        by_cases hxy : x = y
        · subst hxy
          rw [mul_assoc _ _ b, mul_assoc _ _ b,
            h.pow_eq_of_follows (Follows.mono (by omega) hT) huv hx p (t x) _ (hb.mul_left _)]
        · obtain ⟨r, hr⟩ := exists_coe_mul p ((t y : WithOne T) ^ (y :: v).count y)
          rw [hr, ← hdrop y hy r, ← hr]
          have hV : (y :: v).filter (· ≠ x) = y :: v.filter (· ≠ x) := by simp [Ne.symm hxy]
          have hU : (x :: u).filter (· ≠ y) = x :: u.filter (· ≠ y) := by simp [hxy]
          have cV : (y :: v.filter (· ≠ x)).count y = (y :: v).count y := by
            rw [← hV, List.count_filter (by simp [Ne.symm hxy])]
          have cU : (x :: u.filter (· ≠ y)).count x = (x :: u).count x := by
            rw [← hU, List.count_filter (by simp [hxy])]
          rw [hV, hU, hq, hgather y _ q, hr, hgather x _ r, cV, cU, ← hV, ← hU, ← hq, ← hr]
          obtain ⟨q', hq'⟩ := exists_coe_mul q ((t y : WithOne T) ^ (y :: v).count y)
          have hW : EpsSat F S (((x :: u).filter (· ≠ y)).filter (· ≠ x))
              (((y :: v).filter (· ≠ x)).filter (· ≠ y)) := by
            rw [List.filter_comm]
            exact (huv.filter hG _).filter hG _
          have hlen : (((x :: u).filter (· ≠ y)).filter (· ≠ x)).length +
              (((y :: v).filter (· ≠ x)).filter (· ≠ y)).length ≤ n := by
            have h1 := (List.length_filter_le (· ≠ x) ((x :: u).filter (· ≠ y))).trans_lt
              (filter_filter_ne_length_lt hy)
            have h2 := (List.length_filter_le (· ≠ y) ((y :: v).filter (· ≠ x))).trans
              (List.length_filter_le (· ≠ x) (y :: v))
            omega
          have h1 := ih _ _ hlen hW t q' b hb
          rw [← hq', ← hq] at h1
          rw [← h1, mul_assoc _ _ b,
            h.swap_eq_of_follows hT hxy huv p (t x) (t y) _ (hb.mul_left _), ← mul_assoc]

-- Let `S` satisfy `LocalGather F`, let `T` satisfy the identities of `S` in four letters, and let
-- `x u` and `x v` have the same value between every idempotent of `S` and every right context
-- allowed by `F`. Then before such a right context `x u` has the value in `T` of the power of `x`
-- with the exponent `(x :: u).count x` times `x v` without `x`.
private theorem LocalGather.cons_eq (h : LocalGather F S) (hT : Follows 4 S T) {x : ℕ}
    {u v : List ℕ} (huv : EpsSat F S (x :: u) (x :: v)) (t : ℕ → T) {b : WithOne T} (hb : Ok F b) :
    ev t (x :: u) * b =
      (t x : WithOne T) ^ (x :: u).count x * ev t ((x :: v).filter (· ≠ x)) * b := by
  have hGT := h.gather.of_follows (Follows.mono (by omega) hT)
  rw [hGT.cons t x u hb]
  have hx : x ∈ x :: u := List.mem_cons_self
  obtain ⟨p, hp⟩ : ∃ p : T, (t x : WithOne T) ^ (x :: u).count x = p := by
    rw [count_eq_pred_add_one hx, pow_succ']
    exact exists_coe_mul _ _
  rw [hp]
  exact h.main hT _ _ _ le_rfl (huv.filter h.gather _) t p b hb

-- The same for words `x u` and `y v` with `x ≠ y`: before a right context allowed by `F`, the value
-- of `x u` in `T` is a power of `x` times a power of `y` times `y v` without `x` and `y`. The
-- exponents are the number of letters `x` in `x u` and of letters `y` in `y v`.
private theorem LocalGather.cons_cons_eq (h : LocalGather F S) (hT : Follows 4 S T) {x y : ℕ}
    (hxy : x ≠ y) {u v : List ℕ} (huv : EpsSat F S (x :: u) (y :: v)) (t : ℕ → T) {b : WithOne T}
    (hb : Ok F b) :
    ev t (x :: u) * b =
      (t x : WithOne T) ^ (x :: u).count x * (t y : WithOne T) ^ (y :: v).count y *
        ev t (((y :: v).filter (· ≠ x)).filter (· ≠ y)) * b := by
  have hGT := h.gather.of_follows (Follows.mono (by omega) hT)
  rw [hGT.cons t x u hb]
  have hx : x ∈ x :: u := List.mem_cons_self
  obtain ⟨p, hp⟩ : ∃ p : T, (t x : WithOne T) ^ (x :: u).count x = p := by
    rw [count_eq_pred_add_one hx, pow_succ']
    exact exists_coe_mul _ _
  have hV : (y :: v).filter (· ≠ x) = y :: v.filter (· ≠ x) := by simp [Ne.symm hxy]
  have cV : (y :: v.filter (· ≠ x)).count y = (y :: v).count y := by
    rw [← hV, List.count_filter (by simp [Ne.symm hxy])]
  rw [hp, h.main hT _ _ _ le_rfl (huv.filter h.gather fun j => decide (j ≠ x)) t p b hb, hV,
    mul_assoc, hGT.cons t y _ hb, cV]
  simp only [mul_assoc]

-- Under the same conditions the values of `x u` and `y v` in `T`, before a right context allowed by
-- `F`, are products of the same three factors, the first two of them in different orders.
private theorem LocalGather.cons_cons_pair (h : LocalGather F S) (hT : Follows 4 S T) {x y : ℕ}
    (hxy : x ≠ y) {u v : List ℕ} (huv : EpsSat F S (x :: u) (y :: v)) (t : ℕ → T) {b : WithOne T}
    (hb : Ok F b) :
    ev t (x :: u) * b =
      (t x : WithOne T) ^ (x :: u).count x * (t y : WithOne T) ^ (y :: v).count y *
        ev t (((x :: u).filter (· ≠ y)).filter (· ≠ x)) * b ∧
    ev t (y :: v) * b =
      (t y : WithOne T) ^ (y :: v).count y * (t x : WithOne T) ^ (x :: u).count x *
        ev t (((x :: u).filter (· ≠ y)).filter (· ≠ x)) * b := by
  refine ⟨?_, h.cons_cons_eq hT (Ne.symm hxy) huv.symm t hb⟩
  rw [h.cons_cons_eq hT hxy huv t hb]
  have hx : x ∈ x :: u := List.mem_cons_self
  obtain ⟨p, hp⟩ : ∃ p : T, (t x : WithOne T) ^ (x :: u).count x *
      (t y : WithOne T) ^ (y :: v).count y = p := by
    rw [count_eq_pred_add_one hx, pow_succ', mul_assoc]
    exact exists_coe_mul _ _
  have hW : EpsSat F S (((x :: u).filter (· ≠ y)).filter (· ≠ x))
      (((y :: v).filter (· ≠ x)).filter (· ≠ y)) := by
    rw [List.filter_comm]
    exact (huv.filter h.gather _).filter h.gather _
  rw [hp, h.main hT _ _ _ le_rfl hW t p b hb]

-- If `S` satisfies `LocalGather F` and `T` satisfies the identities of `S` in four letters, then
-- words with the same value in `S` before every right context allowed by `F` also have the same
-- value in `T` before every right context allowed by `F`.
theorem LocalGather.csat (h : LocalGather F S) (hT : Follows 4 S T) {u v : List ℕ}
    (huv : CSat F S u v) : CSat F T u v := by
  have hS : Follows 4 S S := Follows.refl 4 S
  have hE := huv.epsSat
  cases u with
  | nil =>
    cases v with
    | nil => exact fun _ _ _ => rfl
    | cons y v => exact absurd (h.mem_of_mem hE.symm (List.mem_cons_self)) List.not_mem_nil
  | cons x u =>
    cases v with
    | nil => exact absurd (h.mem_of_mem hE (List.mem_cons_self)) List.not_mem_nil
    | cons y v =>
      have hx : x ∈ x :: u := List.mem_cons_self
      have hxV : x ∈ y :: v := h.mem_of_mem hE hx
      have hyV : y ∈ y :: v := List.mem_cons_self
      intro t b hb
      by_cases hxy : x = y
      · subst hxy
        have hrefl : EpsSat F S (x :: v) (x :: v) := fun _ _ _ _ _ => rfl
        rw [h.cons_eq hT hE t hb, h.cons_eq hT hrefl t hb]
        by_cases hW : (x :: v).filter (· ≠ x) = []
        · -- only the letter `x`
          have hS1 : CSat F S (List.replicate ((x :: u).count x) 0)
              (List.replicate ((x :: v).count x) 0) := by
            intro z c hc
            have h1 := huv (fun _ => z 0) c hc
            rw [h.cons_eq hS hE _ hc, h.cons_eq hS hrefl _ hc, hW] at h1
            simpa using h1
          have h2 := Follows.csat hT (N := 3) (by simp [List.mem_replicate])
            (by simp [List.mem_replicate]) hS1 (fun _ => t x) b hb
          rw [hW]
          simpa using h2
        · obtain ⟨c, hc⟩ := exists_ev_eq t hW
          have hS1 : CSat F S (List.replicate ((x :: u).count x) 0 ++ [1])
              (List.replicate ((x :: v).count x) 0 ++ [1]) := by
            intro z d hd
            have h3 := h.mult_left ((x :: u).count x - 1) ((x :: v).count x - 1) (by
              intro e s d hd he
              rw [← count_eq_pred_add_one hx, ← count_eq_pred_add_one hxV]
              have h1 := huv (fun i => if i = x then s else e) d hd
              have h4 : ev (fun i => if i = x then s else e) ((x :: v).filter (· ≠ x)) = e :=
                ev_of_idem he hW fun i hi => by
                  have := (List.mem_filter.1 hi).2
                  simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
                    decide_eq_false_iff_not] at this
                  simp [this]
              rw [h.cons_eq hS hE _ hd, h.cons_eq hS hrefl _ hd, h4] at h1
              simpa using h1) (z 0) (z 1) d hd
            rw [← count_eq_pred_add_one hx, ← count_eq_pred_add_one hxV] at h3
            simpa using h3
          have h2 := Follows.csat hT (N := 3) (by simp [List.mem_replicate])
            (by simp [List.mem_replicate]) hS1 (fun i => if i = 0 then t x else c) b hb
          rw [hc]
          simpa using h2
      · obtain ⟨h1, h2⟩ := h.cons_cons_pair hT hxy hE t hb
        rw [h1, h2]
        by_cases hW : ((x :: u).filter (· ≠ y)).filter (· ≠ x) = []
        · -- only the letters `x` and `y`
          have hS1 : CSat F S
              (List.replicate ((x :: u).count x) 0 ++ List.replicate ((y :: v).count y) 1)
              (List.replicate ((y :: v).count y) 1 ++ List.replicate ((x :: u).count x) 0) := by
            intro z c hc
            obtain ⟨h3, h4⟩ := h.cons_cons_pair hS hxy hE (fun i => if i = x then z 0 else z 1) hc
            have h5 := huv (fun i => if i = x then z 0 else z 1) c hc
            rw [h3, h4, hW] at h5
            simpa [Ne.symm hxy, mul_assoc] using h5
          have h3 := Follows.csat hT (N := 3) (by simp [List.mem_replicate])
            (by simp [List.mem_replicate]) hS1 (fun i => if i = 0 then t x else t y) b hb
          rw [hW]
          simpa [mul_assoc] using h3
        · obtain ⟨c, hc⟩ := exists_ev_eq t hW
          have hS1 : CSat F S
              (List.replicate ((x :: u).count x) 0 ++ List.replicate ((y :: v).count y) 1 ++ [2])
              (List.replicate ((y :: v).count y) 1 ++
                List.replicate ((x :: u).count x) 0 ++ [2]) := by
            intro z d hd
            have h3 := h.swap_left ((x :: u).count x - 1) ((y :: v).count y - 1) (by
              intro e r s d hd he
              rw [← count_eq_pred_add_one hx, ← count_eq_pred_add_one hyV]
              obtain ⟨h3, h4⟩ := h.cons_cons_pair hS hxy hE
                (fun i => if i = x then r else if i = y then s else e) hd
              have h5 := huv (fun i => if i = x then r else if i = y then s else e) d hd
              have h6 : ev (fun i => if i = x then r else if i = y then s else e)
                  (((x :: u).filter (· ≠ y)).filter (· ≠ x)) = e :=
                ev_of_idem he hW fun i hi => by
                  obtain ⟨h7, h8⟩ := List.mem_filter.1 hi
                  have h9 := (List.mem_filter.1 h7).2
                  simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
                    decide_eq_false_iff_not] at h8 h9
                  simp [h8, h9]
              rw [h3, h4, h6] at h5
              simpa [Ne.symm hxy, mul_assoc] using h5) (z 0) (z 1) (z 2) d hd
            rw [← count_eq_pred_add_one hx, ← count_eq_pred_add_one hyV] at h3
            simpa [mul_assoc] using h3
          have h3 := Follows.csat hT (N := 3) (by simp [List.mem_replicate])
            (by simp [List.mem_replicate]) hS1
            (fun i => match i with | 0 => t x | 1 => t y | _ => c) b hb
          rw [hc]
          simpa [mul_assoc] using h3

-- A semigroup that satisfies `LocalGather True` has a basis of identities in few letters.
theorem LocalGather.fewLetterBased (h : LocalGather True S) : FewLetterBased S :=
  ⟨4, fun _ _ hT _ _ huv => csat_true_iff.1 (h.csat hT (csat_true_iff.2 huv))⟩

end MathlibExt.Algebra.SemigroupIdentities.Internal
