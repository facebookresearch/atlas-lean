/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.CountingRegular
import CSLibExt.Computability.Languages.Finite
import CSLibExt.Computability.Languages.RegularHomImage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# The alphabet of a counting-regular witness

A language over a finite alphabet with a regular counting witness admits a regular witness
on just one more letter than the original alphabet.
-/

public section

set_option autoImplicit false

namespace Cslib.Language

variable {A B X : Type*}

private theorem fiber_finite [Finite A] (L : Language A) (n : ℕ) : (lengthFiber L n).Finite :=
  (List.finite_length_eq A n).subset fun _ h => h.2

private theorem fiber_bound [Fintype A] [Finite B] {L : Language A} {V : Language B}
    (h : ∀ n, countAtLength L n = countAtLength V n) (n : ℕ) :
    Nat.card (lengthFiber V n) ≤ Fintype.card A ^ n := by
  have e : (lengthFiber L n).ncard = (lengthFiber V n).ncard := by
    apply ENat.natCast_inj.mp
    rw [(fiber_finite L n).cast_ncard_eq, (fiber_finite V n).cast_ncard_eq]
    exact h n
  let f : lengthFiber L n → List.Vector A n := fun w => ⟨w.val, w.property.2⟩
  rw [Nat.card_coe_set_eq, ← e, ← Nat.card_coe_set_eq, ← card_vector, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f fun _ _ he =>
    Subtype.ext (congrArg (fun w : List.Vector A n => w.val) he)

private def pieces (V : Language B) : Language B := {w | ∃ u v, u ++ w ++ v ∈ V}

-- Fix one surrounding context per transition function of the recognizing DFA.
-- This bounds the number of different blocks even when the block itself is not accepted.
private theorem pieces_bound [Finite B] (V : Language B) (hV : V.IsRegular) (k : ℕ)
    (h : ∀ n, Nat.card (lengthFiber V n) ≤ k ^ n) :
    ∃ c : ℕ, ∀ n, Nat.card (lengthFiber (pieces V) n) ≤ c * k ^ n := by
  classical
  obtain ⟨σ, _, D, rfl⟩ := hV
  let fits (f : σ → σ) (u v : List B) := D.evalFrom (f (D.eval u)) v ∈ D.accept
  have ex (f : σ → σ) : ∃ u v, (∃ a b, fits f a b) → fits f u v := by
    by_cases h : ∃ a b, fits f a b
    · obtain ⟨u, v, h⟩ := h
      exact ⟨u, v, fun _ => h⟩
    · exact ⟨[], [], fun hh => False.elim (h hh)⟩
  choose left right ok using ex
  let profile (w : List B) (q : σ) := D.evalFrom q w
  have fits_iff (x u v : List B) : fits (profile x) u v ↔ u ++ x ++ v ∈ D.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    rfl
  let extra (f : σ → σ) := (left f).length + (right f).length
  refine ⟨∑ f : σ → σ, k ^ extra f, fun n => ?_⟩
  let target (f : σ → σ) := ↥(lengthFiber D.accepts (extra f + n))
  let finiteTarget (f : σ → σ) : Finite (target f) := (fiber_finite _ _).to_subtype
  let send (x : lengthFiber (pieces D.accepts) n) : Σ f, target f :=
    ⟨profile x.val, ⟨left (profile x.val) ++ x.val ++ right (profile x.val), by
      refine ⟨(fits_iff ..).mp (ok _ ?_), ?_⟩
      · obtain ⟨u, v, h⟩ := x.property.1
        exact ⟨u, v, (fits_iff ..).mpr h⟩
      · simp only [List.length_append, x.property.2, extra]
        omega⟩⟩
  have hinj : Function.Injective send := by
    intro x y hxy
    have he : profile x.val = profile y.val := congrArg Sigma.fst hxy
    have ht := congrArg (fun p : Σ f, target f => p.2.val) hxy
    change left (profile x.val) ++ x.val ++ right (profile x.val) =
      left (profile y.val) ++ y.val ++ right (profile y.val) at ht
    rw [he] at ht
    exact Subtype.ext (List.append_cancel_left (List.append_cancel_right ht))
  refine (Nat.card_le_card_of_injective send hinj).trans ?_
  rw [Nat.card_sigma, Finset.sum_mul]
  exact Finset.sum_le_sum fun f _ => by rw [← pow_add]; exact h _

private theorem spare_letter (k n : ℕ) : (n + 1) * k ^ n ≤ (k + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_mul, one_mul, pow_succ (k + 1) (n + 1), Nat.mul_add, mul_one]
    apply Nat.add_le_add _ (Nat.pow_le_pow_left (Nat.le_succ k) (n + 1))
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right k ih

private def book (V : Language B) (b : ℕ) : Language B :=
  {w | w.length < 2 * b ∧ (w ∈ V ∨ b ≤ w.length ∧ w ∈ pieces V)}

private theorem book_finite [Finite B] (V : Language B) (b : ℕ) : Set.Finite (book V b) :=
  (List.finite_length_le B (2 * b)).subset fun _ h => Nat.le_of_lt h.1

-- For long blocks the extra letter absorbs the fixed factor c from `pieces_bound`.
-- Below the cutoff only complete accepted words need codewords; these already fit.
private theorem book_bound [Finite B] (V : Language B) (hV : V.IsRegular) (k : ℕ)
    (h : ∀ n, Nat.card (lengthFiber V n) ≤ k ^ n) :
    ∃ b : ℕ, 0 < b ∧ ∀ n, Nat.card (lengthFiber (book V b) n) ≤ (k + 1) ^ n := by
  obtain ⟨c, hc⟩ := pieces_bound V hV k h
  let b := c * k + 1
  refine ⟨b, by omega, fun n => ?_⟩
  rw [Nat.card_coe_set_eq]
  by_cases hn : n < b
  · refine (Set.ncard_le_ncard (t := lengthFiber V n) ?_ (fiber_finite _ _)).trans ?_
    · rintro w ⟨⟨_, hw | ⟨h, _⟩⟩, he⟩
      · exact ⟨hw, he⟩
      · omega
    · rw [← Nat.card_coe_set_eq]
      exact (h n).trans (Nat.pow_le_pow_left (Nat.le_succ k) n)
  · refine (Set.ncard_le_ncard (t := lengthFiber (pieces V) n) ?_ (fiber_finite _ _)).trans ?_
    · rintro w ⟨⟨_, hw | ⟨_, hw⟩⟩, he⟩
      · exact ⟨⟨[], [], by simpa using hw⟩, he⟩
      · exact ⟨hw, he⟩
    · rw [← Nat.card_coe_set_eq]
      refine (hc n).trans ?_
      cases n with
      | zero => omega
      | succ n =>
        rw [pow_succ', ← mul_assoc]
        exact (Nat.mul_le_mul_right _ (show c * k ≤ n + 1 by omega)).trans (spare_letter k n)

private theorem encode_book [Finite B] (W : Set (List B)) (k : ℕ)
    (h : ∀ n, Nat.card (lengthFiber W n) ≤ k ^ n) :
    ∃ f : W → List (Fin k), Function.Injective f ∧ ∀ w, (f w).length = w.val.length := by
  classical
  have ex (n : ℕ) : Nonempty (lengthFiber W n ↪ List.Vector (Fin k) n) := by
    let _ := (fiber_finite W n).fintype
    apply Function.Embedding.nonempty_of_card_le
    rw [card_vector, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact h n
  let enc (n : ℕ) := (ex n).some
  let f (w : W) := (enc w.val.length ⟨w.val, w.property, rfl⟩).val
  have len (w : W) : (f w).length = w.val.length := (enc _ _).property
  refine ⟨f, ?_, len⟩
  intro x y he
  have hx : x.val.length = y.val.length :=
    (len x).symm.trans ((congrArg List.length he).trans (len y))
  have aux (w : W) (n) (hw : w.val.length = n) : f w = (enc n ⟨w.val, w.property, hw⟩).val := by
    subst n; rfl
  rw [aux x _ hx, aux y _ rfl] at he
  exact Subtype.ext (congrArg (fun z : lengthFiber W y.val.length => z.val)
    ((enc _).injective (Subtype.ext he)))

-- All nonfinal blocks have length b. The last has length in [b, 2b),
-- except that a whole short word is coded by one block, even when empty.
private def long (m : X → ℕ) (b : ℕ) : List X → Prop
  | [] => False
  | x :: xs => (xs = [] ∧ b ≤ m x) ∨ (m x = b ∧ long m b xs)

private def normal (m : X → ℕ) (b : ℕ) : Language X :=
  {xs | xs.length = 1 ∨ long m b xs}

private theorem normal_regular [Finite X] (m : X → ℕ) (b : ℕ) : (normal m b).IsRegular := by
  classical
  let D : DFA X (Prop × Prop) :=
    ⟨fun q x => (False, (q.1 ∧ b ≤ m x) ∨ (m x = b ∧ q.2)), (True, False), {q | q.2}⟩
  have he (xs : List X) : D.eval xs.reverse = (xs = [], long m b xs) := by
    induction xs with
    | nil => simp [D, DFA.eval, long]
    | cons x xs ih =>
      rw [List.reverse_cons, DFA.eval_append_singleton, ih]
      simp [D, long]
  have hl : Language.IsRegular {xs | long m b xs} := by
    apply Language.isRegular_reverse_iff.mp
    refine ⟨_, inferInstance, D, ?_⟩
    ext xs
    change (D.eval xs).2 ↔ long m b xs.reverse
    have h := he xs.reverse
    rw [List.reverse_reverse] at h
    rw [h]
  have hs : Language.IsRegular {xs : List X | xs.length = 1} :=
    IsRegular.of_finite (List.finite_length_eq X 1)
  exact hs.add hl

private theorem long_length {f : X → List B} {m : X → ℕ} {b : ℕ} (hf : ∀ x, (f x).length = m x)
    {xs} (h : long m b xs) : b ≤ (xs.flatMap f).length := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    rw [List.flatMap_cons, List.length_append, hf]
    rw [long] at h
    omega

private theorem normal_inj {f : X → List B} {m : X → ℕ} {b : ℕ} (hf : ∀ x, (f x).length = m x)
    (hf' : Function.Injective f) (hm : ∀ x, m x < 2 * b) :
    Set.InjOn (List.flatMap f) (normal m b) := by
  have cut (x : X) (xs : List X) (h : x :: xs ∈ normal m b) (hne : xs ≠ []) :
      m x = b ∧ long m b xs := by
    change (x :: xs).length = 1 ∨ long m b (x :: xs) at h
    simpa [long, hne] using h
  have large (x : X) (xs : List X) (h : x :: xs ∈ normal m b) (hne : xs ≠ []) :
      2 * b ≤ ((x :: xs).flatMap f).length := by
    obtain ⟨he, hl⟩ := cut x xs h hne
    rw [List.flatMap_cons, List.length_append, hf, he]
    have := long_length hf hl
    omega
  intro xs hx ys hy he
  induction xs generalizing ys with
  | nil => simp [normal, long] at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp [normal, long] at hy
    | cons y ys =>
      by_cases hxs : xs = []
      · subst xs
        by_cases hys : ys = []
        · subst ys
          simpa [hf'.eq_iff] using he
        · have h := large y ys hy hys
          rw [← he, List.flatMap_singleton, hf] at h
          exact False.elim (not_lt.mpr h (hm x))
      by_cases hys : ys = []
      · subst ys
        have h := large x xs hx hxs
        rw [he, List.flatMap_singleton, hf] at h
        exact False.elim (not_lt.mpr h (hm y))
      obtain ⟨ex, hx'⟩ := cut x xs hx hxs
      obtain ⟨ey, hy'⟩ := cut y ys hy hys
      rw [List.flatMap_cons, List.flatMap_cons] at he
      obtain ⟨hxy, htail⟩ := List.append_inj he (by rw [hf, hf, ex, ey])
      exact congrArg₂ List.cons (hf' hxy) (ih (Or.inr hx') (Or.inr hy') htail)

private abbrev Block (V : Language B) (b : ℕ) := {w : List B // w ∈ book V b}

private def size {V : Language B} {b : ℕ} (x : Block V b) := x.val.length

private theorem segment {V : Language B} {b : ℕ} (hb : 0 < b) (w : List B) (hw : w ∈ pieces V)
    (h : b ≤ w.length) : ∃ xs : List (Block V b), long size b xs ∧ xs.flatMap Subtype.val = w := by
  by_cases he : w.length < 2 * b
  · exact ⟨[⟨w, he, Or.inr ⟨h, hw⟩⟩], Or.inl ⟨rfl, h⟩, List.append_nil w⟩
  · have hl : (w.take b).length = b := by simp [Nat.min_eq_left h]
    obtain ⟨u, v, hv⟩ := hw
    have h1 : w.take b ∈ pieces V :=
      ⟨u, w.drop b ++ v, by
        rw [← List.append_assoc, List.append_assoc u, List.take_append_drop]
        exact hv⟩
    have h2 : w.drop b ∈ pieces V :=
      ⟨u ++ w.take b, v, by simpa [List.append_assoc] using hv⟩
    have h3 : b ≤ (w.drop b).length := by rw [List.length_drop]; omega
    obtain ⟨xs, hs, heq⟩ := segment hb (w.drop b) h2 h3
    let x : Block V b := ⟨w.take b, by omega, Or.inr ⟨hl.ge, h1⟩⟩
    refine ⟨x :: xs, Or.inr ⟨hl, hs⟩, ?_⟩
    rw [List.flatMap_cons, heq]
    exact List.take_append_drop b w
termination_by w.length
decreasing_by rw [List.length_drop]; omega

private def blocked (V : Language B) (b : ℕ) : Language (Block V b) :=
  normal size b ⊓ V.preimage (Language.Hom.lift Subtype.val)

private theorem reassemble {V : Language B} {b : ℕ} (hb : 0 < b) :
    List.flatMap Subtype.val '' (blocked V b) = V := by
  ext w
  constructor
  · rintro ⟨xs, h, rfl⟩
    exact h.2
  · intro hw
    change w ∈ V at hw
    by_cases h : b ≤ w.length
    · have mem : w ∈ pieces V := ⟨[], [], by simpa using hw⟩
      obtain ⟨xs, hxs, rfl⟩ := segment hb w mem h
      exact ⟨xs, ⟨Or.inr hxs, hw⟩, rfl⟩
    · let x : Block V b := ⟨w, by omega, Or.inl hw⟩
      refine ⟨[x], ⟨Or.inl rfl, ?_⟩, List.append_nil w⟩
      change w ++ [] ∈ V
      rwa [List.append_nil]

private theorem encoded_fibers {L : Language X} {V : Language B} {f : X → List B}
    (m : X → ℕ) (hf : ∀ x, (f x).length = m x) (hi : Set.InjOn (List.flatMap f) L)
    (he : List.flatMap f '' L = V) (n : ℕ) :
    countAtLength V n = {xs : List X | xs ∈ L ∧ (xs.map m).sum = n}.encard := by
  let T := {xs : List X | xs ∈ L ∧ (xs.map m).sum = n}
  have h : lengthFiber V n = List.flatMap f '' T := by
    rw [← he]
    ext w
    constructor
    · rintro ⟨⟨xs, hx, rfl⟩, hn⟩
      exact ⟨xs, ⟨hx, by simpa [List.length_flatMap, hf] using hn⟩, rfl⟩
    · rintro ⟨xs, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨xs, hx, rfl⟩, by simpa [List.length_flatMap, hf] using hn⟩
  rw [countAtLength, h, (hi.mono (show T ⊆ L from fun _ h => h.1)).encard_image]

/-- A counting-regular language over a finite alphabet of size $k$ has a regular witness over
an alphabet of size $k+1$, with the same number of words at each length. -/
theorem IsCountingRegular.exists_regular_succ [Fintype A] {L : Language A}
    (h : IsCountingRegular L) : ∃ W : Language (Fin (Fintype.card A + 1)),
      W.IsRegular ∧ ∀ n, countAtLength L n = countAtLength W n := by
  obtain ⟨k, V, hV, he⟩ := h
  obtain ⟨b, hb, hbook⟩ := book_bound V hV _ (fiber_bound he)
  let _ : Finite (Block V b) := (book_finite V b).to_subtype
  obtain ⟨f, hi, hf⟩ := encode_book (book V b) _ hbook
  have hm (x : Block V b) : size x < 2 * b := x.property.1
  have hsub : @Set.Subset (List (Block V b)) (blocked V b) (normal size b) := fun _ hw => hw.1
  have hreg : (blocked V b).IsRegular :=
    (normal_regular _ _).inf (IsRegular.preimage _ hV)
  let g : Block V b → List (Fin (Fintype.card A + 1)) := f
  have hg : ∀ x, (g x).length = size x := hf
  have hu : ∀ x : Block V b, x.val.length = size x := fun _ => rfl
  refine ⟨List.flatMap g '' blocked V b, ?_, fun n => ?_⟩
  · have hmap : List.flatMap g = (fun w => (w.map g).flatten) := funext fun _ => List.flatMap_def
    rw [hmap]
    exact IsRegular.homImage hreg g
  · exact (he n).trans ((encoded_fibers size hu ((normal_inj hu Subtype.val_injective hm).mono hsub)
      (reassemble hb) n).trans
        (encoded_fibers size hg ((normal_inj hg hi hm).mono hsub) rfl n).symm)

end Cslib.Language
