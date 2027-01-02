/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Multiplication tables coded by natural numbers

The elements of a finite semigroup are numbered `1, …, n`. For `n < 8` its multiplication table is
stored in the octal digits of a natural number, with the digit `0` for an unknown product. The
functions here are written so that the kernel evaluates them quickly.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

/-! ### Bounded quantifiers

`allN p n` is `Nat.all n fun i _ => p (i + 1)`. The checkers need a definition of their own: the
core library does not expose the bodies of `Nat.all` and `Nat.any`, so `decide +kernel` cannot
evaluate them in a module. The recursor is also faster: where the bodies are visible, the kernel
took 188 s with them and 137 s with `allN` for the tables of order five. -/

-- Whether `p i` holds for `i = 1, …, n`.
def allN (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i r => p (Nat.succ i) && r) n

-- Whether `p i` holds for some `i` with `1 ≤ i ≤ n`.
def anyN (p : ℕ → Bool) (n : ℕ) : Bool := !allN (fun i => !p i) n

-- `allN p n` is true if and only if `p i` holds for `i = 1, …, n`.
theorem allN_iff {p : ℕ → Bool} {n : ℕ} :
    allN p n = true ↔ ∀ i, 1 ≤ i → i ≤ n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩
  | succ n ih =>
    have e : allN p (n + 1) = (p (n + 1) && allN p n) := rfl
    rw [e, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi hi'
      by_cases h3 : i = n + 1
      · rw [h3, h1]
      · exact h2 i hi (by omega)
    · exact fun h => ⟨h (n + 1) (by omega) le_rfl, fun i hi hi' => h i hi (by omega)⟩

-- `anyN p n` is true if and only if `p i` holds for some `i` with `1 ≤ i ≤ n`.
theorem anyN_iff {p : ℕ → Bool} {n : ℕ} :
    anyN p n = true ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ p i = true := by
  rw [anyN, Bool.not_iff_not, allN_iff]
  simp

/-! ### Digits -/

-- The entry in row `a` and column `b` of the table with the code `c`, which is the octal digit of
-- `c` at the place `8 a + b`; the digit `0` stands for an unknown entry.
def look (c a b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight c (Nat.mul 3 (Nat.add (Nat.mul 8 a) b))) 7

-- The number `c + v * 8 ^ (8 * a + b)`, which sets the entry in row `a` and column `b` of the table
-- `c` to `v` under the conditions of `look_upd`.
def upd (c a b v : ℕ) : ℕ := Nat.add c (Nat.shiftLeft v (Nat.mul 3 (Nat.add (Nat.mul 8 a) b)))

private theorem look_eq (c a b : ℕ) : look c a b = c / 8 ^ (8 * a + b) % 8 := by
  have h1 : look c a b = (c >>> (3 * (8 * a + b))) &&& (2 ^ 3 - 1) := rfl
  have h2 : 2 ^ 3 = 8 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, h2]

private theorem upd_eq (c a b v : ℕ) : upd c a b v = c + v * 8 ^ (8 * a + b) := by
  have h1 : upd c a b v = c + v <<< (3 * (8 * a + b)) := rfl
  have h2 : 2 ^ 3 = 8 := rfl
  rw [h1, Nat.shiftLeft_eq, pow_mul, h2]

private theorem digit_add {c v i j : ℕ} (hv : v < 8) (hc : c / 8 ^ i % 8 = 0) :
    (c + v * 8 ^ i) / 8 ^ j % 8 = if j = i then v else c / 8 ^ j % 8 := by
  have hpos : ∀ k, 0 < 8 ^ k := fun k => Nat.pow_pos (by omega)
  rcases lt_trichotomy j i with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
    have h1 : v * 8 ^ (j + (k + 1)) = 8 ^ j * (8 * (v * 8 ^ k)) := by
      rw [pow_add, pow_succ]
      ac_rfl
    have h2 : ¬ j = j + (k + 1) := by omega
    rw [ite_eq_right h2, h1, Nat.add_mul_div_left _ _ (hpos j), Nat.add_mul_mod_self_left]
  · subst h
    rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (hpos j), Nat.add_mod, hc, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hv]
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
    have h2 : ¬ i + 1 + k = i := by omega
    rw [ite_eq_right h2]
    have h3 : ∀ d, d / 8 ^ (i + 1 + k) = d / 8 ^ i / 8 / 8 ^ k := fun d => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, pow_add, pow_succ, mul_assoc]
    rw [h3, h3, Nat.add_mul_div_right _ _ (hpos i)]
    have h4 : (c / 8 ^ i + v) / 8 = c / 8 ^ i / 8 := by omega
    rw [h4]

-- If `b`, `b'` and `v` are less than `8` and the entry of `c` in row `a` and column `b` is unknown,
-- then adding `v` there gives this entry the value `v` and keeps the entry in row `a'` and column
-- `b'` for every other pair `(a', b')`.
theorem look_upd {c a b v a' b' : ℕ} (hb : b < 8) (hb' : b' < 8) (hv : v < 8)
    (hc : look c a b = 0) :
    look (upd c a b v) a' b' = if a' = a ∧ b' = b then v else look c a' b' := by
  rw [look_eq] at hc
  rw [look_eq, upd_eq, digit_add hv hc, look_eq]
  have h1 : 8 * a' + b' = 8 * a + b ↔ a' = a ∧ b' = b := by omega
  simp only [h1]

-- All entries of the table with the code `0` are unknown.
theorem look_zero (a b : ℕ) : look 0 a b = 0 := by rw [look_eq]; simp

/-! ### Tables of semigroups -/

variable {S : Type} [Semigroup S]

-- `f` is the multiplication table of `S` for the numbering `e` of its elements by `1, …, n`.
structure Tab (f : ℕ → ℕ → ℕ) (n : ℕ) (e : ℕ → S) : Prop where
  -- Every element of `S` has a number.
  surj : ∀ s, ∃ i, 1 ≤ i ∧ i ≤ n ∧ e i = s
  -- Different numbers belong to different elements.
  inj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → e i = e j → i = j
  -- All entries are at least `1`.
  pos : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → 1 ≤ f i j
  -- All entries are at most `n`.
  le : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i j ≤ n
  -- The entry in row `i` and column `j` is the number of the product of the elements `i` and `j`.
  mul : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → e i * e j = e (f i j)

-- A multiplication table of a semigroup is associative on the numbers `1, …, n`.
theorem Tab.assoc {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e) {a b d : ℕ} (ha : 1 ≤ a)
    (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n) (hd : 1 ≤ d) (hd' : d ≤ n) :
    f (f a b) d = f a (f b d) := by
  have h1 := h.pos a b ha ha' hb hb'
  have h2 := h.le a b ha ha' hb hb'
  have h3 := h.pos b d hb hb' hd hd'
  have h4 := h.le b d hb hb' hd hd'
  refine h.inj _ _ (h.pos _ _ h1 h2 hd hd') (h.le _ _ h1 h2 hd hd') (h.pos _ _ ha ha' h3 h4)
    (h.le _ _ ha ha' h3 h4) ?_
  rw [← h.mul _ _ h1 h2 hd hd', ← h.mul _ _ ha ha' h3 h4, ← h.mul _ _ ha ha' hb hb',
    ← h.mul _ _ hb hb' hd hd', mul_assoc]

-- The transpose of a multiplication table of `S` is a multiplication table of `Sᵐᵒᵖ`, for the same
-- numbering.
theorem Tab.op {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e) :
    Tab (fun a b => f b a) n fun i => MulOpposite.op (e i) where
  surj s := by
    obtain ⟨i, h1, h2, h3⟩ := h.surj s.unop
    exact ⟨i, h1, h2, MulOpposite.unop_injective h3⟩
  inj i j hi hi' hj hj' hij := h.inj i j hi hi' hj hj' (MulOpposite.op_injective hij)
  pos i j hi hi' hj hj' := h.pos j i hj hj' hi hi'
  le i j hi hi' hj hj' := h.le j i hj hj' hi hi'
  mul i j hi hi' hj hj' := MulOpposite.unop_injective (h.mul j i hj hj' hi hi')

-- The transpose of a multiplication table of `Sᵐᵒᵖ` is a multiplication table of `S`, for the same
-- numbering.
theorem Tab.unop {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → Sᵐᵒᵖ} (h : Tab f n e) :
    Tab (fun a b => f b a) n fun i => (e i).unop where
  surj s := by
    obtain ⟨i, h1, h2, h3⟩ := h.surj (MulOpposite.op s)
    exact ⟨i, h1, h2, congrArg MulOpposite.unop h3⟩
  inj i j hi hi' hj hj' hij := h.inj i j hi hi' hj hj' (MulOpposite.unop_injective hij)
  pos i j hi hi' hj hj' := h.pos j i hj hj' hi hi'
  le i j hi hi' hj hj' := h.le j i hj hj' hi hi'
  mul i j hi hi' hj hj' := congrArg MulOpposite.unop (h.mul j i hj hj' hi hi')

-- A function that agrees with a multiplication table of `S` on the numbers `1, …, n` is also one,
-- for the same numbering.
theorem Tab.congr {f g : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e)
    (hfg : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → g a b = f a b) : Tab g n e where
  surj := h.surj
  inj := h.inj
  pos i j hi hi' hj hj' := by rw [hfg i j hi hi' hj hj']; exact h.pos i j hi hi' hj hj'
  le i j hi hi' hj hj' := by rw [hfg i j hi hi' hj hj']; exact h.le i j hi hi' hj hj'
  mul i j hi hi' hj hj' := by rw [hfg i j hi hi' hj hj']; exact h.mul i j hi hi' hj hj'

-- If `s` is a permutation of `1, …, n` with inverse `s'`, then renumbering the elements by `s`
-- turns the table `f` into the table with the entries `s' (f (s a) (s b))`.
theorem Tab.relabel {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S} (h : Tab f n e) {s s' : ℕ → ℕ}
    (hs : ∀ a, 1 ≤ a → a ≤ n → 1 ≤ s a ∧ s a ≤ n ∧ s' (s a) = a)
    (hs' : ∀ a, 1 ≤ a → a ≤ n → 1 ≤ s' a ∧ s' a ≤ n ∧ s (s' a) = a) :
    Tab (fun a b => s' (f (s a) (s b))) n fun i => e (s i) where
  surj x := by
    obtain ⟨i, h1, h2, h3⟩ := h.surj x
    obtain ⟨h4, h5, h6⟩ := hs' i h1 h2
    exact ⟨s' i, h4, h5, by rw [h6, h3]⟩
  inj i j hi hi' hj hj' hij := by
    obtain ⟨h1, h2, h3⟩ := hs i hi hi'
    obtain ⟨h4, h5, h6⟩ := hs j hj hj'
    rw [← h3, ← h6, h.inj _ _ h1 h2 h4 h5 hij]
  pos i j hi hi' hj hj' := by
    obtain ⟨h1, h2, -⟩ := hs i hi hi'
    obtain ⟨h4, h5, -⟩ := hs j hj hj'
    exact (hs' _ (h.pos _ _ h1 h2 h4 h5) (h.le _ _ h1 h2 h4 h5)).1
  le i j hi hi' hj hj' := by
    obtain ⟨h1, h2, -⟩ := hs i hi hi'
    obtain ⟨h4, h5, -⟩ := hs j hj hj'
    exact (hs' _ (h.pos _ _ h1 h2 h4 h5) (h.le _ _ h1 h2 h4 h5)).2.1
  mul i j hi hi' hj hj' := by
    obtain ⟨h1, h2, -⟩ := hs i hi hi'
    obtain ⟨h4, h5, -⟩ := hs j hj hj'
    rw [h.mul _ _ h1 h2 h4 h5, (hs' _ (h.pos _ _ h1 h2 h4 h5) (h.le _ _ h1 h2 h4 h5)).2.2]

-- Every semigroup with `n > 0` elements has a multiplication table.
theorem exists_tab [Finite S] {n : ℕ} (hn : Nat.card S = n) (h0 : 0 < n) :
    ∃ (f : ℕ → ℕ → ℕ) (e : ℕ → S), Tab f n e := by
  let φ : S ≃ Fin n := Finite.equivFinOfCardEq hn
  let e : ℕ → S := fun i => φ.symm ⟨(i - 1) % n, Nat.mod_lt _ h0⟩
  have he : ∀ s, e ((φ s).val + 1) = s := by
    intro s
    have h1 : (⟨((φ s).val + 1 - 1) % n, Nat.mod_lt _ h0⟩ : Fin n) = φ s := by
      apply Fin.ext
      simp only [Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt (φ s).isLt
    simp only [e, h1, Equiv.symm_apply_apply]
  refine ⟨fun i j => (φ (e i * e j)).val + 1, e, ⟨fun s => ?_, fun i j hi hi' hj hj' hij => ?_,
    fun i j _ _ _ _ => by omega, fun i j _ _ _ _ => (φ (e i * e j)).isLt, fun i j _ _ _ _ => ?_⟩⟩
  · exact ⟨(φ s).val + 1, by omega, (φ s).isLt, he s⟩
  · have h1 := congrArg Fin.val (φ.symm.injective hij)
    simp only at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · exact (he _).symm

end MathlibExt.Algebra.SemigroupIdentities.Internal
