/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.BaumslagSolitarGenerators

/-!
# One-relator groups that are images of each other (Kourovka Notebook Problem 3.33)

There are two one-relator groups with surjective homomorphisms in both directions that are not
isomorphic.

Groups defined by a single relation are `PresentedGroup {r}` with `r ∈ FreeGroup (Fin n)`; the
statement is about isomorphism types, so quantifying over the presentations loses nothing.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.33 (D. I. Moldavanskiĭ)
(not read; unverified). UnsolvedMath record UM-00700183 (`KOU-3.33`), dataset ulamai/UnsolvedMath
v1.8.0, CC BY 4.0. The proof is derived here.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorMutualImagesKourovka3Problem33Wanted

/-- **Kourovka Problem 3.33, as a proposition.** For all one-relator groups
$G = \langle x_1, \dots, x_m \mid r \rangle$ and $H = \langle y_1, \dots, y_n \mid s \rangle$, if
there are surjective homomorphisms $G \to H$ and $H \to G$, then $G \cong H$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.33 (D. I. Moldavanskiĭ)
(not read; unverified). -/
def oneRelatorMutualImagesIsomorphic : Prop :=
  ∀ (m n : ℕ) (r : FreeGroup (Fin m)) (s : FreeGroup (Fin n)),
    (∃ f : PresentedGroup {r} →* PresentedGroup {s}, Function.Surjective f) →
    (∃ g : PresentedGroup {s} →* PresentedGroup {r}, Function.Surjective g) →
    Nonempty (PresentedGroup {r} ≃* PresentedGroup {s})

/-! ### Conjugate powers in an HNN extension -/

section HNN

open HNNExtension HNNExtension.NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- The condition that a reduced word puts on two consecutive letters `t ^ a.1 * a.2` and
`t ^ b.1 * b.2`. -/
private abbrev NoPinch (A B : Subgroup G) (a b : ℤˣ × G) : Prop :=
  a.2 ∈ toSubgroup A B a.1 → a.1 = b.1

variable (φ) in
/-- The product of the letters `t ^ a.1 * a.2` of a word. -/
private def wordProd (l : List (ℤˣ × G)) : HNNExtension G A B φ :=
  (l.map fun a ↦ t ^ (a.1 : ℤ) * of a.2).prod

private theorem wordProd_cons (a : ℤˣ × G) (l : List (ℤˣ × G)) :
    wordProd φ (a :: l) = t ^ (a.1 : ℤ) * of a.2 * wordProd φ l :=
  List.prod_cons

private theorem wordProd_append (l l' : List (ℤˣ × G)) :
    wordProd φ (l ++ l') = wordProd φ l * wordProd φ l' := by
  simp [wordProd]

private theorem wordProd_flatten_replicate (l : List (ℤˣ × G)) (k : ℕ) :
    wordProd φ (List.replicate k l).flatten = wordProd φ l ^ k := by
  induction k with
  | zero => simp [wordProd]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordProd_append, ih, pow_succ']

variable (φ) in
private theorem exists_eq_of_mul_wordProd (x : HNNExtension G A B φ) :
    ∃ (c : G) (l : List (ℤˣ × G)), l.IsChain (NoPinch A B) ∧ x = of c * wordProd φ l := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  let w := NormalWord.equiv φ d x
  exact ⟨w.head, w.toList, w.chain, ((NormalWord.equiv φ d).symm_apply_apply x).symm⟩

variable (φ) in
/-- A stable letter moves past an element of its associated subgroup. -/
private theorem exists_zpow_mul_of_eq {u : ℤˣ} {h : G} (hh : h ∈ toSubgroup A B u) :
    ∃ c : G, (t ^ (u : ℤ) * of h : HNNExtension G A B φ) = of c * t ^ (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨φ ⟨h, hh⟩, by simpa using t_mul_of (φ := φ) ⟨h, hh⟩⟩
  · exact ⟨φ.symm ⟨h, hh⟩, by simpa using inv_t_mul_of (φ := φ) ⟨h, hh⟩⟩

/-- Some reduced word for `x` has at most `n` stable letters. -/
private def LengthLE (n : ℕ) (x : HNNExtension G A B φ) : Prop :=
  ∃ (c : G) (l : List (ℤˣ × G)),
    l.IsChain (NoPinch A B) ∧ l.length ≤ n ∧ x = of c * wordProd φ l

private theorem LengthLE.of_mul {n : ℕ} {x : HNNExtension G A B φ} (hx : LengthLE n x) (c : G) :
    LengthLE n (of c * x) := by
  obtain ⟨d, l, hl, hn, rfl⟩ := hx
  exact ⟨c * d, l, hl, hn, by rw [map_mul, mul_assoc]⟩

private theorem LengthLE.zpow_mul {n : ℕ} {x : HNNExtension G A B φ} (hx : LengthLE n x)
    (u : ℤˣ) : LengthLE (n + 1) (t ^ (u : ℤ) * x) := by
  obtain ⟨d, l, hl, hn, rfl⟩ := hx
  by_cases hc : ∀ b ∈ l.head?, NoPinch A B (u, d) b
  · exact ⟨1, (u, d) :: l, List.isChain_cons.2 ⟨hc, hl⟩, Nat.succ_le_succ hn, by
      rw [wordProd_cons, map_one, one_mul, mul_assoc]⟩
  · push Not at hc
    obtain ⟨b, hb, hd, hub⟩ := hc
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 hb
    obtain ⟨e, he⟩ := exists_zpow_mul_of_eq φ hd
    refine ⟨e * b.2, l, (List.isChain_cons.1 hl).2, ?_, ?_⟩
    · rw [List.length_cons] at hn
      omega
    · rw [wordProd_cons, ← mul_assoc, ← mul_assoc, ← mul_assoc, he,
        Int.units_ne_iff_eq_neg.1 (Ne.symm hub), map_mul]
      simp

private theorem LengthLE.mul {m n : ℕ} {x y : HNNExtension G A B φ} (hx : LengthLE m x)
    (hy : LengthLE n y) : LengthLE (m + n) (x * y) := by
  obtain ⟨c, l, -, hm, rfl⟩ := hx
  suffices h : LengthLE (l.length + n) (of c * wordProd φ l * y) by
    obtain ⟨d, l', hl', hn, he⟩ := h
    exact ⟨d, l', hl', by omega, he⟩
  clear hm
  induction l generalizing c with
  | nil => simpa [wordProd] using hy.of_mul c
  | cons a l ih =>
    rw [wordProd_cons, List.length_cons, add_right_comm]
    simpa only [mul_assoc] using ((ih a.2).zpow_mul a.1).of_mul c

/-- Reduced words for one element all have the same number of stable letters. -/
private theorem LengthLE.length_le {n : ℕ} {l : List (ℤˣ × G)}
    (h : LengthLE n (wordProd φ l)) (hl : l.IsChain (NoPinch A B)) : l.length ≤ n := by
  obtain ⟨c, l', hl', hn, he⟩ := h
  have h := (ReducedWord.map_fst_eq_and_of_prod_eq φ (w₁ := ⟨1, l, hl⟩) (w₂ := ⟨c, l', hl'⟩)
    (by simpa [ReducedWord.prod, wordProd] using he)).1
  have := congrArg List.length h
  rw [List.length_map, List.length_map] at this
  exact this.trans_le hn

/-- Every element is conjugate to an element of the base group or to the product of a nonempty
cyclically reduced word. -/
private theorem exists_conj_wordProd (n : ℕ) (c : G) (l : List (ℤˣ × G)) (hn : l.length = n)
    (hl : l.IsChain (NoPinch A B)) : ∃ g : HNNExtension G A B φ,
      (∃ d : G, of c * wordProd φ l = g * of d * g⁻¹) ∨
      ∃ l' : List (ℤˣ × G), l' ≠ [] ∧ (l' ++ l').IsChain (NoPinch A B) ∧
        of c * wordProd φ l = g * wordProd φ l' * g⁻¹ := by
  induction n using Nat.strong_induction_on generalizing c l with
  | _ n ih =>
    rcases l.eq_nil_or_concat' with rfl | ⟨l₀, ⟨u, b⟩, rfl⟩
    · exact ⟨1, .inl ⟨c, by simp [wordProd]⟩⟩
    -- Move the head `c` to the end of the word.
    have hl' : (l₀ ++ [(u, b * c)]).IsChain (NoPinch A B) := by
      rw [List.isChain_append] at hl ⊢
      exact ⟨hl.1, List.isChain_singleton _, by simpa using hl.2.2⟩
    have he : of c * wordProd φ (l₀ ++ [(u, b)]) =
        of c * wordProd φ (l₀ ++ [(u, b * c)]) * (of c)⁻¹ := by
      simp [wordProd, mul_assoc]
    by_cases hc : ∀ x ∈ (l₀ ++ [(u, b * c)]).getLast?, ∀ y ∈ (l₀ ++ [(u, b * c)]).head?,
        NoPinch A B x y
    · exact ⟨of c, .inr ⟨_, by simp, List.isChain_append.2 ⟨hl', hl', hc⟩, he⟩⟩
    -- Otherwise the two ends of the word cancel.
    push Not at hc
    obtain ⟨x, hx, a, ha, hxu, hxa⟩ := hc
    obtain rfl : (u, b * c) = x := by simpa using hx
    obtain ⟨m, rfl⟩ : ∃ m, l₀ = a :: m := by
      cases l₀ with
      | nil => exact absurd (by simpa using congrArg Prod.fst (Option.some.inj ha)) hxa
      | cons a' m => exact ⟨m, by simpa using ha⟩
    obtain ⟨e, hE⟩ := exists_zpow_mul_of_eq φ hxu
    let g : HNNExtension G A B φ := of c * t ^ (-u : ℤ) * (of e)⁻¹
    have key : of c * wordProd φ (a :: m ++ [(u, b)]) =
        g * (of (e * a.2) * wordProd φ m) * g⁻¹ := by
      rw [he, List.cons_append, wordProd_cons, wordProd_append, wordProd_cons, hE,
        Int.units_ne_iff_eq_neg.1 (Ne.symm hxa)]
      simp [g, wordProd, mul_assoc]
    obtain ⟨k, ⟨d, hd⟩ | ⟨l', h0, h1, h2⟩⟩ := ih m.length (by simp at hn; omega) (e * a.2) m rfl
      (List.isChain_append.1 (List.isChain_cons.1 hl).2).1
    · exact ⟨g * k, .inl ⟨d, by rw [key, hd]; group⟩⟩
    · exact ⟨g * k, .inr ⟨l', h0, h1, by rw [key, h2]; group⟩⟩

private theorem isChain_flatten_replicate {α : Type*} {R : α → α → Prop} {l : List α}
    (h0 : l ≠ []) (h : (l ++ l).IsChain R) (k : ℕ) : (List.replicate k l).flatten.IsChain R := by
  obtain ⟨hl, -, hc⟩ := List.isChain_append.1 h
  rw [List.isChain_flatten (by simp [List.mem_replicate, h0])]
  exact ⟨fun m hm ↦ List.eq_of_mem_replicate hm ▸ hl, List.isChain_replicate_of_rel k hc⟩

private theorem le_of_conj_wordProd_pow {l : List (ℤˣ × G)} (h0 : l ≠ [])
    (hl : (l ++ l).IsChain (NoPinch A B)) {z : HNNExtension G A B φ} {m n : ℕ}
    (hz : z * wordProd φ l ^ m * z⁻¹ = wordProd φ l ^ n) : n ≤ m := by
  obtain ⟨c, w, hw, he⟩ := exists_eq_of_mul_wordProd φ z
  obtain ⟨c', w', hw', he'⟩ := exists_eq_of_mul_wordProd φ z⁻¹
  have hpow (k : ℕ) : LengthLE (k * l.length) (wordProd φ l ^ k) :=
    ⟨1, (List.replicate k l).flatten, isChain_flatten_replicate h0 hl k, by simp, by
      rw [wordProd_flatten_replicate, map_one, one_mul]⟩
  -- Compare the lengths of the two sides of the `k`-th power of `hz`.
  have hlen (k : ℕ) : n * k * l.length ≤ w.length + m * k * l.length + w'.length := by
    have h : LengthLE _ (z * wordProd φ l ^ (m * k) * z⁻¹) :=
      (LengthLE.mul ⟨c, w, hw, le_rfl, he⟩ (hpow (m * k))).mul ⟨c', w', hw', le_rfl, he'⟩
    rw [pow_mul, ← conj_pow, hz, ← pow_mul, ← wordProd_flatten_replicate] at h
    simpa using h.length_le (isChain_flatten_replicate h0 hl _)
  by_contra! hmn
  have h1 := hlen (w.length + w'.length + 1)
  have h2 := Nat.mul_le_mul_right ((w.length + w'.length + 1) * l.length) (Nat.succ_le_of_lt hmn)
  have h3 := Nat.le_mul_of_pos_right (w.length + w'.length + 1) (List.length_pos_iff.2 h0)
  linarith

/-- An element of an HNN extension that has two conjugate powers with distinct exponents is
conjugate to an element of the base group. -/
private theorem exists_eq_conj_of {x y : HNNExtension G A B φ} {m n : ℕ} (hmn : m < n)
    (h : y * x ^ m * y⁻¹ = x ^ n) : ∃ (g : HNNExtension G A B φ) (c : G), x = g * of c * g⁻¹ := by
  obtain ⟨c, l, hl, hx⟩ := exists_eq_of_mul_wordProd φ x
  obtain ⟨g, ⟨d, hd⟩ | ⟨l', h0, hl', hg⟩⟩ := exists_conj_wordProd (φ := φ) _ c l rfl hl
  · exact ⟨g, d, hx.trans hd⟩
  · rw [hx.trans hg, conj_pow, conj_pow] at h
    refine absurd (le_of_conj_wordProd_pow (z := g⁻¹ * y * g) h0 hl' ?_) hmn.not_ge
    calc g⁻¹ * y * g * wordProd φ l' ^ m * (g⁻¹ * y * g)⁻¹
      _ = g⁻¹ * (y * (g * wordProd φ l' ^ m * g⁻¹) * y⁻¹) * g := by group
      _ = wordProd φ l' ^ n := by rw [h]; group

end HNN

/-! ### Square roots in Baumslag–Solitar groups -/

section BaumslagSolitar

open HNNExtension Multiplicative

private abbrev Z := Multiplicative ℤ

private theorem powMonoidHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (powMonoidHom n : Z →* Z) :=
  pow_left_injective (NeZero.ne n)

/-- The isomorphism `c ^ m ↦ c ^ n` between subgroups of an infinite cyclic group. -/
private noncomputable def powIso (m n : ℕ) [NeZero m] [NeZero n] :
    (powMonoidHom m : Z →* Z).range ≃* (powMonoidHom n : Z →* Z).range :=
  (MonoidHom.ofInjective (powMonoidHom_injective m)).symm.trans
    (MonoidHom.ofInjective (powMonoidHom_injective n))

private theorem powIso_apply (m n : ℕ) [NeZero m] [NeZero n] (c : Z) :
    (powIso m n ⟨c ^ m, c, rfl⟩ : Z) = c ^ n := by
  change (powIso m n (MonoidHom.ofInjective (powMonoidHom_injective m) c) : Z) = c ^ n
  rw [powIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- The Baumslag–Solitar group `⟨c, t | t * c ^ m * t⁻¹ = c ^ n⟩` as an HNN extension. -/
private abbrev BS (m n : ℕ) [NeZero m] [NeZero n] := HNNExtension Z _ _ (powIso m n)

variable {m n : ℕ} [NeZero m] [NeZero n] {K : Type*} [Group K]

private theorem BS.t_conj_pow (c : Z) : (t : BS m n) * of c ^ m * t⁻¹ = of c ^ n := by
  rw [← map_pow, ← map_pow, ← powIso_apply m n c]
  exact (equiv_eq_conj (φ := powIso m n) ⟨c ^ m, c, rfl⟩).symm

private noncomputable def BS.lift (x y : K) (h : y * x ^ m * y⁻¹ = x ^ n) : BS m n →* K :=
  HNNExtension.lift (zpowersHom K x) y <| by
    rintro ⟨_, c, rfl⟩
    change y * zpowersHom K x (c ^ m) = zpowersHom K x (powIso m n ⟨c ^ m, c, rfl⟩) * y
    rw [powIso_apply, map_pow, map_pow, zpowersHom_apply, ← zpow_natCast, ← zpow_natCast,
      zpow_comm, zpow_comm x _ (n : ℤ), zpow_natCast, zpow_natCast, ← h, conj_zpow,
      inv_mul_cancel_right]

private theorem BS.lift_of (x y : K) (h : y * x ^ m * y⁻¹ = x ^ n) (k : ℤ) :
    BS.lift x y h (of (ofAdd k)) = x ^ k := by
  rw [BS.lift, HNNExtension.lift_of, zpowersHom_apply, toAdd_ofAdd]

private theorem BS.lift_t (x y : K) (h : y * x ^ m * y⁻¹ = x ^ n) : BS.lift x y h t = y := by
  rw [BS.lift, HNNExtension.lift_t]

/-- In `BS(4, 6)`, an element whose square is conjugate to its cube is a square. -/
private theorem BS.exists_sq_eq {x y : BS 4 6} (h : y * x ^ 2 * y⁻¹ = x ^ 3) : ∃ z, z ^ 2 = x := by
  obtain ⟨g, c, rfl⟩ := exists_eq_conj_of (by norm_num) h
  obtain ⟨k, rfl⟩ := ofAdd.surjective c
  -- The parity of the exponent of the base generator is a homomorphism, so `k` is even.
  have hε := congrArg (BS.lift (ofAdd (1 : ZMod 2)) 1 (by decide)) h
  simp only [map_mul, map_pow, map_inv, mul_inv_cancel_comm, BS.lift_of] at hε
  rw [pow_succ _ 2, left_eq_mul, ← ofAdd_zsmul, zsmul_one, ofAdd_eq_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hε
  obtain ⟨j, rfl⟩ := hε
  refine ⟨g * of (ofAdd j) * g⁻¹, ?_⟩
  rw [conj_pow, ← map_pow, ← ofAdd_nsmul]
  simp

private theorem three_halves_zpow_mul_ne (j k : ℤ) : (3 / 2 : ℚ) ^ j * (2 * k) ≠ 1 := by
  intro h
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast, div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)] at h
    have h' : (3 : ℤ) ^ n * (2 * k) = 2 ^ n := by exact_mod_cast h
    cases n with
    | zero => omega
    | succ n =>
      have : (3 : ℤ) ∣ 2 ^ (n + 1) := ⟨3 ^ n * (2 * k), by rw [← h']; ring⟩
      exact absurd (Int.prime_three.dvd_of_dvd_pow this) (by decide)
  · rw [zpow_neg, zpow_natCast, div_pow, inv_div, div_mul_eq_mul_div,
      div_eq_one_iff_eq (by positivity)] at h
    have h' : (2 : ℤ) ^ n * (2 * k) = 3 ^ n := by exact_mod_cast h
    have : (2 : ℤ) ∣ 3 ^ n := ⟨2 ^ n * k, by rw [← h']; ring⟩
    exact absurd (Int.prime_two.dvd_of_dvd_pow this) (by decide)

/-- In `BS(2, 3)`, the generator of the base group is not a square. -/
private theorem BS.sq_ne (z : BS 2 3) : z ^ 2 ≠ of (ofAdd 1) := by
  intro hz
  obtain ⟨g, c, rfl⟩ := exists_eq_conj_of (x := z) (y := t) (m := 4) (n := 6) (by norm_num) (by
    rw [pow_mul z 2 2, pow_mul z 2 3, hz]
    exact BS.t_conj_pow _)
  obtain ⟨k, rfl⟩ := ofAdd.surjective c
  -- The action on `ℚ` in which `c` is `v ↦ v + 1` and `t` is `v ↦ 3 / 2 * v`.
  let ρ : BS 2 3 →* Equiv.Perm ℚ := BS.lift (Equiv.addRight 1)
    (Equiv.mulLeft₀ (3 / 2) (by norm_num)) (by
      ext v
      simp [Equiv.Perm.inv_def, pow_succ]
      ring)
  have slope (g : BS 2 3) : ∃ j : ℤ, ∀ v w, ρ g (v + w) = ρ g v + (3 / 2) ^ j * w := by
    induction g using HNNExtension.induction_on with
    | of c =>
      obtain ⟨k, rfl⟩ := ofAdd.surjective c
      exact ⟨0, fun v w ↦ by simp [ρ, BS.lift_of, add_right_comm]⟩
    | t => exact ⟨1, fun v w ↦ by simp [ρ, BS.lift_t, mul_add]⟩
    | mul x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, fun v w ↦ by
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hj, hi,
          zpow_add₀ (by norm_num), mul_assoc]⟩
    | inv x hx =>
      obtain ⟨j, hj⟩ := hx
      refine ⟨-j, fun v w ↦ ?_⟩
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hj, ← mul_assoc, ← zpow_add₀ (by norm_num)]
      simp
  obtain ⟨j, hj⟩ := slope g
  have h1 : g * of (ofAdd k) ^ 2 = of (ofAdd 1) * g := by
    rw [← hz, conj_pow, inv_mul_cancel_right]
  have h2 := congrArg (fun q ↦ ρ q 0) h1
  simp only [map_mul, map_pow, Equiv.Perm.mul_apply] at h2
  rw [show (ρ (of (ofAdd k)) ^ 2) 0 = 0 + 2 * k by simp [ρ, BS.lift_of, pow_succ, two_mul], hj,
    show ρ (of (ofAdd 1)) (ρ g 0) = ρ g 0 + 1 by simp [ρ, BS.lift_of]] at h2
  exact three_halves_zpow_mul_ne j k (add_left_cancel h2)

end BaumslagSolitar

/-! ### The groups `⟨c, t | t * c ^ 4 * t⁻¹ = c ^ 6⟩` and `⟨a, t | b ^ 3 = a ^ 2⟩` -/

section Presentations

open MetaMathlibExt PresentedGroup

/-- The relator `b ^ 3 * (a ^ 2)⁻¹` in the free group on `a` and `t`, where
`b = a ^ 2 * t⁻¹ * (a ^ 2)⁻¹ * t`. -/
private abbrev relatorH : FreeGroup (Fin 2) :=
  (.of 0 ^ 2 * (.of 1)⁻¹ * (.of 0 ^ 2)⁻¹ * .of 1) ^ 3 * (.of 0 ^ 2)⁻¹

/-- The one-relator group `⟨a, t | b ^ 3 = a ^ 2⟩`. -/
private abbrev H := PresentedGroup {relatorH}

/-- The element `b` of `H`. -/
private def b : H := of 0 ^ 2 * (of 1)⁻¹ * (of 0 ^ 2)⁻¹ * of 1

private theorem b_pow_three : b ^ 3 = of 0 ^ 2 := by
  have h := mk_eq_mk_of_mul_inv_mem (rels := {relatorH})
    (x := (.of 0 ^ 2 * (.of 1)⁻¹ * (.of 0 ^ 2)⁻¹ * .of 1) ^ 3) (y := .of 0 ^ 2)
    (Set.mem_singleton _)
  simpa only [b, of, map_mul, map_inv, map_pow] using h

private theorem conj_b_sq : of 1 * b ^ 2 * (of 1)⁻¹ = b ^ 3 := by
  have h : b ^ 2 = (of 1)⁻¹ * of 0 ^ 2 * of 1 := by
    rw [← mul_right_inj b, ← pow_succ', b_pow_three, b]
    group
  rw [h, b_pow_three]
  group

/-- If `y ^ 3 = x ^ 2` and `z * y ^ 2 * z⁻¹ = y ^ 3`, there is a homomorphism on `H` with `a ↦ x`,
`b ↦ y` and `t ↦ z`. -/
private theorem exists_hom_H {K : Type*} [Group K] {x y z : K} (h₁ : y ^ 3 = x ^ 2)
    (h₂ : z * y ^ 2 * z⁻¹ = y ^ 3) : ∃ f : H →* K, f (of 0) = x ∧ f b = y ∧ f (of 1) = z := by
  have h : x ^ 2 * z⁻¹ * (x ^ 2)⁻¹ * z = y := by
    rw [← h₁]
    nth_rw 2 [← h₂]
    group
  let f : H →* K := toGroup (f := ![x, z]) (by
    rintro _ rfl
    simp [h, h₁])
  exact ⟨f, by simp [f], by simpa [f, b] using h, by simp [f]⟩

private theorem surjective_of_apply_eq {K : Type*} [Group K] {r : FreeGroup (Fin 2)}
    (f : K →* PresentedGroup {r}) {x y : K} (hx : f x = of 0) (hy : f y = of 1) :
    Function.Surjective f := fun z ↦
  generated_by _ f.range (Fin.forall_fin_two.2 ⟨⟨x, hx⟩, ⟨y, hy⟩⟩) z

private theorem conj_generator_pow : BaumslagSolitar.of 4 6 1 * BaumslagSolitar.of 4 6 0 ^ 4 *
    (BaumslagSolitar.of 4 6 1)⁻¹ = BaumslagSolitar.of 4 6 0 ^ 6 :=
  BaumslagSolitar.conj_pow 4 6

private theorem exists_surjective_to_H :
    ∃ f : BaumslagSolitar 4 6 →* H, Function.Surjective f := by
  have h : (of 1 : H) * of 0 ^ (2 * 2) * (of 1)⁻¹ = of 0 ^ (2 * 3) := by
    rw [pow_mul, pow_mul, ← b_pow_three, ← pow_mul, mul_comm, pow_mul, ← conj_pow, conj_b_sq]
  obtain ⟨f, ⟨h0, h1⟩, -⟩ := BaumslagSolitar.existsUnique_hom (m := 4) (n := 6) h
  exact ⟨f, surjective_of_apply_eq f h0 h1⟩

private theorem exists_surjective_of_H :
    ∃ f : H →* BaumslagSolitar 4 6, Function.Surjective f := by
  obtain ⟨f, h0, hb, h1⟩ := exists_hom_H (x := BaumslagSolitar.of 4 6 0 ^ 3)
    (y := BaumslagSolitar.of 4 6 0 ^ 2) (z := BaumslagSolitar.of 4 6 1) (by group)
    (by simpa only [← pow_mul] using conj_generator_pow)
  have h2 : f (of 0 * b⁻¹) = BaumslagSolitar.of 4 6 0 := by
    rw [map_mul, map_inv, h0, hb]
    group
  exact ⟨f, surjective_of_apply_eq f h2 h1⟩

private theorem exists_sq_eq_of_conj {x y : BaumslagSolitar 4 6}
    (h : y * x ^ 2 * y⁻¹ = x ^ 3) : ∃ z, z ^ 2 = x := by
  let c : BS 4 6 := HNNExtension.of (Multiplicative.ofAdd 1)
  obtain ⟨f, ⟨h0, h1⟩, -⟩ := BaumslagSolitar.existsUnique_hom (m := 4) (n := 6)
    (BS.t_conj_pow _ : HNNExtension.t * c ^ 4 * HNNExtension.t⁻¹ = c ^ 6)
  let g : BS 4 6 →* BaumslagSolitar 4 6 := BS.lift _ _ conj_generator_pow
  have hgf : g.comp f = MonoidHom.id _ :=
    (BaumslagSolitar.existsUnique_hom conj_generator_pow).unique
      ⟨by simp [g, h0, BS.lift_of], by simp [g, h1, BS.lift_t]⟩ ⟨rfl, rfl⟩
  obtain ⟨z, hz⟩ := BS.exists_sq_eq (x := f x) (y := f y) (by
    simp only [← map_pow, ← map_mul, ← map_inv, h])
  exact ⟨g z, by rw [← map_pow, hz]; exact DFunLike.congr_fun hgf x⟩

private theorem sq_ne_b (z : H) : z ^ 2 ≠ b := by
  let c : BS 2 3 := HNNExtension.of (Multiplicative.ofAdd 1)
  have h : HNNExtension.t * c ^ 2 * HNNExtension.t⁻¹ = c ^ 3 := BS.t_conj_pow _
  obtain ⟨f, -, hb, -⟩ := exists_hom_H (x := HNNExtension.t * c * HNNExtension.t⁻¹) (y := c)
    (z := HNNExtension.t) (by rw [conj_pow, h]) h
  exact fun hz ↦ BS.sq_ne (f z) (by rw [← map_pow, hz, hb])

private theorem isEmpty_mulEquiv : IsEmpty (BaumslagSolitar 4 6 ≃* H) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_sq_eq_of_conj (x := e.symm b) (y := e.symm (of 1)) (by
    simp only [← map_pow, ← map_mul, ← map_inv, conj_b_sq])
  exact sq_ne_b (e z) (by rw [← map_pow, hz, e.apply_symm_apply])

end Presentations

/--
**Non-isomorphic one-relator groups that are images of each other.** There are one-relator groups
$G = \langle x_1, \dots, x_m \mid r \rangle$ and $H = \langle y_1, \dots, y_n \mid s \rangle$ with
surjective homomorphisms $G \to H$ and $H \to G$ but $G \not\cong H$. This is the negation of
`oneRelatorMutualImagesIsomorphic`, so the answer to Kourovka Problem 3.33 is negative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.33 (D. I. Moldavanskiĭ)
(not read; unverified); resolution: A. V. Borshchev and D. I. Moldavanskiĭ, Math. Notes 79 (2006),
no. 1, 31-40 (not read; unverified).
-/
public theorem oneRelatorMutualImagesIsomorphic_refuted : ¬ oneRelatorMutualImagesIsomorphic :=
  fun h ↦ (h 2 2 _ relatorH exists_surjective_to_H exists_surjective_of_H).elim
    isEmpty_mulEquiv.false

end MathlibExt.GroupTheory.OneRelatorMutualImagesKourovka3Problem33Wanted
