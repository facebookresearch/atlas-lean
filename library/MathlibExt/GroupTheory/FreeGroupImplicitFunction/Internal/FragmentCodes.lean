/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.CutFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Words

/-!
# Relative bounds from markings of products

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

A marking assigns words in *gaps* to the elements of the free group, with the right value for
pieces, and compatibly with a finite list of products without cancellation. Suppose that uniform
markings exist. If an equation has a solution for all parameters considered, then it has solutions
of bounded size relative to the parameters, in the sense of `RelativeBound` (`relative_of_markers`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Fragments

open MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
  (exists_tripod)
open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup hiding map_mul map_one map_inv
open SignedWordSystem (Word exponentBound shorten)
open SignedWordSystem.Run (tok)
local notation "rle" => SignedWordSystem.Run.code

/-! ### Products of boundedly many pieces -/

-- The quotients by `M` of the entries of `l`, together with `1` and with their predecessors.
private def quotients (M : ℕ) (l : List ℕ) :=
  let q := l.map (· / M)
  1 :: q ++ q.map (· - 1)

-- The number `x` with its quotient by `M` replaced by the value of `f` at this quotient.
private def shrink (M : ℕ) (f : ℕ → ℕ) (x : ℕ) := M * f (x / M) + x % M

private theorem shrink_add {M : ℕ} (hM : 0 < M) {l : List ℕ} {f : ℕ → ℕ} (h1 : f 1 = 1)
    (ha : ∀ x ∈ quotients M l, ∀ y ∈ quotients M l, x + y ∈ quotients M l →
      f (x + y) = f x + f y) {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hz : x + y ∈ l) :
    shrink M f (x + y) = shrink M f x + shrink M f y := by
  have mem (z : ℕ) (h : z ∈ l) : z / M ∈ quotients M l :=
    List.mem_append_left _ (.tail _ (List.mem_map_of_mem (f := (· / M)) h))
  have one : 1 ∈ quotients M l := List.mem_append_left _ (.head _)
  have h₁ := Nat.mod_add_div x M
  have h₂ := Nat.mod_add_div y M
  have h₃ := Nat.mod_add_div (x + y) M
  have h₄ := Nat.mod_lt x hM
  have h₅ := Nat.mod_lt y hM
  have h₆ := Nat.mod_lt (x + y) hM
  have hlo : x / M + y / M ≤ (x + y) / M := by
    rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm, Nat.mul_add]
    omega
  have hi : (x + y) / M < x / M + y / M + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  unfold shrink
  rcases (show (x + y) / M = x / M + y / M ∨ (x + y) / M = x / M + y / M + 1 by omega)
    with he | he
  · rw [he, Nat.mul_add] at h₃
    rw [he, ha _ (mem x hx) _ (mem y hy) (he ▸ mem _ hz), Nat.mul_add]
    omega
  · have hprev : x / M + y / M ∈ quotients M l := by
      have hp : (x + y) / M - 1 ∈ quotients M l :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hz))
      rwa [he, Nat.add_sub_cancel] at hp
    rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_one] at h₃
    rw [he, ha _ hprev 1 one (he ▸ mem _ hz), ha _ (mem x hx) _ (mem y hy) hprev, h1,
      Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

-- For `M > 0`, the numbers in a finite list can be shortened without changing those up to `M` and
-- without breaking a sum inside the list. All new numbers are at most a constant times `M`, and the
-- constant depends only on the length of the list.
private theorem shorten_relative (M : ℕ) (hM : 0 < M) (l : List ℕ) :
    ∃ f : ℕ → ℕ, (∀ x ≤ M, f x = x) ∧
      (∀ x, f x ≤ (exponentBound (2 * l.length + 1) + 1) * M) ∧
      ∀ x ∈ l, ∀ y ∈ l, x + y ∈ l → f (x + y) = f x + f y := by
  obtain ⟨f, h0, h1, hb, ha⟩ := shorten (quotients M l)
  have hl : (quotients M l).length = 2 * l.length + 1 := by simp [quotients]; omega
  rw [hl] at hb
  refine ⟨shrink M f, ?_, ?_, fun x hx y hy hz => shrink_add hM h1 ha hx hy hz⟩
  · intro x hx
    rcases hx.eq_or_lt with rfl | ht
    · simp [shrink, Nat.div_self hM, h1]
    · simp [shrink, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, h0]
  · intro x
    rw [shrink, Nat.mul_comm M, Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hb _)) (Nat.mod_lt _ hM).le

variable {r : ℕ} {A : Type}

-- `g` is a product of at most `k` pieces.
def CostLE (x : Env r) (k : ℕ) (g : F r) : Prop :=
  ∃ L : List (F r), L.length ≤ k ∧ (∀ u ∈ L, Piece x u) ∧ L.prod = g

-- The bounds add up under multiplication.
private theorem CostLE.mul {x : Env r} {m n : ℕ} {a b : F r} (ha : CostLE x m a)
    (hb : CostLE x n b) : CostLE x (m + n) (a * b) := by
  obtain ⟨U, hU, hu, rfl⟩ := ha
  obtain ⟨V, hV, hv, rfl⟩ := hb
  exact ⟨U ++ V, by rw [List.length_append]; exact Nat.add_le_add hU hV,
    List.forall_mem_append.mpr ⟨hu, hv⟩, List.prod_append⟩

-- A larger bound holds too.
theorem CostLE.mono {x : Env r} {m n : ℕ} {a : F r} (ha : CostLE x m a) (h : m ≤ n) :
    CostLE x n a := by
  obtain ⟨U, hU, hu, rfl⟩ := ha
  exact ⟨U, hU.trans h, hu, rfl⟩

-- A piece is a product of one piece.
private theorem cost_piece {x : Env r} {a : F r} (ha : Piece x a) : CostLE x 1 a :=
  ⟨[a], le_rfl, List.forall_mem_singleton.mpr ha, List.prod_singleton⟩

-- The identity is the empty product.
private theorem cost_one (x : Env r) (k : ℕ) : CostLE x k 1 := ⟨[], by simp, by simp, rfl⟩

-- The inverse has the same bound.
theorem CostLE.inv {x : Env r} {m : ℕ} {a : F r} (ha : CostLE x m a) : CostLE x m a⁻¹ := by
  obtain ⟨U, hU, hu, rfl⟩ := ha
  induction U generalizing m with
  | nil => simpa using cost_one x m
  | cons a U ih =>
    obtain ⟨ha, h⟩ := List.forall_mem_cons.mp hu
    rw [List.prod_cons, mul_inv_rev]
    exact ((ih (m := U.length) le_rfl h).mul (cost_piece ha.inverse)).mono hU

-- If a homomorphism sends every generator to a product of at most `k` pieces, then it sends a word
-- of length `n` to a product of at most `k * n` pieces.
private theorem cost_hom {x : Env r} {k : ℕ} {f : FreeGroup A →* F r}
    (hf : ∀ i, CostLE x k (f (of i))) (w : List (A × Bool)) :
    CostLE x (k * w.length) (f (mk w)) := by
  induction w with
  | nil => rw [← one_eq_mk, map_one]; exact cost_one _ _
  | cons t w ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm,
      show mk (t :: w) = mk [t] * mk w from rfl, map_mul]
    refine CostLE.mul ?_ ih
    obtain ⟨i, _ | _⟩ := t
    · rw [mk_eq_inv_of, map_inv]; exact (hf i).inv
    · exact hf i

-- A finite list of products `p.1 * p.2`.
abbrev Triangles (r : ℕ) := List (F r × F r)

-- A map `C` from `F r` to a free group and a homomorphism `π` back, short relative to the pieces.
-- The generators have images under `π` of cost at most `K`. For every piece `g`, the element `C g`
-- has length at most `K`, and `π` sends it back to `g`. The map `C` commutes with inversion, and it
-- respects the products in `D` up to three short factors that `π` kills.
private def Models [DecidableEq A] (x : Env r) (K : ℕ) (D : Triangles r)
    (C : F r → FreeGroup A) (π : FreeGroup A →* F r) : Prop :=
  (∀ i, CostLE x K (π (of i))) ∧ (∀ g, Piece x g → norm (C g) ≤ K ∧ π (C g) = g) ∧
  (∀ g, C g⁻¹ = (C g)⁻¹) ∧ ∀ p ∈ D, ∃ a b c : FreeGroup A,
    norm a ≤ K ∧ norm b ≤ K ∧ norm c ≤ K ∧ π a = 1 ∧ π b = 1 ∧ π c = 1 ∧
    C (p.1 * p.2) = a * C p.1 * b * C p.2 * c

/-! ### Gap words -/

-- A word of signed elements of `F r`, called gaps.
abbrev Gaps (r : ℕ) := Word (F r)

-- The value of a signed gap.
def actualGap (a : F r × Bool) : F r := bif a.2 then a.1 else a.1⁻¹

-- The product of the values of the gaps, in order.
def readGaps (l : Gaps r) : F r := (l.map actualGap).prod

-- The gap word `l` has at most `k` runs, and every power of a gap up to the length of its run is a
-- product of at most `k` pieces.
def Near (x : Env r) (k : ℕ) (l : Gaps r) : Prop :=
  (rle l).length ≤ k ∧ ∀ t ∈ rle l, ∀ j ≤ t.1.2, CostLE x k (t.1.1 ^ j)

-- The gap words `u`, `v`, `w` agree except near their ends: `u = a U b`, `v = c V d` and
-- `w = p U q V s`, where the seven outer parts are near, `a` and `p` have the same value, so have
-- `d` and `s`, and the value of `q` is that of `b` times that of `c`.
def Aligned (x : Env r) (k : ℕ) (u v w : Gaps r) : Prop :=
  ∃ a b c d p q s U V : Gaps r,
    u = a ++ U ++ b ∧ v = c ++ V ++ d ∧ w = p ++ U ++ q ++ V ++ s ∧
    (∀ l ∈ [a, b, c, d, p, q, s], Near x k l) ∧
    readGaps a = readGaps p ∧ readGaps b * readGaps c = readGaps q ∧ readGaps d = readGaps s

-- A choice of gap words: for a piece the gap word is near and has the piece as its value, inverses
-- have inverse gap words, and the gap words are aligned at every product in `D`.
def Marked (x : Env r) (D : Triangles r) (k : ℕ) (g : F r → Gaps r) : Prop :=
  (∀ a, Piece x a → Near x k (g a) ∧ readGaps (g a) = a) ∧
  (∀ a, g a⁻¹ = invRev (g a)) ∧ ∀ p ∈ D, Aligned x k (g p.1) (g p.2) (g (p.1 * p.2))

-- For every `n` there is one bound `k` such that every list of at most `n` products without
-- cancellation, for all parameters, has a choice of gap words with bound `k`.
def Markers (r : ℕ) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ (x : Env r) (D : Triangles r), D.length ≤ n →
    (∀ p ∈ D, (p.1 * p.2).toWord = p.1.toWord ++ p.2.toWord) → ∃ g, Marked x D k g

-- The free group with one letter for each gap and each length of a run.
private abbrev Code (r : ℕ) := FreeGroup (F r × ℕ)

-- The runs of a gap word, read as letters of the code group.
private def pack (L : Gaps r) : Code r := mk (rle L)

-- `π` reads the letter `(a, m)` as `a ^ m` if the powers of `a` up to some `n ≥ m` are products of
-- at most `k` pieces, and it is additive on the lengths of runs listed in `L`.
private def Decodes (x : Env r) (k : ℕ) (L : List ℕ) (π : Code r →* F r) : Prop :=
  (∀ a n, ∀ m ≤ n, (∀ j ≤ n, CostLE x k (a ^ j)) → π (of (a, m)) = a ^ m) ∧
  ∀ a i j, i ∈ L → j ∈ L → i + j ∈ L → π (of (a, i + j)) = π (of (a, i)) * π (of (a, j))

-- If the powers of `a` up to `M` have cost at most `k`, then those up to `b * M` have cost at most
-- `k * b`.
private theorem pow_cost {x : Env r} {a : F r} {k M : ℕ}
    (h : ∀ j ≤ M, CostLE x k (a ^ j)) (b n : ℕ) (hn : n ≤ b * M) :
    CostLE x (k * b) (a ^ n) := by
  induction b generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    rw [he, pow_zero]
    exact cost_one _ _
  | succ b ih =>
    rw [Nat.succ_mul] at hn
    have ht := (ih (n - M) (by omega)).mul (h (min n M) (min_le_right _ _))
    rwa [← pow_add, show n - M + min n M = n by omega, ← Nat.mul_succ] at ht

-- A decoder for the powers of one gap.
private theorem one_decoder (x : Env r) (k : ℕ) (L : List ℕ) (a : F r) :
    ∃ f : ℕ → F r, (∀ n, ∀ m ≤ n, (∀ j ≤ n, CostLE x k (a ^ j)) → f m = a ^ m) ∧
      (∀ i j, i ∈ L → j ∈ L → i + j ∈ L → f (i + j) = f i * f j) ∧
      ∀ m, CostLE x (k * (exponentBound (2 * L.length + 1) + 1)) (f m) := by
  classical
  by_cases bad : ∃ n : ℕ, ¬ CostLE x k (a ^ n)
  · let M := Nat.find bad - 1
    have hb := Nat.find_spec bad
    have h₀ : 0 < Nat.find bad :=
      Nat.pos_of_ne_zero fun e => hb (by rw [e, pow_zero]; exact cost_one _ _)
    have hp (j : ℕ) (hj : j ≤ M) : CostLE x k (a ^ j) := by
      exact not_not.mp (Nat.find_min bad (show j < Nat.find bad by unfold M at hj; omega))
    have hm (n : ℕ) (h : ∀ j ≤ n, CostLE x k (a ^ j)) : n ≤ M := by
      by_contra h'
      exact hb (h _ (by unfold M at h'; omega))
    by_cases hz : M = 0
    · refine ⟨fun _ => 1, ?_, fun _ _ _ _ _ => (one_mul _).symm, fun _ => cost_one _ _⟩
      intro n m h h'
      have := hm n h'
      rw [show m = 0 by omega, pow_zero]
    obtain ⟨f, hf, hl, ha⟩ := shorten_relative M (by omega) L
    refine ⟨fun i => a ^ f i, fun n m h h' => congrArg (a ^ ·) (hf m (h.trans (hm n h'))),
      fun i j hi hj hij => ?_, fun i => pow_cost hp _ _ (hl i)⟩
    dsimp only
    rw [ha _ hi _ hj hij, pow_add]
  · push Not at bad
    exact ⟨fun i => a ^ i, fun _ _ _ _ => rfl, fun _ _ _ _ _ => pow_add _ _ _,
      fun i => (bad i).mono (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))⟩

-- A decoder for all gaps, which sends the generators to products of boundedly many pieces.
private theorem decoder (x : Env r) (k : ℕ) (L : List ℕ) :
    ∃ π : Code r →* F r, Decodes x k L π ∧
      ∀ t, CostLE x (k * (exponentBound (2 * L.length + 1) + 1)) (π (of t)) := by
  choose f hfix hadd hc using one_decoder x k L
  let π : Code r →* F r := lift (Function.uncurry f)
  have he (a : F r) (i : ℕ) : π (of (a, i)) = f a i := by simp [π]
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · intro a n m hm hp
    rw [he, hfix a n m hm hp]
  · intro a i j hi hj hij
    rw [he, he, he, hadd a i j hi hj hij]
  · rintro ⟨a, i⟩
    rw [he]
    exact hc a i

-- The code of a concatenation is the product of the codes up to one short factor, which every
-- decoder for its at most three lengths of runs kills.
private theorem glitch (u v : Gaps r) :
    ∃ (e : Code r) (L : List ℕ), norm e ≤ 3 ∧ L.length ≤ 3 ∧
      pack (u ++ v) = pack u * e * pack v ∧
      ∀ x k π, Decodes x k L π → π e = 1 := by
  have hg := SignedWordSystem.Run.glue u v
  unfold pack
  generalize rle u = U at hg ⊢
  generalize rle v = V at hg ⊢
  generalize rle (u ++ v) = W at hg ⊢
  cases hg with
  | nilL => exact ⟨1, [], by simp, by simp, by simp [← one_eq_mk], fun _ _ _ _ => map_one _⟩
  | nilR => exact ⟨1, [], by simp, by simp, by simp [← one_eq_mk], fun _ _ _ _ => map_one _⟩
  | apart l r x y n m h =>
    exact ⟨1, [], by simp, by simp, by simp [mul_mk], fun _ _ _ _ => map_one _⟩
  | join l s a n m =>
    let f (i : ℕ) := mk [tok a i]
    have hf (i : ℕ) : norm (f i) ≤ 1 := norm_mk_le
    refine ⟨(f n)⁻¹ * f (n + m) * (f m)⁻¹, [n, m, n + m], ?_, by simp, ?_, ?_⟩
    · have h₁ := norm_mul_le (f n)⁻¹ (f (n + m))
      have h₂ := norm_mul_le ((f n)⁻¹ * f (n + m)) (f m)⁻¹
      rw [norm_inv_eq] at h₁ h₂
      have := hf n
      have := hf m
      have := hf (n + m)
      omega
    · rw [← mul_mk, ← mul_mk, ← List.singleton_append (l := s), ← mul_mk,
        ← List.singleton_append (l := s), ← mul_mk]
      change mk l * (f (n + m) * mk s) = mk l * f n * _ * (f m * mk s)
      group
    · intro x k π hπ
      have he : π (f (n + m)) = π (f n) * π (f m) := by
        obtain ⟨a, _ | _⟩ := a
        · change π (of (a, n + m))⁻¹ = π (of (a, n))⁻¹ * π (of (a, m))⁻¹
          rw [Nat.add_comm, map_inv, map_inv, map_inv,
            hπ.2 a m n (by simp) (by simp) (by simp [Nat.add_comm]), mul_inv_rev]
        · exact hπ.2 a n m (by simp) (by simp) (by simp)
      rw [map_mul, map_mul, map_inv, map_inv, he, inv_mul_cancel_left, mul_inv_cancel]

-- The value of a run.
private def raw (t : (F r × ℕ) × Bool) := (actualGap (t.1.1, t.2)) ^ t.1.2

private theorem raw_rle (s : Gaps r) : ((rle s).map raw).prod = readGaps s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [readGaps, List.map_cons, List.prod_cons, ← readGaps, ← ih]
    change (List.map raw (SignedWordSystem.Run.push a (rle s))).prod = _
    cases rle s with
    | nil => simp [SignedWordSystem.Run.push, raw, tok]
    | cons b l =>
      obtain ⟨⟨b, n⟩, e⟩ := b
      rw [SignedWordSystem.Run.push]
      split
      · rename_i h
        subst a
        simp [raw, tok, pow_succ', mul_assoc]
      · simp [raw, tok]

-- A decoder reads the code of a near gap word correctly, and this code is short.
private theorem decode_near {x : Env r} {k : ℕ} {L : List ℕ} {π : Code r →* F r}
    {u : Gaps r} (h : Near x k u) (hd : Decodes x k L π) :
    norm (pack u) ≤ k ∧ π (pack u) = readGaps u := by
  refine ⟨norm_mk_le.trans h.1, ?_⟩
  rw [pack, ← raw_rle]
  generalize he : rle u = w
  have hw : ∀ t ∈ w, ∀ j ≤ t.1.2, CostLE x k (t.1.1 ^ j) := he ▸ h.2
  clear he
  induction w with
  | nil => simp [← one_eq_mk]
  | cons t w ih =>
    rw [← List.singleton_append, ← mul_mk, map_mul, ih (fun _ hm => hw _ (.tail _ hm)),
      List.singleton_append, List.map_cons, List.prod_cons]
    have h₁ := hd.1 _ _ _ le_rfl (hw t (.head _))
    obtain ⟨⟨a, n⟩, _ | _⟩ := t
    · change π (of (a, n))⁻¹ * _ = a⁻¹ ^ n * _
      rw [map_inv, h₁, inv_pow]
    · change π (of (a, n)) * _ = a ^ n * _
      rw [h₁]

private theorem Decodes.restrict {x : Env r} {k : ℕ} {L M : List ℕ} {π : Code r →* F r}
    (h : Decodes x k L π) (hsub : ∀ i ∈ M, i ∈ L) : Decodes x k M π :=
  ⟨h.1, fun a i j hi hj hij => h.2 a i j (hsub i hi) (hsub j hj) (hsub _ hij)⟩

private theorem Decodes.left {x : Env r} {k : ℕ} {L M : List ℕ} {π : Code r →* F r}
    (h : Decodes x k (L ++ M) π) : Decodes x k L π :=
  h.restrict fun _ hi => List.mem_append_left _ hi

private theorem Decodes.right {x : Env r} {k : ℕ} {L M : List ℕ} {π : Code r →* F r}
    (h : Decodes x k (L ++ M) π) : Decodes x k M π :=
  h.restrict fun _ hi => List.mem_append_right _ hi

-- The code `w` is short, and every decoder for the lengths in `L` reads it as `a`.
private def Close (x : Env r) (k : ℕ) (L : List ℕ) (w : Code r) (a : F r) : Prop :=
  norm w ≤ k + 3 ∧ ∀ π, Decodes x k L π → π w = a

-- The code of `a U b` is the code of `U` between two short codes with the values of `a` and `b`.
private theorem span {x : Env r} {k : ℕ} {a b : Gaps r} (ha : Near x k a) (hb : Near x k b)
    (U : Gaps r) : ∃ (l t : Code r) (L : List ℕ), L.length ≤ 6 ∧
      Close x k L l (readGaps a) ∧ Close x k L t (readGaps b) ∧
      pack (a ++ U ++ b) = l * pack U * t := by
  obtain ⟨p, P, hp, hl, he, hπ⟩ := glitch a U
  obtain ⟨q, Q, hq, hr, hf, hψ⟩ := glitch (a ++ U) b
  refine ⟨pack a * p, q * pack b, P ++ Q, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · refine ⟨(norm_mul_le _ _).trans (Nat.add_le_add (norm_mk_le.trans ha.1) hp), fun π hd => ?_⟩
    rw [map_mul, hπ x k π hd.left, mul_one, (decode_near ha hd).2]
  · refine ⟨(norm_mul_le _ _).trans ?_, fun π hd => ?_⟩
    · rw [Nat.add_comm k]
      exact Nat.add_le_add hq (norm_mk_le.trans hb.1)
    · rw [map_mul, hψ x k π hd.right, one_mul, (decode_near hb hd).2]
  · rw [hf, he, mul_assoc _ q]

-- The code `w` is `u v` up to three short factors that every decoder for the lengths in `L` kills.
private def Correction (x : Env r) (k : ℕ) (L : List ℕ) (u v w : Code r) : Prop :=
  ∃ a b c : Code r, norm a ≤ 10 * (k + 3) ∧ norm b ≤ 10 * (k + 3) ∧ norm c ≤ 10 * (k + 3) ∧
    w = a * u * b * v * c ∧ ∀ π, Decodes x k L π → π a = 1 ∧ π b = 1 ∧ π c = 1

-- Aligned gap words have codes that multiply up to correction.
private theorem correct {x : Env r} {k : ℕ} {u v w : Gaps r} (h : Aligned x k u v w) :
    ∃ L : List ℕ, L.length ≤ 24 ∧ Correction x k L (pack u) (pack v) (pack w) := by
  obtain ⟨a, b, c, d, p, q, s, U, V, rfl, rfl, rfl, hn, he, hf, hg⟩ := h
  simp only [List.forall_mem_cons] at hn
  obtain ⟨ha, hb, hc, hd, hp, hq, hs, -⟩ := hn
  obtain ⟨A, B, L, hl, hA, hB, hu⟩ := span ha hb U
  obtain ⟨C, D, M, hm, hC, hD, hv⟩ := span hc hd V
  obtain ⟨P, Q, N, hN, hP, hQ, hu'⟩ := span hp hq U
  obtain ⟨E, O, hE, hO, h₁, hπ⟩ := glitch (p ++ U ++ q) V
  obtain ⟨F', R, hF, hR, h₂, hψ⟩ := glitch (p ++ U ++ q ++ V) s
  refine ⟨L ++ M ++ N ++ O ++ R, by simp only [List.length_append]; omega,
    P * A⁻¹, B⁻¹ * Q * E * C⁻¹, D⁻¹ * F' * pack s, ?_, ?_, ?_, ?_, ?_⟩
  · have h := norm_mul_le P A⁻¹
    rw [norm_inv_eq] at h
    have := hP.1
    have := hA.1
    omega
  · have h₁ := norm_mul_le B⁻¹ Q
    have h₂ := norm_mul_le (B⁻¹ * Q) E
    have h₃ := norm_mul_le (B⁻¹ * Q * E) C⁻¹
    rw [norm_inv_eq] at h₁ h₃
    have := hB.1
    have := hQ.1
    have := hC.1
    omega
  · have h₁ := norm_mul_le D⁻¹ F'
    have h₂ := norm_mul_le (D⁻¹ * F') (pack s)
    rw [norm_inv_eq] at h₁
    have := hD.1
    have h₃ : norm (pack s) ≤ k := norm_mk_le.trans hs.1
    omega
  · rw [h₂, h₁, hu', hu, hv]
    group
  · intro π hπ'
    have pL := hπ'.left.left.left.left
    have pM := hπ'.left.left.left.right
    have pN := hπ'.left.left.right
    simp only [map_mul, map_inv, hA.2 π pL, hB.2 π pL, hC.2 π pM, hD.2 π pM, hP.2 π pN,
      hQ.2 π pN, hπ _ _ π hπ'.left.right, hψ _ _ π hπ'.right, (decode_near hs hπ').2,
      ← he, ← hf, ← hg, mul_inv_cancel, inv_mul_cancel, inv_mul_cancel_left, mul_one, and_self]

-- One list of lengths serves all products in `D`.
private theorem table {x : Env r} {D : Triangles r} {k : ℕ} {g : F r → Gaps r}
    (h : ∀ p ∈ D, Aligned x k (g p.1) (g p.2) (g (p.1 * p.2))) :
    ∃ L : List ℕ, L.length ≤ 24 * D.length ∧
      ∀ p ∈ D, Correction x k L (pack (g p.1)) (pack (g p.2)) (pack (g (p.1 * p.2))) := by
  induction D with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p D ih =>
    obtain ⟨L, hl, hL⟩ := correct (h p (.head _))
    obtain ⟨M, hm, hM⟩ := ih (fun q hq => h q (.tail _ hq))
    refine ⟨L ++ M, by rw [List.length_append, List.length_cons, Nat.mul_succ]; omega, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨a, b, c, ha, hb, hc, he, hf⟩ := hL
      exact ⟨a, b, c, ha, hb, hc, he, fun π hπ => hf π hπ.left⟩
    · obtain ⟨a, b, c, ha, hb, hc, he, hf⟩ := hM q hq
      exact ⟨a, b, c, ha, hb, hc, he, fun π hπ => hf π hπ.right⟩

-- A marking gives a short lift.
private theorem marked_models {x : Env r} {D : Triangles r} {k : ℕ} {g : F r → Gaps r}
    (h : Marked x D k g) :
    ∃ π : Code r →* F r, Models x
      (10 * (k + 3) + k * (exponentBound (48 * D.length + 1) + 1)) D (pack ∘ g) π := by
  obtain ⟨L, hl, hL⟩ := table h.2.2
  obtain ⟨π, hπ, hc⟩ := decoder x k L
  refine ⟨π, fun t => (hc t).mono ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    apply Nat.succ_le_succ
    unfold exponentBound
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro a ha
    obtain ⟨hn, he⟩ := h.1 a ha
    obtain ⟨hb, hd⟩ := decode_near hn hπ
    exact ⟨hb.trans (by omega), hd.trans he⟩
  · intro a
    simp only [Function.comp_apply, pack, h.2.1, SignedWordSystem.Run.reverse, inv_mk]
  · intro p hp
    obtain ⟨a, b, c, ha, hb, hd, he, hf⟩ := hL p hp
    obtain ⟨e₁, e₂, e₃⟩ := hf π hπ
    exact ⟨a, b, c, ha.trans (Nat.le_add_right _ _), hb.trans (Nat.le_add_right _ _),
      hd.trans (Nat.le_add_right _ _), e₁, e₂, e₃, he⟩

-- Every product in `D` splits into three products without cancellation.
private theorem split_all (D : Triangles r) : ∃ R : Triangles r, R.length ≤ 3 * D.length ∧
    (∀ p ∈ R, (p.1 * p.2).toWord = p.1.toWord ++ p.2.toWord) ∧
    ∀ p ∈ D, ∃ a b c : F r, p.1 = a * b ∧ p.2 = b⁻¹ * c ∧
      (a, b) ∈ R ∧ (b⁻¹, c) ∈ R ∧ (a, c) ∈ R := by
  induction D with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons p D ih =>
    obtain ⟨R, hl, hr, he⟩ := ih
    obtain ⟨A, B, C, eu, ev, ew⟩ :=
      exists_tripod p.1 p.2
    let a := mk A
    let b := mk B
    let c := mk C
    have h₁ : IsReduced (A ++ B) := by rw [← eu]; exact isReduced_toWord
    have h₂ : IsReduced (A ++ C) := by rw [← ew]; exact isReduced_toWord
    have ha : a.toWord = A := IsReduced.reduce_eq h₁.left_of_append
    have hb : b.toWord = B := IsReduced.reduce_eq h₁.right_of_append
    have hc : c.toWord = C := IsReduced.reduce_eq h₂.right_of_append
    have hx : p.1 = a * b := by
      simpa only [← mul_mk, mk_toWord] using congrArg mk eu
    have hy : p.2 = b⁻¹ * c := by
      simpa only [← mul_mk, ← inv_mk, mk_toWord] using congrArg mk ev
    refine ⟨(a, b) :: (b⁻¹, c) :: (a, c) :: R, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · simp only [List.forall_mem_cons, ← hx, ← hy, toWord_inv, ha, hb, hc, eu, ev]
      have e : p.1 * p.2 = a * c := by rw [hx, hy, mul_assoc, mul_inv_cancel_left]
      exact ⟨trivial, trivial, e ▸ ew, hr⟩
    · rw [List.forall_mem_cons]
      refine ⟨⟨a, b, c, hx, hy, .head _, .tail _ (.head _), .tail _ (.tail _ (.head _))⟩,
        fun q hq => ?_⟩
      obtain ⟨u, v, w, h₁, h₂, h₃, h₄, h₅⟩ := he q hq
      exact ⟨u, v, w, h₁, h₂, .tail _ (.tail _ (.tail _ h₃)), .tail _ (.tail _ (.tail _ h₄)),
        .tail _ (.tail _ (.tail _ h₅))⟩

-- Short lifts exist uniformly for lists of at most `n` products without cancellation.
private def ReducedModels (r : ℕ) : Prop :=
  ∀ n : ℕ, ∃ K : ℕ, ∀ (x : Env r) (D : Triangles r), D.length ≤ n →
    (∀ p ∈ D, (p.1 * p.2).toWord = p.1.toWord ++ p.2.toWord) →
    ∃ (A : Type) (_ : DecidableEq A) (C : F r → FreeGroup A) (π : FreeGroup A →* F r),
      Models x K D C π

-- Uniform markings give uniform short lifts.
private theorem reducedModels_of_markers (h : Markers r) : ReducedModels r := by
  intro n
  obtain ⟨k, hk⟩ := h n
  refine ⟨10 * (k + 3) + k * (exponentBound (48 * n + 1) + 1), fun x D hd hr => ?_⟩
  obtain ⟨g, hg⟩ := hk x D hd hr
  obtain ⟨π, hπ⟩ := marked_models hg
  let bound (m : ℕ) := 10 * (k + 3) + k * (exponentBound (48 * m + 1) + 1)
  have hl : bound D.length ≤ bound n := by
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.succ_le_succ
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨F r × ℕ, inferInstance, pack ∘ g, π, fun t => (hπ.1 t).mono hl,
    fun a ha => ⟨(hπ.2.1 a ha).1.trans hl, (hπ.2.1 a ha).2⟩, hπ.2.2.1, fun p hp => ?_⟩
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := hπ.2.2.2 p hp
  exact ⟨a, b, c, ha.trans hl, hb.trans hl, hc.trans hl, e⟩

/-! ### Short values for finitely many products -/

-- The multiplication table, the inversion table and the generators among `n` elements.
private abbrev Profile (m n : ℕ) :=
  (Fin n → Fin n → Fin n → Prop) × (Fin n → Fin n → Prop) × (Fin n → Fin m → Prop)

-- The profile of `n` elements of a free group.
private def profile {n m : ℕ} (s : Fin n → F m) : Profile m n :=
  (fun i j k => s i * s j = s k, fun i j => (s i)⁻¹ = s j, fun i a => s i = of a)

-- The `n` elements can be replaced by elements of bounded length with the same profile.
private theorem finite_profile (m n : ℕ) : ∃ M, ∀ s : Fin n → F m, ∃ s' : Fin n → F m,
    (∀ i, norm (s' i) ≤ M) ∧ profile s = profile s' := by
  classical
  let P := Set.range (profile (m := m) (n := n))
  have choose (p : P) : ∃ s : Fin n → F m, profile s = p.val := p.property
  choose f hf using choose
  let _ := Fintype.ofFinite P
  let cost (p : P) := ∑ i, norm (f p i)
  refine ⟨∑ p : P, cost p, fun s => ?_⟩
  let p : P := ⟨profile s, s, rfl⟩
  refine ⟨f p, fun i => ?_, (hf p).symm⟩
  exact (Finset.single_le_sum (f := fun j => norm (f p j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f := cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))

-- `f` respects the products, the inverses and the generators that lie in `S`.
private def Agrees {A : Type} (S : List (FreeGroup A)) (f : FreeGroup A → FreeGroup A) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u * v ∈ S → f (u * v) = f u * f v) ∧
    (∀ u ∈ S, u⁻¹ ∈ S → f u⁻¹ = (f u)⁻¹) ∧ ∀ a, of a ∈ S → f (of a) = of a

-- A homomorphism that sends the generators to elements of length at most one does not increase
-- lengths.
private theorem norm_lift {A B : Type} [DecidableEq A] [DecidableEq B] (v : A → FreeGroup B)
    (hv : ∀ a, norm (v a) ≤ 1) (g : FreeGroup A) : norm (lift v g) ≤ norm g := by
  have h (l : List (A × Bool)) : norm (lift v (mk l)) ≤ l.length := by
    induction l with
    | nil => simp [← one_eq_mk]
    | cons a l ih =>
      have hl : norm (lift v (mk [a])) ≤ 1 := by
        obtain ⟨i, _ | _⟩ := a <;> simpa [lift_mk] using hv i
      rw [show mk (a :: l) = mk [a] * mk l from rfl, map_mul, List.length_cons, Nat.add_comm]
      exact (norm_mul_le _ _).trans (Nat.add_le_add hl ih)
  simpa only [mk_toWord, norm] using h g.toWord

-- For at most `n` elements of a free group there is a map that respects the products, inverses and
-- generators among them, with values of length bounded in terms of `n`.
private theorem shrink_diagram (n : ℕ) : ∃ M, ∀ {A : Type} [DecidableEq A]
    (S : List (FreeGroup A)), S.length ≤ n → ∃ f : FreeGroup A → FreeGroup A,
      (∀ u, norm (f u) ≤ M) ∧ Agrees S f := by
  obtain ⟨M, hM⟩ := finite_profile (n + 1) (n + 1)
  refine ⟨M, ?_⟩
  intro A inst S hl
  let idx (g : FreeGroup A) : Fin (n + 1) :=
    ⟨S.idxOf g, Nat.lt_succ_of_le ((List.idxOf_le_length (l := S) (a := g)).trans hl)⟩
  let enc : FreeGroup A →* F (n + 1) := FreeGroup.map (fun a => idx (of a))
  let s (i : Fin (n + 1)) := enc (S.getD i.val 1)
  have he {g : FreeGroup A} (hg : g ∈ S) : s (idx g) = enc g := by
    simp [s, idx, List.getD_eq_getElem?_getD, List.getElem?_idxOf hg]
  let d (i : Fin (n + 1)) := if norm (S.getD i.val 1) ≤ 1 then S.getD i.val 1 else 1
  have hd (i : Fin (n + 1)) : norm (d i) ≤ 1 := by
    unfold d
    split
    · assumption
    · simp
  obtain ⟨t, ht, hp⟩ := hM s
  let f (g : FreeGroup A) := lift d (t (idx g))
  refine ⟨f, fun g => (norm_lift d hd _).trans (ht _), ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have eq : (profile s).1 (idx u) (idx v) (idx (u * v)) := by
      change s _ * s _ = s _
      rw [he hu, he hv, he huv, map_mul]
    rw [hp] at eq
    change t _ * t _ = t _ at eq
    unfold f
    rw [← eq, map_mul]
  · intro u hu hv
    have eq : (profile s).2.1 (idx u) (idx u⁻¹) := by
      change (s _)⁻¹ = s _
      rw [he hu, he hv, map_inv]
    rw [hp] at eq
    change (t _)⁻¹ = t _ at eq
    unfold f
    rw [← eq, map_inv]
  · intro a ha
    have eq : (profile s).2.2 (idx (of a)) (idx (of a)) := by
      change s _ = of _
      rw [he ha]
      simp [enc]
    rw [hp] at eq
    change t _ = of _ at eq
    unfold f
    rw [eq, lift_apply_of]
    simp [d, idx, List.getD_eq_getElem?_getD, List.getElem?_idxOf ha]

-- The suffixes of a word, with its letters and the generators below them.
private def track {A : Type} : List (A × Bool) → List (FreeGroup A)
  | [] => [1]
  | (a, b) :: L => mk ((a, b) :: L) :: of a :: mk [(a, b)] :: track L

private theorem track_size {A : Type} (L : List (A × Bool)) :
    (track L).length = 3 * L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [track, List.length_cons, List.length_cons, List.length_cons, ih,
      List.length_cons, Nat.mul_succ]

private theorem track_mem {A : Type} (l : List (A × Bool)) : mk l ∈ track l := by
  cases l with
  | nil => exact .head _
  | cons p l => rw [track]; exact .head _

-- A map that respects a list containing the track of a word fixes the value of this word.
private theorem track_fixed {A : Type} {S : List (FreeGroup A)} {f : FreeGroup A → FreeGroup A}
    (hf : Agrees S f) {l : List (A × Bool)} (hs : ∀ v ∈ track l, v ∈ S) : f (mk l) = mk l := by
  induction l with
  | nil =>
    have h : (1 : FreeGroup A) ∈ S := hs _ (.head _)
    have := hf.1 _ h _ h (by simpa)
    rw [one_mul] at this
    exact (mul_left_cancel (this.symm.trans (mul_one _).symm))
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [track, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons] at hs
    obtain ⟨h, ha, hb, hl⟩ := hs
    have hz : f (mk [(a, b)]) = mk [(a, b)] := by
      cases b
      · rw [mk_eq_inv_of, hf.2.1 _ ha hb, hf.2.2 a ha]
      · exact hf.2.2 a ha
    rw [show mk ((a, b) :: l) = mk [(a, b)] * mk l from rfl,
      hf.1 _ hb _ (hl _ (track_mem l)) h, hz, ih hl]

-- A map with values of bounded length that respects the products in `D` and the inverses of the
-- elements of `S`, and that fixes the elements of `S` of length at most `k`.
private theorem partial_diagram (n k : ℕ) : ∃ M, ∀ {A : Type} [DecidableEq A]
    (D : List (FreeGroup A × FreeGroup A)) (S : List (FreeGroup A)), D.length + S.length ≤ n →
    ∃ f : FreeGroup A → FreeGroup A, (∀ g, norm (f g) ≤ M) ∧
      (∀ p ∈ D, f (p.1 * p.2) = f p.1 * f p.2) ∧
      (∀ g ∈ S, f g⁻¹ = (f g)⁻¹) ∧ (∀ g ∈ S, norm g ≤ k → f g = g) := by
  obtain ⟨M, hM⟩ := shrink_diagram ((3 * k + 3) * n)
  refine ⟨M, ?_⟩
  intro A inst D S hl
  let row (p : FreeGroup A × FreeGroup A) := [p.1, p.2, p.1 * p.2]
  let extra (a : FreeGroup A) := a :: a⁻¹ :: track (a.toWord.take k)
  let Z := D.flatMap row ++ S.flatMap extra
  have len (α : Type) (l : List α) (f : α → List (FreeGroup A)) (b : ℕ)
      (h : ∀ i, (f i).length ≤ b) : (l.flatMap f).length ≤ b * l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add ih (h i)
  have hz : Z.length ≤ (3 * k + 3) * n := by
    rw [show Z = _ from rfl, List.length_append]
    apply le_trans _ (Nat.mul_le_mul_left _ hl)
    rw [Nat.mul_add]
    refine Nat.add_le_add (len _ _ _ _ (fun p => by simp [row])) (len _ _ _ _ (fun g => ?_))
    simp only [extra, List.length_cons, track_size, List.length_take]
    omega
  obtain ⟨f, hf, ha⟩ := hM Z hz
  have row_mem (p) (hp : p ∈ D) (g) (hg : g ∈ row p) : g ∈ Z :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hg⟩)
  have extra_mem (g) (hg : g ∈ S) (a) (h : a ∈ extra g) : a ∈ Z :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, h⟩)
  refine ⟨f, hf, fun p hp => ?_, fun g hg => ?_, fun g hg h => ?_⟩
  · exact ha.1 _ (row_mem p hp _ (.head _)) _ (row_mem p hp _ (.tail _ (.head _)))
      (row_mem p hp _ (.tail _ (.tail _ (.head _))))
  · exact ha.2.1 _ (extra_mem g hg _ (.head _)) (extra_mem g hg _ (.tail _ (.head _)))
  · have he := track_fixed ha (l := g.toWord.take k)
      (fun a h => extra_mem g hg a (.tail _ (.tail _ h)))
    rwa [List.take_of_length_le h, mk_toWord] at he

-- A short lift gives a map of `F r` to itself with values of bounded cost that fixes the pieces,
-- commutes with inversion, and respects the products in `D`.
private theorem adapt (n k : ℕ) : ∃ M, ∀ {A : Type} [DecidableEq A]
    {D : Triangles r} {x : Env r} {C : F r → FreeGroup A} {π : FreeGroup A →* F r},
    Models x k D C π → D.length ≤ n → ∃ f : F r → F r,
      (∀ g, CostLE x (k * M + 1) (f g)) ∧ (∀ g, Piece x g → f g = g) ∧
      (∀ g, f g⁻¹ = (f g)⁻¹) ∧ ∀ p ∈ D, f (p.1 * p.2) = f p.1 * f p.2 := by
  obtain ⟨M, hM⟩ := partial_diagram (10 * n) k
  refine ⟨M, ?_⟩
  intro A inst D x C π hm hn
  have data (p : {q : F r × F r // q ∈ D}) := hm.2.2.2 _ p.property
  choose a b c ha hb hc ea eb ec he using data
  let vertices := D.flatMap fun p => [p.1, p.2, p.1 * p.2]
  let row (p : {q : F r × F r // q ∈ D}) :=
    let u := C p.val.1
    let v := C p.val.2
    [(a p, u), (a p * u, b p), (a p * u * b p, v), (a p * u * b p * v, c p)]
  let D' := D.attach.flatMap row
  let S := vertices.map C ++ D.attach.flatMap fun p => [a p, b p, c p]
  have lens {α β : Type} (l : List α) (g : α → List β) (m : ℕ) (h : ∀ i, (g i).length = m) :
      (l.flatMap g).length = m * l.length := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.flatMap_cons, List.length_append, ih, h i, List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  have hl : D'.length + S.length ≤ 10 * n := by
    simp only [D', S, vertices, List.length_append, List.length_map]
    rw [lens _ row 4 (fun _ => rfl), lens D _ 3 (fun _ => rfl),
      lens _ _ 3 (fun _ => rfl), List.length_attach]
    omega
  obtain ⟨f, hf, hmul, hinv, hfix⟩ := hM D' S hl
  let out := fun g => π (f (C g))
  have hout (g : F r) : CostLE x (k * M) (out g) := by
    have hh := (cost_hom hm.1 (f (C g)).toWord).mono (Nat.mul_le_mul_left k (hf _))
    rw [mk_toWord] at hh
    exact hh
  have hmem (g : F r) (hg : g ∈ vertices) : C g ∈ S :=
    List.mem_append_left _ (List.mem_map_of_mem hg)
  classical
  let result (g : F r) := if g ∈ vertices then out g else if g⁻¹ ∈ vertices then (out g⁻¹)⁻¹
    else if Piece x g then g else 1
  have hout' (g : F r) (hg : g ∈ vertices) : out g⁻¹ = (out g)⁻¹ := by
    unfold out
    rw [hm.2.2.1, hinv _ (hmem g hg), map_inv]
  have hkeep (g : F r) (hg : g ∈ vertices) (hp : Piece x g) : out g = g := by
    unfold out
    rw [hfix _ (hmem g hg) (hm.2.1 g hp).1, (hm.2.1 g hp).2]
  refine ⟨result, fun g => ?_, fun g hp => ?_, fun g => ?_, fun p hp => ?_⟩
  · unfold result
    split_ifs with h h' h''
    · exact (hout _).mono (Nat.le_succ _)
    · exact (hout _).inv.mono (Nat.le_succ _)
    · exact (cost_piece h'').mono (by omega)
    · exact cost_one _ _
  · unfold result
    split_ifs with h h'
    · exact hkeep g h hp
    · rw [hkeep _ h' hp.inverse, inv_inv]
    · rfl
  · by_cases h : g ∈ vertices
    · by_cases h' : g⁻¹ ∈ vertices
      · simp only [result, h, h', ↓reduceIte, hout' _ h]
      · simp [result, h, h']
    by_cases h' : g⁻¹ ∈ vertices
    · simp [result, h, h']
    have hiff : Piece x g⁻¹ ↔ Piece x g := ⟨fun h => by simpa using h.inverse, Piece.inverse⟩
    by_cases hp : Piece x g <;> simp [result, h, h', hiff, hp]
  · let q := (⟨p, hp⟩ : {q : F r × F r // q ∈ D})
    have mem (z) (hz : z ∈ row q) : z ∈ D' :=
      List.mem_flatMap.mpr ⟨q, List.mem_attach _ _, hz⟩
    have fixed (g) (hg : g ∈ [a q, b q, c q]) (hl : norm g ≤ k) : f g = g :=
      hfix g (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_attach _ _, hg⟩)) hl
    have hv : ∀ g ∈ [p.1, p.2, p.1 * p.2], g ∈ vertices :=
      fun _ h => List.mem_flatMap.mpr ⟨p, hp, h⟩
    simp only [List.forall_mem_cons] at hv
    simp only [result, hv.1, hv.2.1, hv.2.2.1, ↓reduceIte, out]
    have hq := he q
    change C (p.1 * p.2) = a q * C p.1 * b q * C p.2 * c q at hq
    have hs (t) (ht : t ∈ row q) := hmul t (mem _ ht)
    simp only [row, List.forall_mem_cons] at hs
    rw [hq, hs.2.2.2.1, hs.2.2.1, hs.2.1, hs.1, fixed _ (by simp) (ha q),
      fixed _ (by simp) (hb q), fixed _ (by simp) (hc q)]
    simp [ea, eb, ec, q]

-- Uniform markings give such a map for all lists of at most `n` products, with one bound.
private theorem finite_products (hm : Markers r) (n : ℕ) : ∃ K : ℕ, ∀ (x : Env r) (D : Triangles r),
    D.length ≤ n → ∃ f : F r → F r, (∀ g, CostLE x K (f g)) ∧ (∀ g, Piece x g → f g = g) ∧
      (∀ g, f g⁻¹ = (f g)⁻¹) ∧ ∀ p ∈ D, f (p.1 * p.2) = f p.1 * f p.2 := by
  obtain ⟨k, hk⟩ := reducedModels_of_markers hm (3 * n)
  obtain ⟨M, hM⟩ := adapt (r := r) (3 * n) k
  refine ⟨k * M + 1, fun x D hd => ?_⟩
  obtain ⟨R, hlen, hr, he⟩ := split_all D
  have hl := hlen.trans (Nat.mul_le_mul_left _ hd)
  obtain ⟨A, inst, C, π, hc⟩ := hk x R hl hr
  obtain ⟨f, hf, hkeep, hinv, hmul⟩ := hM hc hl
  refine ⟨f, hf, hkeep, hinv, fun p hp => ?_⟩
  obtain ⟨a, b, c, ha, hb, h₁, h₂, h₃⟩ := he p hp
  rw [ha, hb, mul_assoc, mul_inv_cancel_left, hmul _ h₃, hmul _ h₁, hmul _ h₂,
    hinv, mul_assoc, mul_inv_cancel_left]

-- The products met when a word is evaluated from right to left.
private def checks (s : Env r) : Equation r → Triangles r
  | [] => []
  | t :: T => (value s [t], value s T) :: checks s T

private theorem checks_length (s : Env r) (T : Equation r) : (checks s T).length = T.length := by
  induction T with
  | nil => rfl
  | cons t T ih => simp only [checks, List.length_cons, ih]

-- A map that fixes the pieces, commutes with inversion and respects the products met in the
-- evaluation of `T` commutes with this evaluation.
private theorem value_map {f : F r → F r} {s : Env r} {x : Env r}
    (hkeep : ∀ g, Piece x g → f g = g) (hinv : ∀ g, f g⁻¹ = (f g)⁻¹) (T : Equation r)
    (hmul : ∀ p ∈ checks s T, f (p.1 * p.2) = f p.1 * f p.2) :
    value (f ∘ s) T = f (value s T) := by
  have letter (t : (Fin r ⊕ ℕ) × Bool) : value (f ∘ s) [t] = f (value s [t]) := by
    have hc (a : Fin r) : f (of a) = of a := hkeep _ (Or.inl (by simp))
    obtain ⟨a | i, _ | _⟩ := t <;> simp [value, lift_mk, hc, hinv]
  induction T with
  | nil =>
    have h1 : f 1 = 1 := hkeep _ (Or.inl (by simp))
    simp [value_nil, h1]
  | cons t T ih =>
    rw [checks, List.forall_mem_cons] at hmul
    rw [value_cons, value_cons s, letter, ih hmul.2, hmul.1]

-- **Relative bounds from markings.** If uniform markings exist, and for all parameters satisfying
-- `P` the equation `T = 1` has a solution, then it has solutions made of boundedly many pieces.
theorem relative_of_markers (hm : Markers r) (P : Env r → Prop) (T : Equation r)
    (h : ∀ x, P x → ∃ y : Env r, value (join x y) T = 1) :
    RelativeBound P T := by
  obtain ⟨K, hK⟩ := finite_products hm T.length
  refine ⟨K, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := h x hx
  let s : Env r := join x y
  obtain ⟨f, hf, hkeep, hinv, hmul⟩ := hK x (checks s T) (checks_length _ _).le
  have h1 := value_map hkeep hinv T hmul
  change value s T = 1 at hy
  rw [hy, hkeep 1 (Or.inl (by simp))] at h1
  choose L hl hp he using hf
  refine ⟨fun j => L (y j), fun j => ⟨hl _, hp _⟩, ?_⟩
  have hval : (join x fun j => (L (y j)).prod) = f ∘ s := by
    funext j
    by_cases hj : j < 2
    · have hfix := hkeep (x j) (Or.inr ⟨⟨j, hj⟩, true, [], [], by simp [face]⟩)
      simp [s, join, hj, hfix]
    · simp [s, join, hj, he]
  exact (congrArg (fun z => value z T) hval).trans h1

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Fragments
