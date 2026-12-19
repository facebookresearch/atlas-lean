/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix buckets of affine hashes over GF(2)

An `m × m` Boolean matrix `A` and a Boolean vector `b` define the affine map `w ↦ A w + b` over
the field with two elements, written here with `xor` for addition and `&&` for multiplication.
The prefix bucket of level `k` of a finite set `S` of `m`-bit strings collects the strings of `S`
whose first `k` hash bits vanish.

For a uniformly random pair `(A, b)`, a fixed string lands in the bucket with probability
`2^(-k)`, and two distinct strings land there together with probability `4^(-k)`: the shift `b`
makes each hash uniform, and a column of `A` at a coordinate where the strings differ makes the
two hashes independent. Hence the bucket size has mean `|S| / 2^k` and variance at most
`|S| / 2^k`, and Chebyshev's inequality bounds the number of pairs `(A, b)` whose bucket size is
far from the mean. Probabilities are stated as counts over all `2^(m^2 + m)` pairs.

`MathlibExt.Complexity.AffineHash` defines the same affine hash over `ZMod 2`, with matrices and
vectors, and proves its pairwise independence. This file writes the hash on Booleans, as a fold
of `xor` over the columns, because the oracle of Stockmeyer's approximate counter computes hashes
on bit lists in its polynomial-time checks.

## Main definitions

* `MetaMathlibExt.AffineHashGF2.hashBit`: bit `i` of the affine hash of a string.
* `MetaMathlibExt.AffineHashGF2.bucket`: the prefix bucket of level `k`.

## Main results

* `card_hash_prefix_zero_mul`: each string lands in the bucket for a `2^(-k)` fraction of pairs.
* `card_hash_prefix_zero_pair_mul`: two distinct strings land there together for a `4^(-k)`
  fraction of pairs.
* `sum_card_bucket`, `sum_card_bucket_sq_le`: the first two moments of the bucket size.
* `card_bad_bucket_le`: the Chebyshev bound for the bucket size.
-/

@[expose] public section

namespace MetaMathlibExt.AffineHashGF2

open Finset

/-- **Affine hash bit over GF(2).** For an $m \times m$ Boolean matrix $A$, a vector
$b \in \{0,1\}^m$ and a string $w \in \{0,1\}^m$, bit $i$ of the affine hash
$h_{A,b}(w) = A w + b$ over the field with two elements is
$h_{A,b}(w)_i = b_i \oplus \bigoplus_{j} (A_{ij} \wedge w_j)$, where $\oplus$ is exclusive or
and the columns $j$ are taken in increasing order. -/
def hashBit {m : ℕ} (A : Fin m → Fin m → Bool) (b : Fin m → Bool) (w : Fin m → Bool)
    (i : Fin m) : Bool :=
  (List.finRange m).foldl (fun acc j => xor acc (A i j && w j)) (b i)

/-- **Prefix bucket of an affine hash.** For a finite set $S \subseteq \{0,1\}^m$, the bucket of
level $k$ is $S_{A,b,k} = \{w \in S : h_{A,b}(w)_i = 0 \text{ for all } i < k\}$, the elements
of $S$ whose first $k$ hash bits are all zero. -/
def bucket {m : ℕ} (S : Finset (Fin m → Bool)) (A : Fin m → Fin m → Bool) (b : Fin m → Bool)
    (k : ℕ) : Finset (Fin m → Bool) :=
  S.filter fun w => ∀ i : Fin m, i.val < k → hashBit A b w i = false

/-! ### Identities of Boolean operations -/

private theorem bool_xor_xor_cancel (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

private theorem bool_eq_false_iff (x y : Bool) : x = false ↔ xor x y = y := by
  cases x <;> cases y <;> decide

private theorem bool_pair {u v : Bool} (h : u ≠ v) (x y c : Bool) :
    xor (xor x (c && u)) (xor y (c && v)) = xor (xor x y) c := by
  revert h
  cases u <;> cases v <;> cases x <;> cases y <;> cases c <;> decide

private theorem bool_xor_false_trans {x y z : Bool} (h₁ : xor x y = false)
    (h₂ : xor y z = false) : xor x z = false := by
  revert h₁ h₂
  cases x <;> cases y <;> cases z <;> decide

private theorem bool_xor_false_cross {x y z : Bool} (h₁ : xor x y = false)
    (h₂ : xor x z = false) : xor y z = false := by
  revert h₁ h₂
  cases x <;> cases y <;> cases z <;> decide

/-! ### Exclusive-or folds -/

private theorem foldl_xor_eq {ι : Type*} (g : ι → Bool) (l : List ι) (a : Bool) :
    l.foldl (fun acc j => xor acc (g j)) a =
      xor a (l.foldl (fun acc j => xor acc (g j)) false) := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih (xor a (g j)), ih (xor false (g j))]
    generalize List.foldl (fun acc j => xor acc (g j)) false l = x
    generalize g j = y
    cases a <;> cases x <;> cases y <;> rfl

private theorem foldl_xor_congr {ι : Type*} (g g' : ι → Bool) (l : List ι) :
    (∀ j ∈ l, g' j = g j) → ∀ a : Bool,
      l.foldl (fun acc j => xor acc (g' j)) a = l.foldl (fun acc j => xor acc (g j)) a := by
  induction l with
  | nil => intro _ _; rfl
  | cons j l ih =>
    intro h a
    simp only [List.foldl_cons]
    rw [h j (by simp)]
    exact ih (fun i hi => h i (by simp [hi])) _

private theorem foldl_xor_single {ι : Type*} (g g' : ι → Bool) (j₀ : ι) (v : Bool)
    (hne : ∀ j, j ≠ j₀ → g' j = g j) (heq : g' j₀ = xor (g j₀) v) (l : List ι) :
    l.Nodup → j₀ ∈ l → ∀ a : Bool,
      l.foldl (fun acc j => xor acc (g' j)) a =
        xor (l.foldl (fun acc j => xor acc (g j)) a) v := by
  induction l with
  | nil => intro _ h; simp at h
  | cons j l ih =>
    intro hnd hmem a
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hj : j = j₀
    · have hgj : g' j = xor (g j) v := by rw [hj]; exact heq
      have hl : ∀ i ∈ l, g' i = g i := fun i hi =>
        hne i fun hij => hnd.1 (by rw [hj, ← hij]; exact hi)
      rw [hgj, foldl_xor_congr g g' l hl, foldl_xor_eq g l (xor a (xor (g j) v)),
        foldl_xor_eq g l (xor a (g j))]
      generalize List.foldl (fun acc j => xor acc (g j)) false l = x
      generalize g j = y
      cases a <;> cases v <;> cases x <;> cases y <;> rfl
    · rw [hne j hj]
      exact ih hnd.2 ((List.mem_cons.1 hmem).resolve_left fun h => hj h.symm) _

/-! ### The linear part of a hash bit and column flips -/

-- The linear part `⊕ⱼ (A i j && w j)` of a hash bit.
private def linBit {m : ℕ} (A : Fin m → Fin m → Bool) (w : Fin m → Bool) (i : Fin m) : Bool :=
  (List.finRange m).foldl (fun acc j => xor acc (A i j && w j)) false

private theorem hashBit_eq {m : ℕ} (A : Fin m → Fin m → Bool) (b w : Fin m → Bool) (i : Fin m) :
    hashBit A b w i = xor (b i) (linBit A w i) :=
  foldl_xor_eq (fun j => A i j && w j) _ _

-- Flip column `j₀` of `A` by the vector `c`.
private def flipCol {m : ℕ} (j₀ : Fin m) (c : Fin m → Bool) (A : Fin m → Fin m → Bool) :
    Fin m → Fin m → Bool :=
  fun i j => if j = j₀ then xor (A i j) (c i) else A i j

private theorem flipCol_involutive {m : ℕ} (j₀ : Fin m) (c : Fin m → Bool) :
    Function.Involutive (flipCol j₀ c) := by
  intro A
  funext i j
  dsimp only [flipCol]
  by_cases h : j = j₀
  · rw [ite_eq_left h, ite_eq_left h, bool_xor_xor_cancel]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem linBit_flipCol {m : ℕ} (j₀ : Fin m) (c : Fin m → Bool)
    (A : Fin m → Fin m → Bool) (w : Fin m → Bool) (i : Fin m) :
    linBit (flipCol j₀ c A) w i = xor (linBit A w i) (c i && w j₀) :=
  foldl_xor_single (fun j => A i j && w j) (fun j => flipCol j₀ c A i j && w j) j₀ (c i && w j₀)
    (fun j hj => by dsimp only [flipCol]; rw [ite_eq_right hj])
    (by
      dsimp only [flipCol]
      rw [ite_eq_left (rfl : j₀ = j₀)]
      exact Bool.and_xor_distrib_right _ _ _)
    _ (List.nodup_finRange m) (List.mem_finRange j₀) false

/-! ### Counting by translation -/

-- If every translate of the first `k` bits of `F` is realized by a permutation, the first `k`
-- bits of `F` vanish on exactly a `2^(-k)` fraction of `α`.
private theorem card_prefix_mul {α : Type*} [Fintype α] {m k : ℕ} (hk : k ≤ m)
    (F : α → Fin m → Bool) (σ : (Fin m → Bool) → Equiv.Perm α)
    (hσ : ∀ c a i, F (σ c a) i = xor (F a i) (c i)) :
    (univ.filter fun a => ∀ i : Fin m, i.val < k → F a i = false).card * 2 ^ k =
      Fintype.card α := by
  have hfilter : (univ.filter fun a => ∀ i : Fin m, i.val < k → F a i = false) =
      univ.filter fun a => (fun t : Fin k => F a (Fin.castLE hk t)) = fun _ => false :=
    Finset.filter_congr fun a _ => ⟨fun h => funext fun t => h (Fin.castLE hk t) t.isLt,
      fun h i hi => congrFun h ⟨i.val, hi⟩⟩
  have hfib : ∀ p : Fin k → Bool,
      (univ.filter fun a => (fun t : Fin k => F a (Fin.castLE hk t)) = p).card =
        (univ.filter fun a => (fun t : Fin k => F a (Fin.castLE hk t)) = fun _ => false).card := by
    intro p
    symm
    refine Finset.card_equiv (σ fun i => if h : i.val < k then p ⟨i.val, h⟩ else false)
      fun a => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, hσ]
    refine forall_congr' fun t => ?_
    have hc : (if h : (Fin.castLE hk t).val < k then p ⟨(Fin.castLE hk t).val, h⟩ else false) =
        p t := dite_eq_left t.isLt
    rw [hc]
    exact bool_eq_false_iff _ _
  have hcard : Fintype.card α = ∑ _p : Fin k → Bool,
      (univ.filter fun a => (fun t : Fin k => F a (Fin.castLE hk t)) = fun _ => false).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun a (t : Fin k) => F a (Fin.castLE hk t))
      (t := univ) fun _ _ => Finset.mem_univ _).trans (Finset.sum_congr rfl fun p _ => hfib p)
  rw [hfilter, hcard, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, mul_comm]

private theorem card_bool_fun (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem card_matrix (m : ℕ) : Fintype.card (Fin m → Fin m → Bool) = 2 ^ (m * m) := by
  rw [Fintype.card_fun, card_bool_fun, Fintype.card_fin, ← pow_mul]

private theorem card_seed (m : ℕ) :
    Fintype.card ((Fin m → Fin m → Bool) × (Fin m → Bool)) = 2 ^ (m * m + m) := by
  rw [Fintype.card_prod, card_matrix, card_bool_fun, pow_add]

-- For a fixed matrix, the shift `b` puts a string in the bucket for `2^(m - k)` shifts.
private theorem card_shift_mul {m k : ℕ} (hk : k ≤ m) (A : Fin m → Fin m → Bool)
    (w : Fin m → Bool) :
    (univ.filter fun b : Fin m → Bool => ∀ i : Fin m, i.val < k → hashBit A b w i = false).card *
      2 ^ k = 2 ^ m := by
  rw [← card_bool_fun m]
  exact card_prefix_mul hk (fun b i => hashBit A b w i)
    (fun c => Function.Involutive.toPerm (fun b i => xor (b i) (c i))
      fun b => funext fun i => bool_xor_xor_cancel (b i) (c i))
    fun c b i => by
      simp only [hashBit_eq]
      exact Bool.xor_right_comm _ _ _

-- Two strings that differ at `j₀` have equal first `k` linear parts for `2^(m^2 - k)` matrices.
private theorem card_linear_mul {m k : ℕ} (hk : k ≤ m) {w w' : Fin m → Bool} {j₀ : Fin m}
    (hj : w j₀ ≠ w' j₀) :
    (univ.filter fun A : Fin m → Fin m → Bool =>
        ∀ i : Fin m, i.val < k → xor (linBit A w i) (linBit A w' i) = false).card * 2 ^ k =
      2 ^ (m * m) := by
  rw [← card_matrix m]
  exact card_prefix_mul hk (fun A i => xor (linBit A w i) (linBit A w' i))
    (fun c => Function.Involutive.toPerm (flipCol j₀ c) (flipCol_involutive j₀ c))
    fun c A i => by
      simp only [Function.Involutive.coe_toPerm, linBit_flipCol]
      exact bool_pair hj _ _ _

private theorem card_filter_seed {m : ℕ}
    (P : (Fin m → Fin m → Bool) → (Fin m → Bool) → Prop) [∀ A b, Decidable (P A b)] :
    (univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) => P Ab.1 Ab.2).card =
      ∑ A, (univ.filter fun b => P A b).card := by
  rw [Finset.card_filter]
  exact (Fintype.sum_prod_type' (fun A b => if P A b then 1 else 0)).trans
    (Finset.sum_congr rfl fun A _ => (Finset.card_filter _ _).symm)

/-! ### Pairwise independence of bucket membership -/

/-- **Bucket membership of one string.** For $k \le m$ and every string $w \in \{0,1\}^m$,
exactly $2^{m^2 + m - k}$ of the $2^{m^2 + m}$ pairs $(A, b)$ satisfy $h_{A,b}(w)_i = 0$ for all
$i < k$. -/
theorem card_hash_prefix_zero_mul {m k : ℕ} (hk : k ≤ m) (w : Fin m → Bool) :
    (univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false).card * 2 ^ k =
      2 ^ (m * m + m) := by
  rw [card_filter_seed (fun A b => ∀ i : Fin m, i.val < k → hashBit A b w i = false),
    Finset.sum_mul]
  simp only [card_shift_mul hk]
  rw [Finset.sum_const, Finset.card_univ, card_matrix, Nat.nsmul_eq_mul, pow_add]

/-- **Bucket membership of two strings.** For $k \le m$ and distinct strings
$w \ne w'$ in $\{0,1\}^m$, exactly $2^{m^2 + m - 2k}$ of the $2^{m^2 + m}$ pairs $(A, b)$ satisfy
$h_{A,b}(w)_i = h_{A,b}(w')_i = 0$ for all $i < k$. -/
theorem card_hash_prefix_zero_pair_mul {m k : ℕ} (hk : k ≤ m) {w w' : Fin m → Bool}
    (hw : w ≠ w') :
    (univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
          ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false).card * 2 ^ k * 2 ^ k =
      2 ^ (m * m + m) := by
  obtain ⟨j₀, hj⟩ : ∃ j, w j ≠ w' j := by
    by_contra hne
    exact hw (funext fun j => not_not.1 fun h => hne ⟨j, h⟩)
  have hinner : ∀ A : Fin m → Fin m → Bool,
      (univ.filter fun b : Fin m → Bool => (∀ i : Fin m, i.val < k → hashBit A b w i = false) ∧
          ∀ i : Fin m, i.val < k → hashBit A b w' i = false).card * 2 ^ k =
        if ∀ i : Fin m, i.val < k → xor (linBit A w i) (linBit A w' i) = false then 2 ^ m
        else 0 := by
    intro A
    split_ifs with hD
    · rw [← card_shift_mul hk A w]
      congr 2
      refine Finset.filter_congr fun b _ => ⟨fun h => h.1, fun h => ⟨h, fun i hi => ?_⟩⟩
      have h₁ := h i hi
      rw [hashBit_eq] at h₁ ⊢
      exact bool_xor_false_trans h₁ (hD i hi)
    · rw [Finset.card_eq_zero.2, zero_mul]
      rw [Finset.filter_eq_empty_iff]
      intro b _ h
      exact hD fun i hi => by
        have h₁ := h.1 i hi
        have h₂ := h.2 i hi
        rw [hashBit_eq] at h₁ h₂
        exact bool_xor_false_cross h₁ h₂
  rw [card_filter_seed (fun A b => (∀ i : Fin m, i.val < k → hashBit A b w i = false) ∧
      ∀ i : Fin m, i.val < k → hashBit A b w' i = false), Finset.sum_mul, Finset.sum_mul]
  simp only [hinner]
  rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_right_comm,
    card_linear_mul hk hj, pow_add]

private theorem card_prefix_zero_rat {m k : ℕ} (hk : k ≤ m) (w : Fin m → Bool) :
    ((univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false).card : ℚ) =
      2 ^ (m * m + m) / 2 ^ k := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast card_hash_prefix_zero_mul hk w

private theorem card_prefix_zero_pair_rat {m k : ℕ} (hk : k ≤ m) {w w' : Fin m → Bool}
    (hw : w ≠ w') :
    ((univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
          ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false).card : ℚ) =
      2 ^ (m * m + m) / 2 ^ k / 2 ^ k := by
  rw [eq_div_iff (by positivity), eq_div_iff (by positivity)]
  exact_mod_cast card_hash_prefix_zero_pair_mul hk hw

/-! ### Moments of the bucket size -/

/-- **Mean bucket size.** For $k \le m$ and a finite set $S \subseteq \{0,1\}^m$, the bucket sizes
summed over all $2^{m^2 + m}$ pairs $(A, b)$ give
$\sum_{A,b} |S_{A,b,k}| = 2^{m^2 + m} \cdot |S| / 2^k$. -/
theorem sum_card_bucket {m : ℕ} (S : Finset (Fin m → Bool)) {k : ℕ} (hk : k ≤ m) :
    ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool), ((bucket S Ab.1 Ab.2 k).card : ℚ) =
      2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) := by
  simp only [bucket, Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole, card_prefix_zero_rat hk, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Second moment of the bucket size.** For $k \le m$ and a finite set
$S \subseteq \{0,1\}^m$, with $\mu = |S| / 2^k$ and $S_{A,b,k}$ the prefix bucket of level $k$,
$\sum_{A,b} |S_{A,b,k}|^2 \le 2^{m^2 + m} (\mu + \mu^2)$. -/
theorem sum_card_bucket_sq_le {m : ℕ} (S : Finset (Fin m → Bool)) {k : ℕ} (hk : k ≤ m) :
    ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool), ((bucket S Ab.1 Ab.2 k).card : ℚ) ^ 2 ≤
      2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) +
        2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) ^ 2 := by
  have hsq : ∀ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
      ((bucket S Ab.1 Ab.2 k).card : ℚ) ^ 2 =
        ∑ w ∈ S, ∑ w' ∈ S, if (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
          ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false then (1 : ℚ) else 0 := by
    intro Ab
    rw [bucket, Finset.natCast_card_filter, sq, Finset.sum_mul_sum]
    simp only [ite_zero_mul_ite_zero, mul_one]
  calc ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool), ((bucket S Ab.1 Ab.2 k).card : ℚ) ^ 2
      = ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool), ∑ w ∈ S, ∑ w' ∈ S,
          if (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
            ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun Ab _ => hsq Ab
    _ = ∑ w ∈ S, ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool), ∑ w' ∈ S,
          if (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
            ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false then (1 : ℚ) else 0 :=
        Finset.sum_comm
    _ = ∑ w ∈ S, ∑ w' ∈ S, ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
          if (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
            ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w ∈ S, ∑ w' ∈ S, ((univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
          (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
            ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false).card : ℚ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_boole _ _
    _ ≤ ∑ w ∈ S, ∑ w' ∈ S, ((2 : ℚ) ^ (m * m + m) / 2 ^ k / 2 ^ k +
          if w = w' then (2 : ℚ) ^ (m * m + m) / 2 ^ k else 0) := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => ?_
        by_cases hww : w = w'
        · rw [ite_eq_left hww]
          have hle : ((univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
              (∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false) ∧
                ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w' i = false).card : ℚ) ≤
              (univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
                ∀ i : Fin m, i.val < k → hashBit Ab.1 Ab.2 w i = false).card := by
            exact_mod_cast Finset.card_le_card fun Ab hAb => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAb ⊢
              exact hAb.1
          rw [card_prefix_zero_rat hk] at hle
          have h0 : (0 : ℚ) ≤ 2 ^ (m * m + m) / 2 ^ k / 2 ^ k := by positivity
          linarith
        · rw [ite_eq_right hww, add_zero, card_prefix_zero_pair_rat hk hww]
    _ = ∑ _w ∈ S, ((S.card : ℚ) * ((2 : ℚ) ^ (m * m + m) / 2 ^ k / 2 ^ k) +
          (2 : ℚ) ^ (m * m + m) / 2 ^ k) :=
        Finset.sum_congr rfl fun w hw => by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, ite_eq_left hw,
            nsmul_eq_mul]
    _ = 2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) +
          2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Chebyshev bound for the bucket size.** For $k \le m$, a finite set
$S \subseteq \{0,1\}^m$ and $\delta > 0$, write $\mu = |S| / 2^k$ and $S_{A,b,k}$ for the prefix
bucket of level $k$. Among the $2^{m^2 + m}$ pairs $(A, b)$, the number $N$ of pairs with
$\bigl|\,|S_{A,b,k}| - \mu\,\bigr| \ge \delta$ satisfies $N \delta^2 \le 2^{m^2 + m} \mu$. -/
theorem card_bad_bucket_le {m : ℕ} (S : Finset (Fin m → Bool)) {k : ℕ} (hk : k ≤ m) {δ : ℚ}
    (hδ : 0 < δ) :
    ((Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
        δ ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|).card : ℚ) * δ ^ 2 ≤
      2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) := by
  have hsum := sum_card_bucket S hk
  have hsq := sum_card_bucket_sq_le S hk
  have hcard : ((Finset.univ : Finset ((Fin m → Fin m → Bool) × (Fin m → Bool))).card : ℚ) =
      2 ^ (m * m + m) := by
    rw [Finset.card_univ, card_seed, Nat.cast_pow, Nat.cast_ofNat]
  have hexp : ∀ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
      (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k) ^ 2 =
        ((bucket S Ab.1 Ab.2 k).card : ℚ) ^ 2 +
          -2 * ((S.card : ℚ) / 2 ^ k) * ((bucket S Ab.1 Ab.2 k).card : ℚ) +
          ((S.card : ℚ) / 2 ^ k) ^ 2 := fun _ => by ring
  have hvar : ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
      (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k) ^ 2 ≤
        2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) := by
    calc ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
          (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k) ^ 2
        = ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
            ((bucket S Ab.1 Ab.2 k).card : ℚ) ^ 2 -
              2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) ^ 2 := by
          simp only [hexp]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, hcard, hsum]
          ring
      _ ≤ 2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) := by linarith
  calc ((Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
          δ ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|).card : ℚ) * δ ^ 2
      = ∑ _Ab ∈ Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
          δ ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|, δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ Ab ∈ Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
          δ ≤ |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|,
          (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k) ^ 2 := by
        refine Finset.sum_le_sum fun Ab hAb => ?_
        rw [← sq_abs (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k)]
        exact pow_le_pow_left₀ hδ.le (Finset.mem_filter.1 hAb).2 2
    _ ≤ ∑ Ab : (Fin m → Fin m → Bool) × (Fin m → Bool),
          (((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
    _ ≤ 2 ^ (m * m + m) * ((S.card : ℚ) / 2 ^ k) := hvar

end MetaMathlibExt.AffineHashGF2
