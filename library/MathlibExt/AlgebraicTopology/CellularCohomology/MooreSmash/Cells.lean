/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# The reduced cells of smash powers of a two-cell Moore space
-/

@[expose] public section
noncomputable section
namespace CellularCohomology.MooreSmash

-- The first summand means that the first factor uses its lower cell.
-- In the second summand it uses its upper cell, leaving one fewer upper cell for the tail.
def Face : ℕ → ℕ → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | k + 1, 0 => Face k 0
  | k + 1, j + 1 => Face k (j + 1) ⊕ Face k j

instance faceFintype : (k j : ℕ) → Fintype (Face k j)
  | 0, 0 => inferInstanceAs (Fintype Unit)
  | 0, _ + 1 => inferInstanceAs (Fintype Empty)
  | k + 1, 0 => faceFintype k 0
  | k + 1, j + 1 =>
    letI := faceFintype k (j + 1)
    letI := faceFintype k j
    inferInstanceAs (Fintype (Face k (j + 1) ⊕ Face k j))

/-- **The reduced cells of a Moore smash power are counted by binomial coefficients.**
For a smash of $k$ copies of a two-cell Moore space with lower degree $n>0$, each reduced
product cell uses one cell from each factor. The cells using $j$ upper cells lie in degree
$kn+j$ and number $\binom{k}{j}$. The empty word is the algebraic convention at $k=0$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310, for positive smash powers. The cell count is derived here. -/
theorem face_card : ∀ k j, Fintype.card (Face k j) = k.choose j
  | 0, 0 => rfl
  | 0, j + 1 => by change Fintype.card Empty = _; simp
  | k + 1, 0 => (face_card k 0).trans (by simp)
  | k + 1, j + 1 => by
    change Fintype.card (Face k (j + 1) ⊕ Face k j) = _
    rw [Fintype.card_sum, face_card, face_card, Nat.choose_succ_succ, Nat.add_comm]

abbrev Co (A : Type*) (k j : ℕ) := Face k j → A

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def diff (n : ℕ) : (k j : ℕ) → Co A k j → Co A k (j + 1)
  | 0, _, _ => fun e => nomatch e
  | k + 1, 0, x => Sum.elim ((-1 : ℤ) ^ n • diff n k 0 x) x
  | k + 1, j + 1, x => Sum.elim ((-1 : ℤ) ^ n • diff n k (j + 1) (x ∘ Sum.inl))
      ((x ∘ Sum.inl) - (-1 : ℤ) ^ n • diff n k j (x ∘ Sum.inr))

lemma diff_add (n : ℕ) : ∀ k j (x y : Co A k j), diff n k j (x+y) = diff n k j x + diff n k j y
  | 0, _, _, _ => funext fun e => nomatch e
  | k + 1, 0, x, y => by
    funext e; rcases e with a | b
    · have h := congrFun (diff_add n k 0 (show Co A k 0 from x) (show Co A k 0 from y)) a
      exact (congrArg ((-1 : ℤ) ^ n • ·) h).trans (zsmul_add ..)
    · rfl
  | k + 1, j + 1, x, y => by
    funext e; rcases e with a | b
    · change (-1 : ℤ) ^ n • diff n k (j + 1) ((x ∘ Sum.inl) + (y ∘ Sum.inl)) a = _
      rw [diff_add n k (j + 1) (x ∘ Sum.inl) (y ∘ Sum.inl)]; exact zsmul_add ..
    · change (x (.inl b) + y (.inl b)) -
          (-1 : ℤ) ^ n • diff n k j ((x ∘ Sum.inr) + (y ∘ Sum.inr)) b =
        (x (.inl b) - _) + (y (.inl b) - _)
      rw [diff_add n k j (x ∘ Sum.inr) (y ∘ Sum.inr), Pi.add_apply, zsmul_add]; abel

def operator (n k j : ℕ) : Co A k j →+ Co A k (j + 1) := AddMonoidHom.mk' _ (diff_add n k j)

lemma diff_natural (f : A →+ B) (n : ℕ) : ∀ k j (x : Co A k j),
    diff n k j (f ∘ x) = f ∘ diff n k j x
  | 0, _, _ => funext fun e => nomatch e
  | k + 1, 0, x => by
    funext e; rcases e with a | b
    · change (-1 : ℤ) ^ n • diff n k 0 (f ∘ x) a = f ((-1 : ℤ) ^ n • diff n k 0 x a)
      rw [diff_natural f n k 0 x, map_zsmul]; rfl
    · rfl
  | k + 1, j + 1, x => by
    funext e; rcases e with a | b
    · change (-1 : ℤ) ^ n • diff n k (j + 1) (f ∘ (x ∘ Sum.inl)) a = f ((-1 : ℤ) ^ n • _)
      rw [diff_natural f n k (j + 1) (x ∘ Sum.inl), map_zsmul]; rfl
    · change f (x (.inl b)) - (-1 : ℤ) ^ n • diff n k j (f ∘ (x ∘ Sum.inr)) b =
        f (x (.inl b) - (-1 : ℤ) ^ n • diff n k j (x ∘ Sum.inr) b)
      rw [diff_natural f n k j (x ∘ Sum.inr), map_sub, map_zsmul]; rfl

lemma square_zero (n : ℕ) : ∀ k j (x : Co A k j), diff n k (j + 1) (diff n k j x) = 0
  | 0, _, _ => funext fun e => nomatch e
  | k + 1, 0, x => by
    funext e; rcases e with a | b
    · change (-1 : ℤ) ^ n • operator n k 1 ((-1 : ℤ) ^ n • operator n k 0 x) a = 0
      rw [map_zsmul]; change (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • diff n k 1 (diff n k 0 x) a) = 0
      rw [square_zero n k 0 x]; simp
    · change (-1 : ℤ) ^ n • diff n k 0 x b - (-1 : ℤ) ^ n • diff n k 0 x b = 0
      exact sub_self _
  | k + 1, j + 1, x => by
    let u := x ∘ Sum.inl; let v := x ∘ Sum.inr
    funext e; rcases e with a | b
    · change (-1 : ℤ) ^ n • operator n k (j + 2) ((-1 : ℤ) ^ n • operator n k (j + 1) u) a = 0
      rw [map_zsmul]
      change (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • diff n k (j + 2) (diff n k (j + 1) u) a) = 0
      rw [square_zero n k (j + 1) u]; simp
    · change (-1 : ℤ) ^ n • diff n k (j + 1) u b - (-1 : ℤ) ^ n • operator n k (j + 1)
        (u - (-1 : ℤ) ^ n • operator n k j v) b = 0
      rw [map_sub, map_zsmul]; change _ - (-1 : ℤ) ^ n •
        (diff n k (j + 1) u b - (-1 : ℤ) ^ n • diff n k (j + 1) (diff n k j v) b) = 0
      rw [square_zero n k j v]; simp

end CellularCohomology.MooreSmash
