/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The Gaussian extension of a Lie ring

`Cx L = L × L` with the bracket `⁅(a, b), (c, d)⁆ = (⁅a, c⁆ - ⁅b, d⁆, ⁅a, d⁆ + ⁅b, c⁆)` is a Lie
ring, a model of `L ⊗ ℤ[i]` in which `i` acts as `J (a, b) = (-b, a)`. Pairs replace the tensor
product of `LieAlgebra.ExtendScalars` because the proofs use the two components.

An additive map `s` of `L` extends to `Cx L` by components (`ext'`). Its weight spaces `W s k = {u
| ext' s u = Jpow k u}` depend only on `k` modulo four (`W_four`) and, if `s` preserves brackets,
satisfy `⁅W s i, W s j⁆ ⊆ W s (i + j)` (`lie_mem_W`). Their sum need not be direct, nor all of `Cx
L`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GaussianExtension

section Basic

variable (L : Type*) [AddCommGroup L]

/-- The Gaussian extension of the Lie ring `L`: pairs `(a, b)` of elements of `L`, read as
`a + b i`. -/
def Cx : Type _ := L × L

/-- The additive commutative group structure of the Gaussian extension, by components. -/
instance instAddCommGroupCx : AddCommGroup (Cx L) := inferInstanceAs (AddCommGroup (L × L))

variable {L}

/-- The element with components `a`, `b`. -/
def mk (a b : L) : Cx L := (a, b)

/-- The first component of an element of the Gaussian extension. -/
def re (u : Cx L) : L := Prod.fst (α := L) (β := L) u

/-- The second component of an element of the Gaussian extension. -/
def im (u : Cx L) : L := Prod.snd (α := L) (β := L) u

omit [AddCommGroup L] in
/-- The first component of the element with components `a`, `b`. -/
@[simp] theorem re_mk (a b : L) : re (mk a b) = a := rfl

omit [AddCommGroup L] in
/-- The second component of the element with components `a`, `b`. -/
@[simp] theorem im_mk (a b : L) : im (mk a b) = b := rfl

/-- The first component of a sum. -/
@[simp] theorem re_add (u v : Cx L) : re (u + v) = re u + re v := rfl

/-- The second component of a sum. -/
@[simp] theorem im_add (u v : Cx L) : im (u + v) = im u + im v := rfl

/-- The first component of the opposite. -/
@[simp] theorem re_neg (u : Cx L) : re (-u) = -re u := rfl

/-- The second component of the opposite. -/
@[simp] theorem im_neg (u : Cx L) : im (-u) = -im u := rfl

/-- The first component of zero. -/
@[simp] theorem re_zero : re (0 : Cx L) = 0 := rfl

/-- The second component of zero. -/
@[simp] theorem im_zero : im (0 : Cx L) = 0 := rfl

omit [AddCommGroup L] in
/-- Two elements with the same components are equal. -/
theorem ext {u v : Cx L} (h1 : re u = re v) (h2 : im u = im v) : u = v := Prod.ext h1 h2

end Basic

variable {L : Type*} [LieRing L]

/-- The bracket of the Gaussian extension, which extends the bracket of `L` with `i² = -1`. -/
instance instBracketCx : Bracket (Cx L) (Cx L) where
  bracket u v := mk (⁅re u, re v⁆ - ⁅im u, im v⁆) (⁅re u, im v⁆ + ⁅im u, re v⁆)

/-- The first component of a bracket: `⁅re u, re v⁆ - ⁅im u, im v⁆`. -/
@[simp] theorem re_lie (u v : Cx L) : re ⁅u, v⁆ = ⁅re u, re v⁆ - ⁅im u, im v⁆ := rfl

/-- The second component of a bracket: `⁅re u, im v⁆ + ⁅im u, re v⁆`. -/
@[simp] theorem im_lie (u v : Cx L) : im ⁅u, v⁆ = ⁅re u, im v⁆ + ⁅im u, re v⁆ := rfl

/-- The Gaussian extension is a Lie ring. -/
instance instLieRingCx : LieRing (Cx L) where
  add_lie u v w := ext (by simp only [re_lie, re_add, im_add, add_lie]; abel)
    (by simp only [im_lie, re_add, im_add, add_lie]; abel)
  lie_add u v w := ext (by simp only [re_lie, re_add, im_add, lie_add]; abel)
    (by simp only [im_lie, re_add, im_add, lie_add]; abel)
  lie_self u := ext (by simp only [re_lie, lie_self, sub_self, re_zero])
    (by simp only [im_lie, im_zero]; rw [← lie_skew (re u), neg_add_cancel])
  leibniz_lie u v w := ext
    (by
      simp only [re_lie, im_lie, re_add, lie_sub, lie_add, sub_lie, add_lie, lie_lie]
      abel)
    (by
      simp only [re_lie, im_lie, im_add, lie_sub, lie_add, sub_lie, add_lie, lie_lie]
      abel)

/-- Multiplication by `i` on the Gaussian extension. -/
def J : Cx L →+ Cx L where
  toFun u := mk (-im u) (re u)
  map_zero' := ext (by simp) (by simp)
  map_add' u v := ext (by simp [add_comm]) (by simp)

/-- The first component of `i u`. -/
@[simp] theorem re_J (u : Cx L) : re (J u) = -im u := rfl

/-- The second component of `i u`. -/
@[simp] theorem im_J (u : Cx L) : im (J u) = re u := rfl

/-- Multiplying twice by `i` changes the sign. -/
theorem J_J (u : Cx L) : J (J u) = -u := ext (by simp) (by simp)

/-- The bracket is linear over `i` in the first argument. -/
theorem J_lie (u v : Cx L) : ⁅J u, v⁆ = J ⁅u, v⁆ :=
  ext (by simp only [re_lie, im_lie, re_J, im_J, neg_lie]; abel)
    (by simp only [re_lie, im_lie, re_J, im_J, neg_lie]; abel)

private theorem lie_J (u v : Cx L) : ⁅u, J v⁆ = J ⁅u, v⁆ :=
  ext (by simp only [re_lie, im_lie, re_J, im_J, lie_neg]; abel)
    (by simp only [re_lie, im_lie, re_J, im_J, lie_neg]; abel)

/-- The `n`-th power of `J`, for a natural number `n`. -/
private def Jn : ℕ → (Cx L →+ Cx L)
  | 0 => AddMonoidHom.id _
  | n + 1 => J.comp (Jn n)

private theorem Jn_succ (n : ℕ) (u : Cx L) : Jn (n + 1) u = J (Jn n u) := rfl

private theorem Jn_add (a b : ℕ) (u : Cx L) : Jn a (Jn b u) = Jn (a + b) u := by
  induction a with
  | zero => simp [Jn]
  | succ a ih => rw [Jn_succ, ih, show a + 1 + b = a + b + 1 by omega, Jn_succ]

private theorem Jn_four (n : ℕ) (u : Cx L) : Jn (n + 4) u = Jn n u := by
  rw [← Jn_add n 4]
  congr 1
  simp only [Jn, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, J_J, neg_neg]

private theorem Jn_mod (n : ℕ) (u : Cx L) : Jn n u = Jn (n % 4) u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [Jn_four, ih k (by omega), Nat.add_mod_right]

private theorem Jn_lie_left (n : ℕ) (u v : Cx L) : ⁅Jn n u, v⁆ = Jn n ⁅u, v⁆ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Jn_succ, J_lie, ih, Jn_succ]

private theorem Jn_lie_right (n : ℕ) (u v : Cx L) : ⁅u, Jn n v⁆ = Jn n ⁅u, v⁆ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Jn_succ, lie_J, ih, Jn_succ]

/-- The `k`-th power of `J`, for an integer `k` taken modulo four. -/
@[no_expose] def Jpow (k : ℤ) : Cx L →+ Cx L := Jn (k % 4).toNat

private theorem Jpow_lie_left (k : ℤ) (u v : Cx L) : ⁅Jpow k u, v⁆ = Jpow k ⁅u, v⁆ :=
    Jn_lie_left _ u v

private theorem Jpow_lie_right (k : ℤ) (u v : Cx L) : ⁅u, Jpow k v⁆ = Jpow k ⁅u, v⁆ :=
    Jn_lie_right _ u v

private theorem Jpow_add (i j : ℤ) (u : Cx L) : Jpow i (Jpow j u) = Jpow (i + j) u := by
  unfold Jpow
  rw [Jn_add, Jn_mod, Jn_mod ((i + j) % 4).toNat]
  congr 2
  have hi := Int.emod_nonneg i (by norm_num : (4 : ℤ) ≠ 0)
  have hj := Int.emod_nonneg j (by norm_num : (4 : ℤ) ≠ 0)
  have hij := Int.emod_nonneg (i + j) (by norm_num : (4 : ℤ) ≠ 0)
  have ha : ((i % 4).toNat : ℤ) = i % 4 := Int.toNat_of_nonneg hi
  have hb : ((j % 4).toNat : ℤ) = j % 4 := Int.toNat_of_nonneg hj
  have hc : (((i + j) % 4).toNat : ℤ) = (i + j) % 4 := Int.toNat_of_nonneg hij
  generalize (i % 4).toNat = a at ha ⊢
  generalize (j % 4).toNat = b at hb ⊢
  generalize ((i + j) % 4).toNat = c at hc ⊢
  omega

private theorem Jpow_four (k : ℤ) : (Jpow (k + 4) : Cx L →+ Cx L) = Jpow k := by
  unfold Jpow
  rw [Int.add_emod_right]

/-- The power of `J` of exponent zero is the identity. -/
theorem Jpow_zero : (Jpow 0 : Cx L →+ Cx L) = AddMonoidHom.id _ := by rfl

/-- The power of `J` of exponent two changes the sign. -/
theorem Jpow_two (u : Cx L) : Jpow 2 u = -u := by
  change J (J u) = -u
  exact J_J u

private theorem Jpow_one (u : Cx L) : Jpow 1 u = J u := rfl

private theorem Jpow_neg_one (u : Cx L) : Jpow (-1) u = -J u := by
  change Jn 3 u = -J u
  simp only [Jn, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, J_J, map_neg]

/-- The extension of an additive map `s` of `L` to the Gaussian extension, by components. -/
def ext' (s : L →+ L) : Cx L →+ Cx L := AddMonoidHom.prodMap s s

/-- The first component of the extension of a map. -/
@[simp] theorem re_ext' (s : L →+ L) (u : Cx L) : re (ext' s u) = s (re u) := rfl

/-- The second component of the extension of a map. -/
@[simp] theorem im_ext' (s : L →+ L) (u : Cx L) : im (ext' s u) = s (im u) := rfl

/-- The extension of a map that preserves brackets preserves brackets. -/
theorem ext'_lie (s : L →+ L) (hs : ∀ a b : L, s ⁅a, b⁆ = ⁅s a, s b⁆) (u v : Cx L) :
    ext' s ⁅u, v⁆ = ⁅ext' s u, ext' s v⁆ := ext (by simp [hs]) (by simp [hs])

/-- The extension of an additive map commutes with multiplication by `i`. -/
theorem ext'_J (s : L →+ L) (u : Cx L) : ext' s (J u) = J (ext' s u) := ext (by simp) (by simp)

/-- The weight space of an additive map `s` of `L` at `k`: the `u ∈ Cx L` with `ext' s u = Jpow k
u`. -/
def W (s : L →+ L) (k : ℤ) : AddSubgroup (Cx L) := (ext' s).eqLocus (Jpow k)

/-- An element `u` lies in `W s k` exactly when `ext' s u = Jpow k u`. -/
theorem mem_W {s : L →+ L} {k : ℤ} {u : Cx L} : u ∈ W s k ↔ ext' s u = Jpow k u := Iff.rfl

/-- The weight spaces are periodic modulo four: `W s (k + 4) = W s k`. -/
theorem W_four (s : L →+ L) (k : ℤ) : W s (k + 4) = W s k := by
  ext u
  rw [mem_W, mem_W, Jpow_four]

/-- If `s` preserves brackets, the weight of a bracket is the sum of the weights. -/
theorem lie_mem_W {s : L →+ L} (hs : ∀ a b : L, s ⁅a, b⁆ = ⁅s a, s b⁆) {i j : ℤ} {u v : Cx L}
    (hu : u ∈ W s i) (hv : v ∈ W s j) : ⁅u, v⁆ ∈ W s (i + j) := by
  rw [mem_W, ext'_lie s hs, mem_W.mp hu, mem_W.mp hv, Jpow_lie_left, Jpow_lie_right, Jpow_add,
    add_comm]

/-- An element has weight zero exactly when `s` fixes both its components. -/
theorem mem_W_zero {s : L →+ L} {u : Cx L} : u ∈ W s 0 ↔ s (re u) = re u ∧ s (im u) = im u := by
  rw [mem_W, Jpow_zero]
  constructor
  · intro h
    exact ⟨congrArg re h, congrArg im h⟩
  · rintro ⟨h1, h2⟩
    exact ext h1 h2

/-- Let `u` be an element on which the square of `ext' s` is `-1`, and let `half` be an additive map
that divides by two and commutes with `ext' s` and `J`. Then `half (u - J (ext' s u))` has weight
`1`, `half (u + J (ext' s u))` has weight `-1`, and their sum is `u`. -/
theorem mem_W_one_add {s : L →+ L} (half : Cx L →+ Cx L) (hhalf : ∀ u, half u + half u = u)
    (hhs : ∀ u, half (ext' s u) = ext' s (half u)) (hhJ : ∀ u, half (J u) = J (half u)) {u : Cx L}
    (hu : ext' s (ext' s u) = -u) :
    half (u - J (ext' s u)) ∈ W s 1 ∧ half (u + J (ext' s u)) ∈ W s (-1) ∧
      half (u - J (ext' s u)) + half (u + J (ext' s u)) = u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_W, Jpow_one, ← hhs, ← hhJ]
    congr 1
    rw [map_sub, map_sub, ext'_J, hu, J_J, map_neg]
    abel
  · rw [mem_W, Jpow_neg_one, ← hhs, ← hhJ, ← map_neg]
    congr 1
    rw [map_add, map_add, ext'_J, hu, J_J, map_neg]
    abel
  · rw [← map_add]
    have h4 : u - J (ext' s u) + (u + J (ext' s u)) = u + u := by abel
    rw [h4, map_add, hhalf u]

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.GaussianExtension
