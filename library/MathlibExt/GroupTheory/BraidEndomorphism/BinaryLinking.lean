/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup
public import MathlibExt.GroupTheory.Coxeter.TypeA
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing

/-!
# Binary linking matrices

Work with the Artin group on `n` generators, hence `n + 1` strands. The integral Burau
matrix of a pure braid is `1 + 2D`. Reducing `D` modulo two retains not just additivity
and equivariance, but also commutation for commuting braids.
-/

public section

noncomputable section

namespace CoxeterMatrix.ArtinGroup.Braid

open Equiv Matrix

variable {n : ℕ}

local notation "B" => ArtinGroup (CoxeterMatrix.A n)
local notation "S" => Fin (n + 1)
local notation "σ" => ArtinGroup.of (CoxeterMatrix.A n)
local notation "F" => ZMod 2

private def lift {G : Type*} [Group G] (g : Fin n → G)
    (braid : ∀ i j : Fin n, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (far : ∀ i j : Fin n, i.val + 2 ≤ j.val → Commute (g i) (g j)) : B →* G := by
  refine PresentedGroup.toGroup (f := g) ?_
  rintro r ⟨i, j, hij, _, rfl⟩
  rw [artinRelation, map_mul, map_inv, mul_inv_eq_one, map_alternatingWord,
    map_alternatingWord, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  rw [show (CoxeterMatrix.A n) i j = if i = j then 1 else
    if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 from rfl, ite_eq_right hij]
  split_ifs with h
  · rcases h with h | h
    · simpa [alternatingWord, mul_assoc] using (braid j i h).symm
    · simpa [alternatingWord, mul_assoc] using braid i j h
  · have hc : Commute (g i) (g j) := by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact far i j (by omega)
      · exact (far j i (by omega)).symm
    simpa [alternatingWord] using hc.eq

/-- The strand permutation of a braid on `n + 1` strands. -/
def strand (n : ℕ) : ArtinGroup (CoxeterMatrix.A n) →* Perm (Fin (n + 1)) :=
  lift (fun i => swap i.castSucc i.succ) (by
    intro i j hij
    have h : j.castSucc = i.succ := Fin.ext hij.symm
    have h₁ : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    have h₂ : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
    have h₃ : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
    rw [h, swap_mul_swap_mul_swap h₁ h₃, swap_comm i.castSucc i.succ,
      swap_comm i.succ j.succ, swap_mul_swap_mul_swap h₂.symm h₃.symm, swap_comm]) (by
    intro i j h
    apply Perm.Disjoint.commute
    apply Perm.disjoint_swap_swap
    simp [Fin.ext_iff]
    omega)

/-- The `i`th Artin generator exchanges strands `i` and `i + 1`. -/
@[simp] theorem strand_of (i : Fin n) : strand n (σ i) = swap i.castSucc i.succ := by
  unfold strand lift
  exact PresentedGroup.toGroup.of _

section Block

variable {I : Type*} [DecidableEq I]

private def twist (i j : I) (x : I → ℤ) (a : I) : ℤ :=
  if a = i then 2 * x i - x j else if a = j then x i else x a

private def block (i j : I) (h : i ≠ j) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) where
  toFun := twist i j
  invFun := twist j i
  left_inv x := by
    funext a
    simp only [twist, h.symm, ↓reduceIte, sub_sub_cancel]
    split_ifs <;> subst_vars <;> simp
  right_inv x := by
    funext a
    simp only [twist, h, ↓reduceIte, sub_sub_cancel]
    split_ifs <;> subst_vars <;> simp
  map_add' x y := by funext a; simp [twist]; split_ifs <;> ring
  map_smul' c x := by funext a; simp [twist]; split_ifs <;> ring

private theorem braid (i j k : I) (h : i ≠ j) (l : j ≠ k) (m : i ≠ k) :
    block i j h * block j k l * block i j h = block j k l * block i j h * block j k l := by
  apply LinearEquiv.ext
  intro x
  change twist i j (twist j k (twist i j x)) = twist j k (twist i j (twist j k x))
  funext a
  simp only [twist, h, ↓reduceIte, m, h.symm, m.symm, l.symm]
  split_ifs <;> first | ring1 | grind

private theorem far (i j k l : I) (h : i ≠ j) (h' : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) : Commute (block i j h) (block k l h') := by
  change _ * _ = _ * _
  apply LinearEquiv.ext
  intro x
  change twist i j (twist k l x) = twist k l (twist i j x)
  funext a
  simp [twist, hik, hil, hjk, hjl, hik.symm, hil.symm, hjk.symm, hjl.symm]
  split_ifs <;> grind

private theorem square (i j : I) (h : i ≠ j) (x : I → ℤ) (a : I) :
    ((block i j h) ^ 2) x a = x a + 2 * (if a = i ∨ a = j then x i - x j else 0) := by
  rw [sq]
  change twist i j (twist i j x) a = _
  simp only [twist, ↓reduceIte, h.symm, mul_ite, mul_zero]
  split_ifs <;> subst_vars <;> first | ring1 | grind

private theorem swap_mod_two (i j : I) (h : i ≠ j) (x : I → ℤ) (a : I) :
    (block i j h x a : F) = (x (swap i j a) : F) := by
  change (twist i j x a : F) = _
  simp [twist, swap_apply_def]
  split_ifs <;> simp [CharTwo.two_eq_zero, CharTwo.neg_eq]

end Block

private def action (n : ℕ) : ArtinGroup (CoxeterMatrix.A n) →*
    ((Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ)) :=
  lift (fun i => block i.castSucc i.succ Fin.castSucc_lt_succ.ne) (by
    intro i j h
    have e : i.succ = j.castSucc := Fin.ext h
    have h' : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
    have h'' : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
    simpa only [e] using braid _ _ _ Fin.castSucc_lt_succ.ne h' h'') (by
    intro i j h
    apply far <;> simp [Fin.ext_iff] <;> omega)

private theorem action_of (i : Fin n) :
    action n (σ i) = block i.castSucc i.succ Fin.castSucc_lt_succ.ne := by
  unfold action lift
  exact PresentedGroup.toGroup.of _

/-- The integral unreduced Burau representation at `−1`, with generators acting on
successive pairs by `(x, y) ↦ (2x − y, x)`. -/
def burau (n : ℕ) : ArtinGroup (CoxeterMatrix.A n) →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ where
  toFun p := LinearMap.toMatrix' (action n p).toLinearMap
  map_one' := by rw [map_one]; exact LinearMap.toMatrix'_one
  map_mul' p q := by rw [map_mul]; exact LinearMap.toMatrix'_comp _ _

private abbrev red : Matrix S S ℤ →+* Matrix S S F := (Int.castRingHom F).mapMatrix

/-- Reducing the Burau matrix modulo two gives the matrix of the strand permutation. -/
theorem burau_mod_two (p : B) :
    (Int.castRingHom F).mapMatrix (burau n p) = permMatrixHom (strand n p) := by
  suffices h : red.toMonoidHom.comp (burau n) = permMatrixHom.comp (strand n) from
    DFunLike.congr_fun h p
  have gen : Subgroup.closure (Set.range σ) = ⊤ := PresentedGroup.closure_range_of _
  apply MonoidHom.eq_of_eqOn_dense gen
  rintro _ ⟨i, rfl⟩
  ext a b
  change ((LinearMap.toMatrix' (action n (σ i)).toLinearMap a b : ℤ) : F) =
    (strand n (σ i))⁻¹.permMatrix F a b
  rw [LinearMap.toMatrix'_apply, action_of, strand_of, swap_inv, LinearEquiv.coe_coe,
    swap_mod_two]
  simp [Perm.permMatrix, Pi.single_apply, eq_comm]

private def half (p : B) : Matrix S S ℤ := Matrix.of fun i j => (burau n p - 1) i j / 2

private theorem expand {p : B} (hp : strand n p = 1) :
    burau n p = 1 + (half p + half p) := by
  have h : red (burau n p - 1) = 0 := by
    rw [map_sub, map_one, burau_mod_two, hp, map_one, sub_self]
  ext i j
  have h' : ((burau n p - 1) i j : F) = 0 := congrArg (fun M : Matrix S S F => M i j) h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  simp only [half, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Nat.cast_ofNat] at *
  omega

/-- Subtract the identity from the integral Burau matrix of a braid, divide each entry
by two with integer division, then reduce modulo two. For pure braids the division
is exact and this is the binary linking matrix. -/
def link (p : B) : Matrix S S F := red (half p)

private theorem link_of_eq {p : B} {D : Matrix S S ℤ} (h : burau n p = 1 + (D + D)) :
    link p = red D := by
  apply congrArg red
  ext i j
  simp only [half, h, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  omega

/-- The linking matrix is additive on products of pure braids. -/
theorem link_mul {p q : B} (hp : strand n p = 1) (hq : strand n q = 1) :
    link (p * q) = link p + link q := by
  have e : burau n (p * q) = 1 + ((half p + burau n p * half q) +
      (half p + burau n p * half q)) := by
    rw [map_mul, expand hq, expand hp]
    noncomm_ring
  rw [link_of_eq e, map_add, map_mul, burau_mod_two, hp, map_one, one_mul]
  rfl

/-- Conjugation of a pure braid transports both indices by the strand permutation. -/
theorem link_conj (g : B) {p : B} (hp : strand n p = 1) (i j : S) :
    link (g * p * g⁻¹) (strand n g i) (strand n g j) = link p i j := by
  let D := burau n g * half p * burau n g⁻¹
  have e : burau n (g * p * g⁻¹) = 1 + (D + D) := by
    rw [map_mul, map_mul, expand hp, mul_add, mul_one, add_mul, ← map_mul, mul_inv_cancel,
      map_one, mul_add, add_mul]
  rw [link_of_eq e]
  unfold D
  rw [map_mul, map_mul, burau_mod_two, burau_mod_two, map_inv, permMatrixHom_apply,
    permMatrixHom_apply, inv_inv, Perm.permMatrix, Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  simp [link]

/-- Commuting pure braids have commuting linking matrices. -/
theorem link_commute {p q : B} (hp : strand n p = 1) (hq : strand n q = 1)
    (h : Commute p q) : Commute (link p) (link q) := by
  have he := (h.map (burau n)).eq
  rw [expand hp, expand hq] at he
  have hc : Commute (half p) (half q) := by
    change _ * _ = _ * _
    simp only [add_mul, one_mul, mul_add, mul_one] at he
    ext i j
    have hv := congrArg (fun M : Matrix S S ℤ => M i j) he
    simp only [Matrix.add_apply] at hv
    omega
  exact hc.map red

section Pairs

variable {I : Type*} [DecidableEq I]

/-- The incidence vector of the set `{a, c}` over the two-element field. -/
@[expose] def pair (a c : I) : I → F := fun i => if i = a ∨ i = c then 1 else 0

/-- The outer square of the incidence vector of `{a, c}`. -/
@[expose] def edge (a c : I) : Matrix I I F := Matrix.of fun i j => pair a c i * pair a c j

/-- Squaring an Artin generator gives the linking matrix of its adjacent pair. -/
theorem link_sq (i : Fin n) : link (σ i ^ 2) = edge i.castSucc i.succ := by
  let D : Matrix S S ℤ := Matrix.of fun a b => if a = i.castSucc ∨ a = i.succ then
    ((Pi.single b 1 : S → ℤ) i.castSucc - (Pi.single b 1 : S → ℤ) i.succ) else 0
  have e : burau n (σ i ^ 2) = 1 + (D + D) := by
    ext a b
    change LinearMap.toMatrix' (action n (σ i ^ 2)).toLinearMap a b = _
    rw [LinearMap.toMatrix'_apply, map_pow, action_of, LinearEquiv.coe_coe, square]
    simp [D, Matrix.one_apply, Pi.single_apply, two_mul]
    split <;> simp
  rw [link_of_eq e]
  ext a b
  change (D a b : F) = _
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simp [D, edge, pair, Pi.single_apply, CharTwo.sub_eq_add]
  split_ifs <;> simp_all
  grind

variable [Fintype I]

/-- On a square matrix over the two-element field, add `b` times the sum of the two
corresponding diagonal entries to each off-diagonal entry. Multiply the diagonal by
`1 + b` in odd dimension and leave it unchanged in even dimension. -/
@[expose] def shear (b : F) (M : Matrix I I F) : Matrix I I F :=
  M + b • Matrix.of fun i j => M i i + M j j + if i = j then (Fintype.card I : F) * M i i else 0

/-- The modification of linking matrices by `shear b` is additive. -/
theorem shear_add (b : F) (M N : Matrix I I F) :
    shear b (M + N) = shear b M + shear b N := by
  ext i j
  simp [shear]
  split <;> ring

/-- In even dimension applying the same shear twice leaves every matrix unchanged. -/
theorem shear_twice (he : Even (Fintype.card I)) (b : F) (M : Matrix I I F) :
    shear b (shear b M) = M := by
  have hn := ZMod.natCast_eq_zero_iff_even.mpr he
  ext i j
  simp [shear, hn, CharTwo.add_self_eq_zero, add_assoc]

private theorem odd_case {a c d e : I} (had : a ≠ d) (hae : a ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (ho : Odd (Fintype.card I)) (b : F)
    (h : Commute (shear b (edge a c)) (shear b (edge d e))) : b = 0 := by
  by_contra hb
  have he : b = 1 := (show ∀ x : F, x ≠ 0 → x = 1 by decide) _ hb
  subst b
  have hn : (Fintype.card I : F) = 1 := by
    obtain ⟨t, ht⟩ := ho
    simp [ht, CharTwo.two_eq_zero]
  let M := shear 1 (edge a c)
  let N := shear 1 (edge d e)
  have entry : (M * N) a d = (N * M) a d := congrArg (fun A : Matrix I I F => A a d) h.eq
  rw [Matrix.mul_apply, Matrix.mul_apply] at entry
  have f (k : I) : M a k * N k d = (if k = a ∨ k = d then 0 else 1) := by
    have hl : M a k = if k = a then 0 else 1 := by
      by_cases h : k = a
      · subst k; simp [M, shear, edge, pair, hn, CharTwo.add_self_eq_zero]
      · simp [M, shear, edge, pair, h, Ne.symm h, hn]
        split <;> simp [CharTwo.add_self_eq_zero]
    have hr : N k d = if k = d then 0 else 1 := by
      by_cases h : k = d
      · subst k; simp [N, shear, edge, pair, hn, CharTwo.add_self_eq_zero]
      · simp [N, shear, edge, pair, h, hn]
        split <;> simp [CharTwo.add_self_eq_zero]
    rw [hl, hr]
    split_ifs <;> simp <;> grind
  have r (k : I) : N a k * M k d = 0 := by
    simp [N, M, shear, edge, pair, had, hae, had.symm, hcd.symm]
    split_ifs <;> grind
  have p (k : I) : (if k = a ∨ k = d then 0 else 1 : F) =
      1 - (if a = k then 1 else 0) - (if d = k then 1 else 0) := by
    split_ifs <;> grind
  simp_rw [f, r, p] at entry
  simp [Finset.sum_sub_distrib, hn] at entry

end Pairs

/-- In odd degree, if two commuting pure braids have linking matrices obtained by
applying the same shear to the outer squares for two disjoint nonempty sets `{a, c}`
and `{d, e}`, its parameter is zero. -/
theorem disjoint_obstruction {p q : B} (hp : strand n p = 1) (hq : strand n q = 1)
    (h : Commute p q) {a c d e : S} (had : a ≠ d) (hae : a ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (ho : Odd (n + 1)) (b : F)
    (hp' : link p = shear b (edge a c)) (hq' : link q = shear b (edge d e)) : b = 0 := by
  apply odd_case had hae hcd hce (by simpa using ho) b
  rw [← hp', ← hq']
  exact link_commute hp hq h

end CoxeterMatrix.ArtinGroup.Braid
