/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Basic
import Mathlib.Tactic.Group

/-!
# Forgetting one strand of a braid

For a braid `g` on `m + 2` strands and a position `j`, the element `coc m g j` of the semidirect
product `Em m` of the free group and `Br m` records the braid that is left when the strand of `g`
that ends at `j` is forgotten, and how the forgotten strand winds around the others.

## Main definitions

* `coc m g j`: the strand-forgetting cocycle.
* `tt m k`: the braid `s_{k-1} ⋯ s_0`, which moves the strand at position `0` to position `k`.
* `wind m`: the homomorphism from the free group that sends `X_k` to the full twist of the strand at
  position `0` around the strand at position `k + 1`.
* `sh m`: add one strand on the left, `s m k ↦ s (m + 1) (k + 1)`.
* `emb m`: the homomorphism `Em m →* Br (m + 1)` made of `wind (m + 1)` and `sh m`.

## Main statements

* `coc_mul`: the cocycle identity.
* `reconstruct`: a braid is determined by the value of the cocycle at one position and by the
  position where the forgotten strand starts.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)

/-! ### Cocycles with values in a group -/

/- The wreath product of `E` with the permutations of `ℕ`, acting on the index type `X`. -/
abbrev Wr (X E : Type) [MulAction (Equiv.Perm ℕ) X] [Group E] : Type :=
  (X → E) ⋊[mulAutArrow] Equiv.Perm ℕ

/-- The first component of a product in the wreath product, at `j`. This is a corollary of
`SemidirectProduct.mul_left`. -/
theorem wr_mul_left {X E : Type} [MulAction (Equiv.Perm ℕ) X] [Group E] (x y : Wr X E) (j : X) :
    (x * y).left j = x.left j * y.left (x.right⁻¹ • j) :=
  congrFun (SemidirectProduct.mul_left x y) j

/-! ### The semidirect product of the free group and the braid group -/

/- The semidirect product of a free group and the braid group, for the Artin action. -/
abbrev Em (m : ℕ) : Type := FreeGroup ℕ ⋊[rho m] Br m

theorem inr_mul_inl {m : ℕ} (b : Br m) (w : FreeGroup ℕ) :
    (inr b * inl w : Em m) = inl (rho m b w) * inr b := by
  rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]

/- The value of the strand-forgetting cocycle on the generator `s_k`, at the end position `j`. -/
def strandVal (m k j : ℕ) : Em m :=
  if m + 1 < j then 1 else if j < k then inr (s m (k - 1)) else if j = k then inl (of k)
    else if j = k + 1 then 1 else inr (s m k)

theorem strandVal_out {m k j : ℕ} (h : m + 1 < j) : strandVal m k j = 1 := by
  simp [strandVal, h]

theorem strandVal_lt {m k j : ℕ} (h : j ≤ m + 1) (h' : j < k) :
    strandVal m k j = inr (s m (k - 1)) := by
  simp [strandVal, h', show ¬ m + 1 < j by omega]

theorem strandVal_self {m k : ℕ} (h : k ≤ m + 1) : strandVal m k k = inl (of k) := by
  simp [strandVal, show ¬ m + 1 < k by omega]

theorem strandVal_succ {m k : ℕ} : strandVal m k (k + 1) = 1 := by
  simp [strandVal]

theorem strandVal_gt {m k j : ℕ} (h : j ≤ m + 1) (h' : k + 1 < j) :
    strandVal m k j = inr (s m k) := by
  simp [strandVal, show ¬ m + 1 < j by omega, show ¬ j < k by omega, show j ≠ k by omega,
    show j ≠ k + 1 by omega]

/- The wreath product element attached to a generator. -/
def strandGen (m k : ℕ) : Wr ℕ (Em m) := ⟨strandVal m k, Equiv.swap k (k + 1)⟩

/-- The transposition of `k` and `k + 1` fixes every other `j`, by
`Equiv.swap_apply_of_ne_of_ne`. -/
theorem swap_ne {k j : ℕ} (h : j ≠ k) (h' : j ≠ k + 1) : Equiv.swap k (k + 1) j = j :=
  Equiv.swap_apply_of_ne_of_ne h h'

theorem strandGen_braid {m k : ℕ} (h : k + 1 < m + 1) :
    strandGen m k * strandGen m (k + 1) * strandGen m k =
      strandGen m (k + 1) * strandGen m k * strandGen m (k + 1) := by
  refine SemidirectProduct.ext (funext fun j => ?_) (swap_braid k)
  simp only [wr_mul_left, SemidirectProduct.mul_right, mul_inv_rev, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply]
  simp only [strandGen, Equiv.swap_inv]
  rcases lt_or_ge (m + 1) j with hj | hj
  · have e1 : Equiv.swap k (k + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap (k + 1) (k + 1 + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_out hj]
  rcases lt_or_ge j k with h1 | h1
  · have e1 : Equiv.swap k (k + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap (k + 1) (k + 1 + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_lt hj h1, strandVal_lt hj (show j < k + 1 by omega)]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    simp only [← map_mul, Nat.add_sub_cancel]
    rw [s_braid (by omega)]
  have e2 : Equiv.swap (k + 1) (k + 1 + 1) k = k := swap_ne (by omega) (by omega)
  have e1 : Equiv.swap k (k + 1) (k + 1 + 1) = k + 1 + 1 := swap_ne (by omega) (by omega)
  have v1 : strandVal m (k + 1) k = inr (s m k) := by
    rw [strandVal_lt (by omega) (by omega), Nat.add_sub_cancel]
  rcases eq_or_ne j k with rfl | h2
  · have v2 : strandVal m j (j + 1 + 1) = inr (s m j) := strandVal_gt (by omega) (by omega)
    simp only [Equiv.swap_apply_left, e2, strandVal_self (show j ≤ m + 1 by omega),
      strandVal_self (show j + 1 ≤ m + 1 by omega), v1, v2]
    rw [mul_assoc (inr (s m j)), ← map_mul inl, inr_mul_inl, rho_s (by omega),
      map_mul (artinAut j), artinAut_self, artinAut_succ]
    congr 2
    group
  rcases eq_or_ne j (k + 1) with rfl | h3
  · have v2 : strandVal m k (k + 1 + 1) = inr (s m k) := strandVal_gt (by omega) (by omega)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, e2, e1,
      strandVal_self (show k ≤ m + 1 by omega), strandVal_self (show k + 1 ≤ m + 1 by omega), v1,
      v2, strandVal_succ, one_mul, mul_one]
    rw [inr_mul_inl, rho_s (by omega), artinAut_self]
  rcases eq_or_ne j (k + 1 + 1) with rfl | h4
  · have v2 : strandVal m k (k + 1 + 1) = inr (s m k) := strandVal_gt (by omega) (by omega)
    simp only [Equiv.swap_apply_right, e1, v1, v2, strandVal_succ, one_mul, mul_one]
  · have e1 : Equiv.swap k (k + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap (k + 1) (k + 1 + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_gt hj (show k + 1 < j by omega),
      strandVal_gt hj (show k + 1 + 1 < j by omega), ← map_mul]
    rw [s_braid (by omega)]

theorem strandGen_far {m i l : ℕ} (h : i + 1 < l) (hl : l < m + 1) :
    strandGen m i * strandGen m l = strandGen m l * strandGen m i := by
  refine SemidirectProduct.ext (funext fun j => ?_) (swap_far h)
  simp only [wr_mul_left, Equiv.Perm.smul_def]
  simp only [strandGen, Equiv.swap_inv]
  rcases lt_or_ge (m + 1) j with hj | hj
  · have e1 : Equiv.swap i (i + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap l (l + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_out hj]
  rcases lt_or_ge j i with h1 | h1
  · have e1 : Equiv.swap i (i + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap l (l + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_lt hj h1, strandVal_lt hj (show j < l by omega), ← map_mul]
    rw [s_comm (by omega)]
  rcases eq_or_ne j i with rfl | h2
  · have e2 : Equiv.swap l (l + 1) j = j := swap_ne (by omega) (by omega)
    simp only [Equiv.swap_apply_left, e2, strandVal_self hj,
      strandVal_lt hj (show j < l by omega), strandVal_lt (show j + 1 ≤ m + 1 by omega) h]
    rw [inr_mul_inl, rho_s (by omega), artinAut_ne (by omega) (by omega)]
  rcases eq_or_ne j (i + 1) with rfl | h3
  · have e2 : Equiv.swap l (l + 1) (i + 1) = i + 1 := swap_ne (by omega) (by omega)
    simp only [Equiv.swap_apply_right, e2, strandVal_succ,
      strandVal_lt (show i ≤ m + 1 by omega) (show i < l by omega), strandVal_lt hj h, one_mul,
      mul_one]
  rcases eq_or_ne j l with rfl | h4
  · have e1 : Equiv.swap i (i + 1) j = j := swap_ne (by omega) (by omega)
    simp only [Equiv.swap_apply_left, e1, strandVal_self hj, strandVal_gt hj h,
      strandVal_gt (show j + 1 ≤ m + 1 by omega) (show i + 1 < j + 1 by omega)]
    rw [inr_mul_inl, rho_s (by omega), artinAut_ne (by omega) (by omega)]
  rcases eq_or_ne j (l + 1) with rfl | h5
  · have e1 : Equiv.swap i (i + 1) (l + 1) = l + 1 := swap_ne (by omega) (by omega)
    simp only [Equiv.swap_apply_right, e1, strandVal_succ, strandVal_gt (show l ≤ m + 1 by omega) h,
      strandVal_gt hj (show i + 1 < l + 1 by omega), one_mul, mul_one]
  · have e1 : Equiv.swap i (i + 1) j = j := swap_ne (by omega) (by omega)
    have e2 : Equiv.swap l (l + 1) j = j := swap_ne (by omega) (by omega)
    simp only [e1, e2, strandVal_gt hj (show i + 1 < j by omega)]
    rcases lt_or_ge j l with h6 | h6
    · simp only [strandVal_lt hj h6, ← map_mul]
      rw [s_comm (by omega)]
    · simp only [strandVal_gt hj (show l + 1 < j by omega), ← map_mul]
      rw [s_comm h]

/- The strand-forgetting homomorphism to the wreath product. -/
def strandHom (m : ℕ) : Br (m + 1) →* Wr ℕ (Em m) :=
  lift (m + 1) (strandGen m) (fun _ h => strandGen_braid h) (fun _ _ h h' => strandGen_far h h')

theorem strandHom_right {m : ℕ} (g : Br (m + 1)) : (strandHom m g).right = nu (m + 1) g := by
  have : (SemidirectProduct.rightHom.comp (strandHom m)) = nu (m + 1) := hom_ext fun k hk => by
    simp only [MonoidHom.comp_apply, strandHom, lift_s hk, nu_s hk]
    rfl
  exact DFunLike.congr_fun this g

/- The strand-forgetting cocycle: forget the strand that ends at position `j`. The free group part
records how the forgotten strand winds around the others. -/
def coc (m : ℕ) (g : Br (m + 1)) (j : ℕ) : Em m := (strandHom m g).left j

theorem coc_s {m k : ℕ} (h : k < m + 1) (j : ℕ) : coc m (s (m + 1) k) j = strandVal m k j := by
  rw [coc, strandHom, lift_s h, strandGen]

theorem coc_one (m j : ℕ) : coc m 1 j = 1 := by rw [coc, map_one]; rfl

theorem coc_mul {m : ℕ} (g h : Br (m + 1)) (j : ℕ) :
    coc m (g * h) j = coc m g j * coc m h ((nu (m + 1) g)⁻¹ j) := by
  rw [coc, map_mul, wr_mul_left, strandHom_right]
  rfl

theorem coc_inv {m : ℕ} (g : Br (m + 1)) (j : ℕ) :
    coc m g⁻¹ j = (coc m g (nu (m + 1) g j))⁻¹ := by
  have h := coc_mul g⁻¹ g j
  rw [inv_mul_cancel, coc_one, map_inv, inv_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-! ### Reconstructing a braid from the cocycle -/

/- The braid that moves the strand at position `0` to position `k`. -/
def tt (m : ℕ) : ℕ → Br m
  | 0 => 1
  | k + 1 => s m k * tt m k

theorem tt_comm {m : ℕ} : ∀ {j k : ℕ}, j < k → s m k * tt m j = tt m j * s m k
  | 0, _, _ => by simp [tt]
  | j + 1, k, h => by
    rw [tt, ← mul_assoc, ← s_comm h, mul_assoc, tt_comm (show j < k by omega), mul_assoc]

theorem tt_shift {m : ℕ} : ∀ {j k : ℕ}, k + 1 < j → j ≤ m → s m k * tt m j = tt m j * s m (k + 1)
  | 0, _, h, _ => by omega
  | j + 1, k, h, hj => by
    rcases eq_or_ne j (k + 1) with rfl | hne
    · rw [tt, tt, ← mul_assoc, ← mul_assoc, s_braid (by omega), mul_assoc (s m (k + 1) * s m k),
        tt_comm (by omega)]
      simp only [mul_assoc]
    · rw [tt, ← mul_assoc, s_comm (by omega), mul_assoc, tt_shift (by omega) (by omega), mul_assoc]

/- The image of the free generators: the forgotten strand winds once around another strand. -/
def wind (m : ℕ) : FreeGroup ℕ →* Br m :=
  FreeGroup.lift fun k => (tt m k)⁻¹ * (s m k * s m k) * tt m k

theorem wind_of (m k : ℕ) : wind m (of k) = (tt m k)⁻¹ * (s m k * s m k) * tt m k :=
  FreeGroup.lift_apply_of

/- Add one strand on the left. -/
def sh (m : ℕ) : Br m →* Br (m + 1) :=
  lift m (fun k => s (m + 1) (k + 1)) (fun _ h => s_braid (by omega))
    (fun _ _ h _ => s_comm (by omega))

theorem sh_s {m k : ℕ} (h : k < m) : sh m (s m k) = s (m + 1) (k + 1) := lift_s h

theorem braid_id1 {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a⁻¹ * (b * b) * a = b * (a * a) * b⁻¹ := by
  have h1 : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact h.symm
  calc a⁻¹ * (b * b) * a = (a⁻¹ * b * a) * (a⁻¹ * b * a) := by group
    _ = b * (a * a) * b⁻¹ := by rw [h1]; group

theorem braid_id2 {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a⁻¹ * (b * b)⁻¹ * a * (a * a) * (a⁻¹ * (b * b) * a) = b * (a⁻¹ * (b * b) * a) * b⁻¹ := by
  have h1 : a * b * b * a * b = b * (a * b * b * a) := by
    calc a * b * b * a * b = a * b * (b * a * b) := by group
      _ = a * b * (a * b * a) := by rw [h]
      _ = (a * b * a) * b * a := by group
      _ = b * (a * b * b * a) := by rw [h]; group
  rw [braid_id1 h]
  have h2 : a * a * b * b * a * b * b = b * b * a * b * b * a * a := by
    calc a * a * b * b * a * b * b = a * (a * b * b * a * b) * b := by group
      _ = a * (b * (a * b * b * a)) * b := by rw [h1]
      _ = a * b * (a * b * b * a * b) := by group
      _ = a * b * (b * (a * b * b * a)) := by rw [h1]
      _ = (a * b * b * a * b) * b * a := by group
      _ = (b * (a * b * b * a)) * b * a := by rw [h1]
      _ = b * (a * b * b * a * b) * a := by group
      _ = b * (b * (a * b * b * a)) * a := by rw [h1]
      _ = b * b * a * b * b * a * a := by group
  have h3 : a⁻¹ * (b * b)⁻¹ * a * (a * a) = a⁻¹ * (b * b)⁻¹ * a * a * a := by group
  rw [show b * (b * (a * a) * b⁻¹) * b⁻¹ = b * b * a * a * b⁻¹ * b⁻¹ by group]
  rw [show b * (a * a) * b⁻¹ = a⁻¹ * (b * b) * a from (braid_id1 h).symm]
  calc a⁻¹ * (b * b)⁻¹ * a * (a * a) * (a⁻¹ * (b * b) * a)
      = a⁻¹ * (b * b)⁻¹ * (a * a * b * b * a * b * b) * b⁻¹ * b⁻¹ := by group
    _ = b * b * a * a * b⁻¹ * b⁻¹ := by rw [h2]; group

theorem wind_equivariant {m k : ℕ} (hk : k < m) (i : ℕ) :
    wind (m + 1) (artinAut k (of i)) =
      s (m + 1) (k + 1) * wind (m + 1) (of i) * (s (m + 1) (k + 1))⁻¹ := by
  set M := m + 1
  have hc : s M (k + 1) * tt M k = tt M k * s M (k + 1) := tt_comm (by omega)
  have hb := s_braid (m := M) (k := k) (by omega)
  rcases eq_or_ne i k with rfl | h0
  · rw [artinAut_self, wind_of, wind_of, tt]
    have h1 := braid_id1 hb
    calc (s M i * tt M i)⁻¹ * (s M (i + 1) * s M (i + 1)) * (s M i * tt M i)
        = (tt M i)⁻¹ * ((s M i)⁻¹ * (s M (i + 1) * s M (i + 1)) * s M i) * tt M i := by group
      _ = (s M (i + 1) * tt M i * (s M (i + 1))⁻¹)⁻¹ * s M (i + 1) * (s M i * s M i) *
            (s M (i + 1))⁻¹ * (s M (i + 1) * tt M i * (s M (i + 1))⁻¹) := by
          rw [h1, hc]; group
      _ = _ := by group
  rcases eq_or_ne i (k + 1) with rfl | h1
  · rw [artinAut_succ, map_mul, map_mul, map_inv, wind_of, wind_of, tt]
    have h1 := braid_id2 hb
    calc ((s M k * tt M k)⁻¹ * (s M (k + 1) * s M (k + 1)) * (s M k * tt M k))⁻¹ *
          ((tt M k)⁻¹ * (s M k * s M k) * tt M k) *
          ((s M k * tt M k)⁻¹ * (s M (k + 1) * s M (k + 1)) * (s M k * tt M k))
        = (tt M k)⁻¹ * ((s M k)⁻¹ * (s M (k + 1) * s M (k + 1))⁻¹ * s M k * (s M k * s M k) *
            ((s M k)⁻¹ * (s M (k + 1) * s M (k + 1)) * s M k)) * tt M k := by group
      _ = (s M (k + 1) * tt M k * (s M (k + 1))⁻¹)⁻¹ * s M (k + 1) *
            ((s M k)⁻¹ * (s M (k + 1) * s M (k + 1)) * s M k) *
            (s M (k + 1))⁻¹ * (s M (k + 1) * tt M k * (s M (k + 1))⁻¹) := by
          rw [h1, hc]; group
      _ = _ := by group
  rw [artinAut_ne h0 h1, wind_of, eq_mul_inv_iff_mul_eq]
  rcases lt_or_ge i k with h2 | h2
  · have e1 : s M (k + 1) * tt M i = tt M i * s M (k + 1) := tt_comm (by omega)
    have e2 : s M i * s M (k + 1) = s M (k + 1) * s M i := s_comm (by omega)
    have c1 : Commute (s M (k + 1)) (tt M i) := e1
    have c2 : Commute (s M (k + 1)) (s M i) := e2.symm
    exact (((c1.inv_right).mul_right (c2.mul_right c2)).mul_right c1).eq.symm
  · rcases lt_or_ge M i with h3 | h3
    · simp [s_of_le (show M ≤ i by omega)]
    have e1 : s M k * tt M i = tt M i * s M (k + 1) := tt_shift (by omega) h3
    have e2 : s M k * s M i = s M i * s M k := s_comm (by omega)
    calc (tt M i)⁻¹ * (s M i * s M i) * tt M i * s M (k + 1)
        = (tt M i)⁻¹ * (s M i * s M i) * (tt M i * s M (k + 1)) := by group
      _ = (tt M i)⁻¹ * (s M i * (s M i * s M k)) * tt M i := by rw [← e1]; group
      _ = (tt M i)⁻¹ * (s M i * s M k * s M i) * tt M i := by
          rw [← e2, ← mul_assoc (s M i), ← e2]
      _ = (tt M i)⁻¹ * (s M k * tt M i) * (tt M i)⁻¹ * (s M i * s M i) * tt M i := by
          rw [← e2]; group
      _ = s M (k + 1) * ((tt M i)⁻¹ * (s M i * s M i) * tt M i) := by rw [e1]; group

theorem wind_rho {m : ℕ} (b : Br m) (w : FreeGroup ℕ) :
    wind (m + 1) (rho m b w) = sh m b * wind (m + 1) w * (sh m b)⁻¹ := by
  have key : ∀ k < m, ∀ w, wind (m + 1) (artinAut k w) =
      s (m + 1) (k + 1) * wind (m + 1) w * (s (m + 1) (k + 1))⁻¹ := by
    intro k hk w
    have : (wind (m + 1)).comp (artinAut k).toMonoidHom =
        (MulAut.conj (s (m + 1) (k + 1))).toMonoidHom.comp (wind (m + 1)) :=
      FreeGroup.ext_hom _ _ fun i => by simpa using wind_equivariant hk i
    simpa using DFunLike.congr_fun this w
  induction b using induction_left generalizing w with
  | one => simp
  | mul k hk g ih =>
    rw [map_mul, MulAut.mul_apply, rho_s hk, key k hk, ih, map_mul, sh_s hk]
    group
  | inv k hk g ih =>
    rw [map_mul, MulAut.mul_apply, map_inv, rho_s hk, map_mul, map_inv, sh_s hk]
    have := key k hk ((artinAut k)⁻¹ (rho m g w))
    rw [MulAut.apply_inv_self, ih] at this
    rw [show wind (m + 1) ((artinAut k)⁻¹ (rho m g w)) = (s (m + 1) (k + 1))⁻¹ *
      (sh m g * wind (m + 1) w * (sh m g)⁻¹) * s (m + 1) (k + 1) by rw [this]; group]
    group

/- The braid with a given strand-forgetting datum. -/
def emb (m : ℕ) : Em m →* Br (m + 1) :=
  SemidirectProduct.lift (wind (m + 1)) (sh m) (fun b => by
    ext w
    simpa using wind_rho b (of w))

theorem emb_inl {m : ℕ} (w : FreeGroup ℕ) : emb m (inl w) = wind (m + 1) w :=
  SemidirectProduct.lift_inl ..

theorem emb_inr {m : ℕ} (b : Br m) : emb m (inr b) = sh m b := SemidirectProduct.lift_inr ..

theorem emb_mk {m : ℕ} (x : Em m) : emb m x = wind (m + 1) x.left * sh m x.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, emb_inl, emb_inr]

theorem nu_le {m : ℕ} (g : Br m) {j : ℕ} : nu m g j ≤ m ↔ j ≤ m := by
  induction g using induction_left with
  | one => simp
  | mul k hk g ih =>
    rw [map_mul, nu_s hk, Equiv.Perm.mul_apply, ← ih, Equiv.swap_apply_def]
    split_ifs <;> omega
  | inv k hk g ih =>
    rw [map_mul, map_inv, nu_s hk, Equiv.Perm.mul_apply, ← ih, Equiv.swap_inv, Equiv.swap_apply_def]
    split_ifs <;> omega

theorem nu_inv_le {m : ℕ} (g : Br m) {j : ℕ} : (nu m g)⁻¹ j ≤ m ↔ j ≤ m := by
  rw [← map_inv]; exact nu_le _

/- A braid is determined by the permutation and one value of the cocycle. -/
theorem reconstruct {m : ℕ} (g : Br (m + 1)) : ∀ j ≤ m + 1,
    g * tt (m + 1) ((nu (m + 1) g)⁻¹ j) = tt (m + 1) j * emb m (coc m g j) := by
  have hg : g ∈ Subgroup.closure {x | ∃ k < m + 1, x = s (m + 1) k} := by rw [closure_s]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro j hj
    rw [nu_s hk, Equiv.swap_inv, coc_s hk]
    rcases lt_or_ge j k with h1 | h1
    · rw [swap_ne (by omega) (by omega), strandVal_lt hj h1, emb_inr, sh_s (by omega),
        show k - 1 + 1 = k by omega, tt_comm h1]
    rcases eq_or_ne j k with rfl | h2
    · rw [Equiv.swap_apply_left, strandVal_self hj, emb_inl, wind_of, tt]
      group
    rcases eq_or_ne j (k + 1) with rfl | h3
    · rw [Equiv.swap_apply_right, strandVal_succ, map_one, mul_one, tt]
    · rw [swap_ne h2 h3, strandVal_gt hj (by omega), emb_inr, sh_s (by omega),
        tt_shift (by omega) hj]
  | one => intro j _; simp [coc_one]
  | mul x y _ _ hx hy =>
    intro j hj
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, coc_mul, map_mul, mul_assoc,
      hy _ ((nu_inv_le x).2 hj), ← mul_assoc, hx j hj, mul_assoc]
  | inv x _ hx =>
    intro j hj
    have := hx (nu (m + 1) x j) ((nu_le x).2 hj)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [map_inv, inv_inv, coc_inv, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← this,
      inv_mul_cancel_left]

end MathlibExt.GroupTheory.BraidGroup
