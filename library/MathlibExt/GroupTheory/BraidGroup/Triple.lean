/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Center
public import MathlibExt.GroupTheory.BraidGroup.FreeSplit
public import MathlibExt.GroupTheory.BraidGroup.SL2
public import MathlibExt.GroupTheory.SL2ZFreeSubgroup
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The matrices attached to three strands of a braid

For a braid `g` and a set `S` of three positions, `mat m g S` is the matrix in `SL(2, ℤ)` of the
three strands of `g` that end at the positions `S`, under `s_0 ↦ ModularGroup.T`, `s_1 ↦ matV`.

## Main definitions

* `mat m g S`: the matrix of the three strands that end at the positions `S`.

## Main statements

* `mat_mul`: the cocycle identity.
* `mat_even`: the matrices of pure braids are in `Γ(2)`, that is, the identity modulo two.
* `mat_skip`: the matrices are compatible with forgetting another strand.
* `ker_mat2`: a pure braid on three strands with a scalar matrix is a power of the full twist.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open MatrixGroups
open scoped CongruenceSubgroup Pointwise
open MathlibExt.GroupTheory (SL2ZFreeSubgroup.shearMap SL2ZFreeSubgroup.generators
  SL2ZFreeSubgroup.shearMap_of SL2ZFreeSubgroup.shearMap_injective)

/- The value of the three-strand cocycle on the generator `s_k`, at the end positions `S`. -/
def triVal (k : ℕ) (S : Finset ℕ) : SL(2, ℤ) :=
  if S.card = 3 ∧ k ∈ S ∧ k + 1 ∈ S then (if ∃ x ∈ S, x < k then matV else ModularGroup.T) else 1

theorem triVal_of_not {k : ℕ} {S : Finset ℕ} (h : ¬ (k ∈ S ∧ k + 1 ∈ S)) : triVal k S = 1 :=
  ite_eq_right fun h' => h h'.2

theorem triVal_card {k : ℕ} {S : Finset ℕ} (h : S.card ≠ 3) : triVal k S = 1 :=
  ite_eq_right fun h' => h h'.1

theorem triVal_V {k : ℕ} {S : Finset ℕ} (h : S.card = 3) (h1 : k ∈ S) (h2 : k + 1 ∈ S)
    (h3 : ∃ x ∈ S, x < k) : triVal k S = matV := by
  rw [triVal, ite_eq_left ⟨h, h1, h2⟩, ite_eq_left h3]

theorem triVal_T {k : ℕ} {S : Finset ℕ} (h : S.card = 3) (h1 : k ∈ S) (h2 : k + 1 ∈ S)
    (h3 : ¬ ∃ x ∈ S, x < k) : triVal k S = ModularGroup.T := by
  rw [triVal, ite_eq_left ⟨h, h1, h2⟩, ite_eq_right h3]

theorem triVal_congr {k l : ℕ} {S T : Finset ℕ} (h : S.card = T.card) (h1 : k ∈ S ↔ l ∈ T)
    (h2 : k + 1 ∈ S ↔ l + 1 ∈ T) (h3 : (∃ x ∈ S, x < k) ↔ ∃ x ∈ T, x < l) :
    triVal k S = triVal l T := by
  simp only [triVal, h, h1, h2, h3]

/-- Membership in the image of a finite set under a transposition. This is a corollary of
`Finset.inv_smul_mem_iff`. -/
theorem mem_swap_smul {k x : ℕ} {S : Finset ℕ} :
    x ∈ Equiv.swap k (k + 1) • S ↔ Equiv.swap k (k + 1) x ∈ S := by
  rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv]; rfl

/- The wreath product element attached to a generator, for triples of strands. -/
def triGen (k : ℕ) : Wr (Finset ℕ) SL(2, ℤ) := ⟨triVal k, Equiv.swap k (k + 1)⟩

theorem lt_swap_smul {i k : ℕ} (hik : i + 1 < k ∨ k ≤ i) {S : Finset ℕ} :
    (∃ x ∈ Equiv.swap i (i + 1) • S, x < k) ↔ ∃ x ∈ S, x < k := by
  constructor
  · rintro ⟨x, hx, hxk⟩
    refine ⟨_, mem_swap_smul.1 hx, ?_⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · rintro ⟨x, hx, hxk⟩
    refine ⟨Equiv.swap i (i + 1) x, mem_swap_smul.2 (by rwa [Equiv.swap_apply_self]), ?_⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

theorem lt_succ_swap_smul {k : ℕ} {S : Finset ℕ} :
    (∃ x ∈ Equiv.swap k (k + 1) • S, x < k + 1) ↔ (∃ x ∈ S, x < k) ∨ k + 1 ∈ S := by
  constructor
  · rintro ⟨x, hx, hxk⟩
    rw [mem_swap_smul] at hx
    rcases eq_or_ne x k with rfl | h
    · rw [Equiv.swap_apply_left] at hx; exact Or.inr hx
    · rw [swap_ne h (by omega)] at hx; exact Or.inl ⟨x, hx, by omega⟩
  · rintro (⟨x, hx, hxk⟩ | h)
    · exact ⟨x, mem_swap_smul.2 (by rwa [swap_ne (by omega) (by omega)]), by omega⟩
    · exact ⟨k, mem_swap_smul.2 (by rwa [Equiv.swap_apply_left]), by omega⟩

theorem triGen_braid (k : ℕ) : triGen k * triGen (k + 1) * triGen k =
    triGen (k + 1) * triGen k * triGen (k + 1) := by
  refine SemidirectProduct.ext (funext fun S => ?_) (swap_braid k)
  simp only [wr_mul_left, SemidirectProduct.mul_right, mul_inv_rev]
  simp only [triGen, Equiv.swap_inv, mul_smul]
  by_cases hc : S.card = 3
  swap
  · have h : ∀ σ τ : Equiv.Perm ℕ, (σ • τ • S).card ≠ 3 := fun σ τ => by
      rw [Finset.card_smul_finset, Finset.card_smul_finset]; exact hc
    have h' : ∀ σ : Equiv.Perm ℕ, (σ • S).card ≠ 3 := fun σ => by
      rw [Finset.card_smul_finset]; exact hc
    simp only [triVal_card hc, triVal_card (h _ _), triVal_card (h' _)]
  -- the memberships that decide the values
  have e1 : Equiv.swap (k + 1) (k + 1 + 1) k = k := swap_ne (by omega) (by omega)
  have e2 : Equiv.swap k (k + 1) (k + 1 + 1) = k + 1 + 1 := swap_ne (by omega) (by omega)
  have m1 : k + 1 ∈ Equiv.swap k (k + 1) • S ↔ k ∈ S := by
    rw [mem_swap_smul, Equiv.swap_apply_right]
  have m2 : k + 1 + 1 ∈ Equiv.swap k (k + 1) • S ↔ k + 1 + 1 ∈ S := by rw [mem_swap_smul, e2]
  have m3 : k ∈ Equiv.swap (k + 1) (k + 1 + 1) • Equiv.swap k (k + 1) • S ↔ k + 1 ∈ S := by
    rw [mem_swap_smul, e1, mem_swap_smul, Equiv.swap_apply_left]
  have m4 : k + 1 ∈ Equiv.swap (k + 1) (k + 1 + 1) • Equiv.swap k (k + 1) • S ↔ k + 1 + 1 ∈ S := by
    rw [mem_swap_smul, Equiv.swap_apply_left, mem_swap_smul, e2]
  have m5 : k ∈ Equiv.swap (k + 1) (k + 1 + 1) • S ↔ k ∈ S := by rw [mem_swap_smul, e1]
  have m6 : k + 1 ∈ Equiv.swap (k + 1) (k + 1 + 1) • S ↔ k + 1 + 1 ∈ S := by
    rw [mem_swap_smul, Equiv.swap_apply_left]
  have m7 : k + 1 ∈ Equiv.swap k (k + 1) • Equiv.swap (k + 1) (k + 1 + 1) • S ↔ k ∈ S := by
    rw [mem_swap_smul, Equiv.swap_apply_right, m5]
  have m8 : k + 1 + 1 ∈ Equiv.swap k (k + 1) • Equiv.swap (k + 1) (k + 1 + 1) • S ↔ k + 1 ∈ S := by
    rw [mem_swap_smul, e2, mem_swap_smul, Equiv.swap_apply_right]
  have l1 : (∃ x ∈ Equiv.swap k (k + 1) • S, x < k + 1) ↔ (∃ x ∈ S, x < k) ∨ k + 1 ∈ S :=
    lt_succ_swap_smul
  have l2 : (∃ x ∈ Equiv.swap (k + 1) (k + 1 + 1) • Equiv.swap k (k + 1) • S, x < k) ↔
      ∃ x ∈ S, x < k := by
    rw [lt_swap_smul (Or.inr (by omega)), lt_swap_smul (Or.inr le_rfl)]
  have l3 : (∃ x ∈ S, x < k + 1) ↔ (∃ x ∈ S, x < k) ∨ k ∈ S := by
    constructor
    · rintro ⟨x, hx, h⟩
      rcases eq_or_ne x k with rfl | h'
      · exact Or.inr hx
      · exact Or.inl ⟨x, hx, by omega⟩
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, hx, by omega⟩
      · exact ⟨k, h, by omega⟩
  have l4 : (∃ x ∈ Equiv.swap (k + 1) (k + 1 + 1) • S, x < k) ↔ ∃ x ∈ S, x < k :=
    lt_swap_smul (Or.inr (by omega))
  have l5 : (∃ x ∈ Equiv.swap k (k + 1) • Equiv.swap (k + 1) (k + 1 + 1) • S, x < k + 1) ↔
      (∃ x ∈ S, x < k) ∨ k + 1 + 1 ∈ S := by
    rw [lt_succ_swap_smul, l4, m6]
  simp only [triVal, Finset.card_smul_finset, hc, true_and, m1, m2, m3, m4, m5, m6, m7, m8, l1, l2,
    l3, l4, l5]
  by_cases a : k ∈ S <;> by_cases b : k + 1 ∈ S <;> by_cases c : k + 1 + 1 ∈ S <;>
    simp only [a, b, c, and_true, and_false, or_true, or_false, ite_true, ite_false, one_mul,
      mul_one]
  have hl : ¬ ∃ x ∈ S, x < k := by
    rintro ⟨x, hx, hxk⟩
    have hsub : ({x, k, k + 1, k + 1 + 1} : Finset ℕ) ⊆ S := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({x, k, k + 1, k + 1 + 1} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := Finset.card_le_card hsub
    omega
  simp only [hl, ite_false]
  exact mat_braid

theorem triGen_far {i l : ℕ} (h : i + 1 < l) :
    triGen i * triGen l = triGen l * triGen i := by
  refine SemidirectProduct.ext (funext fun S => ?_) (swap_far h)
  simp only [wr_mul_left]
  simp only [triGen, Equiv.swap_inv]
  have h1 : triVal l (Equiv.swap i (i + 1) • S) = triVal l S :=
    triVal_congr (Finset.card_smul_finset _ _)
      (by rw [mem_swap_smul, swap_ne (by omega) (by omega)])
      (by rw [mem_swap_smul, swap_ne (by omega) (by omega)]) (lt_swap_smul (Or.inl h))
  have h2 : triVal i (Equiv.swap l (l + 1) • S) = triVal i S :=
    triVal_congr (Finset.card_smul_finset _ _)
      (by rw [mem_swap_smul, swap_ne (by omega) (by omega)])
      (by rw [mem_swap_smul, swap_ne (by omega) (by omega)]) (lt_swap_smul (Or.inr (by omega)))
  rw [h1, h2]
  by_cases hi : S.card = 3 ∧ i ∈ S ∧ i + 1 ∈ S
  · have : ¬ (l ∈ S ∧ l + 1 ∈ S) := by
      rintro ⟨hl1, hl2⟩
      have hsub : ({i, i + 1, l, l + 1} : Finset ℕ) ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hi.2.1
        · exact hi.2.2
        · exact hl1
        · exact hl2
      have h4 : ({i, i + 1, l, l + 1} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have := Finset.card_le_card hsub
      omega
    rw [triVal_of_not this, one_mul, mul_one]
  · rw [show triVal i S = 1 from ite_eq_right hi, one_mul, mul_one]

/- The homomorphism recording the matrices of all triples of strands. -/
def triHom (m : ℕ) : Br m →* Wr (Finset ℕ) SL(2, ℤ) :=
  lift m triGen (fun k _ => triGen_braid k) (fun _ _ h _ => triGen_far h)

theorem triHom_right {m : ℕ} (g : Br m) : (triHom m g).right = nu m g := by
  have : (SemidirectProduct.rightHom.comp (triHom m)) = nu m := hom_ext fun k hk => by
    simp only [MonoidHom.comp_apply, triHom, lift_s hk, nu_s hk]
    rfl
  exact DFunLike.congr_fun this g

/- The matrix of the three strands that end at the positions `S`. -/
def mat (m : ℕ) (g : Br m) (S : Finset ℕ) : SL(2, ℤ) := (triHom m g).left S

theorem mat_s {m k : ℕ} (h : k < m) (S : Finset ℕ) : mat m (s m k) S = triVal k S := by
  rw [mat, triHom, lift_s h, triGen]

theorem mat_one (m : ℕ) (S : Finset ℕ) : mat m 1 S = 1 := by rw [mat, map_one]; rfl

theorem mat_mul {m : ℕ} (g h : Br m) (S : Finset ℕ) :
    mat m (g * h) S = mat m g S * mat m h ((nu m g)⁻¹ • S) := by
  rw [mat, map_mul, wr_mul_left, triHom_right]; rfl

theorem mat_mul_of_stab {m : ℕ} {g : Br m} {S : Finset ℕ} (hg : nu m g • S = S) (h : Br m) :
    mat m (g * h) S = mat m g S * mat m h S := by
  rw [mat_mul, inv_smul_eq_iff.2 hg.symm]

theorem mat_mul_pure {m : ℕ} {g : Br m} (hg : g ∈ Pu m) (h : Br m) (S : Finset ℕ) :
    mat m (g * h) S = mat m g S * mat m h S :=
  mat_mul_of_stab (by rw [mem_Pu.1 hg, one_smul]) h

theorem mat_inv {m : ℕ} (g : Br m) (S : Finset ℕ) :
    mat m g⁻¹ S = (mat m g (nu m g • S))⁻¹ := by
  have h := mat_mul g⁻¹ g S
  rw [inv_mul_cancel, mat_one, map_inv, inv_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem mat_conj {m : ℕ} (g h : Br m) (S : Finset ℕ)
    (hh : nu m h • (nu m g)⁻¹ • S = (nu m g)⁻¹ • S) :
    mat m (g * h * g⁻¹) S = mat m g S * mat m h ((nu m g)⁻¹ • S) * (mat m g S)⁻¹ := by
  rw [mat_mul, mat_mul, mat_inv]
  congr 3
  rw [map_mul, mul_inv_rev, mul_smul, inv_smul_eq_iff.2 hh.symm, smul_inv_smul]

theorem mat_pow_of_stab {m : ℕ} {g : Br m} {S : Finset ℕ} (hg : nu m g • S = S) (n : ℕ) :
    mat m (g ^ n) S = mat m g S ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mat_one]
  | succ n ih => rw [pow_succ', mat_mul_of_stab hg, ih, pow_succ']

/-! ### Pure braids act trivially modulo two -/

/-- The entries of the matrices in `Γ(2)`. This is a corollary of
`CongruenceSubgroup.Gamma_mem`. -/
theorem mem_Gamma_two_iff {x : SL(2, ℤ)} :
    x ∈ Γ(2) ↔ Even (x 0 1) ∧ Even (x 1 0) ∧ Odd (x 0 0) ∧ Odd (x 1 1) := by
  simp only [CongruenceSubgroup.Gamma_mem, ZMod.intCast_eq_zero_iff_even,
    ZMod.intCast_eq_one_iff_odd]
  tauto

/-- The entries of the inverse of a matrix in `SL(2, ℤ)`, by
`Matrix.SpecialLinearGroup.SL2_inv_expl`. -/
theorem inv_entries (x : SL(2, ℤ)) : x⁻¹ 0 0 = x 1 1 ∧ x⁻¹ 0 1 = - x 0 1 ∧ x⁻¹ 1 0 = - x 1 0 ∧
    x⁻¹ 1 1 = x 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp

/- A matrix in `Γ(2)` has trace at least two in absolute value. -/
theorem two_le_abs_trace {x : SL(2, ℤ)} (hx : x ∈ Γ(2)) : 2 ≤ |x.1.trace| := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨u, hu⟩⟩ := mem_Gamma_two_iff.1 hx
  have hd := (Matrix.det_fin_two x.1).symm.trans x.2
  rw [hp, hq, hr, hu] at hd
  have h1 : r + u + 2 * (r * u) - 2 * (p * q) = 0 := by linarith
  have h2 : x.1.trace = 2 + 4 * (p * q - r * u) := by
    rw [Matrix.trace_fin_two, hr, hu]; linarith
  rw [h2]
  rcases le_or_gt 0 (p * q - r * u) with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

theorem mat_even {m : ℕ} {g : Br m} (hg : g ∈ Pu m) (S : Finset ℕ) : mat m g S ∈ Γ(2) := by
  let N : Subgroup (Br m) := {
    carrier := {g | g ∈ Pu m ∧ ∀ S, mat m g S ∈ Γ(2)}
    one_mem' := ⟨one_mem _, fun S => by rw [mat_one]; exact one_mem _⟩
    mul_mem' := fun {a b} ha hb =>
      ⟨mul_mem ha.1 hb.1, fun S => by rw [mat_mul_pure ha.1]; exact mul_mem (ha.2 S) (hb.2 S)⟩
    inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun S => by
      rw [mat_inv, mem_Pu.1 ha.1, one_smul]; exact inv_mem (ha.2 S)⟩ }
  have hN : N.Normal := ⟨fun a ha g => ⟨(instNormalPu m).conj_mem _ ha.1 g, fun S => by
    rw [mat_conj _ _ _ (by rw [mem_Pu.1 ha.1, one_smul])]
    exact (CongruenceSubgroup.Gamma_normal 2).conj_mem _ (ha.2 _) _⟩⟩
  have hle : Pu m ≤ N := by
    refine Pu_subset_of_normal N hN fun i hi => ?_
    refine ⟨by rw [mem_Pu, map_mul, nu_s hi, Equiv.swap_mul_self], fun S => ?_⟩
    rw [mat_mul, nu_s hi, mat_s hi, mat_s hi, Equiv.swap_inv]
    have h2 : triVal i (Equiv.swap i (i + 1) • S) = triVal i S := by
      by_cases h : i ∈ S ∧ i + 1 ∈ S
      · refine triVal_congr (Finset.card_smul_finset _ _) ?_ ?_ (lt_swap_smul (Or.inr le_rfl))
        · rw [mem_swap_smul, Equiv.swap_apply_left]; simp [h.1, h.2]
        · rw [mem_swap_smul, Equiv.swap_apply_right]; simp [h.1, h.2]
      · rw [triVal_of_not h, triVal_of_not]
        rwa [mem_swap_smul, mem_swap_smul, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]
    rw [h2]
    unfold triVal
    split_ifs
    · obtain ⟨b1, b2, b3, b4⟩ := matV_entries
      simp only [mem_Gamma_two_iff, mul00, mul01, mul10, mul11, b1, b2, b3, b4]
      decide
    · obtain ⟨b1, b2, b3, b4⟩ := T_entries
      simp only [mem_Gamma_two_iff, mul00, mul01, mul10, mul11, b1, b2, b3, b4]
      decide
    · rw [one_mul]; exact one_mem _
  exact (hle hg).2 S

/-! ### Compatibility with forgetting a strand -/

/- The position `j` skipped, on sets of positions. -/
def skipS (j : ℕ) (S : Finset ℕ) : Finset ℕ := S.map ⟨skip j, skip_injective j⟩

theorem mem_skipS {j x : ℕ} {S : Finset ℕ} : x ∈ skipS j S ↔ ∃ y ∈ S, skip j y = x := by
  simp [skipS]

theorem skip_mem_skipS {j x : ℕ} {S : Finset ℕ} : skip j x ∈ skipS j S ↔ x ∈ S := by
  rw [mem_skipS]
  exact ⟨fun ⟨y, hy, h⟩ => skip_injective j h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem self_notMem_skipS {j : ℕ} {S : Finset ℕ} : j ∉ skipS j S := by
  rw [mem_skipS]
  rintro ⟨y, _, h⟩
  simp only [skip] at h
  split_ifs at h <;> omega

theorem card_skipS (j : ℕ) (S : Finset ℕ) : (skipS j S).card = S.card := Finset.card_map _

theorem smul_skipS {m j : ℕ} (hj : j ≤ m + 1) (g : Br (m + 1)) (S : Finset ℕ) :
    (nu (m + 1) g)⁻¹ • skipS j S =
      skipS ((nu (m + 1) g)⁻¹ j) ((nu m (del m j g))⁻¹ • S) := by
  ext x
  rw [Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def, mem_skipS, mem_skipS]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨(nu m (del m j g))⁻¹ y, by
      rw [Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]; simpa using hy, ?_⟩
    apply (nu (m + 1) g).injective
    rw [nu_skip_del g j hj, ← h]
    simp
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def] at hy
    exact ⟨_, hy, (nu_skip_del g j hj y).symm⟩

theorem mat_skip {m : ℕ} (g : Br (m + 1)) : ∀ j ≤ m + 1, ∀ S,
    mat (m + 1) g (skipS j S) = mat m (del m j g) S := by
  have hg : g ∈ Subgroup.closure {x | ∃ k < m + 1, x = s (m + 1) k} := by rw [closure_s]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro j hj S
    rw [mat_s hk, del, coc_s hk]
    rcases lt_or_ge j k with h1 | h1
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [strandVal_lt hj h1, SemidirectProduct.right_inr, Nat.add_sub_cancel, mat_s (by omega)]
      refine triVal_congr (card_skipS _ _) ?_ ?_ ?_
      · rw [← skip_mem_skipS (j := j) (x := l), skip, ite_eq_right (by omega)]
      · rw [← skip_mem_skipS (j := j) (x := l + 1), skip, ite_eq_right (by omega)]
      · constructor
        · rintro ⟨x, hx, h⟩
          obtain ⟨y, hy, rfl⟩ := mem_skipS.1 hx
          refine ⟨y, hy, ?_⟩
          simp only [skip] at h
          split_ifs at h <;> omega
        · rintro ⟨y, hy, h⟩
          refine ⟨skip j y, skip_mem_skipS.2 hy, ?_⟩
          simp only [skip]
          split_ifs <;> omega
    rcases eq_or_ne j k with rfl | h2
    · rw [strandVal_self hj, SemidirectProduct.right_inl, mat_one,
        triVal_of_not fun h => self_notMem_skipS h.1]
    rcases eq_or_ne j (k + 1) with rfl | h3
    · rw [strandVal_succ, SemidirectProduct.one_right, mat_one,
        triVal_of_not fun h => self_notMem_skipS h.2]
    · rw [strandVal_gt hj (by omega), SemidirectProduct.right_inr, mat_s (by omega)]
      have e1 : skip j k = k := by rw [skip, ite_eq_left (by omega)]
      have e2 : skip j (k + 1) = k + 1 := by rw [skip, ite_eq_left (by omega)]
      refine triVal_congr (card_skipS _ _) ?_ ?_ ?_
      · have := skip_mem_skipS (j := j) (x := k) (S := S)
        rwa [e1] at this
      · have := skip_mem_skipS (j := j) (x := k + 1) (S := S)
        rwa [e2] at this
      · constructor
        · rintro ⟨x, hx, h⟩
          obtain ⟨y, hy, rfl⟩ := mem_skipS.1 hx
          refine ⟨y, hy, ?_⟩
          simp only [skip] at h
          split_ifs at h <;> omega
        · rintro ⟨y, hy, h⟩
          refine ⟨skip j y, skip_mem_skipS.2 hy, ?_⟩
          simp only [skip]
          split_ifs <;> omega
  | one => intro j _ S; rw [mat_one, del, coc_one, SemidirectProduct.one_right, mat_one]
  | mul x y _ _ hx hy =>
    intro j hj S
    rw [mat_mul, hx j hj, smul_skipS hj, hy _ ((nu_inv_le x).2 hj), del_mul, mat_mul]
  | inv x _ hx =>
    intro j hj S
    have h1 := mat_mul x⁻¹ x (skipS j S)
    have h2 := mat_mul (del m j x⁻¹) (del m ((nu (m + 1) x⁻¹)⁻¹ j) x) S
    rw [← del_mul, inv_mul_cancel, del, coc_one, SemidirectProduct.one_right, mat_one] at h2
    rw [inv_mul_cancel, mat_one, smul_skipS hj, hx _ ((nu_inv_le x⁻¹).2 hj)] at h1
    exact mul_right_cancel (h1.symm.trans h2)

/-! ### Three strands -/

/- The three positions of the braid group on three strands. -/
abbrev threeStrands : Finset ℕ := {0, 1, 2}

theorem mat2_s0 : mat 2 (s 2 0) threeStrands = ModularGroup.T := by
  rw [mat_s (by omega)]
  exact triVal_T rfl (by decide) (by decide) (by decide)

theorem mat2_s1 : mat 2 (s 2 1) threeStrands = matV := by
  rw [mat_s (by omega)]
  exact triVal_V rfl (by decide) (by decide) (by decide)

theorem stab_threeStrands (g : Br 2) : nu 2 g • threeStrands = threeStrands := by
  ext x
  rw [← Finset.inv_smul_mem_iff, Equiv.Perm.smul_def]
  have h1 : ∀ y, y ∈ threeStrands ↔ y ≤ 2 := fun y => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, h1, nu_inv_le]

theorem mat2_mul (g h : Br 2) :
    mat 2 (g * h) threeStrands = mat 2 g threeStrands * mat 2 h threeStrands :=
  mat_mul_of_stab (stab_threeStrands g) h

/- The three-strand representation as a homomorphism. -/
def mat2 : Br 2 →* SL(2, ℤ) where
  toFun g := mat 2 g threeStrands
  map_one' := mat_one 2 threeStrands
  map_mul' := mat2_mul

theorem mat2_zz : mat 2 (zz 2) threeStrands = -1 := by
  have h : zz 2 = (s 2 1 * s 2 0 * s 2 1) * (s 2 1 * s 2 0 * s 2 1) := by
    simp [zz, tw, tt, sh_s, mul_assoc]
  obtain ⟨a1, a2, a3, a4⟩ := T_entries
  obtain ⟨b1, b2, b3, b4⟩ := matV_entries
  rw [h]
  simp only [mat2_mul, mat2_s0, mat2_s1]
  refine sl_ext ?_ ?_ ?_ ?_ <;>
    simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b1, b2, b3, b4] <;> simp

theorem commute_Br1 (g h : Br 1) : Commute g h := by
  have h0 : ∀ x : Br 1, Commute (s 1 0) x := commute_of_gens fun k hk => by
    rw [show k = 0 by omega]
  exact commute_of_gens (fun k hk => by rw [show k = 0 by omega]; exact (h0 g).symm) h

/- The free group on two generators inside the pure braid group on three strands. -/
def windTwo : FreeGroup (Fin 2) →* Br 2 := (wind 2).comp (FreeGroup.map Fin.val)

theorem gen0_eq : SL2ZFreeSubgroup.generators 0 = ModularGroup.T * ModularGroup.T := by
  obtain ⟨a1, a2, a3, a4⟩ := T_entries
  refine sl_ext ?_ ?_ ?_ ?_ <;>
    simp [SL2ZFreeSubgroup.generators, Matrix.SpecialLinearGroup.transvection_coe, a1, a2, a3, a4,
      mul00, mul01, mul10, mul11, -Matrix.SpecialLinearGroup.coe_mul]

theorem gen1_eq : (SL2ZFreeSubgroup.generators 1)⁻¹ = matV * matV := by
  obtain ⟨a1, a2, a3, a4⟩ := matV_entries
  obtain ⟨b1, b2, b3, b4⟩ := inv_entries (SL2ZFreeSubgroup.generators 1)
  refine sl_ext ?_ ?_ ?_ ?_ <;>
    simp only [b1, b2, b3, b4, mul00, mul01, mul10, mul11, a1, a2, a3, a4] <;>
    simp [SL2ZFreeSubgroup.generators, Matrix.SpecialLinearGroup.transvection_coe]

theorem mat2_windTwo (x : FreeGroup (Fin 2)) : ∃ y, (y = 1 → x = 1) ∧
    mat2 (windTwo x) = ModularGroup.T⁻¹ * SL2ZFreeSubgroup.shearMap y * ModularGroup.T := by
  let fl : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i => if i = 0 then of 0 else (of 1)⁻¹
  have hfl : fl.comp fl = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [fl]
  refine ⟨fl x, fun h => ?_, ?_⟩
  · have h1 := DFunLike.congr_fun hfl x
    rw [MonoidHom.comp_apply, h, map_one] at h1
    exact h1.symm
  · have : mat2.comp windTwo = (MulAut.conj ModularGroup.T⁻¹).toMonoidHom.comp
        (SL2ZFreeSubgroup.shearMap.comp fl) := FreeGroup.ext_hom _ _ fun i => by
      have u : mat2 (s 2 0) = ModularGroup.T := mat2_s0
      have v : mat2 (s 2 1) = matV := mat2_s1
      fin_cases i
      · simp only [windTwo, fl, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
          Fin.zero_eta, ite_true, SL2ZFreeSubgroup.shearMap_of, gen0_eq, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, Fin.val_zero, wind_of, tt, inv_one, one_mul, mul_one, map_mul, u]
        group
      · simp only [windTwo, fl, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
          Fin.mk_one, one_ne_zero, ite_false, map_inv SL2ZFreeSubgroup.shearMap, map_inv mat2,
          SL2ZFreeSubgroup.shearMap_of, gen1_eq,
          MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Fin.val_one, wind_of, tt, mul_one, map_mul,
          u, v]
        group
    have h1 := DFunLike.congr_fun this x
    simpa using h1

theorem ker_mat2 {p : Br 2} (hp : p ∈ Pu 2) (h : IsScalar (mat 2 p threeStrands)) :
    p ∈ Subgroup.zpowers (zz 2) := by
  obtain ⟨a, ha⟩ := center_Pu (del_mem (j := 0) (by omega) hp) fun q _ => commute_Br1 _ q
  have hzp : zz 2 ^ (-a) ∈ Pu 2 := zpow_mem (zz_mem _) _
  have hpp : p * zz 2 ^ (-a) ∈ Pu 2 := mul_mem hp hzp
  have hd : del 1 0 (p * zz 2 ^ (-a)) = 1 := by
    rw [del_mul_pure hp, del_zpow (zz_mem _), del_zz (by omega), ha, ← zpow_add,
      add_neg_cancel, zpow_zero]
  have hw := eq_wind hpp hd
  set w := (coc 1 (p * zz 2 ^ (-a)) 0).left
  -- only the first two free generators matter
  let r : FreeGroup ℕ →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun k => if h : k < 2 then of ⟨k, h⟩ else 1
  have hr : wind 2 = windTwo.comp r := FreeGroup.ext_hom _ _ fun k => by
    rw [MonoidHom.comp_apply]
    simp only [r, FreeGroup.lift_apply_of]
    split_ifs with hk
    · rw [windTwo, MonoidHom.comp_apply, FreeGroup.map.of]
    · rw [map_one, wind_of, s_of_le (by omega)]; group
  obtain ⟨y, hy1, hy2⟩ := mat2_windTwo (r w)
  have hsc : IsScalar (mat2 (wind 2 w)) := by
    rw [← hw]
    change IsScalar (mat 2 _ threeStrands)
    rw [mat2_mul]
    refine mul_mem h ?_
    change IsScalar (mat2 (zz 2 ^ (-a)))
    rw [map_zpow]
    exact zpow_mem (isScalar_iff.2 (Or.inr mat2_zz)) _
  rw [hr, MonoidHom.comp_apply, hy2] at hsc
  have h2 : IsScalar (SL2ZFreeSubgroup.shearMap y) :=
    (isScalar_conj_iff ModularGroup.T⁻¹).1 (by rwa [inv_inv])
  have h3 : y ^ 2 = 1 := by
    apply SL2ZFreeSubgroup.shearMap_injective
    rw [map_pow, map_one]
    rcases isScalar_iff.1 h2 with h | h <;> rw [h] <;> simp
  have h4 : r w = 1 := hy1 ((pow_eq_one_iff_left two_ne_zero).1 h3)
  rw [hr, MonoidHom.comp_apply, h4, map_one] at hw
  rw [zpow_neg] at hw
  exact Subgroup.mem_zpowers_iff.2 ⟨a, (mul_inv_eq_one.1 hw).symm⟩

end MathlibExt.GroupTheory.BraidGroup
