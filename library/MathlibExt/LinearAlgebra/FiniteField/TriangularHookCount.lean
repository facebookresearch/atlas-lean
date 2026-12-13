/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strictly upper-triangular matrices of hook Jordan type

Among the extensions by a last column that still have hook type, either the ranks of all positive
powers are unchanged or the long chain grows; the first nonzero column starts it.
For the first nonzero column, any nonzero vector is allowed. The later extensions are counted
by the complement of the kernel of a rank-one power of the leading block.
-/

namespace Matrix.TriangularHooks

open Module Submodule LinearMap

variable {K : Type*} [Field K] {n : ℕ}

private abbrev M (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev V (K : Type*) (n : ℕ) := Fin n → K
private abbrev Strict (A : M K n) := ∀ i j, j ≤ i → A i j = 0
private abbrev Good (K : Type*) [Field K] (n : ℕ) := {A : M K n // Strict A}
private abbrev Hook (A : M K n) (r : ℕ) := ∀ j : ℕ, (A ^ (j + 1)).rank = r - j

private def pad : V K n →ₗ[K] V K (n + 1) where
  toFun x := Fin.snoc (α := fun _ => K) x 0
  map_add' _ _ := by funext i; cases i using Fin.lastCases <;> simp [Fin.snoc]
  map_smul' _ _ := by funext i; cases i using Fin.lastCases <;> simp [Fin.snoc]

private theorem pad_inj : Function.Injective (pad : V K n →ₗ[K] _) := by
  intro x y h; funext i
  simpa only [pad, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] using congrFun h i.castSucc

private def border (A : M K n) (c : V K n) : M K (n + 1) :=
  Matrix.of fun i j => pad (Fin.snoc (α := fun _ => V K n) A.col c j) i

@[simp] private theorem border_old (A : M K n) (c : V K n) (i j : Fin n) :
    border A c i.castSucc j.castSucc = A i j := by simp [border, pad]

@[simp] private theorem border_col (A : M K n) (c : V K n) (i : Fin n) :
    border A c i.castSucc (Fin.last n) = c i := by simp [border, pad]

@[simp] private theorem border_last (A : M K n) (c : V K n) (j) :
    border A c (Fin.last n) j = 0 := by simp [border, pad]

private theorem strict_border (A : M K n) (c : V K n) : Strict (border A c) ↔ Strict A := by
  constructor
  · intro h i j hij; simpa only [border_old] using h i.castSucc j.castSucc hij
  · intro h i j hij
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (not_le_of_gt i.castSucc_lt_last hij).elim
      | cast j => simpa only [border_old] using h i j hij

open scoped Classical in
private theorem border_rank (A : M K n) (c : V K n) : (border A c).rank =
    if c ∈ A.mulVecLin.range then A.rank else A.rank + 1 := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let D := S ⊔ Submodule.span K {c}
  have hspan : Submodule.span K (Set.range (border A c).col) = D.map pad := by
    change Submodule.span K (Set.range (pad ∘ Fin.snoc (α := fun _ => V K n) A.col c)) = _
    rw [Set.range_comp, ← Submodule.map_span, Fin.range_snoc, Submodule.span_insert, sup_comm]
  rw [rank_eq_finrank_span_cols, hspan, ← (Submodule.equivMapOfInjective pad pad_inj D).finrank_eq,
    Matrix.range_mulVecLin, A.rank_eq_finrank_span_cols]
  change finrank K (S ⊔ Submodule.span K {c} : Submodule K (V K n)) =
    if c ∈ S then finrank K S else finrank K S + 1
  split_ifs with hc
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr hc)]
  · exact Submodule.finrank_sup_span_singleton hc

private theorem border_mul (A B : M K n) (c d : V K n) :
    border A c * border B d = border (A * B) (A *ᵥ d) := by
  ext i j
  cases i using Fin.lastCases with
  | last => simp [Matrix.mul_apply]
  | cast i => cases j using Fin.lastCases <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

private theorem border_pow (A : M K n) (c : V K n) (t : ℕ) :
    border A c ^ (t + 1) = border (A ^ (t + 1)) (A ^ t *ᵥ c) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ (border A c) (t+1), ih, border_mul, ← pow_succ]

private theorem border_zero (A : M K n) (c : V K n) : border A c = 0 ↔ A = 0 ∧ c = 0 := by
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j => by simpa using congrFun (congrFun h i.castSucc) j.castSucc,
      funext fun i => by simpa using congrFun (congrFun h i.castSucc) (Fin.last n)⟩
  · rintro ⟨rfl,rfl⟩; ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

private def split (K : Type*) [Field K] (n : ℕ) : Good K (n + 1) ≃ Good K n × V K n := by
  let small (B : M K (n + 1)) : M K n := B.submatrix Fin.castSucc Fin.castSucc
  let col (B : M K (n + 1)) : V K n := fun i => B i.castSucc (Fin.last n)
  have rebuild (B : Good K (n + 1)) : border (small B.val) (col B.val) = B.val := by
    ext i j
    cases i using Fin.lastCases with
    | last => rw [border_last, B.prop _ _ (Fin.le_last j)]
    | cast i => cases j using Fin.lastCases <;> simp [small, col]
  exact {
    toFun := fun B => (⟨small B.val, (strict_border _ (col B.val)).mp (by
      rw [rebuild]; exact B.prop)⟩, col B.val)
    invFun := fun ⟨A,c⟩ => ⟨border A.val c, (strict_border ..).mpr A.prop⟩
    left_inv := fun B => Subtype.ext (rebuild B)
    right_inv := fun ⟨A,c⟩ => Prod.ext (Subtype.ext (Matrix.ext fun _ _ => border_old ..))
      (funext fun _ => border_col ..) }

private theorem strict_nil {n : ℕ} (A : Good K n) : A.val ^ n = 0 := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨⟨B,c⟩,rfl⟩ := (split K n).symm.surjective A
    change border B.val c ^ (n + 1) = 0
    rw [border_pow, pow_succ, ih B, Matrix.zero_mul, Matrix.zero_mulVec, border_zero]; simp

private theorem rk_zero {A : M K n} : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h; apply Matrix.toLin'.injective
    change finrank K A.toLin'.range = 0 at h
    simpa only [map_zero, LinearMap.range_eq_bot] using Submodule.finrank_eq_zero.mp h
  · rintro rfl; simp

/-- A nonzero power of a nilpotent operator has strictly greater rank than the next power. -/
private theorem drop (A : Good K n) (j : ℕ) (hj : (A.val ^ j).rank ≠ 0) :
    (A.val ^ (j+1)).rank < (A.val ^ j).rank := by
  let F := Matrix.toLinAlgEquiv' A.val
  have rz (t : ℕ) : finrank K (F^t).range = (A.val ^ t).rank := by
    rw [show F ^ t = Matrix.toLinAlgEquiv' (A.val ^ t) from (map_pow ..).symm]; rfl
  have hn : F^n = 0 := by rw [show F ^ n = Matrix.toLinAlgEquiv' (A.val ^ n) from (map_pow ..).symm,
    strict_nil, map_zero]
  have inc : (F ^ j).ker ≤ (F ^ (j + 1)).ker := by rw [pow_succ']; apply ker_le_ker_comp
  have strict : (F ^ j).ker < (F ^ (j + 1)).ker := lt_of_le_of_ne inc (by
    intro h
    have he := Module.End.ker_pow_constant h n
    rw [pow_add, hn, mul_zero, ker_zero] at he
    have hz := ker_eq_top.mp he
    apply hj; rw [← rz, hz]; simp)
  have hl := Submodule.finrank_lt_finrank_of_lt strict
  have h₁ := (F^j).finrank_range_add_finrank_ker
  have h₂ := (F^(j+1)).finrank_range_add_finrank_ker
  rw [rz] at h₁ h₂; omega

private theorem upper (A : Good K n) (t : ℕ) : (A.val ^ (t+1)).rank ≤ A.val.rank-t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : (A.val ^ (t+1)).rank = 0
    · rw [pow_succ _ (t+1), rk_zero.mp h, Matrix.zero_mul]; simp
    · have := drop A (t+1) h; omega

private theorem hook_iff (A : Good K n) {r : ℕ} (hr : 0 < r) :
    Hook A.val r ↔ A.val.rank = r ∧ A.val ^ r ≠ 0 := by
  constructor
  · intro h; refine ⟨by simpa using h 0, ?_⟩
    have ht := h (r-1); rw [show r-1+1=r by omega] at ht
    intro hz; rw [hz, Matrix.rank_zero] at ht; omega
  · rintro ⟨ha,hp⟩
    have hn (j : ℕ) (hj : j ≤ r) : (A.val ^ j).rank ≠ 0 := by
      intro h; apply hp
      rw [show r = j + (r-j) by omega, pow_add, rk_zero.mp h, Matrix.zero_mul]
    have lower (i t : ℕ) (hi : i + t ≤ r) : (A.val ^ (i+t)).rank + t ≤ (A.val ^ i).rank := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hh := ih (by omega); have hd := drop A (i+t) (hn _ (by omega))
        change (A.val ^ (i + (t+1))).rank + (t+1) ≤ _
        rw [← Nat.add_assoc i t 1]; omega
    intro j; have hh := upper A j; rw [ha] at hh
    by_cases h : j < r
    · have hl := lower (j+1) (r-(j+1)) (by omega)
      rw [show j+1+(r-(j+1))=r by omega] at hl
      have := hn r le_rfl; omega
    · omega

private theorem base_hook (A : Good K n) : Hook A.val 0 ↔ A.val = 0 := by
  constructor
  · intro h; apply rk_zero.mp; simpa using h 0
  · intro h j; simp [h]

private theorem hook_rank {A : M K n} {r : ℕ} (h : Hook A r) : A.rank = r := by simpa using h 0

private theorem extension (A : Good K n) (c : V K n) (r : ℕ) : Hook (border A.val c) (r + 1) ↔
    (Hook A.val (r+1) ∧ c ∈ A.val.mulVecLin.range) ∨ (Hook A.val r ∧ A.val ^ r *ᵥ c ≠ 0) := by
  classical
  let B : Good K (n+1) := ⟨border A.val c, (strict_border ..).mpr A.prop⟩
  change Hook B.val (r+1) ↔ _
  rw [hook_iff B (by omega)]
  change (border A.val c).rank = r+1 ∧ border A.val c ^ (r+1) ≠ 0 ↔ _
  rw [border_rank, border_pow, ne_eq, border_zero]
  by_cases hc : c ∈ A.val.mulVecLin.range
  · rw [ite_eq_left hc]
    obtain ⟨x,hx⟩ := hc
    have hmul : A.val ^ r *ᵥ c = A.val ^ (r+1) *ᵥ x := by
      rw [← hx]; change A.val ^ r *ᵥ (A.val *ᵥ x) = _; rw [mulVec_mulVec, pow_succ]
    constructor
    · rintro ⟨hd,hn⟩
      exact Or.inl ⟨(hook_iff A (by omega)).mpr
        ⟨hd, fun hz => hn ⟨hz, by rw [hmul,hz,zero_mulVec]⟩⟩,
        ⟨x,hx⟩⟩
    · rintro (⟨hh,_⟩ | ⟨hh,hp⟩)
      · obtain ⟨hr,hp⟩ := (hook_iff A (by omega)).mp hh
        exact ⟨hr,fun h => hp h.1⟩
      · have hz := hh r
        have he : A.val ^ (r+1) = 0 := rk_zero.mp (by simpa using hz)
        exact False.elim (hp (by rw [hmul,he,zero_mulVec]))
  · simp only [hc, ite_false, Nat.add_right_cancel_iff, and_false, false_or]
    have kill (hr : A.val.rank = r) : A.val ^ (r+1) = 0 := rk_zero.mp (by
      have h := upper A r; rw [hr,Nat.sub_self] at h; exact Nat.eq_zero_of_le_zero h)
    constructor
    · rintro ⟨hd,hn⟩
      have hnc : A.val ^ r *ᵥ c ≠ 0 := fun h => hn ⟨kill hd,h⟩
      refine ⟨?_,hnc⟩
      cases r with
      | zero => exact (base_hook A).mpr (rk_zero.mp hd)
      | succ r => exact (hook_iff A (by omega)).mpr ⟨hd,fun h => hnc (by rw [h,zero_mulVec])⟩
    · rintro ⟨hh,hn⟩; exact ⟨hook_rank hh, fun h => hn h.2⟩

private noncomputable abbrev count (K : Type*) [Field K] (n r : ℕ) :=
  Nat.card {A : Good K n // Hook A.val r}

open scoped Classical in
private theorem fiber [Finite K] (A : Good K n) (r : ℕ) :
    Nat.card {c : V K n // Hook (border A.val c) (r+1)} =
      (if Hook A.val (r+1) then Nat.card K ^ (r+1) else 0) +
      (if Hook A.val r then Nat.card K ^ n - (if r = 0 then 1 else Nat.card K ^ (n-1)) else 0) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun c => extension A c r))]
  have disj (h : Hook A.val (r+1)) (h' : Hook A.val r) : False := by
    have := hook_rank h; have := hook_rank h'; omega
  by_cases hh : Hook A.val (r+1)
  · have hh' := disj hh
    simp only [eq_true hh, eq_false hh', true_and, false_and, or_false, ite_true,
      ite_false, add_zero]
    change Nat.card A.val.mulVecLin.range = _
    rw [Module.natCard_eq_pow_finrank (K := K),
      show finrank K A.val.mulVecLin.range = _ from hook_rank hh]
  · by_cases hp : Hook A.val r
    · simp only [eq_false hh, eq_true hp, false_and, true_and, false_or, ite_false, ite_true,
        zero_add]
      let F := (A.val ^ r).mulVecLin
      change ((F.ker : Set (V K n))ᶜ).ncard = _
      rw [Set.ncard_compl _ (Set.toFinite _), Nat.card_fun, Nat.card_fin]
      congr 1
      cases r with
      | zero => simp [F]
      | succ r =>
        have hf := F.finrank_range_add_finrank_ker
        change (A.val ^ (r + 1)).rank + _ = _ at hf
        rw [hp r, finrank_fin_fun] at hf
        change Nat.card F.ker = _
        rw [Module.natCard_eq_pow_finrank (K := K)]; simp [show finrank K F.ker = n - 1 by omega]
    · simp only [eq_false hh, eq_false hp, false_and, or_false, ite_false, add_zero]
      exact Nat.card_of_isEmpty

open scoped Classical in
private theorem sum_hook [Fintype (Good K n)] (r a : ℕ) :
    (∑ A : Good K n, if Hook A.val r then a else 0) = a * count K n r := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1; rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

private theorem recurrence (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    count K (n+1) (r+1) = Nat.card K ^ (r+1) * count K n (r+1) +
      (Nat.card K ^ n - (if r = 0 then 1 else Nat.card K ^ (n-1))) * count K n r := by
  classical
  let _ := Fintype.ofFinite (Good K n)
  let e : {B : Good K (n+1) // Hook B.val (r+1)} ≃
      Σ A : Good K n, {c : V K n // Hook (border A.val c) (r+1)} :=
    let e₁ : {B : Good K (n+1) // Hook B.val (r+1)} ≃
        {z : Good K n × V K n // Hook (border z.1.val z.2) (r+1)} :=
      (split K n).subtypeEquiv (fun B => by
        have he := congrArg Subtype.val ((split K n).symm_apply_apply B)
        change Hook B.val (r+1) ↔ Hook ((split K n).symm ((split K n) B)).val (r+1)
        rw [he])
    e₁.trans {
      toFun := fun z => ⟨z.val.1,z.val.2,z.prop⟩
      invFun := fun z => ⟨(z.1,z.2.val),z.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [count, Nat.card_congr e, Nat.card_sigma]
  simp_rw [fiber]; rw [Finset.sum_add_distrib, sum_hook, sum_hook]

private theorem count_zero (K : Type*) [Field K] (n : ℕ) : count K n 0 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨0,fun _ _ _ => rfl⟩,fun j => by simp⟩, fun A => ?_⟩
  exact Subtype.ext (Subtype.ext ((base_hook A.val).mp A.prop))

private theorem count_full (K : Type*) [Field K] (n : ℕ) : count K (n+1) (n+1) = 0 := by
  have : IsEmpty {A : Good K (n+1) // Hook A.val (n+1)} := ⟨fun A =>
    ((hook_iff A.val (by omega)).mp A.prop).2 (strict_nil _)⟩
  exact Nat.card_of_isEmpty

private def poly (q r k : ℕ) := ∑ i ∈ Finset.range (k+1), (r+i).choose i * q^i

private theorem poly_step (q r k : ℕ) :
    poly q (r+1) (k+1) = q * poly q (r+1) k + poly q r (k+1) := by
  unfold poly
  rw [Finset.sum_range_succ' _ (k+1), Finset.sum_range_succ' (fun i => (r+i).choose i * q^i) (k+1)]
  simp only [add_zero, Nat.choose_zero_right, pow_zero, mul_one, ← add_assoc,
    Nat.add_right_cancel_iff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  rw [Nat.choose_succ_succ', show r+i+1=r+1+i by omega,
    pow_succ]; ring

private theorem geom (q : ℕ) (hq : 0 < q) (k : ℕ) : (q-1)*poly q 0 k = q^(k+1)-1 := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    have hp : poly q 0 (k+1) = poly q 0 k + q^(k+1) := by simp [poly, Finset.sum_range_succ]
    rw [hp, Nat.mul_add, ih, pow_succ _ (k+1)]
    have hh := Nat.mul_sub_one (q^(k+1)) q
    have hpos : 0 < q^(k+1) := pow_pos hq _
    have hle : q^(k+1) ≤ q^(k+1)*q := Nat.le_mul_of_pos_right _ hq
    rw [Nat.mul_comm (q-1)]; omega

private def expo (r k : ℕ) := (r+1).choose 2 + r*k
private def formula (q r k : ℕ) := (q-1)^(r+1) * q^(expo r k) * poly q (r+1) k

private theorem form_step (q r k : ℕ) : formula q (r+1) (k+1) =
    q^(r+2) * formula q (r+1) k + ((q-1)*q^(r+k+2)) * formula q r (k+1) := by
  have h₁ : r+2 + expo (r+1) k = expo (r+1) (k+1) + 1 := by unfold expo; ring
  have h₂ : r+k+2 + expo r (k+1) = expo (r+1) (k+1) := by
    unfold expo; rw [Nat.choose_succ_succ' (r+1) 1, Nat.choose_one_right]; ring
  have h₃ := congrArg (q ^ ·) h₁
  have h₄ := congrArg (q ^ ·) h₂
  rw [pow_add, pow_succ q (expo (r+1) (k+1))] at h₃
  rw [pow_add] at h₄
  unfold formula; rw [poly_step]
  calc
    _ = (q-1)^(r+1+1) * (q^(expo (r+1) (k+1))*q) * poly q (r+1+1) k +
        ((q-1) * (q-1)^(r+1)) * q^(expo (r+1) (k+1)) * poly q (r+1) (k+1) := by
          rw [pow_succ (q-1) (r+1)]; ring
    _ = _ := by rw [← h₃, ← h₄]; ring

private theorem form_one (q k : ℕ) (hq : 0 < q) :
    formula q 0 (k+1) = q * formula q 0 k + (q^(k+2)-1) := by
  have hg := geom q hq (k+1)
  simp only [formula, expo, poly_step, Nat.zero_add, show Nat.choose 1 2 = 0 from rfl, zero_mul,
    add_zero, pow_zero, mul_one, pow_one]; rw [← hg]; ring

private theorem form_regular (q r : ℕ) :
    formula q (r+1) 0 = (q-1)*q^(r+1) * formula q r 0 := by
  have h (u : ℕ) : poly q u 0 = 1 := by simp [poly]
  simp only [formula, expo, mul_zero, add_zero, h, mul_one, Nat.choose_succ_succ' (r+1) 1,
    Nat.choose_one_right]
  rw [pow_add q, pow_succ (q-1) (r+1)]; ring

private theorem count_formula (K : Type*) [Field K] [Finite K] (r k : ℕ) :
    count K (r+k+2) (r+1) = formula (Nat.card K) r k := by
  let q := Nat.card K
  have hq : 0 < q := Nat.card_pos
  have subpow (t : ℕ) : q^(t+1)-q^t = (q-1)*q^t := by
    rw [Nat.mul_comm (q-1), Nat.mul_sub_one, pow_succ]
  induction r generalizing k with
  | zero =>
    induction k with
    | zero =>
      have h := recurrence K 1 0
      rw [count_full K 0, count_zero] at h
      simpa [formula, expo, poly] using h
    | succ k ih =>
      have h := recurrence K (k+2) 0
      change count K (k+2+1) 1 = q^1 * count K (k+2) 1 + _ at h
      simp only [pow_one, ite_true, count_zero, mul_one] at h
      simp only [Nat.zero_add] at ih ⊢
      rw [show k+1+2=k+2+1 by omega, h, ih, form_one _ _ hq]
  | succ r ih =>
    induction k with
    | zero =>
      have h := recurrence K (r+2) (r+1)
      rw [count_full K (r+1), mul_zero, zero_add] at h
      simp only [Nat.succ_ne_zero, ite_false] at h
      rw [show r+2-1=r+1 by omega] at h
      change count K (r+2+1) (r+2) = (q^(r+2)-q^(r+1))*count K (r+2) (r+1) at h
      rw [subpow, show count K (r+2) (r+1) = _ from ih 0] at h
      simpa only [add_zero, form_regular] using h
    | succ k ihk =>
      have h := recurrence K (r+k+3) (r+1)
      change count K (r+k+3+1) (r+2) = q^(r+2)*count K (r+k+3) (r+2) + _ at h
      simp only [Nat.succ_ne_zero, ite_false] at h
      rw [show r+k+3-1=r+k+2 by omega] at h
      change count K (r+k+3+1) (r+2) = q^(r+2)*count K (r+k+3) (r+2) +
        (q^(r+k+3)-q^(r+k+2))*count K (r+k+3) (r+1) at h
      rw [subpow] at h
      rw [show r+1+(k+1)+2=r+k+3+1 by omega, h, form_step]
      rw [← ihk, ← ih (k+1)]; congr 2; congr 1; omega

end Matrix.TriangularHooks

namespace Matrix

open TriangularHooks

/-- **Strictly upper-triangular matrices of hook Jordan type.** For $n>k\ge2$, consider the
strictly upper-triangular $n\times n$ matrices $A$ over a finite field of order $q$ whose Jordan
blocks have lengths $(n-k+1,1^{k-1})$. Equivalently, writing $r=n-k$, the rank of $A^{j+1}$ is
$\max(r-j,0)$ for every $j\ge0$. Put $\alpha=\binom{n-1}{2}-\binom{k-1}{2}$. The number of such
matrices is $(q-1)^r\sum_{i=0}^{k-1}\binom{n-i-1}{k-i-1}q^{\alpha-i}$.

Source: M. Yip, *Rook placements and Jordan forms of upper-triangular nilpotent matrices*,
Electronic Journal of Combinatorics 25 (2018), no. 1, Paper P1.68,
[DOI](https://doi.org/10.37236/6888), read in
[arXiv:1703.00057v1](https://arxiv.org/pdf/1703.00057v1#page=9), §2.3, Proposition 2.13,
pp. 9–10; see §2.1, Lemma 2.7, p. 6 for the weights of one-column extensions and the attribution
of the general recurrence to Borodin at the beginning of §2. The Pascal-recursion verification
of the hook sum is given here. -/
public theorem natCard_strictUpper_hook_jordan (K : Type*) [Field K] [Finite K] {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k < n) :
    let q := Nat.card K
    let α := (n-1).choose 2 - (k-1).choose 2
    Nat.card {A : Matrix (Fin n) (Fin n) K // (∀ i j, j ≤ i → A i j = 0) ∧
      ∀ j : ℕ, (A^(j+1)).rank = n-k-j} = (q-1)^(n-k) * ∑ i ∈ Finset.range k,
        (n-i-1).choose (k-i-1) * q^(α-i) := by
  dsimp only
  let q := Nat.card K
  let r := n-k-1
  let t := k-1
  have hd : n = r+t+2 := by dsimp [r,t]; omega
  have hk' : k = t+1 := by dsimp [t]; omega
  have hr : n-k = r+1 := by dsimp [r]; omega
  let E := (r+1).choose 2 + r*t
  have alpha : (n-1).choose 2 - (k-1).choose 2 = E+t := by
    have add_choose (a b : ℕ) : (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
      induction b with
      | zero => simp
      | succ b ih => rw [← Nat.add_assoc, Nat.choose_succ_succ' (a+b) 1, Nat.choose_succ_succ' b 1,
          Nat.choose_one_right, Nat.choose_one_right, ih]; ring
    rw [show n-1=(r+1)+t by omega, hk', Nat.add_sub_cancel, add_choose]
    dsimp [E]; nlinarith [Nat.sub_add_cancel (show t.choose 2 ≤
      (r+1).choose 2 + t.choose 2 + (r+1)*t by omega)]
  have hflat : Nat.card {A : M K n // Strict A ∧ Hook A (n-k)} = count K n (n-k) := by
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  rw [hflat, hr, hd, count_formula]
  change (q-1)^(r+1) * q^E * poly q (r+1) t = _
  rw [mul_assoc]; congr 1
  rw [poly, Finset.mul_sum, hk', ← Finset.sum_range_reflect
    (fun i => (r+t+2-i-1).choose (t+1-i-1) * q^((r+t+2-1).choose 2 - (t+1-1).choose 2-i)) (t+1)]
  apply Finset.sum_congr rfl; intro i hi
  have hit := Finset.mem_range.mp hi
  rw [show t+1-1-i=t-i by omega, show r+t+2-(t-i)-1=r+1+i by omega,
    show t+1-(t-i)-1=i by omega, ← hd, ← hk', alpha, show E+t-(t-i)=E+i by omega, pow_add]
  ring

end Matrix
