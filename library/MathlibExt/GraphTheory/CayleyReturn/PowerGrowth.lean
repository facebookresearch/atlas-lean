/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Boxes
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting words and independent powers

If finitely many right translates of a product of two commuting cyclic subgroups cover the
group, for each finite set `S` there exists a natural number `K` with `|S ^ r| ≤ K * (r + 1)^2`
for all natural `r`. For `Steps S` and `3 * r * m ≤ N`, a triple in `S ^ r` with injective
ordered products of nonnegative powers gives at least `(m + 1)^3` elements in `S ^ N`.
-/

public section

open Finset Subgroup
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

/-- There is a natural number `K` such that `|S ^ r| ≤ K * (r + 1)^2` for every natural radius
`r`. -/
@[expose] def Quadratic (S : Finset G) : Prop := ∃ K : ℕ, ∀ r : ℕ, #(S ^ r) ≤ K * (r + 1) ^ 2

/-- If finitely many right translates of a product of two commuting cyclic subgroups cover the
whole group, then for each finite set `S` there is a natural number `K` with
`|S ^ r| ≤ K * (r + 1)^2` for every natural number `r`. -/
theorem quadratic_of_pair (h : PairCover (⊤ : Subgroup G)) (S : Finset G) : Quadratic S := by
  obtain ⟨a,b,hc,F,hF,h⟩ := h
  let B := insert (1 : G) hF.toFinset
  have he (x : G) : ∃ i j : ℤ, ∃ y ∈ B, a ^ i * b ^ j * y = x := by
    obtain ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩ := h (mem_top x)
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hu
    obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp hv
    exact ⟨i,j,w,mem_insert_of_mem (hF.mem_toFinset.mpr hw),rfl⟩
  choose i j y hy hxy using he
  let K := ∑ x ∈ B * S, ((i x).natAbs + (j x).natAbs)
  have hb (n : ℕ) (x : G) (hx : x ∈ S ^ n) : ∃ p q : ℤ, p.natAbs ≤ K * n ∧ q.natAbs ≤ K * n ∧
      ∃ z ∈ B, a ^ p * b ^ q * z = x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, mem_one] at hx
      exact ⟨0,0,by simp,by simp,1,mem_insert_self ..,by simp [hx]⟩
    | succ n ih =>
      rw [pow_succ, mem_mul] at hx
      obtain ⟨u,hu,s,hs,rfl⟩ := hx
      obtain ⟨p,q,hp,hq,z,hz,rfl⟩ := ih u hu
      have hK : (i (z*s)).natAbs + (j (z*s)).natAbs ≤ K :=
        single_le_sum (f := fun x ↦ (i x).natAbs + (j x).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (mul_mem_mul hz hs)
      rw [Nat.mul_succ]
      refine ⟨p + i (z*s), q + j (z*s), (Int.natAbs_add_le ..).trans (by omega),
        (Int.natAbs_add_le ..).trans (by omega), _, hy (z*s), ?_⟩
      rw [zpow_add, zpow_add, mul_assoc (a ^ p * b ^ q)]
      conv_rhs => rw [← hxy (z*s)]
      simp only [mul_assoc]
      rw [← mul_assoc (a ^ i (z*s)), (hc.zpow_zpow _ _).eq, mul_assoc]
  refine ⟨(2*K+1)^2 * B.card, fun n ↦ ?_⟩
  let I := Icc (-(K*n : ℕ) : ℤ) (K*n : ℕ)
  have hi : I.card = 2*K*n+1 := by
    unfold I
    rw [Int.card_Icc, Nat.mul_assoc]
    omega
  have hs : S ^ n ⊆ (I.image fun z ↦ a ^ z) * (I.image fun z ↦ b ^ z) * B := by
    intro x hx
    obtain ⟨p,q,hp,hq,z,hz,rfl⟩ := hb n x hx
    have hp' : p ∈ I := mem_Icc.mpr (by omega)
    have hq' : q ∈ I := mem_Icc.mpr (by omega)
    exact mul_mem_mul (mul_mem_mul (mem_image_of_mem _ hp') (mem_image_of_mem _ hq')) hz
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ I.card * I.card * B.card := card_mul_le.trans (Nat.mul_le_mul_right _
      (card_mul_le.trans (Nat.mul_le_mul card_image_le card_image_le)))
    _ ≤ ((2*K+1)*(n+1))^2 * B.card := by rw [hi, sq]; gcongr <;> nlinarith
    _ = _ := by ring

/-- Suppose the finite set `S` contains the identity and is inverse-closed, `3 * r * m ≤ N`, and
`|S ^ N| < (m + 1)^3`. No triple `a, b, c ∈ S ^ r` makes the map `(i, j, k) ↦ a^i * (b^j * c^k)`
injective on triples of natural numbers. -/
theorem noBox_of_card (hs : Steps S) {r N m : ℕ} (hcost : r * m + (r * m + r * m) ≤ N)
    (hsize : #(S ^ N) < (m + 1) ^ 3) : NoBox (G := G) ↑(S ^ r : Finset G) := by
  intro a ha b hb c hc hi
  let I := Fin (m+1)
  have hp (x : G) (hx : x ∈ S ^ r) (i : I) : x ^ i.val ∈ S ^ (r*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (hs.pow r).one (Nat.le_of_lt_succ i.isLt) (pow_mem_pow hx)
  let f : I × I × I → ↥(S ^ N) := fun p ↦ ⟨a ^ p.1.val * (b ^ p.2.1.val * c ^ p.2.2.val),
    pow_subset_pow_right hs.one hcost (by
      rw [pow_add, pow_add]
      exact mul_mem_mul (hp a ha _) (mul_mem_mul (hp b hb _) (hp c hc _)))⟩
  have hf : Function.Injective f := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
    have h := hi (a₁ := (i.val,j.val,k.val)) (a₂ := (i'.val,j'.val,k'.val))
      (congrArg Subtype.val he)
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_coe, I, Fintype.card_fin] at hh
  exact hsize.not_ge (by rw [show (m+1)^3 = (m+1)*((m+1)*(m+1)) by ring]; exact hh)

end MathlibExt.GraphTheory.CayleyReturn
