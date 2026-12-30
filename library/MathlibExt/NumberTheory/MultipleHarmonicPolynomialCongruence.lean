/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleHarmonic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem powersetCard_succ_insert_disjoint {α : Type} [DecidableEq α] (a : α) (s : Finset α) (n : ℕ) (h : a ∉ s) :
    Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert a)) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [Finset.mem_powersetCard] at ht1
  rw [Finset.mem_image] at ht2
  obtain ⟨u, _, rfl⟩ := ht2
  have hau : a ∈ insert a u := Finset.mem_insert_self a u
  have hat : a ∉ insert a u := by
    have : insert a u ⊆ s := ht1.1
    exact fun hm => h (this hm)
  exact hat hau
private theorem sum_powersetCard_succ_insert {M : Type} [CommSemiring M] {α : Type} [DecidableEq α]
    (a : α) (s : Finset α) (n : ℕ) (h : a ∉ s) (f : α → M) :
    (∑ t ∈ (insert a s).powersetCard (n+1), ∏ i ∈ t, f i) =
    (∑ t ∈ s.powersetCard (n+1), ∏ i ∈ t, f i) +
    f a * (∑ u ∈ s.powersetCard n, ∏ i ∈ u, f i) := by
  rw [Finset.powersetCard_succ_insert h n,
    Finset.sum_union (powersetCard_succ_insert_disjoint a s n h)]
  congr 1
  have hinj : ∀ u ∈ s.powersetCard n, ∀ v ∈ s.powersetCard n, insert a u = insert a v → u = v := by
    intro u hu v hv huv
    rw [Finset.mem_powersetCard] at hu hv
    have hau : a ∉ u := fun hm => h (hu.1 hm)
    have hav : a ∉ v := fun hm => h (hv.1 hm)
    have : (insert a u).erase a = (insert a v).erase a := by rw [huv]
    rwa [Finset.erase_insert hau, Finset.erase_insert hav] at this
  rw [Finset.sum_image hinj]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mem_powersetCard] at hu
  have hau : a ∉ u := fun hm => h (hu.1 hm)
  rw [Finset.prod_insert hau]
private theorem multipleHarmonic_zero (p r : ℕ) : multipleHarmonic p r 0 = 1 := by
  unfold multipleHarmonic
  rw [Finset.powersetCard_zero]
  simp
private theorem multipleHarmonic_succ (p r n : ℕ) :
    multipleHarmonic p (r+1) (n+1) =
    multipleHarmonic p r (n+1) + ((((r+1 : ℕ)) : ZMod p))⁻¹ * multipleHarmonic p r n := by
  unfold multipleHarmonic
  have hIcc : Finset.Icc 1 (r+1) = insert (r+1) (Finset.Icc 1 r) := by
    ext x; simp [Finset.mem_Icc]; omega
  have hmem : (r+1) ∉ Finset.Icc 1 r := by simp [Finset.mem_Icc]
  rw [hIcc]
  exact sum_powersetCard_succ_insert (r+1) (Finset.Icc 1 r) n hmem (fun i => ((i : ZMod p))⁻¹)

private theorem inv_pow_sum_general (p m : ℕ) (hp : p.Prime) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ m) = if p - 1 ∣ m then -1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  calc
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
      -- Index each unit by the representative of its inverse in [1, p - 1].
      symm
      refine Finset.sum_bij (fun u _ => ((u : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (inv_ne_zero u.ne_zero),
          Nat.le_sub_one_of_lt (ZMod.val_lt _)⟩
      · intro u _ v _ h
        exact Units.ext (inv_injective (ZMod.val_injective p h))
      · intro k hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
        have hkp := Nat.lt_of_le_sub_one hp.pos hk₂
        have hk0 : (k : ZMod p) ≠ 0 :=
          mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt hk₁ hkp)
        refine ⟨Units.mk0 (k : ZMod p)⁻¹ (inv_ne_zero hk0), Finset.mem_univ _, ?_⟩
        rw [Units.val_mk0, inv_inv, ZMod.val_cast_of_lt hkp]
      · intro u _
        rw [ZMod.natCast_zmod_val, inv_inv]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) m

private theorem choose_mod_prime (p j : ℕ) (hp : p.Prime) (hj : j < p) :
    (((p - 1).choose j : ℕ) : ZMod p) = (-1 : ZMod p) ^ j := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp : j < p := by omega
    have hpascal := Nat.choose_succ_right p j hp.pos
    have hvanish : ((p.choose (j+1) : ℕ) : ZMod p) = 0 := by
      by_cases hj0 : j + 1 = 0
      · omega
      · have hdvd := hp.dvd_choose_self hj0 (by omega : j + 1 < p)
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : (((p-1).choose j : ℕ) : ZMod p) + (((p-1).choose (j+1) : ℕ) : ZMod p) = 0 := by
      have hcc := congrArg (fun n : ℕ => ((n : ℕ) : ZMod p)) hpascal
      simp only [Nat.cast_add] at hcc
      rw [hvanish] at hcc
      exact hcc.symm
    have ih' := ih hjp
    rw [ih'] at hcast
    have hnext : (((p-1).choose (j+1) : ℕ) : ZMod p) = -((-1 : ZMod p)^j) := eq_neg_of_add_eq_zero_right hcast
    rw [hnext, pow_succ, mul_neg, mul_one]

private theorem coeff_one_sub_X_pow (p k j : ℕ) :
    (((1 - (Polynomial.X : Polynomial (ZMod p)))^k).coeff j) = (-1 : ZMod p)^j * ((k.choose j : ℕ) : ZMod p) := by
  have hC : (-1 : Polynomial (ZMod p)) = Polynomial.C (-1 : ZMod p) := by rw [map_neg, Polynomial.C_1]
  have h1 : (1 - (Polynomial.X : Polynomial (ZMod p))) = -((Polynomial.X + Polynomial.C (-1 : ZMod p))) := by
    simp [sub_eq_add_neg, add_comm]
  rw [h1, neg_pow, hC, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  by_cases hjk : j ≤ k
  · have hpow : (-1 : ZMod p)^k * (-1 : ZMod p)^(k - j) = (-1 : ZMod p)^j := by
      have e1 : (-1 : ZMod p)^k * (-1)^(k-j) = (-1)^(k + (k - j)) := by rw [← pow_add]
      have e2 : k + (k - j) = j + 2 * (k - j) := by omega
      rw [e1, e2, pow_add]
      have hsq : (-1 : ZMod p)^(2 * (k - j)) = 1 := by
        have heven : Even (2 * (k - j)) := even_two.mul_right _
        exact Even.neg_one_pow heven
      rw [hsq, mul_one]
    calc (-1 : ZMod p)^k * ((-1)^(k-j) * _) = ((-1)^k * (-1)^(k-j)) * _ := by ring
      _ = (-1)^j * _ := by rw [hpow]
  · push Not at hjk
    have hchoose : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

private theorem multipleHarmonic_eq_zero_of_pos (p m : ℕ) (hm : 0 < m) :
    multipleHarmonic p 0 m = 0 := by
  unfold multipleHarmonic
  have hicc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [hicc]
  have hempty : (∅ : Finset ℕ).powersetCard m = ∅ := Finset.powersetCard_eq_empty.mpr (by simpa using hm)
  rw [hempty, Finset.sum_empty]

private theorem inv_mul_choose_identity (p k j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hkp : k < p) :
    ((((j : ZMod p))⁻¹) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p)) =
    ((((k : ZMod p))⁻¹) * ((((k.choose j : ℕ))) : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hj0 : (j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff j p).mp (Nat.not_dvd_of_pos_of_lt hj1 (hjk.trans_lt hkp))
  have hk0 : (k : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt (hj1.trans hjk) hkp)
  rw [inv_mul_eq_inv_mul_iff hj0 hk0, mul_comm _ (k : ZMod p)]
  have h := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
  rw [Nat.sub_add_cancel hj1, Nat.sub_add_cancel (hj1.trans hjk)] at h
  simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) h

private theorem S_recurrence (p j m : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hjp1 : j + 1 ≤ p - 1) (hm1 : 1 ≤ m) :
    (∑ k ∈ Finset.Icc (j+1) (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose j : ℕ) : ZMod p)) =
    ((((j : ZMod p))⁻¹) * ∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ (m - 1)) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) -
    (∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hm_eq : m = (m - 1) + 1 := by omega
  have hj_eq : j = (j - 1) + 1 := by omega
  -- term identity
  have hterm : ∀ k ∈ Finset.Icc j (p - 1),
      ((((j : ZMod p))⁻¹) * ((((k : ZMod p))⁻¹) ^ (m - 1)) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) -
      ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose (j - 1) : ℕ) : ZMod p) =
      ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose j : ℕ) : ZMod p) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hkp : k < p := by omega
    have hjk : j ≤ k := by omega
    have hJK := inv_mul_choose_identity p k j hp hj1 hjk hkp
    have hA : ((((j : ZMod p))⁻¹) * ((((k : ZMod p))⁻¹) ^ (m - 1)) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) =
        (((((k : ZMod p))⁻¹) ^ (m - 1)) * ((((k : ZMod p))⁻¹))) * (((k.choose j : ℕ)) : ZMod p) := by
      calc ((((j : ZMod p))⁻¹) * ((((k : ZMod p))⁻¹) ^ (m - 1)) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) =
          ((((k : ZMod p))⁻¹) ^ (m - 1)) * ((((j : ZMod p))⁻¹) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) := by ring
        _ = ((((k : ZMod p))⁻¹) ^ (m - 1)) * ((((k : ZMod p))⁻¹) * (((k.choose j : ℕ)) : ZMod p)) := by rw [hJK]
        _ = (((((k : ZMod p))⁻¹) ^ (m - 1)) * ((((k : ZMod p))⁻¹))) * (((k.choose j : ℕ)) : ZMod p) := by ring
    have hpow : ((((k : ZMod p))⁻¹) ^ (m - 1)) * ((((k : ZMod p))⁻¹)) = ((((k : ZMod p))⁻¹) ^ m) := by
      conv_lhs => rw [← pow_succ]
      congr 1
      omega
    rw [hA, hpow]
    rw [Nat.choose_eq_choose_pred_add hk1 hj1, Nat.cast_add]
    ring
  -- sum manipulation
  have hsum_eq : ((((j : ZMod p))⁻¹) * ∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ (m - 1)) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) -
      (∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose (j - 1) : ℕ) : ZMod p)) =
      ∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose j : ℕ) : ZMod p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have h := hterm k hk
    rwa [mul_assoc] at h
  rw [hsum_eq]
  -- restrict from Icc j to Icc (j+1) since k=j term is zero
  have hsplit : Finset.Icc j (p - 1) = insert j (Finset.Icc (j + 1) (p - 1)) := by
    have hle : j ≤ p - 1 := by omega
    have hsucc : Order.succ j = j + 1 := rfl
    have h := Finset.insert_Icc_succ_left_eq_Icc (a := j) (b := p - 1) hle
    rw [hsucc] at h
    exact h.symm
  have hnotmem : j ∉ Finset.Icc (j + 1) (p - 1) := by simp [Finset.mem_Icc]
  have hterm_j : ((((j : ZMod p))⁻¹) ^ m) * ((((j - 1).choose j : ℕ)) : ZMod p) = 0 := by
    have h0 : (j - 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, Nat.cast_zero, mul_zero]
  have hsum_split : (∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose j : ℕ) : ZMod p)) =
      (∑ k ∈ Finset.Icc (j + 1) (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose j : ℕ) : ZMod p)) := by
    rw [hsplit, Finset.sum_insert hnotmem, hterm_j, zero_add]
  exact hsum_split.symm

private theorem key_aux (p : ℕ) (hp : p.Prime) (j : ℕ) (hj1 : 1 ≤ j) :
    j ≤ p - 1 → ∀ m : ℕ, m < p - 1 →
    multipleHarmonic p (j - 1) m =
    (-1 : ZMod p) ^ (m + j) * ∑ k ∈ Finset.Icc j (p - 1), ((((k : ZMod p))⁻¹) ^ m) * (((k - 1).choose (j - 1) : ℕ) : ZMod p) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _ m hm
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
      inv_pow_sum_general p m hp, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hm]
    by_cases hm0 : m = 0
    · simp [hm0, multipleHarmonic_zero]
    · rw [multipleHarmonic_eq_zero_of_pos p m (Nat.pos_of_ne_zero hm0), ite_eq_right hm0, mul_zero]
  | succ j hj IH =>
    intro hjp m hm
    have hj_le : j ≤ p - 1 := by omega
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hjp_lt : j + 1 < p + 1 := by omega
    have hj_sub : (j + 1) - 1 = j := by omega
    rw [hj_sub]
    by_cases hm0 : m = 0
    · -- m = 0 case: H = 1, RHS via hockey-stick
      subst hm0
      rw [multipleHarmonic_zero]
      simp only [pow_zero, one_mul]
      -- hockey-stick with shift
      have hstick : (∑ k ∈ Finset.Icc (j+1) (p - 1), (((k - 1).choose j : ℕ) : ZMod p)) =
          (((p - 1).choose (j+1) : ℕ) : ZMod p) := by
        have hbij : ∀ t ∈ Finset.Icc j (p - 2), ∃ k ∈ Finset.Icc (j+1) (p - 1), k - 1 = t := by
          intro t ht
          rw [Finset.mem_Icc] at ht
          refine ⟨t + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        have hsum_nat : ∑ k ∈ Finset.Icc (j+1) (p - 1), (k-1).choose j = (p-1).choose (j+1) := by
          have h1 : ∑ k ∈ Finset.Icc (j+1) (p - 1), (k-1).choose j = ∑ t ∈ Finset.Icc j (p-2), t.choose j := by
            apply Finset.sum_bij (fun k _ => k - 1)
            · intro k hk
              rw [Finset.mem_Icc] at hk ⊢
              omega
            · intro a ha b hb hab
              rw [Finset.mem_Icc] at ha hb
              omega
            · intro t ht
              rw [Finset.mem_Icc] at ht
              refine ⟨t + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
            · intro k hk
              rfl
          rw [h1]
          have h2 := Nat.sum_Icc_choose (p-2) j
          -- Nat.sum_Icc_choose n k: ∑ m ∈ Icc k n, m.choose k = (n+1).choose (k+1)
          -- with n=p-2, k=j: ∑_{m∈Icc j (p-2)} = (p-2+1).choose (j+1) = (p-1).choose (j+1)
          have hp2 : p - 2 + 1 = p - 1 := by omega
          rw [hp2] at h2
          exact h2
        have hcast : (∑ k ∈ Finset.Icc (j+1) (p - 1), (((k - 1).choose j : ℕ) : ZMod p)) =
            ((((∑ k ∈ Finset.Icc (j+1) (p - 1), (k-1).choose j : ℕ)) : ZMod p)) := by
          push_cast
          rfl
        rw [hcast, hsum_nat]
      rw [hstick, choose_mod_prime p (j+1) hp (by omega)]
      -- (-1)^(0+(j+1)) * (-1)^(j+1) = 1
      have hpow : (-1 : ZMod p) ^ (0 + (j+1)) * (-1 : ZMod p) ^ (j+1) = 1 := by
        rw [Nat.zero_add, ← pow_add]
        have heven : Even ((j+1) + (j+1)) := ⟨j+1, rfl⟩
        exact Even.neg_one_pow heven
      -- goal: 1 = (-1)^(0+(j+1)) * (-1)^(j+1) ? Actually LHS=1 (from H), RHS=... ; need 1 = ...
      -- Our goal after rw: 1 = (-1)^(0+(j+1)) * (-1)^(j+1) ? Let's see: LHS H=1, RHS = (-1)^... * C, C=(-1)^..., so RHS = (-1)^...*(-1)^... =1 via hpow. So goal 1 = ... becomes ... =1? Actually goal is H = RHS, H=1, RHS=... , so 1 = ... . Use hpow.symm.
      exact hpow.symm
    · -- m ≥ 1 case
      obtain ⟨mt, rfl⟩ : ∃ mt, m = mt + 1 := ⟨m-1, by omega⟩
      have hm1 : 1 ≤ mt + 1 := by omega
      have hmt_lt : mt < p - 1 := by omega
      have hj1' : 1 ≤ j := hj
      have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1').symm
      -- H recurrence: H_j^{mt+1} = H_{j-1}^{mt+1} + j⁻¹ * H_{j-1}^{mt}
      have hHrec : multipleHarmonic p j (mt + 1) =
          multipleHarmonic p (j - 1) (mt + 1) + ((((j : ℕ)) : ZMod p))⁻¹ * multipleHarmonic p (j - 1) mt := by
        have e := multipleHarmonic_succ p (j - 1) mt
        have hjc : (j - 1) + 1 = j := Nat.sub_add_cancel hj1'
        rw [hjc] at e
        -- e has ((((j-1)+1 : ℕ)):ZMod)⁻¹, need ((j:ZMod))⁻¹ ; they are equal since (j-1)+1=j as Nats
        simpa [hjc] using e
      rw [hHrec]
      have IH1 := IH hj_le (mt + 1) (by omega : mt + 1 < p - 1)
      have IH0 := IH hj_le mt hmt_lt
      rw [IH1, IH0]
      have hS := S_recurrence p j (mt + 1) hp hj hjp hm1
      -- hS : S(j+1) = j⁻¹*S(j,mt) - S(j,mt+1)  (with appropriate sums)
      -- Goal: H_{j-1}^{mt+1} + j⁻¹*H_{j-1}^{mt} = (-1)^{(mt+1)+(j+1)} * S(j+1)
      -- Substitute IH1, IH0: LHS = c1*S1 + j⁻¹*(c0*S0) where c1=(-1)^{(mt+1)+j}, c0=(-1)^{mt+j}, S1=S(j,mt+1), S0=S(j,mt)
      -- RHS = c2*S(j+1) where c2=(-1)^{(mt+1)+(j+1)}, S(j+1)=j⁻¹*S0 - S1 (via hS)
      -- Sign: c1 = -c2? Since (mt+1)+j+1 = (mt+1)+(j+1)? Actually c1 exponent (mt+1)+j, c2 exponent (mt+1)+(j+1) = c1 exponent +1, so c2 = -c1. Similarly c0 exponent mt+j, c1 exponent (mt+1)+j = c0 exponent +1, so c1 = -c0. Good.
      -- Then LHS = c1*S1 + j⁻¹*c0*S0 = c1*S1 - j⁻¹*c1*S0 (since c0 = -c1) = -c1*(j⁻¹*S0 - S1) = c2*(j⁻¹*S0 - S1) = RHS. Good!
      have hsign1 : (-1 : ZMod p) ^ ((mt + 1) + (j + 1)) = -((-1 : ZMod p) ^ ((mt + 1) + j)) := by
        have e : (mt + 1) + (j + 1) = ((mt + 1) + j) + 1 := by omega
        rw [e, pow_succ]
        ring
      have hsign0 : (-1 : ZMod p) ^ (mt + j) = -((-1 : ZMod p) ^ ((mt + 1) + j)) := by
        have e : (mt + 1) + j = (mt + j) + 1 := by omega
        rw [e, pow_succ]
        ring
        -- (-1)^{t+1} = (-1)^t * (-1) = -(-1)^t, so (-1)^t = -(-1)^{t+1}? Actually from e: c1 = c0*(-1) = -c0, so c0 = -c1. Good.
      simp only [Nat.add_sub_cancel] at hS
      rw [hS, hsign1, hsign0]
      ring


/-- **Mattarei–Tauraso polynomial congruence for multiple harmonic sums.** Let $n \ge 1$ and let
$p$ be a prime with $p > n + 1$, write $H_r^{(m)}$ for the multiple harmonic sum modulo $p$, and
write $k^{-1}$ for the inverse of $k$ in $\mathbb{Z}/p\mathbb{Z}$. Then, as polynomials in $x$
over $\mathbb{Z}/p\mathbb{Z}$,
$$\sum_{k=1}^{p-1} H_{k-1}^{(n-1)} k^{-1} x^k = (-1)^{n-1} \sum_{k=1}^{p-1} (k^{-1})^n (1 - x)^k.$$

Proves `Wanted` entry `multiple_harmonic_polynomial_congruence`.

Source: `https://cs.uwaterloo.ca/journals/JIS/VOL13/Tauraso/tauraso22.tex`, Lemma `Gg`,
semantic concept `jis_sem_1e299eb15a144f108cb2fe31`,
statement `jis_9e5865a09e42b4fb025d838d`.
-/
theorem multiple_harmonic_polynomial_congruence (n p : ℕ) (hn : 0 < n)
    (hp : p.Prime) (hpp : n + 1 < p) :
    (∑ k ∈ Finset.Icc 1 (p - 1),
      Polynomial.C (multipleHarmonic p (k - 1) (n - 1) * (((k : ZMod p))⁻¹)) *
        (Polynomial.X : Polynomial (ZMod p)) ^ k) =
    Polynomial.C ((-1 : ZMod p) ^ (n - 1)) *
      ∑ k ∈ Finset.Icc 1 (p - 1),
        Polynomial.C (((((k : ZMod p))⁻¹) ^ n)) *
          (1 - (Polynomial.X : Polynomial (ZMod p))) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hmlt : m < p - 1 := by omega
  have hsum_n : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ (m + 1)) = 0 := by
    rw [inv_pow_sum_general p (m + 1) hp,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (Nat.lt_sub_of_add_lt hpp))]
  apply Polynomial.ext
  intro j
  have hLHS : (((∑ k ∈ Finset.Icc 1 (p - 1),
      Polynomial.C (multipleHarmonic p (k - 1) m * (((k : ZMod p))⁻¹)) *
        (Polynomial.X : Polynomial (ZMod p)) ^ k) : Polynomial (ZMod p)).coeff j) =
      (if j ∈ Finset.Icc 1 (p - 1) then multipleHarmonic p (j - 1) m * (((j : ZMod p))⁻¹) else 0) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        ((Polynomial.C (multipleHarmonic p (k - 1) m * (((k : ZMod p))⁻¹)) *
          (Polynomial.X : Polynomial (ZMod p)) ^ k).coeff j) =
        (if j = k then multipleHarmonic p (k - 1) m * (((k : ZMod p))⁻¹) else 0) := by
      intro k _
      rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_ite_eq _ _ _
  have hRHS : ((Polynomial.C ((-1 : ZMod p) ^ m) *
      (∑ k ∈ Finset.Icc 1 (p - 1),
        Polynomial.C (((((k : ZMod p))⁻¹) ^ (m + 1))) *
          (1 - (Polynomial.X : Polynomial (ZMod p))) ^ k) : Polynomial (ZMod p)).coeff j) =
      (-1 : ZMod p) ^ m * ∑ k ∈ Finset.Icc 1 (p - 1),
        ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p)) := by
    rw [Polynomial.coeff_C_mul]
    congr 1
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_C_mul, coeff_one_sub_X_pow]
  rw [hLHS, hRHS]
  by_cases hj0 : j = 0
  · subst hj0
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
    rw [ite_eq_right hnot]
    have hsum0 : (∑ k ∈ Finset.Icc 1 (p - 1),
          ((((k : ZMod p))⁻¹) ^ (m + 1)) *
          ((-1 : ZMod p) ^ (0 : ℕ) * (((k.choose 0 : ℕ)) : ZMod p))) =
        ∑ k ∈ Finset.Icc 1 (p - 1), ((((k : ZMod p))⁻¹) ^ (m + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [hsum0, hsum_n, mul_zero]
  · by_cases hjmem : j ∈ Finset.Icc 1 (p - 1)
    · rw [Finset.mem_Icc] at hjmem
      obtain ⟨hj1, hjp⟩ := hjmem
      rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hj1, hjp⟩)]
      have hkey := key_aux p hp j hj1 hjp m hmlt
      have hsub : Finset.Icc j (p - 1) ⊆ Finset.Icc 1 (p - 1) :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have hpoint : ∀ k ∈ Finset.Icc j (p - 1),
          ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((((k.choose j : ℕ))) : ZMod p) =
          ((((j : ZMod p))⁻¹)) * (((((k : ZMod p))⁻¹) ^ m) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkp : k < p := by omega
        have hjk : j ≤ k := by omega
        have hJK := inv_mul_choose_identity p k j hp hj1 hjk hkp
        have hpow : ((((k : ZMod p))⁻¹) ^ (m + 1)) =
            ((((k : ZMod p))⁻¹) ^ m) * ((((k : ZMod p))⁻¹)) := pow_succ _ _
        rw [hpow]
        calc ((((k : ZMod p))⁻¹) ^ m * (((k : ZMod p))⁻¹)) * ((((k.choose j : ℕ))) : ZMod p)
            = ((((k : ZMod p))⁻¹) ^ m) * (((((k : ZMod p))⁻¹) * ((((k.choose j : ℕ))) : ZMod p))) := by ring
          _ = ((((k : ZMod p))⁻¹) ^ m) * (((((j : ZMod p))⁻¹) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p))) := by rw [← hJK]
          _ = ((((j : ZMod p))⁻¹)) * (((((k : ZMod p))⁻¹) ^ m) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p)) := by ring
      have hvan : ∀ k ∈ Finset.Icc 1 (p - 1), k ∉ Finset.Icc j (p - 1) →
          ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p)) = 0 := by
        intro k hk hkout
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Icc] at hkout
        push_neg at hkout
        have hkj : k < j := by omega
        have hC : k.choose j = 0 := Nat.choose_eq_zero_of_lt hkj
        rw [hC, Nat.cast_zero, mul_zero, mul_zero]
      have hrestr : (∑ k ∈ Finset.Icc 1 (p - 1),
            ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p))) =
          ∑ k ∈ Finset.Icc j (p - 1),
            ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p)) := by
        have h := Finset.sum_subset hsub (fun k hk hkout => hvan k hk hkout)
        exact h.symm
      rw [hrestr]
      have hfact : (∑ k ∈ Finset.Icc j (p - 1),
            ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p))) =
          ((-1 : ZMod p) ^ j * ((((j : ZMod p))⁻¹))) *
            (∑ k ∈ Finset.Icc j (p - 1),
              ((((k : ZMod p))⁻¹) ^ m) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hp_k := hpoint k hk
        calc ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * ((((k.choose j : ℕ))) : ZMod p))
            = ((-1 : ZMod p) ^ j) * (((((k : ZMod p))⁻¹) ^ (m + 1)) * ((((k.choose j : ℕ))) : ZMod p)) := by ring
          _ = ((-1 : ZMod p) ^ j) * (((((j : ZMod p))⁻¹)) * (((((k : ZMod p))⁻¹) ^ m) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p))) := by rw [hp_k]
          _ = ((-1 : ZMod p) ^ j * ((((j : ZMod p))⁻¹))) * (((((k : ZMod p))⁻¹) ^ m) * ((((k - 1).choose (j - 1) : ℕ)) : ZMod p)) := by ring
      rw [hfact, hkey]
      have hpow : (-1 : ZMod p) ^ (m + j) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ j := pow_add _ _ _
      rw [hpow]
      ring
    · rw [ite_eq_right hjmem]
      have hjgt : p - 1 < j := by
        rw [Finset.mem_Icc] at hjmem
        push_neg at hjmem
        omega
      have hzero : ∀ k ∈ Finset.Icc 1 (p - 1),
          ((((k : ZMod p))⁻¹) ^ (m + 1)) * ((-1 : ZMod p) ^ j * (((k.choose j : ℕ)) : ZMod p)) = 0 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hC : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hC, Nat.cast_zero, mul_zero, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]

end MetaMathlibExt
