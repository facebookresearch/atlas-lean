/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.SimpleFox

/-!
# Finite images prescribing the order of a word
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

open MonoidAlgebra

variable {X : Type} [DecidableEq X]

section Permutations

variable {K H : Type} [Field K] [Group H]

-- Affine action encoding the crossed product rule for derivatives.
private noncomputable def affPerm (h : H) (c : MonoidAlgebra K H) :
    Equiv.Perm (MonoidAlgebra K H) where
  toFun m := single h 1 * m + c
  invFun m := single h⁻¹ 1 * (m - c)
  left_inv m := by
    simp only [add_sub_cancel_right, ← mul_assoc, single_mul_single, inv_mul_cancel, mul_one,
      ← one_def, one_mul]
  right_inv m := by
    simp only [← mul_assoc, single_mul_single, mul_inv_cancel, mul_one, ← one_def, one_mul,
      sub_add_cancel]

variable (K) in
private noncomputable def foxPerm (φ : FreeGroup X →* H) (x : X) :
    FreeGroup X →* Equiv.Perm (MonoidAlgebra K H) :=
  FreeGroup.lift fun y => affPerm (φ (FreeGroup.of y)) (if y = x then 1 else 0)

private theorem foxPerm_apply (φ : FreeGroup X →* H) (x : X) (w : FreeGroup X)
    (m : MonoidAlgebra K H) : foxPerm K φ x w m = single (φ w) 1 * m + fox K φ x w := by
  induction w using FreeGroup.induction_on generalizing m with
  | one => simp [fox_one, ← one_def]
  | of y => simp [fox_of, foxPerm, affPerm]
  | inv_of y _ =>
    change (affPerm (φ (FreeGroup.of y)) (if y = x then 1 else 0)).symm m = _
    simp [fox_inv, fox_of, affPerm, mul_add, sub_eq_add_neg]
  | mul a b ha hb =>
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha, fox_mul, map_mul]
    simp only [mul_add, ← mul_assoc, single_mul_single, one_mul]
    abel

end Permutations

private theorem affine_prime {G : Type} [Group G] (φ : FreeGroup X →* G) (i : X)
    (z : FreeGroup X) (hz : φ z = 1) (p : ℕ) [Fact (Nat.Prime p)] :
    (foxPerm (ZMod p) φ i z) ^ p = 1 := by
  have hu (k : ℕ) (a : MonoidAlgebra (ZMod p) G) :
      ((foxPerm (ZMod p) φ i z) ^ k) a = a + k • fox (ZMod p) φ i z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, foxPerm_apply, hz, ← one_def, one_mul,
        add_assoc, succ_nsmul]
  apply Equiv.Perm.ext
  intro a
  rw [hu, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, add_zero]
  rfl

private def Realises (z : FreeGroup X) (m : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : FreeGroup X →* G), orderOf (φ z) = m

private def Detect (z w : FreeGroup X) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : FreeGroup X →* G), φ z = 1 ∧ φ w ≠ 1

omit [DecidableEq X] in
private theorem detect_finset (z : FreeGroup X) (s : Finset (FreeGroup X))
    (h : ∀ w ∈ s, Detect z w) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : FreeGroup X →* G),
      φ z = 1 ∧ ∀ w ∈ s, φ w ≠ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 1, rfl, by simp⟩
  | insert w s _ ih =>
    obtain ⟨G, _, _, φ, hz, hw⟩ := h w (Finset.mem_insert_self _ _)
    obtain ⟨H, _, _, ψ, hz', hs⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
    refine ⟨G × H, inferInstance, inferInstance, φ.prod ψ, Prod.ext hz hz', fun v hv h₁ => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hw (congrArg Prod.fst h₁)
    exact hs _ hv (congrArg Prod.snd h₁)

private theorem detect_step {p : ℕ} [hp : Fact (Nat.Prime p)] (z : FreeGroup X)
    (h : ¬ Realises z p) (w : FreeGroup X) (hw : w ≠ 1)
    (hc : FreeGroup.IsCyclicallyReduced w.toWord)
    (ih : ∀ v : FreeGroup X, v.toWord.length < w.toWord.length → v ≠ 1 → Detect z v) :
    Detect z w := by
  classical
  let s := (w.toWord.sublists.map FreeGroup.mk).toFinset.filter
    (fun u => u.toWord.length < w.toWord.length ∧ u ≠ 1)
  obtain ⟨G, _, _, φ, hz, hs⟩ := detect_finset z s (fun v hv =>
    ih v (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2)
  have hsimple : Simple w.toWord φ := by
    intro A B C he hb hlt
    have hi : B <:+: w.toWord := ⟨A, C, he.symm⟩
    have hB : (FreeGroup.mk B).toWord = B := by
      rw [FreeGroup.toWord_mk, (hc.isReduced.infix hi).reduce_eq]
    refine hs _ (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ?_, by rw [hB]; exact hlt, ?_⟩)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨B, List.mem_sublists.mpr hi.sublist, rfl⟩)
    · intro e
      rw [e, FreeGroup.toWord_one] at hB
      exact hb hB.symm
  obtain ⟨i, hi⟩ := simple_fox_exists (ZMod p) φ w hc hw hsimple
  let ψ := foxPerm (ZMod p) φ i
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (G →₀ ZMod p) := Finite.of_injective (fun f => (f : G → ZMod p))
    (fun _ _ h => DFunLike.coe_injective h)
  have hf : Finite (MonoidAlgebra (ZMod p) G) :=
    Finite.of_injective MonoidAlgebra.coeff MonoidAlgebra.coeff_injective
  have hψ : ψ z = 1 := by
    by_contra he
    exact h ⟨_, inferInstance, inferInstance, ψ, orderOf_eq_prime (affine_prime φ i z hz p) he⟩
  refine ⟨_, inferInstance, inferInstance, ψ, hψ, fun he => hi ?_⟩
  have h0 := DFunLike.congr_fun he 0
  simpa only [ψ, foxPerm_apply, mul_zero, zero_add, Equiv.Perm.one_apply] using h0

omit [DecidableEq X] in
private theorem realise_prime (z : FreeGroup X) (hz : z ≠ 1) (p : ℕ) (hp : Nat.Prime p) :
    Realises z p := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_contra h
  have hh : ∀ n : ℕ, ∀ w : FreeGroup X, w.toWord.length = n → w ≠ 1 → Detect z w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hw
      obtain ⟨v, c, hc, he, hs⟩ :=
        MathlibExt.GroupTheory.Internal.Freiheitssatz.exists_cyclicallyReduced_conj w
      have hv : v ≠ 1 := by rintro rfl; simp [he] at hw
      obtain ⟨G, _, _, φ, hφ, hv'⟩ := detect_step z h v hv hc fun u hu =>
        ih _ ((hu.trans_le hs.length_le).trans_eq hn) u rfl
      refine ⟨G, inferInstance, inferInstance, φ, hφ, ?_⟩
      rw [he, map_mul, map_mul, map_inv]
      intro h1
      apply hv'
      simpa [mul_assoc] using congrArg (fun t => (φ c)⁻¹ * t * φ c) h1
  obtain ⟨_, _, _, _, e, hne⟩ := hh _ z rfl hz
  exact hne e

-- A finite quotient can prescribe any positive order for a nontrivial free word.
omit [DecidableEq X] in
theorem finite_order_word (z : FreeGroup X) (hz : z ≠ 1) (m : ℕ) (hm : 0 < m) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : FreeGroup X →* G), orderOf (φ z) = m := by
  classical
  change Realises z m
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    cases n with
    | zero => exact ⟨Unit, inferInstance, inferInstance, 1, by simp⟩
    | succ n =>
      have hne : z ^ (p ^ n) ≠ 1 := by
        intro h
        have hl : p ^ n ≤ (z ^ (p ^ n)).toWord.length := by
          exact_mod_cast FreeGroup.le_norm_pow hz (p ^ n)
        rw [h, FreeGroup.toWord_one, List.length_nil] at hl
        exact (pow_pos hp.pos n).not_ge hl
      obtain ⟨G, _, _, φ, he⟩ := realise_prime _ hne p hp
      rw [map_pow] at he
      refine ⟨G, inferInstance, inferInstance, φ, ?_⟩
      have hd : orderOf (φ z) ∣ p ^ (n + 1) := by
        rw [orderOf_dvd_iff_pow_eq_one, pow_succ, pow_mul]
        have hh := pow_orderOf_eq_one (φ z ^ (p ^ n))
        rw [he] at hh
        exact hh
      obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp hd
      by_cases h : j ≤ n
      · have he' : (φ z) ^ (p ^ n) = 1 := orderOf_dvd_iff_pow_eq_one.mp
          (hj' ▸ pow_dvd_pow p h)
        rw [he', orderOf_one] at he
        exact False.elim (hp.ne_one he.symm)
      exact hj'.trans (by rw [show j = n + 1 by omega])
  | coprime a b ha hb hc ia ib =>
    obtain ⟨G, _, _, φ, he⟩ := ia (by omega)
    obtain ⟨H, _, _, ψ, he'⟩ := ib (by omega)
    refine ⟨G × H, inferInstance, inferInstance, φ.prod ψ, Nat.dvd_antisymm ?_ ?_⟩
    · rw [orderOf_dvd_iff_pow_eq_one]
      apply Prod.ext
      · change φ z ^ (a * b) = 1
        rw [pow_mul, ← he, pow_orderOf_eq_one, one_pow]
      · change ψ z ^ (a * b) = 1
        rw [mul_comm, pow_mul, ← he', pow_orderOf_eq_one, one_pow]
    · have h := pow_orderOf_eq_one ((φ.prod ψ) z)
      exact hc.mul_dvd_of_dvd_of_dvd (he ▸ orderOf_dvd_of_pow_eq_one
        (show φ z ^ _ = 1 from congrArg Prod.fst h)) (he' ▸ orderOf_dvd_of_pow_eq_one
        (show ψ z ^ _ = 1 from congrArg Prod.snd h))

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
