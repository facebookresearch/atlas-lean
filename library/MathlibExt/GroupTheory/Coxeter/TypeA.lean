/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The Coxeter group of type `Aₙ` is the symmetric group

Mathlib's Coxeter matrix `CoxeterMatrix.A n` has `n` generators `sᵢ`, indexed by `Fin n`, with
the Coxeter relations `sᵢ ^ 2 = 1`, `(sᵢ sⱼ) ^ 3 = 1` for `|i - j| = 1` and `(sᵢ sⱼ) ^ 2 = 1` for
`|i - j| ≥ 2`. This file shows that
its Coxeter group is isomorphic to the symmetric group `Equiv.Perm (Fin (n + 1))`, the `i`-th
simple reflection going to the adjacent transposition `Equiv.swap i.castSucc i.succ`.

The adjacent transpositions satisfy the Coxeter relations, so they define a homomorphism from the
Coxeter group to `Equiv.Perm (Fin (n + 1))`, which is surjective because they generate the
symmetric group (`Equiv.Perm.mclosure_swap_castSucc_succ`). For injectivity we bound the order of
the Coxeter group: by induction on the length of a word in the generators, each element of the
Coxeter group of `CoxeterMatrix.A (n + 1)` lies in one of `n + 2` right cosets of the image of the
Coxeter group of `CoxeterMatrix.A n`. Hence the Coxeter group of `CoxeterMatrix.A n` has at most
`(n + 1)!` elements, and a surjection onto `Equiv.Perm (Fin (n + 1))` is a bijection.

## Main results

* `CoxeterMatrix.isLiftable_A_swap`: the adjacent transpositions satisfy the Coxeter relations of
  `CoxeterMatrix.A n`.
* `CoxeterMatrix.groupAMulEquivPerm n : (CoxeterMatrix.A n).Group ≃* Equiv.Perm (Fin (n + 1))`,
  with `CoxeterMatrix.groupAMulEquivPerm_simple` giving the images of the simple reflections.
* `CoxeterMatrix.coxeterSystemPerm n`: the resulting Coxeter system on `Equiv.Perm (Fin (n + 1))`,
  whose simple reflections are the adjacent transpositions.
* `CoxeterMatrix.nat_card_groupA`: the Coxeter group of `CoxeterMatrix.A n` has `(n + 1)!`
  elements.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer: the symmetric groups as the reflection groups of type `A` of the regular simplices.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace CoxeterMatrix

variable {n : ℕ}

private lemma swap_mul_swap_pow_three {a b c : Fin (n + 1)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap a c) ^ 3 = 1 := by
  rw [← (Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc).orderOf]
  exact pow_orderOf_eq_one _

/-- For `i j : Fin n` with `(i : ℕ) + 1 = j`, the product of the adjacent transpositions
`Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ` of `Fin (n + 1)` has cube `1`. -/
private lemma swap_mul_swap_succ_pow_three {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    (Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ) ^ 3 = 1 := by
  have he : j.castSucc = i.succ := by ext; simp; omega
  rw [he, Equiv.swap_comm i.castSucc]
  refine swap_mul_swap_pow_three Fin.castSucc_lt_succ.ne' ?_ ?_ <;>
  · intro h'; have := congrArg Fin.val h'; simp at this; omega

/-- **The adjacent transpositions satisfy the Coxeter relations of type `Aₙ`.** The map sending
`i : Fin n` to the transposition `Equiv.swap i.castSucc i.succ` of `Fin (n + 1)` is liftable for
`CoxeterMatrix.A n`. -/
theorem isLiftable_A_swap : (CoxeterMatrix.A n).IsLiftable
    (fun i : Fin n => (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1)))) := by
  intro i j
  rw [show (CoxeterMatrix.A n).M i j = if i = j then 1
    else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 from rfl]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ite_false]
    by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
    · simp only [hadj, ite_true]
      rcases hadj with h | h
      · -- case `j + 1 = i`: invert the relation for the pair `(j, i)`
        rw [← inv_inj, ← inv_pow, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, inv_one]
        exact swap_mul_swap_succ_pow_three h
      · -- case `i + 1 = j`
        exact swap_mul_swap_succ_pow_three h
    · simp only [hadj, ite_false]
      push Not at hadj
      have hd : (Equiv.swap i.castSucc i.succ).Disjoint (Equiv.swap j.castSucc j.succ) := by
        apply Equiv.Perm.disjoint_swap_swap
        have hij' : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega
      rw [pow_two, mul_assoc, ← mul_assoc (Equiv.swap j.castSucc j.succ),
        ← hd.commute.eq, mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

section Words

variable {G : Type*} [Group G] (s : ℕ → G)

private def descWord (a : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => descWord a k * s (a - k)

variable {s} {N : ℕ} (hsq : ∀ i ≤ N, s i * s i = 1)
  (hcomm : ∀ i j, j ≤ N → i + 2 ≤ j → s i * s j = s j * s i)
  (hbraid : ∀ i, i + 1 ≤ N → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))

include hcomm in
private lemma commute_descWord {a : ℕ} (ha : a ≤ N) {i : ℕ} :
    ∀ k, i + k + 1 ≤ a → s i * descWord s a k = descWord s a k * s i
  | 0, _ => by simp [descWord]
  | k + 1, h => by
    rw [descWord, ← mul_assoc, commute_descWord ha k (by omega), mul_assoc,
      hcomm i (a - k) (by omega) (by omega), mul_assoc]

include hcomm hbraid in
private lemma descWord_mul_shift {a : ℕ} (ha : a ≤ N) {i : ℕ} :
    ∀ k, k ≤ a + 1 → a + 1 < i + k → i ≤ a →
      descWord s a k * s i = s (i - 1) * descWord s a k
  | 0, _, h, hi => by omega
  | k + 1, hk, h, hi => by
    rw [descWord]
    by_cases hb : a - k + 2 ≤ i
    · rw [mul_assoc, hcomm (a - k) i (by omega) hb, ← mul_assoc,
        descWord_mul_shift ha k (by omega) (by omega) hi, mul_assoc]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hcomm' := commute_descWord hcomm ha (i := a - (k' + 1)) k' (by omega)
      have hbr := hbraid (a - (k' + 1)) (by omega)
      have hk' : a - k' = a - (k' + 1) + 1 := by omega
      have hi' : i = a - (k' + 1) + 1 := by omega
      rw [descWord, hk', hi', Nat.add_sub_cancel]
      calc descWord s a k' * s (a - (k' + 1) + 1) * s (a - (k' + 1)) * s (a - (k' + 1) + 1)
          = descWord s a k' * (s (a - (k' + 1) + 1) * s (a - (k' + 1)) *
              s (a - (k' + 1) + 1)) := by simp only [mul_assoc]
        _ = descWord s a k' * (s (a - (k' + 1)) * s (a - (k' + 1) + 1) * s (a - (k' + 1))) := by
              rw [hbr]
        _ = (s (a - (k' + 1)) * descWord s a k') * s (a - (k' + 1) + 1) * s (a - (k' + 1)) := by
              rw [hcomm']; simp only [mul_assoc]
        _ = s (a - (k' + 1)) * (descWord s a k' * s (a - (k' + 1) + 1) * s (a - (k' + 1))) := by
              simp only [mul_assoc]

include hsq hcomm hbraid in
private lemma coset_step (H : Subgroup G) (hH : ∀ i < N, s i ∈ H) {h : G} (hh : h ∈ H) {k : ℕ}
    (hk : k ≤ N + 1) {i : ℕ} (hi : i ≤ N) :
    ∃ h' ∈ H, ∃ k' ≤ N + 1, h * descWord s N k * s i = h' * descWord s N k' := by
  rcases lt_trichotomy (i + k) N with hlt | heq | hgt
  · refine ⟨h * s i, H.mul_mem hh (hH i (by omega)), k, hk, ?_⟩
    rw [mul_assoc, ← commute_descWord hcomm le_rfl k (by omega), mul_assoc]
  · refine ⟨h, hh, k + 1, by omega, ?_⟩
    rw [descWord, show N - k = i by omega, mul_assoc]
  · rcases Nat.lt_or_ge (N + 1) (i + k) with hgt' | hle
    · refine ⟨h * s (i - 1), H.mul_mem hh (hH (i - 1) (by omega)), k, hk, ?_⟩
      rw [mul_assoc, descWord_mul_shift hcomm hbraid le_rfl k hk hgt' hi, mul_assoc]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨h, hh, k', by omega, ?_⟩
      rw [descWord, show N - k' = i by omega, mul_assoc, mul_assoc, hsq i hi, mul_one]

end Words

section Coxeter

private lemma A_apply (m : ℕ) (i j : Fin m) : (CoxeterMatrix.A m) i j =
    if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl

variable (n : ℕ)

private def simpleOfNat (i : ℕ) : (CoxeterMatrix.A (n + 1)).Group :=
  if h : i < n + 1 then (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple ⟨i, h⟩ else 1

variable {n}

private lemma commute_of_sq {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (h : (a * b) ^ 2 = 1) : a * b = b * a := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact h)
  rw [this, mul_inv_rev, hai, hbi]

private lemma braid_of_cube {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (h : (a * b) ^ 3 = 1) : a * b * a = b * a * b := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h1 : a * b * a * (b * a * b) = 1 := by
    rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, mul_inv_rev, hai, hbi, mul_assoc]

private lemma simpleOfNat_sq {i : ℕ} (hi : i ≤ n) : simpleOfNat n i * simpleOfNat n i = 1 := by
  simp only [simpleOfNat, dite_eq_left (show i < n + 1 by omega)]
  exact (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple_mul_simple_self _

private lemma simpleOfNat_comm (i j : ℕ) (hj : j ≤ n) (hij : i + 2 ≤ j) :
    simpleOfNat n i * simpleOfNat n j = simpleOfNat n j * simpleOfNat n i := by
  have hi : i < n + 1 := by omega
  refine commute_of_sq (simpleOfNat_sq (by omega)) (simpleOfNat_sq hj) ?_
  simp only [simpleOfNat, dite_eq_left hi, dite_eq_left (show j < n + 1 by omega)]
  have := (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple_mul_simple_pow ⟨i, hi⟩ ⟨j, by omega⟩
  rwa [A_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega),
    ite_eq_right (by simp; omega)] at this

private lemma simpleOfNat_braid (i : ℕ) (hi : i + 1 ≤ n) :
    simpleOfNat n i * simpleOfNat n (i + 1) * simpleOfNat n i =
      simpleOfNat n (i + 1) * simpleOfNat n i * simpleOfNat n (i + 1) := by
  refine braid_of_cube (simpleOfNat_sq (by omega)) (simpleOfNat_sq hi) ?_
  simp only [simpleOfNat, dite_eq_left (show i < n + 1 by omega),
    dite_eq_left (show i + 1 < n + 1 by omega)]
  have := (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple_mul_simple_pow ⟨i, by omega⟩
    ⟨i + 1, by omega⟩
  rwa [A_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this),
    ite_eq_left (by simp)] at this

private lemma groupAInclusion_isLiftable : (CoxeterMatrix.A n).IsLiftable
    (fun i : Fin n => (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple i.castSucc) := by
  intro i j
  have := (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple_mul_simple_pow i.castSucc j.castSucc
  have hM : (CoxeterMatrix.A (n + 1)) i.castSucc j.castSucc = (CoxeterMatrix.A n) i j := by
    rw [A_apply, A_apply]; simp [Fin.castSucc_inj]
  rw [hM] at this
  exact this

private def groupAInclusion (n : ℕ) :
    (CoxeterMatrix.A n).Group →* (CoxeterMatrix.A (n + 1)).Group :=
  (CoxeterMatrix.A n).toCoxeterSystem.lift ⟨_, groupAInclusion_isLiftable⟩

private lemma simpleOfNat_mem_range {i : ℕ} (hi : i < n) :
    simpleOfNat n i ∈ (groupAInclusion n).range := by
  refine ⟨(CoxeterMatrix.A n).toCoxeterSystem.simple ⟨i, hi⟩, ?_⟩
  rw [groupAInclusion, CoxeterSystem.lift_apply_simple, simpleOfNat, dite_eq_left (by omega)]
  rfl

private theorem exists_coset_decomposition (w : (CoxeterMatrix.A (n + 1)).Group) :
    ∃ h ∈ (groupAInclusion n).range, ∃ k ≤ n + 1, w = h * descWord (simpleOfNat n) n k := by
  refine (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple_induction_right
    (p := fun w => ∃ h ∈ (groupAInclusion n).range, ∃ k ≤ n + 1,
      w = h * descWord (simpleOfNat n) n k) w
    ⟨1, Subgroup.one_mem _, 0, by omega, by simp [descWord]⟩ ?_
  rintro w i ⟨h, hh, k, hk, rfl⟩
  have hgen : (CoxeterMatrix.A (n + 1)).toCoxeterSystem.simple i = simpleOfNat n i := by
    rw [simpleOfNat, dite_eq_left i.2]
  obtain ⟨h', hh', k', hk', heq⟩ := coset_step (N := n) (fun i hi => simpleOfNat_sq hi)
    (fun i j hj hij => simpleOfNat_comm i j hj hij) (fun i hi => simpleOfNat_braid i hi)
    (groupAInclusion n).range
    (fun i hi => simpleOfNat_mem_range hi) hh hk (i := i) (by omega)
  exact ⟨h', hh', k', hk', by rw [hgen, heq]⟩

private lemma subsingleton_A_zero : Subsingleton (CoxeterMatrix.A 0).Group := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ w : (CoxeterMatrix.A 0).Group, w = 1 := fun w =>
    (CoxeterMatrix.A 0).toCoxeterSystem.simple_induction_right (p := fun w => w = 1) w rfl
      fun _ i _ => i.elim0
  rw [h a, h b]

/-- The Coxeter group of `CoxeterMatrix.A n` is finite, with at most `(n + 1)!` elements. -/
private theorem finite_card_le (n : ℕ) :
    Finite (CoxeterMatrix.A n).Group ∧ Nat.card (CoxeterMatrix.A n).Group ≤ (n + 1).factorial := by
  induction n with
  | zero =>
    have := subsingleton_A_zero
    have : Finite (CoxeterMatrix.A 0).Group := Finite.of_subsingleton
    exact ⟨this, by simp⟩
  | succ n ih =>
    obtain ⟨hfin, hcard⟩ := ih
    have hrange : Finite (groupAInclusion n).range :=
      Finite.of_surjective _ (groupAInclusion n).rangeRestrict_surjective
    have hrcard : Nat.card (groupAInclusion n).range ≤ Nat.card (CoxeterMatrix.A n).Group :=
      Nat.card_le_card_of_surjective _ (groupAInclusion n).rangeRestrict_surjective
    let f : (groupAInclusion n).range × Fin (n + 2) → (CoxeterMatrix.A (n + 1)).Group :=
      fun p => (p.1 : (CoxeterMatrix.A (n + 1)).Group) * descWord (simpleOfNat n) n p.2
    have hf : Function.Surjective f := by
      intro w
      obtain ⟨h, hh, k, hk, rfl⟩ := exists_coset_decomposition w
      exact ⟨(⟨h, hh⟩, ⟨k, by omega⟩), rfl⟩
    refine ⟨Finite.of_surjective f hf, ?_⟩
    calc Nat.card (CoxeterMatrix.A (n + 1)).Group ≤
          Nat.card ((groupAInclusion n).range × Fin (n + 2)) :=
          Nat.card_le_card_of_surjective f hf
      _ = Nat.card (groupAInclusion n).range * (n + 2) := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (n + 2)), Fintype.card_fin]
      _ ≤ (n + 1).factorial * (n + 2) := Nat.mul_le_mul_right _ (hrcard.trans hcard)
      _ = (n + 1 + 1).factorial := by rw [Nat.factorial_succ (n + 1)]; ring

end Coxeter

/-- The homomorphism from the Coxeter group of `CoxeterMatrix.A n` to `Equiv.Perm (Fin (n + 1))`
sending the `i`-th simple reflection to `Equiv.swap i.castSucc i.succ`. -/
noncomputable def groupAToPerm (n : ℕ) : (CoxeterMatrix.A n).Group →* Equiv.Perm (Fin (n + 1)) :=
  (CoxeterMatrix.A n).toCoxeterSystem.lift ⟨_, isLiftable_A_swap⟩

@[simp]
theorem groupAToPerm_simple (i : Fin n) :
    groupAToPerm n ((CoxeterMatrix.A n).simple i) = Equiv.swap i.castSucc i.succ :=
  (CoxeterMatrix.A n).toCoxeterSystem.lift_apply_simple isLiftable_A_swap i

/-- `groupAToPerm n` is surjective, since the adjacent transpositions generate
`Equiv.Perm (Fin (n + 1))`. -/
theorem groupAToPerm_surjective (n : ℕ) : Function.Surjective (groupAToPerm n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.closure_eq_top_of_mclosure_eq_top
    (Equiv.Perm.mclosure_swap_castSucc_succ n), Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨(CoxeterMatrix.A n).simple i, groupAToPerm_simple i⟩

/-- `groupAToPerm n` is bijective. -/
theorem groupAToPerm_bijective (n : ℕ) : Function.Bijective (groupAToPerm n) := by
  obtain ⟨hfin, hcard⟩ := finite_card_le n
  refine (groupAToPerm_surjective n).bijective_of_nat_card_le ?_
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin]
  exact hcard

/-- **The Coxeter group of type `Aₙ` is the symmetric group `S_{n+1}`.** The Coxeter group of
`CoxeterMatrix.A n` is isomorphic to `Equiv.Perm (Fin (n + 1))`, the `i`-th simple reflection going
to the adjacent transposition `Equiv.swap i.castSucc i.succ` (`groupAMulEquivPerm_simple`). -/
noncomputable def groupAMulEquivPerm (n : ℕ) :
    (CoxeterMatrix.A n).Group ≃* Equiv.Perm (Fin (n + 1)) :=
  MulEquiv.ofBijective (groupAToPerm n) (groupAToPerm_bijective n)

@[simp]
theorem groupAMulEquivPerm_simple (i : Fin n) :
    groupAMulEquivPerm n ((CoxeterMatrix.A n).simple i) = Equiv.swap i.castSucc i.succ :=
  groupAToPerm_simple i

@[simp]
theorem groupAMulEquivPerm_symm_swap (i : Fin n) :
    (groupAMulEquivPerm n).symm (Equiv.swap i.castSucc i.succ) = (CoxeterMatrix.A n).simple i := by
  rw [MulEquiv.symm_apply_eq, groupAMulEquivPerm_simple]

/-- The symmetric group `Equiv.Perm (Fin (n + 1))` as a Coxeter system of type `CoxeterMatrix.A n`,
transported along `groupAMulEquivPerm n`. Its simple reflections are the adjacent transpositions
(`coxeterSystemPerm_simple`), so Mathlib's length and inversion API for Coxeter systems applies to
permutations. -/
noncomputable def coxeterSystemPerm (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))) :=
  (CoxeterMatrix.A n).toCoxeterSystem.map (groupAMulEquivPerm n)

@[simp]
theorem coxeterSystemPerm_simple (i : Fin n) :
    (coxeterSystemPerm n).simple i = Equiv.swap i.castSucc i.succ := by
  rw [coxeterSystemPerm, CoxeterSystem.map_simple, CoxeterMatrix.toCoxeterSystem_simple,
    groupAMulEquivPerm_simple]

/-- The Coxeter group of `CoxeterMatrix.A n` has `(n + 1)!` elements. -/
theorem nat_card_groupA (n : ℕ) : Nat.card (CoxeterMatrix.A n).Group = (n + 1).factorial := by
  rw [Nat.card_congr (groupAMulEquivPerm n).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin]

end CoxeterMatrix
