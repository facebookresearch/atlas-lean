/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.RamanujanFiveDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection
public import MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs

import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.Localization.FractionRing
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3SqDivF1SqTwoDissection

/-!
# Congruences modulo 32 for overpartitions with even parts distinct

`MetaMathlibExt.pedNineEighteen_congruences_mod_thirtyTwo` gives the eight congruences
of Harishkumar, Menezes and Mahadeva Naika, Theorem 5. The series `pedNineEighteenSeries` and
the function `pedNineEighteen` are defined in
`MathlibExt.NumberTheory.PedOverpartitionsDissectionsDefs`.
-/

open PowerSeries

namespace MetaMathlibExt

open MetaMathlibExt.QPochhammer

@[expose] public section


local notation "𝔣" => qEulerProduct

section Helpers

private noncomputable abbrev red := map (Int.castRingHom (ZMod 2))

private abbrev tri (t : ℕ) := (t + 1).choose 2

private lemma pentShift (k : ℤ) : pentagonal (1 - 5 * k) = 25 * pentagonal k + 1 := by
  have h := two_mul_natCast_pentagonal (1 - 5 * k)
  have g := two_mul_natCast_pentagonal k
  exact_mod_cast (show (pentagonal (1 - 5 * k) : ℤ) = 25 * pentagonal k + 1 by
    linarith only [h, g])

private lemma triShift (t : ℕ) : tri (5 * t + 2) = 25 * tri t + 3 := by
  unfold tri
  nlinarith [two_mul_choose_two_succ (5 * t + 2), two_mul_choose_two_succ t]

private lemma pentSupport (a : ℕ) (ha : a ≠ 0) (i : ℕ) :
    coeff i (red (𝔣 a)) ≠ 0 ↔ ∃ k : ℤ, i = a * pentagonal k := by
  rw [qEulerProduct_eq_expand a ha, coeff_map, coeff_expand]
  by_cases h : a ∣ i
  · obtain ⟨m, rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
    simp only [mul_right_inj' ha, Int.coe_castRingHom]
    constructor
    · intro hn
      by_contra! he
      have hm : m ∉ Set.range pentagonal := fun ⟨k, hk⟩ => he k hk.symm
      simp [coeff_pentagonalSeries_eq_zero ℤ hm] at hn
    · rintro ⟨k, rfl⟩
      simp [show (-1 : ZMod 2) = 1 by decide]
  · rw [ite_eq_right h, map_zero]
    exact iff_of_false (by simp) (fun ⟨k, hk⟩ => h ⟨_, hk⟩)

private lemma triSupport (b : ℕ) (hb : b ≠ 0) (i : ℕ) :
    coeff i (red (𝔣 b ^ 3)) ≠ 0 ↔ ∃ t : ℕ, i = b * tri t := by
  rw [qEulerProduct_eq_expand b hb, ← map_pow, pentagonalSeries_pow_three,
    coeff_map, coeff_expand]
  by_cases h : b ∣ i
  · obtain ⟨m, rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb)]
    simp only [mul_right_inj' hb, Int.coe_castRingHom]
    constructor
    · intro hn
      by_contra! he
      simp [coeff_jacobiCubeSeries_eq_zero (b := m) (fun t => Ne.symm (he t))] at hn
    · rintro ⟨t, rfl⟩
      simp [tri, coeff_jacobiCubeSeries_triangle, show (-1 : ZMod 2) = 1 by decide,
        show (2 : ZMod 2) = 0 by decide]
  · rw [ite_eq_right h, map_zero]
    exact iff_of_false (by simp) (fun ⟨t, ht⟩ => h ⟨_, ht⟩)

private lemma residues (a b : ℕ) (hab : (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 6) ∨
    (a = 2 ∧ b = 3)) (k : ℤ) (t : ℕ)
    (h : (a * pentagonal k + b * tri t) % 5 = (a + 3 * b) % 5) :
    (∃ u : ℤ, k = 1 - 5 * u) ∧ ∃ v : ℕ, t = 5 * v + 2 := by
  have hp := two_mul_natCast_pentagonal k
  have ht := two_mul_choose_two_succ t
  unfold tri at h
  have H : (a : ZMod 5) * ((k : ZMod 5) * (3 * k - 1)) + b * ((t : ZMod 5) * (t + 1)) =
      2 * ((a : ZMod 5) + 3 * b) := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr h
    have hp' := congrArg (Int.cast : ℤ → ZMod 5) hp
    have ht' := congrArg (Nat.cast : ℕ → ZMod 5) ht
    push_cast at hh hp' ht'
    rw [← hp', ← ht']
    linear_combination 2 * hh
  have hr : (k : ZMod 5) = 1 ∧ (t : ZMod 5) = 2 := by
    generalize (k : ZMod 5) = x, (t : ZMod 5) = y at H ⊢
    revert H
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x y <;> decide
  have hk : k ≡ 1 [ZMOD 5] := (ZMod.intCast_eq_intCast_iff k 1 5).mp (by simpa using hr.1)
  have hj : t ≡ 2 [MOD 5] := (ZMod.natCast_eq_natCast_iff t 2 5).mp (by simpa using hr.2)
  unfold Int.ModEq at hk
  unfold Nat.ModEq at hj
  exact ⟨⟨(1 - k) / 5, by omega⟩, ⟨t / 5, by omega⟩⟩


private noncomputable abbrev shift (r : ℕ) (F : (ZMod 2)⟦X⟧) :=
  expand 25 (by decide) F * X ^ r

private lemma shiftSupport (r i : ℕ) (F : (ZMod 2)⟦X⟧) :
    coeff i (shift r F) ≠ 0 ↔ ∃ j, i = 25 * j + r ∧ coeff j F ≠ 0 := by
  constructor
  · intro h
    rw [shift, coeff_mul_X_pow'] at h
    split at h
    · rw [coeff_expand] at h
      split at h
      · exact ⟨(i - r) / 25, by omega, h⟩
      · contradiction
    · contradiction
  · rintro ⟨j, rfl, h⟩
    rwa [shift, coeff_mul_X_pow, coeff_expand_mul]

private def good (a b : ℕ) := (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 6) ∨ (a = 2 ∧ b = 3)

private lemma fiveExtract (a b : ℕ) (hab : good a b) (n : ℕ)
    (hn : n % 5 = (a + 3 * b) % 5) :
    coeff n (red (𝔣 a * 𝔣 b ^ 3)) =
      coeff n (shift (a + 3 * b) (red (𝔣 a * 𝔣 b ^ 3))) := by
  have ha : a ≠ 0 := by unfold good at hab; omega
  have hb : b ≠ 0 := by unfold good at hab; omega
  have hs (F G : (ZMod 2)⟦X⟧) :
      shift (a + 3 * b) (F * G) = shift a F * shift (3 * b) G := by
    simp only [shift, map_mul, pow_add]
    ring
  rw [map_mul, hs, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  have he : i + j = n := Finset.mem_antidiagonal.mp hij
  apply (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide)
  simp only [ne_eq, mul_eq_zero, not_or]
  simp only [← ne_eq, shiftSupport, pentSupport a ha, triSupport b hb]
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨t, rfl⟩⟩
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := residues a b hab k t (he ▸ hn)
    rw [pentShift, triShift]
    exact ⟨⟨_, by ring, u, rfl⟩, ⟨_, by ring, v, rfl⟩⟩
  · rintro ⟨⟨_, rfl, u, rfl⟩, ⟨_, rfl, v, rfl⟩⟩
    exact ⟨⟨1 - 5 * u, by rw [pentShift]; ring⟩, ⟨5 * v + 2, by rw [triShift]; ring⟩⟩


private lemma frob (k : ℕ) (hk : 0 < k) : red (𝔣 k) ^ 2 = red (𝔣 (k * 2)) := by
  rw [← map_pow]
  ext n
  simp only [red, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
  simpa using qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    (by decide) hk (by decide) (by decide) (by decide) n

private lemma liftParity (F G : ℤ⟦X⟧) (m n : ℕ)
    (h : coeff m (red F) = coeff n (red G)) :
    coeff m (16 * F) ≡ coeff n (16 * G) [ZMOD 32] := by
  simp only [red, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff] at h
  rw [coeff_ofNat_mul, coeff_ofNat_mul]
  unfold Int.ModEq at *
  norm_num at h
  omega

private lemma iterateFive (P : ℕ → ℤ) (a b c : ℕ) (hab : good a b) (hc : c = a + 3 * b)
    (F : ℤ⟦X⟧) (hf : red F = red (𝔣 a * 𝔣 b ^ 3))
    (base : ∀ m, P (24 * m + c) ≡ coeff m (16 * F) [ZMOD 32]) (β n : ℕ) :
    P (5 ^ (2 * β) * (24 * n + c)) ≡ coeff n (16 * F) [ZMOD 32] := by
  induction β generalizing n with
  | zero => simpa using base n
  | succ β ih =>
    rw [show 5 ^ (2 * (β + 1)) * (24 * n + c) =
      5 ^ (2 * β) * (24 * (25 * n + c) + c) by ring]
    refine (ih _).trans (liftParity _ _ _ _ ?_)
    subst c
    rw [hf, fiveExtract a b hab _ (by omega), shift, coeff_mul_X_pow, coeff_expand_mul]

private lemma vanishFive (P : ℕ → ℤ) (a b c : ℕ) (hab : good a b) (hc : c = a + 3 * b)
    (F : ℤ⟦X⟧) (hf : red F = red (𝔣 a * 𝔣 b ^ 3))
    (base : ∀ m, P (24 * m + c) ≡ coeff m (16 * F) [ZMOD 32]) (β m : ℕ)
    (hm : m % 5 = c % 5) (hne : m % 25 ≠ c % 25) :
    P (5 ^ (2 * β) * (24 * m + c)) ≡ 0 [ZMOD 32] := by
  refine (iterateFive P a b c hab hc F hf base β m).trans ?_
  have hz : coeff m (red F) = coeff m (red 0) := by
    subst c
    rw [hf, fiveExtract a b hab m hm, map_zero, map_zero]
    by_contra h
    obtain ⟨j, hj, _⟩ := (shiftSupport _ _ _).mp h
    omega
  simpa using liftParity F 0 m m hz

private lemma sevenParity : red (𝔣 1 ^ 7) = red (𝔣 4 * 𝔣 1 ^ 3) := by
  rw [map_mul, map_pow, map_pow, show 7 = 2 * 2 + 3 by decide, pow_add, pow_mul,
    frob 1 (by decide), frob 2 (by decide)]


private abbrev S := ℤ⟦X⟧
private abbrev R := (ZMod 32)⟦X⟧
private noncomputable abbrev M := map (Int.castRingHom (ZMod 32))
private noncomputable def J (k : ℕ) := invOfUnit (𝔣 k) 1

private lemma cancelF (k : ℕ) [NeZero k] : 𝔣 k * J k = 1 :=
  mul_invOfUnit _ _ (constantCoeff_qEulerProduct (Nat.pos_of_ne_zero (NeZero.ne k)))

private noncomputable abbrev ρ := algebraMap S (FractionRing S)

private lemma mapJ (k : ℕ) [NeZero k] : ρ (J k) = (ρ (𝔣 k))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, mul_comm, cancelF, map_one]

private lemma nonzeroF (k : ℕ) [NeZero k] : ρ (𝔣 k) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, cancelF k, map_one] :
    ρ (𝔣 k) * ρ (J k) = 1)

private lemma inject : Function.Injective ρ := IsFractionRing.injective S _

private noncomputable def phi (k : ℕ) := 𝔣 k ^ 2 * J (2 * k)
private noncomputable def psi (k : ℕ) := 𝔣 (2 * k) ^ 2 * J k
private noncomputable def ip (k : ℕ) := 𝔣 (2 * k) * J k ^ 2

private noncomputable abbrev E := expand (R := ℤ) 3 (by decide)
private noncomputable abbrev D := expand (R := ℤ) 2 (by decide)

private lemma expandJ (d k : ℕ) [NeZero k] [NeZero d] :
    expand d (NeZero.ne d) (J k) = J (d * k) := by
  have h := congrArg (expand d (NeZero.ne d) (R := ℤ)) (cancelF k)
  rw [map_mul, expand_qEulerProduct _ _ _ (NeZero.ne k), map_one] at h
  exact left_inv_eq_right_inv (by rw [mul_comm]; exact h) (cancelF _)

private lemma expF (d k : ℕ) [NeZero k] [NeZero d] :
    expand d (NeZero.ne d) (𝔣 k) = 𝔣 (d * k) :=
  expand_qEulerProduct _ _ _ (NeZero.ne k)

local macro "expandEuler" : tactic => `(tactic|
  norm_num only [E, D, phi, psi, ip, map_mul, map_pow, map_add, map_sub, map_ofNat,
    expand_X, expF, expandJ])

local macro "eulerRing" : tactic => `(tactic| (
  apply inject
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one, mapJ]
  field_simp [nonzeroF 1, nonzeroF 2, nonzeroF 3, nonzeroF 4, nonzeroF 6, nonzeroF 8,
    nonzeroF 9, nonzeroF 12, nonzeroF 18, nonzeroF 24, nonzeroF 36]
  <;> ring))

private noncomputable def B := 𝔣 1 * 𝔣 6 ^ 2 * J 2 * J 3
private noncomputable def A := 𝔣 2 * 𝔣 3 ^ 2 * J 1 * J 6
private noncomputable def U := 𝔣 4 ^ 4 * 𝔣 6 ^ 6 * J 2 ^ 8 * J 12 ^ 3
private noncomputable def V := 𝔣 2 * 𝔣 12 ^ 3 * J 4 * J 6 ^ 3

private lemma phi3 : phi 1 = E (phi 3) - 2 * X * E B := by
  unfold B
  expandEuler
  calc
    _ = (𝔣 1 ^ 2 * 𝔣 6 * 𝔣 9 * 𝔣 18) * (J 2 * J 6 * J 9 * J 18) := by eulerRing
    _ = _ := by rw [qEulerProduct_sq_div_three_dissection]; eulerRing

private lemma psi3 : psi 1 = E A + X * E (psi 3) := by
  unfold A
  expandEuler
  calc
    _ = (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18) * (J 1 * J 3 * J 9 * J 18) := by eulerRing
    _ = _ := by rw [f2_sq_div_f1_dissection]; eulerRing

private lemma inverse3 : ip 2 = E U * (1 + 2 * X ^ 2 * E V + 4 * X ^ 4 * E V ^ 2) := by
  have h := congrArg D f2_div_f1_sq_dissection
  norm_num only [D, map_mul, map_pow, map_add, map_ofNat, expand_X, expF] at h
  unfold U V
  expandEuler
  calc
    _ = (𝔣 4 * 𝔣 6 ^ 8 * 𝔣 36 ^ 3) * (J 2 ^ 2 * J 6 ^ 8 * J 36 ^ 3) := by eulerRing
    _ = _ := by rw [h]; eulerRing

private noncomputable def part (d r : ℕ) (F : S) : S := mk fun n => coeff (d * n + r) F

private lemma split3 (F G H : S) :
    part 3 0 (E F + X * E G + X ^ 2 * E H) = F ∧
    part 3 1 (E F + X * E G + X ^ 2 * E H) = G ∧
    part 3 2 (E F + X * E G + X ^ 2 * E H) = H := by
  have step (r s : ℕ) (hr : r < 3) (hs : s < 3) (f : S) :
      part 3 r (X ^ s * E f) = if r = s then f else 0 := by
    ext n
    rw [part, coeff_mk, coeff_X_pow_mul']
    split_ifs with h h' h'
    · subst s
      rw [Nat.add_sub_cancel, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]
    · omega
    · rw [map_zero]
  have add (r : ℕ) (f g : S) : part 3 r (f + g) = part 3 r f + part 3 r g := by
    ext n
    simp [part]
  have e (f : S) : E f = X ^ 0 * E f := by simp
  have x (f : S) : X * E f = X ^ 1 * E f := by simp
  rw [e F, x G]
  simp (disch := decide) only [add, step]
  norm_num

private noncomputable def L := 𝔣 2 ^ 10 * J 1 ^ 2 * J 4 ^ 4
private noncomputable def K := 𝔣 1 * 𝔣 2 * 𝔣 4 ^ 2
private noncomputable def W := 𝔣 3 ^ 9 * J 1 ^ 6 * J 2 ^ 2 * J 6 ^ 3
private noncomputable def T := 𝔣 1 * 𝔣 6 ^ 3 * J 2 * J 3 ^ 3

private lemma prod3 : J 1 * J 2 =
    E W * (1 + X * E T + 3 * X ^ 2 * E T ^ 2 - 2 * X ^ 3 * E T ^ 3 +
      4 * X ^ 4 * E T ^ 4) := by
  unfold W T
  expandEuler
  calc
    _ = (𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) *
        (J 1 * J 2 * J 3 ^ 6 * J 6 ^ 6 * J 9 ^ 3 * J 18 ^ 3) := by eulerRing
    _ = _ := by rw [one_div_f1_f2_dissection]; eulerRing

private lemma pedProduct : pedNineEighteenSeries = psi 1 * ip 2 * E (psi 3 * J 12) := by
  have hc : constantCoeff (𝔣 1 * 𝔣 9 * 𝔣 36) = ((1 : ℤˣ) : ℤ) := by
    simp [constantCoeff_qEulerProduct (le_refl 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 9),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 36)]
  have hi : invOfUnit (𝔣 1 * 𝔣 9 * 𝔣 36) 1 = J 1 * J 9 * J 36 :=
    left_inv_eq_right_inv (invOfUnit_mul _ _ hc) (by eulerRing)
  rw [pedNineEighteenSeries, hi]
  expandEuler
  eulerRing

private lemma firstPart : part 3 1 pedNineEighteenSeries =
    E L * ip 2 ^ 4 + 4 * X * E K * (J 1 * J 2) * ip 2 ^ 2 := by
  have h (a b u v w : S) :
      part 3 1 ((E a + X * E b) * (E u * (1 + 2 * X ^ 2 * E v + 4 * X ^ 4 * E v ^ 2)) *
        E w) = b * u * w + 4 * X * a * u * v ^ 2 * w := by
    rw [← (split3 ((a + 2 * X * b * v) * u * w) (b * u * w + 4 * X * a * u * v ^ 2 * w)
      ((2 * a * v + 4 * X * b * v ^ 2) * u * w)).2.1]
    congr 1
    simp only [E, map_mul, map_add, map_ofNat, map_pow, expand_X]
    ring
  conv_lhs => rw [pedProduct, psi3, inverse3, h]
  unfold A U V L K
  expandEuler
  eulerRing

private instance : CharP R 32 := charP_of_injective_ringHom C_injective 32

local macro "modRing" : tactic => `(tactic| (
  have : CharP R 32 := inferInstance
  simp only [map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one, map_zero]
  ring_nf
  reduce_mod_char!
  <;> ring))

private lemma partCong {f g : S} (h : M f = M g) (d r : ℕ) :
    M (part d r f) = M (part d r g) := by
  ext n
  simpa only [coeff_map, part, coeff_mk] using congrArg (coeff (d * n + r)) h

private noncomputable def extracted (l k u v w t : S) :=
  8 * l * u ^ 4 * v + 4 * k * w * u ^ 2 * t +
    16 * (X ^ 2 * l * u ^ 4 * v ^ 4 + X * k * w * u ^ 2 * (v ^ 2 + t ^ 2 * v + t ^ 4))

set_option maxHeartbeats 800000 in
-- The second extraction expands the product of two dissections with 34 terms.
private lemma secondPart :
    M (part 3 2 (part 3 1 pedNineEighteenSeries)) = M (extracted L K U V W T) := by
  rw [firstPart, prod3, inverse3]
  generalize L = l, K = k, U = u, V = v, W = w, T = t
  let f := l * u ^ 4 + 16 * X * k * w * u ^ 2 * v + 12 * X * k * w * u ^ 2 * t ^ 2 +
    16 * X ^ 2 * k * w * u ^ 2 * t * v ^ 2
  let g := 8 * X * l * u ^ 4 * v ^ 2 + 4 * k * w * u ^ 2 +
    16 * X * k * w * u ^ 2 * t * v - 8 * X * k * w * u ^ 2 * t ^ 3 +
    16 * X ^ 2 * k * w * u ^ 2 * t ^ 2 * v ^ 2
  rw [← (split3 f g (extracted l k u v w t)).2.2]
  apply partCong
  unfold f g extracted E
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X, map_one]
  have : CharP R 32 := inferInstance
  ring_nf
  reduce_mod_char!

private lemma scale16 {f g : S} (h : red f = red g) : M (16 * f) = M (16 * g) := by
  ext n
  simp only [M, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
  exact liftParity _ _ n n (congrArg (coeff n) h)

private lemma jFrob (k : ℕ) [NeZero k] : red (J (k * 2)) = red (J k) ^ 2 := by
  refine left_inv_eq_right_inv (a := red (𝔣 (k * 2))) ?_ ?_
  · rw [mul_comm, ← map_mul, cancelF, map_one]
  · rw [← frob k (Nat.pos_of_ne_zero (NeZero.ne k)), ← mul_pow, ← map_mul, cancelF,
      map_one, one_pow]

private lemma redPhi (k : ℕ) [NeZero k] : red (phi k) = 1 := by
  rw [phi, map_mul, map_pow, frob k (Nat.pos_of_ne_zero (NeZero.ne k)), mul_comm k 2,
    ← map_mul, cancelF, map_one]

private lemma redIp (k : ℕ) [NeZero k] : red (ip k) = 1 := by
  rw [ip, mul_comm 2 k, map_mul, map_pow, ← jFrob, ← map_mul, cancelF, map_one]

private lemma evenDiff {f : S} (hf : red f = 1) : ∃ g : S, f = 1 + 2 * g := by
  have h (n : ℕ) : 2 ∣ coeff n (f - 1) := by
    have he : red (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
    have hc := congrArg (coeff n) he
    rw [coeff_map, Int.coe_castRingHom, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    exact hc
  choose g hg using h
  refine ⟨mk g, ?_⟩
  ext n
  rw [map_add, coeff_ofNat_mul, coeff_mk]
  have := hg n
  rw [map_sub] at this
  linarith

private noncomputable def p (f : S) := M (8 * f) - 8

private lemma pMul {f g : S} (hf : red f = 1) (hg : red g = 1) :
    p (f * g) = p f + p g := by
  obtain ⟨a, rfl⟩ := evenDiff hf
  obtain ⟨b, rfl⟩ := evenDiff hg
  unfold p
  modRing

private lemma pSq {f : S} (hf : red f = 1) : p (f ^ 2) = 0 := by
  obtain ⟨a, rfl⟩ := evenDiff hf
  unfold p
  modRing

private lemma pOdd {f : S} (hf : red f = 1) (n : ℕ) : p (f ^ (2 * n + 1)) = p f := by
  rw [pow_succ, pow_mul', pMul (by rw [map_pow, map_pow, hf, one_pow, one_pow]) hf,
    pSq (by rw [map_pow, hf, one_pow]), zero_add]

private lemma pInv (k : ℕ) [NeZero k] : p (ip k) = p (phi k) := by
  have h : ip k * phi k = 1 := by
    unfold ip phi
    rw [show 𝔣 (2 * k) * J k ^ 2 * (𝔣 k ^ 2 * J (2 * k)) =
        (𝔣 k * J k) ^ 2 * (𝔣 (2 * k) * J (2 * k)) by ring, cancelF, cancelF, one_pow, one_mul]
  have h₁ := pMul (redIp k) (redPhi k)
  have h₂ := pMul (redPhi k) (redPhi k)
  rw [h, show p 1 = 0 by simp only [p, mul_one, map_ofNat, sub_self]] at h₁
  rw [← sq, pSq (redPhi k)] at h₂
  exact add_right_cancel (h₁.symm.trans h₂)

private lemma pDouble {f : S} (hf : red f = 1) : p f + p f = 0 := by
  rw [← pMul hf hf, ← sq, pSq hf]

private lemma qSq {f : S} (hf : red f = 1) :
    M (4 * f ^ 2) = 4 + p f + p (D f) := by
  obtain ⟨a, rfl⟩ := evenDiff hf
  have e : red (a ^ 2) = red (D a) := by
    rw [map_pow, ← map_frobenius_expand 2 (by decide), ZMod.frobenius_zmod,
      PowerSeries.map_id, D, red, map_expand, id_eq]
  unfold p
  rw [show 4 * (1 + 2 * a) ^ 2 = 4 + 16 * a + 16 * a ^ 2 by ring,
    map_add, scale16 e]
  simp only [map_mul, map_add, map_one, map_ofNat]
  ring

private lemma qMul {f g : S} (hf : red f = 1) (hg : red g = 1) :
    M (4 * f ^ 2 * g) = M (4 * f ^ 2) + M (4 * g) - 4 := by
  obtain ⟨a, rfl⟩ := evenDiff hf
  obtain ⟨b, rfl⟩ := evenDiff hg
  modRing

private noncomputable def Y := X * 𝔣 4 * 𝔣 6 * 𝔣 8 * 𝔣 24 * J 2 ^ 3 * J 12

private lemma pPhi : p (phi 3) = p (phi 1) + p (phi 4) + p (phi 12) + M (16 * Y) := by
  have h : phi 3 * ip 1 = phi 4 * phi 12 * ip 2 ^ 2 + 2 * Y := by
    unfold Y
    expandEuler
    calc
      _ = (𝔣 3 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 12 * 𝔣 24) *
          (J 1 ^ 2 * J 6 * J 2 ^ 4 * J 8 * J 12 * J 24) := by eulerRing
      _ = _ := by rw [f3_sq_div_f1_sq_two_dissection]; eulerRing
  have e (f : S) : p (f + 2 * Y) = p f + M (16 * Y) := by
    unfold p
    simp only [map_mul, map_add, map_ofNat]
    ring
  have g := congrArg p h
  rw [pMul (redPhi 3) (redIp 1), pInv, e,
    pMul (by rw [map_mul, redPhi, redPhi, one_mul]) (by rw [map_pow, redIp, one_pow]),
    pMul (redPhi 4) (redPhi 12), pSq (redIp 2)] at g
  linear_combination g - pDouble (redPhi 1)

private noncomputable def H := ip 1 * ip 2 ^ 5 * phi 6 ^ 3
private noncomputable def G := ip 1 * ip 2 ^ 11 * phi 6 ^ 9

private lemma pTriple (a b c i j : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    p (ip a * ip b ^ (2 * i + 1) * phi c ^ (2 * j + 1)) =
      p (phi a) + p (phi b) + p (phi c) := by
  rw [pMul (by rw [map_mul, redIp, map_pow, redIp, one_pow, one_mul])
      (by rw [map_pow, redPhi, one_pow]),
    pMul (redIp a) (by rw [map_pow, redIp, one_pow]), pOdd (redIp b), pOdd (redPhi c),
    pInv, pInv]

private lemma mainTerms :
    M (8 * G + 4 * H ^ 2 * phi 3 ^ 3 + 16 * Y) = M (12 * phi 1 ^ 2 * phi 3 ^ 3) := by
  have hh : red H = 1 := by
    simp only [H, map_mul, map_pow, redIp, redPhi, one_pow, one_mul]
  have hg : p G = p (phi 1) + p (phi 2) + p (phi 6) := pTriple 1 2 6 5 4
  have h₁ : p H = p (phi 1) + p (phi 2) + p (phi 6) := pTriple 1 2 6 2 1
  have h₂ : p (D H) = p (phi 2) + p (phi 4) + p (phi 12) := by
    have hd : D H = ip 2 * ip 4 ^ 5 * phi 12 ^ 3 := by unfold H; expandEuler
    rw [hd]
    exact pTriple 2 4 12 2 1
  have h₃ : red (phi 3 ^ 3) = 1 := by rw [map_pow, redPhi, one_pow]
  have h₄ : p (phi 1 ^ 2 * phi 3 ^ 3) = p (phi 3) := by
    rw [pMul (by rw [map_pow, redPhi, one_pow]) h₃, pSq (redPhi 1), zero_add]
    exact pOdd (redPhi 3) 1
  have h₅ (f : S) : M (8 * f) = p f + 8 := by unfold p; ring
  rw [show 12 * phi 1 ^ 2 * phi 3 ^ 3 =
      8 * (phi 1 ^ 2 * phi 3 ^ 3) + 4 * phi 1 ^ 2 * phi 3 ^ 3 by ring,
    map_add, map_add, map_add, h₅, h₅, h₄, qMul hh h₃, qMul (redPhi 1) h₃, qSq hh,
    qSq (redPhi 1), h₁, h₂, hg, pPhi, show D (phi 1) = phi 2 by expandEuler]
  linear_combination pDouble (redPhi 2) + pDouble (redPhi 6)

private abbrev Par := (ZMod 2)⟦X⟧

private lemma redF (k : ℕ) [NeZero k] : red (𝔣 (k * 2)) = red (𝔣 k) ^ 2 :=
  (frob k (Nat.pos_of_ne_zero (NeZero.ne k))).symm

local macro "parityRing" : tactic => `(tactic| (
  have f₂ : red (𝔣 2) = red (𝔣 1) ^ 2 := redF 1
  have f₄ : red (𝔣 4) = red (𝔣 2) ^ 2 := redF 2
  have f₆ : red (𝔣 6) = red (𝔣 3) ^ 2 := redF 3
  have f₈ : red (𝔣 8) = red (𝔣 4) ^ 2 := redF 4
  have f₁₂ : red (𝔣 12) = red (𝔣 6) ^ 2 := redF 6
  have f₂₄ : red (𝔣 24) = red (𝔣 12) ^ 2 := redF 12
  have j₂ : red (J 2) = red (J 1) ^ 2 := jFrob 1
  have j₄ : red (J 4) = red (J 2) ^ 2 := jFrob 2
  have j₆ : red (J 6) = red (J 3) ^ 2 := jFrob 3
  have j₈ : red (J 8) = red (J 4) ^ 2 := jFrob 4
  have j₁₂ : red (J 12) = red (J 6) ^ 2 := jFrob 6
  have j₂₄ : red (J 24) = red (J 12) ^ 2 := jFrob 12
  simp only [map_mul, map_pow, map_add, map_sub, f₂, f₄, f₆, f₈, f₁₂, f₂₄,
    j₂, j₄, j₆, j₈, j₁₂, j₂₄]
  simp only [← map_mul, ← map_pow, ← map_add, ← map_sub]
  apply congrArg red
  eulerRing))

private lemma plusSelf (f : Par) : f + f = 0 := by
  ext n
  rw [map_add, map_zero]
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) _

private lemma correction :
    red (X ^ 2 * L * U ^ 4 * V ^ 4 + X * K * W * U ^ 2 * (V ^ 2 + T ^ 2 * V + T ^ 4)) =
      red (Y * 𝔣 6 ^ 3) := by
  have h : red V = red T ^ 2 := by unfold V T; parityRing
  rw [map_add, map_mul (red) _ (V ^ 2 + _ + _), map_add, map_add, map_pow red V,
    map_mul red (T ^ 2), map_pow red T, h, ← sq, plusSelf, zero_add, ← map_mul, ← map_add]
  have sub (a b : Par) : a - b = a + b := by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left
    (plusSelf b)]
  have e := congrArg (fun f => red (f * (X * 𝔣 3 ^ 8 * J 1 ^ 11))) f3_cube_div_f1_sub
  change red ((_ - _) * _) = red (_ * _) at e
  rw [sub_mul, map_sub, sub, ← map_add] at e
  refine Eq.trans ?_ (e.trans ?_)
  · unfold L U V K W T
    parityRing
  · unfold Y
    parityRing

private noncomputable def core := 12 * phi 1 ^ 2 * 𝔣 3 ^ 6

private lemma coreSeries :
    M (part 3 2 (part 3 1 pedNineEighteenSeries)) = M core := by
  have e₁ : L * U ^ 4 * V = G * 𝔣 6 ^ 3 := by
    unfold L U V G
    expandEuler
    eulerRing
  have e₂ : K * W * U ^ 2 * T = H ^ 2 * phi 3 ^ 3 * 𝔣 6 ^ 3 := by
    unfold K W U T H
    expandEuler
    eulerRing
  have e₃ : core = 12 * phi 1 ^ 2 * phi 3 ^ 3 * 𝔣 6 ^ 3 := by
    unfold core
    expandEuler
    eulerRing
  rw [secondPart, extracted, map_add, scale16 correction, ← map_add,
    show 8 * L * U ^ 4 * V = 8 * (L * U ^ 4 * V) by ring,
    show 4 * K * W * U ^ 2 * T = 4 * (K * W * U ^ 2 * T) by ring, e₁, e₂, e₃,
    ← mul_assoc, ← mul_assoc 4, ← mul_assoc 16, ← add_mul, ← add_mul, map_mul, ← mul_assoc 4,
    mainTerms, ← map_mul]

private lemma coeffStep (m r t : ℕ) (hr : r < 3) (ht : t < 3) (f : S) :
    coeff (3 * m + r) (X ^ t * E f) = if r = t then coeff m f else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h h'
  · subst h'
    rw [Nat.add_sub_cancel, coeff_expand_mul]
  · exact coeff_expand_of_not_dvd _ _ _ (by omega)
  · omega
  · rfl

private lemma recon (F : S) :
    F = E (part 3 0 F) + X * E (part 3 1 F) + X ^ 2 * E (part 3 2 F) := by
  ext n
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  have e (f : S) : E f = X ^ 0 * E f := by simp
  have x (f : S) : X * E f = X ^ 1 * E f := by simp
  rw [e (part 3 0 F), x, map_add, map_add, coeffStep m r 0 hr (by norm_num),
    coeffStep m r 1 hr (by norm_num), coeffStep m r 2 hr (by norm_num)]
  interval_cases r <;> simp [part]

private lemma cubeOne : 𝔣 1 ^ 3 = jacobiCubeSeries := by
  rw [qEulerProduct_eq_expand 1 one_ne_zero, ← map_pow, pentagonalSeries_pow_three]
  ext n
  simp

private lemma cubeThree : 𝔣 3 ^ 3 = expand 3 (by decide) jacobiCubeSeries := by
  rw [qEulerProduct_eq_expand 3 (by decide), ← map_pow, pentagonalSeries_pow_three]

private lemma triThree (s : ℕ) : (3 * s + 1 + 1).choose 2 = 3 * (3 * (s + 1).choose 2) + 1 := by
  nlinarith [two_mul_choose_two_succ (3 * s + 1), two_mul_choose_two_succ s]

private lemma cubePart2 : part 3 2 (𝔣 1 ^ 3) = 0 := by
  ext n
  rw [part, coeff_mk, cubeOne, coeff_jacobiCubeSeries_eq_zero, map_zero]
  intro t ht
  have h := two_mul_choose_two_succ t
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ t = 3 * s + r :=
    ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 3).symm⟩
  rw [ht] at h
  interval_cases r <;> ring_nf at h <;> omega

private lemma cubePart1 : part 3 1 (𝔣 1 ^ 3) = -3 * 𝔣 3 ^ 3 := by
  ext n
  rw [part, coeff_mk, cubeOne, cubeThree, neg_mul, map_neg, coeff_ofNat_mul, coeff_expand]
  by_cases h : ∃ s, n = 3 * (s + 1).choose 2
  · obtain ⟨s, rfl⟩ := h
    rw [← triThree, coeff_jacobiCubeSeries_triangle, ite_eq_left (dvd_mul_right 3 _),
      Nat.mul_div_cancel_left _ (by norm_num), coeff_jacobiCubeSeries_triangle, pow_succ,
      pow_mul]
    push_cast
    ring
  · rw [coeff_jacobiCubeSeries_eq_zero]
    · split_ifs with hd
      · obtain ⟨k, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left _ (by norm_num), coeff_jacobiCubeSeries_eq_zero
          (fun t ht => h ⟨t, by rw [ht]⟩)]
        simp
      · simp
    · intro t ht
      have h1 := two_mul_choose_two_succ t
      obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ t = 3 * s + r :=
        ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 3).symm⟩
      have h2 : 2 * (s + 1).choose 2 = s ^ 2 + s := by
        rw [two_mul_choose_two_succ]
        ring
      rw [ht] at h1
      interval_cases r <;> ring_nf at h1
      · omega
      · exact h ⟨s, by omega⟩
      · omega

private lemma cubeSplit :
    𝔣 1 ^ 3 = E (part 3 0 (𝔣 1 ^ 3)) + X * E (-3 * 𝔣 3 ^ 3) + X ^ 2 * E 0 := by
  conv_lhs => rw [recon (𝔣 1 ^ 3)]
  rw [cubePart1, cubePart2]

private lemma coreCoeff (k r : ℕ) : coeff (3 * k + r) core = coeff k (part 3 r core) := by
  rw [part, coeff_mk]

private lemma coreSplit : core = E (12 * phi 3 ^ 2 * 𝔣 1 ^ 6) +
    X * E (-48 * (phi 3 * B * 𝔣 1 ^ 6)) + X ^ 2 * E (48 * (B ^ 2 * 𝔣 1 ^ 6)) := by
  have h3 : 𝔣 3 = E (𝔣 1) := by expandEuler
  rw [core, phi3, h3]
  simp only [E, map_mul, map_pow, map_neg, map_ofNat]
  ring

private lemma coreParts : part 3 0 core = 12 * phi 3 ^ 2 * 𝔣 1 ^ 6 ∧
    part 3 1 core = -48 * (phi 3 * B * 𝔣 1 ^ 6) ∧ part 3 2 core = 48 * (B ^ 2 * 𝔣 1 ^ 6) := by
  rw [coreSplit]
  exact split3 _ _ _

private lemma nineStep : part 3 2 (part 3 0 core) = 9 * core := by
  have hp : phi 3 = E (phi 1) := by expandEuler
  have h6 : 𝔣 1 ^ 6 = (𝔣 1 ^ 3) ^ 2 := by ring
  rw [coreParts.1, hp, h6, cubeSplit]
  generalize part 3 0 (𝔣 1 ^ 3) = t
  rw [← (split3 (12 * phi 1 ^ 2 * t ^ 2) (12 * phi 1 ^ 2 * (2 * t * (-3 * 𝔣 3 ^ 3)))
    (9 * core)).2.2]
  congr 1
  unfold core
  simp only [E, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  ring

private lemma core9 (m : ℕ) : coeff (9 * m + 6) core ≡ coeff m core [ZMOD 32] := by
  have h : coeff (9 * m + 6) core = coeff m (part 3 2 (part 3 0 core)) := by
    rw [show 9 * m + 6 = 3 * (3 * m + 2) + 0 by ring]
    simp only [part, coeff_mk]
  have hc : core = 12 * (phi 1 ^ 2 * 𝔣 3 ^ 6) := by
    unfold core
    ring
  rw [h, nineStep, coeff_ofNat_mul, hc, coeff_ofNat_mul]
  exact Int.modEq_iff_dvd.mpr ⟨-3 * coeff m (phi 1 ^ 2 * 𝔣 3 ^ 6), by ring⟩

private lemma cubeDiss :
    𝔣 3 ^ 3 * J 1 = 𝔣 4 ^ 3 * 𝔣 6 ^ 2 * J 2 ^ 2 * J 12 + X * 𝔣 12 ^ 3 * J 4 := by
  calc
    _ = (𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12) * (J 1 * J 2 ^ 2 * J 4 * J 12) := by eulerRing
    _ = (𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 + X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4) *
        (J 1 * J 2 ^ 2 * J 4 * J 12) := by rw [← f3_cube_div_f1_sub]; ring
    _ = _ := by eulerRing

private lemma redZ : red (phi 3 * B * 𝔣 1 ^ 6) =
    red (D (𝔣 1 ^ 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 2 * J 1 ^ 2 * J 6) + X * D (𝔣 1 ^ 3 * 𝔣 6 ^ 3 * J 2)) := by
  have e1 : phi 3 * B * 𝔣 1 ^ 6 =
      𝔣 3 ^ 3 * J 1 * (phi 3 * 𝔣 1 ^ 8 * 𝔣 6 ^ 2 * J 2 * J 3 ^ 4) := by
    unfold B
    expandEuler
    eulerRing
  have e2 : red (phi 3 * 𝔣 1 ^ 8 * 𝔣 6 ^ 2 * J 2 * J 3 ^ 4) = red (𝔣 2 ^ 3) := by
    expandEuler
    parityRing
  have e3 : (𝔣 4 ^ 3 * 𝔣 6 ^ 2 * J 2 ^ 2 * J 12 + X * 𝔣 12 ^ 3 * J 4) * 𝔣 2 ^ 3 =
      D (𝔣 1 ^ 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 2 * J 1 ^ 2 * J 6) + X * D (𝔣 1 ^ 3 * 𝔣 6 ^ 3 * J 2) := by
    expandEuler
    ring
  rw [e1, map_mul, e2, ← map_mul, cubeDiss, e3]

private lemma redB2 : red (B ^ 2 * 𝔣 1 ^ 6) = red (D (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * J 1) + X * D 0) := by
  have e : D (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * J 1) = 𝔣 2 ^ 3 * 𝔣 6 ^ 3 * J 2 := by expandEuler
  rw [map_zero, mul_zero, add_zero, e]
  unfold B
  parityRing

private lemma evenOdd {Z a b : S} (h : red Z = red (D a + X * D b)) (m : ℕ) :
    coeff (2 * m) (red Z) = coeff m (red a) ∧ coeff (2 * m + 1) (red Z) = coeff m (red b) := by
  rw [h, map_add, map_mul, map_X, red, map_expand, map_expand]
  constructor
  · rcases m with _ | m
    · rw [map_add, coeff_expand_mul, mul_zero, coeff_zero_X_mul, add_zero]
    · rw [map_add, coeff_expand_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
      zero_add]

private lemma core6 (m : ℕ) :
    coeff (6 * m + 1) core ≡ coeff m (16 * 𝔣 1 ^ 7) [ZMOD 32] ∧
    coeff (6 * m + 4) core ≡ coeff m (16 * (𝔣 1 * 𝔣 6 ^ 3)) [ZMOD 32] ∧
    coeff (6 * m + 2) core ≡ coeff m (16 * (𝔣 2 * 𝔣 3 ^ 3)) [ZMOD 32] ∧
    coeff (6 * m + 5) core ≡ 0 [ZMOD 32] := by
  have s (z : ℤ) : -48 * z ≡ 16 * z [ZMOD 32] := Int.modEq_iff_dvd.mpr ⟨2 * z, by ring⟩
  have s' (z : ℤ) : 48 * z ≡ 16 * z [ZMOD 32] := Int.modEq_iff_dvd.mpr ⟨-z, by ring⟩
  have redEv : red (𝔣 1 ^ 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 2 * J 1 ^ 2 * J 6) = red (𝔣 1 ^ 7) := by
    parityRing
  have redOd : red (𝔣 1 ^ 3 * 𝔣 6 ^ 3 * J 2) = red (𝔣 1 * 𝔣 6 ^ 3) := by parityRing
  have redG : red (𝔣 1 ^ 3 * 𝔣 3 ^ 3 * J 1) = red (𝔣 2 * 𝔣 3 ^ 3) := by parityRing
  obtain ⟨z0, z1⟩ := evenOdd redZ m
  obtain ⟨w0, w1⟩ := evenOdd redB2 m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 6 * m + 1 = 3 * (2 * m) + 1 by ring, coreCoeff, coreParts.2.1, neg_mul, map_neg,
      coeff_ofNat_mul, ← neg_mul]
    have := liftParity _ _ _ _ (z0.trans (congrArg (coeff m) redEv))
    rw [coeff_ofNat_mul] at this
    exact (s _).trans this
  · rw [show 6 * m + 4 = 3 * (2 * m + 1) + 1 by ring, coreCoeff, coreParts.2.1, neg_mul, map_neg,
      coeff_ofNat_mul, ← neg_mul]
    have := liftParity _ _ _ _ (z1.trans (congrArg (coeff m) redOd))
    rw [coeff_ofNat_mul] at this
    exact (s _).trans this
  · rw [show 6 * m + 2 = 3 * (2 * m) + 2 by ring, coreCoeff, coreParts.2.2, coeff_ofNat_mul]
    have := liftParity _ _ _ _ (w0.trans (congrArg (coeff m) redG))
    rw [coeff_ofNat_mul] at this
    exact (s' _).trans this
  · rw [show 6 * m + 5 = 3 * (2 * m + 1) + 2 by ring, coreCoeff, coreParts.2.2, coeff_ofNat_mul]
    have := liftParity _ 0 _ _ w1
    rw [coeff_ofNat_mul, mul_zero, map_zero] at this
    exact (s' _).trans this

private lemma pedCore (m : ℕ) : pedNineEighteen (9 * m + 7) ≡ coeff m core [ZMOD 32] := by
  have h := congrArg (coeff m) coreSeries
  simp only [M, coeff_map, part, coeff_mk, Int.coe_castRingHom] at h
  rw [pedNineEighteen, show 9 * m + 7 = 3 * (3 * m + 2) + 1 by ring]
  exact (ZMod.intCast_eq_intCast_iff _ _ 32).mp h

private def g : ℕ → ℕ → ℕ
  | 0, m => m
  | α + 1, m => 81 * g α m + 60

private lemma gSpec (α m : ℕ) : 4 * g α m + 3 = 3 ^ (4 * α) * (4 * m + 3) := by
  induction α with
  | zero => simp [g]
  | succ α ih =>
    calc
      4 * g (α + 1) m + 3 = 81 * (4 * g α m + 3) := by rw [g]; ring
      _ = _ := by rw [ih]; ring

private lemma coreG (α m : ℕ) : coeff (g α m) core ≡ coeff m core [ZMOD 32] := by
  induction α with
  | zero => exact Int.ModEq.refl _
  | succ α ih =>
    rw [g, show 81 * g α m + 60 = 9 * (9 * g α m + 6) + 6 by ring]
    exact (core9 _).trans ((core9 _).trans ih)

private lemma pCore (α m : ℕ) :
    pedNineEighteen ((3 ^ (4 * α + 2) * (4 * m + 3) + 1) / 4) ≡ coeff m core [ZMOD 32] := by
  have h : 3 ^ (4 * α + 2) * (4 * m + 3) = 9 * (4 * g α m + 3) := by
    rw [gSpec]
    ring
  rw [h, show (9 * (4 * g α m + 3) + 1) / 4 = 9 * g α m + 7 by omega]
  exact (pedCore _).trans (coreG α m)

private lemma idx (x y n c : ℕ) :
    2 * (x * 3) * y * n + (c * x * y + 1) / 4 = (x * (y * (24 * n + c)) + 1) / 4 := by
  rw [show x * (y * (24 * n + c)) + 1 = (c * x * y + 1) + 4 * (6 * x * y * n) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]
  ring

private lemma idx5 (x y n i d r c : ℕ) (h : 5 * d = 24 * r + c) :
    2 * (x * 3) * (y * 5) * (5 * n + i) + (d * x * (y * 5) + 1) / 4 =
      (x * (y * (24 * (25 * n + 5 * i + r) + c)) + 1) / 4 := by
  have e : d * x * (y * 5) = (24 * r + c) * x * y := by
    rw [← h]
    ring
  rw [e, show (24 * r + c) * x * y + 1 = (c * x * y + 1) + 4 * (6 * r * x * y) by ring,
    show x * (y * (24 * (25 * n + 5 * i + r) + c)) + 1 =
      (c * x * y + 1) + 4 * (6 * x * y * (25 * n + 5 * i + r)) by ring,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_div_left _ _ (by norm_num)]
  ring

private lemma idx99 (x n : ℕ) :
    2 * (x * 3) * n + (23 * x + 1) / 4 = (x * (4 * (6 * n + 5) + 3) + 1) / 4 := by
  rw [show x * (4 * (6 * n + 5) + 3) + 1 = (23 * x + 1) + 4 * (6 * x * n) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]
  ring

private lemma idx94 (α n : ℕ) :
    3 ^ (4 * α + 6) * n + (3 ^ (4 * α + 5) + 1) / 4 =
        (3 ^ (4 * α + 2) * (4 * (9 * (9 * n) + 6) + 3) + 1) / 4 ∧
      3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4 =
        (3 ^ (4 * α + 2) * (4 * (9 * n) + 3) + 1) / 4 := by
  rw [show 3 ^ (4 * α + 6) = 3 ^ (4 * α + 2) * 81 by ring,
    show 3 ^ (4 * α + 5) = 3 ^ (4 * α + 2) * 27 by ring,
    show 3 ^ (4 * α + 4) = 3 ^ (4 * α + 2) * 9 by ring,
    show 3 ^ (4 * α + 3) = 3 ^ (4 * α + 2) * 3 by ring]
  generalize 3 ^ (4 * α + 2) = x
  rw [show x * (4 * (9 * (9 * n) + 6) + 3) + 1 = (x * 27 + 1) + 4 * (x * 81 * n) by ring,
    show x * (4 * (9 * n) + 3) + 1 = (x * 3 + 1) + 4 * (x * 9 * n) by ring,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_div_left _ _ (by norm_num)]
  constructor <;> ring

end Helpers

/-- **Congruences modulo 32 for [9, 18]-overpartitions with even parts distinct.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and read congruences between integer power
series in $q$ coefficientwise. For all $\alpha, \beta \ge 0$ the following hold modulo $32$, where
the statements about single values hold for every $n \ge 0$:
(94) $\mathrm{ped}_{9,18}\bigl(3^{4\alpha+6} n + (3^{4\alpha+5} + 1)/4\bigr) \equiv
\mathrm{ped}_{9,18}\bigl(3^{4\alpha+4} n + (3^{4\alpha+3} + 1)/4\bigr)$;
(95) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(7 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_1^7$;
(96) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + i) +
(11 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $i \in \{0, 2, 3, 4\}$;
(97) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(19 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_1 f_6^3$;
(98) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + j) +
(23 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $j \in \{0, 1, 2, 4\}$;
(99) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} n + (23 \cdot 3^{4\alpha+2} + 1)/4\bigr)
\equiv 0$;
(100) $\sum_{n \ge 0} \mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta} n +
(11 \cdot 3^{4\alpha+2} 5^{2\beta} + 1)/4\bigr) q^n \equiv 16 f_2 f_3^3$;
(101) $\mathrm{ped}_{9,18}\bigl(2 \cdot 3^{4\alpha+3} 5^{2\beta+1} (5n + k) +
(7 \cdot 3^{4\alpha+2} 5^{2\beta+1} + 1)/4\bigr) \equiv 0$ for $k \in \{0, 1, 3, 4\}$.
All divisions by $4$ are exact.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 5 (`integers-2025-A69-thm-5`). -/
public theorem pedNineEighteen_congruences_mod_thirtyTwo (α β n : ℕ) :
    pedNineEighteen (3 ^ (4 * α + 6) * n + (3 ^ (4 * α + 5) + 1) / 4) ≡
      pedNineEighteen (3 ^ (4 * α + 4) * n + (3 ^ (4 * α + 3) + 1) / 4) [ZMOD 32] ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 1 ^ 7) [ZMOD 32] ∧
    (∀ i ∈ ({0, 2, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + i) +
        (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]) ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (19 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 1 * 𝔣 6 ^ 3) [ZMOD 32] ∧
    (∀ j ∈ ({0, 1, 2, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + j) +
        (23 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]) ∧
    pedNineEighteen (2 * 3 ^ (4 * α + 3) * n + (23 * 3 ^ (4 * α + 2) + 1) / 4) ≡ 0 [ZMOD 32] ∧
    pedNineEighteen
        (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β) * n + (11 * 3 ^ (4 * α + 2) * 5 ^ (2 * β) + 1) / 4)
      ≡ coeff n (16 * 𝔣 2 * 𝔣 3 ^ 3) [ZMOD 32] ∧
    ∀ k ∈ ({0, 1, 3, 4} : Finset ℕ),
      pedNineEighteen (2 * 3 ^ (4 * α + 3) * 5 ^ (2 * β + 1) * (5 * n + k) +
        (7 * 3 ^ (4 * α + 2) * 5 ^ (2 * β + 1) + 1) / 4) ≡ 0 [ZMOD 32]
    := by
  have b7 (m : ℕ) : pedNineEighteen ((3 ^ (4 * α + 2) * (24 * m + 7) + 1) / 4) ≡
      coeff m (16 * 𝔣 1 ^ 7) [ZMOD 32] := by
    rw [show 24 * m + 7 = 4 * (6 * m + 1) + 3 by ring]
    exact (pCore α _).trans (core6 m).1
  have b19 (m : ℕ) : pedNineEighteen ((3 ^ (4 * α + 2) * (24 * m + 19) + 1) / 4) ≡
      coeff m (16 * (𝔣 1 * 𝔣 6 ^ 3)) [ZMOD 32] := by
    rw [show 24 * m + 19 = 4 * (6 * m + 4) + 3 by ring]
    exact (pCore α _).trans (core6 m).2.1
  have b11 (m : ℕ) : pedNineEighteen ((3 ^ (4 * α + 2) * (24 * m + 11) + 1) / 4) ≡
      coeff m (16 * (𝔣 2 * 𝔣 3 ^ 3)) [ZMOD 32] := by
    rw [show 24 * m + 11 = 4 * (6 * m + 2) + 3 by ring]
    exact (pCore α _).trans (core6 m).2.2.1
  have g7 : good 4 1 := by unfold good; omega
  have g19 : good 1 6 := by unfold good; omega
  have g11 : good 2 3 := by unfold good; omega
  have p3 : (3 : ℕ) ^ (4 * α + 3) = 3 ^ (4 * α + 2) * 3 := by ring
  have p5 : (5 : ℕ) ^ (2 * β + 1) = 5 ^ (2 * β) * 5 := by ring
  obtain ⟨l94, r94⟩ := idx94 α n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l94, r94]
    exact (pCore α _).trans ((core9 _).trans (pCore α _).symm)
  · rw [p3, idx]
    exact iterateFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 4 1 7 g7
      (by norm_num) _ sevenParity b7 β n
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [p3, p5, idx5 _ _ _ _ _ 2 7 (by norm_num)]
    exact vanishFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 4 1 7 g7
      (by norm_num) _ sevenParity b7 β _ (by omega) (by omega)
  · rw [p3, idx, show (16 * 𝔣 1 * 𝔣 6 ^ 3 : ℤ⟦X⟧) = 16 * (𝔣 1 * 𝔣 6 ^ 3) by ring]
    exact iterateFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 1 6 19 g19
      (by norm_num) _ rfl b19 β n
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [p3, p5, idx5 _ _ _ _ _ 4 19 (by norm_num)]
    exact vanishFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 1 6 19 g19
      (by norm_num) _ rfl b19 β _ (by omega) (by omega)
  · rw [p3, idx99]
    exact (pCore α _).trans (core6 n).2.2.2
  · rw [p3, idx, show (16 * 𝔣 2 * 𝔣 3 ^ 3 : ℤ⟦X⟧) = 16 * (𝔣 2 * 𝔣 3 ^ 3) by ring]
    exact iterateFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 2 3 11 g11
      (by norm_num) _ rfl b11 β n
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [p3, p5, idx5 _ _ _ _ _ 1 11 (by norm_num)]
    exact vanishFive (fun N => pedNineEighteen ((3 ^ (4 * α + 2) * N + 1) / 4)) 2 3 11 g11
      (by norm_num) _ rfl b11 β _ (by omega) (by omega)

end

end MetaMathlibExt
