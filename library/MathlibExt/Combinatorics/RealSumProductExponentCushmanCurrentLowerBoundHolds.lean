/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RealSumProductExponent
public import MathlibExt.Combinatorics.RealSumProductExponentRudnevStevensLowerBoundHolds
import Mathlib.Algebra.Ring.Pointwise.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.Energy
import MathlibExt.Combinatorics.SolymosiSumProduct
import MathlibExt.Geometry.SzemerediTrotter

/-!
# Cushman's lower bound for the real sum-product exponent

`MathlibExt.Combinatorics.RealSumProductExponentWanted.cushmanCurrentLowerBound_holds`
proves that the real sum-product exponent is at least $4/3 + 10/4407$.

We use incidence bounds to find a large subset with controlled cubic energy. We then
count differences of popular sums and interpolate energy estimates to obtain
$1962 \log |A| \le 1469 \log M(A) + O(\log\log |A|)$ for large finite real sets.
Taking the limit inferior removes the error term.
-/

public section

namespace MathlibExt.Combinatorics.RealSumProductExponentWanted

open Finset Filter
open scoped Pointwise

noncomputable section

private def fiber {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (x : β) : Finset α :=
  S.filter fun a => f a = x

private lemma sum_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β) :
    ∑ x ∈ T, (fiber S f x).card = (S.filter fun a => f a ∈ T).card :=
  sum_card_fiberwise_eq_card_filter S T f

private lemma sum_fibers_eq {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ a ∈ S, f a ∈ T) :
    ∑ x ∈ T, (fiber S f x).card = S.card := by
  rw [sum_fibers, filter_true_of_mem hf]

private def weight {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (x : β) : ℝ :=
  (fiber S f x).card

private lemma weight_nonneg {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (x : β) :
    0 ≤ weight S f x := Nat.cast_nonneg _

private lemma weight_eq_zero {α β : Type*} [DecidableEq β] {S : Finset α} {f : α → β} {x : β}
    (hx : x ∉ S.image f) : weight S f x = 0 := by
  have he : fiber S f x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hf : f a = x := (mem_filter.mp ha).2
    exact hx (hf ▸ mem_image_of_mem f (mem_filter.mp ha).1)
  simp [weight, he]

-- The two multiplicities count ordered pairs with a prescribed difference or sum.
open Classical in
private def dif (A B : Finset ℝ) (x : ℝ) : ℝ :=
  weight (A ×ˢ B) (fun a => a.1 - a.2) x

open Classical in
private def supAdd (A B : Finset ℝ) (x : ℝ) : ℝ :=
  weight (A ×ˢ B) (fun a => a.1 + a.2) x

-- These are the first coordinates of points of A × A on the ray of slope t when A is positive.
open Classical in
private def quoSet (A : Finset ℝ) (t : ℝ) : Finset ℝ :=
  A.filter fun a => t * a ∈ A

private def moment (S : Finset ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ x ∈ S, (f x) ^ p

-- Real powers allow interpolation between the first, second and third moments.
private def energy (A B : Finset ℝ) (p : ℝ) : ℝ :=
  moment (A - B) (dif A B) p

private lemma dif_nonneg (A B : Finset ℝ) (x : ℝ) : 0 ≤ dif A B x := by
  unfold dif
  exact weight_nonneg _ _ _

open Classical in
private lemma dif_le_card (A B : Finset ℝ) (x : ℝ) :
    (fiber (A ×ˢ B) (fun a => a.1 - a.2) x).card ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst (fun a ha => (mem_product.mp (mem_filter.mp ha).1).1) ?_
  intro a ha b hb h
  exact Prod.ext h (by linarith [(mem_filter.mp ha).2, (mem_filter.mp hb).2])

open Classical in
private lemma weight_dif_eq (A B : Finset ℝ) (x : ℝ) :
    dif A B x = ((B.filter fun b => x + b ∈ A).card : ℝ) := by
  unfold dif weight
  congr 1
  apply card_bij' (fun a _ => a.2) (fun b _ => (x + b, b))
  · intro a ha
    obtain ⟨hab, hx⟩ := mem_filter.mp ha
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨hb, (eq_add_of_sub_eq hx).symm ▸ ha⟩
  · intro b hb
    obtain ⟨hb, ha⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, by ring⟩
  · intro a ha
    exact Prod.ext (eq_add_of_sub_eq (mem_filter.mp ha).2).symm rfl
  · simp

private lemma dif_zero (A B : Finset ℝ) {x : ℝ} (hx : x ∉ A - B) : dif A B x = 0 := by
  classical
  apply weight_eq_zero
  intro h
  obtain ⟨a, ha, he⟩ := mem_image.mp h
  exact hx (mem_sub.mpr ⟨a.1, (mem_product.mp ha).1, a.2, (mem_product.mp ha).2, he⟩)

private lemma energy_on (A B Z : Finset ℝ) {p : ℝ} (hp : 0 < p) (hZ : A - B ⊆ Z) :
    energy A B p = moment Z (dif A B) p := by
  unfold energy moment
  exact sum_subset hZ fun x _ hx => by rw [dif_zero A B hx, Real.zero_rpow hp.ne']

private lemma energy_mono {A A' B B' : Finset ℝ} (hA : A ⊆ A') (hB : B ⊆ B')
    {p : ℝ} (hp : 0 < p) : energy A B p ≤ energy A' B' p := by
  classical
  rw [energy_on A B _ hp (sub_subset_sub hA hB)]
  refine sum_le_sum fun x _ => Real.rpow_le_rpow (dif_nonneg _ _ _) ?_ hp.le
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hA hB)))

private lemma energy_one (A B : Finset ℝ) : energy A B 1 = (A.card : ℝ) * B.card := by
  classical
  simp only [energy, moment, Real.rpow_one, dif, weight, ← Nat.cast_sum, ← Nat.cast_mul,
    ← card_product]
  congr 1
  exact sum_fibers_eq _ _ _ (fun a ha =>
    mem_sub.mpr ⟨a.1, (mem_product.mp ha).1, a.2, (mem_product.mp ha).2, rfl⟩)

private lemma norm_sum {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ)
    (hf : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ f a b) :
    (∑ b ∈ T, (∑ a ∈ S, f a b) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
      ∑ a ∈ S, (∑ b ∈ T, (f a b) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg (s := T)
      (by norm_num : 1 ≤ (3 : ℝ)) (hf a (mem_insert_self _ _)) ?_).trans ?_
    · exact fun b hb => sum_nonneg fun c hc => hf c (mem_insert_of_mem hc) b hb
    · gcongr
      exact ih fun c hc => hf c (mem_insert_of_mem hc)

private lemma moment_interpolate (S : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ a ∈ S, 0 ≤ f a)
    {p q t : ℝ} (ht : 0 < t) (ht' : t < 1) (hp : 0 < p) (hq : 0 < q) :
    moment S f (t * p + (1 - t) * q) ≤
      (moment S f p) ^ t * (moment S f q) ^ (1 - t) := by
  have htc : (1 / t : ℝ).HolderConjugate (1 / (1 - t)) :=
    Real.holderConjugate_iff.mpr ⟨by simpa using (one_lt_div ht).mpr ht', by
      field_simp [ht.ne', sub_ne_zero.mpr ht'.ne']; ring⟩
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) htc
    (f := fun a => (f a) ^ (t * p)) (g := fun a => (f a) ^ ((1 - t) * q))
    (fun a ha => Real.rpow_nonneg (hf a ha) _) (fun a ha => Real.rpow_nonneg (hf a ha) _)
  have he (a : ℝ) (ha : a ∈ S) :
      (f a) ^ (t * p) * (f a) ^ ((1 - t) * q) = (f a) ^ (t * p + (1 - t) * q) := by
    rcases (hf a ha).eq_or_lt with h | h
    · simp [← h, Real.zero_rpow (mul_pos ht hp).ne',
        Real.zero_rpow (mul_pos (sub_pos.mpr ht') hq).ne',
        Real.zero_rpow (add_pos (mul_pos ht hp) (mul_pos (sub_pos.mpr ht') hq)).ne']
    · exact (Real.rpow_add h _ _).symm
  have h₁ (a : ℝ) (ha : a ∈ S) : ((f a) ^ (t * p)) ^ (1 / t) = (f a) ^ p := by
    rw [← Real.rpow_mul (hf a ha)]
    congr 1
    field_simp
  have h₂ (a : ℝ) (ha : a ∈ S) : ((f a) ^ ((1 - t) * q)) ^ (1 / (1 - t)) = (f a) ^ q := by
    rw [← Real.rpow_mul (hf a ha)]
    congr 1
    field_simp
  rw [sum_congr rfl he, sum_congr rfl h₁, sum_congr rfl h₂] at hh
  simpa [moment, one_div] using hh

-- Partition positive multiplicities according to the integer part of their base-two logarithm.
private def bins (n : ℕ) : ℕ := Nat.log 2 n + 1

private lemma one_le_bins (n : ℕ) : (1 : ℝ) ≤ bins n :=
  Nat.one_le_cast.mpr (Nat.succ_pos _)

private def band {α : Type*} (S : Finset α) (f : α → ℕ) (i : ℕ) : Finset α :=
  fiber S (fun x => Nat.log 2 (f x)) i

private lemma band_bounds {α : Type*} {S : Finset α} {f : α → ℕ} {x : α} {i : ℕ}
    (hx : x ∈ band S f i) (hf : 0 < f x) :
    2 ^ i ≤ f x ∧ f x < 2 * 2 ^ i := by
  have h : Nat.log 2 (f x) = i := (mem_filter.mp hx).2
  constructor
  · rw [← h]
    exact Nat.pow_log_le_self _ hf.ne'
  · simpa only [pow_succ, mul_comm, ← h] using
      Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (f x)

private lemma sum_bands {α : Type*} (S : Finset α) (f : α → ℕ) (n : ℕ)
    (hf : ∀ x ∈ S, f x ≤ n) (g : α → ℝ) :
    ∑ i ∈ range (bins n), ∑ x ∈ band S f i, g x = ∑ x ∈ S, g x := by
  exact sum_fiberwise_of_maps_to (s := S) (t := range (bins n))
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hf x hx)))) (f := g)

private lemma exists_band {α : Type*} (S : Finset α) (f : α → ℕ) (n : ℕ)
    (hf : ∀ x ∈ S, 0 < f x ∧ f x ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    ∃ i ∈ range (bins n), (∑ x ∈ S, (f x : ℝ) ^ p) ≤
      bins n * ((2 : ℝ) * (2 : ℝ) ^ i) ^ p * ((band S f i).card : ℝ) := by
  let g (i : ℕ) := ((2 : ℝ) * (2 : ℝ) ^ i) ^ p * ((band S f i).card : ℝ)
  have hne : (range (bins n)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ g hne
  refine ⟨i, hi, ?_⟩
  rw [← sum_bands S f n (fun x hx => (hf x hx).2)]
  calc
    _ ≤ ∑ j ∈ range (bins n), g j := by
      refine sum_le_sum fun j _ => ?_
      dsimp only [g]
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp
      exact_mod_cast (band_bounds hx (hf x (mem_filter.mp hx).1).1).2.le
    _ ≤ ∑ _j ∈ range (bins n), g i := sum_le_sum hmax
    _ = _ := by simp [g, mul_assoc]

open Classical in
private lemma card_slice {α β : Type*} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    ((A ×ˢ B).filter fun ab => p ab.1 ab.2).card =
      ∑ a ∈ A, (B.filter (p a)).card := by
  let S := (A ×ˢ B).filter fun ab => p ab.1 ab.2
  rw [← sum_fibers_eq S A Prod.fst
    (fun ab hab => (mem_product.mp (mem_filter.mp hab).1).1)]
  apply sum_congr rfl
  intro a ha
  refine card_bij' (fun ab _ => ab.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [fiber, S, mem_filter, mem_product] at hab
    exact mem_filter.mpr ⟨hab.1.1.2, hab.2 ▸ hab.1.2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨ha, (mem_filter.mp hb).1⟩, (mem_filter.mp hb).2⟩, rfl⟩
  · intro ab hab
    exact Prod.ext (mem_filter.mp hab).2.symm rfl
  · intro b _
    rfl

private lemma sum_sq_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    (∑ y ∈ T, (fiber S f y).card ^ 2) =
      ((S ×ˢ S).filter fun xy => f xy.1 = f xy.2).card := by
  classical
  let C := (S ×ˢ S).filter fun xy => f xy.1 = f xy.2
  rw [← sum_fibers_eq C T (fun xy => f xy.1)
    (fun xy hxy => hf _ (mem_product.mp (mem_filter.mp hxy).1).1)]
  apply sum_congr rfl
  intro y _
  rw [sq, ← card_product]
  congr 1
  ext xy
  simp only [fiber, C, mem_product, mem_filter]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨⟨h₁, h₃⟩, h₂.trans h₄.symm⟩, h₂⟩
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    exact ⟨⟨h₁, h₄⟩, ⟨h₂, h₃.symm.trans h₄⟩⟩

open Classical in
private lemma card_image_cauchy {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) :
    S.card ^ 2 ≤ T.card * ((S ×ˢ S).filter fun xy => f xy.1 = f xy.2).card := by
  rw [← sum_sq_fibers S T f hf, ← sum_fibers_eq S T f hf]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) T (fun _ => 1) (fun y => (fiber S f y).card)

private lemma energy_two (A : Finset ℝ) : energy A A 2 = (A.addEnergy A : ℝ) := by
  classical
  simp only [energy, moment, dif, weight, Real.rpow_two, ← Nat.cast_pow, ← Nat.cast_sum]
  rw [sum_sq_fibers _ _ _ (fun x hx => sub_mem_sub (mem_product.mp hx).1 (mem_product.mp hx).2)]
  congr 1
  unfold Finset.addEnergy
  refine card_bij' (fun x _ => (x.1, x.2.2, x.2.1)) (fun x _ => (x.1, x.2.2, x.2.1))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, by linarith only [hx.2]⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, by linarith only [hx.2]⟩
  · intro x _
    rfl
  · intro x _
    rfl

-- A sum is popular if it has at least 1/L times the average number of representations.
open Classical in
private def popular (A : Finset ℝ) (L : ℝ) : Finset ℝ :=
  (A + A).filter fun x => (A.card : ℝ) ^ 2 ≤ L * ((A + A).card : ℝ) * supAdd A A x

open Classical in
private def neighbors (A P : Finset ℝ) (a : ℝ) : Finset ℝ :=
  A.filter fun b => a + b ∈ P

open Classical in
private def richPart (A P : Finset ℝ) : Finset ℝ :=
  A.filter fun a => 3 * A.card ≤ 4 * (neighbors A P a).card

open Classical in
private lemma richPart_size (A : Finset ℝ) (hA : A.Nonempty) {L : ℝ} (hL : 0 < L) :
    (A.card : ℝ) ≤ (richPart A (popular A L)).card + 4 * A.card / L := by
  let P := popular A L
  let R := richPart A P
  let U := A \ R
  let Q := (A + A) \ P
  have hApos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hs : 0 < ((A + A).card : ℝ) := by
    obtain ⟨a, ha⟩ := hA
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a + a, add_mem_add ha ha⟩)
  have hQcard : (Q.card : ℝ) ≤ (A + A).card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hbad : (A.card : ℝ) * U.card ≤
      4 * (((A ×ˢ A).filter fun ab => ab.1 + ab.2 ∈ Q).card : ℝ) := by
    rw [card_slice A A (fun a b => a + b ∈ Q), Nat.cast_sum, mul_sum]
    calc
      _ = ∑ _a ∈ U, (A.card : ℝ) := by simp [mul_comm]
      _ ≤ ∑ a ∈ U, 4 * ((neighbors A Q a).card : ℝ) := by
        refine sum_le_sum fun a ha => ?_
        have hmem : a ∈ A := (mem_sdiff.mp ha).1
        have hsmall : 4 * (neighbors A P a).card < 3 * A.card :=
          Nat.lt_of_not_ge (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hmem, h⟩))
        have hpartition : (neighbors A Q a).card + (neighbors A P a).card = A.card := by
          have hfilter : neighbors A Q a = A.filter (fun b => a + b ∉ P) := by
            ext b
            simp only [neighbors, mem_filter]
            change (b ∈ A ∧ a + b ∈ (A + A) \ P) ↔ _
            exact ⟨fun h => ⟨h.1, (mem_sdiff.mp h.2).2⟩,
              fun h => ⟨h.1, mem_sdiff.mpr ⟨add_mem_add hmem h.1, h.2⟩⟩⟩
          rw [hfilter, add_comm]
          exact card_filter_add_card_filter_not (s := A) (fun b => a + b ∈ P)
        exact_mod_cast (by omega : A.card ≤ 4 * (neighbors A Q a).card)
      _ ≤ ∑ a ∈ A, 4 * ((neighbors A Q a).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
      _ = _ := rfl
  have hupper : (((A ×ˢ A).filter fun ab => ab.1 + ab.2 ∈ Q).card : ℝ) ≤
      (A.card : ℝ) ^ 2 / L := by
    rw [← sum_fibers (A ×ˢ A) Q (fun ab => ab.1 + ab.2), Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ Q, (A.card : ℝ) ^ 2 / (L * (A + A).card) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := mem_sdiff.mp hx
        have hlt : L * ((A + A).card : ℝ) * supAdd A A x < (A.card : ℝ) ^ 2 := by
          apply lt_of_not_ge
          intro h
          exact hx'.2 (mem_filter.mpr ⟨hx'.1, h⟩)
        exact (le_div_iff₀ (mul_pos hL hs)).mpr
          (by simpa only [supAdd, weight, mul_comm] using hlt.le)
      _ ≤ ((A + A).card : ℝ) * ((A.card : ℝ) ^ 2 / (L * (A + A).card)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ = _ := by field_simp
  have hcancel : (U.card : ℝ) ≤ 4 * A.card / L := by
    apply (mul_le_mul_iff_right₀ hApos).mp
    calc
      _ ≤ 4 * ((A.card : ℝ) ^ 2 / L) := hbad.trans (by gcongr)
      _ = _ := by ring
  have hparts : (U.card : ℝ) + R.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _ : R ⊆ A)
  linarith only [hparts, hcancel]

private lemma energy_bounds (A : Finset ℝ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    (A.card : ℝ) ^ 2 ≤ energy A A p ∧ energy A A p ≤ (A.card : ℝ) ^ 3 := by
  classical
  have hpos (x) (hx : x ∈ A - A) : 1 ≤ dif A A x := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    unfold dif weight
    exact_mod_cast (one_le_card.mpr ⟨(a, b), mem_filter.mpr
      ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩ :
        1 ≤ (fiber (A ×ˢ A) (fun p => p.1 - p.2) (a - b)).card)
  have h₁ : (∑ x ∈ A - A, dif A A x) = (A.card : ℝ) ^ 2 := by
    simpa [energy, moment, sq] using energy_one A A
  constructor
  · rw [← h₁]
    exact sum_le_sum fun x hx => by
      simpa using Real.rpow_le_rpow_of_exponent_le (hpos x hx) hp₁
  · calc
      _ ≤ ∑ x ∈ A - A, dif A A x * A.card := by
        refine sum_le_sum fun x hx => ?_
        calc
          _ ≤ (dif A A x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hpos x hx) hp₂
          _ ≤ _ := by
            rw [Real.rpow_two, sq]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (dif_le_card _ _ _))
              (dif_nonneg _ _ _)
      _ = _ := by rw [← sum_mul, h₁]; ring

-- Iterating the restriction to points with many popular partners loses few elements.
-- The energy cannot halve at every step while at least half the original set remains.
open Classical in
private lemma select_rich (A : Finset ℝ) (hA : A.Nonempty) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧
      energy B B (12 / 7) ≤
        2 * energy (richPart B (popular B (32 * bins A.card)))
          (richPart B (popular B (32 * bins A.card))) (12 / 7) := by
  let L : ℝ := bins A.card
  let F (B : Finset ℝ) := richPart B (popular B (32 * L))
  let E (B : Finset ℝ) := energy B B (12 / 7)
  let t : ℕ := 4 * bins A.card
  have hL : 0 < L := by dsimp [L, bins]; positivity
  have hApos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hshrink (B : Finset ℝ) : F B ⊆ B := filter_subset _ _
  let chain (i : ℕ) := F^[i] A
  have hnxt (i : ℕ) : chain (i + 1) = F (chain i) := Function.iterate_succ_apply' F i A
  by_contra! h
  have hchain (i : ℕ) (hi : i ≤ t) : chain i ⊆ A ∧
      (A.card : ℝ) ≤ (chain i).card + i * (A.card / (8 * L)) ∧
      E (chain i) * (2 : ℝ) ^ i ≤ E A := by
    induction i with
    | zero => simp [chain]
    | succ i ih =>
      obtain ⟨hsub, hcard, henergy⟩ := ih (Nat.le_of_succ_le hi)
      have hi' : (i : ℝ) ≤ 4 * L := by dsimp [L]; exact_mod_cast Nat.le_of_succ_le hi
      have hi'' : i * ((A.card : ℝ) / (8 * L)) ≤ A.card / 2 := by
        calc
          _ ≤ 4 * L * (A.card / (8 * L)) := by gcongr
          _ = _ := by field_simp; ring
      have hlarge : A.card ≤ 2 * (chain i).card := by
        exact_mod_cast (by linarith only [hcard, hi''] :
          (A.card : ℝ) ≤ 2 * ((chain i).card : ℝ))
      have hne : (chain i).Nonempty := card_pos.mp (by have := hA.card_pos; omega)
      have hnext := richPart_size (chain i) hne (show 0 < 32 * L by positivity)
      have hnext' : ((chain i).card : ℝ) ≤ (F (chain i)).card + A.card / (8 * L) := by
        calc
          _ ≤ (F (chain i)).card + 4 * ((chain i).card : ℝ) / (32 * L) := hnext
          _ ≤ (F (chain i)).card + 4 * (A.card : ℝ) / (32 * L) := by
            have hh := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
            gcongr
          _ = _ := by ring
      rw [hnxt, Nat.cast_succ, pow_succ]
      refine ⟨(hshrink _).trans hsub, by linarith only [hcard, hnext'], ?_⟩
      have hh : 2 * E (F (chain i)) < E (chain i) := h (chain i) hsub hlarge
      rw [← mul_assoc, mul_right_comm, mul_comm (E (F (chain i))) 2]
      exact (mul_le_mul_of_nonneg_right hh.le (by positivity)).trans henergy
  obtain ⟨_, hc, he⟩ := hchain t le_rfl
  have htc : (t : ℝ) * (A.card / (8 * L)) = A.card / 2 := by
    have ht : (t : ℝ) = 4 * L := by dsimp only [t, L]; push_cast; rfl
    rw [ht]
    field_simp
    ring
  have hne : (chain t).Nonempty := card_pos.mp (by
    by_contra! hzero
    have hz : (chain t).card = 0 := by omega
    simp only [htc, hz, Nat.cast_zero, zero_add] at hc
    linarith)
  have hE (B : Finset ℝ) := energy_bounds B (by norm_num : (1 : ℝ) ≤ 12 / 7)
    (by norm_num : (12 : ℝ) / 7 ≤ 2)
  have hlow : 1 ≤ E (chain t) :=
    (one_le_pow₀ (Nat.one_le_cast.mpr hne.card_pos)).trans (hE _).1
  have hlt : (A.card : ℝ) < (2 : ℝ) ^ bins A.card := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by norm_num) A.card
  have hfinal := calc
    (2 : ℝ) ^ t ≤ E (chain t) * (2 : ℝ) ^ t := le_mul_of_one_le_left (by positivity) hlow
    _ ≤ E A := he
    _ ≤ (A.card : ℝ) ^ 3 := (hE _).2
    _ < ((2 : ℝ) ^ bins A.card) ^ (3 : ℕ) := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    _ ≤ 2 ^ t := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      dsimp [t]
      omega
  exact (lt_irrefl _) hfinal

-- Represent a line by its slope and intercept to apply Szemerédi–Trotter to a grid.
private def coords (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma coords_injective : Function.Injective coords := by
  intro p q h
  exact Prod.ext (congrArg (fun a : EuclideanSpace ℝ (Fin 2) => a 0) h)
    (congrArg (fun a : EuclideanSpace ℝ (Fin 2) => a 1) h)

private def onLine (l p : ℝ × ℝ) : Prop := p.2 = l.1 * p.1 + l.2

open Classical in
private def incidences (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (L ×ˢ (X ×ˢ Y)).filter fun lp => onLine lp.1 lp.2

private def GridBound (K : ℝ) : Prop :=
  ∀ (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)), (∀ l ∈ L, l.1 ≠ 0) →
    ((incidences X Y L).card : ℝ) ≤ K *
      (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) + L.card)

private lemma incidence_bound :
    ∃ K : ℝ, 1 ≤ K ∧ GridBound K := by
  classical
  obtain ⟨C, hC, hb⟩ := MathlibExt.Geometry.SzemerediTrotter.szemerediTrotter
  let pts := coords
  let p₀ (l : ℝ × ℝ) := pts (0, l.2)
  let p₁ (l : ℝ × ℝ) := pts (1, l.2 + l.1)
  let lines (l : ℝ × ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, p₀ l, p₁ l]
  have hmem (l p : ℝ × ℝ) : pts p ∈ lines l ↔ onLine l p := by
    change pts p ∈ line[ℝ, p₀ l, p₁ l] ↔ _
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, h⟩
      have hx : t = p.1 := by
        simpa [AffineMap.lineMap_apply_module, pts, p₀, p₁, coords] using
          congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
      subst t
      have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
      simp [AffineMap.lineMap_apply_module, pts, p₀, p₁, coords] at hy
      unfold onLine
      linarith
    · intro hp
      refine ⟨p.1, ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module, pts, p₀, p₁, coords,
        onLine] at hp ⊢
      linarith
  have hinj : Function.Injective lines := by
    intro l k h
    have ht : onLine k (0, l.2) := (hmem _ _).mp (h ▸ (hmem l _).mpr (by simp [onLine]))
    have hs : onLine k (1, l.2 + l.1) := (hmem _ _).mp
      (h ▸ (hmem l _).mpr (by simp [onLine, add_comm]))
    simp only [onLine, mul_zero, zero_add, mul_one] at ht hs
    exact Prod.ext (by linarith) ht
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro X Y L hL
  let P := (X ×ˢ Y).image pts
  let F := L.image lines
  let I := incidences X Y L
  have hI : I.card ≤ (((P ×ˢ F).filter fun z => z.1 ∈ z.2).card) := by
    refine card_le_card_of_injOn (fun z => (pts z.2, lines z.1)) ?_ ?_
    · intro z hz
      obtain ⟨h, he⟩ := mem_filter.mp hz
      obtain ⟨hl, hp⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem pts hp, mem_image_of_mem lines hl⟩, (hmem _ _).mpr he⟩
    · intro _ _ _ _ h
      exact Prod.ext (hinj (Prod.mk.inj h).2) (coords_injective (Prod.mk.inj h).1)
  have hP : P.card = X.card * Y.card := by
    rw [card_image_of_injective _ coords_injective, card_product]
  have hF : F.card = L.card := card_image_of_injective _ hinj
  have hst := hb P F (by
    intro l hl
    obtain ⟨l, _, rfl⟩ := mem_image.mp hl
    refine ⟨p₀ l, p₁ l, ?_, rfl⟩
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    norm_num [p₀, p₁, pts, coords] at this)
  rw [hP, hF, Nat.cast_mul, ← Real.mul_rpow (by positivity) (by positivity)] at hst
  let a : ℝ := X.card
  let b : ℝ := Y.card
  let c : ℝ := L.card
  have ha : 0 ≤ a := by positivity
  have hb' : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  let D := (a * b * c) ^ (2 / 3 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hst' : (I.card : ℝ) ≤ C * (D + a * b + c) :=
    (Nat.cast_le.mpr hI).trans hst
  have hx : I.card ≤ L.card * X.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun lp : (ℝ × ℝ) × (ℝ × ℝ) => (lp.1, lp.2.1))
      (fun lp h => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,
        (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).1⟩) ?_
    intro lp hp lq hq h
    rcases Prod.mk.inj h with ⟨hl, hn⟩
    exact Prod.ext hl (Prod.ext hn (by
      have hp' : onLine lp.1 lp.2 := (mem_filter.mp hp).2
      have hq' : onLine lq.1 lq.2 := (mem_filter.mp hq).2
      unfold onLine at hp' hq'
      rw [hp', hq', hl, hn]))
  have hy : I.card ≤ L.card * Y.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun lp : (ℝ × ℝ) × (ℝ × ℝ) => (lp.1, lp.2.2))
      (fun lp h => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,
        (mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).2⟩) ?_
    intro lp hp lq hq h
    rcases Prod.mk.inj h with ⟨hl, hn⟩
    have hp' : onLine lp.1 lp.2 := (mem_filter.mp hp).2
    have hq' : onLine lq.1 lq.2 := (mem_filter.mp hq).2
    unfold onLine at hp' hq'
    rw [hl, hn, hq'] at hp'
    exact Prod.ext hl (Prod.ext
      (mul_left_cancel₀ (hL _ (mem_product.mp (mem_filter.mp hq).1).1)
        (add_right_cancel hp'.symm)) hn)
  have hcube : D ^ 3 = (a * b * c) ^ 2 := by
    dsimp only [D]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  change (I.card : ℝ) ≤ (2 * C + 1) * (D + c)
  by_cases h : a * b ≤ c ^ 2
  · have h' : a * b ≤ D := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hD
      rw [hcube]
      calc
        _ = (a * b) ^ 2 * (a * b) := by ring
        _ ≤ (a * b) ^ 2 * c ^ 2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ C * (D + D + c) := hst'.trans (by gcongr)
      _ ≤ _ := by nlinarith only [hC, hD, hc, mul_nonneg hC.le hc]
  · let u := min a b
    have hu : 0 ≤ u := le_min ha hb'
    have hcu : (I.card : ℝ) ≤ c * u := by
      dsimp only [u]
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        dsimp only [a, c]
        exact_mod_cast hx
      · rw [min_eq_right h]
        dsimp only [b, c]
        exact_mod_cast hy
    have hsq : u ^ 2 ≤ a * b := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hu ha
    have hcu' : u * c ≤ a * b := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg ha hb')
      rw [mul_pow]
      have hh : u ^ 2 * c ^ 2 ≤ (a * b) * (a * b) :=
        mul_le_mul hsq (le_of_not_ge h) (sq_nonneg _) (mul_nonneg ha hb')
      simpa only [sq (a * b)] using hh
    have hmain : c * u ≤ D := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hD
      rw [hcube]
      calc
        _ = u ^ 2 * (u * c) * c ^ 2 := by ring
        _ ≤ (a * b) * (a * b) * c ^ 2 := by gcongr
        _ = _ := by ring
    refine hcu.trans (hmain.trans ?_)
    nlinarith only [hD, hc, mul_nonneg hC.le hD, mul_nonneg hC.le hc]

private lemma cube_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

open Classical in
private lemma incidence_large {K : ℝ} (hK : 0 ≤ K)
    (hgrid : GridBound K)
    (X Y : Finset ℝ) (L : Finset (ℝ × ℝ)) (hL : ∀ l ∈ L, l.1 ≠ 0)
    (hcard : (L.card : ℝ) ≤ ((X.card : ℝ) * Y.card) ^ 2) :
    ((incidences X Y L).card : ℝ) ≤
      (2 * K) * (((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ)) := by
  have h₁ : (L.card : ℝ) ≤ ((X.card : ℝ) * Y.card * L.card) ^ (2 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [cube_rpow_two_thirds (by positivity), mul_pow]
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  refine (hgrid X Y L hL).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hK]

open Classical in
private lemma common_neighbors (B P : Finset ℝ) {x y : ℝ}
    (hx : x ∈ richPart B P) (hy : y ∈ richPart B P) :
    B.card ≤ 2 * (neighbors B P x ∩ neighbors B P y).card := by
  have h := card_union_add_card_inter (neighbors B P x) (neighbors B P y)
  have hh : (neighbors B P x ∪ neighbors B P y).card ≤ B.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hx' : 3 * B.card ≤ 4 * (neighbors B P x).card := (mem_filter.mp hx).2
  have hy' : 3 * B.card ≤ 4 * (neighbors B P y).card := (mem_filter.mp hy).2
  omega

-- Adding a common neighbor to both entries preserves their difference and puts both in P.
-- Cauchy–Schwarz bounds the loss from triples producing the same pair.
open Classical in
private lemma popular_diff_lower (B P D : Finset ℝ) :
    ((B.card : ℝ) * ∑ d ∈ D, dif (richPart B P) (richPart B P) d) ^ 2 ≤
      4 * energy B B 3 * (∑ d ∈ D, dif P P d) := by
  let R := richPart B P
  let U := (R ×ˢ R).filter fun x => x.1 - x.2 ∈ D
  let Y := (P ×ˢ P).filter fun x => x.1 - x.2 ∈ D
  let F := (U ×ˢ B).filter fun x => x.1.1 + x.2 ∈ P ∧ x.1.2 + x.2 ∈ P
  let f (x : (ℝ × ℝ) × ℝ) := (x.1.1 + x.2, x.1.2 + x.2)
  have hf : ∀ x ∈ F, f x ∈ Y := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr hx₂, ?_⟩
    have h := (mem_filter.mp (mem_product.mp hx₁).1).2
    convert h using 1
    dsimp [f]
    ring
  have hlower : B.card * U.card ≤ 2 * F.card := by
    dsimp only [F]
    rw [card_slice U B (fun x b => x.1 + b ∈ P ∧ x.2 + b ∈ P), mul_sum]
    calc
      _ = ∑ _x ∈ U, B.card := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum fun x hx => ?_
        have hr := mem_product.mp (mem_filter.mp hx).1
        have he : B.filter (fun b => x.1 + b ∈ P ∧ x.2 + b ∈ P) =
            neighbors B P x.1 ∩ neighbors B P x.2 := by
          ext b
          simp [neighbors, and_assoc, and_left_comm]
        rw [he]
        exact common_neighbors B P hr.1 hr.2
  let T := (F ×ˢ F).filter fun xy => f xy.1 = f xy.2
  let dPairs (d : ℝ) := fiber (B ×ˢ B) (fun p => p.1 - p.2) d
  let Z := (B - B).sigma fun d => dPairs d ×ˢ dPairs d ×ˢ dPairs d
  have hZ : (Z.card : ℝ) = energy B B 3 := by
    simp [Z, dPairs, card_sigma, card_product, energy, moment, dif, weight,
      pow_succ, mul_assoc]
  have hT : T.card ≤ Z.card := by
    let g (xy : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
        (d : ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨xy.1.1.1 - xy.2.1.1, (xy.1.1.1, xy.2.1.1),
        (xy.1.1.2, xy.2.1.2), (xy.2.2, xy.1.2)⟩
    refine card_le_card_of_injOn g ?_ ?_
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩ hx
      have hmem : a ∈ R ∧ b ∈ R ∧ c ∈ B ∧ a' ∈ R ∧ b' ∈ R ∧ c' ∈ B := by
        simp only [Finset.mem_coe, T, F, U, mem_filter, mem_product] at hx
        tauto
      obtain ⟨ha, hb, hc, ha', hb', hc'⟩ := hmem
      have heq : (a + c, b + c) = (a' + c', b' + c') := (mem_filter.mp hx).2
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
      have hsub : R ⊆ B := filter_subset _ _
      simp only [Finset.mem_coe, g, Z, dPairs, fiber, mem_sigma, mem_product, mem_filter]
      exact ⟨sub_mem_sub (hsub ha) (hsub ha'), ⟨⟨hsub ha, hsub ha'⟩, trivial⟩,
        ⟨⟨hsub hb, hsub hb'⟩, by linarith only [h₁, h₂]⟩,
        ⟨⟨hc', hc⟩, by linarith only [h₁]⟩⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩ _
        ⟨⟨⟨x, y⟩, z⟩, ⟨⟨x', y'⟩, z'⟩⟩ _ h
      have hp := congrArg Sigma.snd h
      simp only [g, Prod.mk.injEq] at hp ⊢
      tauto
  have hF : (F.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * energy B B 3 := by
    have h : (F.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * T.card := by
      exact_mod_cast card_image_cauchy F Y f hf
    exact h.trans (by rw [← hZ]; gcongr)
  have hY : (Y.card : ℝ) = ∑ d ∈ D, dif P P d := by
    rw [← sum_fibers (P ×ˢ P) D (fun x => x.1 - x.2), Nat.cast_sum]
    rfl
  have hU : (U.card : ℝ) = ∑ d ∈ D, dif R R d := by
    rw [← sum_fibers (R ×ˢ R) D (fun x => x.1 - x.2), Nat.cast_sum]
    rfl
  rw [← hU, ← hY]
  have h : (B.card : ℝ) * U.card ≤ 2 * F.card := by exact_mod_cast hlower
  calc
    _ ≤ (2 * (F.card : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ = 4 * (F.card : ℝ) ^ 2 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hF (by norm_num : 0 ≤ (4 : ℝ))]

-- For the reverse bound, expand the first popular sum into its many representations.
open Classical in
private lemma popular_diff_upper (B D : Finset ℝ) (L : ℝ) (hL : 0 ≤ L) :
    (B.card : ℝ) ^ 2 * (∑ d ∈ D, dif (popular B L) (popular B L) d) ≤
      L * ((B + B).card : ℝ) *
        ((energy B D (3 / 2)) ^ (2 / 3 : ℝ) * (energy (popular B L) B 3) ^ (1 / 3 : ℝ)) := by
  let P := popular B L
  let Y := (P ×ˢ P).filter fun x => x.1 - x.2 ∈ D
  let T := Y.sigma fun x => fiber (B ×ˢ B) (fun b => b.1 + b.2) x.1
  have hY : (Y.card : ℝ) = ∑ d ∈ D, dif P P d := by
    rw [← sum_fibers (P ×ˢ P) D (fun p => p.1 - p.2), Nat.cast_sum]
    rfl
  have hT : (T.card : ℝ) = ∑ p ∈ Y, supAdd B B p.1 := by simp [T, card_sigma, supAdd, weight]
  have hW : (B.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ L * ((B + B).card : ℝ) * T.card := by
    rw [hT, mul_sum]
    exact (by
      simpa [mul_comm] using
        (sum_le_sum (s := Y) (fun p hp =>
          ((mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2 :
            (B.card : ℝ) ^ 2 ≤ L * ((B + B).card : ℝ) * supAdd B B p.1))))
  let Z := (B - D) ∪ (P - B)
  let K := Z.sigma fun z => fiber (B ×ˢ D) (fun p => p.1 - p.2) z ×ˢ
    fiber (P ×ˢ B) (fun p => p.1 - p.2) z
  have hTK : T.card ≤ K.card := by
    let f (a : (p : ℝ × ℝ) × (ℝ × ℝ)) : (z : ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨a.1.2 - a.2.2, (a.2.1, a.1.1 - a.1.2), (a.1.2, a.2.2)⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨r, s⟩, a, b⟩ hp
      simp only [Finset.mem_coe, T, Y, mem_sigma, fiber, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨hr, hs⟩, hD⟩, ⟨⟨ha, hb⟩, he⟩⟩ := hp
      simp only [Finset.mem_coe, f, K, mem_sigma, mem_product, fiber, mem_filter]
      exact ⟨mem_union_right _ (sub_mem_sub hs hb), ⟨⟨ha, hD⟩, by linarith only [he]⟩,
        ⟨⟨hs, hb⟩, trivial⟩⟩
    · rintro ⟨⟨r, s⟩, a, b⟩ _ ⟨⟨x, y⟩, c, d⟩ _ h
      have hp := congrArg Sigma.snd h
      simp only [f, Prod.mk.injEq] at hp
      rcases hp with ⟨⟨rfl, hd⟩, rfl, rfl⟩
      exact congrArg (fun p => (⟨(p, s), a, b⟩ : (l : ℝ × ℝ) × (ℝ × ℝ)))
        (sub_left_inj.mp hd)
  have hK : (K.card : ℝ) = ∑ z ∈ Z, dif B D z * dif P B z := by
    simp [K, card_sigma, card_product, dif, weight]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Z) (f := dif B D) (g := dif P B)
    (p := 3 / 2) (q := 3) (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun z _ => dif_nonneg _ _ z) (fun z _ => dif_nonneg _ _ z)
  rw [← hY]
  refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Nat.cast_le.mpr hTK).trans ?_
  rw [hK, energy_on _ _ Z (by norm_num : 0 < (3 : ℝ) / 2) subset_union_left,
    energy_on _ _ Z (by norm_num : (0 : ℝ) < 3) subset_union_right]
  have he : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  simpa only [moment, he] using hH

private lemma energy_nonneg (A B : Finset ℝ) (p : ℝ) : 0 ≤ energy A B p :=
  sum_nonneg fun x _ => Real.rpow_nonneg (dif_nonneg A B x) _

private lemma energy_pos (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (p : ℝ) :
    0 < energy A B p := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have ht : 0 < dif A B (a - b) := by
    rw [weight_dif_eq]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, by simpa using ha⟩⟩)
  exact sum_pos' (fun x _ => Real.rpow_nonneg (dif_nonneg A B x) _)
    ⟨a - b, sub_mem_sub ha hb, Real.rpow_pos_of_pos ht _⟩

private lemma energy_interpolate (A B : Finset ℝ) {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (ht' : t < 1) :
    energy A B (t * p + (1 - t) * q) ≤
      (energy A B p) ^ t * (energy A B q) ^ (1 - t) :=
  moment_interpolate (A - B) (dif A B) (fun x _ => dif_nonneg A B x) ht ht' hp hq

open Classical in
private lemma popular_convolution_pointwise (B : Finset ℝ) (L : ℝ) (hL : 0 ≤ L) (x : ℝ) :
    (B.card : ℝ) ^ 2 * dif (popular B L) B x ≤
      L * ((B + B).card : ℝ) * ∑ d ∈ B - B with x + d ∈ B, dif B B d := by
  let P := popular B L
  let S := fiber (P ×ˢ B) (fun s => s.1 - s.2) x
  let T := S.sigma fun s => fiber (B ×ˢ B) (fun b => b.1 + b.2) s.1
  have hT : (T.card : ℝ) = ∑ s ∈ S, supAdd B B s.1 := by simp [T, card_sigma, supAdd, weight]
  have hW : (B.card : ℝ) ^ 2 * (S.card : ℝ) ≤ L * ((B + B).card : ℝ) * T.card := by
    rw [hT, mul_sum]
    have h := sum_le_sum (s := S) (fun p hp =>
      ((mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2 :
        (B.card : ℝ) ^ 2 ≤ L * ((B + B).card : ℝ) * supAdd B B p.1))
    simpa [mul_comm] using h
  let D := (B - B).filter fun d => x + d ∈ B
  let U := D.sigma fun d => fiber (B ×ˢ B) (fun p => p.1 - p.2) d
  have hU : (U.card : ℝ) = ∑ d ∈ D, dif B B d := by simp [U, card_sigma, dif, weight]
  have hTU : T.card ≤ U.card := by
    let f (a : (s : ℝ × ℝ) × (ℝ × ℝ)) : (d : ℝ) × (ℝ × ℝ) :=
      ⟨a.1.2 - a.2.2, a.1.2, a.2.2⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨s, c⟩, a, b⟩ hp
      simp only [Finset.mem_coe, T, S, mem_sigma, fiber, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨_, hc⟩, h₁⟩, ⟨⟨ha, hb⟩, h₂⟩⟩ := hp
      simp only [Finset.mem_coe, f, U, D, mem_sigma, fiber, mem_filter, mem_product]
      exact ⟨⟨sub_mem_sub hc hb, (by linarith only [h₁, h₂] : x + (c - b) = a) ▸ ha⟩,
        ⟨hc, hb⟩, trivial⟩
    · rintro ⟨⟨s, c⟩, a, b⟩ hp ⟨⟨s', c'⟩, a', b'⟩ hq h
      have hp' := congrArg Sigma.snd h
      simp only [f, Prod.mk.injEq] at hp'
      obtain ⟨rfl, rfl⟩ := hp'
      simp only [Finset.mem_coe, T, S, mem_sigma, fiber, mem_filter, mem_product] at hp hq
      have hs : s = s' := by linarith only [hp.1.2, hq.1.2]
      have ha : a = a' := by linarith only [hp.2.2, hq.2.2, hs]
      subst s'
      subst a'
      rfl
  rw [← hU]
  exact hW.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hTU) (by positivity))

-- Decompose the differences of B into dyadic classes and apply the cubic bound to each.
open Classical in
private lemma popular_cubic_bound (B : Finset ℝ) (hB : B.Nonempty) {L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hB₃ : ∀ D : Finset ℝ, (energy B D 3) ^ (1 / 3 : ℝ) ≤
      K * (D.card : ℝ) ^ (2 / 3 : ℝ)) :
    (energy (popular B L) B 3) ^ (1 / 3 : ℝ) ≤
      (L * ((B + B).card : ℝ) / (B.card : ℝ) ^ 2) * (2 * bins B.card * K) *
        (energy B B (3 / 2)) ^ (2 / 3 : ℝ) := by
  let P := popular B L
  let Z := P - B
  let W := bins B.card
  let f (d : ℝ) := (fiber (B ×ˢ B) (fun p => p.1 - p.2) d).card
  let D (i : ℕ) := band (B - B) f i
  let k (i : ℕ) : ℝ := (2 : ℝ) ^ i
  let C := L * ((B + B).card : ℝ) / (B.card : ℝ) ^ 2
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 < (B.card : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hB.card_pos) _
  have hf (d) (hd : d ∈ B - B) : 0 < f d ∧ f d ≤ B.card := by
    refine ⟨?_, dif_le_card _ _ _⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
  have hpoint (x : ℝ) : dif P B x ≤ C * ∑ i ∈ range W, (2 * k i) * dif B (D i) x := by
    have h := popular_convolution_pointwise B L hL x
    rw [sum_filter, ← sum_bands (B - B) f B.card (fun d hd => (hf d hd).2)] at h
    have h' : (∑ i ∈ range W, ∑ d ∈ D i, if x + d ∈ B then dif B B d else 0) ≤
        ∑ i ∈ range W, (2 * k i) * dif B (D i) x := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, weight_dif_eq, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun d hd => ?_
      have hm := (mem_filter.mp hd).1
      change (f d : ℝ) ≤ 2 * (2 : ℝ) ^ i
      exact_mod_cast (band_bounds hm (hf _ (mem_filter.mp hm).1).1).2.le
    dsimp only [C]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).mpr
    calc
      _ = (B.card : ℝ) ^ 2 * dif P B x := mul_comm _ _
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hnorm :
      (energy P B 3) ^ (1 / 3 : ℝ) ≤
        C * ∑ i ∈ range W, (2 * k i) * (energy B (D i) 3) ^ (1 / 3 : ℝ) := by
    let V := Z ∪ (range W).biUnion (fun i => B - D i)
    have hv (i) (hi : i ∈ range W) : B - D i ⊆ V :=
      fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hx⟩)
    let g (i : ℕ) (x : ℝ) := (2 * k i) * dif B (D i) x
    have hg (i : ℕ) (_ : i ∈ range W) (x : ℝ) (_ : x ∈ V) : 0 ≤ g i x :=
      mul_nonneg (by dsimp [k]; positivity) (dif_nonneg _ _ _)
    have scale (a : ℝ) (ha : 0 ≤ a) (u : ℝ → ℝ) (hu : ∀ x ∈ V, 0 ≤ u x) :
        (moment V (fun x => a * u x) 3) ^ (1 / 3 : ℝ) =
          a * (moment V u 3) ^ (1 / 3 : ℝ) := by
      have hh : moment V (fun x => a * u x) 3 = a ^ (3 : ℝ) * moment V u 3 := by
        rw [moment, moment, mul_sum]
        exact sum_congr rfl fun x hx => Real.mul_rpow ha (hu x hx)
      have hn : 0 ≤ moment V u 3 := sum_nonneg fun x hx => Real.rpow_nonneg (hu x hx) _
      rw [hh, Real.mul_rpow (Real.rpow_nonneg ha _) hn, ← Real.rpow_mul ha]
      norm_num
    rw [energy_on P B V (by norm_num : (0 : ℝ) < 3) subset_union_left]
    calc
      _ ≤ (moment V (fun x => C * ∑ i ∈ range W, g i x) 3) ^ (1 / 3 : ℝ) := by
        refine Real.rpow_le_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (dif_nonneg _ _ _) _)
          (sum_le_sum fun x _ => Real.rpow_le_rpow (dif_nonneg _ _ _) (hpoint x) (by norm_num))
          (by norm_num)
      _ = C * (moment V (fun x => ∑ i ∈ range W, g i x) 3) ^ (1 / 3 : ℝ) :=
        scale C hc _ (fun x hx => sum_nonneg fun i hi => hg _ hi _ hx)
      _ ≤ C * ∑ i ∈ range W, (moment V (g i) 3) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_sum _ _ g hg) hc
      _ = _ := by
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [energy_on B (D i) V (by norm_num : (0 : ℝ) < 3) (hv i hi)]
        exact scale (2 * k i) (by dsimp [k]; positivity) _ (fun x _ => dif_nonneg _ _ x)
  have hlevel (i : ℕ) : k i * ((D i).card : ℝ) ^ (2 / 3 : ℝ) ≤
      (energy B B (3 / 2)) ^ (2 / 3 : ℝ) := by
    have hh : (D i).card * (k i) ^ (3 / 2 : ℝ) ≤ energy B B (3 / 2) := calc
      _ = ∑ _d ∈ D i, (k i) ^ (3 / 2 : ℝ) := by simp
      _ ≤ ∑ d ∈ D i, dif B B d ^ (3 / 2 : ℝ) := by
        refine sum_le_sum fun d hd => Real.rpow_le_rpow (by dsimp [k]; positivity) ?_ (by norm_num)
        change (2 : ℝ) ^ i ≤ (f d : ℝ)
        exact_mod_cast (band_bounds hd (hf _ (mem_filter.mp hd).1).1).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ =>
        Real.rpow_nonneg (dif_nonneg _ _ _) _
    have hh' := Real.rpow_le_rpow (by dsimp [k]; positivity) hh (by norm_num : 0 ≤ (2 : ℝ) / 3)
    rw [Real.mul_rpow (by positivity) (by dsimp [k]; positivity),
      ← Real.rpow_mul (by dsimp [k]; positivity)] at hh'
    simpa [mul_comm] using hh'
  refine hnorm.trans ?_
  rw [mul_assoc]
  change C * _ ≤ C * _
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ _i ∈ range W, (2 * K) * (energy B B (3 / 2)) ^ (2 / 3 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ (2 * k i) * (K * ((D i).card : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hB₃ _) (by dsimp [k]; positivity)
        _ = (2 * K) * (k i * ((D i).card : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlevel i) (by positivity)
    _ = _ := by simp [W]; ring

-- If u / a = x / p and u - b = d, then (x, b) lies on the line of slope a / p
-- and intercept -d. This turns the two multiplicities into an incidence count.
open Classical in
private lemma quotient_incidence {K : ℝ} (hK : 0 ≤ K) (hgrid : GridBound K)
    (P U B D : Finset ℝ) (hD : D ⊆ U - B)
    (hUP : U.card ≤ P.card) (hP : ∀ z ∈ P, z ≠ 0) {a t k : ℝ} (ha : a ≠ 0)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (hrep : ∀ u ∈ U, t ≤ ((quoSet P (u / a)).card : ℝ))
    (hdif : ∀ d ∈ D, k ≤ dif U B d) :
    (t * k) ^ 3 * (D.card : ℝ) ≤ (2 * K) ^ 3 * (P.card : ℝ) ^ 4 * B.card ^ 2 := by
  let f (l : ℝ × ℝ) := (a / l.1, -l.2)
  let F := (P ×ˢ D).image f
  have hF : F.card = P.card * D.card := by
    rw [card_image_of_injOn, card_product]
    intro x hx y hy hh
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
    have hpx := hP _ (mem_product.mp hx).1
    have hpy := hP _ (mem_product.mp hy).1
    apply Prod.ext _ (neg_inj.mp h₂)
    have he := (div_eq_div_iff hpx hpy).mp h₁
    exact (mul_left_cancel₀ ha he).symm
  have hF₀ : ∀ l ∈ F, l.1 ≠ 0 := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    exact div_ne_zero ha (hP _ (mem_product.mp hx).1)
  have hDB : D.card ≤ U.card * B.card := by
    refine (card_le_card hD).trans ?_
    rw [← card_product]
    have hd : U - B = (U ×ˢ B).image (fun u => u.1 - u.2) := by
      ext x
      simp only [Finset.mem_sub, mem_image, Prod.exists, mem_product]
      tauto
    rw [hd]
    exact card_image_le
  have hFcard : (F.card : ℝ) ≤ ((P.card : ℝ) * B.card) ^ 2 := by
    have hb' : B.card ≤ B.card ^ 2 := Nat.le_self_pow (n := 2) (by decide) _
    rw [hF, Nat.cast_mul, mul_pow]
    have hDB' : (D.card : ℝ) ≤ P.card * B.card :=
      by exact_mod_cast hDB.trans (Nat.mul_le_mul_right _ hUP)
    calc
      _ ≤ (P.card : ℝ) * (P.card * B.card) := by gcongr
      _ = (P.card : ℝ) ^ 2 * B.card := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hb'
  let Bf (d : ℝ) := fiber (U ×ˢ B) (fun p => p.1 - p.2) d
  let S := D.sigma fun d => (Bf d).sigma fun p => quoSet P (p.1 / a)
  have hS : (S.card : ℝ) = ∑ d ∈ D, ∑ p ∈ Bf d, ((quoSet P (p.1 / a)).card : ℝ) := by
    simp [S, card_sigma]
  have hslow : t * k * (D.card : ℝ) ≤ S.card := by
    rw [hS]
    calc
      _ = ∑ _d ∈ D, t * k := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun d hd => ?_
        calc
          _ ≤ t * ((Bf d).card : ℝ) := mul_le_mul_of_nonneg_left (hdif _ hd) ht
          _ = ∑ _p ∈ Bf d, t := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun p hp =>
            hrep _ (mem_product.mp (mem_filter.mp hp).1).1
  have hSI : S.card ≤ (incidences P B F).card := by
    let g (z : (d : ℝ) × ((p : ℝ × ℝ) × ℝ)) :=
      (f (z.2.2, z.1), (z.2.1.1 / a * z.2.2, z.2.1.2))
    refine card_le_card_of_injOn g ?_ ?_
    · rintro ⟨d, ⟨⟨u, b⟩, p⟩⟩ hz
      simp only [Finset.mem_coe, S, Bf, quoSet, fiber, mem_sigma, mem_filter, mem_product] at hz
      obtain ⟨hd, ⟨⟨_, hb⟩, he⟩, hp, hp'⟩ := hz
      change (f (p, d), (u / a * p, b)) ∈ incidences P B F
      rw [incidences]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f
        (mem_product.mpr ⟨hp, hd⟩), mem_product.mpr ⟨hp', hb⟩⟩, ?_⟩
      change b = a / p * (u / a * p) + -d
      have hmul : a / p * (u / a * p) = u := by field_simp [ha, hP _ hp]
      rw [hmul]
      linarith only [he]
    · rintro ⟨d, ⟨⟨u, b⟩, p⟩⟩ hz ⟨d', ⟨⟨u', b'⟩, p'⟩⟩ hz' h
      simp only [Finset.mem_coe, S, Bf, quoSet, fiber, mem_sigma, mem_filter, mem_product] at hz hz'
      have h' : (a / p = a / p' ∧ -d = -d') ∧
          (u / a * p = u' / a * p' ∧ b = b') := by
        simpa only [g, f, Prod.mk.injEq] using h
      obtain ⟨⟨hp, hd⟩, _, hb⟩ := h'
      have he := (div_eq_div_iff (hP _ hz.2.2.1) (hP _ hz'.2.2.1)).mp hp
      have hp' := (mul_left_cancel₀ ha he).symm
      have hd' := neg_inj.mp hd
      have hu : u = u' := by linarith only [hz.2.1.2, hz'.2.1.2, hb, hd']
      subst d'
      subst u'
      subst b'
      subst p'
      rfl
  by_cases hD₀ : D = ∅
  · rw [hD₀, card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hdn : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hD₀))
  have hi := (hslow.trans (Nat.cast_le.mpr hSI)).trans
    (incidence_large hK hgrid P B F hF₀ hFcard)
  rw [hF, Nat.cast_mul] at hi
  have hcub := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hk) hdn.le) hi 3
  rw [mul_pow (t * k), mul_pow (2 * K), cube_rpow_two_thirds (by positivity)] at hcub
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hdn)).mp
  convert hcub using 1 <;> ring

private lemma energy_quotient_bound {K : ℝ} (hK : 0 ≤ K) (hgrid : GridBound K)
    (P U B : Finset ℝ) (hUP : U.card ≤ P.card) (hP : ∀ z ∈ P, z ≠ 0)
    {a t : ℝ} (ha : a ≠ 0) (ht : 0 ≤ t)
    (hrep : ∀ u ∈ U, t ≤ ((quoSet P (u / a)).card : ℝ)) :
    t ^ 3 * energy U B 3 ≤
      8 * bins U.card * (2 * K) ^ 3 * (P.card : ℝ) ^ 4 * B.card ^ 2 := by
  classical
  let S := U - B
  let f (z : ℝ) := (fiber (U ×ˢ B) (fun p => p.1 - p.2) z).card
  have hf (z) (hz : z ∈ S) : 0 < f z ∧ f z ≤ U.card := by
    refine ⟨?_, dif_le_card _ _ _⟩
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_sub.mp hz
    exact card_pos.mpr ⟨(u, b), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hb⟩, rfl⟩⟩
  obtain ⟨i, _, hi⟩ := exists_band S f U.card hf (by norm_num : (0 : ℝ) ≤ 3)
  let D := band S f i
  let k := (2 : ℝ) ^ i
  have hid : energy U B 3 ≤ bins U.card * (2 * k) ^ (3 : ℕ) * D.card := by
    simpa only [energy, moment, dif, weight, Real.rpow_ofNat] using hi
  have hval := quotient_incidence hK hgrid P U B D (filter_subset _ _) hUP hP ha ht
    (by dsimp [k]; positivity : 0 ≤ k) (k := k) hrep
    (fun d hd => by
      change (2 : ℝ) ^ i ≤ (f d : ℝ)
      exact_mod_cast (band_bounds hd (hf _ (mem_filter.mp hd).1).1).1)
  calc
    _ ≤ t ^ 3 * (bins U.card * (2 * k) ^ (3 : ℕ) * D.card) :=
      mul_le_mul_of_nonneg_left hid (pow_nonneg ht _)
    _ = (8 * bins U.card) * ((t * k) ^ 3 * D.card) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hval
        (by positivity : 0 ≤ (8 * bins U.card : ℝ))

-- Secants of the grid W × W encode ratios of nonzero differences of W.
open Classical in
private def edges (W : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun pq => pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2

private def gradient (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1)

private def secantLine (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (gradient pq, pq.1.2 - gradient pq * pq.1.1)

open Classical in
private def sectionPoints (W : Finset ℝ) (l : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  (W ×ˢ W).filter (onLine l)

open Classical in
private lemma edge_endpoints (W : Finset ℝ) {pq : (ℝ × ℝ) × (ℝ × ℝ)} (hpq : pq ∈ edges W) :
    pq ∈ sectionPoints W (secantLine pq) ×ˢ sectionPoints W (secantLine pq) := by
  obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hpq).1
  obtain ⟨hx, hy⟩ := (mem_filter.mp hpq).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨hp, ?_⟩, mem_filter.mpr ⟨hq, ?_⟩⟩
  · unfold onLine secantLine
    dsimp only
    ring
  · unfold onLine secantLine gradient
    dsimp only
    field_simp [sub_ne_zero.mpr hx.symm]
    ring

open Classical in
private lemma secants_cubic {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K) (W : Finset ℝ) :
    ∑ l ∈ (edges W).image secantLine, ((sectionPoints W l).card : ℝ) ^ 3 ≤
      8 * bins W.card * (2 * K) ^ 3 * (W.card : ℝ) ^ 4 := by
  let S := (edges W).image secantLine
  let f (l : ℝ × ℝ) := (sectionPoints W l).card
  have hf (l) (hl : l ∈ S) : 0 < f l ∧ f l ≤ W.card := by
    constructor
    · obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hl
      exact card_pos.mpr ⟨pq.1, (mem_product.mp (edge_endpoints W hpq)).1⟩
    · refine card_le_card_of_injOn Prod.fst
        (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) ?_
      intro p hp q hq h
      exact Prod.ext h (by
        have hp' : onLine l p := (mem_filter.mp hp).2
        have hq' : onLine l q := (mem_filter.mp hq).2
        unfold onLine at hp' hq'
        rw [hp', hq', h])
  obtain ⟨i, _, hi⟩ := exists_band S f W.card hf (by norm_num : (0 : ℝ) ≤ 3)
  let D := band S f i
  let k := (2 : ℝ) ^ i
  let w : ℝ := W.card
  let d : ℝ := D.card
  have hpos : 0 < k := by dsimp [k]; positivity
  have hw : 0 ≤ w := by positivity
  have hd : 0 ≤ d := by positivity
  have hi' : ∑ l ∈ S, (f l : ℝ) ^ (3 : ℕ) ≤ bins W.card * (2 * k) ^ (3 : ℕ) * d := by
    simpa only [Real.rpow_ofNat] using hi
  have hcount : (incidences W W D).card = ∑ l ∈ D, f l := by
    exact card_slice D (W ×ˢ W) onLine
  have hL : ∀ l ∈ D, l.1 ≠ 0 := by
    intro l hl
    obtain ⟨pq, hp, rfl⟩ := mem_image.mp ((mem_filter.mp hl).1)
    obtain ⟨hx, hy⟩ := (mem_filter.mp hp).2
    exact div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
  have hcount' : k * d ≤ ((incidences W W D).card : ℝ) := by
    rw [hcount, Nat.cast_sum]
    calc
      _ = ∑ _l ∈ D, k := by simp [d, mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun l hl => ?_
        change (2 : ℝ) ^ i ≤ (f l : ℝ)
        exact_mod_cast (band_bounds hl (hf _ (mem_filter.mp hl).1).1).1
  have hbound : k ^ 3 * d ≤ (2 * K) ^ 3 * w ^ 4 := by
    rcases le_or_gt k (2 * K) with hk | hk
    · have hD : D.card ≤ W.card ^ 4 := by
        calc
          _ ≤ S.card := card_le_card (filter_subset _ _)
          _ ≤ (edges W).card := card_image_le
          _ ≤ (((W ×ˢ W) ×ˢ (W ×ˢ W))).card := card_le_card (filter_subset _ _)
          _ = _ := by simp only [card_product]; ring
      have hD' : d ≤ w ^ 4 := by dsimp [d, w]; exact_mod_cast hD
      gcongr
    · by_cases hdz : d = 0
      · rw [hdz, mul_zero]
        exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hw _)
      have hdpos := hd.lt_of_ne (Ne.symm hdz)
      let v := (w * w * d) ^ (2 / 3 : ℝ)
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hupper : k * d ≤ K * (v + d) := hcount'.trans (hgrid W W D hL)
      have hhalf : k * d ≤ 2 * K * v := by
        have ht := mul_le_mul_of_nonneg_right hk.le hd
        linarith only [hupper, ht]
      have hpow := pow_le_pow_left₀ (mul_nonneg hpos.le hd) hhalf 3
      rw [mul_pow, mul_pow, cube_rpow_two_thirds (by positivity : 0 ≤ w * w * d)] at hpow
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hdpos)).mp
      convert hpow using 1 <;> ring
  calc
    _ ≤ _ := hi'
    _ = (8 * bins W.card) * (k ^ 3 * d) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (8 * bins W.card : ℝ))
      simpa only [w, mul_assoc] using hh

open Classical in
private lemma slope_counts {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K) (W S : Finset ℝ) :
    ∑ r ∈ S, weight (edges W) gradient r ^ (2 : ℕ) ≤
      8 * bins W.card * (2 * K) ^ 3 * (W.card : ℝ) ^ 6 := by
  let L := (edges W).image secantLine
  let steps (r : ℝ) := L.filter (fun l => l.1 = r)
  let f (l : ℝ × ℝ) : ℝ := (sectionPoints W l).card
  have hcard (r : ℝ) : weight (edges W) gradient r ≤ ∑ l ∈ steps r, f l ^ (2 : ℕ) := by
    let T := fiber (edges W) gradient r
    have ht := sum_fibers_eq T (steps r) secantLine (fun pq hpq =>
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hpq).1, (mem_filter.mp hpq).2⟩)
    change (T.card : ℝ) ≤ _
    rw [← ht, Nat.cast_sum]
    refine sum_le_sum fun l _ => ?_
    have hsub : fiber T secantLine l ⊆ sectionPoints W l ×ˢ sectionPoints W l := by
      intro pq hpq
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hpq
      have he : secantLine pq = l := h₂
      rw [← he]
      exact edge_endpoints W (mem_filter.mp h₁).1
    have hs := card_le_card hsub
    rw [card_product, ← sq] at hs
    dsimp only [f]
    exact_mod_cast hs
  have hdisj (r : ℝ) : (↑(steps r) : Set (ℝ × ℝ)).PairwiseDisjoint (sectionPoints W) := by
    intro l hl k hk hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h₁ : onLine l p := (mem_filter.mp hp).2
    have h₂ : onLine k p := (mem_filter.mp hq).2
    have he : l.1 = k.1 := ((mem_filter.mp hl).2 : l.1 = r).trans (mem_filter.mp hk).2.symm
    exact hne (Prod.ext he (by unfold onLine at h₁ h₂; rw [he] at h₁; linarith))
  have hsum (r : ℝ) : (∑ l ∈ steps r, f l) ≤ (W.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, ← card_biUnion (hdisj r)]
    have hsub : (steps r).biUnion (sectionPoints W) ⊆ W ×ˢ W := by
      intro p hp
      obtain ⟨l, hl, hp⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hp).1
    have h := card_le_card hsub
    rw [card_product, ← sq] at h
    exact_mod_cast h
  have hcs (r : ℝ) : weight (edges W) gradient r ^ (2 : ℕ) ≤
      (W.card : ℝ) ^ 2 * ∑ l ∈ steps r, f l ^ (3 : ℕ) := by
    have h := sum_mul_sq_le_sq_mul_sq (steps r) (fun l => Real.sqrt (f l))
      (fun l => Real.sqrt (f l) * f l)
    have he (l : ℝ × ℝ) : Real.sqrt (f l) * (Real.sqrt (f l) * f l) = f l ^ (2 : ℕ) := by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      ring
    have hh (l : ℝ × ℝ) : (Real.sqrt (f l) * f l) ^ (2 : ℕ) = f l ^ (3 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hsq (l : ℝ × ℝ) : (Real.sqrt (f l)) ^ (2 : ℕ) = f l :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    simp_rw [he, hsq, hh] at h
    exact (pow_le_pow_left₀ (weight_nonneg _ _ _) (hcard r) _).trans
      (h.trans (mul_le_mul_of_nonneg_right (hsum r)
        (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)))
  calc
    _ ≤ ∑ r ∈ S, (W.card : ℝ) ^ 2 * ∑ l ∈ steps r, f l ^ (3 : ℕ) :=
      sum_le_sum fun r _ => hcs r
    _ = (W.card : ℝ) ^ 2 * ∑ l ∈ L with l.1 ∈ S, f l ^ (3 : ℕ) := by
      rw [← mul_sum, sum_fiberwise_eq_sum_filter]
    _ ≤ (W.card : ℝ) ^ 2 * ∑ l ∈ L, f l ^ (3 : ℕ) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
        (sq_nonneg _)
    _ ≤ (W.card : ℝ) ^ 2 * (8 * bins W.card * (2 * K) ^ 3 * (W.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (secants_cubic hK hgrid W) (sq_nonneg _)
    _ = _ := by ring

open Classical in
private lemma energy_mul_quotient (A B T : Finset ℝ) (hA : ∀ a ∈ A, a ≠ 0)
    (_hB : ∀ b ∈ B, b ≠ 0) (hT : A / A ⊆ T) :
    (A.mulEnergy B : ℝ) =
      ∑ r ∈ T, ((quoSet A r).card : ℝ) * (quoSet B r).card := by
  let C := T.sigma fun r => quoSet A r ×ˢ quoSet B r
  have hc : (C.card : ℝ) =
      ∑ r ∈ T, ((quoSet A r).card : ℝ) * (quoSet B r).card := by
    simp [C, card_sigma, card_product]
  rw [← hc]
  congr 1
  unfold Finset.mulEnergy
  let f (p : (ℝ × ℝ) × ℝ × ℝ) : (r : ℝ) × (ℝ × ℝ) := ⟨p.1.1 / p.1.2, p.1.2, p.2.1⟩
  let g (rb : (r : ℝ) × (ℝ × ℝ)) := ((rb.1 * rb.2.1, rb.2.1), rb.2.2, rb.1 * rb.2.2)
  refine card_bij' (fun p _ => f p) (fun r _ => g r) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, a'⟩, b, b'⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, h⟩ := hp
    have h₀ := hA _ ha'
    have h₁ : a / a' * a' = a := div_mul_cancel₀ a h₀
    have h₂ : a / a' * b = b' := by
      rw [div_mul_eq_mul_div, div_eq_iff h₀]
      rwa [mul_comm b' a']
    simp only [f, C, mem_sigma, quoSet, mem_filter, mem_product, h₁, h₂]
    exact ⟨hT (div_mem_div ha ha'), ⟨ha', ha⟩, hb, hb'⟩
  · rintro ⟨r, a, b⟩ h
    simp only [C, mem_sigma, quoSet, mem_filter, mem_product] at h
    obtain ⟨_, ⟨ha, hra⟩, hb, hrb⟩ := h
    simp only [g, mem_filter, mem_product]
    exact ⟨⟨⟨hra, ha⟩, hb, hrb⟩, by ring⟩
  · rintro ⟨⟨a, a'⟩, b, b'⟩ h
    simp only [mem_filter, mem_product] at h
    have ha' := hA _ h.1.1.2
    have he : a / a' * b = b' := by
      rw [div_mul_eq_mul_div, div_eq_iff ha', mul_comm b' a']
      exact h.2
    simp only [g, f, div_mul_cancel₀ _ ha', he]
  · rintro ⟨r, a, b⟩ h
    simp only [C, mem_sigma, quoSet, mem_filter, mem_product] at h
    simp only [g, f, mul_div_cancel_right₀ _ (hA _ h.2.1.1)]

open Classical in
private lemma mixed_mul_sq (A B : Finset ℝ) (hA : ∀ a ∈ A, a ≠ 0)
    (hB : ∀ b ∈ B, b ≠ 0) :
    (A.mulEnergy B : ℝ) ^ 2 ≤ (A.mulEnergy A : ℝ) * (B.mulEnergy B : ℝ) := by
  let T := A / A ∪ (B / B)
  rw [energy_mul_quotient A B T hA hB subset_union_left,
    energy_mul_quotient A A T hA hA subset_union_left,
    energy_mul_quotient B B T hB hB subset_union_right]
  simpa only [← sq] using sum_mul_sq_le_sq_mul_sq T
    (fun r => ((quoSet A r).card : ℝ)) (fun r => ((quoSet B r).card : ℝ))

open Classical in
private lemma slope_count_lower (W U : Finset ℝ) (hU : ∀ u ∈ U, u ≠ 0)
    {k : ℝ} (hk : 0 ≤ k) (hrich : ∀ u ∈ U, k ≤ dif W W u) (r : ℝ) :
    k ^ 2 * ((quoSet U r).card : ℝ) ≤ weight (edges W) gradient r := by
  let F (x : ℝ) := fiber (W ×ˢ W) (fun pq => pq.1 - pq.2) x
  let P := (quoSet U r).sigma fun a => F a ×ˢ F (r * a)
  have hc : (P.card : ℝ) = ∑ a ∈ quoSet U r, dif W W a * dif W W (r * a) := by
    simp [P, F, dif, weight, card_sigma, card_product]
  have hl : k ^ 2 * ((quoSet U r).card : ℝ) ≤ P.card := by
    rw [hc]
    calc
      _ = ∑ _a ∈ quoSet U r, k ^ 2 := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
        rw [sq]
        exact mul_le_mul (hrich _ h₁) (hrich _ h₂) hk (dif_nonneg _ _ _)
  refine hl.trans (Nat.cast_le.mpr ?_)
  let g (x : (a : ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    ((x.2.1.2, x.2.2.2), (x.2.1.1, x.2.2.1))
  refine card_le_card_of_injOn g ?_ ?_
  · rintro ⟨a, ⟨u, v⟩, x, y⟩ h
    simp only [Finset.mem_coe, P, F, fiber, mem_sigma, mem_product, quoSet, mem_filter] at h
    obtain ⟨⟨ha, hra⟩, ⟨⟨hu, hv⟩, he₁⟩, ⟨⟨hx, hy⟩, he₂⟩⟩ := h
    have he₁' : u - v = a := he₁
    have he₂' : x - y = r * a := he₂
    change ((v, y), (u, x)) ∈ fiber (edges W) gradient r
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hv, hy⟩, mem_product.mpr ⟨hu, hx⟩⟩, ?_, ?_⟩, ?_⟩
    · exact Ne.symm (sub_ne_zero.mp (he₁'.symm ▸ hU _ ha))
    · exact Ne.symm (sub_ne_zero.mp (he₂'.symm ▸ hU _ hra))
    · change (x - y) / (u - v) = r
      rw [he₂', he₁', mul_div_cancel_right₀ _ (hU _ ha)]
  · rintro ⟨a, ⟨u, v⟩, x, y⟩ h ⟨b, ⟨u', v'⟩, x', y'⟩ h' he
    simp only [g, Prod.mk.injEq] at he
    rcases he with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    have ha : u - v = a := (mem_filter.mp (mem_product.mp (mem_sigma.mp h).2).1).2
    have hb : u - v = b := (mem_filter.mp (mem_product.mp (mem_sigma.mp h').2).1).2
    cases ha.symm.trans hb
    rfl

open Classical in
private lemma rich_dif_energy {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K)
    (W U : Finset ℝ) (hU : ∀ u ∈ U, u ≠ 0) {k : ℝ} (hk : 0 ≤ k)
    (hrich : ∀ u ∈ U, k ≤ dif W W u) :
    k ^ 4 * (U.mulEnergy U : ℝ) ≤ 8 * bins W.card * (2 * K) ^ 3 * (W.card : ℝ) ^ 6 := by
  rw [energy_mul_quotient U U _ hU hU Subset.rfl, mul_sum]
  calc
    _ ≤ ∑ r ∈ U / U, weight (edges W) gradient r ^ (2 : ℕ) := by
      refine sum_le_sum fun r _ => ?_
      have h := pow_le_pow_left₀ (by positivity)
        (slope_count_lower W U hU hk hrich r) 2
      convert h using 1; ring
    _ ≤ _ := slope_counts hK hgrid _ _

open Classical in
private lemma contact_bound {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K)
    (A U W : Finset ℝ) (hA : ∀ a ∈ A, a ≠ 0) (hU : ∀ u ∈ U, u ≠ 0) :
    (A.card : ℝ) ^ 4 * (∑ d ∈ U, dif W W d) ^ 4 ≤
      128 * (bins W.card : ℝ) ^ 5 * (2 * K) ^ 3 *
        (W.card : ℝ) ^ 6 * ((A * U).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) := by
  let F (d : ℝ) := (fiber (W ×ˢ W) (fun p => p.1 - p.2) d).card
  let D := U ∩ (W - W)
  let ℓ : ℝ := bins W.card
  have hsum : ∑ d ∈ D, dif W W d = ∑ d ∈ U, dif W W d := by
    refine sum_subset inter_subset_left fun d hd hD => ?_
    exact dif_zero _ _ (fun h => hD (mem_inter.mpr ⟨hd, h⟩))
  have hF (d) (hd : d ∈ D) : 0 < F d ∧ F d ≤ W.card := by
    refine ⟨?_, dif_le_card _ _ _⟩
    obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp (mem_inter.mp hd).2
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, he⟩⟩
  obtain ⟨i, _, hi⟩ := exists_band D F W.card hF (by norm_num : (0 : ℝ) ≤ 1)
  let Z := band D F i
  let t := (2 : ℝ) ^ i
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hZ : Z ⊆ U := (filter_subset _ _).trans inter_subset_left
  have hhi : ∑ d ∈ U, dif W W d ≤ 2 * ℓ * t * Z.card := by
    rw [← hsum]
    simpa only [dif, weight, Real.rpow_one, t, ℓ, mul_left_comm, mul_assoc] using hi
  have hz (r : ℝ) (hr : r ∈ Z) : t ≤ dif W W r := by
    change (2 : ℝ) ^ i ≤ (F r : ℝ)
    exact_mod_cast (band_bounds hr (hF _ (mem_filter.mp hr).1).1).1
  have he := rich_dif_energy hK hgrid W Z (fun x hx => hU _ (hZ hx)) ht hz
  have henergy : (A.card : ℝ) ^ 4 * (Z.card : ℝ) ^ 4 ≤
      ((A * U).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) * (Z.mulEnergy Z : ℝ) := by
    have hmul : ((A * Z).card : ℝ) ≤ (A * U).card :=
      Nat.cast_le.mpr (card_le_card (mul_subset_mul Subset.rfl hZ))
    have hc : (A.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2 ≤ ((A * Z).card : ℝ) * (A.mulEnergy Z : ℝ) :=
      by exact_mod_cast le_card_mul_mul_mulEnergy A Z
    calc
      _ = ((A.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2) ^ (2 : ℕ) := by ring
      _ ≤ (((A * Z).card : ℝ) * (A.mulEnergy Z : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hc _
      _ ≤ ((A * U).card : ℝ) ^ 2 * ((A.mulEnergy A : ℝ) * (Z.mulEnergy Z : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmul _)
          (mixed_mul_sq A Z hA (fun x hx => hU _ (hZ hx))) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (A.card : ℝ) ^ 4 * (2 * ℓ * t * Z.card) ^ (4 : ℕ) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun d _ => dif_nonneg _ _ d) hhi _) (by positivity)
    _ = (2 * ℓ) ^ 4 * ((A.card : ℝ) ^ 4 * (Z.card : ℝ) ^ 4) * t ^ 4 := by ring
    _ ≤ (2 * ℓ) ^ 4 *
        (((A * U).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) * (Z.mulEnergy Z : ℝ)) * t ^ 4 := by
      gcongr
    _ = ((2 * ℓ) ^ 4 * ((A * U).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ)) *
        (t ^ 4 * (Z.mulEnergy Z : ℝ)) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left he
        (show 0 ≤ (2 * ℓ) ^ 4 * ((A * U).card : ℝ) ^ 2 * (A.mulEnergy A : ℝ) by positivity)
      convert hh using 1
      dsimp only [ℓ]
      ring

private def rayAdd (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, r * p.1 + s * p.2)

private lemma rayAdd_injective {r s : ℝ} (hrs : r ≠ s) : Function.Injective (rayAdd r s) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hh : (a - c) * (r - s) = 0 := by linear_combination h₂ - s * h₁
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hrs))
  exact Prod.ext hac (by linarith only [h₁, hac])

open Classical in
private def rayImage (A : Finset ℝ) (r s : ℝ) : Finset (ℝ × ℝ) :=
  ((quoSet A r) ×ˢ (quoSet A s)).image (rayAdd r s)

private lemma rayImage_card (A : Finset ℝ) {r s : ℝ} (hrs : r ≠ s) :
    (rayImage A r s).card = (quoSet A r).card * (quoSet A s).card := by
  classical
  rw [rayImage, card_image_of_injective _ (rayAdd_injective hrs), card_product]

private lemma rayImage_swap (A : Finset ℝ) (r s : ℝ) : rayImage A r s = rayImage A s r := by
  classical
  ext p
  simp only [rayImage, mem_image, mem_product, Prod.exists, rayAdd]
  constructor <;> rintro ⟨u, v, ⟨hu, hv⟩, h⟩ <;>
    exact ⟨v, u, ⟨hv, hu⟩, by simpa only [add_comm] using h⟩

private lemma rayImage_subset (A : Finset ℝ) (r s : ℝ) :
    rayImage A r s ⊆ (A + A) ×ˢ (A + A) := by
  intro p hp
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  refine mem_product.mpr ⟨add_mem_add (mem_filter.mp hu).1 (mem_filter.mp hv).1,
    add_mem_add (mem_filter.mp hu).2 (mem_filter.mp hv).2⟩

private lemma rayImage_between (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    {r s : ℝ} (hrs : r < s) {p : ℝ × ℝ} (hp : p ∈ rayImage A r s) :
    p.2 / p.1 ∈ Set.Ioo r s := by
  obtain ⟨⟨u, v⟩, hv, rfl⟩ := mem_image.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hv
  have hu' := hA _ (mem_filter.mp hu).1
  have hv' := hA _ (mem_filter.mp hv).1
  change r < (r * u + s * v) / (u + v) ∧ (r * u + s * v) / (u + v) < s
  exact ⟨(lt_div_iff₀ (add_pos hu' hv')).mpr (by nlinarith [mul_pos hv' (sub_pos.mpr hrs)]),
    (div_lt_iff₀ (add_pos hu' hv')).mpr (by nlinarith [mul_pos hu' (sub_pos.mpr hrs)])⟩

open Classical in
private lemma intersection_contact (A : Finset ℝ) {r s u v : ℝ} (hrs : r ≠ s)
    (huv : u ≠ v) (hrv : r ≠ v) (hsv : s ≠ v) :
    ∃ W : Finset ℝ, W.card ≤ (quoSet A r).card + (quoSet A s).card ∧
      ((rayImage A r s ∩ rayImage A u v).card : ℝ) ≤ ∑ z ∈ quoSet A u, dif W W z := by
  let a := (r - v) / (u - v)
  let b := (v - s) / (u - v)
  let W := ((quoSet A r).image (a * ·)) ∪ ((quoSet A s).image (b * ·))
  let U := (W ×ˢ W).filter fun w => w.1 - w.2 ∈ quoSet A u
  refine ⟨W, (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le), ?_⟩
  have hU : (U.card : ℝ) = ∑ z ∈ quoSet A u, dif W W z := by
    rw [← sum_fibers (W ×ˢ W) (quoSet A u) (fun p => p.1 - p.2), Nat.cast_sum]
    rfl
  rw [← hU]
  apply Nat.cast_le.mpr
  let F := Function.invFun (rayAdd r s)
  have hF : Function.LeftInverse F (rayAdd r s) :=
    Function.leftInverse_invFun (rayAdd_injective hrs)
  have hmap : ∀ p ∈ rayImage A r s, rayAdd r s (F p) = p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    rw [hF q]
  let g (p : ℝ × ℝ) := (a * (F p).1, b * (F p).2)
  refine card_le_card_of_injOn g ?_ ?_
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp₁
    obtain ⟨y, hy, he⟩ := mem_image.mp hp₂
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    change y.1 + y.2 = x.1 + x.2 at h₁
    change u * y.1 + v * y.2 = r * x.1 + s * x.2 at h₂
    have hsol : a * x.1 - b * x.2 = y.1 := by
      dsimp only [a, b]
      field_simp [sub_ne_zero.mpr huv]
      linear_combination v * h₁ - h₂
    change g (rayAdd r s x) ∈ U
    dsimp only [g]
    rw [hF x]
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_union_left _ (mem_image_of_mem _ (mem_product.mp hx).1),
        mem_union_right _ (mem_image_of_mem _ (mem_product.mp hx).2)⟩,
      hsol ▸ (mem_product.mp hy).1⟩
  · intro p hp q hq he
    have h₁ : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hrv) (sub_ne_zero.mpr huv)
    have h₂ : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hsv.symm) (sub_ne_zero.mpr huv)
    have h : F p = F q := Prod.ext (mul_left_cancel₀ h₁ (Prod.mk.inj he).1)
      (mul_left_cancel₀ h₂ (Prod.mk.inj he).2)
    rw [← hmap p (mem_inter.mp hp).1, ← hmap q (mem_inter.mp hq).1, h]

private lemma union_loss {α β : Type*} [DecidableEq β] (J : Finset α) (F : α → Finset β)
    {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ((F i ∩ F j).card : ℝ) ≤ H) :
    (∑ j ∈ J, ((F j).card : ℝ)) - (J.card : ℝ) ^ 2 * H ≤ (J.biUnion F).card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have hprev := ih fun i hi j hj hij =>
      h _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj) hij
    let V := J.biUnion F
    have hsub : F a ∩ V ⊆ J.biUnion (fun j => F a ∩ F j) := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
      obtain ⟨j, hj, hx₃⟩ := mem_biUnion.mp hx₂
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hx₁, hx₃⟩⟩
    have hbound : ((F a ∩ V).card : ℝ) ≤ J.card * H := by
      have hc := (card_le_card hsub).trans card_biUnion_le
      calc
        _ ≤ ∑ j ∈ J, ((F a ∩ F j).card : ℝ) := by exact_mod_cast hc
        _ ≤ ∑ _j ∈ J, H := sum_le_sum fun j hj =>
          h a (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun he => ha (he ▸ hj))
        _ = _ := by simp
    have he : ((F a ∪ V).card : ℝ) + (F a ∩ V).card = (F a).card + V.card := by
      exact_mod_cast card_union_add_card_inter (F a) V
    simp only [sum_insert ha, biUnion_insert, card_insert_of_notMem ha, Nat.cast_succ]
    change _ ≤ ((F a ∪ V).card : ℝ)
    nlinarith only [hprev, hbound, he, hH, mul_nonneg (Nat.cast_nonneg J.card) hH]

-- Pair slopes from opposite halves of each block of 2N consecutive slopes.
-- Sums from different blocks lie in disjoint sectors. Within a block we subtract overlaps.
open Classical in
private lemma block_count (A D : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    (N : ℕ) (hN : 0 < N) (hD : 2 * N ≤ D.card) {k : ℝ} (hk : 0 ≤ k)
    (hr : ∀ r ∈ D, k ≤ ((quoSet A r).card : ℝ))
    (hsmall : ∀ r ∈ D, ∀ s ∈ D, ∀ u ∈ D, ∀ v ∈ D, r ≠ s → u ≠ v →
      r ≠ v → s ≠ v → ((rayImage A r s ∩ rayImage A u v).card : ℝ) ≤ k ^ 2 / (2 * (N : ℝ) ^ 2)) :
    (D.card : ℝ) * N * k ^ 2 ≤ 8 * ((A + A).card : ℝ) ^ 2 := by
  let d := D.card / (2 * N)
  have hdn : d * (2 * N) ≤ D.card := Nat.div_mul_le_self _ _
  let order := D.orderEmbOfCardLe hdn
  let ind (j : Fin d) (i : Fin N) (p : ℕ) (hp : p ≤ 1) : Fin (d * (2 * N)) :=
    ⟨j.val * (2 * N) + (p * N + i.val), by
      have h₁ := Nat.mul_le_mul_right N hp
      have h₂ := Nat.mul_le_mul_right (2 * N) j.isLt
      rw [Nat.succ_mul] at h₂
      omega⟩
  let r (j : Fin d) (i : Fin N) := order (ind j i 0 (by decide))
  let s (j : Fin d) (i : Fin N) := order (ind j i 1 (by decide))
  have hrD (j i) : r j i ∈ D := D.orderEmbOfCardLe_mem hdn _
  have hsD (j i) : s j i ∈ D := D.orderEmbOfCardLe_mem hdn _
  have hlt (j i i') : r j i < s j i' := by
    apply order.strictMono
    change j.val * (2 * N) + (0 * N + i.val) < j.val * (2 * N) + (1 * N + i'.val)
    omega
  have hrinj j : Function.Injective (r j) := by
    intro i i' h
    have he := congrArg Fin.val (order.injective h)
    change j.val * (2 * N) + (0 * N + i.val) = j.val * (2 * N) + (0 * N + i'.val) at he
    exact Fin.ext (by omega)
  have hsinj j : Function.Injective (s j) := by
    intro i i' h
    have he := congrArg Fin.val (order.injective h)
    change j.val * (2 * N) + (1 * N + i.val) = j.val * (2 * N) + (1 * N + i'.val) at he
    exact Fin.ext (by omega)
  have hsep (j j' : Fin d) (hj : j < j') (i i' : Fin N) : s j i < r j' i' := by
    apply order.strictMono
    change j.val * (2 * N) + (1 * N + i.val) < j'.val * (2 * N) + (0 * N + i'.val)
    have h := Nat.mul_le_mul_right (2 * N) hj
    rw [Nat.succ_mul] at h
    omega
  let J := (univ : Finset (Fin N × Fin N))
  let F (j : Fin d) (p : Fin N × Fin N) := rayImage A (r j p.1) (s j p.2)
  let G (j : Fin d) := J.biUnion (F j)
  let H := k ^ 2 / (2 * (N : ℝ) ^ 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpair (j : Fin d) (p q : Fin N × Fin N) (hpq : p ≠ q) :
      ((F j p ∩ F j q).card : ℝ) ≤ H := by
    change ((rayImage A (r j p.1) (s j p.2) ∩ rayImage A (r j q.1) (s j q.2)).card : ℝ) ≤ H
    by_cases h : p.2 = q.2
    · rw [rayImage_swap A (r j q.1)]
      exact hsmall _ (hrD _ _) _ (hsD _ _) _ (hsD _ _) _ (hrD _ _)
        (hlt _ _ _).ne (hlt _ _ _).ne' (fun he => hpq (Prod.ext (hrinj j he) h))
        (hlt _ _ _).ne'
    · exact hsmall _ (hrD _ _) _ (hsD _ _) _ (hrD _ _) _ (hsD _ _)
        (hlt _ _ _).ne (hlt _ _ _).ne (hlt _ _ _).ne (fun he => h (hsinj j he))
  have hblock (j : Fin d) : (N : ℝ) ^ 2 * k ^ 2 / 2 ≤ (G j).card := by
    have hcardJ : (J.card : ℝ) = (N : ℝ) ^ 2 := by simp [J, Fintype.card_prod, sq]
    have hl : (N : ℝ) ^ 2 * k ^ 2 ≤ ∑ p ∈ J, ((F j p).card : ℝ) := by
      rw [← hcardJ, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p _ => ?_
      dsimp only [F]
      rw [rayImage_card A (hlt _ _ _).ne, Nat.cast_mul, sq]
      exact mul_le_mul (hr _ (hrD _ _)) (hr _ (hsD _ _)) hk (Nat.cast_nonneg _)
    have hv := union_loss J (F j) hH (fun p _ q _ h => hpair j p q h)
    rw [hcardJ] at hv
    have he : ((N : ℝ) ^ 2) ^ 2 * H = (N : ℝ) ^ 2 * k ^ 2 / 2 := by
      dsimp only [H]
      field_simp
    rw [he] at hv
    linarith only [hl, hv]
  have hdisj : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint G := by
    intro j _ j' _ hj
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hx
    obtain ⟨q, _, hq⟩ := mem_biUnion.mp hx'
    have hp' := rayImage_between A hA (hlt _ _ _) hp
    have hq' := rayImage_between A hA (hlt _ _ _) hq
    rcases lt_or_gt_of_ne hj with h | h
    · exact lt_asymm hp'.2 ((hsep j j' h p.2 q.1).trans hq'.1)
    · exact lt_asymm hq'.2 ((hsep j' j h q.2 p.1).trans hp'.1)
  have hsum : (∑ j : Fin d, ((G j).card : ℝ)) ≤ ((A + A).card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, ← card_biUnion hdisj]
    have hsub : univ.biUnion G ⊆ (A + A) ×ˢ (A + A) := by
      intro x hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp hj
      exact rayImage_subset A _ _ hp
    have h := card_le_card hsub
    rw [card_product, ← sq] at h
    exact_mod_cast h
  have hdpos : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have hdt : (D.card : ℝ) ≤ 4 * d * N := by
    have ht : D.card % (2 * N) + 2 * N * d = D.card := Nat.mod_add_div _ _
    have hrem := Nat.mod_lt D.card (by omega : 0 < 2 * N)
    have hdN : 2 * N ≤ 2 * N * d := by
      simpa using Nat.mul_le_mul_left (2 * N) hdpos
    exact_mod_cast (by
      calc
        D.card ≤ 2 * (2 * N * d) := by omega
        _ = 4 * d * N := by ring)
  have htotal : (d : ℝ) * ((N : ℝ) ^ 2 * k ^ 2 / 2) ≤ ((A + A).card : ℝ) ^ 2 := by
    simpa using (sum_le_sum (s := univ) (fun j (_ : j ∈ univ) => hblock j)).trans hsum
  calc
    _ ≤ 4 * (d : ℝ) * N * N * k ^ 2 := by gcongr
    _ = 8 * (d * ((N : ℝ) ^ 2 * k ^ 2 / 2)) := by ring
    _ ≤ _ := by gcongr

private lemma bins_mono {a b : ℕ} (h : a ≤ b) : bins a ≤ bins b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

private lemma bins_mul_four (n : ℕ) : bins (4 * n) ≤ 3 * bins n := by
  by_cases h : n = 0
  · simp [h, bins]
  have hn : n * 2 ≠ 0 := mul_ne_zero h (by decide)
  have he : 4 * n = n * 2 * 2 := by ring
  unfold bins
  rw [he, Nat.log_mul_base (by decide) hn, Nat.log_mul_base (by decide) h]
  omega

private lemma log_le_log_two_mul_bins {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ Real.log 2 * (bins n : ℝ) := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ bins n := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  simpa only [Real.log_pow, mul_comm] using Real.log_le_log (Nat.cast_pos.mpr hn) hlt.le

open Classical in
private lemma quotient_slice (A J : Finset ℝ) (hA : A.Nonempty)
    (h₀ : ∀ a ∈ A, a ≠ 0) {k : ℝ} (hk : ∀ r ∈ J, k ≤ ((quoSet A r).card : ℝ)) :
    ∃ a ∈ A, ∃ B ⊆ A, (∀ u ∈ B, u / a ∈ J) ∧
      (J.card : ℝ) * k ≤ (A.card : ℝ) * B.card := by
  let T (a : ℝ) := A.filter fun u => u / a ∈ J
  obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun a => (T a).card) hA
  let F := (A ×ˢ A).filter fun p => p.2 / p.1 ∈ J
  have hF : F.card = ∑ z ∈ A, (T z).card := card_slice A A (fun a u => u / a ∈ J)
  have hcard (r : ℝ) :
      (fiber (A ×ˢ A) (fun p => p.2 / p.1) r).card = (quoSet A r).card := by
    refine card_bij' (fun p _ => p.1) (fun z _ => (z, r * z)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hh, hp'⟩ := mem_filter.mp hp
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp hh
      exact mem_filter.mpr ⟨hp₁, (div_eq_iff (h₀ _ hp₁)).mp hp' ▸ hp₂⟩
    · intro z hz
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩, mul_div_cancel_right₀ _ (h₀ _ h₁)⟩
    · intro p hp
      exact Prod.ext rfl ((div_eq_iff (h₀ _ (mem_product.mp (mem_filter.mp hp).1).1)).mp
        (mem_filter.mp hp).2).symm
    · intro z _
      rfl
  have hsum : F.card = ∑ r ∈ J, (quoSet A r).card := by
    rw [← sum_fibers (A ×ˢ A) J (fun p => p.2 / p.1)]
    exact sum_congr rfl fun r _ => hcard r
  refine ⟨a, ha, T a, filter_subset _ _, fun u hu => (mem_filter.mp hu).2, ?_⟩
  calc
    _ = ∑ _r ∈ J, k := by simp
    _ ≤ ∑ r ∈ J, ((quoSet A r).card : ℝ) := sum_le_sum hk
    _ = F.card := by exact_mod_cast hsum.symm
    _ ≤ _ := by
      have h := sum_le_sum hmax
      rw [← hF] at h
      simp only [sum_const, Nat.nsmul_eq_mul] at h
      exact_mod_cast h

private def overlapConstant (K : ℝ) : ℝ := 128 * 3 ^ 5 * 4 ^ 7 * (2 * K) ^ 3

open Classical in
private lemma slope_overlap {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K)
    (A : Finset ℝ) (hA : ∀ a ∈ A, a ≠ 0) {k ℓ d : ℝ}
    (hℓ : (bins A.card : ℝ) ≤ ℓ)
    (he : (A.mulEnergy A : ℝ) ≤ 4 * ℓ * d * k ^ 2) {r s u v : ℝ}
    (hrs : r ≠ s) (huv : u ≠ v) (hrv : r ≠ v) (hsv : s ≠ v)
    (hr : ((quoSet A r).card : ℝ) ≤ 2 * k) (hs : ((quoSet A s).card : ℝ) ≤ 2 * k) :
    (A.card : ℝ) ^ 4 * ((rayImage A r s ∩ rayImage A u v).card : ℝ) ^ 4 ≤
      overlapConstant K * ℓ ^ 6 * d * k ^ 8 * ((A * quoSet A u).card : ℝ) ^ 2 := by
  obtain ⟨W, hW, hcontact⟩ := intersection_contact A hrs huv hrv hsv
  have hnW : W.card ≤ 4 * A.card := by
    have hr' : (quoSet A r).card ≤ A.card := card_le_card (filter_subset _ _)
    have hs' : (quoSet A s).card ≤ A.card := card_le_card (filter_subset _ _)
    omega
  have hw : (W.card : ℝ) ≤ 4 * k := by
    have hh : (W.card : ℝ) ≤ (quoSet A r).card + (quoSet A s).card := by exact_mod_cast hW
    linarith only [hh, hr, hs]
  have hbins : (bins W.card : ℝ) ≤ 3 * ℓ := by
    have hh : (bins W.card : ℝ) ≤ 3 * bins A.card := by
      exact_mod_cast (bins_mono hnW).trans (bins_mul_four _)
    linarith only [hh, hℓ]
  have h := contact_bound hK hgrid A (quoSet A u) W hA (fun a ha => hA _ (mem_filter.mp ha).1)
  calc
    _ ≤ (A.card : ℝ) ^ 4 * (∑ z ∈ quoSet A u, dif W W z) ^ 4 := by gcongr
    _ ≤ _ := h
    _ ≤ 128 * (3 * ℓ) ^ 5 * (2 * K) ^ 3 *
        (4 * k) ^ 6 * ((A * quoSet A u).card : ℝ) ^ 2 * (4 * ℓ * d * k ^ 2) := by
      have hℓ₀ := (Nat.cast_nonneg _).trans hℓ
      gcongr
    _ = _ := by unfold overlapConstant; ring

open Classical in
private lemma product_on_ray (A P : Finset ℝ) (hP : A * A ⊆ P) (r : ℝ) :
    A * quoSet A r ⊆ quoSet P r := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
  refine mem_filter.mpr ⟨hP (mul_mem_mul ha (mem_filter.mp hb).1), ?_⟩
  rw [mul_left_comm]
  exact hP (mul_mem_mul ha (mem_filter.mp hb).2)

open Classical in
private lemma rich_slice {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K)
    (A P : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (h₂ : 2 ≤ A.card) (hP : A * A ⊆ P)
    {m ℓ : ℝ} (hm : 0 < m) (hℓ : (bins A.card : ℝ) ≤ ℓ)
    (hPsize : (P.card : ℝ) ≤ m) (hSsize : ((A + A).card : ℝ) ≤ m)
    (hlarge : (32 * 2848) * ℓ ^ 2 * m ^ 4 < (A.card : ℝ) ^ 6) :
    ∃ a ∈ A, ∃ B ⊆ A, ∃ T : ℝ, B.Nonempty ∧ 0 < T ∧
      (∀ b ∈ B, T ≤ ((quoSet P (b / a)).card : ℝ)) ∧
      (A.card : ℝ) ^ 38 ≤
        (256 * overlapConstant K * 2848 ^ 8) * ℓ ^ 15 * m ^ 25 * ((B.card : ℝ) * T) ^ 2 := by
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have h₀ : ∀ a ∈ A, a ≠ 0 := fun a ha => (hA a ha).ne'
  let n : ℝ := A.card
  let c := overlapConstant K
  have hn : 0 < n := Nat.cast_pos.mpr hAne.card_pos
  have hl₁ : 1 ≤ ℓ := (one_le_bins _).trans hℓ
  have hl : 0 < ℓ := zero_lt_one.trans_le hl₁
  have hc : 0 < c := by unfold c overlapConstant; positivity
  let f (r : ℝ) := (quoSet A r).card
  have hf (r) (hr : r ∈ A / A) : 0 < f r ∧ f r ≤ A.card := by
    refine ⟨?_, card_le_card (filter_subset _ _)⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hr
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, by simpa [div_mul_cancel₀ _ (h₀ _ hb)]⟩⟩
  obtain ⟨i, _, hi⟩ := exists_band (A / A) f A.card hf (by norm_num : (0 : ℝ) ≤ 2)
  let D := band (A / A) f i
  let d : ℝ := D.card
  let k := (2 : ℝ) ^ i
  have hk : 0 < k := by dsimp [k]; positivity
  have hd : 0 ≤ d := by positivity
  have hklo (r : ℝ) (hr : r ∈ D) : k ≤ (f r : ℝ) := by
    dsimp only [k]
    exact_mod_cast (band_bounds hr (hf _ (mem_filter.mp hr).1).1).1
  have hkhi (r : ℝ) (hr : r ∈ D) : (f r : ℝ) ≤ 2 * k := by
    dsimp only [k]
    exact_mod_cast (band_bounds hr (hf _ (mem_filter.mp hr).1).1).2.le
  have he : (A.mulEnergy A : ℝ) ≤ 4 * ℓ * d * k ^ 2 := by
    rw [energy_mul_quotient A A _ h₀ h₀ Subset.rfl]
    simp only [Real.rpow_two, ← sq] at hi ⊢
    refine hi.trans ?_
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hℓ (sq_nonneg (2 * k))) hd
    convert hh using 1
    ring
  have hp : ((A * A).card : ℝ) ≤ m := (Nat.cast_le.mpr (card_le_card hP)).trans hPsize
  have hmass : n ^ 4 ≤ 4 * m * ℓ * d * k ^ 2 := by
    have hh : n ^ 2 * n ^ 2 ≤ ((A * A).card : ℝ) * (A.mulEnergy A : ℝ) := by
      dsimp only [n]
      exact_mod_cast le_card_mul_mul_mulEnergy A A
    calc
      _ = n ^ 2 * n ^ 2 := by ring
      _ ≤ _ := hh
      _ ≤ m * (4 * ℓ * d * k ^ 2) := by gcongr
      _ = _ := by ring
  have hD : D.Nonempty := by
    by_contra! h
    simp only [d, h, card_empty, Nat.cast_zero, mul_zero, zero_mul] at hmass
    exact (pow_pos hn 4).not_ge hmass
  have hkn : k ≤ n := by
    obtain ⟨r, hr⟩ := hD
    exact (hklo r hr).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have hsol : n ^ 4 ≤ 1296 * ℓ * m ^ 3 := by
    have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog' := (log_le_log_two_mul_bins hAne.card_pos).trans
      (mul_le_mul_of_nonneg_left hℓ hlog.le)
    have h := MetaMathlibExt.solymosi_sum_product A h₂
    apply (mul_le_mul_iff_right₀ hlog).mp
    calc
      _ ≤ 1296 * ((A * A).card : ℝ) * ((A + A).card : ℝ) ^ 2 * Real.log n := h
      _ ≤ 1296 * m * m ^ 2 * (Real.log 2 * ℓ) := by
        have hpos : 0 ≤ Real.log n :=
          Real.log_nonneg (Nat.one_le_cast.mpr hAne.card_pos)
        gcongr
      _ = _ := by ring
  let q := 256 * m ^ 3 * ℓ / n ^ 4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let N := ⌈q⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNlo : 256 * m ^ 3 * ℓ ≤ (N : ℝ) * n ^ 4 := by
    apply (div_le_iff₀ (pow_pos hn 4)).mp
    exact (Nat.le_ceil q).trans (by dsimp [N]; push_cast; linarith)
  have hNhi : (N : ℝ) * n ^ 4 ≤ 2848 * ℓ * m ^ 3 := by
    have hh : (N : ℝ) ≤ q + 2 := by
      have ht := Nat.ceil_lt_add_one hq
      dsimp [N]
      push_cast
      linarith only [ht]
    calc
      _ ≤ (q + 2) * n ^ 4 := by gcongr
      _ = 256 * m ^ 3 * ℓ + 2 * n ^ 4 := by dsimp [q]; field_simp
      _ ≤ _ := by linarith only [hsol]
  have hDN : 8 * N ≤ D.card := by
    by_contra! h
    have h' : d ≤ (8 : ℝ) * N := by dsimp [d]; exact_mod_cast h.le
    apply hlarge.not_ge
    apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
    calc
      _ = n ^ 4 * n ^ 4 := by dsimp only [n]; ring
      _ ≤ (4 * m * ℓ * d * k ^ 2) * n ^ 4 := by gcongr
      _ ≤ (4 * m * ℓ * (8 * (N : ℝ)) * n ^ 2) * n ^ 4 := by gcongr
      _ = (32 * m * ℓ * n ^ 2) * ((N : ℝ) * n ^ 4) := by ring
      _ ≤ (32 * m * ℓ * n ^ 2) * (2848 * ℓ * m ^ 3) := by gcongr
      _ = _ := by dsimp only [n]; ring
  let t (r : ℝ) : ℝ := (A * quoSet A r).card
  let good (r : ℝ) := n ^ 4 ≤ 16 * c * ℓ ^ 6 * d * t r ^ 2 * (N : ℝ) ^ 8
  let G := D.filter good
  -- If most slopes were outside G, their overlaps would be small enough for the
  -- block count to contradict the choice of N.
  have hG : D.card ≤ 2 * G.card := by
    by_contra! h
    let H := D \ G
    have hsplit : H.card + G.card = D.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _ : G ⊆ D)
    have hH : 2 * N ≤ H.card := by omega
    have hH' : d ≤ 2 * (H.card : ℝ) := by dsimp [d]; exact_mod_cast (by omega : D.card ≤ 2 * H.card)
    have hcount := block_count A H hA N hN hH hk.le
      (fun r hr => hklo _ (mem_sdiff.mp hr).1) (by
      intro r hr s hs u hu v hv hrs huv hrv hsv
      have hgood : ¬ good u := fun he =>
        (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, he⟩)
      have hov := slope_overlap hK hgrid A h₀ hℓ he hrs huv hrv hsv
        (hkhi _ (mem_sdiff.mp hr).1) (hkhi _ (mem_sdiff.mp hs).1)
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      apply (mul_le_mul_iff_right₀ (pow_pos hn 4)).mp
      have hbad : 16 * c * ℓ ^ 6 * d * t u ^ 2 * (N : ℝ) ^ 8 ≤ n ^ 4 :=
        le_of_lt (lt_of_not_ge hgood)
      have hiden : n ^ 4 * (k ^ 2 / (2 * (N : ℝ) ^ 2)) ^ (4 : ℕ) =
          n ^ 4 * (k ^ 8 / (16 * (N : ℝ) ^ 8)) := by field_simp; ring
      rw [hiden]
      calc
        _ ≤ c * ℓ ^ 6 * d * k ^ 8 * t u ^ 2 := hov
        _ = (16 * c * ℓ ^ 6 * d * t u ^ 2 * (N : ℝ) ^ 8) *
            (k ^ 8 / (16 * (N : ℝ) ^ 8)) := by field_simp
        _ ≤ _ := by gcongr)
    have hh : d * (N : ℝ) * k ^ 2 ≤ 16 * m ^ 2 := by
      calc
        _ ≤ (2 * (H.card : ℝ)) * (N : ℝ) * k ^ 2 := by gcongr
        _ = 2 * ((H.card : ℝ) * N * k ^ 2) := by ring
        _ ≤ 2 * (8 * ((A + A).card : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by nlinarith only [pow_le_pow_left₀ (by positivity) hSsize 2]
    have hcontra : 256 * m ^ 3 * ℓ ≤ 64 * m ^ 3 * ℓ := by
      calc
        _ ≤ (N : ℝ) * n ^ 4 := hNlo
        _ ≤ (N : ℝ) * (4 * m * ℓ * d * k ^ 2) := by gcongr
        _ = (4 * m * ℓ) * (d * (N : ℝ) * k ^ 2) := by ring
        _ ≤ (4 * m * ℓ) * (16 * m ^ 2) := by gcongr
        _ = _ := by ring
    nlinarith only [hcontra, mul_pos (pow_pos hm 3) hl]
  have hGne : G.Nonempty := card_pos.mp (by have := hD.card_pos; omega)
  obtain ⟨r, hr, hmin⟩ := exists_min_image G (fun r => (A * quoSet A r).card) hGne
  let T := t r
  have hT : 0 < T := by
    have ht : 0 < (f r : ℝ) := hk.trans_le (hklo r (mem_filter.mp hr).1)
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨x, hx⟩ := (card_pos.mp (Nat.cast_pos.mp ht) : (quoSet A r).Nonempty)
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨a * x, mul_mem_mul ha hx⟩)
  obtain ⟨a, ha, B, hBA, hBG, hmass'⟩ := quotient_slice A G hAne h₀
    (fun r hr => hklo r (mem_filter.mp hr).1)
  have hBN : B.Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hmass'
    exact (mul_pos (Nat.cast_pos.mpr hGne.card_pos) hk).not_ge hmass'
  refine ⟨a, ha, B, hBA, T, hBN, hT, ?_, ?_⟩
  · intro b hb
    apply (Nat.cast_le.mpr (hmin _ (hBG b hb))).trans
    exact Nat.cast_le.mpr (card_le_card (product_on_ray A P hP _))
  have hb : d * k ≤ 2 * n * (B.card : ℝ) := by
    have hh : d ≤ 2 * (G.card : ℝ) := by dsimp [d]; exact_mod_cast hG
    calc
      _ ≤ (2 * (G.card : ℝ)) * k := by gcongr
      _ = 2 * ((G.card : ℝ) * k) := by ring
      _ ≤ 2 * (n * (B.card : ℝ)) := by gcongr
      _ = _ := by ring
  have hgood : n ^ 4 ≤ 16 * c * ℓ ^ 6 * d * T ^ 2 * (N : ℝ) ^ 8 := (mem_filter.mp hr).2
  have h36 : n ^ 36 ≤ (16 * c * 2848 ^ 8) * ℓ ^ 14 * m ^ 24 * d * T ^ 2 := by
    calc
      _ = n ^ 4 * n ^ 32 := by ring
      _ ≤ (16 * c * ℓ ^ 6 * d * T ^ 2 * (N : ℝ) ^ 8) * n ^ 32 := by gcongr
      _ = (16 * c * ℓ ^ 6 * d * T ^ 2) * ((N : ℝ) * n ^ 4) ^ 8 := by ring
      _ ≤ (16 * c * ℓ ^ 6 * d * T ^ 2) * (2848 * ℓ * m ^ 3) ^ 8 := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  calc
    _ = n ^ 36 * n ^ 4 := by dsimp only [n]; ring
    _ ≤ ((16 * c * 2848 ^ 8) * ℓ ^ 14 * m ^ 24 * d * T ^ 2) *
        (4 * m * ℓ * d * k ^ 2) := by gcongr
    _ = (64 * c * 2848 ^ 8) * ℓ ^ 15 * m ^ 25 * T ^ 2 * (d * k) ^ 2 := by ring
    _ ≤ (64 * c * 2848 ^ 8) * ℓ ^ 15 * m ^ 25 * T ^ 2 * (2 * n * B.card) ^ 2 := by gcongr
    _ = _ := by dsimp only [n, c]; ring

private lemma cubic_root_mul (E : ℝ) (hE : 0 ≤ E) :
    (E ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = E := by
  rw [← Real.rpow_mul_natCast hE]
  norm_num

private lemma quotient_cubic_norm {K : ℝ} (hK : 0 ≤ K) (hgrid : GridBound K)
    (P U D : Finset ℝ) (hUP : U.card ≤ P.card) (hP : ∀ z ∈ P, z ≠ 0)
    {a t ℓ m : ℝ} (ha : a ≠ 0) (ht : 0 ≤ t) (hℓ : (bins U.card : ℝ) ≤ ℓ)
    (hm : (P.card : ℝ) ≤ m) (hrep : ∀ u ∈ U, t ≤ ((quoSet P (u / a)).card : ℝ)) :
    t * (energy U D 3) ^ (1 / 3 : ℝ) ≤
      (4 * K) * ℓ ^ (1 / 3 : ℝ) * m ^ (4 / 3 : ℝ) * (D.card : ℝ) ^ (2 / 3 : ℝ) := by
  have h₀ := energy_quotient_bound hK hgrid P U D hUP hP ha ht hrep
  have hm₀ : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hℓ₀ : 0 ≤ ℓ := (Nat.cast_nonneg _).trans hℓ
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  simp only [mul_pow, cubic_root_mul _ (energy_nonneg _ _ _), cubic_root_mul _ hℓ₀,
    cube_rpow_two_thirds (Nat.cast_nonneg _)]
  have hmp : (m ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = m ^ (4 : ℕ) := by
    rw [← Real.rpow_mul_natCast hm₀]
    norm_num
  rw [hmp]
  calc
    _ ≤ _ := h₀
    _ ≤ 8 * ℓ * (2 * K) ^ 3 * m ^ 4 * (D.card : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

private lemma cubic_norm_union (X Y Z : Finset ℝ) (hXY : Disjoint X Y) :
    (energy (X ∪ Y) Z 3) ^ (1 / 3 : ℝ) ≤
      (energy X Z 3) ^ (1 / 3 : ℝ) + (energy Y Z 3) ^ (1 / 3 : ℝ) := by
  classical
  let W := (X ∪ Y) - Z
  have hX : X - Z ⊆ W := sub_subset_sub subset_union_left Subset.rfl
  have hY : Y - Z ⊆ W := sub_subset_sub subset_union_right Subset.rfl
  have hsplit (z : ℝ) : dif (X ∪ Y) Z z = dif X Z z + dif Y Z z := by
    simp only [weight_dif_eq, ← Nat.cast_add]
    congr 1
    rw [← card_union_of_disjoint]
    · apply congrArg Finset.card
      ext b
      simp only [mem_filter, mem_union]
      tauto
    · refine disjoint_left.mpr ?_
      intro b hb hb'
      exact disjoint_left.mp hXY (mem_filter.mp hb).2 (mem_filter.mp hb').2
  rw [energy_on _ _ W (by norm_num : (0 : ℝ) < 3) Subset.rfl,
    energy_on X _ W (by norm_num : (0 : ℝ) < 3) hX,
    energy_on Y _ W (by norm_num : (0 : ℝ) < 3) hY]
  simpa only [moment, hsplit] using Real.Lp_add_le_of_nonneg (s := W)
    (f := dif X Z) (g := dif Y Z) (by norm_num : (1 : ℝ) ≤ 3)
    (fun z _ => dif_nonneg _ _ z) (fun z _ => dif_nonneg _ _ z)

open Classical in
private lemma regular_subset {K : ℝ} (hK : 1 ≤ K) (hgrid : GridBound K)
    (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (h₄ : 4 ≤ A.card)
    {m ℓ : ℝ} (hm : 0 < m) (hℓ : (bins A.card : ℝ) ≤ ℓ)
    (hp : ((A * A).card : ℝ) ≤ m) (hs : ((A + A).card : ℝ) ≤ m)
    (hlarge : (64 * (32 * 2848)) * ℓ ^ 2 * m ^ 4 < (A.card : ℝ) ^ 6) :
    ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∀ D : Finset ℝ,
      (energy B D 3) ^ (1 / 3 : ℝ) ≤
        (4 * K * 2 ^ 19 * Real.sqrt (256 * overlapConstant K * 2848 ^ 8)) *
          ℓ ^ 8 * m ^ (83 / 6 : ℝ) / (A.card : ℝ) ^ 18 *
          (D.card : ℝ) ^ (2 / 3 : ℝ) := by
  let n : ℝ := A.card
  let c := 256 * overlapConstant K * 2848 ^ 8
  let C := 4 * K * (2 : ℝ) ^ 19 * Real.sqrt c * ℓ ^ 8 * m ^ (83 / 6 : ℝ) / n ^ 19
  let P := A * A
  have hℓ₁ : 1 ≤ ℓ := (one_le_bins _).trans hℓ
  have hℓ₀ := zero_lt_one.trans_le hℓ₁
  have hc : 0 < c := by unfold c overlapConstant; positivity
  have hn : 0 < n := Nat.cast_pos.mpr (by omega)
  have hP (p : ℝ) (hp : p ∈ P) : p ≠ 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hp
    exact (mul_pos (hA _ ha) (hA _ hb)).ne'
  have hAP : A.card ≤ P.card := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact card_le_card_of_injOn (a * ·) (fun b hb => mul_mem_mul ha hb)
      (fun _ _ _ _ h => mul_left_cancel₀ (hA _ ha).ne' h)
  let good (X : Finset ℝ) : Prop := ∀ D : Finset ℝ,
    (energy X D 3) ^ (1 / 3 : ℝ) ≤ C * (X.card : ℝ) * (D.card : ℝ) ^ (2 / 3 : ℝ)
  have hslice (X : Finset ℝ) (hX : X ⊆ A) (hx : A.card ≤ 2 * X.card) :
      ∃ U ⊆ X, U.Nonempty ∧ good U := by
    have hX₂ : 2 ≤ X.card := by omega
    have hx' : n ≤ 2 * (X.card : ℝ) := by dsimp only [n]; exact_mod_cast hx
    have hXlarge : (32 * 2848) * ℓ ^ 2 * m ^ 4 < (X.card : ℝ) ^ 6 := by
      apply (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 64)).mp
      calc
        _ = (64 * (32 * 2848)) * ℓ ^ 2 * m ^ 4 := by ring
        _ < n ^ 6 := hlarge
        _ ≤ (2 * (X.card : ℝ)) ^ 6 := by gcongr
        _ = _ := by ring
    obtain ⟨a, ha, U, hU, t, hUne, ht, hrep, hb⟩ :=
      rich_slice hK hgrid X P (fun a ha => hA a (hX ha)) hX₂ (mul_subset_mul hX hX)
        hm ((Nat.cast_le.mpr (bins_mono (card_le_card hX))).trans hℓ) hp
        ((Nat.cast_le.mpr (card_le_card (add_subset_add hX hX))).trans hs) hXlarge
    refine ⟨U, hU, hUne, fun D => ?_⟩
    have hnorm := quotient_cubic_norm (zero_le_one.trans hK) hgrid P U D
      ((card_le_card (hU.trans hX)).trans hAP) hP
      (hA a (hX ha)).ne' ht.le
      ((Nat.cast_le.mpr (bins_mono (card_le_card (hU.trans hX)))).trans hℓ) hp hrep
    have hsqr : (X.card : ℝ) ^ 19 ≤
        Real.sqrt c * ℓ ^ (15 / 2 : ℝ) * m ^ (25 / 2 : ℝ) * ((U.card : ℝ) * t) := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [← pow_mul]
      have tmp (z : ℝ) (hz : 0 ≤ z) (j : ℕ) :
          (z ^ ((j : ℝ) / 2)) ^ (2 : ℕ) = z ^ j := by
        rw [← Real.rpow_mul_natCast hz, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
          Real.rpow_natCast]
      have hℓsq := tmp ℓ hℓ₀.le 15
      have hmsq := tmp m hm.le 25
      simp only [Nat.cast_ofNat] at hℓsq hmsq
      simp only [mul_pow, Real.sq_sqrt hc.le, hℓsq, hmsq]
      simpa only [c, mul_pow] using hb
    have hn19 : n ^ 19 ≤
        ((2 : ℝ) ^ 19 * Real.sqrt c * ℓ ^ (15 / 2 : ℝ) * m ^ (25 / 2 : ℝ) *
          (U.card : ℝ)) * t := by
      calc
        _ ≤ (2 * (X.card : ℝ)) ^ 19 := by gcongr
        _ ≤ (2 : ℝ) ^ 19 *
            (Real.sqrt c * ℓ ^ (15 / 2 : ℝ) * m ^ (25 / 2 : ℝ) * ((U.card : ℝ) * t)) := by
          rw [mul_pow]
          gcongr
        _ = _ := by ring
    apply (mul_le_mul_iff_right₀ (pow_pos hn 19)).mp
    calc
      _ ≤ ((2 : ℝ) ^ 19 * Real.sqrt c * ℓ ^ (15 / 2 : ℝ) * m ^ (25 / 2 : ℝ) *
          (U.card : ℝ)) * (t * (energy U D 3) ^ (1 / 3 : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn19 (Real.rpow_nonneg (energy_nonneg _ _ _) _)
      _ ≤ ((2 : ℝ) ^ 19 * Real.sqrt c * ℓ ^ (15 / 2 : ℝ) * m ^ (25 / 2 : ℝ) * (U.card : ℝ)) *
          ((4 * K) * ℓ ^ (1 / 3 : ℝ) * m ^ (4 / 3 : ℝ) * (D.card : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (4 * K * 2 ^ 19 * Real.sqrt c) * (ℓ ^ (15 / 2 : ℝ) * ℓ ^ (1 / 3 : ℝ)) *
          (m ^ (25 / 2 : ℝ) * m ^ (4 / 3 : ℝ)) * U.card * (D.card : ℝ) ^ (2 / 3 : ℝ) := by ring
      _ ≤ n ^ 19 * (C * U.card * (D.card : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hℓ₀, ← Real.rpow_add hm]
        have he : (25 / 2 + 4 / 3 : ℝ) = 83 / 6 := by norm_num
        rw [he]
        have hL : ℓ ^ (15 / 2 + 1 / 3 : ℝ) ≤ ℓ ^ (8 : ℕ) := by
          rw [← Real.rpow_ofNat]
          exact Real.rpow_le_rpow_of_exponent_le hℓ₁ (by norm_num)
        have hC : n ^ 19 * C = (4 * K * 2 ^ 19 * Real.sqrt c) * ℓ ^ 8 * m ^ (83 / 6 : ℝ) := by
          dsimp only [C]
          field_simp
        rw [← mul_assoc, ← mul_assoc, hC]
        gcongr
  -- A maximal good set covers at least half of A. Otherwise a slice of its complement
  -- could be adjoined using the triangle inequality for the cubic norm.
  let F := A.powerset.filter good
  have hne : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun D => ?_⟩⟩
    simp [energy, moment]
  obtain ⟨B, hB, hmax⟩ := exists_max_image F card hne
  obtain ⟨hBA, hBg⟩ := mem_filter.mp hB
  have hsub : B ⊆ A := mem_powerset.mp hBA
  have hbig : A.card ≤ 2 * B.card := by
    by_contra! h
    have hsize : A.card ≤ 2 * (A \ B).card := by
      have := card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨U, hU, hUne, hUg⟩ := hslice (A \ B) sdiff_subset hsize
    have hdis : Disjoint B U :=
      disjoint_left.mpr fun x hx hxu => (mem_sdiff.mp (hU hxu)).2 hx
    have hgood : good (B ∪ U) := by
      intro D
      apply (cubic_norm_union _ _ _ hdis).trans
      rw [card_union_of_disjoint hdis, Nat.cast_add, mul_add, add_mul]
      exact add_le_add (hBg D) (hUg D)
    have hBU : B ∪ U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hsub (hU.trans sdiff_subset)), hgood⟩
    have hcard := hmax _ hBU
    rw [card_union_of_disjoint hdis] at hcard
    have := hUne.card_pos
    omega
  refine ⟨B, hsub, hbig, fun D => (hBg D).trans ?_⟩
  have hBn : (B.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hsub)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCn : C * n = 4 * K * 2 ^ 19 * Real.sqrt c * ℓ ^ 8 * m ^ (83 / 6 : ℝ) / n ^ 18 := by
    dsimp only [C]
    rw [div_mul_eq_mul_div, pow_succ' n 18]
    field_simp
  rw [← hCn]
  gcongr

end

-- Work in logarithms. Here n, m and b come from the original size, the maximum and the
-- subset size. The chosen difference class has log multiplicity δ and log size d.
-- Eliminating the energy terms leaves the ratio 1962/1469 with an additive error in k.
private lemma final_log_bound {n m b δ e e₂ e₃ u v d k : ℝ}
    (h₁ : 0 ≤ k) (h₂ : n ≤ b + k)
    (h₃ : e ≤ 12 / 7 * δ + d + k)
    (h₄ : 2 * δ + 2 * d + 2 * b ≤ e₃ + u + v + m - 2 * b + k)
    (h₅ : e₃ ≤ (83 / 2) * m - 52 * n + k)
    (h₆ : u ≤ 5 / 6 * d + (83 / 12) * m - 17 / 2 * n + k)
    (h₇ : v ≤ (89 / 6) * m - (98 / 5) * n + 7 / 15 * e + k)
    (h₈ : e₂ ≤ 7 / 9 * e + 2 / 9 * e₃)
    (h₉ : 4 * b ≤ e₂ + m) :
    1962 * n ≤ 1469 * m + 500 * k := by
  linarith

private lemma energy_three_log {B D : Finset ℝ} (hB : B.Nonempty) (hD : D.Nonempty)
    {J : ℝ} (hJ : 0 < J)
    (h : (energy B D 3) ^ (1 / 3 : ℝ) ≤ J * (D.card : ℝ) ^ (2 / 3 : ℝ)) :
    Real.log (energy B D 3) ≤ 3 * Real.log J + 2 * Real.log D.card := by
  have he := energy_pos B D hB hD 3
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hh := Real.log_le_log (Real.rpow_pos_of_pos he _) h
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at hh
  linarith only [hh]

private lemma energy_interp_log (B D : Finset ℝ) (hB : B.Nonempty) (hD : D.Nonempty)
    {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (ht' : t < 1) :
    Real.log (energy B D (t * p + (1 - t) * q)) ≤
      t * Real.log (energy B D p) + (1 - t) * Real.log (energy B D q) := by
  have h₁ := energy_pos B D hB hD p
  have h₂ := energy_pos B D hB hD q
  have hh := Real.log_le_log (energy_pos B D hB hD _)
    (energy_interpolate B D hp hq ht ht')
  simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh

private lemma bin_bound_log {n : ℕ} (hn : 0 < n) :
    (bins n : ℝ) ≤ (1 + (Real.log 2)⁻¹) * (1 + Real.log n) := by
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  have hl : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ h₂).mpr h
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp' := Real.log_nonneg hn₁
  dsimp only [bins]
  push_cast
  rw [div_eq_mul_inv] at hl
  nlinarith only [hl, hp', inv_pos.mpr h₂]

private lemma set_size_le_max (A : Finset ℝ) (hA : A.Nonempty) : A.card ≤ sumProductMaxCard A := by
  obtain ⟨a, ha⟩ := hA
  rw [sumProductMaxCard_eq]
  refine le_max_of_le_left ?_
  exact card_le_card_of_injOn (a + ·) (fun b hb => add_mem_add ha hb)
    (fun _ _ _ _ h => add_left_cancel h)

open Classical in
private lemma positive_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℝ, 4 ≤ A.card → (∀ a ∈ A, 0 < a) →
      1962 * Real.log A.card ≤
        1469 * Real.log (sumProductMaxCard A) + C * (1 + Real.log (bins A.card)) := by
  obtain ⟨K, hK, hgrid⟩ := incidence_bound
  let M : ℝ := 4 * K * 2 ^ 19 * Real.sqrt (256 * overlapConstant K * 2848 ^ 8)
  have hM : 1 ≤ M := by
    unfold M overlapConstant
    have hh : 1 ≤ 256 * (128 * 3 ^ 5 * 4 ^ 7 * (2 * K) ^ 3) * 2848 ^ 8 := by
      have hpow : 1 ≤ (2 * K) ^ 3 := one_le_pow₀ (by linarith)
      linarith only [hpow]
    have hh' : 1 ≤ Real.sqrt (256 * (128 * 3 ^ 5 * 4 ^ 7 * (2 * K) ^ 3) * 2848 ^ 8) := by
      simpa using Real.sqrt_le_sqrt hh
    have hh'' : 1 ≤ (4 * K * 2 ^ 19 : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le hh'' hh'
  let R : ℝ := 64 * (1 + Real.log 32 + Real.log M)
  have hlog32 : 0 ≤ Real.log (32 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hR : 64 ≤ R := by dsimp [R]; linarith
  let Q : ℝ := (64 * (32 * 2848))
  have hQ : 1 ≤ Q := by norm_num [Q]
  let C := 500 * R + 654 + 327 * Real.log Q
  have hC : 0 ≤ C := by dsimp [C]; linarith [Real.log_nonneg hQ]
  refine ⟨C, hC, ?_⟩
  intro A hA ha
  let n : ℝ := A.card
  let m : ℝ := sumProductMaxCard A
  let ℓ : ℝ := bins A.card
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr hAne.card_pos
  have hn := zero_lt_one.trans_le hn₁
  have hℓ₁ : 1 ≤ ℓ := one_le_bins _
  have hℓ := zero_lt_one.trans_le hℓ₁
  have hm₁ : 1 ≤ m := hn₁.trans (Nat.cast_le.mpr (set_size_le_max A hAne))
  have hm := zero_lt_one.trans_le hm₁
  have hlogℓ := Real.log_nonneg hℓ₁
  have hp : ((A * A).card : ℝ) ≤ m := by
    dsimp only [m]
    rw [sumProductMaxCard_eq]
    exact_mod_cast le_max_right _ _
  have hs : ((A + A).card : ℝ) ≤ m := by
    dsimp only [m]
    rw [sumProductMaxCard_eq]
    exact_mod_cast le_max_left _ _
  by_cases hlarge : Q * ℓ ^ 2 * m ^ 4 < n ^ 6
  swap
  · have h := Real.log_le_log (pow_pos hn 6) (le_of_not_gt hlarge)
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at h
    change 1962 * Real.log n ≤ 1469 * Real.log m + C * (1 + Real.log ℓ)
    have hc₁ : 654 ≤ C := by dsimp only [C]; linarith [Real.log_nonneg hQ]
    have hc₂ : 327 * Real.log Q ≤ C := by dsimp only [C]; linarith
    linarith only [h, Real.log_nonneg hm₁, hc₂, mul_le_mul_of_nonneg_right hc₁ hlogℓ]
  obtain ⟨A₀, hA₀, hA₀size, hregular⟩ :=
    regular_subset hK hgrid A ha hA hm le_rfl hp hs hlarge
  have hA₀ne : A₀.Nonempty := card_pos.mp (by omega)
  obtain ⟨B, hB, hBsize, hpop⟩ := select_rich A₀ hA₀ne
  have hBne : B.Nonempty := card_pos.mp (by omega)
  let b : ℝ := B.card
  have hb : 0 < b := Nat.cast_pos.mpr hBne.card_pos
  have hbs : b ≤ n := Nat.cast_le.mpr (card_le_card (hB.trans hA₀))
  have hbn : n ≤ 4 * b := by
    dsimp only [n, b]
    exact_mod_cast (by omega : A.card ≤ 4 * B.card)
  have hlogB : Real.log b ≤ Real.log n := Real.log_le_log hb hbs
  have hlogn : Real.log n ≤ Real.log 4 + Real.log b := by
    have h := Real.log_le_log hn hbn
    rwa [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hb.ne'] at h
  let L : ℝ := 32 * bins A₀.card
  let S := popular B L
  let U := richPart B S
  have hL : 32 ≤ L := le_mul_of_one_le_right (by norm_num) (one_le_bins _)
  have hL₀ : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hLℓ : L ≤ 32 * ℓ := by
    dsimp only [L, ℓ]
    gcongr
    exact_mod_cast bins_mono (card_le_card hA₀)
  have hu : U.Nonempty := by
    by_contra! h
    have hpop' := richPart_size B hBne hL₀
    change b ≤ (U.card : ℝ) + 4 * b / L at hpop'
    rw [h, card_empty, Nat.cast_zero, zero_add, le_div_iff₀ hL₀] at hpop'
    linarith only [hpop', hb, mul_le_mul_of_nonneg_left hL hb.le]
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ := hu
    have ht : 3 * B.card ≤ 4 * (neighbors B S u).card := (mem_filter.mp hu).2
    obtain ⟨v, hv⟩ := card_pos.mp (by have := hBne.card_pos; omega :
      0 < (neighbors B S u).card)
    exact ⟨u + v, (mem_filter.mp hv).2⟩
  let f (x : ℝ) := (fiber (U ×ˢ U) (fun p => p.1 - p.2) x).card
  have hf (x) (hx : x ∈ U - U) : 0 < f x ∧ f x ≤ U.card := by
    refine ⟨?_, dif_le_card _ _ _⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
  obtain ⟨i, _, hi⟩ := exists_band (U - U) f U.card hf (by norm_num : (0 : ℝ) ≤ 12 / 7)
  let D := band (U - U) f i
  let d : ℝ := D.card
  let t := (2 : ℝ) ^ i
  have ht : 0 < t := by dsimp [t]; positivity
  have hi' : energy U U (12 / 7) ≤ (bins U.card : ℝ) * (2 * t) ^ (12 / 7 : ℝ) * d := hi
  have hDne : D.Nonempty := by
    by_contra! h
    simp only [d, h, card_empty, Nat.cast_zero, mul_zero] at hi'
    exact (energy_pos U U hu hu _).not_ge hi'
  have hd : 0 < d := Nat.cast_pos.mpr hDne.card_pos
  let J := M * ℓ ^ 8 * m ^ (83 / 6 : ℝ) / n ^ 18
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJlog : Real.log J = Real.log M + 8 * Real.log ℓ + 83 / 6 * Real.log m -
      18 * Real.log n := by
    dsimp only [J]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Real.log_rpow]
    ring
  have hreg (D : Finset ℝ) :
      (energy B D 3) ^ (1 / 3 : ℝ) ≤ J * (D.card : ℝ) ^ (2 / 3 : ℝ) :=
    (Real.rpow_le_rpow (energy_nonneg _ _ _) (energy_mono hB Subset.rfl (by norm_num))
      (by norm_num)).trans (hregular D)
  have hs' : ((B + B).card : ℝ) ≤ m :=
    (Nat.cast_le.mpr (card_le_card (add_subset_add (hB.trans hA₀) (hB.trans hA₀)))).trans hs
  have hs₀ : 0 < ((B + B).card : ℝ) := by
    obtain ⟨x, hx⟩ := hBne
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x + x, add_mem_add hx hx⟩)
  have hℓB : (bins B.card : ℝ) ≤ ℓ := by
    dsimp only [ℓ]
    exact_mod_cast bins_mono (card_le_card (hB.trans hA₀))
  have hℓU : (bins U.card : ℝ) ≤ ℓ :=
    (Nat.cast_le.mpr (bins_mono (card_le_card (filter_subset _ _ : U ⊆ B)))).trans hℓB
  -- The common error k absorbs constants and powers of the number of dyadic classes.
  let k := R * (1 + Real.log ℓ)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hk₁ : 64 + 64 * Real.log 32 + 64 * Real.log M + 64 * Real.log ℓ ≤ k := by
    dsimp only [k, R]
    nlinarith only [mul_nonneg (add_nonneg hlog32 hlogM) hlogℓ]
  let e := Real.log (energy B B (12 / 7))
  let e₃ := Real.log (energy B B 3)
  let u := Real.log ((energy B D (3 / 2)) ^ (2 / 3 : ℝ))
  let v := Real.log ((energy S B 3) ^ (1 / 3 : ℝ))
  have he : e ≤ 12 / 7 * Real.log t + Real.log d + k := by
    have hh : energy B B (12 / 7) ≤ 2 * ℓ * (2 * t) ^ (12 / 7 : ℝ) * d := calc
      _ ≤ 2 * energy U U (12 / 7) := hpop
      _ ≤ 2 * ((bins U.card : ℝ) * (2 * t) ^ (12 / 7 : ℝ) * d) := by gcongr
      _ ≤ _ := by rw [← mul_assoc, ← mul_assoc]; gcongr
    have h := Real.log_le_log (energy_pos B B hBne hBne _) hh
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h
    change Real.log (energy B B _) ≤ _
    linarith only [h, hk₁, h32, hlog2, hlogℓ, hlogM]
  have h₃ := energy_three_log hBne hBne hJ (hreg B)
  have hv₃ : e₃ ≤ (83 / 2) * Real.log m - 52 * Real.log n + k := by
    change Real.log (energy B B 3) ≤ _
    linarith only [h₃, hJlog, hlogB, hk₁, hlogM, hlogℓ, hlog32]
  have hu' : u ≤ 5 / 6 * Real.log d + (83 / 12) * Real.log m -
      17 / 2 * Real.log n + k := by
    have hi := energy_interp_log B D hBne hDne (p := 3) (q := 1) (t := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl := energy_three_log hBne hDne hJ (hreg D)
    have hx : (1 / 4 * 3 + (1 - 1 / 4) * 1 : ℝ) = 3 / 2 := by norm_num
    rw [hx, energy_one, Real.log_mul hb.ne' hd.ne'] at hi
    dsimp only [u]
    rw [Real.log_rpow (energy_pos B D hBne hDne _)]
    linarith only [hi, hl, hJlog, hlogB, hk₁, hlogM, hlogℓ, hlog32]
  have hv' : v ≤ (89 / 6) * Real.log m - (98 / 5) * Real.log n + 7 / 15 * e + k := by
    have hi := energy_interp_log B B hBne hBne (p := 12 / 7) (q := 1) (t := 7 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx : (7 / 10 * (12 / 7) + (1 - 7 / 10) * 1 : ℝ) = 3 / 2 := by norm_num
    rw [hx, energy_one, Real.log_mul hb.ne' hb.ne'] at hi
    have hE := energy_pos B B hBne hBne (3 / 2)
    have hv₀ := (popular_cubic_bound B hBne hL₀.le hJ.le hreg).trans (by
      have hh : (L * ((B + B).card : ℝ) / b ^ 2) * (2 * bins B.card * J) *
          (energy B B (3 / 2)) ^ (2 / 3 : ℝ) ≤
          (32 * ℓ * m / b ^ 2) * (2 * ℓ * J) * (energy B B (3 / 2)) ^ (2 / 3 : ℝ) := by
        gcongr
      exact hh)
    have hvlog := Real.log_le_log (Real.rpow_pos_of_pos (energy_pos S B hS hBne _) _) hv₀
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
      Real.log_rpow] at hvlog
    change Real.log ((energy S B 3) ^ (1 / 3 : ℝ)) ≤ _
    change _ ≤ (7 / 10) * e + (1 - 7 / 10) * (Real.log b + Real.log b) at hi
    linarith only [hvlog, hi, hJlog, hlogn, h4, h32, hk₁, hlog2, hlogM, hlogℓ]
  have hcontact : 2 * Real.log t + 2 * Real.log d + 2 * Real.log b ≤
      e₃ + u + v + Real.log m - 2 * Real.log b + k := by
    let q := ∑ x ∈ D, dif S S x
    have hlow := popular_diff_lower B S D
    have hb' : t * d ≤ ∑ x ∈ D, dif U U x := by
      calc
        _ = ∑ _x ∈ D, t := by simp [d, mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          change (2 : ℝ) ^ i ≤ (f x : ℝ)
          exact_mod_cast (band_bounds hx (hf _ (mem_filter.mp hx).1).1).1
    have hl : (b * (t * d)) ^ 2 ≤ 4 * energy B B 3 * q := by
      refine (pow_le_pow_left₀ (by positivity) ?_ _).trans hlow
      exact mul_le_mul_of_nonneg_left hb' hb.le
    have hU := energy_pos B D hBne hDne (3 / 2)
    have hV := energy_pos S B hS hBne 3
    have hB3 := energy_pos B B hBne hBne 3
    have hprod : (b * (t * d)) ^ 2 * b ^ 2 ≤
        4 * energy B B 3 * (32 * ℓ * m) *
          ((energy B D (3 / 2)) ^ (2 / 3 : ℝ) * (energy S B 3) ^ (1 / 3 : ℝ)) := by
      calc
        _ ≤ 4 * energy B B 3 * q * b ^ 2 := by gcongr
        _ = 4 * energy B B 3 * (b ^ 2 * q) := by ring
        _ ≤ 4 * energy B B 3 * (L * ((B + B).card : ℝ) *
            ((energy B D (3 / 2)) ^ (2 / 3 : ℝ) * (energy S B 3) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (popular_diff_upper B D L hL₀.le) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
    have hlog := Real.log_le_log (by positivity : 0 < (b * (t * d)) ^ 2 * b ^ 2) hprod
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at hlog
    change _ ≤ Real.log 4 + e₃ + (Real.log 32 + Real.log ℓ + Real.log m) + (u + v) at hlog
    linarith only [hlog, h4, h32, hk₁, hlog2, hlogM, hlogℓ]
  have hinter : Real.log (energy B B 2) ≤ 7 / 9 * e + 2 / 9 * e₃ := by
    have h := energy_interp_log B B hBne hBne (p := 12 / 7) (q := 3) (t := 7 / 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : (7 / 9 * (12 / 7) + (1 - 7 / 9) * 3 : ℝ) = 2 := by norm_num
    rw [heq] at h
    change _ ≤ 7 / 9 * e + (1 - 7 / 9) * e₃ at h
    linarith only [h]
  have hCS : 4 * Real.log b ≤ Real.log (energy B B 2) + Real.log m := by
    have henergy : b ^ 2 * b ^ 2 ≤ ((B + B).card : ℝ) * (B.addEnergy B : ℝ) := by
      dsimp only [b]
      exact_mod_cast le_card_add_mul_addEnergy B B
    have h₂ : 0 < energy B B 2 := energy_pos B B hBne hBne 2
    rw [← energy_two] at henergy
    have hh := henergy.trans (mul_le_mul_of_nonneg_right hs' h₂.le)
    have hhlog := Real.log_le_log (by positivity : 0 < b ^ 2 * b ^ 2) hh
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at hhlog
    linarith only [hhlog]
  have hnb : Real.log n ≤ Real.log b + k := by
    linarith only [hlogn, h4, h32, hk₁, hlog2, hlogM, hlogℓ]
  have hfinal := final_log_bound hk hnb he hcontact hv₃ hu' hv' hinter hCS
  change 1962 * Real.log n ≤ 1469 * Real.log m + C * (1 + Real.log ℓ)
  refine hfinal.trans ?_
  have hCR : 500 * R ≤ C := by
    dsimp only [C]
    linarith only [Real.log_nonneg hQ]
  dsimp only [k]
  rw [← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hCR (by positivity))

private lemma max_mono {A B : Finset ℝ} (h : A ⊆ B) :
    sumProductMaxCard A ≤ sumProductMaxCard B := by
  rw [sumProductMaxCard_eq, sumProductMaxCard_eq]
  exact max_le_max (card_le_card (add_subset_add h h)) (card_le_card (mul_subset_mul h h))

private lemma max_neg (A : Finset ℝ) : sumProductMaxCard (-A) = sumProductMaxCard A := by
  have h : -A + -A = -(A + A) := by simp
  simp only [sumProductMaxCard_eq, h, card_neg, neg_mul_neg]

-- After removing zero, reflect the negative part if it is larger than the positive part.
private lemma positive_piece (A : Finset ℝ) :
    ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ A.card ≤ 2 * B.card + 1 ∧ B.card ≤ A.card ∧
      sumProductMaxCard B ≤ sumProductMaxCard A := by
  classical
  let E := A.erase 0
  let P := E.filter (0 < ·)
  let N := E.filter (fun a => ¬ 0 < a)
  have hE : E ⊆ A := erase_subset _ _
  have hP : P ⊆ E := filter_subset _ _
  have hN : N ⊆ E := filter_subset _ _
  have hcard : P.card + N.card = E.card := card_filter_add_card_filter_not _
  have hE' : A.card ≤ E.card + 1 := by
    by_cases h : 0 ∈ A
    · exact (card_erase_add_one h).symm.le
    · simp [E, erase_eq_of_notMem h]
  rcases le_total N.card P.card with h | h
  · exact ⟨P, fun x hx => (mem_filter.mp hx).2, by omega, card_le_card (hP.trans hE),
      max_mono (hP.trans hE)⟩
  · refine ⟨-N, ?_, ?_, ?_, (max_neg N).trans_le (max_mono (hN.trans hE))⟩
    · intro x hx
      have hm := mem_neg'.mp hx
      have hx₀ := (mem_erase.mp (hN hm)).1
      have hx' := (mem_filter.mp hm).2
      linarith [lt_of_le_of_ne (le_of_not_gt hx') hx₀]
    · rw [card_neg]
      omega
    · rw [card_neg]
      exact card_le_card (hN.trans hE)

private lemma eventual_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℝ, A.card = j →
      1962 * Real.log j ≤
        1469 * Real.log (sumProductMaxCard A) + C * Real.log (1 + Real.log j) := by
  obtain ⟨C, hC, hpos⟩ := positive_log_bound
  let D := 1 + (Real.log 2)⁻¹
  have hD : 1 ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
  have hD₀ := zero_lt_one.trans_le hD
  have hDlog := Real.log_nonneg hD
  have h₃ : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨C * (2 + Real.log D) + 1962 * Real.log 3, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => Real.log (1 + Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 ht)
  filter_upwards [eventually_ge_atTop (12 : ℕ), ht'.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn hlog A hA
  obtain ⟨B, hBpos, hBcard, hBA, hM⟩ := positive_piece A
  have hB₄ : 4 ≤ B.card := by omega
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBn : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM' : Real.log (sumProductMaxCard B : ℝ) ≤ Real.log (sumProductMaxCard A : ℝ) :=
    Real.log_le_log (hBn.trans_le (Nat.cast_le.mpr (set_size_le_max B hBne))) (Nat.cast_le.mpr hM)
  have hlogn : Real.log (n : ℝ) ≤ Real.log 3 + Real.log (B.card : ℝ) := by
    have hh : (n : ℝ) ≤ 3 * (B.card : ℝ) := by
      exact_mod_cast (show n ≤ 3 * B.card by omega)
    simpa only [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hBn.ne'] using Real.log_le_log hn' hh
  have hbin : Real.log (bins B.card : ℝ) ≤ Real.log D + Real.log (1 + Real.log (n : ℝ)) := by
    have hbinpos : 0 < (bins B.card : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hbn : 0 < 1 + Real.log (n : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have h := Real.log_le_log hbinpos
      ((Nat.cast_le.mpr (bins_mono (hA ▸ hBA))).trans (bin_bound_log (by omega : 0 < n)))
    rw [← Real.log_mul hD₀.ne' hbn.ne']
    exact h
  have hc := mul_le_mul_of_nonneg_left hbin hC
  have h := hpos B hB₄ hBpos
  have hsmall : C * (1 + Real.log D) + 1962 * Real.log 3 ≤
      (C * (1 + Real.log D) + 1962 * Real.log 3) * Real.log (1 + Real.log (n : ℝ)) :=
    le_mul_of_one_le_right (by positivity) hlog
  linarith only [hc, h, hlogn, hM', hsmall]

private lemma limit_of_log_bound {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℝ, A.card = j →
      1962 * Real.log j ≤
        1469 * Real.log (sumProductMaxCard A) + C * Real.log (1 + Real.log j)) :
    cushmanCurrentLowerBound := by
  change (4 : ℝ) / 3 + 10 / 4407 ≤ sumProductExponent
  apply (le_liminf_iff' sumProductLevelMinimum_isBoundedUnder_le.isCoboundedUnder_ge
    sumProductLevelMinimum_isBoundedUnder_ge).2
  intro s hs
  let ε : ℝ := (1962 - 1469 * s) / (C + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log (1 + x) ≤ ε * x := by
    have ht : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
      (half_pos hε)).filter_mono (le_refl _)
    have h' := ht.eventually h
    filter_upwards [h', eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    have hpos : 0 ≤ 1 + x := by linarith
    have hx' : Real.log (1 + x) ≤ ε / 2 * (1 + x) := by
      simpa only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hpos,
        abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + x))] using hx
    exact hx'.trans (by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hx₁)])
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, ht.eventually hsmall, eventually_ge_atTop 2] with j hj hj' hj₂
  obtain ⟨A, hA, hmin⟩ := (sumProductLevelMinimum_isLeast j).1
  have hlog : 0 < Real.log (j : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < j by omega))
  rw [hmin, sumProductRatio_eq, hA, le_div_iff₀ hlog]
  have he : C * ε ≤ 1962 - 1469 * s := by
    have hh : (C + 1) * ε = 1962 - 1469 * s := by
      dsimp only [ε]
      field_simp
    nlinarith only [hh, hε]
  have h₁ := mul_le_mul_of_nonneg_left hj' hC
  have h₂ := mul_le_mul_of_nonneg_right he hlog.le
  have h₃ := hj A hA
  nlinarith only [h₁, h₂, h₃]

/--
**Cushman's lower bound for the real sum-product exponent.** The real sum-product exponent $C$ is
at least $4/3 + 10/4407$. Here, for a finite set $A \subset \mathbb{R}$, $A + A$ and $A \cdot A$
are the sets of sums $a + b$ and products $ab$ with $a, b \in A$, and
$M(A) = \max(|A + A|, |A \cdot A|)$; for $n \ge 2$, $m(n)$ is the minimum of
$\log M(A) / \log |A|$ over all $A \subset \mathbb{R}$ with $|A| = n$; and
$C = \liminf_{n \to \infty} m(n)$.

Cushman (arXiv:2512.13849) proves $M(A) \gg_\varepsilon |A|^{4/3 + 10/4407 - \varepsilon}$ for
every finite $A \subset \mathbb{R}$; Optimization Problems 84b lists this as the current record.

Source: Paul Erdős and Endre Szemerédi, On sums and products of integers, Studies in Pure
Mathematics (1983), 213-218, https://doi.org/10.1007/978-3-0348-5438-2_19; György Elekes, On the
number of sums and products, Acta Arithmetica 81 (1997), no. 4, 365-367,
https://doi.org/10.4064/aa-81-4-365-367; József Solymosi, On the number of sums and products,
Bulletin of the London Mathematical Society 37 (2005), no. 4, 491-494,
https://doi.org/10.1112/S0024609305004261; József Solymosi, Bounding multiplicative energy by
the sumset, Advances in Mathematics 222 (2009), no. 2, 402-408,
https://doi.org/10.1016/j.aim.2009.04.006; Misha Rudnev and Sophie Stevens, An update on the
sum-product problem, Mathematical Proceedings of the Cambridge Philosophical Society 173 (2022),
no. 2, 411-430, https://arxiv.org/abs/2005.11145; Thomas F. Bloom, A history of the sum-product
problem, https://thomasbloom.org/notes/sumproduct.html; Adam Cushman, A note on the sum-product
problem and the convex sumset problem, arXiv:2512.13849 (2025),
https://arxiv.org/abs/2512.13849; Thomas F. Bloom, Will Sawin, Carl Schildkraut, and Dmitrii
Zhelezov, The sum-product conjecture is false for real numbers, arXiv:2605.28781 (2026),
https://arxiv.org/abs/2605.28781; Optimization Problems, record 84b, Sum-product exponent for
the reals, tables of known upper and lower bounds (source commit
2c1968cd520b60f1cf3cf50749f7285e800e4e15),
https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/84b.md.
Moved from `OpenConjectures/Combinatorics/RealSumProductExponent`.
-/
public theorem cushmanCurrentLowerBound_holds : cushmanCurrentLowerBound
    := by
  obtain ⟨C, hC, h⟩ := eventual_log_bound
  exact limit_of_log_bound hC h

end MathlibExt.Combinatorics.RealSumProductExponentWanted
