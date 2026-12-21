/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import MathlibExt.LinearAlgebra.Matrix.FinPowReindex

/-!
# A finite construction for the square exponent

We derive the numerical bound here, rather than formalizing the historical proof.

* `large_matching` selects `2 ^ 1000` ordered partitions of `1200` positions into three
  sets of size `400`. Taking the first, second and third sets from independently chosen
  partitions gives a partition only if all three choices agree.
* `batch_of_matching` uses each set as the blank positions of one input to a trilinear
  form. A signed ten-term formula per position checks equality of the other two digits
  when one input is blank, and vanishes when two or more are blank. This gives
  `2 ^ 1000` independent products of size `8 ^ 400` with `10 ^ 1200` terms in total.
* `batch_power` groups the terms of an outer decomposition into batches of `p` terms.
  If each batch costs `p * r` terms, each level multiplies the rank bound by `r`.
  After thirty levels we have size `2 ^ 36000` and rank at most `2 ^ 90590`. We apply
  `squareMatrixMultiplicationCircuitExponent_le_logb` to this one finite decomposition.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Finset MatrixMultiplicationExponent

universe u

/-! ### Isolating balanced partitions -/

section Hashing

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]

-- Fix the weights outside one coordinate of the symmetric difference. At most
-- one value at that coordinate makes the two subset sums equal.
open scoped Classical in
private theorem collision_bound (s t : Finset I) (hne : s ≠ t) :
    #{w : I → G | ∑ i ∈ s, w i = ∑ i ∈ t, w i} * Fintype.card G ≤ Fintype.card (I → G) := by
  classical
  wlog h : ¬s ⊆ t generalizing s t
  · have h' : ¬t ⊆ s := fun ht => hne (Subset.antisymm (not_not.mp h) ht)
    simpa only [eq_comm (a := ∑ i ∈ t, _)] using this t s hne.symm h'
  obtain ⟨i, hi, hit⟩ := not_subset.mp h
  rw [← card_univ, ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun p => Function.update p.1 i p.2) (fun _ _ => mem_univ _)
  rintro ⟨w, a⟩ hw ⟨v, b⟩ hv he
  change Function.update w i a = Function.update v i b at he
  have hab : a = b := by simpa using congrFun he i
  have h₁ := (mem_filter.mp (mem_product.mp hw).1).2
  have h₂ := (mem_filter.mp (mem_product.mp hv).1).2
  have ht := congrArg (fun f : I → G => ∑ j ∈ t, f j) he
  rw [sum_update_of_notMem hit, sum_update_of_notMem hit] at ht
  have hs := congrArg (fun f : I → G => ∑ j ∈ s, f j) he
  rw [sum_update_of_mem hi, sum_update_of_mem hi, hab, add_right_inj] at hs
  refine Prod.ext (funext fun j => ?_) hab
  by_cases hj : j = i
  · subst j
    have hwv : ∑ j ∈ s, w j = ∑ j ∈ s, v j := h₁.trans (ht.trans h₂.symm)
    rw [← add_sum_erase _ _ hi, ← add_sum_erase s v hi, ← sdiff_singleton_eq_erase, hs,
      sdiff_singleton_eq_erase, add_left_inj] at hwv
    exact hwv
  · simpa [Function.update_of_ne hj] using congrFun he j

private def Isolated (w : I → G) (s t : Finset I) : Prop :=
  ∀ r ⊆ sᶜ, ∑ i ∈ r, w i = ∑ i ∈ t, w i → r = t

open scoped Classical in
private theorem not_isolated_bound (s t : Finset I) :
    #{w : I → G | ¬Isolated w s t} * Fintype.card G ≤ 2 ^ #sᶜ * Fintype.card (I → G) := by
  let C (r : Finset I) : Finset (I → G) := {w | ∑ i ∈ r, w i = ∑ i ∈ t, w i}
  let R := sᶜ.powerset.erase t
  have sub : {w ∈ (univ : Finset (I → G)) | ¬Isolated w s t} ⊆ R.biUnion C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Isolated at h
    push Not at h
    obtain ⟨r, hr, he, hne⟩ := h
    exact mem_biUnion.mpr ⟨r, mem_erase.mpr ⟨hne, mem_powerset.mpr hr⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  refine (sum_le_sum fun r hr => collision_bound r t (mem_erase.mp hr).1 (G := G)).trans ?_
  rw [sum_const, smul_eq_mul, ← card_powerset]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

private def edges (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (powersetCard n (univ : Finset I)).biUnion fun s => {s} ×ˢ powersetCard n sᶜ

private theorem edge_count {n : ℕ} (hI : Fintype.card I = 3 * n) :
    #(edges I n) = (3 * n).choose n * (2 * n).choose n := by
  unfold edges
  rw [card_biUnion]
  · convert sum_const_nat (m := (2 * n).choose n)
      (s := powersetCard n (univ : Finset I))
      (f := fun s => #({s} ×ˢ powersetCard n sᶜ)) (fun s hs => ?_) using 1
    · rw [card_powersetCard, card_univ, hI]
    · rw [card_product, card_singleton, one_mul, card_powersetCard, card_compl,
        (mem_powersetCard.mp hs).2, hI, show 3 * n - n = 2 * n by omega]
  · intro s _ t _ hst
    refine disjoint_left.mpr fun x hx hy => hst ?_
    exact (mem_singleton.mp (mem_product.mp hx).1).symm.trans
      (mem_singleton.mp (mem_product.mp hy).1)

private def third (e : Finset I × Finset I) := (e.1 ∪ e.2)ᶜ

private theorem edge_spec {n : ℕ} (hI : Fintype.card I = 3 * n)
    {e : Finset I × Finset I} (he : e ∈ edges I n) :
    #e.1 = n ∧ #e.2 = n ∧ #(third e) = n ∧ Disjoint e.1 e.2 := by
  obtain ⟨s, hs, hp⟩ := mem_biUnion.mp he
  obtain ⟨heq, ht⟩ := mem_product.mp hp
  rw [← mem_singleton.mp heq] at hs ht
  have hx := (mem_powersetCard.mp hs).2
  obtain ⟨hy, hz⟩ := mem_powersetCard.mp ht
  have hd := subset_compl_iff_disjoint_left.mp hy
  exact ⟨hx, hz, by rw [third, card_compl, hI, card_union_of_disjoint hd, hx, hz]; omega, hd⟩

private def Good (w : I → G) (e : Finset I × Finset I) : Prop :=
  Isolated w e.1 e.2 ∧ Isolated w e.2 e.1 ∧ Isolated w (third e) e.1

open scoped Classical in
private theorem good_half {n : ℕ} (hI : Fintype.card I = 3 * n)
    (hG : Fintype.card G = 8 * 2 ^ (2 * n)) {e : Finset I × Finset I} (he : e ∈ edges I n) :
    Fintype.card (I → G) ≤ 2 * #{w : I → G | Good w e} := by
  obtain ⟨hx, hy, hz, -⟩ := edge_spec hI he
  let bad (s t : Finset I) : Finset (I → G) := {w | ¬Isolated w s t}
  have hb (s t : Finset I) (hs : #s = n) : 8 * #(bad s t) ≤ Fintype.card (I → G) := by
    have h := not_isolated_bound (G := G) s t
    rw [card_compl, hI, hs, show 3 * n - n = 2 * n by omega, hG,
      ← mul_assoc, mul_comm (2 ^ (2 * n)), mul_comm _ 8] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have sub : {w ∈ (univ : Finset (I → G)) | ¬Good w e} ⊆
      bad e.1 e.2 ∪ bad e.2 e.1 ∪ bad (third e) e.1 := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Good at h
    simp only [mem_filter, mem_union, bad, mem_univ, true_and]
    tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le (bad e.1 e.2) (bad e.2 e.1)
  have hc := card_filter_add_card_filter_not (s := univ) (fun w : I → G => Good w e)
  rw [card_univ] at hc
  have := hb e.1 e.2 hx
  have := hb e.2 e.1 hy
  have := hb (third e) e.1 hz
  omega

open scoped Classical in
private theorem many_good {n : ℕ} (hI : Fintype.card I = 3 * n)
    (hG : Fintype.card G = 8 * 2 ^ (2 * n)) :
    ∃ w : I → G, #(edges I n) ≤ 2 * #{e ∈ edges I n | Good w e} := by
  obtain ⟨w, -, hw⟩ := exists_max_image univ
    (fun w : I → G => #{e ∈ edges I n | Good w e}) univ_nonempty
  refine ⟨w, Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := I → G))⟩
  calc
    _ = ∑ _e ∈ edges I n, Fintype.card (I → G) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ edges I n, 2 * #{v : I → G | Good v e} :=
      sum_le_sum fun _ he => good_half hI hG he
    _ = 2 * ∑ v : I → G, #{e ∈ edges I n | Good v e} := by
      rw [← mul_sum]
      exact congrArg (2 * ·) (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun e v => Good v e) (s := edges I n) (t := univ))
    _ ≤ 2 * ∑ _v : I → G, #{e ∈ edges I n | Good w e} :=
      Nat.mul_le_mul_left _ (sum_le_sum hw)
    _ = _ := by rw [sum_const, smul_eq_mul, card_univ]; ring

-- A mixed triple of disjoint parts must use the same partition three times.
private def Matching {p : ℕ} (n : ℕ) (e : Fin p → Finset I × Finset I) : Prop :=
  (∀ i, e i ∈ edges I n) ∧ ∀ i j k, Disjoint (e i).1 (e j).2 →
    Disjoint ((e i).1 ∪ (e j).2) (third (e k)) → i = j ∧ j = k

-- Group the good partitions paired with labels a ∈ B by their first two subset
-- sums minus a. In one fiber, a mixed partition forces aᵢ + aⱼ = aₖ + aₖ. The
-- progression-free property identifies the labels, then isolation identifies the parts.
open scoped Classical in
private theorem matching_of_hashes {n p : ℕ} (hI : Fintype.card I = 3 * n)
    (w : I → G) (B : Finset G) (hB : ThreeAPFree (B : Set G))
    (hsize : Fintype.card G * Fintype.card G * p ≤
      #{e ∈ edges I n | Good w e} * #B) :
    ∃ e : Fin p → Finset I × Finset I, Matching n e := by
  classical
  let S := fun s : Finset I => ∑ x ∈ s, w x
  let H (x : (Finset I × Finset I) × G) := (S x.1.1 - x.2, S x.1.2 - x.2)
  let A := (edges I n).filter (Good w) ×ˢ B
  obtain ⟨v, -, hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := A)
    (f := H) (fun _ _ => mem_univ _) univ_nonempty (n := p)
    (by rw [card_univ, Fintype.card_prod, card_product]; exact hsize)
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin p)
    ((Fintype.card_fin p).le.trans hv)
  let e (i : Fin p) := (f i).1
  let a (i : Fin p) := (f i).2
  have spec (i) : (e i ∈ edges I n ∧ Good w (e i)) ∧ a i ∈ B ∧
      S (e i).1 = v.1 + a i ∧ S (e i).2 = v.2 + a i := by
    obtain ⟨hi, he⟩ := mem_filter.mp (hf ⟨i, rfl⟩)
    obtain ⟨hg, hb⟩ := mem_product.mp hi
    exact ⟨mem_filter.mp hg, hb, sub_eq_iff_eq_add.mp (congrArg Prod.fst he),
      sub_eq_iff_eq_add.mp (congrArg Prod.snd he)⟩
  have hex (i) := edge_spec hI (spec i).1.1
  refine ⟨e, fun i => (spec i).1.1, ?_⟩
  intro i j k hxy hz
  have hc : (e i).1 ∪ (e j).2 = (e k).1 ∪ (e k).2 := by
    apply eq_of_subset_of_card_le
    · simpa only [third, compl_compl] using subset_compl_iff_disjoint_right.mpr hz
    · rw [card_union_of_disjoint (hex k).2.2.2, card_union_of_disjoint hxy,
        (hex i).1, (hex j).2.1, (hex k).1, (hex k).2.1]
  have hap : a i + a j = a k + a k := by
    have hs : S (e i).1 + S (e j).2 = S (e k).1 + S (e k).2 := by
      unfold S
      rw [← sum_union hxy, ← sum_union (hex k).2.2.2, hc]
    rw [(spec i).2.2.1, (spec j).2.2.2, (spec k).2.2.1, (spec k).2.2.2,
      add_add_add_comm, add_add_add_comm v.1 (a k), add_right_inj] at hs
    exact hs
  have hik := hB (spec i).2.1 (spec k).2.1 (spec j).2.1 hap
  have hjk := hB (spec j).2.1 (spec k).2.1 (spec i).2.1 ((add_comm _ _).trans hap)
  have hij := hik.trans hjk.symm
  have h₁ := (spec i).1.2.1 (e j).2 (subset_compl_iff_disjoint_left.mpr hxy)
    (by change S _ = S _; rw [(spec j).2.2.2, (spec i).2.2.2, hij])
  have h₂ := (spec j).1.2.2.1 (e i).1 (subset_compl_iff_disjoint_right.mpr hxy)
    (by change S _ = S _; rw [(spec j).2.2.1, (spec i).2.2.1, hij])
  have heq : i = j := f.injective (Prod.ext (Prod.ext h₂ h₁.symm) hij)
  subst j
  have h₃ := (spec k).1.2.2.2 (e i).1
    (subset_compl_iff_disjoint_right.mpr (disjoint_union_left.mp hz).1)
    (by change S _ = S _; rw [(spec i).2.2.1, (spec k).2.2.1, hik])
  have h₄ := (spec k).1.2.1 (e i).2
    (subset_compl_iff_disjoint_left.mpr (h₃ ▸ hxy))
    (by change S _ = S _; rw [(spec i).2.2.2, (spec k).2.2.2, hik])
  exact ⟨rfl, f.injective (Prod.ext (Prod.ext h₃ h₄) hik)⟩

end Hashing

-- We need only one finite matching. Behrend's box has dimension 40 and side 2^19;
-- sums of two elements of its image fit in the cyclic group without wraparound.
private theorem large_roth : 2 ^ 716 ≤ rothNumberNat ((2 * 2 ^ 19 - 1) ^ 40) := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Behrend.bound_aux' 40 (2 ^ 19))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (by decide +kernel)

private theorem many_edges : 2 ^ 1891 ≤ Nat.choose 1200 400 * Nat.choose 800 400 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.factorial_pos 400) 3)
  calc
    _ ≤ Nat.factorial 1200 := by decide +kernel
    _ = _ := by
      have h := Nat.choose_mul_factorial_mul_factorial (by decide : 400 ≤ 1200)
      have g := Nat.choose_mul_factorial_mul_factorial (by decide : 400 ≤ 800)
      rw [show 1200 - 400 = 800 by decide] at h
      rw [show 800 - 400 = 400 by decide] at g
      rw [← h, ← g]
      ring

private theorem large_matching :
    ∃ e : Fin (2 ^ 1000) → Finset (Fin 1200) × Finset (Fin 1200), Matching 400 e := by
  classical
  let m : ℕ := 2 ^ 803 - 1
  let b : Fin (m + 1) := ⟨(2 * 2 ^ 19 - 1) ^ 40, by decide +kernel⟩
  obtain ⟨B, -, hB, hfree⟩ := addRothNumber_spec (Iio b)
  rw [Fin.addRothNumber_eq_rothNumberNat (by decide +kernel : 2 * (b : ℕ) ≤ m)] at hB
  have hb : 2 ^ 716 ≤ #B := hB.symm ▸ large_roth
  have hi : Fintype.card (Fin 1200) = 3 * 400 := by rw [Fintype.card_fin]
  have hm : Fintype.card (Fin (m + 1)) = 8 * 2 ^ (2 * 400) := by
    rw [Fintype.card_fin]; decide +kernel
  obtain ⟨w, hw⟩ := many_good hi hm
  rw [edge_count hi, show 3 * 400 = 1200 by decide, show 2 * 400 = 800 by decide] at hw
  have hw' : 2 ^ 1890 ≤ #{e ∈ edges (Fin 1200) 400 | Good w e} :=
    Nat.le_of_mul_le_mul_left
      ((show 2 * 2 ^ 1890 ≤ 2 ^ 1891 by decide +kernel).trans (many_edges.trans hw))
      (by decide : 0 < 2)
  apply matching_of_hashes hi w B hfree
  rw [hm]
  exact le_trans (by decide +kernel) (Nat.mul_le_mul hw' hb)

/-! ### A local formula on ten slots -/

private abbrev Digit := Fin 4 × Bool
private abbrev Slot := Digit ⊕ Bool
private abbrev Symbol := Option (Digit ⊕ Digit)

section Local

variable (F : Type u) [Field F]

private def weight : Slot → F
  | .inl d => if d.2 then 1 else -1
  | .inr b => if b then 1 else -1

-- Each of the two families of vectors is centered for the signed sum. The two
-- correction slots have disjoint supports, so they do not affect the pairing.
private def entry : Symbol → Slot → F
  | none, _ => 1
  | some (.inl d), .inl t => if t = d then 1 else 0
  | some (.inl d), .inr b => if b then -weight F (.inl d) else 0
  | some (.inr d), .inl t => if t = d then weight F (.inl d) else 0
  | some (.inr _), .inr b => if b then 0 else 1

private def moment (a b c : Symbol) : F :=
  ∑ t, weight F t * entry F a t * entry F b t * entry F c t

private theorem rotate (a b c : Symbol) : moment F a b c = moment F b c a := by
  apply sum_congr rfl
  intro t _
  ring

private theorem centered (a : Symbol) : moment F none none a = 0 := by
  rcases a with _ | (d | d)
  · simp [moment, Fintype.sum_sum_type, Fintype.sum_prod_type, entry, weight]
  · simp [moment, Fintype.sum_sum_type, entry, weight, mul_ite]
  · simp only [moment, Fintype.sum_sum_type, Fintype.sum_bool, entry, mul_one,
      mul_ite, mul_zero, Fintype.sum_ite_eq']
    cases h : d.2 <;> simp [weight, h]

private theorem pairing (a b : Digit) :
    moment F none (some (.inl a)) (some (.inr b)) = if a = b then 1 else 0 := by
  simp only [moment, Fintype.sum_sum_type, Fintype.sum_bool, entry, mul_one,
    mul_ite, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq', Bool.false_eq_true,
    ↓reduceIte, add_zero]
  by_cases h : a = b
  · subst b
    cases ha : a.2 <;> simp [weight, ha]
  · simp [h, Ne.symm h]

end Local

section Encoding

variable {I : Type} [Fintype I] [DecidableEq I] {n q p : ℕ}

private noncomputable def code (s : Finset I) (h : #s = n) : Fin (8 ^ n) ≃ (s → Digit) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_coe, h, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool])

private def side (x y z : Finset I) (Y : Fin q ≃ (y → Digit)) (Z : Fin q ≃ (z → Digit))
    (a : Fin q × Fin q) (i : I) : Symbol :=
  if i ∈ x then none
  else if hy : i ∈ y then some (.inr (Y a.1 ⟨i, hy⟩))
  else if hz : i ∈ z then some (.inl (Z a.2 ⟨i, hz⟩))
  else none

variable (F : Type u) [Field F]

omit [Fintype I] [DecidableEq I] in
private theorem product_pairing (s : Finset I) (D : Fin q ≃ (s → Digit)) (a b : Fin q)
    (f : I → F) (hf : ∀ i : s, f i = moment F none (some (.inl (D a i)))
      (some (.inr (D b i)))) : (∏ i ∈ s, f i) = if a = b then 1 else 0 := by
  rw [← prod_coe_sort]
  simp_rw [hf, pairing, prod_boole]
  simp only [mem_univ, forall_const, ← funext_iff, D.injective.eq_iff]

private theorem diagonal (x y z : Finset I) (hd : Disjoint x y) (hz : z = (x ∪ y)ᶜ)
    (X : Fin q ≃ (x → Digit)) (Y : Fin q ≃ (y → Digit)) (Z : Fin q ≃ (z → Digit))
    (a b c : Fin q × Fin q) :
    (∏ i, moment F (side x y z Y Z a i) (side y z x Z X b i) (side z x y X Y c i)) =
      squareMatrixMultiplicationTensor F q a b c := by
  let f i := moment F (side x y z Y Z a i) (side y z x Z X b i) (side z x y X Y c i)
  have hx : (∏ i ∈ x, f i) = if b.2 = c.1 then 1 else 0 := by
    apply product_pairing F x X
    intro i
    have hi := i.property
    have hy := disjoint_left.mp hd hi
    have hzi : i.val ∉ z := by simp [hz, hi]
    simp [f, side, hi, hy, hzi]
  have hy : (∏ i ∈ y, f i) = if c.2 = a.1 then 1 else 0 := by
    apply product_pairing F y Y
    intro i
    have hi := i.property
    have hxi := disjoint_left.mp hd.symm hi
    have hzi : i.val ∉ z := by simp [hz, hi]
    dsimp only [f]
    rw [rotate]
    simp [side, hi, hxi, hzi]
  have hzz : (∏ i ∈ z, f i) = if a.2 = b.1 then 1 else 0 := by
    apply product_pairing F z Z
    intro i
    have hi := i.property
    have hn : i.val ∉ x ∧ i.val ∉ y := by simpa [hz] using hi
    dsimp only [f]
    rw [rotate, rotate]
    simp [side, hi, hn]
  change (∏ i, f i) = _
  rw [← prod_mul_prod_compl (x ∪ y), prod_union hd, ← hz, hx, hy, hzz]
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor,
    ite_mul, one_mul, zero_mul, ← ite_and, and_comm]

-- In any off-diagonal term at least two of the three blank sets overlap. At
-- that coordinate the local moment vanishes, regardless of the third symbol.
private theorem disjoint_of_nonzero (x y z : Finset I) (a b c : I → Symbol)
    (ha : ∀ i ∈ x, a i = none) (hb : ∀ i ∈ y, b i = none) (hc : ∀ i ∈ z, c i = none)
    (h : (∏ i, moment F (a i) (b i) (c i)) ≠ 0) :
    Disjoint x y ∧ Disjoint (x ∪ y) z := by
  have hn (i) : moment F (a i) (b i) (c i) ≠ 0 := fun hi => h (prod_eq_zero (mem_univ i) hi)
  rw [disjoint_union_left]
  refine ⟨disjoint_left.mpr fun i hx hy => hn i ?_, disjoint_left.mpr fun i hx hz => hn i ?_,
    disjoint_left.mpr fun i hy hz => hn i ?_⟩
  · rw [ha i hx, hb i hy, centered]
  · rw [ha i hx, hc i hz, rotate, rotate, centered]
  · rw [hb i hy, hc i hz, rotate, centered]

private abbrev Coord (q : ℕ) := MatrixCoordinate q q

-- A batch of p independent q-by-q products using p*r rank-one terms.
private def Batch (p q r : ℕ) : Prop :=
  ∃ U V W : Fin r × Fin p → Fin p → Coord q → F,
    ∀ i j k a b c, (∑ t, U t i a * V t j b * W t k c) =
      if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c else 0

private theorem batch_of_matching {r : ℕ} (hI : Fintype.card I = 3 * n)
    (e : Fin p → Finset I × Finset I) (hm : Matching n e) (hr : 10 ^ (3 * n) = r * p) :
    Batch F p (8 ^ n) r := by
  have hs (j) := edge_spec hI (hm.1 j)
  let X j := code (e j).1 (hs j).1
  let Y j := code (e j).2 (hs j).2.1
  let Z j := code (third (e j)) (hs j).2.2.1
  let A j := side (e j).1 (e j).2 (third (e j)) (Y j) (Z j)
  let B j := side (e j).2 (third (e j)) (e j).1 (Z j) (X j)
  let C j := side (third (e j)) (e j).1 (e j).2 (X j) (Y j)
  let E : (Fin r × Fin p) ≃ (I → Slot) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, hI,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact hr.symm)
  refine ⟨fun t j a => ∏ l, weight F (E t l) * entry F (A j a l) (E t l),
    fun t j b => ∏ l, entry F (B j b l) (E t l), fun t j c => ∏ l, entry F (C j c l) (E t l),
    ?_⟩
  intro i j k a b c
  have h : (∑ t, (∏ l, weight F (E t l) * entry F (A i a l) (E t l)) *
      (∏ l, entry F (B j b l) (E t l)) * ∏ l, entry F (C k c l) (E t l)) =
      ∏ l, moment F (A i a l) (B j b l) (C k c l) := by
    unfold moment
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv E
    intro t
    simp only [prod_mul_distrib]
  rw [h]
  split
  · next hij =>
      obtain ⟨rfl, rfl⟩ := hij
      exact diagonal F _ _ _ (hs i).2.2.2 rfl (X i) (Y i) (Z i) a b c
  · next hij =>
      by_contra hn
      have hd := disjoint_of_nonzero F (e i).1 (e j).2 (third (e k)) (A i a) (B j b) (C k c)
        (fun l hl => by simp [A, side, hl]) (fun l hl => by simp [B, side, hl])
        (fun l hl => by simp [C, side, hl]) hn
      exact hij (hm.2 i j k hd.1 hd.2)

end Encoding

/-! ### Recursion by batching the terms of the outer product -/

section Recursion

variable {F : Type u} [Field F] {p q r : ℕ}

private theorem contract_batch (U V W : Fin r × Fin p → Fin p → Coord q → F)
    (h : ∀ i j k a b c, (∑ t, U t i a * V t j b * W t k c) =
      if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c else 0)
    (a b c : Coord q) (u v w : Fin p → F) :
    (∑ t, (∑ i, u i * U t i a) * (∑ j, v j * V t j b) * (∑ k, w k * W t k c)) =
      (∑ i, u i * v i * w i) * squareMatrixMultiplicationTensor F q a b c := by
  simp_rw [sum_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_comm_cycle, sum_comm]
  have aux (j k : Fin p) :
      (∑ t, u i * U t i a * (v j * V t j b) * (w k * W t k c)) =
        u i * v j * w k * (if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c
          else 0) := by
    rw [← h, mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  simp_rw [aux]
  rw [sum_eq_single i]
  · simp [mul_ite]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

-- Under a bijection on row indices, the tensor for the large product factors into
-- two multiplication tensors on the outer and inner indices.
private theorem block_tensor {m n : ℕ} (E : Fin m ≃ Fin n × Fin q)
    (a b c : Coord m) :
    squareMatrixMultiplicationTensor F n ((E a.1).1, (E a.2).1) ((E b.1).1, (E b.2).1)
      ((E c.1).1, (E c.2).1) *
      squareMatrixMultiplicationTensor F q ((E a.1).2, (E a.2).2) ((E b.1).2, (E b.2).2)
        ((E c.1).2, (E c.2).2) = squareMatrixMultiplicationTensor F m a b c := by
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor,
    ← E.injective.eq_iff, Prod.ext_iff, ite_mul, one_mul, zero_mul, ← ite_and]
  simp only [and_assoc, and_left_comm, and_comm]

private theorem batch_power (hp : 0 < p) (h : Batch F p q r) (k : ℕ) :
    ∃ T : Fin (r ^ k) × Fin p → RankOneTrilinearTerm F (Coord (q ^ k)) (Coord (q ^ k))
      (Coord (q ^ k)), ∀ a b c, (∑ t, (T t).eval a b c) =
        squareMatrixMultiplicationTensor F (q ^ k) a b c := by
  induction k with
  | zero =>
    change ∃ T : Fin 1 × Fin p → RankOneTrilinearTerm F (Coord 1) (Coord 1) (Coord 1),
      ∀ a b c, (∑ t, (T t).eval a b c) = squareMatrixMultiplicationTensor F 1 a b c
    refine ⟨fun t => ⟨fun _ => if t.2 = ⟨0, hp⟩ then 1 else 0, fun _ => 1, fun _ => 1⟩, ?_⟩
    intro a b c
    rw [Fintype.sum_prod_type]
    simp [RankOneTrilinearTerm.eval, squareMatrixMultiplicationTensor,
      matrixMultiplicationTensor, Subsingleton.elim a.2 b.1, Subsingleton.elim b.2 c.1,
      Subsingleton.elim c.2 a.1]
  | succ k ih =>
    obtain ⟨U, V, W, hbat⟩ := h
    obtain ⟨T, ht⟩ := ih
    let E := (finPowSuccEquiv q k).trans (Equiv.prodComm _ _)
    let outer (a : Coord (q ^ (k + 1))) := ((E a.1).1, (E a.2).1)
    let inner (a : Coord (q ^ (k + 1))) := ((E a.1).2, (E a.2).2)
    let D : Fin (r ^ (k + 1)) × Fin p ≃ Fin (r ^ k) × (Fin r × Fin p) :=
      (Equiv.prodCongr ((finPowSuccEquiv r k).trans (Equiv.prodComm _ _))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
    let L (s : Fin (r ^ k) × (Fin r × Fin p)) : RankOneTrilinearTerm F
        (Coord (q ^ (k + 1))) (Coord (q ^ (k + 1))) (Coord (q ^ (k + 1))) :=
      ⟨fun a => ∑ i, (T (s.1, i)).left (outer a) * U s.2 i (inner a),
       fun b => ∑ i, (T (s.1, i)).middle (outer b) * V s.2 i (inner b),
       fun c => ∑ i, (T (s.1, i)).right (outer c) * W s.2 i (inner c)⟩
    refine ⟨fun t => L (D t), ?_⟩
    intro a b c
    rw [D.sum_comp (fun s => (L s).eval a b c), Fintype.sum_prod_type,
      ← block_tensor E a b c, ← ht, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro s _
    exact contract_batch U V W hbat (inner a) (inner b) (inner c)
      (fun i => (T (s, i)).left (outer a)) (fun i => (T (s, i)).middle (outer b))
      (fun i => (T (s, i)).right (outer c))

private theorem batch_rank (hp : 0 < p) (h : Batch F p q r) (k : ℕ) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (q ^ k)) (r ^ k * p) := by
  obtain ⟨T, ht⟩ := batch_power hp h k
  refine ⟨univ.toList.map T, by simp, ?_⟩
  intro a b c
  rw [List.map_map, sum_map_toList]
  exact (ht a b c).symm

end Recursion

-- Thirty levels absorb the initial batch factor: with p = 2^1000 and r = 10^1200 / p,
-- the rank bound is p * r^30 ≤ 2^90590, while (8^400)^30 = 2^36000.
private theorem finite_rank (F : Type u) [Field F] :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (2 ^ 36000)) (2 ^ 90590) := by
  obtain ⟨e, he⟩ := large_matching
  have h := batch_of_matching F (n := 400) (r := 2 ^ 200 * 5 ^ 1200)
    (by rw [Fintype.card_fin]) e he (by decide +kernel)
  have ht := batch_rank (by positivity) h 30
  rw [show (8 ^ 400 : ℕ) ^ 30 = 2 ^ 36000 by decide +kernel] at ht
  exact ht.mono (by decide +kernel)

private theorem compare_log : Real.logb ((2 ^ 36000 : ℕ) : ℝ) ((2 ^ 90590 : ℕ) : ℝ) ≤
    (25166 : ℝ) / 10000 := by
  apply (Real.logb_le_iff_le_rpow (by exact_mod_cast (by decide +kernel : 1 < 2 ^ 36000))
    (by exact_mod_cast (by decide +kernel : 0 < 2 ^ 90590))).mpr
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le <;> norm_num

/-- **Romani's 1982 bound on the matrix multiplication exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.5166$.

Source: C15a [R1982], Romani's decimal bound `2.5166`. -/
public theorem romani1982Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((25166 : ℝ) / 10000) := by
  intro F _
  exact (squareMatrixMultiplicationCircuitExponent_le_logb (by decide +kernel)
    (by decide +kernel) (finite_rank F)).trans (ENNReal.ofReal_le_ofReal compare_log)

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
