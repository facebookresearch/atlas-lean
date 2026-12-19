/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Digits.KaprekarMaximalPeriod
import MathlibExt.NumberTheory.Digits.KaprekarStructuralClassification
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Four-digit Kaprekar cycles of each length

The additive order of a residue determines the period of its sign class under doubling.
We count ordered pairs of sign classes by the least common multiple of their periods, then
remove the diagonal and account for pairs that return by exchanging their endpoints.
-/

namespace MetaMathlibExt

open Function Finset

namespace KaprekarCycleCount

private def sign {B : ℕ} (x : ZMod B) : Finset (ZMod B) := {x, -x}

private def twice {B : ℕ} (s : Finset (ZMod B)) := s.image (· * 2)

private def vertices (B : ℕ) [NeZero B] := (univ.erase (0 : ZMod B)).image sign

private theorem mem_vertices {B : ℕ} [NeZero B] {c : Finset (ZMod B)} :
    c ∈ vertices B ↔ ∃ x : ZMod B, x ≠ 0 ∧ c = sign x := by
  simp [vertices, eq_comm]

private theorem sign_eq {B : ℕ} {x y : ZMod B} : sign x = sign y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hx : x ∈ sign y := h ▸ mem_insert_self _ _
    simpa [sign] using hx
  · rintro (rfl | rfl)
    · rfl
    · simp [sign, pair_comm]

private theorem iterate_sign {B : ℕ} (k : ℕ) (x : ZMod B) :
    twice^[k] (sign x) = sign (x * 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih]; simp [twice, sign, pow_succ, neg_mul, mul_assoc]

-- Integer multiples of x agree exactly when their coefficients agree modulo its additive order.
private theorem coeff_eq {B : ℕ} (x : ZMod B) (a b : ℤ) :
    (a • x = b • x) ↔ (a : ZMod (addOrderOf x)) = b := by
  rw [zsmul_eq_zsmul_iff_modEq, ZMod.intCast_eq_intCast_iff]

private theorem returns_sign {B : ℕ} (x : ZMod B) (k : ℕ) :
    IsPeriodicPt twice k (sign x) ↔
      (2 : ZMod (addOrderOf x)) ^ k = 1 ∨ (2 : ZMod (addOrderOf x)) ^ k = -1 := by
  change twice^[k] (sign x) = sign x ↔ _
  rw [iterate_sign, sign_eq]
  have hp := coeff_eq x ((2 : ℤ) ^ k) 1
  have hm := coeff_eq x ((2 : ℤ) ^ k) (-1)
  simpa [zsmul_eq_mul, mul_comm] using or_congr hp hm

private theorem order_dvd_base {B : ℕ} [NeZero B] (x : ZMod B) : addOrderOf x ∣ B := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x))

private theorem sign_period {B : ℕ} [NeZero B] (hB : Odd B) (x : ZMod B) :
    minimalPeriod twice (sign x) = projectiveOrderTwo (addOrderOf x) := by
  have hodd : Odd (addOrderOf x) := hB.of_dvd_nat (order_dvd_base x)
  obtain ⟨hl, hpow⟩ := projectiveOrderTwo_pos_and_pow hodd
  have hperiod := (returns_sign x _).2 hpow
  exact le_antisymm (hperiod.minimalPeriod_le hl)
    (projectiveOrderTwo_le_of_pow (hperiod.minimalPeriod_pos hl)
      ((returns_sign x _).1 (isPeriodicPt_minimalPeriod _ _)))

-- In the unit group modulo n, the sign subgroup has order two. Its index is a return time.
private theorem totient_factor {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    (2 * projectiveOrderTwo n) * (n.totient / (2 * projectiveOrderTwo n)) = n.totient := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  let : Fact (1 < n) := ⟨hn1⟩
  let H := Subgroup.zpowers (-1 : (ZMod n)ˣ)
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)
  have hc : Nat.card H = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
    obtain ⟨k, hk⟩ := hn
    simp [ZMod.ringChar_zmod_n, show n ≠ 2 by omega]
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (H.pow_index_mem u)
  have hsign : (-1 : ZMod n) ^ k = 2 ^ H.index := by
    simpa [u, ZMod.coe_unitOfCoprime] using congrArg Units.val hk
  have hret : IsPeriodicPt twice H.index (sign (1 : ZMod n)) := by
    rw [returns_sign, ZMod.addOrderOf_one, ← hsign]
    exact neg_one_pow_eq_or _ _
  have hd := isPeriodicPt_iff_minimalPeriod_dvd.mp hret
  rw [sign_period hn, ZMod.addOrderOf_one] at hd
  have hsize := H.card_mul_index
  rw [hc, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hsize
  exact Nat.mul_div_cancel' (hsize ▸ Nat.mul_dvd_mul_left 2 hd)

private noncomputable def counts (B a : ℕ) :=
  ∑ n ∈ B.divisors with 1 < n ∧ projectiveOrderTwo n = a, n.totient / (2 * a)

-- On the stratum of additive order n each projective vertex has two representatives,
-- and the cyclic additive group has exactly φ(n) elements of that order.
private theorem vertex_count {B : ℕ} [NeZero B] (hB : Odd B) (a : ℕ) :
    ((vertices B).filter fun x => minimalPeriod twice x = a).card = a * counts B a := by
  classical
  let S := univ.filter fun x : ZMod B => x ≠ 0 ∧ projectiveOrderTwo (addOrderOf x) = a
  let V := (vertices B).filter fun x => minimalPeriod twice x = a
  let D := B.divisors.filter fun n => 1 < n ∧ projectiveOrderTwo n = a
  have hmap : Set.MapsTo (sign (B := B)) (S : Set (ZMod B)) (V : Set (Finset (ZMod B))) := by
    intro x hx
    obtain ⟨hx0, hxa⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_vertices.mpr ⟨x, hx0, rfl⟩, (sign_period hB x).trans hxa⟩
  have htwo (c) (hc : c ∈ V) : (S.filter fun x => sign x = c).card = 2 := by
    obtain ⟨hv, ha⟩ := mem_filter.mp hc
    obtain ⟨x, hx, rfl⟩ := mem_vertices.mp hv
    rw [sign_period hB] at ha
    have hne : x ≠ -x := by
      intro he
      have hzero : x * 2 = 0 := by rw [mul_two, ← neg_add_cancel x]; exact congrArg (· + x) he
      have hu := (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)
      exact hx (hu.mul_left_injective (hzero.trans (zero_mul _).symm))
    have hf : S.filter (fun y => sign y = sign x) = {x, -x} := by
      ext y
      simp only [S, mem_filter, mem_univ, true_and, sign_eq, mem_insert, mem_singleton]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl <;> simp_all
    rw [hf, card_pair hne]
  have hSV : S.card = 2 * V.card := by
    rw [card_eq_sum_card_fiberwise hmap]
    calc _ = ∑ _ ∈ V, 2 := sum_congr rfl htwo
         _ = _ := by simp [mul_comm]
  have hord : Set.MapsTo (addOrderOf : ZMod B → ℕ) (S : Set (ZMod B)) (D : Set ℕ) := by
    intro x hx
    obtain ⟨hx0, hxa⟩ := (mem_filter.mp hx).2
    have hp := addOrderOf_pos x
    have hnot : addOrderOf x ≠ 1 := by simpa using hx0
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨order_dvd_base x, NeZero.ne B⟩, by omega, hxa⟩
  have hf (n) (hn : n ∈ D) : (S.filter fun x => addOrderOf x = n).card = n.totient := by
    obtain ⟨hd, hn1, hna⟩ := mem_filter.mp hn
    have hset : S.filter (fun x => addOrderOf x = n) =
        univ.filter (fun x : ZMod B => addOrderOf x = n) := by
      ext x
      simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hx
      refine ⟨?_, hx ▸ hna⟩
      rintro rfl
      simp at hx
      omega
    rw [hset]
    exact IsAddCyclic.card_addOrderOf_eq_totient (by simpa using Nat.dvd_of_mem_divisors hd)
  have htot : S.card = (2 * a) * counts B a := by
    rw [card_eq_sum_card_fiberwise hord, counts, mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hd, hn1, hna⟩ := mem_filter.mp hn
    rw [hf n hn, ← hna]
    exact (totient_factor (hB.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) hn1).symm
  change V.card = _
  rw [mul_assoc] at htot
  omega

section PairDynamics

variable {α : Type*} [DecidableEq α] (f : α → α)

private noncomputable abbrev edgePeriod (x y : α) :=
  minimalPeriod (Finset.image f) ({x, y} : Finset α)

private noncomputable abbrev jointPeriod (x y : α) :=
  Nat.lcm (minimalPeriod f x) (minimalPeriod f y)

private theorem unordered_eq {x y u v : α} :
    ({x, y} : Finset α) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

private theorem return_pair (x y : α) (k : ℕ) :
    IsPeriodicPt (Finset.image f) k ({x, y} : Finset α) ↔
      (IsPeriodicPt f k x ∧ IsPeriodicPt f k y) ∨ (f^[k] x = y ∧ f^[k] y = x) := by
  have hi : (Finset.image f)^[k] ({x, y} : Finset α) = {f^[k] x, f^[k] y} := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih]; simp [iterate_succ_apply']
  change (Finset.image f)^[k] _ = _ ↔ _
  rw [hi, unordered_eq]
  rfl

-- Unless the first return exchanges endpoints, the least joint return is the edge period.
private theorem pair_dichotomy {x y : α} (hx : 0 < minimalPeriod f x)
    (hy : 0 < minimalPeriod f y) :
    0 < edgePeriod f x y ∧ (jointPeriod f x y = edgePeriod f x y ∨
      (jointPeriod f x y = 2 * edgePeriod f x y ∧
       minimalPeriod f x = jointPeriod f x y ∧ f^[edgePeriod f x y] x = y)) := by
  let r := edgePeriod f x y
  let q := jointPeriod f x y
  have hq : 0 < q := Nat.lcm_pos hx hy
  have hfix := (return_pair f x y q).2 (Or.inl
    ⟨isPeriodicPt_iff_minimalPeriod_dvd.2 (Nat.dvd_lcm_left _ _),
     isPeriodicPt_iff_minimalPeriod_dvd.2 (Nat.dvd_lcm_right _ _)⟩)
  have hr : 0 < r := hfix.minimalPeriod_pos hq
  have hrq : r ≤ q := hfix.minimalPeriod_le hq
  refine ⟨hr, ?_⟩
  by_cases he : q = r
  · exact Or.inl he
  have hlt : r < q := lt_of_le_of_ne hrq (Ne.symm he)
  have hfirst := (return_pair f x y r).1 (isPeriodicPt_minimalPeriod _ _)
  rcases hfirst with ⟨h1, h2⟩ | ⟨hxy, hyx⟩
  · have hd : q ∣ r := Nat.lcm_dvd h1.minimalPeriod_dvd h2.minimalPeriod_dvd
    exact (hlt.not_ge (Nat.le_of_dvd hr hd)).elim
  · have hp : minimalPeriod f y = minimalPeriod f x :=
      hxy ▸ minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp hx) r
    have ha : minimalPeriod f x = q := by simp [q, jointPeriod, hp]
    have htwice : IsPeriodicPt f (2 * r) x := by
      change f^[2 * r] x = x
      rw [two_mul, iterate_add_apply, hxy, hyx]
    have hdvd : q ∣ 2 * r := ha ▸ htwice.minimalPeriod_dvd
    obtain ⟨m, hm⟩ := hdvd
    have hqr : q = 2 * r := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simpa using hm.symm
      · have hle : q * 2 ≤ 2 * r := hm ▸ Nat.mul_le_mul_left q (by omega)
        omega
    exact Or.inr ⟨hqr, ha, hxy⟩

-- An ordered pair is antipodal at distance k precisely when the joint period is twice k
-- but the unordered period is k. This criterion also excludes the diagonal.
private theorem half_turn {x y : α} (hx : 0 < minimalPeriod f x)
    (hy : 0 < minimalPeriod f y) (k : ℕ) :
    (minimalPeriod f x = 2 * k ∧ f^[k] x = y) ↔
      jointPeriod f x y = 2 * k ∧ edgePeriod f x y = k := by
  obtain ⟨hr, hor⟩ := pair_dichotomy f hx hy
  constructor
  · rintro ⟨hp, rfl⟩
    have hq : jointPeriod f x (f^[k] x) = 2 * k := by
      rw [jointPeriod, minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp hx),
        Nat.lcm_self, hp]
    have hret := (return_pair f x (f^[k] x) k).2 (Or.inr ⟨rfl, by
      rw [← iterate_add_apply, ← two_mul, ← hp, iterate_minimalPeriod]⟩)
    have hle : edgePeriod f x (f^[k] x) ≤ k := hret.minimalPeriod_le (by omega)
    refine ⟨hq, ?_⟩
    rcases hor with h | ⟨h, -, -⟩
    · rw [← h, hq] at hle ⊢
      omega
    · rw [hq] at h
      omega
  · rintro ⟨hq, he⟩
    rcases hor with h | ⟨-, ha, hb⟩
    · omega
    · exact ⟨ha.trans hq, he ▸ hb⟩

private noncomputable def mark (p : Prop) : ℕ := by classical exact if p then 1 else 0

-- Balance exact edge periods against joint periods, point by point. The left restores
-- diagonal pairs and the outgoing half-turns; the right adds the incoming half-turns.
private theorem point_balance {x y : α} (hx : 0 < minimalPeriod f x)
    (hy : 0 < minimalPeriod f y) (L : ℕ) :
    mark (x ≠ y ∧ edgePeriod f x y = L) + mark (minimalPeriod f x = L ∧ x = y) +
      mark (L % 2 = 0 ∧ minimalPeriod f x = L ∧ f^[L / 2] x = y) =
    mark (minimalPeriod f x = L ∧ minimalPeriod f y = L) +
      mark (minimalPeriod f x < minimalPeriod f y ∧ jointPeriod f x y = L) +
      mark (minimalPeriod f y < minimalPeriod f x ∧ jointPeriod f x y = L) +
      mark (minimalPeriod f x = 2 * L ∧ f^[L] x = y) := by
  classical
  have hout : (L % 2 = 0 ∧ minimalPeriod f x = L ∧ f^[L / 2] x = y) ↔
      (jointPeriod f x y = L ∧ jointPeriod f x y = 2 * edgePeriod f x y) := by
    have h := half_turn f hx hy (L / 2)
    constructor
    · rintro ⟨hL, hp, hxy⟩
      obtain ⟨h1, h2⟩ := h.mp ⟨by omega, hxy⟩
      omega
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := h.mpr ⟨by omega, by omega⟩
      exact ⟨by omega, by omega, h4⟩
  have hdiag : x = y → edgePeriod f x y = minimalPeriod f x := by
    rintro rfl
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    rw [return_pair]
    change (_ ∧ _) ∨ (_ ∧ _) ↔ f^[k] x = x
    tauto
  have h1 : mark (x ≠ y ∧ edgePeriod f x y = L) + mark (minimalPeriod f x = L ∧ x = y) =
      mark (edgePeriod f x y = L) := by
    by_cases hd : x = y
    · rw [hdiag hd]
      simp [mark, hd]
    · simp [mark, hd]
  have h2 : mark (minimalPeriod f x = L ∧ minimalPeriod f y = L) +
      mark (minimalPeriod f x < minimalPeriod f y ∧ jointPeriod f x y = L) +
      mark (minimalPeriod f y < minimalPeriod f x ∧ jointPeriod f x y = L) =
      mark (jointPeriod f x y = L) := by
    rcases lt_trichotomy (minimalPeriod f x) (minimalPeriod f y) with h | h | h
    · have hne : ¬(minimalPeriod f x = L ∧ minimalPeriod f y = L) := by omega
      simp [mark, h, hne, h.not_gt]
    · simp [mark, h, jointPeriod]
    · have hne : ¬(minimalPeriod f x = L ∧ minimalPeriod f y = L) := by omega
      simp [mark, h, hne, h.not_gt]
  rw [h1, h2, propext hout, propext (half_turn f hx hy L)]
  obtain ⟨hr, hor⟩ := pair_dichotomy f hx hy
  rcases hor with h | ⟨h, -, -⟩ <;> simp only [mark] <;> split_ifs <;> omega

end PairDynamics

section Counting

variable {α : Type*} [DecidableEq α]

private theorem card_graph (V : Finset α) (P : α → Prop) [DecidablePred P] (g : α → α)
    (hg : Set.MapsTo g V V) :
    ((V ×ˢ V).filter fun p => P p.1 ∧ g p.1 = p.2).card = (V.filter P).card := by
  refine card_nbij' Prod.fst (fun x => (x, g x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, y⟩ h
    obtain ⟨hV, hP, -⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_product.mp hV).1, hP⟩
  · intro x hx
    obtain ⟨hv, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv, hg hv⟩, hp, rfl⟩
  · rintro ⟨x, y⟩ h
    exact Prod.ext rfl (mem_filter.mp h).2.2

private def mixedIndices (L : ℕ) :=
  (L.divisors ×ˢ L.divisors).filter fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L

omit [DecidableEq α] in
private theorem mixed_count (V : Finset α) (p : α → ℕ) (μ : ℕ → ℕ)
    (hc : ∀ a, (V.filter (fun x => p x = a)).card = a * μ a) {L : ℕ} (hL : 0 < L) :
    ((V ×ˢ V).filter fun z => p z.1 < p z.2 ∧ Nat.lcm (p z.1) (p z.2) = L).card =
      L * ∑ t ∈ mixedIndices L, μ t.1 * μ t.2 * Nat.gcd t.1 t.2 := by
  classical
  let S := (V ×ˢ V).filter fun z => p z.1 < p z.2 ∧ Nat.lcm (p z.1) (p z.2) = L
  let g (z : α × α) := (p z.1, p z.2)
  have hm : Set.MapsTo g (S : Set (α × α)) (mixedIndices L : Set (ℕ × ℕ)) := by
    intro z hz
    obtain ⟨-, hlt, he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hlt, he⟩
    · exact Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left _ _, hL.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right _ _, hL.ne'⟩
  change S.card = _
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  obtain ⟨-, hlt, hlcm⟩ := mem_filter.mp hab
  have hset : S.filter (fun z => g z = (a, b)) =
      V.filter (fun x => p x = a) ×ˢ V.filter (fun y => p y = b) := by
    ext ⟨x, y⟩
    simp only [S, g, mem_product, mem_filter, Prod.mk.injEq]
    constructor
    · tauto
    · rintro ⟨⟨hx, ha⟩, hy, hb⟩
      exact ⟨⟨⟨hx, hy⟩, ha ▸ hb ▸ hlt, ha ▸ hb ▸ hlcm⟩, ha, hb⟩
  rw [hset, card_product, hc, hc]
  change (a * μ a) * (b * μ b) = L * (μ a * μ b * Nat.gcd a b)
  have hab' := Nat.gcd_mul_lcm a b
  rw [hlcm] at hab'
  calc (a * μ a) * (b * μ b) = (a * b) * (μ a * μ b) := by ring
       _ = _ := by rw [← hab']; ring

private theorem sum_mark {β : Type*} (s : Finset β) (P : β → Prop) [DecidablePred P] :
    (∑ x ∈ s, mark (P x)) = (s.filter P).card := by
  calc
    _ = ∑ x ∈ s, if P x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : P x <;> simp [mark, h]
    _ = _ := by simpa only [Nat.cast_id] using sum_boole (R := ℕ) P s

private theorem ordered_count (V : Finset α) (f : α → α) (μ : ℕ → ℕ)
    (hm : Set.MapsTo f V V) (hp : ∀ x ∈ V, 0 < minimalPeriod f x)
    (hc : ∀ a, (V.filter (fun x => minimalPeriod f x = a)).card = a * μ a)
    {L : ℕ} (hL : 0 < L) :
    ((V ×ˢ V).filter fun z => z.1 ≠ z.2 ∧ edgePeriod f z.1 z.2 = L).card +
      L * μ L + (if L % 2 = 0 then L * μ L else 0) =
    (L * μ L) * (L * μ L) +
      2 * (L * ∑ t ∈ mixedIndices L, μ t.1 * μ t.2 * Nat.gcd t.1 t.2) +
      (2 * L) * μ (2 * L) := by
  classical
  let p := minimalPeriod f
  let s := V ×ˢ V
  have hs := sum_congr (s₁ := s) rfl fun z hz =>
    point_balance f (hp z.1 (mem_product.mp hz).1) (hp z.2 (mem_product.mp hz).2) L
  simp only [sum_add_distrib, sum_mark] at hs
  have hd : (s.filter fun z => p z.1 = L ∧ z.1 = z.2).card = L * μ L :=
    (card_graph V (fun x => p x = L) id (fun _ h => h)).trans (hc _)
  have ha (k : ℕ) : (s.filter fun z => p z.1 = 2 * k ∧ f^[k] z.1 = z.2).card =
      (2 * k) * μ (2 * k) :=
    (card_graph V _ _ (hm.iterate k)).trans (hc _)
  have hout : (s.filter fun z => L % 2 = 0 ∧ p z.1 = L ∧ f^[L / 2] z.1 = z.2).card =
      if L % 2 = 0 then L * μ L else 0 := by
    by_cases h : L % 2 = 0
    · simpa [h, show 2 * (L / 2) = L by omega] using ha (L / 2)
    · simp [h]
  have hsq : (s.filter fun z => p z.1 = L ∧ p z.2 = L).card = (L * μ L) * (L * μ L) := by
    dsimp only [s, p]
    rw [Finset.filter_product (fun x => minimalPeriod f x = L) (fun y => minimalPeriod f y = L),
      card_product, hc]
  let A := s.filter fun z => p z.1 < p z.2 ∧ jointPeriod f z.1 z.2 = L
  let A' := s.filter fun z => p z.2 < p z.1 ∧ jointPeriod f z.1 z.2 = L
  have hswap : A'.card = A.card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨x, y⟩ h
      obtain ⟨hv, hlt, he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hv).symm, hlt,
        (Nat.lcm_comm _ _).trans he⟩
    · rintro ⟨x, y⟩ h
      obtain ⟨hv, hlt, he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hv).symm, hlt,
        (Nat.lcm_comm _ _).trans he⟩
    all_goals exact fun _ _ => rfl
  have hmix : A.card = _ := mixed_count V p μ hc hL
  rw [hd, hout, hsq, hswap, ha L, hmix] at hs
  simpa only [s, two_mul, add_assoc] using hs

private theorem edge_fibers (V : Finset α) (f : α → α) (L : ℕ) :
    ((V ×ˢ V).filter fun z => z.1 ≠ z.2 ∧ edgePeriod f z.1 z.2 = L).card =
      2 * (((V.powersetCard 2).filter fun t => minimalPeriod (Finset.image f) t = L).card) := by
  classical
  let U := (V ×ˢ V).filter fun z => z.1 ≠ z.2 ∧ edgePeriod f z.1 z.2 = L
  let E := (V.powersetCard 2).filter fun t => minimalPeriod (Finset.image f) t = L
  let g (z : α × α) : Finset α := {z.1, z.2}
  have hm : Set.MapsTo g (U : Set (α × α)) (E : Set (Finset α)) := by
    intro z hz
    obtain ⟨hv, hne, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by
      intro c hc
      rcases (mem_insert.mp hc) with h | h
      · exact h ▸ (mem_product.mp hv).1
      · exact (mem_singleton.mp h) ▸ (mem_product.mp hv).2, card_pair hne⟩, he⟩
  have htwo (t) (ht : t ∈ E) : (U.filter fun z => g z = t).card = 2 := by
    obtain ⟨hv, he⟩ := mem_filter.mp ht
    obtain ⟨hsub, ht2⟩ := mem_powersetCard.mp hv
    obtain ⟨x, y, hne, rfl⟩ := card_eq_two.mp ht2
    have hx : x ∈ V := hsub (by simp)
    have hy : y ∈ V := hsub (by simp)
    have hf : U.filter (fun z => g z = {x,y}) = {(x,y), (y,x)} := by
      ext ⟨u,v⟩
      simp only [U, g, mem_filter, mem_product, unordered_eq, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hx, hy⟩, hne, he⟩
        · exact ⟨⟨hy, hx⟩, hne.symm, by simpa only [edgePeriod, pair_comm v u] using he⟩
    rw [hf, card_pair (by exact fun h => hne (congrArg Prod.fst h))]
  change U.card = 2 * E.card
  rw [card_eq_sum_card_fiberwise hm]
  calc _ = ∑ _ ∈ E, 2 := sum_congr rfl htwo
       _ = _ := by simp [mul_comm]

end Counting

-- Restrict the structural conjugacy to the positive minimal-period stratum. Nonperiodic
-- states are discarded before applying the equivalence on the strictly odd states.
private theorem state_count {B : ℕ} [NeZero B] (hB : Odd B) (hB3 : 3 < B) {L : ℕ}
    (hL : 0 < L) :
    ((kaprekarFourDigitStates B).filter fun d =>
        minimalPeriod (kaprekarFourDigitStep B) d = L).card =
      (((vertices B).powersetCard 2).filter fun t =>
        minimalPeriod (Finset.image twice) t = L).card := by
  classical
  let A := (kaprekarFourDigitStates B).filter fun d => minimalPeriod (kaprekarFourDigitStep B) d = L
  let E := ((vertices B).powersetCard 2).filter fun t => minimalPeriod (Finset.image twice) t = L
  let T : Set (ℕ × ℕ) := {d | (1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1) ∧
    d.2 < d.1 ∧ 0 < d.2 ∧ Odd d.1 ∧ Odd d.2}
  obtain ⟨hstable, -, -, -, e, he, hconj⟩ := four_digit_kaprekar_structural_classification B hB hB3
  have hm : Set.MapsTo (kaprekarFourDigitStep B) T T := hstable
  have hi : Injective (fun x : T => (e x).val) := fun _ _ h => e.injective (Subtype.ext h)
  have hs : Semiconj (fun x : T => (e x).val) (hm.restrict (kaprekarFourDigitStep B) T T)
      (Finset.image twice) := fun x => (hconj x).trans (congrArg (Finset.image twice) (he x).symm)
  have hperiod (x : T) : minimalPeriod (kaprekarFourDigitStep B) x.val =
      minimalPeriod (Finset.image twice) (e x).val := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change (kaprekarFourDigitStep B)^[k] x.val = x.val ↔ _^[k] (e x).val = (e x).val
    rw [← hs.iterate_right k x, hi.eq_iff, ← hm.coe_iterate_restrict x k]
    exact Subtype.ext_iff.symm
  let lift (d : ℕ × ℕ) (hd : d ∈ A) : T := ⟨d, kaprekar_periodic_state_strict_odd hB hB3
    (mem_filter.mp hd).1 (minimalPeriod_pos_iff_mem_periodicPts.mp ((mem_filter.mp hd).2 ▸ hL))⟩
  change A.card = E.card
  apply card_bij fun d hd => (e (lift d hd)).val
  · intro d hd
    let z := e (lift d hd)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun c hc => mem_vertices.mpr (z.property.2 c hc), z.property.1⟩,
      (hperiod (lift d hd)).symm.trans (mem_filter.mp hd).2⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (hi h)
  · intro t ht
    obtain ⟨hv, hp⟩ := mem_filter.mp ht
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hv
    let x : T := e.symm ⟨t, hcard, fun c hc => mem_vertices.mp (hsub hc)⟩
    have hval : (e x).val = t := congrArg Subtype.val (e.apply_symm_apply _)
    have hx : x.val ∈ A := mem_filter.mpr ⟨mem_fourDigitStates.mpr x.property.1, by
      rw [hperiod, hval]; exact hp⟩
    exact ⟨x.val, hx, hval⟩

private theorem count_arithmetic {L u v w s : ℕ} (hL : 0 < L)
    (h : 2 * s + L * u + (if L % 2 = 0 then L * u else 0) =
      (L * u) * (L * u) + 2 * (L * w) + (2 * L) * v) :
    s = L * (u * ((L - 1) / 2) + v + u.choose 2 * L + w) := by
  have hu : 2 * u.choose 2 + u = u * u := by
    cases u with
    | zero => decide
    | succ j =>
      have hj := Nat.add_one_mul_choose_eq j 1
      simp only [Nat.choose_one_right, Nat.reduceAdd] at hj
      nlinarith
  have hc := congrArg (fun n => n * (L * L)) hu
  by_cases he : L % 2 = 0
  · rw [ite_eq_left he] at h
    have hl : 2 * ((L - 1) / 2) + 2 = L := by omega
    have hd := congrArg (fun n => n * (L * u)) hl
    nlinarith only [h, hc, hd]
  · rw [ite_eq_right he] at h
    have hl : 2 * ((L - 1) / 2) + 1 = L := by omega
    have hd := congrArg (fun n => n * (L * u)) hl
    nlinarith only [h, hc, hd]

end KaprekarCycleCount

open KaprekarCycleCount

/-- **Explicit count of Kaprekar cycles of each length.** Let $B > 3$ be odd and $L \ge 1$, let
$K_B$ be the four-digit Kaprekar map and $X_B$ its state space, let $\varphi$ be Euler's totient
function, and let $\lambda(n)$ denote the projective order of $2$ modulo $n$. For $a \ge 1$ put
$$\mu_B(a) = \sum_{n \mid B,\ n > 1,\ \lambda(n) = a}
\left\lfloor \frac{\varphi(n)}{2a} \right\rfloor$$
and
$$N_B(L) = \mu_B(L) \left\lfloor \frac{L - 1}{2} \right\rfloor + \mu_B(2L) +
\binom{\mu_B(L)}{2} L + \sum_{a, b \mid L,\ a < b,\ \operatorname{lcm}(a, b) = L}
\mu_B(a)\, \mu_B(b) \gcd(a, b),$$
where $n$ ranges over positive divisors of $B$ and $a, b$ in the last sum range over positive
divisors of $L$. Then exactly $L \cdot N_B(L)$ points of $X_B$ have minimal period $L$ under
$K_B$.

Here $N_B(L)$ is the number of terminal cycles of length $L$ of $K_B$ on $X_B$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Theorem 24, with `μ_B` from display (14) (`jis-2026-26.4.7-thm-24`). -/
public theorem kaprekar_card_minimalPeriod_eq (B : ℕ) (hB : Odd B) (hB3 : 3 < B)
    (L : ℕ) (hL : 0 < L) :
    let μ : ℕ → ℕ := fun a =>
      ∑ n ∈ B.divisors with 1 < n ∧ projectiveOrderTwo n = a, n.totient / (2 * a)
    ((kaprekarFourDigitStates B).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep B) d = L).card =
      L * (μ L * ((L - 1) / 2) + μ (2 * L) + (μ L).choose 2 * L +
        ∑ p ∈ (L.divisors ×ˢ L.divisors).filter (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L),
          μ p.1 * μ p.2 * Nat.gcd p.1 p.2) := by
  classical
  let : NeZero B := ⟨hB.pos.ne'⟩
  have hu : IsUnit (2 : ZMod B) :=
    (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)
  have hm : Set.MapsTo twice (vertices B : Set (Finset (ZMod B))) (vertices B) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_vertices.mp hc
    exact mem_vertices.mpr ⟨x * 2, fun h => hx (hu.mul_left_injective (h.trans (zero_mul _).symm)),
      by simp [twice, sign, neg_mul]⟩
  have hp (c) (hc : c ∈ vertices B) : 0 < minimalPeriod twice c := by
    obtain ⟨x, -, rfl⟩ := mem_vertices.mp hc
    rw [sign_period hB]
    exact (projectiveOrderTwo_pos_and_pow (hB.of_dvd_nat (order_dvd_base x))).1
  have h := ordered_count (vertices B) twice (counts B) hm hp (vertex_count hB) hL
  rw [edge_fibers] at h
  dsimp only
  rw [state_count hB hB3 hL]
  exact count_arithmetic hL h

end MetaMathlibExt
