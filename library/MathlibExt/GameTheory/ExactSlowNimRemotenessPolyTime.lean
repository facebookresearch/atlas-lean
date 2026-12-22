/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExactSlowNimRemoteness
import MathlibExt.GameTheory.ExactSlowNimMRuleSmithRemoteness
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing Smith's remoteness by binary search

A parity-constrained box contains a vector of a prescribed total mass precisely when the
mass left after placing the parity bits is even and its half fits in the remaining capacities.
This eliminates the search over vectors. The three basic-vector tests together recognize an
initial interval: following the M-rule visits each lower remoteness below the original position.
-/

public section

namespace MetaMathlibExt

private theorem fill {n : ℕ} (cap : Fin n → ℕ) (t : ℕ) (ht : t ≤ ∑ i, cap i) :
    ∃ u ≤ cap, ∑ i, u i = t := by
  induction n generalizing t with
  | zero =>
    exact ⟨cap, le_rfl, le_antisymm (by simp) ht⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ht
    obtain ⟨v, hv, hsum⟩ := ih (fun i => cap i.succ) (t - cap 0) (by omega)
    refine ⟨Fin.cons (min t (cap 0)) v, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact min_le_right _ _
      · exact hv j
    · rw [Fin.sum_univ_succ]
      change min t (cap 0) + ∑ i, v i = t
      rw [hsum]
      omega

private def box {n : ℕ} (cap r : Fin n → ℕ) (t : ℕ) : Bool :=
  let h := ∑ i, r i
  let q := (t - h) / 2
  decide ((∀ i, r i ≤ cap i) ∧ h + 2 * q = t ∧ q ≤ ∑ i, (cap i - r i) / 2)

private theorem box_iff {n : ℕ} (cap r : Fin n → ℕ) (hr : ∀ i, r i < 2) (t : ℕ) :
    box cap r t = true ↔ ∃ z : Fin n → ℕ, (∀ i, z i ≤ cap i ∧ z i % 2 = r i) ∧ ∑ i, z i = t := by
  simp only [box, decide_eq_true_eq]
  constructor
  · rintro ⟨hcap, hmass, hq⟩
    obtain ⟨u, hu, hsum⟩ := fill _ _ hq
    refine ⟨fun i => r i + 2 * u i, fun i => ?_, ?_⟩
    · have h := hu i
      dsimp at h
      have := hcap i
      have := hr i
      change r i + 2 * u i ≤ cap i ∧ (r i + 2 * u i) % 2 = r i
      omega
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      exact hmass
  · rintro ⟨z, hz, hsum⟩
    have hd (i) : r i + 2 * (z i / 2) = z i := by have := (hz i).2; omega
    have ht := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd i)).trans hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    refine ⟨fun i => by have := hz i; omega, by omega, ?_⟩
    have he : (t - ∑ i, r i) / 2 = ∑ i, z i / 2 := by omega
    rw [he]
    exact Finset.sum_le_sum fun i _ => by have := hz i; omega

private def accepts {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) : Bool :=
  let c i := min (x i) b
  if Even b then
    box c (fun _ => 0) (k * b) ||
      (decide (0 < b) && box (fun i => min (x i) (b - 1)) (fun _ => 1) (k * b + k - 1))
  else decide (∃ j : Fin (k + 1), box c (fun i => if i = j then 0 else 1) (k * b) = true)

private abbrev Supported {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) :=
  ∃ z ≤ x, IsExactSlowNimBasicA0 k b z ∨ IsExactSlowNimBasicA1 k b z ∨ IsExactSlowNimBasicB k b z

private theorem accepts_iff {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) :
    accepts x b = true ↔ Supported x b := by
  by_cases he : Even b
  · simp only [accepts, ite_eq_left he, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [box_iff _ _ (fun _ => by decide), box_iff _ _ (fun _ => by decide)]
    constructor
    · rintro (⟨z, hz, hs⟩ | ⟨hb, z, hz, hs⟩)
      · exact ⟨z, fun i => (le_min_iff.mp (hz i).1).1, Or.inl ⟨hs,
          fun i => (le_min_iff.mp (hz i).1).2, he, fun i => Nat.even_iff.mpr (hz i).2⟩⟩
      · refine ⟨z, fun i => (le_min_iff.mp (hz i).1).1, Or.inr (Or.inr ⟨hs, ?_, he,
          fun i => Nat.odd_iff.mpr (hz i).2⟩)⟩
        intro i
        have := (le_min_iff.mp (hz i).1).2
        omega
    · rintro ⟨z, hz, ha | ha | hB⟩
      · exact Or.inl ⟨z, fun i => ⟨le_min (hz i) (ha.2.1 i), Nat.even_iff.mp (ha.2.2.2 i)⟩, ha.1⟩
      · exact (Nat.not_even_iff_odd.mpr ha.2.2.1 he).elim
      · exact Or.inr ⟨Nat.zero_lt_of_lt (hB.2.1 0), z, fun i =>
          ⟨le_min (hz i) (Nat.le_pred_of_lt (hB.2.1 i)), Nat.odd_iff.mp (hB.2.2.2 i)⟩, hB.1⟩
  · simp only [accepts, ite_eq_right he, decide_eq_true_eq]
    have hbox (j : Fin (k + 1)) := box_iff (fun i => min (x i) b)
      (fun i => if i = j then 0 else 1) (fun i => by split <;> decide) (k * b)
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨z, hz, hs⟩ := (hbox j).mp hj
      refine ⟨z, fun i => (le_min_iff.mp (hz i).1).1, Or.inr (Or.inl ⟨hs,
        fun i => (le_min_iff.mp (hz i).1).2, Nat.not_even_iff_odd.mp he, j, ?_, ?_⟩)⟩
      · exact Nat.even_iff.mpr (by simpa using (hz j).2)
      · intro i hi
        by_contra hn
        have h := (hz i).2
        rw [ite_eq_right hn] at h
        have := Nat.even_iff.mp hi
        omega
    · rintro ⟨z, hz, ha | ha | hB⟩
      · exact (he ha.2.2.1).elim
      · obtain ⟨j, hj, hu⟩ := ha.2.2.2
        refine ⟨j, (hbox j).mpr ⟨z, fun i => ⟨le_min (hz i) (ha.2.1 i), ?_⟩, ha.1⟩⟩
        split_ifs with h
        · simpa [h] using Nat.even_iff.mp hj
        · exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (fun hh => h (hu i hh)))
      · exact (he hB.2.2.1).elim

private theorem supported_iff {k : ℕ} (hk : 0 < k) (x : Fin (k + 1) → ℕ) (b : ℕ) :
    Supported x b ↔ b ≤ exactSlowNimBasicValue k x := by
  classical
  constructor
  · rintro ⟨z, hz, h⟩
    have hmass : k * b ≤ ∑ i, z i := by
      rcases h with h | h | h <;> have := h.1 <;> omega
    exact Nat.le_findGreatest ((Nat.le_mul_of_pos_left _ hk).trans
      (hmass.trans (Finset.sum_le_sum fun i _ => hz i))) ⟨z, hz, h⟩
  · intro hb
    induction x using (measure (fun y : Fin (k + 1) → ℕ => ∑ i, y i)).wf.induction with
    | h x ih =>
      by_cases h : b = exactSlowNimBasicValue k x
      · exact h ▸ exists_supports_exactSlowNimBasicValue k x
      have hp : 0 < exactSlowNimBasicValue k x := by omega
      let y := exactSlowNimMRuleMove x
      have hy := (exactSlowNimMRuleMove_spec hk x hp).2.1
      have hl (w : Fin (k + 1) → ℕ) : exactSlowNimMRuleLength k w = exactSlowNimBasicValue k w :=
        (exactSlowNimMRuleLength_eq_smithRemoteness hk w).trans
          (exactSlowNimBasicValue_eq_smithRemoteness hk w).symm
      have hh := exactSlowNimMRuleLength_eq hk x
      rw [ite_eq_right (Nat.ne_of_gt hp), hl, hl] at hh
      obtain ⟨z, hz, hbasic⟩ := ih y (sum_lt_of_mem_slowANimMoves _ _ _ hy)
        (show b ≤ exactSlowNimBasicValue k y by dsimp [y]; omega)
      refine ⟨z, hz.trans ?_, hbasic⟩
      intro i
      simp only [y, exactSlowNimMRuleMove, slowANimAfter]
      split <;> omega

-- Set the output bits most-significant first. Each recursive call decides just one bit.
private def searchBits (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n + 1, lo =>
    let mid := lo + 2 ^ n
    searchBits p n (if p mid then mid else lo)

private theorem searchBits_eq (p : ℕ → Bool) (v : ℕ) (hp : ∀ j, p j = true ↔ j ≤ v)
    (n lo : ℕ) (hlo : lo ≤ v) (hhi : v < lo + 2 ^ n) : searchBits p n lo = v := by
  induction n generalizing lo with
  | zero =>
    simp only [pow_zero] at hhi
    exact le_antisymm hlo (Nat.le_of_lt_succ hhi)
  | succ n ih =>
    simp only [searchBits]
    rw [pow_succ] at hhi
    by_cases h : lo + 2 ^ n ≤ v
    · rw [ite_eq_left ((hp _).mpr h)]
      exact ih _ h (by omega)
    · rw [ite_eq_right (fun hh => h ((hp _).mp hh))]
      exact ih _ hlo (by omega)

private def wireBits (l : List ℕ) : List Bool :=
  letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
  BitstringEncoding.bitEncode l

private def wireLength (l : List ℕ) : ℕ := (wireBits l).length

private theorem wireBits_cons (a : ℕ) (l : List ℕ) :
    wireBits (a :: l) = BitstringEncoding.delimit (Computability.encodeNat a) ++ wireBits l := rfl

private theorem wireLength_cons (a : ℕ) (l : List ℕ) :
    wireLength (a :: l) = 2 * a.size + 1 + wireLength l := by
  simp only [wireLength, wireBits_cons, List.length_append, BitstringEncoding.length_delimit,
    BinaryNatEncoding.length_encodeNat]

private theorem sum_lt_pow_wireLength (l : List ℕ) : l.sum < 2 ^ wireLength l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [wireLength_cons, List.sum_cons]
    let m := a.size + wireLength l
    have h₁ : a < 2 ^ m := (Nat.lt_size_self a).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have h₂ : l.sum < 2 ^ m := ih.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    refine lt_of_lt_of_le (b := 2 ^ (m + 1)) ?_
      (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
    rw [pow_succ]
    omega

private theorem sum_get_eq (l : List ℕ) : ∑ i, l.get i = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), (a :: l).get i) = _
    rw [Fin.sum_univ_succ]
    change a + ∑ i, l.get i = a + l.sum
    rw [ih]

private def oddFloor (a : ℕ) : ℕ := (a - 1) / 2

private def bonus (a : ℕ) : ℕ := if 0 < a ∧ a % 2 = 0 then 1 else 0

private theorem half_eq_floor_bonus (a : ℕ) : a / 2 = oddFloor a + bonus a := by
  unfold oddFloor bonus
  split <;> omega

private def oneEven {n : ℕ} (j i : Fin n) : ℕ := if i = j then 0 else 1

private theorem oneEven_sum {k : ℕ} (j : Fin (k + 1)) : (∑ i, oneEven j i) = k := by
  have h (i : Fin (k + 1)) : oneEven j i + (if i = j then 1 else 0 : ℕ) = 1 := by
    by_cases hi : i = j <;> simp [oneEven, hi]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib] at hs
  simpa using hs

private theorem oneEven_capacity {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    (∑ i, (c i - oneEven j i) / 2) = (∑ i, oddFloor (c i)) + bonus (c j) := by
  have h (i) : (c i - oneEven j i) / 2 =
      oddFloor (c i) + (if i = j then bonus (c j) else 0) := by
    by_cases hi : i = j
    · subst i
      simpa [oneEven] using half_eq_floor_bonus (c j)
    · simp [oneEven, hi, oddFloor]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp

private theorem box_j {k : ℕ} (c : Fin (k + 1) → ℕ) (j : Fin (k + 1)) (t : ℕ) :
    box c (oneEven j) t = true ↔ (∀ i, c i = 0 → i = j) ∧
      k + 2 * ((t - k) / 2) = t ∧ (t - k) / 2 ≤ (∑ i, oddFloor (c i)) + bonus (c j) := by
  simp only [box, decide_eq_true_eq, oneEven_sum, oneEven_capacity]
  apply and_congr_left
  intro _
  constructor
  · intro h i hz
    by_contra hij
    simpa [oneEven, hij, hz] using h i
  · intro h i
    by_cases hij : i = j
    · simp [oneEven, hij]
    · have hpos : 0 < c i := Nat.pos_of_ne_zero (fun hi => hij (h i hi))
      simp only [oneEven, ite_eq_right hij]
      omega

-- With no zero cap, using a positive even cap for the exceptional pile gains one pair.
-- A zero cap forces the exception there; two zero caps make the odd case impossible.
private theorem box_any_j {k : ℕ} (c : Fin (k + 1) → ℕ) (t : ℕ) :
    (∃ j, box c (oneEven j) t = true) ↔
    let z := Finset.univ.filter (fun i => c i = 0)
    let e := ∃ i, 0 < c i ∧ c i % 2 = 0
    k + 2 * ((t - k) / 2) = t ∧ z.card ≤ 1 ∧
      (t - k) / 2 ≤ (∑ i, oddFloor (c i)) + (if z = ∅ ∧ e then 1 else 0) := by
  classical
  let z := Finset.univ.filter (fun i => c i = 0)
  let e := ∃ i, 0 < c i ∧ c i % 2 = 0
  change _ ↔ _ ∧ z.card ≤ 1 ∧ _ ≤ _ + (if z = ∅ ∧ e then 1 else 0)
  have hz (i) : i ∈ z ↔ c i = 0 := by simp [z]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨hu, ht, hb⟩ := (box_j c j t).mp hj
    have sub : z ⊆ {j} := fun i hi => Finset.mem_singleton.mpr (hu i ((hz i).mp hi))
    refine ⟨ht, by simpa using Finset.card_le_card sub, hb.trans (Nat.add_le_add_left ?_ _)⟩
    by_cases h : 0 < c j ∧ c j % 2 = 0
    · have hnil : z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        have hi0 := (hz i).mp hi
        exact h.1.ne' ((hu i hi0) ▸ hi0)
      have ex : e := ⟨j, h⟩
      simp [bonus, h, hnil, ex]
    · simp [bonus, h]
  · rintro ⟨ht, hc, hb⟩
    by_cases hnil : z = ∅
    · have hu (i : Fin (k + 1)) : c i ≠ 0 := fun h => by simpa [hnil] using (hz i).mpr h
      by_cases he : e
      · obtain ⟨j, hj⟩ := he
        refine ⟨j, (box_j c j t).mpr ⟨fun i hi => (hu i hi).elim, ht, ?_⟩⟩
        simpa [bonus, hnil, show e from ⟨j, hj⟩, hj] using hb
      · refine ⟨0, (box_j c 0 t).mpr ⟨fun i hi => (hu i hi).elim, ht, ?_⟩⟩
        have hj : ¬ (0 < c 0 ∧ c 0 % 2 = 0) := fun h => he ⟨0, h⟩
        simpa [bonus, hj, he] using hb
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hnil
      have hu (i) (hi : c i = 0) : i = j := (Finset.card_le_one.mp hc) i ((hz i).mpr hi) j hj
      refine ⟨j, (box_j c j t).mpr ⟨hu, ht, ?_⟩⟩
      simpa [hnil, bonus, (hz j).mp hj] using hb

private def room (lower target pairs : ℕ) : Bool :=
  decide (lower + 2 * ((target - lower) / 2) = target ∧ (target - lower) / 2 ≤ pairs)

private def scalarTest {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) : Bool :=
  let c i := min (x i) b
  let d i := min (x i) (b - 1)
  if Even b then box c (fun _ => 0) (k * b) ||
    (decide (0 < b) && box d (fun _ => 1) (k * b + k - 1))
  else
    let z := Finset.univ.filter fun i => c i = 0
    let e := ∃ i, 0 < c i ∧ c i % 2 = 0
    decide (z.card ≤ 1) && room k (k * b)
      ((∑ i, oddFloor (c i)) + if z = ∅ ∧ e then 1 else 0)

private theorem scalarTest_spec {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) :
    scalarTest x b = accepts x b := by
  by_cases he : Even b
  · simp only [scalarTest, accepts, ite_eq_left he]
  · apply Bool.eq_iff_iff.mpr
    simp only [accepts, scalarTest, ite_eq_right he, decide_eq_true_eq, Bool.and_eq_true, room]
    change _ ↔ ∃ j, box (fun i => min (x i) b) (oneEven j) (k * b) = true
    rw [box_any_j]
    tauto

-- Count pairs missing below the half-threshold, without multiplying by the pile count.
private def debt (b a : ℕ) : ℕ := b / 2 - a / 2

private def exceptional (b a : ℕ) : Prop := 0 < a ∧ a % 2 = 0 ∧ a < b

private instance (b a : ℕ) : Decidable (exceptional b a) := by unfold exceptional; infer_instance

private def belowOdd (b a : ℕ) : Prop := a % 2 = 1 ∧ a < b

private instance (b a : ℕ) : Decidable (belowOdd b a) := by unfold belowOdd; infer_instance

private theorem debt_balance {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) :
    (∑ i, min (x i) b / 2) + (∑ i, debt b (x i)) = k * (b / 2) + b / 2 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin (k + 1), b / 2 := Finset.sum_congr rfl fun i _ => by unfold debt; omega
    _ = _ := by simp [Nat.succ_mul]

private theorem even_threshold {k : ℕ} (hk : 0 < k) (x : Fin (k + 1) → ℕ) (b : ℕ) (hb : Even b) :
    scalarTest x b = true ↔ (∑ i, debt b (x i)) ≤
      b / 2 + (if ∀ i, belowOdd b (x i) then 1 else 0) := by
  let h := b / 2
  let c i := min (x i) b
  let d i := min (x i) (b - 1)
  let A := ∑ i, c i / 2
  let B := ∑ i, oddFloor (d i)
  have bal : A + (∑ i, debt b (x i)) = k * h + h := debt_balance x b
  have parity := Nat.even_iff.mp hb
  have twice : b = h + h := by dsimp [h]; omega
  have mass : k * b = 2 * (k * h) := by
    conv_lhs => rw [twice, Nat.mul_add]
    omega
  have a0 : box c (fun _ => 0) (k * b) = true ↔ k * h ≤ A := by simp [box, mass, A]
  have curve (pos : 0 < b) : box d (fun _ => 1) (k * b + k - 1) = true ↔
      (∀ i, 1 ≤ d i) ∧ k * h ≤ B + 1 := by
    have ph : 0 < h := by omega
    have pm : 0 < k * h := Nat.mul_pos hk ph
    have units : (∑ _ : Fin (k + 1), (1 : ℕ)) = k + 1 := by simp
    simp only [box, decide_eq_true_eq, units, mass]
    have q : (2 * (k * h) + k - 1 - (k + 1)) / 2 = k * h - 1 := by omega
    rw [q]
    change ((_ : Prop) ∧ _ ∧ k * h - 1 ≤ B) ↔ _
    constructor
    · rintro ⟨hd, _, ht⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, ht⟩; exact ⟨hd, by omega, by omega⟩
  change (if Even b then box c (fun _ => 0) (k * b) ||
      (decide (0 < b) && box d (fun _ => 1) (k * b + k - 1)) else _) = true ↔ _
  rw [ite_eq_left hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, a0]
  change _ ↔ _ ≤ h + _
  by_cases good : ∀ i, belowOdd b (x i)
  · have pos : 0 < b := by have hh := (good 0).2; omega
    have dpos (i) : 1 ≤ d i := by have hh := good i; dsimp [belowOdd] at hh; dsimp [d]; omega
    have same : B = A := Finset.sum_congr rfl fun i _ => by
      have hh := good i; dsimp [belowOdd] at hh; dsimp [c, d, oddFloor]; omega
    simp only [ite_eq_left good, curve pos, same, pos, dpos, implies_true, true_and]
    omega
  · simp only [ite_eq_right good, Nat.add_zero]
    constructor
    · rintro (ha | ⟨pos, hc⟩)
      · omega
      obtain ⟨hd, ht⟩ := (curve pos).mp hc
      have lt : B < A := by
        apply Finset.sum_lt_sum (fun i _ => ?_)
        · obtain ⟨j, hj⟩ := Classical.not_forall.mp good
          refine ⟨j, Finset.mem_univ _, ?_⟩
          have := hd j
          dsimp [belowOdd] at hj
          dsimp [c, d, oddFloor] at *
          omega
        · dsimp [c, d, oddFloor]; omega
      omega
    · intro hd; left; omega

private theorem odd_threshold {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) (hb : ¬ Even b) :
    let Z := (Finset.univ.filter fun i => x i = 0).card
    let P := (Finset.univ.filter fun i => exceptional b (x i)).card
    scalarTest x b = true ↔ Z ≤ 1 ∧ (∑ i, debt b (x i)) + P ≤
      b / 2 + (if Z = 0 ∧ 0 < P then 1 else 0) := by
  let h := b / 2
  let c i := min (x i) b
  let z := Finset.univ.filter fun i => x i = 0
  let p := Finset.univ.filter fun i => exceptional b (x i)
  have parity := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hb)
  have twice : b = h + h + 1 := by dsimp [h]; omega
  have mass : k * b = 2 * (k * h) + k := by
    conv_lhs => rw [twice, Nat.mul_add, Nat.mul_add, mul_one]
    omega
  have zcap : (Finset.univ.filter fun i => c i = 0) = z := by
    ext i; simp only [z, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [c]; omega
  have ecap (i) : (0 < c i ∧ c i % 2 = 0) ↔ exceptional b (x i) := by
    dsimp [c, exceptional]; omega
  have ex : (∃ i, 0 < c i ∧ c i % 2 = 0) ↔ 0 < p.card := by
    simp only [Finset.card_pos, Finset.Nonempty, p, Finset.mem_filter, Finset.mem_univ, true_and,
      ecap]
  have pair : (∑ i, c i / 2) = (∑ i, oddFloor (c i)) + p.card := by
    simp_rw [half_eq_floor_bonus, bonus, ecap]
    simp [p, Finset.sum_add_distrib, Finset.sum_boole]
  have bal : (∑ i, c i / 2) + (∑ i, debt b (x i)) = k * h + h := debt_balance x b
  rw [pair] at bal
  change scalarTest x b = true ↔ z.card ≤ 1 ∧ _ + p.card ≤ h + _
  simp only [scalarTest, ite_eq_right hb, Bool.and_eq_true, decide_eq_true_eq, room]
  change ((Finset.univ.filter fun i => c i = 0).card ≤ 1 ∧ _ ∧ _ ≤ (∑ i, oddFloor (c i)) +
    (if (Finset.univ.filter fun i => c i = 0) = ∅ ∧ (∃ i, 0 < c i ∧ c i % 2 = 0) then 1 else 0)) ↔ _
  simp only [zcap, ex, ← Finset.card_eq_zero, mass, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  change (_ ∧ _ ∧ k * h ≤ _ + (if z.card = 0 ∧ 0 < p.card then 1 else 0)) ↔
    z.card ≤ 1 ∧ _ + p.card ≤ h + (if z.card = 0 ∧ 0 < p.card then 1 else 0)
  omega

private theorem supported_even_iff {k : ℕ} (hk : 0 < k) (x : Fin (k + 1) → ℕ) (b : ℕ)
    (hb : Even b) : Supported x b ↔ (∑ i, debt b (x i)) ≤
      b / 2 + (if ∀ i, belowOdd b (x i) then 1 else 0) := by
  rw [← accepts_iff, ← scalarTest_spec]
  exact even_threshold hk x b hb

private theorem supported_odd_iff {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ) (hb : ¬ Even b) :
    let Z := (Finset.univ.filter fun i => x i = 0).card
    let P := (Finset.univ.filter fun i => exceptional b (x i)).card
    Supported x b ↔ Z ≤ 1 ∧ (∑ i, debt b (x i)) + P ≤
      b / 2 + (if Z = 0 ∧ 0 < P then 1 else 0) := by
  dsimp only
  rw [← accepts_iff, ← scalarTest_spec]
  exact odd_threshold x b hb

private structure Tally where
  spent : ℕ
  zeros : ℕ
  hasException : Bool
  allBelow : Bool
  deriving DecidableEq

private def charge (b a : ℕ) : ℕ := debt b a + if b % 2 = 1 ∧ exceptional b a then 1 else 0

private def startTally : Tally := ⟨0, 0, false, true⟩

private def account (b a : ℕ) (s : Tally) : Tally :=
  ⟨min (b / 2 + 2) (s.spent + charge b a), min 2 (s.zeros + if a = 0 then 1 else 0),
    decide (exceptional b a) || s.hasException, decide (belowOdd b a) && s.allBelow⟩

private def countPiles (b : ℕ) (l : List ℕ) : Tally := l.foldr (account b) startTally

private theorem countPiles_spec (b : ℕ) (l : List ℕ) :
    countPiles b l = ⟨min (b / 2 + 2) (∑ i, charge b (l.get i)),
      min 2 (∑ i, if l.get i = 0 then 1 else 0),
      decide (∃ i, exceptional b (l.get i)), decide (∀ i, belowOdd b (l.get i))⟩ := by
  induction l with
  | nil => simp [countPiles, startTally]
  | cons a l ih =>
    change account b a (countPiles b l) = _
    rw [ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.exists_fin_succ, Fin.forall_fin_succ,
      account, Tally.mk.injEq]
    change (min _ (min _ _ + charge b a) = min _ (charge b a + ∑ i, charge b (l.get i))) ∧
      (min 2 (min 2 _ + if a = 0 then 1 else 0) =
        min 2 ((if a = 0 then 1 else 0) + ∑ i, if l.get i = 0 then 1 else 0)) ∧
      (decide (exceptional b a) || decide (∃ i, exceptional b (l.get i))) = decide (_ ∨ _) ∧
      (decide (belowOdd b a) && decide (∀ i, belowOdd b (l.get i))) = decide (_ ∧ _)
    refine ⟨by omega, by omega, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩ <;>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;> rfl

private def passes (b : ℕ) (s : Tally) : Bool :=
  if Even b then decide (s.spent ≤ b / 2 + s.allBelow.toNat)
  else decide (s.zeros ≤ 1 ∧ s.spent ≤ b / 2 + (decide (s.zeros = 0) && s.hasException).toNat)

private theorem cap_le_iff (s h : ℕ) (P : Prop) [Decidable P] :
    min (h + 2) s ≤ h + (decide P).toNat ↔ s ≤ h + (if P then 1 else 0) := by
  by_cases hp : P <;> simp [hp]

private theorem passes_many (a c : ℕ) (l : List ℕ) (b : ℕ) :
    let x := (a :: c :: l).get
    passes b (countPiles b (a :: c :: l)) = scalarTest (k := l.length + 1) x b := by
  let x := (a :: c :: l).get
  let z := Finset.univ.filter fun i => x i = 0
  let p := Finset.univ.filter fun i => exceptional b (x i)
  have hz : (∑ i, if x i = 0 then 1 else 0 : ℕ) = z.card := by simp [z, Finset.sum_boole]
  have hp : (∃ i, exceptional b (x i)) ↔ 0 < p.card := by simp [p, Finset.card_pos, Finset.Nonempty]
  apply Bool.eq_iff_iff.mpr
  rw [countPiles_spec]
  by_cases he : Even b
  · rw [even_threshold (Nat.succ_pos _) _ _ he]
    have parity := Nat.even_iff.mp he
    simp only [passes, ite_eq_left he, decide_eq_true_eq, charge, parity, Nat.zero_ne_one,
      false_and, ite_false, Nat.add_zero]
    change min (b / 2 + 2) (∑ i, debt b (x i)) ≤ b / 2 +
      (decide (∀ i, belowOdd b (x i))).toNat ↔
      (∑ i, debt b (x i)) ≤ b / 2 + (if ∀ i, belowOdd b (x i) then 1 else 0)
    exact cap_le_iff _ _ _
  · have ho := odd_threshold x b he
    dsimp only at ho
    rw [ho]
    have parity := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    change (if Even b then _ else decide (min 2 (∑ i, if x i = 0 then 1 else 0) ≤ 1 ∧
      min (b / 2 + 2) (∑ i, charge b (x i)) ≤ b / 2 +
        (decide (min 2 (∑ i, if x i = 0 then 1 else 0) = 0) &&
          decide (∃ i, exceptional b (x i))).toNat)) = true ↔
      z.card ≤ 1 ∧ (∑ i, debt b (x i)) + p.card ≤ b / 2 + _
    have hs : (∑ i, charge b (x i)) = (∑ i, debt b (x i)) + p.card := by
      simp [charge, parity, Finset.sum_add_distrib, p, Finset.sum_boole]
    simp only [ite_eq_right he, decide_eq_true_eq, hz, hs, hp]
    change _ ↔ _ ∧ _ ≤ b / 2 + (if z.card = 0 ∧ 0 < p.card then 1 else 0)
    by_cases h₀ : z.card = 0 <;> by_cases h₁ : 0 < p.card <;> simp [h₀, h₁]

private def fastRemoteness : List ℕ → ℕ
  | [] | [_] => 0
  | a :: b :: l =>
    let x : Fin ((l.length + 1) + 1) → ℕ := (a :: b :: l).get
    searchBits (accepts x) (wireLength (a :: b :: l)) 0

private theorem fastRemoteness_eq (l : List ℕ) :
    fastRemoteness l = exactSlowNimRemotenessOfList l := by
  classical
  cases l with
  | nil =>
    exact (SpragueGrundy.smithRemoteness_of_moves_eq_empty _ _
      ((slowANimMoves_singleton_eq_empty_iff _).2 (Or.inl rfl))).symm
  | cons a l =>
    cases l with
    | nil =>
      exact (SpragueGrundy.smithRemoteness_of_moves_eq_empty _ _
        ((slowANimMoves_singleton_eq_empty_iff _).2 (Or.inl rfl))).symm
    | cons b l =>
      let x : Fin ((l.length + 1) + 1) → ℕ := (a :: b :: l).get
      have hk : 0 < l.length + 1 := Nat.succ_pos _
      change searchBits (accepts x) (wireLength (a :: b :: l)) 0 = _
      have hbound : exactSlowNimBasicValue _ x ≤ ∑ i, x i := by
        unfold exactSlowNimBasicValue
        exact Nat.findGreatest_le _
      have hs : (∑ i, x i) = (a :: b :: l).sum := sum_get_eq (a :: b :: l)
      have hv := (hbound.trans_eq hs).trans_lt (sum_lt_pow_wireLength _)
      rw [searchBits_eq _ (exactSlowNimBasicValue _ x) (fun j => (accepts_iff x j).trans
        (supported_iff hk x j)) _ 0 (Nat.zero_le _) (by simpa using hv)]
      exact exactSlowNimBasicValue_eq_smithRemoteness hk x

-- The input pass reads either a terminator or a complete (tag, bit) pair per TM2 step.
-- It unframes the piles and saves one unit of search fuel per input bit.
private abbrev Tape := Option Bool

private abbrev Symbol : Tape → Type
  | none => Bool
  | some false => Option Bool
  | some true => Unit

private def tapes (w : List Bool) (p : List (Option Bool)) (t : List Unit) :
    (i : Tape) → List (Symbol i)
  | none => w
  | some false => p
  | some true => t

private theorem topWire (w : List Bool) (p : List (Option Bool)) (t : List Unit) :
    tapes w p t none = w := rfl

private theorem topPiles (w : List Bool) (p : List (Option Bool)) (t : List Unit) :
    tapes w p t (some false) = p := rfl

private theorem topTick (w : List Bool) (p : List (Option Bool)) (t : List Unit) :
    tapes w p t (some true) = t := rfl

private theorem putWire (w w' : List Bool) (p : List (Option Bool)) (t : List Unit) :
    Function.update (tapes w p t) none w' = tapes w' p t := by
  funext k
  rcases k with _ | (_ | _) <;> rfl

private theorem putPiles (w : List Bool) (p p' : List (Option Bool)) (t : List Unit) :
    Function.update (tapes w p t) (some false) p' = tapes w p' t := by
  funext k
  rcases k with _ | (_ | _) <;> rfl

private theorem putTick (w : List Bool) (p : List (Option Bool)) (t t' : List Unit) :
    Function.update (tapes w p t) (some true) t' = tapes w p t' := by
  funext k
  rcases k with _ | (_ | _) <;> rfl

private def inputStep {Λ : Type} (loop next : Λ) : Turing.TM2.Stmt Symbol Λ (Option Bool) :=
  let again : Turing.TM2.Stmt Symbol Λ (Option Bool) :=
    .load (fun _ => none) (.goto fun _ => loop)
  .pop none (fun _ b => b) (.branch Option.isSome
    (.push (some true) (fun _ => ()) (.branch (fun b => b.getD false)
      (.pop none (fun _ b => b) (.push (some false) id (.push (some true) (fun _ => ()) again)))
      (.push (some false) (fun _ => none) again))) (.goto fun _ => next))

private def pack : List (Option Bool) → List Bool
  | [] => []
  | none :: ts => false :: pack ts
  | some b :: ts => true :: b :: pack ts

private theorem pack_block (w : List Bool) (rest : List (Option Bool)) :
    pack (w.map some ++ none :: rest) = BitstringEncoding.delimit w ++ pack rest := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa only [List.map_cons, List.cons_append, pack, BitstringEncoding.delimit,
      List.cons.injEq, true_and] using ih

private def tokens : List ℕ → List (Option Bool)
  | [] => []
  | a :: l => (Computability.encodeNat a).map some ++ none :: tokens l

private theorem pack_tokens (l : List ℕ) : pack (tokens l) = wireBits l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [tokens, pack_block, ih, wireBits_cons]

private theorem tokens_le_wire (ts : List (Option Bool)) : ts.length ≤ (pack ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [pack] <;> omega

private theorem input_run {Λ : Type} (M : Λ → Turing.TM2.Stmt Symbol Λ (Option Bool))
    {loop next : Λ} (hm : M loop = inputStep loop next) (ts p : List (Option Bool)) (n : ℕ) :
    TM2Program.Run M (ts.length + 1)
      ⟨some loop, none, tapes (pack ts) p (List.replicate n ())⟩
      ⟨some next, none, tapes [] (ts.reverse ++ p) (List.replicate (n + (pack ts).length) ())⟩ := by
  induction ts generalizing p n with
  | nil =>
    apply TM2Program.Run.single
    simp [hm, inputStep, Turing.TM2.stepAux, pack, topWire, putWire]
  | cons t ts ih =>
    cases t with
    | none =>
      have h := ih (none :: p) (n + 1)
      apply TM2Program.Run.head (d := ⟨some loop, none,
        tapes (pack ts) (none :: p) (List.replicate (n + 1) ())⟩)
      · simp only [Turing.TM2.step, hm, inputStep, Turing.TM2.stepAux, pack,
          putWire, putPiles, putTick, topWire, topPiles, topTick, List.head?, List.tail,
          Option.isSome, Option.getD, Bool.cond_true, Bool.cond_false, List.replicate_succ]
      · simpa [pack, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | some b =>
      have h := ih (some b :: p) (n + 2)
      apply TM2Program.Run.head (d := ⟨some loop, none,
        tapes (pack ts) (some b :: p) (List.replicate (n + 2) ())⟩)
      · simp only [Turing.TM2.step, hm, inputStep, Turing.TM2.stepAux, pack,
          putWire, putPiles, putTick, topWire, topPiles, topTick, List.head?, List.tail,
          Option.isSome, Option.getD, Bool.cond_true, id_eq, List.replicate_succ]
      · have hz : n + 2 + (pack ts).length = n + ((pack ts).length + 1 + 1) := by omega
        simpa only [pack, List.length_cons, Nat.succ_eq_add_one, List.reverse_cons,
          List.append_assoc, List.singleton_append, hz] using h

private theorem input_correct {Λ : Type} (M : Λ → Turing.TM2.Stmt Symbol Λ (Option Bool))
    {loop next : Λ} (hm : M loop = inputStep loop next) (l : List ℕ) :
    ∃ steps ≤ wireLength l + 1, TM2Program.Run M steps
      ⟨some loop, none, tapes (wireBits l) [] []⟩
      ⟨some next, none, tapes [] (tokens l).reverse (List.replicate (wireLength l) ())⟩ := by
  have h := input_run M hm (tokens l) [] 0
  have hl : (pack (tokens l)).length = wireLength l := congrArg List.length (pack_tokens l)
  refine ⟨_, Nat.add_le_add_right ((tokens_le_wire _).trans_eq hl) 1, ?_⟩
  rw [hl, pack_tokens] at h
  simpa only [List.append_nil, Nat.zero_add, List.replicate_zero] using h

-- Two linear passes implement the adapters on either side of the timed iteration.
-- The first gathers one optional image on a scratch stack and one on the output stack;
-- the second restores the first image's order in front of the reversed second image.
open Turing TM2Program

private abbrev StreamΓ (A B : Type) : Tape → Type
  | none => A
  | some _ => B

private def streamStk {A B : Type} (x : List A) (s o : List B) : (k : Tape) → List (StreamΓ A B k)
  | none => x
  | some false => s
  | some true => o

private theorem streamStk_in {A B : Type} (x x' : List A) (s o : List B) :
    Function.update (streamStk x s o) none x' = streamStk x' s o := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem streamStk_aux {A B : Type} (x : List A) (s s' o : List B) :
    Function.update (streamStk x s o) (some false) s' = streamStk x s' o := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem streamStk_out {A B : Type} (x : List A) (s o o' : List B) :
    Function.update (streamStk x s o) (some true) o' = streamStk x s o' := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem sw {A B : Type} (x : List A) (s o : List B) : streamStk x s o none = x := rfl
private theorem sa {A B : Type} (x : List A) (s o : List B) :
    streamStk x s o (some false) = s := rfl
private theorem so {A B : Type} (x : List A) (s o : List B) :
    streamStk x s o (some true) = o := rfl

-- On two equally wide words a single finite-control scan implements either a full adder
-- or a full subtractor. The final borrow compares the words without converting them to unary.
private abbrev Gate := Bool → Bool → Bool → Bool × Bool
private abbrev CarryState := Bool × Option Bool × Bool

private def bitValue : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * bitValue w

private theorem bitValue_encodeNat (n : ℕ) : bitValue (Computability.encodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons h, bitValue, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with hp | hp <;> simp [hp] <;> omega

private theorem bitValue_half (w : List Bool) : bitValue w.tail = bitValue w / 2 := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b <;> simp [bitValue]
    omega

private theorem bitValue_low (w : List Bool) : (w.headD false).toNat = bitValue w % 2 := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [bitValue]

private def scan (g : Gate) (c : Bool) : List (Bool × Bool) → Bool × List Bool
  | [] => (c, [])
  | (a, b) :: w =>
    let d := g c a b
    let r := scan g d.1 w
    (r.1, d.2 :: r.2)

private def bitLoop {Λ : Type} (g : Gate) (loop next : Λ) :
    TM2.Stmt (StreamΓ Bool Bool) Λ CarryState :=
  let gate (v : CarryState) := g v.1 (v.2.1.getD false) v.2.2
  .pop none (fun v a => (v.1, a, false)) <| .branch (·.2.1.isSome)
    (.pop (some false) (fun v b => (v.1, v.2.1, b.getD false)) <|
      .push (some true) (fun v => (gate v).2) <|
      .load (fun v => ((gate v).1, none, false)) (.goto fun _ => loop))
    (.goto fun _ => next)

private theorem bitLoop_run {Λ : Type} (g : Gate)
    (M : Λ → TM2.Stmt (StreamΓ Bool Bool) Λ CarryState) {loop next : Λ}
    (hM : M loop = bitLoop g loop next) (w : List (Bool × Bool)) (c : Bool) (out : List Bool) :
    Run M (w.length + 1)
      ⟨some loop, (c, none, false), streamStk (w.map Prod.fst) (w.map Prod.snd) out⟩
      ⟨some next, ((scan g c w).1, none, false),
        streamStk [] [] ((scan g c w).2.reverse ++ out)⟩ := by
  induction w generalizing c out with
  | nil =>
    apply Run.single
    simp [hM, bitLoop, TM2.stepAux, scan, streamStk_in, sw]
  | cons t w ih =>
    rcases t with ⟨a, b⟩
    apply Run.head (d := ⟨some loop, ((g c a b).1, none, false),
      streamStk (w.map Prod.fst) (w.map Prod.snd) ((g c a b).2 :: out)⟩)
    · simp [TM2.step, hM, bitLoop, TM2.stepAux, streamStk_in, streamStk_aux, streamStk_out,
        sw, sa, so]
    · simpa [scan, List.append_assoc] using ih (g c a b).1 ((g c a b).2 :: out)

private def plusGate (c a b : Bool) : Bool × Bool :=
  ((a && b) || (c && (a || b)), (c ^^ a) ^^ b)

private def minusGate (c a b : Bool) : Bool × Bool :=
  ((!a && b) || (c && (!a || b)), (c ^^ a) ^^ b)

private theorem scan_plus (w : List (Bool × Bool)) (c : Bool) :
    bitValue (scan plusGate c w).2 + 2 ^ w.length * (scan plusGate c w).1.toNat =
      bitValue (w.map Prod.fst) + bitValue (w.map Prod.snd) + c.toNat := by
  induction w generalizing c with
  | nil => simp [scan, bitValue]
  | cons t w ih =>
    rcases t with ⟨a, b⟩
    have h := ih (plusGate c a b).1
    have bit : (plusGate c a b).2.toNat + 2 * (plusGate c a b).1.toNat =
        a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> decide
    simp only [scan, List.map_cons, bitValue, List.length_cons, pow_succ]
    nlinarith only [h, bit]

private theorem scan_minus (w : List (Bool × Bool)) (c : Bool) :
    bitValue (scan minusGate c w).2 + bitValue (w.map Prod.snd) + c.toNat =
      bitValue (w.map Prod.fst) + 2 ^ w.length * (scan minusGate c w).1.toNat := by
  induction w generalizing c with
  | nil => simp [scan, bitValue]
  | cons t w ih =>
    rcases t with ⟨a, b⟩
    have h := ih (minusGate c a b).1
    have bit : (minusGate c a b).2.toNat + b.toNat + c.toNat =
        a.toNat + 2 * (minusGate c a b).1.toNat := by cases a <;> cases b <;> cases c <;> decide
    simp only [scan, List.map_cons, bitValue, List.length_cons, pow_succ]
    nlinarith only [h, bit]

private theorem scan_length (g : Gate) (w : List (Bool × Bool)) (c : Bool) :
    (scan g c w).2.length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons t w ih => rcases t with ⟨a, b⟩; simp [scan, ih]

private theorem bitValue_bound (w : List Bool) : bitValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have h : a.toNat ≤ 1 := by cases a <;> decide
    simp only [bitValue, List.length_cons, pow_succ]
    omega

private theorem scan_less (w : List (Bool × Bool)) :
    (scan minusGate false w).1 = true ↔ bitValue (w.map Prod.fst) < bitValue (w.map Prod.snd) := by
  have hs := scan_minus w false
  have hw := bitValue_bound (scan minusGate false w).2
  rw [scan_length] at hw
  cases hb : (scan minusGate false w).1 <;> simp [hb] at hs ⊢ <;> omega

private abbrev St (A B : Type) := Option A × Option B

private def pushOpt {A B : Type} [Inhabited B] (k : Bool) (p : St A B → Option B)
    (q : TM2.Stmt (StreamΓ A B) Bool (St A B)) : TM2.Stmt (StreamΓ A B) Bool (St A B) :=
  .branch (fun v => (p v).isSome) (.push (some k) (fun v => (p v).getD default) q) q

private def streams {A B : Type} [Inhabited B] (f g : A → Option B) :
    Bool → TM2.Stmt (StreamΓ A B) Bool (St A B)
  | false => .pop none (fun _ a => (a, none)) <| .branch (·.1.isSome)
      (pushOpt false (fun v => v.1.bind f) <| pushOpt true (fun v => v.1.bind g) <|
        .load (fun _ => (none, none)) (.goto fun _ => false)) (.goto fun _ => true)
  | true => .pop (some false) (fun _ b => (none, b)) <| .branch (·.2.isSome)
      (.push (some true) (fun v => v.2.getD default) (.goto fun _ => true)) .halt

private theorem stream_first {A B : Type} [Inhabited B] (f g : A → Option B)
    (x : List A) (s o : List B) :
    Run (streams f g) (x.length + 1) ⟨some false, (none, none), streamStk x s o⟩
      ⟨some true, (none, none), streamStk [] ((x.filterMap f).reverse ++ s)
        ((x.filterMap g).reverse ++ o)⟩ := by
  induction x generalizing s o with
  | nil =>
    apply Run.single
    simp [streams, TM2.stepAux, streamStk_in, sw]
  | cons a x ih =>
    apply Run.head (d := ⟨some false, (none, none),
      streamStk x ((f a).toList ++ s) ((g a).toList ++ o)⟩)
    · cases hf : f a <;> cases hg : g a <;>
        simp [TM2.step, streams, TM2.stepAux, pushOpt, streamStk_in, streamStk_aux,
          streamStk_out, sw, sa, so, hf, hg]
    · cases hf : f a <;> cases hg : g a <;>
        simpa [hf, hg, List.filterMap_cons, List.append_assoc] using
          ih ((f a).toList ++ s) ((g a).toList ++ o)

private theorem stream_last {A B : Type} [Inhabited B] (f g : A → Option B) (s o : List B)
    (v : St A B) : Run (streams f g) (s.length + 1) ⟨some true, v, streamStk [] s o⟩
      ⟨none, (none, none), streamStk [] [] (s.reverse ++ o)⟩ := by
  induction s generalizing o v with
  | nil =>
    apply Run.single
    simp [streams, TM2.stepAux, streamStk_aux, sa]
  | cons b s ih =>
    apply Run.head (d := ⟨some true, (none, some b), streamStk [] s (b :: o)⟩)
    · simp [TM2.step, streams, TM2.stepAux, streamStk_aux, streamStk_out, sa, so]
    · simpa [List.append_assoc] using ih (b :: o) (none, some b)

private def streamTM {A B : Type} [Fintype A] [Fintype B] [Inhabited B]
    (f g : A → Option B) : FinTM2 where
  K := Tape
  k₀ := none
  k₁ := some true
  Γ := StreamΓ A B
  Λ := Bool
  main := false
  σ := St A B
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := streams f g

private theorem stream_endpoints {A B : Type} [Fintype A] [Fintype B] [Inhabited B]
    (f g : A → Option B) (x : List A) (y : List B) :
    initList (streamTM f g) x = ⟨some false, (none, none), streamStk x [] []⟩ ∧
      haltList (streamTM f g) y = ⟨none, (none, none), streamStk [] [] y⟩ := by
  constructor <;> simp only [initList, haltList] <;> congr 1 <;> funext k <;>
    rcases k with _ | (_ | _) <;> rfl

private noncomputable def streamComputes {A B α β : Type} [Fintype A] [Fintype B] [Inhabited B]
    (f g : A → Option B) (x : α → List A) (y : β → List B) (h : α → β)
    (spec : ∀ a, (x a).filterMap f ++ ((x a).filterMap g).reverse = y (h a)) :
    TM2ComputableInPolyTime x y h where
  tm := streamTM f g
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.X + Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let n := (x a).length + 1 + (((x a).filterMap f).reverse.length + 1)
    refine ⟨⟨n, ?_⟩, ?_⟩
    · change Run (streams f g) n (initList (streamTM f g) ((x a).map id))
        (haltList (streamTM f g) ((y (h a)).map id))
      erw [List.map_id, List.map_id]
      obtain ⟨hi, ho⟩ := stream_endpoints f g (x a) (y (h a))
      rw [hi, ho, ← spec a]
      have hf := stream_first f g (x a) [] []
      simp only [List.append_nil] at hf
      have hb := stream_last f g ((x a).filterMap f).reverse
        ((x a).filterMap g).reverse (none, none)
      have hall := hf.trans hb
      simp only [List.reverse_reverse] at hall
      unfold n
      convert! hall using 1
    · change n ≤ (Polynomial.X + Polynomial.X + Polynomial.C 2).eval (x a).length
      simp only [n, List.length_reverse, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have := List.length_filterMap_le f (x a)
      omega

-- A forward pass computes a finite-state transduction. A backward pass selects each output
-- digit using the final state, so the final borrow can decide an entire word comparison.
private abbrev SweepΓ (A C B : Type) : Tape → Type
  | none => A
  | some false => C
  | some true => B

private def bank {A C B : Type} (x : List A) (u : List C) (y : List B) :
    (k : Tape) → List (SweepΓ A C B k)
  | none => x
  | some false => u
  | some true => y

private theorem setBank₀ {A C B : Type} (x x' : List A) (u : List C) (y : List B) :
    Function.update (bank x u y) none x' = bank x' u y := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem setBank₁ {A C B : Type} (x : List A) (u u' : List C) (y : List B) :
    Function.update (bank x u y) (some false) u' = bank x u' y := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem setBank₂ {A C B : Type} (x : List A) (u : List C) (y y' : List B) :
    Function.update (bank x u y) (some true) y' = bank x u y' := by
  funext k; rcases k with _ | (_ | _) <;> rfl

private theorem bankRead {A C B : Type} (x : List A) (u : List C) (y : List B) :
    bank x u y none = x := rfl

private theorem bankAux {A C B : Type} (x : List A) (u : List C) (y : List B) :
    bank x u y (some false) = u := rfl

private theorem bankOut {A C B : Type} (x : List A) (u : List C) (y : List B) :
    bank x u y (some true) = y := rfl

private def forward {Q A C : Type} (step : Q → A → Q × C) (q : Q) : List A → Q × List C
  | [] => (q, [])
  | a :: x => let r := forward step (step q a).1 x; (r.1, (step q a).2 :: r.2)

private theorem forward_length {Q A C : Type} (step : Q → A → Q × C) (q : Q) (x : List A) :
    (forward step q x).2.length = x.length := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih => simp [forward, ih]

private abbrev SweepState (Q A C : Type) := Q × Option A × Option C

private def sweepProg {Q A C B : Type} [Inhabited A] [Inhabited C]
    (step : Q → A → Q × C) (q₀ : Q) (emit : Q → C → B) :
    Bool → TM2.Stmt (SweepΓ A C B) Bool (SweepState Q A C)
  | false => .pop none (fun s a => (s.1, a, none)) <| .branch (·.2.1.isSome)
      (.push (some false) (fun s => (step s.1 (s.2.1.getD default)).2) <|
        .load (fun s => ((step s.1 (s.2.1.getD default)).1, none, none)) (.goto fun _ => false))
      (.goto fun _ => true)
  | true => .pop (some false) (fun s c => (s.1, none, c)) <| .branch (·.2.2.isSome)
      (.push (some true) (fun s => emit s.1 (s.2.2.getD default)) (.goto fun _ => true))
      (.load (fun _ => (q₀, none, none)) .halt)

private theorem sweepFirst {Q A C B : Type} [Inhabited A] [Inhabited C]
    (step : Q → A → Q × C) (emit : Q → C → B) (q₀ q : Q) (x : List A) (u : List C) :
    Run (sweepProg step q₀ emit) (x.length + 1) ⟨some false, (q, none, none), bank x u []⟩
      ⟨some true, ((forward step q x).1, none, none),
        bank [] ((forward step q x).2.reverse ++ u) []⟩ := by
  induction x generalizing q u with
  | nil =>
    apply Run.single
    simp [forward, sweepProg, TM2.stepAux, setBank₀, bankRead]
  | cons a x ih =>
    apply Run.head (d := ⟨some false, ((step q a).1, none, none), bank x ((step q a).2 :: u) []⟩)
    · simp [TM2.step, sweepProg, TM2.stepAux, setBank₀, setBank₁, bankRead, bankAux]
    · simpa [forward, List.append_assoc] using ih (step q a).1 ((step q a).2 :: u)

private theorem sweepLast {Q A C B : Type} [Inhabited A] [Inhabited C]
    (step : Q → A → Q × C) (emit : Q → C → B) (q₀ q : Q) (v : Option C) (u : List C) (y : List B) :
    Run (sweepProg step q₀ emit) (u.length + 1) ⟨some true, (q, none, v), bank [] u y⟩
      ⟨none, (q₀, none, none), bank [] [] (u.reverse.map (emit q) ++ y)⟩ := by
  induction u generalizing v y with
  | nil =>
    apply Run.single
    simp [sweepProg, TM2.stepAux, setBank₁, bankAux]
  | cons c u ih =>
    apply Run.head (d := ⟨some true, (q, none, some c), bank [] u (emit q c :: y)⟩)
    · simp [TM2.step, sweepProg, TM2.stepAux, setBank₁, setBank₂, bankAux, bankOut]
    · simpa [List.append_assoc] using ih (some c) (emit q c :: y)

private def sweepTM {Q A C B : Type} [Fintype Q] [Fintype A] [Fintype C]
    [Inhabited A] [Inhabited C] (step : Q → A → Q × C) (q₀ : Q) (emit : Q → C → B) : FinTM2 where
  K := Tape
  k₀ := none
  k₁ := some true
  Γ := SweepΓ A C B
  Λ := Bool
  main := false
  σ := SweepState Q A C
  initialState := (q₀, none, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := sweepProg step q₀ emit

private def swept {Q A C B : Type} (step : Q → A → Q × C) (q₀ : Q) (emit : Q → C → B)
    (x : List A) : List B := let r := forward step q₀ x; r.2.map (emit r.1)

private theorem sweepEndpoints {Q A C B : Type} [Fintype Q] [Fintype A] [Fintype C]
    [Inhabited A] [Inhabited C] (step : Q → A → Q × C) (q₀ : Q) (emit : Q → C → B)
    (x : List A) (y : List B) :
    initList (sweepTM step q₀ emit) x = ⟨some false, (q₀, none, none), bank x [] []⟩ ∧
    haltList (sweepTM step q₀ emit) y = ⟨none, (q₀, none, none), bank [] [] y⟩ := by
  constructor <;> simp only [initList, haltList] <;> congr 1 <;> funext k <;>
    rcases k with _ | (_ | _) <;> rfl

private noncomputable def sweepComputes {Q A C B : Type} [Fintype Q] [Fintype A] [Fintype C]
    [Inhabited A] [Inhabited C] (step : Q → A → Q × C) (q₀ : Q) (emit : Q → C → B) :
    TM2ComputableInPolyTime id id (swept step q₀ emit) where
  tm := sweepTM step q₀ emit
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.X + Polynomial.X + Polynomial.C 2
  outputsFun x := by
    let r := forward step q₀ x
    let n := (x.length + 1) + (r.2.reverse.length + 1)
    refine ⟨⟨n, ?_⟩, ?_⟩
    · change Run (sweepProg step q₀ emit) n (initList (sweepTM step q₀ emit) (x.map id))
        (haltList (sweepTM step q₀ emit) ((swept step q₀ emit x).map id))
      erw [List.map_id, List.map_id]
      obtain ⟨hi, ho⟩ := sweepEndpoints step q₀ emit x (swept step q₀ emit x)
      rw [hi, ho]
      have hf := sweepFirst step emit q₀ q₀ x []
      simp only [List.append_nil] at hf
      have hr := sweepLast step emit q₀ r.1 none r.2.reverse []
      have hall := hf.trans hr
      simp only [List.reverse_reverse, List.append_nil] at hall
      convert! hall using 1
    · change n ≤ (Polynomial.X + Polynomial.X + Polynomial.C 2).eval x.length
      simp [n, r, forward_length, Nat.add_assoc, Nat.add_left_comm]

-- Synchronized tracks: every pass reads and writes one symbol per column. Reversing the
-- columns conjugates a left-to-right pass to a right-to-left one. A frame carries an untouched
-- track through a circuit, allowing arithmetic subcircuits to share their input.
private inductive Flow : Type → Type → Type 1 where
  | sweep {A B Q C : Type} [Fintype Q] [Fintype C] [Inhabited C]
      (step : Q → A → Q × C) (q : Q) (emit : Q → C → B) : Flow A B
  | seq {A B C : Type} [Fintype B] [Inhabited B] (p : Flow A B) (r : Flow B C) : Flow A C
  | back {A B : Type} (p : Flow A B) : Flow A B

private def Flow.run {A B : Type} : Flow A B → List A → List B
  | @Flow.sweep _ _ _ _ _ _ _ step q emit, x => swept step q emit x
  | @Flow.seq _ _ _ _ _ p r, x => r.run (p.run x)
  | .back p, x => (p.run x.reverse).reverse

private theorem Flow.len {A B : Type} (p : Flow A B) (x : List A) :
    (p.run x).length = x.length := by
  induction p with
  | sweep step q emit => simp [Flow.run, swept, forward_length]
  | seq p r hp hr => simp [Flow.run, hp, hr]
  | back p hp => simp [Flow.run, hp]

private noncomputable def reverseTM (A : Type) [Fintype A] [Inhabited A] :
    TM2ComputableInPolyTime id id (@List.reverse A) :=
  streamComputes (fun _ => none) some id id List.reverse fun x => by simp

private noncomputable def Flow.machine {A B : Type} [Fintype A] [Fintype B] [Inhabited A]
    [Inhabited B] : (p : Flow A B) → TM2ComputableInPolyTime id id p.run
  | @Flow.sweep _ _ _ _ fq fc ic step q emit =>
    @sweepComputes _ _ _ _ fq _ fc _ ic step q emit
  | @Flow.seq _ M _ fm im p r =>
    letI : Fintype M := fm
    letI : Inhabited M := im
    TM2Composition.compComputable p.machine r.machine
  | .back p => TM2Composition.compComputable (TM2Composition.compComputable (reverseTM _) p.machine)
      (reverseTM _)

private def Flow.frame {A B E : Type} [Fintype E] [Inhabited E] : Flow A B → Flow (A × E) (B × E)
  | @Flow.sweep _ _ Q C fq fc ic step q emit =>
    letI : Fintype Q := fq
    letI : Fintype C := fc
    letI : Inhabited C := ic
    .sweep (fun v (a, e) => ((step v a).1, (step v a).2, e)) q (fun v (c, e) => (emit v c, e))
  | @Flow.seq _ M _ fm im p r =>
    letI : Fintype M := fm
    letI : Inhabited M := im
    .seq p.frame r.frame
  | .back p => .back p.frame

private theorem forward_frame {A C Q E : Type} (step : Q → A → Q × C) (q : Q) (x : List (A × E)) :
    let r := forward (fun v (a, e) => ((step v a).1, (step v a).2, e)) q x
    r.1 = (forward step q (x.map Prod.fst)).1 ∧
      r.2.map Prod.fst = (forward step q (x.map Prod.fst)).2 ∧
      r.2.map Prod.snd = x.map Prod.snd := by
  induction x generalizing q with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a x ih =>
    rcases a with ⟨a, e⟩
    obtain ⟨h₁, h₂, h₃⟩ := ih (step q a).1
    simp only [forward, List.map_cons, h₁, h₂, h₃, and_self]

private theorem Flow.framed {A B E : Type} [Fintype E] [Inhabited E] (p : Flow A B)
    (x : List (A × E)) : (p.frame.run x).map Prod.fst = p.run (x.map Prod.fst) ∧
      (p.frame.run x).map Prod.snd = x.map Prod.snd := by
  induction p with
  | sweep step q emit =>
    obtain ⟨h₁, h₂, h₃⟩ := forward_frame step q x
    simp only [Flow.frame, Flow.run, swept, List.map_map, h₁]
    constructor
    · simpa only [List.map_map, Function.comp_def] using congrArg (List.map (emit _)) h₂
    · simpa only [Function.comp_def] using h₃
  | seq p r hp hr =>
    obtain ⟨a, b⟩ := hp x
    obtain ⟨c, d⟩ := hr (p.frame.run x)
    exact ⟨c.trans (congrArg r.run a), d.trans b⟩
  | back p hp =>
    obtain ⟨a, b⟩ := hp x.reverse
    simpa only [Flow.frame, Flow.run, List.map_reverse, List.reverse_reverse] using
      And.intro (congrArg List.reverse a) (congrArg List.reverse b)

private def point {A B : Type} [Fintype B] [Inhabited B] (f : A → B) : Flow A B :=
  .sweep (fun (_ : Unit) a => ((), f a)) () fun _ => id

private theorem point_run {A B : Type} [Fintype B] [Inhabited B] (f : A → B) (x : List A) :
    (point f).run x = x.map f := by
  have aux : (forward (fun (_ : Unit) a => ((), f a)) () x).2 = x.map f := by
    induction x with
    | nil => rfl
    | cons a x ih => simp [forward, ih]
  simpa [point, Flow.run, swept] using aux

private def both {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Inhabited A] [Inhabited B]
    [Inhabited C] (p : Flow A B) (r : Flow A C) : Flow A (B × C) :=
  .seq (point fun a => (a, a)) <| .seq p.frame <| .seq (point Prod.swap) <|
    .seq r.frame (point Prod.swap)

private theorem both_run {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Inhabited A]
    [Inhabited B] [Inhabited C] (p : Flow A B) (r : Flow A C) (x : List A) :
    ((both p r).run x).map Prod.fst = p.run x ∧ ((both p r).run x).map Prod.snd = r.run x := by
  let u := x.map (fun a => (a, a))
  let v := (p.frame.run u).map Prod.swap
  have ⟨a, b⟩ := p.framed u
  have ⟨c, d⟩ := r.framed v
  have hz : u.map Prod.fst = x ∧ u.map Prod.snd = x := by simp [u, List.map_map, Function.comp_def]
  have swap₁ {J K : Type} (w : List (J × K)) : (w.map Prod.swap).map Prod.fst = w.map Prod.snd :=
    by simp [List.map_map, Function.comp_def]
  have swap₂ {J K : Type} (w : List (J × K)) : (w.map Prod.swap).map Prod.snd = w.map Prod.fst :=
    by simp [List.map_map, Function.comp_def]
  have out : (both p r).run x = (r.frame.run v).map Prod.swap := by
    change (point Prod.swap).run (r.frame.run ((point Prod.swap).run
      (p.frame.run ((point fun t => (t, t)).run x)))) = _
    simp only [point_run]; rfl
  rw [out, swap₁, swap₂, c, d]
  dsimp only [v]
  rw [swap₁, swap₂, a, b, hz.1, hz.2]
  exact ⟨rfl, rfl⟩

private theorem forward_gate (g : Gate) (c : Bool) (x : List (Bool × Bool)) :
    forward (fun v (a, b) => g v a b) c x = scan g c x := by
  induction x generalizing c with
  | nil => rfl
  | cons t x ih => rcases t with ⟨a,b⟩; simp [forward, scan, ih]

private abbrev Digit (I : Type) := Flow I Bool

private def gateWord (g : Gate) (c : Bool) (out : Bool → Bool → Bool) : Digit (Bool × Bool) :=
  .sweep (fun v (a, b) => g v a b) c out

private theorem gateWord_run (g : Gate) (c : Bool) (out : Bool → Bool → Bool)
    (x : List (Bool × Bool)) :
    (gateWord g c out).run x = (scan g c x).2.map (out (scan g c x).1) := by
  simp only [gateWord, Flow.run, swept, forward_gate]

private def addWord {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (c : Bool) : Digit I :=
  .seq (both p r) (gateWord plusGate c (fun _ => id))

private def subWord {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) : Digit I :=
  .seq (both p r) (gateWord minusGate false fun borrow d => !borrow && d)

private theorem bitValue_zeroMap {A : Type} (x : List A) : bitValue (x.map fun _ => false) = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.map_cons, bitValue, Bool.toNat_false, ih, Nat.mul_zero]

private theorem addWord_value {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (x : List I)
    (c : Bool) (fits : bitValue (p.run x) + bitValue (r.run x) + c.toNat < 2 ^ x.length) :
    bitValue ((addWord p r c).run x) = bitValue (p.run x) + bitValue (r.run x) + c.toNat := by
  let w := (both p r).run x
  have ⟨hp, hr⟩ := both_run p r x
  have eqn := scan_plus w c
  rw [show w.map Prod.fst = _ from hp, show w.map Prod.snd = _ from hr, (both p r).len x] at eqn
  change bitValue ((gateWord plusGate c (fun _ => id)).run w) = _
  rw [gateWord_run, List.map_id]
  cases e : (scan plusGate c w).1 <;> simp [e] at eqn <;> omega

private theorem subWord_value {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (x : List I) :
    bitValue ((subWord p r).run x) = bitValue (p.run x) - bitValue (r.run x) := by
  let w := (both p r).run x
  have ⟨hp, hr⟩ := both_run p r x
  have eqn := scan_minus w false
  have lt := scan_less w
  have h₁ : w.map Prod.fst = p.run x := hp
  have h₂ : w.map Prod.snd = r.run x := hr
  rw [h₁, h₂] at eqn lt
  change bitValue ((gateWord minusGate false (fun borrow d => !borrow && d)).run w) = _
  rw [gateWord_run]
  cases e : (scan minusGate false w).1 with
  | false => simp [e] at eqn ⊢; omega
  | true =>
    have hl := lt.mp e
    simp only [Bool.not_true, Bool.false_and, bitValue_zeroMap, Nat.sub_eq_zero_of_le hl.le]

private def minWord {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) : Digit I :=
  subWord p (subWord p r)

private theorem minWord_value {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (x : List I) :
    bitValue ((minWord p r).run x) = min (bitValue (p.run x)) (bitValue (r.run x)) := by
  simp only [minWord, subWord_value]; omega

private theorem unzip_pair {A B : Type} (x : List (A × B)) :
    (x.map Prod.fst).zip (x.map Prod.snd) = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih]

private theorem both_zip {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Inhabited A]
    [Inhabited B] [Inhabited C] (p : Flow A B) (r : Flow A C) (x : List A) :
    (both p r).run x = (p.run x).zip (r.run x) := by
  have ⟨hp, hr⟩ := both_run p r x
  rw [← hp, ← hr, unzip_pair]

private def chooseTrack {I A : Type} [Fintype I] [Fintype A] [Inhabited I] [Inhabited A]
    (cond : Digit I) (p r : Flow I A) : Flow I A :=
  .seq (both cond (both p r)) (point fun z => if z.1 then z.2.1 else z.2.2)

private theorem zip_repeated {A C : Type} (b : Bool) (y : List A) (f : Bool × A → C) :
    ((List.replicate y.length b).zip y).map f = y.map (fun a => f (b, a)) := by
  induction y with
  | nil => rfl
  | cons a y ih => simp [List.replicate_succ, ih]

private theorem chooseTrack_run {I A : Type} [Fintype I] [Fintype A] [Inhabited I] [Inhabited A]
    (cond : Digit I) (p r : Flow I A) (x : List I) (b : Bool)
    (hc : cond.run x = List.replicate x.length b) :
    (chooseTrack cond p r).run x = if b then p.run x else r.run x := by
  let y := (both p r).run x
  have hl : y.length = x.length := (both p r).len x
  change (point (fun z : Bool × A × A => if z.1 then z.2.1 else z.2.2)).run
    ((both cond (both p r)).run x) = _
  rw [point_run, both_zip, hc, ← hl, zip_repeated]
  cases b
  · exact (both_run p r x).2
  · exact (both_run p r x).1

private def delay (c : Bool) : Digit Bool :=
  .sweep (fun last b => (b, last)) c fun _ => id

private theorem delay_last (c b : Bool) (w : List Bool) :
    (delay c).run (w ++ [b]) = c :: w := by
  have aux (v : Bool) : (forward (fun last bit : Bool => (bit, last)) v (w ++ [b])).2 = v :: w := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => simp [forward, ih]
  simpa [delay, Flow.run, swept] using aux c

private def halfWord {I : Type} (p : Digit I) : Digit I := .seq p (.back (delay false))

private theorem bitValue_append_zero (w : List Bool) : bitValue (w ++ [false]) = bitValue w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [bitValue, ih]

private theorem halfWord_value {I : Type} (p : Digit I) (x : List I) :
    bitValue ((halfWord p).run x) = bitValue (p.run x) / 2 := by
  change bitValue (((delay false).run (p.run x).reverse).reverse) = _
  generalize p.run x = w
  cases w with
  | nil => rfl
  | cons b w =>
    rw [List.reverse_cons, delay_last, List.reverse_cons, List.reverse_reverse,
      bitValue_append_zero]
    exact bitValue_half (b :: w)

private def zeroWord (I : Type) : Digit I := point fun _ => false

private def oneWord (I : Type) [Fintype I] [Inhabited I] : Digit I :=
  addWord (zeroWord I) (zeroWord I) true

private theorem zeroWord_value {I : Type} (x : List I) : bitValue ((zeroWord I).run x) = 0 := by
  rw [zeroWord, point_run, bitValue_zeroMap]

private theorem oneWord_value {I : Type} [Fintype I] [Inhabited I] (x : List I)
    (hx : 1 < 2 ^ x.length) :
    bitValue ((oneWord I).run x) = 1 := by
  rw [oneWord, addWord_value] <;> simp [zeroWord_value, hx]

-- The charge flag is supplied as a constant finite track. The three intermediate sums fit
-- whenever the threshold and the cap leave two spare bits in the workspace.
private def accountWord {I : Type} [Fintype I] [Inhabited I]
    (candidate pile spent extra : Digit I) : Digit I :=
  let h := halfWord candidate
  let one := oneWord I
  let bound := addWord h one true
  let d := subWord h (halfWord pile)
  let total := addWord spent d false
  minWord bound (chooseTrack extra (addWord total one false) total)

private theorem accountWord_value {I : Type} [Fintype I] [Inhabited I]
    (candidate pile spent extra : Digit I) (x : List I) (b a s : ℕ) (c : Bool)
    (hb : bitValue (candidate.run x) = b) (ha : bitValue (pile.run x) = a)
    (hs : bitValue (spent.run x) = s) (hc : extra.run x = List.replicate x.length c)
    (bounded : s ≤ b / 2 + 2) (fits : 2 * (b / 2) + 3 < 2 ^ x.length) :
    bitValue ((accountWord candidate pile spent extra).run x) =
      min (b / 2 + 2) (s + debt b a + c.toNat) := by
  let h := halfWord candidate
  let one := oneWord I
  let d := subWord h (halfWord pile)
  let total := addWord spent d false
  have hh : bitValue (h.run x) = b / 2 := (halfWord_value candidate x).trans (congrArg (· / 2) hb)
  have hu : bitValue (one.run x) = 1 := oneWord_value x (by omega)
  have hd : bitValue (d.run x) = debt b a := by
    simp [d, subWord_value, hh, halfWord_value, ha, debt]
  have hle : debt b a ≤ b / 2 := Nat.sub_le _ _
  have ht : bitValue (total.run x) = s + debt b a := by
    rw [show total = addWord spent d false from rfl, addWord_value, hs, hd] <;>
      simp [hs, hd]; omega
  change bitValue ((minWord (addWord h one true)
    (chooseTrack extra (addWord total one false) total)).run x) = _
  rw [minWord_value, addWord_value h one, hh, hu, chooseTrack_run _ _ _ _ _ hc]
  · have hupp : bitValue (total.run x) + bitValue (one.run x) + false.toNat < 2 ^ x.length := by
      rw [ht, hu]; change s + debt b a + 1 + 0 < _; omega
    cases c <;> simp [addWord_value total one x false hupp, ht, hu, Nat.add_assoc]
  · simp [hh, hu]; omega

private def lowSignal {I : Type} (p : Digit I) : Digit I :=
  .seq p (.sweep (fun (v : Option Bool) (b : Bool) => (v.orElse fun _ => some b, ())) none
    fun v _ => v.getD false)

private theorem lowSignal_run {I : Type} (p : Digit I) (x : List I) :
    (lowSignal p).run x = List.replicate x.length ((p.run x).headD false) := by
  let step (v : Option Bool) (b : Bool) := (v.orElse fun _ => some b, ())
  have aux (w : List Bool) (q : Option Bool) :
      (forward step q w).1 = q.orElse (fun _ => w.head?) := by
    induction w generalizing q with
    | nil => cases q <;> rfl
    | cons b w ih =>
      change (forward step (step q b).1 w).1 = _
      rw [ih]
      cases q <;> rfl
  change (forward step none (p.run x)).2.map
    (fun _ => (forward step none (p.run x)).1.getD false) = _
  rw [aux]
  simp [forward_length, p.len]

private def lessSignal {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) : Digit I :=
  .seq (both p r) (gateWord minusGate false fun carry _ => carry)

private theorem lessSignal_run {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (x : List I) :
    (lessSignal p r).run x = List.replicate x.length
      (decide (bitValue (p.run x) < bitValue (r.run x))) := by
  let w := (both p r).run x
  have ⟨hp, hr⟩ := both_run p r x
  have eqn := scan_less w
  rw [show w.map Prod.fst = _ from hp, show w.map Prod.snd = _ from hr] at eqn
  have hc : (scan minusGate false w).1 = decide (bitValue (p.run x) < bitValue (r.run x)) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using eqn)
  change (gateWord minusGate false (fun carry _ => carry)).run w = _
  rw [gateWord_run, hc]
  simp [scan_length, w, (both p r).len]

private def flagOp {I : Type} [Fintype I] [Inhabited I] (f : Bool → Bool → Bool) (p r : Digit I) :
    Digit I := .seq (both p r) (point fun z => f z.1 z.2)

private theorem flagOp_run {I : Type} [Fintype I] [Inhabited I] (f : Bool → Bool → Bool)
    (p r : Digit I) (x : List I) (a b : Bool)
    (hp : p.run x = List.replicate x.length a) (hr : r.run x = List.replicate x.length b) :
    (flagOp f p r).run x = List.replicate x.length (f a b) := by
  change (point (fun z : Bool × Bool => f z.1 z.2)).run ((both p r).run x) = _
  rw [point_run, both_zip, hp, hr]
  generalize x.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, ih]

private def extraSignal {I : Type} [Fintype I] [Inhabited I] (b a : Digit I) : Digit I :=
  flagOp (· && ·) (lowSignal b) <| flagOp (fun odd pos => !odd && pos) (lowSignal a) <|
    flagOp (· && ·) (lessSignal (zeroWord I) a) (lessSignal a b)

private theorem extraSignal_run {I : Type} [Fintype I] [Inhabited I] (p r : Digit I) (x : List I) :
    let b := bitValue (p.run x)
    let a := bitValue (r.run x)
    (extraSignal p r).run x = List.replicate x.length (decide (b % 2 = 1 ∧ exceptional b a)) := by
  have h₁ := bitValue_low (p.run x)
  have h₂ := bitValue_low (r.run x)
  have inner := flagOp_run (· && ·) _ _ x _ _
    (lessSignal_run (zeroWord I) r x) (lessSignal_run r p x)
  have mid := flagOp_run (fun odd pos => !odd && pos) _ _ x _ _ (lowSignal_run r x) inner
  rw [extraSignal, flagOp_run (· && ·) _ _ x _ _ (lowSignal_run p x) mid, zeroWord_value]
  have logic (B A : Bool) (b a : ℕ) (hB : B.toNat = b % 2) (hA : A.toNat = a % 2) :
      (B && (!A && (decide (0 < a) && decide (a < b)))) = decide (b % 2 = 1 ∧ exceptional b a) := by
    cases B <;> cases A <;> simp_all [exceptional]; omega
  exact congrArg (List.replicate x.length) (logic _ _ _ _ h₁ h₂)

private def updateSpent {I : Type} [Fintype I] [Inhabited I] (p a s : Digit I) : Digit I :=
  accountWord p a s (extraSignal p a)

private theorem updateSpent_value {I : Type} [Fintype I] [Inhabited I]
    (p r t : Digit I) (x : List I)
    (b a s : ℕ) (hb : bitValue (p.run x) = b) (ha : bitValue (r.run x) = a)
    (hs : bitValue (t.run x) = s) (bounded : s ≤ b / 2 + 2)
    (fits : 2 * (b / 2) + 3 < 2 ^ x.length) :
    bitValue ((updateSpent p r t).run x) = min (b / 2 + 2) (s + charge b a) := by
  have hx := extraSignal_run p r x
  dsimp only at hx
  rw [ha, hb] at hx
  rw [updateSpent, accountWord_value _ _ _ _ _ _ _ _ _ hb ha hs hx bounded fits]
  by_cases H : b % 2 = 1 ∧ exceptional b a <;> simp [charge, H, Nat.add_assoc]

-- Fuel is stored in unary, not as a binary natural number: even on unreachable input states,
-- constructing a candidate with that many low zero bits never requires exponential space.
private abbrev SearchState := List ℕ × ℕ × ℕ
private abbrev Letter := Option (Bool ⊕ Bool)
private def incoming (b : Bool) : Letter := some (.inl b)
private def outgoing (b : Bool) : Letter := some (.inr b)
private def project : Letter → Option Bool
  | some (.inr b) => some b
  | _ => none

private def stateWord (s : SearchState) : List Letter :=
  (wireBits s.1).map incoming ++ List.replicate s.2.1 none ++
    (Computability.encodeNat s.2.2).map outgoing

-- Each column holds the original letter (padding has none), an unread action, the finite
-- counters, and one bit each of the candidate, current pile and accumulated charge.
private abbrev Action := Bool ⊕ (Bool ⊕ Bool)
private abbrev Flags := Bool × Fin 3 × Fin 3 × Bool × Bool
private abbrev Column := Option Letter × Option Action × Flags × Bool × Bool × Bool
private abbrev SeenColumn := Column × Option Action × Option Action

private def initialFlags : Flags := (false, 0, 0, false, true)
private def initialColumn (l : Option Letter) (op : Option Action) : Column :=
  (l, op, initialFlags, false, false, false)

private def cand (z : Column) := z.2.2.2.1
private def pile (z : Column) := z.2.2.2.2.1
private def spent (z : Column) := z.2.2.2.2.2
private def flags (z : Column) := z.2.2.1
private def finishPile : Action := .inr (.inr true)
private def fuelTick : Action := .inr (.inr false)

-- Mark the first tag of each pile, including the terminator of a zero pile. Read backward,
-- the data bits then arrive most-significant first and the mark commits the complete pile.
private def decodeAction (v : Bool × Bool) (l : Letter) : (Bool × Bool) × Column :=
  match l with
  | none => (v, initialColumn (some l) (some fuelTick))
  | some (.inr b) => (v, initialColumn (some l) (some (.inl b)))
  | some (.inl b) =>
    if v.2 then ((false, false), initialColumn (some l) (some (.inr (.inl b))))
    else ((!b, b), initialColumn (some l) (if v.1 then some finishPile else none))

private def decodeFlow : Flow Letter Column := .sweep decodeAction (true, false) fun _ => id

private def workColumns (w : List Column) : List Column :=
  List.replicate w.length (initialColumn none none) ++ w.reverse

private noncomputable def workColumnsTM : TM2ComputableInPolyTime id id workColumns :=
  streamComputes (fun _ => some (initialColumn none none)) some id id workColumns fun w => by
    change w.filterMap (fun _ => some (initialColumn none none)) ++ (w.filterMap some).reverse = _
    simp [workColumns]

private def fetchStep (q : Option Action) (z : Column) : Option Action × (Column × Option Action) :=
  (q.orElse (fun _ => z.2.1), (z, if q.isSome then z.2.1 else none))

private def pending (w : List Column) : List Action := w.filterMap (fun z => z.2.1)

private theorem pending_cons (z : Column) (w : List Column) :
    pending (z :: w) = z.2.1.toList ++ pending w := by
  cases hz : z.2.1 <;> simp [pending, hz]

private theorem decodePile (w : List Bool) (first : Bool) :
    let r := forward decodeAction (first, false) ((BitstringEncoding.delimit w).map incoming)
    r.1 = (true, false) ∧ pending r.2 = (if first then [finishPile] else []) ++
      w.map (fun b => (Sum.inr (Sum.inl b) : Action)) := by
  induction w generalizing first with
  | nil => cases first <;> exact ⟨rfl, rfl⟩
  | cons b w ih =>
    let r := forward decodeAction (false, false) ((BitstringEncoding.delimit w).map incoming)
    have ⟨hs, ha⟩ := ih false
    change r.1 = _ ∧ pending (initialColumn (some (incoming true))
      (if first then some finishPile else none) :: initialColumn (some (incoming b))
      (some (.inr (.inl b))) :: r.2) = _
    refine ⟨hs, ?_⟩
    rw [pending_cons, pending_cons, show pending r.2 = _ from ha]
    cases first <;> rfl

private theorem forward_append {A B Q : Type} (f : Q → A → Q × B) (q : Q) (l r : List A) :
    forward f q (l ++ r) = (((forward f (forward f q l).1 r).1),
      (forward f q l).2 ++ (forward f (forward f q l).1 r).2) := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [forward, ih]

private theorem decodePiles (l : List ℕ) :
    let r := forward decodeAction (true, false) ((wireBits l).map incoming)
    r.1 = (true, false) ∧ pending r.2 = l.flatMap (fun a => finishPile ::
      (Computability.encodeNat a).map (fun b => (Sum.inr (Sum.inl b) : Action))) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨hs, ha⟩ := decodePile (Computability.encodeNat a) true
    obtain ⟨ts, ta⟩ := ih
    simp only [wireBits_cons, List.map_append, forward_append, hs, ts, true_and, List.flatMap_cons]
    have app (u v : List Column) : pending (u ++ v) = pending u ++ pending v :=
      List.filterMap_append
    exact (app _ _).trans (congrArg₂ List.append ha ta)

private theorem shiftIn_bits (w : List Bool) (p : ℕ) :
    w.reverse.foldl (fun a b => 2 * a + b.toNat) p = p * 2 ^ w.length + bitValue w := by
  induction w with
  | nil => simp [bitValue]
  | cons b w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      List.length_cons, pow_succ, bitValue]
    ring

private theorem shiftIn_pile (a : ℕ) :
    (Computability.encodeNat a).reverse.foldl (fun p b => 2 * p + b.toNat) 0 = a := by
  rw [shiftIn_bits, Nat.zero_mul, Nat.zero_add, bitValue_encodeNat]

private def fetchColumn : Flow Column SeenColumn :=
  .sweep fetchStep none (fun q (z, rest) => (z, rest, q))

private theorem fetchStep_spec (q : Option Action) (w : List Column) :
    let r := forward fetchStep q w
    r.1 = q.orElse (fun _ => (pending w).head?) ∧ r.2.map Prod.fst = w ∧
      r.2.filterMap Prod.snd = (if q.isSome then pending w else (pending w).tail) := by
  induction w generalizing q with
  | nil => cases q <;> exact ⟨rfl, rfl, rfl⟩
  | cons z w ih =>
    obtain ⟨screen, cols, rest⟩ := ih (fetchStep q z).1
    simp only [forward, List.map_cons, screen, cols, List.filterMap_cons, rest]
    cases q <;> cases h : z.2.1 <;> simp [fetchStep, pending, h]

private theorem fetchColumn_spec (w : List Column) :
    (fetchColumn.run w).map Prod.fst = w ∧
      (fetchColumn.run w).filterMap (fun u => u.2.1) = (pending w).tail ∧
      (fetchColumn.run w).map (fun u => u.2.2) = List.replicate w.length (pending w).head? := by
  obtain ⟨q, cols, rest⟩ := fetchStep_spec none w
  simp only [Option.orElse_none, Option.isSome_none, Bool.false_eq_true, ite_false] at q rest
  simp only [fetchColumn, Flow.run, swept, q, List.map_map, List.filterMap_map, Function.comp_def]
  exact ⟨cols, rest, by simp [forward_length]⟩

private def zipTrack {I A B C : Type} [Fintype I] [Inhabited I] [Fintype A] [Inhabited A]
    [Fintype B] [Inhabited B] [Fintype C] [Inhabited C] (p : Flow I A) (r : Flow I B)
    (f : A → B → C) : Flow I C := .seq (both p r) (point fun (a, b) => f a b)

private def shiftDigit {I : Type} (old : I → Bool) (input : I → Option Bool) : Digit I :=
  .sweep (fun (last : Option Bool) i => (some (old i),
    match input i with | none => old i | some b => last.getD b)) none fun _ => id

private def candidateBit (op : Option Action) (tick : Bool) : Option Bool :=
  match op with
  | some (.inl b) => some b
  | some (.inr (.inr false)) => some (!tick)
  | _ => none

private def pileBit : Option Action → Option Bool
  | some (.inr (.inl b)) => some b
  | _ => none

private def candInput (u : SeenColumn) := candidateBit u.2.2 (flags u.1).1
private def pileInput (u : SeenColumn) := pileBit u.2.2

private def bump (n : Fin 3) : Fin 3 := if n = 0 then 1 else 2

private def control (f : Flags) (op : Option Action) (odd pos below : Bool) : Flags :=
  if op = some fuelTick then (true, f.2)
  else if op = some finishPile then
    (f.1, bump f.2.1, if pos then f.2.2.1 else bump f.2.2.1,
      f.2.2.2.1 || (pos && !odd && below), f.2.2.2.2 && odd && below)
  else f

private def nextFlags (u : SeenColumn) := control (flags u.1) u.2.2

private def actionInfo : Flow SeenColumn (Option Letter × Option Action × Flags) :=
  let b : Digit SeenColumn := point (cand ∘ Prod.fst)
  let a : Digit SeenColumn := point (pile ∘ Prod.fst)
  let info := both (lowSignal a) (both (lessSignal (zeroWord _) a) (lessSignal a b))
  zipTrack (point (id : SeenColumn → SeenColumn)) info fun u j =>
    (u.1.1, u.2.1, nextFlags u j.1 j.2.1 j.2.2)

private def actionDigits : Flow SeenColumn (Bool × Bool × Bool) :=
  let b : Digit SeenColumn := point (cand ∘ Prod.fst)
  let a : Digit SeenColumn := point (pile ∘ Prod.fst)
  let s : Digit SeenColumn := point (spent ∘ Prod.fst)
  let done := point fun u : SeenColumn => decide (u.2.2 = some finishPile)
  let nextB := shiftDigit (cand ∘ Prod.fst) candInput
  let nextA := chooseTrack done (zeroWord _) (shiftDigit (pile ∘ Prod.fst) pileInput)
  let nextD := chooseTrack done (updateSpent b a s) s
  both nextB (both nextA nextD)

private def perAction : Flow SeenColumn Column :=
  zipTrack actionInfo actionDigits fun m v => (m.1, m.2.1, m.2.2, v)

private def micro : Flow Column Column := .seq fetchColumn perAction

private theorem zipTrack_left {I A B C D : Type} [Fintype I] [Inhabited I] [Fintype A]
    [Inhabited A] [Fintype B] [Inhabited B] [Fintype C] [Inhabited C] (p : Flow I A)
    (r : Flow I B) (f : A → B → C) (proj : C → D) (left : A → D)
    (keep : ∀ a b, proj (f a b) = left a) (w : List I) :
    ((zipTrack p r f).run w).map proj = (p.run w).map left := by
  change ((point (fun (a, b) => f a b)).run ((both p r).run w)).map proj = _
  rw [point_run, ← (both_run p r w).1]
  simp only [List.map_map, Function.comp_def, keep]

private theorem perAction_layout (w : List SeenColumn) :
    (perAction.run w).map (fun z => (z.1, z.2.1)) = w.map (fun u => (u.1.1, u.2.1)) := by
  unfold perAction
  rw [zipTrack_left (left := fun m => (m.1, m.2.1)) (keep := fun _ _ => rfl)]
  unfold actionInfo
  rw [zipTrack_left (left := fun u => (u.1.1, u.2.1)) (keep := fun _ _ => rfl), point_run]
  simp

private theorem micro_layout (w : List Column) :
    (micro.run w).map Prod.fst = w.map Prod.fst ∧ pending (micro.run w) = (pending w).tail := by
  let u := fetchColumn.run w
  have h := perAction_layout u
  have ⟨h₁, h₂, _⟩ := fetchColumn_spec w
  have raw := congrArg (List.map Prod.fst) h
  have todo := congrArg (List.filterMap Prod.snd) h
  simp only [List.map_map, List.filterMap_map, Function.comp_def] at raw todo
  constructor
  · have hw := congrArg (List.map Prod.fst) h₁
    simp only [List.map_map, Function.comp_def] at hw
    exact raw.trans hw
  · exact todo.trans h₂

private theorem pending_after (w : List Column) (n : ℕ) :
    pending (micro.run^[n] w) = (pending w).drop n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, (micro_layout w).2]
    cases pending w with
    | nil => simp
    | cons _ _ => rfl

private def verdictFlow : Digit Column :=
  let b := point cand
  let d := point spent
  let h := halfWord b
  let bonusBit := zipTrack (point flags) (lowSignal b) fun f odd =>
    if odd then decide (f.2.2.1 = 0) && f.2.2.2.1 else f.2.2.2.2
  let threshold := chooseTrack bonusBit (addWord h (zeroWord _) true) h
  let allowed := zipTrack (point flags) (lowSignal b) fun f odd =>
    decide (f.2.1 = 2) && (!odd || decide (f.2.2.1 ≤ 1))
  flagOp (fun ok high => ok && !high) allowed (lessSignal threshold d)

private def restoreLetter (q : Bool × Bool) (letter : Option Letter) (bit : Bool) :
    (Bool × Bool) × Option Letter :=
  match letter with
  | none => (q, none)
  | some (some (.inr b)) => ((true, q.2), some (outgoing b))
  | some (some (.inl b)) => (q, some (incoming b))
  | some none => ((q.1, true), if q.2 then some none else
      if q.1 || bit then some (outgoing bit) else none)

private def restoreStep (q : Bool × Bool) (cell : Column × Bool) :=
  restoreLetter q cell.1.1 cell.2

private def finishFlow : Flow Column (Option Letter) :=
  .seq (both (point id) verdictFlow) (.sweep restoreStep (false, false) fun _ => id)

private def restoreOutput (w : List (Option Letter)) : List Letter := (w.filterMap id).reverse

private noncomputable def restoreTM : TM2ComputableInPolyTime id id restoreOutput :=
  streamComputes (fun _ => none) id id id restoreOutput fun x => by simp [restoreOutput]

private def repeatFlow {A : Type} (p : Flow A A) (w : List A) : List A :=
  (p.run^[w.length + 1]) w

private noncomputable def repeatFlowTM {A : Type} [Fintype A] [Inhabited A] (p : Flow A A) :
    TM2ComputableInPolyTime id id (repeatFlow p) :=
  TM2Iteration.iterComputable (eβ := id) (f := p.run) p.machine 0
    (fun w => show (p.run w).length ≤ w.length + 0 from (p.len w).le)

private def sweepActions := repeatFlow micro

private theorem sweep_original (w : List Column) :
    (sweepActions w).map Prod.fst = w.map Prod.fst := by
  have keep (n : ℕ) (u : List Column) : (micro.run^[n] u).map Prod.fst = u.map Prod.fst := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, (micro_layout u).1]
  exact keep _ _

private theorem sweep_exhausted (w : List Column) : pending (sweepActions w) = [] := by
  change pending (micro.run^[w.length + 1] w) = []
  apply List.eq_nil_of_length_eq_zero
  rw [pending_after, List.length_drop]
  have h : (pending w).length ≤ w.length := List.length_filterMap_le _ _
  omega

private noncomputable def actionLoopTM : TM2ComputableInPolyTime id id sweepActions :=
  repeatFlowTM micro

private def rawAdvance : List Letter → List Letter :=
  (restoreOutput ∘ finishFlow.run) ∘ (sweepActions ∘ (workColumns ∘ decodeFlow.run))

private noncomputable def rawAdvanceTM : TM2ComputableInPolyTime id id rawAdvance := by
  let prep := TM2Composition.compComputable decodeFlow.machine workColumnsTM
  let body := TM2Composition.compComputable prep actionLoopTM
  let out := TM2Composition.compComputable finishFlow.machine restoreTM
  let machine := TM2Composition.compComputable body out
  exact machine

private def seed (l : List ℕ) : SearchState := (l, wireLength l, 0)

private theorem map_tick {A : Type} (x : List A) :
    x.filterMap (fun _ => some (none : Letter)) = List.replicate x.length none := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih, List.replicate_succ]

private noncomputable def seedTM : TM2ComputableInPolyTime wireBits stateWord seed :=
  streamComputes (fun b => some (incoming b)) (fun _ => some none) _ _ _ fun l => by
    simp [stateWord, seed, wireLength, map_tick, Computability.encodeNat, Computability.encodeNum]

private theorem project_aux (n : ℕ) :
    (List.replicate n (none : Letter)).filterMap project = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.filterMap_cons, project, ih]

private theorem project_left (w : List Bool) : (w.map incoming).filterMap project = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [List.filterMap_cons, incoming, project, ih]

private theorem project_right (w : List Bool) : (w.map outgoing).filterMap project = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [outgoing, project, ih]

private noncomputable def finalTM :
    TM2ComputableInPolyTime stateWord Computability.encodeNat (fun s : SearchState => s.2.2) :=
  streamComputes project (fun _ => none) _ _ _ fun s => by
    have h : (stateWord s).filterMap project = Computability.encodeNat s.2.2 := by
      simp only [stateWord, List.filterMap_append, project_left, project_aux, project_right,
        List.nil_append]
    simp [h]

private def oracle : List ℕ → ℕ → Bool
  | [], m | [_], m => decide (m = 0)
  | a :: b :: l, m => passes m (countPiles m (a :: b :: l))

private def advance : SearchState → SearchState
  | (l, 0, p) => (l, 0, p)
  | (l, n + 1, p) =>
    let b := oracle l (p * 2 ^ (n + 1) + 2 ^ n)
    (l, n, if b then 2 * p + 1 else 2 * p)

private theorem state_length (l : List ℕ) (n p : ℕ) :
    (stateWord (l, n, p)).length = wireLength l + n + p.size := by
  simp [stateWord, wireLength, BinaryNatEncoding.length_encodeNat, Nat.add_assoc]

private theorem work_width (w : List Letter) :
    (workColumns (decodeFlow.run w)).length = 2 * w.length := by
  simp [workColumns, decodeFlow.len, Nat.two_mul]

private theorem threshold_fits (l : List ℕ) (n p : ℕ) :
    let b := p * 2 ^ (n + 1) + 2 ^ n
    2 * (b / 2) + 3 < 2 ^ (workColumns (decodeFlow.run (stateWord (l, n + 1, p)))).length := by
  dsimp only
  rw [work_width, state_length]
  let N := wireLength l + (n + 1) + p.size
  have np : 0 < N := by dsimp [N]; omega
  have hp := Nat.lt_size_self p
  have hpow : 2 ^ (n + 1) + p * 2 ^ (n + 1) ≤ 2 ^ N := by
    calc
      _ = (p + 1) * 2 ^ (n + 1) := by ring
      _ ≤ 2 ^ p.size * 2 ^ (n + 1) := Nat.mul_le_mul_right _ hp
      _ = 2 ^ (p.size + (n + 1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
  have pos := Nat.two_pow_pos n
  rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ _ _] at hpow ⊢
  have hb : p * (2 ^ n * 2) + 2 ^ n < 2 ^ N := by omega
  change 2 * ((p * (2 ^ n * 2) + 2 ^ n) / 2) + 3 < 2 ^ (2 * N)
  by_cases small : N = 1
  · rw [small] at hb ⊢; norm_num at hb ⊢; omega
  · have hh : 4 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ N by omega)
    rw [Nat.two_mul N, pow_add]
    have bound := Nat.mul_le_mul_right (2 ^ N) hh
    omega

private theorem advance_nonexpanding (s : SearchState) :
    (stateWord (advance s)).length ≤ (stateWord s).length + 0 := by
  rcases s with ⟨l, n, p⟩
  cases n with
  | zero => simp [advance]
  | succ n =>
    simp only [advance, state_length, Nat.add_zero]
    have hp := Nat.lt_size_self p
    split <;> (have hh : (2 * p + 1).size ≤ p.size + 1 :=
      Nat.size_le.mpr (by rw [pow_succ]; omega))
    · omega
    · have hh' := Nat.size_le_size (show 2 * p ≤ 2 * p + 1 by omega)
      omega

private theorem advance_all (l : List ℕ) (n p r : ℕ) :
    ((advance^[n + r]) (l, n, p)).2.2 = searchBits (oracle l) n (p * 2 ^ n) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.zero_add, searchBits, pow_zero, mul_one]
    induction r with
    | zero => rfl
    | succ r ih => simpa only [Function.iterate_succ_apply, advance] using ih
  | succ n ih =>
    rw [show n + 1 + r = (n + r) + 1 by omega, Function.iterate_succ_apply]
    simp only [advance, searchBits]
    by_cases h : oracle l (p * 2 ^ (n + 1) + 2 ^ n) = true
    · simp only [ite_eq_left h, ih]
      congr 1
      ring
    · simp only [ite_eq_right h, ih]
      congr 1
      ring

private theorem search_all (l : List ℕ) :
    searchBits (oracle l) (wireLength l) 0 = fastRemoteness l := by
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil =>
      exact searchBits_eq _ 0 (by intro j; simp [oracle]) _ 0 le_rfl (by positivity)
    | cons b l =>
      have h : oracle (a :: b :: l) = accepts (k := l.length + 1) (a :: b :: l).get :=
        funext fun m => (passes_many a b l m).trans (scalarTest_spec _ m)
      rw [h]
      rfl

private theorem advance_final (l : List ℕ) :
    ((advance^[(stateWord (seed l)).length + 1]) (seed l)).2.2 =
      exactSlowNimRemotenessOfList l := by
  obtain ⟨r, hr⟩ : ∃ r, (stateWord (seed l)).length + 1 = wireLength l + r :=
    Nat.exists_eq_add_of_le (by simp [seed, state_length]; omega)
  rw [hr]
  simpa only [seed, zero_mul, search_all, fastRemoteness_eq] using advance_all l (wireLength l) 0 r

private theorem remoteness_of_advance (m : TM2ComputableInPolyTime stateWord stateWord advance) :
    letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
    ComplexityTheory.IsPolyTime exactSlowNimRemotenessOfList := by
  let stepMany := TM2Iteration.iterComputable m 0 advance_nonexpanding
  let middle := TM2Composition.compComputable seedTM stepMany
  let allSteps := TM2Composition.compComputable middle finalTM
  have he : ((fun s : SearchState => s.2.2) ∘
      ((fun s => (advance^[(stateWord s).length + 1]) s) ∘ seed)) =
      exactSlowNimRemotenessOfList := funext advance_final
  change Nonempty (TM2ComputableInPolyTime wireBits Computability.encodeNat _)
  rw [← he]
  exact ⟨allSteps⟩

private noncomputable def interpretWords {I J S T : Type} {f : List I → List J}
    (m : TM2ComputableInPolyTime id id f) (e : S → List I) (o : T → List J) (g : S → T)
    (h : ∀ s, f (e s) = o (g s)) : TM2ComputableInPolyTime e o g where
  tm := m.tm
  inputAlphabet := m.inputAlphabet
  outputAlphabet := m.outputAlphabet
  time := m.time
  outputsFun s := by simpa only [id_eq, h] using m.outputsFun (e s)

private theorem remoteness_of_rawAdvance
    (h : ∀ s, rawAdvance (stateWord s) = stateWord (advance s)) :
    letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
    ComplexityTheory.IsPolyTime exactSlowNimRemotenessOfList :=
  remoteness_of_advance (interpretWords rawAdvanceTM stateWord stateWord advance h)

private theorem remoteness_of_machine
    (h : Nonempty (Turing.TM2ComputableInPolyTime wireBits Computability.encodeNat
      fastRemoteness)) :
    letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
    ComplexityTheory.IsPolyTime exactSlowNimRemotenessOfList := by
  rw [← funext fastRemoteness_eq]
  exact h

-- A word represents three little-endian registers and one broadcast control state.
private structure Registers where
  f : Flags
  b : ℕ
  a : ℕ
  d : ℕ

private structure Represents (w : List Column) (r : Registers) : Prop where
  uniform : ∀ z ∈ w, flags z = r.f
  candidate : bitValue (w.map cand) = r.b
  current : bitValue (w.map pile) = r.a
  charged : bitValue (w.map spent) = r.d

private def shifted (n : ℕ) : Option Bool → ℕ
  | none => n
  | some b => 2 * n + b.toNat

private def Registers.step (r : Registers) (op : Option Action) : Registers :=
  ⟨control r.f op (decide (r.a % 2 = 1)) (decide (0 < r.a)) (decide (r.a < r.b)),
    shifted r.b (candidateBit op r.f.1),
    if op = some finishPile then 0 else shifted r.a (pileBit op),
    if op = some finishPile then min (r.b / 2 + 2) (r.d + charge r.b r.a) else r.d⟩

private structure Fits (k : ℕ) (r : Registers) (op : Option Action) : Prop where
  left : ∀ b, candidateBit op r.f.1 = some b → 2 * r.b + b.toNat < 2 ^ k
  right : ∀ b, pileBit op = some b → 2 * r.a + b.toNat < 2 ^ k
  marker : op = some finishPile → r.d ≤ r.b / 2 + 2 ∧ 2 * (r.b / 2) + 3 < 2 ^ k

private theorem uniform_map {I A : Type} (w : List I) (f : I → A) (a : A) :
    w.map f = List.replicate w.length a ↔ ∀ i ∈ w, f i = a := by
  induction w with
  | nil => simp
  | cons i w ih => simp [List.replicate_succ, ih]

private theorem zip_const {I A B C : Type} [Fintype I] [Inhabited I] [Fintype A] [Inhabited A]
    [Fintype B] [Inhabited B] [Fintype C] [Inhabited C] (p : Flow I A) (q : Flow I B)
    (f : A → B → C) (w : List I) (b : B) (hb : q.run w = List.replicate w.length b) :
    (zipTrack p q f).run w = (p.run w).map (fun a => f a b) := by
  change (point _).run ((both p q).run w) = _
  rw [point_run, both_zip, hb, ← p.len w]
  generalize p.run w = v
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons,
      List.map_cons, ih]

private theorem broadcast_pair {I A B : Type} [Fintype I] [Inhabited I] [Fintype A] [Inhabited A]
    [Fintype B] [Inhabited B] (p : Flow I A) (q : Flow I B) (w : List I) (a : A) (b : B)
    (ha : p.run w = List.replicate w.length a) (hb : q.run w = List.replicate w.length b) :
    (both p q).run w = List.replicate w.length (a, b) := by
  rw [both_zip, ha, hb]
  generalize w.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.zip_cons_cons, ih]

private theorem zipTrack_right {I A B C D : Type} [Fintype I] [Inhabited I] [Fintype A]
    [Inhabited A] [Fintype B] [Inhabited B] [Fintype C] [Inhabited C] (p : Flow I A)
    (q : Flow I B) (f : A → B → C) (g : C → D) (h : B → D) (e : ∀ a b, g (f a b) = h b)
    (w : List I) : ((zipTrack p q f).run w).map g = (q.run w).map h := by
  change ((point _).run ((both p q).run w)).map g = _
  rw [point_run, ← (both_run p q w).2]
  simp only [List.map_map, Function.comp_def, e]

private theorem low_value {I : Type} (p : Digit I) (w : List I) :
    (lowSignal p).run w = List.replicate w.length (decide (bitValue (p.run w) % 2 = 1)) := by
  rw [lowSignal_run]
  congr 1
  have h := bitValue_low (p.run w)
  rw [← h]
  cases (p.run w).headD false <;> rfl

private theorem shift_value {I : Type} (old : I → Bool) (input : I → Option Bool)
    (w : List I) (v : Option Bool) (hv : ∀ i ∈ w, input i = v)
    (fit : ∀ b, v = some b → 2 * bitValue (w.map old) + b.toNat < 2 ^ w.length) :
    bitValue ((shiftDigit old input).run w) = shifted (bitValue (w.map old)) v := by
  let gate (q : Option Bool) (i : I) := (some (old i),
    match input i with | none => old i | some b => q.getD b)
  change bitValue ((forward gate none w).2.map id) = _
  rw [List.map_id]
  cases v with
  | none =>
    have keep (x : List I) (q : Option Bool) (hx : ∀ i ∈ x, input i = none) :
        (forward gate q x).2 = x.map old := by
      induction x generalizing q with
      | nil => rfl
      | cons a x ih =>
        simp only [forward, gate, hx a List.mem_cons_self, List.map_cons,
          ih _ (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
    rw [keep _ _ hv]; rfl
  | some b =>
    have carry (x : List I) (q : Option Bool) (hx : ∀ i ∈ x, input i = some b) :
        bitValue (forward gate q x).2 + 2 ^ x.length * ((forward gate q x).1.getD b).toNat =
          2 * bitValue (x.map old) + (q.getD b).toNat := by
      induction x generalizing q with
      | nil => simp [forward, bitValue]
      | cons i x ih =>
        have h := ih (some (old i)) (fun j hj => hx j (List.mem_cons_of_mem _ hj))
        simp only [forward, gate, hx i List.mem_cons_self, bitValue, List.map_cons,
          List.length_cons, pow_succ, Option.getD_some] at h ⊢
        nlinarith only [h]
    have h := carry w none hv
    have lt := fit b rfl
    cases e : (forward gate none w).1.getD b <;>
      simp [e, shifted] at h ⊢ <;> omega

private theorem action_flags (w : List SeenColumn) (f : Flags) (op : Option Action)
    (hf : ∀ u ∈ w, flags u.1 = f) (ho : ∀ u ∈ w, u.2.2 = op) :
    (perAction.run w).map flags = List.replicate w.length (control f op
      (decide (bitValue (w.map (pile ∘ Prod.fst)) % 2 = 1))
      (decide (0 < bitValue (w.map (pile ∘ Prod.fst))))
      (decide (bitValue (w.map (pile ∘ Prod.fst)) < bitValue (w.map (cand ∘ Prod.fst))))) := by
  let a : Digit SeenColumn := point (pile ∘ Prod.fst)
  let b : Digit SeenColumn := point (cand ∘ Prod.fst)
  have h := broadcast_pair _ _ w _ _ (low_value a w) (broadcast_pair _ _ w _ _
    (lessSignal_run (zeroWord _) a w) (lessSignal_run a b w))
  rw [zeroWord_value] at h
  unfold perAction
  rw [zipTrack_left actionInfo actionDigits (fun m v => (m.1, m.2.1, m.2.2, v)) flags
    (fun m => m.2.2) (fun _ _ => rfl)]
  unfold actionInfo
  rw [zip_const (hb := h), point_run (id : SeenColumn → SeenColumn), List.map_id, List.map_map]
  apply (uniform_map _ _ _).2
  intro u hu
  simp only [Function.comp_apply, nextFlags, hf u hu, ho u hu, a, b, point_run]

private theorem micro_sim (w : List Column) (r : Registers) (op : Option Action)
    (hw : Represents w r) (hop : (pending w).head? = op) (fit : Fits w.length r op) :
    Represents (micro.run w) (r.step op) := by
  let u := fetchColumn.run w
  have ⟨orig, _, seen⟩ := fetchColumn_spec w
  have len : u.length = w.length := fetchColumn.len w
  have get (g : Column → Bool) : u.map (g ∘ Prod.fst) = w.map g := by
    simpa only [List.map_map] using congrArg (List.map g) orig
  have hf (z) (hz : z ∈ u) : flags z.1 = r.f := hw.uniform _ (by
    rw [← orig]; exact List.mem_map.mpr ⟨z, hz, rfl⟩)
  have ho : ∀ z ∈ u, z.2.2 = op := (uniform_map u _ _).1 (by rw [len, ← hop]; exact seen)
  let b : Digit SeenColumn := point (cand ∘ Prod.fst)
  let a : Digit SeenColumn := point (pile ∘ Prod.fst)
  let d : Digit SeenColumn := point (spent ∘ Prod.fst)
  have hb : bitValue (b.run u) = r.b := by simp only [b, point_run, get, hw.candidate]
  have ha : bitValue (a.run u) = r.a := by simp only [a, point_run, get, hw.current]
  have hd : bitValue (d.run u) = r.d := by simp only [d, point_run, get, hw.charged]
  let done := point fun z : SeenColumn => decide (z.2.2 = some finishPile)
  have mark : done.run u = List.replicate u.length (decide (op = some finishPile)) := by
    rw [show done = point _ from rfl, point_run, uniform_map]; intro z hz; rw [ho z hz]
  let B := shiftDigit (cand ∘ Prod.fst) candInput
  let A := chooseTrack done (zeroWord _) (shiftDigit (pile ∘ Prod.fst) pileInput)
  let D := chooseTrack done (updateSpent b a d) d
  have bits : (perAction.run u).map (fun z => z.2.2.2) = (both B (both A D)).run u := by
    unfold perAction
    rw [zipTrack_right actionInfo actionDigits (fun m v => (m.1, m.2.1, m.2.2, v))
      (fun z : Column => z.2.2.2) id (fun _ _ => rfl), List.map_id]; rfl
  have proj (g : Bool × Bool × Bool → Bool) := congrArg (List.map g) bits
  have two := both_run B (both A D) u
  have three := both_run A D u
  have via (g : Bool × Bool → Bool) := congrArg (List.map g) two.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := action_flags u r.f op hf ho
    rw [get, get, hw.current, hw.candidate] at h
    apply (uniform_map _ _ _).1
    rw [micro.len, ← len]; exact h
  · have h : (perAction.run u).map cand = B.run u := by
      change ((perAction.run u).map (fun z => z.2.2.2.1)) = _
      simpa only [List.map_map, Function.comp_def] using (proj Prod.fst).trans two.1
    change bitValue ((perAction.run u).map cand) = _
    rw [h, show B = shiftDigit _ _ from rfl, shift_value (v := candidateBit op r.f.1), get,
      hw.candidate]
    · rfl
    · intro i hi; simp only [candInput, hf i hi, ho i hi]
    · rw [get, hw.candidate, len]; exact fit.left
  · have h : (perAction.run u).map pile = A.run u := by
      have inner := (via Prod.fst).trans three.1
      simp only [List.map_map] at inner
      change ((perAction.run u).map (fun z => z.2.2.2.2.1)) = _
      simpa only [List.map_map, Function.comp_def] using (proj (Prod.fst ∘ Prod.snd)).trans inner
    change bitValue ((perAction.run u).map pile) = _
    rw [h, show A = chooseTrack done _ _ from rfl, chooseTrack_run _ _ _ _ _ mark]
    by_cases e : op = some finishPile
    · simp [e, Registers.step, zeroWord_value]
    · simp only [e, decide_false, Bool.false_eq_true, ite_false, Registers.step]
      rw [shift_value (v := pileBit op), get, hw.current]
      · intro i hi; simp only [pileInput, ho i hi]
      · rw [get, hw.current, len]; exact fit.right
  · have h : (perAction.run u).map spent = D.run u := by
      have inner := (via Prod.snd).trans three.2
      simp only [List.map_map] at inner
      change ((perAction.run u).map (fun z => z.2.2.2.2.2)) = _
      simpa only [List.map_map, Function.comp_def] using (proj (Prod.snd ∘ Prod.snd)).trans inner
    change bitValue ((perAction.run u).map spent) = _
    rw [h, show D = chooseTrack done _ _ from rfl, chooseTrack_run _ _ _ _ _ mark]
    by_cases e : op = some finishPile
    · simpa [Registers.step, e] using updateSpent_value b a d u _ _ _ hb ha hd (fit.marker e).1
        (len ▸ (fit.marker e).2)
    · simpa [Registers.step, e] using hd

-- A trace records exactly the actions for which a finite-width shift or charge is needed.
private inductive Trace (k : ℕ) : Registers → List Action → Registers → Prop where
  | nil (r) : Trace k r [] r
  | cons {r t op ops} : Fits k r (some op) → Trace k (r.step (some op)) ops t →
      Trace k r (op :: ops) t

private theorem Trace.append {k r t v xs ys} (h : Trace k r xs t) (g : Trace k t ys v) :
    Trace k r (xs ++ ys) v := by
  induction h with
  | nil => exact g
  | cons hf _ ih => exact .cons hf (ih g)

private theorem trace_run {k r t ops} (h : Trace k r ops t) (w : List Column)
    (hr : Represents w r) (len : w.length = k) (todo : pending w = ops)
    (n : ℕ) (hn : ops.length ≤ n) : Represents (micro.run^[n] w) t := by
  induction h generalizing w n with
  | nil r =>
    induction n generalizing w with
    | zero => exact hr
    | succ n ih =>
      have hf : Fits w.length r none := ⟨by simp [candidateBit], by simp [pileBit], by simp⟩
      have hs := micro_sim w r none hr (by rw [todo]; rfl) hf
      rw [Function.iterate_succ_apply]
      exact ih _ (by simpa [Registers.step, control, candidateBit, pileBit, shifted] using hs)
        ((micro.len w).trans len) (by rw [(micro_layout w).2, todo]; rfl) (by simp)
  | @cons r t op ops hf _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact ih _ (micro_sim w r _ hr (by rw [todo]; rfl) (len ▸ hf)) ((micro.len w).trans len)
        (by rw [(micro_layout w).2, todo]; rfl) n (by simpa using hn)

private def initRegs : Registers := ⟨initialFlags, 0, 0, 0⟩
private def prepared (w : List Letter) := workColumns (decodeFlow.run w)
private def pileOps (l : List ℕ) := l.flatMap (fun a => finishPile ::
  (Computability.encodeNat a).map (fun b => (Sum.inr (Sum.inl b) : Action)))
private def prefixOps (p : ℕ) : List Action := (Computability.encodeNat p).reverse.map Sum.inl

private theorem prepared_init (w : List Letter) : Represents (prepared w) initRegs ∧
    (prepared w).map Prod.fst = List.replicate w.length none ++ w.reverse.map some := by
  let cols := (forward decodeAction (true, false) w).2
  have hc : decodeFlow.run w = cols := by simp [decodeFlow, Flow.run, swept, cols]
  have aux (v : Bool × Bool) (x : List Letter) :
      ((forward decodeAction v x).2.map Prod.fst = x.map some) ∧
      ∀ z ∈ (forward decodeAction v x).2, flags z = initialFlags ∧
        cand z = false ∧ pile z = false ∧ spent z = false := by
    induction x generalizing v with
    | nil => simp [forward]
    | cons l x ih =>
      obtain ⟨h, g⟩ := ih (decodeAction v l).1
      have one : (decodeAction v l).2.1 = some l ∧ flags (decodeAction v l).2 = initialFlags ∧
          cand (decodeAction v l).2 = false ∧ pile (decodeAction v l).2 = false ∧
          spent (decodeAction v l).2 = false := by
        rcases v with ⟨s, t⟩
        rcases l with _ | (a | a) <;> cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [forward, List.map_cons, one.1, h, true_and, List.forall_mem_cons]
      exact ⟨one.2, g⟩
  obtain ⟨orig, h⟩ := aux (true, false) w
  have len : cols.length = w.length := forward_length _ _ _
  have allz (z) (hz : z ∈ prepared w) : flags z = initialFlags ∧ cand z = false ∧
      pile z = false ∧ spent z = false := by
    rw [prepared, hc, workColumns, List.mem_append] at hz
    rcases hz with hp | hp
    · have eq := List.eq_of_mem_replicate hp
      subst z; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact h z (List.mem_reverse.mp hp)
  have zero (f : Column → Bool) (hf : ∀ z ∈ prepared w, f z = false) :
      bitValue ((prepared w).map f) = 0 := by
    have h := (uniform_map _ _ _).2 hf
    have g := (uniform_map (prepared w) (fun _ => false) false).2 (fun _ _ => rfl)
    rw [h, ← g, bitValue_zeroMap]
  refine ⟨⟨fun z hz => (allz z hz).1, zero _ (fun z hz => (allz z hz).2.1),
    zero _ (fun z hz => (allz z hz).2.2.1), zero _ (fun z hz => (allz z hz).2.2.2)⟩, ?_⟩
  change (workColumns (decodeFlow.run w)).map Prod.fst = _
  simp only [hc, workColumns, List.map_append, List.map_replicate, List.map_reverse, len]
  change _ ++ ((forward decodeAction (true, false) w).2.map Prod.fst).reverse = _
  rw [orig]; rfl

private theorem prepared_ops (l : List ℕ) (n p : ℕ) :
    pending (prepared (stateWord (l, n, p))) = prefixOps p ++
      List.replicate n fuelTick ++ (pileOps l).reverse := by
  let v := (true, false)
  let w := stateWord (l, n, p)
  have ticks (j : ℕ) :
      let r := forward decodeAction v (List.replicate j none)
      r.1 = v ∧ pending r.2 = List.replicate j fuelTick := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨h, g⟩ := ih
      simp only [List.replicate_succ, forward, decodeAction, h, true_and, pending_cons]
      exact congrArg (fuelTick :: ·) g
  have outs (x : List Bool) : pending (forward decodeAction v (x.map outgoing)).2 =
      x.map Sum.inl := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg ((Sum.inl b : Action) :: ·) ih
  have app (u x : List Column) : pending (u ++ x) = pending u ++ pending x := List.filterMap_append
  have pad (j : ℕ) : pending (List.replicate j (initialColumn none none)) = [] := by
    induction j with
    | zero => rfl
    | succ j ih => simpa only [List.replicate_succ, pending_cons, initialColumn,
        Option.toList_none, List.nil_append] using ih
  obtain ⟨hs, hp⟩ := decodePiles l
  have raw : pending (forward decodeAction v w).2 = pileOps l ++ List.replicate n fuelTick ++
      (Computability.encodeNat p).map Sum.inl := by
    unfold w stateWord
    simp only [forward_append, app, v, hs, (ticks n).1, hp, (ticks n).2, outs, pileOps]
  have rev (x : List Column) : pending x.reverse = (pending x).reverse := List.filterMap_reverse
  simp only [prepared, decodeFlow, Flow.run, swept, List.map_id, workColumns, app, pad,
    List.nil_append, rev]
  change (pending (forward decodeAction v w).2).reverse = _
  rw [raw]; simp [prefixOps, List.reverse_append, List.map_reverse, List.append_assoc]

private def readBits (v : ℕ) (xs : List Bool) := xs.foldl (fun a b => 2 * a + b.toNat) v

private theorem readBits_mono (xs : List Bool) (v : ℕ) : v ≤ readBits v xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons b xs ih => exact (show v ≤ 2 * v + b.toNat by omega).trans (ih _)

private def digitOp (left : Bool) (b : Bool) : Action := if left then .inl b else .inr (.inl b)
private def regDigit (left : Bool) (r : Registers) := if left then r.b else r.a
private def putDigit (left : Bool) (r : Registers) (v : ℕ) : Registers :=
  if left then {r with b := v} else {r with a := v}

private theorem digits_trace (left : Bool) (r : Registers) (xs : List Bool) (k : ℕ)
    (fit : readBits (regDigit left r) xs < 2 ^ k) :
    Trace k r (xs.map (digitOp left)) (putDigit left r (readBits (regDigit left r) xs)) := by
  induction xs generalizing r with
  | nil => cases left <;> exact .nil _
  | cons b xs ih =>
    let v := 2 * regDigit left r + b.toNat
    have hv : v < 2 ^ k := (readBits_mono xs v).trans_lt fit
    have hf : Fits k r (some (digitOp left b)) := by
      cases left <;> constructor <;>
        simp_all [digitOp, regDigit, v, candidateBit, pileBit, finishPile]
    have eq : r.step (some (digitOp left b)) = putDigit left r v := by cases left <;> rfl
    refine .cons hf ?_
    rw [eq]
    have hr : regDigit left (putDigit left r v) = v := by cases left <;> rfl
    have next := ih (putDigit left r v) (by rw [hr]; exact fit)
    rw [hr] at next
    cases left <;> exact next

private def tallyFlags (tick : Bool) (n : ℕ) (s : Tally) : Flags :=
  (tick, ⟨min 2 n, by omega⟩, ⟨min 2 s.zeros, by omega⟩, s.hasException, s.allBelow)

private def tallied (b : ℕ) (l : List ℕ) : Registers :=
  ⟨tallyFlags true l.length (countPiles b l), b, 0, (countPiles b l).spent⟩

private theorem bump_count (n : ℕ) : bump ⟨min 2 n, by omega⟩ = ⟨min 2 (n+1), by omega⟩ := by
  apply Fin.ext
  by_cases h : n = 0 <;> simp [bump, h]; omega

private theorem marker_step (b a : ℕ) (l : List ℕ) :
    ({tallied b l with a := a} : Registers).step (some finishPile) = tallied b (a :: l) := by
  let s := countPiles b l
  have ctrl : control (tallyFlags true l.length s) (some finishPile) (decide (a % 2 = 1))
      (decide (0 < a)) (decide (a < b)) = tallyFlags true (l.length+1) (account b a s) := by
    have ex : (s.hasException || (decide (0 < a) && !decide (a % 2 = 1) && decide (a < b))) =
        (decide (exceptional b a) || s.hasException) := by
      by_cases o : a % 2 = 1
      · simp [exceptional, o]
      · have zero : a % 2 = 0 := by omega
        by_cases pos : 0 < a <;> by_cases lt : a < b <;> simp [exceptional, zero, pos, lt]
    have bel : (s.allBelow && decide (a % 2 = 1) && decide (a < b)) =
        (decide (belowOdd b a) && s.allBelow) := by
      apply Bool.eq_iff_iff.mpr
      simp [belowOdd]; tauto
    simp only [control, finishPile, fuelTick, reduceCtorEq, Option.some.injEq, Sum.inr.injEq,
      ite_false, ite_true, tallyFlags, account, ex, bel, bump_count]
    by_cases h : a = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  exact congrArg (fun f => Registers.mk f b 0 (min (b / 2 + 2) (s.spent + charge b a))) ctrl

private theorem pile_trace (b : ℕ) (l : List ℕ) (k : ℕ) (hb : 2 * (b / 2) + 3 < 2 ^ k)
    (ha : ∀ a ∈ l, a < 2 ^ k) : Trace k (tallied b []) (pileOps l).reverse (tallied b l) := by
  induction l with
  | nil => exact .nil _
  | cons a l ih =>
    have t := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have val : readBits 0 (Computability.encodeNat a).reverse = a := shiftIn_pile a
    have d := digits_trace false (tallied b l) (Computability.encodeNat a).reverse k
      (by change readBits 0 _ < _; rw [val]; exact ha a List.mem_cons_self)
    change Trace k _ _ {tallied b l with a := readBits 0 _} at d
    rw [val] at d
    have hf : Fits k {tallied b l with a := a} (some finishPile) := by
      refine ⟨by simp [candidateBit, finishPile], by simp [pileBit, finishPile], fun _ => ⟨?_, hb⟩⟩
      change (countPiles b l).spent ≤ _; rw [countPiles_spec]; exact min_le_left _ _
    have endOne : Trace k {tallied b l with a := a} [finishPile] (tallied b (a :: l)) :=
      .cons hf (marker_step b a l ▸ Trace.nil _)
    have e : digitOp false = fun b => (Sum.inr (Sum.inl b) : Action) := rfl
    simpa [pileOps, List.reverse_append, List.reverse_cons, List.map_reverse, e,
      List.append_assoc] using (t.append d).append endOne

private theorem tick_trace (n p k : ℕ) (hp : p * 2 ^ n < 2 ^ k) :
    Trace k (tallied p []) (List.replicate n fuelTick) (tallied (p * 2 ^ n) []) := by
  induction n generalizing p with
  | zero => simpa using Trace.nil (k := k) (tallied p [])
  | succ n ih =>
    have eq : p * 2 ^ (n + 1) = (2 * p) * 2 ^ n := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    have hv := (Nat.le_mul_of_pos_right (2 * p) (Nat.two_pow_pos n)).trans_lt hp
    rw [List.replicate_succ]
    apply Trace.cons
    · constructor <;> simp [candidateBit, pileBit, fuelTick, finishPile, tallied, tallyFlags, hv]
    · exact ih _ hp

private theorem state_trace (l : List ℕ) (n p : ℕ) :
    let w := prepared (stateWord (l, n+1, p))
    let b := p * 2 ^ (n+1) + 2 ^ n
    Trace w.length initRegs (pending w) (tallied b l) := by
  let k := (prepared (stateWord (l, n+1, p))).length
  let b := p * 2 ^ (n+1) + 2 ^ n
  have fit : 2 * (b / 2) + 3 < 2 ^ k := threshold_fits l n p
  have eq : b = (2 * p + 1) * 2 ^ n := by dsimp [b]; rw [pow_succ]; ring
  have bound : b < 2 ^ k := by omega
  have hp : 2 * p + 1 < 2 ^ k :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)).trans_lt (eq ▸ bound)
  have val : readBits 0 (Computability.encodeNat p).reverse = p := shiftIn_pile p
  have d := digits_trace true initRegs (Computability.encodeNat p).reverse k
    (by change readBits 0 _ < _; rw [val]; omega)
  change Trace k initRegs (prefixOps p) {initRegs with b := readBits 0 _} at d
  rw [val] at d
  have first : Trace k {initRegs with b := p} [fuelTick] (tallied (2*p+1) []) := by
    apply Trace.cons
    · constructor <;> simp [candidateBit, pileBit, fuelTick, finishPile, initRegs, initialFlags, hp]
    · exact .nil _
  have ha (x) (hx : x ∈ l) : x < 2 ^ k := by
    have hx' : x ≤ l.sum := List.single_le_sum (fun a _ => Nat.zero_le a) x hx
    apply (hx'.trans_lt (sum_lt_pow_wireLength l)).trans_le
    apply Nat.pow_le_pow_right (by decide)
    dsimp [k, prepared]; rw [work_width, state_length]; omega
  have ticks := tick_trace n (2*p+1) k (eq ▸ bound)
  rw [← eq] at ticks
  have h := ((d.append first).append ticks).append (pile_trace b l k fit ha)
  simpa only [prepared_ops, List.replicate_succ, List.append_assoc, List.singleton_append] using h

private def extraLimit (f : Flags) (odd : Bool) :=
  if odd then decide (f.2.2.1 = 0) && f.2.2.2.1 else f.2.2.2.2

private def eligible (f : Flags) (odd : Bool) :=
  decide (f.2.1 = 2) && (!odd || decide (f.2.2.1 ≤ 1))

private theorem verdict_value (w : List Column) (r : Registers) (hr : Represents w r)
    (fit : r.b / 2 + 1 < 2 ^ w.length) :
    let odd := decide (r.b % 2 = 1)
    verdictFlow.run w = List.replicate w.length (eligible r.f odd &&
      decide (r.d ≤ r.b / 2 + (extraLimit r.f odd).toNat)) := by
  let b := point cand
  let d := point spent
  let h := halfWord b
  let odd := decide (r.b % 2 = 1)
  let lim := extraLimit r.f odd
  have hb : bitValue (b.run w) = r.b := by simp only [b, point_run, hr.candidate]
  have hd : bitValue (d.run w) = r.d := by simp only [d, point_run, hr.charged]
  have hh : bitValue (h.run w) = r.b / 2 := by simp only [h, halfWord_value, hb]
  have lo : (lowSignal b).run w = List.replicate w.length odd := by rw [low_value, hb]
  have signal (g : Flags → Bool → Bool) :
      (zipTrack (point flags) (lowSignal b) g).run w = List.replicate w.length (g r.f odd) := by
    rw [zip_const _ _ _ _ _ lo, point_run, List.map_map, uniform_map]
    intro z hz; simp only [Function.comp_apply, hr.uniform z hz]
  let t := chooseTrack (zipTrack (point flags) (lowSignal b) extraLimit)
    (addWord h (zeroWord _) true) h
  have ht : bitValue (t.run w) = r.b / 2 + lim.toNat := by
    have had := addWord_value h (zeroWord _) w true (by simpa only [hh, zeroWord_value,
      Nat.add_zero, Bool.toNat_true] using fit)
    change bitValue ((chooseTrack _ _ _).run w) = _
    rw [chooseTrack_run _ _ _ _ _ (signal extraLimit)]
    change bitValue (if lim then _ else _) = _
    cases lim <;> simp [hh, zeroWord_value, had]
  have high := lessSignal_run t d w
  rw [ht, hd] at high
  have out := flagOp_run (fun ok high => ok && !high) _ _ w _ _ (signal eligible) high
  have cmp : (!decide (r.b / 2 + lim.toNat < r.d)) = decide (r.d ≤ r.b / 2 + lim.toNat) := by
    by_cases e : r.d ≤ r.b / 2 + lim.toNat <;> simp_all
  rw [cmp] at out; exact out

private theorem verdict_oracle (w : List Column) (l : List ℕ) (b : ℕ)
    (hr : Represents w (tallied b l)) (hb : 0 < b) (fit : b / 2 + 1 < 2 ^ w.length) :
    verdictFlow.run w = List.replicate w.length (oracle l b) := by
  rw [verdict_value _ _ hr fit]
  congr 1
  let s := countPiles b l
  have hz : s.zeros ≤ 2 := by dsimp [s]; rw [countPiles_spec]; exact min_le_left _ _
  have n (j : ℕ) : (⟨min 2 j, by omega⟩ : Fin 3) = 2 ↔ 2 ≤ j := by
    rw [Fin.ext_iff]; change min 2 j = 2 ↔ _; omega
  have z : (⟨min 2 s.zeros, by omega⟩ : Fin 3) = 0 ↔ s.zeros = 0 := by
    rw [Fin.ext_iff]; change min 2 s.zeros = 0 ↔ _; omega
  have one : (⟨min 2 s.zeros, by omega⟩ : Fin 3) ≤ 1 ↔ s.zeros ≤ 1 := by
    change min 2 s.zeros ≤ 1 ↔ _; omega
  change (eligible (tallyFlags true l.length s) (decide (b % 2 = 1)) && decide (s.spent ≤ b / 2 +
    (extraLimit (tallyFlags true l.length s) (decide (b % 2 = 1))).toNat)) = oracle l b
  simp only [eligible, extraLimit, tallyFlags, n, z, one]
  have many : oracle l b = (decide (2 ≤ l.length) && passes b s) := by
    rcases l with _ | ⟨a, _ | ⟨c, xs⟩⟩ <;> simp [oracle, hb.ne', s]
  rw [many]
  by_cases e : Even b
  · have par := Nat.even_iff.mp e
    simp [par, passes, e]
  · have par := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp e)
    simp [par, passes, e, Bool.and_assoc]

private def cells (w : List Column) := (both (point (id : Column → Column)) verdictFlow).run w

private theorem cells_orig (w : List Column) : (cells w).map (fun z => z.1.1) = w.map Prod.fst := by
  have h := congrArg (List.map Prod.fst) (both_run (point (id : Column → Column)) verdictFlow w).1
  simpa only [cells, point_run, List.map_id, List.map_map, Function.comp_def] using h

private theorem finish_eq (w : List Column) : restoreOutput (finishFlow.run w) =
    ((forward restoreStep (false, false) (cells w)).2.filterMap id).reverse := by
  simp only [restoreOutput, finishFlow, Flow.run, swept, List.map_id, cells]

private theorem restore_without_tick (x : List (Column × Bool)) (q : Bool × Bool)
    (h : ∀ z ∈ x, z.1.1 ≠ some none) :
    (forward restoreStep q x).2.filterMap id = x.filterMap (fun z => z.1.1) := by
  induction x generalizing q with
  | nil => rfl
  | cons z x ih =>
    have hz := h z List.mem_cons_self
    have hx := ih (restoreStep q z).1 (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have out : (restoreStep q z).2 = z.1.1 := by
      rcases e : z.1.1 with _ | (_ | (b | b)) <;> simp_all [restoreStep, restoreLetter, incoming,
        outgoing]
    simp only [forward, List.filterMap_cons, id_eq, out]
    cases z.1.1 with
    | none => exact hx
    | some a => exact congrArg (a :: ·) hx

private theorem layout_end (w : List Letter) :
    (sweepActions (prepared w)).map Prod.fst = List.replicate w.length none ++ w.reverse.map some :=
  (sweep_original _).trans (prepared_init w).2

private theorem raw_pipeline (w : List Letter) : rawAdvance w =
    restoreOutput (finishFlow.run (sweepActions (prepared w))) := by
  simp only [rawAdvance, Function.comp_apply, prepared]

private theorem finish_zero (l : List ℕ) (p : ℕ) :
    rawAdvance (stateWord (l, 0, p)) = stateWord (l, 0, p) := by
  let w := stateWord (l, 0, p)
  let u := sweepActions (prepared w)
  have orig := (cells_orig u).trans (layout_end w)
  have hn : (none : Letter) ∉ w := by simp [w, stateWord, incoming, outgoing]
  have noTick (z) (hz : z ∈ cells u) : z.1.1 ≠ some none := by
    intro e
    have hm : some (none : Letter) ∈ (cells u).map (fun x => x.1.1) := List.mem_map.mpr ⟨z, hz, e⟩
    rw [orig] at hm; simp [hn] at hm
  change rawAdvance w = w
  rw [raw_pipeline, finish_eq, restore_without_tick _ _ noTick]
  have h := congrArg (List.filterMap id) orig
  simp only [List.filterMap_map, Function.comp_def, id_eq, List.filterMap_append] at h
  rw [h]; simp

-- With a broadcast verdict, the restoring pass depends only on the original-letter track.
private def render (bit : Bool) (q : Bool × Bool) (w : List (Option Letter)) :=
  let r := forward (fun v l => restoreLetter v l bit) q w
  (r.1, r.2.filterMap id)

private theorem render_cons (bit : Bool) (q : Bool × Bool) (a : Option Letter)
    (w : List (Option Letter)) :
    render bit q (a :: w) = (let h := restoreLetter q a bit
      let r := render bit h.1 w; (r.1, h.2.toList ++ r.2)) := by
  simp only [render, forward, List.filterMap_cons, id_eq]
  cases (restoreLetter q a bit).2 <;> rfl

private theorem render_append (bit : Bool) (q : Bool × Bool) (x y : List (Option Letter)) :
    render bit q (x ++ y) = (let r := render bit q x; let s := render bit r.1 y
      (s.1, r.2 ++ s.2)) := by simp [render, forward_append]

private theorem finish_uniform (w : List Column) (bit : Bool)
    (v : verdictFlow.run w = List.replicate w.length bit) :
    restoreOutput (finishFlow.run w) = (render bit (false, false) (w.map Prod.fst)).2.reverse := by
  have hv := (both_run (point (id : Column → Column)) verdictFlow w).2.trans v
  have len : (cells w).length = w.length := (both _ _).len w
  have he : ∀ z ∈ cells w, z.2 = bit := (uniform_map _ _ _).1 (by rw [len]; exact hv)
  have aux (x : List (Column × Bool)) (q : Bool × Bool) (hx : ∀ z ∈ x, z.2 = bit) :
      forward restoreStep q x = forward (fun v l => restoreLetter v l bit) q
        (x.map fun z => z.1.1) := by
    induction x generalizing q with
    | nil => rfl
    | cons z x ih =>
      have e : restoreStep q z = restoreLetter q z.1.1 bit := by
        rw [restoreStep, hx z List.mem_cons_self]
      simp only [forward, List.map_cons, e, ih _ (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
  rw [finish_eq, aux _ _ he, cells_orig]; rfl

private theorem restore_encoded (l : List ℕ) (n p : ℕ) (bit : Bool) :
    let w := stateWord (l, n+1, p)
    (render bit (false,false) (List.replicate w.length none ++ w.reverse.map some)).2.reverse =
      stateWord (l, n, if bit then 2*p+1 else 2*p) := by
  let old := Computability.encodeNat p
  have pad (j : ℕ) (q : Bool × Bool) : render bit q (List.replicate j none) = (q, []) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, render_cons]; exact ih
  have outs (xs : List Bool) (f : Bool) :
      render bit (f,false) (xs.map (some ∘ outgoing)) =
        ((f || !xs.isEmpty, false), xs.map outgoing) := by
    induction xs generalizing f with
    | nil => cases f <;> rfl
    | cons a xs ih =>
      rw [List.map_cons, render_cons]
      change ((render bit (true,false) (xs.map (some ∘ outgoing))).1, outgoing a ::
        (render bit (true,false) (xs.map (some ∘ outgoing))).2) = _
      rw [ih]; simp
  have ticks (j : ℕ) (f : Bool) : render bit (f,true) (List.replicate j (some none)) =
      ((f,true), List.replicate j none) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, render_cons]
      simp [restoreLetter, ih, List.replicate_succ]
  have ins (xs : List Bool) (q : Bool × Bool) : render bit q (xs.map (some ∘ incoming)) =
      (q, xs.map incoming) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons, render_cons]; simp [restoreLetter, incoming, ih]
  have enc : Computability.encodeNat (if bit then 2*p+1 else 2*p) =
      (if !old.isEmpty || bit then [bit] else []) ++ old := by
    by_cases z : p = 0
    · subst p; cases bit <;> rfl
    · have ne : old ≠ [] := by
        intro h; have := bitValue_encodeNat p; change bitValue old = p at this; rw [h] at this
        exact z this.symm
      cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.or_false,
        Bool.or_true, List.isEmpty_eq_false_iff.mpr ne, Bool.not_false, List.singleton_append]
      · rw [TM2Recursive.encodeNat_eq_cons (by omega : 2*p ≠ 0)]; simp [old]
      · rw [TM2Recursive.encodeNat_eq_cons (by omega : 2*p+1 ≠ 0)]
        simp [old, show (2*p+1)/2 = p by omega]
  let w := stateWord (l, n+1, p)
  have layout : w.reverse.map some = old.reverse.map (some ∘ outgoing) ++
      (List.replicate (n+1) (some (none : Letter)) ++
        (wireBits l).reverse.map (some ∘ incoming)) := by
    simp only [w, stateWord, old, List.reverse_append, List.map_append, List.reverse_replicate,
      List.map_replicate, ← List.map_reverse, List.map_map]
  have fuel (f : Bool) : render bit (f,false) (List.replicate (n+1) (some none)) =
      ((f,true), (if f || bit then [outgoing bit] else []) ++ List.replicate n none) := by
    rw [List.replicate_succ, render_cons]
    change ((render bit (f,true) _).1, (if f || bit then some (outgoing bit) else none).toList ++
      (render bit (f,true) _).2) = _
    rw [ticks]; cases f <;> cases bit <;> rfl
  change (render bit _ (List.replicate w.length none ++ w.reverse.map some)).2.reverse = _
  simp only [layout, render_append, pad, outs, fuel, ins]
  simp only [List.nil_append, Bool.false_or, List.isEmpty_reverse, List.reverse_append,
    List.reverse_replicate, List.map_reverse, List.reverse_reverse, stateWord, enc, List.map_append]
  split <;> simp [List.append_assoc]

private theorem rawAdvance_stateWord (s : SearchState) :
    rawAdvance (stateWord s) = stateWord (advance s) := by
  rcases s with ⟨l, n, p⟩
  cases n with
  | zero => exact finish_zero l p
  | succ n =>
    let w := stateWord (l, n+1, p)
    let x := prepared w
    let u := sweepActions x
    let b := p * 2 ^ (n+1) + 2 ^ n
    have rep : Represents u (tallied b l) := trace_run (state_trace l n p) x (prepared_init w).1
      rfl rfl (x.length+1) ((List.length_filterMap_le _ _).trans (Nat.le_succ _))
    have len : u.length = x.length := by
      have eq := congrArg List.length (sweep_original x); simpa [u] using eq
    have fits := threshold_fits l n p
    change 2 * (b/2) + 3 < 2 ^ x.length at fits
    have hb : 0 < b := by dsimp [b]; positivity
    have verdict := verdict_oracle u l b rep hb (by rw [len]; omega)
    change rawAdvance w = _
    rw [raw_pipeline, finish_uniform u _ verdict, show u.map Prod.fst = _ from layout_end w]
    exact restore_encoded l n p (oracle l b)

/-- **Theorem 3 (Smith's remoteness of exact slow k-NIM is polynomial-time computable).** The map
sending a list $(x_0, \dots, x_{n-1})$ of natural numbers of length $n$ to Smith's remoteness of
the position $(x_0, \dots, x_{n-1})$ of Slow$A$-Nim on $n$ stacks with $A = \{n - 1\}$ (where
$0 - 1 = 0$) is polynomial-time computable. Here natural numbers, in the input and the output,
are encoded in binary, and a list is encoded as the concatenation of the self-delimiting forms
of the encodings of its entries. For $n = k + 1$ this is the game $\mathrm{NIM}(k + 1, k)$, so $k$
is part of the input.

Source: Vladimir Gurvich, Denis Martynov, Vladislav Maximchuk, and Michael Vyalyi, *On
Remoteness Functions of Exact Slow k-NIM with k+1 Piles*, INTEGERS 24 (2024), Article G1,
Theorem 3. -/
public theorem exactSlowNimRemoteness_isPolyTime :
    letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
    ComplexityTheory.IsPolyTime exactSlowNimRemotenessOfList :=
  remoteness_of_rawAdvance rawAdvance_stateWord

end MetaMathlibExt
