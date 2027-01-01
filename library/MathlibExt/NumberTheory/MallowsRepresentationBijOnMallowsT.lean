/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.MallowsRepresentationDefs
public import MathlibExt.NumberTheory.MallowsRepresentationMallowsTMallowsQSternBrocotRep
import all MathlibExt.NumberTheory.MallowsRepresentation
import all MathlibExt.NumberTheory.MallowsRepresentationParityEventuallyAlternatingIff

/-!
# Hida's map onto the Mallows representations

This module proves `MetaMathlibExt.bijOn_mallowsT`: Hida's map $T$ is a bijection from the
admissible parity sequences $I$ onto the Mallows representations of the irrational numbers
of $(0, 1)$ (Takanori Hida, *The Mallows Representation of the Irrational Numbers*,
INTEGERS 25 (2025), Article A78, Proposition 8).

Both images are identified with the words over $\{L, M, R\}$ that are neither eventually
$L$ nor eventually $R$. Injectivity of $T$ on $I$ comes from reconstructing a sequence from its
image letter by letter. For the converse, take the supremum of the left endpoints of the nested
gaps. Nonconstant tails put it strictly inside every gap. A rational there would need a
denominator at least as large as every sum of endpoint denominators.
-/

namespace MetaMathlibExt

/-! ### Gaps along an arbitrary Mallows word -/

private def NotEventuallyLR (m : ℕ → MallowsLetter) : Prop :=
  (¬ ∃ j₀, ∀ j, j₀ ≤ j → m j = .L) ∧ (¬ ∃ j₀, ∀ j, j₀ ≤ j → m j = .R)

private def gapSeq (m : ℕ → MallowsLetter) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (1, 1))
  | i + 1 => mallowsChild (gapSeq m i) (m i)

private lemma gapSeq_valid (m : ℕ → MallowsLetter) : ∀ i, MallowsGap.Valid (gapSeq m i)
  | 0 => ⟨Nat.one_pos, Nat.one_pos, rfl⟩
  | i + 1 => (gapSeq_valid m i).child (m i)

private lemma gapSeq_height (m : ℕ → MallowsLetter) (i : ℕ) :
    i ≤ MallowsGap.height (gapSeq m i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact ih.trans_lt ((gapSeq_valid m i).height_child (m i)).1

private lemma insert_order {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) :
    natPairToReal I.1 < natPairToReal (mallowsInsert I.1 I.2).1 ∧
      natPairToReal (mallowsInsert I.1 I.2).1 < natPairToReal (mallowsInsert I.1 I.2).2 ∧
      natPairToReal (mallowsInsert I.1 I.2).2 < natPairToReal I.2 :=
  ⟨(hI.child .L).lt, (hI.child .M).lt,
    (hI.child .R).lt⟩

private lemma child_left_le {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) (l : MallowsLetter) :
    natPairToReal I.1 ≤ natPairToReal (mallowsChild I l).1 := by
  have h := insert_order hI
  cases l
  · exact le_rfl
  · exact h.1.le
  · exact (h.1.trans h.2.1).le

private lemma child_left_lt {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) {l : MallowsLetter}
    (hl : l ≠ .L) : natPairToReal I.1 < natPairToReal (mallowsChild I l).1 := by
  have h := insert_order hI
  cases l
  · exact (hl rfl).elim
  · exact h.1
  · exact h.1.trans h.2.1

private lemma child_right_le {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) (l : MallowsLetter) :
    natPairToReal (mallowsChild I l).2 ≤ natPairToReal I.2 := by
  have h := insert_order hI
  cases l
  · exact (h.2.1.trans h.2.2).le
  · exact h.2.2.le
  · exact le_rfl

private lemma child_right_lt {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) {l : MallowsLetter}
    (hl : l ≠ .R) : natPairToReal (mallowsChild I l).2 < natPairToReal I.2 := by
  have h := insert_order hI
  cases l
  · exact h.2.1.trans h.2.2
  · exact h.2.2
  · exact (hl rfl).elim

private lemma den_ge_of_between {I : (ℕ × ℕ) × (ℕ × ℕ)} (hI : MallowsGap.Valid I) {u : ℤ} {v : ℕ}
    (hv : 0 < v) (hl : natPairToReal I.1 < (u : ℝ) / v) (hr : (u : ℝ) / v < natPairToReal I.2) :
    I.1.2 + I.2.2 ≤ v := by
  obtain ⟨h₁, h₂, hd⟩ := hI
  unfold natPairToReal at hl hr
  rw [div_lt_div_iff₀ (by exact_mod_cast h₁) (by exact_mod_cast hv)] at hl
  rw [div_lt_div_iff₀ (by exact_mod_cast hv) (by exact_mod_cast h₂)] at hr
  have hl' : (I.1.1 : ℤ) * v < u * I.1.2 := by exact_mod_cast hl
  have hr' : u * I.2.2 < (I.2.1 : ℤ) * v := by exact_mod_cast hr
  have hd' : (I.2.1 : ℤ) * I.1.2 = I.1.1 * I.2.2 + 1 := by exact_mod_cast hd
  have e₁ : (I.2.2 : ℤ) * (I.1.1 * v + 1) ≤ I.2.2 * (u * I.1.2) :=
    mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hl') (by positivity)
  have e₂ : (I.1.2 : ℤ) * (u * I.2.2 + 1) ≤ I.1.2 * (I.2.1 * v) :=
    mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hr') (by positivity)
  have e₃ : (v : ℤ) * (I.2.1 * I.1.2) = v * (I.1.1 * I.2.2 + 1) := by rw [hd']
  have hden : (I.1.2 : ℤ) + I.2.2 ≤ v := by linarith
  exact_mod_cast hden

private noncomputable def leftVal (m : ℕ → MallowsLetter) (i : ℕ) : ℝ :=
  natPairToReal (gapSeq m i).1

private noncomputable def rightVal (m : ℕ → MallowsLetter) (i : ℕ) : ℝ :=
  natPairToReal (gapSeq m i).2

private lemma exists_of_notEventually {m : ℕ → MallowsLetter} (hm : NotEventuallyLR m) :
    ∃ α, (α ∈ Set.Ioo 0 1 ∧ Irrational α) ∧ mallowsRep α = m := by
  have hamono : Monotone (leftVal m) :=
    monotone_nat_of_le_succ fun i => child_left_le (gapSeq_valid m i) (m i)
  have hbanti : Antitone (rightVal m) :=
    antitone_nat_of_succ_le fun i => child_right_le (gapSeq_valid m i) (m i)
  have hab : ∀ i j, leftVal m i < rightVal m j := fun i j =>
    (hamono (le_max_left i j)).trans_lt
      (((gapSeq_valid m (max i j)).lt).trans_le (hbanti (le_max_right i j)))
  let α := ⨆ i, leftVal m i
  have hbdd : BddAbove (Set.range (leftVal m)) :=
    ⟨rightVal m 0, by rintro _ ⟨i, rfl⟩; exact (hab i 0).le⟩
  have haα : ∀ i, leftVal m i ≤ α := fun i => le_ciSup hbdd i
  have hαb : ∀ j, α ≤ rightVal m j := fun j => ciSup_le fun i => (hab i j).le
  have hlt : ∀ i, leftVal m i < α := by
    intro i
    refine lt_of_le_of_ne (haα i) fun he => hm.1 ⟨i, fun k hk => ?_⟩
    by_contra hne
    have h₁ : leftVal m k < leftVal m (k + 1) := child_left_lt (gapSeq_valid m k) hne
    have h₂ := hamono hk
    have h₃ := haα (k + 1)
    linarith
  have hgt : ∀ j, α < rightVal m j := by
    intro j
    refine lt_of_le_of_ne (hαb j) fun he => hm.2 ⟨j, fun k hk => ?_⟩
    by_contra hne
    have h₁ : rightVal m (k + 1) < rightVal m k := child_right_lt (gapSeq_valid m k) hne
    have h₂ := hbanti hk
    have h₃ := hαb (k + 1)
    linarith
  have hstep : ∀ i, mallowsChoose α (gapSeq m i) = m i := by
    intro i
    exact ((gapSeq_valid m i).child_mem (m i) ⟨hlt (i + 1), hgt (i + 1)⟩).2
  have hint : ∀ i, mallowsInterval α i = gapSeq m i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change mallowsChild (mallowsInterval α i) (mallowsChoose α (mallowsInterval α i)) =
        mallowsChild (gapSeq m i) (m i)
      rw [ih, hstep]
  have hrep : mallowsRep α = m := funext fun i => by
    change mallowsChoose α (mallowsInterval α i) = m i
    rw [hint, hstep]
  have hirr : Irrational α := by
    rintro ⟨q, hq⟩
    have key : ∀ j, (gapSeq m j).1.2 + (gapSeq m j).2.2 ≤ q.den := by
      intro j
      have hl : leftVal m j < α := hlt j
      have hr : α < rightVal m j := hgt j
      rw [← hq, Rat.cast_def] at hl hr
      exact den_ge_of_between (gapSeq_valid m j) q.den_pos hl hr
    exact (Nat.not_succ_le_self q.den) ((gapSeq_height m (q.den + 1)).trans (key _))
  have h0 : leftVal m 0 < α := hlt 0
  have h1 : α < rightVal m 0 := hgt 0
  simp only [leftVal, rightVal, gapSeq, natPairToReal] at h0 h1
  exact ⟨α, ⟨⟨by simpa using h0, by simpa using h1⟩, hirr⟩, hrep⟩

private lemma range_eq_nonconstant_tails :
    (fun α => mallowsRep α) '' {α : ℝ | α ∈ Set.Ioo 0 1 ∧ Irrational α} =
      {m | NotEventuallyLR m} := by
  ext m
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨fun ⟨n, hn⟩ => no_outer_tail hα.1 hα.2 n .L (by decide) hn,
      fun ⟨n, hn⟩ => no_outer_tail hα.1 hα.2 n .R (by decide) hn⟩
  · intro hm
    obtain ⟨α, hα, h⟩ := exists_of_notEventually hm
    exact ⟨α, hα, h⟩

/-! ### Decoding the odd-letter transitions -/

private def oddLetter (a : MallowsParityLetter) : Prop :=
  a = .OL ∨ a = .OR

private def allowedPair (a b : MallowsParityLetter) : Prop :=
  (a, b) ∉ [(.OL, .OR), (.OL, .EL), (.ER, .EL), (.ER, .ER), (.OR, .OL),
    (.OR, .ER), (.EL, .EL), (.EL, .ER)]

private lemma admissible_pair {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (j : ℕ) : allowedPair (x j) (x (j + 1)) :=
  hx.2.1 j

private lemma even_next_odd {a b : MallowsParityLetter}
    (h : allowedPair a b) (ha : ¬ oddLetter a) : oddLetter b := by
  cases a <;> cases b <;> simp_all [allowedPair, oddLetter]

private lemma odd_positions_infinite {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) : {j | oddLetter (x j)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  by_cases h : oddLetter (x (n + 1))
  · exact ⟨n + 1, h, by omega⟩
  · exact ⟨n + 2, even_next_odd (admissible_pair hx (n + 1)) h, by omega⟩

private lemma odd_index_letter {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (i : ℕ) : oddLetter (x (mallowsOddIndex x i)) :=
  Nat.nth_mem_of_infinite (odd_positions_infinite hx) i

private lemma odd_index_zero {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) : mallowsOddIndex x 0 = 0 :=
  Nat.nth_zero_of_zero (Or.inl hx.1)

private lemma odd_index_lt {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (i : ℕ) :
    mallowsOddIndex x i < mallowsOddIndex x (i + 1) :=
  Nat.nth_strictMono (odd_positions_infinite hx) (by omega)

private lemma odd_index_gap {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (i : ℕ) :
    mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 1 ∨
      mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 2 := by
  have hlt := odd_index_lt hx i
  have hbound : mallowsOddIndex x (i + 1) ≤ mallowsOddIndex x i + 2 := by
    by_cases h : oddLetter (x (mallowsOddIndex x i + 1))
    · have hle := (Nat.nth_add_one_le_iff (odd_positions_infinite hx) h).2
        (show mallowsOddIndex x i < mallowsOddIndex x i + 1 by omega)
      change mallowsOddIndex x (i + 1) ≤ mallowsOddIndex x i + 1 at hle
      omega
    · exact (Nat.nth_add_one_le_iff (odd_positions_infinite hx)
        (even_next_odd (admissible_pair hx (mallowsOddIndex x i + 1)) h)).2
        (by change mallowsOddIndex x i < mallowsOddIndex x i + 1 + 1; omega)
  omega

private lemma gap_two_middle_even {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (i : ℕ)
    (hgap : mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 2) :
    ¬ oddLetter (x (mallowsOddIndex x i + 1)) := by
  intro h
  have hle := (Nat.nth_add_one_le_iff (odd_positions_infinite hx) h).2
    (show mallowsOddIndex x i < mallowsOddIndex x i + 1 by omega)
  change mallowsOddIndex x (i + 1) ≤ mallowsOddIndex x i + 1 at hle
  omega

private def decodeStep (a : MallowsParityLetter) : MallowsLetter → ℕ × MallowsParityLetter
  | .L => if a = .OL then (1, .OL) else (2, .OR)
  | .M => if a = .OL then (2, .OR) else (2, .OL)
  | .R => if a = .OL then (2, .OL) else (1, .OR)

private lemma decode_letter {a b c : MallowsParityLetter} {adj : Bool}
    (ha : oddLetter a) (hb : oddLetter b)
    (h₁ : adj = true → allowedPair a b)
    (h₂ : adj = false → allowedPair a c ∧ allowedPair c b ∧ ¬ oddLetter c) :
    decodeStep a (mallowsTLetter adj a b) = (if adj then 1 else 2, b) := by
  revert ha hb h₁ h₂
  unfold oddLetter allowedPair
  cases adj <;> cases a <;> cases b <;> cases c <;> decide

private lemma reconstruct_step {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (i : ℕ) :
    mallowsOddIndex x (i + 1) = mallowsOddIndex x i +
        (decodeStep (x (mallowsOddIndex x i)) (mallowsT x i)).1 ∧
      x (mallowsOddIndex x (i + 1)) =
        (decodeStep (x (mallowsOddIndex x i)) (mallowsT x i)).2 := by
  have h := decode_letter (c := x (mallowsOddIndex x i + 1))
    (adj := decide (mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 1))
    (odd_index_letter hx i) (odd_index_letter hx (i + 1))
    (fun h => by
      have he : mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 1 := by
        simpa using h
      simpa [he] using admissible_pair hx (mallowsOddIndex x i))
    (fun h => by
      have hn : mallowsOddIndex x (i + 1) ≠ mallowsOddIndex x i + 1 := by
        simpa using h
      have he := (odd_index_gap hx i).resolve_left hn
      refine ⟨admissible_pair hx _, ?_, gap_two_middle_even hx i he⟩
      simpa [he, Nat.add_assoc] using admissible_pair hx (mallowsOddIndex x i + 1))
  change decodeStep (x (mallowsOddIndex x i)) (mallowsT x i) = _ at h
  rw [h]
  rcases odd_index_gap hx i with he | he <;> simp [he]

private lemma reconstruct_odd_positions {x y : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) (hy : y ∈ mallowsAdmissible) (h : mallowsT x = mallowsT y)
    (i : ℕ) : mallowsOddIndex x i = mallowsOddIndex y i ∧
      x (mallowsOddIndex x i) = y (mallowsOddIndex y i) := by
  induction i with
  | zero => simp [odd_index_zero hx, odd_index_zero hy, hx.1, hy.1]
  | succ i ih =>
    have hsx := reconstruct_step hx i
    have hsy := reconstruct_step hy i
    have hd : decodeStep (x (mallowsOddIndex x i)) (mallowsT x i) =
        decodeStep (y (mallowsOddIndex y i)) (mallowsT y i) := by rw [ih.2, h]
    exact ⟨by rw [hsx.1, hsy.1, hd, ih.1], by rw [hsx.2, hsy.2, hd]⟩

private lemma even_middle_unique {a b c : MallowsParityLetter}
    (ha : oddLetter a) (hb : ¬ oddLetter b) (hc : ¬ oddLetter c)
    (hab : allowedPair a b) (hac : allowedPair a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [oddLetter, allowedPair]

private lemma mallowsT_injOn : Set.InjOn mallowsT mallowsAdmissible := by
  intro x hx y hy h
  funext j
  by_cases hj : oddLetter (x j)
  · obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := fun n => oddLetter (x n)) hj
    have hs := reconstruct_odd_positions hx hy h i
    change mallowsOddIndex x i = j at hi
    rw [← hi, hs.2, hs.1]
  · have hnext := even_next_odd (admissible_pair hx j) hj
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := fun n => oddLetter (x n)) hnext
    change mallowsOddIndex x k = j + 1 at hk
    have hkpos : k ≠ 0 := by
      intro he
      rw [he, odd_index_zero hx] at hk
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
    change mallowsOddIndex x (i + 1) = j + 1 at hk
    have hgap := odd_index_gap hx i
    have he : mallowsOddIndex x i + 1 = j := by
      rcases hgap with hgap | hgap
      · have he : mallowsOddIndex x i = j := by omega
        exact (hj (he ▸ odd_index_letter hx i)).elim
      · omega
    have hs := reconstruct_odd_positions hx hy h i
    have hn := reconstruct_odd_positions hx hy h (i + 1)
    have hgy : mallowsOddIndex y (i + 1) = mallowsOddIndex y i + 2 := by
      rw [← hn.1, ← hs.1, hk]
      omega
    have hye : ¬ oddLetter (y j) := by
      have hmid := gap_two_middle_even hy i hgy
      rwa [← hs.1, he] at hmid
    apply even_middle_unique (a := x (mallowsOddIndex x i))
      (odd_index_letter hx i) hj hye
    · simpa [he] using admissible_pair hx (mallowsOddIndex x i)
    · have hp := admissible_pair hy (mallowsOddIndex y i)
      rwa [← hs.2, ← hs.1, he] at hp

private lemma repeated_step {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) {j₀ d : ℕ} {a : MallowsParityLetter} {l : MallowsLetter}
    (ha : x (mallowsOddIndex x j₀) = a)
    (hl : ∀ i, j₀ ≤ i → mallowsT x i = l) (hd : decodeStep a l = (d, a)) (t : ℕ) :
    mallowsOddIndex x (j₀ + t) = mallowsOddIndex x j₀ + d * t ∧
      x (mallowsOddIndex x (j₀ + t)) = a := by
  induction t with
  | zero => simpa using ha
  | succ t ih =>
    have hs := reconstruct_step hx (j₀ + t)
    have hl' := hl (j₀ + t) (by omega)
    have he : j₀ + (t + 1) = j₀ + t + 1 := by omega
    constructor
    · rw [he, hs.1, ih.2, hl', hd, ih.1]
      simp [Nat.mul_succ, Nat.add_assoc]
    · rw [he, hs.2, ih.2, hl', hd]

private lemma repeated_step_one {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) {j₀ : ℕ} {a : MallowsParityLetter} {l : MallowsLetter}
    (ha : x (mallowsOddIndex x j₀) = a)
    (hl : ∀ i, j₀ ≤ i → mallowsT x i = l) (hd : decodeStep a l = (1, a)) :
    ∃ n₀, ∀ j, n₀ ≤ j → x j = a := by
  refine ⟨mallowsOddIndex x j₀, fun j hj => ?_⟩
  have ht := repeated_step hx ha hl hd (j - mallowsOddIndex x j₀)
  have he : mallowsOddIndex x (j₀ + (j - mallowsOddIndex x j₀)) = j := by
    simpa [Nat.add_sub_cancel' hj] using ht.1
  exact he ▸ ht.2

private lemma even_middle_value {a b : MallowsParityLetter}
    (ha : oddLetter a) (hb : ¬ oddLetter b) (hab : allowedPair a b) :
    b = if a = .OL then .ER else .EL := by
  cases a <;> cases b <;> simp_all [oddLetter, allowedPair]

private lemma repeated_step_two {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) {j₀ : ℕ} {a : MallowsParityLetter} {l : MallowsLetter}
    (ha : x (mallowsOddIndex x j₀) = a)
    (hl : ∀ i, j₀ ≤ i → mallowsT x i = l) (hd : decodeStep a l = (2, a)) :
    ∃ n₀, ∀ t, x (n₀ + 2 * t) = a ∧
      x (n₀ + 2 * t + 1) = if a = .OL then .ER else .EL := by
  refine ⟨mallowsOddIndex x j₀, fun t => ?_⟩
  have ht := repeated_step hx ha hl hd t
  have hs := repeated_step hx ha hl hd (t + 1)
  have hgap : mallowsOddIndex x (j₀ + t + 1) = mallowsOddIndex x (j₀ + t) + 2 := by
    rw [Nat.add_assoc j₀ t 1, hs.1, ht.1, Nat.mul_succ]
    omega
  have hm := even_middle_value (odd_index_letter hx (j₀ + t))
    (gap_two_middle_even hx (j₀ + t) hgap) (admissible_pair hx (mallowsOddIndex x (j₀ + t)))
  rw [ht.2, ht.1] at hm
  exact ⟨ht.1 ▸ ht.2, hm⟩

private lemma mallowsT_not_eventually_L {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) : ¬ ∃ j₀, ∀ j, j₀ ≤ j → mallowsT x j = .L := by
  rintro ⟨j₀, hl⟩
  rcases odd_index_letter hx j₀ with ha | ha
  · exact hx.2.2.1 (repeated_step_one hx ha hl (by simp [decodeStep]))
  · apply hx.2.2.2.2.2
    simpa using repeated_step_two hx ha hl (by simp [decodeStep])

private lemma mallowsT_not_eventually_R {x : ℕ → MallowsParityLetter}
    (hx : x ∈ mallowsAdmissible) : ¬ ∃ j₀, ∀ j, j₀ ≤ j → mallowsT x j = .R := by
  rintro ⟨j₀, hl⟩
  rcases odd_index_letter hx j₀ with ha | ha
  · apply hx.2.2.2.2.1
    simpa using repeated_step_two hx ha hl (by simp [decodeStep])
  · exact hx.2.2.2.1 (repeated_step_one hx ha hl (by simp [decodeStep]))

/-! ### A parity walk realizing a prescribed Mallows word -/

private def nextState : MallowsParityLetter → MallowsLetter → MallowsParityLetter × ℕ
  | .OL, .L => (.OL, 1)
  | .OL, .M => (.ER, 0)
  | .OL, .R => (.ER, 0)
  | .OR, .L => (.EL, 0)
  | .OR, .M => (.EL, 0)
  | .OR, .R => (.OR, 1)
  | .ER, .L => (.OL, 1)
  | .ER, .M => (.OR, 1)
  | .ER, .R => (.OL, 1)
  | .EL, .L => (.OR, 1)
  | .EL, .M => (.OL, 1)
  | .EL, .R => (.OR, 1)

private def parityWalk (m : ℕ → MallowsLetter) : ℕ → MallowsParityLetter × ℕ
  | 0 => (.OL, 0)
  | j + 1 => ((nextState (parityWalk m j).1 (m (parityWalk m j).2)).1,
      (parityWalk m j).2 + (nextState (parityWalk m j).1 (m (parityWalk m j).2)).2)

private def walkSeq (m : ℕ → MallowsLetter) (j : ℕ) : MallowsParityLetter :=
  (parityWalk m j).1

private lemma walkSeq_succ (m : ℕ → MallowsLetter) (j : ℕ) :
    walkSeq m (j + 1) = (nextState (walkSeq m j) (m (parityWalk m j).2)).1 := rfl

private lemma walk_succ_snd (m : ℕ → MallowsLetter) (j : ℕ) :
    (parityWalk m (j + 1)).2 =
      (parityWalk m j).2 + (nextState (walkSeq m j) (m (parityWalk m j).2)).2 := rfl

private lemma nextState_allowed (a : MallowsParityLetter) (l : MallowsLetter) :
    allowedPair a (nextState a l).1 := by
  cases a <;> cases l <;> unfold allowedPair <;> decide

private lemma walk_eventually_one {m : ℕ → MallowsLetter} {j₀ : ℕ} {a : MallowsParityLetter}
    {l : MallowsLetter} (h : ∀ j, j₀ ≤ j → walkSeq m j = a)
    (hstep : ∀ l', (nextState a l').1 = a → l' = l ∧ (nextState a l').2 = 1) :
    ∃ i₀, ∀ i, i₀ ≤ i → m i = l := by
  have pt : ∀ j, j₀ ≤ j → m (parityWalk m j).2 = l ∧
      (parityWalk m (j + 1)).2 = (parityWalk m j).2 + 1 := by
    intro j hj
    have h₀ := h j hj
    have h₁ := h (j + 1) (by omega)
    rw [walkSeq_succ, h₀] at h₁
    obtain ⟨hl, hs⟩ := hstep _ h₁
    refine ⟨hl, ?_⟩
    rw [walk_succ_snd, h₀, hs]
  have idx : ∀ k, (parityWalk m (j₀ + k)).2 = (parityWalk m j₀).2 + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, (pt (j₀ + k) (by omega)).2, ih, Nat.add_assoc]
  refine ⟨(parityWalk m j₀).2, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [← idx k]
  exact (pt (j₀ + k) (by omega)).1

private lemma walk_eventually_two {m : ℕ → MallowsLetter} {j₀ : ℕ}
    {a e : MallowsParityLetter} {l : MallowsLetter}
    (h : ∀ t, walkSeq m (j₀ + 2 * t) = a ∧ walkSeq m (j₀ + 2 * t + 1) = e)
    (hA : ∀ l', (nextState a l').1 = e → (nextState a l').2 = 0)
    (hB : ∀ l', (nextState a l').1 = e → (nextState e l').1 = a → l' = l)
    (hC : ∀ l', (nextState e l').2 = 1) :
    ∃ i₀, ∀ i, i₀ ≤ i → m i = l := by
  have pt : ∀ t, m (parityWalk m (j₀ + 2 * t)).2 = l ∧
      (parityWalk m (j₀ + 2 * t + 1 + 1)).2 = (parityWalk m (j₀ + 2 * t)).2 + 1 := by
    intro t
    obtain ⟨h₀, h₁⟩ := h t
    have h₂ := (h (t + 1)).1
    rw [show j₀ + 2 * (t + 1) = j₀ + 2 * t + 1 + 1 by ring] at h₂
    rw [walkSeq_succ, h₀] at h₁
    have hs₁ : (parityWalk m (j₀ + 2 * t + 1)).2 = (parityWalk m (j₀ + 2 * t)).2 := by
      rw [walk_succ_snd, h₀, hA _ h₁, Nat.add_zero]
    rw [walkSeq_succ, hs₁, show walkSeq m (j₀ + 2 * t + 1) = e from (h t).2] at h₂
    refine ⟨hB _ h₁ h₂, ?_⟩
    rw [walk_succ_snd, hs₁, show walkSeq m (j₀ + 2 * t + 1) = e from (h t).2, hC]
  have idx : ∀ t, (parityWalk m (j₀ + 2 * t)).2 = (parityWalk m j₀).2 + t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show j₀ + 2 * (t + 1) = j₀ + 2 * t + 1 + 1 by ring, (pt t).2, ih, Nat.add_assoc]
  refine ⟨(parityWalk m j₀).2, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [← idx t]
  exact (pt t).1

private lemma walk_mem {m : ℕ → MallowsLetter} (hm : NotEventuallyLR m) :
    walkSeq m ∈ mallowsAdmissible := by
  refine ⟨rfl, fun j => nextState_allowed (walkSeq m j) (m (parityWalk m j).2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨j₀, h⟩
    exact hm.1 (walk_eventually_one (l := .L) h (by intro l; cases l <;> decide))
  · rintro ⟨j₀, h⟩
    exact hm.2 (walk_eventually_one (l := .R) h (by intro l; cases l <;> decide))
  · rintro ⟨j₀, h⟩
    exact hm.2 (walk_eventually_two (l := .R) h (by intro l; cases l <;> decide)
      (by intro l; cases l <;> decide) (by intro l; cases l <;> decide))
  · rintro ⟨j₀, h⟩
    exact hm.1 (walk_eventually_two (l := .L) h (by intro l; cases l <;> decide)
      (by intro l; cases l <;> decide) (by intro l; cases l <;> decide))

private def evenBit : MallowsParityLetter → ℕ
  | .OL => 0
  | .OR => 0
  | .ER => 1
  | .EL => 1

private lemma evenBit_step_odd {a : MallowsParityLetter} (ha : a = .OL ∨ a = .OR)
    (l : MallowsLetter) : evenBit a + 1 = (nextState a l).2 + evenBit (nextState a l).1 := by
  rcases ha with rfl | rfl <;> cases l <;> decide

private lemma evenBit_step_even {a : MallowsParityLetter} (ha : ¬ (a = .OL ∨ a = .OR))
    (l : MallowsLetter) : evenBit a = (nextState a l).2 + evenBit (nextState a l).1 := by
  revert ha
  cases a <;> cases l <;> decide

private lemma walk_count (m : ℕ → MallowsLetter) (j : ℕ) :
    Nat.count (fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR) j =
      (parityWalk m j).2 + evenBit (walkSeq m j) := by
  induction j with
  | zero =>
    rw [Nat.count_zero]
    rfl
  | succ j ih =>
    by_cases h : walkSeq m j = .OL ∨ walkSeq m j = .OR
    · have hs := evenBit_step_odd h (m (parityWalk m j).2)
      rw [(Nat.count_succ_eq_succ_count_iff
        (p := fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR)).2 h, ih, walk_succ_snd,
        walkSeq_succ]
      omega
    · have hs := evenBit_step_even h (m (parityWalk m j).2)
      rw [(Nat.count_succ_eq_count_iff
        (p := fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR)).2 h, ih, walk_succ_snd,
        walkSeq_succ]
      omega

private lemma nth_eq_of_count {p : ℕ → Prop} [DecidablePred p] {n k : ℕ} (hp : p n)
    (hc : Nat.count p n = k) : Nat.nth p k = n :=
  hc ▸ Nat.nth_count hp

private lemma walk_index_odd {m : ℕ → MallowsLetter} (hx : walkSeq m ∈ mallowsAdmissible)
    (i : ℕ) : (parityWalk m (mallowsOddIndex (walkSeq m) i)).2 = i := by
  have hc : Nat.count (fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR)
      (mallowsOddIndex (walkSeq m) i) = i :=
    Nat.count_nth_of_infinite (p := fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR)
      (odd_positions_infinite hx) i
  have hodd : walkSeq m (mallowsOddIndex (walkSeq m) i) = .OL ∨
      walkSeq m (mallowsOddIndex (walkSeq m) i) = .OR := odd_index_letter hx i
  rw [walk_count] at hc
  rcases hodd with h | h <;> rw [h] at hc <;> simpa [evenBit] using hc

private lemma nextState_inc (a : MallowsParityLetter) (l : MallowsLetter) :
    (nextState a l).2 = 0 ∨ (nextState a l).2 = 1 := by
  cases a <;> cases l <;> decide

private lemma step_one {a : MallowsParityLetter} {l : MallowsLetter} (ha : a = .OL ∨ a = .OR)
    (h : (nextState a l).2 = 1) :
    ((nextState a l).1 = .OL ∨ (nextState a l).1 = .OR) ∧
      mallowsTLetter true a (nextState a l).1 = l := by
  revert h
  rcases ha with rfl | rfl <;> cases l <;> decide

private lemma step_two {a : MallowsParityLetter} {l : MallowsLetter} (ha : a = .OL ∨ a = .OR)
    (h : (nextState a l).2 = 0) :
    (nextState (nextState a l).1 l).2 = 1 ∧
      ((nextState (nextState a l).1 l).1 = .OL ∨ (nextState (nextState a l).1 l).1 = .OR) ∧
      mallowsTLetter false a (nextState (nextState a l).1 l).1 = l := by
  revert h
  rcases ha with rfl | rfl <;> cases l <;> decide

private lemma evenBit_odd {b : MallowsParityLetter} (hb : b = .OL ∨ b = .OR) : evenBit b = 0 := by
  rcases hb with rfl | rfl <;> rfl

private lemma mallowsT_walk {m : ℕ → MallowsLetter} (hx : walkSeq m ∈ mallowsAdmissible) :
    mallowsT (walkSeq m) = m := by
  funext i
  have hi := walk_index_odd hx i
  have hodd : walkSeq m (mallowsOddIndex (walkSeq m) i) = .OL ∨
      walkSeq m (mallowsOddIndex (walkSeq m) i) = .OR := odd_index_letter hx i
  obtain ⟨o, ho⟩ : ∃ o, mallowsOddIndex (walkSeq m) i = o := ⟨_, rfl⟩
  rw [ho] at hi hodd
  have h₁ : walkSeq m (o + 1) = (nextState (walkSeq m o) (m i)).1 := by
    rw [walkSeq_succ, hi]
  have h₁' : (parityWalk m (o + 1)).2 = i + (nextState (walkSeq m o) (m i)).2 := by
    rw [walk_succ_snd, hi]
  unfold mallowsT
  rw [ho]
  rcases nextState_inc (walkSeq m o) (m i) with h₀ | h₀
  · obtain ⟨hA, hB, hC⟩ := step_two hodd h₀
    have h₂ : walkSeq m (o + 1 + 1) =
        (nextState (nextState (walkSeq m o) (m i)).1 (m i)).1 := by
      rw [walkSeq_succ, h₁, h₁', h₀, Nat.add_zero]
    have h₂' : (parityWalk m (o + 1 + 1)).2 = i + 1 := by
      rw [walk_succ_snd, h₁, h₁', h₀, Nat.add_zero, hA]
    have hp : walkSeq m (o + 1 + 1) = .OL ∨ walkSeq m (o + 1 + 1) = .OR := by
      rw [h₂]
      exact hB
    have hc : Nat.count (fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR) (o + 1 + 1) = i + 1 := by
      rw [walk_count, h₂', evenBit_odd hp]
    have hn : mallowsOddIndex (walkSeq m) (i + 1) = o + 1 + 1 :=
      nth_eq_of_count (p := fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR) hp hc
    rw [hn, h₂, decide_eq_false (by omega)]
    exact hC
  · obtain ⟨hA, hB⟩ := step_one hodd h₀
    have hp : walkSeq m (o + 1) = .OL ∨ walkSeq m (o + 1) = .OR := by
      rw [h₁]
      exact hA
    have hc : Nat.count (fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR) (o + 1) = i + 1 := by
      rw [walk_count, h₁', h₀, evenBit_odd hp]
    have hn : mallowsOddIndex (walkSeq m) (i + 1) = o + 1 :=
      nth_eq_of_count (p := fun n => walkSeq m n = .OL ∨ walkSeq m n = .OR) hp hc
    rw [hn, h₁, decide_eq_true rfl]
    exact hB

private lemma image_mallowsT : mallowsT '' mallowsAdmissible = {m | NotEventuallyLR m} := by
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mallowsT_not_eventually_L hx, mallowsT_not_eventually_R hx⟩
  · intro hm
    have hx := walk_mem hm
    exact ⟨walkSeq m, hx, mallowsT_walk hx⟩

/-- **Hida's map $T$ is a bijection from $I$ onto the Mallows representations.** Let $I$ be the
set of admissible sequences over $\{O_L, E_R, O_R, E_L\}$, let $T$ be Hida's map from sequences
over $\{O_L, E_R, O_R, E_L\}$ to sequences over $\{L, M, R\}$, and let $M(\alpha)$ be the Mallows
representation of a real number $\alpha$. Then $T$ maps $I$ bijectively onto the set
$\{M(\alpha) : \alpha \in (0, 1) \text{ irrational}\}$: for every $x \in I$ the sequence $T(x)$
lies in this set, $T$ is injective on $I$, and for every irrational $\alpha \in (0, 1)$ there is
$x \in I$ with $T(x) = M(\alpha)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 8 (`integers-2025-A78-prop-8`). -/
public theorem bijOn_mallowsT :
    Set.BijOn mallowsT mallowsAdmissible
      ((fun α => mallowsRep α) '' {α : ℝ | α ∈ Set.Ioo 0 1 ∧ Irrational α}) := by
  rw [range_eq_nonconstant_tails, ← image_mallowsT]
  exact mallowsT_injOn.bijOn_image

end MetaMathlibExt
