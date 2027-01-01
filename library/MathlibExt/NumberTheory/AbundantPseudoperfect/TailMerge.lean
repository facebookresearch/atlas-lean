/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Merging intervals of proper-divisor sums

Scale the tail interval by successive prefix products of a coprime block.
The available width need only reach each successive ratio. At the end,
the summands divisible by the full tail are still available.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

/-- Every integer from `l` to `l + w`, inclusive, is a sum of distinct elements of `A`. -/
@[expose] public def Cover (A : Finset ℕ) (l w : ℕ) : Prop :=
  ∀ j ≤ w, ∃ s ⊆ A, ∑ i ∈ s, i = l + j

variable {A B : Finset ℕ} {l k m w d : ℕ}

/-- An interval of subset sums remains attainable after enlarging the available set. -/
public lemma Cover.mono (h : Cover A l w) (hs : A ⊆ B) : Cover B l w := by
  intro j hj
  obtain ⟨s, hsub, hsum⟩ := h j hj
  exact ⟨s, hsub.trans hs, hsum⟩

/-- If `A` covers the interval starting at `l` of width `w` and the subset sums
of a disjoint `B` contain `k + d j` for every `0 ≤ j ≤ m`, with `0 < d ≤ w + 1`,
then `A ∪ B` covers an interval starting at `l + k` of width `w + d m`. -/
public theorem Cover.strips (hA : Cover A l w)
    (hB : ∀ j ≤ m, ∃ s ⊆ B, ∑ i ∈ s, i = k + d * j) (hne : Disjoint A B)
    (hp : 0 < d) (h : d ≤ w + 1) : Cover (A ∪ B) (l + k) (w + d * m) := by
  intro t ht
  let j := min m (t / d)
  have hj : j ≤ m := min_le_left _ _
  have hd : d * j ≤ t := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (min_le_right _ _)
  have hw : t - d * j ≤ w := by
    rcases le_total m (t / d) with hl | hl
    · rw [show j = m from min_eq_left hl]
      omega
    · rw [show j = t / d from min_eq_right hl]
      have := Nat.mod_lt t hp
      have := Nat.mod_add_div t d
      omega
  obtain ⟨a, ha, hsa⟩ := hA (t - d * j) hw
  obtain ⟨b, hb, hsb⟩ := hB j hj
  refine ⟨a ∪ b, Finset.union_subset_union ha hb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono ha hb hne), hsa, hsb]
  omega

/-- Each member of a disjoint set of positive integers bounded by one plus
the initial width extends the interval by its value. -/
public theorem Cover.extend (hA : Cover A l w) (hne : Disjoint A B)
    (hb : ∀ b ∈ B, 0 < b ∧ b ≤ w + 1) :
    Cover (A ∪ B) l (w + ∑ b ∈ B, b) := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert b B h ih =>
    rw [Finset.disjoint_insert_right] at hne
    obtain ⟨hp, hle⟩ := hb b (Finset.mem_insert_self ..)
    have hi := ih hne.2 fun x hx ↦ hb x (Finset.mem_insert_of_mem hx)
    have hs : ∀ j ≤ 1, ∃ s ⊆ ({b} : Finset ℕ), ∑ i ∈ s, i = 0 + b * j := by
      intro j hj
      interval_cases j
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ⟨{b}, Finset.Subset.rfl, by simp⟩
    have hd : Disjoint (A ∪ B) ({b} : Finset ℕ) := by simp [hne.1, h]
    simpa [Finset.sum_insert h, add_assoc, add_comm, add_left_comm] using
      hi.strips hs hd hp (by omega)

private lemma prefixStep {v : ℕ} (hA : Cover A k w) (hB : Cover B l v)
    (hne : Disjoint A (B.image (d * ·))) (hp : 0 < d) (hd : d ≤ w + 1) :
    Cover (A ∪ B.image (d * ·)) (k + d * l) (w + d * v) := by
  refine hA.strips ?_ hne hp hd
  intro j hj
  obtain ⟨s, hs, h⟩ := hB j hj
  refine ⟨s.image (d * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ e ↦ Nat.eq_of_mul_eq_mul_left hp e)]
  rw [← Finset.mul_sum, h, mul_add]

private def available (a b : ℕ) : Finset ℕ :=
  (a * b).properDivisors.filter fun v ↦ ¬b ∣ v

variable {a b p X : ℕ} {P : Finset ℕ}

private lemma prefix_disjoint (ha : 0 < a) (hp : ¬p ∣ b) :
    Disjoint (available a b) (b.properDivisors.image (p * a * ·)) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx'
  have h := (Nat.mem_properDivisors.mp (Finset.mem_filter.mp hx).1).1
  apply hp
  apply (Nat.mul_dvd_mul_iff_right ha).mp
  rw [mul_comm b]
  exact (Nat.dvd_mul_right (p * a) v).trans h

private lemma prefix_subset (ha : 0 < a) (hp : 0 < p) (hc : (p * a).Coprime b) :
    available a b ∪ b.properDivisors.image (p * a * ·) ⊆ available (p * a) b := by
  apply Finset.union_subset
  · intro x hx
    obtain ⟨hd, hb⟩ := Finset.mem_filter.mp hx
    obtain ⟨h, hl⟩ := Nat.mem_properDivisors.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ?_, hb⟩
    rw [mul_assoc]
    exact ⟨h.trans (Nat.dvd_mul_left _ _), hl.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd, hl⟩ := Nat.mem_properDivisors.mp hv
    refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left _ hd, Nat.mul_lt_mul_of_pos_left hl (hp.trans_le
        (Nat.le_mul_of_pos_right _ ha))⟩, ?_⟩
    exact fun h ↦ hl.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hv)
      (hc.symm.dvd_of_dvd_mul_left h))

private lemma prefixes (ht : Cover b.properDivisors l w)
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime b ∧ p ≤ w) :
    ∃ s, (∏ p ∈ P, p) ≤ s ∧ s ≤ 2 * ∏ p ∈ P, p ∧
      Cover (available (∏ p ∈ P, p) b) (s * l) (s * w) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨1, le_rfl, by decide, ?_⟩
    rw [one_mul, one_mul]
    apply ht.mono
    intro v hv
    unfold available
    rw [one_mul]
    exact Finset.mem_filter.mpr ⟨hv, fun h ↦ (Nat.mem_properDivisors.mp hv).2.not_ge
      (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hv) h)⟩
  | @insert p P hp ih =>
    obtain ⟨hprime, hcop, hw⟩ := hP p (Finset.mem_insert_self ..)
    have hQ := fun q (hq : q ∈ P) ↦ hP q (Finset.mem_insert_of_mem hq)
    let a := ∏ q ∈ P, q
    have ha : 0 < a := Finset.prod_pos fun q hq ↦ (hQ q hq).1.pos
    have hc : (p * a).Coprime b :=
      Nat.coprime_mul_iff_left.mpr ⟨hcop, Nat.Coprime.prod_left fun q hq ↦ (hQ q hq).2.1⟩
    obtain ⟨s, hs, hs', h⟩ := ih hQ
    have hh : 2 * a ≤ p * a := Nat.mul_le_mul_right a hprime.two_le
    rw [Finset.prod_insert hp]
    refine ⟨s + p * a, Nat.le_add_left .., ?_, ?_⟩
    · change s + p * a ≤ 2 * (p * a)
      omega
    · have hd : p * a ≤ s * w := by
        rw [mul_comm p]
        exact Nat.mul_le_mul hs hw
      rw [add_mul, add_mul]
      exact (prefixStep h ht (prefix_disjoint ha (hprime.coprime_iff_not_dvd.mp hcop))
        (Nat.mul_pos hprime.pos ha) (hd.trans (Nat.le_succ _))).mono
          (prefix_subset ha hprime.pos hc)

/-- For positive `a`, the sum of the distinct quotients `a / p` over any
set of divisors `p` of `a`, normalized by `a`, is their reciprocal sum. -/
public theorem sum_quotients (ha : 0 < a) (hd : ∀ p ∈ P, p ∣ a) :
    (↑(∑ v ∈ P.image (a / ·), v) : ℝ) / a = ∑ p ∈ P, (1 : ℝ) / p := by
  have hinj : Set.InjOn (a / ·) P := by
    intro p hp q hq he
    have heq : a / p = a / q := he
    have hv := Nat.div_pos (Nat.le_of_dvd ha (hd p hp)) (Nat.pos_of_dvd_of_pos (hd p hp) ha)
    exact Nat.eq_of_mul_eq_mul_right hv (by
      rw [Nat.mul_div_cancel' (hd p hp), heq, Nat.mul_div_cancel' (hd q hq)])
  rw [Finset.sum_image hinj, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Nat.cast_div_charZero (hd p hp), div_right_comm, div_self (by positivity)]

private lemma quotients (ha : 0 < a) (hb : 0 < b)
    (hP : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ∣ a) (hw : a * b ≤ w * X) :
    let Q := P.image (a * b / ·)
    Q ⊆ (a * b).properDivisors ∧ Disjoint (available a b) Q ∧
      ∀ v ∈ Q, 0 < v ∧ v ≤ w + 1 := by
  have he (v) (hv : v ∈ P.image (a * b / ·)) :
      v ∈ (a * b).properDivisors ∧ b ∣ v ∧ v ≤ w := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hprime, hXp, hd⟩ := hP p hp
    have hd' := hd.trans (Nat.dvd_mul_right a b)
    refine ⟨Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd', Nat.div_lt_self (Nat.mul_pos ha hb) hprime.one_lt⟩,
      (Nat.dvd_div_iff_mul_dvd hd').mpr (mul_dvd_mul_right hd b), ?_⟩
    apply Nat.div_le_of_le_mul
    rw [mul_comm p]
    exact hw.trans (Nat.mul_le_mul_left w hXp)
  exact ⟨fun v hv ↦ (he v hv).1, Finset.disjoint_left.mpr fun v hv hv' ↦
    (Finset.mem_filter.mp hv).2 (he v hv').2.1, fun v hv ↦
      ⟨Nat.pos_of_mem_properDivisors (he v hv).1, (he v hv).2.2.trans (Nat.le_succ _)⟩⟩

/-- Let `P` consist of primes in `[X,w]` coprime to the positive tail `b`,
with `b ≤ w X`, so `X > 0`. Suppose the proper divisors of `b` cover an interval
of width `w` with normalized start at most `1 / (2 X)`.
After multiplying by the block product the normalized start is at most
`1 / X` and the normalized width increases by at least the block's reciprocal sum. -/
public theorem merge (hb : 0 < b) (ht : Cover b.properDivisors l w)
    (hl : 2 * X * l ≤ b) (hw : b ≤ w * X)
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime b ∧ X ≤ p ∧ p ≤ w) :
    let n := (∏ p ∈ P, p) * b
    ∃ L W, Cover n.properDivisors L W ∧ L * X ≤ n ∧
      (w : ℝ) / b + (∑ p ∈ P, (1 : ℝ) / p) ≤ (W : ℝ) / n := by
  let a := ∏ p ∈ P, p
  have ha : 0 < a := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hd (p) (hp : p ∈ P) : p ∣ a := Finset.dvd_prod_of_mem (fun x ↦ x) hp
  obtain ⟨s, hs, hs', hc⟩ := prefixes ht
    (P := P) (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.2⟩)
  have hsa : a * b ≤ s * w * X := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hs hw
  let Q := P.image (a * b / ·)
  obtain ⟨hq, hdis, hv⟩ := quotients ha hb
    (P := P) (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.2.1, hd p hp⟩) hsa
  refine ⟨s * l, s * w + ∑ v ∈ Q, v, (hc.extend hdis hv).mono
    (Finset.union_subset (Finset.filter_subset _ _) hq), ?_, ?_⟩
  · calc
      _ ≤ 2 * a * l * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs')
      _ = a * (2 * X * l) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ hl
  · have hqsum := sum_quotients (Nat.mul_pos ha hb) (P := P)
      (fun p hp ↦ (hd p hp).trans (Nat.dvd_mul_right a b))
    change _ ≤ (↑(s * w + ∑ v ∈ Q, v) : ℝ) / ↑(a * b)
    rw [Nat.cast_add, add_div, ← hqsum]
    refine add_le_add_left ?_ _
    rw [Nat.cast_mul, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsa' : (a : ℝ) ≤ s := by exact_mod_cast hs
    calc
      _ = a * (w : ℝ) * b := by ring
      _ ≤ _ := by gcongr

end MathlibExt.NumberTheory.AbundantPseudoperfect
