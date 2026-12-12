/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedModFour
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Recurrence for compositions avoiding two consecutive colors

If the leading part is larger than its color, shorten it by one. Otherwise its color equals
its size, and removing it leaves a composition of the remaining size. Count the second class
by summing over all positive colors and subtracting the two prohibited colors. Differencing
these sums at consecutive sizes cancels all but one term of the unrestricted sum.

## References

* Brian Hopkins and Hua Wang, *Allowing or Prohibiting Two Consecutive Colors in n-Color
  Compositions*, Journal of Integer Sequences 27 (2024), Article 24.7.8, Proposition 11, p. 12.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Hopkins/hopkins8.pdf
* The bounded list code for signed sizes follows `NColorCompositionAllowedRecurrence`.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **Number of n-color compositions with two prohibited consecutive colors.** For natural numbers
$b$ and $n$, $\mathrm{cco}_{\widehat{b,b+1}}(n)$ is the number of elements of
$\mathrm{CCo}_{\widehat{b,b+1}}(n)$, that is, the number of $n$-color compositions of $n$ in which
no part has color $b$ or $b+1$. -/
@[expose] public noncomputable def ccoProhibited (b n : ℕ) : ℕ :=
  Nat.card (ColorCompProhibited b n)

/-- **Integer extension of the count of n-color compositions avoiding two consecutive colors.**
For a natural number $b$, this is the function from the integers to the integers that sends
$n \ge 0$ to $\operatorname{cco}_{\widehat{b,b+1}}(n)$, the number of $n$-color compositions of
$n$ in which no part has color $b$ or $b+1$, and sends every $n < 0$ to $0$. -/
@[expose] public noncomputable def ccoProhibitedZ (b : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (ccoProhibited b n.toNat : ℤ) else 0

private theorem ccoProhibitedZ_of_neg (b : ℕ) {n : ℤ} (hn : n < 0) :
    ccoProhibitedZ b n = 0 := by
  simp [ccoProhibitedZ, not_le.mpr hn]

private def SignedProhibited (b : ℕ) (n : ℤ) : Type :=
  {l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ pc.2 ≠ b ∧ pc.2 ≠ b + 1) ∧
      ((l.map Prod.fst).sum : ℤ) = n}

private theorem signedProhibited_finite (b : ℕ) (n : ℤ) : Finite (SignedProhibited b n) := by
  let A := Fin (n.toNat + 1) × Fin (n.toNat + 1)
  let code (p : SignedProhibited b n) : Σ m : Fin (n.toNat + 1), Fin (m : ℕ) → A := by
    have hlen := List.length_le_sum_of_one_le (p.val.map Prod.fst) (by
      intro k hk
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hk
      exact (p.property.1 pc hpc).1.trans (p.property.1 pc hpc).2.1)
    rw [List.length_map] at hlen
    have hs := p.property.2
    refine ⟨⟨p.val.length, by omega⟩, fun i => ?_⟩
    have hi := List.getElem_mem (l := p.val) i.isLt
    have hc := (p.property.1 _ hi).2.1
    have hk := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hi)
    exact (⟨p.val[i.val].1, by omega⟩, ⟨p.val[i.val].2, by omega⟩)
  refine Finite.of_injective code fun p q h => Subtype.ext ?_
  let decode (s : Σ m : Fin (n.toNat + 1), Fin (m : ℕ) → A) : List (ℕ × ℕ) :=
    List.ofFn fun i => ((s.2 i).1.val, (s.2 i).2.val)
  simpa only [decode, code, Prod.eta, List.ofFn_getElem] using congrArg decode h

private theorem ccoProhibitedZ_eq_signed_card (b : ℕ) (n : ℤ) :
    ccoProhibitedZ b n = (Nat.card (SignedProhibited b n) : ℤ) := by
  by_cases hn : 0 ≤ n
  · have he : ColorCompProhibited b n.toNat ≃ SignedProhibited b n :=
      Equiv.subtypeEquivRight fun l => and_congr_right' (by
        rw [← Int.natCast_inj, Int.toNat_of_nonneg hn])
    rw [ccoProhibitedZ, ite_eq_left hn, ccoProhibited, Nat.card_congr he]
  · have : IsEmpty (SignedProhibited b n) := ⟨fun p => hn (p.property.2 ▸ Int.natCast_nonneg _)⟩
    rw [ccoProhibitedZ_of_neg b (lt_of_not_ge hn), Nat.card_of_isEmpty, Nat.cast_zero]

-- Index the positive colors by their predecessors, so `Fin n.toNat` covers exactly 1 through n.
private abbrev ExactTail (b : ℕ) (n : ℤ) (i : Fin n.toNat) :=
  {_p : SignedProhibited b (n - (i.val + 1 : ℕ)) // i.val + 1 ≠ b ∧ i.val + 1 ≠ b + 1}

private def cutHead {b : ℕ} {n : ℤ} (hn : 2 ≤ n) : SignedProhibited b n →
    SignedProhibited b (n - 1) ⊕ (Σ i : Fin n.toNat, ExactTail b n i)
  | ⟨[], h⟩ => False.elim (by simp at h; omega)
  | ⟨(k, c) :: l, h⟩ => by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add] at h
    obtain ⟨⟨⟨hc, hck, hcb, hcb'⟩, hl⟩, hs⟩ := h
    if hkc : k = c then
      let i : Fin n.toNat := ⟨c - 1, by omega⟩
      have hi : i.val + 1 = c := Nat.sub_add_cancel hc
      exact .inr ⟨i, ⟨⟨l, hl, by rw [hi]; omega⟩, by simpa only [hi] using And.intro hcb hcb'⟩⟩
    else
      exact .inl ⟨(k - 1, c) :: l, by
        simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        exact ⟨⟨⟨hc, by omega, hcb, hcb'⟩, hl⟩, by omega⟩⟩

private def lengthenHead {b : ℕ} {n : ℤ} (hn : 2 ≤ n) :
    SignedProhibited b (n - 1) → SignedProhibited b n
  | ⟨[], h⟩ => False.elim (by simp at h; omega)
  | ⟨(k, c) :: l, h⟩ => ⟨(k + 1, c) :: l, by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one] at h ⊢
    obtain ⟨⟨⟨hc, hck, hcb, hcb'⟩, hl⟩, hs⟩ := h
    exact ⟨⟨⟨hc, hck.trans (Nat.le_succ k), hcb, hcb'⟩, hl⟩, by omega⟩⟩

private def consExactHead {b : ℕ} {n : ℤ} (i : Fin n.toNat) (p : ExactTail b n i) :
    SignedProhibited b n :=
  ⟨(i.val + 1, i.val + 1) :: p.val.val, by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨⟨⟨Nat.succ_pos _, le_rfl, p.property.1, p.property.2⟩, p.val.property.1⟩,
      by have := p.val.property.2; omega⟩⟩

private def restoreHead {b : ℕ} {n : ℤ} (hn : 2 ≤ n) :
    SignedProhibited b (n - 1) ⊕ (Σ i : Fin n.toNat, ExactTail b n i) → SignedProhibited b n
  | .inl p => lengthenHead hn p
  | .inr p => consExactHead p.1 p.2

private def headEquiv {b : ℕ} {n : ℤ} (hn : 2 ≤ n) : SignedProhibited b n ≃
    SignedProhibited b (n - 1) ⊕ (Σ i : Fin n.toNat, ExactTail b n i) where
  toFun := cutHead hn
  invFun := restoreHead hn
  left_inv := by
    rintro ⟨l, h⟩
    cases l with
    | nil => simp at h; omega
    | cons p l =>
      obtain ⟨k, c⟩ := p
      have hpart := h.1 (k, c) (by simp)
      by_cases hkc : k = c
      · subst k
        apply Subtype.ext
        have hc : 1 ≤ c := hpart.1
        simp [cutHead, restoreHead, consExactHead, Nat.sub_add_cancel hc]
      · apply Subtype.ext
        have hk : 1 ≤ k := hpart.1.trans hpart.2.1
        simp [cutHead, restoreHead, lengthenHead, hkc, Nat.sub_add_cancel hk]
  right_inv := by
    rintro (⟨l, h⟩ | ⟨⟨i, hi⟩, ⟨⟨l, hl⟩, hc⟩⟩)
    · cases l with
      | nil => simp at h; omega
      | cons p l =>
        obtain ⟨k, c⟩ := p
        have hck : c ≤ k := (h.1 (k, c) (by simp)).2.1
        simp [restoreHead, lengthenHead, cutHead, show k + 1 ≠ c by omega]
    · simp [restoreHead, consExactHead, cutHead]

private theorem exactTail_card (b : ℕ) (n : ℤ) (i : Fin n.toNat) :
    (Nat.card (ExactTail b n i) : ℤ) =
      if i.val + 1 ≠ b ∧ i.val + 1 ≠ b + 1 then ccoProhibitedZ b (n - (i.val + 1 : ℕ)) else 0 := by
  by_cases h : i.val + 1 ≠ b ∧ i.val + 1 ≠ b + 1
  · let e : ExactTail b n i ≃ SignedProhibited b (n - (i.val + 1 : ℕ)) :=
      ⟨Subtype.val, fun p => ⟨p, h⟩, fun _ => rfl, fun _ => rfl⟩
    rw [ite_eq_left h, ccoProhibitedZ_eq_signed_card, Nat.card_congr e]
  · have : IsEmpty (ExactTail b n i) := ⟨fun p => h p.property⟩
    rw [ite_eq_right h, Nat.card_of_isEmpty, Nat.cast_zero]

private noncomputable def allColors (b : ℕ) (n : ℤ) : ℤ :=
  ∑ j ∈ Finset.range n.toNat, ccoProhibitedZ b (n - (j + 1 : ℕ))

private theorem allColors_sub (b : ℕ) (n : ℤ) (hn : 1 ≤ n) :
    allColors b n - allColors b (n - 1) = ccoProhibitedZ b (n - 1) := by
  have ht : n.toNat = (n - 1).toNat + 1 := by omega
  unfold allColors
  rw [ht, Finset.sum_range_succ']
  have he (j : ℕ) : n - (j + 1 + 1 : ℕ) = n - 1 - (j + 1 : ℕ) := by omega
  simp only [he, Nat.zero_add, Nat.cast_one]
  omega

private theorem sum_single_color (b : ℕ) (n : ℤ) (hn : 0 ≤ n) (c : ℕ) (hc : 1 ≤ c) :
    (∑ j ∈ Finset.range n.toNat,
      if j + 1 = c then ccoProhibitedZ b (n - (j + 1 : ℕ)) else 0) = ccoProhibitedZ b (n - c) := by
  have hpred : c - 1 + 1 = c := Nat.sub_add_cancel hc
  have he (j : ℕ) : (j + 1 = c) ↔ j = c - 1 := by omega
  simp only [he, Finset.sum_ite_eq', Finset.mem_range, hpred]
  split_ifs with hi
  · rfl
  · exact (ccoProhibitedZ_of_neg b (by omega)).symm

private theorem leading_split (b : ℕ) (hb : 1 ≤ b) (n : ℤ) (hn : 2 ≤ n) :
    ccoProhibitedZ b n = ccoProhibitedZ b (n - 1) +
      (allColors b n - ccoProhibitedZ b (n - b) - ccoProhibitedZ b (n - (b + 1 : ℕ))) := by
  classical
  have (m : ℤ) : Finite (SignedProhibited b m) := signedProhibited_finite b m
  have hfinite (i : Fin n.toNat) : Finite (ExactTail b n i) := Subtype.finite
  let (i : Fin n.toNat) : Fintype (ExactTail b n i) := Fintype.ofFinite _
  have : Finite (Σ i : Fin n.toNat, ExactTail b n i) := Finite.of_fintype _
  calc
    ccoProhibitedZ b n = ccoProhibitedZ b (n - 1) +
        ∑ i : Fin n.toNat, (Nat.card (ExactTail b n i) : ℤ) := by
      rw [ccoProhibitedZ_eq_signed_card b n, Nat.card_congr (headEquiv hn), Nat.card_sum,
        @Nat.card_sigma _ _ _ hfinite, Nat.cast_add, Nat.cast_sum,
        ccoProhibitedZ_eq_signed_card b (n - 1)]
    _ = ccoProhibitedZ b (n - 1) +
        (allColors b n - ccoProhibitedZ b (n - b) - ccoProhibitedZ b (n - (b + 1 : ℕ))) := by
      congr 1
      simp only [exactTail_card, allColors]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 ≠ b ∧ j + 1 ≠ b + 1 then
        ccoProhibitedZ b (n - (j + 1 : ℕ)) else 0) n.toNat]
      rw [← sum_single_color b n (by omega) b hb,
        ← sum_single_color b n (by omega) (b + 1) (by omega), ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j + 1 = b <;> by_cases h' : j + 1 = b + 1
      · omega
      · rw [ite_eq_right (fun hp => hp.1 h), ite_eq_left h, ite_eq_right h', sub_self, sub_zero]
      · rw [ite_eq_right (fun hp => hp.2 h'), ite_eq_right h, ite_eq_left h', sub_zero, sub_self]
      · rw [ite_eq_left (And.intro h h'), ite_eq_right h, ite_eq_right h', sub_zero, sub_zero]

/-- **Recurrence for n-color compositions avoiding two consecutive colors.** Fix a natural number
$b \ge 1$. For an integer $m$, let $c(m)$ be the number of $n$-color compositions of $m$ in
which no part has color $b$ or $b+1$ when $m \ge 0$, and $c(m) = 0$ when $m < 0$. Then for
every integer $n \ge 3$,
$$c(n) = 3\,c(n-1) - c(n-2) - c(n-b) + c(n-b-2).$$

The source states the recurrence without a range, but it fails at $n = 0$, $1$ and $2$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 11. -/
public theorem ccoProhibitedZ_recurrence (b : ℕ) (hb : 1 ≤ b)
    (n : ℤ) (hn : 3 ≤ n) :
    ccoProhibitedZ b n = 3 * ccoProhibitedZ b (n - 1) -
      ccoProhibitedZ b (n - 2) - ccoProhibitedZ b (n - b) +
      ccoProhibitedZ b (n - b - 2) := by
  have h := leading_split b hb n (by omega)
  have hprev := leading_split b hb (n - 1) (by omega)
  have hsum := allColors_sub b n (by omega)
  have h₁ : n - 1 - 1 = n - 2 := by omega
  have h₂ : n - 1 - (b : ℤ) = n - (b + 1 : ℕ) := by omega
  have h₃ : n - 1 - (b + 1 : ℕ) = n - b - 2 := by omega
  rw [h₁, h₂, h₃] at hprev
  omega

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
