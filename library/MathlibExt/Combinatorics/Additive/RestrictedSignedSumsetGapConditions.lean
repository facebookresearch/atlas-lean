/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Restricted signed sumsets under gap conditions

For `h ≥ 3`, a strictly increasing sequence of `h + 1` positive integers has at least
`(h + 1)^2 + 1` restricted signed `h`-fold sums if the second gap is less than twice the
first term and every later gap is greater than half the first gap. We start the induction
at `h = 2`, where the second-gap condition gives five distinct positive pair sums and their
negatives. For each later step, the new largest term translates the preceding sumset,
and the gap conditions put `2 * h + 1` distinct sums below that translate.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, pp. 1–36,
  Theorem 8, pp. 11–12. https://math.colgate.edu/~integers/y81/y81.pdf
* Jagannath Bhanja, Takao Komatsu, and Ram Krishna Pandey, *Direct and Inverse Problems for
  Restricted Signed Sumsets in Integers*, Contributions to Discrete Mathematics 16(1) (2021),
  pp. 28–46, Theorem 2.5. The proof of Theorem 8 cites its three-summand argument; here the
  induction instead starts at two summands. https://cdm.ucalgary.ca/article/view/69407
* The translate-and-cutoff argument parallels `card_ap_signed_step` in
  `MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPOneExtra`, with different witnesses
  and ordering for nonconstant gaps.
-/

open Finset

namespace MetaMathlibExt

-- Omit `v` from `A` and use positive signs exactly on `P`.
private theorem mem_signed_omit {n : ℕ} {A P : Finset ℤ} {v : ℤ}
    (hA : A.card = n + 1) (hv : v ∈ A) (hP : P ⊆ A.erase v) :
    -(∑ x ∈ A, x) + v + 2 * ∑ x ∈ P, x ∈ restrictedSignedSumset n A := by
  let B := A.erase v
  have hB : B.card = n := by simp [B, card_erase_of_mem hv, hA]
  have hs := sum_erase_add A id hv
  unfold restrictedSignedSumset
  refine mem_image.mpr ⟨⟨B, B \ P⟩, mem_sigma.mpr
    ⟨mem_powersetCard.mpr ⟨erase_subset _ _, hB⟩, mem_powerset.mpr sdiff_subset⟩, ?_⟩
  have ht := sum_sdiff (f := id) hP
  change (∑ x ∈ B \ P, x) + ∑ x ∈ P, x = ∑ x ∈ B, x at ht
  change (∑ x ∈ B, x) + v = ∑ x ∈ A, x at hs
  dsimp only
  omega

-- Appending a positive largest term preserves the old signed sums up to translation.
-- A support omits at least one old term, so the whole translate is above the cutoff.
private theorem signed_translate_mem_and_ge {n : ℕ} {A : Finset ℤ} {m b x : ℤ}
    (hA : A.card = n + 1) (hb : b ∉ A) (hm : 0 ≤ m)
    (hmin : ∀ y ∈ A, m ≤ y) (hx : x ∈ restrictedSignedSumset n A) :
    x + b ∈ restrictedSignedSumset (n + 1) (insert b A) ∧
      -(∑ y ∈ insert b A, y) + m + 2 * b ≤ x + b := by
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
    Sigma.exists] at hx ⊢
  obtain ⟨B, N, ⟨⟨hBA, hB⟩, hNB⟩, rfl⟩ := hx
  have hbB : b ∉ B := fun h => hb (hBA h)
  constructor
  · refine ⟨insert b B, N, ⟨⟨insert_subset_insert _ hBA, by simp [hbB, hB]⟩,
      hNB.trans (subset_insert _ _)⟩, ?_⟩
    rw [sum_insert hbB]
    ring
  · have hne : B ≠ A := by
      intro he
      rw [he, hA] at hB
      omega
    obtain ⟨v, hv, hvB⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hne⟩)
    have hnonneg y (hy : y ∈ A) := hm.trans (hmin y hy)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := id) (insert_subset hv hBA)
      (fun y hy _ => hnonneg y hy)
    have hN := sum_le_sum_of_subset_of_nonneg (f := id) hNB (fun y hy _ => hnonneg y (hBA hy))
    rw [sum_insert hvB] at hsum
    rw [sum_insert hb]
    simp only [id_eq] at hsum hN
    have := hmin v hv
    omega

private theorem card_signed_pairs_of_first_gap (a : Fin 3 → ℤ) (ha : StrictMono a)
    (hfirst : a 2 - a 1 < 2 * a 0) :
    10 ≤ (restrictedSignedSumset 2 (orderedFinset a)).card := by
  let f : Fin 10 → ℤ := ![-(a 1 + a 2), -(a 0 + a 2), -(a 0 + a 1),
    -(a 2 - a 0), -(a 1 - a 0), a 1 - a 0, a 2 - a 0, a 0 + a 1, a 0 + a 2, a 1 + a 2]
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have hf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [f] <;> omega
  let B : Fin 10 → Finset (Fin 3) := ![{1, 2}, {0, 2}, {0, 1}, {0, 2}, {0, 1},
    {0, 1}, {0, 2}, {0, 1}, {0, 2}, {1, 2}]
  let N : Fin 10 → Finset (Fin 3) := ![{1, 2}, {0, 2}, {0, 1}, {2}, {1}, {0}, {0}, ∅, ∅, ∅]
  have hsub : univ.image f ⊆ restrictedSignedSumset 2 (orderedFinset a) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hB : (B i).card = 2 := by fin_cases i <;> decide
    have hN : N i ⊆ B i := by fin_cases i <;> decide
    unfold restrictedSignedSumset orderedFinset
    refine mem_image.mpr ⟨⟨(B i).image a, (N i).image a⟩,
      mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image (subset_univ _),
        (card_image_of_injective _ ha.injective).trans hB⟩,
        mem_powerset.mpr (image_subset_image hN)⟩, ?_⟩
    simp only [sum_image (fun _ _ _ _ e => ha.injective e)]
    fin_cases i <;> simp [B, N, f, sum_insert] <;> ring
  simpa [card_image_of_injective _ hf.injective] using card_le_card hsub

-- Count five initial offsets and two offsets for each index from `2` to `n - 1`.
private theorem card_signed_gap_step {n : ℕ} (hn : 3 ≤ n) (a : Fin (n + 1) → ℤ)
    (ha : StrictMono a) (hpos : 0 < a ⟨0, by omega⟩)
    (hfirst : a ⟨2, by omega⟩ - a ⟨1, by omega⟩ < 2 * a ⟨0, by omega⟩)
    (hgap : ∀ i j : Fin (n + 1), 2 ≤ i.val → i.val + 1 = j.val →
      a ⟨1, by omega⟩ - a ⟨0, by omega⟩ < 2 * (a j - a i)) :
    (restrictedSignedSumset (n - 1) (orderedFinset (a ∘ Fin.castSucc))).card + (2 * n + 1) ≤
      (restrictedSignedSumset n (orderedFinset a)).card := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let i₂ : Fin (n + 1) := ⟨2, by omega⟩
  let A := orderedFinset a
  let A' := orderedFinset (a ∘ Fin.castSucc)
  let b := a (Fin.last n)
  let T := ∑ x ∈ A, x
  let S := restrictedSignedSumset (n - 1) A'
  let X := restrictedSignedSumset n A
  let U := S.image (· + b)
  have hA : A.card = n + 1 := by simp [A, orderedFinset, card_image_of_injective _ ha.injective]
  have hA' : A'.card = (n - 1) + 1 := by
    have hi : Function.Injective (a ∘ Fin.castSucc) := ha.injective.comp (Fin.castSucc_injective n)
    simp [A', orderedFinset, card_image_of_injective _ hi, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hmem (i : Fin (n + 1)) : a i ∈ A := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hAins : A = insert b A' := by
    ext x
    simp only [A, A', b, orderedFinset, mem_image, mem_univ, true_and, mem_insert,
      Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last n, rfl⟩
      · exact ⟨i.castSucc, rfl⟩
  have hb : b ∉ A' := by
    intro hx
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    exact (Fin.castSucc_lt_last i).ne (ha.injective hi)
  have hmin (x : ℤ) (hx : x ∈ A') : a i₀ ≤ x := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ha.monotone (Fin.zero_le _)
  have hU (z : ℤ) (hz : z ∈ U) : z ∈ X ∧ -T + a i₀ + 2 * b ≤ z := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have h := signed_translate_mem_and_ge hA' hb hpos.le hmin hx
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ← hAins] at h
    exact h
  have hneg (i : Fin (n + 1)) : -T + a i ∈ X := by
    simpa using mem_signed_omit hA (hmem i) (empty_subset (A.erase (a i)))
  have hflip {i j : Fin (n + 1)} (hij : j ≠ i) : -T + a i + 2 * a j ∈ X := by
    simpa using mem_signed_omit hA (hmem i)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨ha.injective.ne hij, hmem j⟩))
  have h01 : a i₀ < a i₁ := ha (by change (0 : ℕ) < 1; decide)
  have h12 : a i₁ < a i₂ := ha (by change (1 : ℕ) < 2; decide)
  have hgap' {i j : Fin (n + 1)} (hi : 2 ≤ i.val) (hij : i < j) :
      a i₁ + 2 * a i < a i₀ + 2 * a j := by
    let k : Fin (n + 1) := ⟨i.val + 1, by have := j.isLt; exact Nat.lt_of_le_of_lt hij this⟩
    have hk : a k ≤ a j := ha.monotone hij
    have h := hgap i k hi rfl
    change a i₁ - a i₀ < 2 * (a k - a i) at h
    omega
  let f : Fin 5 → ℤ := ![a i₀, a i₁, a i₂, a i₁ + 2 * a i₀, a i₀ + 2 * a i₁]
  have hf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    change a i₂ - a i₁ < 2 * a i₀ at hfirst
    fin_cases i <;> simp [f] <;> omega
  let j (i : Fin (n - 2)) : Fin (n + 1) := ⟨i.val + 2, by have := i.isLt; omega⟩
  let omittedIndex (s : Bool) := if s then i₁ else i₀
  let g (p : Fin (n - 2) × Bool) : ℤ := a (omittedIndex p.2) + 2 * a (j p.1)
  have hjlast (i : Fin (n - 2)) : j i < Fin.last n := by
    change i.val + 2 < n
    have := i.isLt
    omega
  have hglimits (p : Fin (n - 2) × Bool) :
      a i₀ + 2 * a (j p.1) ≤ g p ∧ g p ≤ a i₁ + 2 * a (j p.1) := by
    obtain ⟨i, s⟩ := p
    cases s <;> simp [g, omittedIndex, h01.le]
  have hg : Function.Injective g := by
    have hlt (p q : Fin (n - 2) × Bool) (hpq : p.1 < q.1) : g p < g q :=
      (hglimits p).2.trans_lt ((hgap' (by simp [j]) (by
        change p.1.val + 2 < q.1.val + 2
        exact Nat.add_lt_add_right hpq 2)).trans_le (hglimits q).1)
    rintro ⟨i, s⟩ ⟨k, t⟩ he
    rcases lt_trichotomy i k with h | rfl | h
    · exact ((hlt (i, s) (k, t) h).ne he).elim
    · cases s <;> cases t <;> simp_all [g, omittedIndex, h01.ne, h01.ne']
    · exact ((hlt (k, t) (i, s) h).ne he.symm).elim
  let V := univ.image (fun i => -T + f i)
  let W := univ.image (fun p => -T + g p)
  have hV (z : ℤ) (hz : z ∈ V) : z ∈ X ∧ z ≤ -T + a i₀ + 2 * a i₁ := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    refine ⟨?_, ?_⟩
    · have hne : i₀ ≠ i₁ := ne_of_lt (by change (0 : ℕ) < 1; decide)
      fin_cases i
      · exact hneg i₀
      · exact hneg i₁
      · exact hneg i₂
      · change -T + (a i₁ + 2 * a i₀) ∈ X
        rw [← add_assoc]
        exact hflip hne
      · change -T + (a i₀ + 2 * a i₁) ∈ X
        rw [← add_assoc]
        exact hflip hne.symm
    · have h := hf.monotone (Fin.le_last i)
      change f i ≤ a i₀ + 2 * a i₁ at h
      omega
  have hW (z : ℤ) (hz : z ∈ W) :
      z ∈ X ∧ -T + a i₀ + 2 * a i₁ < z ∧ z < -T + a i₀ + 2 * b := by
    obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hz
    have hl : a i₀ + 2 * a (j i) ≤ g (i, s) := (hglimits (i, s)).1
    have hu : g (i, s) ≤ a i₁ + 2 * a (j i) := (hglimits (i, s)).2
    have h1 : a i₁ < a (j i) := ha (by change 1 < i.val + 2; omega)
    have h2 : a i₁ + 2 * a (j i) < a i₀ + 2 * b := hgap' (by simp [j]) (hjlast i)
    refine ⟨?_, by omega, by omega⟩
    have hne : j i ≠ omittedIndex s := by
      intro he
      have hv := congrArg Fin.val he
      cases s <;> simp [omittedIndex, i₀, i₁, j] at hv
    rw [show g (i, s) = a (omittedIndex s) + 2 * a (j i) from rfl, ← add_assoc]
    exact hflip hne
  have hcut : a i₁ < b := ha (by change 1 < n; omega)
  have hVW : Disjoint V W := disjoint_left.mpr fun x hx hy => ((hW x hy).2.1.not_ge (hV x hx).2)
  have hVU : Disjoint (V ∪ W) U := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := (hU x hy).2
    rcases mem_union.mp hx with hVx | hWx
    · have := (hV x hVx).2
      omega
    · exact (hW x hWx).2.2.not_ge h
  have hc := card_le_card (union_subset
    (union_subset (fun x hx => (hV x hx).1) (fun x hx => (hW x hx).1))
    (fun x hx => (hU x hx).1) : (V ∪ W) ∪ U ⊆ X)
  have hVc : V.card = 5 := by
    simp [V, card_image_of_injective _ (fun _ _ e => hf.injective (add_left_cancel e))]
  have hWc : W.card = (n - 2) * 2 := by
    simp [W, card_image_of_injective _ (fun _ _ e => hg (add_left_cancel e)), Fintype.card_prod]
  have hUc : U.card = S.card := card_image_of_injective _ (add_left_injective b)
  rw [card_union_of_disjoint hVU, card_union_of_disjoint hVW, hVc, hWc, hUc] at hc
  change S.card + (2 * n + 1) ≤ X.card
  omega

private theorem card_signed_of_gaps (h : ℕ) (hh : 2 ≤ h) (a : Fin (h + 1) → ℤ)
    (ha : StrictMono a) (hpos : 0 < a ⟨0, by omega⟩)
    (hfirst : a ⟨2, by omega⟩ - a ⟨1, by omega⟩ < 2 * a ⟨0, by omega⟩)
    (hgap : ∀ i j : Fin (h + 1), 2 ≤ i.val → i.val + 1 = j.val →
      a ⟨1, by omega⟩ - a ⟨0, by omega⟩ < 2 * (a j - a i)) :
    (h + 1) ^ 2 + 1 ≤ (restrictedSignedSumset h (orderedFinset a)).card := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hb : 2 ≤ h
    · have hp := ih hb (a ∘ Fin.castSucc) (ha.comp Fin.strictMono_castSucc) hpos hfirst
        (fun i j hi hij => hgap i.castSucc j.castSucc hi hij)
      have hs := card_signed_gap_step (show 3 ≤ h + 1 by omega) a ha hpos hfirst hgap
      rw [Nat.add_sub_cancel] at hs
      calc
        (h + 1 + 1) ^ 2 + 1 = ((h + 1) ^ 2 + 1) + (2 * (h + 1) + 1) := by ring
        _ ≤ _ := (Nat.add_le_add_right hp _).trans hs
    · have he : h = 1 := by omega
      subst h
      exact card_signed_pairs_of_first_gap a ha hfirst

/-- **Restricted signed sumsets under gap conditions.** Let $h \ge 3$ and let
$a_1 < a_2 < \dots < a_{h+1}$ be positive integers such that $a_3 - a_2 < 2a_1$ and
$a_2 - a_1 < 2(a_i - a_{i-1})$ for every $i$ with $4 \le i \le h + 1$. Write
$h^{\wedge}_{\pm} A$ for the restricted signed $h$-fold sumset of $A = \{a_1, \dots, a_{h+1}\}$.
Then $|h^{\wedge}_{\pm} A| \ge (h+1)^2 + 1$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 8. -/
public theorem card_restrictedSignedSumset_ge_of_gap_conditions
    (h : ℕ) (hh : 3 ≤ h) (a : Fin (h + 1) → ℤ) (ha : StrictMono a)
    (hfirst : a ⟨2, by omega⟩ - a ⟨1, by omega⟩ < 2 * a ⟨0, by omega⟩)
    (hgaps : ∀ i : Fin (h - 2),
      a ⟨1, by omega⟩ - a ⟨0, by omega⟩ <
        2 * (a ⟨i + 3, by omega⟩ - a ⟨i + 2, by omega⟩)) :
    ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) ≥
      ((h + 1 : ℕ) : ℤ) ^ 2 + 1 := by
  -- Since `a₂ < a₃`, the first gap condition forces `0 < a₁`.
  have h12 : a ⟨1, by omega⟩ < a ⟨2, by omega⟩ := ha (Fin.mk_lt_mk.mpr (by omega))
  have hpos : 0 < a ⟨0, by omega⟩ := by omega
  have hc := card_signed_of_gaps h (by omega) a ha hpos hfirst (fun i j hi hij => by
    let k : Fin (h - 2) := ⟨i.val - 2, by have := j.isLt; omega⟩
    have ei : (⟨k.val + 2, by have := k.isLt; omega⟩ : Fin (h + 1)) = i := Fin.ext (by
      dsimp [k]; omega)
    have ej : (⟨k.val + 3, by have := k.isLt; omega⟩ : Fin (h + 1)) = j := Fin.ext (by
      dsimp [k]; omega)
    simpa only [ei, ej] using hgaps k)
  exact_mod_cast hc

end MetaMathlibExt
