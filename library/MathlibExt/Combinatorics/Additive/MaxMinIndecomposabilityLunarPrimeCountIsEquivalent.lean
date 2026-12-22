/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposability
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic count of lunar primes

`MetaMathlibExt.lunar_prime_count_isEquivalent` gives the asymptotic count of base-`b`
lunar primes of a given length.

## References

* Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
  Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7, Corollary 12.
-/

namespace MetaMathlibExt

@[expose] public section

open Pointwise Filter Topology

section Helpers

private theorem le_product {f g : ℕ → ℕ} {i j a : ℕ}
    (hf : a ≤ f i) (hg : a ≤ g j) : a ≤ maxMinMul f g (i + j) :=
  (le_min hf hg).trans (Finset.le_sup
    (f := fun p : ℕ × ℕ => min (f p.1) (g p.2)) (b := (i, j))
    (Finset.mem_antidiagonal.mpr rfl))

private theorem product_ge_iff {f g : ℕ → ℕ} {k a : ℕ} :
    a ≤ maxMinMul f g k ↔ ∃ i j : ℕ, i + j = k ∧ a ≤ f i ∧ a ≤ g j := by
  constructor
  · intro hk
    have hne : (Finset.antidiagonal k).Nonempty := ⟨(0, k), by simp⟩
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hne
      (fun p : ℕ × ℕ => min (f p.1) (g p.2))
    rw [maxMinMul, he, le_min_iff] at hk
    exact ⟨p.1, p.2, Finset.mem_antidiagonal.mp hp, hk.1, hk.2⟩
  · rintro ⟨i, j, rfl, hf, hg⟩
    exact le_product hf hg

private theorem product_comm (f g : ℕ → ℕ) : maxMinMul f g = maxMinMul g f := by
  funext k
  apply le_antisymm
  · obtain ⟨i, j, e, hi, hj⟩ := product_ge_iff.mp (le_refl (maxMinMul f g k))
    simpa [add_comm j i, e] using le_product hj hi
  · obtain ⟨i, j, e, hi, hj⟩ := product_ge_iff.mp (le_refl (maxMinMul g f k))
    simpa [add_comm j i, e] using le_product hj hi

private theorem factor_digitSeq {m b : ℕ} {a : Fin m → Fin b} {f g : ℕ → ℕ}
    (hb : ∀ i, f i < b) (hg : 0 < g 0) (e : maxMinMul f g = digitSeq a) :
    digitSeq (fun i : Fin m => ⟨f i, hb i⟩) = f := by
  funext i
  by_cases hi : i < m
  · simp [digitSeq, hi]
  · have hf : f i = 0 := by
      by_contra! hn
      have hp := le_product (a := 1) (i := i) (j := 0) (f := f) (g := g)
        (by omega) (by omega)
      rw [add_zero, e, digitSeq_of_le a (by omega)] at hp
      omega
    simp [digitSeq, hi, hf]

private theorem prime_constant_ne_zero {m b : ℕ} (hb : 2 ≤ b) {a : Fin m → Fin b}
    (hp : IsLunarPrime b (digitSeq a)) {k : ℕ} (hk : 1 < k)
    (hlead : digitSeq a k ≠ 0) : digitSeq a 0 ≠ 0 := by
  intro hz
  let f : ℕ → ℕ := fun i => if i = 1 then b - 1 else 0
  let g : ℕ → ℕ := fun i => digitSeq a (i + 1)
  have hf : ∀ i, f i < b := by
    intro i
    dsimp [f]
    split <;> omega
  have hg : ∀ i, g i < b := by
    intro i
    by_cases hi : i + 1 < m
    · simp [g, digitSeq, hi]
    · simp [g, digitSeq, hi]
      omega
  have e : maxMinMul f g = digitSeq a := by
    funext k
    cases k with
    | zero => simp [maxMinMul_zero, f, hz]
    | succ k =>
      apply le_antisymm
      · apply Finset.sup_le
        intro p hp
        by_cases h : p.1 = 1
        · have hs := Finset.mem_antidiagonal.mp hp
          have hj : p.2 = k := by omega
          simp [f, h, g, hj]
        · simp [f, h]
      · have hk : digitSeq a (k + 1) ≤ b - 1 := by
          have := hg k
          change digitSeq a (k + 1) < b at this
          omega
        simpa [f, g, Nat.add_comm 1 k] using
          le_product (i := 1) (j := k) (f := f) (g := g) hk le_rfl
  rcases hp f g hf hg e with h | h
  · have hn := congrFun h 0
    simp [f, lunarUnit] at hn
    omega
  · apply hlead
    have he := congrFun h (k - 1)
    change digitSeq a (k - 1 + 1) = lunarUnit b (k - 1) at he
    rwa [Nat.sub_add_cancel (by omega), lunarUnit, ite_eq_right (by omega)] at he


private def supportAt {m b : ℕ} (a : ℕ) (f : Fin m → Fin b) : Finset ℕ :=
  (Finset.range m).filter fun j => a ≤ digitSeq f j

private theorem mem_supportAt {m b a j : ℕ} {f : Fin m → Fin b} (ha : 0 < a) :
    j ∈ supportAt a f ↔ a ≤ digitSeq f j := by
  simp only [supportAt, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hj
  rw [digitSeq_of_le f hj] at h
  omega

private theorem supportAt_card {b n : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) :
    (supportAt a f).card = lunarLevelCount a f := by
  have e : supportAt a f =
      (Finset.univ.filter fun i : Fin (n + 1) => a ≤ (f i : ℕ)).map
        ⟨Fin.val, Fin.val_injective⟩ := by
    ext j
    simp only [supportAt, Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨⟨j, hj⟩, by simpa [digitSeq, hj] using h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, by simpa [digitSeq, i.isLt] using hi⟩
  rw [e, Finset.card_map, lunarLevelCount]

-- The single middle-level digit of this factor must serve both endpoint windows.
private theorem sparseFactor {b n v : ℕ} (hb : 2 ≤ b) {f g h : Fin (n + 1) → Fin b}
    (e : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h)
    (hsmall : lunarLevelCount (b / 2) f < 2)
    {i j : ℕ} (hi : i < v) (hj : n + 1 ≤ j + v)
    (hi' : b / 2 ≤ digitSeq h i) (hj' : b / 2 ≤ digitSeq h j) :
    ∀ k : ℕ, 2 * v ≤ k → digitSeq f k = 0 := by
  have ha : 0 < b / 2 := by omega
  rw [← e] at hi' hj'
  obtain ⟨p, q, hpq, hp, _⟩ := product_ge_iff.mp hi'
  obtain ⟨r, s, hrs, hr, hs⟩ := product_ge_iff.mp hj'
  have hpr : p = r := by
    by_contra hne
    have hsub : {p, r} ⊆ supportAt (b / 2) f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_supportAt ha).mpr hp
      · exact (mem_supportAt ha).mpr hr
    have hc := Finset.card_le_card hsub
    rw [supportAt_card] at hc
    simp [hne] at hc
    omega
  intro k hk
  by_contra! hn
  have hs' := le_product (a := 1) (i := k) (j := s) (f := digitSeq f) (g := digitSeq g)
    (by omega) (by omega)
  rw [e, digitSeq_of_le h (by omega)] at hs'
  omega

private def smallShiftSet (b n v : ℕ) (d : ℝ) : Set (Fin (n + 1) → Fin b) :=
  {h | ∃ k : ℕ, 0 < k ∧ k ≤ v ∧ ∃ B : Finset ℕ,
    B ⊆ supportAt 1 h ∧ B.image (· + k) ⊆ supportAt 1 h ∧
      ((supportAt 1 h).card : ℝ) ≤ B.card + (v : ℝ) + d}

private theorem mem_smallShiftSet {b n v : ℕ} (hb : 2 ≤ b) {d : ℝ}
    {f g h : Fin (n + 1) → Fin b} (e : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h)
    (hH : h ∉ lunarHoeffdingExtremalSet b n d) (hf : 0 < digitSeq f 0)
    {k : ℕ} (hk : 0 < k) (hk' : 0 < digitSeq f k) (hv : ∀ t ≥ v, digitSeq f t = 0) :
    h ∈ smallShiftSet b n v d := by
  refine ⟨k, hk, ?_, supportAt 1 g, ?_, ?_, ?_⟩
  · by_contra! hn
    exact (Nat.ne_of_gt hk') (hv k (by omega))
  · intro t ht
    have hp := le_product (i := 0) (j := t) (f := digitSeq f)
      (by omega : 1 ≤ digitSeq f 0) ((mem_supportAt Nat.one_pos).mp ht)
    rwa [zero_add, e, ← mem_supportAt Nat.one_pos] at hp
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    have hp := le_product (i := k) (j := j) (f := digitSeq f)
      (by omega : 1 ≤ digitSeq f k) ((mem_supportAt Nat.one_pos).mp hj)
    rw [e, add_comm k j] at hp
    exact (mem_supportAt Nat.one_pos).mpr hp
  · have hc : (supportAt 1 f).card ≤ v := by
      rw [← Finset.card_range v]
      apply Finset.card_le_card
      intro t ht
      have hl := (mem_supportAt Nat.one_pos).mp ht
      exact Finset.mem_range.mpr (by by_contra! he; have := hv t he; omega)
    have hbound := lunarLevelCount_le_of_not_mem_lunarHoeffdingExtremalSet e hH
      (i := 1) le_rfl (by omega)
    simp only [supportAt_card] at hc ⊢
    have hcf : (lunarLevelCount 1 f : ℝ) ≤ v := Nat.cast_le.mpr hc
    linarith

private def sparseCode {m q : ℕ} (E : Finset ℕ) (hE : E ⊆ Finset.range m) :
    Fin q → Fin (m + 1) :=
  fun i => if hi : i.val < E.card then
    ⟨E.orderEmbOfFin rfl ⟨i, hi⟩,
      Nat.lt_succ_of_lt (Finset.mem_range.mp (hE (E.orderEmbOfFin_mem rfl ⟨i, hi⟩)))⟩
  else ⟨m, Nat.lt_succ_self _⟩

private theorem mem_sparseCode {m q : ℕ} (E : Finset ℕ) (hE : E ⊆ Finset.range m)
    (hc : E.card ≤ q) (t : ℕ) :
    t ∈ E ↔ t < m ∧ ∃ i : Fin q, (sparseCode E hE i : ℕ) = t := by
  constructor
  · intro ht
    have hmem : t ∈ Set.range (E.orderEmbOfFin (k := E.card) rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨Finset.mem_range.mp (hE ht), ⟨⟨i, i.isLt.trans_le hc⟩, by
      simp [sparseCode, i.isLt]⟩⟩
  · rintro ⟨ht, i, hi⟩
    by_cases hsmall : i.val < E.card
    · rw [sparseCode, dite_eq_left hsmall] at hi
      exact hi ▸ E.orderEmbOfFin_mem rfl ⟨i, hsmall⟩
    · simp [sparseCode, hsmall] at hi
      omega

-- The two exception sets recover the support from left to right along each residue class.
private theorem support_reconstruct {A B : Finset ℕ} {k t : ℕ} (hB : B ⊆ A)
    (hshift : B.image (· + k) ⊆ A) :
    t ∈ A ↔ t ∈ A \ B.image (· + k) ∨
      ∃ j : ℕ, j + k = t ∧ j ∈ A ∧ j ∉ A \ B := by
  constructor
  · intro ht
    by_cases hm : t ∈ B.image (· + k)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      exact Or.inr ⟨j, rfl, hB hj, by simp [hj]⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨ht, hm⟩)
  · rintro (he | ⟨j, rfl, hj, he⟩)
    · exact (Finset.mem_sdiff.mp he).1
    · have hb : j ∈ B := by by_contra h; exact he (Finset.mem_sdiff.mpr ⟨hj, h⟩)
      exact hshift (Finset.mem_image_of_mem _ hb)

private theorem smallShiftSet_card {b n v : ℕ} (hb : 2 ≤ b) {d : ℝ} :
    (smallShiftSet b n v d).ncard ≤
      (v + 1) * ((n + 2) ^ (v + ⌊d⌋₊) * ((n + 2) ^ (v + ⌊d⌋₊) * (b - 1) ^ (n + 1))) := by
  classical
  let X := smallShiftSet b n v d
  let q := v + ⌊d⌋₊
  choose k hk hk' B hB hshift hcard using fun h : X => h.property
  let A (h : X) := supportAt 1 h.val
  let E (h : X) := A h \ B h
  let F (h : X) := A h \ (B h).image (· + k h)
  have hE (h : X) : E h ⊆ Finset.range (n + 1) :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hF (h : X) : F h ⊆ Finset.range (n + 1) :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hEc (h : X) : (E h).card ≤ q := by
    have hc := hcard h
    have hs := Finset.card_le_card (hB h)
    have he : ((E h).card : ℝ) ≤ (v : ℝ) + d := by
      change (((A h \ B h).card : ℕ) : ℝ) ≤ (v : ℝ) + d
      rw [Finset.card_sdiff_of_subset (hB h), Nat.cast_sub hs]
      linarith
    have hfloor := Nat.lt_floor_add_one d
    have hlt : ((E h).card : ℝ) < ((q + 1 : ℕ) : ℝ) := by
      dsimp [q]
      push_cast
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hFc (h : X) : (F h).card ≤ q := by
    have e : ((B h).image (· + k h)).card = (B h).card :=
      Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)
    have hh := hEc h
    change (A h \ B h).card ≤ q at hh
    rwa [Finset.card_sdiff_of_subset (hB h), ← e,
      ← Finset.card_sdiff_of_subset (hshift h)] at hh
  let encode (h : X) : Fin (v + 1) × (Fin q → Fin (n + 2)) ×
      (Fin q → Fin (n + 2)) × (Fin (n + 1) → Fin (b - 1)) :=
    (⟨k h, Nat.lt_succ_of_le (hk' h)⟩, sparseCode (E h) (hE h), sparseCode (F h) (hF h),
      fun i => ⟨(h.val i : ℕ) - 1, by have := (h.val i).isLt; omega⟩)
  have hinj : Function.Injective encode := by
    intro x y e
    have ek : k x = k y := congrArg (fun z => z.1.val) e
    have ee : E x = E y := by
      ext t
      have he : sparseCode (q := q) (E x) (hE x) = sparseCode (E y) (hE y) :=
        congrArg (fun z => z.2.1) e
      rw [mem_sparseCode _ (hE x) (hEc x), mem_sparseCode _ (hE y) (hEc y),
        he]
    have ef : F x = F y := by
      ext t
      have he : sparseCode (q := q) (F x) (hF x) = sparseCode (F y) (hF y) :=
        congrArg (fun z => z.2.2.1) e
      rw [mem_sparseCode _ (hF x) (hFc x), mem_sparseCode _ (hF y) (hFc y),
        he]
    have ea (t : ℕ) : t ∈ A x ↔ t ∈ A y := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rw [support_reconstruct (hB x) (hshift x), support_reconstruct (hB y) (hshift y)]
        change t ∈ F x ∨ (∃ j, j + k x = t ∧ j ∈ A x ∧ j ∉ E x) ↔
          t ∈ F y ∨ (∃ j, j + k y = t ∧ j ∈ A y ∧ j ∉ E y)
        rw [ef, ek, ee]
        apply or_congr_right
        constructor <;> rintro ⟨j, rfl, hj, he⟩
        · exact ⟨j, rfl, (ih j (by have := hk y; omega)).mp hj, he⟩
        · exact ⟨j, rfl, (ih j (by have := hk y; omega)).mpr hj, he⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    have ed := congrArg (fun z => (z.2.2.2 i).val) e
    change (x.val i : ℕ) - 1 = (y.val i : ℕ) - 1 at ed
    have hp := ea i.val
    simp only [A, mem_supportAt Nat.one_pos, digitSeq, dite_eq_left i.isLt] at hp
    change 1 ≤ (x.val i : ℕ) ↔ 1 ≤ (y.val i : ℕ) at hp
    change (x.val i : ℕ) = (y.val i : ℕ)
    omega
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
  simpa [X, q] using hc


private theorem digitBox_card {m b : ℕ} (l w : Fin m → ℕ) (hb : ∀ i, l i + w i ≤ b) :
    {f : Fin m → Fin b | ∀ i, l i ≤ (f i : ℕ) ∧ (f i : ℕ) < l i + w i}.ncard =
      ∏ i, w i := by
  classical
  let X := {f : Fin m → Fin b | ∀ i, l i ≤ (f i : ℕ) ∧ (f i : ℕ) < l i + w i}
  let e : X ≃ ((i : Fin m) → Fin (w i)) :=
    { toFun := fun f i => ⟨(f.val i : ℕ) - l i, by
        have hlo := (f.property i).1
        have hhi := (f.property i).2
        omega⟩
      invFun := fun f => ⟨fun i => ⟨l i + (f i : ℕ), by have := (f i).isLt; have := hb i; omega⟩,
        fun i => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (f i).isLt _⟩⟩
      left_inv := fun f => Subtype.ext (funext fun i => Fin.ext (by
        have := (f.property i).1
        change l i + ((f.val i : ℕ) - l i) = f.val i
        omega))
      right_inv := fun f => funext fun i => Fin.ext (by simp) }
  have h := Nat.card_congr e
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_pi] at h
  simpa only [Fintype.card_fin] using h

private def endpointSet (b m : ℕ) : Set (Fin m → Fin b) :=
  {f | digitSeq f 0 ≠ 0 ∧ digitSeq f (m - 1) ≠ 0}

private def primeSet (b m : ℕ) : Set (Fin m → Fin b) :=
  {f | digitSeq f (m - 1) ≠ 0 ∧ IsLunarPrime b (digitSeq f)}

private theorem endpointSet_card {b n : ℕ} (hb : 2 ≤ b) :
    (endpointSet b (n + 2)).ncard = (b - 1) ^ 2 * b ^ n := by
  classical
  let l (i : Fin (n + 2)) := if i.val = 0 ∨ i.val = n + 1 then 1 else 0
  let w (i : Fin (n + 2)) := b - l i
  have hlw (i : Fin (n + 2)) : l i + w i = b := by dsimp [w, l]; split <;> omega
  have e : endpointSet b (n + 2) =
      {f | ∀ i, l i ≤ (f i : ℕ) ∧ (f i : ℕ) < l i + w i} := by
    ext f
    have hn : n + 2 - 1 = n + 1 := by omega
    simp only [endpointSet, Set.mem_ofPred_eq, hn, hlw, digitSeq,
      dite_eq_left (by omega : 0 < n + 2), dite_eq_left (Nat.lt_succ_self (n + 1))]
    constructor
    · rintro ⟨h₀, h₁⟩ i
      refine ⟨?_, (f i).isLt⟩
      dsimp [l]
      split
      · rename_i hi
        rcases hi with hi | hi
        · have h : i = 0 := Fin.ext hi
          subst i
          exact Nat.one_le_iff_ne_zero.mpr h₀
        · have h : i = Fin.last (n + 1) := Fin.ext hi
          subst i
          exact Nat.one_le_iff_ne_zero.mpr h₁
      · omega
    · intro h
      have h₀ := (h (0 : Fin (n + 2))).1
      have h₁ := (h (Fin.last (n + 1))).1
      have h₀' : 1 ≤ (f 0 : ℕ) := by simpa [l] using h₀
      have h₁' : 1 ≤ (f (Fin.last (n + 1)) : ℕ) := by simpa [l] using h₁
      exact ⟨Nat.ne_of_gt h₀', Nat.ne_of_gt h₁'⟩
  rw [e, digitBox_card l w (fun i => (hlw i).le), Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hval (i : Fin n) : w i.castSucc.succ = b := by
    have hi₁ : i.val ≠ n := by have := i.isLt; omega
    simp [w, l, hi₁]
  simp only [hval, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlast : w (Fin.last n).succ = b - 1 := by simp [w, l]
  rw [hlast]
  simp [w, l]
  ring

private def firstLow (b m v : ℕ) : Set (Fin m → Fin b) :=
  {f | ∀ i : Fin m, i.val < v → (f i : ℕ) < b / 2}

private def lastLow (b m v : ℕ) : Set (Fin m → Fin b) :=
  {f | ∀ i : Fin m, m ≤ i.val + v → (f i : ℕ) < b / 2}

private theorem firstLow_card {b m v : ℕ} (hv : v ≤ m) :
    (firstLow b m v).ncard = (b / 2) ^ v * b ^ (m - v) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hv
  let w (i : Fin (v + r)) := if i.val < v then b / 2 else b
  have hwb (i : Fin (v + r)) : w i ≤ b := by dsimp [w]; split <;> omega
  have e : firstLow b (v + r) v = {f | ∀ i, 0 ≤ (f i : ℕ) ∧ (f i : ℕ) < 0 + w i} := by
    ext f
    simp only [firstLow, Set.mem_ofPred_eq, zero_le, true_and, zero_add]
    constructor
    · intro h i
      by_cases hi : i.val < v
      · simpa [w, hi] using h i hi
      · simp [w, hi]
    · intro h i hi
      simpa [w, hi] using h i
  rw [e, digitBox_card (fun _ => 0) w (by simpa using hwb), Fin.prod_univ_add]
  simp [w, Fin.val_castAdd, Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right v _)]

private theorem lastLow_card {b m v : ℕ} (hv : v ≤ m) :
    (lastLow b m v).ncard = (b / 2) ^ v * b ^ (m - v) := by
  let reverse (f : Fin m → Fin b) : Fin m → Fin b := fun i => f i.rev
  have he (i : Fin m) : i.val < v ↔ m ≤ i.rev.val + v := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  let e : lastLow b m v ≃ firstLow b m v :=
    { toFun := fun f => ⟨reverse f, fun i hi => f.property i.rev ((he i).mp hi)⟩
      invFun := fun f => ⟨reverse f, fun i hi => f.property i.rev (by
        apply (he i.rev).mpr
        simpa using hi)⟩
      left_inv := fun f => Subtype.ext (funext fun i => by simp [reverse])
      right_inv := fun f => Subtype.ext (funext fun i => by simp [reverse]) }
  have h := Nat.card_congr e
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, firstLow_card hv] at h
  exact h

private def noMax (b m : ℕ) : Set (Fin m → Fin b) := {f | ∀ i, (f i : ℕ) < b - 1}

private theorem noMax_card (b m : ℕ) : (noMax b m).ncard = (b - 1) ^ m := by
  simpa [noMax] using digitBox_card (b := b) (m := m) (fun _ => 0) (fun _ => b - 1)
    (fun _ => by omega)

private theorem nonunit_has_pos {b : ℕ} (hb : 2 ≤ b) {f : ℕ → ℕ}
    (hf : f ≠ lunarUnit b) {i : ℕ} (hi : f i = b - 1) : ∃ k : ℕ, 0 < k ∧ 0 < f k := by
  by_contra! h
  apply hf
  have hi₀ : i = 0 := by
    by_contra hne
    have := h i (Nat.pos_of_ne_zero hne)
    omega
  subst i
  funext k
  by_cases hk : k = 0
  · simpa [hk, lunarUnit] using hi
  · simp [lunarUnit, hk, Nat.eq_zero_of_le_zero (h k (Nat.pos_of_ne_zero hk))]

private def exceptions (b n v : ℕ) (d : ℝ) : Set (Fin (n + 1) → Fin b) :=
  lunarHoeffdingExtremalSet b n d ∪
    ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d) ∪
      (smallShiftSet b n (2 * v) d ∪
        (firstLow b (n + 1) v ∪ (lastLow b (n + 1) v ∪ noMax b (n + 1)))))

private theorem diff_subset_exceptions {b n v : ℕ} (hb : 2 ≤ b) (d : ℝ) :
    endpointSet b (n + 1) \ primeSet b (n + 1) ⊆ exceptions b n v d := by
  classical
  intro h hh
  by_contra hex
  simp only [exceptions, Set.mem_union, Set.mem_sdiff, not_or] at hex
  obtain ⟨hH, hD, hS, hfirst, hlast, hmax⟩ := hex
  have he : digitSeq h 0 ≠ 0 := hh.1.1
  apply hh.2
  refine ⟨hh.1.2, ?_⟩
  intro f g hf hg e
  have hconst : min (f 0) (g 0) ≠ 0 := by rwa [← maxMinMul_zero, e]
  have hf₀ : 0 < f 0 := by by_contra! hn; exact hconst (by simp [Nat.eq_zero_of_le_zero hn])
  have hg₀ : 0 < g 0 := by by_contra! hn; exact hconst (by simp [Nat.eq_zero_of_le_zero hn])
  by_contra! hn
  change ¬ (∀ i, (h i : ℕ) < b - 1) at hmax
  push Not at hmax
  obtain ⟨x, hx⟩ := hmax
  have htop : b - 1 ≤ maxMinMul f g x := by simpa [e, digitSeq, x.isLt] using hx
  obtain ⟨i, j, _, hi, hj⟩ := product_ge_iff.mp htop
  obtain ⟨p, hp, hp'⟩ := nonunit_has_pos hb hn.1 (i := i) (by have := hf i; omega)
  obtain ⟨q, hq, hq'⟩ := nonunit_has_pos hb hn.2 (i := j) (by have := hg j; omega)
  let F (i : Fin (n + 1)) : Fin b := ⟨f i, hf i⟩
  let G (i : Fin (n + 1)) : Fin b := ⟨g i, hg i⟩
  have eF : digitSeq F = f := factor_digitSeq hf hg₀ e
  have eG : digitSeq G = g := factor_digitSeq hg hf₀ ((product_comm g f).trans e)
  have ep : maxMinMul (digitSeq F) (digitSeq G) = digitSeq h := by rwa [eF, eG]
  have eq : maxMinMul (digitSeq G) (digitSeq F) = digitSeq h := (product_comm _ _).trans ep
  change ¬ (∀ i : Fin (n + 1), i.val < v → (h i : ℕ) < b / 2) at hfirst
  change ¬ (∀ i : Fin (n + 1), n + 1 ≤ i.val + v → (h i : ℕ) < b / 2) at hlast
  push Not at hfirst hlast
  obtain ⟨a, ha, ha'⟩ := hfirst
  obtain ⟨c, hc, hc'⟩ := hlast
  have ha'' : b / 2 ≤ digitSeq h a := by simpa [digitSeq, a.isLt] using ha'
  have hc'' : b / 2 ≤ digitSeq h c := by simpa [digitSeq, c.isLt] using hc'
  by_cases hF : 2 ≤ lunarLevelCount (b / 2) F
  · by_cases hG : 2 ≤ lunarLevelCount (b / 2) G
    · exact hD ⟨⟨F, G, hF, hG, ep⟩, hH⟩
    · exact hS (mem_smallShiftSet hb eq hH (eG.symm ▸ hg₀) hq (eG.symm ▸ hq')
        (sparseFactor hb eq (by omega) ha hc ha'' hc''))
  · exact hS (mem_smallShiftSet hb ep hH (eF.symm ▸ hf₀) hp (eF.symm ▸ hp')
      (sparseFactor hb ep (by omega) ha hc ha'' hc''))


private def scale (n : ℕ) : ℝ := (n : ℝ) + 2

-- This slack grows faster than the square root and is sublinear even after multiplying by log n.
private noncomputable def slack (n : ℕ) : ℝ := scale n ^ (3 / 4 : ℝ)

private theorem scale_tendsto : Tendsto scale atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  simp [scale]

private theorem slack_pos (n : ℕ) : 0 < slack n := by
  unfold slack scale
  positivity

private theorem hoeffding_decay :
    Tendsto (fun n => scale n ^ 2 * Real.exp (-slack n ^ 2 / (4 * scale n))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp scale_tendsto
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1 / 4) (by norm_num)).comp ht).congr
    (fun n => ?_)
  have hx : 0 < scale n := by unfold scale; positivity
  have h₁ : (scale n ^ (1 / 2 : ℝ)) ^ (4 : ℝ) = scale n ^ 2 := by
    rw [← Real.rpow_mul hx.le, show (1 / 2 : ℝ) * 4 = 2 by norm_num, Real.rpow_two]
  have h₂ : slack n ^ 2 = scale n ^ (1 / 2 : ℝ) * scale n := by
    calc
      _ = scale n ^ ((3 / 4 : ℝ) * 2) := by
        rw [slack, Real.rpow_mul hx.le, Real.rpow_two]
      _ = scale n ^ (1 / 2 : ℝ) * scale n := by
        rw [show (3 / 4 : ℝ) * 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
  change (scale n ^ (1 / 2 : ℝ)) ^ (4 : ℝ) *
      Real.exp (-(1 / 4) * scale n ^ (1 / 2 : ℝ)) = _
  rw [h₁, h₂]
  congr 1
  congr 1
  field_simp

private theorem subexponential_decay {K L C c : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hc : 0 < c) :
    Tendsto (fun n => scale n ^ (K * slack n + L) * Real.exp (C * slack n - c * scale n))
      atTop (𝓝 0) := by
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).def
        (by norm_num : 0 < (1 : ℝ))] with x hx h
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using h
  have hbig : ∀ᶠ x : ℝ in atTop, (K + L + C) / (c / 2) ≤ x ^ (1 / 8 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).eventually
      (eventually_ge_atTop _)
  have hdom : ∀ᶠ n in atTop,
      scale n ^ (K * slack n + L) * Real.exp (C * slack n - c * scale n) ≤
        Real.exp (-(c / 2) * scale n) := by
    filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
      scale_tendsto.eventually hsmall, scale_tendsto.eventually hbig] with n hn hlog hge
    let x := scale n
    let y := x ^ (1 / 8 : ℝ)
    let d := slack n
    have hx : 0 < x := by dsimp [x]; linarith
    have hy : 1 ≤ y := Real.one_le_rpow hn (by norm_num)
    have hd : 1 ≤ d := Real.one_le_rpow hn (by norm_num)
    have hxy : d * y * y = x := by
      dsimp [d, y, slack, x]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num
      rfl
    have hc' : 0 < c / 2 := by linarith
    have hterm : (K * d + L) * Real.log x + C * d ≤ (c / 2) * x := calc
      _ ≤ (K * d + L) * y + C * d :=
        add_le_add (mul_le_mul_of_nonneg_left hlog
          (add_nonneg (mul_nonneg hK (le_trans zero_le_one hd)) hL)) le_rfl
      _ ≤ (K * d + L * d) * y + C * d * y := by
        have hLd : L ≤ L * d := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hL
        have hCy : C * d ≤ C * d * y := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hy
            (mul_nonneg hC (le_trans zero_le_one hd))
        exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hLd)
          (le_trans zero_le_one hy)) hCy
      _ = (K + L + C) * (d * y) := by ring
      _ ≤ ((c / 2) * y) * (d * y) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀' hc').mp hge
      _ = (c / 2) * x := by rw [← hxy]; ring
    change x ^ (K * d + L) * Real.exp (C * d - c * x) ≤ _
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [show Real.log x * (K * d + L) = (K * d + L) * Real.log x by ring]
  have ht : Tendsto (fun n => Real.exp (-(c / 2) * scale n)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ => Real.exp (-(c / 2) * x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c / 2) (by linarith)
    exact ht'.comp scale_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => mul_nonneg
      (Real.rpow_nonneg (by unfold scale; positivity) _) (Real.exp_pos _).le) hdom

private theorem ncard_exceptions_le (b n v : ℕ) (d : ℝ) :
    (exceptions b n v d).ncard ≤
      (lunarHoeffdingExtremalSet b n d).ncard +
        (lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d).ncard +
        (smallShiftSet b n (2 * v) d).ncard +
        (firstLow b (n + 1) v).ncard + (lastLow b (n + 1) v).ncard + (noMax b (n + 1)).ncard := by
  unfold exceptions
  have h₁ := Set.ncard_union_le (lastLow b (n + 1) v) (noMax b (n + 1))
  have h₂ := Set.ncard_union_le (firstLow b (n + 1) v)
    (lastLow b (n + 1) v ∪ noMax b (n + 1))
  have h₃ := Set.ncard_union_le (smallShiftSet b n (2 * v) d)
    (firstLow b (n + 1) v ∪ (lastLow b (n + 1) v ∪ noMax b (n + 1)))
  have h₄ := Set.ncard_union_le (lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d)
    (smallShiftSet b n (2 * v) d ∪
      (firstLow b (n + 1) v ∪ (lastLow b (n + 1) v ∪ noMax b (n + 1))))
  have h₅ := Set.ncard_union_le (lunarHoeffdingExtremalSet b n d)
    ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d) ∪
      (smallShiftSet b n (2 * v) d ∪
        (firstLow b (n + 1) v ∪ (lastLow b (n + 1) v ∪ noMax b (n + 1)))))
  omega

private theorem window_ratio {b n v : ℕ} (hb : 0 < b) (hv : v ≤ n + 1) :
    (((b / 2 : ℕ) : ℝ) ^ v * (b : ℝ) ^ (n + 1 - v)) / (b : ℝ) ^ (n + 1) =
      (((b / 2 : ℕ) : ℝ) / b) ^ v := by
  have hbn : (b : ℝ) ^ (n + 1 - v) ≠ 0 := by positivity
  have he : n + 1 = v + (n + 1 - v) := by omega
  conv_lhs => enter [2, 2]; rw [he]
  rw [pow_add, div_pow, mul_div_mul_right _ _ hbn]

private theorem loss_tendsto {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ =>
      ((endpointSet b (n + 1) \ primeSet b (n + 1)).ncard : ℝ) / (b : ℝ) ^ (n + 1))
      atTop (𝓝 0) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) ≤ b := by linarith
  have hb₀ : (0 : ℝ) < b := by linarith
  let q : ℝ := ((b : ℝ) - 1) / b
  let r : ℝ := ((b / 2 : ℕ) : ℝ) / b
  have hq₀ : 0 < q := div_pos (by linarith) hb₀
  have hq₁ : q < 1 := (div_lt_one hb₀).mpr (by linarith)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    apply (div_lt_one hb₀).mpr
    exact_mod_cast (show b / 2 < b by omega)
  have hlogq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, hC, hH⟩ := lunarHoeffdingExtremalSet_ncard_le hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hwindow := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  have hw : ∀ᶠ v : ℕ in atTop, 2 * r ^ v < ε / 2 := by
    apply hwindow.eventually_lt_const
    simpa using (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨v, hv⟩ := hw.exists
  let H (n : ℕ) := C * (scale n ^ 2 * Real.exp (-slack n ^ 2 / (4 * scale n)))
  let D (n : ℕ) := Real.exp (2 * Real.log 2 / 3) *
    (scale n ^ (2 * slack n + 4) *
      Real.exp ((Real.log 2 / 2) * slack n - (Real.log 2 / 3) * scale n))
  let S (n : ℕ) := ((2 * (v : ℝ) + 1) * Real.exp (-Real.log q)) *
    (scale n ^ (2 * slack n + 4 * (v : ℝ)) * Real.exp (-(-Real.log q) * scale n))
  have htH : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (tendsto_const_nhds (x := C)).mul hoeffding_decay
  have htD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (tendsto_const_nhds (x := Real.exp (2 * Real.log 2 / 3))).mul
      (subexponential_decay (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num : 0 ≤ (4 : ℝ))
        (div_nonneg hlog2.le (by norm_num : (0 : ℝ) ≤ 2))
        (div_pos hlog2 (by norm_num : (0 : ℝ) < 3)))
  have htS : Tendsto S atTop (𝓝 0) := by
    simpa [S] using
      (tendsto_const_nhds (x := (2 * (v : ℝ) + 1) * Real.exp (-Real.log q))).mul
      (subexponential_decay (by norm_num : 0 ≤ (2 : ℝ)) (by positivity : 0 ≤ 4 * (v : ℝ))
        (le_refl (0 : ℝ)) hlogq)
  have htQ : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).comp
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  have hsum : Tendsto (fun n => H n + D n + S n + q ^ (n + 1)) atTop (𝓝 0) := by
    simpa using ((htH.add htD).add htS).add htQ
  filter_upwards [hsum.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity),
    eventually_ge_atTop (max 1 v)] with n hn hnv
  have hn₁ : 1 ≤ n := le_trans (le_max_left _ _) hnv
  have hvn : v ≤ n + 1 := by have := le_trans (le_max_right 1 v) hnv; omega
  have hx : 1 ≤ scale n := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbn : 0 < (b : ℝ) ^ (n + 1) := pow_pos hb₀ _
  have hh : ((lunarHoeffdingExtremalSet b n (slack n)).ncard : ℝ) /
      (b : ℝ) ^ (n + 1) ≤ H n := by
    apply (div_le_iff₀ hbn).mpr
    refine (hH n hn₁ _ (slack_pos n)).trans ?_
    let E := Real.exp (-slack n ^ 2 / (4 * scale n))
    change C * (n : ℝ) ^ 2 * E * (b : ℝ) ^ n ≤
      C * (scale n ^ 2 * E) * (b : ℝ) ^ (n + 1)
    have hE : 0 < E := Real.exp_pos _
    have hsq : (n : ℝ) ^ 2 ≤ scale n ^ 2 := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg n)
      unfold scale
      linarith
    rw [mul_assoc C ((n : ℝ) ^ 2) E]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hE.le) hC.le)
      (pow_le_pow_right₀ hb₁ (Nat.le_succ n)) (by positivity) (by positivity)
  have hD' : (((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n
      (slack n)).ncard : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) ≤ D n := by
    apply (div_le_iff₀ hbn).mpr
    refine (lunarLevelDecomposableSet_diff_ncard_le hb n (slack_pos n)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hbn.le
    dsimp [D]
    rw [mul_left_comm, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he : Real.log 2 * (slack n / 2 - (n : ℝ) / 3) =
        2 * Real.log 2 / 3 + (Real.log 2 / 2 * slack n - Real.log 2 / 3 * scale n) := by
      unfold scale
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by unfold scale; linarith)
      (by linarith [slack_pos n])
  have hqpow : (((b : ℝ) - 1) ^ (n + 1)) = q ^ (n + 1) * (b : ℝ) ^ (n + 1) := by
    rw [← mul_pow]
    dsimp [q]
    field_simp
  have hqexp : q ^ (n + 1) = Real.exp (-Real.log q) * Real.exp (-(-Real.log q) * scale n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq₀, ← Real.exp_add]
    congr 1
    push_cast
    unfold scale
    ring
  have hS' : ((smallShiftSet b n (2 * v) (slack n)).ncard : ℝ) / (b : ℝ) ^ (n + 1) ≤ S n := by
    apply (div_le_iff₀ hbn).mpr
    have hcard := smallShiftSet_card (n := n) (v := 2 * v) (d := slack n) hb
    have hc := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at hc
    refine hc.trans ?_
    rw [hqpow, hqexp]
    let e := (2 * v + ⌊slack n⌋₊)
    have he : (2 * (e : ℝ)) ≤ 2 * slack n + 4 * (v : ℝ) := by
      have hf := Nat.floor_le (slack_pos n).le
      dsimp [e]
      push_cast
      linarith
    have hp : scale n ^ e * scale n ^ e ≤ scale n ^ (2 * slack n + 4 * (v : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith : 0 < scale n)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc
      _ = ((2 * (v : ℝ) + 1) * Real.exp (-Real.log q)) *
          ((scale n ^ e * scale n ^ e) * Real.exp (-(-Real.log q) * scale n)) *
            (b : ℝ) ^ (n + 1) := by unfold scale e; ring
      _ ≤ _ := by dsimp only [S]; gcongr
  have hN : ((noMax b (n + 1)).ncard : ℝ) / (b : ℝ) ^ (n + 1) = q ^ (n + 1) := by
    rw [noMax_card, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one,
      hqpow, mul_div_cancel_right₀ _ hbn.ne']
  have hU₁ : ((firstLow b (n + 1) v).ncard : ℝ) / (b : ℝ) ^ (n + 1) = r ^ v := by
    rw [firstLow_card hvn, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, window_ratio (by omega) hvn]
  have hU₂ : ((lastLow b (n + 1) v).ncard : ℝ) / (b : ℝ) ^ (n + 1) = r ^ v := by
    rw [lastLow_card hvn, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, window_ratio (by omega) hvn]
  have hcard := (Set.ncard_le_ncard (diff_subset_exceptions (v := v) hb (slack n))
    (exceptions b n v (slack n)).toFinite).trans (ncard_exceptions_le b n v (slack n))
  have hbound := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hbn.le
  push_cast at hbound
  simp only [add_div, hN, hU₁, hU₂] at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

private theorem prime_ratio_tendsto {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun m : ℕ => ((primeSet b m).ncard : ℝ) / (b : ℝ) ^ m) atTop
      (𝓝 (((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  apply (tendsto_add_atTop_iff_nat 1).mp
  let c : ℝ := ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2
  have ht : Tendsto (fun n : ℕ => c -
      ((endpointSet b (n + 1) \ primeSet b (n + 1)).ncard : ℝ) / (b : ℝ) ^ (n + 1))
      atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (loss_tendsto hb)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hP : primeSet b (n + 1) ⊆ endpointSet b (n + 1) := by
    intro a ha
    exact ⟨prime_constant_ne_zero hb ha.2 (by omega) ha.1, ha.1⟩
  have hcount := Set.ncard_sdiff_add_ncard_of_subset hP (endpointSet b (n + 1)).toFinite
  have hE : ((endpointSet b (n + 1)).ncard : ℝ) / (b : ℝ) ^ (n + 1) =
      ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 := by
    have he : n + 1 = (n - 1) + 2 := by omega
    rw [he, endpointSet_card hb]
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
    rw [pow_add]
    field_simp
  have h := congrArg (fun x : ℕ => (x : ℝ) / (b : ℝ) ^ (n + 1)) hcount
  push_cast at h
  rw [add_div, hE] at h
  change _ - _ = _
  linarith

end Helpers

/-- **Asymptotic count of lunar primes.** Fix an integer $b \ge 2$. For $n \ge 1$ let $\pi_b(n)$
be the number of digit strings $(a_0, \dots, a_{n-1})$ with $a_k \in \{0, \dots, b - 1\}$ and
leading digit $a_{n-1} \ne 0$ whose coefficient sequence $(a_0, \dots, a_{n-1}, 0, 0, \dots)$ is a
lunar prime of base $b$; these are the prime lunar numbers of base $b$ with $n$ digits. Then
$\pi_b(n) \sim (b - 1)^2 b^{n-2}$ as $n \to \infty$, as conjectured by Applegate, LeBrun and
Sloane.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7, Corollary 12
(`jis-2025-25.2.7-cor-12`). -/
public theorem lunar_prime_count_isEquivalent {b : ℕ} (hb : 2 ≤ b) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ =>
        ({a : Fin n → Fin b | digitSeq a (n - 1) ≠ 0 ∧ IsLunarPrime b (digitSeq a)}.ncard : ℝ))
      (fun n : ℕ => ((b : ℝ) - 1) ^ 2 * (b : ℝ) ^ n / (b : ℝ) ^ 2)
    := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hB : (0 : ℝ) < b := by linarith
  let c : ℝ := ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2
  have hb' : 0 < (b : ℝ) - 1 := by linarith
  have hc : 0 < c := div_pos (pow_pos hb' _) (pow_pos hB _)
  have hne : ∀ᶠ n : ℕ in atTop, ((b : ℝ) - 1) ^ 2 * (b : ℝ) ^ n / (b : ℝ) ^ 2 ≠ 0 :=
    Eventually.of_forall fun n =>
      (div_pos (mul_pos (pow_pos hb' _) (pow_pos hB n)) (pow_pos hB _)).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
  have h := (prime_ratio_tendsto hb).div_const c
  rw [div_self hc.ne'] at h
  refine h.congr (fun n => ?_)
  change ((primeSet b n).ncard : ℝ) / (b : ℝ) ^ n / c =
    ((primeSet b n).ncard : ℝ) / (((b : ℝ) - 1) ^ 2 * (b : ℝ) ^ n / (b : ℝ) ^ 2)
  rw [div_div]
  congr 1
  dsimp [c]
  ring

end

end MetaMathlibExt
