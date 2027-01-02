/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Integer points of boxes in residue classes, and the Chinese remainder count of residue classes
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoBox

open Finset

/-- For `m > 0`, at least `⌊L/m⌋₊` integers in `[lo, lo + L]` belong to each residue class modulo
`m`. -/
private lemma count_line {m : ℕ} (hm : 0 < m) (lo L : ℝ) (v : ZMod m) :
    ⌊L / m⌋₊ ≤ #{t ∈ Icc (⌈lo⌉ : ℤ) ⌊lo + L⌋ | ((t : ℤ) : ZMod m) = v} := by
  have : NeZero m := ⟨hm.ne'⟩
  set q := ⌊L / m⌋₊
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  set r := ((v.val : ℤ) - ⌈lo⌉) % m with hrdef
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hmZ.ne'
  have hr1 : r < m := Int.emod_lt_of_pos _ hmZ
  set t₁ : ℤ := ⌈lo⌉ + r with ht₁
  have hinj : Set.InjOn (fun i : ℕ => t₁ + i * m) ↑(range q) := by
    intro i _ i' _ h
    have h' : (i : ℤ) * m = i' * m := by simpa using h
    exact_mod_cast mul_right_cancel₀ hmZ.ne' h'
  have hsub : (range q).image (fun i : ℕ => t₁ + i * m) ⊆
      {t ∈ Icc (⌈lo⌉ : ℤ) ⌊lo + L⌋ | ((t : ℤ) : ZMod m) = v} := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    rw [mem_range] at hi
    rw [mem_filter, mem_Icc]
    have him : (0 : ℤ) ≤ i * m := by positivity
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · apply Int.le_floor.mpr
      have hq : (q : ℝ) * m ≤ L := by
        have hL : 0 ≤ L / m := by
          by_contra h; push Not at h
          have : q = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have := Nat.floor_le hL
        rwa [le_div_iff₀ hm'] at this
      have hceil : (⌈lo⌉ : ℝ) < lo + 1 := Int.ceil_lt_add_one lo
      have hr1' : (r : ℝ) ≤ m - 1 := by
        have : r ≤ m - 1 := by omega
        exact_mod_cast this
      have hi' : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      have h1 : ((i : ℝ) + 1) * m ≤ q * m := mul_le_mul_of_nonneg_right hi' hm'.le
      have ht₁' : (t₁ : ℝ) = ⌈lo⌉ + r := by rw [ht₁]; push_cast; ring
      push_cast
      rw [ht₁']
      nlinarith
    · rw [ht₁, hrdef]
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero, add_sub_cancel, ZMod.natCast_zmod_val]
  calc q = #(range q) := (card_range q).symm
    _ = #((range q).image (fun i : ℕ => t₁ + i * m)) := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub

/-- Reduction of an integer vector mod `m`. -/
def red (m : ℕ) {k : ℕ} (x : Fin k → ℤ) : Fin k → ZMod m := fun i => (x i : ZMod m)

private lemma red_insertNth {n : ℕ} (m : ℕ) (j : Fin (n + 1)) (t : ℤ) (x' : Fin n → ℤ) :
    red m (Fin.insertNth j t x') = Fin.insertNth j (t : ZMod m) (red m x') := by
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp [red]
  · simp [red]

private lemma count_fibre_line {n m : ℕ} [NeZero m] (j : Fin (n + 1))
    (lo L : ℝ) (y' : Fin n → ZMod m)
    (G : Finset (Fin (n + 1) → ZMod m)) :
    #(univ.filter fun v : ZMod m => Fin.insertNth j v y' ∈ G) * ⌊L / m⌋₊ ≤
      #{t ∈ Icc (⌈lo⌉ : ℤ) ⌊lo + L⌋ | Fin.insertNth j ((t : ℤ) : ZMod m) y' ∈ G} := by
  classical
  have hm : 0 < m := NeZero.pos m
  have heq : {t ∈ Icc (⌈lo⌉ : ℤ) ⌊lo + L⌋ | Fin.insertNth j ((t : ℤ) : ZMod m) y' ∈ G} =
      (univ.filter fun v : ZMod m => Fin.insertNth j v y' ∈ G).biUnion
        fun v => {t ∈ Icc (⌈lo⌉ : ℤ) ⌊lo + L⌋ | ((t : ℤ) : ZMod m) = v} := by
    ext t
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨ht, hG⟩; exact ⟨_, hG, ht, rfl⟩
    · rintro ⟨v, hv, ht, rfl⟩; exact ⟨ht, hv⟩
  rw [heq, card_biUnion]
  · calc _ = ∑ _v ∈ (univ.filter fun v : ZMod m => Fin.insertNth j v y' ∈ G), ⌊L / m⌋₊ := by
          rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun v _ => count_line hm lo L v
  · intro v _ v' _ hvv'
    refine disjoint_left.mpr fun t h1 h2 => hvv' ?_
    exact (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2

/-- For `m ≠ 0`, a lower bound on the number of integer points in the specified residue classes
modulo `m`, with `n` coordinates in fixed closed intervals and one in a moving closed interval. -/
lemma count_box {n m : ℕ} [NeZero m] (j : Fin (n + 1)) (c : Fin n → ℝ) (ℓ L : ℝ)
    (lo : (Fin n → ℤ) → ℝ) (G : Finset (Fin (n + 1) → ZMod m)) :
    ⌊ℓ / m⌋₊ ^ n * ⌊L / m⌋₊ * #G ≤
      #{x ∈ (Fintype.piFinset fun i => Icc (⌈c i⌉ : ℤ) ⌊c i + ℓ⌋).biUnion
          (fun x' => (Icc (⌈lo x'⌉ : ℤ) ⌊lo x' + L⌋).image fun t => Fin.insertNth j t x') |
        red m x ∈ G} := by
  classical
  have hm : 0 < m := NeZero.pos m
  set P := Fintype.piFinset fun i => Icc (⌈c i⌉ : ℤ) ⌊c i + ℓ⌋
  set V : (Fin n → ZMod m) → Finset (ZMod m) := fun y' =>
    univ.filter fun v : ZMod m => Fin.insertNth j v y' ∈ G
  -- the filter of the union is the union of filters
  rw [filter_biUnion, card_biUnion]
  swap
  · intro x' _ x'' _ hne
    refine disjoint_left.mpr fun x h1 h2 => hne ?_
    obtain ⟨t, -, rfl⟩ := mem_image.mp (mem_filter.mp h1).1
    obtain ⟨t', -, ht'⟩ := mem_image.mp (mem_filter.mp h2).1
    funext i
    have := congrFun ht' (j.succAbove i)
    simpa using this.symm
  -- each line
  have hline : ∀ x' ∈ P, #(V (red m x')) * ⌊L / m⌋₊ ≤
      #(((Icc (⌈lo x'⌉ : ℤ) ⌊lo x' + L⌋).image fun t => Fin.insertNth j t x').filter
        fun x => red m x ∈ G) := by
    intro x' _
    rw [filter_image, card_image_of_injective _ (fun t t' h => by
      have := congrFun h j; simpa using this)]
    have := count_fibre_line j (lo x') L (red m x') G
    convert this using 2
    ext t
    simp [red_insertNth]
  -- the transverse coordinates
  have hfib : ∀ y' : Fin n → ZMod m, ⌊ℓ / m⌋₊ ^ n ≤ #(P.filter fun x' => red m x' = y') := by
    intro y'
    have hP : P.filter (fun x' => red m x' = y') = Fintype.piFinset fun i =>
        (Icc (⌈c i⌉ : ℤ) ⌊c i + ℓ⌋).filter fun t => ((t : ℤ) : ZMod m) = y' i := by
      ext x'
      simp only [P, mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, congrFun h2 i⟩
      · intro h; exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩
    rw [hP, Fintype.card_piFinset]
    calc ⌊ℓ / m⌋₊ ^ n = ∏ _i : Fin n, ⌊ℓ / m⌋₊ := by simp
      _ ≤ _ := prod_le_prod fun i _ => count_line hm (c i) ℓ (y' i)
  have hG : ∑ y' : Fin n → ZMod m, #(V y') = #G := by
    rw [card_eq_sum_card_fiberwise (f := fun x => fun i => x (j.succAbove i)) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y' _ => ?_
    have : G.filter (fun x => (fun i => x (j.succAbove i)) = y') =
        (V y').image fun v => Fin.insertNth j v y' := by
      ext x
      simp only [mem_filter, mem_image, V, mem_univ, true_and]
      constructor
      · rintro ⟨hx, rfl⟩
        have hx' : Fin.insertNth j (x j) (fun i => x (j.succAbove i)) = x :=
          Fin.insertNth_self_removeNth j x
        exact ⟨x j, by rwa [hx'], hx'⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv, funext fun i => by simp⟩
    rw [this, card_image_of_injective _ (fun v v' h => by
      have := congrFun h j; simpa using this)]
  calc ⌊ℓ / m⌋₊ ^ n * ⌊L / m⌋₊ * #G
      = ∑ y' : Fin n → ZMod m, ⌊ℓ / m⌋₊ ^ n * (#(V y') * ⌊L / m⌋₊) := by
        rw [← hG, Finset.mul_sum]
        exact sum_congr rfl fun y' _ => by ring
    _ ≤ ∑ y' : Fin n → ZMod m, #(P.filter fun x' => red m x' = y') * (#(V y') * ⌊L / m⌋₊) :=
        sum_le_sum fun y' _ => Nat.mul_le_mul_right _ (hfib y')
    _ = ∑ y' : Fin n → ZMod m, ∑ x' ∈ P.filter (fun x' => red m x' = y'),
          #(V (red m x')) * ⌊L / m⌋₊ := by
        refine sum_congr rfl fun y' _ => ?_
        rw [sum_congr rfl fun x' hx' => by rw [(mem_filter.mp hx').2], sum_const, smul_eq_mul]
    _ = ∑ x' ∈ P, #(V (red m x')) * ⌊L / m⌋₊ :=
        sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ ≤ _ := sum_le_sum hline

open scoped Function in
/-- For a finite family of pairwise coprime nonzero natural moduli, the number of residue vectors
satisfying the condition at every factor equals the product of the individual counts. -/
lemma card_crt {ι : Type*} [Fintype ι] (a : ι → ℕ) [∀ i, NeZero (a i)]
    (hcop : Pairwise (Nat.Coprime on a)) [NeZero (∏ i, a i)] (N : ℕ)
    (P : ∀ i, (Fin N → ZMod (a i)) → Prop) [∀ i, DecidablePred (P i)] :
    #(univ.filter fun r : Fin N → ZMod (∏ i, a i) =>
      ∀ i, P i (fun l => ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ (r l))) =
      ∏ i, #(univ.filter (P i)) := by
  classical
  let e := ZMod.prodEquivPi a hcop
  let Φ : (Fin N → ZMod (∏ i, a i)) ≃ (∀ i, Fin N → ZMod (a i)) :=
    (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).trans (Equiv.piComm _)
  have hΦ : ∀ r i l, Φ r i l = ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ (r l) := by
    intro r i l
    change e (r l) i = _
    exact ZMod.prodEquivPi_apply a hcop (r l) i
  rw [← Fintype.card_piFinset]
  refine card_bij (fun r _ => Φ r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    rw [Fintype.mem_piFinset]
    intro i
    simp only [mem_filter, mem_univ, true_and]
    convert hr i using 1
    funext l
    exact hΦ r i l
  · intro r₁ _ r₂ _ h
    exact Φ.injective h
  · intro g hg
    refine ⟨Φ.symm g, ?_, Φ.apply_symm_apply g⟩
    simp only [mem_filter, mem_univ, true_and]
    intro i
    have h1 := Fintype.mem_piFinset.mp hg i
    simp only [mem_filter, mem_univ, true_and] at h1
    convert h1 using 1
    funext l
    rw [← hΦ, Φ.apply_symm_apply]

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoBox
