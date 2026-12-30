/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum

/-! # Syllables of elements of free products and free groups

A product of two elements of a free product merges at most one pair of syllables (`Merz.syl_mul`).
Hence replacing the syllables `b ^ j` and `b ^ (-j)` of a free group by an element and its inverse
respects a given product for all but at most three values of `j > 0` (`Merz.Lj_mul`), and similarly
for several exponents at once (`Merz.LD_mul`). For distinct generators `a` and `b`, the word
`a b^(s+1) a b^(s+2) a ⋯ b^(s+K) a` is reduced and, for `s < j ≤ s + K`, has exactly one syllable
`b ^ j` and no syllable `b ^ (-j)` (`Merz.wg_once`); when `s = 0` the exponent `1` also occurs, on
`a`. These words serve as generic elements.
-/

@[expose] public section

namespace Palette.Internal.Merz
open Monoid

/-! ### Free products -/
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {H : Type} [Group H]

/-- A list of syllables is reduced: none is trivial, and neighbours lie in different factors. -/
def Val (l : List (Σ i, G i)) : Prop :=
  (∀ p ∈ l, p.2 ≠ 1) ∧ l.IsChain fun p q => p.1 ≠ q.1

/-- The product of the images of the syllables of a list under the maps `f i`. -/
def pr (f : ∀ i, G i → H) (l : List (Σ i, G i)) : H := (l.map fun p => f p.1 p.2).prod

omit [∀ i, Group (G i)] in
@[simp] lemma pr_append (f : ∀ i, G i → H) (l l' : List (Σ i, G i)) :
    pr f (l ++ l') = pr f l * pr f l' := by simp [pr]

/-- **One merge per product.** The product of two reduced words is reduced after cancelling
inverse syllables and merging at most one pair of syllables `m`, `m'`. -/
private theorem one_merge [Nonempty ι] : ∀ (l₁ l₂ : List (Σ i, G i)), Val l₁ → Val l₂ →
    ∃ (i : ι) (m m' : G i) (l₃ : List (Σ i, G i)), Val l₃ ∧
      ∀ (H : Type) [Group H] (f : ∀ i, G i → H), (∀ i x, f i x⁻¹ = (f i x)⁻¹) →
        f i (m * m') = f i m * f i m' → pr f l₃ = pr f l₁ * pr f l₂ := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ _ h₂
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, 1, 1, l₂, h₂, fun H _ f _ _ => by simp [pr]⟩
  | append_singleton l₁ p ih =>
    intro l₂ h₁ h₂
    have h₁' : Val l₁ := ⟨fun q hq => h₁.1 q (by simp [hq]), (List.isChain_append.1 h₁.2).1⟩
    cases l₂ with
    | nil => exact ⟨p.1, 1, 1, l₁ ++ [p], h₁, fun H _ f _ _ => by simp [pr]⟩
    | cons q l₂ =>
      have h₂' : Val l₂ := ⟨fun q' hq => h₂.1 q' (by simp [hq]), h₂.2.tail⟩
      by_cases hpq : p.1 = q.1
      · obtain ⟨i, m⟩ := p
        obtain ⟨i', m'⟩ := q
        obtain rfl : i = i' := hpq
        by_cases hm : m * m' = 1
        · obtain ⟨k, n, n', l₃, h₃, h⟩ := ih l₂ h₁' h₂'
          refine ⟨k, n, n', l₃, h₃, fun H _ f hf hn => ?_⟩
          have : m' = m⁻¹ := (inv_eq_of_mul_eq_one_right hm).symm
          subst this
          rw [h H f hf hn]
          simp [pr, hf, mul_assoc]
        · refine ⟨i, m, m', l₁ ++ ⟨i, m * m'⟩ :: l₂, ⟨?_, ?_⟩, fun H _ f hf hn => ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with hx | rfl | hx
            · exact h₁'.1 x hx
            · exact hm
            · exact h₂'.1 x hx
          · refine List.isChain_append.2 ⟨h₁'.2, List.isChain_cons.2 ⟨?_, h₂'.2⟩, ?_⟩
            · exact fun y hy => (List.isChain_cons.1 h₂.2).1 y hy
            · intro x hx y hy
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              rw [← hy]
              exact (List.isChain_append.1 h₁.2).2.2 x hx ⟨i, m⟩ (by simp)
          · simp [pr, hn, mul_assoc]
      · refine ⟨p.1, 1, 1, (l₁ ++ [p]) ++ q :: l₂, ⟨?_, ?_⟩,
          fun H _ f _ _ => by simp [pr, mul_assoc]⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact h₁.1 x hx
          · exact h₂.1 x hx
        · refine List.isChain_append.2 ⟨h₁.2, h₂.2, ?_⟩
          intro x hx y hy
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
            Option.some.injEq, List.head?_cons] at hx hy
          rw [← hx, ← hy]; exact hpq

/-- The syllables of an element of a free product. -/
noncomputable def syl [DecidableEq ι] [∀ i, DecidableEq (G i)] (x : CoprodI G) : List (Σ i, G i) :=
  (CoprodI.Word.equiv x).toList

section
variable [DecidableEq ι] [∀ i, DecidableEq (G i)]

lemma syl_val (x : CoprodI G) : Val (syl x) :=
  ⟨(CoprodI.Word.equiv x).ne_one, (CoprodI.Word.equiv x).chain_ne⟩

lemma pr_syl (x : CoprodI G) : pr (fun _ m => CoprodI.of m) (syl x) = x :=
  CoprodI.Word.equiv.symm_apply_apply x

lemma syl_eq {x : CoprodI G} {l : List (Σ i, G i)} (h : Val l)
    (hx : pr (fun _ m => CoprodI.of m) l = x) : syl x = l := by
  have : CoprodI.Word.equiv x = ⟨l, h.1, h.2⟩ := by
    rw [← CoprodI.Word.equiv.apply_symm_apply ⟨l, h.1, h.2⟩]
    exact congrArg _ hx.symm
  rw [syl, this]

lemma syl_one : syl (1 : CoprodI G) = [] := syl_eq ⟨by simp, List.isChain_nil⟩ rfl

theorem syl_mul [Nonempty ι] (x y : CoprodI G) : ∃ (i : ι) (m m' : G i),
    ∀ (H : Type) [Group H] (f : ∀ i, G i → H), (∀ i x, f i x⁻¹ = (f i x)⁻¹) →
      f i (m * m') = f i m * f i m' → pr f (syl (x * y)) = pr f (syl x) * pr f (syl y) := by
  obtain ⟨i, m, m', l, hl, h⟩ := one_merge _ _ (syl_val x) (syl_val y)
  refine ⟨i, m, m', fun H _ f hf hm => ?_⟩
  rw [syl_eq hl, h H f hf hm]
  rw [h (CoprodI G) (fun _ m => CoprodI.of m) (fun i x => map_inv _ x) (map_mul _ _ _),
    pr_syl, pr_syl]
end

/-! ### Free groups -/
section free
variable {α : Type} [DecidableEq α] {H : Type} [Group H]

/-- Exponent of an element of `FreeGroup Unit`. -/
def ex : FreeGroup Unit →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

lemma ex_spec (x : FreeGroup Unit) : FreeGroup.of () ^ (ex x).toAdd = x := by
  have : (zpowersHom (FreeGroup Unit) (FreeGroup.of ())).comp ex = MonoidHom.id _ := by
    ext; simp [ex]
  exact DFunLike.congr_fun this x

/-- Syllable values: `U` for `b ^ j`, `U⁻¹` for `b ^ (-j)`, and `g i ^ n` otherwise. -/
def fj (g : α → H) (b : α) (j : ℤ) (U : H) (i : α) (x : FreeGroup Unit) : H :=
  if i = b ∧ (ex x).toAdd = j then U
  else if i = b ∧ (ex x).toAdd = -j then U⁻¹ else g i ^ (ex x).toAdd

lemma fj_inv (g : α → H) (b : α) {j : ℤ} (hj : 0 < j) (U : H) (i : α) (x : FreeGroup Unit) :
    fj g b j U i x⁻¹ = (fj g b j U i x)⁻¹ := by
  have e : (ex x⁻¹).toAdd = -(ex x).toAdd := by simp
  unfold fj
  rw [e]
  by_cases h1 : i = b
  · by_cases h2 : (ex x).toAdd = j
    · simp [h1, h2, show ¬ (-j = j) by omega]
    · by_cases h3 : (ex x).toAdd = -j
      · simp [h1, h3, show ¬ (-j = j) by omega]
      · simp [h1, h2, h3, show ¬ (-(ex x).toAdd = j) by omega]
  · simp [h1]

lemma fj_mul (g : α → H) (b : α) {j : ℤ} (U : H) (i : α) (x y : FreeGroup Unit)
    (h : ∀ n ∈ [(ex x).toAdd, (ex y).toAdd, (ex x).toAdd + (ex y).toAdd], n ≠ j ∧ n ≠ -j) :
    fj g b j U i (x * y) = fj g b j U i x * fj g b j U i y := by
  have e : (ex (x * y)).toAdd = (ex x).toAdd + (ex y).toAdd := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  unfold fj
  rw [e]
  simp [h, zpow_add]

/-- Replace the syllables `b ^ (±j)` of `x` by `U ^ (±1)`, and the others by powers of `g`. -/
noncomputable def Lj (g : α → H) (b : α) (j : ℤ) (U : H) (x : FreeGroup α) : H :=
  pr (fj g b j U) (syl (freeGroupEquivCoprodI x))

/-- Replacing `b ^ (±j)` respects a given product for all but at most three `j > 0`. -/
theorem Lj_mul [Nonempty α] (x y : FreeGroup α) : ∃ B : Finset ℕ, B.card ≤ 3 ∧
    ∀ j : ℕ, 0 < j → j ∉ B → ∀ (H : Type) [Group H] (g : α → H) (b : α) (U : H),
      Lj g b j U (x * y) = Lj g b j U x * Lj g b j U y := by
  obtain ⟨i, m, m', h⟩ := syl_mul (freeGroupEquivCoprodI x) (freeGroupEquivCoprodI y)
  refine ⟨{(ex m).toAdd.natAbs, (ex m').toAdd.natAbs, ((ex m).toAdd + (ex m').toAdd).natAbs},
    Finset.card_le_three, fun j hj hB H _ g b U => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
  unfold Lj
  rw [map_mul]
  refine h H _ (fj_inv g b (by omega) U) (fj_mul g b U i m m' ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega

lemma Lj_one (g : α → H) (b : α) (j : ℤ) (U : H) : Lj g b j U 1 = 1 := by
  unfold Lj
  have : syl (1 : CoprodI fun _ : α => FreeGroup Unit) = [] := syl_one
  rw [map_one, this]; rfl

omit [DecidableEq α] in
/-- The value of a list of syllables in the free group, read in the free product. -/
lemma equiv_pr (l : List (Σ _ : α, FreeGroup Unit)) :
    freeGroupEquivCoprodI (pr (fun i x => FreeGroup.of i ^ (ex x).toAdd) l) =
      pr (fun _ m => CoprodI.of m) l := by
  unfold pr
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have h : freeGroupEquivCoprodI (FreeGroup.of p.1) =
      (CoprodI.of (i := p.1) (FreeGroup.of ()) : CoprodI fun _ : α => FreeGroup Unit) := by
    simp [freeGroupEquivCoprodI]
  simp only [Function.comp, map_zpow, h]
  rw [← map_zpow, ex_spec]

/-- Every element is the product of its syllables. -/
lemma syl_prod (x : FreeGroup α) :
    pr (fun i x => FreeGroup.of i ^ (ex x).toAdd) (syl (freeGroupEquivCoprodI x)) = x :=
  freeGroupEquivCoprodI.injective ((equiv_pr _).trans (pr_syl _))

lemma ex_pow (k : ℕ) : (ex (FreeGroup.of () ^ k)).toAdd = k := by simp [ex]
lemma ex_u : (ex (FreeGroup.of ())).toAdd = 1 := by simp [ex]
lemma ne_one_of_ex {x : FreeGroup Unit} (h : (ex x).toAdd ≠ 0) : x ≠ 1 := by
  rintro rfl; simp at h

omit [DecidableEq α] in
lemma pr_congr {f f' : α → FreeGroup Unit → H} {l : List (Σ _ : α, FreeGroup Unit)}
    (h : ∀ p ∈ l, f p.1 p.2 = f' p.1 p.2) : pr f l = pr f' l := by
  unfold pr; congr 1; exact List.map_congr_left h

omit [DecidableEq α] in
lemma map_pr {H' : Type} [Group H'] (ρ : H →* H') (f : α → FreeGroup Unit → H)
    (l : List (Σ _ : α, FreeGroup Unit)) : ρ (pr f l) = pr (fun i x => ρ (f i x)) l := by
  unfold pr; rw [map_list_prod, List.map_map]; rfl
end free

/-- `L` respects the product `x * y`. -/
def Resp {A B : Type} [Mul A] [Mul B] (L : A → B) (p : A × A) : Prop :=
  L (p.1 * p.2) = L p.1 * L p.2

section
variable {α : Type} [DecidableEq α]

lemma ex_pow_inv (k : ℕ) : (ex (FreeGroup.of () ^ k)⁻¹).toAdd = -k := by simp [ex]

end

/-! ### Several exponents at once -/
section multi
variable {α : Type} [DecidableEq α] {H : Type} [Group H]

/-- Syllable values: `u n ^ (±1)` for `b ^ (±n)` with `n ∈ D`, and `g i ^ n` otherwise. -/
def fD (g : α → H) (b : α) (D : Finset ℕ) (u : ℕ → H) (i : α) (x : FreeGroup Unit) : H :=
  if i = b ∧ (ex x).toAdd.natAbs ∈ D then u (ex x).toAdd.natAbs ^ (ex x).toAdd.sign
  else g i ^ (ex x).toAdd

private lemma fD_inv (g : α → H) (b : α) (D : Finset ℕ) (u : ℕ → H) (i : α) (x : FreeGroup Unit) :
    fD g b D u i x⁻¹ = (fD g b D u i x)⁻¹ := by
  have e : (ex x⁻¹).toAdd = -(ex x).toAdd := by simp
  unfold fD
  rw [e, Int.natAbs_neg, Int.sign_neg]
  split_ifs <;> simp

private lemma fD_mul (g : α → H) (b : α) {D : Finset ℕ} (u : ℕ → H) (i : α) (x y : FreeGroup Unit)
    (hx : (ex x).toAdd.natAbs ∉ D) (hy : (ex y).toAdd.natAbs ∉ D)
    (hxy : ((ex x).toAdd + (ex y).toAdd).natAbs ∉ D) :
    fD g b D u i (x * y) = fD g b D u i x * fD g b D u i y := by
  have e : (ex (x * y)).toAdd = (ex x).toAdd + (ex y).toAdd := by simp
  unfold fD
  rw [e]
  simp [hx, hy, hxy, zpow_add]

/-- Replace the syllables `b ^ (±n)` of `x` with `n ∈ D` by `u n ^ (±1)`, and the others by powers
of `g`. -/
noncomputable def LD (g : α → H) (b : α) (D : Finset ℕ) (u : ℕ → H) (x : FreeGroup α) : H :=
  pr (fD g b D u) (syl (freeGroupEquivCoprodI x))

theorem LD_mul [Nonempty α] (x y : FreeGroup α) : ∃ B : Finset ℕ, B.card ≤ 3 ∧
    ∀ D : Finset ℕ, Disjoint D B → ∀ (H : Type) [Group H] (g : α → H) (b : α) (u : ℕ → H),
      LD g b D u (x * y) = LD g b D u x * LD g b D u y := by
  obtain ⟨i, m, m', h⟩ := syl_mul (freeGroupEquivCoprodI x) (freeGroupEquivCoprodI y)
  refine ⟨{(ex m).toAdd.natAbs, (ex m').toAdd.natAbs, ((ex m).toAdd + (ex m').toAdd).natAbs},
    Finset.card_le_three, fun D hD H _ g b u => ?_⟩
  have hn : ∀ k ∈ ({(ex m).toAdd.natAbs, (ex m').toAdd.natAbs,
      ((ex m).toAdd + (ex m').toAdd).natAbs} : Finset ℕ), k ∉ D := fun k hk hkD =>
    (Finset.disjoint_left.1 hD hkD) hk
  unfold LD
  rw [map_mul]
  exact h H _ (fD_inv g b D u) (fD_mul g b u i m m' (hn _ (by simp)) (hn _ (by simp))
    (hn _ (by simp)))

lemma LD_list (g : α → H) (b : α) (D : Finset ℕ) (u : ℕ → H)
    (l : List (Σ _ : α, FreeGroup Unit)) (h : Val l) :
    LD g b D u (pr (fun i x => FreeGroup.of i ^ (ex x).toAdd) l) = pr (fD g b D u) l := by
  unfold LD
  rw [syl_eq h (equiv_pr l).symm]

/-- `l` is a reduced list in which `b ^ j` occurs exactly once and `b ^ (-j)` does not. -/
def Once (b : α) (j : ℕ) (l : List (Σ _ : α, FreeGroup Unit)) : Prop :=
  Val l ∧ ∃ A C, l = A ++ ⟨b, FreeGroup.of () ^ j⟩ :: C ∧
    ∀ p ∈ A ++ C, ¬ (p.1 = b ∧ (ex p.2).toAdd.natAbs = j)

/-- The generic word `a b^(s+1) a b^(s+2) a ⋯ b^(s+K) a`. -/
def wg (a b : α) (s : ℕ) : ℕ → List (Σ _ : α, FreeGroup Unit)
  | 0 => [⟨a, FreeGroup.of ()⟩]
  | K + 1 => wg a b s K ++ [⟨b, FreeGroup.of () ^ (s + K + 1)⟩, ⟨a, FreeGroup.of ()⟩]

omit [DecidableEq α] in
lemma wg_last (a b : α) (s K : ℕ) : ∀ p ∈ (wg a b s K).getLast?, p.1 = a := by
  cases K <;> simp [wg]

omit [DecidableEq α] in
lemma wg_mem {a b : α} (hab : a ≠ b) (s K : ℕ) : ∀ p ∈ wg a b s K,
    (ex p.2).toAdd ≠ 0 ∧ (p.1 = b → (ex p.2).toAdd.natAbs ≤ s + K) := by
  induction K with
  | zero =>
    intro p hp
    simp only [wg, List.mem_singleton] at hp
    subst hp
    exact ⟨by rw [ex_u]; norm_num, fun h => absurd h hab⟩
  | succ K ih =>
    intro p hp
    simp only [wg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact ⟨(ih p hp).1, fun h => ((ih p hp).2 h).trans (by omega)⟩
    · simp only [ex_pow]; omega
    · exact ⟨by rw [ex_u]; norm_num, fun h => absurd h hab⟩

omit [DecidableEq α] in
lemma wg_val {a b : α} (hab : a ≠ b) (s K : ℕ) : Val (wg a b s K) := by
  refine ⟨fun p hp => ne_one_of_ex (wg_mem hab s K p hp).1, ?_⟩
  induction K with
  | zero => simp [wg]
  | succ K ih =>
    refine List.isChain_append.2 ⟨ih, by simp [hab.symm], ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [wg_last a b s K x hx, ← hy]; exact hab

omit [DecidableEq α] in
lemma wg_split {a b : α} (hab : a ≠ b) (s : ℕ) {j : ℕ} (hj : s < j) : ∀ K, j ≤ s + K → ∃ A C,
    wg a b s K = A ++ ⟨b, FreeGroup.of () ^ j⟩ :: C ∧
      ∀ p ∈ A ++ C, ¬ (p.1 = b ∧ (ex p.2).toAdd.natAbs = j)
  | 0, h => by omega
  | K + 1, h => by
    rcases Nat.lt_or_ge (s + K) j with h' | h'
    · obtain rfl : j = s + K + 1 := by omega
      refine ⟨wg a b s K, [⟨a, FreeGroup.of ()⟩], rfl, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · rintro ⟨h1, h2⟩
        have := (wg_mem hab s K p hp).2 h1
        omega
      · simp only [List.mem_singleton] at hp
        subst hp; simp [hab]
    · obtain ⟨A, C, h1, h2⟩ := wg_split hab s hj K h'
      refine ⟨A, C ++ [⟨b, FreeGroup.of () ^ (s + K + 1)⟩, ⟨a, FreeGroup.of ()⟩],
        by simp [wg, h1], ?_⟩
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | rfl | rfl
      · exact h2 p (by simp [hp])
      · exact h2 p (by simp [hp])
      · simp only [ex_pow]; omega
      · simp [hab]

omit [DecidableEq α] in
lemma wg_once {a b : α} (hab : a ≠ b) (s K : ℕ) {j : ℕ} (hj : s < j) (hj' : j ≤ s + K) :
    Once b j (wg a b s K) := ⟨wg_val hab s K, wg_split hab s hj K hj'⟩
end multi
end Palette.Internal.Merz
