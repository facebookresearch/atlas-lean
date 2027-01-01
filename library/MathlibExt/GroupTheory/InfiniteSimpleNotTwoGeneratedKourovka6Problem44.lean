/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Free
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite

/-!
# Infinite simple groups without generating pairs (Kourovka 6.44)

The theorem `existsFGInfiniteSimpleNotTwoGenerated_holds` gives a finitely generated infinite simple
group that has no generating pair.

The group used here consists of permutations of `F × Fin 8`, where `F` is a free group of finite
rank with a strictly decreasing sequence `N 0 = ⊤ > N 1 > ...` of normal subgroups of finite index
that have trivial intersection. Let `C` be the set of the elements of `F` that lie in `N (2 * j)`
and not in `N (2 * j + 1)` for some `j`. The generators are the even permutations of the eight
copies of `F`, applied over all of `F` or over `C` only, and the permutations that multiply one copy
of `F` on the left by a free generator and another copy by its inverse.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.44 (J. Wiegold)
(not read; unverified).

UnsolvedMath record UM-00700387 (`KOU-6.44`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.InfiniteSimpleNotTwoGeneratedKourovka6Problem44Wanted

@[expose] public section

/-- The proposition that some finitely generated infinite simple group has no generating pair:
whatever elements `a` and `b` of the group are chosen, they generate a proper subgroup. Asking for
such a group is Kourovka Problem 6.44 (J. Wiegold).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.44 (J. Wiegold)
(not read; unverified). -/
def existsFGInfiniteSimpleNotTwoGenerated : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ IsSimpleGroup G ∧
    ∀ a b : G, Subgroup.closure {a, b} ≠ ⊤

end

open Equiv Subgroup
open scoped commutatorElement Pointwise

/-! ### The even layers of a sequence of subgroups -/

section Tower

variable {F : Type*} [Group F] {N : ℕ → Subgroup F}

/-- A strictly decreasing sequence of normal subgroups of finite index, starting with the whole
group and with trivial intersection. -/
private structure Tower (N : ℕ → Subgroup F) : Prop where
  normal : ∀ k, (N k).Normal
  finiteIndex : ∀ k, (N k).FiniteIndex
  zero : N 0 = ⊤
  lt : ∀ k, N (k + 1) < N k
  sep : ∀ x, x ≠ 1 → ∃ k, x ∉ N k

/-- The elements that lie in `N (2 * j)` and not in `N (2 * j + 1)` for some `j`. -/
private def evenLayers (N : ℕ → Subgroup F) : Set F :=
  {x | ∃ j, x ∈ N (2 * j) ∧ x ∉ N (2 * j + 1)}

private lemma one_notMem_evenLayers : (1 : F) ∉ evenLayers N :=
  fun ⟨_, _, h⟩ => h (one_mem _)

namespace Tower

private lemma anti (h : Tower N) : Antitone N :=
  antitone_nat_of_succ_le fun k => (h.lt k).le

private lemma mem_even (h : Tower N) {x : F} {l : ℕ} (hx : x ∈ N l) (hx' : x ∉ N (l + 1)) :
    x ∈ evenLayers N ↔ Even l := by
  constructor
  · rintro ⟨j, hj, hj'⟩
    have h1 : 2 * j < l + 1 := by
      by_contra hc
      exact hx' (h.anti (not_lt.mp hc) hj)
    have h2 : l < 2 * j + 1 := by
      by_contra hc
      exact hj' (h.anti (not_lt.mp hc) hx)
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, by rwa [two_mul], by rwa [two_mul]⟩

private lemma mul_right_mem (h : Tower N) {x n : F} {k : ℕ} (hx : x ∉ N k) (hn : n ∈ N k) :
    x * n ∈ evenLayers N ↔ x ∈ evenLayers N := by
  have key : ∀ {y m : F}, y ∉ N k → m ∈ N k → y ∈ evenLayers N → y * m ∈ evenLayers N := by
    rintro y m hy hm ⟨j, hj, hj'⟩
    have hk : 2 * j + 1 ≤ k := by
      by_contra hc
      exact hy (h.anti (by omega) hj)
    exact ⟨j, mul_mem hj (h.anti (by omega) hm),
      fun hc => hj' ((mul_mem_cancel_right (h.anti hk hm)).mp hc)⟩
  refine ⟨fun hc => ?_, key hx hn⟩
  simpa using key (mt (mul_mem_cancel_right hn).mp hx) (inv_mem hn) hc

private lemma sep_finset (h : Tower N) (S : Finset F) :
    ∃ k₀, ∀ k ≥ k₀, ∀ q ∈ S, q ≠ 1 → q ∉ N k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    by_cases ha : a = 1
    · refine ⟨k₀, fun k hk q hq hq1 => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact absurd ha hq1
      · exact hk₀ k hk q hq hq1
    · obtain ⟨k₁, hk₁⟩ := h.sep a ha
      refine ⟨max k₀ k₁, fun k hk q hq hq1 => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fun hc => hk₁ (h.anti ((le_max_right _ _).trans hk) hc)
      · exact hk₀ k ((le_max_left _ _).trans hk) q hq hq1

private lemma sep_pairs (h : Tower N) (S : Finset F) :
    ∃ k₀, ∀ k ≥ k₀, ∀ q ∈ S, ∀ p ∈ S, q ≠ p → q * p⁻¹ ∉ N k := by
  classical
  obtain ⟨k₀, hk₀⟩ := h.sep_finset (Finset.image₂ (fun q p => q * p⁻¹) S S)
  exact ⟨k₀, fun k hk q hq p hp hqp => hk₀ k hk _ (Finset.mem_image₂_of_mem hq hp)
    (by rwa [Ne, mul_inv_eq_one])⟩

/-- Every finite pattern of the even layers recurs on a whole coset. -/
private lemma recur (h : Tower N) (S : Finset F) (x : F) :
    ∃ y K, ∀ n ∈ N K, ∀ q ∈ S, (q * (y * n) ∈ evenLayers N ↔ q * x ∈ evenLayers N) := by
  obtain ⟨k, hk⟩ := h.sep_pairs S
  specialize hk k le_rfl
  by_cases hS : ∃ p ∈ S, p * x ∈ N k
  · obtain ⟨p, hp, hpx⟩ := hS
    obtain ⟨l, hkl, hl⟩ : ∃ l, k ≤ l ∧ (Even l ↔ p * x ∈ evenLayers N) := by
      by_cases hc : p * x ∈ evenLayers N <;> rcases Nat.even_or_odd k with hk' | hk'
      · exact ⟨k, le_rfl, by simp [hc, hk']⟩
      · exact ⟨k + 1, by omega, by simp [hc, hk'.add_one]⟩
      · exact ⟨k + 1, by omega, by simp [hc, hk'.add_one]⟩
      · exact ⟨k, le_rfl, by simp [hc, hk']⟩
    obtain ⟨w, hw, hw'⟩ := IsConcreteLE.exists_of_lt (h.lt l)
    refine ⟨p⁻¹ * w, l + 1, fun n hn q hq => ?_⟩
    have hwn : w * n ∈ N l := mul_mem hw (h.anti (by omega) hn)
    by_cases hqp : q = p
    · subst hqp
      rw [show q * (q⁻¹ * w * n) = w * n by group, ← hl]
      exact h.mem_even hwn fun hc => hw' ((mul_mem_cancel_right hn).mp hc)
    · have hqp' := hk q hq p hp hqp
      rw [show q * (p⁻¹ * w * n) = q * p⁻¹ * (w * n) by group,
        show q * x = q * p⁻¹ * (p * x) by group, h.mul_right_mem hqp' (h.anti hkl hwn),
        h.mul_right_mem hqp' hpx]
  · push Not at hS
    refine ⟨x, k, fun n hn q hq => ?_⟩
    rw [← mul_assoc, h.mul_right_mem (hS q hq) hn]

/-- The even layers outside `N k` have the same finite patterns as the even layers. -/
private lemma approx (h : Tower N) (S : Finset F) :
    ∃ k₀, ∀ k ≥ k₀, ∀ x, ∃ y, ∀ q ∈ S,
      (q * x ∈ evenLayers N \ (N k : Set F) ↔ q * y ∈ evenLayers N) := by
  obtain ⟨k₀, hk₀⟩ := h.sep_pairs S
  refine ⟨k₀, fun k hk x => ?_⟩
  specialize hk₀ k hk
  by_cases hS : ∃ p ∈ S, p * x ∈ N k
  · obtain ⟨p, hp, hpx⟩ := hS
    refine ⟨p⁻¹, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      simp [hpx, one_notMem_evenLayers]
    · have hqp' := hk₀ q hq p hp hqp
      have hqx : q * x = q * p⁻¹ * (p * x) := by group
      have hqx' : q * x ∉ N k := by
        rw [hqx]
        exact mt (mul_mem_cancel_right hpx).mp hqp'
      rw [Set.mem_sdiff, SetLike.mem_coe, and_iff_left hqx', hqx, h.mul_right_mem hqp' hpx]
  · push Not at hS
    exact ⟨x, fun q hq => by simp [hS q hq]⟩

end Tower

end Tower

/-! ### Permutations of the sheets of `F × D` -/

section Sheets

variable {F D : Type*}

open Classical in
/-- Over the points of `U`, permute the sheets `F × {i}` by `π`. -/
private noncomputable def sheets (U : Set F) : Perm D →* Perm (F × D) where
  toFun π := Equiv.prodCongrRight fun z => if z ∈ U then π else 1
  map_one' := by ext1 ⟨z, i⟩; simp
  map_mul' π ρ := by
    ext1 ⟨z, i⟩
    by_cases hz : z ∈ U <;> simp [hz]

private lemma sheets_of_mem {U : Set F} {z : F} (hz : z ∈ U) (π : Perm D) (i : D) :
    sheets U π (z, i) = (z, π i) := by
  simp [sheets, hz]

private lemma sheets_of_notMem {U : Set F} {z : F} (hz : z ∉ U) (π : Perm D) (i : D) :
    sheets U π (z, i) = (z, i) := by
  simp [sheets, hz]

private lemma sheets_of_fixed (U : Set F) {π : Perm D} {i : D} (hi : π i = i) (z : F) :
    sheets U π (z, i) = (z, i) := by
  by_cases hz : z ∈ U
  · rw [sheets_of_mem hz, hi]
  · exact sheets_of_notMem hz _ _

private lemma sheets_empty (π : Perm D) : sheets (∅ : Set F) π = 1 := by
  ext1 ⟨z, i⟩
  simp [sheets_of_notMem]

private lemma sheets_compl (U : Set F) (π : Perm D) :
    sheets Uᶜ π = sheets Set.univ π * (sheets U π)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext1 ⟨z, i⟩
  by_cases hz : z ∈ U
  · rw [Perm.mul_apply, sheets_of_mem hz, sheets_of_notMem (by simpa), sheets_of_mem trivial]
  · rw [Perm.mul_apply, sheets_of_notMem hz, sheets_of_mem (by simpa), sheets_of_mem trivial]

private lemma sheets_union (U V : Set F) (π : Perm D) :
    sheets (U ∪ V) π = sheets U π * sheets (V ∩ Uᶜ) π := by
  ext1 ⟨z, i⟩
  by_cases hU : z ∈ U
  · rw [Perm.mul_apply, sheets_of_notMem (U := V ∩ Uᶜ) (by simp [hU]), sheets_of_mem hU,
      sheets_of_mem (Or.inl hU)]
  · by_cases hV : z ∈ V
    · rw [Perm.mul_apply, sheets_of_mem (U := V ∩ Uᶜ) ⟨hV, hU⟩, sheets_of_notMem hU,
        sheets_of_mem (Or.inr hV)]
    · rw [Perm.mul_apply, sheets_of_notMem (U := V ∩ Uᶜ) (by simp [hV]), sheets_of_notMem hU,
        sheets_of_notMem (by simp [hU, hV])]

private lemma commutator_sheets (U V : Set F) (π ρ : Perm D) :
    ⁅sheets U π, sheets V ρ⁆ = sheets (U ∩ V) ⁅π, ρ⁆ := by
  ext1 ⟨z, i⟩
  simp only [commutatorElement_def, ← map_inv, Perm.mul_apply]
  by_cases hU : z ∈ U <;> by_cases hV : z ∈ V
  · rw [sheets_of_mem hV, sheets_of_mem hU, sheets_of_mem hV, sheets_of_mem hU,
      sheets_of_mem (U := U ∩ V) ⟨hU, hV⟩]
    rfl
  · rw [sheets_of_notMem hV, sheets_of_mem hU, sheets_of_notMem hV, sheets_of_mem hU,
      sheets_of_notMem (U := U ∩ V) (fun h => hV h.2), Perm.inv_def, apply_symm_apply]
  · rw [sheets_of_mem hV, sheets_of_notMem hU, sheets_of_mem hV, sheets_of_notMem hU,
      sheets_of_notMem (U := U ∩ V) (fun h => hU h.1), Perm.inv_def, apply_symm_apply]
  · rw [sheets_of_notMem hV, sheets_of_notMem hU, sheets_of_notMem hV, sheets_of_notMem hU,
      sheets_of_notMem (U := U ∩ V) (fun h => hU h.1)]

private lemma exists_two [Finite D] {s : Finset D} (hs : s.card + 2 ≤ Nat.card D) :
    ∃ a ∉ s, ∃ b ∉ s, a ≠ b := by
  classical
  have := Fintype.ofFinite D
  have h : 1 < sᶜ.card := by
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card]
    omega
  simpa using Finset.one_lt_card.mp h

variable [Fintype D] [DecidableEq D]

private lemma swap_mul_swap_mem {i a b : D} (ha : a ≠ i) (hb : b ≠ i) :
    swap i a * swap i b ∈ alternatingGroup D :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨i, a, ha.symm, rfl⟩ ⟨i, b, hb.symm, rfl⟩

/-- The sets `U ⊆ F` such that `H` contains every even permutation of the sheets over `U`. -/
private def dom (H : Subgroup (Perm (F × D))) : Set (Set F) :=
  {U | ∀ π ∈ alternatingGroup D, sheets U π ∈ H}

private lemma conj_mem_of_le_normalizer {P : Type*} [Group P] {M G : Subgroup P}
    (hM : G ≤ normalizer (M : Set P)) {g m : P} (hg : g ∈ G) (hm : m ∈ M) : g * m * g⁻¹ ∈ M :=
  (mem_normalizer_iff.mp (hM hg) m).mp hm

private lemma commutator_mem_of_le_normalizer {P : Type*} [Group P] {M G : Subgroup P}
    (hM : G ≤ normalizer (M : Set P)) {g m : P} (hm : m ∈ M) (hg : g ∈ G) : ⁅m, g⁆ ∈ M := by
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc g]
  exact mul_mem hm (conj_mem_of_le_normalizer hM hg (inv_mem hm))

/-- An even permutation taking `i` to `j`. -/
private lemma exists_mem_alternatingGroup_apply_eq (hD : 4 ≤ Nat.card D) (i j : D) :
    ∃ π ∈ alternatingGroup D, π i = j := by
  by_cases hij : i = j
  · exact ⟨1, one_mem _, hij⟩
  · obtain ⟨m, hm, -⟩ := exists_two (D := D) (s := {i, j})
      ((Nat.add_le_add_right Finset.card_le_two 2).trans hD)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    refine ⟨_, swap_mul_swap_mem hm.1 (Ne.symm hij), ?_⟩
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hm.2)]

variable {M G : Subgroup (Perm (F × D))}

private lemma empty_mem_dom : ∅ ∈ dom M := fun π _ => by
  rw [sheets_empty]
  exact one_mem _

private lemma inter_mem_dom (hD : 5 ≤ Nat.card D) (hM : G ≤ normalizer (M : Set (Perm (F × D))))
    {U V : Set F} (hU : U ∈ dom M) (hV : V ∈ dom G) : U ∩ V ∈ dom M := by
  suffices h : alternatingGroup D ≤ M.comap (sheets (U ∩ V)) from h
  rw [← commutator_alternatingGroup_eq_self hD, commutator_le]
  intro π hπ ρ hρ
  rw [mem_comap, ← commutator_sheets]
  exact commutator_mem_of_le_normalizer hM (hU π hπ) (hV ρ hρ)

private lemma compl_mem_dom (h : Set.univ ∈ dom G) {U : Set F} (hU : U ∈ dom G) :
    Uᶜ ∈ dom G := by
  intro π hπ
  rw [sheets_compl]
  exact mul_mem (h π hπ) (inv_mem (hU π hπ))

private lemma union_mem_dom (hD : 5 ≤ Nat.card D) (hM : G ≤ normalizer (M : Set (Perm (F × D))))
    (h : Set.univ ∈ dom G) {U V : Set F} (hU : U ∈ dom M) (hU' : U ∈ dom G) (hV : V ∈ dom M) :
    U ∪ V ∈ dom M := by
  intro π hπ
  rw [sheets_union]
  exact mul_mem (hU π hπ) (inter_mem_dom hD hM hV (compl_mem_dom h hU') π hπ)

end Sheets

/-! ### Translations of the sheets of `F × D` -/

section Slide

variable {F D : Type*} [Group F]

/-- Translate the sheet `F × {i}` by `σ i`. -/
private def slide : (D → F) →* Perm (F × D) where
  toFun σ :=
    { toFun := fun p => (σ p.2 * p.1, p.2)
      invFun := fun p => ((σ p.2)⁻¹ * p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  map_one' := by ext1 p; simp
  map_mul' σ τ := by ext1 p; simp [mul_assoc]

private lemma slide_apply (σ : D → F) (z : F) (i : D) : slide σ (z, i) = (σ i * z, i) := rfl

private lemma conj_slide_sheets {σ : D → F} {s : F} {π : Perm D} {l : D} (hl : π l = l)
    (hσ : ∀ i ≠ l, σ i = s) (U : Set F) :
    slide σ * sheets U π * (slide σ)⁻¹ = sheets (s • U) π := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 ⟨z, i⟩
  by_cases hi : i = l
  · subst hi
    rw [Perm.mul_apply, Perm.mul_apply, sheets_of_fixed _ hl, slide_apply, sheets_of_fixed _ hl]
  · have hi' : π i ≠ l := fun h => hi (π.injective (h.trans hl.symm))
    have hmem : σ i * z ∈ s • U ↔ z ∈ U := by
      rw [hσ i hi, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left]
    by_cases hz : z ∈ U
    · rw [Perm.mul_apply, Perm.mul_apply, sheets_of_mem hz, slide_apply, slide_apply,
        sheets_of_mem (hmem.mpr hz), hσ _ hi, hσ _ hi']
    · rw [Perm.mul_apply, Perm.mul_apply, sheets_of_notMem hz, slide_apply,
        sheets_of_notMem (mt hmem.mp hz)]

private lemma conj_sheets_slide (σ : D → F) (π : Perm D) :
    sheets Set.univ π * slide σ * (sheets Set.univ π)⁻¹ = slide (σ ∘ ⇑π⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 ⟨z, i⟩
  simp [sheets_of_mem, slide_apply]

variable [DecidableEq D]

/-- `s` on the sheet `i` and `s⁻¹` on the sheet `j`. -/
private def twist (i j : D) (s : F) : D → F :=
  Pi.mulSingle i s * Pi.mulSingle j s⁻¹

private lemma twist_apply_of_ne {i j l : D} (s : F) (hi : l ≠ i) (hj : l ≠ j) :
    twist i j s l = 1 := by
  simp [twist, hi, hj]

private lemma twist_apply_left {i j : D} (s : F) (h : i ≠ j) : twist i j s i = s := by
  simp [twist, h]

private lemma twist_apply_right {i j : D} (s : F) (h : i ≠ j) : twist i j s j = s⁻¹ := by
  simp [twist, h.symm]

private lemma twist_inv {i j : D} (s : F) (h : i ≠ j) : twist i j s⁻¹ = twist j i s := by
  rw [twist, twist, inv_inv]
  exact Pi.mulSingle_commute h _ _

variable {M G : Subgroup (Perm (F × D))}

/-- A group containing the opposite translations by `s` of any two sheets contains, for every
sheet `l`, a translation of all other sheets by `s`. -/
private lemma exists_slide_mem [Finite D] {s : F}
    (hs : ∀ i j : D, i ≠ j → slide (twist i j s) ∈ G) (l : D) :
    ∃ σ : D → F, (∀ i ≠ l, σ i = s) ∧ slide σ ∈ G := by
  have := Fintype.ofFinite D
  suffices h : ∀ J : Finset D, l ∉ J → ∃ σ : D → F, (∀ i ∈ J, σ i = s) ∧
      (∀ i ∉ J, i ≠ l → σ i = 1) ∧ slide σ ∈ G by
    obtain ⟨σ, h₁, -, h₂⟩ := h (Finset.univ.erase l) (by simp)
    exact ⟨σ, fun i hi => h₁ i (by simp [hi]), h₂⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by simp, by simp, by simp⟩
  | insert j J hj ih =>
    intro hl
    rw [Finset.mem_insert, not_or] at hl
    obtain ⟨σ, h₁, h₂, h₃⟩ := ih hl.2
    refine ⟨σ * twist j l s, fun i hi => ?_, fun i hi hil => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Pi.mul_apply, h₂ _ hj (Ne.symm hl.1), twist_apply_left _ (Ne.symm hl.1), one_mul]
      · rw [Pi.mul_apply, h₁ _ hi, twist_apply_of_ne _ (ne_of_mem_of_not_mem hi hj)
          (ne_of_mem_of_not_mem hi hl.2), mul_one]
    · rw [Finset.mem_insert, not_or] at hi
      rw [Pi.mul_apply, h₂ _ hi.2 hil, twist_apply_of_ne _ hi.1 hil, one_mul]
    · rw [map_mul]
      exact mul_mem h₃ (hs _ _ (Ne.symm hl.1))

private lemma smul_mem_dom [Fintype D] (hD : 4 ≤ Nat.card D)
    (hM : G ≤ normalizer (M : Set (Perm (F × D)))) {s : F}
    (hs : ∀ i j : D, i ≠ j → slide (twist i j s) ∈ G) {U : Set F} (hU : U ∈ dom M) :
    s • U ∈ dom M := by
  suffices h : alternatingGroup D ≤ M.comap (sheets (s • U)) from h
  rw [← Perm.closure_three_cycles_eq_alternating, closure_le]
  intro π hπ
  obtain ⟨l, hl⟩ : ∃ l, l ∉ π.support := by
    by_contra! h
    have h3 := Perm.IsThreeCycle.card_support hπ
    rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ, ← Nat.card_eq_fintype_card] at h3
    omega
  obtain ⟨σ, hσ, hG⟩ := exists_slide_mem hs l
  rw [SetLike.mem_coe, mem_comap, ← conj_slide_sheets (Perm.notMem_support.mp hl) hσ]
  exact conj_mem_of_le_normalizer hM hG (hU π (Perm.IsThreeCycle.mem_alternatingGroup hπ))

end Slide

/-! ### The group -/

section Group

variable {F α : Type*} [Group F] (D : Type*) [Fintype D] [DecidableEq D]

/-- The even permutations of the sheets, over all of `F` and over the set `C`, and the opposite
translations of two sheets by a member of the family `S`. -/
private noncomputable def gen (S : α → F) (C : Set F) :
    alternatingGroup D ⊕ alternatingGroup D ⊕ D × D × α → Perm (F × D)
  | .inl π => sheets Set.univ π.1
  | .inr (.inl π) => sheets C π.1
  | .inr (.inr (i, j, a)) => slide (twist i j (S a))

/-- The group generated by the permutations `gen D S C`. -/
private noncomputable def grp (S : α → F) (C : Set F) : Subgroup (Perm (F × D)) :=
  closure (Set.range (gen D S C))

variable {D} {S : α → F} {C : Set F}

private lemma univ_mem_dom_grp : Set.univ ∈ dom (grp D S C) :=
  fun π hπ => subset_closure ⟨.inl ⟨π, hπ⟩, rfl⟩

private lemma self_mem_dom_grp : C ∈ dom (grp D S C) :=
  fun π hπ => subset_closure ⟨.inr (.inl ⟨π, hπ⟩), rfl⟩

private lemma slide_mem_grp (i j : D) (a : α) : slide (twist i j (S a)) ∈ grp D S C :=
  subset_closure ⟨.inr (.inr (i, j, a)), rfl⟩

private lemma smul_mem_dom_grp (hD : 4 ≤ Nat.card D) (hS : closure (Set.range S) = ⊤)
    {M : Subgroup (Perm (F × D))} (hM : grp D S C ≤ normalizer (M : Set (Perm (F × D)))) (s : F)
    {U : Set F} (hU : U ∈ dom M) : s • U ∈ dom M := by
  have hs : s ∈ closure (Set.range S) := hS ▸ mem_top s
  induction hs using closure_induction'' generalizing U with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact smul_mem_dom hD hM (fun i j _ => slide_mem_grp i j a) hU
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine smul_mem_dom hD hM (fun i j hij => ?_) hU
    rw [twist_inv _ hij]
    exact slide_mem_grp j i a
  | one => rwa [one_smul]
  | mul x y _ _ hx hy =>
    rw [mul_smul]
    exact hx (hy hU)

/-- The group generated by `gen D S (evenLayers N)` contains every even permutation of the sheets
over each `N k`. -/
private lemma Tower.mem_dom {N : ℕ → Subgroup F} (h : Tower N) (hD : 5 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) (k : ℕ) :
    (N k : Set F) ∈ dom (grp D S (evenLayers N)) := by
  induction k with
  | zero =>
    rw [h.zero, coe_top]
    exact univ_mem_dom_grp
  | succ k ih =>
    obtain ⟨A, hA, hA'⟩ : ∃ A ∈ dom (grp D S (evenLayers N)),
        ∀ x, x ∈ A ↔ x ∈ N k ∧ (x ∈ evenLayers N ↔ ¬ Even k) := by
      by_cases hk : Even k
      · exact ⟨_, inter_mem_dom hD le_normalizer ih
          (compl_mem_dom univ_mem_dom_grp self_mem_dom_grp), by simp [hk]⟩
      · exact ⟨_, inter_mem_dom hD le_normalizer ih self_mem_dom_grp, by simp [hk]⟩
    have hsub : ∀ x ∈ A, x ∈ N (k + 1) := by
      intro x hx
      rw [hA'] at hx
      by_contra hc
      have := h.mem_even hx.1 hc
      tauto
    have hsup : ∀ x ∈ N (k + 1), x ∉ N (k + 1 + 1) → x ∈ A := by
      intro x hx hx'
      rw [hA', h.mem_even hx hx', Nat.even_add_one]
      exact ⟨h.anti k.le_succ hx, Iff.rfl⟩
    obtain ⟨v, hv, hv'⟩ := IsConcreteLE.exists_of_lt (h.lt (k + 1))
    have hvA : v • A ∈ dom (grp D S (evenLayers N)) :=
      smul_mem_dom_grp (by omega) hS le_normalizer v hA
    have hN : (N (k + 1) : Set F) = A ∪ v • A := by
      ext x
      rw [Set.mem_union, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
      constructor
      · intro hx
        by_cases hx' : x ∈ N (k + 1 + 1)
        · exact Or.inr (hsup _ (mul_mem (inv_mem hv) hx) fun hc =>
            hv' (inv_mem_iff.mp ((mul_mem_cancel_right hx').mp hc)))
        · exact Or.inl (hsup x hx hx')
      · rintro (hx | hx)
        · exact hsub x hx
        · exact (mul_mem_cancel_left (inv_mem hv)).mp (hsub _ hx)
    rw [hN]
    exact union_mem_dom hD le_normalizer univ_mem_dom_grp hA hA hvA

end Group

/-! ### Families of permutations that depend locally on a subset of `F` -/

section Local

variable {F D : Type*} [Group F]

/-- A family of permutations of `F × D` indexed by the subsets of `F` is local if it moves
`(y, i)` to `(u * y, j)`, where `u` and `j` depend only on `i` and on the intersection of the
subset with a finite neighbourhood of `y`. -/
private def localGroup (F D : Type*) [Group F] : Subgroup (Set F → Perm (F × D)) where
  carrier := {θ | ∃ T : Finset F, ∀ C C' : Set F, ∀ y y' : F,
    (∀ q ∈ T, (q * y ∈ C ↔ q * y' ∈ C')) → ∀ i, ∃ u ∈ T, ∃ j,
      θ C (y, i) = (u * y, j) ∧ θ C' (y', i) = (u * y', j)}
  one_mem' := ⟨{1}, fun C C' y y' _ i => ⟨1, by simp, i, by simp, by simp⟩⟩
  mul_mem' := by
    classical
    rintro θ η ⟨T, hT⟩ ⟨R, hR⟩
    refine ⟨R ∪ Finset.image₂ (· * ·) T R, fun C C' y y' h i => ?_⟩
    obtain ⟨u, hu, j, h₁, h₂⟩ := hR C C' y y' (fun q hq => h q (Finset.mem_union_left _ hq)) i
    obtain ⟨v, hv, l, h₃, h₄⟩ := hT C C' (u * y) (u * y') (fun q hq => by
      rw [← mul_assoc, ← mul_assoc]
      exact h _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hq hu))) j
    exact ⟨v * u, Finset.mem_union_right _ (Finset.mem_image₂_of_mem hv hu), l,
      by rw [Pi.mul_apply, Perm.mul_apply, h₁, h₃, mul_assoc],
      by rw [Pi.mul_apply, Perm.mul_apply, h₂, h₄, mul_assoc]⟩
  inv_mem' := by
    classical
    rintro θ ⟨T, hT⟩
    refine ⟨T.image (·⁻¹) ∪ Finset.image₂ (fun q u => q * u⁻¹) T T, fun C C' y y' h i => ?_⟩
    obtain ⟨⟨w, j⟩, hw⟩ := (θ C).surjective (y, i)
    obtain ⟨u, hu, l, h₁, -⟩ := hT C C w w (fun _ _ => Iff.rfl) j
    rw [hw, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨v, -, l, h₂, h₃⟩ := hT C C' w (u⁻¹ * y') (fun q hq => by
      have := h (q * u⁻¹) (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hq hu))
      rwa [mul_assoc, mul_assoc, inv_mul_cancel_left] at this) j
    rw [hw, Prod.mk.injEq, mul_left_inj] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    refine ⟨u⁻¹, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), j, ?_, ?_⟩
    · rw [Pi.inv_apply, Perm.inv_eq_iff_eq, inv_mul_cancel_left, hw]
    · rw [Pi.inv_apply, Perm.inv_eq_iff_eq, h₃, mul_inv_cancel_left]

variable {α : Type*} [Fintype D] [DecidableEq D]

private lemma gen_mem_localGroup (S : α → F)
    (x : alternatingGroup D ⊕ alternatingGroup D ⊕ D × D × α) :
    (fun C => gen D S C x) ∈ localGroup F D := by
  classical
  rcases x with π | π | ⟨i, j, a⟩
  · exact ⟨{1}, fun C C' y y' _ l => ⟨1, by simp, π.1 l, by simp [gen, sheets_of_mem],
      by simp [gen, sheets_of_mem]⟩⟩
  · refine ⟨{1}, fun C C' y y' h l => ?_⟩
    have h' : y ∈ C ↔ y' ∈ C' := by simpa using h 1 (by simp)
    by_cases hy : y ∈ C
    · exact ⟨1, by simp, π.1 l, by simp [gen, sheets_of_mem, hy],
        by simp [gen, sheets_of_mem, h'.mp hy]⟩
    · exact ⟨1, by simp, l, by simp [gen, sheets_of_notMem, hy],
        by simp [gen, sheets_of_notMem, mt h'.mpr hy]⟩
  · exact ⟨Finset.univ.image (twist i j (S a)), fun C C' y y' _ l =>
      ⟨twist i j (S a) l, by simp, l, rfl, rfl⟩⟩

end Local

/-! ### Simplicity -/

section Simple

variable {F α : Type*} [Group F] {D : Type*} [Fintype D] [DecidableEq D] {S : α → F}

variable (D S) in
/-- The families of permutations generated by `gen D S`, with the set `C` as a parameter. -/
private noncomputable def family : Subgroup (Set F → Perm (F × D)) :=
  closure (Set.range fun x C => gen D S C x)

private lemma family_le : family D S ≤ localGroup F D := by
  rw [family, closure_le]
  rintro _ ⟨x, rfl⟩
  exact gen_mem_localGroup S x

private lemma grp_eq_map (C : Set F) :
    grp D S C = (family D S).map (Pi.evalMonoidHom (fun _ => Perm (F × D)) C) := by
  rw [family, MonoidHom.map_closure, ← Set.range_comp]
  rfl

private lemma exists_pattern {C : Set F} {g : Perm (F × D)} (hg : g ∈ grp D S C) (x : F) :
    ∃ T : Finset F, ∀ z, (∀ q ∈ T, (q * z ∈ C ↔ q * x ∈ C)) →
      ∀ i, g (z, i) = ((g (x, i)).1 * x⁻¹ * z, (g (x, i)).2) := by
  rw [grp_eq_map] at hg
  obtain ⟨θ, hθ, rfl⟩ := hg
  obtain ⟨T, hT⟩ := family_le hθ
  refine ⟨T, fun z hz i => ?_⟩
  obtain ⟨u, -, j, h₁, h₂⟩ := hT C C z x hz i
  simp [h₁, h₂]

omit [Fintype D] in
private lemma swap_mul_swap_apply {i a b l : D} (hi : l ≠ i) (ha : l ≠ a) (hb : l ≠ b) :
    (swap i a * swap i b) l = l := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hi hb, swap_apply_of_ne_of_ne hi ha]

private lemma commutator_inv_eq_conj {P : Type*} [Group P] {g h k : P}
    (hc : Commute (g * h * g⁻¹) k) :
    ⁅h⁻¹, k⁆ = (g * h * g⁻¹)⁻¹ * ⁅⁅g, h⁆, k⁆ * (g * h * g⁻¹)⁻¹⁻¹ := by
  have hc' : (g * h * g⁻¹)⁻¹ * k⁻¹ * (g * h * g⁻¹) = k⁻¹ := by
    rw [hc.inv_inv.eq, inv_mul_cancel_right]
  calc ⁅h⁻¹, k⁆ = h⁻¹ * k * h * ((g * h * g⁻¹)⁻¹ * k⁻¹ * (g * h * g⁻¹)) := by
        rw [hc', commutatorElement_def, inv_inv]
    _ = _ := by
        rw [commutatorElement_def, commutatorElement_def]
        group

variable {N : ℕ → Subgroup F}

/-- A nontrivial normal subgroup contains every even permutation of the sheets over some coset of
some `N K`. -/
private lemma exists_coset_mem_dom (h : Tower N) (hD : 8 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) {M : Subgroup (Perm (F × D))}
    (hMG : M ≤ grp D S (evenLayers N))
    (hM : grp D S (evenLayers N) ≤ normalizer (M : Set (Perm (F × D)))) (hne : M ≠ ⊥) :
    ∃ (y : F) (K : ℕ), y • (N K : Set F) ∈ dom M := by
  classical
  obtain ⟨⟨g, hg⟩, hg1⟩ := ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨⟨x, i⟩, hxi⟩ : ∃ p, g p ≠ p := by
    by_contra! hc
    exact hg1 (Subtype.ext (Equiv.ext hc))
  obtain ⟨T, hT⟩ := exists_pattern (hMG hg) x
  obtain ⟨y, K₀, hy⟩ := h.recur T x
  let u : D → F := fun l => (g (x, l)).1 * x⁻¹
  let t : D → D := fun l => (g (x, l)).2
  have hut : ∀ l, u l = 1 → g (x, l) = (x, t l) := fun l hl =>
    Prod.ext (mul_inv_eq_one.mp hl) rfl
  obtain ⟨K₁, hK₁⟩ := h.sep_finset (Finset.univ.image u)
  let K := max K₀ K₁
  refine ⟨y, K, ?_⟩
  set W : Set F := y • (N K : Set F) with hWdef
  have hWmem : ∀ z, z ∈ W ↔ y⁻¹ * z ∈ N K := fun z => by
    rw [hWdef, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
  have hWG : W ∈ dom (grp D S (evenLayers N)) :=
    smul_mem_dom_grp (by omega) hS le_normalizer y (h.mem_dom (by omega) hS K)
  have hgW : ∀ z ∈ W, ∀ l, g (z, l) = (u l * z, t l) := by
    intro z hz l
    refine hT z (fun q hq => ?_) l
    have := hy (y⁻¹ * z) (h.anti (le_max_left _ _) ((hWmem z).mp hz)) q hq
    rwa [mul_inv_cancel_left] at this
  have huW : ∀ z ∈ W, ∀ l, u l * z ∈ W → u l = 1 := by
    intro z hz l hl
    by_contra hc
    refine hK₁ K (le_max_right _ _) (u l) (by simp) hc ?_
    rw [hWmem] at hz hl
    have := h.normal K
    have h₁ : y⁻¹ * u l * y ∈ N K := by
      rw [show y⁻¹ * (u l * z) = y⁻¹ * u l * y * (y⁻¹ * z) by group] at hl
      exact (mul_mem_cancel_right hz).mp hl
    simpa [mul_assoc] using this.conj_mem _ h₁ y
  -- choose two three-cycles of sheets with only the sheet `i` in common
  have hB : (Finset.univ.filter fun l => u l = 1 ∧ t l = i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := (hut a ha.1).trans ((ha.2.trans hb.2.symm) ▸ (hut b hb.1).symm)
    exact congrArg Prod.snd (g.injective this)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_two
    (s := insert i (Finset.univ.filter fun l => u l = 1 ∧ t l = i))
    ((Nat.add_le_add_right (Finset.card_insert_le _ _) 2).trans (by omega))
  obtain ⟨d, hd, e, he, hde⟩ := exists_two (s := {i, a, b, t i, t a, t b})
    ((Nat.add_le_add_right Finset.card_le_six 2).trans hD)
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_and, Finset.mem_singleton] at ha hb hd he
  have hα : swap i a * swap i b ∈ alternatingGroup D := swap_mul_swap_mem ha.1 hb.1
  have hβ : swap i d * swap i e ∈ alternatingGroup D := swap_mul_swap_mem hd.1 he.1
  have hdisj : Perm.Disjoint (g * sheets W (swap i a * swap i b) * g⁻¹)
      (sheets W (swap i d * swap i e)) := by
    rintro ⟨z, m⟩
    by_cases hz : z ∈ W
    swap
    · exact Or.inr (sheets_of_notMem hz _ _)
    by_cases hm : m = i ∨ m = d ∨ m = e
    swap
    · simp only [not_or] at hm
      exact Or.inr (sheets_of_fixed _ (swap_mul_swap_apply hm.1 hm.2.1 hm.2.2) _)
    left
    obtain ⟨⟨w, l⟩, hw⟩ := g.surjective (z, m)
    rw [Perm.mul_apply, Perm.mul_apply, ← hw, Perm.inv_def, symm_apply_apply]
    congr 1
    by_cases hwW : w ∈ W
    swap
    · exact sheets_of_notMem hwW _ _
    by_cases hl : l = i ∨ l = a ∨ l = b
    swap
    · simp only [not_or] at hl
      exact sheets_of_fixed _ (swap_mul_swap_apply hl.1 hl.2.1 hl.2.2) _
    exfalso
    rw [hgW w hwW l, Prod.mk.injEq] at hw
    have hul := huW w hwW l (hw.1 ▸ hz)
    rcases hl with rfl | rfl | rfl
    · rcases hm with rfl | rfl | rfl
      · exact hxi ((hut _ hul).trans (by rw [hw.2]))
      · exact hd.2.2.2.1 hw.2.symm
      · exact he.2.2.2.1 hw.2.symm
    · rcases hm with rfl | rfl | rfl
      · exact ha.2 hul hw.2
      · exact hd.2.2.2.2.1 hw.2.symm
      · exact he.2.2.2.2.1 hw.2.symm
    · rcases hm with rfl | rfl | rfl
      · exact hb.2 hul hw.2
      · exact hd.2.2.2.2.2 hw.2.symm
      · exact he.2.2.2.2.2 hw.2.symm
  have hmem : sheets W ⁅(swap i a * swap i b)⁻¹, swap i d * swap i e⁆ ∈ M := by
    rw [← Set.inter_self W, ← commutator_sheets, map_inv, commutator_inv_eq_conj hdisj.commute]
    exact conj_mem_of_le_normalizer hM
      (inv_mem (mul_mem (mul_mem (hMG hg) (hWG _ hα)) (inv_mem (hMG hg))))
      (commutator_mem_of_le_normalizer hM (commutator_mem_of_le_normalizer hM hg (hWG _ hα))
        (hWG _ hβ))
  let R : Subgroup (alternatingGroup D) := (M.comap (sheets W)).subgroupOf (alternatingGroup D)
  have hR : R.Normal := ⟨fun γ hγ δ => by
    rw [mem_subgroupOf, mem_comap] at hγ ⊢
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, Subgroup.coe_inv, map_inv]
    exact conj_mem_of_le_normalizer hM (hWG _ δ.2) hγ⟩
  have hRtop : R = ⊤ := by
    refine (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by omega)).resolve_left
      fun hbot => ?_
    have hγ : (⟨⁅(swap i a * swap i b)⁻¹, swap i d * swap i e⁆,
        by rw [← commutator_alternatingGroup_eq_self (α := D) (by omega)]
           exact commutator_mem_commutator (inv_mem hα) hβ⟩ : alternatingGroup D) ∈ R := hmem
    rw [hbot, mem_bot, Subtype.ext_iff, Subgroup.coe_one,
      commutatorElement_eq_one_iff_commute] at hγ
    have hc := DFunLike.congr_fun (Commute.inv_left_iff.mp hγ).eq i
    have hb' : swap i d (swap i e b) = b := swap_mul_swap_apply hb.1 (Ne.symm hd.2.2.1)
      (Ne.symm he.2.2.1)
    have he' : swap i a (swap i b e) = e := swap_mul_swap_apply he.1 he.2.1 he.2.2.1
    simp only [Perm.mul_apply, swap_apply_left] at hc
    rw [swap_apply_of_ne_of_ne he.1 (Ne.symm hde), swap_apply_of_ne_of_ne hb.1 (Ne.symm hab), he',
      hb'] at hc
    exact he.2.2.1 hc
  intro π hπ
  have : (⟨π, hπ⟩ : alternatingGroup D) ∈ R := hRtop ▸ mem_top _
  exact this

private lemma univ_mem_dom_of_coset {G M : Subgroup (Perm (F × D))} {H : Subgroup F}
    [H.FiniteIndex] (hD : 5 ≤ Nat.card D) (hG : Set.univ ∈ dom G) (hMG : M ≤ G)
    (hM : G ≤ normalizer (M : Set (Perm (F × D)))) {y : F}
    (hy : ∀ s : F, s • y • (H : Set F) ∈ dom M) : Set.univ ∈ dom M := by
  classical
  have hcover : ∀ Q : Finset F, (⋃ q ∈ Q, q • y • (H : Set F)) ∈ dom M := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simpa using empty_mem_dom
    | insert q Q _ ih =>
      rw [Finset.set_biUnion_insert]
      exact union_mem_dom hD hM hG (hy q) (fun π hπ => hMG (hy q π hπ)) ih
  have := H.fintypeQuotientOfFiniteIndex
  convert hcover (Finset.univ.image fun κ : F ⧸ H => κ.out * y⁻¹)
  refine (Set.eq_univ_of_forall fun z => ?_).symm
  rw [Set.mem_iUnion₂]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (z : F ⧸ H)), ?_⟩
  rw [smul_smul, inv_mul_cancel_right, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
    SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq']

omit [Fintype D] in
private lemma twist_eq_commutator {i j k m : D} (s : F) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (hkm : k ≠ m) :
    slide (twist i j s) = ⁅slide (twist i k s), sheets Set.univ (swap i m * swap i j)⁆ := by
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (sheets _ _), ← map_inv,
    conj_sheets_slide, ← map_mul]
  congr 1
  funext l
  obtain ⟨l, rfl⟩ := (swap i m * swap i j).surjective l
  rw [Pi.mul_apply, Function.comp_apply, Perm.inv_def, symm_apply_apply, Pi.inv_apply,
    Perm.mul_apply]
  by_cases h₁ : l = i
  · subst h₁
    rw [swap_apply_left, swap_apply_of_ne_of_ne hij.symm hmj.symm, twist_apply_right _ hij,
      twist_apply_left _ hki.symm, twist_apply_of_ne _ hij.symm hkj.symm, one_mul]
  by_cases h₂ : l = j
  · subst h₂
    rw [swap_apply_right, swap_apply_left, twist_apply_of_ne _ hmi hmj,
      twist_apply_of_ne _ hmi hkm.symm, twist_apply_of_ne _ h₁ hkj.symm, inv_one, one_mul]
  rw [swap_apply_of_ne_of_ne h₁ h₂]
  by_cases h₃ : l = m
  · subst h₃
    rw [swap_apply_right, twist_apply_left _ hij, twist_apply_left _ hki.symm,
      twist_apply_of_ne _ h₁ hkm.symm, inv_one, mul_one]
  · rw [swap_apply_of_ne_of_ne h₁ h₃, mul_inv_cancel, twist_apply_of_ne _ h₁ h₂]

/-- A nontrivial normal subgroup is the whole group. -/
private lemma grp_le_of_ne_bot (h : Tower N) (hD : 8 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) {M : Subgroup (Perm (F × D))}
    (hMG : M ≤ grp D S (evenLayers N))
    (hM : grp D S (evenLayers N) ≤ normalizer (M : Set (Perm (F × D)))) (hne : M ≠ ⊥) :
    grp D S (evenLayers N) ≤ M := by
  obtain ⟨y, K, hy⟩ := exists_coset_mem_dom h hD hS hMG hM hne
  have := h.finiteIndex K
  have huniv : Set.univ ∈ dom M := univ_mem_dom_of_coset (by omega) univ_mem_dom_grp hMG hM
    fun s => smul_mem_dom_grp (by omega) hS hM s hy
  rw [grp, closure_le]
  rintro _ ⟨π | π | ⟨i, j, a⟩, rfl⟩
  · exact huniv π.1 π.2
  · have := inter_mem_dom (by omega) hM huniv self_mem_dom_grp
    rw [Set.univ_inter] at this
    exact this π.1 π.2
  · by_cases hij : i = j
    · subst hij
      have : twist i i (S a) = 1 := by
        rw [twist, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one]
      simp [gen, this]
    · obtain ⟨k, hk, m, hm, hkm⟩ := exists_two (s := {i, j})
        ((Nat.add_le_add_right Finset.card_le_two 2).trans (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hm
      have hmem := huniv _ (swap_mul_swap_mem hm.1 (Ne.symm hij))
      rw [SetLike.mem_coe, gen, twist_eq_commutator _ hij hk.1 hk.2 hm.1 hm.2 hkm,
        commutatorElement_def]
      exact mul_mem (conj_mem_of_le_normalizer hM (slide_mem_grp i k a) hmem) (inv_mem hmem)

private lemma isSimpleGroup_grp (h : Tower N) (hD : 8 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) : IsSimpleGroup (grp D S (evenLayers N)) where
  exists_pair_ne := by
    obtain ⟨i, -, j, -, hij⟩ := exists_two (D := D) (s := ∅) (by rw [Finset.card_empty]; omega)
    obtain ⟨π, hπ, hπi⟩ := exists_mem_alternatingGroup_apply_eq (by omega) i j
    refine ⟨⟨_, univ_mem_dom_grp π hπ⟩, 1, fun hc => ?_⟩
    have := DFunLike.congr_fun (Subtype.ext_iff.mp hc) ((1 : F), i)
    rw [sheets_of_mem trivial, hπi] at this
    exact hij (congrArg Prod.snd this).symm
  eq_bot_or_eq_top_of_normal H hH := by
    by_cases hb : H = ⊥
    · exact Or.inl hb
    right
    have hle := grp_le_of_ne_bot h hD hS (M := H.map (Subgroup.subtype _)) (map_subtype_le H)
      (by
        have := le_normalizer_map (H := H) (Subgroup.subtype (grp D S (evenLayers N)))
        rwa [normalizer_eq_top, ← MonoidHom.range_eq_map, range_subtype] at this)
      (by rwa [Ne, map_eq_bot_iff_of_injective _ (subtype_injective _)])
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ -
    obtain ⟨m, hm, hmg⟩ := hle hg
    rwa [← show m = ⟨g, hg⟩ from Subtype.ext hmg]

end Simple

/-! ### Generators of subgroups of finite index -/

section Generators

variable {F : Type*} [Group F]

/-- If finitely many permutations of `F × D` commute with right multiplication by the members of
a finite-index subgroup `H` and generate a transitive group, then `H` is generated by at most
`Nat.card ι * (H.index * Nat.card D)` elements. -/
private lemma exists_generators {D ι : Type*} [Finite D] [Nonempty D] [Finite ι] {H : Subgroup F}
    [H.FiniteIndex] (a : ι → Perm (F × D))
    (ha : ∀ i, ∀ h ∈ H, ∀ y l, a i (y * h, l) = ((a i (y, l)).1 * h, (a i (y, l)).2))
    (htrans : ∀ p q, ∃ g ∈ closure (Set.range a), g p = q) :
    ∃ T : Finset F, closure (T : Set F) = H ∧ T.card ≤ Nat.card ι * (H.index * Nat.card D) := by
  classical
  have := Fintype.ofFinite D
  have := Fintype.ofFinite ι
  have := H.fintypeQuotientOfFiniteIndex
  let ν : F → F := fun y => ((y : F ⧸ H).out)⁻¹ * y
  have hν : ∀ y, ν y ∈ H := fun y => by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have hν' : ∀ y, ∀ h ∈ H, ν (y * h) = ν y * h := fun y h hh => by
    simp only [ν]
    rw [QuotientGroup.mk_mul_of_mem _ hh, mul_assoc]
  have hνout : ∀ κ : F ⧸ H, ν κ.out = 1 := fun κ => by
    simp only [ν]
    rw [QuotientGroup.out_eq', inv_mul_cancel]
  let T : Finset F := Finset.univ.image
    fun x : ι × (F ⧸ H) × D => ν (a x.1 (x.2.1.out, x.2.2)).1
  refine ⟨T, le_antisymm ?_ ?_, ?_⟩
  · rw [closure_le]
    intro t ht
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
    exact hν _
  · have hinv : ∀ g ∈ closure (Set.range a), ∀ p : F × D,
        ν (g p).1 ∈ closure (T : Set F) ↔ ν p.1 ∈ closure (T : Set F) := by
      intro g hg
      induction hg using closure_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        rintro ⟨y, l⟩
        have hy : y = (y : F ⧸ H).out * ν y := (mul_inv_cancel_left _ _).symm
        have h₁ : (a i (y, l)).1 = (a i ((y : F ⧸ H).out, l)).1 * ν y := by
          conv_lhs => rw [hy, ha i _ (hν y)]
        rw [h₁, hν' _ _ (hν y)]
        exact mul_mem_cancel_left (subset_closure
          (Finset.mem_image_of_mem (fun x : ι × (F ⧸ H) × D => ν (a x.1 (x.2.1.out, x.2.2)).1)
            (Finset.mem_univ (i, (y : F ⧸ H), l))))
      | one => simp
      | mul x y _ _ hx hy => exact fun p => (hx (y p)).trans (hy p)
      | inv x _ hx =>
        intro p
        rw [← hx, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    intro h hh
    obtain ⟨l⟩ := ‹Nonempty D›
    obtain ⟨g, hg, hgp⟩ := htrans (((1 : F) : F ⧸ H).out, l) (((1 : F) : F ⧸ H).out * h, l)
    have := (hinv g hg (((1 : F) : F ⧸ H).out, l)).mpr (by rw [hνout]; exact one_mem _)
    rwa [hgp, hν' _ _ hh, hνout, one_mul] at this
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, index_eq_card, Nat.card_eq_fintype_card]

end Generators

section FreeGroup

variable {α : Type*} {H : Subgroup (FreeGroup α)}

/-- The action of the free group on the cosets of `H`, recording the edges traversed. -/
private noncomputable def edgeAction (H : Subgroup (FreeGroup α)) :
    FreeGroup α →* Perm ((FreeGroup α ⧸ H) × ((FreeGroup α ⧸ H) × α →₀ ZMod 2)) :=
  FreeGroup.lift fun a =>
    { toFun := fun p => (FreeGroup.of a • p.1, p.2 + Finsupp.single (p.1, a) 1)
      invFun := fun p => ((FreeGroup.of a)⁻¹ • p.1,
        p.2 - Finsupp.single ((FreeGroup.of a)⁻¹ • p.1, a) 1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

/-- The sum of the edges traversed by `w` from the coset `κ`. -/
private noncomputable def edgeSum (w : FreeGroup α) (κ : FreeGroup α ⧸ H) :
    (FreeGroup α ⧸ H) × α →₀ ZMod 2 :=
  (edgeAction H w (κ, 0)).2

private lemma edgeAction_apply (w : FreeGroup α) (κ : FreeGroup α ⧸ H)
    (e : (FreeGroup α ⧸ H) × α →₀ ZMod 2) :
    edgeAction H w (κ, e) = (w • κ, e + edgeSum w κ) := by
  induction w using FreeGroup.induction_on generalizing κ e with
  | one => simp [edgeSum]
  | of a => simp [edgeSum, edgeAction]
  | inv_of a _ => simp [edgeSum, edgeAction, sub_eq_add_neg]
  | mul x y hx hy =>
    rw [edgeSum, map_mul, Perm.mul_apply, Perm.mul_apply, hy, hx, hy, hx, zero_add, mul_smul,
      add_assoc]

private lemma edgeSum_mul (x y : FreeGroup α) (κ : FreeGroup α ⧸ H) :
    edgeSum (x * y) κ = edgeSum y κ + edgeSum x (y • κ) := by
  rw [edgeSum, map_mul, Perm.mul_apply, edgeAction_apply, edgeAction_apply, zero_add]

private lemma edgeSum_of (a : α) (κ : FreeGroup α ⧸ H) :
    edgeSum (FreeGroup.of a) κ = Finsupp.single (κ, a) 1 := by
  simp [edgeSum, edgeAction]

/-- A set generating a subgroup `H` of finite index in a free group of rank `r` has at least
`(r - 1) * H.index` elements. -/
private lemma card_mul_index_le [Finite α] [H.FiniteIndex] {T : Finset (FreeGroup α)}
    (hT : closure (T : Set (FreeGroup α)) = H) :
    Nat.card α * H.index ≤ T.card + H.index := by
  classical
  have := Fintype.ofFinite α
  have := H.fintypeQuotientOfFiniteIndex
  let κ₀ : FreeGroup α ⧸ H := (1 : FreeGroup α)
  have hκ₀ : ∀ w : FreeGroup α, w • κ₀ = w := fun w => by
    change ((w * 1 : FreeGroup α) : FreeGroup α ⧸ H) = w
    rw [mul_one]
  have hfix : ∀ x ∈ H, x • κ₀ = κ₀ := fun x hx => by
    rw [hκ₀, QuotientGroup.eq]
    simpa using hx
  let B : Finset ((FreeGroup α ⧸ H) × α →₀ ZMod 2) :=
    T.image (fun t => edgeSum t κ₀) ∪ Finset.univ.image fun κ : FreeGroup α ⧸ H => edgeSum κ.out κ₀
  let V := Submodule.span (ZMod 2) (B : Set ((FreeGroup α ⧸ H) × α →₀ ZMod 2))
  have h₁ : ∀ h ∈ H, edgeSum h κ₀ ∈ V := by
    intro h hh
    rw [← hT] at hh
    induction hh using closure_induction with
    | mem x hx =>
      exact Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    | one => simp [edgeSum, V]
    | mul x y hx hy hx' hy' =>
      rw [edgeSum_mul, hfix y (hT ▸ hy)]
      exact V.add_mem hy' hx'
    | inv x hx hx' =>
      have := edgeSum_mul x⁻¹ x κ₀
      rw [hfix x (hT ▸ hx), inv_mul_cancel, show edgeSum (1 : FreeGroup α) κ₀ = 0 by
        simp [edgeSum]] at this
      rw [eq_neg_of_add_eq_zero_right this.symm]
      exact V.neg_mem hx'
  have h₂ : ∀ w, edgeSum w κ₀ ∈ V := by
    intro w
    have hw : w = (w : FreeGroup α ⧸ H).out * ((w : FreeGroup α ⧸ H).out⁻¹ * w) :=
      (mul_inv_cancel_left _ _).symm
    have hmem : (w : FreeGroup α ⧸ H).out⁻¹ * w ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [hw, edgeSum_mul, hfix _ hmem]
    exact V.add_mem (h₁ _ hmem) (Submodule.subset_span (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hV : V = ⊤ := by
    rw [eq_top_iff, ← Finsupp.basisSingleOne.span_eq, Finsupp.coe_basisSingleOne,
      Submodule.span_le]
    rintro _ ⟨⟨κ, a⟩, rfl⟩
    have := edgeSum_mul (FreeGroup.of a) κ.out κ₀
    rw [hκ₀, QuotientGroup.out_eq', edgeSum_of] at this
    rw [SetLike.mem_coe, ← V.add_mem_iff_right (h₂ κ.out), ← this]
    exact h₂ _
  have hcard : Nat.card α * H.index = Module.finrank (ZMod 2) V := by
    rw [hV, finrank_top, Module.finrank_finsupp_self, Fintype.card_prod, index_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
  rw [hcard]
  refine (finrank_span_finset_le_card B).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, index_eq_card, Nat.card_eq_fintype_card]

end FreeGroup

/-! ### The number of generators -/

section Rank

variable {F α : Type*} [Group F] {D : Type*} [Fintype D] [DecidableEq D] {S : α → F}
  {N : ℕ → Subgroup F}

omit [Fintype D] [DecidableEq D] in
/-- A relation that holds over the even layers holds over the even layers outside `N k`, for all
large `k`. -/
private lemma Tower.eventually_eq_one (h : Tower N) {θ : Set F → Perm (F × D)}
    (hθ : θ ∈ localGroup F D) (h₁ : θ (evenLayers N) = 1) :
    ∃ k₀, ∀ k ≥ k₀, θ (evenLayers N \ (N k : Set F)) = 1 := by
  obtain ⟨T, hT⟩ := hθ
  obtain ⟨k₀, hk₀⟩ := h.approx T
  refine ⟨k₀, fun k hk => Equiv.ext ?_⟩
  rintro ⟨x, i⟩
  obtain ⟨y, hy⟩ := hk₀ k hk x
  obtain ⟨u, -, j, h₂, h₃⟩ := hT _ _ x y hy i
  rw [h₁, Perm.one_apply, Prod.mk.injEq] at h₃
  rw [h₂, Perm.one_apply, ← h₃.2, mul_eq_right.mp h₃.1.symm, one_mul]

/-- The group generated by `gen D S C` is transitive. -/
private lemma exists_mem_grp_apply_eq (hD : 4 ≤ Nat.card D) (hS : closure (Set.range S) = ⊤)
    (C : Set F) (p q : F × D) : ∃ g ∈ grp D S C, g p = q := by
  obtain ⟨y, i⟩ := p
  obtain ⟨z, j⟩ := q
  have hslide : ∀ s : F, ∀ y, ∃ g ∈ grp D S C, g (y, i) = (s * y, i) := by
    intro s
    obtain ⟨l, hl, -⟩ := exists_two (D := D) (s := {i})
      (by rw [Finset.card_singleton]; omega)
    rw [Finset.mem_singleton] at hl
    have hs : s ∈ closure (Set.range S) := hS ▸ mem_top s
    induction hs using closure_induction'' with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact fun y => ⟨_, slide_mem_grp i l a, by
        rw [slide_apply, twist_apply_left _ (Ne.symm hl)]⟩
    | inv_mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact fun y => ⟨_, slide_mem_grp l i a, by rw [slide_apply, twist_apply_right _ hl]⟩
    | one => exact fun y => ⟨1, one_mem _, by simp⟩
    | mul x x' _ _ hx hx' =>
      intro y
      obtain ⟨g, hg, hgy⟩ := hx' y
      obtain ⟨g', hg', hgy'⟩ := hx (x' * y)
      exact ⟨g' * g, mul_mem hg' hg, by rw [Perm.mul_apply, hgy, hgy', mul_assoc]⟩
  obtain ⟨g, hg, hgy⟩ := hslide (z * y⁻¹) y
  rw [inv_mul_cancel_right] at hgy
  obtain ⟨π, hπ, hπi⟩ := exists_mem_alternatingGroup_apply_eq hD i j
  exact ⟨_, mul_mem (univ_mem_dom_grp π hπ) hg, by
    rw [Perm.mul_apply, hgy, sheets_of_mem trivial, hπi]⟩

omit [Fintype D] [DecidableEq D] in
private lemma localGroup_mul_right {θ : Set F → Perm (F × D)} (hθ : θ ∈ localGroup F D)
    {C : Set F} {h : F} (hC : ∀ x, x * h ∈ C ↔ x ∈ C) (y : F) (l : D) :
    θ C (y * h, l) = ((θ C (y, l)).1 * h, (θ C (y, l)).2) := by
  obtain ⟨T, hT⟩ := hθ
  obtain ⟨u, -, j, h₁, h₂⟩ := hT C C y (y * h) (fun q _ => by rw [← mul_assoc, hC]) l
  rw [h₁, h₂, mul_assoc]

private lemma Tower.mul_mem_diff_iff (h : Tower N) {k : ℕ} {n : F} (hn : n ∈ N k) (x : F) :
    x * n ∈ evenLayers N \ (N k : Set F) ↔ x ∈ evenLayers N \ (N k : Set F) := by
  rw [Set.mem_sdiff, Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, mul_mem_cancel_right hn]
  exact and_congr_left fun hx => h.mul_right_mem hx hn

/-- If `n` elements generate the group `grp D S (evenLayers N)`, then some `N k` is generated by at
most `n * ((N k).index * Nat.card D)` elements. -/
private lemma exists_card_le_of_closure_eq_top [Finite α] (h : Tower N) (hD : 4 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) {n : ℕ} (a : Fin n → grp D S (evenLayers N))
    (ha : closure (Set.range a) = ⊤) :
    ∃ k, ∃ T : Finset F, closure (T : Set F) = N k ∧ T.card ≤ n * ((N k).index * Nat.card D) := by
  have hb : ∀ j, ∃ θ ∈ family D S, θ (evenLayers N) = a j := fun j =>
    (grp_eq_map (evenLayers N)).le (a j).2
  choose b hb hba using hb
  have hbl : closure (Set.range b) ≤ localGroup F D := by
    rw [closure_le]
    rintro _ ⟨j, rfl⟩
    exact family_le (hb j)
  have hword : ∀ x, ∃ v ∈ closure (Set.range b), v (evenLayers N) = gen D S (evenLayers N) x := by
    intro x
    have hx : (⟨gen D S (evenLayers N) x, subset_closure ⟨x, rfl⟩⟩ : grp D S (evenLayers N)) ∈
        closure (Set.range a) := ha ▸ mem_top _
    have hx' := mem_map_of_mem (Subgroup.subtype _) hx
    rw [MonoidHom.map_closure, ← Set.range_comp,
      show ⇑(Subgroup.subtype (grp D S (evenLayers N))) ∘ a =
        ⇑(Pi.evalMonoidHom (fun _ => Perm (F × D)) (evenLayers N)) ∘ b from
        funext fun j => (hba j).symm, Set.range_comp, ← MonoidHom.map_closure] at hx'
    exact hx'
  choose v hv hvx using hword
  have hev : ∀ x, ∃ k₀, ∀ k ≥ k₀, v x (evenLayers N \ (N k : Set F)) =
      gen D S (evenLayers N \ (N k : Set F)) x := by
    intro x
    obtain ⟨k₀, hk₀⟩ := h.eventually_eq_one
      (mul_mem (inv_mem (hbl (hv x))) (gen_mem_localGroup S x))
      (by rw [Pi.mul_apply, Pi.inv_apply, hvx, inv_mul_cancel])
    exact ⟨k₀, fun k hk => inv_mul_eq_one.mp (hk₀ k hk)⟩
  choose k₀ hk₀ using hev
  obtain ⟨k, hk⟩ := (Set.finite_range k₀).bddAbove
  have hk' : ∀ x, v x (evenLayers N \ (N k : Set F)) = gen D S (evenLayers N \ (N k : Set F)) x :=
    fun x => hk₀ x k (hk ⟨x, rfl⟩)
  have := h.finiteIndex k
  have : Nonempty D := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨T, hT, hTc⟩ := exists_generators (H := N k)
    (fun j => b j (evenLayers N \ (N k : Set F)))
    (fun j n hn y l => localGroup_mul_right (family_le (hb j)) (h.mul_mem_diff_iff hn) y l)
    (fun p q => by
      obtain ⟨g, hg, hgp⟩ := exists_mem_grp_apply_eq hD hS (evenLayers N \ (N k : Set F)) p q
      refine ⟨g, ?_, hgp⟩
      suffices hle : grp D S (evenLayers N \ (N k : Set F)) ≤
          closure (Set.range fun j => b j (evenLayers N \ (N k : Set F))) from hle hg
      rw [grp, closure_le]
      rintro _ ⟨x, rfl⟩
      have := mem_map_of_mem
        (Pi.evalMonoidHom (fun _ => Perm (F × D)) (evenLayers N \ (N k : Set F))) (hv x)
      rw [MonoidHom.map_closure, ← Set.range_comp] at this
      rw [SetLike.mem_coe, ← hk' x]
      exact this)
  exact ⟨k, T, hT, by simpa using hTc⟩

end Rank

/-! ### Existence -/

section Existence

variable {F : Type*} [Group F]

private lemma exists_lt_normal [Group.ResiduallyFinite F] [Infinite F]
    (P : {P : Subgroup F // P.Normal ∧ P.FiniteIndex}) (x : F) :
    ∃ Q : {P : Subgroup F // P.Normal ∧ P.FiniteIndex}, Q.1 < P.1 ∧ (x ≠ 1 → x ∉ Q.1) := by
  obtain ⟨P, hP, hP'⟩ := P
  have hPne : P ≠ ⊥ := by
    rintro rfl
    exact hP'.index_ne_zero (index_bot.trans Nat.card_eq_zero_of_infinite)
  obtain ⟨⟨v, hv⟩, hv1⟩ := ne_bot_iff_exists_ne_one.mp hPne
  have key : ∀ y : F, ∃ Q : Subgroup F, Q.Normal ∧ Q.FiniteIndex ∧ (y ≠ 1 → y ∉ Q) := by
    intro y
    by_cases hy : y = 1
    · exact ⟨⊤, inferInstance, inferInstance, fun h => absurd hy h⟩
    · obtain ⟨Q, hQ⟩ := Group.exists_finiteIndexNormalSubgroup_notMem y hy
      exact ⟨Q.toSubgroup, inferInstance, inferInstance, fun _ => hQ⟩
  obtain ⟨Q, hQ, hQ', hvQ⟩ := key v
  obtain ⟨R, hR, hR', hxR⟩ := key x
  refine ⟨⟨P ⊓ Q ⊓ R, inferInstance, inferInstance⟩, ?_, fun hx hc => hxR hx hc.2⟩
  refine lt_of_le_of_ne (inf_le_left.trans inf_le_left) fun (hc : P ⊓ Q ⊓ R = P) => ?_
  have : v ∈ P ⊓ Q ⊓ R := hc.symm ▸ hv
  exact hvQ (fun h => hv1 (Subtype.ext h)) this.1.2

private lemma exists_tower (F : Type*) [Group F] [Group.ResiduallyFinite F] [Infinite F]
    [Countable F] : ∃ N : ℕ → Subgroup F, Tower N := by
  obtain ⟨e, he⟩ := exists_surjective_nat F
  choose next hnext hnext' using exists_lt_normal (F := F)
  let P : ℕ → {P : Subgroup F // P.Normal ∧ P.FiniteIndex} :=
    fun k => Nat.rec ⟨⊤, inferInstance, inferInstance⟩ (fun k P => next P (e k)) k
  exact ⟨fun k => (P k).1, fun k => (P k).2.1, fun k => (P k).2.2, rfl,
    fun k => hnext (P k) (e k), fun x hx => by
      obtain ⟨k, rfl⟩ := he x
      exact ⟨k + 1, hnext' (P k) (e k) hx⟩⟩

private lemma infinite_grp {α D : Type*} [Fintype D] [DecidableEq D] {S : α → F}
    {N : ℕ → Subgroup F} (h : Tower N) (hD : 5 ≤ Nat.card D)
    (hS : closure (Set.range S) = ⊤) : Infinite (grp D S (evenLayers N)) := by
  obtain ⟨i, -, j, -, hij⟩ := exists_two (D := D) (s := ∅) (by rw [Finset.card_empty]; omega)
  obtain ⟨π, hπ, hi⟩ := exists_mem_alternatingGroup_apply_eq (by omega) i j
  refine Infinite.of_injective
    (fun k => (⟨_, h.mem_dom hD hS k π hπ⟩ : grp D S (evenLayers N))) fun k l hkl => ?_
  refine (strictAnti_nat_of_succ_lt h.lt).injective (SetLike.ext fun z => ?_)
  have hz := DFunLike.congr_fun (Subtype.ext_iff.mp hkl) (z, i)
  by_cases hk : z ∈ N k <;> by_cases hl : z ∈ N l
  · exact iff_of_true hk hl
  · rw [sheets_of_mem hk, sheets_of_notMem hl, hi] at hz
    exact absurd (congrArg Prod.snd hz).symm hij
  · rw [sheets_of_notMem hk, sheets_of_mem hl, hi] at hz
    exact absurd (congrArg Prod.snd hz) hij
  · exact iff_of_false hk hl

/-- For every `n` there is a finitely generated infinite simple group that is not generated by
any family of `n` elements. -/
private theorem exists_fg_infinite_simple_not_generated (n : ℕ) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ IsSimpleGroup G ∧
      ∀ a : Fin n → G, closure (Set.range a) ≠ ⊤ := by
  let F := FreeGroup (Fin (n * 8 + 2))
  obtain ⟨N, h⟩ := exists_tower F
  have hS : closure (Set.range (FreeGroup.of : Fin (n * 8 + 2) → F)) = ⊤ :=
    FreeGroup.closure_range_of _
  have hD : Nat.card (Fin 8) = 8 := Nat.card_fin 8
  refine ⟨grp (Fin 8) FreeGroup.of (evenLayers N), inferInstance, ?_, infinite_grp h (by omega) hS,
    isSimpleGroup_grp h (by omega) hS, fun a ha => ?_⟩
  · rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨_, rfl, Set.finite_range _⟩
  · obtain ⟨k, T, hT, hTc⟩ := exists_card_le_of_closure_eq_top h (by omega) hS a ha
    have := h.finiteIndex k
    have h₁ := card_mul_index_le hT
    have h₂ : 0 < (N k).index := Nat.pos_of_ne_zero this.index_ne_zero
    rw [Nat.card_fin] at h₁ hTc
    nlinarith

end Existence

/-- **An infinite simple group without generating pairs.** There is a finitely generated infinite
simple group `G` such that the subgroup generated by any two elements of `G` is proper. This answers
Kourovka Problem 6.44 (J. Wiegold) positively.

**The source's claims beyond the statement above.** Guba constructs such a group in which every
subgroup generated by two elements is free (not read; unverified).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.44 (J. Wiegold)
(not read; unverified); resolution: V. S. Guba, A finitely generated simple group with free
2-generated subgroups, Siberian Math. J. 27 (1986), 670-684,
https://doi.org/10.1007/BF00969195 (not read; unverified). -/
public theorem existsFGInfiniteSimpleNotTwoGenerated_holds :
    existsFGInfiniteSimpleNotTwoGenerated := by
  obtain ⟨G, hG, h₁, h₂, h₃, h₄⟩ := exists_fg_infinite_simple_not_generated 2
  refine ⟨G, hG, h₁, h₂, h₃, fun a b => ?_⟩
  simpa [Set.pair_comm] using h₄ ![a, b]

end MathlibExt.GroupTheory.InfiniteSimpleNotTwoGeneratedKourovka6Problem44Wanted
