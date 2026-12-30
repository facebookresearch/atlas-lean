/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.InformationTheory.Hamming
import MathlibExt.Combinatorics.BinomialPartialSum
import MathlibExt.Combinatorics.LittlewoodOfford
import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

/-!
# Induced subgraphs of Ramsey graphs with many distinct degrees (Erdős Problem 637)

For every `C > 0` there is `c > 0` such that, for all large `n`, every graph on `n` vertices with
no clique and no independent set of `C log n` vertices has an induced subgraph on at least `c n`
vertices with at least `c √n` distinct degrees. This resolves Erdős Problem 637, a question of
Erdős, Faudree and Sós.

The statement is `ramseyGraphInducedManyDegrees` and its proof is
`ramseyGraphInducedManyDegrees_holds`.
-/

public section

namespace MathlibExt.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #637, https://www.erdosproblems.com/637 (status
PROVED). UnsolvedMath record UM-30006962 (`EP-637`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The hypothesis 'no complete graph or independent set on `≫ log n` vertices' is `ω(G) < C log n` and
`α(G) < C log n` for a constant `C > 0` (natural logarithm); the conclusion's constant may depend on
`C`, and the statement is for all large `n`, as in the resolving paper. Degrees are taken in the
induced subgraph `G[U]`.
-/

open Classical in
/-- The number of distinct degrees in the subgraph of `G` induced by `U`. -/
@[expose]
noncomputable def inducedDistinctDegrees {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) : ℕ :=
  (U.image fun v => (U.filter fun w => G.Adj v w).card).card

/-- Erdős Problem 637 (Erdős, Faudree and Sós): for every `C > 0` there is `c > 0` such that for
large `n` every graph on `n` vertices with no clique and no independent set of `C log n` vertices
has an induced subgraph on at least `c n` vertices with at least `c √n` distinct degrees. -/
@[expose]
def ramseyGraphInducedManyDegrees : Prop :=
  ∀ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
      ∃ U : Finset (Fin n), c * n ≤ U.card ∧ c * Real.sqrt n ≤ inducedDistinctDegrees G U

open Finset

section Colouring

-- Here `A` colours the ordered pairs of vertices with `true` and `false`. A set of vertices is
-- monochromatic if all pairs of distinct vertices in it have the same colour, and distances between
-- rows `A v` are Hamming distances.
variable {V ι : Type*}

/-- The `x` in `H c`, for either colour `c`, whose colour to `w` is not `c`. -/
private def mismatches [DecidableEq V] (A : V → V → Bool) (H : Bool → Finset V) (w : V) :
    Finset V :=
  univ.biUnion fun c => {x ∈ H c | A x w ≠ c}

private lemma mem_mismatches [DecidableEq V] {A : V → V → Bool} {H : Bool → Finset V} {w x : V} :
    x ∈ mismatches A H w ↔ ∃ c, x ∈ H c ∧ A x w ≠ c := by
  simp only [mismatches, mem_biUnion, mem_univ, true_and, mem_filter]

/-- Cauchy–Schwarz for the fibres of `h`: many pairs in `W` have the same value, unless `h` takes
many values. -/
private lemma card_sq_le_card_image_mul (W : Finset V) (h : V → ℕ) :
    #W ^ 2 ≤ #(W.image h) * (#W + #{p ∈ W.offDiag | h p.1 = h p.2}) := by
  classical
  have h1 : #{p ∈ W ×ˢ W | h p.1 = h p.2} = #W + #{p ∈ W.offDiag | h p.1 = h p.2} := by
    rw [← diag_union_offDiag, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (disjoint_diag_offDiag W)), filter_true_of_mem, diag_card]
    exact fun p hp => congrArg h (mem_diag.mp hp).2
  have h2 : #{p ∈ W ×ˢ W | h p.1 = h p.2} = ∑ y ∈ W.image h, #{x ∈ W | h x = y} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : V × V => h p.1) (t := W.image h)
      fun p hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1]
    refine sum_congr rfl fun y _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨h1, rfl⟩, h2, h3.symm⟩
    · rintro ⟨⟨h1, rfl⟩, h2, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h3.symm⟩, rfl⟩
  rw [← h1, h2, card_eq_sum_card_image h W]
  exact sq_sum_le_card_mul_sum_sq

/-- If `p` and `q` differ at `k` elements of `X`, then at most `2 ^ #X / √k` subsets `R` of `X`
satisfy `r + #{x ∈ R | p x} = s + #{x ∈ R | q x}`. -/
private lemma card_balanced (X : Finset V) (p q : V → Bool) (r s : ℕ) :
    (#{R ∈ X.powerset | r + #{x ∈ R | p x} = s + #{x ∈ R | q x}} : ℝ) *
      √(#{x ∈ X | p x ≠ q x}) ≤ 2 ^ #X := by
  classical
  set D := {x ∈ X | p x ≠ q x} with hD
  set Q := {x ∈ X | p x = false ∧ q x = true} with hQ
  have hDX : D ⊆ X := filter_subset _ _
  have hind : ∀ S ⊆ X, #S = ∑ x ∈ X, if x ∈ S then 1 else 0 := fun S hS => by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
  -- flipping `R` on `Q` turns the balance condition into a condition on one cardinality
  have hcard : ∀ R ⊆ X, #(symmDiff R Q ∩ D) + #{x ∈ R | q x} = #Q + #{x ∈ R | p x} := by
    intro R hR
    rw [hind _ (inter_subset_right.trans hDX), hind _ ((filter_subset _ R).trans hR),
      hind Q (filter_subset _ _), hind _ ((filter_subset _ R).trans hR), ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases hxR : x ∈ R <;> cases hp : p x <;> cases hq : q x <;>
      simp [hD, hQ, mem_symmDiff, hx, hxR, hp, hq]
  have hcount : #{R ∈ X.powerset | r + #{x ∈ R | p x} = s + #{x ∈ R | q x}} ≤
      (#D).choose (#D / 2) * 2 ^ (#X - #D) := by
    calc _ ≤ #(D.powersetCard (#Q + s - r) ×ˢ (X \ D).powerset) := by
          refine card_le_card_of_injOn (fun R => (symmDiff R Q ∩ D, R \ D)) ?_ ?_
          · intro R hR
            obtain ⟨hR, he⟩ := mem_filter.mp hR
            rw [mem_powerset] at hR
            simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, mem_powerset]
            refine ⟨⟨inter_subset_right, ?_⟩, sdiff_subset_sdiff hR subset_rfl⟩
            have := hcard R hR
            omega
          · intro R _ R' _ h
            simp only [Prod.mk.injEq] at h
            ext x
            have h1 := Finset.ext_iff.mp h.1 x
            have h2 := Finset.ext_iff.mp h.2 x
            simp only [mem_inter, mem_symmDiff, mem_sdiff] at h1 h2
            tauto
      _ ≤ _ := by
          rw [card_product, card_powersetCard, card_powerset, card_sdiff_of_subset hDX]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)
  have hmiddle : ((#D).choose (#D / 2) : ℝ) * √(#D) ≤ 2 ^ #D := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, pow_right_comm]
    norm_num
    exact_mod_cast
      MathlibExt.Combinatorics.ScottishBook179Wanted.mul_choose_half_sq_le_four_pow #D
  calc _ ≤ ((#D).choose (#D / 2) * 2 ^ (#X - #D) : ℝ) * √(#D) := by
        gcongr
        exact_mod_cast hcount
    _ = (#D).choose (#D / 2) * √(#D) * 2 ^ (#X - #D) := by ring
    _ ≤ 2 ^ #D * 2 ^ (#X - #D) := by gcongr
    _ = 2 ^ #X := by rw [← pow_add, Nat.add_sub_cancel' (card_le_card hDX)]

variable [Fintype V]

/-- One round of the construction. Vertices with equal labels `f` have rows at distance at most `d`,
every `B` vertices contain monochromatic `a`-sets of both colours, the pairs inside each `H c` have
colour `c`, and the vertices of the large set `W` have at most `φ` mismatches in total. Then the
sets `H c` can gain `a - τ` vertices at the cost of half of `W` and of `a * d` more mismatches. -/
private lemma exists_enlarge [DecidableEq V] {A : V → V → Bool} (hA : ∀ x y, A x y = A y x)
    {f : V → ι} {P : Finset ι} (hf : ∀ v, f v ∈ P) {a b d τ φ B : ℕ}
    (hd : ∀ y z, f y = f z → hammingDist (A y) (A z) ≤ d)
    (ha : ∀ J : Finset V, B ≤ #J → ∀ c, ∃ S ⊆ J, #S = a ∧
      (S : Set V).Pairwise fun x y => A x y = c)
    {H : Bool → Finset V} (hH : ∀ c, (H c : Set V).Pairwise fun x y => A x y = c)
    (hb : #(H true ∪ H false) ≤ b) (hB : #{T ∈ (H true ∪ H false).powerset | #T ≤ τ} ≤ B)
    {W : Finset V} (hφ : ∑ w ∈ W, #(mismatches A H w) ≤ φ)
    (hW : φ + (τ + 1) * (b + #P * B * B) < (τ + 1) * #W) :
    ∃ (H' : Bool → Finset V) (W' : Finset V),
      (∀ c, (H' c : Set V).Pairwise fun x y => A x y = c) ∧ #W ≤ 2 * #W' ∧
      ∑ w ∈ W', #(mismatches A H' w) ≤ φ + a * d ∧
      #(H true) + #(H false) + a ≤ #(H' true) + #(H' false) + τ := by
  classical
  set E := H true ∪ H false with hE
  have hsub : ∀ c, H c ⊆ E := by
    rintro (_ | _)
    · exact subset_union_right
    · exact subset_union_left
  have hmis : ∀ w, mismatches A H w ⊆ E := fun w x hx => by
    obtain ⟨c, hc, -⟩ := mem_mismatches.mp hx
    exact hsub c hc
  -- most of `W` lies outside `E` and has at most `τ` mismatches
  have hbad : (τ + 1) * #{w ∈ W | ¬ #(mismatches A H w) ≤ τ} ≤ φ := by
    rw [mul_comm, ← smul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun w hw => ?_).trans
      ((sum_le_sum_of_subset (filter_subset _ W)).trans hφ)
    have := (mem_filter.mp hw).2
    omega
  have hgood : #W ≤ #({w ∈ W | #(mismatches A H w) ≤ τ} \ E) + b +
      #{w ∈ W | ¬ #(mismatches A H w) ≤ τ} := by
    have h1 := card_filter_add_card_filter_not (s := W) (fun w => #(mismatches A H w) ≤ τ)
    have h2 := le_card_sdiff E {w ∈ W | #(mismatches A H w) ≤ τ}
    omega
  have hlarge : #(P ×ˢ {T ∈ E.powerset | #T ≤ τ}) * B <
      #({w ∈ W | #(mismatches A H w) ≤ τ} \ E) := by
    refine lt_of_le_of_lt (b := #P * B * B) (by rw [card_product]; gcongr) ?_
    by_contra! hcon
    have h1 := Nat.mul_le_mul_left (τ + 1) (hgood.trans (Nat.add_le_add_right
      (Nat.add_le_add_right hcon b) _))
    rw [Nat.mul_add, Nat.add_comm _ b] at h1
    omega
  -- so many of these vertices share their label `i` and their set `T` of mismatches
  obtain ⟨⟨i, T⟩, hq, hJ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun w => (f w, mismatches A H w)) (fun w hw => by
      simp only [mem_sdiff, mem_filter] at hw
      simp [hf, hmis, hw.1.2]) hlarge
  have hT : #T ≤ τ := (mem_filter.mp (mem_product.mp hq).2).2
  set J := {w ∈ {w ∈ W | #(mismatches A H w) ≤ τ} \ E | (f w, mismatches A H w) = (i, T)} with hJdef
  have hJmem : ∀ w ∈ J, w ∉ E ∧ f w = i ∧ mismatches A H w = T := fun w hw => by
    simp only [hJdef, mem_filter, mem_sdiff, Prod.mk.injEq] at hw
    exact ⟨hw.1.2, hw.2⟩
  obtain ⟨z, hz⟩ : J.Nonempty := card_pos.mp (by omega)
  -- keep the part of `W` that `z` sees in its majority colour `c`
  obtain ⟨c, hc⟩ : ∃ c, #W ≤ 2 * #{w ∈ W | A z w = c} := by
    have h1 := card_filter_add_card_filter_not (s := W) (fun w => A z w = true)
    simp only [Bool.not_eq_true] at h1
    by_cases h : #W ≤ 2 * #{w ∈ W | A z w = true}
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨S, hSJ, hSa, hS⟩ := ha J hJ.le c
  have hcross : ∀ x ∈ H c \ T, ∀ y ∈ S, A x y = c := by
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    by_contra h
    exact hx2 ((hJmem y (hSJ hy)).2.2 ▸ mem_mismatches.mpr ⟨c, hx1, h⟩)
  refine ⟨Function.update H c (H c \ T ∪ S), {w ∈ W | A z w = c}, ?_, hc, ?_, ?_⟩
  · intro c'
    by_cases hcc : c' = c
    · subst hcc
      rw [Function.update_self]
      intro x hx y hy hxy
      simp only [coe_union, Set.mem_union, mem_coe] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hH c' (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy
      · exact hcross x hx y hy
      · exact (hA x y).trans (hcross y hy x hx)
      · exact hS hx hy hxy
    · rw [Function.update_of_ne hcc]
      exact hH c'
  · have h1 : ∀ w, #(mismatches A (Function.update H c (H c \ T ∪ S)) w) ≤
        #(mismatches A H w) + #{x ∈ S | A x w ≠ c} := by
      intro w
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      obtain ⟨c', hx1, hx2⟩ := mem_mismatches.mp hx
      rw [mem_union, mem_mismatches, mem_filter]
      by_cases hcc : c' = c
      · subst hcc
        rw [Function.update_self, mem_union, mem_sdiff] at hx1
        rcases hx1 with hx1 | hx1
        · exact Or.inl ⟨c', hx1.1, hx2⟩
        · exact Or.inr ⟨hx1, hx2⟩
      · rw [Function.update_of_ne hcc] at hx1
        exact Or.inl ⟨c', hx1, hx2⟩
    have h2 : ∑ w ∈ W with A z w = c, #{x ∈ S | A x w ≠ c} ≤ a * d := by
      have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := {w ∈ W | A z w = c})
        (t := S) (fun w x => A x w ≠ c)
      simp only [bipartiteAbove, bipartiteBelow] at h3
      rw [h3, ← hSa, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => (card_le_card fun w hw => ?_).trans
        (hd x z ((hJmem x (hSJ hx)).2.1.trans (hJmem z hz).2.1.symm))
      simp only [mem_filter] at hw
      simp only [mem_filter, mem_univ, true_and]
      rw [hw.1.2]
      exact hw.2
    calc _ ≤ ∑ w ∈ W with A z w = c, (#(mismatches A H w) + #{x ∈ S | A x w ≠ c}) :=
          sum_le_sum fun w _ => h1 w
      _ ≤ φ + a * d := by
          rw [sum_add_distrib]
          exact Nat.add_le_add ((sum_le_sum_of_subset (filter_subset _ W)).trans hφ) h2
  · have hdisj : Disjoint (H c \ T) S := disjoint_left.mpr fun x hx hxS =>
      (hJmem x (hSJ hxS)).1 (hsub c (mem_sdiff.mp hx).1)
    have h1 : #(H c) + a ≤ #(H c \ T ∪ S) + τ := by
      rw [card_union_of_disjoint hdisj, hSa]
      have := le_card_sdiff T (H c)
      omega
    cases c
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      omega
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      omega

/-- Suppose that no monochromatic set has more than `b` vertices, while every `B` vertices contain
monochromatic `2 * τ`-sets of both colours. Then a labelling `f` such that vertices with equal
labels have rows at distance at most `d` uses many labels. -/
private lemma card_le_of_labelling {A : V → V → Bool} (hA : ∀ x y, A x y = A y x) {f : V → ι}
    {P : Finset ι} (hf : ∀ v, f v ∈ P) {b d t τ B : ℕ}
    (hd : ∀ y z, f y = f z → hammingDist (A y) (A z) ≤ d)
    (ha : ∀ J : Finset V, B ≤ #J → ∀ c, ∃ S ⊆ J, #S = 2 * τ ∧
      (S : Set V).Pairwise fun x y => A x y = c)
    (hb : ∀ c, ∀ S : Finset V, (S : Set V).Pairwise (fun x y => A x y = c) → #S ≤ b)
    (hB : ∀ s : Finset V, #s ≤ 2 * b → #{T ∈ s.powerset | #T ≤ τ} ≤ B) (ht : 2 * b < t * τ) :
    Fintype.card V ≤ 2 ^ t * (2 * t * d + 2 * b + #P * B * B) := by
  classical
  by_contra! hn
  have key : ∀ j ≤ t, ∃ (H : Bool → Finset V) (W : Finset V),
      (∀ c, (H c : Set V).Pairwise fun x y => A x y = c) ∧ Fintype.card V ≤ 2 ^ j * #W ∧
      ∑ w ∈ W, #(mismatches A H w) ≤ j * (2 * τ * d) ∧ j * τ ≤ #(H true) + #(H false) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun _ => ∅, univ, by simp, by simp, by simp [mismatches], by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨H, W, hH, hW, hφ, hc⟩ := ih (by omega)
      have h1 : 2 * t * d + 2 * b + #P * B * B < #W := by
        refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) (hn.trans_le (hW.trans ?_))
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : #(H true ∪ H false) ≤ 2 * b := by
        have := card_union_le (H true) (H false)
        have := hb true _ (hH true)
        have := hb false _ (hH false)
        omega
      obtain ⟨H', W', hH', hW', hφ', hc'⟩ := exists_enlarge hA hf hd ha hH h2 (hB _ h2) hφ (by
        calc j * (2 * τ * d) + (τ + 1) * (2 * b + #P * B * B)
            = τ * (2 * j * d) + (τ + 1) * (2 * b + #P * B * B) := by ring
          _ ≤ (τ + 1) * (2 * t * d) + (τ + 1) * (2 * b + #P * B * B) := by gcongr <;> omega
          _ = (τ + 1) * (2 * t * d + 2 * b + #P * B * B) := by ring
          _ < (τ + 1) * #W := Nat.mul_lt_mul_of_pos_left h1 (by omega))
      refine ⟨H', W', hH', ?_, ?_, ?_⟩
      · calc _ ≤ 2 ^ j * #W := hW
          _ ≤ 2 ^ j * (2 * #W') := Nat.mul_le_mul_left _ hW'
          _ = _ := by ring
      · exact hφ'.trans_eq (by ring)
      · rw [Nat.succ_mul]
        omega
  obtain ⟨H, W, hH, -, -, hc⟩ := key t le_rfl
  have := hb true _ (hH true)
  have := hb false _ (hH false)
  omega

/-- There is a set of vertices with rows pairwise more than `m` apart such that every row is within
distance `m` of one of them. -/
private lemma exists_separated (A : V → V → Bool) (m : ℕ) :
    ∃ W : Finset V, (W : Set V).Pairwise (fun v w => m < hammingDist (A v) (A w)) ∧
      ∀ y, ∃ x ∈ W, hammingDist (A y) (A x) ≤ m := by
  classical
  obtain ⟨W, hW⟩ := (Set.toFinite {W : Finset V |
    (W : Set V).Pairwise fun v w => m < hammingDist (A v) (A w)}).exists_maximal ⟨∅, by simp⟩
  refine ⟨W, hW.prop, fun y => ?_⟩
  by_contra! h
  have hy : y ∈ W := by
    refine hW.le_of_ge (y := insert y W) ?_ (subset_insert y W) (mem_insert_self y W)
    rw [Set.mem_ofPred_eq, coe_insert]
    exact hW.prop.insert fun x hx _ => ⟨h x hx, hammingDist_comm (A y) (A x) ▸ h x hx⟩
  simpa using h y hy

/-- If the rows of the vertices of `W` are pairwise at distance at least `m`, then some `U ⊇ W` with
at least half of all vertices has few ties, that is ordered pairs of distinct vertices of `W` whose
rows are `true` equally often on `U`. -/
private lemma exists_large_few_ties {A : V → V → Bool} {W : Finset V} {m : ℕ}
    (hW : (W : Set V).Pairwise fun v w => m ≤ hammingDist (A v) (A w)) :
    ∃ U : Finset V, W ⊆ U ∧ Fintype.card V ≤ 2 * #U ∧
      (#{p ∈ W.offDiag | #{x ∈ U | A p.1 x} = #{x ∈ U | A p.2 x}} : ℝ) * √(m - #W) ≤
        2 * (#W : ℝ) ^ 2 := by
  classical
  set X := univ \ W with hX
  let g : Finset V → ℕ := fun R =>
    #{p ∈ W.offDiag | #{x ∈ W ∪ R | A p.1 x} = #{x ∈ W ∪ R | A p.2 x}}
  have hdisj : ∀ R ⊆ X, Disjoint W R := fun R hR =>
    disjoint_left.mpr fun x hx hxR => (mem_sdiff.mp (hR hxR)).2 hx
  have hpair : ∀ p ∈ W.offDiag, (#{R ∈ X.powerset | #{x ∈ W ∪ R | A p.1 x} =
      #{x ∈ W ∪ R | A p.2 x}} : ℝ) * √(m - #W) ≤ 2 ^ #X := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
    have h4 : ∀ R ∈ X.powerset, ∀ v, #{x ∈ W ∪ R | A v x} =
        #{x ∈ W | A v x} + #{x ∈ R | A v x} := fun R hR v => by
      rw [filter_union, card_union_of_disjoint
        (disjoint_filter_filter (hdisj R (mem_powerset.mp hR)))]
    have h5 : m ≤ #{x ∈ X | A p.1 x ≠ A p.2 x} + #W := by
      refine (hW h1 h2 h3).trans ((card_le_card fun x hx => ?_).trans (card_union_le _ _))
      by_cases hxW : x ∈ W <;> simp_all
    rw [filter_congr fun R hR => by rw [h4 R hR, h4 R hR]]
    refine le_trans ?_ (card_balanced X (A p.1) (A p.2) #{x ∈ W | A p.1 x} #{x ∈ W | A p.2 x})
    gcongr
    rw [sub_le_iff_le_add]
    exact_mod_cast h5
  have hsum : ∑ R ∈ X.powerset, (g R : ℝ) * √(m - #W) ≤ #W ^ 2 * 2 ^ #X := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X.powerset)
      (t := W.offDiag) (fun R p => #{x ∈ W ∪ R | A p.1 x} = #{x ∈ W ∪ R | A p.2 x})
    simp only [bipartiteAbove, bipartiteBelow] at h1
    rw [← sum_mul, ← Nat.cast_sum, h1, Nat.cast_sum, sum_mul]
    refine (sum_le_sum hpair).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
    rw [offDiag_card, sq]
    exact_mod_cast Nat.sub_le _ _
  have hcompl : ∑ R ∈ X.powerset, (g (X \ R) : ℝ) * √(m - #W) =
      ∑ R ∈ X.powerset, (g R : ℝ) * √(m - #W) := by
    refine sum_nbij' (X \ ·) (X \ ·) ?_ ?_ ?_ ?_ ?_ <;> intro R hR
    · exact mem_powerset.mpr sdiff_subset
    · exact mem_powerset.mpr sdiff_subset
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR)
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR)
    · rfl
  -- some `R` and its complement in `X` both have few ties, and one of them is large
  obtain ⟨R, hR, hle⟩ := exists_le_of_sum_le (s := X.powerset) ⟨∅, empty_mem_powerset _⟩
    (f := fun R => (g R : ℝ) * √(m - #W) + g (X \ R) * √(m - #W))
    (g := fun _ => 2 * (#W : ℝ) ^ 2) (by
      rw [sum_add_distrib, hcompl, sum_const, card_powerset, nsmul_eq_mul]
      push_cast
      linarith)
  have hRX := mem_powerset.mp hR
  have h1 : #X + #W = Fintype.card V := by
    rw [hX, card_sdiff_add_card_eq_card (subset_univ W), card_univ]
  have h2 : #(X \ R) + #R = #X := card_sdiff_add_card_eq_card hRX
  have h3 : (0 : ℝ) ≤ g R * √(m - #W) := by positivity
  have h4 : (0 : ℝ) ≤ g (X \ R) * √(m - #W) := by positivity
  by_cases h : #X ≤ 2 * #R
  · refine ⟨W ∪ R, subset_union_left, ?_, (le_add_of_nonneg_right h4).trans hle⟩
    rw [card_union_of_disjoint (hdisj R hRX)]
    omega
  · refine ⟨W ∪ (X \ R), subset_union_left, ?_, (le_add_of_nonneg_left h3).trans hle⟩
    rw [card_union_of_disjoint (hdisj _ sdiff_subset)]
    omega

/-- The number of sets of at most `2 * τ` elements among `2 * b + 2 * τ + 1`. It bounds both counts
that the construction needs. -/
private def subsetCount (b τ : ℕ) : ℕ := ∑ j ∈ range (2 * τ + 1), (2 * b + 2 * τ + 1).choose j

/-- The row of `v` in the adjacency matrix of `G`. -/
private def row (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Bool := decide (G.Adj v w)

open MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031Wanted in
/-- If the cliques and independent sets of a graph have at most `b` vertices and the graph has
enough vertices, then it has `s` vertices with rows pairwise more than `m` apart. -/
private lemma exists_separated_card (G : SimpleGraph V) [DecidableRel G.Adj] {b m s t τ : ℕ}
    (hcl : ∀ S : Finset V, G.IsClique (S : Set V) → #S ≤ b)
    (hin : ∀ S : Finset V, G.IsIndepSet (S : Set V) → #S ≤ b) (ht : 2 * b < t * τ)
    (hn : 2 ^ t * (2 * t * (2 * m) + 2 * b + s * subsetCount b τ * subsetCount b τ) <
      Fintype.card V) :
    ∃ W : Finset V, #W = s ∧
      (W : Set V).Pairwise fun v w => m < hammingDist (row G v) (row G w) := by
  classical
  obtain ⟨W, hW, hcov⟩ := exists_separated (row G) m
  rcases le_or_gt s #W with hs | hs
  · obtain ⟨W', hW', hc⟩ := exists_subset_card_eq hs
    exact ⟨W', hc, hW.mono (by exact_mod_cast hW')⟩
  exfalso
  choose f hf hfm using hcov
  have hmono : ∀ c, ∀ S : Finset V, (S : Set V).Pairwise (fun x y => row G x y = c) ↔
      if c then G.IsClique (S : Set V) else G.IsIndepSet (S : Set V) := by
    rintro (_ | _) S <;> simp [row, SimpleGraph.IsClique, SimpleGraph.IsIndepSet]
  have hchoose : (2 * τ + (b + 1)).choose (2 * τ) ≤ subsetCount b τ :=
    (Nat.choose_le_choose _ (by omega)).trans (single_le_sum
      (f := fun j => (2 * b + 2 * τ + 1).choose j) (fun _ _ => Nat.zero_le _) (by simp))
  refine absurd (card_le_of_labelling (A := row G) (fun x y => by simp only [row, G.adj_comm]) hf
    (d := 2 * m) (B := subsetCount b τ) ?_ ?_ ?_ ?_ ht) (not_le.mpr (lt_of_le_of_lt (by gcongr) hn))
  · intro y z hyz
    have h1 := hammingDist_triangle (row G y) (row G (f y)) (row G z)
    have h2 := hfm y
    have h3 := hfm z
    rw [hammingDist_comm, ← hyz] at h3
    omega
  · rintro J hJ (_ | _)
    · rcases exists_clique_or_indep G (b + 1) (2 * τ) J ((by
        rw [Nat.add_comm, ← Nat.choose_symm_add] : _ = _).trans_le (hchoose.trans hJ)) with
        ⟨S, -, hc, h⟩ | ⟨S, hS, hc, h⟩
      · have := hcl S h
        omega
      · exact ⟨S, hS, hc, (hmono _ S).mpr h⟩
    · rcases exists_clique_or_indep G (2 * τ) (b + 1) J (hchoose.trans hJ) with
        ⟨S, hS, hc, h⟩ | ⟨S, -, hc, h⟩
      · exact ⟨S, hS, hc, (hmono _ S).mpr h⟩
      · have := hin S h
        omega
  · rintro (_ | _) S hS
    · exact hin S ((hmono _ S).mp hS)
    · exact hcl S ((hmono _ S).mp hS)
  · intro s hs
    refine (card_le_card (t := (range (2 * τ + 1)).biUnion fun j => s.powersetCard j)
      fun T hT => ?_).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
    · simp only [mem_filter, mem_powerset] at hT
      simp only [mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨#T, by omega, hT.1, rfl⟩
    · rw [card_powersetCard]
      exact Nat.choose_le_choose j (by omega)

end Colouring

/-- For `b ≤ C * L` and `τ` of order `β * L` with `β` small, `subsetCount b τ` is at most a constant
times `exp (L / 8)`. -/
private lemma exists_subsetCount_le {C : ℝ} (hC : 0 < C) :
    ∃ β > (0 : ℝ), ∃ K > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ b τ : ℕ, (b : ℝ) ≤ C * L →
      (τ : ℝ) ≤ β * L + 1 → (subsetCount b τ : ℝ) ≤ K * Real.exp (L / 8) := by
  set y := 32 * C + 2 with hydef
  have hy : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  set β := 1 / (16 * (1 + 2 * Real.log y)) with hβdef
  have hβ : β * (1 + 2 * Real.log y) = 1 / 16 := by
    rw [hβdef]
    field_simp
  refine ⟨β, by positivity, Real.exp (3 / y + 2 * Real.log y), Real.exp_pos _,
    fun L hL b τ hb hτ => ?_⟩
  have h := Real.pow_mul_sum_choose_le_exp (D := 2 * b + 2 * τ + 1) (r := 2 * τ) (by omega)
    (x := 1 / y) (by positivity) (by rw [div_le_one hy0]; linarith)
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv] at h
  calc (subsetCount b τ : ℝ) = ∑ j ∈ range (2 * τ + 1), ((2 * b + 2 * τ + 1).choose j : ℝ) := by
        rw [subsetCount, Nat.cast_sum]
    _ ≤ Real.exp (Real.log y) ^ (2 * τ) * Real.exp ((2 * b + 2 * τ + 1 : ℕ) / y) := by
        rwa [Real.exp_log hy0]
    _ = Real.exp ((2 * b + 2 * τ + 1) / y + 2 * τ * Real.log y) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ Real.exp (3 / y + 2 * Real.log y + L / 8) := by
        refine Real.exp_le_exp.mpr ?_
        have hβL : 0 ≤ β * L := by positivity
        have h1 : (2 * b + 2 * τ + 1) / y ≤ (2 * (C * L) + 2 * (β * L + 1) + 1) / y := by gcongr
        have h2 : 2 * τ * Real.log y ≤ 2 * (β * L + 1) * Real.log y := by gcongr
        have h3 : 2 * (C * L) / y ≤ L / 16 := by
          rw [div_le_iff₀ hy0]
          nlinarith
        have h4 : 2 * (β * L) / y ≤ β * L := by
          rw [div_le_iff₀ hy0]
          nlinarith
        have h5 : (2 * (C * L) + 2 * (β * L + 1) + 1) / y =
            2 * (C * L) / y + 2 * (β * L) / y + 3 / y := by ring
        have h6 : β * L + 2 * (β * L) * Real.log y = L / 16 := by linear_combination L * hβ
        linarith
    _ = _ := Real.exp_add _ _

/-- For all large `n` the hypotheses of `exists_separated_card` on `t` and `τ` can be met when
`b = ⌊C log n⌋`, with `t` depending only on `C`. -/
private lemma exists_parameters {C : ℝ} (hC : 0 < C) :
    ∃ t : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∃ τ : ℕ, 2 * ⌊C * Real.log n⌋₊ < t * τ ∧
      2 ^ t * (2 * t * (2 * (n / (2 ^ (t + 2)) ^ 2)) + 2 * ⌊C * Real.log n⌋₊ +
        ⌈√n⌉₊ * subsetCount ⌊C * Real.log n⌋₊ τ * subsetCount ⌊C * Real.log n⌋₊ τ) < n := by
  obtain ⟨β, hβ, K, hK, hcount⟩ := exists_subsetCount_le hC
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * C / β)
  rw [div_lt_iff₀ hβ] at ht
  refine ⟨t, ?_⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1,
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
      (c := 1 / (2 ^ (t + 4) * C)) (by positivity),
    (Real.tendsto_exp_atTop.comp (hlog.atTop_div_const (r := 4) (by norm_num))).eventually_ge_atTop
      (2 ^ (t + 4) * K ^ 2)] with n hL hCn hKn
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Nat.abs_cast] at hCn hKn
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), abs_of_nonneg (by linarith)] at hCn
  have hn : (1 : ℝ) ≤ n := by
    refine Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr ?_)
    rintro rfl
    norm_num at hL
  have hq4 : Real.exp (Real.log n / 4) ^ 4 = n := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
      Real.exp_log (by linarith)]
  have hq8 : Real.exp (Real.log n / 8) ^ 2 = Real.exp (Real.log n / 4) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hq0 : 0 < Real.exp (Real.log n / 4) := Real.exp_pos _
  generalize Real.exp (Real.log n / 4) = q at hq4 hq8 hKn hq0
  generalize Real.log n = L at *
  have hqr : √n = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hb : (⌊C * L⌋₊ : ℝ) ≤ C * L := Nat.floor_le (by positivity)
  have hB := hcount L (by linarith) ⌊C * L⌋₊ ⌈β * L⌉₊ hb (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨⌈β * L⌉₊, ?_, ?_⟩
  · have h1 : (2 * ⌊C * L⌋₊ : ℝ) < t * ⌈β * L⌉₊ := by
      calc (2 * ⌊C * L⌋₊ : ℝ) ≤ 2 * C * L := by linarith
        _ < t * β * L := by gcongr
        _ = t * (β * L) := by ring
        _ ≤ t * ⌈β * L⌉₊ := by gcongr; exact Nat.le_ceil _
    exact_mod_cast h1
  · generalize subsetCount ⌊C * L⌋₊ ⌈β * L⌉₊ = B at hB
    generalize ⌊C * L⌋₊ = b at hb
    have hs : (⌈√n⌉₊ : ℝ) ≤ 2 * q ^ 2 := by
      have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg n)).le
      have h2 := Real.one_le_sqrt.mpr hn
      rw [← hqr]
      linarith
    generalize ⌈√n⌉₊ = s at hs
    have h1 : 2 * (2 ^ t * (2 * t * (2 * (n / (2 ^ (t + 2)) ^ 2)))) ≤ n := by
      calc _ = 2 ^ (t + 3) * t * (n / (2 ^ (t + 2)) ^ 2) := by ring
        _ ≤ 2 ^ (t + 3) * 2 ^ (t + 1) * (n / (2 ^ (t + 2)) ^ 2) := by
          gcongr
          exact (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_succ one_lt_two)).le
        _ = (2 ^ (t + 2)) ^ 2 * (n / (2 ^ (t + 2)) ^ 2) := by ring
        _ ≤ n := Nat.mul_div_le _ _
    generalize n / (2 ^ (t + 2)) ^ 2 = m at h1
    have h2 : 2 * (2 ^ t * (2 * t * (2 * m)) : ℝ) ≤ n := by exact_mod_cast h1
    have h3 : 8 * (2 ^ t * (2 * b) : ℝ) ≤ n := by
      calc 8 * (2 ^ t * (2 * b) : ℝ) = 2 ^ (t + 4) * b := by ring
        _ ≤ 2 ^ (t + 4) * (C * L) := by gcongr
        _ = L * (2 ^ (t + 4) * C) := by ring
        _ ≤ n := hCn
    have h4 : 8 * (2 ^ t * (s * B * B) : ℝ) ≤ n := by
      calc 8 * (2 ^ t * (s * B * B) : ℝ) = 8 * 2 ^ t * s * (B : ℝ) ^ 2 := by ring
        _ ≤ 8 * 2 ^ t * (2 * q ^ 2) * (K * Real.exp (L / 8)) ^ 2 := by gcongr
        _ = 2 ^ (t + 4) * K ^ 2 * q ^ 2 * Real.exp (L / 8) ^ 2 := by ring
        _ ≤ q * q ^ 2 * q := by rw [hq8]; gcongr
        _ = n := by rw [← hq4]; ring
    have h5 : (2 ^ t * (2 * t * (2 * m) + 2 * b + s * B * B) : ℝ) < n := by linarith
    exact_mod_cast h5

/-- If `n` is large and `⌈√n⌉` vertices of `G` have rows pairwise more than `n / E ^ 2` apart, then
`G` has an induced subgraph on at least `n / (1 + 8 * E)` vertices with at least `√n / (1 + 8 * E)`
distinct degrees. -/
private lemma exists_many_degrees {n E : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < E) (hn : 8 * (E : ℝ) ^ 2 ≤ √n) {W : Finset (Fin n)} (hWn : #W = ⌈√n⌉₊)
    (hW : (W : Set (Fin n)).Pairwise fun v w => n / E ^ 2 < hammingDist (row G v) (row G w)) :
    ∃ U : Finset (Fin n), 1 / (1 + 8 * E : ℝ) * n ≤ #U ∧
      1 / (1 + 8 * E : ℝ) * √n ≤ inducedDistinctDegrees G U := by
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hr1 : (8 : ℝ) ≤ √n := by nlinarith
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.mp (by linarith)
  have hrr : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hs1 : √n ≤ #W := hWn ▸ Nat.le_ceil _
  have hs2 : (#W : ℝ) ≤ √n + 1 := hWn ▸ (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨U, hWU, hU, htie⟩ := exists_large_few_ties (hW.mono' fun _ _ => le_of_lt)
  rw [Fintype.card_fin] at hU
  have himage : #(W.image fun v => #{x ∈ U | row G v x}) ≤ inducedDistinctDegrees G U := by
    simp only [row, decide_eq_true_eq]
    refine (card_le_card (image_subset_image hWU)).trans_eq ?_
    unfold inducedDistinctDegrees
    congr!
  have hdeg := (card_sq_le_card_image_mul W fun v => #{x ∈ U | row G v x}).trans
    (Nat.mul_le_mul_right _ himage)
  generalize #{p ∈ W.offDiag | #{x ∈ U | row G p.1 x} = #{x ∈ U | row G p.2 x}} = g at htie hdeg
  generalize #W = s at *
  have hroot : √n / (2 * E) ≤ √((n / E ^ 2 : ℕ) - s) := by
    apply Real.le_sqrt_of_sq_le
    have h1 : (n : ℝ) ≤ E ^ 2 * ((n / E ^ 2 : ℕ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n (pow_pos hE 2)).le
    have h2 : (E : ℝ) ^ 2 * (s + 1) ≤ E ^ 2 * (2 * √n) := by gcongr; linarith
    have h3 : E ^ 2 * (2 * √n) ≤ n / 4 := by nlinarith
    rw [div_pow, Real.sq_sqrt hn0.le, div_le_iff₀ (by positivity)]
    linarith
  have hg : (g : ℝ) ≤ 8 * E * s := by
    have h1 : g * (√n / (2 * E)) ≤ 2 * (s : ℝ) * (2 * √n) := by
      calc _ ≤ g * √((n / E ^ 2 : ℕ) - s) := by gcongr
        _ ≤ 2 * (s : ℝ) * s := by rw [mul_assoc, ← sq]; exact htie
        _ ≤ 2 * (s : ℝ) * (2 * √n) := by gcongr; linarith
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    exact le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < √n by linarith)
  have hE' : (0 : ℝ) < 1 + 8 * E := by positivity
  refine ⟨U, ?_, ?_⟩
  · have h1 : (n : ℝ) ≤ 2 * #U := by exact_mod_cast hU
    rw [one_div_mul_eq_div, div_le_iff₀ hE']
    nlinarith
  · rw [one_div_mul_eq_div, div_le_iff₀ hE']
    refine hs1.trans (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < s by linarith))
    calc (s : ℝ) * s = s ^ 2 := by ring
      _ ≤ inducedDistinctDegrees G U * (s + g) := by exact_mod_cast hdeg
      _ ≤ inducedDistinctDegrees G U * (s + 8 * E * s) := by gcongr
      _ = _ := by ring

/--
Resolved true: Bukh and Sudakov proved that every graph on `n` vertices with no clique or
independent set of size `C log n` has an induced subgraph on `α n` vertices in which `β √n` vertices
have distinct degrees, with `α, β > 0` depending only on `C`; erdosproblems.com/637 lists the
problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #637,
https://www.erdosproblems.com/637 (status PROVED); resolution: B. Bukh and B. Sudakov, Induced
subgraphs of Ramsey graphs with many distinct degrees, J. Combin. Theory Ser. B 97 (2007), 612-619,
abstract: every graph on n vertices with hom(G) < C log n contains an induced subgraph of order αn
in which βn^{1/2} vertices have different degrees, α and β depending only on C;
erdosproblems.com/637: proved by Bukh and Sudakov.
-/
public theorem ramseyGraphInducedManyDegrees_holds : ramseyGraphInducedManyDegrees := by
  classical
  intro C hC
  obtain ⟨t, ht⟩ := exists_parameters hC
  refine ⟨1 / (1 + 8 * (2 ^ (t + 2) : ℕ)), by positivity, ?_⟩
  filter_upwards [ht, (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 * ((2 ^ (t + 2) : ℕ) : ℝ) ^ 2)]
    with n ⟨τ, hτ, hsize⟩ hn G hcl hin
  obtain ⟨W, hWn, hW⟩ := exists_separated_card G
    (fun S hS => Nat.le_floor ((Nat.cast_le.mpr hS.card_le_cliqueNum).trans hcl.le))
    (fun S hS => Nat.le_floor ((Nat.cast_le.mpr hS.card_le_indepNum).trans hin.le))
    hτ (by rwa [Fintype.card_fin])
  exact exists_many_degrees G (by positivity) hn hWn hW

end MathlibExt.GraphTheory.RamseyGraphDistinctDegreesErdosProblem637Wanted
