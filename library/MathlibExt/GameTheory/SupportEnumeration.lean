/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson

import MathlibExt.Analysis.Convex.StdSimplexWeights

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-! # Support enumeration for bimatrix games

Let `A B : Fin m → Fin n → ℚ` be the payoff matrices of a bimatrix game; both players maximize.
For `I ⊆ Fin m` and `J ⊆ Fin n` the support system `S(I, J)` (`SupportSystem`) has unknowns
`x, y, u, v`: `x` and `y` are nonnegative, sum to `1` and vanish outside `I` and `J` (zeros inside
`I` and `J` are allowed), `(Ay)ᵢ = u` for `i ∈ I` and `(Ay)ᵢ ≤ u` for all `i`, and
`(Bᵀx)ⱼ = v` for `j ∈ J` and `(Bᵀx)ⱼ ≤ v` for all `j`. The levels `u, v` are free signed values;
no positivity or nondegeneracy is assumed.

**Oracle model.** A query is the support system of `(A, B)` at `(I, J)`, given as `(A, B, I, J)`.
An oracle (`SupportOracle`) is a Lean function, hence total and terminating; it answers `some w`
with a rational witness `w = (x, y, u, v)` or `none`. Its laws at `(A, B)` (`SupportOracle.Lawful`)
are hypotheses of the theorems: a returned witness solves the rational system, and `none` excludes
every real solution. `supportEnumeration` returns the witness of the first pair reported
feasible, in the fixed order of `supportPairs`. Informally, `List.findSome?` stops at that first
pair, so at most `(2 ^ m - 1) * (2 ^ n - 1)` pairs — the count in `length_supportPairs` — are
examined; no declaration counts oracle calls. Matching pennies is evaluated with a fixture oracle
proved lawful at matching pennies, on every support pair.

## Clause map

* S1, support systems and best responses: `SupportSystem`, `instDecidableSupportSystem`,
  `realMatrix`, `SupportSystem.ratCast`, `SupportSystem.exists_isBimatrixNash`,
  `SupportSystem.bilinPayoff_eq_rowLevel`, `SupportSystem.bilinPayoff_eq_colLevel`,
  `isBimatrixNash_iff_exists_supportSystem`.
* S2, oracle model: `SupportWitness`, `SupportOracle`, `SupportOracle.Lawful`.
* S3, procedure and pair count: `supports`, `supportPairs`, `mem_supportPairs`,
  `nodup_supportPairs`, `length_supportPairs`, `supportEnumeration`,
  `supportEnumeration_first_feasible`.
* S4, soundness and completeness: `supportEnumeration_sound`, `isSome_of_isBimatrixNash`,
  `isSome_supportEnumeration_iff`.
* S5, matching pennies: `matchingPenniesA`, `matchingPenniesB`, `matchingPenniesOracle`,
  `matchingPenniesOracle_lawful`, `supportEnumeration_matchingPennies`.

## References

* R. Savani and B. von Stengel, *Hard-to-solve bimatrix games*, Econometrica 74 (2006), 397–429,
  Section 1 (support enumeration) and Lemma 1 (best responses are characterized by supports).
  Savani and von Stengel, Section 1, credit support enumeration to Dickhaut and Kaplan (1991),
  Porter, Nudelman and Shoham (2004), and Bárány, Vempala and Vetta (2005).
* J. Nash, *Non-cooperative games*, Ann. of Math. 54 (1951), 286-295, for the best-response
  condition.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SupportEnumeration

open Convexity LemkeHowsonWanted

section System

variable {K M N : Type*} [Semiring K] [LE K] [Fintype M] [Fintype N]

/-- **Support system** `S(I, J)` of the bimatrix game `(A, B)`: `x` and `y` are probability
vectors vanishing outside `I` and `J`, every row in `I` earns the level `u` against `y` and no
row earns more, and every column in `J` earns the level `v` against `x` and no column earns
more. -/
def SupportSystem (A B : M → N → K) (I : Finset M) (J : Finset N) (x : M → K) (y : N → K)
    (u v : K) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ i ∉ I, x i = 0) ∧
    (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧ (∀ j ∉ J, y j = 0) ∧
    (∀ i ∈ I, ∑ j, A i j * y j = u) ∧ (∀ i, ∑ j, A i j * y j ≤ u) ∧
    (∀ j ∈ J, ∑ i, x i * B i j = v) ∧ ∀ j, ∑ i, x i * B i j ≤ v

/-- **Decidability of a support system.** With finite row and column types, decidable equality
on the indices and scalars, and decidable scalar inequalities, feasibility of the given weights
and levels is decidable. -/
instance instDecidableSupportSystem [DecidableEq M] [DecidableEq N] [DecidableEq K] [DecidableLE K]
    (A B : M → N → K)
    (I : Finset M) (J : Finset N) (x : M → K) (y : N → K) (u v : K) :
    Decidable (SupportSystem A B I J x y u v) := by
  unfold SupportSystem
  infer_instance

end System

variable {M N : Type*} [Fintype M] [Fintype N]

/-- The real payoff matrix with the entries of the rational matrix `A`. -/
def realMatrix (A : M → N → ℚ) : M → N → ℝ := fun i j => (A i j : ℝ)

/-- A rational solution of a support system is a real solution of the cast system. -/
theorem SupportSystem.ratCast {A B : M → N → ℚ} {I : Finset M} {J : Finset N} {x : M → ℚ}
    {y : N → ℚ} {u v : ℚ} (h : SupportSystem A B I J x y u v) :
    SupportSystem (realMatrix A) (realMatrix B) I J (fun i => (x i : ℝ)) (fun j => (y j : ℝ))
      (u : ℝ) (v : ℝ) := by
  obtain ⟨hx0, hx1, hxI, hy0, hy1, hyJ, hAu, hAle, hBv, hBle⟩ := h
  have cast_sum_x : ∑ i, ((x i : ℝ)) = ((∑ i, x i : ℚ) : ℝ) := (Rat.cast_sum _ _).symm
  have cast_sum_y : ∑ j, ((y j : ℝ)) = ((∑ j, y j : ℚ) : ℝ) := (Rat.cast_sum _ _).symm
  have cast_payoff_A : ∀ i, ∑ j, realMatrix A i j * ((y j : ℝ)) =
      ((∑ j, A i j * y j : ℚ) : ℝ) := by
    intro i
    simp only [Rat.cast_sum, Rat.cast_mul, realMatrix]
  have cast_payoff_B : ∀ j, ∑ i, ((x i : ℝ)) * realMatrix B i j =
      ((∑ i, x i * B i j : ℚ) : ℝ) := by
    intro j
    simp only [Rat.cast_sum, Rat.cast_mul, realMatrix]
  refine ⟨fun i => by change (0 : ℝ) ≤ (x i : ℝ); exact_mod_cast hx0 i, ?_,
    fun i hi => by change ((x i : ℝ)) = 0; exact_mod_cast hxI i hi,
    fun j => by change (0 : ℝ) ≤ (y j : ℝ); exact_mod_cast hy0 j, ?_,
    fun j hj => by change ((y j : ℝ)) = 0; exact_mod_cast hyJ j hj,
    fun i hi => ?_, fun i => ?_, fun j hj => ?_, fun j => ?_⟩
  · rw [cast_sum_x, hx1, Rat.cast_one]
  · rw [cast_sum_y, hy1, Rat.cast_one]
  · rw [cast_payoff_A i, hAu i hi]
  · rw [cast_payoff_A i]; exact_mod_cast hAle i
  · rw [cast_payoff_B j, hBv j hj]
  · rw [cast_payoff_B j]; exact_mod_cast hBle j

/-- **Soundness of support systems.** The weights of a real solution of any support system form a
Nash equilibrium. -/
theorem SupportSystem.exists_isBimatrixNash {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {x : M → ℝ} {y : N → ℝ} {u v : ℝ} (h : SupportSystem A B I J x y u v) :
    ∃ (σ : StdSimplex ℝ M) (τ : StdSimplex ℝ N), ⇑σ.weights = x ∧ ⇑τ.weights = y ∧
      IsBimatrixNash A B σ τ := by
  obtain ⟨hx0, hx1, hxI, hy0, hy1, hyJ, hAu, hAle, hBv, hBle⟩ := h
  refine ⟨StdSimplex.ofWeights x hx0 hx1, StdSimplex.ofWeights y hy0 hy1, ?_, ?_, ?_⟩
  · funext i; exact StdSimplex.ofWeights_weights x hx0 hx1 i
  · funext j; exact StdSimplex.ofWeights_weights y hy0 hy1 j
  · rw [isBimatrixNash_iff]
    constructor
    · intro i hi
      rw [StdSimplex.ofWeights_weights] at hi
      have hiI : i ∈ I := by
        by_contra hc
        exact hi (hxI i hc)
      simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i'
      simp only [StdSimplex.ofWeights_weights]
      calc ∑ j, A i' j * y j ≤ u := hAle i'
        _ = ∑ j, A i j * y j := (hAu i hiI).symm
    · intro j hj
      rw [StdSimplex.ofWeights_weights] at hj
      have hjJ : j ∈ J := by
        by_contra hc
        exact hj (hyJ j hc)
      simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j'
      simp only [StdSimplex.ofWeights_weights]
      calc ∑ i, x i * B i j' ≤ v := hBle j'
        _ = ∑ i, x i * B i j := (hBv j hjJ).symm

/-- **The row level is the row player's expected payoff.** If the weights of `σ` and `τ` solve
a support system with levels `u` and `v`, then `σᵀAτ = u`. -/
theorem SupportSystem.bilinPayoff_eq_rowLevel {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {σ : StdSimplex ℝ M} {τ : StdSimplex ℝ N} {u v : ℝ}
    (h : SupportSystem A B I J σ.weights τ.weights u v) : bilinPayoff A σ τ = u := by
  obtain ⟨-, hx1, hxI, -, -, -, hAu, -, -, -⟩ := h
  rw [bilinPayoff_eq_left]
  have hterm : ∀ i, σ.weights i * ∑ j, A i j * τ.weights j = σ.weights i * u := by
    intro i
    by_cases hi : i ∈ I
    · rw [hAu i hi]
    · rw [hxI i hi, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, hx1, one_mul]

/-- **The column level is the column player's expected payoff.** If the weights of `σ` and `τ`
solve a support system with levels `u` and `v`, then `σᵀBτ = v`. -/
theorem SupportSystem.bilinPayoff_eq_colLevel {A B : M → N → ℝ} {I : Finset M} {J : Finset N}
    {σ : StdSimplex ℝ M} {τ : StdSimplex ℝ N} {u v : ℝ}
    (h : SupportSystem A B I J σ.weights τ.weights u v) : bilinPayoff B σ τ = v := by
  obtain ⟨-, -, -, -, hy1, hyJ, -, -, hBv, -⟩ := h
  rw [bilinPayoff_eq_right]
  have hterm : ∀ j, τ.weights j * ∑ i, σ.weights i * B i j = τ.weights j * v := by
    intro j
    by_cases hj : j ∈ J
    · rw [hBv j hj]
    · rw [hyJ j hj, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hy1, one_mul]

/-- Helper: a simplex-weighted average equals a uniform upper bound attained on the
support. -/
private theorem sum_weights_mul_eq {X : Type*} [Fintype X] (σ : StdSimplex ℝ X)
    (p : X → ℝ) (u : ℝ)
    (heq : ∀ i ∈ σ.weights.support, p i = u) :
    ∑ i, σ.weights i * p i = u := by
  have hterm : ∀ i ∈ (Finset.univ : Finset X), σ.weights i * p i = σ.weights i * u := by
    intro i _
    by_cases hi : σ.weights i = 0
    · simp [hi]
    · rw [heq i (Finsupp.mem_support_iff.mpr hi)]
  calc ∑ i, σ.weights i * p i = ∑ i, σ.weights i * u := Finset.sum_congr rfl hterm
    _ = u := by rw [← Finset.sum_mul, σ.total_of_fintype, one_mul]

/-- **Best-response condition as a support system** (Savani and von Stengel, Lemma 1, after
Nash 1951). A mixed pair is a Nash equilibrium iff, for some levels `u` and `v`, it solves
the support system of its own supports. -/
theorem isBimatrixNash_iff_exists_supportSystem (A B : M → N → ℝ) (σ : StdSimplex ℝ M)
    (τ : StdSimplex ℝ N) :
    IsBimatrixNash A B σ τ ↔
      ∃ u v, SupportSystem A B σ.weights.support τ.weights.support σ.weights τ.weights u v := by
  constructor
  · intro hNash
    obtain ⟨hrow, hcol⟩ := (isBimatrixNash_iff A B σ τ).mp hNash
    have rowmax : ∀ i, σ.weights i ≠ 0 →
        ∀ i', ∑ j, A i' j * τ.weights j ≤ ∑ j, A i j * τ.weights j := by
      intro i hi i'
      have hm := hrow i hi
      simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm i'
    have colmax : ∀ j, τ.weights j ≠ 0 →
        ∀ j', ∑ i, σ.weights i * B i j' ≤ ∑ i, σ.weights i * B i j := by
      intro j hj j'
      have hm := hcol j hj
      simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm j'
    have hsuppσ := σ.support_weights_nonempty
    have hsuppτ := τ.support_weights_nonempty
    refine ⟨bilinPayoff A σ τ, bilinPayoff B σ τ, fun i => σ.weights_nonneg i,
      σ.total_of_fintype, fun i hi => Finsupp.notMem_support_iff.mp hi,
      fun j => τ.weights_nonneg j, τ.total_of_fintype,
      fun j hj => Finsupp.notMem_support_iff.mp hj, ?_, ?_, ?_, ?_⟩
    · intro i hi
      change ∑ j, A i j * τ.weights j = bilinPayoff A σ τ
      have hne : σ.weights i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have heq : ∀ i' ∈ σ.weights.support, (∑ j, A i' j * τ.weights j) =
          ∑ j, A i j * τ.weights j := by
        intro i' hi'
        exact le_antisymm (rowmax i hne i') (rowmax i' (Finsupp.mem_support_iff.mp hi') i)
      have havg := sum_weights_mul_eq σ (fun i' => ∑ j, A i' j * τ.weights j)
        (∑ j, A i j * τ.weights j) heq
      rw [bilinPayoff_eq_left]
      exact havg.symm
    · intro i'
      change ∑ j, A i' j * τ.weights j ≤ bilinPayoff A σ τ
      obtain ⟨i, hi⟩ := hsuppσ
      have hne : σ.weights i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have heq : bilinPayoff A σ τ = ∑ j, A i j * τ.weights j := by
        have heq' : ∀ i'' ∈ σ.weights.support, (∑ j, A i'' j * τ.weights j) =
            ∑ j, A i j * τ.weights j := by
          intro i'' hi''
          exact le_antisymm (rowmax i hne i'') (rowmax i'' (Finsupp.mem_support_iff.mp hi'') i)
        have havg := sum_weights_mul_eq σ (fun i'' => ∑ j, A i'' j * τ.weights j)
          (∑ j, A i j * τ.weights j) heq'
        rw [bilinPayoff_eq_left]
        exact havg
      rw [heq]
      exact rowmax i hne i'
    · intro j hj
      change ∑ i, σ.weights i * B i j = bilinPayoff B σ τ
      have hne : τ.weights j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have heq : ∀ j' ∈ τ.weights.support, (∑ i, σ.weights i * B i j') =
          ∑ i, σ.weights i * B i j := by
        intro j' hj'
        exact le_antisymm (colmax j hne j') (colmax j' (Finsupp.mem_support_iff.mp hj') j)
      have havg := sum_weights_mul_eq τ (fun j' => ∑ i, σ.weights i * B i j')
        (∑ i, σ.weights i * B i j) heq
      rw [bilinPayoff_eq_right]
      exact havg.symm
    · intro j'
      change ∑ i, σ.weights i * B i j' ≤ bilinPayoff B σ τ
      obtain ⟨j, hj⟩ := hsuppτ
      have hne : τ.weights j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have heq : bilinPayoff B σ τ = ∑ i, σ.weights i * B i j := by
        have heq' : ∀ j'' ∈ τ.weights.support, (∑ i, σ.weights i * B i j'') =
            ∑ i, σ.weights i * B i j := by
          intro j'' hj''
          exact le_antisymm (colmax j hne j'') (colmax j'' (Finsupp.mem_support_iff.mp hj'') j)
        have havg := sum_weights_mul_eq τ (fun j'' => ∑ i, σ.weights i * B i j'')
          (∑ i, σ.weights i * B i j) heq'
        rw [bilinPayoff_eq_right]
        exact havg
      rw [heq]
      exact colmax j hne j'
  · rintro ⟨u, v, hsys⟩
    obtain ⟨σ', τ', hσ, hτ, hNash⟩ := SupportSystem.exists_isBimatrixNash hsys
    have e1 : σ' = σ := StdSimplex.ext (Finsupp.ext fun i => congrFun hσ i)
    have e2 : τ' = τ := StdSimplex.ext (Finsupp.ext fun j => congrFun hτ j)
    subst e1
    subst e2
    exact hNash

variable {m n : ℕ}

/-- The nonempty subsets of `Fin m`, in the order of `List.sublists (List.finRange m)`. -/
def supports (m : ℕ) : List (Finset (Fin m)) :=
  ((List.finRange m).sublists.filter fun l => !l.isEmpty).map List.toFinset

/-- The pairs `(I, J)` of nonempty supports in a fixed order: `I` in the order of `supports m`
and, for each `I`, `J` in the order of `supports n`. -/
def supportPairs (m n : ℕ) : List (Finset (Fin m) × Finset (Fin n)) :=
  supports m ×ˢ supports n

/-- Helper: the enumerated supports are exactly the nonempty finsets. -/
private theorem mem_supports {m : ℕ} {I : Finset (Fin m)} :
    I ∈ supports m ↔ I.Nonempty := by
  constructor
  · intro h
    rw [supports, List.mem_map] at h
    obtain ⟨l, hl, rfl⟩ := h
    rw [List.mem_filter] at hl
    obtain ⟨-, hisempty⟩ := hl
    have hne : l ≠ [] := by
      rintro rfl
      simp at hisempty
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨b, ?_⟩
    simp [List.mem_toFinset]
  · intro h
    obtain ⟨i, hi⟩ := h
    rw [supports, List.mem_map]
    refine ⟨(List.finRange m).filter (fun a => decide (a ∈ I)), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩
      have hmem : i ∈ (List.finRange m).filter (fun a => decide (a ∈ I)) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi]⟩
      have hne : (List.finRange m).filter (fun a => decide (a ∈ I)) ≠ [] :=
        List.ne_nil_of_mem hmem
      obtain ⟨b, l', heq⟩ := List.exists_cons_of_ne_nil hne
      rw [heq]
      rfl
    · ext a
      simp

/-- Every pair of nonempty supports, of any cardinalities, is enumerated. -/
theorem mem_supportPairs {p : Finset (Fin m) × Finset (Fin n)} :
    p ∈ supportPairs m n ↔ p.1.Nonempty ∧ p.2.Nonempty := by
  obtain ⟨I, J⟩ := p
  rw [supportPairs, List.mem_product]
  exact ⟨fun h => ⟨mem_supports.mp h.1, mem_supports.mp h.2⟩,
    fun h => ⟨mem_supports.mpr h.1, mem_supports.mpr h.2⟩⟩

/-- Helper: a sublist of a duplicate-free list is the filter by its own elements. -/
private theorem filter_toFinset_mem_of_sublist {m : ℕ} (L : List (Fin m)) :
    ∀ {s : List (Fin m)}, L.Nodup → s.Sublist L →
      L.filter (fun a => decide (a ∈ s.toFinset)) = s := by
  induction L with
  | nil =>
    intro s _hL h
    have hs : s = [] := List.sublist_nil.mp h
    subst hs
    rfl
  | cons b L ih =>
    intro s hL h
    rw [List.sublist_cons_iff] at h
    rcases h with h' | ⟨r, rfl, h'⟩
    · have hbL : b ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      have hpb : (fun a => decide (a ∈ s.toFinset)) b = false := by
        change decide (b ∈ s.toFinset) = false
        rw [decide_eq_false_iff_not]
        intro hmem
        exact hbL (h'.subset (List.mem_toFinset.mp hmem))
      have hneg : ¬ (fun a => decide (a ∈ s.toFinset)) b = true := by
        intro hcon
        rw [hpb] at hcon
        simp at hcon
      rw [List.filter_cons, ite_eq_right hneg]
      exact ih hL' h'
    · have hbL : b ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      have hpb : (fun a => decide (a ∈ (b :: r).toFinset)) b = true := by
        change decide (b ∈ (b :: r).toFinset) = true
        simp [List.mem_toFinset]
      rw [List.filter_cons, ite_eq_left hpb]
      congr 1
      have hcongr : L.filter (fun a => decide (a ∈ (b :: r).toFinset)) =
          L.filter (fun a => decide (a ∈ r.toFinset)) := by
        apply List.filter_congr
        intro a ha
        have hab : a ≠ b := by
          rintro rfl
          exact hbL ha
        simp only [List.mem_toFinset, List.mem_cons, hab, false_or]
      rw [hcongr]
      exact ih hL' h'

/-- Helper: no support is enumerated twice. -/
private theorem nodup_supports {m : ℕ} : (supports m).Nodup := by
  rw [supports]
  refine List.Nodup.map_on ?_ ?_
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [List.mem_filter] at hl₁ hl₂
    have hsub1 : l₁.Sublist (List.finRange m) := List.mem_sublists.mp hl₁.1
    have hsub2 : l₂.Sublist (List.finRange m) := List.mem_sublists.mp hl₂.1
    have hL : (List.finRange m).Nodup := List.nodup_finRange m
    have e1 := filter_toFinset_mem_of_sublist (List.finRange m) (s := l₁) hL hsub1
    have e2 := filter_toFinset_mem_of_sublist (List.finRange m) (s := l₂) hL hsub2
    rw [heq] at e1
    exact e1.symm.trans e2
  · exact List.Nodup.filter _ (List.nodup_sublists.mpr (List.nodup_finRange m))

/-- No pair is enumerated twice. -/
theorem nodup_supportPairs : (supportPairs m n).Nodup := by
  rw [supportPairs]
  exact nodup_supports.product nodup_supports

/-- Helper: filtering out the empty sublist is erasing it. -/
private theorem filter_erase_nil {m : ℕ} (S : List (List (Fin m))) (hn : S.Nodup)
    (hm : [] ∈ S) : S.filter (fun l => !l.isEmpty) = S.erase [] := by
  induction S with
  | nil => simp at hm
  | cons x xs ih =>
    have hnhead : x ∉ xs := (List.nodup_cons.mp hn).1
    have hntail : xs.Nodup := (List.nodup_cons.mp hn).2
    by_cases hx : x = []
    · subst hx
      have hnil : [] ∉ xs := hnhead
      have hpfalse : (fun l : List (Fin m) => !l.isEmpty) [] = false := rfl
      have hneg : ¬ (fun l : List (Fin m) => !l.isEmpty) [] = true := by
        intro hcon
        rw [hpfalse] at hcon
        simp at hcon
      rw [List.filter_cons, ite_eq_right hneg, List.erase_cons_head]
      have htrue : ∀ y ∈ xs, (fun l : List (Fin m) => !l.isEmpty) y = true := by
        intro y hy
        have hyne : y ≠ [] := by
          rintro rfl
          exact hnil hy
        cases y with
        | nil => exact absurd rfl hyne
        | cons a as => rfl
      have hcongr : xs.filter (fun l => !l.isEmpty) = xs.filter (fun _ => true) :=
        List.filter_congr fun y hy => htrue y hy
      rw [hcongr, List.filter_true]
    · have hpx : (fun l : List (Fin m) => !l.isEmpty) x = true := by
        cases x with
        | nil => simp at hx
        | cons a as => rfl
      have hmem : [] ∈ xs := by
        have hmc := hm
        simp only [List.mem_cons] at hmc
        rcases hmc with hEq | hmem
        · exact absurd hEq.symm hx
        · exact hmem
      rw [List.filter_cons, ite_eq_left hpx]
      have hbeq : ¬(x == []) = true := by
        rw [beq_iff_eq]
        exact hx
      rw [List.erase_cons_tail hbeq]
      congr 1
      exact ih hntail hmem

/-- Helper: there are `2 ^ m - 1` nonempty supports. -/
private theorem length_supports {m : ℕ} : (supports m).length = 2 ^ m - 1 := by
  have hmem : [] ∈ (List.finRange m).sublists :=
    List.mem_sublists.mpr (List.nil_sublist _)
  have hnod : (List.finRange m).sublists.Nodup :=
    List.nodup_sublists.mpr (List.nodup_finRange m)
  rw [supports, List.length_map,
    filter_erase_nil _ hnod hmem, List.length_erase_of_mem hmem,
    List.length_sublists, List.length_finRange]

/-- There are exactly `(2 ^ m - 1) * (2 ^ n - 1)` pairs of nonempty supports. -/
theorem length_supportPairs : (supportPairs m n).length = (2 ^ m - 1) * (2 ^ n - 1) := by
  rw [supportPairs, List.length_product, length_supports, length_supports]

/-- A rational witness `(x, y, u, v)` for a support system of an `m × n` game. -/
structure SupportWitness (m n : ℕ) where
  /-- The weights of the row player. -/
  x : Fin m → ℚ
  /-- The weights of the column player. -/
  y : Fin n → ℚ
  /-- The payoff level of the row player. -/
  u : ℚ
  /-- The payoff level of the column player. -/
  v : ℚ
deriving DecidableEq

/-- An oracle for the support systems of `m × n` rational bimatrix games: on the query
`(A, B, I, J)` it answers `some w` with a rational witness, or `none`. -/
abbrev SupportOracle (m n : ℕ) : Type :=
  (Fin m → Fin n → ℚ) → (Fin m → Fin n → ℚ) → Finset (Fin m) → Finset (Fin n) →
    Option (SupportWitness m n)

/-- **Laws of an exact oracle at the game `(A, B)`**, for every query `(I, J)`. -/
structure SupportOracle.Lawful (O : SupportOracle m n) (A B : Fin m → Fin n → ℚ) : Prop where
  /-- A returned rational witness solves the queried rational system. -/
  sound : ∀ I J w, O A B I J = some w → SupportSystem A B I J w.x w.y w.u w.v
  /-- The answer `none` excludes every real solution of the queried system. -/
  infeasible : ∀ I J, O A B I J = none →
    ∀ x y u v, ¬ SupportSystem (realMatrix A) (realMatrix B) I J x y u v

/-- **Support enumeration.** Ask `O` about the support systems of `(A, B)` for the pairs of
`supportPairs m n` in order, and return the witness for the first pair reported feasible. -/
def supportEnumeration (O : SupportOracle m n) (A B : Fin m → Fin n → ℚ) :
    Option (SupportWitness m n) :=
  (supportPairs m n).findSome? fun p => O A B p.1 p.2

/-- **First feasible pair.** Under the oracle laws, a returned witness is the oracle's answer for
some enumerated pair, and the support system of every earlier pair has no real solution. -/
theorem supportEnumeration_first_feasible {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {w : SupportWitness m n} (hw : supportEnumeration O A B = some w) :
    ∃ l₁ p l₂, supportPairs m n = l₁ ++ p :: l₂ ∧ O A B p.1 p.2 = some w ∧
      ∀ q ∈ l₁, ∀ x y u v, ¬ SupportSystem (realMatrix A) (realMatrix B) q.1 q.2 x y u v := by
  rw [supportEnumeration, List.findSome?_eq_some_iff] at hw
  obtain ⟨l₁, p, l₂, hsplit, hsome, hnone⟩ := hw
  exact ⟨l₁, p, l₂, hsplit, hsome,
    fun q hq x y u v => hO.infeasible q.1 q.2 (hnone q hq) x y u v⟩

/-- **Soundness.** Under the oracle laws, a returned witness has weights that form a Nash
equilibrium of the real game. -/
theorem supportEnumeration_sound {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {w : SupportWitness m n} (hw : supportEnumeration O A B = some w) :
    ∃ (σ : StdSimplex ℝ (Fin m)) (τ : StdSimplex ℝ (Fin n)),
      (⇑σ.weights = fun i => (w.x i : ℝ)) ∧ (⇑τ.weights = fun j => (w.y j : ℝ)) ∧
        IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  rw [supportEnumeration, List.findSome?_eq_some_iff] at hw
  obtain ⟨_, p, _, _, hsome, _⟩ := hw
  exact SupportSystem.exists_isBimatrixNash (hO.sound p.1 p.2 w hsome).ratCast

/-- **Completeness at the equilibrium supports.** Under the oracle laws, the supports of every
Nash equilibrium form an enumerated pair whose system the oracle reports feasible. -/
theorem isSome_of_isBimatrixNash {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) {σ : StdSimplex ℝ (Fin m)} {τ : StdSimplex ℝ (Fin n)}
    (h : IsBimatrixNash (realMatrix A) (realMatrix B) σ τ) :
    (σ.weights.support, τ.weights.support) ∈ supportPairs m n ∧
      (O A B σ.weights.support τ.weights.support).isSome := by
  constructor
  · rw [mem_supportPairs]
    exact ⟨σ.support_weights_nonempty, τ.support_weights_nonempty⟩
  · by_contra hc
    rw [Option.not_isSome_iff_eq_none] at hc
    obtain ⟨u, v, hsys⟩ := (isBimatrixNash_iff_exists_supportSystem _ _ σ τ).mp h
    exact hO.infeasible _ _ hc _ _ _ _ hsys

/-- Helper: `findSome?` succeeds when some element maps to `some`. -/
private theorem isSome_findSome_of_mem {α β : Type*} {l : List α} {f : α → Option β}
    {a : α} (hmem : a ∈ l) (hsome : (f a).isSome) : (l.findSome? f).isSome := by
  by_contra hc
  rw [Option.not_isSome_iff_eq_none, List.findSome?_eq_none_iff] at hc
  have hnone := hc a hmem
  rw [hnone] at hsome
  simp at hsome

/-- **Correctness.** Under the oracle laws, support enumeration returns a witness iff the real
game has a Nash equilibrium. -/
theorem isSome_supportEnumeration_iff {O : SupportOracle m n} {A B : Fin m → Fin n → ℚ}
    (hO : O.Lawful A B) :
    (supportEnumeration O A B).isSome ↔
      ∃ (σ : StdSimplex ℝ (Fin m)) (τ : StdSimplex ℝ (Fin n)),
        IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  constructor
  · intro h
    rw [Option.isSome_iff_exists] at h
    obtain ⟨w, hw⟩ := h
    obtain ⟨σ, τ, -, -, hNash⟩ := supportEnumeration_sound hO hw
    exact ⟨σ, τ, hNash⟩
  · rintro ⟨σ, τ, hNash⟩
    obtain ⟨hmem, hsome⟩ := isSome_of_isBimatrixNash hO hNash
    rw [supportEnumeration]
    exact isSome_findSome_of_mem hmem hsome

/-! ### Matching pennies -/

/-- Matching pennies: the row player wins `1` when the coins match and loses `1` otherwise. -/
def matchingPenniesA : Fin 2 → Fin 2 → ℚ := ![![1, -1], ![-1, 1]]

/-- The payoffs of the column player in matching pennies, `B = -A`. -/
def matchingPenniesB : Fin 2 → Fin 2 → ℚ := fun i j => -matchingPenniesA i j

/-- Fixture oracle for matching pennies: the uniform witness for the query `(univ, univ)` and
`none` for every other query. It is proved lawful at matching pennies. -/
def matchingPenniesOracle : SupportOracle 2 2 := fun _ _ I J =>
  if I = Finset.univ ∧ J = Finset.univ then some ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩
  else none

/-- Helper: every finset of `Fin 2` is `∅`, `{0}`, `{1}` or `univ`. -/
private theorem fin2_classify (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext a; fin_cases a <;> simp_all)))
  · exact Or.inr (Or.inl (by ext a; fin_cases a <;> simp_all))
  · exact Or.inr (Or.inr (Or.inl (by ext a; fin_cases a <;> simp_all)))
  · exact Or.inl (by ext a; fin_cases a <;> simp_all)

/-- Helper: every real solution of a matching-pennies support system has full supports. -/
private theorem matchingPennies_forces_univ {I : Finset (Fin 2)} {J : Finset (Fin 2)}
    {x y : Fin 2 → ℝ} {u v : ℝ}
    (h : SupportSystem (realMatrix matchingPenniesA) (realMatrix matchingPenniesB) I J x y
      u v) :
    I = Finset.univ ∧ J = Finset.univ := by
  obtain ⟨hx0, hx1, hxI, hy0, hy1, hyJ, hAu, hAle, hBv, hBle⟩ := h
  have hx01 : x 0 + x 1 = 1 := by
    have h' := hx1
    rw [Fin.sum_univ_two] at h'
    exact h'
  have hy01 : y 0 + y 1 = 1 := by
    have h' := hy1
    rw [Fin.sum_univ_two] at h'
    exact h'
  have hR0 : ∑ j, realMatrix matchingPenniesA 0 j * y j = y 0 - y 1 := by
    simp [realMatrix, matchingPenniesA, Fin.sum_univ_two]
    ring
  have hR1 : ∑ j, realMatrix matchingPenniesA 1 j * y j = y 1 - y 0 := by
    simp [realMatrix, matchingPenniesA, Fin.sum_univ_two]
    ring
  have hC0 : ∑ i, x i * realMatrix matchingPenniesB i 0 = x 1 - x 0 := by
    simp [realMatrix, matchingPenniesA, matchingPenniesB, Fin.sum_univ_two]
    ring
  have hC1 : ∑ i, x i * realMatrix matchingPenniesB i 1 = x 0 - x 1 := by
    simp [realMatrix, matchingPenniesA, matchingPenniesB, Fin.sum_univ_two]
    ring
  rcases fin2_classify I with rfl | rfl | rfl | rfl
  · have hx0' : ∀ i, x i = 0 := fun i => hxI i (Finset.notMem_empty i)
    have hsum : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => hx0' i
    rw [hsum] at hx1
    simp at hx1
  · have hx1z : x 1 = 0 := hxI 1 (by decide)
    have hx0o : x 0 = 1 := by linarith
    have hC0' : ∑ i, x i * realMatrix matchingPenniesB i 0 = -1 := by
      rw [hC0, hx1z, hx0o]
      norm_num
    have hC1' : ∑ i, x i * realMatrix matchingPenniesB i 1 = 1 := by
      rw [hC1, hx1z, hx0o]
      norm_num
    by_cases hJ0 : (0 : Fin 2) ∈ J <;> by_cases hJ1 : (1 : Fin 2) ∈ J
    · have h1 := hBv 0 hJ0
      have h2 := hBv 1 hJ1
      rw [hC0'] at h1
      rw [hC1'] at h2
      rw [← h1] at h2
      norm_num at h2
    · have h1 := hBv 0 hJ0
      rw [hC0'] at h1
      have h2 := hBle 1
      rw [hC1'] at h2
      rw [← h1] at h2
      norm_num at h2
    · have hy0z : y 0 = 0 := hyJ 0 hJ0
      have hy1o : y 1 = 1 := by linarith
      have h0 := hAu 0 (by decide)
      rw [hR0, hy0z, hy1o] at h0
      have h1 := hAle 1
      rw [hR1, hy0z, hy1o] at h1
      linarith
    · have hy0' : ∀ j, y j = 0 := Fin.forall_fin_two.mpr ⟨hyJ 0 hJ0, hyJ 1 hJ1⟩
      have hsum : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => hy0' j
      rw [hsum] at hy1
      simp at hy1
  · have hx0z : x 0 = 0 := hxI 0 (by decide)
    have hx1o : x 1 = 1 := by linarith
    have hC0' : ∑ i, x i * realMatrix matchingPenniesB i 0 = 1 := by
      rw [hC0, hx0z, hx1o]
      norm_num
    have hC1' : ∑ i, x i * realMatrix matchingPenniesB i 1 = -1 := by
      rw [hC1, hx0z, hx1o]
      norm_num
    by_cases hJ0 : (0 : Fin 2) ∈ J <;> by_cases hJ1 : (1 : Fin 2) ∈ J
    · have h1 := hBv 0 hJ0
      have h2 := hBv 1 hJ1
      rw [hC0'] at h1
      rw [hC1'] at h2
      rw [← h1] at h2
      norm_num at h2
    · have hy1z : y 1 = 0 := hyJ 1 hJ1
      have hy0o : y 0 = 1 := by linarith
      have h1 := hAu 1 (by decide)
      rw [hR1, hy1z, hy0o] at h1
      have h0 := hAle 0
      rw [hR0, hy1z, hy0o] at h0
      linarith
    · have h2 := hBv 1 hJ1
      rw [hC1'] at h2
      have h0 := hBle 0
      rw [hC0'] at h0
      rw [← h2] at h0
      norm_num at h0
    · have hy0' : ∀ j, y j = 0 := Fin.forall_fin_two.mpr ⟨hyJ 0 hJ0, hyJ 1 hJ1⟩
      have hsum : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => hy0' j
      rw [hsum] at hy1
      simp at hy1
  · rcases fin2_classify J with rfl | rfl | rfl | rfl
    · have hy0' : ∀ j, y j = 0 := fun j => hyJ j (Finset.notMem_empty j)
      have hsum : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => hy0' j
      rw [hsum] at hy1
      simp at hy1
    · have hy1z : y 1 = 0 := hyJ 1 (by decide)
      have hy0o : y 0 = 1 := by linarith
      have h0 := hAu 0 (Finset.mem_univ 0)
      have h1 := hAu 1 (Finset.mem_univ 1)
      rw [hR0, hy0o, hy1z] at h0
      rw [hR1, hy0o, hy1z] at h1
      linarith
    · have hy0z : y 0 = 0 := hyJ 0 (by decide)
      have hy1o : y 1 = 1 := by linarith
      have h0 := hAu 0 (Finset.mem_univ 0)
      have h1 := hAu 1 (Finset.mem_univ 1)
      rw [hR0, hy0z, hy1o] at h0
      rw [hR1, hy0z, hy1o] at h1
      linarith
    · exact ⟨rfl, rfl⟩

/-- The fixture oracle satisfies both laws on every query about matching pennies. -/
theorem matchingPenniesOracle_lawful :
    matchingPenniesOracle.Lawful matchingPenniesA matchingPenniesB := by
  constructor
  · intro I J w h
    by_cases hc : I = Finset.univ ∧ J = Finset.univ
    · obtain ⟨hI, hJ⟩ := hc
      subst hI
      subst hJ
      unfold matchingPenniesOracle at h
      have hcond : (Finset.univ : Finset (Fin 2)) = Finset.univ ∧
          (Finset.univ : Finset (Fin 2)) = Finset.univ := ⟨rfl, rfl⟩
      rw [ite_eq_left hcond] at h
      cases h
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    · simp only [matchingPenniesOracle] at h
      rw [ite_eq_right hc] at h
      simp at h
  · intro I J hnone x y u v hsys
    by_cases hc : I = Finset.univ ∧ J = Finset.univ
    · simp only [matchingPenniesOracle] at hnone
      rw [ite_eq_left hc] at hnone
      simp at hnone
    · exact absurd (matchingPennies_forces_univ hsys) hc

/-- Evaluated return of `matchingPenniesOracle` on matching pennies: `x = y = (1/2, 1/2)`
with levels `u = v = 0`. -/
theorem supportEnumeration_matchingPennies :
    supportEnumeration matchingPenniesOracle matchingPenniesA matchingPenniesB =
      some ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩ := by
  have hmem : (Finset.univ, Finset.univ) ∈ supportPairs 2 2 :=
    mem_supportPairs.mpr ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
  rw [supportEnumeration, List.findSome?_eq_some_iff]
  refine ⟨l₁, _, l₂, hsplit, ?_, ?_⟩
  · simp only [matchingPenniesOracle]
    have hcond : True ∧ True := ⟨trivial, trivial⟩
    rw [ite_eq_left hcond]
  · intro q hq
    have hne : q ≠ (Finset.univ, Finset.univ) := by
      rintro rfl
      have hn := nodup_supportPairs (m := 2) (n := 2)
      rw [hsplit, List.nodup_append] at hn
      obtain ⟨-, -, hdisj⟩ := hn
      exact hdisj _ hq _ (List.mem_cons.mpr (Or.inl rfl)) rfl
    have hcond : ¬ (q.1 = Finset.univ ∧ q.2 = Finset.univ) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h1 h2)
    simp only [matchingPenniesOracle]
    rw [ite_eq_right hcond]

end MathlibExt.GameTheory.SupportEnumeration
