/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.TreeMetric
public import MathlibExt.Combinatorics.SimpleGraph.SplitDecompositionCanonicalDecompResidueEqZeroOfTreeLike

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bandelt–Dress canonical split decomposition

`exists_unique_canonicalDecomp` gives the existence, cardinality bound and uniqueness up to
permutation of the canonical split decomposition of a finite pseudometric.

## References

* H.-J. Bandelt and A. W. M. Dress, *A canonical decomposition theory for metrics on a finite
  set*, Advances in Mathematics 92 (1992), 47–105.
* A. Dress, K. T. Huber and V. Moulton, *Metric spaces in pure and applied mathematics*,
  Documenta Mathematica, Extra Volume Quadratic Forms LSU (2001), 121–139, pp. 133–135.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted

variable {X : Type*}

private lemma metric_nonneg {d : X → X → ℝ} (hd : IsMetric d) (x y : X) : 0 ≤ d x y := by
  have h := hd.2.2 x y x
  rw [hd.1, hd.2.1 y x] at h
  linarith

private lemma splitMetric_symm [DecidableEq X] (A : Finset X) (x y : X) :
    splitMetric A x y = splitMetric A y x := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [splitMetric, hx, hy]

private lemma splitMetric_compl [Fintype X] [DecidableEq X] (A : Finset X) :
    splitMetric Aᶜ = splitMetric A := by
  funext x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [splitMetric, hx, hy]

private lemma metric_cut [DecidableEq X] (A : Finset X) {c : ℝ} (hc : 0 ≤ c) :
    IsMetric (fun x y => c * splitMetric A x y) := by
  refine ⟨fun x => by simp [splitMetric], fun x y => by dsimp; rw [splitMetric_symm A x y], ?_⟩
  intro x y z
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp [splitMetric, hx, hy, hz, hc]

/-- The lower bound on the isolation index, expressed by the two cross pairings. -/
private def GapBound (d : X → X → ℝ) (A : Finset X) (c : ℝ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∉ A, ∀ b' ∉ A,
    d a a' + d b b' + 2 * c ≤ max (d a b + d a' b') (d a b' + d a' b)

private lemma gapBound_compl [Fintype X] [DecidableEq X] {d : X → X → ℝ} (hd : IsMetric d)
    (A : Finset X) (c : ℝ) : GapBound d Aᶜ c ↔ GapBound d A c := by
  have swap (a a' b b' : X) :
      max (d b a + d b' a') (d b a' + d b' a) =
        max (d a b + d a' b') (d a b' + d a' b) := by
    rw [hd.2.1 b a, hd.2.1 b' a', hd.2.1 b a', hd.2.1 b' a, add_comm (d a' b)]
  constructor
  · intro h a ha a' ha' b hb b' hb'
    have hh := h b (by simpa) b' (by simpa) a (by simpa) a' (by simpa)
    rwa [add_comm (d b b'), swap] at hh
  · intro h b hb b' hb' a ha a' ha'
    have hh := h a (by simpa using ha) a' (by simpa using ha') b (by simpa using hb)
      b' (by simpa using hb')
    rwa [add_comm (d a a'), ← swap] at hh

/-- Extending a dominating assignment on four positions, each with a tight partner. One extra
point can be assigned the least value allowed by those four constraints and its diagonal. -/
private lemma extend_four [Finite X] {d : X → X → ℝ} (hd : IsMetric d)
    (p : Fin 4 → X) (g : Fin 4 → ℝ)
    (hg : ∀ i j, d (p i) (p j) ≤ g i + g j)
    (ht : ∀ i, ∃ j, d (p i) (p j) = g i + g j) (z : X) :
    ∃ f : X → ℝ, Dominates f d ∧ (∀ i, f (p i) = g i) ∧
      (f z = 0 ∨ ∃ i, d z (p i) = f z + f (p i)) := by
  classical
  let := Fintype.ofFinite X
  let v (x : X) (i : Option (Fin 4)) := i.elim 0 (fun j => d x (p j) - g j)
  let m (x : X) := Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ (v x)
  have hm (x : X) (i : Option (Fin 4)) : v x i ≤ m x := Finset.le_sup' _ (Finset.mem_univ i)
  have hm0 (x : X) : 0 ≤ m x := hm x none
  have hmp (i : Fin 4) : m (p i) = g i := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      cases j with
      | none =>
        have := hg i i
        rw [hd.1] at this
        change 0 ≤ g i
        linarith
      | some j => exact sub_le_iff_le_add.mpr (hg i j)
    · obtain ⟨j, hj⟩ := ht i
      have h := hm (p i) (some j)
      change d (p i) (p j) - g j ≤ _ at h
      linarith
  let M := ∑ q : X × X, d q.1 q.2
  have hM (x y : X) : d x y ≤ M :=
    Finset.single_le_sum (f := fun q : X × X => d q.1 q.2)
      (fun q _ => metric_nonneg hd q.1 q.2) (Finset.mem_univ (x, y))
  let f (x : X) := if x = z ∨ x ∈ Set.range p then m x else M
  have hf (i : Fin 4) : f (p i) = g i := by simp [f, hmp]
  have hfz : f z = m z := by simp [f]
  refine ⟨f, ?_, hf, ?_⟩
  · have fn (x : X) : 0 ≤ f x := by
      dsimp [f]
      split_ifs
      · exact hm0 x
      · exact (metric_nonneg hd x x).trans (hM x x)
    have fp (j : Fin 4) (x : X) : d x (p j) ≤ f x + f (p j) := by
      rw [hf]
      by_cases h : x = z ∨ x ∈ Set.range p
      · have hh := hm x (some j)
        change d x (p j) - g j ≤ _ at hh
        rw [show f x = m x by dsimp [f]; rw [ite_eq_left h]]
        exact sub_le_iff_le_add.mp hh
      · rw [show f x = M by dsimp [f]; rw [ite_eq_right h]]
        have hh := hf j ▸ fn (p j)
        linarith [hM x (p j)]
    intro x y
    by_cases hx : x = z ∨ x ∈ Set.range p
    · by_cases hy : y = z ∨ y ∈ Set.range p
      · rcases hx with hx | ⟨i, rfl⟩
        · subst x
          rcases hy with hy | ⟨j, rfl⟩
          · subst y
            rw [hd.1]; linarith [fn z]
          · exact fp j z
        · rw [hd.2.1, add_comm]; exact fp i y
      · rw [show f y = M by dsimp [f]; rw [ite_eq_right hy]]
        linarith [hM x y, fn x]
    · rw [show f x = M by dsimp [f]; rw [ite_eq_right hx]]
      linarith [hM x y, fn y]
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (v z)
      ⟨none, Finset.mem_univ _⟩
    have hmi : m z = v z i :=
      le_antisymm (Finset.sup'_le _ _ fun j hj => hi j hj) (hm z i)
    rw [hfz, hmi]
    cases i with
    | none => exact Or.inl rfl
    | some i =>
      right
      refine ⟨i, ?_⟩
      rw [hf]
      change d z (p i) = (d z (p i) - g i) + g i
      ring

/-- Prescribe the total assigned to one unmatched pair while making a maximal matching tight. -/
private lemma matching_witness [Finite X] {d : X → X → ℝ} (hd : IsMetric d)
    (a a' b b' z : X) (L : ℝ)
    (hL : d a a' ≤ L) (hU : L + d b b' ≤ d a b + d a' b')
    (hcross : d a b' + d a' b ≤ d a b + d a' b') :
    ∃ f : X → ℝ, Dominates f d ∧ f a + f a' = L ∧
      f a + f a' + (f b + f b') = d a b + d a' b' ∧
      (f z = 0 ∨ d z a = f z + f a ∨ d z a' = f z + f a' ∨
        d z b = f z + f b ∨ d z b' = f z + f b') := by
  let t := max 0 (max (L - d a' b') ((d a b' - d a' b' + L) / 2))
  have ht₀ : 0 ≤ t := le_max_left _ _
  have ht₁ : L - d a' b' ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht₂ : (d a b' - d a' b' + L) / 2 ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ht₃ : t ≤ L := by
    apply max_le (le_trans (metric_nonneg hd a a') hL)
    apply max_le
    · linarith [metric_nonneg hd a' b']
    · linarith [hd.2.2 a a' b']
  have ht₄ : t ≤ d a b := by
    apply max_le (metric_nonneg hd a b)
    apply max_le
    · linarith [metric_nonneg hd b b']
    · linarith [hd.2.2 a b b']
  have ht₅ : t ≤ (L + d a b - d a' b) / 2 := by
    rw [show t = max 0 (max (L - d a' b') ((d a b' - d a' b' + L) / 2)) from rfl]
    apply max_le
    · linarith [hd.2.2 a' a b, hd.2.1 a' a]
    apply max_le
    · linarith [hd.2.2 a' b' b, hd.2.1 b' b]
    · linarith
  let p : Fin 4 → X := ![a, a', b, b']
  let g : Fin 4 → ℝ := ![t, L - t, d a b - t, d a' b' - L + t]
  have upper (i j : Fin 4) (hij : i ≤ j) : d (p i) (p j) ≤ g i + g j := by
    fin_cases i <;> fin_cases j <;> try (exact ((by decide : ¬ _ ) hij).elim)
    · change d a a ≤ t + t
      rw [hd.1]
      linarith
    · change d a a' ≤ t + (L - t)
      linarith
    · change d a b ≤ t + (d a b - t)
      linarith
    · change d a b' ≤ t + (d a' b' - L + t)
      linarith
    · change d a' a' ≤ (L - t) + (L - t)
      rw [hd.1]
      linarith
    · change d a' b ≤ (L - t) + (d a b - t)
      linarith
    · change d a' b' ≤ (L - t) + (d a' b' - L + t)
      linarith
    · change d b b ≤ (d a b - t) + (d a b - t)
      rw [hd.1]
      linarith
    · change d b b' ≤ (d a b - t) + (d a' b' - L + t)
      linarith
    · change d b' b' ≤ (d a' b' - L + t) + (d a' b' - L + t)
      rw [hd.1]
      linarith
  have hg (i j : Fin 4) : d (p i) (p j) ≤ g i + g j := by
    rcases le_total i j with h | h
    · exact upper i j h
    · rw [hd.2.1, add_comm]
      exact upper j i h
  have ht : ∀ i, ∃ j, d (p i) (p j) = g i + g j := by
    intro i
    fin_cases i
    · exact ⟨2, by simp [p, g]⟩
    · exact ⟨3, by simp [p, g]⟩
    · exact ⟨0, by simp [p, g, hd.2.1 b a]⟩
    · exact ⟨1, by simp [p, g, hd.2.1 b' a']⟩
  obtain ⟨f, hf, hfg, hz⟩ := extend_four hd p g hg ht z
  have h₀ : f a = t := hfg 0
  have h₁ : f a' = L - t := hfg 1
  have h₂ : f b = d a b - t := hfg 2
  have h₃ : f b' = d a' b' - L + t := hfg 3
  refine ⟨f, hf, by linarith, by linarith, hz.imp_right ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

private lemma gapBound_slack {d : X → X → ℝ} {A : Finset X} {c : ℝ}
    (h : GapBound d A c) {f : X → ℝ} (hf : Dominates f d)
    {a a' b b' : X} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∉ A) (hb' : b' ∉ A) :
    d a a' + d b b' + 2 * c ≤ f a + f a' + (f b + f b') := by
  apply (h a ha a' ha' b hb b' hb').trans
  exact max_le (by linarith [hf a b, hf a' b']) (by linarith [hf a b', hf a' b])

/-- A split's dominating functions can be chosen constant on each side. -/
private def splitPotential [DecidableEq X] (A : Finset X) (c u : ℝ) (x : X) : ℝ :=
  if x ∈ A then u else c - u

private lemma splitPotential_dom [DecidableEq X] (A : Finset X) {c u : ℝ}
    (hu : 0 ≤ u) (huc : u ≤ c) :
    Dominates (splitPotential A c u) (fun x y => c * splitMetric A x y) := by
  intro x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [splitPotential, splitMetric, hx, hy] <;> linarith

private lemma exists_splitPotential_le [DecidableEq X] {A : Finset X}
    (hA : A.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    {f : X → ℝ} (hf : Dominates f (fun x y => c * splitMetric A x y)) :
    ∃ u, 0 ≤ u ∧ u ≤ c ∧ ∀ x, splitPotential A c u x ≤ f x := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image A f hA
  have hf₀ (x : X) : 0 ≤ f x := by
    have h := hf x x
    simp [splitMetric] at h
    linarith
  refine ⟨min c (f a), le_min hc (hf₀ a), min_le_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ A
  · simpa [splitPotential, hx] using (min_le_right c (f a)).trans (hmin x hx)
  · have h := hf a x
    simp [splitMetric, ha, hx] at h
    rw [splitPotential, ite_eq_right hx]
    rcases le_total c (f a) with hh | hh
    · simpa [min_eq_left hh] using hf₀ x
    · rw [min_eq_right hh]
      linarith

private lemma extract_cut [Fintype X] [DecidableEq X] {d : X → X → ℝ} (hd : IsMetric d)
    {A : Finset X} (hA : A.Nonempty) (hB : Aᶜ.Nonempty) {c : ℝ} (hc : 0 ≤ c) (h : GapBound d A c) :
    IsMetric (fun x y => d x y - c * splitMetric A x y) ∧
    IsCoherentPair (fun x y => c * splitMetric A x y)
      (fun x y => d x y - c * splitMetric A x y) := by
  constructor
  · refine ⟨fun x => by simp [hd.1, splitMetric],
      fun x y => by dsimp; rw [hd.2.1 x y, splitMetric_symm A x y], ?_⟩
    intro x y z
    have ht := hd.2.2 x y z
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
      simp [splitMetric, hx, hy, hz] <;> try linarith
    · have hh := h x hx z hz y hy y hy
      rw [max_eq_left (by linarith), hd.1 y, hd.2.1 z y] at hh
      linarith
    · have hh := h y hy y hy x hx z hz
      rw [max_eq_left (by linarith), hd.1 y, hd.2.1 y x] at hh
      linarith
  · intro f hf
    have hdom : Dominates f d := by
      intro x y
      have hh := hf x y
      dsimp at hh
      linarith
    let slack (p : X × X) := f p.1 + f p.2 - d p.1 p.2
    obtain ⟨⟨a, a'⟩, haa', hminA⟩ := Finset.exists_min_image (A ×ˢ A) slack (hA.product hA)
    obtain ⟨⟨b, b'⟩, hbb', hminB⟩ :=
      Finset.exists_min_image (Aᶜ ×ˢ Aᶜ) slack (hB.product hB)
    obtain ⟨ha, ha'⟩ := Finset.mem_product.mp haa'
    obtain ⟨hb, hb'⟩ := Finset.mem_product.mp hbb'
    have hsum := gapBound_slack h hdom ha ha' (Finset.mem_compl.mp hb) (Finset.mem_compl.mp hb')
    let u := min c (slack (a, a') / 2)
    have hu : 0 ≤ u := le_min hc (by dsimp [slack]; linarith [hdom a a'])
    have huc : u ≤ c := min_le_left _ _
    have hA' (x y : X) (hx : x ∈ A) (hy : y ∈ A) : 2 * u ≤ slack (x, y) := by
      have h₀ := min_le_right c (slack (a, a') / 2)
      linarith [hminA (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)]
    have hB' (x y : X) (hx : x ∉ A) (hy : y ∉ A) : 2 * (c - u) ≤ slack (x, y) := by
      have h₀ := hminB (x, y)
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hx, Finset.mem_compl.mpr hy⟩)
      dsimp [u]
      rcases le_total c (slack (a, a') / 2) with hh | hh
      · rw [min_eq_left hh]
        dsimp [slack]
        linarith [hdom x y]
      · rw [min_eq_right hh]
        dsimp [slack] at *
        linarith
    refine ⟨splitPotential A c u, fun x => f x - splitPotential A c u x, fun x => by ring,
      splitPotential_dom A hu huc, ?_⟩
    intro x y
    have hh := hdom x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [splitMetric, splitPotential, hx, hy]
    · have h₀ := hA' x y hx hy
      dsimp [slack] at h₀
      linarith
    · linarith
    · linarith
    · have h₀ := hB' x y hx hy
      dsimp [slack] at h₀
      linarith

private lemma gapBound_of_coherentCut [Finite X] [DecidableEq X] {d r : X → X → ℝ} (hd : IsMetric d)
    {A : Finset X} {c : ℝ} (hc : 0 < c)
    (hadd : ∀ x y, d x y = c * splitMetric A x y + r x y)
    (hcoh : IsCoherentPair (fun x y => c * splitMetric A x y) r) :
    GapBound d A c := by
  intro a ha a' ha' b hb b' hb'
  have lower {f : X → ℝ} (hf : Dominates f d) :
      d a a' + d b b' + 2 * c ≤ f a + f a' + (f b + f b') := by
    obtain ⟨g, h, hfg, hg, hh⟩ := hcoh f (fun x y => by simpa only [hadd] using hf x y)
    have h₁ := hg a b
    have h₂ := hg a' b'
    simp [splitMetric, ha, ha', hb, hb'] at h₁ h₂
    have h₃ := hadd a a'
    have h₄ := hadd b b'
    simp [splitMetric, ha, ha', hb, hb'] at h₃ h₄
    rw [hfg a, hfg a', hfg b, hfg b']
    linarith [hh a a', hh b b']
  have hw : d a a' + d b b' ≤ max (d a b + d a' b') (d a b' + d a' b) := by
    by_contra! hn
    obtain ⟨f, hf, _, ht, _⟩ := matching_witness hd a b a' b' a (d a b) le_rfl
      ((le_max_left _ _).trans hn.le)
      (by rw [hd.2.1 b a']; exact (le_max_right _ _).trans hn.le)
    linarith [lower hf]
  rcases le_total (d a b' + d a' b) (d a b + d a' b') with h | h
  · rw [max_eq_left h] at hw ⊢
    obtain ⟨f, hf, _, ht, _⟩ := matching_witness hd a a' b b' a (d a a') le_rfl hw h
    exact (lower hf).trans_eq ht
  · rw [max_eq_right h] at hw ⊢
    obtain ⟨f, hf, _, ht, _⟩ := matching_witness hd a a' b' b a (d a a') le_rfl
      (by rwa [hd.2.1 b' b]) h
    rw [add_comm (f b') (f b)] at ht
    exact (lower hf).trans_eq ht

private lemma cross_witness [Finite X] {d : X → X → ℝ} (hd : IsMetric d)
    (a a' b b' z : X) (L : ℝ) (hL : d a a' ≤ L)
    (hU : L + d b b' ≤ max (d a b + d a' b') (d a b' + d a' b)) :
    ∃ f : X → ℝ, Dominates f d ∧ f a + f a' = L ∧
      f a + f a' + (f b + f b') = max (d a b + d a' b') (d a b' + d a' b) ∧
      (f z = 0 ∨ d z a = f z + f a ∨ d z a' = f z + f a' ∨
        d z b = f z + f b ∨ d z b' = f z + f b') := by
  rcases le_total (d a b' + d a' b) (d a b + d a' b') with h | h
  · rw [max_eq_left h] at hU ⊢
    exact matching_witness hd a a' b b' z L hL hU h
  · rw [max_eq_right h] at hU ⊢
    obtain ⟨f, hf, ha, hb, hz⟩ := matching_witness hd a a' b' b z L hL
      (by rwa [hd.2.1 b' b]) h
    rw [add_comm (f b') (f b)] at hb
    exact ⟨f, hf, ha, hb, by tauto⟩

/-- Two distinct splits agreeing on a quartet consume disjoint parts of its gap. -/
private lemma shared_quartet [Finite X] {d : X → X → ℝ}
    (hd : IsMetric d) {A B : Finset X} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hA : GapBound d A s) (hB : GapBound d B t) (hne : A ≠ B)
    {a a' b b' : X} (ha : a ∈ A ∧ a ∈ B) (ha' : a' ∈ A ∧ a' ∈ B)
    (hb : b ∉ A ∧ b ∉ B) (hb' : b' ∉ A ∧ b' ∉ B) :
    d a a' + d b b' + 2 * (s + t) ≤ max (d a b + d a' b') (d a b' + d a' b) := by
  by_contra! hn
  obtain ⟨z, hz⟩ : ∃ z, ¬(z ∈ A ↔ z ∈ B) := by
    by_contra! h
    exact hne (Finset.ext h)
  let M := max (d a b + d a' b') (d a b' + d a' b)
  have hAs := hA a ha.1 a' ha'.1 b hb.1 b' hb'.1
  have hBt := hB a ha.2 a' ha'.2 b hb.2 b' hb'.2
  change d a a' + d b b' + 2 * s ≤ M at hAs
  change d a a' + d b b' + 2 * t ≤ M at hBt
  change M < d a a' + d b b' + 2 * (s + t) at hn
  by_cases hzA : z ∈ A
  · have hzB : z ∉ B := by tauto
    let L := (M + d a a' - d b b' + 2 * (t - s)) / 2
    obtain ⟨f, hf, hfa, htot, htz⟩ := cross_witness hd a a' b b' z L
      (by dsimp [L]; linarith) (by change L + d b b' ≤ M; dsimp [L]; linarith)
    change f a + f a' + (f b + f b') = M at htot
    dsimp [L] at hfa
    rcases htz with hz₀ | hz₁ | hz₂ | hz₃ | hz₄
    · linarith [gapBound_slack hA hf hzA hzA hb.1 hb'.1, hd.1 z]
    · linarith [gapBound_slack hA hf hzA ha.1 hb.1 hb'.1]
    · linarith [gapBound_slack hA hf hzA ha'.1 hb.1 hb'.1]
    · linarith [gapBound_slack hB hf ha.2 ha'.2 hzB hb.2]
    · linarith [gapBound_slack hB hf ha.2 ha'.2 hzB hb'.2]
  · have hzB : z ∈ B := by tauto
    let L := (M + d a a' - d b b' + 2 * (s - t)) / 2
    obtain ⟨g, hg, hga, hgtot, hgz⟩ := cross_witness hd a a' b b' z L
      (by dsimp [L]; linarith) (by change L + d b b' ≤ M; dsimp [L]; linarith)
    change g a + g a' + (g b + g b') = M at hgtot
    dsimp [L] at hga
    rcases hgz with hz₀ | hz₁ | hz₂ | hz₃ | hz₄
    · linarith [gapBound_slack hB hg hzB hzB hb.2 hb'.2, hd.1 z]
    · linarith [gapBound_slack hB hg hzB ha.2 hb.2 hb'.2]
    · linarith [gapBound_slack hB hg hzB ha'.2 hb.2 hb'.2]
    · linarith [gapBound_slack hA hg ha.1 ha'.1 hzA hb.1]
    · linarith [gapBound_slack hA hg ha.1 ha'.1 hzA hb'.1]

private lemma gapBound_remove [Fintype X] [DecidableEq X] {d : X → X → ℝ}
    (hd : IsMetric d) {A B : Finset X} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hA : GapBound d A s) (hB : GapBound d B t) (hne : A ≠ B) (hne' : A ≠ Bᶜ) :
    GapBound (fun x y => d x y - t * splitMetric B x y) A s := by
  intro a ha a' ha' b hb b' hb'
  have hpat :
      (a ∈ B ∧ a' ∈ B ∧ b ∉ B ∧ b' ∉ B) ∨ (a ∉ B ∧ a' ∉ B ∧ b ∈ B ∧ b' ∈ B) ∨
      (splitMetric B a b + splitMetric B a' b' ≤ splitMetric B a a' + splitMetric B b b' ∧
        splitMetric B a b' + splitMetric B a' b ≤ splitMetric B a a' + splitMetric B b b') := by
    by_cases h₁ : a ∈ B <;> by_cases h₂ : a' ∈ B <;> by_cases h₃ : b ∈ B <;>
      by_cases h₄ : b' ∈ B <;> norm_num [splitMetric, h₁, h₂, h₃, h₄]
  rcases hpat with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂⟩
  · have h := shared_quartet hd hs ht hA hB hne ⟨ha, h₁⟩ ⟨ha', h₂⟩ ⟨hb, h₃⟩ ⟨hb', h₄⟩
    dsimp
    simp only [splitMetric, h₁, h₂, h₃, h₄, not_true_eq_false, not_false_eq_true, and_self,
      and_true, and_false, or_self, or_false, ite_true, ite_false, mul_one, mul_zero,
      sub_zero]
    apply le_max_iff.mpr
    rcases le_max_iff.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have h := shared_quartet hd hs ht hA ((gapBound_compl hd B t).mpr hB) hne'
      ⟨ha, Finset.mem_compl.mpr h₁⟩ ⟨ha', Finset.mem_compl.mpr h₂⟩
      ⟨hb, by simpa using h₃⟩ ⟨hb', by simpa using h₄⟩
    dsimp
    simp only [splitMetric, h₁, h₂, h₃, h₄, not_true_eq_false, not_false_eq_true, and_self,
      and_true, and_false, or_self, false_or, ite_true, ite_false, mul_one, mul_zero,
      sub_zero]
    apply le_max_iff.mpr
    rcases le_max_iff.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have H₁ := mul_le_mul_of_nonneg_left h₁ ht.le
    have H₂ := mul_le_mul_of_nonneg_left h₂ ht.le
    simp only [mul_add] at H₁ H₂
    apply le_max_iff.mpr
    rcases le_max_iff.mp (hA a ha a' ha' b hb b' hb') with h | h
    · exact Or.inl (by dsimp; linarith)
    · exact Or.inr (by dsimp; linarith)

private lemma gapBound_add_self [DecidableEq X] (d : X → X → ℝ) (A : Finset X) (c t : ℝ) :
    GapBound (fun x y => c * splitMetric A x y + d x y) A (t + c) ↔ GapBound d A t := by
  have quartet (a a' b b' : X) (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∉ A) (hb' : b' ∉ A) :
      (c * splitMetric A a a' + d a a') + (c * splitMetric A b b' + d b b') + 2 * (t + c) ≤
        max ((c * splitMetric A a b + d a b) + (c * splitMetric A a' b' + d a' b'))
          ((c * splitMetric A a b' + d a b') + (c * splitMetric A a' b + d a' b)) ↔
        d a a' + d b b' + 2 * t ≤ max (d a b + d a' b') (d a b' + d a' b) := by
    simp only [splitMetric, ha, ha', hb, hb', not_true_eq_false, not_false_eq_true,
      and_self, and_true, and_false, or_self, or_false, ite_true, ite_false,
      mul_zero, mul_one, zero_add, le_max_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ⟨fun h a ha a' ha' b hb b' hb' => (quartet a a' b b' ha ha' hb hb').mp
      (h a ha a' ha' b hb b' hb'),
    fun h a ha a' ha' b hb b' hb' => (quartet a a' b b' ha ha' hb hb').mpr
      (h a ha a' ha' b hb b' hb')⟩

private lemma normalize_split [Fintype X] [DecidableEq X] (z : X) {s : X → X → ℝ}
    (hs : IsSplitMetric s) :
    ∃ A : Finset X, ∃ c : ℝ, A.Nonempty ∧ z ∉ A ∧ 0 < c ∧
      s = fun x y => c * splitMetric A x y := by
  obtain ⟨A, c, ha, hn, hc, he⟩ := hs
  by_cases hz : z ∈ A
  · have hb : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      simpa using hn
    exact ⟨Aᶜ, c, hb, by simpa using hz, hc, by rw [splitMetric_compl]; exact funext₂ he⟩
  · exact ⟨A, c, ha, hz, hc, funext₂ he⟩

private lemma isSplitMetric_of_cut [Fintype X] [DecidableEq X] {z : X} {A : Finset X}
    (ha : A.Nonempty) (hz : z ∉ A) {c : ℝ} (hc : 0 < c) :
    IsSplitMetric (fun x y => c * splitMetric A x y) :=
  ⟨A, c, ha, fun h => hz (h ▸ Finset.mem_univ _), hc, fun _ _ => rfl⟩

private lemma cohere_assoc {s t r : X → X → ℝ}
    (hs : IsCoherentPair s (fun x y => t x y + r x y)) (ht : IsCoherentPair t r) :
    IsCoherentPair t (fun x y => s x y + r x y) := by
  intro f hf
  obtain ⟨g, h, hfg, hg, hh⟩ := hs f (fun x y => by
    have h := hf x y
    dsimp at h ⊢
    linarith)
  obtain ⟨u, v, hhu, hu, hv⟩ := ht h hh
  exact ⟨u, fun x => g x + v x, fun x => by rw [hfg x, hhu x]; ring, hu,
    fun x y => by dsimp; linarith [hg x y, hv x y]⟩

private lemma metric_add {s r : X → X → ℝ} (hs : IsMetric s) (hr : IsMetric r) :
    IsMetric (fun x y => s x y + r x y) :=
  ⟨fun x => by simp [hs.1, hr.1], fun x y => by dsimp; rw [hs.2.1 x y, hr.2.1 x y],
    fun x y z => by dsimp; linarith [hs.2.2 x y z, hr.2.2 x y z]⟩

private lemma gapBound_mono {d : X → X → ℝ} {A : Finset X} {a b : ℝ}
    (h : GapBound d A b) (hab : a ≤ b) : GapBound d A a := by
  intro x hx y hy z hz t ht
  linarith [h x hx y hy z hz t ht]

section Families

variable {ι : Type*}

private def sumWith (I : Finset ι) (ds : ι → X → X → ℝ) (r : X → X → ℝ) (x y : X) : ℝ :=
  (∑ i ∈ I, ds i x y) + r x y

private def CoherentOn (I : Finset ι) (ds : ι → X → X → ℝ) (r : X → X → ℝ) : Prop :=
  ∀ f, Dominates f (sumWith I ds r) →
    ∃ (fs : ι → X → ℝ) (f₀ : X → ℝ), (∀ x, f x = (∑ i ∈ I, fs i x) + f₀ x) ∧
      (∀ i ∈ I, Dominates (fs i) (ds i)) ∧ Dominates f₀ r

private lemma sumWith_insert [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I)
    (ds : ι → X → X → ℝ) (r : X → X → ℝ) (x y : X) :
    sumWith (insert i I) ds r x y = ds i x y + sumWith I ds r x y := by
  rw [sumWith, Finset.sum_insert hi, sumWith, add_assoc]

private lemma metric_sumWith (I : Finset ι) {ds : ι → X → X → ℝ} {r : X → X → ℝ}
    (hds : ∀ i ∈ I, IsMetric (ds i)) (hr : IsMetric r) : IsMetric (sumWith I ds r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [sumWith, hr.1, add_zero]
    exact Finset.sum_eq_zero fun i hi => (hds i hi).1 x
  · intro x y
    simp only [sumWith, hr.2.1 x y]
    exact congrArg (· + r y x) (Finset.sum_congr rfl fun i hi => (hds i hi).2.1 x y)
  · intro x y z
    have hh := Finset.sum_le_sum (fun i hi => (hds i hi).2.2 x y z)
    rw [Finset.sum_add_distrib] at hh
    dsimp [sumWith]
    linarith [hr.2.2 x y z]

private lemma dominates_sumWith {I : Finset ι} {ds : ι → X → X → ℝ} {r : X → X → ℝ}
    {fs : ι → X → ℝ} {f₀ : X → ℝ} (hfs : ∀ i ∈ I, Dominates (fs i) (ds i))
    (h₀ : Dominates f₀ r) : Dominates (fun x => (∑ i ∈ I, fs i x) + f₀ x) (sumWith I ds r) := by
  intro x y
  have h := Finset.sum_le_sum (fun i hi => hfs i hi x y)
  rw [Finset.sum_add_distrib] at h
  dsimp [sumWith]
  linarith [h₀ x y]

private lemma coherentOn_congr {I : Finset ι} {ds ts : ι → X → X → ℝ} {r : X → X → ℝ}
    (h : ∀ i ∈ I, ds i = ts i) (hc : CoherentOn I ds r) : CoherentOn I ts r := by
  intro f hf
  have he (x y : X) : sumWith I ds r x y = sumWith I ts r x y := by
    unfold sumWith
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
  obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := hc f (fun x y => by rw [he]; exact hf x y)
  exact ⟨fs, f₀, hsum, fun i hi => h i hi ▸ hfs i hi, h₀⟩

private lemma coherent_group [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I)
    {ds : ι → X → X → ℝ} {r : X → X → ℝ} (h : CoherentOn (insert i I) ds r) :
    IsCoherentPair (ds i) (sumWith I ds r) := by
  intro f hf
  obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := h f (fun x y => by
    rw [sumWith_insert hi]; exact hf x y)
  refine ⟨fs i, fun x => (∑ j ∈ I, fs j x) + f₀ x, ?_, hfs i (Finset.mem_insert_self _ _),
    dominates_sumWith (fun j hj => hfs j (Finset.mem_insert_of_mem hj)) h₀⟩
  intro x
  rw [hsum x, Finset.sum_insert hi, add_assoc]

private lemma coherent_insert [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I)
    {ds : ι → X → X → ℝ} {r : X → X → ℝ}
    (hs : IsCoherentPair (ds i) (sumWith I ds r)) (hI : CoherentOn I ds r) :
    CoherentOn (insert i I) ds r := by
  intro f hf
  obtain ⟨g, h, hfg, hg, hh⟩ := hs f (fun x y => by
    have hxy := hf x y
    rwa [sumWith_insert hi] at hxy)
  obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := hI h hh
  refine ⟨Function.update fs i g, f₀, ?_, ?_, h₀⟩
  · intro x
    rw [Finset.sum_insert hi, Function.update_self, hfg x, hsum x, ← add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using hg
    · rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      exact hfs j hj

/-- Deleting a split from a coherent family preserves coherence. At the two extreme placements
of the constant-on-sides potential, the remaining potentials lie on opposite sides of the
desired assignment. Their convex combination realizes that assignment. -/
private lemma coherent_delete_cut [DecidableEq ι] [DecidableEq X]
    {I : Finset ι} {i : ι} (hi : i ∉ I) {ds : ι → X → X → ℝ} {r : X → X → ℝ}
    {A : Finset X} (hA : A.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (hcut : ds i = fun x y => c * splitMetric A x y) (h : CoherentOn (insert i I) ds r) :
    CoherentOn I ds r := by
  intro f hf
  have shift (u : ℝ) (hu : 0 ≤ u) (huc : u ≤ c) :
      ∃ (v : ℝ) (fs : ι → X → ℝ) (f₀ : X → ℝ), 0 ≤ v ∧ v ≤ c ∧
        (∀ x, f x + splitPotential A c u x - splitPotential A c v x =
          (∑ j ∈ I, fs j x) + f₀ x) ∧
        (∀ j ∈ I, Dominates (fs j) (ds j)) ∧ Dominates f₀ r := by
    let g (x : X) := f x + splitPotential A c u x
    have hg : Dominates g (sumWith (insert i I) ds r) := by
      intro x y
      rw [sumWith_insert hi, hcut]
      dsimp [g]
      linarith [hf x y, splitPotential_dom A hu huc x y]
    obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := h g hg
    have hfi := hfs i (Finset.mem_insert_self i I)
    rw [hcut] at hfi
    obtain ⟨v, hv, hvc, hle⟩ := exists_splitPotential_le hA hc hfi
    refine ⟨v, fs, fun x => f₀ x + (fs i x - splitPotential A c v x), hv, hvc,
      ?_, fun j hj => hfs j (Finset.mem_insert_of_mem hj), ?_⟩
    · intro x
      have hh := hsum x
      rw [Finset.sum_insert hi] at hh
      dsimp [g] at hh
      linarith
    · intro x y
      dsimp
      linarith [h₀ x y, hle x, hle y]
  obtain ⟨v, fs, f₀, hv, _, hsum, hfs, h₀⟩ := shift 0 le_rfl hc
  obtain ⟨w, gs, g₀, _, hwc, hsum', hgs, h₀'⟩ := shift c hc le_rfl
  by_cases hv₀ : v = 0
  · exact ⟨fs, f₀, fun x => by simpa only [hv₀, add_sub_cancel_right] using hsum x, hfs, h₀⟩
  let t := (c - w) / (v + (c - w))
  have hpos : 0 < v + (c - w) := by
    have := lt_of_le_of_ne hv (Ne.symm hv₀)
    linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hwc) hpos.le
  have ht' : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have he : t * v = (1 - t) * (c - w) := by
    have hmul : t * (v + (c - w)) = c - w := (div_mul_cancel₀ _ hpos.ne')
    linarith only [hmul]
  refine ⟨fun j x => t * fs j x + (1 - t) * gs j x,
    fun x => t * f₀ x + (1 - t) * g₀ x, ?_, ?_, ?_⟩
  · intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₁ := congrArg (t * ·) (hsum x)
    have h₂ := congrArg ((1 - t) * ·) (hsum' x)
    by_cases hx : x ∈ A <;>
      simp only [splitPotential, hx, ite_true, ite_false] at h₁ h₂ <;>
      linarith only [h₁, h₂, he]
  · intro j hj x y
    dsimp
    linarith only [mul_le_mul_of_nonneg_left (hfs j hj x y) ht,
      mul_le_mul_of_nonneg_left (hgs j hj x y) (sub_nonneg.mpr ht')]
  · intro x y
    dsimp
    linarith only [mul_le_mul_of_nonneg_left (h₀ x y) ht,
      mul_le_mul_of_nonneg_left (h₀' x y) (sub_nonneg.mpr ht')]

end Families

section WeightedCuts

variable [Fintype X] [DecidableEq X]
variable {ι : Type*} [DecidableEq ι]

private def weightedCut (A : ι → Finset X) (w : ι → ℝ) (i : ι) (x y : X) : ℝ :=
  w i * splitMetric (A i) x y

private structure DecompOn (z : X) (d : X → X → ℝ) (I : Finset ι)
    (A : ι → Finset X) (w : ι → ℝ) (r : X → X → ℝ) : Prop where
  valid : ∀ i ∈ I, (A i).Nonempty ∧ z ∉ A i ∧ 0 < w i
  distinct : Set.InjOn A ↑I
  metric : IsMetric r
  prime : IsSplitPrime r
  eq_sum : d = sumWith I (weightedCut A w) r
  coherent : CoherentOn I (weightedCut A w) r

omit [Fintype X] in
private lemma extract_at_root [Finite X] {z : X} {A : Finset X} {d : X → X → ℝ} (hd : IsMetric d)
    (ha : A.Nonempty) (hz : z ∉ A) {c : ℝ} (hc : 0 < c) (hg : GapBound d A c) :
    IsMetric (fun x y => d x y - c * splitMetric A x y) ∧
    IsCoherentPair (fun x y => c * splitMetric A x y)
      (fun x y => d x y - c * splitMetric A x y) := by
  let := Fintype.ofFinite X
  exact extract_cut hd ha ⟨z, Finset.mem_compl.mpr hz⟩ hc.le hg

private lemma gap_of_not_prime (z : X) {d : X → X → ℝ} (hd : IsMetric d)
    (h : ¬IsSplitPrime d) :
    ∃ A : Finset X, ∃ c : ℝ, A.Nonempty ∧ z ∉ A ∧ 0 < c ∧ GapBound d A c := by
  unfold IsSplitPrime at h
  push Not at h
  obtain ⟨s, r, hs, _, hcoh, hsum⟩ := h
  obtain ⟨A, c, ha, hz, hc, rfl⟩ := normalize_split z hs
  exact ⟨A, c, ha, hz, hc, gapBound_of_coherentCut hd hc hsum hcoh⟩

private lemma no_gap_of_prime {z : X} {A : Finset X} {d : X → X → ℝ}
    (hd : IsMetric d) (hp : IsSplitPrime d) (ha : A.Nonempty) (hz : z ∉ A)
    {c : ℝ} (hc : 0 < c) (hg : GapBound d A c) : False := by
  obtain ⟨hr, hh⟩ := extract_at_root hd ha hz hc hg
  exact hp ⟨_, _, isSplitMetric_of_cut ha hz hc, hr, hh, fun x y => by ring⟩

omit [Fintype X] [DecidableEq X] in
private lemma gapBound_of_residue [Finite X] {d r : X → X → ℝ} (hd : IsMetric d) (hr : IsMetric r)
    {s : X → X → ℝ} (hadd : d = fun x y => s x y + r x y) (hcoh : IsCoherentPair s r)
    {z : X} {A : Finset X} (ha : A.Nonempty) (hz : z ∉ A)
    {c : ℝ} (hc : 0 < c) (hg : GapBound r A c) : GapBound d A c := by
  classical
  let t (x y : X) := c * splitMetric A x y
  let u (x y : X) := r x y - t x y
  have he : r = fun x y => t x y + u x y := funext₂ fun x y => by dsimp [u]; ring
  have htu : IsCoherentPair t u := (extract_at_root hr ha hz hc hg).2
  have hs : IsCoherentPair s (fun x y => t x y + u x y) := by rwa [← he]
  apply gapBound_of_coherentCut hd hc (r := fun x y => s x y + u x y)
  · intro x y
    rw [hadd, he]; dsimp [t, u]; ring
  · exact cohere_assoc hs htu

omit [DecidableEq ι] in
private lemma GapBound.decomp_iff {z : X} {d r : X → X → ℝ} {I : Finset ι}
    {A : ι → Finset X} {w : ι → ℝ} (hd : IsMetric d) (h : DecompOn z d I A w r)
    {B : Finset X} (hb : B.Nonempty) (hz : z ∉ B) {c : ℝ} (hc : 0 < c) :
    GapBound d B c ↔ ∃ i ∈ I, A i = B ∧ c ≤ w i := by
  classical
  induction I using Finset.induction_on generalizing d B c with
  | empty =>
    have he : d = r := h.eq_sum.trans (funext₂ fun x y => by simp [sumWith])
    subst d
    simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
    exact no_gap_of_prime hd h.prime hb hz hc
  | @insert i I hi ih =>
    let D := sumWith I (weightedCut A w) r
    have he : d = fun x y => weightedCut A w i x y + D x y :=
      h.eq_sum.trans (funext₂ (sumWith_insert hi _ _))
    obtain ⟨ha, hzi, hwi⟩ := h.valid i (Finset.mem_insert_self _ _)
    have valid j (hj : j ∈ I) := h.valid j (Finset.mem_insert_of_mem hj)
    have hD : IsMetric D := metric_sumWith I (fun j hj => metric_cut _ (valid j hj).2.2.le)
      h.metric
    have hcoh := coherent_group hi h.coherent
    have htail : DecompOn z D I A w r :=
      ⟨valid, fun j hj k hk hjk =>
        h.distinct (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk,
        h.metric, h.prime, rfl, coherent_delete_cut hi ha hwi.le rfl h.coherent⟩
    have hhead : GapBound d (A i) (w i) :=
      gapBound_of_coherentCut hd hwi (fun x y => congrFun (congrFun he x) y) hcoh
    constructor
    · intro hg
      by_cases hB : A i = B
      · refine ⟨i, Finset.mem_insert_self _ _, hB, ?_⟩
        by_contra! hn
        rw [← hB, he] at hg
        have hg' : GapBound D (A i) (c - w i) :=
          (gapBound_add_self D (A i) (w i) (c - w i)).mp (by
            rwa [sub_add_cancel])
        obtain ⟨j, hj, hji, _⟩ :=
          (ih hD htail ha hzi (sub_pos.mpr hn)).mp hg'
        exact hi (h.distinct (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) hji ▸ hj)
      · have hg' := gapBound_remove hd hc hwi hg hhead (Ne.symm hB)
          (fun heq => hz (heq ▸ Finset.mem_compl.mpr hzi))
        have hsub : (fun x y => d x y - w i * splitMetric (A i) x y) = D := by
          rw [he]
          funext x y
          dsimp [weightedCut]
          ring
        rw [hsub] at hg'
        obtain ⟨j, hj, hjB, hjc⟩ := (ih hD htail hb hz hc).mp hg'
        exact ⟨j, Finset.mem_insert_of_mem hj, hjB, hjc⟩
    · rintro ⟨j, hj, hjB, hjc⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hjB ▸ gapBound_mono hhead hjc
      · exact gapBound_of_residue hd hD he hcoh hb hz hc ((ih hD htail hb hz hc).mpr
          ⟨j, hj, hjB, hjc⟩)

omit [Fintype X] [DecidableEq X] in
private lemma exists_max_gap [Finite X] {z : X} {A : Finset X} {d : X → X → ℝ}
    (ha : A.Nonempty) (hz : z ∉ A) {c : ℝ} (h : GapBound d A c) :
    ∃ t, c ≤ t ∧ GapBound d A t ∧ ∀ u, GapBound d A u → u ≤ t := by
  classical
  let := Fintype.ofFinite X
  let S := (A ×ˢ A) ×ˢ (Aᶜ ×ˢ Aᶜ)
  let value (q : (X × X) × (X × X)) :=
    (max (d q.1.1 q.2.1 + d q.1.2 q.2.2) (d q.1.1 q.2.2 + d q.1.2 q.2.1) -
      d q.1.1 q.1.2 - d q.2.1 q.2.2) / 2
  have hb : Aᶜ.Nonempty := ⟨z, Finset.mem_compl.mpr hz⟩
  obtain ⟨⟨⟨a, a'⟩, ⟨b, b'⟩⟩, hq, hmin⟩ := Finset.exists_min_image S value
    ((ha.product ha).product (hb.product hb))
  have iff_gap (u : ℝ) : GapBound d A u ↔ ∀ q ∈ S, u ≤ value q := by
    constructor
    · intro hh q hq
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ := q
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
      obtain ⟨ha, ha'⟩ := Finset.mem_product.mp h₁
      obtain ⟨hb, hb'⟩ := Finset.mem_product.mp h₂
      dsimp [value]
      linarith [hh a ha a' ha' b (Finset.mem_compl.mp hb) b' (Finset.mem_compl.mp hb')]
    · intro hh a ha a' ha' b hb b' hb'
      have hq := hh ((a, a'), (b, b')) (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ha, ha'⟩,
          Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hb, Finset.mem_compl.mpr hb'⟩⟩)
      dsimp [value] at hq
      linarith
  exact ⟨_, (iff_gap c).mp h _ hq, (iff_gap _).mpr hmin, fun u hu => (iff_gap u).mp hu _ hq⟩

private lemma exists_decompOn (z : X) (d : X → X → ℝ) (hd : IsMetric d) :
    ∃ (I : Finset (Finset X)) (w : Finset X → ℝ) (r : X → X → ℝ),
      DecompOn z d I id w r := by
  classical
  have aux (S : Finset (Finset X)) (D : X → X → ℝ) (hD : IsMetric D)
      (hS : ∀ A : Finset X, A.Nonempty → z ∉ A → ∀ c, 0 < c → GapBound D A c → A ∈ S) :
      ∃ (I : Finset (Finset X)) (w : Finset X → ℝ) (r : X → X → ℝ),
        I ⊆ S ∧ DecompOn z D I id w r := by
    induction S using Finset.strongInductionOn generalizing D with
    | _ S ih =>
      by_cases hprime : IsSplitPrime D
      · refine ⟨∅, 0, D, Finset.empty_subset _, ?_⟩
        refine ⟨by simp, by simp [Set.InjOn], hD, hprime, by funext x y; simp [sumWith], ?_⟩
        exact fun f hf => ⟨0, f, by simp, by simp, fun x y => by simpa [sumWith] using hf x y⟩
      · obtain ⟨A, c, ha, hz, hc, hgap⟩ := gap_of_not_prime z hD hprime
        have hAS := hS A ha hz c hc hgap
        obtain ⟨t, hct, ht, hmax⟩ := exists_max_gap ha hz hgap
        have htpos := hc.trans_le hct
        let D' (x y : X) := D x y - t * splitMetric A x y
        have he : D = fun x y => t * splitMetric A x y + D' x y :=
          funext₂ fun x y => by dsimp [D']; ring
        obtain ⟨hD', hcoh⟩ := extract_at_root hD ha hz htpos ht
        have hS' (B : Finset X) (hb : B.Nonempty) (hbz : z ∉ B) (u : ℝ) (hu : 0 < u)
            (hg : GapBound D' B u) : B ∈ S.erase A := by
          apply Finset.mem_erase.mpr
          refine ⟨?_, hS B hb hbz u hu (gapBound_of_residue hD hD' he hcoh hb hbz hu hg)⟩
          rintro rfl
          have hh := (gapBound_add_self D' B t u).mpr hg
          rw [← he] at hh
          linarith [hmax _ hh]
        obtain ⟨I, w, r, hI, hr⟩ :=
          ih (S.erase A) (Finset.erase_ssubset hAS) D' hD' hS'
        have hAI : A ∉ I := fun h => (Finset.mem_erase.mp (hI h)).1 rfl
        let w' := Function.update w A t
        have hweight (B : Finset X) (hB : B ∈ I) : w' B = w B :=
          Function.update_of_ne (show B ≠ A from fun e => hAI (e ▸ hB)) t w
        have he' : D' = sumWith I (weightedCut id w') r := by
          rw [hr.eq_sum]
          funext x y
          simp only [sumWith, weightedCut]
          congr 1
          exact Finset.sum_congr rfl fun B hB => by rw [hweight B hB]
        refine ⟨insert A I, w', r, Finset.insert_subset hAS
          (hI.trans (Finset.erase_subset _ _)), ?_⟩
        refine ⟨?_, fun _ _ _ _ e => e, hr.metric, hr.prime, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact ⟨ha, hz, by simpa [w'] using htpos⟩
          · simpa only [hweight B hB] using hr.valid B hB
        · funext x y
          rw [sumWith_insert hAI, ← he', he]
          simp [weightedCut, w']
        · apply coherent_insert hAI
          · have hs : weightedCut id w' A = fun x y => t * splitMetric A x y := by
              funext x y
              simp [weightedCut, w']
            rw [← he', hs]
            exact hcoh
          · refine coherentOn_congr (fun j hj => ?_) hr.coherent
            funext x y
            simp only [weightedCut, hweight j hj]
  obtain ⟨I, w, r, _, hr⟩ := aux Finset.univ d hd (fun _ _ _ _ _ _ => Finset.mem_univ _)
  exact ⟨I, w, r, hr⟩

end WeightedCuts

section Independence

variable [Fintype X] [DecidableEq X]
variable {ι : Type*} [DecidableEq ι]

omit [Fintype X] in
private lemma coherent_rescale_one [Finite X] {I : Finset ι} {A : ι → Finset X} {w : ι → ℝ}
    {r : X → X → ℝ} (hr : IsMetric r) {z : X}
    (hvalid : ∀ j ∈ I, (A j).Nonempty ∧ z ∉ A j ∧ 0 < w j)
    (hcoh : CoherentOn I (weightedCut A w) r) {i : ι} (hi : i ∈ I) {t : ℝ} (ht : 0 < t) :
    CoherentOn I (weightedCut A (Function.update w i t)) r := by
  let J := I.erase i
  have hiJ : i ∉ J := Finset.notMem_erase i I
  have he : insert i J = I := Finset.insert_erase hi
  have hJ (j : ι) (hj : j ∈ J) := hvalid j (Finset.mem_of_mem_erase hj)
  have hcohI : CoherentOn (insert i J) (weightedCut A w) r := by rwa [he]
  obtain ⟨ha, hz, hw⟩ := hvalid i hi
  have hgroup := coherent_group hiJ hcohI
  let D := sumWith J (weightedCut A w) r
  have hD : IsMetric D :=
    metric_sumWith J (fun j hj => metric_cut _ (hJ j hj).2.2.le) hr
  have hsum : IsMetric (fun x y => weightedCut A w i x y + D x y) :=
    metric_add (metric_cut _ hw.le) hD
  have hold := gapBound_of_coherentCut hsum hw (fun _ _ => rfl) hgroup
  have hzero : GapBound D (A i) 0 :=
    (gapBound_add_self D (A i) (w i) 0).mp (by simpa only [zero_add, weightedCut] using hold)
  let E (x y : X) := t * splitMetric (A i) x y + D x y
  have hE : IsMetric E := metric_add (metric_cut _ ht.le) hD
  have htgap : GapBound E (A i) t := by
    simpa only [zero_add] using (gapBound_add_self D (A i) t 0).mpr hzero
  have htcoh := (extract_at_root hE ha hz ht htgap).2
  have hEq : (fun x y => E x y - t * splitMetric (A i) x y) = D := by
    funext x y
    dsimp [E]
    ring
  rw [hEq] at htcoh
  let w' := Function.update w i t
  have hchange (j : ι) (hj : j ∈ J) : weightedCut A w j = weightedCut A w' j := by
    unfold weightedCut w'
    rw [Function.update_of_ne (show j ≠ i from fun h => hiJ (h ▸ hj))]
  have hDeq : D = sumWith J (weightedCut A w') r := by
    funext x y
    unfold D sumWith
    rw [Finset.sum_congr rfl fun j hj => by rw [hchange j hj]]
  have hJcoh := coherent_delete_cut hiJ ha hw.le rfl hcohI
  rw [← he]
  apply coherent_insert hiJ
  · have hs : weightedCut A w' i = fun x y => t * splitMetric (A i) x y := by
      funext x y
      simp [weightedCut, w']
    rw [← hDeq, hs]
    exact htcoh
  · exact coherentOn_congr hchange hJcoh

omit [Fintype X] [DecidableEq ι] in
private lemma coherent_rescale [Finite X] {I : Finset ι} {A : ι → Finset X} {w v : ι → ℝ}
    {r : X → X → ℝ} (hr : IsMetric r) {z : X}
    (hvalid : ∀ j ∈ I, (A j).Nonempty ∧ z ∉ A j ∧ 0 < w j)
    (hcoh : CoherentOn I (weightedCut A w) r) (hv : ∀ i ∈ I, 0 < v i) :
    CoherentOn I (weightedCut A v) r := by
  classical
  let changed (J : Finset ι) (j : ι) := if j ∈ J then v j else w j
  have aux (J : Finset ι) (hJ : J ⊆ I) : CoherentOn I (weightedCut A (changed J)) r := by
    induction J using Finset.induction_on with
    | empty => simpa only [changed, Finset.notMem_empty, ite_false] using hcoh
    | @insert i J hi ih =>
      have hJI : J ⊆ I := fun j hj => hJ (Finset.mem_insert_of_mem hj)
      have hiI : i ∈ I := hJ (Finset.mem_insert_self _ _)
      apply coherentOn_congr _ (coherent_rescale_one hr (z := z) (w := changed J) ?_
        (ih hJI) hiI (hv i hiI))
      · intro j hj
        unfold weightedCut
        by_cases h : j = i
        · subst j
          simp [changed]
        · simp [changed, h, Function.update_of_ne]
      · intro j hj
        obtain ⟨ha, hz, hw⟩ := hvalid j hj
        refine ⟨ha, hz, ?_⟩
        rcases em (j ∈ J) with h | h
        · simpa [changed, h] using hv j hj
        · simpa [changed, h] using hw
  refine coherentOn_congr (fun j hj => ?_) (aux I (fun _ h => h))
  funext x y
  simp [weightedCut, changed, hj]

omit [DecidableEq ι] in
private lemma DecompOn.same_weight {κ : Type*} {z : X}
    {d r r' : X → X → ℝ} {I : Finset ι} {J : Finset κ}
    {A : ι → Finset X} {B : κ → Finset X} {w : ι → ℝ} {v : κ → ℝ}
    (hd : IsMetric d) (h : DecompOn z d I A w r) (h' : DecompOn z d J B v r')
    {i : ι} (hi : i ∈ I) :
    ∃ j ∈ J, B j = A i ∧ v j = w i := by
  obtain ⟨ha, hz, hw⟩ := h.valid i hi
  have hg := (GapBound.decomp_iff hd h ha hz hw).mpr ⟨i, hi, rfl, le_rfl⟩
  obtain ⟨j, hj, he, hwv⟩ := (GapBound.decomp_iff hd h' ha hz hw).mp hg
  have hv := (h'.valid j hj).2.2
  have hg' := (GapBound.decomp_iff hd h' ha hz hv).mpr ⟨j, hj, he, le_rfl⟩
  obtain ⟨k, hk, hki, hvw⟩ := (GapBound.decomp_iff hd h ha hz hv).mp hg'
  have hki' : k = i := h.distinct hk hi hki
  exact ⟨j, hj, he, le_antisymm (hki' ▸ hvw) hwv⟩

omit [DecidableEq ι] in
private lemma DecompOn.independent {z : X} {d r : X → X → ℝ} {I : Finset ι}
    {A : ι → Finset X} {w : ι → ℝ} (hd : IsMetric d) (h : DecompOn z d I A w r)
    (c : ι → ℝ) (hc : ∀ x y, ∑ i ∈ I, c i * weightedCut A w i x y = 0) :
    ∀ i ∈ I, c i = 0 := by
  let M : ℝ := (∑ i ∈ I, |c i|) + 1
  have hM (i : ι) (hi : i ∈ I) : |c i| < M := by
    have hh := Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) hi
    dsimp [M]
    linarith
  intro i hi
  have hpos : 0 < M := (abs_nonneg (c i)).trans_lt (hM i hi)
  let v (j : ι) := (1 + c j / M) * w j
  have hv (j : ι) (hj : j ∈ I) : 0 < v j := by
    have h₁ : -1 < c j / M :=
      (lt_div_iff₀ hpos).mpr (by linarith [neg_abs_le (c j), hM j hj])
    exact mul_pos (by linarith) (h.valid j hj).2.2
  have he : d = sumWith I (weightedCut A v) r := by
    rw [h.eq_sum]
    funext x y
    unfold sumWith
    have hh (j : ι) : weightedCut A v j x y =
        weightedCut A w j x y + M⁻¹ * (c j * weightedCut A w j x y) := by
      dsimp [v, weightedCut]
      rw [div_eq_mul_inv]
      ring
    simp only [hh, Finset.sum_add_distrib, ← Finset.mul_sum, hc, mul_zero, add_zero]
  have h' : DecompOn z d I A v r :=
    ⟨fun j hj => ⟨(h.valid j hj).1, (h.valid j hj).2.1, hv j hj⟩,
      h.distinct, h.metric, h.prime, he, coherent_rescale h.metric h.valid h.coherent hv⟩
  obtain ⟨j, hj, hji, hw⟩ := h.same_weight hd h' hi
  have hji' : j = i := h.distinct hj hi hji
  subst j
  have hzero : c i / M * w i = 0 := by dsimp [v] at hw; linarith
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right
    (h.valid i hi).2.2.ne')).resolve_right hpos.ne'

end Independence

section Enumeration

variable [Fintype X] [DecidableEq X]

private lemma enumeration_sum {ι R : Type*} [AddCommMonoid R] {I : Finset ι} {k : ℕ}
    (e : Fin k ≃ ↑I) (f : ι → R) : (∑ i, f (e i)) = ∑ j ∈ I, f j :=
  (e.sum_comp (fun x => f x)).trans (Finset.sum_subtype I (fun _ => Iff.rfl) f).symm

private lemma DecompOn.enumerate {z : X} {d r : X → X → ℝ} {I : Finset (Finset X)}
    {w : Finset X → ℝ} (h : DecompOn z d I id w r) {k : ℕ} (e : Fin k ≃ ↑I) :
    DecompOn z d Finset.univ (fun i => (e i).val) (fun i => w (e i)) r := by
  refine ⟨fun i _ => h.valid _ (e i).property, ?_, h.metric, h.prime, ?_, ?_⟩
  · intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  · refine h.eq_sum.trans (funext₂ fun x y => ?_)
    exact congrArg (· + r x y) (enumeration_sum e (fun j => weightedCut id w j x y)).symm
  · intro f hf
    have hEq (x y : X) :
        sumWith Finset.univ (weightedCut (fun i => (e i).val) (fun i => w (e i))) r x y =
        sumWith I (weightedCut id w) r x y :=
      congrArg (· + r x y) (enumeration_sum e (fun j => weightedCut id w j x y))
    obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := h.coherent f (fun x y => by rw [← hEq]; exact hf x y)
    refine ⟨fun i => fs (e i), f₀, fun x => ?_, fun i _ => hfs _ (e i).property, h₀⟩
    rw [hsum x, ← enumeration_sum e (fun j => fs j x)]

omit [DecidableEq X] in
private lemma cardinal_bound {k : ℕ} {ds : Fin k → X → X → ℝ}
    (hds : ∀ i, IsMetric (ds i))
    (hind : ∀ c : Fin k → ℝ, (∀ x y, ∑ i, c i * ds i x y = 0) → ∀ i, c i = 0) :
    k ≤ (Fintype.card X).choose 2 := by
  classical
  let v (i : Fin k) (q : {q : Sym2 X // ¬q.IsDiag}) : ℝ :=
    Sym2.lift ⟨ds i, (hds i).2.1⟩ q
  have hv : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    apply hind c _ i
    intro x y
    by_cases hxy : x = y
    · subst y
      simp [(hds _).1]
    · have hp := congrFun hc ⟨s(x, y), fun hh => hxy (Sym2.mk_isDiag_iff.mp hh)⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, Sym2.lift_mk]
        using hp
  simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Sym2.card_subtype_not_diag]
    using hv.fintype_card_le_finrank

private lemma cut_family_match {k k' : ℕ} {z : X} {d r r' : X → X → ℝ}
    {A : Fin k → Finset X} {B : Fin k' → Finset X} {w : Fin k → ℝ} {v : Fin k' → ℝ}
    (hd : IsMetric d) (h : DecompOn z d Finset.univ A w r)
    (h' : DecompOn z d Finset.univ B v r') :
    r' = r ∧ ∃ σ : Fin k' ≃ Fin k, ∀ j, weightedCut B v j = weightedCut A w (σ j) := by
  classical
  have matching (j : Fin k') : ∃ i : Fin k, A i = B j ∧ w i = v j := by
    obtain ⟨i, _, hA, hw⟩ := h'.same_weight hd h (Finset.mem_univ j)
    exact ⟨i, hA, hw⟩
  choose e he using matching
  have hi : Function.Injective e := by
    intro j l hjl
    apply h'.distinct (Finset.mem_univ j) (Finset.mem_univ l)
    rw [← (he j).1, ← (he l).1, hjl]
  have hs : Function.Surjective e := by
    intro i
    obtain ⟨j, _, hj, _⟩ := h.same_weight hd h' (Finset.mem_univ i)
    exact ⟨j, h.distinct (Finset.mem_univ _) (Finset.mem_univ _) ((he j).1.trans hj)⟩
  let σ : Fin k' ≃ Fin k := Equiv.ofBijective e ⟨hi, hs⟩
  have hσ (j : Fin k') : weightedCut B v j = weightedCut A w (σ j) := by
    change weightedCut B v j = weightedCut A w (e j)
    funext x y
    simp only [weightedCut, (he j).1, (he j).2]
  refine ⟨?_, σ, hσ⟩
  funext x y
  have heq := congrFun (congrFun (h'.eq_sum.symm.trans h.eq_sum) x) y
  simp only [sumWith] at heq
  have hsums : (∑ j, weightedCut B v j x y) = ∑ i, weightedCut A w i x y := by
    calc
      _ = ∑ j, weightedCut A w (σ j) x y :=
        Finset.sum_congr rfl fun j _ => congrFun (congrFun (hσ j) x) y
      _ = _ := σ.sum_comp (fun i => weightedCut A w i x y)
  rw [hsums] at heq
  exact add_left_cancel heq

private lemma alternate_cuts {k : ℕ} {d r : X → X → ℝ} (z : X) (ds : Fin k → X → X → ℝ)
    (hs : ∀ j, IsSplitMetric (ds j)) (hr : IsMetric r) (hp : IsSplitPrime r)
    (he : ∀ x y, d x y = ∑ i, ds i x y + r x y) (hc : IsCoherent ds r)
    (hind : ∀ i j, i ≠ j → ∀ a b : ℝ, (∀ x y, a * ds i x y + b * ds j x y = 0) →
      a = 0 ∧ b = 0) :
    ∃ (A : Fin k → Finset X) (w : Fin k → ℝ),
      DecompOn z d Finset.univ A w r ∧ ds = weightedCut A w := by
  classical
  choose A w hA hz hw hds using fun i => normalize_split z (hs i)
  have hds' : ds = weightedCut A w := funext hds
  refine ⟨A, w, ⟨fun i _ => ⟨hA i, hz i, hw i⟩, ?_, hr, hp, ?_, ?_⟩, hds'⟩
  · intro i _ j _ hij
    by_contra hne
    have hzero (x y : X) : w j * ds i x y + (-w i) * ds j x y = 0 := by
      rw [hds i, hds j]
      dsimp
      rw [hij]
      ring
    exact (hw j).ne' (hind i j hne (w j) (-w i) hzero).1
  · exact hds' ▸ funext₂ he
  · exact hds' ▸ (fun f hf => by
      obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := hc f hf
      exact ⟨fs, f₀, hsum, fun i _ => hfs i, h₀⟩)

end Enumeration

variable [Fintype X] [DecidableEq X]

/-- **Bandelt–Dress canonical split decomposition** (Bandelt and Dress 1992, via Dress, Huber and
Moulton 2001): for every metric `d` (zero diagonal, symmetric, triangle inequality) on a finite set
`X`, there is a canonical split decomposition `(ds, r)` of `d` with `k ≤ C(|X|, 2)` split summands,
which are linearly independent, and it is unique among the coherent decompositions of `d` into
pairwise linearly independent split metrics and a split-prime metric: for every such decomposition
`(ds', r')` of `d`, `r' = r`, `k' = k`, and the summands agree up to a reordering `σ`
(`ds' j = ds (σ j)`).

Source: Bandelt and Dress (1992), via Dress, Huber and Moulton (2001), pp. 133–135. -/
public theorem exists_unique_canonicalDecomp (d : X → X → ℝ) (hd : IsMetric d) :
    ∃ (k : ℕ) (ds : Fin k → X → X → ℝ) (r : X → X → ℝ), IsCanonicalDecomp d k ds r ∧
      k ≤ (Fintype.card X).choose 2 ∧
      ∀ (k' : ℕ) (ds' : Fin k' → X → X → ℝ) (r' : X → X → ℝ), (∀ j, IsSplitMetric (ds' j)) →
        IsMetric r' → IsSplitPrime r' → (∀ x y, d x y = ∑ j, ds' j x y + r' x y) →
        IsCoherent ds' r' →
        (∀ i j, i ≠ j → ∀ a b : ℝ, (∀ x y, a * ds' i x y + b * ds' j x y = 0) → a = 0 ∧ b = 0) →
        r' = r ∧ ∃ σ : Fin k' ≃ Fin k, ∀ j, ds' j = ds (σ j)
    := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨z⟩⟩
  · have no_split (s : X → X → ℝ) : ¬ IsSplitMetric s := by
      rintro ⟨A, _, ⟨x, _⟩, _⟩
      exact isEmptyElim x
    have hp : IsSplitPrime d := by
      rintro ⟨s, _, hs, _⟩
      exact no_split s hs
    let ds : Fin 0 → X → X → ℝ := Fin.elim0
    refine ⟨0, ds, d, ⟨fun i => i.elim0, hd, hp, fun x => isEmptyElim x, ?_,
      fun _ _ i => i.elim0⟩, Nat.zero_le _, ?_⟩
    · intro f hf
      exact ⟨Fin.elim0, f, fun x => isEmptyElim x, fun i => i.elim0, fun x => isEmptyElim x⟩
    · intro k' ds' r' hs _ _ _ _ _
      have hk : k' = 0 := Nat.eq_zero_of_not_pos fun hk => no_split _ (hs ⟨0, hk⟩)
      subst k'
      exact ⟨funext fun x => isEmptyElim x, Equiv.refl _, fun j => j.elim0⟩
  · obtain ⟨I, w, r, h⟩ := exists_decompOn z d hd
    let k := Fintype.card (↑I : Type _)
    let e : Fin k ≃ ↑I := (Fintype.equivFin ↑I).symm
    let A : Fin k → Finset X := fun i => (e i).val
    let v : Fin k → ℝ := fun i => w (e i)
    have h' : DecompOn z d Finset.univ A v r := h.enumerate e
    let ds := weightedCut A v
    have hs (i : Fin k) : IsSplitMetric (ds i) :=
      let hi := h'.valid i (Finset.mem_univ i)
      isSplitMetric_of_cut hi.1 hi.2.1 hi.2.2
    have hind (c : Fin k → ℝ) (hc : ∀ x y, ∑ i, c i * ds i x y = 0) (i : Fin k) :
        c i = 0 := h'.independent hd c hc i (Finset.mem_univ i)
    refine ⟨k, ds, r, ⟨hs, h'.metric, h'.prime, fun x y => congrFun (congrFun h'.eq_sum x) y,
      ?_, hind⟩, cardinal_bound (fun i => metric_cut _ (h'.valid i (Finset.mem_univ i)).2.2.le)
      hind, ?_⟩
    · intro f hf
      obtain ⟨fs, f₀, hsum, hfs, h₀⟩ := h'.coherent f hf
      exact ⟨fs, f₀, hsum, fun i => hfs i (Finset.mem_univ i), h₀⟩
    · intro k' ds' r' hs' hr' hp' he' hc' hi'
      obtain ⟨B, u, h'', rfl⟩ := alternate_cuts z ds' hs' hr' hp' he' hc' hi'
      exact cut_family_match hd h' h''

end WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted
