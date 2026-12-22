/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Toolkit
public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.ListGreedy

/-!
# Assembling a Type A colouring (Theorem 6.1, cases 1 and 2.1)

In the cases of the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618,
that end with a Type A colouring, the large edges are split into a part `X`, already coloured
by a $\beta/5$-bounded colouring with fewer than $L \approx (1 - 3\sigma/2) n$ colours, and a
part `Y` with an ordering in which every edge has at most $(1 - 2\sigma) n$ earlier neighbours
in `Y` or neighbours in `X`. The edges of `Y` are coloured greedily from lists (Proposition 6.9),
the medium edges get their own colours from Proposition 6.10, and the result is a Type A
colouring (`typeA_of_split`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

-- A set of at most one edge covers at most as many vertices as its largest edge.
theorem card_covered_le_of_card_le_one {X : Finset (Finset V)} (h : #X ≤ 1) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ e ∈ X, (#e : ℝ) ≤ M) : (#(covered id X) : ℝ) ≤ M := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simpa [covered] using hM0
  · have hX : X = {e} := eq_singleton_iff_unique_mem.2 ⟨he, fun f hf => card_le_one.1 h f hf e he⟩
    subst hX
    simpa [covered] using hM e (mem_singleton_self e)

-- Converting colours to `Fin n`: a colouring with values below $n$ on `H` gives a colouring
-- with values in `Fin n` with the same values on `H`.
def toFinColoring (n : ℕ) (c : Finset V → ℕ) (e : Finset V) : Fin (n + 1) :=
  ⟨min (c e) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [DecidableEq V] in
theorem toFinColoring_val {n : ℕ} {c : Finset V → ℕ} {e : Finset V} (h : c e ≤ n) :
    (toFinColoring n c e : ℕ) = c e := min_eq_left h

/-- In a bounded colouring, an edge larger than the bound is the only edge of its colour. -/
private theorem IsBoundedColoring.eq_of_lt_card [Fintype V] {α : Type*} [DecidableEq α]
    {X : Finset (Finset V)} {c : Finset V → α} {a : ℝ} (hb : IsBoundedColoring X c a)
    {e f : Finset V} (he : e ∈ X) (hf : f ∈ X) (hlt : a * Fintype.card V < #e)
    (hcf : c f = c e) : f = e := by
  rcases hb (c e) with h | h
  · exact card_le_one.1 h f (mem_colorClass.2 ⟨hf, hcf⟩) e (mem_colorClass.2 ⟨he, rfl⟩)
  · exfalso
    have hsub : e ⊆ covered id (colorClass X c (c e)) := fun v hv =>
      mem_covered.2 ⟨e, mem_colorClass.2 ⟨he, rfl⟩, hv⟩
    have : (#e : ℝ) ≤ #(covered id (colorClass X c (c e))) := by exact_mod_cast card_le_card hsub
    linarith

-- Type A colouring from a split of the large edges: let $H$ have all edges larger than
-- $r_1$, let $\varphi_{\mathrm{med}}$ be a $\gamma_1$-bounded proper colouring of the medium
-- edges with at most $\gamma_1 n$ colours, and let the large edges be split into `X` and `Y`, where
-- either `X` is empty or contains the huge edges, `X` has a proper $\beta/5$-bounded colouring with
-- values below $L$, and `Y` has an ordering in which every edge has, together, at most
-- $(1 - 2\sigma) n$ earlier neighbours in `Y` and neighbours in `X`. Under the numerical
-- conditions below, $H$ has a Type A colouring.
theorem typeA_of_split [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ}
    {β γ₁ σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hr₀ : 1 ≤ r₀) (hsize : ∀ e ∈ H, r₁ < #e)
    (hmed : ∃ φ : Finset V → ℕ, IsProperEdgeColoring (mediumEdges H r₁ r₀) φ ∧
      IsBoundedColoring (mediumEdges H r₁ r₀) φ γ₁ ∧
      (((mediumEdges H r₁ r₀).image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    {X Y : Finset (Finset V)} (hXY : X ∪ Y = largeEdges H r₀) (hdisj : Disjoint X Y)
    (hhuge : X = ∅ ∨ hugeEdges H β ⊆ X) {L : ℕ} (φX : Finset V → ℕ)
    (hφXp : IsProperEdgeColoring X φX) (hφXb : IsBoundedColoring X φX (β / 5))
    (hφXr : ∀ e ∈ X, φX e < L) {rk : Finset V → ℕ} (hrk : Set.InjOn rk Y)
    (hdeg : ∀ e ∈ Y, (predDeg Y rk e : ℝ) + #(X.filter fun f => (f ∩ e).Nonempty) ≤
      (1 - 2 * σ) * Fintype.card V)
    (hL : (1 - 3 * σ / 2) * Fintype.card V - 1 ≤ L)
    (hLn : γ₁ * Fintype.card V + L ≤ (1 - σ) * Fintype.card V)
    (hroom : (#(hugeEdges H β) : ℝ) + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) + 1 < σ / 2 * Fintype.card V)
    (hr₀γ : (r₀ : ℝ) ≤ γ₁ * Fintype.card V) (hr₀β : (r₀ : ℝ) < β * Fintype.card V / 4) :
    ∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c := by
  classical
  set n := Fintype.card V with hn
  have hn0 : (0 : ℝ) < n := by
    have := hroom
    have h1 : (0 : ℝ) ≤ #(hugeEdges H β) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ #(H.filter fun e => β / 5 * n / 2 < #e) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ n / (β / 5 / 2 * (r₀ : ℝ)) := by positivity
    by_contra h
    simp only [not_lt] at h
    nlinarith
  obtain ⟨φm, hφmp, hφmb, hφmc⟩ := hmed
  set Hm := mediumEdges H r₁ r₀ with hHm
  obtain ⟨φm', hφm'r, hφm'iff⟩ := exists_relabel Hm φm 0
  set m := #(Hm.image φm) with hm
  have hφm'p : IsProperEdgeColoring Hm φm' := IsProperEdgeColoring.of_iff hφmp hφm'iff
  have hφm'b : IsBoundedColoring Hm φm' γ₁ := IsBoundedColoring.of_iff hφmb hφm'iff
  -- shift the colours of `X`
  set φX' : Finset V → ℕ := fun e => m + φX e with hφX'
  have hφX'p : IsProperEdgeColoring X φX' := IsProperEdgeColoring.of_iff hφXp fun e _ f _ => by
    simp only [hφX', Nat.add_left_cancel_iff]
  have hφX'b : IsBoundedColoring X φX' (β / 5) := IsBoundedColoring.of_iff hφXb fun e _ f _ => by
    simp only [hφX', Nat.add_left_cancel_iff]
  -- lists for `Y`
  set Chuge := ((hugeEdges H β).filter fun e => e ∈ X).image φX' with hChuge
  set lists : Finset V → Finset ℕ := fun e =>
    (Ico m (m + L) \ Chuge) \ (X.filter fun f => (f ∩ e).Nonempty).image φX' with hlists
  have hHL : largeEdges H r₀ ⊆ H := largeEdges_subset
  have hYH : Y ⊆ H := (subset_union_right.trans hXY.le).trans hHL
  have hXH : X ⊆ H := (subset_union_left.trans hXY.le).trans hHL
  have hYsize : ∀ e ∈ Y, r₀ + 1 ≤ #e := fun e he => by
    have := mem_filter.1 (hXY ▸ mem_union_right X he : e ∈ largeEdges H r₀)
    omega
  have hhugeH : (#((hugeEdges H β).filter fun e => e ∈ X) : ℝ) ≤ #(hugeEdges H β) := by
    exact_mod_cast card_le_card (filter_subset _ _)
  obtain ⟨φY, hφYp, hφYL, hφYb⟩ := exists_isBoundedColoring_of_lists (hH.mono hYH) hrk
    (r := r₀ + 1) (by omega) hYsize (by positivity : 0 < β / 5) lists fun e he => by
      have h1 : (#(lists e) : ℝ) ≥ L - #(hugeEdges H β) -
          #(X.filter fun f => (f ∩ e).Nonempty) := by
        have h2 : #(Ico m (m + L) \ Chuge) - #((X.filter fun f => (f ∩ e).Nonempty).image φX')
            ≤ #(lists e) := le_card_sdiff _ _
        have h3 : #(Ico m (m + L)) - #Chuge ≤ #(Ico m (m + L) \ Chuge) := le_card_sdiff _ _
        have h4 : #Chuge ≤ #(hugeEdges H β) :=
          card_image_le.trans (card_le_card (filter_subset _ _))
        have h5 : #((X.filter fun f => (f ∩ e).Nonempty).image φX') ≤
            #(X.filter fun f => (f ∩ e).Nonempty) := card_image_le
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h3
        have : (L : ℝ) ≤ #(lists e) + #(hugeEdges H β) +
            #(X.filter fun f => (f ∩ e).Nonempty) := by
          exact_mod_cast (by omega : L ≤ #(lists e) + #(hugeEdges H β) +
            #(X.filter fun f => (f ∩ e).Nonempty))
        linarith
      have hbig : (#(Y.filter fun e => β / 5 * n / 2 < #e) : ℝ) ≤
          #(H.filter fun e => β / 5 * n / 2 < #e) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hYH)
      have hdg := hdeg e he
      have hr : ((r₀ + 1 - 1 : ℕ) : ℝ) = r₀ := by simp
      rw [hr]
      linarith
  -- the glued colouring
  set c₀ := glue Hm φm' (glue X φX' φY) with hc₀
  have hHsplit : H = Hm ∪ (X ∪ Y) := by
    rw [hXY]
    ext e
    simp only [mem_union, hHm, mediumEdges, largeEdges, mem_filter]
    constructor
    · intro he
      have := hsize e he
      by_cases h : e.card ≤ r₀
      · exact Or.inl ⟨he, this, h⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hnN : 0 < n := by exact_mod_cast hn0
  have hmR : (m : ℝ) ≤ γ₁ * n := hφmc
  have hmL : m + L ≤ n := by
    have : (m : ℝ) + L ≤ n := by nlinarith
    exact_mod_cast this
  have hnotmed : ∀ e ∈ X ∪ Y, e ∉ Hm := fun e he hem => by
    have h1 := (mem_filter.1 (hXY ▸ he : e ∈ largeEdges H r₀)).2
    have h2 := (mem_filter.1 hem).2.2
    omega
  have hc₀m : ∀ e ∈ Hm, c₀ e = φm' e := fun e he => glue_of_mem he
  have hc₀X : ∀ e ∈ X, c₀ e = φX' e := fun e he => by
    rw [hc₀, glue_of_notMem (hnotmed e (mem_union_left _ he)), glue_of_mem he]
  have hc₀Y : ∀ e ∈ Y, c₀ e = φY e := fun e he => by
    rw [hc₀, glue_of_notMem (hnotmed e (mem_union_right _ he)),
      glue_of_notMem (disjoint_right.1 hdisj he)]
  have hlistsub : ∀ e, lists e ⊆ Ico m (m + L) := fun e =>
    sdiff_subset.trans sdiff_subset
  have hY_range : ∀ e ∈ Y, m ≤ φY e ∧ φY e < m + L := fun e he =>
    mem_Ico.1 (hlistsub e (hφYL e he))
  have hc₀lt : ∀ e ∈ H, c₀ e < m + L := by
    intro e he
    rw [hHsplit] at he
    rcases mem_union.1 he with h | h
    · rw [hc₀m e h]
      have := (hφm'r e h).2
      omega
    rcases mem_union.1 h with h | h
    · rw [hc₀X e h]
      have := hφXr e h
      simp only [hφX']
      omega
    · rw [hc₀Y e h]
      exact (hY_range e h).2
  -- properness of `c₀`
  have hinner : IsProperEdgeColoring (X ∪ Y) (glue X φX' φY) :=
    IsProperEdgeColoring.glue hφX'p hφYp fun a ha b hb hint h => by
      have := hφYL b hb
      rw [hlists] at this
      exact (mem_sdiff.1 this).2 (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hint⟩, h⟩)
  have hc₀p : IsProperEdgeColoring H c₀ := by
    rw [hHsplit]
    refine IsProperEdgeColoring.glue hφm'p hinner fun a ha b hb _ h => ?_
    have h1 := (hφm'r a ha).2
    rcases mem_union.1 hb with hbX | hbY
    · rw [glue_of_mem hbX] at h
      simp only [hφX'] at h
      omega
    · rw [glue_of_notMem (disjoint_right.1 hdisj hbY)] at h
      have := (hY_range b hbY).1
      omega
  -- the colouring with values in `Fin n`
  let c : Finset V → Fin n := fun e => ⟨min (c₀ e) (n - 1), by omega⟩
  have hcval : ∀ e ∈ H, (c e : ℕ) = c₀ e := fun e he => by
    have := hc₀lt e he
    simp only [c]
    omega
  have hceq : ∀ e ∈ H, ∀ i : Fin n, c e = i ↔ c₀ e = i := fun e he i => by
    rw [Fin.ext_iff, hcval e he]
  have hhugeβ : ∀ e ∈ hugeEdges H β, β / 5 * n < #e := fun e he => by
    have := (mem_filter.1 he).2
    nlinarith
  have hhugeL : ∀ e ∈ hugeEdges H β, e ∈ X ∪ Y := fun e he => by
    rw [hXY]
    refine mem_filter.2 ⟨(mem_filter.1 he).1, ?_⟩
    have := (mem_filter.1 he).2
    have : (r₀ : ℝ) < #e := by linarith
    exact_mod_cast this
  refine ⟨c, fun e he f hf hne hint h => hc₀p e he f hf hne hint ?_, ?_, ?_, ?_⟩
  · rw [← hcval e he, ← hcval f hf, h]
  · -- the number of colours
    have h1 : #(H.image c) ≤ #(H.image c₀) := by
      have : H.image c = (H.image c₀).image fun k => (⟨min k (n - 1), by omega⟩ : Fin n) := by
        rw [image_image]
        rfl
      rw [this]
      exact card_image_le
    have h2 : #(H.image c₀) ≤ m + L := by
      refine (card_le_card fun k hk => ?_).trans (card_range _).le
      obtain ⟨e, he, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (hc₀lt e he)
    have : (#(H.image c) : ℝ) ≤ m + L := by exact_mod_cast h1.trans h2
    linarith
  · -- (i): huge edges have their own colour
    intro e he f hf hne h
    have heH := (mem_filter.1 he).1
    have h' : c₀ f = c₀ e := by rw [← hcval e heH, ← hcval f hf, h]
    rw [hHsplit] at hf
    rcases mem_union.1 hf with hfm | hfL
    · have h1 := (hφm'r f hfm).2
      rw [hc₀m f hfm] at h'
      rcases mem_union.1 (hhugeL e he) with heX | heY
      · rw [hc₀X e heX] at h'
        simp only [hφX'] at h'
        omega
      · rw [hc₀Y e heY] at h'
        have := (hY_range e heY).1
        omega
    rcases hhuge with hX0 | hXh
    · have heY : e ∈ Y := by
        rcases mem_union.1 (hhugeL e he) with h0 | h0
        · rw [hX0] at h0
          exact absurd h0 (notMem_empty e)
        · exact h0
      have hfY : f ∈ Y := by
        rcases mem_union.1 hfL with h0 | h0
        · rw [hX0] at h0
          exact absurd h0 (notMem_empty f)
        · exact h0
      rw [hc₀Y e heY, hc₀Y f hfY] at h'
      exact hne (IsBoundedColoring.eq_of_lt_card hφYb heY hfY (hhugeβ e he) h')
    · have heX := hXh he
      rw [hc₀X e heX] at h'
      rcases mem_union.1 hfL with hfX | hfY
      · rw [hc₀X f hfX] at h'
        exact hne (IsBoundedColoring.eq_of_lt_card hφX'b heX hfX (hhugeβ e he) h')
      · rw [hc₀Y f hfY] at h'
        have := hφYL f hfY
        rw [hlists] at this
        exact (mem_sdiff.1 (mem_sdiff.1 this).1).2
          (h' ▸ mem_image.2 ⟨e, mem_filter.2 ⟨he, heX⟩, rfl⟩)
  · -- (ii) and (iii)
    refine ⟨univ.filter fun i : Fin n => (i : ℕ) < m, ?_, ?_, ?_, ?_⟩
    · have : #(univ.filter fun i : Fin n => (i : ℕ) < m) ≤ m := by
        refine (card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn).trans
          (card_range m).le
        rw [mem_coe, mem_filter] at hi
        exact mem_range.2 hi.2
      have : (#(univ.filter fun i : Fin n => (i : ℕ) < m) : ℝ) ≤ m := by exact_mod_cast this
      linarith
    · intro e he
      rw [mem_filter, hcval e (mediumEdges_subset he), hc₀m e he]
      exact ⟨mem_univ _, by have := (hφm'r e he).2; omega⟩
    · intro i hi
      rw [mem_filter] at hi
      have hsub : colorClass H c i ⊆ colorClass Hm φm' i := fun e he => by
        rw [mem_colorClass] at he ⊢
        have h1 := (hceq e he.1 i).1 he.2
        by_cases hem : e ∈ Hm
        · exact ⟨hem, (hc₀m e hem) ▸ h1⟩
        · exfalso
          have heL : e ∈ X ∪ Y := by
            have := he.1
            rw [hHsplit] at this
            exact (mem_union.1 this).resolve_left hem
          rcases mem_union.1 heL with heX | heY
          · rw [hc₀X e heX] at h1
            simp only [hφX'] at h1
            omega
          · rw [hc₀Y e heY] at h1
            have := (hY_range e heY).1
            omega
      have hcov : (#(covered id (colorClass H c i)) : ℝ) ≤ #(covered id (colorClass Hm φm' i)) := by
        exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)
      rcases hφm'b i with h | h
      · refine hcov.trans (card_covered_le_of_card_le_one h
          (le_trans (Nat.cast_nonneg _) hr₀γ) fun e he => ?_)
        have := (mem_filter.1 (mem_colorClass.1 he).1).2.2
        have : (#e : ℝ) ≤ r₀ := by exact_mod_cast this
        linarith
      · exact hcov.trans h
    · intro i hi hnh
      rw [mem_filter, not_and, not_lt] at hi
      have him : m ≤ (i : ℕ) := hi (mem_univ _)
      have hsub : colorClass H c i ⊆ colorClass X φX' i ∪ colorClass Y φY i := fun e he => by
        rw [mem_colorClass] at he
        have h1 := (hceq e he.1 i).1 he.2
        have hem : e ∉ Hm := fun hem => by
          rw [hc₀m e hem] at h1
          have := (hφm'r e hem).2
          omega
        have heL : e ∈ X ∪ Y := by
          have := he.1
          rw [hHsplit] at this
          exact (mem_union.1 this).resolve_left hem
        rcases mem_union.1 heL with heX | heY
        · exact mem_union_left _ (mem_colorClass.2 ⟨heX, (hc₀X e heX) ▸ h1⟩)
        · exact mem_union_right _ (mem_colorClass.2 ⟨heY, (hc₀Y e heY) ▸ h1⟩)
      have hsmall : ∀ e ∈ colorClass H c i, (#e : ℝ) ≤ β * n / 4 := fun e he => by
        rw [mem_colorClass] at he
        by_contra hlt
        exact hnh e (mem_filter.2 ⟨he.1, (not_le.1 hlt).le⟩) he.2
      have hpart : ∀ (Z : Finset (Finset V)) (cZ : Finset V → ℕ),
          IsBoundedColoring Z cZ (β / 5) →
          colorClass Z cZ i ⊆ colorClass H c i →
          (#(covered id (colorClass Z cZ i)) : ℝ) ≤ β * n / 4 := by
        intro Z cZ hb hZ
        rcases hb i with h | h
        · exact card_covered_le_of_card_le_one h (by positivity) fun e he => hsmall e (hZ he)
        · linarith
      have hXsub : colorClass X φX' i ⊆ colorClass H c i := fun e he => by
        rw [mem_colorClass] at he ⊢
        exact ⟨hXH he.1, (hceq e (hXH he.1) i).2 ((hc₀X e he.1).trans he.2)⟩
      have hYsub : colorClass Y φY i ⊆ colorClass H c i := fun e he => by
        rw [mem_colorClass] at he ⊢
        exact ⟨hYH he.1, (hceq e (hYH he.1) i).2 ((hc₀Y e he.1).trans he.2)⟩
      have h1 := hpart X φX' hφX'b hXsub
      have h2 := hpart Y φY hφYb hYsub
      have h3 : (#(covered id (colorClass H c i)) : ℝ) ≤
          #(covered id (colorClass X φX' i ∪ colorClass Y φY i)) := by
        exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)
      have h4 : (#(covered id (colorClass X φX' i ∪ colorClass Y φY i)) : ℝ) ≤
          #(covered id (colorClass X φX' i)) + #(covered id (colorClass Y φY i)) := by
        exact_mod_cast card_covered_union_le _ _
      nlinarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
