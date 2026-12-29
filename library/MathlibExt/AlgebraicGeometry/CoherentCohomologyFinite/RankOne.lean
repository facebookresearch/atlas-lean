/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.FractionComplex
public import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.SpanSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Tactic

/-!
# Acyclic coherent module sheaves of rank one

On a scheme proper over a field, the closure of every point carries a coherent module sheaf of rank
one that has no cohomology in positive degrees and whose group of global sections embeds into a
finite-dimensional vector space over the field (`exists_isRankOne_acyclic`).
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite

noncomputable section

section Algebra

variable {n : ℕ} {K : Type*} [Field K]

-- The span over a larger subring of the span over a smaller one.
private lemma span_span_of_le {W : Type*} [AddCommGroup W] [Module K W] {k A : Subring K}
    (h : k ≤ A) (S : Set W) :
    Submodule.span A (Submodule.span k S : Set W) = Submodule.span A S := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => ?_)
    (Submodule.span_mono Submodule.subset_span)
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : A) ha

/-- The families whose component at `I` is a combination of fractions of degree `d` with
denominators supported on `I` if `I` belongs to `s`, and zero otherwise. -/
private def cochains (k : Subring K) (f : Fin n → K) (d : ℕ) (s : Set (Finset (Fin n))) :
    Set (Finset (Fin n) → K) :=
  {x | ∀ I, (I ∈ s → x I ∈ Submodule.span k (degreeFractions f I d)) ∧ (I ∉ s → x I = 0)}

variable {k A : Subring K} {f : Fin n → K} {d : ℕ}

private lemma mem_span_cochains (hk : k ≤ A) {s : Set (Finset (Fin n))}
    {w : Finset (Fin n) → K} : w ∈ Submodule.span A (cochains k f d s) ↔
      ∀ I, (I ∈ s → w I ∈ Submodule.span A (degreeFractions f I d)) ∧ (I ∉ s → w I = 0) := by
  classical
  constructor
  · intro hw I
    induction hw using Submodule.span_induction with
    | mem w hw =>
      refine ⟨fun hI => ?_, (hw I).2⟩
      rw [← span_span_of_le hk]
      exact Submodule.subset_span ((hw I).1 hI)
    | zero => exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
    | add a b _ _ ha hb =>
      exact ⟨fun hI => Submodule.add_mem _ (ha.1 hI) (hb.1 hI), fun hI => by
        rw [Pi.add_apply, ha.2 hI, hb.2 hI, add_zero]⟩
    | smul r a _ ha =>
      exact ⟨fun hI => Submodule.smul_mem _ r (ha.1 hI), fun hI => by
        rw [Pi.smul_apply, ha.2 hI, smul_zero]⟩
  · intro h
    have h1 : w = ∑ I, Pi.single I (w I) := by
      funext I
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem I (Finset.mem_univ I), Pi.single_eq_same]
      intro J _ hJ
      rw [Pi.single_eq_of_ne (Ne.symm hJ)]
    rw [h1]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I ∈ s
    · have h2 := (h I).1 hI
      generalize w I = z at h2
      induction h2 using Submodule.span_induction with
      | mem z hz =>
        refine Submodule.subset_span fun J => ?_
        by_cases hJ : J = I
        · subst hJ
          rw [Pi.single_eq_same]
          exact ⟨fun _ => Submodule.subset_span hz, fun h => absurd hI h⟩
        · rw [Pi.single_eq_of_ne hJ]
          exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
      | zero => rw [Pi.single_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [Pi.single_smul]; exact Submodule.smul_mem _ r ha
    · rw [(h I).2 hI, Pi.single_zero]
      exact Submodule.zero_mem _

/-- Exactness, in the degree `d`, of the alternating complex of the combinations of fractions with
coefficients in the subring `A`. -/
private def ExactAt (A : Subring K) (f : Fin n → K) (d : ℕ) : Prop :=
  ∀ x : Finset (Fin n) → K, (∀ I, x I ∈ Submodule.span A (degreeFractions f I d)) →
    alternatingDiff (1 : Fin n → K) x = 0 →
      ∃ y : Finset (Fin n) → K, (∀ I, y I ∈ Submodule.span A (degreeFractions f I d)) ∧
        alternatingDiff (1 : Fin n → K) y = x

/-- The components of a family at the sets with `p` elements. -/
private def rst (p : ℕ) (y : Finset (Fin n) → K) : Finset (Fin n) → K :=
  fun I => if I.card = p then y I else 0

private lemma alternatingDiff_rst (p : ℕ) (y : Finset (Fin n) → K) :
    alternatingDiff (1 : Fin n → K) (rst p y) =
      rst (p + 1) (alternatingDiff (1 : Fin n → K) y) := by
  funext I
  rw [alternatingDiff_apply, rst]
  split_ifs with hI
  · rw [alternatingDiff_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [rst, ite_eq_left (by rw [Finset.card_erase_of_mem hi, hI]; rfl)]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [rst, ite_eq_right (fun h => hI (by rw [← Finset.card_erase_add_one hi, h])), smul_zero,
      smul_zero]

/-- The cochains with components at the sets with `p` elements. -/
private abbrev homCochains (k : Subring K) (f : Fin n → K) (d p : ℕ) :
    Set (Finset (Fin n) → K) :=
  cochains k f d (Finset.univ.filter fun I : Finset (Fin n) => I.card = p)

/-- The cocycles with components at the sets with `p` elements. -/
private def cocycles (k : Subring K) (f : Fin n → K) (d p : ℕ) :
    Set (Finset (Fin n) → K) :=
  {x | x ∈ homCochains k f d p ∧ alternatingDiff (1 : Fin n → K) x = 0}

private lemma rst_eq_self {p : ℕ} {x : Finset (Fin n) → K}
    (h : ∀ I, I.card ≠ p → x I = 0) : rst p x = x := by
  funext I
  rw [rst]
  split_ifs with hI
  · rfl
  · exact (h I hI).symm

private lemma mem_homCochains {p : ℕ} {x : Finset (Fin n) → K} :
    x ∈ homCochains k f d p ↔ ∀ I,
      (I.card = p → x I ∈ Submodule.span k (degreeFractions f I d)) ∧ (I.card ≠ p → x I = 0) := by
  simp [homCochains, cochains]

private lemma mem_span_homCochains (hk : k ≤ A) {p : ℕ} {w : Finset (Fin n) → K} :
    w ∈ Submodule.span A (homCochains k f d p) ↔ ∀ I,
      (I.card = p → w I ∈ Submodule.span A (degreeFractions f I d)) ∧ (I.card ≠ p → w I = 0) := by
  rw [mem_span_cochains hk]
  simp

private lemma mem_span_of_homogeneous {p : ℕ} {x : Finset (Fin n) → K}
    (h : ∀ I, (I.card = p → x I ∈ Submodule.span A (degreeFractions f I d)) ∧
      (I.card ≠ p → x I = 0)) (I : Finset (Fin n)) :
    x I ∈ Submodule.span A (degreeFractions f I d) := by
  by_cases hI : I.card = p
  · exact (h I).1 hI
  · rw [(h I).2 hI]; exact Submodule.zero_mem _

private lemma alternatingDiff_mem_span {x : Finset (Fin n) → K}
    (h : ∀ I, x I ∈ Submodule.span A (degreeFractions f I d)) (I : Finset (Fin n)) :
    alternatingDiff (1 : Fin n → K) x I ∈ Submodule.span A (degreeFractions f I d) := by
  rw [alternatingDiff_apply]
  refine Submodule.sum_mem _ fun i _ => (Submodule.span A _).toAddSubgroup.zsmul_mem ?_ _
  rw [Pi.one_apply, one_smul]
  exact Submodule.span_mono (degreeFractions_mono (Finset.erase_subset i I) d) (h _)

private lemma alternatingDiff_mem_cocycles {p : ℕ} {x : Finset (Fin n) → K}
    (hx : x ∈ homCochains k f d p) :
    alternatingDiff (1 : Fin n → K) x ∈ cocycles k f d (p + 1) := by
  rw [mem_homCochains] at hx
  refine ⟨mem_homCochains.2 fun I =>
    ⟨fun _ => alternatingDiff_mem_span (mem_span_of_homogeneous hx) I, fun hI => ?_⟩,
    alternatingDiff_alternatingDiff _ _⟩
  rw [← rst_eq_self fun I => (hx I).2, alternatingDiff_rst, rst, ite_eq_right hI]

private lemma image_alternatingDiff (hk : ExactAt k f d) (p : ℕ) :
    (alternatingDiff (1 : Fin n → K)) '' homCochains k f d p = cocycles k f d (p + 1) := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact alternatingDiff_mem_cocycles hx
  · obtain ⟨hx1, hx2⟩ := hx
    rw [mem_homCochains] at hx1
    obtain ⟨y, hy, rfl⟩ := hk x (mem_span_of_homogeneous hx1) hx2
    refine ⟨rst p y, mem_homCochains.2 fun I => ⟨fun hI => ?_, fun hI => ?_⟩, ?_⟩
    · rw [rst, ite_eq_left hI]; exact hy I
    · rw [rst, ite_eq_right hI]
    · rw [alternatingDiff_rst, rst_eq_self fun I => (hx1 I).2]

/-- The cocycle attached to an element of the field. -/
private def diag (n : ℕ) {K : Type*} [Field K] : K →ₗ[K] (Finset (Fin n) → K) :=
  (alternatingDiff (1 : Fin n → K)).comp (LinearMap.single K (fun _ : Finset (Fin n) => K) ∅)

private lemma diag_singleton (c : K) (i : Fin n) : diag n c {i} = c := by
  rw [diag, LinearMap.comp_apply, alternatingDiff_apply, Finset.sum_singleton]
  simp [faceSign, Finset.filter_singleton]

private lemma cocycles_one (hk : ExactAt k f d) :
    cocycles k f d 1 =
      (Submodule.span k (diag n '' powerProducts f d) : Set (Finset (Fin n) → K)) := by
  rw [← image_alternatingDiff hk 0]
  have h1 : homCochains k f d 0 = (LinearMap.single K (fun _ : Finset (Fin n) => K) ∅) ''
      (Submodule.span k (powerProducts f d)) := by
    ext x
    rw [mem_homCochains]
    constructor
    · intro hx
      refine ⟨x ∅, ?_, funext fun I => ?_⟩
      · rw [← degreeFractions_empty]; exact (hx ∅).1 rfl
      · by_cases hI : I = ∅
        · subst hI; simp
        · rw [(hx I).2 fun h => hI (Finset.card_eq_zero.1 h)]
          simp [Pi.single_eq_of_ne hI]
    · rintro ⟨c, hc, rfl⟩ I
      refine ⟨fun hI => ?_, fun hI => ?_⟩
      · rw [Finset.card_eq_zero.1 hI, degreeFractions_empty]
        simpa using hc
      · have : I ≠ ∅ := fun h => hI (by rw [h]; rfl)
        simp [Pi.single_eq_of_ne this]
  rw [h1, ← Set.image_comp]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    change diag n c ∈ _
    induction hc using Submodule.span_induction with
    | mem c hc => exact Submodule.subset_span ⟨c, hc, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      rw [Subring.smul_def, map_smul]
      exact Submodule.smul_mem _ r ha
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, Submodule.subset_span hc, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero (diag n)⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', Submodule.add_mem _ hc hc', map_add (diag n) c c'⟩
    | smul r a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      exact ⟨r • c, Submodule.smul_mem _ r hc, map_smul (diag n) (r : K) c⟩

end Algebra

section Acyclic

variable {X : Scheme.{u}} {ξ : X} {n : ℕ} {k : Subring (X.residueField ξ)}
  {f : Fin n → X.residueField ξ} {d : ℕ}

/-- **Dominating families.** For a subring `k` of the residue field at `ξ` and a finite family `f`
of its elements, the statement that the members of `f` are nonzero, that the elements of `k` are
values at `ξ` of functions on every open subset containing `ξ`, and that every subring generated by
`k` and the quotients `f l / f i` contains the values at `ξ` of the functions on some affine open
neighbourhood of `ξ`. -/
private structure IsDominating (k : Subring (X.residueField ξ)) (f : Fin n → X.residueField ξ) :
    Prop where
  ne_zero : ∀ i, f i ≠ 0
  le_valueSubring : ∀ (U : X.Opens) (h : ξ ∈ U), k ≤ valueSubring ξ U h
  exists_le : ∀ i, ∃ (U : X.Opens) (_ : IsAffineOpen U) (h : ξ ∈ U),
    valueSubring ξ U h ≤ chartSubring k f i

private lemma isAcyclicSpan_zero [X.IsSeparated] {W : Type u} [AddCommGroup W]
    [Module (X.residueField ξ) W] {E : Set W} (hE : ∀ w ∈ E, w = 0) (h0 : (0 : W) ∈ E) :
    IsAcyclicSpan ξ E := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξ, -⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top ξ) isOpen_univ
  refine isAcyclicSpan_of_stable hU hξ fun w hw => ?_
  have h1 : w = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw => exact hE w hw
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul r a _ ha => rw [ha, smul_zero]
  rwa [h1]

private lemma isAcyclicSpan_degreeFractions [X.IsSeparated] (h : IsDominating k f)
    {I : Finset (Fin n)} (hI : I.Nonempty) (d : ℕ) :
    IsAcyclicSpan ξ (Submodule.span k (degreeFractions f I d) : Set (X.residueField ξ)) := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨U, hU, hξ, hUi⟩ := h.exists_le i
  refine isAcyclicSpan_of_stable hU hξ fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem w hw => exact hw
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha => exact mul_mem_span_degreeFractions h.ne_zero hi (hUi r.2) ha

private lemma isAcyclicSpan_cochains [X.IsSeparated] (h : IsDominating k f) (d : ℕ)
    (s : Finset (Finset (Fin n))) (hs : ∀ I ∈ s, I.Nonempty) :
    IsAcyclicSpan ξ (cochains k f d s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine isAcyclicSpan_zero (fun w hw => funext fun I => (hw I).2 (by simp)) fun I => ?_
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  | insert J s hJ ih =>
    have hex : IsSpanExact (LinearMap.proj (R := X.residueField ξ)
        (φ := fun _ : Finset (Fin n) => X.residueField ξ) J)
        (cochains k f d s) (cochains k f d (insert J s : Finset _))
        (Submodule.span k (degreeFractions f J d) : Set (X.residueField ξ)) := by
      refine ⟨fun x hx I => ⟨fun hI => ?_, fun hI => ?_⟩, fun z hz => (hz J).2 (by simpa using hJ),
        ?_, fun x => ?_⟩
      · by_cases hIs : I ∈ s
        · exact (hx I).1 (by simpa using hIs)
        · rw [(hx I).2 (by simpa using hIs)]; exact Submodule.zero_mem _
      · exact (hx I).2 fun h => hI (by simp only [Finset.coe_insert]; exact Or.inr h)
      · ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hx J).1 (by simp)
        · intro hz
          refine ⟨Pi.single J z, fun I => ?_, by simp⟩
          by_cases hI : I = J
          · subst hI
            rw [Pi.single_eq_same]
            exact ⟨fun _ => hz, fun h => absurd (by simp) h⟩
          · rw [Pi.single_eq_of_ne hI]
            exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
      · obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
          (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
        refine ⟨U, hU, hx, fun hξ w hw hwJ => ?_⟩
        rw [mem_span_cochains (h.le_valueSubring U hξ)] at hw ⊢
        intro I
        refine ⟨fun hI => (hw I).1 (by simp only [Finset.coe_insert]; exact Or.inr hI),
          fun hI => ?_⟩
        by_cases hIJ : I = J
        · subst hIJ; exact hwJ
        · exact (hw I).2 (by simpa [hIJ] using hI)
    refine hex.isAcyclicSpan_mid (fun z hz e he I => ⟨fun hI => ?_, fun hI => ?_⟩)
      (ih fun I hI => hs I (Finset.mem_insert_of_mem hI))
      (isAcyclicSpan_degreeFractions h (hs J (Finset.mem_insert_self J s)) d)
    · exact Submodule.add_mem _ ((hex.subset hz I).1 hI) ((he I).1 hI)
    · rw [Pi.add_apply, (hex.subset hz I).2 hI, (he I).2 hI, add_zero]

private lemma isSpanExact_cocycles (h : IsDominating k f) (hk : ExactAt k f d)
    (hU : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ hξ : ξ ∈ U, ExactAt (valueSubring ξ U hξ) f d) (p : ℕ) :
    IsSpanExact (alternatingDiff (1 : Fin n → X.residueField ξ)) (cocycles k f d (p + 1))
      (homCochains k f d (p + 1)) (cocycles k f d (p + 1 + 1)) := by
  refine ⟨fun x hx => hx.1, fun x hx => hx.2, image_alternatingDiff hk _, fun x => ?_⟩
  obtain ⟨U, hUa, hx, hUe⟩ := hU x
  refine ⟨U, hUa, hx, fun hξ w hw hdw => ?_⟩
  rw [mem_span_homCochains (h.le_valueSubring U hξ)] at hw
  obtain ⟨y, hy, rfl⟩ := hUe hξ w (mem_span_of_homogeneous hw) hdw
  rw [← rst_eq_self fun I => (hw I).2, ← alternatingDiff_rst]
  have hy' : rst p y ∈ Submodule.span (valueSubring ξ U hξ) (homCochains k f d p) :=
    (mem_span_homCochains (h.le_valueSubring U hξ)).2 fun I =>
      ⟨fun hI => by rw [rst, ite_eq_left hI]; exact hy I,
        fun hI => by rw [rst, ite_eq_right hI]⟩
  exact Submodule.mapsTo_span
    (f := (alternatingDiff (1 : Fin n → X.residueField ξ)).restrictScalars (valueSubring ξ U hξ))
    (fun e he => alternatingDiff_mem_cocycles he) hy'

/-- **Acyclicity of the cocycles.** If the alternating complexes of fractions of degree `d` are
exact over `k` and over the values at `ξ` of the functions on the members of an affine open cover,
the module sheaves spanned by the cocycles of positive degree have no cohomology in positive
degrees, and the values at `ξ` of their global sections are cocycles of the same degree. -/
private theorem isAcyclicSpan_cocycles [X.IsSeparated] (h : IsDominating k f) (hk : ExactAt k f d)
    (hU : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ hξ : ξ ∈ U, ExactAt (valueSubring ξ U hξ) f d) :
    ∀ m p : ℕ, p + m = n → IsAcyclicSpan ξ (cocycles k f d (p + 1)) := by
  intro m
  induction m with
  | zero =>
    intro p hp
    refine isAcyclicSpan_zero (fun w hw => funext fun I => ?_) ?_
    · refine (mem_homCochains.1 hw.1 I).2 fun hI => ?_
      have h1 := Finset.card_le_univ I
      rw [Fintype.card_fin] at h1
      omega
    · exact ⟨mem_homCochains.2 fun I => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩, map_zero _⟩
  | succ m ih =>
    intro p hp
    refine (isSpanExact_cocycles h hk hU p).isAcyclicSpan_left (fun e he h0 => ⟨he, h0⟩)
      (isAcyclicSpan_cochains h d _ fun I hI => ?_) (ih (p + 1) (by omega))
    rw [Finset.mem_filter] at hI
    exact Finset.card_pos.1 (by omega)

/-- **An acyclic module sheaf.** Let `ξ` be a point of a separated noetherian scheme and `f` a
finite dominating family of elements of the residue field at `ξ` over a noetherian subring `k`. For
some `d`, the module sheaf spanned by the `k`-linear combinations of the cocycles attached to the
products of `d` members of the family has no higher cohomology, and the values at `ξ` of its global
sections are such combinations. -/
private theorem exists_isAcyclicSpan [X.IsSeparated] [IsNoetherian X] [IsNoetherianRing k]
    (h : IsDominating k f) : ∃ d : ℕ, IsAcyclicSpan ξ
      (Submodule.span k (diag n '' powerProducts f d) :
        Set (Finset (Fin n) → X.residueField ξ)) := by
  classical
  obtain ⟨d₀, hd₀⟩ := exists_alternatingDiff_eq k h.ne_zero
  have h1 : ∀ x : X, ∃ (U : X.Opens) (e : ℕ), IsAffineOpen U ∧ x ∈ U ∧
      ∀ hξ : ξ ∈ U, ∀ d, e ≤ d → ExactAt (valueSubring ξ U hξ) f d := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
    by_cases hξ : ξ ∈ U
    · have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      have : IsNoetherianRing (valueSubring ξ U hξ) :=
        isNoetherianRing_of_surjective _ _ (X.evaluation U ξ hξ).hom.rangeRestrict
          (X.evaluation U ξ hξ).hom.rangeRestrict_surjective
      obtain ⟨e, he⟩ := exists_alternatingDiff_eq (valueSubring ξ U hξ) h.ne_zero
      exact ⟨U, e, hU, hx, fun _ d hd x hx1 hx2 => he d hd x hx1 hx2⟩
    · exact ⟨U, 0, hU, hx, fun h => absurd h hξ⟩
  choose U e hU hx he using h1
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  refine ⟨max d₀ (t.sup e), ?_⟩
  have hk : ExactAt k f (max d₀ (t.sup e)) := fun x hx1 hx2 => hd₀ _ (le_max_left _ _) x hx1 hx2
  rw [← cocycles_one hk]
  refine isAcyclicSpan_cocycles h hk (fun x => ?_) n 0 (zero_add n)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨U y, hU y, hxy, fun hξ => he y hξ _ ((Finset.le_sup hy).trans (le_max_right _ _))⟩

end Acyclic

public section Proper

variable {X : Scheme.{u}}

private lemma top_le_preimage_top {Y Z : Scheme.{u}} (g : Y ⟶ Z) : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤ := le_top

private lemma specMap_appLE_top {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (e : (⊤ : (Spec B).Opens) ≤ Spec.map φ ⁻¹ᵁ ⊤) :
    (Spec.map φ).appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso A).hom ≫ φ := by
  rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- Evaluation at a point is the pullback of functions to the spectrum of the residue field. -/
private lemma fromSpecResidueField_appLE (ξ : X) {U : X.Opens} (h : ξ ∈ U)
    (e : (⊤ : (Spec (X.residueField ξ)).Opens) ≤ X.fromSpecResidueField ξ ⁻¹ᵁ U) :
    (X.fromSpecResidueField ξ).appLE U ⊤ e ≫ (Scheme.ΓSpecIso (X.residueField ξ)).hom =
      X.evaluation U ξ h := by
  have h1 : (⊤ : (Spec (X.presheaf.stalk ξ)).Opens) ≤ X.fromSpecStalk ξ ⁻¹ᵁ U := by
    have h2 : X.fromSpecStalk ξ (IsLocalRing.closedPoint (X.presheaf.stalk ξ)) ∈ U := by
      rw [Scheme.fromSpecStalk_closedPoint]; exact h
    exact (Scheme.preimage_eq_top_of_closedPoint_mem _ h2).ge
  have h3 : (X.fromSpecStalk ξ).appLE U ⊤ h1 =
      X.presheaf.germ U ξ h ≫ (Scheme.ΓSpecIso (X.presheaf.stalk ξ)).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app h, Category.assoc, Category.assoc,
      ← Functor.map_comp]
    have h4 : ∀ i : op (⊤ : (Spec (X.presheaf.stalk ξ)).Opens) ⟶ op ⊤,
        (Spec (X.presheaf.stalk ξ)).presheaf.map i = 𝟙 _ := fun i => by
      rw [Subsingleton.elim i (𝟙 _)]
      exact (Spec (X.presheaf.stalk ξ)).presheaf.map_id _
    exact (congrArg (fun g => _ ≫ _ ≫ g) (h4 _)).trans (by rw [Category.comp_id])
  have h5 : (X.fromSpecStalk ξ).appLE U ⊤ h1 ≫ (Spec.map (X.residue ξ)).appLE ⊤ ⊤
      (top_le_preimage_top _) =
      (X.fromSpecResidueField ξ).appLE U ⊤ e := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← h5, Category.assoc, specMap_appLE_top, h3, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

variable {𝕜 : Type u} [Field 𝕜] (f : X ⟶ Spec (.of 𝕜)) (ξ : X)

/-- The map from the base field to the residue field at a point. -/
private def baseHom : 𝕜 →+* X.residueField ξ :=
  ((Scheme.ΓSpecIso (.of 𝕜)).inv ≫ f.appTop ≫ X.evaluation ⊤ ξ trivial).hom

private lemma baseHom_mem_valueSubring (U : X.Opens) (h : ξ ∈ U) :
    (baseHom f ξ).range ≤ valueSubring ξ U h := by
  rintro _ ⟨a, rfl⟩
  exact valueSubring_mono ξ le_top h ⟨_, rfl⟩

private lemma fromSpecResidueField_comp :
    X.fromSpecResidueField ξ ≫ f = Spec.map (CommRingCat.ofHom (baseHom f ξ)) := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, ← Iso.cancel_iso_hom_right _ _ (Scheme.ΓSpecIso (X.residueField ξ)),
    Scheme.ΓSpecIso_naturality]
  have h1 := fromSpecResidueField_appLE ξ (U := ⊤) trivial le_top
  have h2 : (X.fromSpecResidueField ξ).appLE ⊤ ⊤ le_top = (X.fromSpecResidueField ξ).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [Category.assoc, ← h2, h1]
  change _ = (Scheme.ΓSpecIso (.of 𝕜)).hom ≫ (Scheme.ΓSpecIso (.of 𝕜)).inv ≫ _
  rw [Iso.hom_inv_id_assoc]

/-- **The valuative criterion for the values of functions.** Let `X` be proper over a field and `ξ`
a point of `X`. Every valuation subring of the residue field at `ξ` that contains the base field
contains, for every open cover of `X`, the values at `ξ` of the functions on some member of the
cover that contains `ξ`. -/
private theorem exists_valueSubring_le [IsProper f] {J : Type*} (U : J → X.Opens)
    (hU : ∀ x, ∃ j, x ∈ U j) (V : ValuationSubring (X.residueField ξ))
    (hV : (baseHom f ξ).range ≤ V.toSubring) :
    ∃ (j : J) (h : ξ ∈ U j), valueSubring ξ (U j) h ≤ V.toSubring := by
  let β : 𝕜 →+* V := (baseHom f ξ).codRestrict V.toSubring fun a => hV ⟨a, rfl⟩
  have hval : ValuativeCriterion.Existence f := by
    have h1 : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h1
    exact h1.1
  have w : X.fromSpecResidueField ξ ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap V (X.residueField ξ))) ≫
        Spec.map (CommRingCat.ofHom β) := by
    rw [fromSpecResidueField_comp, ← Spec.map_comp]
    rfl
  obtain ⟨l, hl⟩ : ∃ l : Spec (.of V) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap V (X.residueField ξ))) ≫ l =
        X.fromSpecResidueField ξ := by
    obtain ⟨l, hl, -⟩ := (hval { R := V, K := X.residueField ξ, commSq := ⟨w⟩, .. }).exists_lift
    exact ⟨l, hl⟩
  obtain ⟨j, hj⟩ := hU (l (IsLocalRing.closedPoint V))
  have htop : l ⁻¹ᵁ U j = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem l hj
  have hξ : ξ ∈ U j := by
    let s : Spec (X.residueField ξ) := IsLocalRing.closedPoint (X.residueField ξ)
    have h1 : X.fromSpecResidueField ξ s = ξ := Scheme.fromSpecResidueField_apply ξ _
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap V (X.residueField ξ))) s ∈ l ⁻¹ᵁ U j := by
      rw [htop]; trivial
    rw [← h1, ← hl]
    exact h2
  refine ⟨j, hξ, ?_⟩
  rintro _ ⟨r, rfl⟩
  have e1 : (⊤ : (Spec (X.residueField ξ)).Opens) ≤ X.fromSpecResidueField ξ ⁻¹ᵁ U j := by
    intro s _
    change X.fromSpecResidueField ξ s ∈ U j
    rw [Scheme.fromSpecResidueField_apply]
    exact hξ
  have h3 := fromSpecResidueField_appLE ξ hξ e1
  let v : V := (Scheme.ΓSpecIso (.of V)).hom (l.appLE (U j) ⊤ htop.ge r)
  have h4 : X.evaluation (U j) ξ hξ r = (v : X.residueField ξ) := by
    rw [← h3]
    have h5 : (X.fromSpecResidueField ξ).appLE (U j) ⊤ e1 =
        l.appLE (U j) ⊤ htop.ge ≫
          (Spec.map (CommRingCat.ofHom (algebraMap V (X.residueField ξ)))).appLE ⊤ ⊤
            (top_le_preimage_top _) := by
      have h6 : ∀ (g : Spec (X.residueField ξ) ⟶ X) (_ : g = X.fromSpecResidueField ξ)
          (e : (⊤ : (Spec (X.residueField ξ)).Opens) ≤ g ⁻¹ᵁ U j),
          (X.fromSpecResidueField ξ).appLE (U j) ⊤ e1 = g.appLE (U j) ⊤ e := by
        rintro _ rfl _; rfl
      exact (h6 _ hl (by rw [hl]; exact e1)).trans
        (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
    rw [h5, Category.assoc, specMap_appLE_top]
    rfl
  change X.evaluation (U j) ξ hξ r ∈ V.toSubring
  rw [h4]
  exact v.2

/-- The values at `ξ` of the functions on an affine open subset of a scheme locally of finite type
over a field form a finitely generated algebra. -/
private lemma exists_generators [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U)
    (h : ξ ∈ U) :
    ∃ S : Finset (X.residueField ξ), (∀ x ∈ S, x ∈ valueSubring ξ U h) ∧
      valueSubring ξ U h ≤ Subring.closure ((baseHom f ξ).range ∪ S) := by
  classical
  have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) hU le_top
  algebraize [(f.appLE ⊤ U le_top).hom]
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType Γ(Spec (.of 𝕜), ⊤) Γ(X, U)).out
  refine ⟨S.image (X.evaluation U ξ h), fun x hx => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    have hr : r ∈ Algebra.adjoin Γ(Spec (.of 𝕜), ⊤) (S : Set Γ(X, U)) := by rw [hS]; trivial
    change X.evaluation U ξ h r ∈ _
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      exact Subring.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr)))
    | algebraMap a =>
      refine Subring.subset_closure (Or.inl ⟨(Scheme.ΓSpecIso (.of 𝕜)).hom a, ?_⟩)
      have h2 : X.evaluation U ξ h (X.presheaf.map (homOfLE le_top).op (f.appTop a)) =
          X.evaluation ⊤ ξ trivial (f.appTop a) :=
        evaluation_res le_top h (f.appTop a)
      have h3 : baseHom f ξ ((Scheme.ΓSpecIso (.of 𝕜)).hom a) =
          X.evaluation ⊤ ξ trivial (f.appTop a) := by
        change ((Scheme.ΓSpecIso (.of 𝕜)).hom ≫ (Scheme.ΓSpecIso (.of 𝕜)).inv ≫ f.appTop ≫
          X.evaluation ⊤ ξ trivial) a = _
        rw [Iso.hom_inv_id_assoc]
        rfl
      exact h3.trans h2.symm
    | add a b _ _ ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Subring.mul_mem _ ha hb

/-- **Existence of dominating families.** For every point `ξ` of a scheme proper over a field, there
is a finite nonempty family of nonzero elements of the residue field at `ξ` that is dominating over
the base field. -/
private theorem exists_isDominating [IsProper f] : ∃ (n : ℕ) (g : Fin n → X.residueField ξ),
    0 < n ∧ IsDominating (baseHom f ξ).range g := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have h1 : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
    exact ⟨U, hU, hx⟩
  choose U hU hx using h1
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  let J := {x : t // ξ ∈ U x}
  choose S hS1 hS2 using fun j : J => exists_generators f ξ (hU j.1) j.2
  obtain ⟨n, g, hn, hg0, hg⟩ := exists_dominating_family (baseHom f ξ).range S fun V hV => by
    obtain ⟨j, hj, hjV⟩ := exists_valueSubring_le f ξ (fun x : t => U x) (fun x => by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact ⟨⟨y, hy⟩, hxy⟩) V hV
    exact ⟨⟨j, hj⟩, fun x hx => hjV (hS1 _ x hx)⟩
  refine ⟨n, g, hn, hg0, baseHom_mem_valueSubring f ξ, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hg i
  refine ⟨U j.1, hU _, j.2, (hS2 j).trans (Subring.closure_le.2 ?_)⟩
  rintro x (hx | hx)
  · exact le_chartSubring _ _ _ hx
  · exact hj x hx

private lemma finite_span {W : Type u} [AddCommGroup W] [Module (X.residueField ξ) W] {S : Set W}
    (hS : S.Finite) :
    @Module.Finite 𝕜 (Submodule.span (baseHom f ξ).range S) _ _
      (Module.compHom _ (baseHom f ξ).rangeRestrict) := by
  let _ : Module 𝕜 (Submodule.span (baseHom f ξ).range S) :=
    Module.compHom _ (baseHom f ξ).rangeRestrict
  have h1 : Module.Finite (baseHom f ξ).range (Submodule.span (baseHom f ξ).range S) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span hS)
  obtain ⟨T, hT⟩ := h1.fg_top
  refine ⟨⟨T, eq_top_iff.2 fun x _ => ?_⟩⟩
  have hx : x ∈ Submodule.span (baseHom f ξ).range
      (T : Set (Submodule.span (baseHom f ξ).range S)) := by rw [hT]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
  | smul r a _ ha =>
    obtain ⟨q, rfl⟩ := (baseHom f ξ).rangeRestrict_surjective r
    exact Submodule.smul_mem _ q (ha trivial)

/-- **Acyclic coherent module sheaves of rank one.** Let `f` be a proper morphism from a scheme `X`
to the spectrum of a field `𝕜`. For every point `ξ` of `X`, there is a coherent module sheaf `G` of
rank one on the closure of `ξ` whose cohomology vanishes in every positive degree and whose group of
global sections embeds into a finite-dimensional vector space over `𝕜`. -/
theorem exists_isRankOne_acyclic [IsProper f] : ∃ G : X.Modules, IsRankOne G ξ ∧
    (∀ m : ℕ, Subsingleton (CohomologyGroup G (m + 1))) ∧
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module 𝕜 V) (φ : Γ(G, ⊤) →+ V),
        Module.Finite 𝕜 V ∧ Function.Injective φ := by
  classical
  have h1 : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have h2 : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h3 : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have h4 : IsNoetherian X := {}
  obtain ⟨n, g, hn, hdom⟩ := exists_isDominating f ξ
  have hk : IsNoetherianRing (baseHom f ξ).range :=
    isNoetherianRing_of_surjective _ _ (baseHom f ξ).rangeRestrict
      (baseHom f ξ).rangeRestrict_surjective
  obtain ⟨d, hac⟩ := exists_isAcyclicSpan hdom
  let S : Set (Finset (Fin n) → X.residueField ξ) := diag n '' powerProducts g d
  have hS : S.Finite := (powerProducts_finite g d).image _
  let V : Submodule (baseHom f ξ).range (Finset (Fin n) → X.residueField ξ) :=
    Submodule.span (baseHom f ξ).range S
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 : g i₀ ^ d ≠ 0 := pow_ne_zero _ (hdom.ne_zero i₀)
  have hv₀ : diag n (g i₀ ^ d) ≠ 0 := fun h => h0 (by
    have h5 : diag n (g i₀ ^ d) {i₀} = 0 := congrFun h {i₀}
    rwa [diag_singleton] at h5)
  obtain ⟨φ, hφ⟩ := IsAcyclicSpan.exists_injective (E := V.toAddSubgroup) hac
  refine ⟨spanSheaf ξ (V : Set (Finset (Fin n) → X.residueField ξ)),
    isRankOne_spanSheaf _ hS (fun U h => span_span_of_le (hdom.le_valueSubring U h) S)
      ⟨_, self_pow_mem_powerProducts g i₀ d, rfl⟩ hv₀ ?_, hac.subsingleton, V, inferInstance,
    Module.compHom _ (baseHom f ξ).rangeRestrict, φ, finite_span f ξ hS, hφ⟩
  rintro _ ⟨m, -, rfl⟩
  refine ⟨m / g i₀ ^ d, ?_⟩
  rw [← map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

end Proper

end

end MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite
