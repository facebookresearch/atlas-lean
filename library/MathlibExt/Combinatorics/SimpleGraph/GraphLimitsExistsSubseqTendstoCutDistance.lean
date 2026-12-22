/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonCounting
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonSampling
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.WeakRegularity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactness of the graphon space

This module proves `exists_subseq_tendsto_cutDistance`: every sequence of graphons (in the sense
of `IsGraphon`) has a subsequence converging in the cut distance `cutDistance` to a graphon
(L. Lovász and B. Szegedy, *Szemerédi's lemma for the analyst*, Geom. Funct. Anal. 17 (2007);
C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós and K. Vesztergombi, *Convergent sequences of dense
graphs I*, Adv. Math. 219 (2008), Proposition 3.6).

The proof follows the martingale argument of Lovász and Szegedy, run on finite approximations.

* Each graphon `Wₙ` is within `1 / (n + 1)` in `L¹([0, 1]²)` of a weighted graph `wₙ` on the
  `Nₙ + 1` grid cells of `[0, 1]` (a continuous approximation, symmetrized, clamped to `[0, 1]`
  and sampled at the grid points).
* The nested weak regularity lemma for weighted graphs gives bit labellings of the grid cells:
  the partition by the first `bitLevel (k + 1)` bits is weakly `1 / (k + 1)`-regular.
* Along a subsequence the masses and edge masses of all cells converge. The limit masses define
  nested cells of `[0, 1]` by binary search and the limit averaged weights define step kernels;
  these form a bounded martingale, and its almost everywhere limit is the limit graphon `W`.
* Sorting the grid cells lexicographically by their bit labels is a measure-preserving
  rearrangement `τₙ` of `[0, 1]` that carries the partition average of `wₙ` to the step kernel
  of the masses of `wₙ`. Hence `δ_□(Wₙ, W) ≤ ‖Wₙ - W^{τₙ}‖_□` is at most the `L¹` error of the
  approximation, plus the weak regularity error, plus the `L¹` distance from the step kernel of
  `wₙ` to `W`. The last term is small since the step kernels of `wₙ` converge to those of the
  limit masses, and those converge to `W`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open StatMech.Probability (unitMeasure)
open Filter Topology

section Helpers

open MeasureTheory Set

section Grid

/-- The index of the cell of `x` among the `N + 1` cells of `[0, 1]` of equal length. -/
private noncomputable def gridIdx (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min ⌊((N : ℝ) + 1) * x⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma gridIdx_val (N : ℕ) (x : ℝ) :
    (gridIdx N x : ℕ) = min ⌊((N : ℝ) + 1) * x⌋₊ N := rfl

private lemma measurable_gridIdx (N : ℕ) : Measurable (gridIdx N) := by
  have h : Measurable fun x : ℝ => ⌊((N : ℝ) + 1) * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_from_nat (f := fun k : ℕ =>
    (⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1)))).comp h

private lemma gridIdx_bounds (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((gridIdx N x : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * x ∧
      ((N : ℝ) + 1) * x ≤ ((gridIdx N x : ℕ) : ℝ) + 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  rw [gridIdx_val]
  rcases le_total ⌊((N : ℝ) + 1) * x⌋₊ N with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hy, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right h]
    have h1 : (N : ℝ) ≤ ((N : ℝ) + 1) * x :=
      le_trans (by exact_mod_cast h) (Nat.floor_le hy)
    have h2 : ((N : ℝ) + 1) * x ≤ (N : ℝ) + 1 := by nlinarith [hx.2]
    exact ⟨h1, h2⟩

private lemma gridIdx_of_mem_Ico (N : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (gridIdx N x : ℕ) = ⌊((N : ℝ) + 1) * x⌋₊ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  have hlt : ((N : ℝ) + 1) * x < (N : ℝ) + 1 := mul_lt_of_lt_one_right hN hx.2
  have h := (Nat.floor_lt hy).2 (show ((N : ℝ) + 1) * x < ((N + 1 : ℕ) : ℝ) by push_cast; exact hlt)
  rw [gridIdx_val, min_eq_left (by omega)]

private lemma volume_gridIdx_le (N : ℕ) (i : Fin (N + 1)) :
    volume (gridIdx N ⁻¹' {i} ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc volume (gridIdx N ⁻¹' {i} ∩ Icc (0 : ℝ) 1)
      ≤ volume (Icc (((i : ℕ) : ℝ) / ((N : ℝ) + 1)) ((((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 1))) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨hxi, hx01⟩ := hx
        have hi : gridIdx N x = i := hxi
        have hb := gridIdx_bounds N hx01
        rw [hi] at hb
        constructor
        · rw [div_le_iff₀ hN]
          linarith [hb.1]
        · rw [le_div_iff₀ hN]
          linarith [hb.2]
    _ = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
        rw [Real.volume_Icc]
        congr 1
        ring

/-- **Cut norm of a grid step kernel.** Rectangle integrals of the step kernel of a weighted graph
on the grid cells are bounded by the cut norm of the weighted graph. -/
private lemma abs_setIntegral_grid_le {N : ℕ} (u : Sym2 (Fin (N + 1)) → ℝ) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, u s(gridIdx N z.1, gridIdx N z.2)| ≤ cutNorm u := by
  obtain ⟨⟨S, T⟩, hS, hT, hS1, hT1⟩ := q
  dsimp only
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfin : ∀ R : Set ℝ, R ⊆ Icc 0 1 → volume R ≠ ⊤ := fun R hR =>
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hR)
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (hfin S hS1)
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 (hfin T hT1)
  have hμ : (volume.restrict (S ×ˢ T) : Measure (ℝ × ℝ)) =
      (volume.restrict S).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hf : Measurable fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2) :=
    ((measurable_gridIdx N).comp measurable_fst).prodMk ((measurable_gridIdx N).comp measurable_snd)
  rw [hμ, integral_comp_fintype hf (fun ij : Fin (N + 1) × Fin (N + 1) => u s(ij.1, ij.2))]
  set a : Fin (N + 1) → ℝ := fun i => ((N : ℝ) + 1) * (volume.restrict S).real (gridIdx N ⁻¹' {i})
    with ha
  set b : Fin (N + 1) → ℝ := fun i => ((N : ℝ) + 1) * (volume.restrict T).real (gridIdx N ⁻¹' {i})
    with hb
  have hpre : ∀ ij : Fin (N + 1) × Fin (N + 1),
      (fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2)) ⁻¹' {ij} =
        (gridIdx N ⁻¹' {ij.1}) ×ˢ (gridIdx N ⁻¹' {ij.2}) := by
    intro ij
    ext z
    simp [Prod.ext_iff]
  have hsum : ∑ ij : Fin (N + 1) × Fin (N + 1),
      ((volume.restrict S).prod (volume.restrict T)).real
        ((fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2)) ⁻¹' {ij}) * u s(ij.1, ij.2) =
      (∑ i, ∑ j, a i * b j * u s(i, j)) / ((N : ℝ) + 1) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpre, measureReal_prod_prod, ha, hb]
    field_simp
  rw [hsum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2), cutNorm,
    Fintype.card_fin]
  have h01 : ∀ R : Set ℝ, R ⊆ Icc 0 1 → ∀ i, 0 ≤ ((N : ℝ) + 1) *
      (volume.restrict R).real (gridIdx N ⁻¹' {i}) ∧ ((N : ℝ) + 1) *
        (volume.restrict R).real (gridIdx N ⁻¹' {i}) ≤ 1 := by
    intro R hR1 i
    refine ⟨mul_nonneg hN.le measureReal_nonneg, ?_⟩
    rw [measureReal_restrict_apply (measurable_gridIdx N (measurableSet_singleton i))]
    have h2 : volume.real (gridIdx N ⁻¹' {i} ∩ R) ≤ 1 / ((N : ℝ) + 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (inter_subset_inter_right _ hR1)).trans (volume_gridIdx_le N i))
    calc ((N : ℝ) + 1) * volume.real (gridIdx N ⁻¹' {i} ∩ R) ≤
        ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by gcongr
      _ = 1 := by field_simp
  push_cast
  exact div_le_div_of_nonneg_right (abs_sum_sum_mul_le_cutMax a b (h01 S hS1) (h01 T hT1) u)
    (by positivity)

private lemma abs_sub_clamp_le {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - max 0 (min 1 t)| ≤ |x - t| := by
  rcases le_total t 0 with h | h
  · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, sub_zero, abs_of_nonneg hx.1,
      abs_of_nonneg (by linarith [hx.1])]
    linarith
  · rcases le_total t 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonpos (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hx.2])]
      linarith

private lemma unitI_prod_eq :
    unitMeasure.prod unitMeasure = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  rw [unitMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma integrable_of_abs_le {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ p, |f p| ≤ C) : Integrable f (unitMeasure.prod unitMeasure) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    exact hb p)

/-- **Grid approximation.** Every graphon is close in `L¹([0, 1]²)` to the step kernel of a
weighted graph on the grid cells with weights in `[0, 1]`. -/
private lemma exists_grid_approx {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Sym2 (Fin (N + 1)) → ℝ), (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitMeasure.prod unitMeasure) ≤ ε := by
  have hWb : ∀ p : ℝ × ℝ, |W p.1 p.2| ≤ 1 := fun p => by
    have := hW.2.2 p.1 p.2
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have hf : Integrable (fun p : ℝ × ℝ => W p.1 p.2) (unitMeasure.prod unitMeasure) :=
    integrable_of_abs_le hW.1 hWb
  obtain ⟨g, hgc, hgint, hgcont, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let pt : Fin (N + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / ((N : ℝ) + 1)
  let w : Sym2 (Fin (N + 1)) → ℝ := Sym2.lift ⟨fun i j =>
    max 0 (min 1 ((g (pt i, pt j) + g (pt j, pt i)) / 2)), fun i j => by
      dsimp only
      rw [add_comm]⟩
  refine ⟨N, w, fun z => ?_, ?_⟩
  · induction z using Sym2.ind with
    | _ i j => exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclose : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → dist x (pt (gridIdx N x)) < δ := by
    intro x hx
    have hb := gridIdx_bounds N hx
    have h1 : 0 ≤ x - pt (gridIdx N x) := by
      simp only [pt]
      rw [sub_nonneg, div_le_iff₀ hNpos]
      linarith [hb.1]
    have h2 : x - pt (gridIdx N x) ≤ 1 / ((N : ℝ) + 1) := by
      simp only [pt]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
      linarith [hb.2]
    rw [Real.dist_eq, abs_of_nonneg h1]
    linarith
  have hpt : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ≤
        (|W p.1 p.2 - g p| + |W p.2 p.1 - g p.swap|) / 2 + ε / 2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    set P : ℝ × ℝ := (pt (gridIdx N x), pt (gridIdx N y)) with hP
    have hd : dist (x, y) P < δ := by
      rw [Prod.dist_eq]
      exact max_lt (hclose hx) (hclose hy)
    have hd' : dist (y, x) P.swap < δ := by
      rw [Prod.dist_eq]
      exact max_lt (hclose hy) (hclose hx)
    have k2 := hgδ hd
    have k3 := hgδ hd'
    rw [Real.dist_eq] at k2 k3
    have hs : W y x = W x y := hW.2.1 y x
    have hwv : w s(gridIdx N x, gridIdx N y) = max 0 (min 1 ((g P + g P.swap) / 2)) := rfl
    rw [hwv]
    refine (abs_sub_clamp_le (hW.2.2 x y)).trans ?_
    simp only [Prod.swap_prod_mk] at k3 ⊢
    rw [hs]
    have a2 := abs_lt.1 k2
    have a3 := abs_lt.1 k3
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (W x y - g (x, y)), neg_abs_le (W x y - g (y, x))]
    · linarith [le_abs_self (W x y - g (x, y)), le_abs_self (W x y - g (y, x))]
  set F : ℝ × ℝ → ℝ := fun p => |W p.1 p.2 - g p| with hF
  have hFi : Integrable F (unitMeasure.prod unitMeasure) := (hf.sub hgi).abs
  have hFs : Integrable (fun p : ℝ × ℝ => F p.swap) (unitMeasure.prod unitMeasure) := hFi.swap
  have hswap : ∫ p, F p.swap ∂(unitMeasure.prod unitMeasure) =
      ∫ p, F p ∂(unitMeasure.prod unitMeasure) :=
    integral_prod_swap F
  have hgint' : ∫ p, F p ∂(unitMeasure.prod unitMeasure) ≤ ε / 2 := by
    simpa only [hF, Real.norm_eq_abs] using hgint
  calc ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitMeasure.prod unitMeasure)
      ≤ ∫ p, ((F p + F p.swap) / 2 + ε / 2) ∂(unitMeasure.prod unitMeasure) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (((hFi.add hFs).div_const 2).add (integrable_const _)) ?_
        rw [unitI_prod_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        exact hpt p hp
    _ = (∫ p, F p ∂(unitMeasure.prod unitMeasure) +
        ∫ p, F p.swap ∂(unitMeasure.prod unitMeasure)) / 2 + ε / 2 := by
        rw [integral_add (f := fun p => (F p + F p.swap) / 2) (g := fun _ => ε / 2)
          ((hFi.add hFs).div_const 2) (integrable_const _), integral_div,
          integral_add (f := F) (g := fun p => F p.swap) hFi hFs, integral_const]
        simp
    _ ≤ ε := by
        rw [hswap]
        linarith

end Grid

section Rank

/-- The strict lexicographic order on bit strings of length `j`, with `false < true`. -/
private def flt {j : ℕ} (t s : Fin j → Bool) : Prop :=
  ∃ i : Fin j, (∀ l : Fin j, l < i → t l = s l) ∧ t i = false ∧ s i = true

private instance flt.decidableRel {j : ℕ} : DecidableRel (@flt j) := fun t s => by
  unfold flt
  infer_instance

private lemma not_flt_zero (t s : Fin 0 → Bool) : ¬ flt t s := fun ⟨i, _⟩ => i.elim0

private lemma not_flt_self {j : ℕ} (t : Fin j → Bool) : ¬ flt t t := fun ⟨_, _, h1, h2⟩ => by
  rw [h1] at h2
  exact Bool.false_ne_true h2

private lemma flt_snoc {j : ℕ} (t s : Fin j → Bool) (c b : Bool) :
    flt (Fin.snoc t c : Fin (j + 1) → Bool) (Fin.snoc s b) ↔
      flt t s ∨ (t = s ∧ c = false ∧ b = true) := by
  constructor
  · rintro ⟨i, hagree, hti, hsi⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hti hsi
      refine Or.inr ⟨funext fun l => ?_, hti, hsi⟩
      simpa using hagree (Fin.castSucc l) (Fin.castSucc_lt_last l)
    | cast i =>
      simp only [Fin.snoc_castSucc] at hti hsi
      refine Or.inl ⟨i, fun l hl => ?_, hti, hsi⟩
      simpa using hagree (Fin.castSucc l) (Fin.castSucc_lt_castSucc_iff.2 hl)
  · rintro (⟨i, hagree, hti, hsi⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨Fin.castSucc i, fun l hl => ?_, by simpa using hti, by simpa using hsi⟩
      induction l using Fin.lastCases with
      | last => exact absurd hl (not_lt.2 (Fin.castSucc_lt_last i).le)
      | cast l => simpa using hagree l (Fin.castSucc_lt_castSucc_iff.1 hl)
    · refine ⟨Fin.last j, fun l hl => ?_, by simp, by simp⟩
      induction l using Fin.lastCases with
      | last => exact absurd hl (lt_irrefl _)
      | cast l => simp

variable {V : Type*} [Fintype V] [LinearOrder V] (β : V → ℕ → Bool)

/-- The sorting key of a vertex: its bit sequence in lexicographic order, ties broken by the order
of the vertices. -/
private noncomputable def key (v : V) : Lex (Lex (ℕ → Bool) × V) := toLex (toLex (β v), v)

/-- The rank of a vertex in the sorted order. -/
private noncomputable def rk (v : V) : ℕ := (Finset.univ.filter fun u => key β u < key β v).card

private lemma rk_lt_card (v : V) : rk β v < Fintype.card V :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ _, lt_irrefl _⟩)

private lemma rk_lt_rk {u v : V} (h : key β u < key β v) : rk β u < rk β v := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h
  · have := hsub (show u ∈ Finset.univ.filter fun x => key β x < key β v by simp [h])
    simp at this

private lemma rk_injective : Function.Injective (rk β) := by
  intro u v huv
  by_contra hne
  have hk : key β u ≠ key β v := fun h => hne (congrArg (fun x => (ofLex x).2) h)
  rcases lt_or_gt_of_ne hk with h | h
  · exact absurd huv (rk_lt_rk β h).ne
  · exact absurd huv (rk_lt_rk β h).ne'

omit [Fintype V] in
private lemma key_lt_of_flt {j : ℕ} {u v : V} (h : flt (bitPrefix β j u) (bitPrefix β j v)) :
    key β u < key β v := by
  obtain ⟨i, hagree, hu, hv⟩ := h
  have hlex : toLex (β u) < toLex (β v) := by
    refine ⟨(i : ℕ), fun l hl => ?_, ?_⟩
    · exact hagree ⟨l, lt_trans hl i.2⟩ (Fin.lt_def.2 hl)
    · change β u i < β v i
      have hu' : β u i = false := hu
      have hv' : β v i = true := hv
      rw [hu', hv']
      exact Bool.false_lt_true
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlex)

omit [Fintype V] in
private lemma flt_or_eq_of_key_lt {j : ℕ} {u v : V} (h : key β u < key β v) :
    flt (bitPrefix β j u) (bitPrefix β j v) ∨ bitPrefix β j u = bitPrefix β j v := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, -⟩
  · obtain ⟨i, hagree, hi⟩ := h
    by_cases hij : i < j
    · left
      have hb : β u i = false ∧ β v i = true := by
        have hi' : β u i < β v i := hi
        cases hu : β u i <;> cases hv : β v i <;> rw [hu, hv] at hi' <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd hi' (by decide)
      exact ⟨⟨i, hij⟩, fun l hl => hagree l (Fin.lt_def.1 hl), hb.1, hb.2⟩
    · right
      funext l
      exact hagree l (by omega)
  · right
    funext l
    have h' : β u = β v := toLex.injective h
    simp only [bitPrefix, h']

/-- **Sorted positions.** In the sorted order, the vertices whose first `j` bits are those of `v`
form a block preceded exactly by the vertices with lexicographically smaller first `j` bits. -/
private lemma rk_bounds {j : ℕ} (v : V) :
    (Finset.univ.filter fun u => flt (bitPrefix β j u) (bitPrefix β j v)).card ≤ rk β v ∧
      rk β v + 1 ≤ (Finset.univ.filter fun u => flt (bitPrefix β j u) (bitPrefix β j v)).card +
        (Finset.univ.filter fun u => bitPrefix β j u = bitPrefix β j v).card := by
  constructor
  · refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact key_lt_of_flt β hu
  · set A := Finset.univ.filter fun u => flt (bitPrefix β j u) (bitPrefix β j v)
    set B := Finset.univ.filter fun u => bitPrefix β j u = bitPrefix β j v
    have hsub : (Finset.univ.filter fun u => key β u < key β v) ⊆ A ∪ B.erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases flt_or_eq_of_key_lt β (j := j) hu with h | h
      · exact Finset.mem_union_left _ (by simp [A, h])
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨fun huv => ?_, by simp [B, h]⟩)
        subst huv
        exact lt_irrefl _ hu
    have hv : v ∈ B := by simp [B]
    have h1 : rk β v ≤ A.card + (B.erase v).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hv] at h1
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega

/-- **Left endpoints count the smaller blocks.** For the masses of a bit labelling, the left
endpoint of the cell of `s` is the proportion of vertices with lexicographically smaller first
bits. -/
private lemma leftEnd_cnt : ∀ (j : ℕ) (s : Fin j → Bool),
    binaryCellLeft (fun j s => labelCount (bitPrefix β j) s / (Fintype.card V : ℝ)) j s =
      ((Finset.univ.filter fun u => flt (bitPrefix β j u) s).card : ℝ) / Fintype.card V
  | 0, s => by simp [binaryCellLeft, not_flt_zero]
  | j + 1, s => by
    obtain ⟨s', b, rfl⟩ : ∃ s' b, s = Fin.snoc s' b :=
      ⟨Fin.init s, s (Fin.last j), (Fin.snoc_init_self s).symm⟩
    rw [binaryCellLeft_snoc, leftEnd_cnt j s']
    have hiff : ∀ u, flt (bitPrefix β (j + 1) u) (Fin.snoc s' b) ↔
        flt (bitPrefix β j u) s' ∨ (bitPrefix β j u = s' ∧ β u j = false ∧ b = true) := by
      intro u
      rw [bitPrefix_succ, flt_snoc]
    cases b
    · have hfilt : (Finset.univ.filter fun u => flt (bitPrefix β (j + 1) u) (Fin.snoc s' false)) =
          Finset.univ.filter fun u => flt (bitPrefix β j u) s' := by
        ext u
        simp [hiff u]
      simp [hfilt]
    · have hfilt : (Finset.univ.filter fun u => flt (bitPrefix β (j + 1) u) (Fin.snoc s' true)) =
          (Finset.univ.filter fun u => flt (bitPrefix β j u) s') ∪
            Finset.univ.filter fun u => bitPrefix β (j + 1) u = Fin.snoc s' false := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [hiff u, bitPrefix_succ, Fin.snoc_injective2.eq_iff]
        simp
      have hdisj : Disjoint (Finset.univ.filter fun u => flt (bitPrefix β j u) s')
          (Finset.univ.filter fun u => bitPrefix β (j + 1) u = Fin.snoc s' false) := by
        refine Finset.disjoint_filter.2 fun u _ h1 h2 => ?_
        rw [bitPrefix_succ, Fin.snoc_injective2.eq_iff] at h2
        rw [h2.1] at h1
        exact not_flt_self _ h1
      rw [hfilt, Finset.card_union_of_disjoint hdisj, labelCount_eq_card]
      simp only [↓reduceIte]
      push_cast
      ring

end Rank

section Shuffle

/-- The rearrangement of the grid cells by the sorted order of a bit labelling. -/
private noncomputable def rkE {N : ℕ} (β : Fin (N + 1) → ℕ → Bool) : Fin (N + 1) ≃ Fin (N + 1) :=
  Equiv.ofBijective (fun v => ⟨rk β v, by simpa using rk_lt_card β v⟩)
    (Finite.injective_iff_bijective.1 fun u v h =>
      rk_injective β (by simpa using congrArg Fin.val h))

/-- The piecewise translation of `[0, 1]` moving the `p`-th grid cell to the `e p`-th one. -/
private noncomputable def shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) (x : ℝ) : ℝ :=
  (((e (gridIdx N x) : ℕ) : ℝ) + Int.fract (((N : ℝ) + 1) * x)) / ((N : ℝ) + 1)

private lemma measurable_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    Measurable (shuffle N e) :=
  (((measurable_of_finite fun i : Fin (N + 1) => ((e i : ℕ) : ℝ)).comp
    (measurable_gridIdx N)).add
      (measurable_fract.comp (measurable_const.mul measurable_id))).div_const _

/-- **The rearrangement is measure preserving.** -/
private lemma measurePreserving_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    MeasurePreserving (shuffle N e) unitMeasure unitMeasure := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set I : Fin (N + 1) → Set ℝ := fun p =>
    Ico (((p : ℕ) : ℝ) / ((N : ℝ) + 1)) ((((p : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) with hI
  have hfloor : ∀ p x, x ∈ I p → ⌊((N : ℝ) + 1) * x⌋₊ = (p : ℕ) := by
    intro p x hx
    obtain ⟨h1, h2⟩ := hx
    rw [div_le_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    have h0 : 0 ≤ ((N : ℝ) + 1) * x := by
      have : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Nat.floor_eq_iff h0]
    constructor <;> linarith
  have hunion : (⋃ p, I p) = Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, h1, h2⟩
      refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
      rw [div_le_one hN]
      have : ((p : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have := p.2
        have : (p : ℕ) ≤ N := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      exact this
    · rintro ⟨h0, h1⟩
      have hy0 : 0 ≤ ((N : ℝ) + 1) * x := by positivity
      have hlt : ⌊((N : ℝ) + 1) * x⌋₊ < N + 1 :=
        (Nat.floor_lt hy0).2 (by push_cast; exact mul_lt_of_lt_one_right hN h1)
      refine ⟨⟨_, hlt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hN]
        have := Nat.floor_le hy0
        dsimp only
        linarith
      · rw [lt_div_iff₀ hN]
        have := Nat.lt_floor_add_one (((N : ℝ) + 1) * x)
        dsimp only
        linarith
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun x hp hq => hpq (Fin.ext ?_)
    rw [← hfloor p x hp, ← hfloor q x hq]
  have hmeas : ∀ p, MeasurableSet (I p) := fun p => measurableSet_Ico
  have hU : unitMeasure = volume.restrict (⋃ p, I p) := by
    rw [hunion]
    exact (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
  refine ⟨measurable_shuffle N e, ?_⟩
  rw [hU, Measure.restrict_iUnion hdisj hmeas,
    Measure.map_sum (measurable_shuffle N e).aemeasurable]
  have hpiece : ∀ p, Measure.map (shuffle N e) (volume.restrict (I p)) =
      volume.restrict (I (e p)) := by
    intro p
    set c : ℝ := (((e p : ℕ) : ℝ) - (p : ℕ)) / ((N : ℝ) + 1) with hc
    have hae : shuffle N e =ᵐ[volume.restrict (I p)] fun x => x + c := by
      filter_upwards [ae_restrict_mem (hmeas p)] with x hx
      have hx01 : x ∈ Ico (0 : ℝ) 1 := hunion ▸ mem_iUnion.2 ⟨p, hx⟩
      have hg : gridIdx N x = p := Fin.ext (by rw [gridIdx_of_mem_Ico N hx01, hfloor p x hx])
      have hfl : ⌊((N : ℝ) + 1) * x⌋ = (((p : ℕ) : ℤ)) := by
        have h0 : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx01.1
        rw [← Int.natCast_floor_eq_floor h0, hfloor p x hx]
      have hfr : Int.fract (((N : ℝ) + 1) * x) = ((N : ℝ) + 1) * x - ((p : ℕ) : ℝ) := by
        rw [← Int.self_sub_floor, hfl]
        push_cast
        ring
      simp only [shuffle, hg, hfr, hc]
      field_simp
      ring
    rw [Measure.map_congr hae]
    have hpre : (fun x => x + c) ⁻¹' I (e p) = I p := by
      ext x
      simp only [mem_preimage, hI, mem_Ico, hc]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h1
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h2
          linarith
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
    have := (measurePreserving_add_right volume c).restrict_preimage (hmeas (e p))
    rw [hpre] at this
    exact this.map_eq
  simp_rw [hpiece]
  exact Measure.sum_comp_equiv e (fun q => volume.restrict (I q))

/-- **Cells of the rearranged grid.** After the rearrangement by the sorted order, the binary
search cell of level `j` for the masses of the labelling is the label of the grid cell. -/
private lemma cellOf_shuffle (N : ℕ) (β : Fin (N + 1) → ℕ → Bool) (x : ℝ) (j : ℕ) :
    binaryCell (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) (shuffle N (rkE β) x) j =
      bitPrefix β j (gridIdx N x) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcardR : (Fintype.card (Fin (N + 1)) : ℝ) = (N : ℝ) + 1 := by simp
  have hm0 : ∀ j s, 0 ≤ (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) j s :=
    fun j s => div_nonneg (labelCount_nonneg _ _) hN.le
  have hm1 : ∀ s, (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) 0 s = 1 := fun s => by
    simp only [labelCount_bitPrefix_zero, hcardR]
    exact div_self hN.ne'
  have hm2 : ∀ j s, (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) j s =
      (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) (j + 1) (Fin.snoc s false) +
        (fun j s => labelCount (bitPrefix β j) s / ((N : ℝ) + 1)) (j + 1) (Fin.snoc s true) :=
      fun j s => by
    simp only [labelCount_bitPrefix_succ β j s, add_div]
  set v := gridIdx N x with hv
  have hr := rk_bounds β (j := j) v
  have hfr0 := Int.fract_nonneg (((N : ℝ) + 1) * x)
  have hfr1 := Int.fract_lt_one (((N : ℝ) + 1) * x)
  have hrN : rk β v + 1 ≤ N + 1 := by
    have := rk_lt_card β v
    simp only [Fintype.card_fin] at this
    omega
  have hval : ((rkE β v : Fin (N + 1)) : ℕ) = rk β v := rfl
  have hle := leftEnd_cnt β j (bitPrefix β j v)
  rw [hcardR] at hle
  have hτ : shuffle N (rkE β) x =
      ((rk β v : ℝ) + Int.fract (((N : ℝ) + 1) * x)) / ((N : ℝ) + 1) := by
    simp only [shuffle, ← hv, hval]
  have hrN' : (rk β v : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
  have h0 : 0 ≤ shuffle N (rkE β) x := by
    rw [hτ]
    positivity
  have h1 : shuffle N (rkE β) x < 1 := by
    rw [hτ, div_lt_one hN]
    linarith
  rw [binaryCell_eq_iff hm0 hm1 hm2 h0 h1 j (bitPrefix β j v), hle, hτ]
  rw [labelCount_eq_card]
  have hA : ((Finset.univ.filter fun u => flt (bitPrefix β j u) (bitPrefix β j v)).card : ℝ) ≤
      rk β v := by
    exact_mod_cast hr.1
  have hB : (rk β v : ℝ) + 1 ≤
      ((Finset.univ.filter fun u => flt (bitPrefix β j u) (bitPrefix β j v)).card : ℝ) +
      ((Finset.univ.filter fun u => bitPrefix β j u = bitPrefix β j v).card : ℝ) := by
    exact_mod_cast hr.2
  constructor
  · rw [div_le_div_iff_of_pos_right hN]
    linarith
  · rw [← add_div, div_lt_div_iff_of_pos_right hN]
    linarith

end Shuffle


section Continuity

private lemma tendsto_leftEnd {A : ℕ → ∀ j, (Fin j → Bool) → ℝ} {a : ∀ j, (Fin j → Bool) → ℝ}
    (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s))) :
    ∀ j s, Tendsto (fun n => binaryCellLeft (A n) j s) atTop (𝓝 (binaryCellLeft a j s))
  | 0, s => by
    simp only [binaryCellLeft]
    exact tendsto_const_nhds
  | j + 1, s => by
    simp only [binaryCellLeft]
    refine (tendsto_leftEnd hA j _).add ?_
    by_cases h : s (Fin.last j)
    · simp only [h, ↓reduceIte]
      exact hA _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact tendsto_const_nhds

private lemma eventually_cellOf_eq {A : ℕ → ∀ j, (Fin j → Bool) → ℝ}
    {a : ∀ j, (Fin j → Bool) → ℝ} (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s)))
    (hA0 : ∀ n j s, 0 ≤ A n j s) (hA1 : ∀ n s, A n 0 s = 1)
    (hA2 : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true))
    (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (j : ℕ) (hxe : ∀ s, x ≠ binaryCellLeft a j s) :
    0 < a j (binaryCell a x j) ∧ ∀ᶠ n in atTop, binaryCell (A n) x j = binaryCell a x j := by
  set s := binaryCell a x j
  have h := (binaryCell_eq_iff ha0 ha1 ha2 hx.1 hx.2 j s).1 rfl
  have h1 : binaryCellLeft a j s < x := lt_of_le_of_ne h.1 (hxe s).symm
  refine ⟨by linarith [h.2], ?_⟩
  have e1 : ∀ᶠ n in atTop, binaryCellLeft (A n) j s < x :=
    (tendsto_leftEnd hA j s).eventually (eventually_lt_nhds h1)
  have e2 : ∀ᶠ n in atTop, x < binaryCellLeft (A n) j s + A n j s :=
    ((tendsto_leftEnd hA j s).add (hA j s)).eventually (eventually_gt_nhds h.2)
  filter_upwards [e1, e2] with n h1 h2
  exact (binaryCell_eq_iff (hA0 n) (hA1 n) (hA2 n) hx.1 hx.2 j s).2 ⟨h1.le, h2⟩

/-- **Continuity of the step kernels in the masses.** If the masses and edge masses converge, the
step kernels of a fixed level converge in `L¹`. -/
private lemma tendsto_integral_abs_stepK_sub {A : ℕ → ∀ j, (Fin j → Bool) → ℝ}
    {E : ℕ → ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ} {a : ∀ j, (Fin j → Bool) → ℝ}
    {e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ}
    (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s)))
    (hE : ∀ j s s', Tendsto (fun n => E n j s s') atTop (𝓝 (e j s s')))
    (hA0 : ∀ n j s, 0 ≤ A n j s) (hA1 : ∀ n s, A n 0 s = 1)
    (hA2 : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true))
    (hEle : ∀ n j s s', 0 ≤ E n j s s' ∧ E n j s s' ≤ A n j s * A n j s')
    (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') (j : ℕ) :
    Tendsto (fun n => ∫ p, |binaryStepKernel (A n) (E n) j p - binaryStepKernel a e j p|
      ∂(unitMeasure.prod unitMeasure)) atTop (𝓝 0) := by
  set G : Set ℝ := {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ s, x ≠ binaryCellLeft a j s} with hGdef
  have hG : ∀ᵐ x ∂unitMeasure, x ∈ G := by
    have h1 : ∀ᵐ x ∂unitMeasure, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hc : (Set.range (binaryCellLeft a j) ∪ {1}).Countable :=
      (Set.countable_range _).union (Set.countable_singleton _)
    have h2 : ∀ᵐ x ∂unitMeasure, x ∉ Set.range (binaryCellLeft a j) ∪ {1} :=
      ae_restrict_of_ae (hc.ae_notMem volume)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [mem_union, mem_range, mem_singleton_iff, not_or, not_exists] at hx2
    exact ⟨⟨hx1.1, lt_of_le_of_ne hx1.2 hx2.2⟩, fun s h => hx2.1 s h.symm⟩
  have hGG : ∀ᵐ p ∂(unitMeasure.prod unitMeasure), p.1 ∈ G ∧ p.2 ∈ G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG,
      Measure.quasiMeasurePreserving_snd.ae hG] with p h1 h2
    exact ⟨h1, h2⟩
  have := tendsto_integral_of_dominated_convergence (μ := unitMeasure.prod unitMeasure)
    (fun _ => (1 : ℝ))
    (F := fun n p => |binaryStepKernel (A n) (E n) j p - binaryStepKernel a e j p|)
    (f := fun _ => 0)
    (fun n => (continuous_abs.measurable.comp
      ((measurable_binaryStepKernel (A n) (E n) j).sub
        (measurable_binaryStepKernel a e j))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun p => by
      have h1 := binaryStepKernel_mem (hEle n) j p
      have h2 := binaryStepKernel_mem hle j p
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (by
      filter_upwards [hGG] with p hp
      obtain ⟨hpos1, ev1⟩ := eventually_cellOf_eq hA hA0 hA1 hA2 ha0 ha1 ha2 hp.1.1 j hp.1.2
      obtain ⟨hpos2, ev2⟩ := eventually_cellOf_eq hA hA0 hA1 hA2 ha0 ha1 ha2 hp.2.1 j hp.2.2
      have hc : Tendsto
          (fun n => binaryStepWeight (A n) (E n) j (binaryCell a p.1 j) (binaryCell a p.2 j)) atTop
          (𝓝 (binaryStepKernel a e j p)) := by
        simp only [binaryStepWeight, binaryStepKernel, binaryCellPair]
        exact (hE j _ _).div ((hA j _).mul (hA j _)) (mul_pos hpos1 hpos2).ne'
      have hlim : Tendsto (fun n => binaryStepKernel (A n) (E n) j p) atTop
          (𝓝 (binaryStepKernel a e j p)) := by
        refine Tendsto.congr' ?_ hc
        filter_upwards [ev1, ev2] with n h1 h2
        simp only [binaryStepKernel, binaryCellPair, h1, h2]
      simpa using (hlim.sub_const (binaryStepKernel a e j p)).abs)
  simpa using this

end Continuity

section Estimate

private lemma abs_setIntegral_le_integral_abs {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitMeasure.prod unitMeasure)) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ p, |f p| ∂(unitMeasure.prod unitMeasure) := by
  rw [unitI_prod_eq] at hf ⊢
  calc |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ z in q.1.1 ×ˢ q.1.2, |f z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |f z| :=
        setIntegral_mono_set hf.abs (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall fun z hz => prod_mono q.2.2.2.1 q.2.2.2.2 hz)

private lemma integrableOn_cutPair {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitMeasure.prod unitMeasure))
    (q : CutPair) : IntegrableOn f (q.1.1 ×ˢ q.1.2) := by
  rw [unitI_prod_eq] at hf
  exact IntegrableOn.mono_set hf (prod_mono q.2.2.2.1 q.2.2.2.2)

/-- **The cut distance estimate.** If the partition average `P` of a grid approximation `w` of `W`
is carried by a measure-preserving rearrangement `τ` to a kernel `K`, then `δ_□(W, W')` is at most
the `L¹` error of the approximation, plus the cut norm of `w - P`, plus the `L¹` distance from `K`
to `W'`. -/
private lemma cutDistance_le {W W' : ℝ → ℝ → ℝ} (hW : IsGraphon W) (hW' : IsGraphon W') {N : ℕ}
    (w P : Sym2 (Fin (N + 1)) → ℝ) (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1)
    (hP : ∀ z, P z ∈ Icc (0 : ℝ) 1) {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (hK01 : ∀ p, K p ∈ Icc (0 : ℝ) 1) {τ : ℝ → ℝ} (hτ : MeasurePreserving τ unitMeasure unitMeasure)
    (hPK : ∀ x y, P s(gridIdx N x, gridIdx N y) = K (τ x, τ y)) :
    cutDistance W W' ≤
      ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitMeasure.prod unitMeasure) +
      cutNorm (w - P) + ∫ p, |K p - W' p.1 p.2| ∂(unitMeasure.prod unitMeasure) := by
  have hne : Nonempty CutPair :=
    ⟨⟨(∅, ∅), MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _⟩⟩
  have hnn : ∀ f : ℝ → ℝ → ℝ, 0 ≤ graphonCutNorm f := fun f =>
    Real.iSup_nonneg fun _ => abs_nonneg _
  let φ₀ : UnitIntervalMP := ⟨id, MeasurePreserving.id _⟩
  let φ₁ : UnitIntervalMP := ⟨τ, hτ⟩
  refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hnn _⟩ (φ₀, φ₁)).trans ?_
  refine ciSup_le fun q => ?_
  have hg : Measurable fun p : ℝ × ℝ => (gridIdx N p.1, gridIdx N p.2) :=
    ((measurable_gridIdx N).comp measurable_fst).prodMk ((measurable_gridIdx N).comp measurable_snd)
  have hττ : MeasurePreserving (Prod.map τ τ) (unitMeasure.prod unitMeasure)
      (unitMeasure.prod unitMeasure) := hτ.prod hτ
  set f1 : ℝ × ℝ → ℝ := fun p => W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2) with hf1
  set f2 : ℝ × ℝ → ℝ := fun p => (w - P) s(gridIdx N p.1, gridIdx N p.2) with hf2
  set f3 : ℝ × ℝ → ℝ := fun p => K (τ p.1, τ p.2) - W' (τ p.1) (τ p.2) with hf3
  have m1 : Measurable f1 := hW.1.sub
    ((measurable_of_finite fun ij : Fin (N + 1) × Fin (N + 1) => w s(ij.1, ij.2)).comp hg)
  have m2 : Measurable f2 :=
    (measurable_of_finite fun ij : Fin (N + 1) × Fin (N + 1) => (w - P) s(ij.1, ij.2)).comp hg
  have m3 : Measurable f3 :=
    (hK.comp hττ.measurable).sub (hW'.1.comp hττ.measurable)
  have b1 : ∀ p, |f1 p| ≤ 1 := fun p => by
    have h1 := hW.2.2 p.1 p.2
    have h2 := hw s(gridIdx N p.1, gridIdx N p.2)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have b2 : ∀ p, |f2 p| ≤ 1 := fun p => by
    have h1 := hw s(gridIdx N p.1, gridIdx N p.2)
    have h2 := hP s(gridIdx N p.1, gridIdx N p.2)
    simp only [hf2, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have b3 : ∀ p, |f3 p| ≤ 1 := fun p => by
    have h1 := hK01 (τ p.1, τ p.2)
    have h2 := hW'.2.2 (τ p.1) (τ p.2)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have i1 := integrable_of_abs_le m1 b1
  have i2 := integrable_of_abs_le m2 b2
  have i3 := integrable_of_abs_le m3 b3
  have hsplit : (fun z : ℝ × ℝ => W (φ₀.1 z.1) (φ₀.1 z.2) - W' (φ₁.1 z.1) (φ₁.1 z.2)) =
      fun z => f1 z + f2 z + f3 z := by
    funext z
    simp only [φ₀, φ₁, id, hf1, hf2, hf3, Pi.sub_apply, ← hPK]
    ring
  change |∫ z in q.1.1 ×ˢ q.1.2, W (φ₀.1 z.1) (φ₀.1 z.2) - W' (φ₁.1 z.1) (φ₁.1 z.2)| ≤ _
  rw [hsplit, integral_add (f := fun z => f1 z + f2 z) (g := f3)
    ((integrableOn_cutPair i1 q).add (integrableOn_cutPair i2 q)) (integrableOn_cutPair i3 q),
    integral_add (f := f1) (g := f2) (integrableOn_cutPair i1 q) (integrableOn_cutPair i2 q)]
  have c1 := abs_setIntegral_le_integral_abs i1 q
  have c2 := abs_setIntegral_grid_le (w - P) q
  have c3 := abs_setIntegral_le_integral_abs i3 q
  have e3 : ∫ p, |K p - W' p.1 p.2| ∂(unitMeasure.prod unitMeasure) =
      ∫ p, |f3 p| ∂(unitMeasure.prod unitMeasure) := by
    conv_lhs => rw [← hττ.map_eq]
    exact integral_map hττ.measurable.aemeasurable
      ((continuous_abs.measurable.comp (hK.sub hW'.1)).aestronglyMeasurable)
  set x1 := ∫ z in q.1.1 ×ˢ q.1.2, f1 z
  set x2 := ∫ z in q.1.1 ×ˢ q.1.2, f2 z
  set x3 := ∫ z in q.1.1 ×ˢ q.1.2, f3 z
  rw [e3]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3]
  · linarith [le_abs_self x1, le_abs_self x2, le_abs_self x3]

end Estimate

/-- **Compactness, in sequential form.** -/
private lemma exists_subseq_tendsto_cutDistance_aux (W : ℕ → ℝ → ℝ → ℝ)
    (hW : ∀ n, IsGraphon (W n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W' : ℝ → ℝ → ℝ, IsGraphon W' ∧
      Tendsto (fun n => cutDistance (W (φ n)) W') atTop (𝓝 0) := by
  -- grid approximations and their nested weakly regular bit labellings
  have hgrid : ∀ n : ℕ, ∃ (N : ℕ) (w : Sym2 (Fin (N + 1)) → ℝ), (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      ∫ p, |W n p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitMeasure.prod unitMeasure) ≤
        1 / ((n : ℝ) + 1) :=
    fun n => exists_grid_approx (hW n) (by positivity)
  choose N w hw01 hwapprox using hgrid
  have hcard : ∀ n, 0 < Fintype.card (Fin (N n + 1)) := fun n => by simp
  choose β hβ using fun n => exists_cutNorm_sub_partitionAverage_bitPrefix_le (hcard n) (w n)
      (hw01 n)
  -- masses and edge masses of the cells
  set A : ℕ → ∀ j, (Fin j → Bool) → ℝ :=
    fun n j s => labelCount (bitPrefix (β n) j) s / ((N n : ℝ) + 1) with hA_def
  set E : ℕ → ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ := fun n j s s' =>
    labelWeight (bitPrefix (β n) j) (w n) s s' / ((N n : ℝ) + 1) ^ 2 with hE_def
  have hNpos : ∀ n, (0 : ℝ) < (N n : ℝ) + 1 := fun n => by positivity
  have hcardR : ∀ n, (Fintype.card (Fin (N n + 1)) : ℝ) = (N n : ℝ) + 1 := fun n => by simp
  have hA01 : ∀ n j s, A n j s ∈ Icc (0 : ℝ) 1 := fun n j s => by
    refine ⟨div_nonneg (labelCount_nonneg _ _) (hNpos n).le, (div_le_one (hNpos n)).2 ?_⟩
    have := labelCount_le_card (bitPrefix (β n) j) s
    rw [hcardR] at this
    exact this
  have hEle : ∀ n j s s', 0 ≤ E n j s s' ∧ E n j s s' ≤ A n j s * A n j s' := fun n j s s' => by
    refine ⟨div_nonneg (labelWeight_nonneg _ (fun z => (hw01 n z).1) _ _) (by positivity), ?_⟩
    have h := labelWeight_le (bitPrefix (β n) j) (fun z => (hw01 n z).2) s s'
    simp only [hA_def, hE_def]
    rw [div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hA0n : ∀ n j s, 0 ≤ A n j s := fun n j s => (hA01 n j s).1
  have hA1n : ∀ n s, A n 0 s = 1 := fun n s => by
    simp only [hA_def, labelCount_bitPrefix_zero, hcardR]
    exact div_self (hNpos n).ne'
  have hA2n : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true) :=
    fun n j s => by simp only [hA_def, labelCount_bitPrefix_succ (β n) j s, add_div]
  -- a subsequence along which all masses and edge masses converge
  obtain ⟨ψ, hψ, a, e, hAa, hEe⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (a : ∀ j, (Fin j → Bool) → ℝ) (e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ),
        (∀ j s, Tendsto (fun n => A (ψ n) j s) atTop (𝓝 (a j s))) ∧
        (∀ j s s', Tendsto (fun n => E (ψ n) j s s') atTop (𝓝 (e j s s'))) := by
    let X : ℕ → (Bool × Σ j : ℕ, (Fin j → Bool) × (Fin j → Bool)) → ℝ := fun n i =>
      if i.1 then A n i.2.1 i.2.2.1 else E n i.2.1 i.2.2.1 i.2.2.2
    have hX : ∀ n, X n ∈ Set.univ.pi fun _ => Icc (0 : ℝ) 1 := by
      intro n i _
      by_cases h : i.1
      · simp only [X, h, ↓reduceIte]
        exact hA01 n _ _
      · simp only [X, h, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h0, h1⟩ := hEle n i.2.1 i.2.2.1 i.2.2.2
        have hx := hA01 n i.2.1 i.2.2.1
        have hy := hA01 n i.2.1 i.2.2.2
        exact ⟨h0, h1.trans ((mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (one_mul 1).le)⟩
    obtain ⟨x, -, ψ, hψ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hX
    have hcoord := tendsto_pi_nhds.1 hlim
    exact ⟨ψ, hψ, fun j s => x (true, ⟨j, s, s⟩), fun j s s' => x (false, ⟨j, s, s'⟩),
      fun j s => hcoord (true, ⟨j, s, s⟩), fun j s s' => hcoord (false, ⟨j, s, s'⟩)⟩
  -- the limits form a mass system with additive edge masses
  have ha0 : ∀ j s, 0 ≤ a j s := fun j s => ge_of_tendsto' (hAa j s) fun n => (hA01 _ j s).1
  have ha1 : ∀ s, a 0 s = 1 := fun s => by
    refine tendsto_nhds_unique (hAa 0 s) ?_
    simp only [hA1n]
    exact tendsto_const_nhds
  have ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true) := by
    intro j s
    refine tendsto_nhds_unique (hAa j s) ?_
    have : ∀ n, A (ψ n) j s = A (ψ n) (j + 1) (Fin.snoc s false) +
        A (ψ n) (j + 1) (Fin.snoc s true) := fun n => hA2n (ψ n) j s
    simp only [this]
    exact (hAa _ _).add (hAa _ _)
  have hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s' := fun j s s' =>
    ⟨ge_of_tendsto' (hEe j s s') fun n => (hEle _ j s s').1,
      le_of_tendsto_of_tendsto' (hEe j s s') ((hAa j s).mul (hAa j s'))
        fun n => (hEle _ j s s').2⟩
  have hsymm : ∀ j s s', e j s s' = e j s' s := fun j s s' => by
    refine tendsto_nhds_unique (hEe j s s') ?_
    have : ∀ n, E (ψ n) j s s' = E (ψ n) j s' s := fun n => by
      simp only [hE_def, labelWeight_comm]
    simp only [this]
    exact hEe j s' s
  have hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (Fin.take _ h q.1, Fin.take _ h q.2) = r), e j q.1 q.2 := by
    intro i j h r
    refine tendsto_nhds_unique (hEe i r.1 r.2) ?_
    have : ∀ n, E (ψ n) i r.1 r.2 = ∑ q ∈ Finset.univ.filter
        (fun q : (Fin j → Bool) × (Fin j → Bool) => (Fin.take _ h q.1, Fin.take _ h q.2) = r),
          E (ψ n) j q.1 q.2 := fun n => by
      simp only [hE_def]
      rw [← Finset.sum_div, ← take_comp_bitPrefix (β (ψ n)) h, labelWeight_comp, Prod.mk.eta]
    simp only [this]
    exact tendsto_finsetSum _ fun q _ => hEe j q.1 q.2
  have hcell := unitMeasure_real_binaryCell ha0 ha1 ha2
  -- the limit graphon
  set W' : ℝ → ℝ → ℝ := fun x y => binaryLimitKernel a e (x, y) with hW'_def
  have hW' : IsGraphon W' :=
    ⟨measurable_binaryLimitKernel a e, fun x y => binaryLimitKernel_swap hsymm x y,
        fun x y => binaryLimitKernel_mem a e (x, y)⟩
  refine ⟨ψ, hψ, W', hW', ?_⟩
  -- the estimate for a single graphon and a single level
  have hbound : ∀ n k₀ : ℕ, cutDistance (W n) W' ≤ 1 / ((n : ℝ) + 1) + 1 / ((k₀ : ℝ) + 1) +
      ∫ p, |binaryStepKernel (A n) (E n) (bitLevel (k₀ + 1)) p - binaryLimitKernel a e p|
        ∂(unitMeasure.prod unitMeasure) := by
    intro n k₀
    set j := bitLevel (k₀ + 1) with hj
    set P := partitionAverage (labelPartition (bitPrefix (β n) j)) (w n) with hP
    have hPK : ∀ x y, P s(gridIdx (N n) x, gridIdx (N n) y) =
        binaryStepKernel (A n) (E n) j
          (shuffle (N n) (rkE (β n)) x, shuffle (N n) (rkE (β n)) y) := by
      intro x y
      simp only [binaryStepKernel, binaryCellPair, binaryStepWeight]
      rw [cellOf_shuffle, cellOf_shuffle, hP, partitionAverage_labelPartition]
      simp only [hA_def, hE_def]
      have hN0 : (N n : ℝ) + 1 ≠ 0 := (hNpos n).ne'
      rw [div_mul_div_comm, ← sq, div_div_div_cancel_right₀ (pow_ne_zero 2 hN0)]
    have h := cutDistance_le (hW n) hW' (w n) P (hw01 n)
      (fun z => partitionAverage_mem _ (hw01 n) z)
      (measurable_binaryStepKernel (A n) (E n) j) (binaryStepKernel_mem (hEle n) j)
      (measurePreserving_shuffle (N n) (rkE (β n))) hPK
    have h2 := hβ n k₀
    have h3 := hwapprox n
    have hWW : ∫ p, |binaryStepKernel (A n) (E n) j p - W' p.1 p.2|
        ∂(unitMeasure.prod unitMeasure) =
        ∫ p, |binaryStepKernel (A n) (E n) j p - binaryLimitKernel a e p|
          ∂(unitMeasure.prod unitMeasure) := rfl
    linarith
  -- let the level, then the index, tend to infinity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hlev : Tendsto (fun k₀ : ℕ => ∫ p, |binaryStepKernel a e (bitLevel (k₀ + 1)) p -
      binaryLimitKernel a e p|
      ∂(unitMeasure.prod unitMeasure)) atTop (𝓝 0) :=
    (tendsto_integral_abs_binaryStepKernel_sub hcell hres hle).comp
      (bitLevel_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk1, hk2⟩ := ((hlev.eventually (eventually_lt_nhds hδ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ))).exists
  set j := bitLevel (k₀ + 1) with hj
  have hcont := tendsto_integral_abs_stepK_sub (A := fun n => A (ψ n)) (E := fun n => E (ψ n))
    hAa hEe (fun n => hA0n (ψ n)) (fun n => hA1n (ψ n)) (fun n => hA2n (ψ n))
    (fun n => hEle (ψ n)) ha0 ha1 ha2 hle j
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hcont.eventually (eventually_lt_nhds hδ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)))
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨hn1, hn2⟩ := hM n hn
  have hψn : 1 / ((ψ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hψ.id_le n) 1)
  have hb := hbound (ψ n) k₀
  have m1 : Measurable fun p =>
      |binaryStepKernel (A (ψ n)) (E (ψ n)) j p - binaryStepKernel a e j p| :=
    continuous_abs.measurable.comp
      ((measurable_binaryStepKernel _ _ j).sub (measurable_binaryStepKernel a e j))
  have m2 : Measurable fun p => |binaryStepKernel a e j p - binaryLimitKernel a e p| :=
    continuous_abs.measurable.comp
      ((measurable_binaryStepKernel a e j).sub (measurable_binaryLimitKernel a e))
  have m0 : Measurable fun p =>
      |binaryStepKernel (A (ψ n)) (E (ψ n)) j p - binaryLimitKernel a e p| :=
    continuous_abs.measurable.comp
      ((measurable_binaryStepKernel _ _ j).sub (measurable_binaryLimitKernel a e))
  have bnd : ∀ {f g : ℝ × ℝ → ℝ}, (∀ p, f p ∈ Icc (0 : ℝ) 1) → (∀ p, g p ∈ Icc (0 : ℝ) 1) →
      ∀ p, |(fun p => |f p - g p|) p| ≤ 1 := fun hf hg p => by
    have h1 := hf p
    have h2 := hg p
    rw [abs_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have i1 := integrable_of_abs_le m1
    (bnd (binaryStepKernel_mem (hEle (ψ n)) j) (binaryStepKernel_mem hle j))
  have i2 := integrable_of_abs_le m2 (bnd (binaryStepKernel_mem hle j) (binaryLimitKernel_mem a e))
  have i0 := integrable_of_abs_le m0
    (bnd (binaryStepKernel_mem (hEle (ψ n)) j) (binaryLimitKernel_mem a e))
  have htri : ∫ p, |binaryStepKernel (A (ψ n)) (E (ψ n)) j p - binaryLimitKernel a e p|
        ∂(unitMeasure.prod unitMeasure) ≤
      ∫ p, |binaryStepKernel (A (ψ n)) (E (ψ n)) j p - binaryStepKernel a e j p|
          ∂(unitMeasure.prod unitMeasure) +
        ∫ p, |binaryStepKernel a e j p - binaryLimitKernel a e p|
          ∂(unitMeasure.prod unitMeasure) := by
    rw [← integral_add i1 i2]
    exact integral_mono i0 (i1.add i2) fun p => abs_sub_le _ _ _
  have hnn : 0 ≤ cutDistance (W (ψ n)) W' :=
    Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end Helpers

/-- **Compactness of the graphon space.** Every sequence of graphons has a subsequence converging
in the cut distance to a graphon: after identifying graphons at cut distance `0`, the space of
`[0, 1]`-valued graphons with `δ_□` is compact (Lovász and Szegedy, *Szemerédi's lemma for the
analyst*, Geom. Funct. Anal. 17 (2007), as quoted in Borgs–Chayes–Lovász–Sós–Vesztergombi,
*Convergent sequences of dense graphs I* (2008), Proposition 3.6 with `I = [0, 1]`; stated here
in sequential form). -/
public theorem exists_subseq_tendsto_cutDistance (W : ℕ → ℝ → ℝ → ℝ)
    (hW : ∀ n, IsGraphon (W n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W' : ℝ → ℝ → ℝ, IsGraphon W' ∧
      Tendsto (fun n => cutDistance (W (φ n)) W') atTop (𝓝 0)
    := exists_subseq_tendsto_cutDistance_aux W hW

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
