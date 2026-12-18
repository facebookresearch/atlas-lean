/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Nat
import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalSetStrictGrowth


/-!
# Finite epoch saturation

Positive finite-epoch spectrum images have a least saturating epoch count.
The proof compresses positive combinations, realizes their selected intervals with
positive sizes, and uses strict growth for the lower bound.

## Main results

* `Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.finite_epoch_saturation`
  proves attainment with the bounds `⌈n/2⌉ ≤ κ ≤ 2n−1` for `n ≥ 2`.

The private helpers are
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.least_saturating_of_bounds`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.sparse_positive_combination`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.epoch_intervals_sum`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.chain_mem_coalSet`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.sparse_intervals_mem_coalSet`,
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.saturating_lower_bound`, and
`Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra.coalSet_saturating_upper_bound`.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–6, Theorem 8 and Appendix, Lemma 9.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS
open Finset

private theorem least_saturating_of_bounds {α : Type*} (F : ℕ → Set α)
    {lower upper : ℕ} (hu0 : 0 < upper)
    (hu : ∀ q, 0 < q → F q ⊆ F upper)
    (hl : ∀ l, 0 < l → (∀ q, 0 < q → F q ⊆ F l) → lower ≤ l) :
    ∃ κ : ℕ, IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → F q ⊆ F l} κ ∧
      lower ≤ κ ∧ κ ≤ upper := by
  classical
  let S := {l : ℕ | 0 < l ∧ ∀ q, 0 < q → F q ⊆ F l}
  have hs : S.Nonempty := ⟨upper, hu0, hu⟩
  have hleast := hs.isLeast_natFind
  exact ⟨Nat.find hs, hleast, hl _ hleast.1.1 hleast.1.2, hleast.2 ⟨hu0, hu⟩⟩

private theorem epoch_intervals_sum {q : ℕ} (hq : 0 < q) (h : PiecewiseHistory q)
    {a : ℕ} (ha : 0 < a) :
    ∑ j : Fin q, (1 / (a : ℝ) * (∏ r ∈ range j.val, epochFactor h r ^ a) *
      (1 - epochFactor h j.val ^ a)) = 1 / (a : ℝ) := by
  let p (j : ℕ) := ∏ r ∈ range j, epochFactor h r ^ a
  have hp : p q = 0 := by
    apply prod_eq_zero (mem_range.mpr (show q - 1 < q by omega))
    rw [epochFactor, ite_eq_right (by omega), zero_pow ha.ne']
  change (∑ j : Fin q, 1 / (a : ℝ) * p j.val * (1 - epochFactor h j.val ^ a)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / (a : ℝ) * p j *
    (1 - epochFactor h j ^ a)) q]
  have he (j : ℕ) : 1 / (a : ℝ) * p j * (1 - epochFactor h j ^ a) =
      1 / (a : ℝ) * (p j - p (j + 1)) := by
    dsimp [p]
    rw [prod_range_succ]
    ring
  change (∑ j ∈ range q, 1 / (a : ℝ) * p j * (1 - epochFactor h j ^ a)) = _
  rw [sum_congr rfl (fun j _ => he j), ← mul_sum, sum_range_sub', hp]
  simp [p]

private theorem saturating_lower_bound {n l : ℕ} (hn : 2 ≤ n) (hl : 0 < l)
    (hs : ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l) : (n + 1) / 2 ≤ l := by
  by_contra hlt
  have hg := coalSet_strict_growth hn hl (by omega : l < (n + 1) / 2)
  have hback : coalSet n (l + 1) ⊆ coalSet n l := by
    intro c hc
    obtain ⟨v, hv, he⟩ := hs (l + 1) (by omega) ⟨c, hc, rfl⟩
    exact (sfsMatrix_bijective n).1 he ▸ hv
  exact hg.ne (Set.Subset.antisymm hg.subset hback)

private theorem chain_mem_coalSet {n K : ℕ} (hK : 0 < K)
    (t : ℕ → ℝ) (ht0 : t 0 = 1) (htK : t K = 0)
    (htp : ∀ j < K, 0 < t j) (htlt : ∀ j < K, t (j + 1) < t j)
    {ι : Type} [Fintype ι] (L R : ι → ℕ)
    (hLR : ∀ i, L i < R i ∧ R i ≤ K)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (b : ℝ) (hb : 0 < b) :
    (fun i : Fin (n - 1) => b / (i.val + 2).choose 2 +
      ∑ j, w j / (i.val + 2).choose 2 *
        (t (L j) ^ (i.val + 2).choose 2 - t (R j) ^ (i.val + 2).choose 2)) ∈
      coalSet n K := by
  classical
  let x (j : ℕ) := t (j + 1) / t j
  let y (j : ℕ) := b + ∑ i, if L i ≤ j ∧ j < R i then w i else 0
  have hx : ∀ j, j + 1 < K → x j ∈ Set.Ioo 0 1 := by
    intro j hj
    exact ⟨div_pos (htp _ hj) (htp _ (by omega)),
      (div_lt_one (htp _ (by omega))).mpr (htlt _ (by omega))⟩
  have hl : x (K - 1) = 0 := by simp [x, Nat.sub_add_cancel hK, htK]
  have hy : ∀ j < K, 0 < y j := by
    intro j _
    exact add_pos_of_pos_of_nonneg hb (sum_nonneg fun i _ => by
      split_ifs <;> [exact (hw i).le; exact le_rfl])
  have hp (a : ℕ) (j : ℕ) (hj : j ≤ K) :
      (∏ r ∈ range j, x r ^ a) = t j ^ a := by
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [prod_range_succ, ih (by omega)]
      dsimp [x]
      rw [div_pow]
      field_simp [(htp j (by omega)).ne']
  refine (mem_coalSet_iff_epochSum hK _).mpr ⟨x, y, hx, hl, hy, fun i => ?_⟩
  let a := (i.val + 2).choose 2
  have ha : 0 < a := Nat.choose_pos (by omega)
  have ht (j : ℕ) (hj : j < K) :
      y j / (a : ℝ) * (∏ r ∈ range j, x r ^ a) * (1 - x j ^ a) =
        y j / a * (t j ^ a - t (j + 1) ^ a) := by
    rw [hp a j hj.le]
    dsimp [x]
    rw [div_pow]
    field_simp [(htp j hj).ne']
  have htel : ∑ j ∈ range K, (t j ^ a - t (j + 1) ^ a) = 1 := by
    rw [sum_range_sub', ht0, htK, one_pow, zero_pow ha.ne', sub_zero]
  have hint (r : ι) :
      ∑ j ∈ range K, (if L r ≤ j ∧ j < R r then w r else 0) / (a : ℝ) *
        (t j ^ a - t (j + 1) ^ a) =
      w r / a * (t (L r) ^ a - t (R r) ^ a) := by
    simp only [ite_div, zero_div, ite_mul, zero_mul]
    rw [← sum_filter]
    have heq : (range K).filter (fun j => L r ≤ j ∧ j < R r) = Ico (L r) (R r) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      have := (hLR r).2
      omega
    rw [heq, ← mul_sum]
    have he := sum_Ico_sub (fun j => t j ^ a) (hLR r).1.le
    have he' : ∑ j ∈ Ico (L r) (R r), (t j ^ a - t (j + 1) ^ a) =
        t (L r) ^ a - t (R r) ^ a := by
      calc
        _ = -(∑ j ∈ Ico (L r) (R r), (t (j + 1) ^ a - t j ^ a)) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl (fun j _ => by ring)
        _ = _ := by rw [he]; ring
    rw [he']
  change b / a + ∑ r, w r / a * (t (L r) ^ a - t (R r) ^ a) =
    epochSum K a x y
  rw [epochSum, sum_congr rfl (fun j hj => ht j (mem_range.mp hj))]
  have he (j : ℕ) : y j / (a : ℝ) * (t j ^ a - t (j + 1) ^ a) =
      b / a * (t j ^ a - t (j + 1) ^ a) +
        ∑ r, (if L r ≤ j ∧ j < R r then w r else 0) / a *
          (t j ^ a - t (j + 1) ^ a) := by
    dsimp [y]
    rw [add_div, add_mul, sum_div, sum_mul]
  rw [sum_congr rfl (fun j _ => he j), sum_add_distrib, ← mul_sum, htel,
    mul_one, sum_comm, sum_congr rfl (fun r _ => hint r)]

private theorem sparse_intervals_mem_coalSet {q d : ℕ} (hq : 0 < q)
    (h : PiecewiseHistory q) {ι : Type} [Fintype ι] (f : ι → Fin q) (w : ι → ℝ)
    (b : ℝ) (hb : 0 < b) (hw : ∀ j, 0 < w j) (hcard : Fintype.card ι ≤ d + 1) :
    (fun i : Fin (d + 1) => b / (i.val + 2).choose 2 +
      ∑ j, w j / (i.val + 2).choose 2 *
        (∏ r ∈ range (f j).val, epochFactor h r ^ (i.val + 2).choose 2) *
        (1 - epochFactor h (f j).val ^ (i.val + 2).choose 2)) ∈
      coalSet (d + 2) (2 * (d + 2) - 1) := by
  classical
  let K := 2 * (d + 2) - 1
  have hK : 0 < K := by dsimp [K]; omega
  let p (j : ℕ) := ∏ r ∈ range j, epochFactor h r
  have hp0 : p 0 = 1 := by simp [p]
  have hpq : p q = 0 := by
    apply prod_eq_zero (mem_range.mpr (show q - 1 < q by omega))
    simp [epochFactor, show ¬q - 1 + 1 < q by omega]
  have hxp (j : ℕ) : 0 ≤ epochFactor h j ∧ epochFactor h j < 1 := by
    by_cases hj : j + 1 < q
    · exact ⟨(epochFactor_mem h hj).1.le, (epochFactor_mem h hj).2⟩
    · simp [epochFactor, hj]
  have hpp (j : ℕ) (hj : j < q) : 0 < p j := by
    exact prod_pos (fun r hr => (epochFactor_mem h (by
      have := mem_range.mp hr; omega)).1)
  have hpnonneg (j : ℕ) : 0 ≤ p j := prod_nonneg (fun r _ => (hxp r).1)
  have hple (j : ℕ) : p j ≤ 1 := by
    induction j with
    | zero => rw [hp0]
    | succ j ih =>
      rw [show p (j + 1) = p j * epochFactor h j by exact prod_range_succ _ _]
      exact (mul_le_of_le_one_right (hpnonneg j) (hxp j).2.le).trans ih
  have hplt (j : ℕ) (hj : j < q) : p (j + 1) < p j := by
    rw [show p (j + 1) = p j * epochFactor h j by exact prod_range_succ _ _]
    exact mul_lt_of_lt_one_right (hpp j hj) (hxp j).2
  let A := ↥(Set.Icc (0 : ℝ) 1)
  let P (j : ℕ) : OrderDual A := ⟨p j, hpnonneg j, hple j⟩
  let top : OrderDual A := ⟨1, by norm_num⟩
  let bot : OrderDual A := P q
  let S := insert top (insert bot ((univ.image fun i => P (f i).val) ∪
    univ.image fun i => P ((f i).val + 1)))
  have hS : S.card ≤ K + 1 := by
    have h1 := card_image_le (s := univ) (f := fun i => P (f i).val)
    have h2 := card_image_le (s := univ) (f := fun i => P ((f i).val + 1))
    have h3 := card_union_le (univ.image fun i => P (f i).val)
      (univ.image fun i => P ((f i).val + 1))
    have h4 := card_insert_le bot ((univ.image fun i => P (f i).val) ∪
      univ.image fun i => P ((f i).val + 1))
    have h5 := card_insert_le top (insert bot ((univ.image fun i => P (f i).val) ∪
      univ.image fun i => P ((f i).val + 1)))
    simp only [card_univ] at h1 h2
    dsimp [S, K] at *
    omega
  let : Infinite (OrderDual A) := Set.Icc.infinite (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hST, hT⟩ := Infinite.exists_superset_card_eq S (K + 1) hS
  let e := T.orderEmbOfFin hT
  let t (j : ℕ) : ℝ := if hj : j ≤ K then (e ⟨j, by omega⟩ : A).val else 0
  have ht (j : ℕ) (hj : j ≤ K) : t j = (e ⟨j, by omega⟩ : A).val := dite_eq_left hj
  have htbound (j : ℕ) (hj : j ≤ K) : 0 ≤ t j ∧ t j ≤ 1 := by
    rw [ht j hj]
    exact (e ⟨j, by omega⟩ : A).property
  have hdec (i j : ℕ) (hij : i < j) (hj : j ≤ K) : t j < t i := by
    rw [ht i (by omega), ht j hj]
    exact e.strictMono (show (⟨i, by omega⟩ : Fin (K + 1)) < ⟨j, by omega⟩ from hij)
  have htop : top ∈ T := hST (mem_insert_self _ _)
  have hbot : bot ∈ T := hST (mem_insert_of_mem (mem_insert_self _ _))
  let itop := (T.orderIsoOfFin hT).symm ⟨top, htop⟩
  let ibot := (T.orderIsoOfFin hT).symm ⟨bot, hbot⟩
  have hetop : e itop = top := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
  have hebot : e ibot = bot := congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
  have ht0 : t 0 = 1 := by
    have he := e.monotone (show (⟨0, by omega⟩ : Fin (K + 1)) ≤ itop from Fin.zero_le _)
    rw [hetop] at he
    have hb0 := htbound 0 (by omega)
    rw [ht 0 (by omega)]
    exact le_antisymm hb0.2 he
  have htK : t K = 0 := by
    have he := e.monotone (show ibot ≤ (⟨K, by omega⟩ : Fin (K + 1)) from Fin.le_last _)
    rw [hebot] at he
    change (e ⟨K, by omega⟩ : A).val ≤ p q at he
    rw [hpq] at he
    have hbK := htbound K le_rfl
    rw [ht K le_rfl] at hbK ⊢
    exact le_antisymm he hbK.1
  have htp (j : ℕ) (hj : j < K) : 0 < t j := by
    rw [← htK]
    exact hdec j K hj le_rfl
  have hpL (i : ι) : P (f i).val ∈ T := hST (mem_insert_of_mem
    (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have hpR (i : ι) : P ((f i).val + 1) ∈ T := hST (mem_insert_of_mem
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
  let l (i : ι) := (T.orderIsoOfFin hT).symm ⟨P (f i).val, hpL i⟩
  let r (i : ι) := (T.orderIsoOfFin hT).symm ⟨P ((f i).val + 1), hpR i⟩
  have hel (i : ι) : e (l i) = P (f i).val :=
    congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
  have her (i : ι) : e (r i) = P ((f i).val + 1) :=
    congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
  have hLR (i : ι) : (l i).val < (r i).val ∧ (r i).val ≤ K := by
    refine ⟨?_, by have := (r i).isLt; omega⟩
    apply e.lt_iff_lt.mp
    rw [hel, her]
    exact hplt _ (f i).isLt
  have htl (i : ι) : t (l i).val = p (f i).val := by
    rw [ht _ (by have := (l i).isLt; omega), hel]
  have htr (i : ι) : t (r i).val = p ((f i).val + 1) := by
    rw [ht _ (hLR i).2, her]
  have hc := chain_mem_coalSet (n := d + 2) hK t ht0 htK htp
    (fun j hj => hdec j (j + 1) (by omega) (by omega))
    (fun i => (l i).val) (fun i => (r i).val) hLR w hw b hb
  have heq :
      (fun i : Fin (d + 1) => b / (i.val + 2).choose 2 +
        ∑ j, w j / (i.val + 2).choose 2 *
          (∏ r ∈ range (f j).val, epochFactor h r ^ (i.val + 2).choose 2) *
          (1 - epochFactor h (f j).val ^ (i.val + 2).choose 2)) =
      (fun i : Fin (d + 1) => b / (i.val + 2).choose 2 +
        ∑ j, w j / (i.val + 2).choose 2 *
          (t (l j).val ^ (i.val + 2).choose 2 - t (r j).val ^ (i.val + 2).choose 2)) := by
    ext i
    congr 1
    apply sum_congr rfl
    intro j _
    rw [htl, htr]
    dsimp [p]
    rw [prod_pow, prod_range_succ, mul_pow]
    ring
  rw [heq]
  exact hc

private theorem sparse_positive_combination {q d : ℕ} (hq : 0 < q)
    (v : Fin q → Fin (d + 1) → ℝ) (w : Fin q → ℝ)
    (hv : ∀ j, 0 < v j 0) (hw : ∀ j, 0 < w j) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Fin q) (b : ι → ℝ),
      Fintype.card ι ≤ d + 1 ∧ (∀ i, 0 < b i) ∧
      ∑ i, b i • v (f i) = ∑ j, w j • v j := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let C := ∑ j, w j * v j 0
  have hC : 0 < C := sum_pos (fun j _ => mul_pos (hw j) (hv j)) univ_nonempty
  let u (j : Fin q) (i : Fin d) := v j i.succ / v j 0
  let t (j : Fin q) := w j * v j 0 / C
  have ht : ∑ j, t j = 1 := by simp [t, ← sum_div, C, hC.ne']
  have hc : (∑ j, t j • u j) ∈ convexHull ℝ (Set.range u) :=
    mem_convexHull_of_exists_fintype t u (fun j => div_nonneg (mul_pos (hw j) (hv j)).le hC.le)
      ht (fun j => Set.mem_range_self j) rfl
  obtain ⟨ι, inst, z, a, hz, hi, ha, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hc
  let f (i : ι) : Fin q := Classical.choose (hz (Set.mem_range_self i))
  have hf (i : ι) : u (f i) = z i := Classical.choose_spec (hz (Set.mem_range_self i))
  let b (i : ι) := C * a i / v (f i) 0
  refine ⟨ι, inst, f, b, ?_, fun i => div_pos (mul_pos hC (ha i)) (hv (f i)), ?_⟩
  · have hb := hi.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp only [Module.finrank_pi, Fintype.card_fin] at hd
    omega
  · ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change (∑ j, b j • v (f j)) 0 = (∑ j, w j • v j) 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hb (j : ι) : b j * v (f j) 0 = C * a j := by
        dsimp [b]; field_simp [(hv (f j)).ne']
      simp only [hb, ← mul_sum, hs, mul_one]
      rfl
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hb (j : ι) : b j * v (f j) k.succ = C * (a j * z j k) := by
        rw [← hf j]
        dsimp [b, u]
        ring
      have ht' (j : Fin q) : C * (t j * u j k) = w j * v j k.succ := by
        dsimp [t, u]
        field_simp [(hv j).ne', hC.ne']
      have hek := congrFun he k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hek
      rw [sum_congr rfl (fun j _ => hb j), ← mul_sum, hek, mul_sum]
      exact sum_congr rfl (fun j _ => ht' j)

private theorem coalSet_saturating_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    ∀ q, 0 < q → coalSet n q ⊆ coalSet n (2 * n - 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have he : n = d + 2 := by omega
  clear hd
  subst n
  intro q hq c hc
  obtain ⟨h, rfl⟩ := hc
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j0, _, hmin⟩ := univ.exists_min_image (fun j : Fin q => h.size j.val) univ_nonempty
  let b := h.size j0.val / 2
  have hb : 0 < b := div_pos (h.size_pos _ j0.isLt) (by norm_num)
  let w (j : Fin q) := h.size j.val - b
  have hw (j : Fin q) : 0 < w j := by
    have hm := hmin j (mem_univ j)
    have hp := h.size_pos j0.val j0.isLt
    dsimp [w, b]
    linarith
  let v (j : Fin q) (i : Fin (d + 1)) :=
    1 / ((i.val + 2).choose 2 : ℝ) *
      (∏ r ∈ range j.val, epochFactor h r ^ (i.val + 2).choose 2) *
      (1 - epochFactor h j.val ^ (i.val + 2).choose 2)
  have hv (j : Fin q) : 0 < v j 0 := by
    have hp : 0 < ∏ r ∈ range j.val, epochFactor h r := prod_pos fun r hr =>
      (epochFactor_mem h (by have := mem_range.mp hr; have := j.isLt; omega)).1
    have hx : epochFactor h j.val < 1 := by
      by_cases hj : j.val + 1 < q
      · exact (epochFactor_mem h hj).2
      · simp [epochFactor, hj]
    simpa [v] using mul_pos hp (sub_pos.mpr hx)
  obtain ⟨ι, inst, f, a, hcard, ha, hs⟩ := sparse_positive_combination hq v w hv hw
  have hc := sparse_intervals_mem_coalSet hq h f a b hb ha hcard
  have heq : coalVector (d + 2) h.sizeFn =
      (fun i : Fin (d + 1) => b / (i.val + 2).choose 2 +
        ∑ j, a j / (i.val + 2).choose 2 *
          (∏ r ∈ range (f j).val, epochFactor h r ^ (i.val + 2).choose 2) *
          (1 - epochFactor h (f j).val ^ (i.val + 2).choose 2)) := by
    ext i
    let A := (i.val + 2).choose 2
    have hA : 0 < A := Nat.choose_pos (by omega)
    have hsum := epoch_intervals_sum hq h hA
    have hsi := congrFun hs i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsi
    have hterm (j : ι) : a j * v (f j) i =
        a j / (A : ℝ) * (∏ r ∈ range (f j).val, epochFactor h r ^ A) *
          (1 - epochFactor h (f j).val ^ A) := by dsimp [v, A]; ring
    change firstCoalMean h.sizeFn (i.val + 2) = b / A + _
    rw [← sum_congr rfl (fun j _ => hterm j), hsi,
      firstCoalMean_eq_epochSum h hq (by omega), epochSum]
    have hrange := Fin.sum_univ_eq_sum_range
      (fun j => h.size j / (A : ℝ) * (∏ r ∈ range j, epochFactor h r ^ A) *
        (1 - epochFactor h j ^ A)) q
    rw [← hrange]
    have he (j : Fin q) :
        h.size j.val / (A : ℝ) * (∏ r ∈ range j.val, epochFactor h r ^ A) *
          (1 - epochFactor h j.val ^ A) = b * v j i + w j * v j i := by
      dsimp [w, v, A]
      ring
    rw [sum_congr rfl (fun j _ => he j), sum_add_distrib, ← mul_sum]
    have hvsum : ∑ j, v j i = 1 / (A : ℝ) := hsum
    rw [hvsum]
    ring
  change coalVector (d + 2) h.sizeFn ∈ coalSet (d + 2) (2 * (d + 2) - 1)
  rw [heq]
  exact hc

/-- **Least saturating epoch count for finite-epoch spectra.**
For each `n ≥ 2`, there is a least positive `κ` such that the `κ`-epoch spectrum
image contains every positive finite-epoch spectrum image, and `⌈n/2⌉ ≤ κ ≤ 2n−1`
(Theorem 8). This is attainment, not equality of closures. -/
public theorem finite_epoch_saturation {n : ℕ} (hn : 2 ≤ n) :
    ∃ κ : ℕ, IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ ∧
      (n + 1) / 2 ≤ κ ∧ κ ≤ 2 * n - 1 := by
  apply least_saturating_of_bounds (spectrumSet n) (by omega : 0 < 2 * n - 1)
  · intro q hq
    exact Set.image_mono (coalSet_saturating_upper_bound hn q hq)
  · intro l hl hs
    exact saturating_lower_bound hn hl hs

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
