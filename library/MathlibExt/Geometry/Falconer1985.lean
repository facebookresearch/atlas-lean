/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.FalconerDistanceSet
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Hausdorff dimension criterion for positive distance-set length

A dyadic Frostman measure has finite energy below its growth exponent. Applying the
Gaussian Fourier identity at complex and real parameters gives square-integrable decay
for its weighted squared-distance transform. Plancherel then rules out a null distance set.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace FalconerDistanceSetWanted

private noncomputable def treeMass {ι : Type*} [Fintype ι] (cap : List ι → ℝ≥0) : List ι → ℝ≥0
  | [] => cap []
  | i :: p => cap (i :: p) * (treeMass cap p / ∑ j, cap (j :: p))

private theorem treeMass_le {ι : Type*} [Fintype ι] (cap : List ι → ℝ≥0)
    (h : ∀ p, cap p ≤ ∑ j, cap (j :: p)) (p : List ι) : treeMass cap p ≤ cap p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [treeMass]
    by_cases hz : (∑ j, cap (j :: p)) = 0
    · simp [hz]
    · exact mul_le_of_le_one_right zero_le ((div_le_one₀ (pos_iff_ne_zero.mpr hz)).2
        (ih.trans (h p)))

private theorem treeMass_children {ι : Type*} [Fintype ι] (cap : List ι → ℝ≥0)
    (h : ∀ p, cap p ≤ ∑ j, cap (j :: p)) (p : List ι) :
    ∑ i, treeMass cap (i :: p) = treeMass cap p := by
  simp only [treeMass, ← Finset.sum_mul]
  by_cases hz : (∑ j, cap (j :: p)) = 0
  · have hp := (treeMass_le cap h p).trans (h p)
    rw [hz] at hp ⊢
    simp [nonpos_iff_eq_zero.mp hp]
  · rw [mul_comm, div_mul_cancel₀ _ hz]

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Index (d : ℕ) := Fin d → ℤ
private abbrev Digit (d : ℕ) := Fin d → Fin 2

/-- One fixed positive mesh already has positive Hausdorff covering cost. -/
private theorem exists_content {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} {s : ℝ≥0} (hs : 0 < s) (hE : (s : ℝ≥0∞) < dimH E) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∃ θ : OuterMeasure X, 0 < θ E ∧
      ∀ A : Set X, Metric.ediam A ≤ r → θ A ≤ Metric.ediam A ^ (s : ℝ) := by
  classical
  have hpos : 0 < Measure.hausdorffMeasure (s : ℝ) E := by
    rw [hausdorffMeasure_of_lt_dimH hE]
    exact ENNReal.zero_lt_top
  rw [Measure.hausdorffMeasure_apply] at hpos
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp hpos
  obtain ⟨hr, hcost⟩ := lt_iSup_iff.mp hr
  let m (A : Set X) := if Metric.ediam A ≤ r then Metric.ediam A ^ (s : ℝ) else ⊤
  have hm : m ∅ = 0 := by simp [m, ENNReal.zero_rpow_of_pos (show 0 < (s : ℝ) from hs)]
  refine ⟨r, hr, OuterMeasure.ofFunction m hm, hcost.trans_le ?_, fun A hA ↦ ?_⟩
  · rw [OuterMeasure.ofFunction_apply]
    refine le_iInf fun T ↦ le_iInf fun hT ↦ ?_
    by_cases hsmall : ∀ n, Metric.ediam (T n) ≤ r
    · refine iInf_le_of_le T ?_
      refine iInf_le_of_le hT ?_
      refine iInf_le_of_le hsmall ?_
      gcongr with n
      exact iSup_le fun _ ↦ le_of_eq (by simp [m, hsmall n])
    · push Not at hsmall
      obtain ⟨n, hn⟩ := hsmall
      refine le_trans le_top ((le_of_eq ?_).trans (le_tsum (fun i ↦ m (T i)) n))
      simp [m, hn.not_ge]
  · exact (OuterMeasure.ofFunction_le A).trans_eq (ite_eq_left hA)

private def box {d : ℕ} (a : ℝ) (q : Index d) : Set (Space d) :=
  {x | ∀ i, (q i : ℝ) * a ≤ x i ∧ x i < ((q i : ℝ) + 1) * a}

private theorem mem_box_floor {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Space d) :
    x ∈ box a (fun i ↦ ⌊x i / a⌋) := by
  intro i
  exact ⟨(le_div_iff₀ ha).mp (Int.floor_le _), (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)⟩

private theorem ediam_box {d : ℕ} {a : ℝ} (ha : 0 < a) (q : Index d) :
    Metric.ediam (box a q) ≤ ENNReal.ofReal ((d : ℝ) * a) := by
  apply Metric.ediam_le_iff.mpr
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [PiLp.dist_sq_eq_of_L2]
  have hcoord (i : Fin d) : dist (x i) (y i) ≤ a := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  calc
    _ ≤ ∑ _i : Fin d, a ^ 2 := Finset.sum_le_sum fun i _ ↦
      (sq_le_sq₀ dist_nonneg ha.le).mpr (hcoord i)
    _ = (d : ℝ) * a ^ 2 := by simp
    _ ≤ ((d : ℝ) * a) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) d))
        (sq_nonneg a)

private def child {d : ℕ} (q : Index d) (b : Digit d) : Index d :=
  fun i ↦ 2 * q i + (b i).val

private theorem box_children {d : ℕ} (q : Index d) {a : ℝ} (ha : 0 < a) :
    box a q = ⋃ b : Digit d, box (a / 2) (child q b) := by
  classical
  ext x
  constructor
  · intro hx
    let b (i : Fin d) : Fin 2 := if x i < ((q i : ℝ) + 1 / 2) * a then 0 else 1
    refine mem_iUnion.mpr ⟨b, fun i ↦ ?_⟩
    have hl := (hx i).1
    have hu := (hx i).2
    by_cases hm : x i < ((q i : ℝ) + 1 / 2) * a
    · have he : b i = 0 := ite_eq_left hm
      simp [child, he]
      constructor <;> linarith
    · have he : b i = 1 := ite_eq_right hm
      simp [child, he]
      constructor <;> linarith
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    intro i
    have hl := (hb i).1
    have hu := (hb i).2
    have hb' : (b i).val = 0 ∨ (b i).val = 1 := by have := (b i).isLt; omega
    rcases hb' with he | he <;> simp [child, he] at hl hu <;> constructor <;> linarith

private def address {d : ℕ} (q : Index d) : List (Digit d) → Index d
  | [] => q
  | b :: p => child (address q p) b

private noncomputable def width {ι : Type*} (a : ℝ) : List ι → ℝ
  | [] => a
  | _ :: p => width a p / 2

private theorem width_bounds {ι : Type*} {a : ℝ} (ha : 0 < a) (p : List ι) :
    0 < width a p ∧ width a p ≤ a := by
  induction p with
  | nil => exact ⟨ha, le_rfl⟩
  | cons i p ih =>
    change 0 < width a p / 2 ∧ width a p / 2 ≤ a
    constructor <;> linarith [ih.1, ih.2]

private noncomputable def cell {d : ℕ} (E : Set (Space d)) (a : ℝ) (q : Index d)
    (p : List (Digit d)) := E ∩ box (width a p) (address q p)

private theorem cell_children {d : ℕ} (E : Set (Space d)) {a : ℝ} (ha : 0 < a) (q : Index d)
    (p : List (Digit d)) : cell E a q p = ⋃ i, cell E a q (i :: p) := by
  unfold cell
  rw [box_children (address q p) (width_bounds ha p).1, inter_iUnion]
  rfl

private theorem cell_bound {d : ℕ} (E : Set (Space d)) {a : ℝ} (ha : 0 < a) (q : Index d)
    (p : List (Digit d)) : Metric.ediam (cell E a q p) ≤ ENNReal.ofReal (d * width a p) :=
  (Metric.ediam_mono inter_subset_right).trans (ediam_box (width_bounds ha p).1 _)

private theorem positive_grid {d : ℕ} {E : Set (Space d)} {s : ℝ≥0} (hs : 0 < s)
    (hE : (s : ℝ≥0∞) < dimH E) : ∃ (a : ℝ) (q : Index d) (m : List (Digit d) → ℝ≥0),
    0 < a ∧ 0 < m [] ∧ (∀ p, ∑ i, m (i :: p) = m p) ∧
      ∀ p, (m p : ℝ≥0∞) ≤ Metric.ediam (cell E a q p) ^ (s : ℝ) := by
  classical
  let : MeasurableSpace (Space d) := borel _
  let : BorelSpace (Space d) := ⟨rfl⟩
  obtain ⟨r, hr, θ, hθ, hbound⟩ := exists_content hs hE
  obtain ⟨b, hb₀, hbr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  let a : ℝ := b / ((d : ℝ) + 1)
  have ha : 0 < a := div_pos (by exact_mod_cast hb₀) (by positivity)
  have hda : ENNReal.ofReal ((d : ℝ) * a) ≤ r := by
    refine (le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_of_eq ENNReal.ofReal_coe_nnreal)).trans hbr.le
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [b.coe_nonneg]
  have hcov : E ⊆ ⋃ q : Index d, E ∩ box a q := by
    intro x hx
    exact mem_iUnion.mpr ⟨_, hx, mem_box_floor ha x⟩
  have hmass := (measure_mono hcov (μ := θ)).trans (measure_iUnion_le _)
  obtain ⟨q, hq⟩ : ∃ q : Index d, 0 < θ (E ∩ box a q) := by
    by_contra! h
    have hz (q : Index d) : θ (E ∩ box a q) = 0 := nonpos_iff_eq_zero.mp (h q)
    simp only [hz, tsum_zero] at hmass
    exact hθ.not_ge hmass
  let A := cell E a q
  have hdia (p : List (Digit d)) : Metric.ediam (A p) ≤ ENNReal.ofReal ((d : ℝ) * width a p) :=
    cell_bound E ha q p
  have hθA (p : List (Digit d)) : θ (A p) ≤ Metric.ediam (A p) ^ (s : ℝ) :=
    hbound _ ((hdia p).trans ((ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (width_bounds ha p).2 (Nat.cast_nonneg d))).trans hda))
  have hfin (p : List (Digit d)) : θ (A p) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (hθA p)
    exact ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdia p))
  let c (p : List (Digit d)) := (θ (A p)).toNNReal
  have hc (p : List (Digit d)) : (c p : ℝ≥0∞) = θ (A p) := ENNReal.coe_toNNReal (hfin p)
  have hsub (p : List (Digit d)) : c p ≤ ∑ i, c (i :: p) := by
    apply ENNReal.coe_le_coe.mp
    push_cast
    simp only [hc]
    rw [show A p = ⋃ i, A (i :: p) from cell_children E ha q p]
    exact measure_iUnion_fintype_le θ _
  refine ⟨a, q, treeMass c, ha, ?_, treeMass_children c hsub, fun p ↦ ?_⟩
  · change 0 < c []
    exact ENNReal.coe_pos.mp ((hc []).symm ▸ hq)
  · exact (ENNReal.coe_le_coe.mpr (treeMass_le c hsub p)).trans ((hc p).trans_le (hθA p))

private noncomputable def mesh (a : ℝ) (k : ℕ) : ℝ := a / 2 ^ k

private theorem mesh_succ (a : ℝ) (k : ℕ) : mesh a (k + 1) = mesh (a / 2) k := by
  simp only [mesh, pow_succ, div_div, mul_comm (2 : ℝ)]

private theorem box_unique {d : ℕ} {a : ℝ} (ha : 0 < a) {x : Space d} {q u : Index d}
    (hx : x ∈ box a q) (hy : x ∈ box a u) : q = u := by
  have h {v : Index d} (hv : x ∈ box a v) (i : Fin d) : ⌊x i / a⌋ = v i :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ ha).mpr (hv i).1, (div_lt_iff₀ ha).mpr (hv i).2⟩
  exact funext fun i ↦ (h hx i).symm.trans (h hy i)

private theorem exists_ancestor {d : ℕ} {a : ℝ} (ha : 0 < a) (k : ℕ) (u : Index d) :
    ∃ v, box (mesh a k) u ⊆ box a v := by
  induction k generalizing a u with
  | zero => exact ⟨u, by simp [mesh]⟩
  | succ k ih =>
    rw [mesh_succ]
    obtain ⟨v, hv⟩ := ih (half_pos ha) u
    refine ⟨fun i ↦ v i / 2, hv.trans ?_⟩
    intro x hx i
    have hl : 2 * (v i / 2 : ℤ) ≤ v i := by omega
    have hu : v i + 1 ≤ 2 * (v i / 2 + 1 : ℤ) := by omega
    have hl' : 2 * ((v i / 2 : ℤ) : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hl
    have hu' : (v i : ℝ) + 1 ≤ 2 * (((v i / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast hu
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl' ha.le, (hx i).1]
    · linarith [mul_le_mul_of_nonneg_right hu' ha.le, (hx i).2]

private theorem child_inj {d : ℕ} (q : Index d) : Function.Injective (child q) := by
  intro b c h
  apply funext
  intro i
  apply Fin.ext
  have he := congrFun h i
  simp only [child, add_right_inj] at he
  exact_mod_cast he

/-- At any finite depth one can place the mass on points of the set while keeping
all the earlier bounds for half-open grid boxes. -/
private theorem finite_approx {d : ℕ} {E : Set (Space d)} {a : ℝ} (ha : 0 < a)
    {q : Index d} {s : ℝ≥0} (hs : 0 < s) {m : List (Digit d) → ℝ≥0}
    (hadd : ∀ p, ∑ i, m (i :: p) = m p)
    (hm : ∀ p, (m p : ℝ≥0∞) ≤ Metric.ediam (cell E a q p) ^ (s : ℝ))
    (N : ℕ) (p : List (Digit d)) : ∃ μ : Measure (Space d), μ univ = m p ∧
      μ (cell E a q p)ᶜ = 0 ∧ ∀ j ≤ N, ∀ u : Index d,
        μ (box (mesh (width a p) j) u) ≤ ENNReal.ofReal (d * mesh (width a p) j) ^ (s : ℝ) := by
  classical
  have baseBound (p : List (Digit d)) (μ : Measure (Space d)) (hμ : μ univ = m p) (u : Index d) :
      μ (box (mesh (width a p) 0) u) ≤ ENNReal.ofReal (d * mesh (width a p) 0) ^ (s : ℝ) := by
    simp only [mesh, pow_zero, div_one]
    exact (measure_mono (subset_univ _)).trans (hμ.trans_le ((hm p).trans
      (ENNReal.rpow_le_rpow (cell_bound E ha q p) s.coe_nonneg)))
  induction N generalizing p with
  | zero =>
    by_cases he : (cell E a q p).Nonempty
    · obtain ⟨x, hx⟩ := he
      let μ : Measure (Space d) := (m p : ℝ≥0∞) • Measure.dirac x
      have hμ : μ univ = m p := by simp [μ]
      refine ⟨μ, hμ, ?_, fun j hj ↦ ?_⟩
      · simp [μ, Measure.dirac_apply, hx]
      · obtain rfl := Nat.eq_zero_of_le_zero hj
        exact baseBound p μ hμ
    · have hle := hm p
      rw [not_nonempty_iff_eq_empty.mp he, Metric.ediam_empty,
        ENNReal.zero_rpow_of_pos (show 0 < (s : ℝ) from hs)] at hle
      exact ⟨0, by simpa using (nonpos_iff_eq_zero.mp hle).symm, by simp, by simp⟩
  | succ N ih =>
    choose μ total supported bound using fun i ↦ ih (i :: p)
    let ν := ∑ i, μ i
    have sum_apply (S : Set (Space d)) : ν S = ∑ i, μ i S := by
      dsimp only [ν]
      rw [FunLike.coe_sum, Finset.sum_apply]
    have hν : ν univ = m p := by
      simp only [sum_apply, total]
      exact_mod_cast hadd p
    refine ⟨ν, hν, ?_, fun j hj u ↦ ?_⟩
    · rw [sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      apply measure_mono_null _ (supported i)
      apply compl_subset_compl.mpr
      rw [cell_children E ha q p]
      exact subset_iUnion (fun j : Digit d ↦ cell E a q (j :: p)) i
    · cases j with
      | zero => exact baseBound p ν hν u
      | succ j =>
        have hw := half_pos (width_bounds ha p).1
        rw [mesh_succ]
        let B := box (mesh (width a p / 2) j) u
        obtain ⟨v, hv⟩ := exists_ancestor hw j u
        have hz (i : Digit d) (hne : child (address q p) i ≠ v) : μ i B = 0 := by
          apply measure_mono_null _ (supported i)
          intro x hx hcell
          exact hne (box_unique hw hcell.2 (hv hx))
        rw [sum_apply]
        by_cases he : ∃ i, child (address q p) i = v
        · obtain ⟨i, hi⟩ := he
          rw [Finset.sum_eq_single i (fun b _ hbi ↦ hz b
            (fun hb ↦ hbi (child_inj _ (hb.trans hi.symm)))) (by simp)]
          exact bound i j (by omega) u
        · have hz' (i : Digit d) := hz i (fun h ↦ he ⟨i, h⟩)
          change (∑ i, μ i B) ≤ _
          simp [hz']

private theorem ball_bound {d : ℕ} (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    {K : ℝ≥0∞} (hK : ∀ q : Index d, μ (box a q) ≤ K) (x : Space d) :
    μ (Metric.ball x a) ≤ (3 : ℝ≥0∞) ^ d * K := by
  let center (i : Fin d) := ⌊x i / a⌋
  let near (j : Fin d → Fin 3) : Index d := fun i ↦ center i + (j i).val - 1
  have cover : Metric.ball x a ⊆ ⋃ j, box a (near j) := by
    intro y hy
    let v (i : Fin d) := ⌊y i / a⌋
    have hu (i : Fin d) : v i ≤ center i + 1 ∧ center i ≤ v i + 1 := by
      have hd := (PiLp.dist_apply_le y x i).trans_lt (Metric.mem_ball.mp hy)
      rw [Real.dist_eq, abs_lt] at hd
      have h₁ : y i / a ≤ x i / a + 1 := by
        rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
        linarith [hd.2]
      have h₂ : x i / a ≤ y i / a + 1 := by
        rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
        linarith [hd.1]
      exact ⟨by simpa [v, center] using Int.floor_le_floor h₁,
        by simpa [v, center] using Int.floor_le_floor h₂⟩
    let j (i : Fin d) : Fin 3 :=
      ⟨(v i - center i + 1).toNat, by obtain ⟨_, _⟩ := hu i; omega⟩
    have he : near j = v := by
      funext i
      change center i + ((v i - center i + 1).toNat : ℤ) - 1 = v i
      obtain ⟨_, _⟩ := hu i
      omega
    exact mem_iUnion.mpr ⟨j, he ▸ mem_box_floor ha y⟩
  calc
    μ (Metric.ball x a) ≤ ∑ j, μ (box a (near j)) :=
      (measure_mono cover).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _ : Fin d → Fin 3, K := Finset.sum_le_sum fun i _ ↦ hK (near i)
    _ = _ := by simp [nsmul_eq_mul]

open Filter Topology in
private theorem frostman {d : ℕ} {E : Set (Space d)} (hK : IsCompact E) {s : ℝ≥0}
    (hs : 0 < s) (hE : (s : ℝ≥0∞) < dimH E) : ∃ ν : ProbabilityMeasure (Space d),
    (ν : Measure _) Eᶜ = 0 ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (x : Space d) (r : ℝ), 0 < r →
      (ν : Measure _) (Metric.ball x r) ≤ K * ENNReal.ofReal r ^ (s : ℝ) := by
  classical
  obtain ⟨a, q, m, ha, hm₀, hadd, hbound⟩ := positive_grid hs hE
  choose μ hμ hsupp hbox using fun n ↦ finite_approx ha hs hadd hbound n []
  let M : ℝ≥0∞ := m []
  have hM₀ : M ≠ 0 := (ENNReal.coe_pos.mpr hm₀).ne'
  have hMfin : M ≠ ⊤ := ENNReal.coe_ne_top
  let P (n : ℕ) : ProbabilityMeasure (Space d) := ⟨M⁻¹ • μ n, ⟨by
    change M⁻¹ • μ n univ = 1
    rw [hμ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hM₀ hMfin⟩⟩
  have applyP (n : ℕ) (S : Set (Space d)) : (P n : Measure _) S = M⁻¹ * μ n S := rfl
  have supported (n : ℕ) : (P n : Measure _) Eᶜ = 0 := by
    rw [applyP, measure_mono_null (compl_subset_compl.mpr inter_subset_left) (hsupp n), mul_zero]
  have hcomp : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    refine ⟨E, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (supported n).trans_le zero_le
  obtain ⟨ρ, _, f, hf, hlim⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have pass (G : Set (Space d)) (hG : IsOpen G) (w : ℝ≥0∞)
      (h : ∀ᶠ n in atTop, (P n : Measure _) G ≤ w) : (ρ : Measure _) G ≤ w :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans
      (liminf_le_of_frequently_le (hf.tendsto_atTop.eventually h).frequently)
  have grid (x : Space d) (j : ℕ) : (ρ : Measure _) (Metric.ball x (mesh a j)) ≤
      M⁻¹ * ((3 : ℝ≥0∞) ^ d * ENNReal.ofReal (d * mesh a j) ^ (s : ℝ)) := by
    apply pass _ Metric.isOpen_ball
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [applyP]
    have hw : 0 < mesh a j := div_pos ha (pow_pos (by norm_num) _)
    exact mul_le_mul_of_nonneg_left (ball_bound (μ n) hw (hbox n j hn) x) zero_le
  let A := M⁻¹ * (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (2 * d : ℝ) ^ (s : ℝ)
  let B := (ENNReal.ofReal a ^ (s : ℝ))⁻¹
  have ha' : 0 < ENNReal.ofReal a ^ (s : ℝ) :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr ha) s.coe_nonneg
  have hA : A ≠ ⊤ := by dsimp [A]; finiteness
  have hB : B ≠ ⊤ := ENNReal.inv_ne_top.mpr ha'.ne'
  refine ⟨ρ, nonpos_iff_eq_zero.mp (pass _ hK.isClosed.isOpen_compl 0
    (Eventually.of_forall fun n ↦ (supported n).le)), A + B, ENNReal.add_ne_top.mpr ⟨hA, hB⟩,
    fun x r hr ↦ ?_⟩
  by_cases hra : r ≤ a
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hra) (by norm_num : 1 < (2 : ℝ))
    have hrj : r ≤ mesh a j := (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hr).mp hj)
    have hjr : mesh a j ≤ 2 * r := (div_le_iff₀ (by positivity)).mpr (by
      have h := (div_lt_iff₀ hr).mp hj'
      rw [pow_succ] at h
      linarith only [h])
    refine (measure_mono (Metric.ball_subset_ball hrj)).trans ((grid x j).trans ?_)
    calc
      _ ≤ M⁻¹ * ((3 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 * d : ℝ) * r) ^ (s : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
        apply ENNReal.rpow_le_rpow _ s.coe_nonneg
        have h := mul_le_mul_of_nonneg_left hjr (Nat.cast_nonneg (α := ℝ) d)
        exact ENNReal.ofReal_le_ofReal (by linarith only [h])
      _ = A * ENNReal.ofReal r ^ (s : ℝ) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg]
        simp only [A, mul_assoc]
      _ ≤ _ := by gcongr; exact le_add_right le_rfl
  · have hlarge := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_not_ge hra)) s.coe_nonneg
    calc
      (ρ : Measure (Space d)) (Metric.ball x r) ≤ (ρ : Measure (Space d)) univ :=
        measure_mono (subset_univ _)
      _ = B * ENNReal.ofReal a ^ (s : ℝ) := by
        rw [measure_univ]; exact (ENNReal.inv_mul_cancel ha'.ne' (by finiteness)).symm
      _ ≤ _ := mul_le_mul' (le_add_left le_rfl) hlarge

open scoped ComplexConjugate

private noncomputable def wave {d : ℕ} (x v : Space d) :=
  Complex.exp (2 * Complex.I * (inner ℝ x v : ℝ))

private theorem wave_sub {d : ℕ} (x y v : Space d) :
    wave (x - y) v = wave x v * conj (wave y v) := by
  unfold wave
  rw [inner_sub_left, Complex.ofReal_sub, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

set_option maxHeartbeats 800000 in
-- The two Gaussian integrals and the Fubini calculation elaborate in different product spaces.
/-- Integrate a complex Gaussian against the distribution of squared pair distances.
The frequency-side factor is nonnegative; only the Gaussian can contribute phase. -/
private theorem gaussian_identity {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {b : ℂ} (hb : 0 < b.re) :
    (Real.pi / b : ℂ) ^ ((d : ℂ) / 2) *
      (∫ p : Space d × Space d, Complex.exp (-(‖p.1 - p.2‖ : ℂ) ^ 2 / b) ∂μ.prod μ) =
    ∫ v : Space d, Complex.exp (-b * (‖v‖ : ℂ) ^ 2) *
      ((‖∫ x, wave x v ∂μ‖ ^ 2 : ℝ) : ℂ) := by
  let F (p : Space d × Space d) (v : Space d) :=
    Complex.exp (-b * (‖v‖ : ℂ) ^ 2 + 2 * Complex.I * (inner ℝ (p.1 - p.2) v : ℝ))
  have hval (p : Space d × Space d) : (∫ v, F p v) =
      (Real.pi / b : ℂ) ^ ((d : ℂ) / 2) * Complex.exp (-(‖p.1 - p.2‖ : ℂ) ^ 2 / b) := by
    rw [show (∫ v, F p v) = _ from
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb (2 * Complex.I)
        (p.1 - p.2), Fintype.card_fin]
    congr 2
    rw [mul_pow, Complex.I_sq]
    ring
  have hnorm (p : Space d × Space d) (v : Space d) :
      ‖F p v‖ = Real.exp (-b.re * ‖v‖ ^ 2) := by
    simp [F, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_pow]
  have hcont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    fun_prop
  have hint : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p ↦ ?_, ?_⟩
    · change Integrable (F p) volume
      exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb
        (2 * Complex.I) (p.1 - p.2)
    · change Integrable (fun p : Space d × Space d ↦ ∫ v, ‖F p v‖) (μ.prod μ)
      simp only [hnorm]
      exact integrable_const _
  rw [← integral_const_mul]
  simp_rw [← hval]
  rw [integral_integral_swap hint]
  congr with v
  have hex (p : Space d × Space d) : F p v =
      Complex.exp (-b * (‖v‖ : ℂ) ^ 2) * (wave p.1 v * conj (wave p.2 v)) := by
    rw [← wave_sub]
    exact Complex.exp_add _ _
  simp_rw [hex]
  rw [integral_const_mul, integral_prod_mul (fun x ↦ wave x v) (fun y ↦ conj (wave y v)),
    integral_conj, Complex.mul_conj, Complex.sq_norm]

private noncomputable def moment {d : ℕ} (μ : Measure (Space d)) (b : ℂ) :=
  ∫ p : Space d × Space d, Complex.exp (-(‖p.1 - p.2‖ : ℂ) ^ 2 / b) ∂μ.prod μ

/-- Domination of the complex Gaussian by the real Gaussian in the frequency integral. -/
private theorem gaussian_domination {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {b : ℂ} (hb : 0 < b.re) :
    ‖(Real.pi / b : ℂ) ^ ((d : ℂ) / 2) * moment μ b‖ ≤
      ‖(Real.pi / b.re : ℂ) ^ ((d : ℂ) / 2) * moment μ (b.re : ℂ)‖ := by
  unfold moment
  rw [gaussian_identity μ hb, gaussian_identity μ (b := (b.re : ℂ)) hb]
  let W (v : Space d) := ‖∫ x, wave x v ∂μ‖ ^ 2
  let R (v : Space d) := Real.exp (-b.re * ‖v‖ ^ 2) * W v
  have hR (v : Space d) : 0 ≤ R v := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hn (v : Space d) : ‖Complex.exp (-b * (‖v‖ : ℂ) ^ 2) * (W v : ℂ)‖ = R v := by
    simp only [R, norm_mul, Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ W v from sq_nonneg _)]
  have he (v : Space d) : Complex.exp (-(b.re : ℂ) * (‖v‖ : ℂ) ^ 2) * (W v : ℂ) = (R v : ℂ) := by
    simp only [R, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  change ‖∫ v, _ * (W v : ℂ)‖ ≤ ‖∫ v, _ * (W v : ℂ)‖
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [hn, he]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg hR)]

open Filter Topology in
private theorem no_atoms_of_growth {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {K : ℝ≥0∞} (hK : K ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (h : ∀ (x : Space d) (r : ℝ), 0 < r →
      μ (Metric.ball x r) ≤ K * ENNReal.ofReal r ^ s) (x : Space d) :
    μ {x} = 0 := by
  have bound {r : ℝ} (hr : 0 < r) : (μ {x}).toReal ≤ K.toReal * r ^ s := by
    have hle := (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans (h x r hr)
    have hreal := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_nonneg hr.le hs.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le s)] at hreal
    exact hreal
  have hc : Continuous (fun r : ℝ ↦ K.toReal * r ^ s) := by fun_prop (disch := positivity)
  have hl : Tendsto (fun r : ℝ ↦ K.toReal * r ^ s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne', mul_zero] using
      (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have heq := le_antisymm (ge_of_tendsto hl (ev.mono fun _ hr ↦ bound hr)) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp heq).resolve_right (measure_ne_top _ _)

/-- A ball growth bound of exponent `s` gives finite pair energy at every `0 < t < s`.
For this real negative-power kernel the diagonal value is immaterial by atomlessness. -/
private theorem finite_energy {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] {K : ℝ≥0∞}
    (hK : K ≠ ⊤) {s t : ℝ} (ht : 0 < t) (hts : t < s)
    (h : ∀ (x : Space d) (r : ℝ), 0 < r →
      μ (Metric.ball x r) ≤ K * ENNReal.ofReal r ^ s) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist y x ^ (-t)) ∂μ ∂μ) < ⊤ := by
  have htail : IntegrableOn (fun u : ℝ ↦ u ^ (-s / t)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_iff one_pos).mpr ((div_lt_iff₀ ht).mpr (by linarith))
  let T := ∫⁻ u : ℝ in Ioi 1, ENNReal.ofReal (u ^ (-s / t))
  have hT : T ≠ ⊤ := by
    dsimp [T]
    rw [← ofReal_integral_eq_lintegral_ofReal htail]
    · exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hu).le) _
  have bound (x : Space d) : (∫⁻ y, ENNReal.ofReal (dist y x ^ (-t)) ∂μ) ≤
      1 + K * T := by
    let S (u : ℝ) := {y : Space d | u < dist y x ^ (-t)}
    have small {u : ℝ} (hu : 0 < u) : S u ⊆ Metric.ball x (u ^ (-1 / t)) := by
      intro y hy
      change u < dist y x ^ (-t) at hy
      by_cases hz : dist y x = 0
      · simpa [Metric.mem_ball, hz] using Real.rpow_pos_of_pos hu (-1 / t)
      have hlt := Real.rpow_lt_rpow_of_neg hu hy (div_neg_of_neg_of_pos (by norm_num) ht :
        -1 / t < 0)
      rw [← Real.rpow_mul dist_nonneg, show -t * (-1 / t) = 1 by field_simp [ht.ne'],
        Real.rpow_one] at hlt
      exact Metric.mem_ball.mpr hlt
    rw [lintegral_eq_lintegral_meas_lt (f := fun y : Space d ↦ dist y x ^ (-t)) μ
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _) (by fun_prop)]
    change (∫⁻ u in Ioi 0, μ (S u)) ≤ _
    have heq : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext u
      simp only [mem_Ioi, mem_union, mem_Ioc]
      grind
    rw [heq]
    apply (lintegral_union_le _ _ _).trans
    apply add_le_add
    · calc
        _ ≤ ∫⁻ _u : ℝ in Ioc 0 1, (1 : ℝ≥0∞) := lintegral_mono fun u ↦ prob_le_one
        _ = 1 := by simp
    · rw [← lintegral_const_mul' _ _ hK]
      apply setLIntegral_mono' measurableSet_Ioi
      intro u hu
      have hu₀ : 0 < u := zero_lt_one.trans hu
      refine ((measure_mono (small hu₀)).trans (h _ _ (Real.rpow_pos_of_pos hu₀ _))).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hu₀.le _) (ht.trans hts).le,
        ← Real.rpow_mul hu₀.le, show -1 / t * s = -s / t by ring]
  refine (lintegral_mono bound).trans_lt ?_
  simpa using (show 1 + K * T < ⊤ by finiteness)

private noncomputable def sqDist {d : ℕ} (p : Space d × Space d) : ℝ := ‖p.1 - p.2‖ ^ 2

/-- Scale the real Gaussian against an integrable negative power of the distance. -/
private theorem gaussian_decay {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {s τ : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤) (hτ : 0 < τ) (hτs : τ < s)
    (hg : ∀ (x : Space d) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ K * ENNReal.ofReal r ^ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a →
      ‖moment μ (((a ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ C * a ^ (-τ) := by
  let m := μ.prod μ
  let D (p : Space d × Space d) := dist p.2 p.1
  have hD : Continuous D := continuous_snd.dist continuous_fst
  have hDI : Integrable (fun p ↦ D p ^ (-τ)) m := by
    refine ⟨(hD.measurable.pow measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg dist_nonneg _)]
    exact (lintegral_prod_le _).trans_lt (finite_energy μ hK hτ hτs hg)
  have hne : ∀ᵐ p ∂m, 0 < D p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hD.measurable)).2
    filter_upwards with x
    have hsing := no_atoms_of_growth μ hK (hτ.trans hτs) hg x
    simpa [D, dist_pos, ae_iff] using hsing
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ (τ / 2) * Real.exp (-u) ≤ B := by
    let f (u : ℝ) := u ^ (τ / 2) * Real.exp (-u)
    have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
      simpa [f] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (τ / 2) 1 one_pos
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const one_pos)
    have hc : Continuous f := by dsimp [f]; fun_prop (disch := positivity)
    obtain ⟨B, hB⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := R)).bddAbove_image hc.continuousOn
    refine ⟨max B 1, fun u hu ↦ ?_⟩
    by_cases h : u ≤ R
    · exact (hB (mem_image_of_mem f ⟨hu, h⟩)).trans (le_max_left _ _)
    · exact (hR u (le_of_not_ge h)).le.trans (le_max_right _ _)
  have hB₀ : 0 ≤ B := by simpa [Real.zero_rpow (half_pos hτ).ne'] using hB 0 le_rfl
  refine ⟨B * ∫ p, D p ^ (-τ) ∂m, mul_nonneg hB₀ (integral_nonneg fun _ ↦
    Real.rpow_nonneg dist_nonneg _), fun a ha ↦ ?_⟩
  have hz (p : Space d × Space d) :
      ‖Complex.exp (-(‖p.1 - p.2‖ : ℂ) ^ 2 / (((a ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))‖ =
        Real.exp (-((a * D p) ^ 2)) := by
    rw [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div,
      Complex.ofReal_re, div_inv_eq_mul, show D p = ‖p.1 - p.2‖ from
        (dist_comm p.2 p.1).trans (dist_eq_norm _ _)]
    congr 1
    ring
  unfold moment
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hz]
  have hi : Integrable (fun p ↦ Real.exp (-((a * D p) ^ 2))) m := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  calc
    _ ≤ ∫ p, (B * a ^ (-τ)) * D p ^ (-τ) ∂m := by
      apply integral_mono_ae hi (hDI.const_mul _)
      filter_upwards [hne] with p hp
      have hscale : ((a * D p) ^ 2) ^ (τ / 2) = a ^ τ * D p ^ τ := by
        rw [← Real.rpow_natCast (a * D p) 2, ← Real.rpow_mul (mul_pos ha hp).le,
          show (↑(2 : ℕ) : ℝ) * (τ / 2) = τ by push_cast; ring, Real.mul_rpow ha.le hp.le]
      have h := hB ((a * D p) ^ 2) (sq_nonneg _)
      rw [hscale] at h
      rw [Real.rpow_neg ha.le, Real.rpow_neg hp.le]
      have h' := (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hp _))).mpr
        (show Real.exp (-(a * D p) ^ 2) * (a ^ τ * D p ^ τ) ≤ B by
          simpa only [mul_comm (Real.exp _) _] using h)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'
    _ = _ := by rw [integral_const_mul]; ring

private noncomputable def tilt (t : ℝ) : ℂ := 1 - (t : ℂ) * Complex.I

private noncomputable def kernel {d : ℕ} (μ : Measure (Space d)) (t : ℝ) :=
  ∫ p, Complex.exp (-(sqDist p : ℂ) * tilt t) ∂μ.prod μ

private theorem tilt_re (t : ℝ) : (tilt t).re = 1 := by simp [tilt]

private theorem tilt_sq (t : ℝ) : ‖tilt t‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  simp [tilt, pow_two]

/-- Dividing the two Gaussian prefactors costs exactly the half-dimensional power
of the modulus of the complex parameter. -/
private theorem kernel_bound {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ] (t : ℝ) :
    ‖kernel μ t‖ ≤ ‖tilt t‖ ^ ((d : ℝ) / 2) * ‖moment μ (((‖tilt t‖ ^ 2)⁻¹ : ℝ) : ℂ)‖ := by
  let z := tilt t
  have hz : z ≠ 0 := fun h ↦ by
    have hr : z.re = 1 := tilt_re t
    simp [h] at hr
  have hpos := norm_pos_iff.mpr hz
  have hre : (z⁻¹).re = (‖z‖ ^ 2)⁻¹ := by
    simp [Complex.inv_re, Complex.normSq_eq_norm_sq, show z.re = 1 from tilt_re t]
  have h := gaussian_domination μ (b := z⁻¹) (by rw [hre]; positivity)
  have hker : moment μ z⁻¹ = kernel μ t := by
    simp only [moment, kernel, sqDist, Complex.ofReal_pow, div_inv_eq_mul, z]
  have he : (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hnorm : ‖(Real.pi : ℂ)‖ = Real.pi := by simp
  have hnorm' : ‖(((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ)‖ = (‖z‖ ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hker, hre, he, norm_mul, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real,
    norm_div, norm_div, norm_inv, hnorm, hnorm', div_inv_eq_mul, div_inv_eq_mul,
    Real.mul_rpow Real.pi_pos.le hpos.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg _)] at h
  have hsq : (‖z‖ ^ 2) ^ ((d : ℝ) / 2) = ‖z‖ ^ ((d : ℝ) / 2) * ‖z‖ ^ ((d : ℝ) / 2) := by
    rw [pow_two, Real.mul_rpow hpos.le hpos.le]
  rw [hsq] at h
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.rpow_pos_of_pos hpos _))).mp
  simpa only [mul_assoc] using h

private theorem kernel_memLp {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {s τ : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤) (ht : ((d : ℝ) + 1) / 2 < τ) (hts : τ < s)
    (hg : ∀ (x : Space d) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ K * ENNReal.ofReal r ^ s) :
    MemLp (kernel μ) 2 := by
  have hmeas : StronglyMeasurable (kernel μ) := by
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry sqDist tilt
    fun_prop
  obtain ⟨C, hC, hdec⟩ := gaussian_decay μ hK (lt_trans (by positivity) ht) hts hg
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * τ - d)
    (by simp only [Module.finrank_self, Nat.cast_one]; linarith)
  refine (hi.const_mul (C ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hz : 0 < ‖tilt t‖ := by
    apply norm_pos_iff.mpr
    intro he
    simpa [he] using tilt_re t
  have h₁ := (kernel_bound μ t).trans
    (mul_le_mul_of_nonneg_left (hdec _ hz) (Real.rpow_nonneg hz.le _))
  have h₂ : ‖kernel μ t‖ ≤ C * ‖tilt t‖ ^ ((d : ℝ) / 2 - τ) := by
    rw [sub_eq_add_neg, Real.rpow_add hz]
    linarith only [h₁]
  refine ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hz.le _))).2 h₂).trans_eq ?_
  rw [mul_pow, ← tilt_sq]
  congr 1
  rw [← Real.rpow_natCast (_ ^ (_ : ℝ) : ℝ) 2, ← Real.rpow_mul hz.le,
    ← Real.rpow_natCast (‖tilt t‖) 2, ← Real.rpow_mul hz.le]
  congr 1
  push_cast
  ring

open scoped FourierTransform SchwartzMap

private noncomputable def scaledSq (r : ℝ) : ℝ := r ^ 2 / (2 * Real.pi)

private noncomputable def argDist {d : ℕ} (p : Space d × Space d) : ℝ :=
  sqDist p / (2 * Real.pi)

/-- Fourier inversion at the squared distance, followed by Fubini and Plancherel. -/
private theorem test_bound {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hK : MemLp (kernel μ) 2) (f : 𝓢(ℝ, ℂ)) :
    ‖∫ p, (Real.exp (-sqDist p) : ℂ) * f (argDist p) ∂μ.prod μ‖ ^ 2 ≤
      (∫ t, ‖kernel μ t‖ ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  let F (p : Space d × Space d) (t : ℝ) := Complex.exp (-(sqDist p : ℂ) * tilt t) * g t
  have hnorm (p : Space d × Space d) (t : ℝ) : ‖F p t‖ = Real.exp (-sqDist p) * ‖g t‖ := by
    simp [F, Complex.norm_exp, Complex.mul_re, tilt_re]
  have hi : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    apply (g.integrable.norm.comp_snd (μ.prod μ)).mono'
    · dsimp [Function.uncurry, F, sqDist, tilt]
      fun_prop
    · filter_upwards with p
      change ‖F p.1 p.2‖ ≤ ‖g p.2‖
      rw [hnorm]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have he (p : Space d × Space d) : (∫ t, F p t) =
      (Real.exp (-sqDist p) : ℂ) * f (argDist p) := by
    have hf : f (argDist p) = 𝓕⁻ (g : ℝ → ℂ) (argDist p) := by
      rw [← SchwartzMap.fourierInv_coe, show 𝓕⁻ g = f from FourierTransform.fourierInv_fourier_eq f]
    rw [hf, Real.fourierInv_eq', ← integral_const_mul]
    congr with t
    dsimp only [F]
    rw [smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    rw [RCLike.inner_apply, conj_trivial]
    unfold argDist tilt
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have swap : (∫ p, (Real.exp (-sqDist p) : ℂ) * f (argDist p) ∂μ.prod μ) =
      ∫ t, kernel μ t * g t := by
    simp_rw [← he]
    rw [integral_integral_swap hi]
    congr with t
    exact integral_mul_const _ _
  rw [swap]
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure ℝ))
    (f := kernel μ) (g := (g : ℝ → ℂ)) (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (by simpa using hK) (by simpa using g.memLp 2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  rw [show (∫ t, ‖g t‖ ^ 2) = _ from SchwartzMap.integral_norm_sq_fourier f] at hh
  have hn := norm_integral_le_integral_norm (μ := volume) (fun t ↦ kernel μ t * g t)
  simp only [norm_mul] at hn
  have hle := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 (hn.trans hh)
  simpa only [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))] using hle

/-- A compact set carrying the weighted squared distances cannot have measure zero:
a smooth cutoff on a small open neighborhood would contradict the Fourier test bound. -/
private theorem positive_image {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hK : MemLp (kernel μ) 2) {S : Set ℝ} (hS : IsCompact S)
    (hsupp : ∀ᵐ p ∂μ.prod μ, argDist p ∈ S) : 0 < volume S := by
  classical
  let m := μ.prod μ
  let M := ∫ p, Real.exp (-sqDist p) ∂m
  have hM : 0 < M := by
    apply integral_exp_pos
    refine (integrable_const (1 : ℝ)).mono' (by dsimp [sqDist]; fun_prop) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  let A := ∫ t, ‖kernel μ t‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_contra! hzero
  let ε := M ^ 2 / (A + 1)
  have hε : 0 < ε := div_pos (sq_pos_of_pos hM) (by positivity)
  obtain ⟨V, hSV, hV, hvol⟩ := S.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (hzero.trans_lt (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
  let U := V ∩ Metric.ball 0 R
  have hU : IsOpen U := hV.inter Metric.isOpen_ball
  have hSU : S ⊆ U := subset_inter hSV hR
  have hvolU : volume U < ENNReal.ofReal ε := (measure_mono inter_subset_left).trans_lt hvol
  have hfin : volume U ≠ ⊤ := hvolU.ne_top
  obtain ⟨u, hu, hrange, hsupport, h_one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hU hS.isClosed hSU
  have hcompact : HasCompactSupport u := by
    change IsCompact (closure (Function.support u))
    rw [hsupport]
    exact (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  let f : 𝓢(ℝ, ℂ) := (hcompact.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)
  have hf (x : ℝ) : f x = (u x : ℂ) := rfl
  have hmass : (∫ p, (Real.exp (-sqDist p) : ℂ) * f (argDist p) ∂m) = (M : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hsupp] with p hp
    rw [hf, (h_one _).mp hp, Complex.ofReal_one, mul_one]
  have htest := test_bound μ hK f
  rw [hmass, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM] at htest
  have hL : (∫ x, ‖f x‖ ^ 2) ≤ volume.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
      (f.memLp 2 (by norm_num) volume)) ?_ ?_
    · apply (integrable_indicator_iff hU.measurableSet).mpr
      exact integrableOn_const (C := (1 : ℝ)) hfin
    intro x
    change ‖f x‖ ^ 2 ≤ U.indicator 1 x
    rw [hf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hx := hrange (mem_range_self x)
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, Pi.one_apply]
      nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    · have hxz : u x = 0 := Function.notMem_support.mp (hsupport ▸ hxU)
      simp [hxU, hxz]
  have hle : M ^ 2 ≤ A * ε := htest.trans (mul_le_mul_of_nonneg_left
    (hL.trans (by simpa [measureReal_def, ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolU.le))) hA)
  dsimp [ε] at hle
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hle
  nlinarith [sq_pos_of_pos hM]

private theorem volume_distanceSet_pos_of_dimH_gt {d : ℕ} {E : Set (Space d)} (hE : IsCompact E)
    (hdim : ((d : ℝ≥0∞) + 1) / 2 < dimH E) : 0 < volume (FalconerDistanceSet.distanceSet E) := by
  obtain ⟨s, hs, hsd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hs' : ((d : ℝ) + 1) / 2 < (s : ℝ) := by
    have hr := (ENNReal.toReal_lt_toReal hs.ne_top ENNReal.coe_ne_top).2 hs
    have hsum : ((d : ℝ≥0∞) + 1).toReal = (d : ℝ) + 1 := by
      rw [ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    simpa only [ENNReal.toReal_div, hsum, ENNReal.toReal_ofNat, ENNReal.coe_toReal] using hr
  obtain ⟨τ, hτ, hτs⟩ := exists_between hs'
  have hspos : 0 < (s : ℝ) := lt_trans (by positivity) hs'
  obtain ⟨ν, hν, K, hK, hg⟩ := frostman hE (show 0 < s from hspos) hsd
  let μ := (ν : Measure (Space d))
  have hL := kernel_memLp μ hK hτ hτs hg
  let D := FalconerDistanceSet.distanceSet E
  have hc : Continuous scaledSq := by unfold scaledSq; fun_prop
  have hD : IsCompact D := FalconerDistanceSet.distanceSet_isCompact hE
  have hpair : ∀ᵐ p ∂μ.prod μ, p ∈ E ×ˢ E := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hE.measurableSet.prod hE.measurableSet)).2
    have hae : ∀ᵐ x ∂μ, x ∈ E := hν
    filter_upwards [hae] with x hx
    filter_upwards [hae] with y hy
    exact ⟨hx, hy⟩
  have hpos : 0 < volume (scaledSq '' D) := by
    apply positive_image μ hL (hD.image hc)
    filter_upwards [hpair] with p hp
    exact ⟨dist p.1 p.2, ⟨p.1, hp.1, p.2, hp.2, rfl⟩,
      by simp [scaledSq, argDist, sqDist, dist_eq_norm]⟩
  apply pos_iff_ne_zero.mpr
  intro hzero
  exact hpos.ne' (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := scaledSq) (by unfold scaledSq; fun_prop) hzero)

@[expose] public section

/-- **Statement of Falconer's distance set theorem.** This is the proposition that for every
integer $d \ge 2$ and every compact set $E \subseteq \mathbb{R}^d$ whose Hausdorff dimension is
strictly greater than $(d+1)/2$, the distance set $\{\|x - y\| : x, y \in E\}$ has positive
one-dimensional Lebesgue measure.

Source: GIOW, arXiv:1808.09346v1, introduction line 76, reporting Falconer (1985). -/
def falconer1985GeneralSufficiency : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E →
    ((d : ℝ≥0∞) + 1) / 2 < dimH E → 0 < volume (FalconerDistanceSet.distanceSet E)

/-- **Falconer's distance set theorem.** For every integer $d \ge 2$ and every compact set
$E \subseteq \mathbb{R}^d$ whose Hausdorff dimension is strictly greater than $(d+1)/2$, the
distance set $\{\|x - y\| : x, y \in E\}$ has positive one-dimensional Lebesgue measure.

Source: GIOW, arXiv:1808.09346v1, line 76, reporting Falconer (1985). -/
theorem falconer1985GeneralSufficiency_holds : falconer1985GeneralSufficiency := by
  -- Since `dimH E ≤ d`, the strict gap `(d + 1) / 2 < dimH E` already excludes `d = 0, 1`.
  intro d _hd E hE hdim
  exact volume_distanceSet_pos_of_dimH_gt hE hdim

end

end FalconerDistanceSetWanted
