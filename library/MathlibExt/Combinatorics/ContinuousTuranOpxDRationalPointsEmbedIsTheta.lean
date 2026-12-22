/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Algebra.Order.Floor.DivStep
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
import MathlibExt.Combinatorics.ContinuousTuranProjection

/-!
# Rational points of an embedded open planar set

The continuous Turán number of the rational points of a nonempty open planar set,
embedded with zero remaining coordinates, has order the volume of the ambient cube.
Finite rational grids and rectangle alteration give the planar lower bound, and projection
lifts it to higher dimensions.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.7.
-/

namespace MetaMathlibExt

open Set MeasureTheory

/-- The rational points of `P` embedded in $\mathbb{R}^{k+2}$: vectors whose first two
coordinates lie in `P`, whose remaining coordinates are zero, and all of whose coordinates are
rational. -/
@[expose] public def rationalPattern (k : ℕ) (P : Set (ℝ × ℝ)) : Set (Fin (k + 2) → ℝ) :=
  {v | (v 0, v 1) ∈ P ∧ (∀ i : Fin (k + 2), 2 ≤ (i : ℕ) → v i = 0) ∧
    ∀ i, ∃ q : ℚ, v i = q}

private theorem cube_upper (k : ℕ) (n : ℝ) (hn : 0 ≤ n) (P : Set (ℝ × ℝ)) :
    opxD (k + 2) n (rationalPattern k P) ≤ n ^ (k + 2) := by
  apply (opxD_le_iff (pow_nonneg hn _)).2
  intro S _ hSn _
  calc
    volume.real S ≤ volume.real (Icc (0 : Fin (k + 2) → ℝ) (fun _ => n)) :=
      measureReal_mono hSn isCompact_Icc.measure_ne_top
    _ = n ^ (k + 2) := by
      simp [measureReal_def, Real.volume_Icc_pi_toReal (show (0 : Fin (k + 2) → ℝ) ≤
        (fun _ => n) from fun _ => hn)]

private theorem cell_bound {r M : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u)
    (a b : ℚ) (P : Set (ℝ × ℝ))
    (hgrid : ∀ i j : Fin r, ((a : ℝ) + (i : ℕ) * u, (b : ℝ) + (j : ℕ) * u) ∈ P)
    (huq : ∃ q : ℚ, u = q) {E : Finset (Fin M × Fin M)}
    (hfree : ¬ ∃ R C : Finset (Fin M), R.card = r ∧ C.card = r ∧ R ×ˢ C ⊆ E) :
    (E.card : ℝ) * u ^ 2 ≤ opxD 2 (M * u) (rationalPattern 0 P) := by
  classical
  let cell (k : Fin M) := Ioo ((k : ℕ) * u) (((k : ℕ) + 1) * u)
  let box (e : Fin M × Fin M) : Set (Fin 2 → ℝ) :=
    {v | v 0 ∈ cell e.1 ∧ v 1 ∈ cell e.2}
  let S := ⋃ e ∈ E, box e
  have hopen (e : Fin M × Fin M) : IsOpen (box e) :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      (isOpen_Ioo.preimage (continuous_apply 1))
  have hcell {k : Fin M} {x : ℝ} (hx : x ∈ cell k) : x ∈ Icc 0 (M * u) := by
    have hk : ((k : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
    exact ⟨(mul_nonneg (by positivity) hu.le).trans hx.1.le,
      hx.2.le.trans (mul_le_mul_of_nonneg_right hk hu.le)⟩
  have hSn : S ⊆ Icc 0 (fun _ => M * u) := by
    intro v hv
    obtain ⟨e, _, hv⟩ := mem_iUnion₂.mp hv
    exact ⟨fun i => by fin_cases i <;> first | exact (hcell hv.1).1 | exact (hcell hv.2).1,
      fun i => by fin_cases i <;> first | exact (hcell hv.1).2 | exact (hcell hv.2).2⟩
  let idx (x : ℝ) := ⌊x / u⌋₊
  have hidx {k : Fin M} {x : ℝ} (hx : x ∈ cell k) : idx x = (k : ℕ) :=
    Nat.floor_eq_on_Ico _ _ ⟨(le_div_iff₀ hu).mpr hx.1.le, (div_lt_iff₀ hu).mpr hx.2⟩
  have hdisj : (E : Set (Fin M × Fin M)).PairwiseDisjoint box := by
    intro e _ e' _ he
    refine disjoint_left.mpr fun v hv hv' => he ?_
    exact Prod.ext (Fin.ext ((hidx hv.1).symm.trans (hidx hv'.1)))
      (Fin.ext ((hidx hv.2).symm.trans (hidx hv'.2)))
  have hbox (e : Fin M × Fin M) : volume (box e) = ENNReal.ofReal u ^ 2 := by
    have heq : box e = univ.pi (fun i : Fin 2 => cell (if i = 0 then e.1 else e.2)) := by
      ext v
      simp [box, Fin.forall_fin_two]
    rw [heq, volume_pi_pi, Fin.prod_univ_two]
    have hvol (k : Fin M) : volume (cell k) = ENNReal.ofReal u := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    simp [hvol, pow_two]
  have hvol : volume.real S = (E.card : ℝ) * u ^ 2 := by
    rw [measureReal_biUnion_finset hdisj (fun e _ => (hopen e).measurableSet)
      (fun e _ => by simp [hbox])]
    simp [measureReal_def, hbox, ENNReal.toReal_pow, hu.le]
  rw [← hvol]
  apply volumeReal_le_opxD (isOpen_biUnion fun e _ => hopen e) hSn
  rintro ⟨f, hf, hmem⟩
  let v (i j : Fin r) : Fin 2 → ℝ := ![(a : ℝ) + (i : ℕ) * u, (b : ℝ) + (j : ℕ) * u]
  have hv (i j : Fin r) : v i j ∈ rationalPattern 0 P := by
    refine ⟨hgrid i j, ?_, ?_⟩
    · intro l hl
      have := l.isLt
      omega
    · obtain ⟨q, rfl⟩ := huq
      intro l
      fin_cases l
      · exact ⟨a + (i : ℕ) * q, by simp [v]⟩
      · exact ⟨b + (j : ℕ) * q, by simp [v]⟩
  let z : Fin r := ⟨0, hr⟩
  let x (i : Fin r) := f 0 ((a : ℝ) + (i : ℕ) * u)
  let y (j : Fin r) := f 1 ((b : ℝ) + (j : ℕ) * u)
  have hxy (i j : Fin r) : ∃ e ∈ E, x i ∈ cell e.1 ∧ y j ∈ cell e.2 := by
    obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp (hmem (v i j) (hv i j))
    exact ⟨e, he, hve.1, hve.2⟩
  have hxlt (i : Fin r) : idx (x i) < M := by
    obtain ⟨e, _, he, _⟩ := hxy i z
    rw [hidx he]
    exact e.1.isLt
  have hylt (j : Fin r) : idx (y j) < M := by
    obtain ⟨e, _, _, he⟩ := hxy z j
    rw [hidx he]
    exact e.2.isLt
  let X (i : Fin r) : Fin M := ⟨idx (x i), hxlt i⟩
  let Y (j : Fin r) : Fin M := ⟨idx (y j), hylt j⟩
  have hXi : Function.Injective X := by
    apply StrictMono.injective
    intro i j hij
    have hstep : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hgap : u ≤ x j - x i := by
      have hlt : v i z 0 < v j z 0 := by dsimp [v]; nlinarith
      have hh := hf 0 (v j z) (hv j z) (v i z) (hv i z) hlt
      dsimp [v, x] at hh ⊢
      nlinarith
    exact Nat.floor_div_lt_floor_div_of_add_le hu (by
      obtain ⟨e, _, he, _⟩ := hxy i z
      exact (hcell he).1) (by linarith)
  have hYi : Function.Injective Y := by
    apply StrictMono.injective
    intro i j hij
    have hstep : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hgap : u ≤ y j - y i := by
      have hlt : v z i 1 < v z j 1 := by dsimp [v]; nlinarith
      have hh := hf 1 (v z j) (hv z j) (v z i) (hv z i) hlt
      dsimp [v, y] at hh ⊢
      nlinarith
    exact Nat.floor_div_lt_floor_div_of_add_le hu (by
      obtain ⟨e, _, _, he⟩ := hxy z i
      exact (hcell he).1) (by linarith)
  apply hfree
  refine ⟨Finset.univ.image X, Finset.univ.image Y, by simp [Finset.card_image_of_injective _ hXi],
    by simp [Finset.card_image_of_injective _ hYi], ?_⟩
  rintro e he
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_product.mp he).1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_product.mp he).2
  obtain ⟨e', he', hix, hjy⟩ := hxy i j
  have heq : e = e' := Prod.ext (hi.symm.trans (Fin.ext (hidx hix)))
    (hj.symm.trans (Fin.ext (hidx hjy)))
  exact heq ▸ he'

private theorem rational_rectangle {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hne : P.Nonempty) :
    ∃ a b δ : ℚ, 0 < (δ : ℝ) ∧ ∀ r : ℕ, 0 < r → ∀ i j : Fin r,
      ((a : ℝ) + (i : ℕ) * ((δ : ℝ) / r),
        (b : ℝ) + (j : ℕ) * ((δ : ℝ) / r)) ∈ P := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hP.mem_nhds hp)
  obtain ⟨al, au, ⟨hpa, hpu⟩, hA⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨bl, bu, ⟨hpb, hpv⟩, hB⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨a, ha, hap⟩ := exists_rat_btwn hpa
  obtain ⟨b, hb, hbp⟩ := exists_rat_btwn hpb
  obtain ⟨δ, hδ, hδsmall⟩ := exists_rat_btwn
    (lt_min (sub_pos.mpr (hap.trans hpu)) (sub_pos.mpr (hbp.trans hpv)))
  refine ⟨a, b, δ, hδ, ?_⟩
  intro r hr i j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hi : ((i : ℕ) : ℝ) < r := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℝ) < r := by exact_mod_cast j.isLt
  have hid : ((i : ℕ) : ℝ) * ((δ : ℝ) / r) < δ := by
    exact (mul_lt_mul_of_pos_right hi (div_pos hδ hr0)).trans_eq (mul_div_cancel₀ _ hr0.ne')
  have hjd : ((j : ℕ) : ℝ) * ((δ : ℝ) / r) < δ := by
    exact (mul_lt_mul_of_pos_right hj (div_pos hδ hr0)).trans_eq (mul_div_cancel₀ _ hr0.ne')
  apply hUV
  exact ⟨hA ⟨by
      nlinarith [mul_nonneg (Nat.cast_nonneg (i : ℕ)) (div_nonneg hδ.le hr0.le)],
      by linarith [(lt_min_iff.mp hδsmall).1]⟩,
    hB ⟨by
      nlinarith [mul_nonneg (Nat.cast_nonneg (j : ℕ)) (div_nonneg hδ.le hr0.le)],
      by linarith [(lt_min_iff.mp hδsmall).2]⟩⟩

private theorem grid_numeric (r : ℕ) (hr : 2 ≤ r) :
    ((r * r : ℕ) : ℝ) ^ 2 / Real.exp 4 ≤
      ((r * r : ℕ) : ℝ) ^ ((2 : ℝ) - 2 / (r + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hM : (0 : ℝ) < (r * r : ℕ) := by positivity
  have hlog : Real.log ((r * r : ℕ) : ℝ) = 2 * Real.log r := by
    rw [Nat.cast_mul, Real.log_mul hr0.ne' hr0.ne']
    ring
  have hle : Real.log ((r * r : ℕ) : ℝ) * 2 - 4 ≤
      Real.log ((r * r : ℕ) : ℝ) * (2 - 2 / (r + 1)) := by
    rw [hlog]
    have hq : Real.log r / (r + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith [Real.log_le_sub_one_of_pos hr0]
    have heq : 2 * Real.log r * (2 - 2 / (r + 1)) =
        2 * Real.log r * 2 - 4 * (Real.log r / (r + 1)) := by ring
    rw [heq]
    linarith
  have hh := Real.exp_le_exp.mpr hle
  rw [Real.exp_sub, ← Real.rpow_def_of_pos hM, ← Real.rpow_def_of_pos hM] at hh
  simpa only [Real.rpow_two] using hh

private theorem planar_lower {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hne : P.Nonempty) :
    ∀ᶠ n : ℝ in Filter.atTop, n ^ 2 / (8 * Real.exp 4) ≤
      opxD 2 n (rationalPattern 0 P) := by
  obtain ⟨a, b, δ, hδ, hgrid⟩ := rational_rectangle hP hne
  filter_upwards [Filter.eventually_ge_atTop (2 * (δ : ℝ))] with n hn
  have hn0 : 0 < n := (by positivity : 0 < 2 * (δ : ℝ)).trans_le hn
  let r : ℕ := ⌊n / (δ : ℝ)⌋₊
  have hr : 2 ≤ r := (Nat.le_floor_iff (div_nonneg hn0.le hδ.le)).2
    ((le_div_iff₀ hδ).2 (by norm_num; exact hn))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let u : ℝ := (δ : ℝ) / r
  have hu : 0 < u := div_pos hδ hr0
  obtain ⟨E, hE, hsize⟩ := exists_large_Jrr_free_cells hr (by nlinarith : 1 ≤ r * r)
  have hbound := cell_bound (by omega : 0 < r) hu a b P
    (hgrid r (by omega)) ⟨δ / r, by simp [u]⟩ hE
  have hside : ((r * r : ℕ) : ℝ) * u = (δ : ℝ) * r := by
    dsimp [u]
    push_cast
    field_simp
  rw [hside] at hbound
  have hnum : ((δ : ℝ) * r) ^ 2 / (2 * Real.exp 4) ≤ (E.card : ℝ) * u ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (grid_numeric r hr) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hsize)
      (sq_nonneg u)
    apply le_trans (le_of_eq ?_) hh
    dsimp [u]
    push_cast
    field_simp
  have hrn : (δ : ℝ) * r ≤ n := by
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hn0.le hδ.le)) hδ.le).trans_eq
      (mul_div_cancel₀ _ hδ.ne')
  have hnr : n ≤ 2 * ((δ : ℝ) * r) := by
    have hh := Nat.lt_floor_add_one (n / (δ : ℝ))
    have hh' : n < ((r : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hh
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  calc
    n ^ 2 / (8 * Real.exp 4) ≤ ((δ : ℝ) * r) ^ 2 / (2 * Real.exp 4) := by
      calc
        _ ≤ (2 * ((δ : ℝ) * r)) ^ 2 / (8 * Real.exp 4) :=
          div_le_div_of_nonneg_right ((sq_le_sq₀ hn0.le (by positivity)).2 hnr) (by positivity)
        _ = _ := by ring
    _ ≤ opxD 2 ((δ : ℝ) * r) (rationalPattern 0 P) := hnum.trans hbound
    _ ≤ opxD 2 n (rationalPattern 0 P) := opxD_mono_left _ hrn

private theorem init_rationalPattern (k : ℕ) (P : Set (ℝ × ℝ)) :
    Fin.init '' rationalPattern (k + 1) P = rationalPattern k P := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hw.1, fun i hi => hw.2.1 i.castSucc hi, fun i => hw.2.2 i.castSucc⟩
  · intro hv
    let w : Fin (k + 2 + 1) → ℝ := Fin.snoc v (0 : ℝ)
    refine ⟨w, ⟨?_, ?_, ?_⟩, by simp [w]⟩
    · change (w (0 : Fin (k + 2)).castSucc, w (1 : Fin (k + 2)).castSucc) ∈ P
      simpa only [w, Fin.snoc_castSucc] using hv.1
    · intro i hi
      refine Fin.lastCases (motive := fun i => 2 ≤ (i : ℕ) → w i = 0)
        (fun _ => ?_) (fun j hj => ?_) i hi
      · simp [w]
      · simpa only [w, Fin.snoc_castSucc] using hv.2.1 j hj
    · intro i
      refine Fin.lastCases (motive := fun i => ∃ q : ℚ, w i = q)
        ⟨0, by simp [w]⟩ (fun j => ?_) i
      simpa only [w, Fin.snoc_castSucc] using hv.2.2 j

/-- For a nonempty open planar set `P`, eventually as the real number $n$ tends to infinity,
$n^{k+2}/(8e^4)$ is at most `opxD (k + 2) n (rationalPattern k P)`. -/
public theorem dimension_lower (k : ℕ) {P : Set (ℝ × ℝ)}
    (hP : IsOpen P) (hne : P.Nonempty) :
    ∀ᶠ n : ℝ in Filter.atTop, n ^ (k + 2) / (8 * Real.exp 4) ≤
      opxD (k + 2) n (rationalPattern k P) := by
  induction k with
  | zero => exact planar_lower hP hne
  | succ k ih =>
    filter_upwards [ih, Filter.eventually_ge_atTop (0 : ℝ)] with n hlow hn
    calc
      n ^ (k + 1 + 2) / (8 * Real.exp 4) = n * (n ^ (k + 2) / (8 * Real.exp 4)) := by
        rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ]
        ring
      _ ≤ n * opxD (k + 2) n (rationalPattern k P) := mul_le_mul_of_nonneg_left hlow hn
      _ ≤ opxD (k + 1 + 2) n (rationalPattern (k + 1) P) := by
        rw [← init_rationalPattern k P]
        exact mul_opxD_init_le n _

/-- **Rational points of an embedded open planar set.** Let $m$ be a natural number and let
$P \subseteq \mathbb{R}^2$ be a nonempty open set. Let
$P' = P \times \{0\}^{m+1} \subseteq \mathbb{R}^{m+3}$, and let $Q_{P'}$ be the set of points of
$P'$ all of whose coordinates are rational. Then $\mathrm{opx}(n, Q_{P'}, m + 3) = \Theta(n^{m+3})$
as the real number $n$ tends to infinity.

Nonemptiness is an additional hypothesis here.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.7
(`integers-2024-A1-cor-5-7`). -/
public theorem opxD_rational_points_embed_isTheta (m : ℕ) {P : Set (ℝ × ℝ)}
    (hP : IsOpen P) (hne : P.Nonempty) :
    (fun n : ℝ => opxD (m + 3) n {v | (v 0, v 1) ∈ P ∧
        (∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = q}) =Θ[Filter.atTop]
      (fun n : ℝ => n ^ (m + 3))
    := by
  change (fun n : ℝ => opxD (m + 3) n (rationalPattern (m + 1) P)) =Θ[Filter.atTop]
    (fun n : ℝ => n ^ (m + 3))
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound (8 * Real.exp 4) ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with n hn
    simpa only [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (pow_nonneg hn _),
      one_mul] using cube_upper (m + 1) n hn P
  · filter_upwards [dimension_lower (m + 1) hP hne,
      Filter.eventually_ge_atTop (0 : ℝ)] with n hlow hn
    rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (pow_nonneg hn _)]
    have hh := (div_le_iff₀ (show 0 < 8 * Real.exp 4 by positivity)).mp hlow
    simpa only [mul_comm] using hh

end MetaMathlibExt
