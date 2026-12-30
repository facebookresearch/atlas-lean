/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds
import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Gaussian

/-! # Replacing the Gaussian switches by independent bonds -/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open MathlibExt.Probability.ProductBondPercolation
open scoped RealInnerProductSpace

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι) (Λ : Finset G) {N : ℕ}

open Classical in
private def patch (x : G) (j : ℕ) :=
  (edges P Λ).filter fun e => ∃ y ∈ e, P.wordLength (x⁻¹ * y) ≤ 2 * j + 1

private def graph (A : Finset (Sym2 G)) := fromEdgeSet (A : Set (Sym2 G))

private lemma extend_exits {A B : Finset (Sym2 G)} (h : A ⊆ B) (ha : exits Λ A) : exits Λ B := by
  obtain ⟨y, hy, hh⟩ := ha
  exact ⟨y, hy, hh.mono (fromEdgeSet_mono h)⟩

-- Edges entirely outside the volume are immaterial for first exit.
private def loose (A : Finset (Sym2 G)) :=
  fromEdgeSet {e | e ∈ A ∨ ∀ y ∈ e, y ∉ Λ}

private lemma loose_exit (A : Finset (Sym2 G)) (y : G) (hy : y ∉ Λ)
    (h : (loose Λ A).Reachable 1 y) : exits Λ A := by
  by_contra hn
  have aux {u v : G} (w : (loose Λ A).Walk u v) (hu : (graph A).Reachable 1 u) :
      (graph A).Reachable 1 v := by
    induction w with
    | nil => exact hu
    | @cons u v z huv w ih =>
      obtain ⟨he, hne⟩ := (fromEdgeSet_adj _).mp huv
      have ha : s(u, v) ∈ A := he.resolve_right fun h' => hn ⟨u, h' u (by simp), hu⟩
      have hb : (graph A).Adj u v := (fromEdgeSet_adj _).mpr ⟨ha, hne⟩
      exact ih (hu.trans hb.reachable)
  exact hn ⟨y, hy, h.elim fun w => aux w .rfl⟩

open Classical in
omit [Group G] in
private lemma first_touch (A T : Finset (Sym2 G)) {u v : G}
    (w : (graph (A ∪ T)).Walk u v) :
    (graph A).Reachable u v ∨ ∃ y, (graph A).Reachable u y ∧ ∃ e ∈ T, y ∈ e := by
  induction w with
  | nil => exact Or.inl .rfl
  | @cons x y z h w ih =>
    obtain ⟨he, hn⟩ := (fromEdgeSet_adj _).mp h
    rcases mem_union.mp he with hA | hT
    · have ha : (graph A).Adj x y := (fromEdgeSet_adj _).mpr ⟨hA, hn⟩
      rcases ih with h' | ⟨v, hv, h'⟩
      · exact Or.inl (ha.reachable.trans h')
      · exact Or.inr ⟨v, ha.reachable.trans hv, h'⟩
    · exact Or.inr ⟨x, .rfl, _, hT, by simp⟩

private lemma arm (x : G) (j : ℕ) (y : G) (h : ∃ e ∈ patch P Λ x j, y ∈ e) :
    ∃ B ⊆ patch P Λ x j, B.card ≤ 2 * j + 2 ∧ (loose Λ B).Reachable x y := by
  classical
  have hlen : P.wordLength (x⁻¹ * y) ≤ 2 * j + 2 := by
    obtain ⟨e, he, hy⟩ := h
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hy
    obtain ⟨he', u, hu, hdist⟩ := mem_filter.mp he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · omega
    · have hstep := ((step_iff P _ _).mp ((mem_edges P).mp he').1.symm).2
      have ht := P.wordLength_mul_le (x⁻¹ * u) (u⁻¹ * y)
      rw [mul_assoc, mul_inv_cancel_left] at ht
      omega
  obtain ⟨l, hl, he⟩ := (P.wordLength_le_iff _).mp hlen
  suffices ∃ B ⊆ patch P Λ x j, B.card ≤ l.length ∧
      (loose Λ B).Reachable x (x * P.wordProd l) by
    obtain ⟨B, hb, hc, hr⟩ := this
    exact ⟨B, hb, hc.trans hl, by simpa [he] using hr⟩
  clear he
  induction l using List.reverseRecOn with
  | nil => exact ⟨∅, empty_subset _, le_rfl, by simp⟩
  | append_singleton l a ih =>
    let u := x * P.wordProd l
    let v := u * P.wordProd [a]
    rw [List.length_append, List.length_singleton] at hl ⊢
    rw [P.wordProd_append, ← mul_assoc]
    obtain ⟨B, hb, hc, hr⟩ := ih (by omega)
    have hd : P.wordLength (x⁻¹ * u) ≤ 2*j+1 := by
      unfold u; rw [inv_mul_cancel_left]
      exact (P.wordLength_wordProd_le _).trans (by omega)
    by_cases he : u = v
    · refine ⟨B, hb, hc.trans (Nat.le_succ _), ?_⟩
      change (loose Λ B).Reachable x v
      rw [← he]; exact hr
    have had : (mulCayley (Set.range P.val)).Adj u v := by
      refine (step_iff P _ _).mpr ⟨he, ?_⟩
      unfold v; rw [inv_mul_cancel_left]; exact P.wordLength_wordProd_le _
    by_cases ht : u ∈ Λ ∨ v ∈ Λ
    · have hm : s(u, v) ∈ patch P Λ x j := mem_filter.mpr
        ⟨(mem_edges P).mpr ⟨had, ht⟩, u, by simp, hd⟩
      let C := insert s(u, v) B
      have hl' : loose Λ B ≤ loose Λ C := fromEdgeSet_mono fun e h =>
        Or.imp_left (fun h => mem_insert_of_mem h) h
      have ha : (loose Λ C).Adj u v := (fromEdgeSet_adj _).mpr ⟨Or.inl (mem_insert_self _ _), he⟩
      exact ⟨C, insert_subset hm hb, (card_insert_le _ _).trans (by omega),
        (hr.mono hl').trans ha.reachable⟩
    · have ha : (loose Λ B).Adj u v := by
        refine (fromEdgeSet_adj _).mpr ⟨Or.inr ?_, he⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> tauto
      exact ⟨B, hb, hc.trans (Nat.le_succ _), hr.trans ha.reachable⟩

open Classical in
private lemma short_bridge (x : G) (j : ℕ) (A : Finset (Sym2 G))
    (h : exits Λ (A ∪ patch P Λ x j)) :
    ∃ B ⊆ patch P Λ x j, B.card ≤ 4 * (j + 1) ∧ exits Λ (A ∪ B) := by
  by_cases ha : exits Λ A
  · exact ⟨∅, empty_subset _, Nat.zero_le _, by simpa⟩
  obtain ⟨y, hy, ⟨w⟩⟩ := h
  rcases first_touch _ _ w with h' | ⟨u, hu, h⟩
  · exact (ha ⟨y, hy, h'⟩).elim
  rcases first_touch _ _ w.reverse with h' | ⟨v, hv, h'⟩
  · exact (ha ⟨y, hy, h'.symm⟩).elim
  obtain ⟨B, hb, hbc, hbu⟩ := arm P Λ x j u h
  obtain ⟨C, hc, hcc, hcv⟩ := arm P Λ x j v h'
  let D := A ∪ (B ∪ C)
  have hA : graph A ≤ loose Λ D := fromEdgeSet_mono fun e he => Or.inl (mem_union_left _ he)
  have hB : loose Λ B ≤ loose Λ D := fromEdgeSet_mono fun e he =>
    Or.imp_left (fun h => mem_union_right _ (mem_union_left _ h)) he
  have hC : loose Λ C ≤ loose Λ D := fromEdgeSet_mono fun e he =>
    Or.imp_left (fun h => mem_union_right _ (mem_union_right _ h)) he
  refine ⟨B ∪ C, union_subset hb hc, (card_union_le _ _).trans (by omega), loose_exit Λ D y hy ?_⟩
  exact (((hu.mono hA).trans (hbu.mono hB).symm).trans (hcv.mono hC)).trans (hv.mono hA).symm

open MetaMathlibExt

omit [Group G] in
private lemma noise_prob (D : Set (Noise Λ N)) (hD : MeasurableSet D) :
    (stdGaussian _).real D = ∫ z, D.indicator stdGaussianPDFReal z := by
  rw [← integral_indicator_one hD, stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_stdGaussianPDFReal.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ D <;> simp [hz, ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg _)])

omit [Group G] in
private theorem tilt (w : Noise Λ N) (D : Set (Noise Λ N)) (hD : MeasurableSet D)
    (hm : ∀ z, ∀ t : ℝ, 0 ≤ t → z + t • w ∈ D → z ∈ D) {a t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian _).real {z | z ∈ D ∧ a < ⟪w, z⟫} ≤
      Real.exp (t ^ 2 * ‖w‖ ^ 2 / 2 - t * a) * (stdGaussian _).real D := by
  let E := {z | z ∈ D ∧ a < ⟪w, z⟫}
  let c := Real.exp (t ^ 2 * ‖w‖ ^ 2 / 2 - t * a)
  have he : MeasurableSet E := by
    rw [show E = D ∩ {z | a < ⟪w, z⟫} from rfl]
    exact hD.inter (measurableSet_lt measurable_const (by fun_prop))
  rw [noise_prob Λ E he, noise_prob Λ D hD, ← integral_const_mul,
    ← integral_add_right_eq_self (E.indicator stdGaussianPDFReal) (t • w)]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun z => Set.indicator_nonneg
      (fun _ _ => stdGaussianPDFReal_nonneg _) _
  · exact (integrable_stdGaussianPDFReal.indicator hD).const_mul _
  refine Filter.Eventually.of_forall fun z => ?_
  change E.indicator stdGaussianPDFReal (z + t • w) ≤ c * D.indicator stdGaussianPDFReal z
  by_cases hz : z + t • w ∈ E
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hm z t ht hz.1)]
    unfold c stdGaussianPDFReal
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (show a ≤ ⟪w, z + t • w⟫ from hz.2.le) ht
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
    linarith
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg
      (fun _ _ => stdGaussianPDFReal_nonneg _) _)

open Classical in
private def active (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (z : Noise Λ N) := (edges P Λ).filter fun e =>
  ∃ a ∈ T, a.2.val ∈ e ∧ threshold A a.1.val < ⟪w a, z⟫

open Classical in
private def win (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (U : Finset (Sym2 G)) := {z | exits Λ (U ∪ active P Λ w A T z)}

private lemma measurable_win (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (U : Finset (Sym2 G)) : MeasurableSet (win P Λ w A T U) := by
  classical
  let W := edges P Λ
  let F := active P Λ w A T
  have hb (e) : MeasurableSet {z | e ∈ F z} := by
    simp only [F, active, mem_filter, Set.ofPred_and, Set.ofPred_exists]
    refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun b =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_))
    exact measurableSet_lt measurable_const (by fun_prop)
  have he (B : Finset (Sym2 G)) (hB : B ⊆ W) : MeasurableSet {z | F z = B} := by
    have eq : {z | F z = B} = ⋂ e ∈ W, {z | e ∈ F z ↔ e ∈ B} := by
      ext z
      rw [Set.mem_iInter₂, Set.mem_ofPred_eq]
      constructor
      · intro h e _; simp only [Set.mem_ofPred_eq, h]
      · intro h; ext e
        by_cases he : e ∈ W
        · exact h e he
        · exact iff_of_false (notMem_mono (show F z ⊆ W from filter_subset _ _) he)
            (notMem_mono hB he)
    rw [eq]
    apply MeasurableSet.biInter W.countable_toSet
    intro e _
    by_cases hm : e ∈ B
    · simpa only [hm, iff_true] using hb e
    · simpa only [hm, iff_false, Set.compl_ofPred] using (hb e).compl
  let S := W.powerset.filter fun B => exits Λ (U ∪ B)
  have eq : win P Λ w A T U = ⋃ B ∈ S, {z | F z = B} := by
    ext z
    rw [Set.mem_iUnion₂]
    constructor
    · intro h; exact ⟨F z, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h⟩, rfl⟩
    · rintro ⟨B, hB, hz⟩
      change F z = B at hz
      rw [← hz] at hB
      exact (mem_filter.mp hB).2
  rw [eq]
  exact MeasurableSet.biUnion S.countable_toSet fun B hB =>
    he B (mem_powerset.mp (mem_filter.mp hB).1)

private lemma as_win (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (p : Sym2 G → ℝ) (z : Noise Λ N) :
    chance (edges P Λ) (switched Λ w A T p z) (exits Λ) =
      chance (edges P Λ) p (fun U => z ∈ win P Λ w A T U) := by
  classical
  exact force _ p (exits Λ) (fun e => ∃ a ∈ T, a.2.val ∈ e ∧ threshold A a.1.val < ⟪w a, z⟫)

open Classical in
private lemma shifted {w : Fin N × Λ → Noise Λ N} {A C : ℝ} (hw : localField P Λ w C)
    (T : Finset (Fin N × Λ)) (a : Fin N × Λ) (U : Finset (Sym2 G)) :
    let D := win P Λ w A T (U ∪ patch P Λ a.2 a.1) \ win P Λ w A T U
    ∀ z, ∀ t : ℝ, 0 ≤ t → z + t • w a ∈ D → z ∈ D := by
  intro D z t ht hz
  have hv (b : Fin N × Λ) : ⟪w b, z + t • w a⟫ = ⟪w b, z⟫ + t * ⟪w a, w b⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (w a)]
  constructor
  · refine extend_exits Λ ?_ hz.1
    intro e he
    rcases mem_union.mp he with hu | he
    · exact mem_union_left _ hu
    obtain ⟨he, b, hb, hm, hf⟩ := mem_filter.mp he
    by_cases hd : P.wordLength (a.2.val⁻¹ * b.2.val) ≤ 2 * a.1.val + 1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, b.2, hm, hd⟩))
    rw [hv, hw.2.2 a b (not_le.mp hd), mul_zero, add_zero] at hf
    exact mem_union_right _ (mem_filter.mpr ⟨he, b, hb, hm, hf⟩)
  · intro h
    refine hz.2 (extend_exits Λ (union_subset_union (Subset.refl U) ?_) h)
    intro e he
    obtain ⟨he, b, hb, hm, hf⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he, b, hb, hm, ?_⟩
    rw [hv]
    exact hf.trans_le (le_add_of_nonneg_right (mul_nonneg ht (hw.2.1 _ _)))

-- Only configurations pivotal for the full patch can be lost. Tilting a single
-- Gaussian coordinate preserves every unrelated patch, even for correlated switches.
open Classical in
private lemma loss {w : Fin N × Λ → Noise Λ N} {A B C : ℝ} (hw : localField P Λ w C)
    (hc : 0 < C) (ha : 0 < A) (hab : 8 * B * C ≤ A ^ 2) (T : Finset (Fin N × Λ))
    (a : Fin N × Λ) (U : Finset (Sym2 G)) :
    let D := win P Λ w A T (U ∪ patch P Λ a.2 a.1) \ win P Λ w A T U
    let μ := stdGaussian (Noise Λ N)
    μ.real (win P Λ w A (insert a T) U) ≤ μ.real (win P Λ w A T U) +
      Real.exp (-B * (a.1.val + 1)) ^ (4 * (a.1.val + 1)) * μ.real D := by
  intro D μ
  have hD : MeasurableSet D := (measurable_win P Λ _ _ _ _).diff (measurable_win P Λ _ _ _ _)
  let k : ℝ := a.1.val + 1
  let c := threshold A a.1.val
  let t := A * k^6 / C
  have hk : 1 ≤ k := by unfold k; simp
  have hp : 0 < k := zero_lt_one.trans_le hk
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : win P Λ w A (insert a T) U ⊆ win P Λ w A T U ∪ {z | z ∈ D ∧ c < ⟪w a, z⟫} := by
    intro z hz
    by_cases h : z ∈ win P Λ w A T U
    · exact Or.inl h
    right
    have sub : active P Λ w A (insert a T) z ⊆ patch P Λ a.2 a.1 ∪ active P Λ w A T z := by
      intro e he
      obtain ⟨hedge, b, hb, hm, hf⟩ := mem_filter.mp he
      rcases mem_insert.mp hb with rfl | hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hedge, b.2.val, hm, by simp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hedge, b, hb, hm, hf⟩)
    refine ⟨⟨extend_exits Λ ?_ hz, h⟩, ?_⟩
    · rw [union_assoc]; exact union_subset_union (Subset.refl U) sub
    · by_contra! hle
      apply h
      refine extend_exits Λ (union_subset_union (Subset.refl U) ?_) hz
      intro e he
      obtain ⟨he, b, hb, hm, hf⟩ := mem_filter.mp he
      rcases mem_insert.mp hb with rfl | hb
      · exact (not_lt.mpr hle hf).elim
      · exact mem_filter.mpr ⟨he, b, hb, hm, hf⟩
  apply ((measureReal_mono hu).trans (measureReal_union_le _ _)).trans
  apply add_le_add le_rfl
  apply (tilt Λ (w a) D hD (shifted P Λ hw T a U) ht).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  change t^2 * ‖w a‖^2 / 2 - t * (A / k^2) ≤ 4 * k * (-B * k)
  have hd : ‖w a‖^2 ≤ C / k^8 := hw.1 a
  calc
    _ ≤ t^2 * (C / k^8) / 2 - t * (A / k^2) := by gcongr
    _ = -(A^2 / (2*C)) * k^4 := by unfold t; field_simp; ring
    _ ≤ -(4 * B) * k^2 := by
      have he : 4 * B ≤ A^2 / (2*C) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide)) (by positivity))
    _ = _ := by ring

private def value (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (p : Sym2 G → ℝ) :=
  ∫ z, chance (edges P Λ) (switched Λ w A T p z) (exits Λ) ∂stdGaussian _

open Classical in
private lemma value_sum (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (p : Sym2 G → ℝ) :
    value P Λ w A T p = ∑ U ∈ (edges P Λ).powerset,
      (∏ e ∈ edges P Λ, if e ∈ U then p e else 1 - p e) *
        (stdGaussian _).real (win P Λ w A T U) := by
  let W := edges P Λ
  let mass := fun U : Finset (Sym2 G) => ∏ e ∈ W, if e ∈ U then p e else 1 - p e
  let μ := stdGaussian (Noise Λ N)
  let f := fun U => (win P Λ w A T U).indicator (1 : Noise Λ N → ℝ)
  have hf (U) : Integrable (f U) μ :=
    (integrable_const _).indicator (measurable_win P Λ w A T U)
  have he (z) : chance W (switched Λ w A T p z) (exits Λ) =
      ∑ U ∈ W.powerset, mass U * f U z := by
    rw [as_win, chance_sum]
    apply sum_congr rfl
    intro U _
    by_cases hz : z ∈ win P Λ w A T U <;> simp [f, hz, mass, W]
  change (∫ z, chance W (switched Λ w A T p z) (exits Λ) ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun U _ => (hf U).const_mul (mass U))]
  exact sum_congr rfl fun U _ => by
    rw [integral_const_mul, integral_indicator_one (measurable_win P Λ w A T U)]

private lemma supersets {E : Type} (W : Finset E) (q : E → ℝ) (S : Finset E) (hs : S ⊆ W) :
    chance W q (fun V => S ⊆ V) = ∏ e ∈ S, q e := by
  classical
  induction W using Finset.induction_on generalizing S with
  | empty =>
    have he := subset_empty.mp hs
    subst S; simp [chance]
  | insert a W ha ih =>
    rw [chance_insert ha]
    by_cases hm : a ∈ S
    · have hsub : S.erase a ⊆ W := by
        intro e he
        exact (mem_insert.mp (hs (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
      have hz : chance W q (fun V => S ⊆ V) = 0 := by
        apply sum_eq_zero
        intro V hv
        exact ite_eq_right (fun ht => ha (mem_powerset.mp hv (ht hm)))
      have he : (fun V : Finset E => S ⊆ insert a V) = fun V => S.erase a ⊆ V := by
        ext V
        constructor
        · intro h e he
          exact (mem_insert.mp (h (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
        · intro h e he
          by_cases he' : e = a
          · simp [he']
          exact mem_insert_of_mem (h (mem_erase.mpr ⟨he', he⟩))
      rw [hz, he, ih _ hsub, mul_zero, zero_add, mul_prod_erase _ _ hm]
    · have hsub : S ⊆ W := fun e he =>
        (mem_insert.mp (hs he)).resolve_left (by rintro rfl; contradiction)
      have he : (fun V : Finset E => S ⊆ insert a V) = fun V => S ⊆ V := by
        ext V
        exact ⟨fun h e he => (mem_insert.mp (h he)).resolve_left (by rintro rfl; contradiction),
          fun h => h.trans (subset_insert _ _)⟩
      rw [he, ih S hsub]; ring

open Classical in
private lemma gain (w : Fin N × Λ → Noise Λ N) (A : ℝ) (T : Finset (Fin N × Λ))
    (a : Fin N × Λ) (U : Finset (Sym2 G)) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (z : Noise Λ N) :
    let L := patch P Λ a.2 a.1
    let D := win P Λ w A T (U ∪ L) \ win P Λ w A T U
    (win P Λ w A T U).indicator (1 : Noise Λ N → ℝ) z +
        q ^ (4 * (a.1.val + 1)) * D.indicator 1 z ≤
      chance (edges P Λ) (fun e => if e ∈ L then q else 0)
        (fun V => z ∈ win P Λ w A T (U ∪ V)) := by
  intro L D
  let W := edges P Λ
  let r := fun e => if e ∈ L then q else 0
  have hr : ∀ e ∈ W, r e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e _; unfold r; split
    · exact ⟨hq, hq'⟩
    · exact ⟨le_rfl, zero_le_one⟩
  by_cases h : z ∈ win P Λ w A T U
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show z ∉ D from fun h' => h'.2 h),
      mul_zero, add_zero, Pi.one_apply, ← chance_full W r]
    exact chance_mono_event hr fun V _ _ => extend_exits Λ
      (union_subset_union (subset_union_left (s₂ := V)) (Subset.refl _)) h
  rw [Set.indicator_of_notMem h, zero_add]
  by_cases hd : z ∈ D
  · rw [Set.indicator_of_mem hd, Pi.one_apply, mul_one]
    let Y := active P Λ w A T z
    have he : exits Λ (U ∪ Y ∪ L) := by rw [union_right_comm]; exact hd.1
    obtain ⟨B, hb, hc, hw⟩ := short_bridge P Λ a.2 a.1 (U ∪ Y) he
    have hb' : B ⊆ W := hb.trans (filter_subset _ _)
    have hp : chance W r (fun V => B ⊆ V) = q ^ B.card := by
      rw [supersets W r B hb', ← prod_const]
      exact prod_congr rfl fun e he => ite_eq_left (hb he)
    apply (pow_le_pow_of_le_one hq hq' hc).trans
    rw [← hp]
    apply chance_mono_event hr
    intro V _ hv
    change exits Λ (U ∪ V ∪ Y)
    rw [union_right_comm]
    exact extend_exits Λ (union_subset_union (Subset.refl _) hv) hw
  · rw [Set.indicator_of_notMem hd, mul_zero]
    exact (chance_bounds hr _).1

open Classical in
private theorem sprinkle {w : Fin N × Λ → Noise Λ N} {A B C : ℝ} (hw : localField P Λ w C)
    (hc : 0 < C) (ha : 0 < A) (hb : 0 < B) (hab : 8 * B * C ≤ A ^ 2)
    (T : Finset (Fin N × Λ)) (a : Fin N × Λ) (p : Sym2 G → ℝ)
    (hp : ∀ e ∈ edges P Λ, p e ∈ Set.Icc (0 : ℝ) 1) :
    value P Λ w A (insert a T) p ≤ value P Λ w A T (fun e =>
      if e ∈ patch P Λ a.2 a.1 then p e + (1 - p e) * Real.exp (-B * (a.1.val + 1)) else p e) := by
  let W := edges P Λ
  let L := patch P Λ a.2 a.1
  let q := Real.exp (-B * (a.1.val + 1))
  let k := 4 * (a.1.val + 1)
  let r := fun e => if e ∈ L then q else 0
  let p' := fun e => p e + (1 - p e) * r e
  let μ := stdGaussian (Noise Λ N)
  let F := win P Λ w A T
  let D := fun U => F (U ∪ L) \ F U
  let mass := fun U : Finset (Sym2 G) => ∏ e ∈ W, if e ∈ U then p e else 1 - p e
  let f := fun U z => mass U * ((F U).indicator (1 : Noise Λ N → ℝ) z +
    q ^ k * (D U).indicator 1 z)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))
  have hr (e) : r e ∈ Set.Icc (0 : ℝ) 1 := by
    unfold r; split
    · exact ⟨hq, hq'⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hp' (e) (he : e ∈ W) : p' e ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hu, hv⟩ := hp e he
    exact ⟨add_nonneg hu (mul_nonneg (sub_nonneg.mpr hv) (hr e).1), by
      unfold p'; nlinarith [(hr e).2]⟩
  have hF (U) : MeasurableSet (F U) := measurable_win P Λ w A T U
  have hD (U) : MeasurableSet (D U) := (hF _).diff (hF _)
  have hi {E : Set (Noise Λ N)} (h : MeasurableSet E) :
      Integrable (E.indicator (1 : Noise Λ N → ℝ)) μ := (integrable_const _).indicator h
  have hf (U) : Integrable (f U) μ :=
    ((hi (hF U)).add ((hi (hD U)).const_mul (q ^ k))).const_mul _
  have hv : Integrable (fun z => chance W (switched Λ w A T p' z) (exits Λ)) μ :=
    integrable_chance μ W _ (fun e _ => switched_meas Λ w A T p' e)
      (fun z e he => switched_bounds Λ _ _ _ z (hp' _ he)) _
  have heq : (fun e => if e ∈ patch P Λ a.2 a.1 then p e + (1 - p e) *
      Real.exp (-B * (a.1.val + 1)) else p e) = p' := by
    funext e; by_cases he : e ∈ patch P Λ a.2 a.1 <;> simp [p', r, he, L, q]
  rw [heq, value_sum]
  calc
    _ ≤ ∑ U ∈ W.powerset, ∫ z, f U z ∂μ := by
      apply sum_le_sum
      intro U _
      have he : (∫ z, f U z ∂μ) = mass U * (μ.real (F U) + q^k * μ.real (D U)) := by
        unfold f
        rw [integral_const_mul, integral_add (hi (hF U)) ((hi (hD U)).const_mul (q^k)),
          integral_const_mul, integral_indicator_one (hF U), integral_indicator_one (hD U)]
      rw [he]
      exact mul_le_mul_of_nonneg_left (loss P Λ hw hc ha hab T a U) (weight_nonneg hp U)
    _ ≤ value P Λ w A T p' := by
      rw [← integral_finsetSum _ (fun U _ => hf U)]
      apply integral_mono (integrable_finsetSum _ (fun U _ => hf U)) hv
      intro z
      change (∑ U ∈ W.powerset, f U z) ≤ chance W (switched Λ w A T p' z) (exits Λ)
      rw [as_win, show p' = fun e => p e + (1 - p e)*r e from rfl, combine]
      exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (gain P Λ w A T a U hq hq' z)
        (weight_nonneg hp U)

private lemma growth_bound (n : ℕ) : P.growth n ≤ P.growth 1 ^ n := by
  classical
  induction n with
  | zero => simp [P.growth_zero]
  | succ n ih =>
    have hs : ball P (n + 1) ⊆ (ball P 1 ×ˢ ball P n).image fun a => a.1 * a.2 := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := (P.wordLength_le_iff x).mp ((mem_ball P).mp hx)
      cases w with
      | nil => exact mem_image.mpr ⟨(1, 1), by simp, by simp⟩
      | cons a w =>
        rw [show a :: w = [a] ++ w from rfl, P.wordProd_append]
        exact mem_image.mpr ⟨(P.wordProd [a], P.wordProd w), mem_product.mpr
          ⟨(mem_ball P).mpr (P.wordLength_wordProd_le [a]), (mem_ball P).mpr
            ((P.wordLength_wordProd_le w).trans (by simpa using hw))⟩, rfl⟩
    have hh := (card_le_card hs).trans card_image_le
    rw [card_product, card_ball, card_ball, card_ball] at hh
    rw [pow_succ']
    exact hh.trans (Nat.mul_le_mul_left _ ih)

open Classical in
private lemma center_count (e : Sym2 G) (j : ℕ) :
    (univ.filter (fun x : Λ => e ∈ patch P Λ x j)).card ≤ 2 * (P.growth 1 ^ 2) ^ (j + 1) := by
  let V := univ.filter (fun x : Λ => e ∈ patch P Λ x j)
  let W := e.toFinset ×ˢ ball P (2 * j + 1)
  have hs : V.image Subtype.val ⊆ W.image (fun p => p.1 * p.2) := by
    intro x hx
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨_, y, hy, hd⟩ := mem_filter.mp (mem_filter.mp hx').2
    have hh : P.wordLength (y⁻¹ * x.val) ≤ 2 * j + 1 := by
      simpa using (P.wordLength_inv (x.val⁻¹ * y)).le.trans hd
    exact mem_image.mpr ⟨(y, y⁻¹ * x.val), mem_product.mpr
      ⟨Sym2.mem_toFinset.mpr hy, (mem_ball P).mpr hh⟩, mul_inv_cancel_left _ _⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective, show W = _ from rfl, card_product,
    card_ball] at h
  have hk := P.growth_pos_of_finite P.finite_wordLength_le 1
  rw [← pow_mul]
  exact h.trans (Nat.mul_le_mul (by rw [e.card_toFinset]; split <;> omega)
    ((growth_bound P _).trans (Nat.pow_le_pow_right hk (by omega))))

open Classical in
private def rate (B : ℝ) (e : Sym2 G) (a : Fin N × Λ) :=
  if e ∈ patch P Λ a.2 a.1 then Real.exp (-B * (a.1.val + 1)) else 0

private lemma small_rate : ∃ B : ℝ, 0 < B ∧ ∀ (D : Finset G) (n : ℕ) (e : Sym2 G),
    ∑ a : Fin n × D, rate P D B e a ≤ 1 / 2 := by
  classical
  let K : ℝ := (P.growth 1 : ℝ)^2
  have hK : 1 ≤ K := by
    have h : 1 ≤ P.growth 1 := P.growth_pos_of_finite P.finite_wordLength_le 1
    exact one_le_pow₀ (by exact_mod_cast h)
  let B := Real.log (8 * K)
  have hb : 0 < B := Real.log_pos (by linarith)
  refine ⟨B, hb, ?_⟩
  intro D n e
  rw [Fintype.sum_prod_type]
  have hs := (hasSum_nat_add_iff' 1).mpr
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
  calc
    _ ≤ ∑ i : Fin n, 2 * ((1 / 8 : ℝ) ^ (i.val + 1)) := by
      refine sum_le_sum fun i _ => ?_
      let V := univ.filter (fun x : D => e ∈ patch P D x i.val)
      have hc : (V.card : ℝ) ≤ 2 * K ^ (i.val + 1) := by
        unfold K V; exact_mod_cast center_count P D e i.val
      have he : Real.exp (-B * (i.val + 1)) = (1 / (8 * K)) ^ (i.val + 1) := by
        rw [mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.exp_nat_mul, Real.exp_neg,
          Real.exp_log (by linarith : 0 < 8 * K), Nat.cast_one, one_div]
      simp only [rate, ← sum_filter, sum_const, nsmul_eq_mul, he]
      apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (1/8:ℝ)^(j+1))]
      have h := hs.summable.sum_le_tsum (range n) (fun _ _ => by positivity)
      rw [hs.tsum_eq] at h
      norm_num at h
      linarith

private lemma exhaust {w : Fin N × Λ → Noise Λ N} {A B C : ℝ} (hw : localField P Λ w C)
    (hc : 0 < C) (ha : 0 < A) (hb : 0 < B) (hab : 8 * B * C ≤ A ^ 2)
    (T : Finset (Fin N × Λ)) (p : Sym2 G → ℝ) (hp : ∀ e ∈ edges P Λ, p e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : Sym2 G → ℝ, value P Λ w A T p ≤ chance (edges P Λ) q (exits Λ) ∧
      ∀ e ∈ edges P Λ, 0 ≤ q e ∧ q e ≤ p e + (1 - p e) * ∑ a ∈ T, rate P Λ B e a := by
  classical
  induction T using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨p, ?_, fun e he => ⟨(hp e he).1, by simp⟩⟩
    have he (z : Noise Λ N) : switched Λ w A ∅ p z = p := by funext e; simp [switched]
    simp [value, he]
  | insert a T haT ih =>
    let r := fun e => rate P Λ B e a
    let p' := fun e => p e + (1 - p e) * r e
    have hr (e : Sym2 G) (b : Fin N × Λ) : rate P Λ B e b ∈ Set.Icc (0 : ℝ) 1 := by
      unfold rate; split
      · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hpp (e) (he : e ∈ edges P Λ) : p e ≤ p' e :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hp e he).2) (hr e a).1)
    have hp' (e) (he : e ∈ edges P Λ) : p' e ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(hp e he).1.trans (hpp e he), ?_⟩
      have h : r e ≤ 1 := (hr e a).2
      unfold p'; nlinarith [(hp e he).2]
    obtain ⟨q, hq, hq'⟩ := ih p' hp'
    refine ⟨q, ?_, ?_⟩
    · apply le_trans _ hq
      have he : p' = fun e => if e ∈ patch P Λ a.2 a.1 then p e + (1 - p e) *
          Real.exp (-B * (a.1.val + 1)) else p e := by
        funext e; unfold p' r rate; split <;> simp
      rw [he]; exact sprinkle P Λ hw hc ha hb hab T a p hp
    · intro e he
      refine ⟨(hq' e he).1, (hq' e he).2.trans ?_⟩
      rw [sum_insert haT, mul_add (1 - p e), ← add_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left (hpp e he) _)
        (sum_nonneg fun b _ => (hr e b).1))

private theorem remove_switches {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : ℝ, 0 ≤ p → p < 1 → ∀ (D : Finset G) (n : ℕ)
      (w : Fin n × D → Noise D n), localField P D w C →
      value P D w A univ (fun _ => p) ≤ chance (edges P D) (fun _ => (1 + p) / 2) (exits D) := by
  obtain ⟨B, hb, hr⟩ := small_rate P
  let A := 8 * B * C + 1
  have ha : 0 < A := by unfold A; positivity
  have hab : 8 * B * C ≤ A ^ 2 := by unfold A; nlinarith [show 0 < 8 * B * C by positivity]
  refine ⟨A, ha, ?_⟩
  intro p hp hp' D n w hw
  obtain ⟨q, hq, hq'⟩ := exhaust P D hw hc ha hb hab univ (fun _ => p) (fun _ _ => ⟨hp, hp'.le⟩)
  apply hq.trans
  refine chance_mono _ _ (fun _ _ h => extend_exits D h) (fun e he => (hq' e he).1) ?_
    (fun _ _ => by linarith)
  intro e he
  apply (hq' e he).2.trans
  have h := mul_le_mul_of_nonneg_left (hr D n e) (sub_nonneg.mpr hp'.le)
  linarith

public theorem fast_percolation [Countable G] [Infinite G] (h : ¬ sparse P) :
    criticalProb (mulCayley (Set.range P.val)) < 1 := by
  obtain ⟨C, hc, hC⟩ := gaussian_switches P h
  obtain ⟨A, ha, hA⟩ := remove_switches P hc
  obtain ⟨p, hp, hp', hw⟩ := hC A ha
  apply critical_lt_of_exits P (p := (1 + p) / 2) (by linarith) (by linarith)
  intro D hD
  obtain ⟨n, w, hl, hh⟩ := hw D hD
  exact hh.trans (hA p hp hp' D n w hl)

end MathlibExt.Probability.CayleyBonds
