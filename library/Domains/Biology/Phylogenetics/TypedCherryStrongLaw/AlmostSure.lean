/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.SplitMoments
public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.GaussianArray
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.Series.AveragingRecursion
import MathlibExt.Probability.SqMartingaleConvergence
import Mathlib.Analysis.Matrix.Order

/-!
# Almost-sure and distributional limits for ranked binary splits

With independent uniform split noise and normalized nonnegative rows, the ten counts per leaf
converge when the mean drift has a positive gap; the centered counts have Gaussian limits
at the subcritical and critical fluctuation scales.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted.RankedTree

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix

variable {leafTypes : Tree₂ → LeafList} [model : @Model leafTypes]

private lemma full_fresh (q : Propagation) {T : Tree₂} (h : Full T) (z : Square) : Full (fresh q T
    z) :=
  (split_support q h).2.1 z

private lemma Full.grown {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square) (n ω) :
    Full (grow q i W n ω) := (growth_invariants q i W n ω).1

private lemma fresh_grown {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square) (n ω) :
    grow q i W (n + 2) ω = fresh q (grow q i W (n + 1) ω) (W (n + 1) ω) := rfl

private lemma measurable_kids (q : Propagation) : Measurable (fun z : unitInterval × Fin 2 =>
    kids q z.1 z.2) := by
  apply measurable_from_prod_countable_left; intro i
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe
    (measurable_const (a := q i s(0, 0)))) measurable_const
    (Measurable.ite (measurableSet_lt measurable_subtype_coe
      (measurable_const (a := q i s(0, 0) + q i s(0, 1)))) measurable_const measurable_const)

private def encodeTree : Tree₂ → ℕ
  | .nil => 0
  | .node i l r => (Nat.pair i.val (Nat.pair (encodeTree l) (encodeTree r))).succ

private lemma encodeTree_injective : Function.Injective encodeTree := by
  intro T; induction T with
  | nil => intro S h; cases S <;> simp_all [encodeTree]
  | node i l r il ir =>
    intro S h; cases S with
    | nil => simp [encodeTree] at h
    | node j l' r' =>
      simp only [encodeTree, Nat.succ.injEq, Nat.pair_eq_pair] at h
      rw [Fin.ext h.1, il h.2.1, ir h.2.2]

private local instance instCountableTree : Countable Tree₂ := encodeTree_injective.countable
private local instance instMeasurableTree : MeasurableSpace Tree₂ := ⊤
private local instance instMeasurableSingletonTree : MeasurableSingletonClass Tree₂ :=
  ⟨fun _ => trivial⟩

private lemma measurable_fresh (q : Propagation) :
    Measurable (fun p : Tree₂ × Square => fresh q p.1 p.2) := by
  apply measurable_from_prod_countable_right; intro T
  let k (z : Square) := leafIndex (leafTypes T).length z.1
  have hk : Measurable k := by unfold k leafIndex; fun_prop
  have hi := (measurable_of_countable (fun t => (leafTypes T).getD t 0)).comp hk
  have hp := (measurable_kids q).comp (measurable_snd.prodMk hi)
  exact (measurable_of_countable (fun p : ℕ × (Fin 2 × Fin 2) => branchAt T p.1 p.2.1 p.2.2)).comp
    (hk.prodMk hp)

private noncomputable def treeHist (q : Propagation) (i : Fin 2) :
    (n : ℕ) → (Fin n → Square) → Tree₂
  | 0, _ | 1, _ => leaf i
  | n + 2, w => fresh q (treeHist q i (n + 1) (fun j => w j.castSucc)) (w (Fin.last (n + 1)))

private lemma treeHist_meas (q : Propagation) (i n) : Measurable (treeHist q i n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      let cut (w : Fin (n + 2) → Square) (j : Fin (n + 1)) := w j.castSucc
      have hc : Measurable cut := Measurable.of_eval fun j => measurable_pi_apply j.castSucc
      have ht := (ih.comp hc).prodMk (measurable_pi_apply (Fin.last (n + 1)))
      exact (measurable_fresh q).comp ht

private def past {Ω : Type*} (W : ℕ → Ω → Square) (n : ℕ) (ω : Ω) (i : Fin n) := W i.val ω

private lemma treeHist_eq {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square) (n ω) :
    treeHist q i n (past W n ω) = grow q i W n ω := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih => rw [fresh_grown, ← ih]; rfl

private def pastFiltration {Ω : Type*} [m : MeasurableSpace Ω] (W : ℕ → Ω → Square)
    (hm : ∀ n, Measurable (W n)) : Filtration ℕ m where
  seq n := MeasurableSpace.comap (past W n) inferInstance
  mono' := by
    intro a b hab U hU
    obtain ⟨u, hu, rfl⟩ := hU
    let π (w : Fin b → Square) (i : Fin a) := w (i.castLE hab)
    exact ⟨π ⁻¹' u, (Measurable.of_eval fun i => measurable_pi_apply (i.castLE hab)) hu, rfl⟩
  le' n := (Measurable.of_eval fun i => hm (i : Fin n).val).comap_le

private lemma past_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Square} (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P) (n) :
    HasLaw (fun ω => (past W n ω, W n ω))
      ((Measure.pi (fun _ : Fin n => volume)).prod volume) P := by
  have hH : HasLaw (past W n) (Measure.pi (fun _ => volume)) P :=
    (hW.precomp (g := Fin.val) Fin.val_injective).hasLaw_pi (fun _ => hunif _)
  apply IndepFun.hasLaw_prod hH (hunif n)
  let A := Finset.range n
  let B : Finset ℕ := {n}
  have h := hW.indepFun_finset₀ A B (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    (fun k => (hunif k).aemeasurable)
  let π₁ (x : A → Square) (j : Fin n) := x ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  let π₂ (x : B → Square) := x ⟨n, Finset.mem_singleton_self n⟩
  have h₁ : Measurable π₁ := Measurable.of_eval fun j => measurable_pi_apply _
  have h₂ : Measurable π₂ := measurable_pi_apply _
  exact h.comp h₁ h₂

private lemma cond_zero_of_product {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [m : MeasurableSpace Ω] {μ : Measure A} [SFinite μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hXY : HasLaw (fun ω => (X ω, Y ω)) (μ.prod ν) P) {F : A × B → ℝ}
    (hi : Integrable F (μ.prod ν)) (hF : ∀ x, ∫ y, F (x, y) ∂ν = 0) :
    P[fun ω => F (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le (hXY.integrable_comp hi)
  · exact fun _ _ _ => integrable_zero ..
  · rintro _ ⟨s, hs, rfl⟩ _
    let U : Set (A × B) := Prod.fst ⁻¹' s
    have hU : MeasurableSet U := measurable_fst hs
    have hx : (∫ w in X ⁻¹' s, F (X w, Y w) ∂P) = ∫ p, U.indicator F p ∂μ.prod ν := by
      rw [← (integral_indicator (hX hs))]
      refine Eq.trans (integral_congr_ae (ae_of_all P (fun ω => ?_)))
        (hXY.integral_comp (hi.indicator hU).aestronglyMeasurable)
      by_cases h : X ω ∈ s <;> simp [U, h, Set.indicator]
    change (∫ _ in X ⁻¹' s, (0 : ℝ) ∂P) = ∫ w in X ⁻¹' s, F (X w, Y w) ∂P
    rw [integral_zero, hx, integral_prod _ (hi.indicator hU)]
    symm; apply integral_eq_zero_of_ae; apply ae_of_all; intro x
    by_cases h : x ∈ s <;> simp [U, Set.indicator, h, hF]
  · exact aestronglyMeasurable_zero


private lemma scalar_cascade {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X B e : ℕ → Ω → ℝ) {γ b K : ℝ}
    (hγ : 0 < γ) (hb : ∀ᵐ ω ∂P, Tendsto (fun k => B k ω) atTop (𝓝 b))
    (hm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (he : ∀ k, ∀ᵐ ω ∂P, |e k ω| ≤ K)
    (hz : ∀ k, P[e k | ℱ k] =ᵐ[P] 0)
    (hr : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < k → X (k + 1) ω = X k ω +
      (1 - γ) * X k ω / k + B k ω + e k ω) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => X k ω / k) atTop (𝓝 (b / γ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (γ + 1)
  let a (t : ℕ) := γ / (↑(t + N) + 1 : ℝ)
  have hgain t : a t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [a]; push_cast
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2; linarith [Nat.cast_nonneg (α := ℝ) t]
  let H (n : ℕ) := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)
  have hh : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hd : Tendsto (fun t => ∑ j ∈ Finset.range t, a j) atTop atTop := by
    have h := (tendsto_atTop_add_const_right _ (-(H N))
      (hh.comp (tendsto_add_atTop_nat N))).const_mul_atTop hγ
    apply h.congr; intro t
    change γ * (H (t + N) + -H N) = _
    simp only [Nat.add_comm t N, H, Finset.sum_range_add (n := N) (m := t)]
    change γ * (H N + _ + -H N) = _
    rw [add_right_comm, add_neg_cancel, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [a, Nat.add_comm N k, mul_one_div]
  filter_upwards [ae_exists_tendsto_sum_div_succ ℱ hm he hz, hb, hr] with ω hω hB hrec
  obtain ⟨l, hl⟩ := hω
  let S (t : ℕ) := ∑ i ∈ Finset.range (t + N), e i ω / ((i : ℝ) + 1)
  have hS : Tendsto S atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat N)
  let y (t : ℕ) := X (t + N) ω / (t + N : ℕ) - b / γ - (S t - l)
  let z (t : ℕ) := B (t + N) ω / γ - b / γ - (S t - l)
  have hZ : Tendsto z atTop (𝓝 0) := by
    have h := (((hB.comp (tendsto_add_atTop_nat N)).div_const γ).sub_const (b / γ)).sub
      (hS.sub_const l)
    simpa [z, Function.comp_def] using h
  have hy (t : ℕ) : y (t + 1) = (1 - a t) * y t + a t * z t := by
    have hpos : 0 < t + N := by
      by_contra! hn
      obtain rfl : N = 0 := by omega
      simp at hN
      linarith
    have hpos' : (0 : ℝ) < (t + N : ℕ) := by exact_mod_cast hpos
    dsimp [y, z, a, S]
    rw [show t + 1 + N = (t + N) + 1 by omega, hrec _ hpos, Finset.sum_range_succ, Nat.cast_succ]
    field_simp [hγ.ne', hpos'.ne', show (↑(t + N) + 1 : ℝ) ≠ 0 by positivity]
    ring
  have hY := MetaMathlibExt.tendsto_zero_of_averaging hgain hd hZ hy
  apply (tendsto_add_atTop_iff_nat N).mp
  have h := (hY.add (hS.sub_const l)).add_const (b / γ)
  simpa [y, sub_add_cancel] using h


private noncomputable def drift (q : Propagation) (F : Tree₂ → ℝ) (T : Tree₂) :=
  ∫ z : Square, F (fresh q T z) - F T

private lemma drift_bound {q : Propagation} {F : Tree₂ → ℝ} {K : ℝ}
    (hb : ∀ T, Full T → ∀ z, |F (fresh q T z) - F T| ≤ K) {T : Tree₂} (ht : Full T) :
    |drift q F T| ≤ K := by
  have hI := (split_support q ht).2.2 F
  calc
    |drift q F T| ≤ ∫ z : Square, ‖F (fresh q T z) - F T‖ := by
      simpa only [drift, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z : Square => F (fresh q T z) - F T)
    _ ≤ ∫ _ : Square, K := integral_mono hI.norm (integrable_const K) (hb _ ht)
    _ = _ := by simp

private lemma full_hist (q : Propagation) (i n w) : Full (treeHist q i n w) := by
  cases n with
  | zero => exact .leaf _
  | succ n =>
    induction n with
    | zero => exact .leaf _
    | succ n ih => exact full_fresh q (ih _) _

private lemma scalar_of_drift {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → Square)
    (hm : ∀ k, Measurable (W k)) (hW : iIndepFun W P)
    (hunif : ∀ k, HasLaw (W k) volume P) (q : Propagation) (i : Fin 2) (F : Tree₂ → ℝ)
    {γ b K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hb : ∀ T, Full T → ∀ z, |F (fresh q T z) - F T| ≤ K)
    (hdrive : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => let T := grow q i W n ω
      drift q F T - (1 - γ) * F T / n) atTop (𝓝 b)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => F (grow q i W n ω) / n) atTop (𝓝 (b / γ)) := by
  let T := grow q i W
  let ℱ := pastFiltration W hm
  let X (k : ℕ) (ω : Ω) := F (T k ω)
  let B (k : ℕ) (ω : Ω) := drift q F (T k ω) - (1 - γ) * X k ω / k
  let e (k : ℕ) (ω : Ω) := if k = 0 then 0 else (X (k + 1) ω - X k ω) - drift q F (T k ω)
  have ht (k : ℕ) : Measurable[ℱ k] (T k) := by
    have h : Measurable[ℱ k] (past W k) := measurable_iff_comap_le.mpr le_rfl
    simpa only [Function.comp_def, treeHist_eq] using (treeHist_meas q i k).comp h
  apply scalar_cascade (K := K + K) ℱ X B e hγ hdrive
  · intro k; cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      have H := (ht (k + 1)).mono (ℱ.mono (Nat.le_succ _)) le_rfl
      have h₁ := (measurable_of_countable F).comp (ht (k + 2))
      have h₂ := (measurable_of_countable F).comp H
      have h₃ := (measurable_of_countable (drift q F)).comp H
      exact ((h₁.sub h₂).sub h₃).stronglyMeasurable
  · intro k; apply ae_of_all; intro ω
    cases k with
    | zero => simpa [e] using add_nonneg hK hK
    | succ k =>
      have he : e (k + 1) ω = F (fresh q (T (k + 1) ω) (W (k + 1) ω)) -
          F (T (k + 1) ω) - drift q F (T (k + 1) ω) := by
        simp only [e, X, T, Nat.succ_ne_zero, ite_false, fresh_grown q i W k ω]
      rw [he]
      exact (abs_sub _ _).trans
        (add_le_add (hb _ (Full.grown ..) _) (drift_bound hb (Full.grown ..)))
  · intro n; cases n with
    | zero => simp [e]; rfl
    | succ k =>
      let n := k + 1
      let S := Fin n → Square
      let μ : Measure S := Measure.pi (fun _ => volume)
      let G (p : S × Square) := let t := treeHist q i n p.1
        F (fresh q t p.2) - F t - drift q F t
      have h₁ : Measurable (fun p : S × Square => treeHist q i n p.1) :=
        (treeHist_meas q i n).comp measurable_fst
      have h₂ := (measurable_fresh q).comp (h₁.prodMk (measurable_snd (α := S) (β := Square)))
      have hg : Measurable G := (((measurable_of_countable F).comp h₂).sub
        ((measurable_of_countable F).comp h₁)).sub ((measurable_of_countable (drift q F)).comp h₁)
      have hi : Integrable G (μ.prod volume) := by
        apply Integrable.of_bound hg.aestronglyMeasurable (K + K); apply ae_of_all; rintro ⟨w, z⟩
        exact (abs_sub _ _).trans
          (add_le_add (hb _ (full_hist q i n w) z) (drift_bound hb (full_hist q i n w)))
      have hz (w : S) : (∫ z : Square, G (w, z)) = 0 := by
        dsimp only [G]
        rw [integral_sub ((split_support q (full_hist q i n w)).2.2 F) (integrable_const _)]
        simp [drift]
      have hc := cond_zero_of_product (Measurable.of_eval fun j : Fin n => hm j.val)
        (past_law hW hunif n) hi hz
      have he : e n = fun w => G (past W n w, W n w) := by
        ext w
        simp only [e, n, Nat.succ_ne_zero, ite_false, X, T, G, treeHist_eq, fresh_grown q i W k w]
      change P[e n | ℱ n] =ᵐ[P] 0
      rw [he]; exact hc
  · exact ae_of_all _ fun ω k hk => by simp [X, B, e, hk.ne']


private lemma grown_length {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square)
    {n : ℕ} (hn : 0 < n) (ω) : (leafTypes (grow q i W n ω)).length = n :=
  (growth_invariants q i W n ω).2.1 hn

private lemma count_one_add_zero (L : LeafList) : L.count 1 + L.count 0 = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => fin_cases i <;> simp <;> omega

private lemma strong_vector_meas {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → Square)
    (hm : ∀ k, Measurable (W k)) (hW : iIndepFun W P)
    (hunif : ∀ k, HasLaw (W k) volume P) (q : Propagation) (hq : ∀ i s, 0 ≤ q i s)
    (hsum : ∀ i, ∑ s, q i s = 1) (i₀ : Fin 2) (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1)
      :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (grow q i₀ W n ω))
      atTop (𝓝 (countLimit q)) := by
  let T := grow q i₀ W
  let a := 2 - childrenMean q 0
  let b := childrenMean q 1
  let D := a + b
  let w (i : Fin 2) := if i = 0 then b / D else a / D
  have rows (j : Fin 2) : q j s(0, 0) + q j s(0, 1) + q j s(1, 1) = 1 := by
    have univ : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
    simpa [univ, Sym2.eq_iff, add_assoc] using hsum j
  have hD : 0 < D := hcomm
  have ht (n : ℕ) (ω : Ω) : Full (T n ω) := Full.grown ..
  have hlen (n : ℕ) (hn : 0 < n) (ω : Ω) : (leafTypes (T n ω)).length = n :=
    grown_length q i₀ W hn ω
  have h₀ : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => zeros (leafTypes (T n ω)) / n) atTop (𝓝 (b / D)) := by
    apply scalar_of_drift P W hm hW hunif q i₀ (fun t => zeros (leafTypes t)) hD
      (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ h z => ((Model.leaf_stats q _ (split_support q h).1).1 z).2)
    apply ae_of_all; intro ω; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only; change b = drift q _ (T n ω) - _
    have he := (Model.leaf_stats q (T n ω) (split_support q (ht n ω)).1).2 hq hsum
    change (∫ z : Square, zeros (leafTypes (fresh q (T n ω) z)) - zeros (leafTypes (T n ω))) =
      _ at he
    rw [drift, he, hlen n hn ω]
    dsimp [D, a, b, childrenMean]; ring
  have hL : ∀ᵐ ω ∂P, ∀ i : Fin 2, Tendsto
      (fun n : ℕ => ((leafTypes (T n ω)).count i : ℝ) / n) atTop (𝓝 (w i)) := by
    filter_upwards [h₀] with ω hω i; fin_cases i
    · exact hω
    · have he : 1 - b / D = w 1 := by
        change 1 - b / D = a / D
        field_simp [hD.ne']
        dsimp [D]; ring
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub hω; rw [he] at h'
      apply h'.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
      have hc := count_one_add_zero (leafTypes (T n ω)); rw [hlen n hn ω] at hc
      have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
      push_cast at hc'; change 1 - ((leafTypes (T n ω)).count 0 : ℝ) / n = _
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
      change (n : ℝ) - ((leafTypes (T n ω)).count 0 : ℝ) = ((leafTypes (T n ω)).count 1 : ℝ)
      linarith
  let c (i : Fin 2) (s : Sym2 (Fin 2)) := w i * q i s / 3
  have hC (i : Fin 2) (s : Sym2 (Fin 2)) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (cherryCount (T n ω) i s : ℝ) / n) atTop (𝓝 (c i s)) := by
    apply scalar_of_drift P W hm hW hunif q i₀ (fun t => (cherryCount t i s : ℝ))
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 3)
    · exact fun t ht => ((count_drift_laws hq hsum ht).1 i s).2
    · filter_upwards [hL] with ω hω
      apply ((hω i).mul_const (q i s)).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp only; rw [drift, ((count_drift_laws hq hsum (ht n ω)).1 i s).1, hlen n hn ω]; ring
  have hP (i j : Fin 2) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (pendantCount (T n ω) i j : ℝ) / n) atTop
      (𝓝 ((2 * c i s(j, j) + c i s(0, 1)) / 2)) := by
    apply scalar_of_drift P W hm hW hunif q i₀ (fun t => (pendantCount t i j : ℝ))
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 3)
    · exact fun t ht => ((count_drift_laws hq hsum ht).2 i j).2
    · filter_upwards [hC i s(j, j), hC i s(0, 1)] with ω h₁ h₂
      apply ((h₁.const_mul 2).add h₂).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp only; rw [drift, ((count_drift_laws hq hsum (ht n ω)).2 i j).1, hlen n hn ω]; ring
  have hallC := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hC i))
  have hallP := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP i))
  filter_upwards [hallC, hallP] with ω hc hp
  let v (n : ℕ) := ((n : ℝ)⁻¹ • countVector (T n ω)).ofLp
  change Tendsto ((WithLp.toLp 2) ∘ v) atTop (𝓝 (WithLp.toLp 2 (countLimit q).ofLp))
  apply ((PiLp.continuous_toLp 2 _).tendsto (countLimit q).ofLp).comp
  apply tendsto_pi_nhds.mpr
  rintro (⟨i, s⟩ | ⟨i, j⟩)
  · change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * cherryCount (T n ω) i s) atTop _
    convert hc i s using 1
    · ext n; rw [div_eq_inv_mul]
    · congr 1
      fin_cases i <;>
        simp [Model.equilibrium, c, w, D, a, b, childrenMean, div_eq_mul_inv, mul_inv_rev] <;> ring
  · change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * pendantCount (T n ω) i j) atTop _
    convert hp i j using 1
    · ext n; rw [div_eq_inv_mul]
    · congr 1
      have h0 := rows 0; have h1 := rows 1
      have e0 : q 0 s(1, 1) = 1 - q 0 s(0, 0) - q 0 s(0, 1) := by linarith
      have e1 : q 1 s(1, 1) = 1 - q 1 s(0, 0) - q 1 s(0, 1) := by linarith
      fin_cases i <;> fin_cases j <;>
        simp [Model.equilibrium, c, w, D, a, b, childrenMean, div_eq_mul_inv, mul_inv_rev, e0,
          e1] <;> ring


/-- Under normalized nonnegative propagation probabilities and a positive leaf drift gap,
independent uniform split noise gives almost-sure convergence of the ten counts per leaf.

Source: [L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*
(arXiv:1409.2957, Theorem 2.6, p. 11)][popovicRivas2016] (not read; unverified). -/
public theorem count_vector_strong_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (grow q i₀ W n ω))
      atTop (𝓝 (countLimit q)) := by
  let V (k : ℕ) := (hunif k).aemeasurable.mk (W k)
  have hV (k) : Measurable (V k) := (hunif k).aemeasurable.measurable_mk
  have he (k) : W k =ᵐ[P] V k := (hunif k).aemeasurable.ae_eq_mk
  have hv := strong_vector_meas P V hV (hW.congr he) (fun k => (hunif k).congr (he k).symm)
    q hq hsum i₀ hcomm
  filter_upwards [hv, ae_all_iff.mpr he] with ω h hω
  apply h.congr; intro n
  have hp : past V n ω = past W n ω := funext fun j => (hω j).symm
  rw [← treeHist_eq, ← treeHist_eq, hp]

private lemma after_integrable (q : Propagation) {T : Tree₂} (ht : Full T) (F : Tree₂ → ℝ) :
    Integrable (fun z : Square => F (fresh q T z)) := by
  have h := ((split_support q ht).2.2 F).add (integrable_const (F T))
  change Integrable (fun z : Square => (F (fresh q T z) - F T) + F T) at h
  simpa only [sub_add_cancel] using h

private lemma conditional_split {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℕ → Ω → Square) (hm : ∀ k, Measurable (W k)) (hw : iIndepFun W P)
    (hunif : ∀ k, HasLaw (W k) volume P) (q : Propagation) (i₀ : Fin 2) (J : Tree₂ → Tree₂ → ℝ)
    (K : ℝ) (hb : ∀ T, Full T → ∀ z, |J T (fresh q T z)| ≤ K) (k : ℕ) :
    let T := grow q i₀ W
    P[fun w => J (T (k + 1) w) (T (k + 2) w) | pastFiltration W hm (k + 1)] =ᵐ[P]
      fun w => ∫ z : Square, J (T (k + 1) w) (fresh q (T (k + 1) w) z) := by
  let n := k + 1
  let S := Fin n → Square
  let μ : Measure S := Measure.pi (fun _ => volume)
  let t := treeHist q i₀ n
  let T := grow q i₀ W
  let ℱ := pastFiltration W hm
  let A (u : Tree₂) := ∫ z : Square, J u (fresh q u z)
  let F (p : S × Square) := J (t p.1) (fresh q (t p.1) p.2) - A (t p.1)
  have hA (u : Tree₂) (hu : Full u) : ‖A u‖ ≤ K := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (after_integrable q hu (J u)).norm (integrable_const K) (hb u hu)
  have h₁ : Measurable (fun p : S × Square => t p.1) := (treeHist_meas q i₀ n).comp measurable_fst
  have h₂ := (measurable_fresh q).comp (h₁.prodMk (measurable_snd (α := S) (β := Square)))
  have hf : Measurable F := ((measurable_of_countable (fun p : Tree₂ × Tree₂ => J p.1 p.2)).comp
    (h₁.prodMk h₂)).sub ((measurable_of_countable A).comp h₁)
  have hI : Integrable F (μ.prod volume) := by
    apply Integrable.of_bound hf.aestronglyMeasurable (K + K); apply ae_of_all; rintro ⟨w, z⟩
    exact (abs_sub _ _).trans (add_le_add (hb _ (full_hist q i₀ n w) z) (hA _ (full_hist q i₀ n w)))
  have hzero (w : S) : (∫ z : Square, F (w, z)) = 0 := by
    dsimp only [F]; rw [integral_sub (after_integrable q (full_hist q i₀ n w) (J (t w)))
      (integrable_const _)]
    simp [A, t]
  have H := cond_zero_of_product (Measurable.of_eval fun j : Fin n => hm j.val) (past_law hw hunif
    n) hI hzero
  have hT (n) : Measurable[ℱ n] (T n) := by
    have h : Measurable[ℱ n] (past W n) := measurable_iff_comap_le.mpr le_rfl
    simpa only [Function.comp_def, treeHist_eq] using (treeHist_meas q i₀ n).comp h
  let B (w : Ω) := J (T n w) (T (n + 1) w)
  let C (w : Ω) := A (T n w)
  have hB : Measurable B := (measurable_of_countable (fun p : Tree₂ × Tree₂ => J p.1 p.2)).comp
    (((hT n).mono (ℱ.le _) le_rfl).prodMk ((hT (n + 1)).mono (ℱ.le _) le_rfl))
  have hC : Measurable[ℱ n] C := (measurable_of_countable A).comp (hT n)
  have hBI : Integrable B P := by
    apply Integrable.of_bound hB.aestronglyMeasurable K; apply ae_of_all; intro w
    simpa only [Real.norm_eq_abs, B, T, n, fresh_grown q i₀ W k w] using hb _ (Full.grown q i₀ W n
      w) (W n w)
  have hCI := Integrable.of_bound (hC.mono (ℱ.le _) le_rfl).aestronglyMeasurable K
    (ae_of_all P fun w => hA _ (Full.grown q i₀ W n w))
  have he : (fun w => F (past W n w, W n w)) = B - C := by
    funext w; simp only [F, B, C, t, treeHist_eq, T, n, fresh_grown q i₀ W k w, Pi.sub_apply]
  change P[B | ℱ n] =ᵐ[P] C
  change P[fun w => F (past W n w, W n w) | ℱ n] =ᵐ[P] 0 at H
  rw [he] at H
  filter_upwards [H, condExp_sub hBI hCI (ℱ n)] with w h hs
  rw [hs, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le _) hC.stronglyMeasurable hCI] at h
  exact sub_eq_zero.mp h



private lemma tree_gaussian_meas {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℕ → Ω → Square) (hm : ∀ n, Measurable (W n)) (hw : iIndepFun W P)
    (hunif : ∀ n, HasLaw (W n) volume P) (q : Propagation) (hq : ∀ i s, 0 ≤ q i s)
    (hs : ∀ i, ∑ s, q i s = 1) (i₀ : Fin 2) (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1)
    (critical : Bool) (hρ : if critical then leafExponent q = 1 / 2 else leafExponent q < 1 / 2) :
    let s (n : ℕ) := if critical then Real.sqrt (n * Real.log n) else Real.sqrt n
    ∃ S, TendstoInDistribution (fun (n : ℕ) ω => (s n)⁻¹ • (countVector (grow q i₀ W n ω) -
      (n : ℝ) • countLimit q)) atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef
        S := by
  intro s
  let T := grow q i₀ W
  let ℱ := pastFiltration W hm
  let X (n : ℕ) (ω : Ω) := augmentedCounts (T n ω) - (n : ℝ) • center q
  let e (n : ℕ) (ω : Ω) : Joint := if n = 0 then 0 else innovate q (T n ω) (T (n + 1) ω)
  let B (n : ℕ) (ω : Ω) := if n = 0 then 0 else Vstep q (T n ω)
  have ht (n : ℕ) : Measurable[ℱ n] (T n) := by
    have h : Measurable[ℱ n] (past W n) := measurable_iff_comap_le.mpr le_rfl
    simpa only [Function.comp_def, treeHist_eq] using (treeHist_meas q i₀ n).comp h
  have hful n ω : Full (T n ω) := Full.grown ..
  obtain ⟨M₀, hlim⟩ := covariance_of_count_limit q
  have hraw : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun n => Vstep q (T n ω) i j) atTop (𝓝 (M₀ i j)) := by
    filter_upwards [count_vector_strong_law P W hw hunif q hq hs i₀ hcomm] with ω hω
    exact hlim _ (fun n => hful n ω) (fun n hn => (growth_invariants q i₀ W n ω).2.2 hn)
      (fun n hn => grown_length q i₀ W (by omega) ω) hω
  have hV : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun n => B n ω i j) atTop (𝓝 (M₀ i j)) := by
    filter_upwards [hraw] with ω h i j
    apply (h i j).congr'; filter_upwards [eventually_gt_atTop 0] with n hn; simp [B, hn.ne']
  have hM : M₀.PosSemidef := by
    obtain ⟨ω, hω⟩ := hraw.exists
    apply isClosed_setOfPred_posSemidef.mem_of_tendsto (tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr (hω i))
    exact Eventually.of_forall fun n => (split_innovation_laws hq hs hcomm (hful n ω)).2.1
  have hproj {T : Tree₂} (ht : Full T) (z : Square) (a : FluctuationIndex → ℝ) :
      |a ⬝ᵥ innovate q T (fresh q T z)| ≤ ∑ j, |a j| * 6 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans; apply Finset.sum_le_sum; intro j _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((split_innovation_laws hq hs hcomm ht).1 z j)
      (abs_nonneg _)
  have hX n j : Measurable (fun ω => X n ω j) :=
    ((measurable_of_countable (fun u => augmentedCounts u j)).comp ((ht n).mono (ℱ.le _)
      le_rfl)).sub measurable_const
  have hrec n (hn : 2 ≤ n) ω : X (n + 1) ω = (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ X n ω + e n ω
    := by
    simpa only [X, e, Nat.cast_succ, show n ≠ 0 by omega, ite_false] using
      (split_innovation_laws hq hs hcomm (hful n ω)).2.2.2 n (grown_length q i₀ W (by omega) ω) (T
        (n + 1) ω)
  have he (k j) : StronglyMeasurable[ℱ (k + 1)] (fun ω => e k ω j) := by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      have hh := ((ht (k + 1)).mono (ℱ.mono (Nat.le_succ _)) le_rfl).prodMk (ht (k + 2))
      exact ((measurable_of_countable (fun p : Tree₂ × Tree₂ => innovate q p.1 p.2 j)).comp
        hh).stronglyMeasurable
  have hbound k ω j : |e k ω j| ≤ 6 := by
    cases k with
    | zero => norm_num [e]
    | succ k => simpa only [e, T, Nat.succ_ne_zero, ite_false, fresh_grown q i₀ W k ω] using
        (split_innovation_laws hq hs hcomm (hful (k + 1) ω)).1 (W (k + 1) ω) j
  have hz (k : ℕ) (a : Joint) : P[fun ω => a ⬝ᵥ e k ω | ℱ k] =ᵐ[P] 0 := by
    cases k with
    | zero => simp [e]; rfl
    | succ k =>
      have h := conditional_split P W hm hw hunif q i₀ (fun t u => a ⬝ᵥ innovate q t u) _
        (fun t ht z => hproj ht z a) k
      apply h.trans; exact ae_of_all _ (fun ω => ((split_innovation_laws hq hs hcomm (hful _
        ω)).2.2.1 a).1)
  have hc (k : ℕ) (a : Joint) : P[fun ω => (a ⬝ᵥ e k ω) ^ 2 | ℱ k] =ᵐ[P] fun ω =>
    a ⬝ᵥ B k ω *ᵥ a := by
    cases k with
    | zero => simp [e, B]
    | succ k =>
      have h := conditional_split P W hm hw hunif q i₀ (fun t u => (a ⬝ᵥ innovate q t u) ^ 2)
        ((∑ j, |a j| * 6) ^ 2) (fun t ht z => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hproj
            ht z a) 2) k
      apply h.trans; exact ae_of_all _ (fun ω => ((split_innovation_laws hq hs hcomm (hful _
        ω)).2.2.1 a).2)
  obtain ⟨S, hS, hps⟩ := propagated_martingale_gaussian P ℱ q hq hs X e B hX hrec he (by norm_num :
    (0 : ℝ) ≤ 6)
    hbound hz hc M₀ hM hV critical hρ
  refine ⟨S, ?_, hps⟩
  apply hS.congr _ (ae_of_all _ (fun _ => rfl)); intro n; apply ae_of_all; intro ω
  ext j; cases j <;> rfl

/-- Independent uniform split noise and normalized nonnegative propagation rows with a positive
leaf drift gap
give Gaussian fluctuations below the critical leaf exponent and at criticality. -/
public theorem gaussian_typed_cherries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval) (hw : iIndepFun W P) (hunif : ∀ n,
      HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1) (critical : Bool)
    (hρ : if critical then leafExponent q = 1 / 2 else leafExponent q < 1 / 2) :
    let s (n : ℕ) := if critical then Real.sqrt (n * Real.log n) else Real.sqrt n
    ∃ S, TendstoInDistribution (fun (n : ℕ) ω => (s n)⁻¹ • (countVector (grow q i₀ W n ω) -
      (n : ℝ) • countLimit q)) atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef
        S := by
  intro s
  let V (k : ℕ) := (hunif k).aemeasurable.mk (W k)
  have hV (k) : Measurable (V k) := (hunif k).aemeasurable.measurable_mk
  have he (k) : W k =ᵐ[P] V k := (hunif k).aemeasurable.ae_eq_mk
  obtain ⟨S, hS, hps⟩ := tree_gaussian_meas P V hV (hw.congr he) (fun n =>
    (hunif n).congr (he n).symm)
    q hq hs i₀ hcomm critical hρ
  refine ⟨S, hS.congr (fun n => ?_) (ae_of_all _ (fun _ => rfl)), hps⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω
  have hp : past V n ω = past W n ω := funext fun j => (hω j).symm
  rw [← treeHist_eq, ← treeHist_eq, hp]

end WantedExt.Biology.TypedCherryStrongLawWanted.RankedTree
