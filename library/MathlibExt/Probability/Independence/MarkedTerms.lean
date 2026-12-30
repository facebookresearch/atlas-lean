/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Count
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.Independence.InfinitePi

/-!
# The marked terms of an i.i.d. sequence

Let `F 0, F 1, …` be i.i.d. random variables, each of which is marked or not according to its
value. The values at the marked terms, taken in order, form an i.i.d. sequence with the law of the
value of a term given that it is marked, and this sequence is independent of the marks.

## Main definitions

* `ProbabilityTheory.markIndex x i`: the index of the `(i + 1)`-th marked term of a sequence `x`
  of marks.

## Main results

* `ProbabilityTheory.hasLaw_marks_prod_markedTerms`: the joint law of the marks and of the values
  at the marked terms is a product of two i.i.d. laws.
* `ProbabilityTheory.ae_infinite_marks`: i.i.d. marks that charge `true` are infinitely often
  `true`.
* `MeasureTheory.Measure.map_prodMk_infinitePi_prod`: the coordinatewise pairing of two product
  measures is the product of the paired measures.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### The index of a marked term -/

/-- **Index of a marked term.** For a sequence $x_0, x_1, \dots$ of marks, each true or false, and
an integer $i \ge 0$, this is the index of the $(i + 1)$-th true mark: the $k$ such that $x_k$ is
true and exactly $i$ of the marks $x_0, \dots, x_{k-1}$ are true. It is $0$ when at most $i$ of the
marks are true. -/
noncomputable def markIndex (x : ℕ → Bool) (i : ℕ) : ℕ :=
  sInf {k | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i}

theorem markIndex_eq {x : ℕ → Bool} {i k : ℕ} (h1 : x k = true)
    (h2 : Nat.count (fun j ↦ x j = true) k = i) : markIndex x i = k := by
  have hset : {k | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i} = {k} := by
    ext m
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h3, h4⟩
      rcases lt_trichotomy m k with h | h | h
      · have := Nat.count_strict_mono (p := fun j ↦ x j = true) h3 h
        omega
      · exact h
      · have := Nat.count_strict_mono (p := fun j ↦ x j = true) h1 h
        omega
    · rintro rfl
      exact ⟨h1, h2⟩
  rw [markIndex, hset, csInf_singleton]

-- When infinitely many indices are marked, the index of the `(i + 1)`-th marked term is marked and
-- has `i` marked indices before it.
theorem markIndex_spec {x : ℕ → Bool} (hx : {k | x k = true}.Infinite) (i : ℕ) :
    x (markIndex x i) = true ∧ Nat.count (fun j ↦ x j = true) (markIndex x i) = i := by
  have h1 := Nat.nth_mem_of_infinite (p := fun j ↦ x j = true) hx i
  have h2 := Nat.count_nth_of_infinite (p := fun j ↦ x j = true) hx i
  rw [markIndex_eq h1 h2]
  exact ⟨h1, h2⟩

theorem markIndex_injective {x : ℕ → Bool} (hx : {k | x k = true}.Infinite) :
    Function.Injective (markIndex x) := fun i j hij ↦ by
  rw [← (markIndex_spec hx i).2, ← (markIndex_spec hx j).2, hij]

private lemma measurable_count_marks (k : ℕ) :
    Measurable fun x : ℕ → Bool ↦ Nat.count (fun j ↦ x j = true) k := by
  simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b = true then (1 : ℕ) else 0)).comp
      (measurable_pi_apply i)

theorem measurable_markIndex (i : ℕ) : Measurable fun x : ℕ → Bool ↦ markIndex x i := by
  have hP : ∀ k, MeasurableSet
      {x : ℕ → Bool | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i} := fun k ↦
    (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).inter
      (measurableSet_eq_fun (measurable_count_marks k) measurable_const)
  refine measurable_to_countable' fun k ↦ ?_
  have hset : (fun x : ℕ → Bool ↦ markIndex x i) ⁻¹' {k} =
      {x : ℕ → Bool | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i} ∪
        ({x | k = 0} ∩ ⋂ m, {x : ℕ → Bool | x m = true ∧
          Nat.count (fun j ↦ x j = true) m = i}ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_inter_iff,
      mem_iInter, mem_compl_iff]
    constructor
    · intro h
      by_cases hne : {k | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i}.Nonempty
      · left
        rw [← h]
        exact Nat.sInf_mem hne
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨?_, fun m hm ↦ ?_⟩
        · rw [← h, markIndex, hne, Nat.sInf_empty]
        · have : m ∈ (∅ : Set ℕ) := by rw [← hne]; exact hm
          exact this
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact markIndex_eq h1 h2
      · have hempty : {k | x k = true ∧ Nat.count (fun j ↦ x j = true) k = i} = ∅ :=
          eq_empty_iff_forall_notMem.2 fun m hm ↦ h2 m hm
        rw [markIndex, hempty, Nat.sInf_empty, h1]
  rw [hset]
  exact (hP k).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m ↦ (hP m).compl))

-- The marks of a sequence and the values at its marked terms are measurable functions of the
-- sequence.
theorem measurable_marks_prodMk_markedTerms {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {m : S → Bool} (hm : Measurable m) {v : S → E} (hv : Measurable v) :
    Measurable fun y : ℕ → S ↦ ((fun j ↦ m (y j)),
      fun i ↦ v (y (markIndex (fun j ↦ m (y j)) i))) := by
  have h1 : Measurable fun (y : ℕ → S) (j : ℕ) ↦ m (y j) :=
    measurable_pi_iff.2 fun j ↦ hm.comp (measurable_pi_apply j)
  refine h1.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
  have h2 : Measurable fun p : ℕ × (ℕ → S) ↦ v (p.2 p.1) :=
    measurable_from_prod_countable_right fun n ↦ hv.comp (measurable_pi_apply n)
  exact h2.comp (((measurable_markIndex i).comp h1).prodMk measurable_id)

/-! ### Independence of the marks and the marked terms -/

-- Under an i.i.d. law of marks that charges `true`, almost surely infinitely many indices are
-- marked.
theorem ae_infinite_marks {β : Measure Bool} [IsProbabilityMeasure β] (hβ : β {true} ≠ 0) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ β), {k | x k = true}.Infinite := by
  have hfalse : β {false} < 1 := by
    have h1 : β {true} + β {false} = 1 := by
      rw [← measure_union (by simp) (measurableSet_singleton _), ← measure_univ (μ := β)]
      congr 1
      ext b
      cases b <;> simp
    rw [← h1, add_comm]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hβ
  have hzero : ∀ n : ℕ,
      (Measure.infinitePi fun _ : ℕ ↦ β) {x | ∀ j, n ≤ j → x j = false} = 0 := by
    intro n
    have hle : ∀ k : ℕ, (Measure.infinitePi fun _ : ℕ ↦ β) {x | ∀ j, n ≤ j → x j = false} ≤
        β {false} ^ k := by
      intro k
      calc (Measure.infinitePi fun _ : ℕ ↦ β) {x | ∀ j, n ≤ j → x j = false}
          ≤ (Measure.infinitePi fun _ : ℕ ↦ β)
              (Set.pi (Finset.Ico n (n + k) : Finset ℕ) fun _ ↦ {false}) :=
            measure_mono fun x hx j hj ↦ hx j (Finset.mem_Ico.1 (Finset.mem_coe.1 hj)).1
        _ = β {false} ^ k := by
            rw [Measure.infinitePi_pi (fun _ : ℕ ↦ β) fun _ _ ↦ measurableSet_singleton _]
            simp
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hfalse) hle)
      zero_le
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hzero)
  simp only [mem_ofPred_eq, not_infinite] at hx
  obtain ⟨n, hn⟩ := hx.bddAbove
  refine mem_iUnion.2 ⟨n + 1, fun j hj ↦ ?_⟩
  by_contra h
  have : j ≤ n := hn (by simpa using h)
  omega

-- The image of a product of two product measures under the coordinatewise pairing is the product of
-- the paired measures.
theorem _root_.MeasureTheory.Measure.map_prodMk_infinitePi_prod {ι X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : ι → Measure X) (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
  have hm : Measurable fun (p : (ι → X) × (ι → Y)) i ↦ (p.1 i, p.2 i) :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hms : MeasurableSet (Set.pi (s : Set ι) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  -- Restrict to the finitely many coordinates in `s`.
  have h1 : MeasurePreserving
      (Prod.map (s.restrict : (ι → X) → s → X) (s.restrict : (ι → Y) → s → Y))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      ((Measure.pi fun i : s ↦ μ i).prod (Measure.pi fun i : s ↦ ν i)) :=
    MeasurePreserving.prod ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
      ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have h2 := (measurePreserving_arrowProdEquivProdArrow X Y s (fun i ↦ μ i) fun i ↦ ν i).symm
  have h3 := h2.comp h1
  have hpre : (fun (p : (ι → X) × (ι → Y)) i ↦ (p.1 i, p.2 i)) ⁻¹' Set.pi (s : Set ι) t =
      ((MeasurableEquiv.arrowProdEquivProdArrow X Y s).symm ∘
        Prod.map (s.restrict : (ι → X) → s → X) (s.restrict : (ι → Y) → s → Y)) ⁻¹'
        Set.pi univ fun i : s ↦ t i := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_univ, true_implies, Subtype.forall]
    rfl
  rw [Measure.map_apply hm hms, hpre, h3.measure_preimage
    (MeasurableSet.univ_pi fun i : s ↦ ht i).nullMeasurableSet, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i ↦ ((μ i).prod (ν i)) (t i)

/-- **The marks and the marked terms of an i.i.d. sequence are independent.** Let
$F_0, F_1, \dots$ be independent random variables with values in a measurable space $S$, all of law
$\mu$. Let $m : S \to \{0, 1\}$ and $v : S \to E$ be measurable, where $E$ is a measurable space
and $\mu(m = 1) > 0$. Let $\lambda$ be a probability measure on $E$ that is the law of $v$ given
the mark: $\mu(m = 1,\, v \in A) = \mu(m = 1)\, \lambda(A)$ for every measurable
$A \subseteq E$. Call the term $F_j$ marked when $m(F_j) = 1$, and let $K_0 < K_1 < \cdots$ be the
indices of the marked terms; there are infinitely many of them almost surely.

Then the sequence of marks $(m(F_j))_{j \ge 0}$ and the sequence $(v(F_{K_i}))_{i \ge 0}$ are
independent, the marks are independent with the law of $m$ under $\mu$, and the $v(F_{K_i})$ are
independent of law $\lambda$. -/
theorem hasLaw_marks_prod_markedTerms {Ω S E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace S] [MeasurableSpace E] {μ : Measure S} {lam : Measure E}
    [IsProbabilityMeasure lam] {F : ℕ → Ω → S} (hF : ∀ j, HasLaw (F j) μ P) (hFind : iIndepFun F P)
    {m : S → Bool} (hm : Measurable m) {v : S → E} (hv : Measurable v)
    (h0 : μ {x | m x = true} ≠ 0)
    (hmv : ∀ A, MeasurableSet A → μ {x | m x = true ∧ v x ∈ A} = μ {x | m x = true} * lam A) :
    HasLaw (fun ω ↦ ((fun j ↦ m (F j ω)), fun i ↦ v (F (markIndex (fun j ↦ m (F j ω)) i) ω)))
      ((Measure.infinitePi fun _ : ℕ ↦ μ.map m).prod (Measure.infinitePi fun _ : ℕ ↦ lam)) P := by
  classical
  have hP : IsProbabilityMeasure P := hFind.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := by
    rw [← (hF 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hF 0).aemeasurable).2 hP
  have hβ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ
  obtain ⟨e₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure lam
  have hβtrue : (μ.map m) {true} = μ {x | m x = true} :=
    Measure.map_apply hm (measurableSet_singleton _)
  have hβfalse : (μ.map m) {false} = μ {x | m x = false} :=
    Measure.map_apply hm (measurableSet_singleton _)
  -- The value of a term, or `e₀` if the term is not marked.
  set h : Bool × E → Bool × E := fun p ↦ (p.1, if p.1 = true then p.2 else e₀) with hh
  have hhm : Measurable h := measurable_fst.prodMk
    (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      measurable_const)
  set k : S → Bool × E := fun x ↦ h (m x, v x) with hk
  have hkm : Measurable k := hhm.comp (hm.prodMk hv)
  -- The law of a marked term is that of an independent pair.
  have hklaw : μ.map k = ((μ.map m).prod lam).map h := by
    have : IsFiniteMeasure (μ.map k) := by
      have := (Measure.isProbabilityMeasure_map_iff hkm.aemeasurable).2 hμ
      infer_instance
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.map_apply hkm (hs.prod ht), Measure.map_apply hhm (hs.prod ht)]
    have hsplit : ∀ (ρ : Measure (Bool × E)) [IsFiniteMeasure ρ], ρ (h ⁻¹' s ×ˢ t) =
        (if true ∈ s then ρ ({true} ×ˢ t) else 0) +
          if false ∈ s ∧ e₀ ∈ t then ρ ({false} ×ˢ univ) else 0 := by
      intro ρ _
      have h1 : h ⁻¹' s ×ˢ t = (if true ∈ s then {true} ×ˢ t else ∅) ∪
          if false ∈ s ∧ e₀ ∈ t then {false} ×ˢ univ else ∅ := by
        ext ⟨c, e⟩
        cases c <;> by_cases h2 : true ∈ s <;> by_cases h3 : false ∈ s <;> by_cases h4 : e₀ ∈ t <;>
          simp [hh, h2, h3, h4]
      rw [h1, measure_union]
      · congr 1 <;> split_ifs <;> simp
      · split_ifs <;> simp [Set.disjoint_left]
      · split_ifs
        exacts [(measurableSet_singleton _).prod MeasurableSet.univ, MeasurableSet.empty]
    have h1 : μ (k ⁻¹' s ×ˢ t) = (μ.map fun x ↦ (m x, v x)) (h ⁻¹' s ×ˢ t) := by
      rw [Measure.map_apply (hm.prodMk hv) (hhm (hs.prod ht))]
      rfl
    have h2 : IsFiniteMeasure (μ.map fun x ↦ (m x, v x)) := by
      have := (Measure.isProbabilityMeasure_map_iff (hm.prodMk hv).aemeasurable).2 hμ
      infer_instance
    rw [h1, hsplit, hsplit, Measure.map_apply (hm.prodMk hv) ((measurableSet_singleton _).prod ht),
      Measure.map_apply (hm.prodMk hv) ((measurableSet_singleton _).prod MeasurableSet.univ),
      Measure.prod_prod, Measure.prod_prod, hβtrue, hβfalse, measure_univ, mul_one]
    congr 2
    · rw [← hmv t ht]
      congr 1
    · congr 1
      ext x
      simp
  -- The law of the whole sequence, through independent sequences of marks and values.
  set B : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ.map m with hB
  set V : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ lam with hV
  have hkP : IsProbabilityMeasure (μ.map k) :=
    (Measure.isProbabilityMeasure_map_iff hkm.aemeasurable).2 hμ
  have hXm : AEMeasurable (fun ω j ↦ k (F j ω)) P :=
    aemeasurable_pi_iff.2 fun j ↦ hkm.comp_aemeasurable (hF j).aemeasurable
  have hX : P.map (fun ω j ↦ k (F j ω)) = Measure.infinitePi fun _ : ℕ ↦ μ.map k := by
    refine ((hFind.comp (fun _ ↦ k) fun _ ↦ hkm).hasLaw_infinitePi (fun j ↦ ?_) hXm).map_eq
    refine ⟨hkm.comp_aemeasurable (hF j).aemeasurable, ?_⟩
    rw [← (hF j).map_eq, AEMeasurable.map_map_of_aemeasurable hkm.aemeasurable
      (hF j).aemeasurable]
  have hpairm : Measurable fun (p : (ℕ → Bool) × (ℕ → E)) (j : ℕ) ↦ (p.1 j, p.2 j) :=
    measurable_pi_iff.2 fun j ↦ ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hhseq : Measurable fun (q : ℕ → Bool × E) (j : ℕ) ↦ h (q j) :=
    measurable_pi_iff.2 fun j ↦ hhm.comp (measurable_pi_apply j)
  have hX' : (B.prod V).map (fun p j ↦ h (p.1 j, p.2 j)) =
      Measure.infinitePi fun _ : ℕ ↦ μ.map k := by
    have h1 := Measure.infinitePi_map_pi (fun _ : ℕ ↦ (μ.map m).prod lam) (f := fun _ ↦ h)
      fun _ ↦ hhm
    rw [← Measure.map_prodMk_infinitePi_prod, Measure.map_map hhseq hpairm] at h1
    rw [hklaw]
    exact h1
  -- The functional that extracts the marks and the marked terms.
  set Θ : (ℕ → Bool × E) → (ℕ → Bool) × (ℕ → E) := fun q ↦
    ((fun j ↦ (q j).1), fun i ↦ (q (markIndex (fun j ↦ (q j).1) i)).2) with hΘ
  have hfstm : Measurable fun (q : ℕ → Bool × E) (j : ℕ) ↦ (q j).1 :=
    measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hΘm : Measurable Θ := by
    refine hfstm.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
    have h1 : Measurable fun p : ℕ × (ℕ → Bool × E) ↦ (p.2 p.1).2 :=
      measurable_from_prod_countable_right fun n ↦ measurable_snd.comp (measurable_pi_apply n)
    exact h1.comp (((measurable_markIndex i).comp hfstm).prodMk measurable_id)
  have hinfB : ∀ᵐ p ∂(B.prod V), {n | p.1 n = true}.Infinite :=
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_infinite_marks (by rwa [hβtrue]))
  have hinfP : ∀ᵐ ω ∂P, {n | m (F n ω) = true}.Infinite := by
    have hms : AEMeasurable (fun ω j ↦ m (F j ω)) P :=
      aemeasurable_pi_iff.2 fun j ↦ hm.comp_aemeasurable (hF j).aemeasurable
    have h1 : P.map (fun ω j ↦ m (F j ω)) = B := by
      refine ((hFind.comp (fun _ ↦ m) fun _ ↦ hm).hasLaw_infinitePi (fun j ↦ ?_) hms).map_eq
      refine ⟨hm.comp_aemeasurable (hF j).aemeasurable, ?_⟩
      rw [← (hF j).map_eq, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
        (hF j).aemeasurable]
    refine ae_of_ae_map (p := fun x : ℕ → Bool ↦ {n | x n = true}.Infinite) hms ?_
    rw [h1]
    exact ae_infinite_marks (by rwa [hβtrue])
  have hY : (fun ω ↦ Θ fun j ↦ k (F j ω)) =ᵐ[P] fun ω ↦
      ((fun j ↦ m (F j ω)), fun i ↦ v (F (markIndex (fun j ↦ m (F j ω)) i) ω)) := by
    filter_upwards [hinfP] with ω hω
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact ite_eq_left (markIndex_spec hω i).1
  have hΘae : (fun p ↦ Θ fun j ↦ h (p.1 j, p.2 j)) =ᵐ[B.prod V] fun p ↦
      (p.1, fun i ↦ p.2 (markIndex p.1 i)) := by
    filter_upwards [hinfB] with p hp
    refine Prod.ext rfl (funext fun i ↦ ?_)
    exact ite_eq_left (markIndex_spec hp i).1
  have hskew : MeasurePreserving (fun p : (ℕ → Bool) × (ℕ → E) ↦
      (p.1, fun i ↦ p.2 (markIndex p.1 i))) (B.prod V) (B.prod V) := by
    refine (MeasurePreserving.id B).skew_product
      (g := fun (x : ℕ → Bool) (z : ℕ → E) (i : ℕ) ↦ z (markIndex x i)) ?_ ?_
    · refine measurable_pi_iff.2 fun i ↦ ?_
      have h1 : Measurable fun p : ℕ × (ℕ → E) ↦ p.2 p.1 :=
        measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
      exact h1.comp (((measurable_markIndex i).comp measurable_fst).prodMk measurable_snd)
    · filter_upwards [ae_infinite_marks (β := μ.map m) (by rwa [hβtrue])] with x hx
      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ lam)
        (markIndex_injective hx)
  refine ⟨(hΘm.comp_aemeasurable hXm).congr hY, ?_⟩
  rw [← Measure.map_congr hY, ← hskew.map_eq, ← Measure.map_congr hΘae]
  have h1 := AEMeasurable.map_map_of_aemeasurable (μ := P) hΘm.aemeasurable hXm
  have h2 := Measure.map_map (μ := B.prod V) hΘm (hhseq.comp hpairm)
  rw [hX] at h1
  have h3 : (B.prod V).map ((fun (q : ℕ → Bool × E) (j : ℕ) ↦ h (q j)) ∘
      fun (p : (ℕ → Bool) × (ℕ → E)) (j : ℕ) ↦ (p.1 j, p.2 j)) =
      Measure.infinitePi fun _ : ℕ ↦ μ.map k := hX'
  rw [h3] at h2
  exact h1.symm.trans h2

end ProbabilityTheory
