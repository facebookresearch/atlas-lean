/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.Probability.ProductBondPercolation
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finite exit events in a Cayley graph

`total_weight` specializes `Finset.prod_add` to the factors `p e + (1 - p e)`. The weights
of all subsets of a finite set sum to one even for arbitrary real parameters.
-/

noncomputable section

open Filter MeasureTheory Finset SimpleGraph
open MathlibExt.Probability.ProductBondPercolation
open scoped ENNReal

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

@[expose] public def ball (n : ℕ) : Finset G :=
  (show Set.Finite {g : G | P.wordLength g ≤ n} from Set.finite_coe_iff.mp
    (P.finite_wordLength_le n)).toFinset

@[simp] public lemma mem_ball {x : G} {n : ℕ} : x ∈ ball P n ↔ P.wordLength x ≤ n := by
  simp [ball]

public lemma card_ball (n : ℕ) : (ball P n).card = P.growth n := by
  rw [ball, ← Set.ncard_eq_toFinset_card _ (Set.finite_coe_iff.mp (P.finite_wordLength_le n))]
  exact (Nat.card_coe_set_eq _).symm

@[expose] public def edges (Λ : Finset G) : Finset (Sym2 G) := by
  classical
  exact Λ.biUnion fun x => ((ball P 1).erase 1).image fun a => s(x, x * a)

@[expose] public def exits (Λ : Finset G) (A : Finset (Sym2 G)) : Prop :=
  ∃ y ∉ Λ, (fromEdgeSet (A : Set (Sym2 G))).Reachable 1 y

@[expose] public def chance {E : Type} (W : Finset E) (p : E → ℝ) (U : Finset E → Prop) : ℝ := by
  classical
  exact ∑ A ∈ W.powerset, if U A then ∏ e ∈ W, (if e ∈ A then p e else 1 - p e) else 0

@[expose] public def sparse : Prop := ∃ᶠ n in atTop, P.growth n ≤ n ^ 16

section Trials

variable {E : Type} {W : Finset E} {a : E}

public theorem chance_insert [DecidableEq E] (ha : a ∉ W) (p : E → ℝ) (U : Finset E → Prop) :
    chance (insert a W) p U = (1 - p a) * chance W p U +
      p a * chance W p (fun A => U (insert a A)) := by
  classical
  unfold chance
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro A hA
    have h : a ∉ A := notMem_mono (mem_powerset.mp hA) ha
    simp [prod_insert ha, h, mul_ite]
  · apply sum_congr rfl
    intro A hA
    by_cases hu : U (insert a A)
    · simp only [hu, ite_true, prod_insert ha, mem_insert_self]
      congr 1
      apply prod_congr rfl
      intro e he
      have h : e ≠ a := by rintro rfl; contradiction
      simp [h]
    · simp [hu]

public lemma chance_mono_event {p : E → ℝ} {U V : Finset E → Prop}
    (hp : ∀ e ∈ W, p e ∈ Set.Icc (0 : ℝ) 1) (h : ∀ A ⊆ W, U A → V A) :
    chance W p U ≤ chance W p V := by
  classical
  apply sum_le_sum
  intro A hA
  by_cases hu : U A
  · simp [hu, h A (mem_powerset.mp hA) hu]
  · simp only [hu, ite_false]
    split
    · apply prod_nonneg
      intro e he
      split
      · exact (hp e he).1
      · exact sub_nonneg.mpr (hp e he).2
    · exact le_rfl

public theorem chance_mono (W : Finset E) {p q : E → ℝ} (U : Finset E → Prop)
    (hU : ∀ A B, A ⊆ B → U A → U B) (hp : ∀ e ∈ W, 0 ≤ p e)
    (hpq : ∀ e ∈ W, p e ≤ q e) (hq : ∀ e ∈ W, q e ≤ 1) :
    chance W p U ≤ chance W q U := by
  classical
  induction W using Finset.induction_on generalizing U with
  | empty => simp [chance]
  | @insert a W ha ih =>
    simp only [forall_mem_insert] at hp hpq hq
    let V : Finset E → Prop := fun A => U (insert a A)
    have hV : ∀ A B, A ⊆ B → V A → V B := fun _ _ h => hU _ _ (insert_subset_insert a h)
    have hUV : chance W q U ≤ chance W q V :=
      chance_mono_event (fun e he => ⟨(hp.2 e he).trans (hpq.2 e he), hq.2 e he⟩)
        (fun A _ => hU _ _ (subset_insert a A))
    rw [chance_insert ha, chance_insert ha]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih U hU hp.2 hpq.2 hq.2)
      (sub_nonneg.mpr (hpq.1.trans hq.1)))
      (mul_le_mul_of_nonneg_left (ih V hV hp.2 hpq.2 hq.2) hp.1)).trans ?_
    change _ ≤ (1 - q a) * chance W q U + q a * chance W q V
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq.1) (sub_nonneg.mpr hUV)]

public lemma weight_nonneg [DecidableEq E] {p : E → ℝ}
    (h : ∀ e ∈ W, p e ∈ Set.Icc (0 : ℝ) 1) (A : Finset E) :
    0 ≤ ∏ e ∈ W, (if e ∈ A then p e else 1 - p e) := by
  classical
  apply prod_nonneg
  intro e he
  split
  · exact (h e he).1
  · exact sub_nonneg.mpr (h e he).2

open scoped Classical in
public lemma chance_sum [DecidableEq E] (W : Finset E) (p : E → ℝ) (U : Finset E → Prop) :
    chance W p U = ∑ A ∈ W.powerset,
      (∏ e ∈ W, if e ∈ A then p e else 1 - p e) * (if U A then 1 else 0) := by
  apply sum_congr rfl
  intro A _
  by_cases h : U A
  · simp only [h, ite_true, mul_one]
    exact prod_congr rfl fun e _ => by by_cases he : e ∈ A <;> simp [he]
  · simp [h]

public lemma total_weight [DecidableEq E] (W : Finset E) (p : E → ℝ) :
    (∑ A ∈ W.powerset, ∏ e ∈ W, if e ∈ A then p e else 1 - p e) = 1 := by
  have h := Finset.prod_add p (fun e => 1 - p e) W
  simp only [add_sub_cancel, prod_const_one] at h
  refine Eq.trans (sum_congr rfl fun A hA => ?_) h.symm
  rw [prod_ite, filter_mem_eq_of_subset (mem_powerset.mp hA), filter_notMem_eq_sdiff]

public lemma chance_full (W : Finset E) (p : E → ℝ) : chance W p (fun _ => True) = 1 := by
  classical
  simpa only [chance_sum, ite_true, mul_one] using total_weight W p

public lemma chance_bounds {p : E → ℝ} (h : ∀ e ∈ W, p e ∈ Set.Icc (0 : ℝ) 1)
    (U : Finset E → Prop) : chance W p U ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · rw [chance_sum]
    exact sum_nonneg fun A _ => mul_nonneg (weight_nonneg h A) (by split <;> simp)
  · exact (chance_mono_event (U := U) (V := fun _ => True) h (fun _ _ _ => trivial)).trans_eq
      (chance_full W p)

public lemma chance_compl (W : Finset E) (p : E → ℝ) (U : Finset E → Prop) :
    chance W p U + chance W p (fun A => ¬ U A) = 1 := by
  classical
  rw [chance_sum, chance_sum, ← sum_add_distrib]
  apply Eq.trans _ (total_weight W p)
  exact sum_congr rfl fun A _ => by by_cases h : U A <;> simp [h]

public lemma measurable_weight [DecidableEq E] {X : Type} [MeasurableSpace X]
    (W : Finset E) (p : X → E → ℝ)
    (h : ∀ e ∈ W, Measurable (fun x => p x e)) (A : Finset E) :
    Measurable (fun x => ∏ e ∈ W, if e ∈ A then p x e else 1 - p x e) := by
  classical
  apply Finset.measurable_prod
  intro e he
  by_cases ha : e ∈ A
  · simpa only [ha, ite_true] using h e he
  · simp only [ha, ite_false]
    exact (measurable_const (a := (1:ℝ))).sub (h e he)

public lemma measurable_chance {X : Type} [MeasurableSpace X] (W : Finset E) (p : X → E → ℝ)
    (h : ∀ e ∈ W, Measurable (fun x => p x e)) (U : Finset E → Prop) :
    Measurable (fun x => chance W (p x) U) := by
  classical
  simp_rw [chance_sum]
  exact Finset.measurable_sum _ fun A _ => (measurable_weight W p h A).mul measurable_const

public lemma integrable_chance {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (W : Finset E) (p : X → E → ℝ) (h : ∀ e ∈ W, Measurable (fun x => p x e))
    (hb : ∀ x, ∀ e ∈ W, p x e ∈ Set.Icc (0 : ℝ) 1) (U : Finset E → Prop) :
    Integrable (fun x => chance W (p x) U) μ := by
  apply (integrable_const (1:ℝ)).mono' (measurable_chance W p h U).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (chance_bounds (hb x) U).1]
    exact (chance_bounds (hb x) U).2

public lemma thin (W : Finset E) (p : E → ℝ) (U : Finset E → Prop)
    (T : E → Prop) [DecidablePred T] :
    chance W (fun e => if T e then p e else 0) U = chance W p (fun A => U (A.filter T)) := by
  classical
  induction W using Finset.induction_on generalizing U with
  | empty => simp only [chance, powerset_empty, sum_singleton, filter_empty, prod_empty]
  | insert a W ha ih =>
    rw [chance_insert ha, chance_insert ha, ih, ih]
    by_cases h : T a
    · simp only [h, ite_true, filter_insert]
    · simp only [h, ite_false, filter_insert]; ring

public lemma force [DecidableEq E] (W : Finset E) (p : E → ℝ) (U : Finset E → Prop)
    (T : E → Prop) [DecidablePred T] :
    chance W (fun e => if T e then 1 else p e) U =
      chance W p (fun A => U (A ∪ W.filter T)) := by
  classical
  induction W using Finset.induction_on generalizing U with
  | empty => simp [chance]
  | insert a W ha ih =>
    rw [chance_insert ha, chance_insert ha, ih, ih]
    by_cases h : T a
    · simp only [h, ite_true, filter_insert, union_insert, insert_union, insert_idem]; ring
    · simp only [h, ite_false, filter_insert, insert_union]

private lemma sum_split [DecidableEq E] (ha : a ∉ W) (p : E → ℝ) (F : Finset E → ℝ) :
    (∑ A ∈ (insert a W).powerset,
      (∏ e ∈ insert a W, if e ∈ A then p e else 1 - p e) * F A) =
      (1 - p a) * (∑ A ∈ W.powerset, (∏ e ∈ W, if e ∈ A then p e else 1 - p e) * F A) +
      p a * (∑ A ∈ W.powerset, (∏ e ∈ W, if e ∈ A then p e else 1 - p e) * F (insert a A)) := by
  classical
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun A hA => ?_
    simp [prod_insert ha, notMem_mono (mem_powerset.mp hA) ha, mul_assoc]
  · refine sum_congr rfl fun A _ => ?_
    simp only [prod_insert ha, mem_insert_self, ite_true, mul_assoc]
    congr 2
    apply prod_congr rfl
    intro e he
    have hn : e ≠ a := by rintro rfl; contradiction
    simp [hn]

-- Independent channels combine by multiplying the closed probabilities.
public lemma combine [DecidableEq E] (W : Finset E) (p q : E → ℝ) (U : Finset E → Prop) :
    chance W (fun e => p e + (1 - p e) * q e) U =
      ∑ A ∈ W.powerset, (∏ e ∈ W, if e ∈ A then p e else 1 - p e) *
        chance W q (fun B => U (A ∪ B)) := by
  classical
  induction W using Finset.induction_on generalizing U with
  | empty => simp [chance]
  | insert a W ha ih =>
    rw [chance_insert ha, sum_split ha, ih, ih]
    simp_rw [chance_insert ha q, insert_union, union_insert, insert_idem]
    simp only [mul_add, ← mul_assoc, sum_add_distrib]
    simp_rw [mul_comm (∏ e ∈ W, if e ∈ (_ : Finset E) then p e else 1 - p e) (1 - q a),
      mul_comm (∏ e ∈ W, if e ∈ (_ : Finset E) then p e else 1 - p e) (q a), mul_assoc, ← mul_sum]
    ring

end Trials

omit [Finite ι] in
public lemma step_iff (x y : G) : (mulCayley (Set.range P.val)).Adj x y ↔
    x ≠ y ∧ P.wordLength (x⁻¹ * y) ≤ 1 := by
  rw [mulCayley_adj]
  constructor
  · rintro ⟨hne, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact ⟨hne, (P.wordLength_le_iff _).mpr ⟨[(i, true)], le_rfl, by simp [hi]⟩⟩
    · exact ⟨hne, (P.wordLength_le_iff _).mpr ⟨[(i, false)], le_rfl, by simp [hi]⟩⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    obtain ⟨_ | ⟨⟨i, b⟩, l⟩, hl, he⟩ := (P.wordLength_le_iff _).mp h
    · exact (hne (by simpa [eq_inv_mul_iff_mul_eq] using he)).elim
    · have : l = [] := by simpa using hl
      subst l
      cases b
      · right; exact ⟨i, by simpa using congrArg Inv.inv he⟩
      · left; exact ⟨i, by simpa using he⟩

public lemma mem_edges {Λ : Finset G} {x y : G} : s(x, y) ∈ edges P Λ ↔
    (mulCayley (Set.range P.val)).Adj x y ∧ (x ∈ Λ ∨ y ∈ Λ) := by
  classical
  have aux (a b : G) (ha : a ∈ Λ) (h : (mulCayley (Set.range P.val)).Adj a b) :
      s(a, b) ∈ edges P Λ := by
    obtain ⟨hne, hl⟩ := (step_iff P _ _).mp h
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨a⁻¹ * b, mem_erase.mpr
      ⟨by simpa [inv_mul_eq_one] using hne, (mem_ball P).mpr hl⟩, by simp⟩⟩
  constructor
  · intro he
    obtain ⟨a, ha, he⟩ := mem_biUnion.mp he
    obtain ⟨b, hb, he⟩ := mem_image.mp he
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    have h : (mulCayley (Set.range P.val)).Adj a (a * b) := by
      rw [step_iff]; simpa [eq_comm] using And.intro hne ((mem_ball P).mp hb)
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, Or.inl ha⟩
    · exact ⟨h.symm, Or.inr ha⟩
  · rintro ⟨h, ha | hb⟩
    · exact aux _ _ ha h
    · rw [Sym2.eq_swap]; exact aux _ _ hb h.symm

private theorem exit_iff (Λ : Finset G) (ω : Sym2 G → Bool) :
    ¬ gcluster (mulCayley (Set.range P.val)) ω 1 ⊆ Λ ↔
      exits Λ ((edges P Λ).filter fun e => ω e = true) := by
  let F := openSubgraph (mulCayley (Set.range P.val)) ω
  let A := (edges P Λ).filter fun e => ω e = true
  let B := fromEdgeSet (A : Set (Sym2 G))
  have hB : B ≤ F := by
    intro x y h
    obtain ⟨he, hne⟩ := (fromEdgeSet_adj _).mp h
    obtain ⟨hm, ho⟩ := mem_filter.mp he
    exact ⟨(fromEdgeSet_adj _).mpr ⟨ho, hne⟩, ((mem_edges P).mp hm).1⟩
  constructor
  · intro hn
    by_contra h
    apply hn
    have hs : ∀ x, B.Reachable 1 x → x ∈ Λ := fun x hx => by_contra fun hn => h ⟨x, hn, hx⟩
    have aux {x y : G} (w : F.Walk x y) (hx : B.Reachable 1 x) : B.Reachable 1 y := by
      induction w with
      | nil => exact hx
      | @cons x y z hxy w ih =>
        have e : B.Adj x y := (fromEdgeSet_adj _).mpr ⟨mem_filter.mpr
          ⟨(mem_edges P).mpr ⟨hxy.2, Or.inl (hs x hx)⟩, ((fromEdgeSet_adj _).mp hxy.1).1⟩, hxy.ne⟩
        exact ih (hx.trans e.reachable)
    rintro y ⟨w⟩
    exact hs y (aux w .rfl)
  · rintro ⟨y, hy, h⟩ hsub
    exact hy (hsub (h.mono hB))

private theorem exit_probability (Λ : Finset G) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let U := {ω | ¬ gcluster (mulCayley (Set.range P.val)) ω 1 ⊆ Λ}
    MeasurableSet U ∧ (gbernoulliLaw p hp hp').real U =
      chance (edges P Λ) (fun _ => p) (exits Λ) := by
  classical
  let W := edges P Λ
  let S := W.powerset.filter (exits Λ)
  let C (A : Finset (Sym2 G)) := (W : Set (Sym2 G)).pi fun e => ({decide (e ∈ A)} : Set Bool)
  have cm (A) : MeasurableSet (C A) := MeasurableSet.pi W.countable_toSet
    (fun _ _ => measurableSet_singleton _)
  have ce (A) (ha : A ∈ S) (ω : Sym2 G → Bool) :
      ω ∈ C A ↔ W.filter (fun e => ω e = true) = A := by
    have hs := mem_powerset.mp (mem_filter.mp ha).1
    constructor
    · intro h
      ext e
      rw [mem_filter]
      by_cases he : e ∈ W
      · have hw : ω e = decide (e ∈ A) := h e he
        simp [he, hw]
      · simp [he, notMem_mono hs he]
    · rintro rfl e he
      simp [show e ∈ W from he]
  have hd : (S : Set (Finset (Sym2 G))).PairwiseDisjoint C := by
    intro A ha B hb hne
    exact Set.disjoint_left.mpr fun ω h h' =>
      hne (((ce A ha ω).mp h).symm.trans ((ce B hb ω).mp h'))
  have eq : {ω | ¬ gcluster (mulCayley (Set.range P.val)) ω 1 ⊆ Λ} = ⋃ A ∈ S, C A := by
    ext ω
    rw [Set.mem_ofPred_eq, exit_iff, Set.mem_iUnion₂]
    constructor
    · intro h
      have hS : W.filter (fun e => ω e = true) ∈ S :=
        mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h⟩
      exact ⟨_, hS, (ce _ hS ω).mpr rfl⟩
    · rintro ⟨A, ha, h⟩
      rw [(ce A ha ω).mp h]
      exact (mem_filter.mp ha).2
  dsimp only
  rw [eq]
  refine ⟨MeasurableSet.biUnion S.countable_toSet (fun A _ => cm A), ?_⟩
  rw [gbernoulliLaw, measureReal_biUnion_finset hd (fun A _ => cm A), chance, ← sum_filter]
  apply sum_congr rfl
  intro A _
  dsimp only [C]
  rw [Measure.real, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ A <;> simp [he]

public theorem critical_lt_of_exits [Countable G] {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (h : ∀ Λ : Finset G, 1 ∈ Λ → 1 / 2 ≤ chance (edges P Λ) (fun _ => p) (exits Λ)) :
    criticalProb (mulCayley (Set.range P.val)) < 1 := by
  classical
  let F := mulCayley (Set.range P.val)
  let μ : Measure (Sym2 G → Bool) := gbernoulliLaw p hp hp'.le
  have : IsProbabilityMeasure μ := by unfold μ gbernoulliLaw; infer_instance
  let U (n : ℕ) := {ω | ¬ gcluster F ω 1 ⊆ ball P n}
  have hm (n) : MeasurableSet (U n) := (exit_probability P (ball P n) hp hp'.le).1
  have ha : Antitone U := by
    intro n m hnm ω hw hsub
    exact hw fun x hx => (mem_ball P).mpr (((mem_ball P).mp (hsub hx)).trans hnm)
  have hl : ENNReal.ofReal (1 / 2) ≤ μ (⋂ n, U n) := by
    rw [ha.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun n => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr ?_
    change 1 / 2 ≤ μ.real (U n)
    exact (h (ball P n) (by simp)).trans_eq (exit_probability P (ball P n) hp hp'.le).2.symm
  have hi : (⋂ n, U n) ⊆ {ω | ∃ x : G, (gcluster F ω x).Infinite} := by
    intro ω hw
    refine ⟨1, fun hf => ?_⟩
    apply Set.mem_iInter.mp hw (hf.toFinset.sup P.wordLength)
    exact fun x hx => (mem_ball P).mpr (le_sup (hf.mem_toFinset.mpr hx))
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
    (hl.trans (measure_mono hi))
  refine lt_of_le_of_lt (csInf_le ?_ (Set.mem_insert_of_mem _ ⟨hp, hp'.le, hpos⟩)) hp'
  refine ⟨0, ?_⟩
  rintro q (rfl | ⟨hq, _⟩)
  · exact zero_le_one
  · exact hq

end MathlibExt.Probability.CayleyBonds
