/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
public import MathlibExt.Probability.Process.PoissonGeneratingFunctional

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The branching property of splitting trees

The subtrees founded by the children of the ancestor of a splitting tree are independent copies of
the tree, independent of the data of the ancestor. This file proves this for the label tree of
`Domains.Biology.PopulationGenetics.SplittingTree` and draws its first consequences: the
expectation of a product over the children of the ancestor, the almost sure finiteness of the
population, and the count of the population through the first generation.

## Main definitions

* `subtree ω j`: the subtree founded by the `(j + 1)`-th child of the ancestor.
* `birthCount ω u t`: the number of birth ages of the individual `u` up to the age `t`.
* `ageAt t v`: the age of the ancestor at time `t`, or at its death.
* `IsRegularTree ω`: the conditions, met almost surely, under which the population is finite at
  every time and is counted by the first generation.

## Main results

* `map_ancestor_subtree`: the branching property.
* `lintegral_mul_prod_subtree`: the expectation of a product over the children of the ancestor.
* `ae_isRegularTree`: almost every outcome is regular; in particular finitely many individuals are
  born in a bounded time.
* `IsRegularTree.popSize_eq`: the population size through the first generation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.SplittingTree

/-! ### The subtrees of the ancestor's children -/

/-- **Subtree founded by a child of the ancestor.** An outcome $\omega$ of a splitting tree gives
each Ulam–Harris label, a finite word of natural numbers that lists the birth ranks from an
individual up to the ancestor, the data of that individual: its lifetime, the gaps between its
births and the gaps between its mutations. For $j \ge 0$, the subtree founded by the $(j + 1)$-th
child of the ancestor is the outcome that gives each word $u$ the data that $\omega$ gives to the
word $u$ followed by $j$, the label of the individual that is to this child what $u$ is to the
ancestor. It is defined whether or not the child is born. -/
def subtree (ω : Sample) (j : ℕ) : Sample := fun u ↦ ω (u ++ [j])

variable {ω : Sample}

theorem isBorn_append_singleton (j : ℕ) (u : List ℕ) :
    IsBorn ω (u ++ [j]) ↔
      ENNReal.ofReal (birthAge ω [] j) < life ω [] ∧ IsBorn (subtree ω j) u := by
  induction u with
  | nil => simp [IsBorn]
  | cons k u ih =>
    change IsBorn ω (u ++ [j]) ∧ _ ↔ _ ∧ IsBorn (subtree ω j) u ∧ _
    rw [ih, and_assoc]
    rfl

theorem birthTime_append_singleton (j : ℕ) (u : List ℕ) :
    birthTime ω (u ++ [j]) = birthAge ω [] j + birthTime (subtree ω j) u := by
  induction u with
  | nil => simp [birthTime]
  | cons k u ih =>
    change birthTime ω (u ++ [j]) + birthAge ω (u ++ [j]) k =
      birthAge ω [] j + (birthTime (subtree ω j) u + birthAge (subtree ω j) u k)
    rw [ih, add_assoc]
    rfl

theorem isAlive_append_singleton (t : ℝ) (j : ℕ) (u : List ℕ) :
    IsAlive ω t (u ++ [j]) ↔ ENNReal.ofReal (birthAge ω [] j) < life ω [] ∧
      IsAlive (subtree ω j) (t - birthAge ω [] j) u := by
  unfold IsAlive
  rw [isBorn_append_singleton, birthTime_append_singleton, and_assoc,
    show t - (birthAge ω [] j + birthTime (subtree ω j) u) =
      t - birthAge ω [] j - birthTime (subtree ω j) u by ring,
    show (birthAge ω [] j + birthTime (subtree ω j) u ≤ t) =
      (birthTime (subtree ω j) u ≤ t - birthAge ω [] j) by rw [le_sub_iff_add_le']]
  rfl

theorem isAlive_nil (t : ℝ) : IsAlive ω t [] ↔ 0 ≤ t ∧ ENNReal.ofReal t ≤ life ω [] := by
  simp [IsAlive, IsBorn, birthTime]

/-! ### Measurability -/

theorem measurable_life (u : List ℕ) : Measurable fun ω : Sample ↦ life ω u :=
  measurable_fst.comp (measurable_pi_apply u)

theorem measurable_birthAge (u : List ℕ) (j : ℕ) : Measurable fun ω : Sample ↦ birthAge ω u j :=
  PoissonProcess.measurable_arrivalTime (T := fun i (ω : Sample) ↦ (ω u).2.1 i)
    (fun i ↦ (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply u)))) (j + 1)

theorem measurable_birthTime (u : List ℕ) : Measurable fun ω : Sample ↦ birthTime ω u := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih => exact ih.add (measurable_birthAge u j)

theorem measurableSet_isBorn (u : List ℕ) : MeasurableSet {ω : Sample | IsBorn ω u} := by
  induction u with
  | nil => simp [IsBorn]
  | cons j u ih =>
    exact ih.inter (measurableSet_lt (measurable_birthAge u j).ennreal_ofReal (measurable_life u))

theorem measurableSet_isAlive (u : List ℕ) :
    MeasurableSet {p : ℝ × Sample | IsAlive p.2 p.1 u} := by
  have h1 : Measurable fun p : ℝ × Sample ↦ birthTime p.2 u :=
    (measurable_birthTime u).comp measurable_snd
  exact ((measurableSet_isBorn u).preimage measurable_snd).inter
    ((measurableSet_le h1 measurable_fst).inter
      (measurableSet_le (measurable_fst.sub h1).ennreal_ofReal
        ((measurable_life u).comp measurable_snd)))

-- The population size is jointly measurable in the time and the outcome.
theorem measurable_popSize : Measurable fun p : ℝ × Sample ↦ popSize p.2 p.1 := by
  change Measurable fun p : ℝ × Sample ↦ {u | IsAlive p.2 p.1 u}.ncard
  exact measurable_ncard.comp (Measurable.of_mem fun u ↦
    measurableSet_setOfPred.mp (measurableSet_isAlive u))

-- The individuals born by time `t`.
private def bornBy (ω : Sample) (t : ℝ) : Set (List ℕ) := {u | IsBorn ω u ∧ birthTime ω u ≤ t}

private lemma bornBy_mono (ω : Sample) {s t : ℝ} (hst : s ≤ t) : bornBy ω s ⊆ bornBy ω t :=
  fun _ hu ↦ ⟨hu.1, hu.2.trans hst⟩

private lemma measurableSet_finite_bornBy :
    MeasurableSet {p : ℝ × Sample | (bornBy p.2 p.1).Finite} := by
  have h : Measurable fun p : ℝ × Sample ↦ bornBy p.2 p.1 := by
    refine Measurable.of_mem fun u ↦ measurableSet_setOfPred.mp ?_
    exact ((measurableSet_isBorn u).preimage measurable_snd).inter
      (measurableSet_le ((measurable_birthTime u).comp measurable_snd) measurable_fst)
  exact h (Countable.measurableSet Countable.ofPred_finite)

/-! ### The branching property -/

section Law

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)

theorem measurable_subtree (j : ℕ) : Measurable fun ω : Sample ↦ subtree ω j :=
  measurable_pi_iff.2 fun u ↦ measurable_pi_apply (u ++ [j])

/-- **The branching property of a splitting tree.** Consider a splitting tree with lifetime law
$P_V$ on $[0, \infty]$, birth rate $b > 0$ and mutation rate $\nu > 0$. The data of the ancestor
(its lifetime, the gaps between its births and the gaps between its mutations) have the law of the
data of one individual and are independent of the sequence of the subtrees founded by its first,
second, … child, and these subtrees are independent of one another, each with the law of the whole
tree. The sequence of subtrees is infinite: it includes those of the children that the ancestor does
not live long enough to bear. -/
theorem map_ancestor_subtree :
    (measure PV hb hν).map (fun ω ↦ (ω [], subtree ω)) =
      (individualLaw PV hb hν).prod (Measure.infinitePi fun _ : ℕ ↦ measure PV hb hν) := by
  have hsub : Measurable (fun ω : Sample ↦ subtree ω) :=
    measurable_pi_iff.2 fun j ↦ measurable_subtree j
  -- The law of the subtrees.
  have hlaw : (measure PV hb hν).map (fun ω ↦ subtree ω) =
      Measure.infinitePi fun _ : ℕ ↦ measure PV hb hν := by
    have hinj : Function.Injective fun p : ℕ × List ℕ ↦ p.2 ++ [p.1] := by
      rintro ⟨i, u⟩ ⟨j, v⟩ h
      have h' := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h'
      exact Prod.ext h'.2 h'.1
    have h1 := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : List ℕ ↦ individualLaw PV hb hν) hinj
    have h2 := Measure.infinitePi_map_curry
      (fun (_ : ℕ) (_ : List ℕ) ↦ individualLaw PV hb hν)
    rw [← h1, Measure.map_map (MeasurableEquiv.curry ℕ (List ℕ) Data).measurable
      (measurable_pi_iff.2 fun p ↦ measurable_pi_apply _)] at h2
    exact h2
  -- The ancestor is independent of the subtrees.
  have hind : IndepFun (fun ω : Sample ↦ ω []) (fun ω ↦ subtree ω) (measure PV hb hν) := by
    have hi : iIndepFun (fun (u : List ℕ) (ω : Sample) ↦ ω u) (measure PV hb hν) :=
      iIndepFun_infinitePi (P := fun _ : List ℕ ↦ individualLaw PV hb hν)
        (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hd := indep_iSup_of_disjoint
      (fun u ↦ (measurable_pi_apply (X := fun _ : List ℕ ↦ Data) u).comap_le) hi
      (S := {[]}) (T := {[]}ᶜ) disjoint_compl_right
    refine indep_of_indep_of_le hd ?_ ?_
    · exact le_iSup₂_of_le (f := fun (u : List ℕ) (_ : u ∈ ({[]} : Set (List ℕ))) ↦
        MeasurableSpace.comap (fun ω : Sample ↦ ω u) inferInstance) [] rfl le_rfl
    · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup_le fun j ↦ iSup_le fun u ↦ ?_
      exact le_iSup₂_of_le (f := fun (u : List ℕ) (_ : u ∈ ({[]}ᶜ : Set (List ℕ))) ↦
        MeasurableSpace.comap (fun ω : Sample ↦ ω u) inferInstance) (u ++ [j]) (by simp) le_rfl
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable hsub.aemeasurable, hlaw]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : List ℕ ↦ individualLaw PV hb hν) []

/-- **Number of birth ages of an individual up to a given age.** For an outcome of a splitting
tree, an individual $u$ and an age $t \ge 0$, this is the number of $n \ge 0$ such that the age at
which $u$ bears its $(n + 1)$-th child is at most $t$: the number of children that $u$ bears by the
age $t$ if it lives longer than that. The lifetime of $u$ is not read, and the value is $0$ when
there are infinitely many such $n$. -/
noncomputable def birthCount (ω : Sample) (u : List ℕ) (t : ℝ≥0) : ℕ :=
  PoissonProcess.count (fun i ω ↦ (ω u).2.1 i) t ω

-- The births of the ancestor and the subtrees of its children on their canonical space.
private abbrev FirstGen := ((ℕ → ℝ) × (ℕ → ℝ)) × (ℕ → Sample)

-- The law of the births and the mutations of the ancestor and of the subtrees of its children.
private noncomputable def firstGenLaw : Measure FirstGen :=
  ((Measure.infinitePi fun _ : ℕ ↦ expMeasure b).prod
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure ν)).prod
      (Measure.infinitePi fun _ : ℕ ↦ measure PV hb hν)

-- The product of `g` over the children born by age `t`, on the canonical space.
private noncomputable def firstGenProd (g : ℝ → Sample → ℝ) (t : ℝ≥0) (w : FirstGen) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range (PoissonProcess.count (fun i (w : FirstGen) ↦ w.1.1 i) t w),
    ENNReal.ofReal (g (PoissonProcess.arrivalTime (fun i (w : FirstGen) ↦ w.1.1 i) (j + 1) w)
      (w.2 j))

private lemma measurable_firstGenProd {g : ℝ → Sample → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (firstGenProd g)) :=
  PoissonProcess.measurable_prod_arrivalTime_mark (T := fun i (w : FirstGen) ↦ w.1.1 i)
    (F := fun j (w : FirstGen) ↦ w.2 j) (h := fun s ω ↦ ENNReal.ofReal (g s ω))
    (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd) hg.ennreal_ofReal

private lemma lintegral_firstGenProd {g : ℝ → Sample → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ s ω, 0 ≤ g s ω) (hg1 : ∀ s ω, g s ω ≤ 1)
    (t : ℝ≥0) :
    ∫⁻ w, firstGenProd g t w ∂(firstGenLaw PV hb hν) =
      ENNReal.ofReal (Real.exp (-(b * ∫ s in (0 : ℝ)..t,
        (1 - ∫ ω, g s ω ∂(measure PV hb hν))))) := by
  have hEb := isProbabilityMeasure_expMeasure hb
  have hEν := isProbabilityMeasure_expMeasure hν
  have hinst : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ ↦ expMeasure b) i) := fun _ ↦ hEb
  have hTm : ∀ i, Measurable fun w : FirstGen ↦ w.1.1 i := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hFm : ∀ j, Measurable fun w : FirstGen ↦ w.2 j := fun j ↦
    (measurable_pi_apply j).comp measurable_snd
  have hTlaw : (firstGenLaw PV hb hν).map (fun w i ↦ w.1.1 i) =
      Measure.infinitePi fun _ : ℕ ↦ expMeasure b :=
    (measurePreserving_fst.comp measurePreserving_fst).map_eq
  have hFlaw : (firstGenLaw PV hb hν).map (fun w j ↦ w.2 j) =
      Measure.infinitePi fun _ : ℕ ↦ measure PV hb hν :=
    measurePreserving_snd.map_eq
  have hT : ∀ i, HasLaw (fun w : FirstGen ↦ w.1.1 i) (expMeasure ((⟨b, hb.le⟩ : ℝ≥0) : ℝ))
      (firstGenLaw PV hb hν) := fun i ↦ by
    refine ⟨(hTm i).aemeasurable, ?_⟩
    have h := congrArg (Measure.map fun x : ℕ → ℝ ↦ x i) hTlaw
    rwa [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 hTm),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure b) i] at h
  have hF : ∀ j, HasLaw (fun w : FirstGen ↦ w.2 j) (measure PV hb hν)
      (firstGenLaw PV hb hν) := fun j ↦ by
    refine ⟨(hFm j).aemeasurable, ?_⟩
    have h := congrArg (Measure.map fun x : ℕ → Sample ↦ x j) hFlaw
    rwa [Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.2 hFm),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ measure PV hb hν) j] at h
  have hP : IsProbabilityMeasure (firstGenLaw PV hb hν) := (hF 0).isProbabilityMeasure
  have hTi : iIndepFun (fun i (w : FirstGen) ↦ w.1.1 i) (firstGenLaw PV hb hν) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hTm, hTlaw]
    exact congrArg _ (funext fun i ↦ (hT i).map_eq.symm)
  have hFi : iIndepFun (fun j (w : FirstGen) ↦ w.2 j) (firstGenLaw PV hb hν) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hFm, hFlaw]
    exact congrArg _ (funext fun i ↦ (hF i).map_eq.symm)
  have hTF : IndepFun (fun (w : FirstGen) i ↦ w.1.1 i) (fun w j ↦ w.2 j)
      (firstGenLaw PV hb hν) :=
    indepFun_prod (X := fun a : (ℕ → ℝ) × (ℕ → ℝ) ↦ a.1) (Y := fun y : ℕ → Sample ↦ y)
      measurable_fst measurable_id
  exact PoissonProcess.lintegral_prod_arrivalTime_mark (r := ⟨b, hb.le⟩) hb hT hTi hF hFi hTF
    hg hg0 hg1 t

-- First-generation decomposition: the expectation of a function `c` of the lifetime of the ancestor
-- times the product, over the children that it bears by an age `τ` depending on its lifetime, of a
-- `[0, 1]`-valued function `g` of the birth age and of the subtree of the child.
theorem lintegral_mul_prod_subtree {c : ℝ≥0∞ → ℝ≥0∞} (hc : Measurable c)
    {τ : ℝ≥0∞ → ℝ≥0} (hτ : Measurable τ) {g : ℝ → Sample → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg0 : ∀ s ω, 0 ≤ g s ω) (hg1 : ∀ s ω, g s ω ≤ 1) :
    ∫⁻ ω, c (life ω []) * ∏ j ∈ Finset.range (birthCount ω [] (τ (life ω []))),
        ENNReal.ofReal (g (birthAge ω [] j) (subtree ω j)) ∂(measure PV hb hν) =
      ∫⁻ v, c v * ENNReal.ofReal (Real.exp (-(b * ∫ s in (0 : ℝ)..τ v,
        (1 - ∫ ω, g s ω ∂(measure PV hb hν))))) ∂PV := by
  have hEb := isProbabilityMeasure_expMeasure hb
  have hEν := isProbabilityMeasure_expMeasure hν
  have hassoc : Measurable fun p : Data × (ℕ → Sample) ↦ (τ p.1.1, ((p.1.2, p.2) : FirstGen)) :=
    (hτ.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hprod : Measurable fun p : Data × (ℕ → Sample) ↦
      firstGenProd g (τ p.1.1) (p.1.2, p.2) := by
    have h := (measurable_firstGenProd hg).comp hassoc
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have hΨm : Measurable fun p : Data × (ℕ → Sample) ↦
      c p.1.1 * firstGenProd g (τ p.1.1) (p.1.2, p.2) :=
    (hc.comp (measurable_fst.comp measurable_fst)).mul hprod
  have hsub : Measurable (fun ω : Sample ↦ subtree ω) :=
    measurable_pi_iff.2 fun j ↦ measurable_subtree j
  have h0 : ∀ ω : Sample, c (life ω []) * ∏ j ∈ Finset.range (birthCount ω [] (τ (life ω []))),
        ENNReal.ofReal (g (birthAge ω [] j) (subtree ω j)) =
      c (ω []).1 * firstGenProd g (τ (ω []).1) ((ω []).2, subtree ω) := fun ω ↦ by
    simp only [firstGenProd, birthCount, birthAge, life, PoissonProcess.count,
      PoissonProcess.arrivalTime]
  have h1 : ∫⁻ ω, c (life ω []) * ∏ j ∈ Finset.range (birthCount ω [] (τ (life ω []))),
        ENNReal.ofReal (g (birthAge ω [] j) (subtree ω j)) ∂(measure PV hb hν) =
      ∫⁻ p, c p.1.1 * firstGenProd g (τ p.1.1) (p.1.2, p.2)
          ∂((measure PV hb hν).map fun ω ↦ (ω [], subtree ω)) := by
    rw [lintegral_map hΨm ((measurable_pi_apply []).prodMk hsub)]
    exact lintegral_congr h0
  rw [h1, map_ancestor_subtree, lintegral_prod _ hΨm.aemeasurable, individualLaw,
    lintegral_prod _ hΨm.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun v ↦ ?_
  have hm : Measurable (firstGenProd g (τ v)) := (measurable_firstGenProd hg).of_uncurry_left
  rw [← lintegral_firstGenProd PV hb hν hg hg0 hg1 (τ v), ← lintegral_const_mul _ hm,
    firstGenLaw, lintegral_prod _ (hm.const_mul _).aemeasurable]

/-! ### Almost sure regularity -/

/-- **Regular outcomes of a splitting tree.** An outcome is regular when, for every label $u$, the
age of $u$ at its first birth and the gaps between its successive births are positive, finitely many
birth ages of $u$ lie below any given bound, and the lifetime of $u$ is positive and differs from
each of its birth ages, and when, for every real $t$, finitely many individuals are born by time
$t$. -/
structure IsRegularTree (ω : Sample) : Prop where
  /-- The age at the first birth and the gaps between the births are positive. -/
  gap_pos : ∀ u i, 0 < (ω u).2.1 i
  /-- Finitely many birth ages lie below a given bound. -/
  finite_births : ∀ u (t : ℝ), {n | birthAge ω u n ≤ t}.Finite
  /-- Lifetimes are positive. -/
  life_pos : ∀ u, 0 < life ω u
  /-- No individual dies at one of its birth ages. -/
  birthAge_ne : ∀ u j, ENNReal.ofReal (birthAge ω u j) ≠ life ω u
  /-- Finitely many individuals are born by a given time. -/
  finite_born : ∀ t : ℝ, {u | IsBorn ω u ∧ birthTime ω u ≤ t}.Finite

theorem birthAge_pos_of_gap_pos {ω : Sample} {u : List ℕ} (h : ∀ i, 0 < (ω u).2.1 i) (j : ℕ) :
    0 < birthAge ω u j := by
  unfold birthAge PoissonProcess.arrivalTime
  exact Finset.sum_pos (fun i _ ↦ h i) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero j))

theorem birthTime_nonneg_of_gap_pos {ω : Sample} (h : ∀ u i, 0 < (ω u).2.1 i) (u : List ℕ) :
    0 ≤ birthTime ω u := by
  induction u with
  | nil => exact le_rfl
  | cons j u ih => exact add_nonneg ih (birthAge_pos_of_gap_pos (h u) j).le

theorem lt_birthCount_iff {ω : Sample} {u : List ℕ} (h : ∀ i, 0 < (ω u).2.1 i)
    (hfin : ∀ t : ℝ, {n | birthAge ω u n ≤ t}.Finite) {t : ℝ≥0} {j : ℕ} :
    j < birthCount ω u t ↔ birthAge ω u j ≤ t :=
  PoissonProcess.lt_count_iff (T := fun i (ω : Sample) ↦ (ω u).2.1 i) (ω := ω)
    (fun i ↦ (h i).le) (hfin t)

-- Almost surely an individual has positive gaps between its births, finitely many birth ages below
-- any bound and a positive lifetime, and it does not die at one of its birth ages.
private lemma ae_individualLaw (hPV0 : PV {0} = 0) :
    ∀ᵐ d ∂(individualLaw PV hb hν), (∀ i, 0 < d.2.1 i) ∧
      (∀ t : ℝ, {n | PoissonProcess.arrivalTime (fun i (x : ℕ → ℝ) ↦ x i) (n + 1) d.2.1 ≤
        t}.Finite) ∧ 0 < d.1 ∧
      ∀ j, ENNReal.ofReal
        (PoissonProcess.arrivalTime (fun i (x : ℕ → ℝ) ↦ x i) (j + 1) d.2.1) ≠ d.1 := by
  have hEb := isProbabilityMeasure_expMeasure hb
  have hEν := isProbabilityMeasure_expMeasure hν
  have hinst : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ ↦ expMeasure b) i) := fun _ ↦ hEb
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i with hX
  have hT : ∀ i, HasLaw (X i) (expMeasure ((⟨b, hb.le⟩ : ℝ≥0) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure b) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hTi : iIndepFun X (Measure.infinitePi fun _ : ℕ ↦ expMeasure b) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure b) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id
  have hr : (0 : ℝ≥0) < ⟨b, hb.le⟩ := hb
  have hpos := PoissonProcess.ae_interarrival_pos hr hT
  have hfin := PoissonProcess.ae_finite_arrivals hr hT hTi
  have hfst : MeasurePreserving (fun d : Data ↦ d.1) (individualLaw PV hb hν) PV :=
    measurePreserving_fst
  have hbirth : MeasurePreserving (fun d : Data ↦ d.2.1) (individualLaw PV hb hν)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure b) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hlife : ∀ᵐ v ∂PV, 0 < v := by
    rw [ae_iff]
    simpa using hPV0
  -- A birth age has no atom, so it differs from an independent lifetime.
  have hne : ∀ᵐ d ∂(individualLaw PV hb hν), ∀ j,
      ENNReal.ofReal (PoissonProcess.arrivalTime X (j + 1) d.2.1) ≠ d.1 := by
    rw [ae_all_iff]
    intro j
    have hm : MeasurableSet {d : Data |
        ENNReal.ofReal (PoissonProcess.arrivalTime X (j + 1) d.2.1) ≠ d.1} :=
      (measurableSet_eq_fun
        ((PoissonProcess.measurable_arrivalTime (fun i ↦ measurable_pi_apply i) (j + 1)).comp
          (measurable_fst.comp measurable_snd)).ennreal_ofReal measurable_fst).compl
    refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun v ↦ ?_)
    have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure b),
        ENNReal.ofReal (PoissonProcess.arrivalTime X (j + 1) x) ≠ v := by
      have hl := PoissonProcess.hasLaw_arrivalTime hr hT hTi j
      have h0 : ∀ᵐ y : ℝ, y ≠ v.toReal := by
        rw [ae_iff]
        simp
      have h3 : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ expMeasure b).map
          (PoissonProcess.arrivalTime X (j + 1)), y ≠ v.toReal := by
        rw [hl.map_eq]
        exact (withDensity_absolutelyContinuous _ _).ae_le h0
      filter_upwards [ae_of_ae_map hl.aemeasurable h3, hpos] with x hx hx0 he
      have hS : 0 ≤ PoissonProcess.arrivalTime X (j + 1) x :=
        Finset.sum_nonneg fun i _ ↦ (hx0 i).le
      exact hx (by rw [← he, ENNReal.toReal_ofReal hS])
    exact (measurePreserving_fst (μ := Measure.infinitePi fun _ : ℕ ↦ expMeasure b)
      (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure ν)).quasiMeasurePreserving.ae h2
  filter_upwards [hbirth.quasiMeasurePreserving.ae hpos, hbirth.quasiMeasurePreserving.ae hfin,
    hfst.quasiMeasurePreserving.ae hlife, hne] with d h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

-- If the subtrees of the children born to the ancestor by time `t` have finitely many individuals
-- born by then, so has the tree.
private lemma finite_bornBy_of_subtree {ω : Sample} (hpos : ∀ u i, 0 < (ω u).2.1 i)
    (hfin : ∀ t : ℝ, {n | birthAge ω [] n ≤ t}.Finite) {t : ℝ≥0}
    (h : ∀ j < birthCount ω [] t, (bornBy (subtree ω j) (t - birthAge ω [] j)).Finite) :
    (bornBy ω t).Finite := by
  have hsub : bornBy ω t ⊆ {[]} ∪ ⋃ j ∈ Finset.range (birthCount ω [] t),
      (fun u ↦ u ++ [j]) '' bornBy (subtree ω j) (t - birthAge ω [] j) := by
    intro u hu
    rcases List.eq_nil_or_concat' u with rfl | ⟨v, j, rfl⟩
    · exact Or.inl rfl
    · right
      obtain ⟨h1, h2⟩ := hu
      rw [isBorn_append_singleton] at h1
      rw [birthTime_append_singleton] at h2
      have h3 : 0 ≤ birthTime (subtree ω j) v :=
        birthTime_nonneg_of_gap_pos (fun w i ↦ hpos (w ++ [j]) i) v
      refine mem_iUnion₂.2 ⟨j, ?_, v, ⟨h1.2, by linarith⟩, rfl⟩
      rw [Finset.mem_range, lt_birthCount_iff (hpos []) hfin]
      linarith
  refine ((finite_singleton _).union ?_).subset hsub
  exact (Finset.finite_toSet _).biUnion fun j hj ↦
    (h j (Finset.mem_range.1 (Finset.mem_coe.1 hj))).image _

private lemma ae_births (hPV0 : PV {0} = 0) :
    ∀ᵐ ω ∂(measure PV hb hν), (∀ u i, 0 < (ω u).2.1 i) ∧
      (∀ u (t : ℝ), {n | birthAge ω u n ≤ t}.Finite) ∧ (∀ u, 0 < life ω u) ∧
      ∀ u j, ENNReal.ofReal (birthAge ω u j) ≠ life ω u := by
  have h : ∀ᵐ ω ∂(measure PV hb hν), ∀ u : List ℕ, (∀ i, 0 < (ω u).2.1 i) ∧
      (∀ t : ℝ, {n | birthAge ω u n ≤ t}.Finite) ∧ 0 < life ω u ∧
      ∀ j, ENNReal.ofReal (birthAge ω u j) ≠ life ω u := by
    rw [ae_all_iff]
    intro u
    exact (measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ individualLaw PV hb hν)
      u).quasiMeasurePreserving.ae (ae_individualLaw PV hb hν hPV0)
  filter_upwards [h] with ω hω
  exact ⟨fun u ↦ (hω u).1, fun u ↦ (hω u).2.1, fun u ↦ (hω u).2.2.1, fun u ↦ (hω u).2.2.2⟩

-- A bounded function `q ≥ 0` with `q t ≤ b ∫_0^t q` for `t ≥ 0` vanishes on `[0, ∞)`.
private lemma eq_zero_of_le_integral {q : ℝ → ℝ} (hqm : Measurable q) (hq0 : ∀ t, 0 ≤ q t)
    (hq1 : ∀ t, q t ≤ 1) {b : ℝ} (hb : 0 < b)
    (h : ∀ t, 0 ≤ t → q t ≤ b * ∫ s in (0 : ℝ)..t, q s) {t : ℝ} (ht : 0 ≤ t) : q t = 0 := by
  have hint : ∀ x y : ℝ, IntervalIntegrable q volume x y := fun x y ↦
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hqm.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        change ‖q s‖ ≤ ‖(1 : ℝ)‖
        rw [Real.norm_of_nonneg (hq0 s)]
        simpa using hq1 s)
  have hle : ∀ n : ℕ, ∀ t, 0 ≤ t → q t ≤ (b * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t _; simpa using hq1 t
    | succ n ih =>
      intro t ht
      refine (h t ht).trans ?_
      have h1 : ∫ s in (0 : ℝ)..t, q s ≤ ∫ s in (0 : ℝ)..t, (b * s) ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_mono_on ht (hint _ _)
          ((by fun_prop : Continuous fun s : ℝ ↦
            (b * s) ^ n / (n.factorial : ℝ)).intervalIntegrable 0 t) fun s hs ↦ ih s hs.1
      refine (mul_le_mul_of_nonneg_left h1 hb.le).trans (le_of_eq ?_)
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
        Nat.factorial_succ]
      push_cast
      field_simp
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        sub_zero]
      ring
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (b * t)
  exact le_antisymm (ge_of_tendsto' hlim fun n ↦ hle n t ht) (hq0 t)

-- Almost surely, finitely many individuals of a splitting tree are born in a bounded time.
private lemma ae_finite_bornBy (hPV0 : PV {0} = 0) :
    ∀ᵐ ω ∂(measure PV hb hν), ∀ t : ℝ, (bornBy ω t).Finite := by
  classical
  set μ := measure PV hb hν with hμ
  -- The probability that finitely many individuals are born by time `t`.
  set I : ℝ → Sample → ℝ := fun t ω ↦ if (bornBy ω t).Finite then 1 else 0 with hI
  have hIm : Measurable (Function.uncurry I) :=
    Measurable.ite measurableSet_finite_bornBy measurable_const measurable_const
  have hI0 : ∀ t ω, 0 ≤ I t ω := fun t ω ↦ by simp only [hI]; split_ifs <;> norm_num
  have hI1 : ∀ t ω, I t ω ≤ 1 := fun t ω ↦ by simp only [hI]; split_ifs <;> norm_num
  have hIi : ∀ t, Integrable (I t) μ := fun t ↦
    Integrable.of_bound (hIm.of_uncurry_left).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hI0 t ω)]; exact hI1 t ω)
  set q : ℝ → ℝ := fun t ↦ 1 - ∫ ω, I t ω ∂μ with hq
  have hqm : Measurable q :=
    measurable_const.sub hIm.stronglyMeasurable.integral_prod_right.measurable
  have hp1 : ∀ t, ∫ ω, I t ω ∂μ ≤ 1 := fun t ↦
    (integral_mono (hIi t) (integrable_const 1) (hI1 t)).trans (by simp)
  have hq0 : ∀ t, 0 ≤ q t := fun t ↦ sub_nonneg.2 (hp1 t)
  have hq1 : ∀ t, q t ≤ 1 := fun t ↦ sub_le_self _ (integral_nonneg (hI0 t))
  have hstep : ∀ t, 0 ≤ t → q t ≤ b * ∫ s in (0 : ℝ)..t, q s := by
    intro t ht
    have hdec := lintegral_mul_prod_subtree PV hb hν (c := fun _ ↦ 1) measurable_const
      (τ := fun _ ↦ ⟨t, ht⟩) measurable_const (g := fun s ω ↦ I (t - s) ω)
      (hIm.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
      (fun s ω ↦ hI0 _ ω) (fun s ω ↦ hI1 _ ω)
    simp only [one_mul, lintegral_const, measure_univ, mul_one] at hdec
    have hle : ∫⁻ ω, ∏ j ∈ Finset.range (birthCount ω [] ⟨t, ht⟩),
        ENNReal.ofReal (I (t - birthAge ω [] j) (subtree ω j)) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal (I t ω) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_births PV hb hν hPV0] with ω hω
      by_cases hall : ∀ j < birthCount ω [] ⟨t, ht⟩,
          (bornBy (subtree ω j) (t - birthAge ω [] j)).Finite
      · have hfin : (bornBy ω t).Finite :=
          finite_bornBy_of_subtree hω.1 (hω.2.1 []) (t := ⟨t, ht⟩) hall
        have h1 : I t ω = 1 := by simp only [hI]; exact ite_eq_left hfin
        rw [h1, ENNReal.ofReal_one]
        exact Finset.prod_le_one fun j _ ↦ ENNReal.ofReal_le_one.2 (hI1 _ _)
      · push Not at hall
        obtain ⟨j, hj, hinf⟩ := hall
        have h0 : I (t - birthAge ω [] j) (subtree ω j) = 0 := by
          simp only [hI]
          exact ite_eq_right hinf
        rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) (by rw [h0, ENNReal.ofReal_zero])]
        exact zero_le
    rw [hdec, ← ofReal_integral_eq_lintegral_ofReal (hIi t) (ae_of_all _ (hI0 t)),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hI0 t))] at hle
    have hint : ∫ s in (0 : ℝ)..t, (1 - ∫ ω, I (t - s) ω ∂μ) = ∫ s in (0 : ℝ)..t, q s := by
      rw [intervalIntegral.integral_comp_sub_left (fun s ↦ 1 - ∫ ω, I s ω ∂μ) t]
      simp [hq]
    have hexp := Real.add_one_le_exp (-(b * ∫ s in (0 : ℝ)..t, q s))
    rw [← hint] at hexp ⊢
    simp only [hq]
    have : Real.exp (-(b * ∫ s in (0 : ℝ)..t, (1 - ∫ ω, I (t - s) ω ∂μ))) ≤ ∫ ω, I t ω ∂μ := hle
    linarith
  have hzero : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, (bornBy ω t).Finite := by
    intro t ht
    have h0 := eq_zero_of_le_integral hqm hq0 hq1 hb hstep ht
    have h1 : ∫ ω, (1 - I t ω) ∂μ = 0 := by
      rw [integral_sub (integrable_const _) (hIi t)]
      simpa [hq] using h0
    rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.2 (hI1 t ω))
      ((integrable_const _).sub (hIi t))] at h1
    filter_upwards [h1] with ω hω
    by_contra hinf
    have : I t ω = 0 := by simp only [hI]; exact ite_eq_right hinf
    simp [this] at hω
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, (bornBy ω n).Finite :=
    ae_all_iff.2 fun n ↦ hzero n n.cast_nonneg
  filter_upwards [hall] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (hω n).subset (bornBy_mono ω hn)

/-- **A splitting tree does not explode.** Consider a splitting tree with lifetime law $P_V$ on
$[0, \infty]$ such that $P_V\{0\} = 0$, birth rate $b > 0$ and mutation rate $\nu > 0$. Almost every
outcome is regular: almost surely, for every real $t$ finitely many individuals are born by time
$t$, and every label $u$ has a positive age at its first birth, positive gaps between its successive
births, finitely many birth ages below any given bound, and a positive lifetime that differs from
each of its birth ages. -/
theorem ae_isRegularTree (hPV0 : PV {0} = 0) : ∀ᵐ ω ∂(measure PV hb hν), IsRegularTree ω := by
  filter_upwards [ae_births PV hb hν hPV0, ae_finite_bornBy PV hb hν hPV0] with ω h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩

end Law

/-! ### Counting the population by the children of the ancestor -/

theorem IsRegularTree.finite_setOf_isAlive {ω : Sample} (h : IsRegularTree ω) (t : ℝ) :
    {u | IsAlive ω t u}.Finite :=
  (h.finite_born t).subset fun _ hu ↦ ⟨hu.1, hu.2.1⟩

-- The subtree founded by a child that is born is regular when the tree is.
theorem IsRegularTree.isRegularTree_subtree {ω : Sample} (h : IsRegularTree ω) {j : ℕ}
    (hj : ENNReal.ofReal (birthAge ω [] j) < life ω []) : IsRegularTree (subtree ω j) where
  gap_pos u i := h.gap_pos (u ++ [j]) i
  finite_births u t := h.finite_births (u ++ [j]) t
  life_pos u := h.life_pos (u ++ [j])
  birthAge_ne u i := h.birthAge_ne (u ++ [j]) i
  finite_born t := by
    have hinj : Function.Injective fun u : List ℕ ↦ u ++ [j] := fun _ _ huv ↦
      List.append_left_injective _ huv
    refine Set.Finite.of_finite_image ((h.finite_born (birthAge ω [] j + t)).subset ?_)
      hinj.injOn
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(isBorn_append_singleton j u).2 ⟨hj, hu.1⟩, by
      rw [birthTime_append_singleton]; exact add_le_add_right hu.2 _⟩

/-- **Age of the ancestor at a given time, or at its death.** For a real time $t$ and a lifetime
$v \in [0, \infty]$ this is $\min(\max(t, 0), v)$: the age at time $t \ge 0$ of an individual born
at time $0$ with lifetime $v$ if it is alive then, and its age at death otherwise. -/
noncomputable def ageAt (t : ℝ) (v : ℝ≥0∞) : ℝ≥0 := (min (ENNReal.ofReal t) v).toNNReal

theorem measurable_ageAt (t : ℝ) : Measurable (ageAt t) :=
  (measurable_const.min measurable_id).ennreal_toNNReal

-- For a regular outcome, the children counted by the age of the ancestor at time `t` are those born
-- to it by time `t`.
theorem IsRegularTree.lt_birthCount_ageAt_iff {ω : Sample} (h : IsRegularTree ω) {t : ℝ}
    (ht : 0 ≤ t) {j : ℕ} : j < birthCount ω [] (ageAt t (life ω [])) ↔
      birthAge ω [] j ≤ t ∧ ENNReal.ofReal (birthAge ω [] j) < life ω [] := by
  have hne : min (ENNReal.ofReal t) (life ω []) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hpos := birthAge_pos_of_gap_pos (h.gap_pos []) j
  rw [lt_birthCount_iff (h.gap_pos []) (h.finite_births []), ageAt, ENNReal.coe_toNNReal_eq_toReal,
    ← ENNReal.ofReal_le_iff_le_toReal hne, le_min_iff, ENNReal.ofReal_le_ofReal_iff ht]
  exact and_congr_right fun _ ↦ ⟨fun hle ↦ lt_of_le_of_ne hle (h.birthAge_ne [] j), le_of_lt⟩

-- The population size through the first generation: for a regular outcome, the population at time
-- `t ≥ 0` consists of the ancestor, if it is still alive, and of the populations of the subtrees
-- founded by the children born to it by time `t`.
theorem IsRegularTree.popSize_eq {ω : Sample} (h : IsRegularTree ω) {t : ℝ} (ht : 0 ≤ t) :
    popSize ω t = (if ENNReal.ofReal t ≤ life ω [] then 1 else 0) +
      ∑ j ∈ Finset.range (birthCount ω [] (ageAt t (life ω []))),
        popSize (subtree ω j) (t - birthAge ω [] j) := by
  set m := birthCount ω [] (ageAt t (life ω [])) with hm
  have hinj : ∀ j : ℕ, Function.Injective fun u : List ℕ ↦ u ++ [j] := fun j _ _ huv ↦
    List.append_left_injective _ huv
  have hset : {u | IsAlive ω t u} = {u | u = [] ∧ ENNReal.ofReal t ≤ life ω []} ∪
      ⋃ j ∈ (Finset.range m : Set ℕ), (fun u ↦ u ++ [j]) ''
        {u | IsAlive (subtree ω j) (t - birthAge ω [] j) u} := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_iUnion₂, Finset.coe_range, mem_Iio, mem_image]
    constructor
    · intro hu
      rcases List.eq_nil_or_concat' u with rfl | ⟨v, j, rfl⟩
      · exact Or.inl ⟨rfl, ((isAlive_nil t).1 hu).2⟩
      · obtain ⟨h1, h2⟩ := (isAlive_append_singleton t j v).1 hu
        have h3 : 0 ≤ birthTime (subtree ω j) v :=
          birthTime_nonneg_of_gap_pos (h.isRegularTree_subtree h1).gap_pos v
        exact Or.inr ⟨j, (h.lt_birthCount_ageAt_iff ht).2 ⟨by linarith [h2.2.1], h1⟩, v, h2, rfl⟩
    · rintro (⟨rfl, hu⟩ | ⟨j, hj, v, hv, rfl⟩)
      · exact (isAlive_nil t).2 ⟨ht, hu⟩
      · exact (isAlive_append_singleton t j v).2 ⟨((h.lt_birthCount_ageAt_iff ht).1 hj).2, hv⟩
  have hfin : ∀ j ∈ (Finset.range m : Set ℕ), ((fun u ↦ u ++ [j]) ''
      {u | IsAlive (subtree ω j) (t - birthAge ω [] j) u}).Finite := fun j hj ↦
    ((h.isRegularTree_subtree ((h.lt_birthCount_ageAt_iff ht).1
      (Finset.mem_range.1 (Finset.mem_coe.1 hj))).2).finite_setOf_isAlive _).image _
  have hroot : {u : List ℕ | u = [] ∧ ENNReal.ofReal t ≤ life ω []}.Finite :=
    (finite_singleton []).subset fun u hu ↦ hu.1
  unfold popSize
  rw [hset, ncard_union_eq ?_ hroot ((Finset.finite_toSet _).biUnion hfin),
    Set.Finite.ncard_biUnion (Finset.finite_toSet _) hfin ?_, finsum_mem_coe_finset]
  · congr 1
    · split_ifs with hl
      · simp [hl]
      · simp [hl]
    · exact Finset.sum_congr rfl fun j _ ↦ ncard_image_of_injective _ (hinj j)
  · intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, huv⟩
    exact hij (by simpa using (List.append_inj' huv rfl).2.symm)
  · refine Set.disjoint_left.2 ?_
    rintro u ⟨rfl, _⟩ hu
    obtain ⟨j, _, v, _, hv⟩ := mem_iUnion₂.1 hu
    exact List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil j []) hv

end Domains.Biology.PopulationGenetics.SplittingTree
