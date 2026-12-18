/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Uniform clock-tree prior with dated tips

`uniformClockTreePrior_density` identifies the density of the sampling law of the
uniform clock-tree prior with dated tips, including its all-extant specialization.
-/

@[expose] public section

namespace WantedExt.Biology.UniformClockTreePriorWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped ENNReal

/-- A tip-age probability prior supported on nonnegative ages. -/
abbrev TipAgePrior :=
  {μ : ProbabilityMeasure ℝ // (μ : Measure ℝ) (Set.Ici 0) = 1}

/-- Independent age priors in original tip-label order, with extant tips fixed at zero. -/
noncomputable def tipLaw {n : ℕ} (f : Fin n → TipAgePrior)
    (extant : Finset (Fin n)) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)

/-- Labels in increasing age order. Stable sorting retains the original order of tied labels. -/
noncomputable def tipOrder {n : ℕ} (b : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort fun i j => decide (b i ≤ b j)

noncomputable def sortedTips {n : ℕ} (b : Fin n → ℝ) : Fin n → ℝ :=
  fun i => b ((tipOrder b).getD i.val i)

/-- For sorted, nonempty tip ages this is the oldest tip age. -/
def oldestTip {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((List.ofFn a).getLast?).getD 0

/-- Lean index `i.val` represents mathematical draw `i.val + 1`, whose lower bound
is mathematical tip `a_(i.val + 2)`, hence Lean tip index `i.val + 1`. -/
def intervalLower {n : ℕ} (a : Fin n → ℝ) (i : Fin (n - 2)) : ℝ :=
  a ⟨i.val + 1, Nat.lt_trans (Nat.lt_succ_self _) (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < n)⟩

noncomputable def rootTail {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∫ u in Set.Ioi (oldestTip a), h u

/-- Restrict and normalize the root measure above the last entry of `a` (zero if empty).
For sorted nonempty ages and a probability density with positive tail there, this conditions
on being older than every tip. -/
noncomputable def rootLaw {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) : Measure ℝ :=
  cond (volume.withDensity fun u => ENNReal.ofReal (h u)) (Set.Ioi (oldestTip a))

/-- The independent, unsorted uniforms, with possibly different lower endpoints. -/
noncomputable def drawLaw {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Measure (Fin (n - 2) → ℝ) :=
  Measure.pi fun i => cond volume (Set.Ioo (intervalLower a i) r)

/-- Order statistics retain multiplicities. -/
noncomputable def sortInterior {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => ((List.ofFn x).mergeSort fun u v => decide (u ≤ v)).getD i.val 0

/-- Root age followed by the `n - 2` non-root merger ages. -/
abbrev AgeCoordinates (n : ℕ) := ℝ × (Fin (n - 2) → ℝ)

abbrev RankedClockTree (n : ℕ) := AgeCoordinates n × RankedHistory n

def mergerAge {n : ℕ} (c : AgeCoordinates n) (i : Fin (n - 1)) : ℝ :=
  if hi : i.val < n - 2 then c.2 ⟨i.val, hi⟩ else c.1

/-- The full partition includes as-yet unsampled singleton tips. Only blocks whose
tips are younger than the current age are present. Earlier mergers are checked separately. -/
noncomputable def presentLineages {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ) : Finset (Fin (n - i.val)) := by
  classical
  exact Finset.univ.filter fun j =>
    ∀ label ∈ (blocksAfter H i.val).getD j.val ∅, a label < t

noncomputable def eligiblePairs {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ) : Finset (LineagePair (n - i.val)) := by
  classical
  exact Finset.univ.filter fun p => p.val ⊆ presentLineages a H i t

/-- A uniform unordered pair of present lineages, recorded at the current rank. -/
noncomputable def mergerLaw {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (i : Fin (n - 1)) (H : RankedHistory n) : Measure (RankedHistory n) := by
  classical
  exact (Measure.uniformOfFinset (eligiblePairs a H i (mergerAge c i))).map
    fun p => Function.update H i p

/-- Visit non-root ages youngest first, then the root. Future entries of the initial
history are overwritten before use. An impossible merger has the zero measure. -/
noncomputable def joiningLaw {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n) :
    Measure (RankedHistory n) :=
  (List.finRange (n - 1)).foldl
    (fun law i => law.bind (mergerLaw a c i))
    (Measure.dirac fun i => Classical.choice (inferInstance : Nonempty (LineagePair (n - i))))

/-- Sample independent interior uniforms, sort them, then perform the uniform mergers. -/
noncomputable def fixedRootLaw {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Measure ((Fin (n - 2) → ℝ) × RankedHistory n) :=
  (drawLaw a r).bind fun x =>
    (joiningLaw a (r, sortInterior x)).map fun H => (sortInterior x, H)

/-- Conditional on the sorted labelled tip ages, first sample the conditioned root,
then interior draws and mergers. This construction does not use `treeDensity`. -/
noncomputable def generatedLaw {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) :
    Measure (RankedClockTree n) :=
  (rootLaw h a).bind fun r =>
    (fixedRootLaw a r).map fun p => ((r, p.1), p.2)

def orderedAges {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n) : Prop :=
  oldestTip a < c.1 ∧ StrictMono c.2 ∧ (∀ i, c.2 i < c.1) ∧
    ∀ i j, a j ≠ c.2 i

def compatible {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (H : RankedHistory n) : Prop :=
  ∀ i, H i ∈ eligiblePairs a H i (mergerAge c i)

/-- The number of interior-age draws whose interval lower endpoint is below the (ell+1)-th
interior age `t ell`. It is `s_(ell.val + 1)` in the one-based formula. -/
noncomputable def availableDraws {n : ℕ} (a : Fin n → ℝ)
    (t : Fin (n - 2) → ℝ) (ell : Fin (n - 2)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => intervalLower a i < t ell).card

def feasibleAges {n : ℕ} (a : Fin n → ℝ) (t : Fin (n - 2) → ℝ) : Prop :=
  ∀ ell, ell.val + 1 ≤ availableDraws a t ell

noncomputable def lineageCount {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (t : Fin (n - 2) → ℝ) (ell : Fin (n - 2)) : ℕ :=
  (presentLineages a H
    ⟨ell.val, Nat.lt_of_lt_of_le ell.isLt (Nat.sub_le_sub_left (Nat.le_succ 1) n)⟩ (t ell)).card

/-- Lebesgue measure on the root and each interior age, times counting measure on
the finite set of ranked labelled histories. Invalid histories have zero density. -/
noncomputable def referenceMeasure (n : ℕ) : Measure (RankedClockTree n) :=
  ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (n - 2) => (volume : Measure ℝ))).prod
    (Measure.count : Measure (RankedHistory n))

/-- The density of the tree prior given the tip ages `a`: at a tree with root age $r$, it is
$h(r) / \int_{a_n}^{\infty} h \cdot \prod_{i=1}^{n-2} 1/(r - a_{i+1}) \cdot
\prod_{\ell=1}^{n-2} (s_\ell - \ell + 1)/\binom{k_\ell}{2}$ (through `ENNReal.ofReal`) on
the stated support and $0$ elsewhere, with one-based indices: $a_n$ is the last entry of `a`
(`oldestTip a`), $s_\ell$ is `availableDraws` at the $\ell$-th interior age, and $k_\ell$ is
`lineageCount`, the number of lineages present at the $\ell$-th interior age.
The formula is evaluated only on strict age order, compatible labelled mergers,
and `s_ell ≥ ell`. Subtraction in the numerator is real subtraction after casting.
Elsewhere, including merger-age ties and tip-merger coincidences, this density version is
zero. -/
noncomputable def treeDensity {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ)
    (tree : RankedClockTree n) : ℝ≥0∞ := by
  classical
  let c := tree.1
  let H := tree.2
  exact if orderedAges a c ∧ compatible a c H ∧ feasibleAges a c.2 then
    ENNReal.ofReal (h c.1 / rootTail h a *
      (∏ i : Fin (n - 2), 1 / (c.1 - intervalLower a i)) *
      ∏ ell : Fin (n - 2),
        ((availableDraws a c.2 ell : ℝ) - (ell.val : ℝ)) /
          ((lineageCount a H c.2 ell).choose 2 : ℝ))
    else 0

private theorem tipLaw_independent {n : ℕ} (f : Fin n → TipAgePrior)
    (extant : Finset (Fin n)) :
    iIndepFun (fun i b => b i) (tipLaw f extant) ∧
      ∀ i, HasLaw (fun b => b i)
        (if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)) (tipLaw f extant) := by
  let μ (i : Fin n) : Measure ℝ :=
    if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)
  have (i : Fin n) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    split <;> infer_instance
  refine ⟨iIndepFun_pi (μ := μ) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable), ?_⟩
  intro i
  exact ⟨(measurePreserving_eval (μ := μ) i).measurable.aemeasurable,
    (measurePreserving_eval (μ := μ) i).map_eq⟩

private theorem tipOrder_perm {n : ℕ} (b : Fin n → ℝ) :
    (tipOrder b).Perm (List.finRange n) := List.mergeSort_perm _ _

private theorem sortedTips_monotone {n : ℕ} (b : Fin n → ℝ) : Monotone (sortedTips b) := by
  have hlen : (tipOrder b).length = n := (tipOrder_perm b).length_eq.trans List.length_finRange
  have hs : (tipOrder b).Pairwise (fun i j => b i ≤ b j) := by
    simpa only [tipOrder, decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun i j => decide (b i ≤ b j))
        (fun i j k hij hjk => decide_eq_true (le_trans (of_decide_eq_true hij)
          (of_decide_eq_true hjk)))
        (fun i j => by simpa using le_total (b i) (b j))
        (List.finRange n))
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · have hi : i.val < (tipOrder b).length := by simpa only [hlen] using i.isLt
    have hj : j.val < (tipOrder b).length := by simpa only [hlen] using j.isLt
    simpa only [sortedTips, List.getD_eq_getElem (tipOrder b) i hi,
      List.getD_eq_getElem (tipOrder b) j hj] using
      List.pairwise_iff_getElem.mp hs i.val j.val hi hj hij

private theorem le_oldestTip {n : ℕ} (a : Fin n → ℝ) (ha : Monotone a) (j : Fin n) :
    a j ≤ oldestTip a := by
  have hn : (List.ofFn a).length ≠ 0 := by simpa using Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hne : List.ofFn a ≠ [] := fun he => hn (by simp [he])
  rw [oldestTip, List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_ofFn]
  apply ha
  change j.val ≤ n - 1
  omega

private theorem sortInterior_spec {m : ℕ} (x : Fin m → ℝ) :
    Monotone (sortInterior x) ∧ (List.ofFn (sortInterior x)).Perm (List.ofFn x) := by
  let l := (List.ofFn x).mergeSort fun u v => decide (u ≤ v)
  have hp : l.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hl : l.length = m := hp.length_eq.trans List.length_ofFn
  have he : List.ofFn (sortInterior x) = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp only [List.getElem_ofFn, sortInterior]
      exact List.getD_eq_getElem l 0 hj
  refine ⟨?_, by rw [he]; exact hp⟩
  have hs : l.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun u v : ℝ => decide (u ≤ v))
        (fun _ _ _ hij hjk => decide_eq_true (le_trans (of_decide_eq_true hij)
          (of_decide_eq_true hjk)))
        (fun u v => by simpa using le_total u v) (List.ofFn x))
  rw [← he, List.pairwise_ofFn] at hs
  exact fun i j hij => (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => hs h)

private theorem sorting_perm_exists {m : ℕ} (x : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), sortInterior x = x ∘ σ := by
  classical
  let l := tipOrder x
  have hp : l.Perm (List.finRange m) := tipOrder_perm x
  have hl : l.length = m := hp.length_eq.trans List.length_finRange
  let e : Fin m → Fin m := fun i => l[i.val]'(by simpa only [hl] using i.isLt)
  have hei : Function.Injective e := by
    intro i j hij
    have hd := List.nodup_iff_injective_getElem.mp
      (hp.nodup_iff.mpr (List.nodup_finRange m))
    have hi : i.val < l.length := by simpa only [hl] using i.isLt
    have hj : j.val < l.length := by simpa only [hl] using j.isLt
    exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) (hd (a₁ := ⟨i.val, hi⟩)
      (a₂ := ⟨j.val, hj⟩) hij))
  let σ := Equiv.ofBijective e (Finite.injective_iff_bijective.mp hei)
  have he : x ∘ σ = sortedTips x := by
    funext i
    have hi : i.val < l.length := by simpa only [hl] using i.isLt
    exact congrArg x (List.getD_eq_getElem l i hi).symm
  refine ⟨σ, List.ofFn_injective ?_⟩
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_ofFn.mpr fun _ _ h => (sortInterior_spec x).1 h.le
  · rw [he]
    exact List.pairwise_ofFn.mpr fun _ _ h => sortedTips_monotone x h.le
  · exact (sortInterior_spec x).2.trans (Equiv.Perm.ofFn_comp_perm σ x).symm

private theorem sortInterior_comp {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t)
    (σ : Equiv.Perm (Fin m)) : sortInterior (t ∘ σ) = t := by
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr fun _ _ h => (sortInterior_spec _).1 h.le)
    (List.pairwise_ofFn.mpr fun _ _ h => ht h.le)
    ((sortInterior_spec (t ∘ σ)).2.trans (Equiv.Perm.ofFn_comp_perm σ t))

private theorem measurableSet_monotone {m : ℕ} :
    MeasurableSet {t : Fin m → ℝ | Monotone t} := by
  rw [show {t : Fin m → ℝ | Monotone t} = ⋂ (i : Fin m) (j : Fin m),
    {t | i ≤ j → t i ≤ t j} by ext; simp [Monotone]]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i ≤ j
  · simpa only [hij, true_implies] using
      (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {t : Fin m → ℝ | t i ≤ t j})
  · simp [hij]

private theorem measurable_sortInterior {m : ℕ} : Measurable (sortInterior (m := m)) := by
  classical
  intro S hS
  have he : sortInterior ⁻¹' S =
      ⋃ σ : Equiv.Perm (Fin m), {x | Monotone (x ∘ σ)} ∩ (fun x => x ∘ σ) ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨σ, hσ⟩ := sorting_perm_exists x
      exact ⟨σ, hσ ▸ (sortInterior_spec x).1, hσ ▸ hx⟩
    · rintro ⟨σ, hm, hx⟩
      have he : x = (x ∘ σ) ∘ σ.symm := by ext i; simp
      rw [he, sortInterior_comp _ hm]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun σ =>
    let hm : Measurable (fun (x : Fin m → ℝ) => x ∘ σ) :=
      Measurable.of_eval fun i => measurable_pi_apply (σ i)
    (hm measurableSet_monotone).inter (hm hS)

-- Removing the first assigned draw removes exactly one choice at every later rank.
private theorem card_nested_assignments {α : Type*} [Finite α] :
    ∀ {m : ℕ} (S : Fin m → Finset α), Monotone S →
      Nat.card {f : Fin m → α // Function.Injective f ∧ ∀ i, f i ∈ S i} =
        ∏ i : Fin m, ((S i).card - i.val) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S _
    let e : {f : Fin 0 → α // Function.Injective f ∧ ∀ i, f i ∈ S i} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
        left_inv := fun f => Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    simp
  | succ m ih =>
    intro S hS
    let T (a : S 0) (i : Fin m) := (S i.succ).erase a.val
    let e : {f : Fin (m + 1) → α // Function.Injective f ∧ ∀ i, f i ∈ S i} ≃
        Σ a : S 0, {f : Fin m → α // Function.Injective f ∧ ∀ i, f i ∈ T a i} :=
      { toFun := fun f =>
          ⟨⟨f.val 0, f.property.2 0⟩, ⟨fun i => f.val i.succ,
            fun _ _ he => Fin.succ_injective _ (f.property.1 he),
            fun i => Finset.mem_erase.mpr ⟨fun he =>
              Fin.succ_ne_zero i (f.property.1 he), f.property.2 i.succ⟩⟩⟩
        invFun := fun q =>
          ⟨Fin.cons q.1.val q.2.val,
            Fin.cons_injective_iff.mpr
              ⟨fun ⟨i, he⟩ => (Finset.mem_erase.mp (q.2.property.2 i)).1 he,
                q.2.property.1⟩,
            fun i => Fin.cases (by simp [q.1.property])
              (fun j => by simpa using (Finset.mem_erase.mp (q.2.property.2 j)).2) i⟩
        left_inv := fun f => Subtype.ext (by
          funext i
          exact Fin.cases (by simp) (fun j => by simp) i)
        right_inv := fun q => by
          rcases q with ⟨a, f⟩
          rfl }
    have hc (a : S 0) (i : Fin m) : (T a i).card = (S i.succ).card - 1 :=
      Finset.card_erase_of_mem (hS (Fin.zero_le _) a.property)
    rw [Nat.card_congr e, Nat.card_sigma, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero]
    calc
      _ = ∑ _a : S 0, ∏ i : Fin m, ((S i.succ).card - (i.val + 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [ih (T a) (fun i j hij =>
          Finset.erase_subset_erase a.val (hS (Fin.succ_le_succ_iff.mpr hij)))]
        simp only [hc, Nat.sub_sub, Nat.add_comm 1]
      _ = _ := by simp

private noncomputable def drawChoices {n : ℕ} (a : Fin n → ℝ)
    (t : Fin (n - 2) → ℝ) (i : Fin (n - 2)) : Finset (Fin (n - 2)) := by
  classical
  exact Finset.univ.filter fun j => intervalLower a j < t i

private theorem card_draw_permutations {n : ℕ} (a : Fin n → ℝ) (t : Fin (n - 2) → ℝ)
    (ht : Monotone t) :
    Nat.card {σ : Equiv.Perm (Fin (n - 2)) // ∀ i, intervalLower a (σ i) < t i} =
      ∏ i : Fin (n - 2), (availableDraws a t i - i.val) := by
  classical
  let e : {σ : Equiv.Perm (Fin (n - 2)) // ∀ i, intervalLower a (σ i) < t i} ≃
      {f : Fin (n - 2) → Fin (n - 2) //
        Function.Injective f ∧ ∀ i, f i ∈ drawChoices a t i} :=
    { toFun := fun σ => ⟨σ.val, σ.val.injective, fun i => by simpa [drawChoices] using σ.property i⟩
      invFun := fun f => ⟨Equiv.ofBijective f.val (Finite.injective_iff_bijective.mp f.property.1),
        fun i => by simpa [drawChoices] using f.property.2 i⟩
      left_inv := fun σ => Subtype.ext (Equiv.ext fun _ => rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_nested_assignments (drawChoices a t)]
  · rfl
  · intro i j hij k hk
    simp only [drawChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk (ht hij)

private theorem blocksAfter_congr_prefix {n k : ℕ} (hl : k ≤ n - 1)
    {H G : RankedHistory n} (he : ∀ i : Fin (n - 1), i.val < k → H i = G i) :
    blocksAfter H k = blocksAfter G k := by
  induction k with
  | zero => simp [blocksAfter]
  | succ k ih =>
    have hk : k < n - 1 := by omega
    rw [blocksAfter_step H k hk, blocksAfter_step G k hk,
      ih hk.le (fun i hi => he i (by omega)), he ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem card_eligiblePairs {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ) :
    (eligiblePairs a H i t).card = (presentLineages a H i t).card.choose 2 := by
  classical
  let P := presentLineages a H i t
  let e : (eligiblePairs a H i t) ≃ P.powersetCard 2 :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp x.property).2, x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp x.property).1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Finset.card_powersetCard] using Fintype.card_congr e

private noncomputable def mergerWeight {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (H : RankedHistory n) (i : Fin (n - 1)) : ℝ≥0∞ := by
  classical
  let P := eligiblePairs a H i (mergerAge c i)
  exact if H i ∈ P then (P.card : ℝ≥0∞)⁻¹ else 0

private def prefixEvent {n : ℕ} (H : RankedHistory n) (k : ℕ) : Set (RankedHistory n) :=
  {G | ∀ i : Fin (n - 1), i.val < k → G i = H i}

private theorem mergerLaw_prefix {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (i : Fin (n - 1)) (G H : RankedHistory n) :
    mergerLaw a c i G (prefixEvent H (i.val + 1)) =
      (prefixEvent H i.val).indicator (fun _ => mergerWeight a c H i) G := by
  classical
  rw [mergerLaw, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  by_cases hp : G ∈ prefixEvent H i.val
  · have he : blocksAfter G i.val = blocksAfter H i.val :=
      blocksAfter_congr_prefix i.isLt.le hp
    have hpairs : eligiblePairs a G i (mergerAge c i) = eligiblePairs a H i (mergerAge c i) :=
      by
        ext p
        simp [eligiblePairs, presentLineages, Finset.subset_iff, he]
    have hs : (fun p => Function.update G i p) ⁻¹' prefixEvent H (i.val + 1) = {H i} := by
      ext p
      change (∀ j : Fin (n - 1), j.val < i.val + 1 → Function.update G i p j = H j) ↔ p = H i
      refine ⟨fun h => by simpa using h i (Nat.lt_succ_self _), ?_⟩
      rintro rfl j hj
      by_cases hji : j = i
      · subst j
        simp
      · rw [Function.update_of_ne hji]
        exact hp j (by have := Fin.val_ne_of_ne hji; omega)
    rw [hpairs, hs, Set.indicator_of_mem hp, Measure.uniformOfFinset_apply_singleton]
    by_cases h : H i ∈ eligiblePairs a H i (mergerAge c i) <;> simp [mergerWeight, h]
  · have hs : (fun p => Function.update G i p) ⁻¹' prefixEvent H (i.val + 1) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hh => hp fun j hj => ?_
      have hji : j ≠ i := fun he => by subst j; exact (lt_irrefl _ hj)
      exact (Function.update_of_ne hji _ _).symm.trans
        (hh j (by omega))
    rw [hs, measure_empty, Set.indicator_of_notMem hp]

private noncomputable def joiningPrefix {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (k : ℕ) : Measure (RankedHistory n) :=
  ((List.finRange (n - 1)).take k).foldl
    (fun law i => law.bind (mergerLaw a c i))
    (Measure.dirac fun i => Classical.choice (inferInstance : Nonempty (LineagePair (n - i))))

private theorem joiningPrefix_succ {n k : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (hk : k < n - 1) :
    joiningPrefix a c (k + 1) = (joiningPrefix a c k).bind (mergerLaw a c ⟨k, hk⟩) := by
  unfold joiningPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.foldl_append]
  simp

private theorem joiningPrefix_apply {n k : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (hk : k ≤ n - 1) (H : RankedHistory n) :
    joiningPrefix a c k (prefixEvent H k) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.val < k), mergerWeight a c H i := by
  classical
  induction k with
  | zero =>
    have : prefixEvent H 0 = Set.univ := by ext G; simp [prefixEvent]
    simp [joiningPrefix, this]
  | succ k ih =>
    have hlt : k < n - 1 := by omega
    let i : Fin (n - 1) := ⟨k, hlt⟩
    have hi : i.val = k := rfl
    rw [joiningPrefix_succ a c hlt, Measure.bind_apply (Set.to_countable _).measurableSet
      (measurable_of_countable _).aemeasurable]
    simp_rw [← hi, mergerLaw_prefix, lintegral_indicator (Set.to_countable _).measurableSet,
      lintegral_const, Measure.restrict_apply_univ, hi, ih hlt.le]
    have he : Finset.univ.filter (fun j : Fin (n - 1) => j.val < k + 1) =
        insert i (Finset.univ.filter fun j : Fin (n - 1) => j.val < k) := by
      ext j
      simp [Fin.ext_iff, hi]
      omega
    rw [he, Finset.prod_insert (by simp [hi])]

private theorem joiningLaw_singleton {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (H : RankedHistory n) :
    joiningLaw a c {H} = ∏ i, mergerWeight a c H i := by
  have he : prefixEvent H (n - 1) = {H} := by
    ext G
    exact ⟨fun h => funext fun i => h i i.isLt,
      fun h i _ => congrFun (Set.mem_singleton_iff.mp h) i⟩
  have h := joiningPrefix_apply a c (le_refl (n - 1)) H
  rw [he] at h
  have htake : (List.finRange (n - 1)).take (n - 1) = List.finRange (n - 1) :=
    List.take_of_length_le (by simp)
  simpa only [joiningPrefix, joiningLaw, htake, Finset.filter_true_of_mem
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n - 1)))) => i.isLt)] using h

private theorem measurable_filter_finset {X Y : Type*} [MeasurableSpace X] [Finite Y]
    [MeasurableSpace (Finset Y)]
    {p : X → Y → Prop} [∀ x, DecidablePred (p x)] (s : Finset Y)
    (hp : ∀ y, MeasurableSet {x | p x y}) :
    Measurable (fun x => s.filter (p x)) := by
  classical
  intro S _
  rw [← Set.iUnion_of_singleton_coe S, Set.preimage_iUnion]
  apply MeasurableSet.iUnion
  intro t
  have he : (fun x => s.filter (p x)) ⁻¹' {t.val} =
      ⋂ y : Y, {x | (y ∈ s ∧ p x y) ↔ y ∈ t.val} := by
    ext x
    simp [Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun y => ?_
  by_cases hs : y ∈ s
  · by_cases ht : y ∈ t.val
    · simpa only [hs, ht, true_and, iff_true] using hp y
    · have hm : MeasurableSet {x | ¬p x y} := (hp y).compl
      simpa only [hs, ht, true_and, iff_false] using hm
  · simp [hs]

private theorem measurable_presentLineages {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) : Measurable (presentLineages a H i) := by
  classical
  apply measurable_filter_finset
  intro j
  rw [show {t : ℝ | ∀ label ∈ (blocksAfter H i.val).getD j.val ∅, a label < t} =
    ⋂ label : ((blocksAfter H i.val).getD j.val ∅ : Finset (Fin n)), Set.Ioi (a label.val)
    by ext; simp]
  exact MeasurableSet.iInter fun _ => measurableSet_Ioi

private theorem measurable_mergerAge {n : ℕ} (i : Fin (n - 1)) :
    Measurable (mergerAge (n := n) · i) := by
  unfold mergerAge
  split
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_fst

private theorem measurable_eligiblePairs {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) : Measurable (eligiblePairs a H i) := by
  classical
  exact (measurable_of_countable (f := fun s : Finset (Fin (n - i.val)) =>
    (Finset.univ.filter fun p : LineagePair (n - i.val) => p.val ⊆ s))).comp
      (measurable_presentLineages a H i)

private theorem measurable_mergerWeight {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) : Measurable (fun c => mergerWeight a c H i) := by
  classical
  exact (measurable_of_countable (f := fun s : Finset (LineagePair (n - i.val)) =>
    if H i ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)).comp
      ((measurable_eligiblePairs a H i).comp (measurable_mergerAge i))

private noncomputable def historyWeight {n : ℕ} (a : Fin n → ℝ)
    (tree : RankedClockTree n) : ℝ≥0∞ :=
  ∏ i, mergerWeight a tree.1 tree.2 i

private theorem measurable_historyWeight {n : ℕ} (a : Fin n → ℝ) :
    Measurable (historyWeight a) := by
  apply measurable_from_prod_countable_left
  intro H
  exact Finset.measurable_prod _ fun i _ => measurable_mergerWeight a H i

private theorem joiningLaw_density {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n) :
    joiningLaw a c = Measure.count.withDensity (fun H => historyWeight a (c, H)) := by
  apply Measure.ext_of_singleton
  intro H
  rw [joiningLaw_singleton, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, Measure.count_singleton, mul_one]
  rfl

private theorem measurableSet_forall_countable {X I : Type*} [MeasurableSpace X] [Countable I]
    {p : X → I → Prop} (hp : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter hp

private theorem measurableSet_strictMono {m : ℕ} :
    MeasurableSet {t : Fin m → ℝ | StrictMono t} := by
  apply measurableSet_forall_countable
  intro i
  apply measurableSet_forall_countable
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {t : Fin m → ℝ | t i < t j})
  · simp [hij]

private def avoidsTips {n m : ℕ} (a : Fin n → ℝ) (t : Fin m → ℝ) : Prop :=
  ∀ i j, a j ≠ t i

private theorem measurableSet_avoidsTips {n m : ℕ} (a : Fin n → ℝ) :
    MeasurableSet {t : Fin m → ℝ | avoidsTips a t} := by
  apply measurableSet_forall_countable
  intro i
  apply measurableSet_forall_countable
  intro j
  exact (measurableSet_eq_fun (measurable_const (a := a j)) (measurable_pi_apply i)).compl

private noncomputable def ageVolume (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => (volume : Measure ℝ))

private instance (m : ℕ) : SigmaFinite (ageVolume m) := by
  unfold ageVolume
  infer_instance

private theorem ae_injective_ageVolume (m : ℕ) :
    ∀ᵐ x ∂ageVolume m, Function.Injective x := by
  cases m with
  | zero => exact ae_of_all _ fun _ i => i.elim0
  | succ m =>
    rw [show (fun x : Fin (m + 1) → ℝ => Function.Injective x) =
      (fun x => ∀ i j, i ≠ j → x i ≠ x j) by
        funext x
        exact propext ⟨fun h _ _ hne he => hne (h he),
          fun h i j he => by by_contra hne; exact h i j hne he⟩]
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases he : i = j
    · simp [he]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm he)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hp : MeasurePreserving e (ageVolume (m + 1)) ((volume : Measure ℝ).prod (ageVolume m)) :=
      measurePreserving_piFinSuccAbove (fun _ => volume) i
    have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod (ageVolume m)), p.1 ≠ p.2 k := by
      have hme : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 ≠ p.2 k} :=
        by
          have hm : Measurable (fun p : ℝ × (Fin m → ℝ) => p.2 k) :=
            (measurable_pi_apply k).comp measurable_snd
          exact (measurableSet_eq_fun measurable_fst hm).compl
      rw [Measure.ae_prod_iff_ae_ae hme]
      exact ae_of_all _ fun r =>
        (Measure.ae_eval_ne (fun _ : Fin m => (volume : Measure ℝ)) k r).mono fun _ hx => hx.symm
    exact (hp.quasiMeasurePreserving.ae hprod).mono fun _ hx _ => hx

private theorem ae_avoidsTips_ageVolume {n m : ℕ} (a : Fin n → ℝ) :
    ∀ᵐ x : Fin m → ℝ ∂ageVolume m, avoidsTips a x := by
  simp only [avoidsTips, ae_all_iff]
  intro i j
  exact (Measure.ae_eval_ne (fun _ : Fin m => (volume : Measure ℝ)) i (a j)).mono
    fun _ hx => hx.symm

private noncomputable def drawWeight {n : ℕ} (a : Fin n → ℝ) (r : ℝ)
    (x : Fin (n - 2) → ℝ) : ℝ≥0∞ :=
  ∏ i, (Set.Ioo (intervalLower a i) r).indicator
    (fun _ => (ENNReal.ofReal (r - intervalLower a i))⁻¹) (x i)

private theorem measurable_drawWeight {n : ℕ} (a : Fin n → ℝ) :
    Measurable (fun p : AgeCoordinates n => drawWeight a p.1 p.2) := by
  classical
  apply Finset.measurable_prod
  intro i _
  let l := intervalLower a i
  have hx : Measurable (fun p : AgeCoordinates n => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hs : MeasurableSet {p : AgeCoordinates n | l < p.2 i ∧ p.2 i < p.1} :=
    (measurableSet_lt measurable_const hx).inter (measurableSet_lt hx measurable_fst)
  change Measurable (fun p : AgeCoordinates n =>
    (Set.Ioo l p.1).indicator (fun _ => (ENNReal.ofReal (p.1 - l))⁻¹) (p.2 i))
  convert ((measurable_fst.sub_const l).ennreal_ofReal.inv.indicator hs) using 1
  funext p
  by_cases h : l < p.2 i ∧ p.2 i < p.1 <;> simp [Set.indicator, h]

private theorem drawLaw_density {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    drawLaw a r = (ageVolume (n - 2)).withDensity (drawWeight a r) := by
  let w (i : Fin (n - 2)) : ℝ → ℝ≥0∞ :=
    (Set.Ioo (intervalLower a i) r).indicator
      (fun _ => (ENNReal.ofReal (r - intervalLower a i))⁻¹)
  have hw (i) : Measurable (w i) := measurable_const.indicator measurableSet_Ioo
  have he (i) : cond (volume : Measure ℝ) (Set.Ioo (intervalLower a i) r) =
      volume.withDensity (w i) := by
    dsimp only [w]
    rw [ProbabilityTheory.cond, Real.volume_Ioo, withDensity_indicator measurableSet_Ioo,
      withDensity_const]
  have : ∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (w i)) := by
    intro i
    rw [← he]
    infer_instance
  unfold drawLaw drawWeight ageVolume
  simp_rw [he]
  exact Measure.pi_withDensity hw

private noncomputable def sortedWeight {n : ℕ} (a : Fin n → ℝ) (r : ℝ)
    (t : Fin (n - 2) → ℝ) : ℝ≥0∞ :=
  {t | StrictMono t ∧ avoidsTips a t}.indicator
    (fun t => ∑ σ : Equiv.Perm (Fin (n - 2)), drawWeight a r (t ∘ σ.symm)) t

private theorem measurable_sortedWeight {n : ℕ} (a : Fin n → ℝ) :
    Measurable (fun p : AgeCoordinates n => sortedWeight a p.1 p.2) := by
  unfold sortedWeight
  have hterm (σ : Equiv.Perm (Fin (n - 2))) :
      Measurable (fun p : AgeCoordinates n => drawWeight a p.1 (p.2 ∘ σ.symm)) :=
    (measurable_drawWeight a).comp (measurable_fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply (σ.symm i)).comp measurable_snd))
  have hm : Measurable (fun p : AgeCoordinates n =>
      ∑ σ : Equiv.Perm (Fin (n - 2)), drawWeight a p.1 (p.2 ∘ σ.symm)) :=
    Finset.measurable_sum _ fun σ _ => hterm σ
  have hS : MeasurableSet {p : AgeCoordinates n | StrictMono p.2 ∧ avoidsTips a p.2} :=
    measurable_snd (measurableSet_strictMono.inter (measurableSet_avoidsTips a))
  convert hm.indicator hS using 1
  funext p
  by_cases h : StrictMono p.2 ∧ avoidsTips a p.2 <;> simp [Set.indicator, h]

private theorem sorting_chamber_unique {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    {σ τ : Equiv.Perm (Fin m)} (hσ : Monotone (x ∘ σ)) (hτ : Monotone (x ∘ τ)) : σ = τ := by
  have hs (ρ : Equiv.Perm (Fin m)) (hρ : Monotone (x ∘ ρ)) : sortInterior x = x ∘ ρ := by
    have he : x = (x ∘ ρ) ∘ ρ.symm := by ext i; simp
    calc
      sortInterior x = sortInterior ((x ∘ ρ) ∘ ρ.symm) := congrArg sortInterior he
      _ = x ∘ ρ := sortInterior_comp _ hρ _
  exact Equiv.ext fun i => hx (congrFun ((hs σ hσ).symm.trans (hs τ hτ)) i)

-- Away from ties, the sorting map is a coordinate permutation on each chamber.
private theorem map_sortInterior_density {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    (drawLaw a r).map sortInterior =
      (ageVolume (n - 2)).withDensity (sortedWeight a r) := by
  classical
  let V := ageVolume (n - 2)
  let C : Set (Fin (n - 2) → ℝ) := {t | StrictMono t ∧ avoidsTips a t}
  have hC : MeasurableSet C := measurableSet_strictMono.inter (measurableSet_avoidsTips a)
  have hw : Measurable (drawWeight a r) :=
    (measurable_drawWeight a).comp (measurable_const.prodMk measurable_id)
  apply Measure.ext
  intro S hS
  let I := (C ∩ S).indicator (fun _ => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator (hC.inter hS)
  let F (σ : Equiv.Perm (Fin (n - 2))) (x : Fin (n - 2) → ℝ) :=
    drawWeight a r x * I (x ∘ σ)
  have hF (σ) : Measurable (F σ) :=
    hw.mul (hI.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
  have hpart : (fun x => (sortInterior ⁻¹' S).indicator (drawWeight a r) x) =ᵐ[V]
      (fun x => ∑ σ, F σ x) := by
    filter_upwards [ae_injective_ageVolume (n - 2), ae_avoidsTips_ageVolume (m := n - 2) a]
      with x hx htip
    obtain ⟨σ, hσ⟩ := sorting_perm_exists x
    have hm : Monotone (x ∘ σ) := hσ ▸ (sortInterior_spec x).1
    have hc : x ∘ σ ∈ C := by
      refine ⟨?_, fun i j => htip (σ i) j⟩
      intro i j hij
      exact lt_of_le_of_ne (hm hij.le) fun he => hij.ne (σ.injective (hx he))
    rw [Finset.sum_eq_single σ]
    · by_cases hs : x ∘ σ ∈ S
      · simp [F, I, hσ, hc, hs, Set.indicator_of_mem]
      · simp [F, I, hσ, hs, Set.indicator_of_notMem]
    · intro τ _ hne
      have ht : x ∘ τ ∉ C ∩ S := fun ht =>
        hne (sorting_chamber_unique hx ht.1.1.monotone hm)
      simp [F, I, Set.indicator_of_notMem ht]
    · simp
  rw [drawLaw_density, Measure.map_apply measurable_sortInterior hS,
    withDensity_apply _ (measurable_sortInterior hS), withDensity_apply _ hS,
    ← lintegral_indicator (measurable_sortInterior hS), lintegral_congr_ae hpart,
    lintegral_finsetSum _ (fun σ _ => hF σ), ← lintegral_indicator hS]
  have hchange (σ : Equiv.Perm (Fin (n - 2))) :
      (∫⁻ x, F σ x ∂V) = ∫⁻ t, drawWeight a r (t ∘ σ.symm) * I t ∂V := by
    have he : (fun t : Fin (n - 2) → ℝ => t ∘ σ.symm) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin (n - 2) => ℝ) σ := by
      funext t i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hp : MeasurePreserving (fun t : Fin (n - 2) → ℝ => t ∘ σ.symm) V V := by
      rw [he]
      exact measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) σ
    rw [← hp.lintegral_comp (hF σ)]
    apply lintegral_congr
    intro t
    simp [F, Function.comp_def]
  simp_rw [hchange]
  have hterm (σ : Equiv.Perm (Fin (n - 2))) :
      Measurable (fun t => drawWeight a r (t ∘ σ.symm) * I t) :=
    (hw.comp (Measurable.of_eval fun i => measurable_pi_apply (σ.symm i))).mul hI
  rw [← lintegral_finsetSum _ (fun σ _ => hterm σ)]
  apply lintegral_congr
  intro t
  rw [← Finset.sum_mul]
  by_cases hc : t ∈ C <;> by_cases hs : t ∈ S <;>
    simp [I, sortedWeight, C, Set.indicator, hc, hs] at *

private theorem measurable_pair_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] {w : X × Y → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun x => (ν.withDensity (fun y => w (x, y))).map (Prod.mk x)) := by
  rw [Measure.measurable_measure]
  intro S hS
  simp_rw [Measure.map_apply measurable_prodMk_left hS,
    withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  exact (hw.indicator hS).lintegral_prod_right'

private theorem bind_pair_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {w : X × Y → ℝ≥0∞} (hw : Measurable w) :
    μ.bind (fun x => (ν.withDensity (fun y => w (x, y))).map (Prod.mk x)) =
      (μ.prod ν).withDensity w := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.bind_apply hS (measurable_pair_kernel hw).aemeasurable,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ (hw.indicator hS).aemeasurable]
  congr 1 with x
  rw [Measure.map_apply measurable_prodMk_left hS,
    withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  rfl

private theorem measurable_fixedRoot_kernel {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Measurable (fun t => (joiningLaw a (r, t)).map (Prod.mk t)) := by
  let W (p : (Fin (n - 2) → ℝ) × RankedHistory n) := historyWeight a ((r, p.1), p.2)
  have hW : Measurable W := (measurable_historyWeight a).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  simp_rw [joiningLaw_density]
  exact measurable_pair_kernel (ν := (Measure.count : Measure (RankedHistory n))) (w := W) hW

private theorem fixedRootLaw_eq_bind_sorted {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    fixedRootLaw a r =
      ((drawLaw a r).map sortInterior).bind
        (fun t => (joiningLaw a (r, t)).map (Prod.mk t)) := by
  rw [Measure.bind_map measurable_sortInterior.aemeasurable
    (measurable_fixedRoot_kernel a r).aemeasurable]
  rfl

private noncomputable def fixedRootWeight {n : ℕ} (a : Fin n → ℝ)
    (tree : RankedClockTree n) : ℝ≥0∞ :=
  sortedWeight a tree.1.1 tree.1.2 * historyWeight a tree

private theorem measurable_fixedRootWeight {n : ℕ} (a : Fin n → ℝ) :
    Measurable (fixedRootWeight a) :=
  ((measurable_sortedWeight a).comp measurable_fst).mul (measurable_historyWeight a)

set_option maxHeartbeats 1000000 in
-- The product-density rewrites elaborate the dependent history measure.
private theorem fixedRootLaw_density {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    fixedRootLaw a r = ((ageVolume (n - 2)).prod Measure.count).withDensity
      (fun p => fixedRootWeight a ((r, p.1), p.2)) := by
  rw [fixedRootLaw_eq_bind_sorted, map_sortInterior_density]
  simp_rw [joiningLaw_density]
  have hh : Measurable (fun p : (Fin (n - 2) → ℝ) × RankedHistory n =>
      historyWeight a ((r, p.1), p.2)) :=
    (measurable_historyWeight a).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hs : Measurable (sortedWeight a r) :=
    (measurable_sortedWeight a).comp (measurable_const.prodMk measurable_id)
  rw [bind_pair_density _ (Measure.count : Measure (RankedHistory n))
    (w := fun p : (Fin (n - 2) → ℝ) × RankedHistory n =>
      historyWeight a ((r, p.1), p.2)) hh, prod_withDensity_left hs,
    ← withDensity_mul _ (show Measurable (fun p : (Fin (n - 2) → ℝ) × RankedHistory n =>
      sortedWeight a r p.1) from hs.comp measurable_fst) hh]
  rfl

private noncomputable def rootWeight {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) (r : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (oldestTip a)).indicator
    (fun u => ENNReal.ofReal (h u) / ENNReal.ofReal (rootTail h a)) r

private theorem measurable_rootWeight {n : ℕ} {h : ℝ → ℝ} (hm : Measurable h) (a : Fin n → ℝ) :
    Measurable (rootWeight h a) :=
  (hm.ennreal_ofReal.div_const _).indicator measurableSet_Ioi

private theorem rootLaw_density {n : ℕ} {h : ℝ → ℝ} (a : Fin n → ℝ)
    (hm : Measurable h) (hi : Integrable h volume) (hn : ∀ u, 0 ≤ h u) :
    rootLaw h a = volume.withDensity (rootWeight h a) := by
  have he : (volume.withDensity fun u => ENNReal.ofReal (h u)) (Set.Ioi (oldestTip a)) =
      ENNReal.ofReal (rootTail h a) := by
    rw [withDensity_apply _ measurableSet_Ioi, rootTail,
      ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  rw [rootLaw, ProbabilityTheory.cond, he]
  unfold rootWeight
  rw [withDensity_indicator measurableSet_Ioi, restrict_withDensity measurableSet_Ioi,
    ← withDensity_smul _ hm.ennreal_ofReal]
  congr 1
  funext u
  simp [div_eq_mul_inv, mul_comm]

private theorem rootLaw_probability {n : ℕ} {h : ℝ → ℝ} (a : Fin n → ℝ)
    (hi : Integrable h volume) (hn : ∀ u, 0 ≤ h u) (h_norm : ∫ u, h u = 1)
    (ht : 0 < rootTail h a) :
    IsProbabilityMeasure (rootLaw h a) := by
  have : IsProbabilityMeasure (volume.withDensity fun u => ENNReal.ofReal (h u)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), h_norm, ENNReal.ofReal_one]
  have he : (volume.withDensity fun u => ENNReal.ofReal (h u)) (Set.Ioi (oldestTip a)) =
      ENNReal.ofReal (rootTail h a) := by
    rw [withDensity_apply _ measurableSet_Ioi, rootTail,
      ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  apply cond_isProbabilityMeasure
  rw [he]
  exact (ENNReal.ofReal_pos.mpr ht).ne'

private noncomputable def samplingWeight {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ)
    (tree : RankedClockTree n) : ℝ≥0∞ :=
  rootWeight h a tree.1.1 * fixedRootWeight a tree

private theorem measurable_samplingWeight {n : ℕ} {h : ℝ → ℝ} (hm : Measurable h) (a : Fin n → ℝ) :
    Measurable (samplingWeight h a) :=
  ((measurable_rootWeight hm a).comp (measurable_fst.comp measurable_fst)).mul
    (measurable_fixedRootWeight a)

private theorem generatedLaw_density {n : ℕ} {h : ℝ → ℝ} (a : Fin n → ℝ)
    (hm : Measurable h) (hi : Integrable h volume) (hn : ∀ u, 0 ≤ h u) :
    generatedLaw h a = (referenceMeasure n).withDensity (samplingWeight h a) := by
  let e : RankedClockTree n ≃ᵐ ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n) :=
    MeasurableEquiv.prodAssoc
  let ν := (ageVolume (n - 2)).prod (Measure.count : Measure (RankedHistory n))
  let W : (ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n)) → ℝ≥0∞ :=
    fixedRootWeight a ∘ e.symm
  have hW : Measurable W := (measurable_fixedRootWeight a).comp e.symm.measurable
  have hmeasure : MeasurePreserving e (referenceMeasure n) ((volume : Measure ℝ).prod ν) :=
    measurePreserving_prodAssoc _ _ _
  have he : generatedLaw h a = ((rootLaw h a).bind
      (fun r => (ν.withDensity (fun p => W (r, p))).map (Prod.mk r))).map e.symm := by
    rw [Measure.map_bind (measurable_pair_kernel hW).aemeasurable e.symm.measurable.aemeasurable]
    unfold generatedLaw
    congr 1
    funext r
    rw [fixedRootLaw_density, Measure.map_map e.symm.measurable measurable_prodMk_left]
    rfl
  rw [he, bind_pair_density _ _ hW, rootLaw_density a hm hi hn,
    prod_withDensity_left (measurable_rootWeight hm a),
    ← withDensity_mul _ (show Measurable (fun p : ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n) =>
      rootWeight h a p.1) from (measurable_rootWeight hm a).comp measurable_fst) hW]
  let D : (ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n)) → ℝ≥0∞ :=
    (fun p => rootWeight h a p.1) * W
  have hD : Measurable D := ((measurable_rootWeight hm a).comp measurable_fst).mul hW
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply e.symm.measurable hS,
    withDensity_apply _ (e.symm.measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator (e.symm.measurable hS), ← lintegral_indicator hS,
    ← hmeasure.lintegral_comp (hD.indicator (e.symm.measurable hS))]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem (show e t ∈ e.symm ⁻¹' S by simpa only [Set.mem_preimage,
      e.symm_apply_apply] using ht), Set.indicator_of_mem ht]
    change rootWeight h a t.1.1 * fixedRootWeight a (e.symm (e t)) = samplingWeight h a t
    rw [e.symm_apply_apply]
    rfl
  · rw [Set.indicator_of_notMem (show e t ∉ e.symm ⁻¹' S by simpa only [Set.mem_preimage,
      e.symm_apply_apply] using ht), Set.indicator_of_notMem ht]

private noncomputable def drawNormalizer {n : ℕ} (a : Fin n → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∏ i : Fin (n - 2), (ENNReal.ofReal (r - intervalLower a i))⁻¹

private theorem drawWeight_eq {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (x : Fin (n - 2) → ℝ) :
    drawWeight a r x =
      if ∀ i, intervalLower a i < x i ∧ x i < r then drawNormalizer a r else 0 := by
  classical
  split_ifs with hx
  · simp only [drawWeight, drawNormalizer,
      Set.indicator_of_mem (Set.mem_Ioo.mpr (hx _))]
  · have hh : ∃ i, x i ∉ Set.Ioo (intervalLower a i) r := by
      simpa only [Set.mem_Ioo, not_forall] using hx
    obtain ⟨i, hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

private theorem sortedWeight_eq {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (t : Fin (n - 2) → ℝ)
    (hs : StrictMono t) (ht : avoidsTips a t) (hr : ∀ i, t i < r) :
    sortedWeight a r t = drawNormalizer a r *
      ∏ i : Fin (n - 2), (↑(availableDraws a t i - i.val) : ℝ≥0∞) := by
  classical
  rw [sortedWeight, Set.indicator_of_mem (show t ∈ {t | StrictMono t ∧ avoidsTips a t} from
    ⟨hs, ht⟩)]
  have he (σ : Equiv.Perm (Fin (n - 2))) :
      (∀ i, intervalLower a i < (t ∘ σ.symm) i ∧ (t ∘ σ.symm) i < r) ↔
        ∀ i, intervalLower a (σ i) < t i := by
    refine ⟨fun h i => ?_, fun h i => ⟨?_, hr (σ.symm i)⟩⟩
    · simpa [Function.comp_def] using (h (σ i)).1
    · simpa [Function.comp_def] using h (σ.symm i)
  simp_rw [drawWeight_eq, he, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  rw [← Nat.cast_prod, ← card_draw_permutations a t hs.monotone,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem sortedWeight_zero_of_ge {n : ℕ} (a : Fin n → ℝ) (r : ℝ)
    (t : Fin (n - 2) → ℝ) (i : Fin (n - 2)) (hi : r ≤ t i) :
    sortedWeight a r t = 0 := by
  classical
  have hz (σ : Equiv.Perm (Fin (n - 2))) : drawWeight a r (t ∘ σ.symm) = 0 := by
    rw [drawWeight_eq]
    apply ite_eq_right
    intro h
    exact (not_lt_of_ge hi) (by simpa using (h (σ i)).2)
  simp [sortedWeight, hz]

private theorem presentLineages_eq_univ {n : ℕ} {a : Fin n → ℝ} {H : RankedHistory n}
    {i : Fin (n - 1)} {t : ℝ} (h : ∀ j, a j < t) :
    presentLineages a H i t = Finset.univ := by
  ext j
  simp [presentLineages, h]

private theorem eligiblePairs_eq_univ {n : ℕ} {a : Fin n → ℝ} {H : RankedHistory n}
    {i : Fin (n - 1)} {t : ℝ} (h : ∀ j, a j < t) :
    eligiblePairs a H i t = Finset.univ := by
  simp [eligiblePairs, presentLineages_eq_univ h]

private theorem historyWeight_zero {n : ℕ} {a : Fin n → ℝ} {c : AgeCoordinates n}
    {H : RankedHistory n} (hc : ¬ compatible a c H) : historyWeight a (c, H) = 0 := by
  classical
  unfold compatible at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mergerWeight, hi])

private theorem historyWeight_eq {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ} (ha : Monotone a)
    {c : AgeCoordinates n} {H : RankedHistory n} (hr : oldestTip a < c.1)
    (hc : compatible a c H) :
    historyWeight a (c, H) =
      ∏ i : Fin (n - 2), (↑((lineageCount a H c.2 i).choose 2) : ℝ≥0∞)⁻¹ := by
  classical
  have hsize : (n - 2) + 1 = n - 1 := by omega
  let e := Fin.castOrderIso hsize
  unfold historyWeight
  rw [← e.toEquiv.prod_comp (fun i => mergerWeight a c H i), Fin.prod_univ_castSucc]
  have hlast : mergerWeight a c H (e.toEquiv (Fin.last (n - 2))) = 1 := by
    let j := e.toEquiv (Fin.last (n - 2))
    change mergerWeight a c H j = 1
    have hj : j.val = n - 2 := rfl
    have hjr : mergerAge c j = c.1 := by simp [mergerAge, hj]
    have hp : eligiblePairs a H j (mergerAge c j) = Finset.univ :=
      eligiblePairs_eq_univ fun i => hjr ▸ lt_of_le_of_lt (le_oldestTip a ha i) hr
    have htwo : n - j.val = 2 := by omega
    simp [mergerWeight, hp, htwo]
  rw [hlast, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  let j := e i.castSucc
  have hj : j.val = i.val := rfl
  have hjt : mergerAge c j = c.2 i := by simp [mergerAge, hj, i.isLt]
  rw [show e.toEquiv i.castSucc = j from rfl, mergerWeight, ite_eq_left (hc j),
    card_eligiblePairs, hjt]
  rfl

private theorem samplingWeight_eq {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (ha : Monotone a)
    (h : ℝ → ℝ) (htail : 0 < rootTail h a) :
    samplingWeight h a = treeDensity h a := by
  classical
  funext tree
  rcases tree with ⟨c, H⟩
  by_cases hr : oldestTip a < c.1
  · by_cases hs : StrictMono c.2
    · by_cases hu : ∀ i, c.2 i < c.1
      · by_cases ht : avoidsTips a c.2
        · by_cases hc : compatible a c H
          · have hord : orderedAges a c := ⟨hr, hs, hu, ht⟩
            rw [samplingWeight, fixedRootWeight, sortedWeight_eq a c.1 c.2 hs ht hu,
              historyWeight_eq hn ha hr hc]
            by_cases hf : feasibleAges a c.2
            · have hwidth (i : Fin (n - 2)) : 0 < c.1 - intervalLower a i :=
                sub_pos.mpr (lt_of_le_of_lt (le_oldestTip a ha _) hr)
              have hnum (i : Fin (n - 2)) :
                  0 ≤ (availableDraws a c.2 i : ℝ) - i.val := by
                exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt (hf i)))
              have hden (i : Fin (n - 2)) : 0 < ((lineageCount a H c.2 i).choose 2 : ℝ) := by
                let j : Fin (n - 1) := ⟨i.val, by have := i.isLt; omega⟩
                have he : mergerAge c j = c.2 i := by simp [mergerAge, j, i.isLt]
                have hp := Finset.card_pos.mpr ⟨_, hc j⟩
                rw [card_eligiblePairs, he] at hp
                exact_mod_cast hp
              have hcast (i : Fin (n - 2)) :
                  ENNReal.ofReal ((availableDraws a c.2 i : ℝ) - i.val) =
                    (↑(availableDraws a c.2 i - i.val) : ℝ≥0∞) := by
                rw [← Nat.cast_sub (R := ℝ) (Nat.le_of_lt (hf i)), ENNReal.ofReal_natCast]
              have hw (i : Fin (n - 2)) : 0 ≤ 1 / (c.1 - intervalLower a i) :=
                div_nonneg zero_le_one (hwidth i).le
              have hd (i : Fin (n - 2)) :
                  0 ≤ ((availableDraws a c.2 i : ℝ) - i.val) /
                    ((lineageCount a H c.2 i).choose 2 : ℝ) :=
                div_nonneg (hnum i) (hden i).le
              have hw' (i : Fin (n - 2)) :
                  ENNReal.ofReal (1 / (c.1 - intervalLower a i)) =
                    (ENNReal.ofReal (c.1 - intervalLower a i))⁻¹ := by
                rw [one_div, ENNReal.ofReal_inv_of_pos (hwidth i)]
              have hd' (i : Fin (n - 2)) :
                  ENNReal.ofReal (((availableDraws a c.2 i : ℝ) - i.val) /
                    ((lineageCount a H c.2 i).choose 2 : ℝ)) =
                    (↑(availableDraws a c.2 i - i.val) : ℝ≥0∞) *
                      (↑((lineageCount a H c.2 i).choose 2) : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.ofReal_div_of_pos (hden i), hcast i, ENNReal.ofReal_natCast,
                  div_eq_mul_inv]
              simp only [treeDensity, hord, hc, hf, and_self, ite_true,
                rootWeight, Set.indicator_of_mem (Set.mem_Ioi.mpr hr), drawNormalizer]
              rw [ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => hd i),
                ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ => hw i),
                ENNReal.ofReal_div_of_pos htail, ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i),
                ENNReal.ofReal_prod_of_nonneg (fun i _ => hd i)]
              simp_rw [hw', hd', Finset.prod_mul_distrib]
              ac_rfl
            · have hf' : ∃ i : Fin (n - 2), availableDraws a c.2 i ≤ i.val := by
                simpa [feasibleAges, Nat.succ_le_iff, not_lt] using hf
              obtain ⟨i, hi⟩ := hf'
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.sub_eq_zero_of_le hi])]
              simp [treeDensity, hf]
          · simp [samplingWeight, fixedRootWeight, historyWeight_zero hc, treeDensity, hc]
        · have hnot : ¬ orderedAges a c := fun h => ht h.2.2.2
          have hz : sortedWeight a c.1 c.2 = 0 :=
            Set.indicator_of_notMem (fun hmem : StrictMono c.2 ∧ avoidsTips a c.2 =>
              ht hmem.2) _
          simp [samplingWeight, fixedRootWeight, hz, treeDensity, hnot]
      · push Not at hu
        obtain ⟨i, hi⟩ := hu
        have he := sortedWeight_zero_of_ge a c.1 c.2 i hi
        simp [samplingWeight, fixedRootWeight, he, treeDensity, orderedAges,
          show ¬ ∀ j, c.2 j < c.1 from fun h => (not_lt_of_ge hi) (h i)]
    · simp [samplingWeight, fixedRootWeight, sortedWeight, treeDensity, orderedAges, hs]
  · simp [samplingWeight, rootWeight, treeDensity, orderedAges, hr]

private def LabelsUnique {n : ℕ} (bs : List (Finset (Fin n))) : Prop :=
  ∀ i j (hi : i < bs.length) (hj : j < bs.length) (label : Fin n),
    label ∈ bs[i] → label ∈ bs[j] → i = j

private theorem labelsUnique_mergeBlocks {n : ℕ} (bs : List (Finset (Fin n))) (a b : ℕ)
    (ha : a < bs.length) (hb : b < bs.length) (h : LabelsUnique bs) :
    LabelsUnique (mergeBlocks bs a b) := by
  intro i j hi hj label hli hlj
  let liftIndex (k : ℕ) := if k < b then k else k + 1
  have hlen : (mergeBlocks bs a b).length = bs.length - 1 := by
    simp [mergeBlocks, List.length_eraseIdx, hb]
  have hlt (k) (hk : k < (mergeBlocks bs a b).length) : liftIndex k < bs.length := by
    rw [hlen] at hk
    dsimp [liftIndex]
    split <;> omega
  have hne (k) : liftIndex k ≠ b := by
    dsimp [liftIndex]
    split <;> omega
  have hinj : Function.Injective liftIndex := by
    intro x y he
    unfold liftIndex at he
    split at he <;> split at he <;> omega
  have hget (k) (hk : k < (mergeBlocks bs a b).length) :
      (mergeBlocks bs a b)[k] =
        if liftIndex k = a then bs[a] ∪ bs[b] else bs[liftIndex k]'(hlt k hk) := by
    let bs' := bs.set a (bs.getD a ∅ ∪ bs.getD b ∅)
    have hk' : k < (bs'.eraseIdx b).length := hk
    by_cases hkb : k < b
    · calc
        _ = bs'[k]'(by have := List.length_eraseIdx_le bs' b; omega) :=
          List.getElem_eraseIdx_of_lt hk' hkb
        _ = _ := by simp [bs', List.getElem_set, liftIndex, hkb, List.getElem?_eq_getElem ha,
          List.getElem?_eq_getElem hb, eq_comm]
    · have hk'' : k + 1 < bs'.length := by
        rw [hlen] at hk
        simp [bs']
        omega
      calc
        _ = bs'[k + 1]'hk'' := List.getElem_eraseIdx_of_ge hk' (Nat.le_of_not_gt hkb)
        _ = _ := by simp [bs', List.getElem_set, liftIndex, hkb, List.getElem?_eq_getElem ha,
          List.getElem?_eq_getElem hb, eq_comm]
  rw [hget i hi] at hli
  rw [hget j hj] at hlj
  apply hinj
  by_cases hai : liftIndex i = a <;> by_cases haj : liftIndex j = a
  · exact hai.trans haj.symm
  · rw [ite_eq_left hai, Finset.mem_union] at hli
    rw [ite_eq_right haj] at hlj
    rcases hli with hl | hl
    · exact hai.trans (h a _ ha (hlt j hj) label hl hlj)
    · exact (hne j (h b _ hb (hlt j hj) label hl hlj).symm).elim
  · rw [ite_eq_right hai] at hli
    rw [ite_eq_left haj, Finset.mem_union] at hlj
    rcases hlj with hl | hl
    · exact (h _ a (hlt i hi) ha label hli hl).trans haj.symm
    · exact (hne i (h _ b (hlt i hi) hb label hli hl)).elim
  · rw [ite_eq_right hai] at hli
    rw [ite_eq_right haj] at hlj
    exact h _ _ (hlt i hi) (hlt j hj) label hli hlj

private theorem blocksAfter_labelsUnique {n : ℕ} (H : RankedHistory n) (k : ℕ)
    (hk : k ≤ n - 1) :
    (blocksAfter H k).length = n - k ∧ LabelsUnique (blocksAfter H k) := by
  induction k with
  | zero =>
    have he : blocksAfter H 0 = (List.finRange n).map (fun j => ({j} : Finset (Fin n))) := by
      simp [blocksAfter]
    rw [he]
    refine ⟨by simp, ?_⟩
    intro i j hi hj label hli hlj
    simp only [List.getElem_map, List.getElem_finRange, Finset.mem_singleton] at hli hlj
    exact congrArg Fin.val (hli.symm.trans hlj)
  | succ k ih =>
    have hlt : k < n - 1 := by omega
    obtain ⟨h₁, h₂⟩ := ih hlt.le
    obtain ⟨ha, hb, _⟩ := merge_indices H hlt
    rw [blocksAfter_step H k hlt]
    refine ⟨?_, labelsUnique_mergeBlocks _ _ _ ha hb h₂⟩
    simp only [mergeBlocks, List.length_eraseIdx, List.length_set, hb, ite_true]
    omega

private theorem enough_presentLineages {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ)
    (hy : i.val + 2 ≤ (Finset.univ.filter fun j => a j < t).card) :
    2 ≤ (presentLineages a H i t).card := by
  classical
  let A := presentLineages a H i t
  let B := Finset.univ.filter (fun j => ¬ a j < t)
  have hl (j : Fin (n - i.val)) : j.val < (blocksAfter H i.val).length := by
    rw [(blocksAfter_labelsUnique H i.val i.isLt.le).1]
    exact j.isLt
  have hex (j : Fin (n - i.val)) (hj : j ∈ Aᶜ) :
      ∃ label ∈ B, label ∈ (blocksAfter H i.val)[j.val]'(hl j) := by
    simp only [Finset.mem_compl, A, presentLineages, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getD_eq_getElem _ _ (hl j)] at hj
    push Not at hj
    obtain ⟨label, hm, hlt⟩ := hj
    exact ⟨label, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge hlt⟩, hm⟩
  let f (j : ↥(Aᶜ)) := Classical.choose (hex j.val j.property)
  have hle : (Aᶜ).card ≤ B.card := by
    let e (j : ↥(Aᶜ)) : B := ⟨f j, (Classical.choose_spec (hex j.val j.property)).1⟩
    have hei : Function.Injective e := by
      intro j k he
      have he' : f j = f k := congrArg Subtype.val he
      have hmemj : f j ∈ (blocksAfter H i.val)[j.val.val]'(hl j.val) :=
        (Classical.choose_spec (hex j.val j.property)).2
      have hmemk : f k ∈ (blocksAfter H i.val)[k.val.val]'(hl k.val) :=
        (Classical.choose_spec (hex k.val k.property)).2
      rw [← he'] at hmemk
      exact Subtype.ext (Fin.ext ((blocksAfter_labelsUnique H i.val i.isLt.le).2
        _ _ (hl j.val) (hl k.val) (f j) hmemj hmemk))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e hei
  have hA : (Aᶜ).card + A.card = n - i.val := by simp
  have hB : (Finset.univ.filter (fun j => a j < t)).card + B.card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin, B] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => a j < t)
  change 2 ≤ A.card
  omega

private theorem young_tips_of_feasible {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a)
    {t : Fin (n - 2) → ℝ} (hf : feasibleAges a t) (i : Fin (n - 2)) :
    i.val + 2 ≤ (Finset.univ.filter fun j => a j < t i).card := by
  classical
  have hm : Monotone (intervalLower a) := fun _ _ hij => ha (by
    change _ + 1 ≤ _ + 1
    exact Nat.add_le_add_right hij 1)
  have hi : intervalLower a i < t i := by
    by_contra! hi
    have hle : availableDraws a t i ≤ i.val := by
      let u : drawChoices a t i → Fin i.val := fun j =>
        ⟨j.val.val, lt_of_not_ge fun hji =>
          (not_lt_of_ge (hi.trans (hm hji))) ((Finset.mem_filter.mp j.property).2)⟩
      have hu : Function.Injective u := fun _ _ he =>
        Subtype.ext (Fin.ext (congrArg (Fin.val : Fin i.val → ℕ) he))
      have hh := Fintype.card_le_of_injective u hu
      rw [Fintype.card_coe, Fintype.card_fin] at hh
      exact hh
    have := hf i
    omega
  let u (j : Fin (i.val + 2)) : Fin n := ⟨j.val, by have := i.isLt; omega⟩
  have hu (j : Fin (i.val + 2)) : a (u j) < t i := by
    apply lt_of_le_of_lt _ hi
    apply ha
    change j.val ≤ i.val + 1
    have := j.isLt
    omega
  let e : Fin (i.val + 2) → (Finset.univ.filter fun j => a j < t i) := fun j =>
    ⟨u j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu j⟩⟩
  have hei : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun j => j.val.val) h)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective e hei

private theorem joiningLaw_probability {n : ℕ} {a : Fin n → ℝ} {c : AgeCoordinates n}
    (hp : ∀ (i : Fin (n - 1)) (H : RankedHistory n),
      (eligiblePairs a H i (mergerAge c i)).Nonempty) :
    IsProbabilityMeasure (joiningLaw a c) := by
  have hm (k : ℕ) (hk : k ≤ n - 1) : joiningPrefix a c k Set.univ = 1 := by
    induction k with
    | zero => simp [joiningPrefix]
    | succ k ih =>
      have hl : k < n - 1 := by omega
      let i : Fin (n - 1) := ⟨k, hl⟩
      have he (H : RankedHistory n) : mergerLaw a c i H Set.univ = 1 := by
        classical
        rw [mergerLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
          Set.preimage_univ, Measure.uniformOfFinset_apply]
        simp [ENNReal.div_self (ne_of_gt (by exact_mod_cast (Finset.card_pos.mpr (hp i H))))
          (ENNReal.natCast_ne_top _)]
      rw [joiningPrefix_succ a c hl, Measure.bind_apply MeasurableSet.univ
        (measurable_of_countable _).aemeasurable]
      change (∫⁻ H, mergerLaw a c i H Set.univ ∂joiningPrefix a c k) = 1
      simp [he, ih hl.le]
  constructor
  have htake : (List.finRange (n - 1)).take (n - 1) = List.finRange (n - 1) :=
    List.take_of_length_le (by simp)
  simpa only [joiningLaw, joiningPrefix, htake] using hm (n - 1) le_rfl

private theorem joiningLaw_probability_of_feasible {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a)
    {c : AgeCoordinates n} (hr : oldestTip a < c.1) (hf : feasibleAges a c.2) :
    IsProbabilityMeasure (joiningLaw a c) := by
  apply joiningLaw_probability
  intro i H
  by_cases hi : i.val < n - 2
  · let j : Fin (n - 2) := ⟨i.val, hi⟩
    have he : mergerAge c i = c.2 j := by simp [mergerAge, hi, j]
    rw [he, ← Finset.card_pos, card_eligiblePairs]
    exact Nat.choose_pos (enough_presentLineages a H i (c.2 j) (young_tips_of_feasible ha hf j))
  · have he : mergerAge c i = c.1 := by simp [mergerAge, hi]
    rw [he, eligiblePairs_eq_univ (fun j => lt_of_le_of_lt (le_oldestTip a ha j) hr)]
    exact Finset.univ_nonempty

private theorem sortedWeight_support {n : ℕ} {a : Fin n → ℝ} {r : ℝ} {t : Fin (n - 2) → ℝ}
    (h : sortedWeight a r t ≠ 0) : feasibleAges a t := by
  classical
  by_cases hs : StrictMono t ∧ avoidsTips a t
  · have hu (i : Fin (n - 2)) : t i < r :=
      lt_of_not_ge fun hi => h (sortedWeight_zero_of_ge a r t i hi)
    rw [sortedWeight_eq a r t hs.1 hs.2 hu] at h
    intro i
    by_contra! hi
    have hz : availableDraws a t i - i.val = 0 := by omega
    exact h (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]), mul_zero])
  · exact (h (Set.indicator_of_notMem hs _)).elim

set_option maxHeartbeats 1000000 in
-- Rewriting the law under the almost-everywhere filter needs extra elaboration steps.
private theorem ae_map_sortInterior {n : ℕ} (a : Fin n → ℝ) (r : ℝ)
    {p : (Fin (n - 2) → ℝ) → Prop} (hp : ∀ t, sortedWeight a r t ≠ 0 → p t) :
    ∀ᵐ t ∂(drawLaw a r).map sortInterior, p t := by
  have hpair : Measurable (fun t : Fin (n - 2) → ℝ => (r, t)) :=
    measurable_const.prodMk measurable_id
  have hw : Measurable (sortedWeight a r) := (measurable_sortedWeight a).comp hpair
  have h : ∀ᵐ t ∂(ageVolume (n - 2)).withDensity (sortedWeight a r), p t :=
    (ae_withDensity_iff (μ := ageVolume (n - 2)) (p := p) hw).mpr (ae_of_all _ hp)
  rw [map_sortInterior_density a r]
  exact h

private theorem fixedRootLaw_probability {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a)
    {r : ℝ} (hr : oldestTip a < r) :
    IsProbabilityMeasure (fixedRootLaw a r) := by
  let D (i : Fin (n - 2)) := cond (volume : Measure ℝ) (Set.Ioo (intervalLower a i) r)
  have hD : ∀ i, IsProbabilityMeasure (D i) := by
    intro i
    have hlt := lt_of_le_of_lt (le_oldestTip a ha
      ⟨i.val + 1, by have := i.isLt; omega⟩) hr
    have hp : 0 < r - intervalLower a i := sub_pos.mpr hlt
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr hp).ne'
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
  have hdraw : IsProbabilityMeasure (drawLaw a r) := by
    change IsProbabilityMeasure (Measure.pi D)
    infer_instance
  let μ := (drawLaw a r).map sortInterior
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_sortInterior.aemeasurable).mpr hdraw
  have hgood : ∀ᵐ t ∂μ, feasibleAges a t :=
    ae_map_sortInterior a r fun _ ht => sortedWeight_support ht
  constructor
  rw [fixedRootLaw_eq_bind_sorted, Measure.bind_apply MeasurableSet.univ
    (measurable_fixedRoot_kernel a r).aemeasurable]
  calc
    _ = ∫⁻ _t, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hgood] with t ht
      have := joiningLaw_probability_of_feasible ha (c := (r, t)) hr ht
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    _ = 1 := by simp

private theorem generatedLaw_probability {n : ℕ} {h : ℝ → ℝ} (a : Fin n → ℝ)
    (ha : Monotone a) (ha0 : 0 ≤ oldestTip a) (hm : Measurable h) (hi : Integrable h volume)
    (hn : ∀ u, 0 ≤ h u) (h_norm : ∫ u, h u = 1) (ht : 0 < rootTail h a) :
    IsProbabilityMeasure (generatedLaw h a) := by
  let ν := (ageVolume (n - 2)).prod (Measure.count : Measure (RankedHistory n))
  let e : RankedClockTree n ≃ᵐ ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n) :=
    MeasurableEquiv.prodAssoc
  let W : (ℝ × ((Fin (n - 2) → ℝ) × RankedHistory n)) → ℝ≥0∞ :=
    fixedRootWeight a ∘ e.symm
  have hW : Measurable W := (measurable_fixedRootWeight a).comp e.symm.measurable
  have hk : Measurable (fun r : ℝ =>
      (fixedRootLaw a r).map (fun p => ((r, p.1), p.2))) := by
    have hkernel := measurable_pair_kernel (ν := ν) hW
    have he (r : ℝ) : (fixedRootLaw a r).map (fun p => ((r, p.1), p.2)) =
        ((ν.withDensity (fun p => W (r, p))).map (Prod.mk r)).map e.symm := by
      rw [fixedRootLaw_density, Measure.map_map e.symm.measurable measurable_prodMk_left]
      rfl
    simp_rw [he]
    exact (Measure.measurable_map _ e.symm.measurable).comp hkernel
  have := rootLaw_probability a hi hn h_norm ht
  have hroot : ∀ᵐ r ∂rootLaw h a, max 0 (oldestTip a) < r := by
    rw [max_eq_right ha0, rootLaw_density a hm hi hn,
      ae_withDensity_iff (measurable_rootWeight hm a)]
    exact ae_of_all _ fun r hr => by
      by_contra hlt
      exact hr (Set.indicator_of_notMem hlt _)
  constructor
  rw [generatedLaw, Measure.bind_apply MeasurableSet.univ hk.aemeasurable]
  calc
    _ = ∫⁻ _r, (1 : ℝ≥0∞) ∂rootLaw h a := by
      apply lintegral_congr_ae
      filter_upwards [hroot] with r hr
      have := fixedRootLaw_probability ha (lt_of_le_of_lt (le_max_right _ _) hr)
      have hf : Measurable (fun p : (Fin (n - 2) → ℝ) × RankedHistory n => ((r, p.1), p.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]
    _ = 1 := by simp

private theorem joiningLaw_extant {n : ℕ} {c : AgeCoordinates n}
    (hc : ∀ i, 0 < mergerAge c i) :
    joiningLaw (fun _ : Fin n => 0) c = randomJoining n := by
  apply Measure.ext_of_singleton
  intro H
  rw [joiningLaw_singleton, randomJoining, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div]
  apply Finset.prod_congr rfl
  intro i _
  have he : eligiblePairs (fun _ : Fin n => 0) H i (mergerAge c i) = Finset.univ :=
    eligiblePairs_eq_univ (fun _ => hc i)
  simp [mergerWeight, he]

private theorem fixedRootLaw_extant (n : ℕ) (r : ℝ) (hr : 0 < r) :
    fixedRootLaw (fun _ : Fin n => 0) r =
      (Measure.map sortInterior
        (Measure.pi fun _ : Fin (n - 2) => cond volume (Set.Ioo 0 r))).prod (randomJoining n) := by
  let a : Fin n → ℝ := fun _ => 0
  let μ := (drawLaw a r).map sortInterior
  have hpos : ∀ᵐ t ∂μ, ∀ i, 0 < t i := by
    refine ae_map_sortInterior a r fun t ht i => lt_of_not_ge fun hi => ht ?_
    have hz (σ : Equiv.Perm (Fin (n - 2))) : drawWeight a r (t ∘ σ.symm) = 0 := by
      rw [drawWeight_eq]
      apply ite_eq_right
      intro h
      exact (not_lt_of_ge hi) (by simpa [a, intervalLower] using (h (σ i)).1)
    simp [sortedWeight, hz]
  have hbind : μ.bind (fun t => (joiningLaw a (r, t)).map (Prod.mk t)) =
      μ.bind (fun t => (randomJoining n).map (Prod.mk t)) := by
    apply Measure.bind_congr_right
    filter_upwards [hpos] with t ht
    congr 1
    apply joiningLaw_extant
    intro i
    unfold mergerAge
    split
    · exact ht _
    · exact hr
  rw [fixedRootLaw_eq_bind_sorted, hbind]
  change μ.bind (fun t => (randomJoining n).map (Prod.mk t)) = μ.prod (randomJoining n)
  refine Measure.ext fun S hS => ?_
  have hm : Measurable (fun t : Fin (n - 2) → ℝ => (randomJoining n).map (Prod.mk t)) := by
    rw [Measure.measurable_measure]
    intro T hT
    simp_rw [Measure.map_apply measurable_prodMk_left hT]
    exact measurable_measure_prodMk_left hT
  rw [Measure.bind_apply (m := μ) hS hm.aemeasurable, Measure.prod_apply hS]
  apply lintegral_congr
  intro t
  rw [Measure.map_apply measurable_prodMk_left hS]

/-- **Uniform clock-tree prior with dated tips.** For `n ≥ 3`, nonnegative sorted labelled
tip ages, and a measurable, nonnegative, integrable probability density `h` with positive mass
above the oldest tip, the independently constructed sampling law has density `treeDensity`
with respect to continuous ages times discrete ranked labelled histories. Equality of measures
specifies the density almost everywhere; the stated version is zero on excluded boundaries.
Compatibility includes the final two-lineage root merger and is additional to numerical support.
At Lean rank `ell.val`, the one-based rank is `ell.val + 1`, so `s_ell - ell + 1` becomes
`availableDraws - ell.val`. Tip priors are independent before label-preserving sorting; extant
tips have Dirac mass at zero. Given an all-extant root age, the interior ages are sorted iid
uniforms on `(0,r)`, independent of the uniform ranked labelled topology `randomJoining n`.

Source: F. Ronquist, S. Klopfstein, L. Vilhelmsen, S. Schulmeister, D. L. Murray and
A. P. Rasnitsyn, "A total-evidence approach to dating with fossils, applied to the early
radiation of the Hymenoptera", Systematic Biology 61(6) (2012), 973–999, Materials and Methods,
tree-prior subsection, https://doi.org/10.1093/sysbio/sys058 (PMC3478566). -/
public theorem uniformClockTreePrior_density (n : ℕ) (hn : 3 ≤ n)
    (a : Fin n → ℝ) (ha : Monotone a) (ha0 : ∀ i, 0 ≤ a i)
    (h : ℝ → ℝ) (h_meas : Measurable h) (h_nonneg : ∀ u, 0 ≤ h u)
    (h_int : Integrable h volume) (h_norm : ∫ u, h u = 1)
    (h_tail : 0 < rootTail h a) :
    (∀ (f : Fin n → TipAgePrior) (extant : Finset (Fin n)),
      iIndepFun (fun i b => b i) (tipLaw f extant) ∧
      ∀ i, HasLaw (fun b => b i)
        (if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)) (tipLaw f extant)) ∧
    (∀ b : Fin n → ℝ, (tipOrder b).Perm (List.finRange n) ∧ Monotone (sortedTips b)) ∧
    IsProbabilityMeasure (generatedLaw h a) ∧
    Measurable (treeDensity h a) ∧
    generatedLaw h a = (referenceMeasure n).withDensity (treeDensity h a) ∧
    (∀ tree : RankedClockTree n,
      (∃ ell, availableDraws a tree.1.2 ell < ell.val + 1) → treeDensity h a tree = 0) ∧
    (∀ r : ℝ, 0 < r →
      fixedRootLaw (fun _ : Fin n => 0) r =
        (Measure.map sortInterior
          (Measure.pi fun _ : Fin (n - 2) => cond volume (Set.Ioo 0 r))).prod
            (randomJoining n))
    := by
  have hweight := samplingWeight_eq hn a ha h h_tail
  let i : Fin n := ⟨0, by omega⟩
  have ha0' : 0 ≤ oldestTip a := (ha0 i).trans (le_oldestTip a ha i)
  refine ⟨tipLaw_independent, fun b => ⟨tipOrder_perm b, sortedTips_monotone b⟩,
    generatedLaw_probability a ha ha0' h_meas h_int h_nonneg h_norm h_tail, ?_, ?_, ?_, ?_⟩
  · rw [← hweight]
    exact measurable_samplingWeight h_meas a
  · rw [generatedLaw_density a h_meas h_int h_nonneg, hweight]
  · classical
    intro tree hbad
    obtain ⟨i, hi⟩ := hbad
    have hnot : ¬ feasibleAges a tree.1.2 := fun hf => (not_le_of_gt hi) (hf i)
    rcases tree with ⟨c, H⟩
    simp [treeDensity, hnot]
  · exact fixedRootLaw_extant n



end WantedExt.Biology.UniformClockTreePriorWanted
