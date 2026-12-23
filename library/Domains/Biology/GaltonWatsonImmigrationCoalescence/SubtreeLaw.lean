/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.TreePaths
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

/-!
# Laws of independently addressed descendant trees

With independent offspring counts of common law `p` at all finite paths, the size at depth `n`
has the generation-`n` law of a Galton–Watson process started from one founder. An injective
assignment of addresses to paths from countably many roots gives independent trees with this
same offspring law.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset
open MathlibExt.Probability.GaltonWatson
open scoped ENNReal

/-- Product law for potential offspring counts at every address below a root. -/
public noncomputable abbrev treeLaw (p : Measure ℕ) := infinitePi (fun _ : List ℕ => p)

/-- Splitting an independent array by injectively addressed blocks preserves the product law
on the arrays within the blocks. -/
public theorem independent_tree_blocks {Ω J C : Type*} [MeasurableSpace Ω] [Countable C]
    {P : Measure Ω} {p : Measure ℕ} [IsProbabilityMeasure p] {X : J → Ω → ℕ}
    (h : iIndepFun X P) (e : (Σ _ : C, List ℕ) → J) (he : Function.Injective e)
    (hl : ∀ i, HasLaw (X (e i)) p P) :
    HasLaw (fun x c q => X (e ⟨c, q⟩) x) (infinitePi (fun _ : C => treeLaw p)) P := by
  have hflat := (h.precomp he).hasLaw_infinitePi hl
    (aemeasurable_pi_iff.mpr fun i => (hl i).aemeasurable)
  let E := MeasurableEquiv.piCurry (fun (_ : C) (_ : List ℕ) => ℕ)
  have hE : HasLaw E (infinitePi (fun _ : C => treeLaw p)) (infinitePi (fun _ : Σ _ : C,
    List ℕ => p)) :=
    ⟨E.measurable.aemeasurable, infinitePi_map_piCurry (fun _ _ => p)⟩
  exact hE.comp hflat

/-- The generation size is measurable as a function of its countably many potential offspring
counts. The random upper bound in the root sum is treated on its countable fibers. -/
public theorem measurable_treeSize (n : ℕ) : Measurable (fun T => treeSize T n) := by
  induction n with
  | zero => exact measurable_const (a := 1)
  | succ n ih =>
    simp only [treeSize_succ]
    let F (z : ℕ × (List ℕ → ℕ)) := ∑ i ∈ range z.1, treeSize (fun q => z.2 (i :: q)) n
    have hF : Measurable F := by
      apply measurable_from_prod_countable_right
      intro j
      dsimp only [F]
      apply Finset.measurable_fun_sum
      intro i _
      exact ih.comp (show Measurable (fun (T : List ℕ → ℕ) q => T (i :: q)) by fun_prop)
    change Measurable (F ∘ fun T : List ℕ → ℕ => (T [], T))
    exact hF.comp ((measurable_pi_apply []).prodMk measurable_id)

private theorem tree_split (p : Measure ℕ) [IsProbabilityMeasure p] :
    HasLaw (fun T : List ℕ → ℕ => (T [], fun (i : ℕ) (q : List ℕ) => T (i :: q)))
      (p.prod (infinitePi (fun _ : ℕ => treeLaw p))) (treeLaw p) := by
  let X (q : List ℕ) (T : List ℕ → ℕ) := T q
  have hm (q) : Measurable (X q) := measurable_pi_apply q
  have hi : iIndepFun X (treeLaw p) := iIndepFun_infinitePi (X := fun _ a => a) (by fun_prop)
  have hl (q) : HasLaw (X q) p (treeLaw p) := ⟨(hm q).aemeasurable, infinitePi_map_eval _ q⟩
  let e (i : Σ _ : ℕ, List ℕ) := i.1 :: i.2
  have he : Function.Injective e := by rintro ⟨i, q⟩ ⟨j, r⟩ h; simpa [e] using h
  have hY := independent_tree_blocks hi e he (fun i => hl (e i))
  apply IndepFun.hasLaw_prod (hl []) hY
  let S : Set (List ℕ) := {[]}
  have hh := hi.indepFun_set S Sᶜ disjoint_compl_right hm
  let L (x : S → ℕ) := x ⟨[], rfl⟩
  let R (x : ↥(Sᶜ) → ℕ) (i : ℕ) (q : List ℕ) := x ⟨i :: q, by simp [S]⟩
  exact hh.comp (measurable_pi_apply (⟨[], rfl⟩ : S)) (show Measurable R by dsimp [R]; fun_prop)

private theorem sum_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} {p : Measure ℕ} [IsProbabilityMeasure p] (hl : ∀ i, HasLaw (X i) p P)
    (hi : iIndepFun X P) (j : ℕ) : HasLaw (fun x => ∑ i ∈ range j, X i x) (convPow p j) P := by
  induction j with
  | zero =>
    simp only [range_zero, sum_empty, convPow_zero]
    exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩
  | succ j ih =>
    simp only [sum_range_succ, convPow_succ]
    have h := hi.indepFun_finsetSum_of_notMem₀ (fun i => (hl i).aemeasurable)
      (notMem_range_self (n := j))
    have hp : IsProbabilityMeasure (convPow p j) := Measure.isProbabilityMeasure_convPow j
    have hh : (∑ i ∈ range j, X i) = (fun x => ∑ i ∈ range j, X i x) := by ext; simp
    rw [hh] at h
    have he := IndepFun.hasLaw_add ih (hl j) h
    exact he

/-- The actual count at depth `n` in an independent path-addressed tree has the discrete
Galton–Watson generation law from the pinned branching-process library. -/
public theorem hasLaw_treeSize (p : Measure ℕ) [IsProbabilityMeasure p] (n : ℕ) :
    HasLaw (fun T => treeSize T n) (law p n) (treeLaw p) := by
  induction n with
  | zero =>
    change HasLaw (fun _ => 1) (Measure.dirac (1 : ℕ)) (treeLaw p)
    exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩
  | succ n ih =>
    let M := infinitePi (fun _ : ℕ => treeLaw p)
    let f (z : ℕ × (ℕ → List ℕ → ℕ)) := ∑ i ∈ range z.1, treeSize (z.2 i) n
    have hm : Measurable f := by
      apply measurable_from_prod_countable_right
      intro j
      dsimp only [f]
      exact Finset.measurable_fun_sum (range j) fun i _ => (measurable_treeSize n).comp
        (measurable_pi_apply i)
    have hI : iIndepFun (fun (i : ℕ) (x : ℕ → List ℕ → ℕ) => treeSize (x i) n) M :=
      iIndepFun_infinitePi (fun _ => measurable_treeSize n)
    have hL (i : ℕ) : HasLaw (fun x : ℕ → List ℕ → ℕ => treeSize (x i) n) (law p n) M :=
      ih.comp (show HasLaw (fun x : ℕ → List ℕ → ℕ => x i) (treeLaw p) M from
        ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ i⟩)
    have hf : HasLaw f (law p (n + 1)) (p.prod M) := by
      refine ⟨hm.aemeasurable, ?_⟩
      ext s hs
      rw [law_succ_eq_bind_convPow, Measure.bind_apply hs measurable_from_nat.aemeasurable,
        Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
      apply lintegral_congr
      intro j
      exact (sum_law hL hI j).measure_eq (p := fun a => a ∈ s) hs
    exact (hf.comp (tree_split p)).congr (ae_of_all _ fun x => treeSize_succ x n)

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
