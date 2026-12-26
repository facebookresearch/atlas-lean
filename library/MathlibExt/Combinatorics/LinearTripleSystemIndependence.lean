/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Independence number of linear triple systems (Erdős Problem 1024)

Erdős Problem 1024: let `f(n)` be such that every `3`-uniform linear hypergraph on `n` vertices
contains an independent set on `f(n)` vertices. Estimate `f(n)`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.LinearTripleSystemIndependenceErdosProblem1024Defs

import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
import MathlibExt.Probability.CorrelationInequalities.ReimerCompression
import MathlibExt.Probability.CorrelationInequalities.Russo
import MathlibExt.Probability.Percolation.SharpThreshold
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Combinatorics.LinearTripleSystemIndependenceErdosProblem1024Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1024, https://www.erdosproblems.com/1024 (status
SOLVED). UnsolvedMath record UM-30007131 (`EP-1024`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`f(n)` is read as the largest such size, which is finite since independent sets have at most `n`
vertices. A linear hypergraph has edges of size `3` meeting pairwise in at most one vertex; an
independent set contains no edge. The estimate is stated as `f(n) ≍ (n log n)^{1/2}`
(`Asymptotics.IsTheta`). Compared with the formal-conjectures statement `ErdosProblems/1024.lean`
(equivalent; no code imported).

## Proof outline

For the upper bound, choose triples independently. The asymmetric local lemma avoids
both pairs of chosen triples sharing two vertices and sets of the prescribed size
that contain no chosen triple. We bound the sum of incident event weights per triple.

For the lower bound, sample vertices and remove the intersection vertices of loose triangles. The
sample controls, simultaneously for all small sets `I`, the sum over the remaining
vertices `v` of the truncated number of pairs in `I` completing an edge at `v`.
For a uniform independent set on the remaining vertices, condition on the trace off
`v` and its induced link. If many link pairs are available, filling one costs at most
four preimages. Otherwise clearing their endpoints allows us to insert `v`. Summing
these two contributions forces a large independent set.
-/

/-- **Independence number of linear triple systems.** For $n \in \mathbb{N}$, $f(n)$ is the largest
$m \in \mathbb{N}$ such that every linear triple system $H$ on the vertex set $\{0, \dots, n-1\}$
has an independent set of size at least $m$: a set $I$ of at least $m$ vertices such that no
triple of $H$ is a subset of $I$. The largest such $m$ exists because $m = 0$ qualifies and no
such $m$ exceeds $n$. -/
noncomputable def linearTripleIndependence (n : ℕ) : ℕ :=
  sSup {m | ∀ H : Finset (Finset (Fin n)), IsLinearTripleSystem H →
    ∃ I : Finset (Fin n), m ≤ I.card ∧ ∀ e ∈ H, ¬ e ⊆ I}

/-- **Erdős Problem 1024: the Phelps–Rödl asymptotic.** For $n \in \mathbb{N}$ let $f(n)$ be the
independence number of linear triple systems on $n$ vertices: the largest $m$ such that every
linear triple system on $n$ vertices has an independent set (a set of vertices containing no
triple of the system) of at least $m$ vertices. This is the statement that
$f(n) = \Theta(\sqrt{n \log n})$ as $n \to \infty$, that is, $f(n) = O(\sqrt{n \log n})$ and
$\sqrt{n \log n} = O(f(n))$. -/
def linearTripleIndependenceAsymp : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (linearTripleIndependence n : ℝ))
    (fun n : ℕ => Real.sqrt (n * Real.log n))

open Finset Real Filter StatMech
open MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneralWanted

noncomputable section

/-! ### Finite product measures -/

section

variable {E : Type} [Fintype E] [DecidableEq E]

private lemma cylinderMass (p : ℝ) (U : Finset E) (b : Bool) :
    (∑ ω : ConfigSpace E, if ∀ e ∈ U, ω e = b then configWeight p ω else 0) =
      (if b then p else 1 - p) ^ U.card := by
  let f (e : E) (a : Bool) : ℝ := if e ∈ U ∧ a ≠ b then 0 else if a then p else 1 - p
  calc
    _ = ∑ ω : ConfigSpace E, ∏ e, f e (ω e) := by
      refine sum_congr rfl fun ω _ ↦ ?_
      split
      · rename_i h
        exact prod_congr rfl fun e _ ↦ (ite_eq_right fun he ↦ he.2 (h e he.1)).symm
      · rename_i h
        push Not at h
        obtain ⟨e, he, hn⟩ := h
        symm
        apply Finset.prod_eq_zero (mem_univ e)
        simp [f, he, hn]
    _ = ∏ e, ∑ a : Bool, f e a := (Fintype.prod_sum f).symm
    _ = ∏ e, if e ∈ U then (if b then p else 1 - p) else 1 := by
      refine prod_congr rfl fun e _ ↦ ?_
      by_cases h : e ∈ U <;> cases b <;> simp [f, h]
    _ = _ := by simp

end

/-! ### Avoiding conflicts and empty sets of triples -/

private lemma exp_neg_two_le {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) : exp (-2 * x) ≤ 1 - x := by
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * x)) (show 0 ≤ 1 - x by linarith)
  nlinarith

private lemma avoidCylinders {E I : Type} [Finite E] [DecidableEq E] [Fintype I]
    (U : I → Finset E) (b : I → Bool) (w : I → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1 / 2)
    (hload : ∀ e, (∑ i, if e ∈ U i then w i else 0) ≤ p / 4)
    (hmass : ∀ i, (if b i then p else 1 - p) ^ (U i).card ≤
      w i * exp (-(p * (U i).card) / 2)) :
    ∃ ω : ConfigSpace E, ∀ i, ¬ ∀ e ∈ U i, ω e = b i := by
  classical
  let _ := Fintype.ofFinite E
  let A (i : I) : Set (ConfigSpace E) := {ω | ∀ e ∈ U i, ω e = b i}
  let G := SimpleGraph.fromRel fun i j ↦ ¬Disjoint (U i) (U j)
  have adj (i j : I) : G.Adj i j ↔ i ≠ j ∧ ¬Disjoint (U i) (U j) := by
    rw [SimpleGraph.fromRel_adj, show Disjoint (U j) (U i) ↔ Disjoint (U i) (U j) from
      disjoint_comm, or_self]
  have hw1 (i : I) : w i < 1 := (hw' i).trans_lt (by norm_num)
  have h := lovasz_local_lemma_general_finite (configWeight p) (configWeight_nonneg hp hp')
    (StatMech.TwoDim.sth_sum_configWeight_eq_one p) A G (by
      intro i S hS
      let B : Set (ConfigSpace E) := {ω | ∀ j ∈ S, ω ∈ A j}
      have hd (j) (hj : j ∈ S) : Disjoint (U i) (U j) := by
        by_contra hn
        exact hS j hj (Set.mem_insert_iff.mpr (.inr ((adj i j).mpr
          ⟨fun he ↦ hS j hj (Set.mem_insert_iff.mpr (.inl he.symm)), hn⟩)))
      have ha : DependsOn (A i) {e | e ∈ U i} := by
        intro ω ω' he
        exact forall_congr' fun e ↦ forall_congr' fun hu ↦ by rw [he e hu]
      have hb : DependsOn B {e | ¬e ∈ U i} := by
        intro ω ω' he
        exact forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun e ↦
          forall_congr' fun hu ↦ by rw [he e (fun hi ↦ disjoint_left.mp (hd j hj) hi hu)]
      have hind := wprob_inter_mul_of_split (fun e ↦ e ∈ U i)
        (fun _ a ↦ if a then p else 1 - p) (by simp) ha hb
      refine Eq.trans ?_ (hind.trans (congrArg₂ (· * ·) ?_ ?_))
      all_goals
        refine sum_congr rfl fun ω _ ↦ ?_
        simp only [Set.indicator, Set.mem_inter_iff, B, Set.mem_ofPred_eq, ite_mul,
          one_mul, zero_mul, configWeight_eq_pweight]
        split <;> simp_all only) w hw hw1 (by
      intro i
      have hsum : ∑ j ∈ G.neighborFinset i, w j ≤ (U i).card * (p / 4) := by
        calc
          _ ≤ ∑ j, ∑ e ∈ U i, if e ∈ U j then w j else 0 := by
            apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (G.neighborFinset i))
              (fun j _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (hw j) le_rfl))
            refine sum_le_sum fun j hj ↦ ?_
            obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp
              ((adj i j).mp ((G.mem_neighborFinset i j).mp hj)).2
            exact (ite_eq_left he' : (if e ∈ U j then w j else 0) = w j).symm.le.trans
              (single_le_sum (f := fun e ↦ if e ∈ U j then w j else 0)
                (fun _ _ ↦ ite_nonneg (hw j) le_rfl) he)
          _ ≤ _ := by
            rw [sum_comm]
            simpa using sum_le_sum (s := U i) (fun e _ ↦ hload e)
      have hprod : exp (-(p * (U i).card) / 2) ≤ ∏ j ∈ G.neighborFinset i, (1 - w j) := by
        calc
          _ ≤ exp (∑ j ∈ G.neighborFinset i, -2 * w j) := by
            rw [← mul_sum, exp_le_exp]; linarith
          _ ≤ _ := by
            rw [Real.exp_sum]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
              (fun j _ ↦ exp_neg_two_le (hw j) (hw' j))
      refine le_trans ?_ ((cylinderMass p (U i) (b i)).le.trans
        ((hmass i).trans (mul_le_mul_of_nonneg_left hprod (hw i))))
      refine sum_le_sum fun ω _ ↦ ?_
      by_cases hω : ω ∈ A i
      · rw [ite_eq_left hω, ite_eq_left (show ∀ e ∈ U i, ω e = b i from hω)]
      · rw [ite_eq_right hω, ite_eq_right (show ¬∀ e ∈ U i, ω e = b i from hω)])
  by_contra! hn
  have hempty (ω : ConfigSpace E) : ¬∀ i, ω ∉ A i := by
    obtain ⟨i, hi⟩ := hn ω
    exact fun hω ↦ hω i hi
  simp only [ite_eq_right (hempty _), sum_const_zero] at h
  exact (not_lt_of_ge h) (prod_pos fun i _ ↦ sub_pos.mpr (hw1 i))

variable {n k : ℕ}

-- An unordered conflicting pair is determined by the other triple once one is fixed.
private def conflicts (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ.powersetCard 3).powersetCard 2).filter fun C ↦
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ 2 ≤ (a ∩ b).card

private lemma conflictLoad (e : Finset (Fin n)) :
    ((conflicts n).filter (e ∈ ·)).card ≤ 3 * n := by
  let F (s : Finset (Fin n)) := (univ : Finset (Fin n)).image fun x ↦
    ({e, insert x s} : Finset (Finset (Fin n)))
  have aux {C : Finset (Finset (Fin n))} (h : C ∈ conflicts n) (he : e ∈ C) :
      e.card = 3 ∧ C ∈ (e.powersetCard 2).biUnion F := by
    obtain ⟨hC, a, ha, b, hb, hab, hi⟩ := mem_filter.mp h
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hC
    have he3 := (mem_powersetCard.mp (hs he)).2
    have hab' : C = {a, b} := (eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [hc, hab])).symm
    have hother : ∃ f ∈ C, C = {e, f} ∧ 2 ≤ (e ∩ f).card := by
      rw [hab', mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨b, hb, hab', hi⟩
      · exact ⟨a, ha, hab'.trans (pair_comm ..), by rwa [inter_comm]⟩
    obtain ⟨f, hf, rfl, hif⟩ := hother
    obtain ⟨s, hsf, hc2⟩ := exists_subset_card_eq hif
    have sf : s ⊆ f := hsf.trans inter_subset_right
    have hf3 := (mem_powersetCard.mp (hs hf)).2
    obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card (show s.card < f.card by omega)
    have hxf : insert x s = f := eq_of_subset_of_card_le (insert_subset hx sf)
      (by rw [card_insert_of_notMem hn]; omega)
    exact ⟨he3, mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hsf.trans inter_subset_left, hc2⟩,
      mem_image.mpr ⟨x, mem_univ _, by rw [hxf]⟩⟩⟩
  by_cases h : ((conflicts n).filter (e ∈ ·)).Nonempty
  · obtain ⟨C, hC⟩ := h
    have hc := (aux (mem_filter.mp hC).1 (mem_filter.mp hC).2).1
    refine (card_le_card (t := (e.powersetCard 2).biUnion F) fun D hD ↦
      (aux (mem_filter.mp hD).1 (mem_filter.mp hD).2).2).trans ?_
    refine (card_biUnion_le_card_mul _ F n fun s _ ↦ card_image_le.trans (by simp)).trans ?_
    rw [card_powersetCard, hc]
    exact le_rfl
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma upperConstruction {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hsmall : 3 * n * (2 * p ^ 2) ≤ p / 8)
    (hsets : (n : ℝ) ^ k * exp (-(p * k.choose 3) / 2) ≤ p / 8) (hn : 1 ≤ (n : ℝ)) :
    ∃ H : Finset (Finset (Fin n)), IsLinearTripleSystem H ∧
      ∀ I : Finset (Fin n), k ≤ I.card → ∃ e ∈ H, e ⊆ I := by
  classical
  let K := (univ : Finset (Fin n)).powersetCard k
  let y := exp (-(p * k.choose 3) / 2)
  have hy : 0 ≤ y := (exp_pos _).le
  let U : ↥(conflicts n) ⊕ ↥K → Finset (Finset (Fin n)) :=
    Sum.elim (fun C ↦ C.val) (fun S ↦ S.val.powersetCard 3)
  let b : ↥(conflicts n) ⊕ ↥K → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let w : ↥(conflicts n) ⊕ ↥K → ℝ := Sum.elim (fun _ ↦ 2 * p ^ 2) (fun _ ↦ y)
  have hw (i) : 0 ≤ w i := by cases i <;> simp [w, hy, sq_nonneg]
  have hw' (i) : w i ≤ 1 / 2 := by
    cases i with
    | inl C => change 2 * p ^ 2 ≤ _; nlinarith
    | inr S =>
      exact (le_mul_of_one_le_left hy (one_le_pow₀ hn)).trans (hsets.trans (by linarith))
  have hload (e : Finset (Fin n)) : (∑ i, if e ∈ U i then w i else 0) ≤ p / 4 := by
    rw [Fintype.sum_sum_type, show p / 4 = p / 8 + p / 8 by ring]
    apply add_le_add
    · change (∑ C : ↥(conflicts n), if e ∈ C.val then 2 * p ^ 2 else 0) ≤ _
      rw [← sum_subtype (conflicts n) (fun _ ↦ Iff.rfl)
        (fun C ↦ if e ∈ C then 2 * p ^ 2 else 0), ← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast conflictLoad e :
        (((conflicts n).filter (e ∈ ·)).card : ℝ) ≤ 3 * n) (by positivity)).trans hsmall
    · refine (sum_le_sum (g := fun _ ↦ y) fun S _ ↦ ?_).trans ?_
      · change (if e ∈ U (.inr S) then y else 0) ≤ y
        split <;> simp [hy]
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
      have hc : K.card ≤ n ^ k := by simp [K, Nat.choose_le_pow]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hc : (K.card : ℝ) ≤ n ^ k) hy).trans hsets
  have hmass (i) : (if b i then p else 1 - p) ^ (U i).card ≤
      w i * exp (-(p * (U i).card) / 2) := by
    cases i with
    | inl C =>
      have hc := (mem_powersetCard.mp (mem_filter.mp C.property).1).2
      change p ^ C.val.card ≤ 2 * p ^ 2 * exp (-(p * C.val.card) / 2)
      rw [hc, Nat.cast_ofNat, show -(p * 2) / 2 = -p by ring]
      nlinarith [mul_le_mul_of_nonneg_left
        (show 1 / 2 ≤ exp (-p) by linarith [add_one_le_exp (-p)]) (sq_nonneg p)]
    | inr S =>
      have hs := (mem_powersetCard.mp S.property).2
      simp only [U, w, b, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, card_powersetCard, hs, y]
      rw [← Real.exp_add, show -(p * k.choose 3) / 2 + -(p * k.choose 3) / 2 =
        (k.choose 3 : ℝ) * -p by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _
  obtain ⟨ω, hω⟩ := avoidCylinders U b w hp (by linarith) hw hw' hload hmass
  refine ⟨(univ.powersetCard 3).filter (fun e ↦ ω e = true), ⟨fun e he ↦
    (mem_powersetCard.mp (mem_filter.mp he).1).2, ?_⟩, ?_⟩
  · intro e he f hf hne
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    by_contra! h
    have hC : ({e, f} : Finset _ ) ∈ conflicts n := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset he (singleton_subset_iff.mpr hf), by simp [hne]⟩,
        e, by simp, f, by simp, hne, h⟩
    exact hω (.inl ⟨_, hC⟩) (by simp [U, b, he', hf'])
  · intro I hI
    obtain ⟨S, hS, hs⟩ := exists_subset_card_eq hI
    have hK : S ∈ K := mem_powersetCard.mpr ⟨subset_univ _, hs⟩
    have he := hω (.inr ⟨S, hK⟩)
    change ¬∀ e ∈ S.powersetCard 3, ω e = false at he
    push Not at he
    obtain ⟨e, he, he'⟩ := he
    obtain ⟨hes, hc⟩ := mem_powersetCard.mp he
    exact ⟨e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, by simpa using he'⟩,
      hes.trans hS⟩

private lemma tripleCount (hk : 6 ≤ k) : (k : ℝ) ^ 3 ≤ 12 * (k.choose 3 : ℝ) := by
  have h : (k - 2) * ((k - 1) * k) = 6 * k.choose 3 := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose k 3
  have h' : ((k : ℝ) - 2) * ((k - 1) * k) = 6 * (k.choose 3 : ℝ) := by
    simpa [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 1 ≤ k by omega)] using
      congrArg (Nat.cast : ℕ → ℝ) h
  have hk' : 6 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 ≤ 2 * (k - 2 : ℝ) * (k - 1) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) k)]

private lemma upperNumerics (hn : 800 ≤ (n : ℝ)) (hl : 1 ≤ log n)
    (hk : 6 ≤ k) (hsize : 100 * √((n : ℝ) * log n) ≤ k) :
    ∃ H : Finset (Finset (Fin n)), IsLinearTripleSystem H ∧
      ∀ I : Finset (Fin n), k ≤ I.card → ∃ e ∈ H, e ⊆ I := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl0 : 0 ≤ log n := by linarith
  have hk' : 6 ≤ (k : ℝ) := by exact_mod_cast hk
  let p := 1 / (100 * (n : ℝ))
  have hp : 0 ≤ p := by unfold p; positivity
  apply upperConstruction hp _ _ _ (by linarith)
  · unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold p
    field_simp
    norm_num
  · have hs : 10000 * (n : ℝ) * log n ≤ (k : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (mul_nonneg hn0.le hl0),
        pow_le_pow_left₀ (by positivity) hsize 2]
    have hd : 8 * (k : ℝ) * log n ≤ p * (k.choose 3 : ℝ) := by
      unfold p
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) k),
        tripleCount hk, Nat.cast_nonneg (α := ℝ) (k.choose 3)]
    calc
      _ = exp ((k : ℝ) * log n + -(p * (k.choose 3 : ℝ)) / 2) := by
        rw [exp_add, Real.exp_nat_mul, exp_log hn0]
      _ ≤ exp (-(log n + log n)) := by rw [exp_le_exp]; nlinarith
      _ = 1 / (n * (n : ℝ)) := by rw [exp_neg, exp_add, exp_log hn0, one_div]
      _ ≤ _ := by unfold p; field_simp; linarith

/-! ### Counting completions and loose triangles -/

variable {H : Finset (Finset (Fin n))} {W : Finset (Fin n)}

private lemma pairUnique (hH : IsLinearTripleSystem H) {e f : Finset (Fin n)}
    (he : e ∈ H) (hf : f ∈ H) {x y : Fin n} (hxy : x ≠ y)
    (hx : x ∈ e) (hy : y ∈ e) (hx' : x ∈ f) (hy' : y ∈ f) : e = f := by
  by_contra h
  exact hxy (card_le_one.mp (hH.2 e he f hf h) x (mem_inter.mpr ⟨hx, hx'⟩)
    y (mem_inter.mpr ⟨hy, hy'⟩))

private def pairs (H : Finset (Finset (Fin n))) (v : Fin n) (S : Finset (Fin n)) :=
  (S.powersetCard 2).filter fun P ↦ v ∉ P ∧ insert v P ∈ H

private lemma pairs_mono {v : Fin n} {S S' : Finset (Fin n)} (hS : S ⊆ S') :
    pairs H v S ⊆ pairs H v S' := by
  intro P hP
  obtain ⟨hp, hv⟩ := mem_filter.mp hP
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans hS, hc⟩, hv⟩

private lemma sum_pairs (hH : IsLinearTripleSystem H) (S : Finset (Fin n)) :
    ∑ v, ((pairs H v S).card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
  have h (P) (hP : P ∈ S.powersetCard 2) :
      (univ.filter fun v ↦ v ∉ P ∧ insert v P ∈ H).card ≤ 1 := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
    refine card_le_one.mpr fun v hv w hw ↦ ?_
    obtain ⟨_, hv, hv'⟩ := mem_filter.mp hv
    obtain ⟨_, _, hw'⟩ := mem_filter.mp hw
    have he := pairUnique hH hv' hw' hxy (by simp) (by simp) (by simp) (by simp)
    have hm := mem_insert_self v ({x, y} : Finset _)
    rw [he, mem_insert] at hm
    exact hm.resolve_right hv
  have hsum : ∑ v, (pairs H v S).card ≤ S.card ^ 2 := by
    simp only [pairs, card_filter]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ ↦ 1) fun P hP ↦ ?_).trans ?_
    · simpa only [card_filter] using h P hP
    · simpa only [sum_const, smul_eq_mul, mul_one, card_powersetCard] using
        Nat.choose_le_pow S.card 2
  exact_mod_cast hsum

private def score (H : Finset (Finset (Fin n))) (T : ℝ) (S : Finset (Fin n)) (v : Fin n) :=
  min T ((pairs H v S).card : ℝ)

private def linkVertices (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (v : Fin n) :=
  (pairs H v W).biUnion id

private def Clean (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) : Prop :=
  ∀ v ∈ W, ∀ e ∈ H, e ⊆ W → v ∉ e → (e ∩ linkVertices H W v).card ≤ 1

private def edgeAt (H : Finset (Finset (Fin n))) (x y : Fin n) :=
  (H.filter fun e ↦ x ∈ e ∧ y ∈ e).biUnion id

private lemma edgeAt_eq (hH : IsLinearTripleSystem H) {x y : Fin n} (hxy : x ≠ y)
    {e : Finset (Fin n)} (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e) : edgeAt H x y = e := by
  ext z
  constructor
  · intro hz
    obtain ⟨f, hf, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hf, hx', hy'⟩ := mem_filter.mp hf
    rwa [pairUnique hH he hf hxy hx hy hx' hy']
  · exact fun hz ↦ mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hx, hy⟩, hz⟩

private def triangle (H : Finset (Finset (Fin n))) (a : Fin n × Fin n × Fin n) :=
  edgeAt H a.1 a.2.1 ∪ edgeAt H a.1 a.2.2 ∪ edgeAt H a.2.1 a.2.2

private def losses (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) :=
  univ.filter fun a ↦ 6 ≤ (triangle H a).card ∧ triangle H a ⊆ X

private lemma six_le (hH : IsLinearTripleSystem H) {a b c : Finset (Fin n)}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    6 ≤ (a ∪ b ∪ c).card := by
  have ha' := hH.1 a ha
  have hb' := hH.1 b hb
  have hc' := hH.1 c hc
  have hab' := hH.2 a ha b hb hab
  have hac' := hH.2 a ha c hc hac
  have hbc' := hH.2 b hb c hc hbc
  have h := card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at h
  have := card_union_le (a ∩ c) (b ∩ c)
  have := card_union_add_card_inter a b
  omega

-- If a triple off v meets two link vertices, their two link edges and the triple
-- are uniquely determined by the three intersection points. Remove v in this case.
private lemma cleanAfterDeletion (hH : IsLinearTripleSystem H) (X : Finset (Fin n)) :
    Clean H (X \ (losses H X).image Prod.fst) := by
  let W := X \ (losses H X).image Prod.fst
  have hw : W ⊆ X := sdiff_subset
  intro v hv e he hsub hne
  obtain ⟨hvX, hn⟩ := mem_sdiff.mp hv
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hxy
  have aux (z : Fin n) (hz : z ∈ e ∩ linkVertices H W v) :
      z ∈ e ∧ v ∈ edgeAt H v z ∧ z ∈ edgeAt H v z ∧ edgeAt H v z ∈ H ∧ edgeAt H v z ⊆ X := by
    obtain ⟨hz, h⟩ := mem_inter.mp hz
    obtain ⟨P, hP, hzP⟩ := mem_biUnion.mp h
    obtain ⟨hs, _, hP⟩ := mem_filter.mp hP
    have hvz : v ≠ z := fun h ↦ hne (h ▸ hz)
    rw [edgeAt_eq hH hvz hP (mem_insert_self ..) (mem_insert_of_mem hzP)]
    exact ⟨hz, mem_insert_self .., mem_insert_of_mem hzP, hP,
      insert_subset hvX ((mem_powersetCard.mp hs).1.trans hw)⟩
  obtain ⟨hxe, hvx, hxx, hxH, hxX⟩ := aux x hx
  obtain ⟨hye, hvy, hyy, hyH, hyX⟩ := aux y hy
  have hxe' : edgeAt H v x ≠ e := fun h ↦ hne (h ▸ hvx)
  have hye' : edgeAt H v y ≠ e := fun h ↦ hne (h ▸ hvy)
  have hdiff : edgeAt H v x ≠ edgeAt H v y := fun h ↦
    hxe' (pairUnique hH hxH he hxy hxx (h.symm ▸ hyy) hxe hye)
  apply hn
  refine mem_image.mpr ⟨(v, x, y), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  simp only [triangle, edgeAt_eq hH hxy he hxe hye]
  exact ⟨six_le hH hxH hyH he hdiff hxe' hye',
    union_subset (union_subset hxX hyX) (hsub.trans hw)⟩

/-! ### Thinning the vertex set -/

private lemma sampleSize (p : ℝ) :
    ∑ ω : ConfigSpace (Fin n), configWeight p ω * (cfgSupport ω).card = n * p := by
  simp only [cfgSupport, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have h (v : Fin n) : (∑ ω : ConfigSpace (Fin n), if ω v then configWeight p ω else 0) = p := by
    simpa using cylinderMass p {v} true
  simp [h]

private lemma sampleLoss {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ ω : ConfigSpace (Fin n), configWeight p ω * (losses H (cfgSupport ω)).card ≤
      n ^ 3 * p ^ 6 := by
  simp only [losses, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ ↦ p ^ 6) fun a _ ↦ ?_).trans ?_
  · by_cases ha : 6 ≤ (triangle H a).card
    · refine le_trans ?_ (pow_le_pow_of_le_one hp hp' ha)
      have hc := cylinderMass p (triangle H a) true
      simp only [↓reduceIte] at hc
      rw [← hc]
      refine sum_le_sum fun ω _ ↦ ?_
      have iff' : triangle H a ⊆ cfgSupport ω ↔ ∀ v ∈ triangle H a, ω v = true := by
        simp [subset_iff]
      by_cases h : triangle H a ⊆ cfgSupport ω <;> simp [ha, ← iff', h]
    · simp [ha, pow_nonneg hp]
  · simp [Fintype.card_prod, pow_succ, mul_assoc]

private lemma expChord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : exp x ≤ 1 + 2 * x := by
  have h := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0) hx
    (sub_nonneg.mpr hx') (add_sub_cancel ..)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, exp_zero] at h
  nlinarith [exp_one_lt_three]

private lemma expMoment {p T : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hT : 0 < T)
    (f : Fin n → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ T) :
    (∑ ω, configWeight p ω * exp ((∑ v ∈ cfgSupport ω, f v) / T)) ≤
      exp (2 * p * (∑ v, f v) / T) := by
  let g (v : Fin n) (b : Bool) := if b then p * exp (f v / T) else 1 - p
  calc
    _ = ∑ ω : ConfigSpace (Fin n), ∏ v, g v (ω v) := by
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [cfgSupport, sum_filter, sum_div, Real.exp_sum, configWeight, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ ↦ ?_
      cases h : ω v <;> simp [edgeWeight, g, h]
    _ = ∏ v, (p * exp (f v / T) + (1 - p)) := by
      rw [← Fintype.prod_sum g]; simp [g]
    _ ≤ ∏ v, exp (2 * p * f v / T) := by
      refine Finset.prod_le_prod₀ (fun v _ ↦ add_nonneg (by positivity) (sub_nonneg.mpr hp')) ?_
      intro v _
      have h := mul_le_mul_of_nonneg_left (expChord (div_nonneg (hf v) hT.le)
        ((div_le_one hT).mpr (hf' v))) hp
      apply le_trans _ (add_one_le_exp _)
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    _ = _ := by rw [← Real.exp_sum, ← sum_div, ← mul_sum]

variable {p T N : ℝ}

private lemma highScore (hH : IsLinearTripleSystem H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hT : 0 < T) (hsmall : 2 * p * (k : ℝ) ^ 2 ≤ N / 64 * T)
    (S : Finset (Fin n)) (hS : S.card = k) :
    (∑ ω, if N * T / 32 < ∑ v ∈ cfgSupport ω, score H T S v then configWeight p ω else 0) ≤
      exp (-N / 64) := by
  let f := score H T S
  have hf (v) : 0 ≤ f v := le_min hT.le (by positivity)
  have hsum : ∑ v, f v ≤ (k : ℝ) ^ 2 := by
    rw [← hS]
    exact (sum_le_sum fun v _ ↦ min_le_right T _).trans (sum_pairs hH S)
  apply le_of_mul_le_mul_left _ (exp_pos (N / 32))
  rw [mul_sum, ← exp_add]
  refine le_trans (b := ∑ ω, configWeight p ω * exp ((∑ v ∈ cfgSupport ω, f v) / T))
    (sum_le_sum fun ω _ ↦ ?_) ?_
  · have hω := configWeight_nonneg hp hp' ω
    split
    · rename_i h
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hω
      rw [exp_le_exp, le_div_iff₀ hT]
      unfold f
      linarith only [h]
    · rw [mul_zero]
      positivity
  · refine (expMoment hp hp' hT f hf fun v ↦ min_le_left _ _).trans ?_
    rw [exp_le_exp, div_le_iff₀ hT]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hsum hp]

private def badSets (H : Finset (Finset (Fin n))) (k : ℕ) (T N : ℝ) (X : Finset (Fin n)) :=
  (univ.powersetCard k).filter fun S ↦ N * T / 32 < ∑ v ∈ X, score H T S v

private lemma sampleBad (hH : IsLinearTripleSystem H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hT : 0 < T) (hsmall : 2 * p * (k : ℝ) ^ 2 ≤ N / 64 * T) :
    ∑ ω, configWeight p ω * (badSets H k T N (cfgSupport ω)).card ≤ n ^ k * exp (-N / 64) := by
  simp only [badSets, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine (sum_le_sum fun S hS ↦ highScore hH hp hp' hT hsmall S
    (mem_powersetCard.mp hS).2).trans ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) (exp_pos _).le

private lemma thin (hH : IsLinearTripleSystem H) (hp : 0 ≤ p) (hp' : p ≤ 1) (hT : 0 < T)
    (hN : 0 < N) (hsize : n * p = N) (hk : k ≤ n)
    (hsmall : 2 * p * (k : ℝ) ^ 2 ≤ N / 64 * T)
    (hloss : (n : ℝ) ^ 3 * p ^ 6 ≤ N / 8)
    (hbad : (n : ℝ) * (n : ℝ) ^ k * exp (-N / 64) ≤ N / 8) :
    ∃ W : Finset (Fin n), N / 2 ≤ W.card ∧ Clean H W ∧
      ∀ S : Finset (Fin n), S.card ≤ k → ∑ v ∈ W, score H T S v ≤ N * T / 32 := by
  let gain (X : Finset (Fin n)) : ℝ :=
    X.card - (losses H X).card - (n : ℝ) * (badSets H k T N X).card
  have hgain : ∃ X : Finset (Fin n), N / 2 < gain X := by
    by_contra! h
    have ha := sum_le_sum (s := univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (h (cfgSupport ω)) (configWeight_nonneg hp hp' ω)
    have hb := mul_le_mul_of_nonneg_left (sampleBad hH hp hp' hT hsmall)
      (Nat.cast_nonneg (α := ℝ) n)
    simp only [gain, mul_sub, sum_sub_distrib, ← sum_mul,
      StatMech.TwoDim.sth_sum_configWeight_eq_one, one_mul, sampleSize,
      mul_left_comm (configWeight p _) (n : ℝ), ← mul_sum] at ha
    linarith only [hN, hsize, hloss, hbad, ha, hb, sampleLoss (H := H) hp hp']
  obtain ⟨X, hX⟩ := hgain
  unfold gain at hX
  have hb : badSets H k T N X = ∅ := by
    by_contra h
    have hc : (1 : ℝ) ≤ (badSets H k T N X).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hx : (X.card : ℝ) ≤ n := by exact_mod_cast card_le_univ X |>.trans (by simp : _ ≤ n)
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) hc,
      Nat.cast_nonneg (α := ℝ) (losses H X).card]
  refine ⟨X \ (losses H X).image Prod.fst, ?_, cleanAfterDeletion hH X, ?_⟩
  · have hd := card_le_card_sdiff_add_card (s := X) (t := (losses H X).image Prod.fst)
    have hi := card_image_le (s := losses H X) (f := Prod.fst)
    rw [hb, card_empty, Nat.cast_zero, mul_zero] at hX
    linarith only [hX, (by exact_mod_cast hd : (X.card : ℝ) ≤
      (X \ (losses H X).image Prod.fst).card + ((losses H X).image Prod.fst).card),
      (by exact_mod_cast hi : (((losses H X).image Prod.fst).card : ℝ) ≤ (losses H X).card)]
  · intro S hS
    obtain ⟨R, hsr, hu, hc⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by simpa)
    have hr : ∑ v ∈ X, score H T R v ≤ N * T / 32 := by
      by_contra! h
      have : R ∈ badSets H k T N X := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hu, hc⟩, h⟩
      simp [hb] at this
    refine le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ ↦ le_min hT.le (Nat.cast_nonneg _))) ?_
    exact (sum_le_sum fun v _ ↦ min_le_min le_rfl
      (Nat.cast_le.mpr (card_le_card (pairs_mono hsr)))).trans hr

/-! ### Uniform independent sets in the remaining system -/

private def independentSets (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) :=
  W.powerset.filter fun I ↦ ∀ e ∈ H, ¬e ⊆ I

private def traceAt (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (v : Fin n)
    (I : Finset (Fin n)) := I \ insert v (linkVertices H W v)

private def fiberAt (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (v : Fin n)
    (R : Finset (Fin n)) := (independentSets H W).filter fun I ↦ traceAt H W v I = R

private def absent (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (v : Fin n)
    (R : Finset (Fin n)) := (fiberAt H W v R).filter fun I ↦ v ∉ I

private def available (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (v : Fin n)
    (R : Finset (Fin n)) := pairs H v ((absent H W v R).biUnion id)

variable {v : Fin n} {R I P : Finset (Fin n)}

private lemma absent_spec (hI : I ∈ absent H W v R) :
    I ⊆ W ∧ (∀ e ∈ H, ¬e ⊆ I) ∧ traceAt H W v I = R ∧ v ∉ I := by
  obtain ⟨hI, hv⟩ := mem_filter.mp hI
  obtain ⟨hI, ht⟩ := mem_filter.mp hI
  obtain ⟨hw, hi⟩ := mem_filter.mp hI
  exact ⟨mem_powerset.mp hw, hi, ht, hv⟩

private lemma available_sub (hP : P ∈ available H W v R) : P ⊆ linkVertices H W v := by
  have hw : (absent H W v R).biUnion id ⊆ W := by
    intro x hx
    obtain ⟨J, hJ, hx⟩ := mem_biUnion.mp hx
    exact (absent_spec hJ).1 hx
  exact fun _ hx ↦ mem_biUnion.mpr ⟨P, pairs_mono hw hP, hx⟩

-- Outside the link, all the sets in the fiber agree. Thus a triple off v
-- cannot obstruct adding a pair whose two endpoints are individually available.
private lemma fillPair (hw : Clean H W) (hv : v ∈ W)
    (hP : P ∈ available H W v R) (hI : I ∈ absent H W v R) : I ∪ P ∈ absent H W v R := by
  obtain ⟨hi, hind, ht, hn⟩ := absent_spec hI
  have hp := (mem_powersetCard.mp (mem_filter.mp hP).1).1
  have hl := available_sub hP
  have hsub : I ∪ P ⊆ W := by
    refine union_subset hi fun x hx ↦ ?_
    obtain ⟨J, hJ, h⟩ := mem_biUnion.mp (hp hx)
    exact (absent_spec hJ).1 h
  have hn' : v ∉ I ∪ P := notMem_union.mpr ⟨hn, (mem_filter.mp hP).2.1⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub, ?_⟩,
    ?_⟩, hn'⟩
  · intro e he h
    have hve : v ∉ e := fun h' ↦ hn' (h h')
    obtain ⟨x, hx, hnx⟩ := not_subset.mp (hind e he)
    have hxp := (mem_union.mp (h hx)).resolve_left hnx
    obtain ⟨J, hJ, hxJ⟩ := mem_biUnion.mp (hp hxp)
    obtain ⟨_, hj, htj, _⟩ := absent_spec hJ
    apply hj e he
    intro y hy
    by_cases hyl : y ∈ linkVertices H W v
    · have heq := card_le_one.mp (hw v hv e he (h.trans hsub) hve)
        y (mem_inter.mpr ⟨hy, hyl⟩) x (mem_inter.mpr ⟨hx, hl hxp⟩)
      exact heq.symm ▸ (show x ∈ J from hxJ)
    · have hyI := (mem_union.mp (h hy)).resolve_right fun hyp ↦ hyl (hl hyp)
      have htr : y ∈ traceAt H W v I := mem_sdiff.mpr
        ⟨hyI, fun h' ↦ (mem_insert.mp h').elim (fun heq ↦ hn (heq ▸ hyI)) hyl⟩
      rw [ht, ← htj] at htr
      exact (mem_sdiff.mp htr).1
  · rw [← ht]
    ext x
    simp only [traceAt]
    have : x ∈ P → x ∈ linkVertices H W v := fun h ↦ hl h
    grind

private lemma sub_available (hI : I ∈ absent H W v R) : pairs H v I ⊆ available H W v R :=
  pairs_mono fun _ h ↦ mem_biUnion.mpr ⟨I, hI, h⟩

private lemma insertVertex (hH : IsLinearTripleSystem H) (hv : v ∈ W)
    (hI : I ∈ absent H W v R) :
    insert v (I \ (available H W v R).biUnion id) ∈ fiberAt H W v R := by
  let D := (available H W v R).biUnion id
  obtain ⟨hi, hind, ht, hn⟩ := absent_spec hI
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hv (sdiff_subset.trans hi)), ?_⟩, ?_⟩
  · intro e he h
    have hve : v ∈ e := by
      by_contra hn'
      apply hind e he
      intro x hx
      exact (mem_sdiff.mp ((mem_insert.mp (h hx)).resolve_left
        (fun heq ↦ hn' (heq ▸ hx)))).1
    have hs : e.erase v ⊆ I \ D := fun x hx ↦
      (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have hc : (e.erase v).card = 2 := by rw [card_erase_of_mem hve, hH.1 e he]
    have hp : e.erase v ∈ pairs H v I := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩, notMem_erase _ _,
        by rwa [insert_erase hve]⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (e.erase v).card by omega)
    exact (mem_sdiff.mp (hs hx)).2 (mem_biUnion.mpr ⟨_, sub_available hI hp, hx⟩)
  · have hd : D ⊆ linkVertices H W v := by
      intro x hx
      obtain ⟨P, hP, hx⟩ := mem_biUnion.mp hx
      exact available_sub hP hx
    refine Eq.trans ?_ ht
    ext x
    have : x ∈ (available H W v R).biUnion id → x ∈ linkVertices H W v := fun h ↦ hd h
    simp only [traceAt]
    grind

-- Record the original bits on Q alongside the modified set. This bounds the
-- multiplicity of either of the preceding maps without enumerating the fiber.
private lemma modifyBound {A B : Finset (Finset (Fin n))} (Q : Finset (Fin n))
    (f : Finset (Fin n) → Finset (Fin n)) (hf : ∀ I ∈ A, f I ∈ B)
    (hoff : ∀ I, f I \ Q = I \ Q) : (A.card : ℝ) ≤ (B.card : ℝ) * 2 ^ Q.card := by
  have hc : A.card ≤ (B ×ˢ Q.powerset).card := by
    refine card_le_card_of_injOn (fun I ↦ (f I, I ∩ Q)) ?_ ?_
    · exact fun I hI ↦ mem_product.mpr ⟨hf I hI, mem_powerset.mpr inter_subset_right⟩
    · intro I _ J _ h
      obtain ⟨he, hi⟩ := Prod.mk.inj h
      rw [← sdiff_union_inter I Q, ← sdiff_union_inter J Q, hi, ← hoff, ← hoff J, he]
  rw [card_product, card_powerset] at hc
  exact_mod_cast hc

private lemma fewPairs (hH : IsLinearTripleSystem H) (hv : v ∈ W)
    (ht : ((available H W v R).card : ℝ) < T) :
    ((absent H W v R).card : ℝ) ≤ ((fiberAt H W v R).filter (v ∈ ·)).card *
      (2 * exp (2 * T)) := by
  let D := (available H W v R).biUnion id
  have hd : D.card ≤ (available H W v R).card * 2 := by
    exact card_biUnion_le_card_mul _ id 2 fun P hP ↦
      (mem_powersetCard.mp (mem_filter.mp hP).1).2.le
  refine le_trans (modifyBound (B := (fiberAt H W v R).filter (v ∈ ·)) (insert v D)
    (fun I ↦ insert v (I \ D))
    (fun I hI ↦ mem_filter.mpr ⟨insertVertex hH hv hI, mem_insert_self ..⟩) ?_) ?_
  · intro I
    ext x
    grind
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ (2 : ℝ) ^ (D.card + 1) := pow_le_pow_right₀ (by norm_num) (card_insert_le ..)
      _ = 2 * (2 : ℝ) ^ D.card := by rw [pow_succ, mul_comm]
      _ ≤ 2 * exp (2 * T) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine le_trans (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le D.card) ?_
        rw [← Real.exp_nat_mul, exp_le_exp]
        linarith [show (D.card : ℝ) ≤ (available H W v R).card * (2 : ℝ) by exact_mod_cast hd]

private lemma manyPairs (hw : Clean H W) (hv : v ∈ W) (hT : 0 < T)
    (ht : T ≤ ((available H W v R).card : ℝ)) :
    ((absent H W v R).card : ℝ) * T / 4 ≤ ∑ I ∈ absent H W v R, score H T I v := by
  let A := absent H W v R
  let B := available H W v R
  have hp (P) (hP : P ∈ B) : (A.card : ℝ) ≤
      (∑ I ∈ A, if P ∈ pairs H v I then (1 : ℝ) else 0) * 4 := by
    have hc := (mem_powersetCard.mp (mem_filter.mp hP).1).2
    rw [sum_boole, show (4 : ℝ) = 2 ^ P.card by rw [hc]; norm_num]
    apply modifyBound P (fun I ↦ I ∪ P)
    · intro I hI
      exact mem_filter.mpr ⟨fillPair hw hv hP hI, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_union_right, hc⟩, (mem_filter.mp hP).2⟩⟩
    · intro I
      exact sup_sdiff_right_self
  have hs := sum_le_sum hp
  rw [sum_const, nsmul_eq_mul, ← sum_mul, sum_comm] at hs
  have he (I) (hi : I ∈ A) : (∑ P ∈ B, if P ∈ pairs H v I then (1 : ℝ) else 0) =
      ((pairs H v I).card : ℝ) := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub_available hi)]
  rw [sum_congr rfl he] at hs
  have hcap (I) (hi : I ∈ A) : T * ((pairs H v I).card : ℝ) ≤ B.card * score H T I v := by
    have hc : ((pairs H v I).card : ℝ) ≤ B.card := by
      exact_mod_cast card_le_card (sub_available hi)
    unfold score
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min (by rw [mul_comm]; gcongr) (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  have hsum := sum_le_sum hcap
  rw [← mul_sum, ← mul_sum] at hsum
  apply le_of_mul_le_mul_left _ (hT.trans_le ht)
  change (B.card : ℝ) * (A.card * T / 4) ≤ B.card * ∑ I ∈ A, score H T I v
  linarith only [hsum, mul_le_mul_of_nonneg_right hs hT.le]

private lemma vertexScore (hH : IsLinearTripleSystem H) (hw : Clean H W)
    (hv : v ∈ W) (hT : 0 < T) :
    (independentSets H W).card * T / 8 ≤ ∑ I ∈ independentSets H W,
      ((if v ∈ I then exp (3 * T) else 0) + score H T I v) := by
  let F := independentSets H W
  let f (I : Finset (Fin n)) := (if v ∈ I then exp (3 * T) else 0) + score H T I v
  have hnonneg (I) : 0 ≤ score H T I v := le_min hT.le (Nat.cast_nonneg _)
  have hf (R : Finset (Fin n)) : (fiberAt H W v R).card * T / 8 ≤
      ∑ I ∈ fiberAt H W v R, f I := by
    let G := fiberAt H W v R
    let A := absent H W v R
    let D := G.filter (v ∈ ·)
    have hcard : (D.card : ℝ) + A.card = G.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := G) (fun I ↦ v ∈ I)
    have hscore : (D.card : ℝ) * exp (3 * T) + ∑ I ∈ A, score H T I v ≤ ∑ I ∈ G, f I := by
      unfold f
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun I _ _ ↦ hnonneg I)
    apply le_trans _ hscore
    change (G.card : ℝ) * T / 8 ≤ _
    rw [← hcard]
    have ht : T ≤ exp T := by linarith [add_one_le_exp T]
    have ht' : T ≤ exp (3 * T) := ht.trans (exp_le_exp.mpr (by linarith))
    by_cases hb : ((available H W v R).card : ℝ) < T
    · have ha : (A.card : ℝ) ≤ D.card * (2 * exp (2 * T)) := fewPairs hH hv hb
      have he : exp (2 * T) * T ≤ exp (3 * T) := by
        simpa only [← exp_add, show 2 * T + T = 3 * T by ring] using
          mul_le_mul_of_nonneg_left ht (exp_pos (2 * T)).le
      have hz : 0 ≤ ∑ I ∈ A, score H T I v := sum_nonneg fun I _ ↦ hnonneg I
      linarith only [hz, mul_le_mul_of_nonneg_right ha hT.le,
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D.card),
        mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) D.card),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) (exp_pos (3 * T)).le]
    · have ha : (A.card : ℝ) * T / 4 ≤ ∑ I ∈ A, score H T I v :=
        manyPairs hw hv hT (le_of_not_gt hb)
      linarith only [ha, mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) hT.le,
        mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) D.card),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) hT.le]
  have hall := sum_le_sum (s := univ) fun R _ ↦ hf R
  unfold fiberAt at hall
  rw [sum_fiberwise, ← sum_div, ← sum_mul] at hall
  have hc : ∑ R, ((F.filter fun I ↦ traceAt H W v I = R).card : ℝ) = F.card := by
    simpa using sum_fiberwise F (traceAt H W v) (fun _ ↦ (1 : ℝ))
  exact (show (F.card : ℝ) * T / 8 ≤ ∑ I ∈ F, f I by rwa [hc] at hall)

private lemma independentOfScore (hH : IsLinearTripleSystem H) (hw : Clean H W)
    (hT : 0 < T) (hsize : N / 2 ≤ W.card)
    (hcap : ∀ S : Finset (Fin n), S.card ≤ k → ∑ v ∈ W, score H T S v ≤ N * T / 32)
    (hcost : k * exp (3 * T) < N * T / 32) :
    ∃ I : Finset (Fin n), k ≤ I.card ∧ ∀ e ∈ H, ¬e ⊆ I := by
  let F := independentSets H W
  have hn : (∅ : Finset (Fin n)) ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun e he hem ↦ ?_⟩
    have := card_le_card hem
    simp [hH.1 e he] at this
  have hf : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hn⟩
  by_contra! h
  have hsum := sum_le_sum (s := W) fun v hv ↦ vertexScore hH hw hv hT
  rw [sum_const, nsmul_eq_mul, sum_comm] at hsum
  have hb (I) (hI : I ∈ F) : (∑ v ∈ W, ((if v ∈ I then exp (3 * T) else 0) +
      score H T I v)) ≤ k * exp (3 * T) + N * T / 32 := by
    obtain ⟨hsub, hi⟩ := mem_filter.mp hI
    have hc : I.card ≤ k := le_of_not_gt fun hlt ↦ by
      obtain ⟨e, he, hs⟩ := h I hlt.le
      exact hi e he hs
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hsub), sum_const,
      nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (exp_pos _).le) (hcap I hc)
  have hs := hsum.trans (sum_le_sum hb)
  rw [sum_const, nsmul_eq_mul] at hs
  change (W.card : ℝ) * (F.card * T / 8) ≤ F.card * _ at hs
  have ht := mul_le_mul_of_nonneg_right hsize (show 0 ≤ (F.card : ℝ) * T / 8 by positivity)
  linarith only [ht, hs, mul_lt_mul_of_pos_left hcost hf]

/-! ### Choosing the parameters -/

-- Write n = exp (100 T). The expected sample size exp (54 T) dominates the
-- logarithm of the number of k-sets, while the expected loss is at most exp (24 T).
private lemma lowerNumerics (hH : IsLinearTripleSystem H) (hn : 0 < (n : ℝ))
    (hT : 400 ≤ T) (hlog : log n = 100 * T)
    (hk : (k : ℝ) ≤ √((n : ℝ) * log n) / 1000) :
    ∃ I : Finset (Fin n), k ≤ I.card ∧ ∀ e ∈ H, ¬e ⊆ I := by
  let p := exp (-46 * T)
  let N := exp (54 * T)
  have hp : 0 ≤ p := (exp_pos _).le
  have hp' : p ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hN : 0 < N := exp_pos _
  have ht : 0 < T := by linarith
  have hn' : (n : ℝ) = exp (100 * T) := by rw [← hlog, exp_log hn]
  have hsize : (n : ℝ) * p = N := by
    unfold p N
    rw [hn', ← exp_add]; congr 1; ring
  have hl : log n ≤ exp T := by
    have h := add_one_le_exp (T / 2)
    have h' := pow_le_pow_left₀ (by linarith : 0 ≤ T / 2 + 1) h 2
    rw [sq (exp _), ← exp_add, add_halves] at h'
    nlinarith
  have hs : √((n : ℝ) * log n) ≤ exp (51 * T) := by
    rw [sqrt_le_iff, sq, ← exp_add]
    constructor
    · positivity
    · refine (mul_le_mul_of_nonneg_left hl hn.le).trans ?_
      rw [hn', ← exp_add, exp_le_exp]
      linarith
  have hkn : k ≤ n := by
    have hk' : (k : ℝ) ≤ n := by
      rw [hn']
      exact le_trans (by linarith : (k : ℝ) ≤ exp (51 * T)) (exp_le_exp.mpr (by linarith))
    exact_mod_cast hk'
  have hsmall : 2 * p * (k : ℝ) ^ 2 ≤ N / 64 * T := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk 2
    rw [div_pow, Real.sq_sqrt (mul_nonneg hn.le (by linarith)), hlog] at hsq
    rw [← hsize]
    linarith only [mul_le_mul_of_nonneg_left hsq hp, mul_nonneg (mul_nonneg hn.le hp) ht.le]
  have hloss : (n : ℝ) ^ 3 * p ^ 6 ≤ N / 8 := by
    unfold p N
    rw [hn', ← Real.exp_nat_mul, ← Real.exp_nat_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    norm_num
    refine (mul_le_mul_of_nonneg_left
      (show (8 : ℝ) ≤ exp (30 * T) by linarith [add_one_le_exp (30 * T)]) (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  have hbad : (n : ℝ) * (n : ℝ) ^ k * exp (-N / 64) ≤ N / 8 := by
    have h0 : ((k : ℝ) + 1) * log n ≤ N / 64 := by
      have hk' : (k : ℝ) + 1 ≤ exp (51 * T) := by linarith [add_one_le_exp (51 * T)]
      apply le_trans (mul_le_mul hk' hl (by linarith) (exp_pos _).le)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
      refine (mul_le_mul_of_nonneg_left
        (show (64 : ℝ) ≤ exp (2 * T) by linarith [add_one_le_exp (2 * T)]) (by positivity)).trans ?_
      unfold N
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith
    calc
      _ = exp (((k : ℝ) + 1) * log n + -N / 64) := by
        rw [exp_add, add_mul, one_mul, exp_add, Real.exp_nat_mul, exp_log hn, mul_comm _ (_ ^ k)]
      _ ≤ 1 := exp_le_one_iff.mpr (by linarith)
      _ ≤ _ := by unfold N; linarith [add_one_le_exp (54 * T)]
  have hcost : k * exp (3 * T) < N * T / 32 := by
    have he : exp (51 * T) * exp (3 * T) = N := by
      unfold N
      rw [← exp_add]; congr 1; ring
    have h := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ exp (51 * T) by linarith)
      (exp_pos (3 * T)).le
    rw [he] at h
    nlinarith
  obtain ⟨W, hw, hc, hb⟩ := thin hH hp hp' ht hN hsize hkn hsmall hloss hbad
  exact independentOfScore hH hc ht hw hb hcost

private lemma zeroQualifies (n : ℕ) : ∀ H : Finset (Finset (Fin n)), IsLinearTripleSystem H →
    ∃ I : Finset (Fin n), 0 ≤ I.card ∧ ∀ e ∈ H, ¬e ⊆ I := by
  intro H hH
  refine ⟨∅, Nat.zero_le _, fun e he hs ↦ ?_⟩
  have := card_le_card hs
  simp [hH.1 e he] at this

private lemma bounds (hn : 800 ≤ (n : ℝ)) (hl : 40000 ≤ log n) :
    (linearTripleIndependence n : ℝ) ≤ 101 * √((n : ℝ) * log n) ∧
      √((n : ℝ) * log n) ≤ 2000 * (linearTripleIndependence n : ℝ) := by
  let x := √((n : ℝ) * log n)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 2000 ≤ x := by
    have hs : x ^ 2 = n * log n := Real.sq_sqrt (by nlinarith)
    have h0 : 0 ≤ x := sqrt_nonneg _
    nlinarith
  have hu : linearTripleIndependence n ≤ ⌈100 * x⌉₊ := by
    have hk := Nat.le_ceil (100 * x)
    have hk' : 6 ≤ ⌈100 * x⌉₊ := by
      exact_mod_cast (by linarith : (6 : ℝ) ≤ ⌈100 * x⌉₊)
    obtain ⟨H, hH, h⟩ := upperNumerics hn (by linarith) hk' hk
    refine csSup_le ⟨0, zeroQualifies n⟩ fun m hm ↦ ?_
    obtain ⟨I, hi, hind⟩ := hm H hH
    by_contra! hlt
    obtain ⟨e, he, hs⟩ := h I (hlt.le.trans hi)
    exact hind e he hs
  have hd : ⌊x / 1000⌋₊ ≤ linearTripleIndependence n := by
    apply le_csSup
    · refine ⟨n, fun m hm ↦ ?_⟩
      obtain ⟨I, hi, _⟩ := hm ∅ (by simp [IsLinearTripleSystem])
      exact hi.trans (by simpa using card_le_univ I)
    · exact fun H hH ↦ lowerNumerics hH hn0 (T := log n / 100) (by linarith)
        (by ring) (Nat.floor_le (by positivity))
  constructor
  · have hu' : (linearTripleIndependence n : ℝ) ≤ ⌈100 * x⌉₊ := by exact_mod_cast hu
    change _ ≤ 101 * x
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * x by linarith)]
  · have hd' : (⌊x / 1000⌋₊ : ℝ) ≤ linearTripleIndependence n := by exact_mod_cast hd
    change x ≤ _
    linarith [Nat.lt_floor_add_one (x / 1000)]

end

/--
**Phelps–Rödl theorem on independence in linear triple systems.** For $n \in \mathbb{N}$ let
$f(n)$ be the largest $m$ such that every linear triple system on $\{0, \dots, n-1\}$ (a family
of $3$-element sets, any two distinct ones sharing at most one element) has an independent set of
at least $m$ vertices, that is, a set of at least $m$ vertices containing no triple of the system.
Then $f(n) = \Theta(\sqrt{n \log n})$ as $n \to \infty$: there are constants $c, C > 0$ such that
$c \sqrt{n \log n} \le f(n) \le C \sqrt{n \log n}$ for all sufficiently large $n$.

Erdős had shown $n^{1/2} \ll f(n) \ll n^{2/3}$.

Source: T. F. Bloom, Erdős Problems, Problem #1024,
https://www.erdosproblems.com/1024 (status SOLVED); resolution: K. T. Phelps and V. Rödl, Steiner
triple systems with minimum independence number, Ars Combin. (1986), 167-172, f(n) ≍ (n log n)^{1/2}
(erdosproblems.com/1024), https://www.erdosproblems.com/1024.
-/
public theorem linearTripleIndependenceAsymp_holds : linearTripleIndependenceAsymp := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 800)
  have h' := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 40000)
  constructor
  · refine Asymptotics.IsBigO.of_bound 101 ?_
    filter_upwards [h, h'] with n hn hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (sqrt_nonneg _)] using (bounds hn hl).1
  · refine Asymptotics.IsBigO.of_bound 2000 ?_
    filter_upwards [h, h'] with n hn hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (sqrt_nonneg _)] using (bounds hn hl).2

end MathlibExt.Combinatorics.LinearTripleSystemIndependenceErdosProblem1024Wanted
