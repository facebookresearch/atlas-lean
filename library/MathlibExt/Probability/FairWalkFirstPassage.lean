/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SimpleRandomWalkMaximum
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import MathlibExt.Probability.BertrandBallot
import MathlibExt.Combinatorics.Enumerative.CatalanGeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# First visits to positive levels by the symmetric simple random walk

Reversing the increments through a fixed time turns a first visit into the strict ballot
event. The distribution at level one then has Catalan coefficients.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter
open ProbabilityTheory.SimpleRandomWalkMaximum (walkPosition)
open scoped ENNReal Topology

namespace ProbabilityTheory.SimpleWalkFirstPassage

variable {Ω : Type*}
private abbrev step (b : Bool) : ℤ := if b then 1 else -1
private abbrev pos (X : ℕ → Ω → Bool) := walkPosition (fun i ω ↦ step (X i ω))
private noncomputable abbrev hit (X : ℕ → Ω → Bool) (a : ℤ) := hittingAfter (pos X) {a} 0

private lemma hit_iff (X : ℕ → Ω → Bool) {a : ℤ} (ha : 0 < a) (m : ℕ) (ω : Ω) :
    hit X a ω = (m : WithTop ℕ) ↔ pos X m ω = a ∧ ∀ j < m, pos X j ω < a := by
  constructor
  · intro h
    have hfin : hit X a ω ≠ ⊤ := h ▸ WithTop.coe_ne_top
    have he := hittingAfter_mem_set_of_ne_top hfin
    change pos X (hit X a ω).untopA ω = a at he
    rw [h] at he
    refine ⟨he, ?_⟩
    intro j hj
    induction j with
    | zero => simpa [walkPosition] using ha
    | succ j ih =>
      have hprev := ih (by omega)
      have hne := notMem_of_lt_hittingAfter (u := pos X) (s := ({a} : Set ℤ)) (ω := ω) (n := 0)
        (k := j + 1) (show (↑(j + 1) : WithTop ℕ) < hit X a ω from h ▸ WithTop.coe_lt_coe.2 hj)
        (by omega)
      change pos X (j + 1) ω ≠ a at hne
      have hs : pos X (j + 1) ω = pos X j ω + step (X j ω) := Finset.sum_range_succ ..
      cases X j ω <;> simp_all [step] <;> omega
  · rintro ⟨he, hprev⟩
    have hle := hittingAfter_le_of_mem (u := pos X) (s := ({a} : Set ℤ)) (ω := ω) (Nat.zero_le m) he
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (hle.trans_lt (WithTop.coe_lt_top m)).ne
    have hval := hittingAfter_mem_set_of_ne_top (hle.trans_lt (WithTop.coe_lt_top m)).ne
    change pos X (hit X a ω).untopA ω = a at hval
    change (j : WithTop ℕ) = hit X a ω at hj
    change hit X a ω < _ at hlt
    rw [← hj] at hval hlt
    exact (hprev j (WithTop.coe_lt_coe.1 hlt)).ne hval

private def word (X : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) (i : Fin m) := X i.rev ω

private lemma suffix_sum (X : ℕ → Ω → Bool) {m : ℕ} (k : Fin m) (ω : Ω) :
    (∑ i : Fin m, if i ≤ k then step (word X m ω i) else 0) = pos X m ω - pos X k.rev ω := by
  let f (j : Fin m) := if k.rev ≤ j then step (X j ω) else 0
  calc _ = ∑ i : Fin m, f (Fin.revPerm i) := by
             apply sum_congr rfl; intro i _; simp only [f, Fin.revPerm_apply, word, Fin.rev_le_rev]
       _ = ∑ i : Fin m, f i := Equiv.sum_comp Fin.revPerm _
       _ = _ := by
         unfold pos walkPosition; rw [sum_range_sub_sum_range k.rev.isLt.le, sum_filter, sum_range]
         rfl

private lemma signed_counts {m : ℕ} (v : Fin m → Bool) (p : Fin m → Prop) [DecidablePred p] :
    (∑ i, if p i then step (v i) else 0) =
      ((univ.filter (fun i ↦ p i ∧ v i = true)).card : ℤ) -
      ((univ.filter (fun i ↦ p i ∧ v i = false)).card : ℤ) := by
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; by_cases h : p i <;> cases v i <;> simp [step, h]

private def good (p q : ℕ) := univ.filter (fun v : Fin (p + q) → Bool ↦
    (univ.filter (fun i ↦ v i = true)).card = p ∧ ∀ k : Fin (p + q),
    (univ.filter (fun i ↦ i ≤ k ∧ v i = true)).card >
        (univ.filter (fun i ↦ i ≤ k ∧ v i = false)).card)

private lemma event_word (X : ℕ → Ω → Bool) {p q : ℕ} (hpq : q < p) (ω : Ω) :
    hit X ((p : ℤ) - q) ω = ((p + q : ℕ) : WithTop ℕ) ↔ word X (p + q) ω ∈ good p q := by
  let m := p + q
  let v := word X m ω
  have htotal := signed_counts v (fun _ ↦ True)
  simp only [ite_true, true_and] at htotal
  have hre : (∑ i, step (v i)) = pos X m ω :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ step (X i ω))).trans
      (Fin.sum_univ_eq_sum_range (fun i ↦ step (X i ω)) m)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i ↦ v i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsum
  have htop : pos X m ω = (p : ℤ) - q ↔ (univ.filter (fun i ↦ v i = true)).card = p := by
    rw [← hre, htotal]
    change (univ.filter (fun i ↦ v i = true)).card +
      (univ.filter (fun i ↦ v i = false)).card = p + q at hsum
    omega
  have hpre (k : Fin m) := (signed_counts v (fun i ↦ i ≤ k)).symm.trans (suffix_sum X k ω)
  rw [hit_iff X (by omega), good, mem_filter]; simp only [Finset.mem_univ, true_and]
  change (_ ∧ _) ↔ _ ∧ _
  constructor
  · rintro ⟨he, h⟩; refine ⟨htop.1 he, fun k ↦ ?_⟩
    have hh := hpre k; have hlt := h _ k.rev.isLt
    change pos X m ω = _ at he
    change pos X k.rev ω < (p : ℤ) - q at hlt
    change (univ.filter (fun i ↦ i ≤ k ∧ v i = false)).card <
      (univ.filter (fun i ↦ i ≤ k ∧ v i = true)).card
    rw [he] at hh
    exact_mod_cast sub_pos.1 (hh.symm ▸ sub_pos.2 hlt)
  · rintro ⟨hn, hh⟩; have he := htop.2 hn
    refine ⟨he, fun j hj ↦ ?_⟩
    let k : Fin m := ⟨j, hj⟩
    have hs := hpre k.rev
    simp only [Fin.rev_rev] at hs
    have hlt := hh k.rev
    change (univ.filter (fun i ↦ i ≤ k.rev ∧ v i = false)).card <
      (univ.filter (fun i ↦ i ≤ k.rev ∧ v i = true)).card at hlt
    change pos X k ω < _; omega

private lemma good_count {p q : ℕ} (hpq : q < p) :
    (good p q).card * (p + q) = (p - q) * (p + q).choose q := by
  rcases q with _ | q
  · have he : good p 0 = {fun _ ↦ true} := by
      ext v; simp only [good, mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext i
        exact card_filter_eq_iff.1 (by simpa using h.1) i (Finset.mem_univ i)
      · rintro rfl; constructor
        · simp
        · intro k; simp only [and_true, Bool.true_eq_false, and_false, filter_false,
            Finset.card_empty, gt_iff_lt, Finset.card_pos]
          exact ⟨k, mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
    simp [he]
  · exact MetaMathlibExt.bertrand_ballot p (q + 1) (by omega) hpq

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}

private lemma word_prob (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false half) P) {m : ℕ} (v : Fin m → Bool) :
    P.real (word X m ⁻¹' {v}) = (1 / 2 : ℝ) ^ m := by
  have hrev : Function.Injective (fun i : Fin m ↦ i.rev.val) :=
    Fin.val_injective.comp Fin.rev_injective
  have hM : Measurable (word X m) := measurable_pi_iff.2 fun i ↦ hm _
  have hmap := (hi.precomp hrev).map_fun_eq_pi_map (fun i ↦ (hm _).aemeasurable)
  rw [measureReal_def, ← Measure.map_apply hM (measurableSet_singleton v)]
  change (P.map (fun ω (i : Fin m) ↦ X i.rev.val ω) {v}).toReal = _
  rw [hmap, Measure.pi_singleton]; simp_rw [(hl _).map_eq]
  have hfair (b : Bool) : (bernoulliMeasure true false half).real {b} = 1 / 2 := by
    cases b <;> norm_num [bernoulliMeasure_real_apply, half]
  simp only [ENNReal.toReal_prod, ← measureReal_def, hfair, prod_const, card_univ, Fintype.card_fin]

/-- **First-passage ballot law for a fair simple random walk.** For $p>q\ge0$, the probability
that the first visit to $p-q$ occurs at time $p+q$ is
$\frac{p-q}{p+q}\binom{p+q}{q}2^{-(p+q)}$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.9, Theorem 4.9.2, pp. 263–264](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=271),
for the strict ballot count. The first-passage form at every positive level, obtained by
reversing the increments, is not stated in the source and is proved here. -/
public theorem firstPassage_ballot (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) P)
    {p q : ℕ} (hpq : q < p) :
    let S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
    P.real {ω | hittingAfter S {((p : ℤ) - q)} 0 ω = ((p + q : ℕ) : WithTop ℕ)} =
      ((p : ℝ) - q) / (p + q) * (p + q).choose q * (1 / 2 : ℝ) ^ (p + q) := by
  intro S
  have he : {ω | hit X ((p : ℤ) - q) ω = ((p + q : ℕ) : WithTop ℕ)} =
      word X (p + q) ⁻¹' ↑(good p q) := Set.ext (event_word X hpq)
  change P.real {ω | hit X _ ω = _} = _
  have hw : Measurable (word X (p + q)) := measurable_pi_iff.2 fun i ↦ hm _
  rw [he, ← sum_measureReal_preimage_singleton (μ := P) (f := word X (p + q)) (good p q)
    (fun v _ ↦ hw (measurableSet_singleton v))]
  simp only [word_prob hm hi hl, sum_const, nsmul_eq_mul]
  congr 1
  have hc : ((good p q).card : ℝ) * (p + q) = ((p : ℝ) - q) * (p + q).choose q := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (good_count hpq)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpq.le] using h
  have hpos : 0 < (p : ℝ) + q := by exact_mod_cast (show 0 < p + q by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']; exact hc

private lemma odd_mass (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false half) P) (n : ℕ) :
    P.real {ω | hit X 1 ω = ((2 * n + 1 : ℕ) : WithTop ℕ)} = (catalan n : ℝ) / 2 ^ (2 * n + 1) := by
  have h := firstPassage_ballot hm hi hl (p := n + 1) (q := n) (by omega)
  have hN : n + 1 + n = 2 * n + 1 := by omega
  have hc := Nat.add_one_mul_choose_eq (2 * n) n
  rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hc
  have he : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    simpa [show 2 * n + 1 - n = n + 1 by omega] using Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
  rw [he] at hc
  have hnat : (2 * n + 1) * catalan n = (2 * n + 1).choose n := by nlinarith [hc]
  simp only [Nat.cast_add, Nat.cast_one, hN] at h
  convert h using 1
  · simp [hit, show ((n : ℤ) + 1 - n) = 1 by ring]
  · rw [← hnat]; push_cast; rw [div_pow]; field_simp; ring

omit [MeasurableSpace Ω] in
private lemma finite_odd (X : ℕ → Ω → Bool) (ω : Ω) :
    hit X 1 ω < ⊤ ↔ ∃ n : ℕ, hit X 1 ω = ((2 * n + 1 : ℕ) : WithTop ℕ) := by
  constructor
  · intro h; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h.ne
    have he := ((hit_iff X (by decide : (0 : ℤ) < 1) m ω).1 hm.symm).1
    have hpos (k) : pos X k ω = 2 * ((∑ i ∈ range k, (X i ω).toNat : ℕ) : ℤ) - k := by
      induction k with
      | zero => simp [walkPosition]
      | succ k ih =>
        rw [show pos X (k + 1) ω = pos X k ω + step (X k ω) from sum_range_succ ..,
          ih, sum_range_succ, Nat.cast_add, Nat.cast_add_one]
        cases X k ω <;> simp [step] <;> ring
    rw [hpos] at he
    exact ⟨m / 2, hm.symm.trans (congrArg (fun j : ℕ ↦ (j : WithTop ℕ)) (by omega))⟩
  · rintro ⟨n, h⟩; rw [h]; exact WithTop.coe_lt_top _

private noncomputable def discount (s : ℝ) : WithTop ℕ → ℝ :=
  WithTop.recTopCoe (C := fun _ : WithTop ℕ ↦ ℝ) 0 (fun n ↦ s ^ n)

private lemma discount_coe (s : ℝ) (n : ℕ) : discount s (n : WithTop ℕ) = s ^ n := rfl

private lemma discount_top (s : ℝ) : discount s ⊤ = 0 := rfl

private lemma pgf_aux (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false half) P) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    let T := hit X 1
    let F (ω : Ω) := discount s (T ω)
    (∫ ω, F ω ∂P) = (1 - Real.sqrt (1 - s ^ 2)) / s ∧ (∫ ω, F ω ∂P) ≤ P.real {ω | T ω < ⊤} := by
  classical
  intro T F
  let A (n : ℕ) := {ω | T ω = ((2 * n + 1 : ℕ) : WithTop ℕ)}
  let E := {ω | T ω < ⊤}
  have hstop : IsStoppingTime (Filtration.natural X (fun i ↦ (hm i).stronglyMeasurable)) T := by
    apply Adapted.isStoppingTime_hittingAfter _ (measurableSet_singleton (1 : ℤ))
    intro n
    refine Finset.measurable_fun_sum _ fun i him ↦ (measurable_of_finite step).comp ?_
    have h := (Filtration.stronglyAdapted_natural (fun i ↦ (hm i).stronglyMeasurable)) i
    exact h.measurable.mono
      ((Filtration.natural X (fun i ↦ (hm i).stronglyMeasurable)).mono (mem_range.1 him).le) le_rfl
  have hA (n) : MeasurableSet (A n) := hstop.measurable' (measurableSet_singleton _)
  have hdis : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j h; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ h ?_
    have he : ((2 * i + 1 : ℕ) : WithTop ℕ) = ((2 * j + 1 : ℕ) : WithTop ℕ) := h₁.symm.trans h₂
    have he' : 2 * i + 1 = 2 * j + 1 := WithTop.coe_inj.1 he
    omega
  have hE : E = ⋃ n, A n := by ext ω; simpa [E, A, T] using finite_odd X ω
  have hEm : MeasurableSet E := hE ▸ MeasurableSet.iUnion hA
  have hFm : Measurable F := (measurable_of_countable (discount s)).comp hstop.measurable'
  have hFb (ω) : |F ω| ≤ 1 := by
    dsimp only [F]; cases T ω with
    | top => norm_num [discount_top]
    | coe n =>
      change |s ^ n| ≤ 1
      rw [abs_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_le_one₀ hs.1.le hs.2.le
  have hFi : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ hFb)
  have heq : (∫ ω, F ω ∂P) = ∫ ω in E, F ω ∂P := by
    rw [← integral_indicator hEm]; apply integral_congr_ae; apply ae_of_all; intro ω
    by_cases h : ω ∈ E
    · simp [Set.indicator_of_mem, h]
    · rw [Set.indicator_of_notMem h]; change ¬ T ω < ⊤ at h; change discount s (T ω) = 0
      rw [eq_top_iff.2 (not_lt.1 h)]; rfl
  refine ⟨?_, ?_⟩
  · rw [heq, hE, integral_iUnion hA hdis hFi.integrableOn]
    have hterm (n) : (∫ ω in A n, F ω ∂P) = (s / 2) * ((catalan n : ℝ) * (s ^ 2 / 4) ^ n) := by
      rw [setIntegral_congr_fun (hA n) (g := fun _ ↦ s ^ (2 * n + 1)) (by
        intro ω hω; change discount s (T ω) = s ^ (2 * n + 1)
        rw [show T ω = ((2 * n + 1 : ℕ) : WithTop ℕ) from hω, discount_coe]),
        setIntegral_const, smul_eq_mul]
      rw [show P.real (A n) = _ from odd_mass hm hi hl n]
      rw [pow_succ, pow_succ, pow_mul, pow_mul, div_pow]
      ring
    simp_rw [hterm]; rw [tsum_mul_left]
    have harg : |s ^ 2 / 4| < 1 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [(sq_lt_one_iff_abs_lt_one s).2 (by simpa [abs_of_pos hs.1] using hs.2)]
    rw [MetaMathlibExt.CatalanGeneratingFunction.catalan_generating_function_sqrt _ harg
      (div_ne_zero (pow_ne_zero 2 hs.1.ne') (by norm_num))]
    rw [show 4 * (s ^ 2 / 4) = s ^ 2 by ring]; field_simp [hs.1.ne']; ring
  · rw [heq]
    calc _ ≤ ∫ _ω in E, (1 : ℝ) ∂P := setIntegral_mono_on hFi.integrableOn
            integrableOn_const hEm (fun ω _ ↦ (le_abs_self _).trans (hFb ω))
         _ = _ := by simp [E]

/-- **First-passage law and generating function at level one.** For a fair simple random walk
from zero, the first hitting time $T$ of $1$ is almost surely finite and odd. Its mass at
$2n+1$ is $C_n/2^{2n+1}$, where $C_n=\binom{2n}{n}/(n+1)$, and for $0<s<1$ its probability
generating function is $E[s^T]=(1-\sqrt{1-s^2})/s$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§4.8.1, Theorem 4.8.8, (4.8.1), pp. 258–259](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=266),
with the mass reindexed from $2n-1$ to $2n+1$. -/
public theorem firstPassage_one_law (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) P) :
    let S := walkPosition (fun i ω ↦ if X i ω then 1 else -1)
    let T := hittingAfter S {1} 0
    (∀ᵐ ω ∂P, ∃ n : ℕ, T ω = ((2 * n + 1 : ℕ) : WithTop ℕ)) ∧
      (∀ n : ℕ, P.real {ω | T ω = ((2 * n + 1 : ℕ) : WithTop ℕ)} =
        (catalan n : ℝ) / 2 ^ (2 * n + 1)) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, (∫ ω, s ^ (T ω).untopD 0 ∂P) = (1 - Real.sqrt (1 - s ^ 2)) / s := by
  intro S T
  let E := {ω | T ω < ⊤}
  have hEm : MeasurableSet E := by
    have he : E = ⋃ j : ℕ, {ω | S j ω = 1} := by
      ext ω; change hittingAfter S {1} 0 ω < (⊤ : WithTop ℕ) ↔ _
      rw [lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff]; simp
    rw [he]; apply MeasurableSet.iUnion; intro j
    exact measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun i _ ↦
      (measurable_of_finite step).comp (hm i))) measurable_const
  let g (s : ℝ) := (1 - Real.sqrt (1 - s ^ 2)) / s
  have hg : ContinuousAt g 1 := by dsimp only [g]; fun_prop (disch := norm_num)
  have hle : 1 ≤ P.real E := by
    have hlim : Tendsto g (𝓝[<] 1) (𝓝 1) := by
      simpa [g] using (hg.continuousWithinAt (s := Set.Iio 1)).tendsto
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact (pgf_aux hm hi hl hs).1.symm.trans_le (pgf_aux hm hi hl hs).2
  have hprob : P E = 1 := by
    have hr := le_antisymm (measureReal_le_one (μ := P) (s := E)) hle
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]; change ENNReal.ofReal (P.real E) = 1
    rw [hr]; simp
  have hfinite : ∀ᵐ ω ∂P, T ω < ⊤ := by
    rw [ae_iff]; change P Eᶜ = 0
    rw [measure_compl hEm (measure_ne_top _ _), hprob, measure_univ]; simp
  refine ⟨hfinite.mono fun ω h ↦ (finite_odd X ω).1 h, odd_mass hm hi hl, fun s hs ↦ ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (pgf_aux hm hi hl hs).1
  filter_upwards [hfinite] with ω hω
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hω.ne
  change s ^ (T ω).untopD 0 = discount s (T ω)
  rw [← hn]; rfl

end ProbabilityTheory.SimpleWalkFirstPassage
