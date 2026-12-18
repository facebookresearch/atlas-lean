/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.MaxSumMessagePassing

/-!
# Fixing the first allele in max-sum haplotyping

Kuleshov, *Probabilistic single-individual haplotyping*, Bioinformatics 30 (2014),
i379–i385, §§4.1–4.3, fixes the first allele to break the symmetry between parental labels.
This convention matters **inside** the path: suppose an error-free read shows `1` at site zero
and spans the next site. Fixing the first allele to `0` rules out origin `0` for that read
at the first separator.

We use the phasing matrix, error probabilities, interval spans, observation factors and extended
log-likelihood of `Cslib.Bioinformatics.Haplotyping.ReadData`. The existing `ReadData.message`
maximizes over both alleles even at the first site. Here `anchoredMessage` fixes that allele
in the recursion itself. `isGreatest_prefixScore` characterizes each entry, including entries
with value `⊥`, by the assignments realizing its separator. `anchoredMessage_root` identifies
the final entry with the unrestricted maximum. Indices start at zero; message `k` accounts
for the first `k` sites. Sets of reads encode the origins equal to `true`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.HaplotypingMaxSum

open Finset Cslib.Bioinformatics.Haplotyping

variable {n m : ℕ} (D : ReadData n m)

/-- For `n` reads and `m` sites, each read covering a site and all errors in `[0,1)`,
the separator after `k` sites is empty for `k = 0` and is `R_{k-1} ∩ R_k` otherwise.
Source: Kuleshov (2014), §4.3, Eq. (1); zero-based boundary convention here. -/
def separator : ℕ → Finset (Fin n)
  | 0 => ∅
  | j + 1 => D.spanning j ∩ D.spanning (j + 1)

/-- For `n` reads whose covered rows are nonempty, `m` sites and errors in `[0,1)`,
read `i` occurs in the separator after `k` sites exactly when it has an observed site
strictly before `k` and an observed site at or after `k`. Either observed site can be
separated from the cut by gaps. Derived here from Kuleshov (2014), §4.3, Lemma 1. -/
theorem mem_separator_iff {i : Fin n} {k : ℕ} : i ∈ separator D k ↔
    (∃ a ∈ D.covered i, a.val < k) ∧ ∃ b ∈ D.covered i, k ≤ b.val := by
  cases k with
  | zero => simp [separator]
  | succ j =>
    constructor
    · intro hi
      obtain ⟨hl, hr⟩ := mem_inter.mp hi
      exact ⟨⟨_, min'_mem _ _, Nat.lt_succ_of_le (D.mem_spanning.mp hl).1⟩,
        ⟨_, max'_mem _ _, (D.mem_spanning.mp hr).2⟩⟩
    · rintro ⟨⟨a, ha, haj⟩, ⟨b, hb, hjb⟩⟩
      have hl := D.mem_spanning_of_mem_covered ha
      have hr := D.mem_spanning_of_mem_covered hb
      exact mem_inter.mpr ⟨D.mem_spanning_of_le hl hr (by omega) (by omega),
        D.mem_spanning_of_le hl hr (by omega) hjb⟩

/-- For read data with nonempty covered rows and errors in `[0,1)`, if read `i` shows an
allele at site `j`, the full scope of its observation factor is in the cluster **at `j`**.
Derived here from Kuleshov (2014), §4.3, Lemma 1, using the interval span of the read. -/
theorem observation_scope_at_site {i : Fin n} {j : Fin m} (hij : D.allele i j ≠ none) :
    (Factor.obs i j).scope ⊆ D.cluster j := by
  have hi := D.mem_spanning_of_mem_covered (D.mem_covered.mpr hij)
  intro v hv
  simp only [Factor.scope, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact D.obs_mem_cluster.mpr ⟨hi, rfl⟩
  · exact D.origin_mem_cluster.mpr hi
  · exact D.hap_mem_cluster.mpr rfl

/-- For read data with nonempty covered rows and errors in `[0,1)`, any natural `k`,
alleles `h : ℕ → Bool` and origin-one set `r`, sum the site log-scores for `t < k`.
Only the first `k` alleles are used. A gap contributes zero, a zero probability contributes
`⊥`, and sites beyond the matrix contribute zero. Source: Kuleshov (2014), §§4.2–4.3;
this prefix form of the score is defined here. -/
noncomputable def prefixScore (k : ℕ) (h : ℕ → Bool) (r : Finset (Fin n)) : EReal :=
  ∑ t ∈ range k, D.siteScore t r (h t)

/-- For read data with nonempty covered rows and errors in `[0,1)`, start with zero.
At site `j`, hold the origin-one set `σ` on `R_j ∩ R_{j+1}` fixed, maximize over subsets
`U` of `R_j ∖ R_{j+1}` and alleles (`false` only at `j = 0`, either allele afterwards),
and add the site score to the previous message at the restriction of `σ ∪ U`.
The expression is defined for all natural indices and sets; a separator assignment has
`σ ⊆ separator D (j + 1)`. Source: Kuleshov (2014), §§4.2–4.3, first-site prior and Eq. (1). -/
noncomputable def anchoredMessage : ℕ → Finset (Fin n) → EReal
  | 0, _ => 0
  | j + 1, σ =>
    ((if j = 0 then {false} else univ : Finset Bool) ×ˢ
      (D.spanning j \ D.spanning (j + 1)).powerset).sup fun p =>
        D.siteScore j (σ ∪ p.2) p.1 + anchoredMessage j ((σ ∪ p.2) ∩ separator D j)

private theorem separator_subset (k : ℕ) : separator D k ⊆ D.spanning k := by
  cases k with
  | zero => exact empty_subset _
  | succ j => exact inter_subset_right

private theorem score_congr {t : ℕ} {r s : Finset (Fin n)} (b : Bool)
    (hrs : ∀ i ∈ D.spanning t, i ∈ r ↔ i ∈ s) : D.siteScore t r b = D.siteScore t s b := by
  unfold ReadData.siteScore
  refine sum_congr rfl fun i hi => ?_
  have he : decide (i ∈ r) = decide (i ∈ s) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_iff] using hrs i hi
  rw [he]

private theorem prefix_le (k : ℕ) (h : ℕ → Bool) (r : Finset (Fin n)) (h₀ : h 0 = false) :
    prefixScore D k h r ≤ anchoredMessage D k (r ∩ separator D k) := by
  induction k with
  | zero => simp [prefixScore, anchoredMessage]
  | succ j ih =>
    let U := r ∩ (D.spanning j \ D.spanning (j + 1))
    let σ := r ∩ separator D (j + 1)
    have hT : σ ∪ U = r ∩ D.spanning j := by
      ext i
      simp only [σ, U, separator, mem_inter, mem_union, mem_sdiff]
      tauto
    have hs : (σ ∪ U) ∩ separator D j = r ∩ separator D j := by
      rw [hT, inter_assoc, inter_eq_right.mpr (separator_subset D j)]
    have hc : (h j, U) ∈ (if j = 0 then {false} else univ : Finset Bool) ×ˢ
        (D.spanning j \ D.spanning (j + 1)).powerset := by
      refine mem_product.mpr ⟨?_, mem_powerset.mpr inter_subset_right⟩
      by_cases hj : j = 0 <;> simp [hj, h₀]
    have eqScore : D.siteScore j r (h j) = D.siteScore j (σ ∪ U) (h j) := by
      rw [hT]
      exact score_congr D _ fun i hi => by simp [hi]
    calc
      prefixScore D (j + 1) h r = D.siteScore j r (h j) + prefixScore D j h r := by
        simp [prefixScore, add_comm, sum_range_succ]
      _ ≤ D.siteScore j (σ ∪ U) (h j) + anchoredMessage D j ((σ ∪ U) ∩ separator D j) := by
        rw [hs, ← eqScore]
        exact add_le_add le_rfl ih
      _ ≤ _ := by
        rw [anchoredMessage]
        exact Finset.le_sup (b := (h j, U)) (f := fun p : Bool × Finset (Fin n) =>
          D.siteScore j (σ ∪ p.2) p.1 + anchoredMessage D j ((σ ∪ p.2) ∩ separator D j)) hc

-- A read used strictly before j and still active at j crosses the incoming separator.
private theorem crosses {t j : ℕ} (ht : t < j) {i : Fin n}
    (hit : i ∈ D.spanning t) (hij : i ∈ D.spanning j) : i ∈ separator D j := by
  obtain _ | j := j
  · omega
  · exact mem_inter.mpr ⟨D.mem_spanning_of_le hit hij (by omega) (by omega), hij⟩

private theorem attained (k : ℕ) (σ : Finset (Fin n)) (hσ : σ ⊆ separator D k) :
    ∃ (h : ℕ → Bool) (r : Finset (Fin n)), h 0 = false ∧ r ∩ separator D k = σ ∧
      prefixScore D k h r = anchoredMessage D k σ := by
  induction k generalizing σ with
  | zero =>
    obtain rfl : σ = ∅ := Finset.subset_empty.mp hσ
    exact ⟨fun _ => false, ∅, rfl, by simp, by simp [prefixScore, anchoredMessage]⟩
  | succ j ih =>
    let choices := (if j = 0 then {false} else univ : Finset Bool) ×ˢ
      (D.spanning j \ D.spanning (j + 1)).powerset
    have hc : choices.Nonempty := ⟨(false, ∅), by by_cases hj : j = 0 <;> simp [choices, hj]⟩
    obtain ⟨⟨b, U⟩, hp, heq⟩ := exists_mem_eq_sup choices hc (fun p =>
      D.siteScore j (σ ∪ p.2) p.1 + anchoredMessage D j ((σ ∪ p.2) ∩ separator D j))
    obtain ⟨hb, hU⟩ := mem_product.mp hp
    have hU' := mem_powerset.mp hU
    let T := σ ∪ U
    have hT : T ⊆ D.spanning j := union_subset (hσ.trans inter_subset_left) (hU'.trans sdiff_subset)
    have hnext : T ∩ separator D (j + 1) = σ := by
      apply Finset.Subset.antisymm
      · intro i hi
        obtain ⟨hiT, hin⟩ := mem_inter.mp hi
        rcases mem_union.mp hiT with hi | hi
        · exact hi
        · exact False.elim ((mem_sdiff.mp (hU' hi)).2 (mem_inter.mp hin).2)
      · exact subset_inter subset_union_left hσ
    obtain ⟨h, r, h₀, hr, hv⟩ := ih (T ∩ separator D j) inter_subset_right
    let s := (r \ D.spanning j) ∪ T
    have now : ∀ i ∈ D.spanning j, i ∈ s ↔ i ∈ T := fun i hi => by simp [s, hi]
    have past : ∀ t < j, ∀ i ∈ D.spanning t, i ∈ s ↔ i ∈ r := by
      intro t ht i hit
      by_cases hij : i ∈ D.spanning j
      · have hcros := crosses D ht hit hij
        have hag := Finset.ext_iff.mp hr i
        simpa [now i hij, hcros] using hag.symm
      · have hiT : i ∉ T := fun hi => hij (hT hi)
        simp [s, hij, hiT]
    let g := Function.update h j b
    refine ⟨g, s, ?_, ?_, ?_⟩
    · by_cases hj : j = 0
      · subst j
        simpa [g] using (show b = false by simpa using hb)
      · simpa [g, Ne.symm hj] using h₀
    · rw [← hnext]
      ext i
      by_cases hi : i ∈ separator D (j + 1)
      · simp [hi, now i (mem_inter.mp hi).1]
      · simp [hi]
    · have hprev : prefixScore D j g s = prefixScore D j h r := by
        refine sum_congr rfl fun t ht => ?_
        have htj := mem_range.mp ht
        change D.siteScore t s (Function.update h j b t) = D.siteScore t r (h t)
        rw [Function.update_of_ne htj.ne]
        exact score_congr D _ (past t htj)
      change prefixScore D (j + 1) g s = choices.sup _
      rw [heq]
      calc
        prefixScore D (j + 1) g s = D.siteScore j s b + prefixScore D j g s := by
          simp [prefixScore, sum_range_succ, g, add_comm]
        _ = _ := by rw [hprev, hv, score_congr D b now]

/-- For `n` reads with nonempty covered rows, `m` sites and errors in `[0,1)`, for any `k`
and `σ ⊆ separator D k`, the anchored message is the **attained greatest** prefix log-score
among allele sequences with `h 0 = false` and read-origin sets restricting to `σ` there.
This includes `k = 0`, `k > m` (zero extra site scores) and impossible data (`⊥`).
Derived here by induction from Kuleshov (2014), §4.3, Lemma 1 and Eq. (1). -/
theorem isGreatest_prefixScore (k : ℕ) (σ : Finset (Fin n)) (hσ : σ ⊆ separator D k) :
    IsGreatest {v | ∃ (h : ℕ → Bool) (r : Finset (Fin n)), h 0 = false ∧
      r ∩ separator D k = σ ∧ prefixScore D k h r = v} (anchoredMessage D k σ) := by
  refine ⟨attained D k σ hσ, ?_⟩
  rintro v ⟨h, r, h₀, rfl, rfl⟩
  exact prefix_le D k h r h₀

private theorem log_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.log (ENNReal.ofReal (∏ i ∈ s, f i)) = ∑ i ∈ s, ENNReal.log (ENNReal.ofReal (f i)) := by
  classical
  rw [ENNReal.ofReal_prod_of_nonneg hf]
  clear hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ENNReal.log_mul_add, ih]

private theorem full_score (h : ℕ → Bool) (r : Finset (Fin n)) :
    prefixScore D m h r = D.logLikelihood (fun j => h j) (fun i => decide (i ∈ r)) := by
  let w := fun (i : Fin n) (j : Fin m) =>
    ENNReal.log (ENNReal.ofReal (D.obsProb i j (decide (i ∈ r)) (h j)))
  have gap (i : Fin n) (j : Fin m) (hj : j ∉ D.covered i) : w i j = 0 := by
    simp [w, D.obsProb_of_notMem hj]
  have site (j : Fin m) : D.siteScore j r (h j) = ∑ i, w i j := by
    unfold ReadData.siteScore
    simp only [ReadData.logObs, dite_eq_left j.isLt]
    exact sum_subset (subset_univ _) fun i _ hi =>
      gap i j (fun hj => hi (D.mem_spanning_of_mem_covered hj))
  rw [prefixScore, ← Fin.sum_univ_eq_sum_range (fun t => D.siteScore t r (h t)),
    Fintype.sum_congr _ _ site, sum_comm, ReadData.logLikelihood, ReadData.likelihood,
    log_prod _ _ (fun i _ => prod_nonneg fun j _ => D.obsProb_nonneg i j _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [log_prod _ _ (fun j _ => D.obsProb_nonneg i j _ _)]
  exact (sum_subset (subset_univ _) fun j _ hj => gap i j hj).symm

/-- For phasing data with nonempty covered rows and errors in `[0,1)`, and any distinguished
site `j₀ : Fin m`, fixing `h j₀ = false` preserves the entire set of attainable likelihoods.
Derived here from the simultaneous complement symmetry in Kuleshov (2014), §4.2; the source
uses the first site. -/
theorem likelihood_values_at_anchor (j₀ : Fin m) :
    {v | ∃ (h : Fin m → Bool) (r : Fin n → Bool), h j₀ = false ∧ D.likelihood h r = v} =
      Set.range (fun p : (Fin m → Bool) × (Fin n → Bool) => D.likelihood p.1 p.2) := by
  ext v
  constructor
  · rintro ⟨h, r, -, rfl⟩
    exact ⟨(h, r), rfl⟩
  · rintro ⟨⟨h, r⟩, rfl⟩
    cases hb : h j₀ with
    | false => exact ⟨h, r, hb, rfl⟩
    | true => exact ⟨fun t => !h t, fun i => !r i, by simp [hb], D.likelihood_not h r⟩

/-- For `n` reads with nonempty covered rows, `m` sites and errors in `[0,1)`, the final
first-allele-fixed message on the empty separator equals the maximum log-likelihood over **all**
haplotypes and read origins, including when `m = 0` or all assignments have zero likelihood.
Derived here from the conditional prefix maximum and the simultaneous haplotype/origin
complement symmetry of Kuleshov (2014), §§4.2–4.3; `log 0 = ⊥`. -/
theorem anchoredMessage_root : anchoredMessage D m ∅ =
    (univ : Finset ((Fin m → Bool) × (Fin n → Bool))).sup (fun p => D.logLikelihood p.1 p.2) := by
  cases m with
  | zero => exact D.sup_logLikelihood_eq_message.symm
  | succ k =>
    have hg := isGreatest_prefixScore D (k + 1) ∅ (empty_subset _)
    obtain ⟨h, r, -, -, hv⟩ := hg.1
    apply le_antisymm
    · let p : (Fin (k + 1) → Bool) × (Fin n → Bool) := (fun j => h j, fun i => decide (i ∈ r))
      have hp := Finset.le_sup (f := fun x : (Fin (k + 1) → Bool) × (Fin n → Bool) =>
        D.logLikelihood x.1 x.2) (mem_univ p)
      exact hv.symm.le.trans ((full_score D h r).le.trans hp)
    · refine Finset.sup_le fun ⟨h', r'⟩ _ => ?_
      have hmem : D.likelihood h' r' ∈ Set.range
          (fun p : (Fin (k + 1) → Bool) × (Fin n → Bool) => D.likelihood p.1 p.2) :=
        ⟨(h', r'), rfl⟩
      rw [← likelihood_values_at_anchor D 0] at hmem
      obtain ⟨a, b, ha, hab⟩ := hmem
      let g := fun t => if ht : t < k + 1 then a ⟨t, ht⟩ else false
      let s := univ.filter fun i => b i = true
      apply hg.2
      refine ⟨g, s, ?_, ?_, ?_⟩
      · simpa [g] using ha
      · simp [separator, D.spanning_eq_empty (le_refl (k + 1))]
      · have hga : (fun j : Fin (k + 1) => g j.val) = a := by
          funext j
          simp only [g, dite_eq_left j.isLt]
        have hsb : (fun i => decide (i ∈ s)) = b := by
          funext i
          simp [s]
        rw [full_score, hga, hsb]
        exact congrArg (fun x => ENNReal.log (ENNReal.ofReal x)) hab

/-- For `n` reads with nonempty covered rows and `m` sites, suppose that every matrix error
probability is the same `q` with `0 < q < 1/2`. A haplotype `h` and origin assignment `r`
attain the anchored root log-score exactly when they minimize the number of observed allele
flips over all assignments. No restriction is imposed on `h` itself. Derived here by combining
the anchored root identity with Kuleshov (2014), §5.1, on minimum error correction. -/
theorem eq_root_iff_isMEC {q : ℝ} (hq₀ : 0 < q) (hq : q < 1 / 2)
    (hQ : ∀ i j, D.err i j = q) (h : Fin m → Bool) (r : Fin n → Bool) :
    D.logLikelihood h r = anchoredMessage D m ∅ ↔ D.IsMEC h r := by
  rw [anchoredMessage_root, ← D.forall_logLikelihood_le_iff_isMEC hq₀ hq hQ]
  let f := fun p : (Fin m → Bool) × (Fin n → Bool) => D.logLikelihood p.1 p.2
  have hle (a : Fin m → Bool) (b : Fin n → Bool) : f (a, b) ≤ univ.sup f :=
    Finset.le_sup (f := f) (mem_univ (a, b))
  change f (h, r) = univ.sup f ↔ ∀ a b, f (a, b) ≤ f (h, r)
  exact ⟨fun he a b => (hle a b).trans he.ge, fun hmax =>
    le_antisymm (hle h r) (Finset.sup_le fun p _ => hmax p.1 p.2)⟩

end Domains.Biology.ComputationalBiology.HaplotypingMaxSum
