/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.LookaheadScoring

/-!
# Word-level certificates for PSSM lookahead

We use `PWM.score`, `Lookahead.prefixScore`, and `Lookahead.intermediateThreshold`.
At depth `d`, the latter subtracts `GoodWord.best M (GoodWord.remaining d.succ)` from the
threshold: the sum of the column maxima strictly after `d`. The positive-width lookahead
lemma, window algorithms and integer threshold computation are in `LookaheadScoring`.

Here the lookahead criterion also covers the empty word. For a nonempty word the scan's
return value certifies the *first* failed depth. Alphabet reduction takes the maximum over
each letter fiber; the matches of the reduced matrix are precisely the images of matches.
Simultaneous column and word reindexing preserves both a score and its background weight.

Source: M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, “Fast index based algorithms
and software for matching position specific scoring matrices”, BMC Bioinformatics 7, 389 (2006).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.PSSMLookaheadThresholds

open Finset Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Lookahead

variable {α β : Type*} {m : ℕ}

section Lookahead

variable [Fintype α] [Nonempty α] (M : Fin m → α → ℝ) (th : ℝ) (w : Fin m → α)

/-- For a PSSM $M$ of width $m$ over a finite nonempty alphabet, a real threshold $\mathrm{th}$
and a word $w$, the score $\mathrm{sc}(w,M)$ is at least $\mathrm{th}$ iff the prefix score
$\mathrm{pfxsc}_d(w,M)$ is at least the intermediate threshold $\mathrm{th}_d$ at every depth
$d\in[0,m-1]$ and, when $m=0$, $\mathrm{th}\le0$. This extends Lemma 1 of Beckstette et al.
(2006) to the empty word. -/
theorem lookahead_iff :
    ((m = 0 → th ≤ 0) ∧ ∀ d, intermediateThreshold M th d ≤ prefixScore M w d) ↔
      th ≤ score M w := by
  cases m with
  | zero => simp [score]
  | succ n => simpa using (intermediate_thresholds_pssm_search M th).1 w

private theorem scanFrom_eq_depth_iff (d : Fin m) (k : ℕ) :
    passDepthFrom M th w k = d.val ↔
      k ≤ d.val ∧ prefixScore M w d < intermediateThreshold M th d ∧
        ∀ e : Fin m, k ≤ e.val → e < d → intermediateThreshold M th e ≤ prefixScore M w e := by
  fun_induction passDepthFrom M th w k with
  | case1 k hk hp ih =>
    rw [ih]
    constructor
    · rintro ⟨hkd, hf, hprev⟩
      refine ⟨by omega, hf, fun e he hed => ?_⟩
      rcases Nat.eq_or_lt_of_le he with he | he
      · have heq : e = ⟨k, hk⟩ := Fin.ext he.symm
        simpa only [heq] using hp
      · exact hprev e he hed
    · rintro ⟨hkd, hf, hprev⟩
      refine ⟨?_, hf, fun e he hed => hprev e (by omega) hed⟩
      rcases Nat.eq_or_lt_of_le hkd with he | he
      · have heq : d = ⟨k, hk⟩ := Fin.ext he.symm
        exact False.elim (hf.not_ge (by simpa only [heq] using hp))
      · exact he
  | case2 k hk hp =>
    constructor
    · rintro rfl
      exact ⟨le_rfl, lt_of_not_ge hp, fun e he hed => False.elim (hed.not_ge he)⟩
    · rintro ⟨hkd, -, hprev⟩
      exact hkd.eq_of_not_lt fun hlt => hp (hprev ⟨k, hk⟩ le_rfl hlt)
  | case3 k hk =>
    have hd := d.isLt
    constructor
    · intro h; omega
    · rintro ⟨h, -, -⟩; omega

/-- For a PSSM $M$ of width $m$ over a finite nonempty alphabet, a real threshold $\mathrm{th}$,
a word $w$ and a depth $d\in[0,m-1]$: the left-to-right scan, which checks the depths
$0,1,\dots$ in order, goes on while $\mathrm{th}_e\le\mathrm{pfxsc}_e(w,M)$ and returns the first
depth where this fails (or $m$ if it never fails), returns $d$ iff
$\mathrm{pfxsc}_d(w,M)<\mathrm{th}_d$ and $\mathrm{th}_e\le\mathrm{pfxsc}_e(w,M)$ for every $e<d$
(Beckstette et al., 2006, LAsearch). Returning $m$ is not a failing column. -/
theorem first_failure_iff (d : Fin m) :
    passDepth M th w = d.val ↔ prefixScore M w d < intermediateThreshold M th d ∧
      ∀ e < d, intermediateThreshold M th e ≤ prefixScore M w e := by
  simpa [passDepth] using scanFrom_eq_depth_iff M th w d 0

/-- For a PSSM $M$ of width $m$ over a finite nonempty alphabet, a real threshold $\mathrm{th}$
and a word $w$, $\mathrm{sc}(w,M)<\mathrm{th}$ iff the left-to-right scan (it checks the depths
$0,1,\dots$ in order and returns the first depth $d$ with $\mathrm{pfxsc}_d(w,M)<\mathrm{th}_d$,
or $m$ if there is none) returns a depth $d<m$, or $m=0$ and $0<\mathrm{th}$ (Beckstette et al.,
2006, Lemma 1 and LAsearch; the empty case is derived here). -/
theorem rejects_iff :
    ((m = 0 ∧ 0 < th) ∨ ∃ d : Fin m, passDepth M th w = d.val) ↔ score M w < th := by
  classical
  rw [← not_le (a := th) (b := score M w), ← lookahead_iff M th w]
  constructor
  · rintro (⟨hm, ht⟩ | ⟨d, hd⟩) ⟨hzero, hpass⟩
    · exact ht.not_ge (hzero hm)
    · exact ((first_failure_iff M th w d).1 hd).1.not_ge (hpass d)
  · intro h
    by_cases hzero : m = 0 → th ≤ 0
    · right
      let bad := univ.filter fun d => prefixScore M w d < intermediateThreshold M th d
      have hbad : bad.Nonempty := by
        by_contra hempty
        apply h
        refine ⟨hzero, fun d => le_of_not_gt fun hd => ?_⟩
        exact hempty ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
      refine ⟨bad.min' hbad, (first_failure_iff M th w _).2
        ⟨(mem_filter.mp (bad.min'_mem hbad)).2, fun e he => le_of_not_gt fun hf => ?_⟩⟩
      exact he.not_ge (bad.min'_le e (mem_filter.mpr ⟨mem_univ _, hf⟩))
    · exact Or.inl (by simpa using hzero)

/-- If a prefix misses its intermediate threshold, both its word and any word sharing all
letters through that depth score below `th` (Beckstette et al., 2006, ESAsearch). -/
theorem shared_prefix_rejects (v : Fin m → α) (d : Fin m) (hagree : ∀ i ≤ d, w i = v i)
    (hfail : prefixScore M w d < intermediateThreshold M th d) :
    score M w < th ∧ score M v < th := by
  have heq : prefixScore M w d = prefixScore M v d :=
    sum_congr rfl fun i hi => congrArg (M i) (hagree i (mem_filter.mp hi).2)
  exact ⟨lt_of_not_ge fun h => hfail.not_ge (((lookahead_iff M th w).2 h).2 d),
    lt_of_not_ge fun h => (heq ▸ hfail).not_ge (((lookahead_iff M th v).2 h).2 d)⟩

end Lookahead

section Compression

variable [Fintype α] [DecidableEq β] (M : Fin m → α → ℝ) {Φ : α → β}
    (hΦ : Function.Surjective Φ)

/-- At any width, alphabet reduction bounds a word's score by the score of its image
(Beckstette et al., 2006, Definition 2 and Lemma 2). -/
theorem score_le_reduced (w : Fin m → α) : score M w ≤ score (reducedPSSM M Φ hΦ) (Φ ∘ w) :=
  sum_le_sum fun i _ => le_sup' (M i) (by simp)

/-- For a PSSM $M$ over a finite alphabet $\alpha$, a surjective map $\Phi:\alpha\to\beta$ and a
real threshold $\mathrm{th}$, every word $w$ with $\mathrm{th}\le\mathrm{sc}(w,M)$ has
$\mathrm{th}\le\mathrm{sc}(\Phi\circ w,\underline{M})$, where $\underline{M}$ is the
alphabet-reduced PSSM of $M$ for $\Phi$ and $\Phi\circ w$ is $w$ recoded letterwise (Beckstette
et al., 2006, Lemma 2). -/
theorem matches_subset_reduced (th : ℝ) :
    {w | th ≤ score M w} ⊆ {w | th ≤ score (reducedPSSM M Φ hΦ) (Φ ∘ w)} :=
  fun w hw => le_trans hw (score_le_reduced M hΦ w)

/-- The matching reduced words are precisely the letterwise images of matching words. Each
column's fiber maximum can be attained independently (Beckstette et al., 2006, Definition 2). -/
theorem reduced_matches_eq_image (th : ℝ) :
    {v | th ≤ score (reducedPSSM M Φ hΦ) v} = (fun w => Φ ∘ w) '' {w | th ≤ score M w} := by
  ext v
  constructor
  · intro hv
    have hcol (i : Fin m) : ∃ a, Φ a = v i ∧ M i a = reducedPSSM M Φ hΦ i (v i) := by
      let s := univ.filter fun a => Φ a = v i
      have hs : s.Nonempty := ⟨(hΦ (v i)).choose, by simp [s, (hΦ (v i)).choose_spec]⟩
      obtain ⟨a, ha, hmax⟩ := exists_max_image s (M i) hs
      exact ⟨a, (mem_filter.mp ha).2, le_antisymm (le_sup' (M i) ha) (sup'_le _ _ hmax)⟩
    choose w hrec hscore using hcol
    refine ⟨w, ?_, funext hrec⟩
    exact le_trans hv (le_of_eq (sum_congr rfl fun i _ => (hscore i).symm))
  · rintro ⟨w, hw, rfl⟩
    exact matches_subset_reduced M hΦ th hw

end Compression

/-- Reindexing both the word and the matrix by the same column permutation preserves the score
and the product of the common letter weights (derived here; Beckstette et al., 2006, section
"Lazy evaluation of the permuted matrix", use the invariance of the score distribution under
permuting the rows of the matrix). -/
theorem permute_score_weight (M : Fin m → α → ℝ) (q : α → ℝ) (π : Equiv.Perm (Fin m))
    (w : Fin m → α) :
    score (M ∘ π) (w ∘ π) = score M w ∧ bgLik q (w ∘ π) = bgLik q w :=
  ⟨Equiv.sum_comp π (fun i => M i (w i)), Equiv.prod_comp π (fun i => q (w i))⟩

/-- For a finite alphabet, a permutation of the columns preserves the multiset of (score, product
weight) pairs over all words, with multiplicities, for any common letter weights. This is derived
here; it implies the invariance, under permuting the rows of the matrix, of the score
distribution that Beckstette et al. (2006, section "Lazy evaluation of the permuted matrix")
state. -/
theorem score_weight_multiset_perm [Fintype α] (M : Fin m → α → ℝ) (q : α → ℝ)
    (π : Equiv.Perm (Fin m)) :
    univ.val.map (fun w => (score (M ∘ π) w, bgLik q w)) =
      univ.val.map (fun w => (score M w, bgLik q w)) := by
  classical
  let e := π.symm.arrowCongr (Equiv.refl α)
  let F (w : Fin m → α) := (score (M ∘ π) w, bgLik q w)
  have h := congrArg (fun s : Finset (Fin m → α) => s.val.map F)
    (show univ.map e.toEmbedding = univ by simp)
  change (univ.val.map e).map F = univ.val.map F at h
  rw [Multiset.map_map] at h
  refine h.symm.trans ?_
  apply congrArg (fun f : (Fin m → α) → ℝ × ℝ => univ.val.map f)
  funext w
  exact Prod.ext (permute_score_weight M q π w).1 (permute_score_weight M q π w).2

end Domains.Biology.ComputationalBiology.PSSMLookaheadThresholds
