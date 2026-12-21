/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auto-logistic conditionals of a pathway Markov random field

Binary labels use `true` for association and `false` for non-association. The likelihood
at the observed data is a table indexed by gene and label. The all-ones table gives the prior.
-/

@[expose] public noncomputable section

namespace Biology.StatisticalGenetics.PathwayMRF

open Finset Function Real MetaMathlibExt.FiniteWeight
open Cslib.MachineLearning.GraphicalModels MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (W : Sym2 (Fin n) → ℝ≥0) (h β₀ β₁ : ℝ) (f : Fin n → Bool → ℝ)

-- The ordered pairs (i,j) and (j,i) each carry half the undirected edge term.
def interaction (i j : Fin n) (a b : Bool) : ℝ :=
  if G.Adj i j then
    if a = b then (if a then β₁ else β₀) * W s(i, j) / 2 else 0
  else 0

def score (x : Fin n → Bool) : ℝ :=
  (∑ i, ((if x i then h else 0) + log (f i (x i)))) +
    ∑ i, ∑ j, interaction G W β₀ β₁ i j (x i) (x j)

def law (x : Fin n → Bool) : ℝ :=
  exp (score G W h β₀ β₁ f x) / ∑ z, exp (score G W h β₀ β₁ f z)

private theorem partition_pos : 0 < ∑ z, exp (score G W h β₀ β₁ f z) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

private theorem law_pos (x : Fin n → Bool) : 0 < law G W h β₀ β₁ f x :=
  div_pos (exp_pos _) (partition_pos G W h β₀ β₁ f)

private theorem law_sum : ∑ x, law G W h β₀ β₁ f x = 1 := by
  unfold law
  rw [← sum_div, div_self (partition_pos G W h β₀ β₁ f).ne']

private theorem independent (x : Fin n → Bool) :
    law G W h 0 0 1 x = ∏ i, (if x i then exp h else 1) / (1 + exp h) := by
  let g := fun (_ : Fin n) (b : Bool) => if b then exp h else 1
  have hprod (z : Fin n → Bool) : exp (score G W h 0 0 1 z) = ∏ i, g i (z i) := by
    simp only [score, Pi.one_apply, log_one, add_zero]
    simp [interaction, exp_sum, apply_ite exp, g]
  unfold law
  simp_rw [hprod]
  rw [← Fintype.prod_sum g, prod_div_distrib]
  simp [g, add_comm]

private theorem posterior (hf : ∀ i b, 0 < f i b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, law G W h β₀ β₁ f x =
      c * (law G W h β₀ β₁ 1 x * ∏ i, f i (x i)) := by
  refine ⟨_, div_pos (partition_pos G W h β₀ β₁ 1) (partition_pos G W h β₀ β₁ f), fun x => ?_⟩
  have hs : score G W h β₀ β₁ f x = score G W h β₀ β₁ 1 x + ∑ i, log (f i (x i)) := by
    simp [score, sum_add_distrib, add_right_comm]
  unfold law
  rw [hs, exp_add, exp_sum]
  simp_rw [exp_log (hf _ _)]
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel₀ _ (partition_pos G W h β₀ β₁ 1).ne']

-- Combine all terms supported on the same clique into a single potential.
omit [DecidableRel G.Adj] in
private theorem gibbsOfTerms {ι : Type} [Fintype ι] (C : ι → Set (Fin n))
    (t : ι → (Fin n → Bool) → ℝ) (hc : ∀ k, G.IsClique (C k))
    (ht : ∀ k, DependsOn (t k) (C k)) :
    GibbsFactorization G (fun x => exp (∑ k, t k x)) := by
  classical
  refine ⟨univ.image C, fun S x => ∏ k with C k = S, exp (t k x), ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨k, -, rfl⟩ := mem_image.mp hS
    exact hc k
  · exact fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le
  · intro S _ x y hxy
    refine prod_congr rfl fun k hk => congrArg exp (ht k ?_)
    rwa [(mem_filter.mp hk).2]
  · funext x
    rw [exp_sum]
    exact (prod_fiberwise_of_maps_to (fun k hk => mem_image_of_mem C hk)
      (fun k => exp (t k x))).symm

private theorem markov : LocalMarkov G (law G W h β₀ β₁ f) ∧
    PairwiseMarkov G (law G W h β₀ β₁ f) := by
  let C : Fin n ⊕ (Fin n × Fin n) → Set (Fin n) := Sum.elim (fun i => {i})
    (fun ij => if G.Adj ij.1 ij.2 then {ij.1, ij.2} else ∅)
  let t : Fin n ⊕ (Fin n × Fin n) → (Fin n → Bool) → ℝ := Sum.elim
    (fun i x => (if x i then h else 0) + log (f i (x i)))
    (fun ij x => interaction G W β₀ β₁ ij.1 ij.2 (x ij.1) (x ij.2))
  have hg : GibbsFactorization G (fun x => exp (score G W h β₀ β₁ f x)) := by
    have hs (x) : score G W h β₀ β₁ f x = ∑ k, t k x := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; rfl
    simp_rw [hs]
    apply gibbsOfTerms G C t
    · rintro (i | ⟨i, j⟩)
      · exact SimpleGraph.isClique_singleton i
      · by_cases hij : G.Adj i j <;> simp [C, hij]
    · rintro (i | ⟨i, j⟩) x y hxy
      · simp [t, hxy i (by simp [C])]
      · by_cases hij : G.Adj i j
        · simp [t, hxy i (by simp [C, hij]), hxy j (by simp [C, hij])]
        · simp [t, interaction, hij]
  have hnorm : GibbsFactorization G (law G W h β₀ β₁ f) := by
    unfold law
    simp_rw [div_eq_inv_mul]
    exact hg.const_mul (inv_nonneg.mpr (partition_pos G W h β₀ β₁ f).le)
  have hl := localMarkov_of_globalMarkov (globalMarkov_of_gibbsFactorization hnorm)
  exact ⟨hl, pairwiseMarkov_of_localMarkov hnorm.nonneg hl⟩

private theorem changeSite (u : Fin n → Bool → ℝ) (x : Fin n → Bool) (i : Fin n) :
    (∑ j, u j (update x i true j)) - (∑ j, u j (update x i false j)) =
      u i true - u i false := by
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hji
    simp [hji]

private theorem score_change (w : Fin n → ℝ) (hw : ∀ i j, G.Adj i j → (W s(i, j) : ℝ) = w i + w j)
    (x : Fin n → Bool) (i : Fin n) :
    score G W h β₀ β₁ f (update x i true) - score G W h β₀ β₁ f (update x i false) =
      h + β₁ * (∑ j ∈ G.neighborFinset i, if x j then w i + w j else 0) -
        β₀ * (∑ j ∈ G.neighborFinset i, if x j then 0 else w i + w j) +
          (log (f i true) - log (f i false)) := by
  let E (y z : Fin n → Bool) := ∑ a, ∑ b, interaction G W β₀ β₁ a b (y a) (z b)
  have symm (y z) : E y z = E z y := by
    unfold E
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    unfold interaction
    rw [Sym2.eq_swap (a := a) (b := b)]
    cases y a <;> cases z b <;> simp [G.adj_comm (v := a)]
  let D := β₁ * (∑ j ∈ G.neighborFinset i, if x j then w i + w j else 0) -
    β₀ * (∑ j ∈ G.neighborFinset i, if x j then 0 else w i + w j)
  have row (v : Bool) : E (update x i true) (update x i v) -
      E (update x i false) (update x i v) = D / 2 := by
    unfold E D
    rw [changeSite (fun a b => ∑ j, interaction G W β₀ β₁ a j b (update x i v j)) x i,
      ← sum_sub_distrib, SimpleGraph.neighborFinset_eq_filter, mul_sum, mul_sum,
      ← sum_sub_distrib, sum_div, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : G.Adj i j
    · rw [update_of_ne (G.ne_of_adj hij).symm]
      cases x j <;> simp [interaction, hij, hw i j hij]
      ring
    · simp [interaction, hij]
  have he : E (update x i true) (update x i true) -
      E (update x i false) (update x i false) = D := by
    have hrow := row true
    rw [symm (update x i false) (update x i true)] at hrow
    linarith [row false]
  unfold score
  rw [add_sub_add_comm, changeSite (fun j b => (if b then h else 0) + log (f j b)) x i, he]
  simp only [D, ite_true, Bool.false_eq_true, ite_false]
  ring

variable (p : (Fin n → Bool) → ℝ)

-- Marginalise the unobserved non-neighbours rather than fixing them in the odds.
def neighbourProb (x : Fin n → Bool) (i : Fin n) (b : Bool) : ℝ :=
  marginal p ({i} ∪ G.neighborSet i) (update x i b) / marginal p (G.neighborSet i) x

def logOdds (x : Fin n → Bool) (i : Fin n) : ℝ :=
  log (neighbourProb G p x i true / neighbourProb G p x i false)

private theorem marginal_pos (hp : ∀ x, 0 < p x) (A : Set (Fin n)) (x : Fin n → Bool) :
    0 < marginal p A x := by
  apply lt_of_lt_of_le _ (marginal_anti (fun z => (hp z).le) (Set.subset_univ A) x)
  rw [marginal_univ]
  exact hp x

omit [DecidableRel G.Adj] in
private theorem neighbourProb_eq (hp : ∀ x, 0 < p x) (hl : LocalMarkov G p)
    (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    neighbourProb G p x i b = p (update x i b) / marginal p {i}ᶜ x := by
  have hci := hl i (update x i b)
  have hN : G.neighborSet i ⊆ ({i} : Set (Fin n))ᶜ :=
    fun j hj => (G.ne_of_adj hj).symm
  have hrest : ({i} ∪ G.neighborSet i)ᶜ ∪ G.neighborSet i = ({i} : Set (Fin n))ᶜ := by
    grind
  have hfull : {i} ∪ ({i} ∪ G.neighborSet i)ᶜ ∪ G.neighborSet i = Set.univ := by
    rw [Set.union_assoc, hrest, Set.union_compl_self]
  have same (A : Set (Fin n)) (hA : A ⊆ {i}ᶜ) : marginal p A (update x i b) = marginal p A x :=
    marginal_congr fun j hj => update_of_ne (show j ≠ i from hA hj) _ _
  rw [hfull, marginal_univ, hrest, same _ hN, same _ Set.Subset.rfl] at hci
  exact (div_eq_div_iff (marginal_pos p hp _ _).ne' (marginal_pos p hp _ _).ne').mpr hci.symm

private theorem odds (w : Fin n → ℝ) (hw : ∀ i j, G.Adj i j → (W s(i, j) : ℝ) = w i + w j)
    (x : Fin n → Bool) (i : Fin n) :
    logOdds G (law G W h β₀ β₁ f) x i =
      h + β₁ * (∑ j ∈ G.neighborFinset i, if x j then w i + w j else 0) -
        β₀ * (∑ j ∈ G.neighborFinset i, if x j then 0 else w i + w j) +
          (log (f i true) - log (f i false)) := by
  have hp := law_pos G W h β₀ β₁ f
  unfold logOdds
  simp_rw [neighbourProb_eq G _ hp (markov G W h β₀ β₁ f).1,
    div_div_div_cancel_right₀ (marginal_pos _ hp _ _).ne']
  unfold law
  rw [div_div_div_cancel_right₀ (partition_pos G W h β₀ β₁ f).ne', ← exp_sub, log_exp,
    score_change G W h β₀ β₁ f w hw]

-- With the other labels fixed, the normaliser is common to both conditional masses.
def icmStep (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  let z := update x i (!x i)
  if p x < p z then z else x

private theorem step_spec (x : Fin n → Bool) (i : Fin n) :
    p x ≤ p (icmStep p x i) ∧ (icmStep p x i ≠ x → p x < p (icmStep p x i)) ∧
      ∀ b, p (update x i b) ≤ p (icmStep p x i) := by
  have hcases (b : Bool) : b = x i ∨ b = !x i := by cases b <;> cases x i <;> simp
  unfold icmStep
  dsimp only
  split
  next hlt =>
    refine ⟨hlt.le, fun _ => hlt, fun b => ?_⟩
    rcases hcases b with rfl | rfl <;> simp [hlt.le]
  next hle =>
    refine ⟨le_rfl, by simp, fun b => ?_⟩
    rcases hcases b with rfl | rfl <;> simp [le_of_not_gt hle]

private theorem sweep_spec (L : List (Fin n)) (x : Fin n → Bool) :
    let z := L.foldl (icmStep p) x
    p x ≤ p z ∧ (p z ≤ p x → z = x ∧ ∀ i ∈ L, ∀ b, p (update x i b) ≤ p x) := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hle, hstrict, hopt⟩ := step_spec p x i
    obtain ⟨hmono, hfix⟩ := ih (icmStep p x i)
    refine ⟨hle.trans hmono, fun h => ?_⟩
    have he : icmStep p x i = x := by
      by_contra hne
      exact (hstrict hne).not_ge (hmono.trans h)
    obtain ⟨heq, hrest⟩ := hfix (h.trans hle)
    rw [he] at hopt hrest
    exact ⟨heq.trans he, fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hopt) (hrest j)⟩

private theorem icm_stops (L : List (Fin n)) (hL : ∀ i, i ∈ L) (x : Fin n → Bool) :
    let sweep := fun z => L.foldl (icmStep p) z
    ∃ k : ℕ, let z := sweep^[k] x
             sweep z = z ∧ ∀ i b, p (update z i b) ≤ p z := by
  classical
  let sweep := fun z => L.foldl (icmStep p) z
  let orbit := Set.range (fun k : ℕ => sweep^[k] x)
  obtain ⟨z, hz, hmax⟩ := orbit.toFinset.exists_max_image p ⟨x, Set.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨k, rfl⟩ := Set.mem_toFinset.mp hz
  have ht := hmax (sweep (sweep^[k] x)) (Set.mem_toFinset.mpr ⟨k + 1, iterate_succ_apply' _ _ _⟩)
  obtain ⟨hs, hopt⟩ := (sweep_spec p L (sweep^[k] x)).2 ht
  exact ⟨k, hs, fun i => hopt i (hL i)⟩

-- The posterior risk of a decision vector is the expected number of misclassified genes.
def risk (d : Fin n → Bool) : ℝ :=
  ∑ x, p x * ∑ i, if d i = x i then (0 : ℝ) else 1

def associated (i : Fin n) : ℝ := ∑ x, if x i then p x else 0

private theorem nullMass (hs : ∑ x, p x = 1) (i : Fin n) :
    (∑ x, p x * (if x i then 0 else 1)) = 1 - associated p i := by
  unfold associated
  conv_rhs => rw [← hs, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases x i <;> simp

private theorem risk_eq (hs : ∑ x, p x = 1) (d : Fin n → Bool) :
    risk p d = ∑ i, if d i then 1 - associated p i else associated p i := by
  unfold risk
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases d i
  · refine sum_congr rfl fun x _ => ?_
    cases x i <;> simp
  · change (∑ x, p x * (if true = x i then (0 : ℝ) else 1)) = 1 - associated p i
    simp_rw [show ∀ x : Fin n → Bool, true = x i ↔ x i = true from fun x => eq_comm]
    exact nullMass p hs i

private theorem bayes (hs : ∑ x, p x = 1) (d : Fin n → Bool) :
    risk p (fun i => decide (1 / 2 < associated p i)) ≤ risk p d := by
  rw [risk_eq p hs, risk_eq p hs]
  refine sum_le_sum fun i _ => ?_
  simp only [decide_eq_true_eq]
  split_ifs <;> linarith

-- Calls are indexed by rank, with σ mapping ranks back to genes.
def expectedFDP (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) : ℝ :=
  ∑ x, p x * ((∑ i ∈ R, if x (σ i) then (0 : ℝ) else 1) / R.card)

private theorem expectedFDP_eq (hs : ∑ x, p x = 1) (σ : Equiv.Perm (Fin n))
    (R : Finset (Fin n)) : expectedFDP p σ R = posteriorExpectedFDR (associated p ∘ σ) R := by
  unfold expectedFDP posteriorExpectedFDR
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  exact congrArg (· / (R.card : ℝ)) (sum_congr rfl fun i _ => nullMass p hs (σ i))

private theorem topCalls (hs : ∑ x, p x = 1) (α : ℝ) (hα : 0 ≤ α) (σ : Equiv.Perm (Fin n))
    (hσ : Antitone (associated p ∘ σ)) :
    let q := associated p ∘ σ
    let k := bayesFDRCount q α
    IsGreatest {j | j ≤ n ∧ posteriorExpectedFDR q (firstCalls n j) ≤ α} k ∧
      expectedFDP p σ (firstCalls n k) ≤ α := by
  obtain ⟨hle, hmax, -⟩ := bayesFDRCount_spec hσ hα
  dsimp only
  rw [expectedFDP_eq p hs]
  refine ⟨⟨⟨Nat.findGreatest_le _, hle⟩, fun j hj => ?_⟩, hle⟩
  simpa only [card_firstCalls hj.1] using hmax _ hj.2

/-- **Auto-logistic conditionals of a pathway Markov random field.** On a finite simple graph
with $n$ genes, let $x_i$ denote association ($+1$) or non-association ($-1$), with $+1$
encoded by `true`. Take nonnegative undirected edge weights $W_{ij}$ and real parameters
$h, β_0, β_1$. The prior is proportional to the exponential of $h$ times the number associated
plus the sums of $β_0 W_{ij}$ over edges with two negative labels and $β_1 W_{ij}$ over edges
with two positive labels. At $β_0 = β_1 = 0$ this is the independent Bernoulli law with success
probability $e^h/(1+e^h)$.

For conditionally independent observations given the labels, write $f_i(b)$ for the density
under label $b$ at the observed value $y_i$, positive for both labels at each gene. The
posterior is proportional to the prior times the product of these likelihoods.

If $W_{ij}=w_i+w_j$ on edges for real node weights, both laws have the local and pairwise
Markov properties: full conditionals depend only on neighbours, and nonadjacent genes are
conditionally independent given the rest. The prior conditional log odds of association are
$h$ plus $β_1$ times the weight of incident edges to associated neighbours minus $β_0$ times
the weight to non-associated neighbours. The posterior adds $\log(f_i(+1)/f_i(-1))$.

Iterated conditional modes keeps the current label on ties. Each update maximises the
conditional mass, never decreases posterior mass and strictly increases it on a change.
Repeating a scan visiting all genes reaches a fixed point in finitely many scans, with no
strictly improving one-gene change. Calling genes with marginal posterior probability
$p_i>1/2$ minimises expected total per-gene zero–one loss. In any decreasing order of $p_i$,
the largest prefix of length $0 ≤ k ≤ n$ whose mean of $1-p_i$ is at most $α ≥ 0$ has
posterior expected false discovery proportion at most $α$. The empty prefix has rate zero.

Source: [M. Chen, J. Cho and H. Zhao, *Incorporating biological pathways via a Markov random
field model in genome-wide association studies*, PLoS Genetics 7(4), e1001353 (2011)
(Eqs. (1)–(10), Proposition 1 and Text S1)][chen2011pathways] (not read; unverified).
The tie and empty-prefix conventions are explicit here; all conclusions are proved here. -/
theorem pathwayConditionals :
    let prior := law G W h β₀ β₁ 1
    (∑ x, prior x) = 1 ∧
    (β₀ = 0 → β₁ = 0 → ∀ x, prior x = ∏ i, (if x i then exp h else 1) / (1 + exp h)) ∧
    (∀ w : Fin n → ℝ, (∀ i j, G.Adj i j → (W s(i, j) : ℝ) = w i + w j) →
      LocalMarkov G prior ∧ PairwiseMarkov G prior ∧ ∀ x i,
        logOdds G prior x i = h + β₁ * (∑ j ∈ G.neighborFinset i, if x j then w i + w j else 0) -
          β₀ * (∑ j ∈ G.neighborFinset i, if x j then 0 else w i + w j)) ∧
    ∀ f : Fin n → Bool → ℝ, (∀ i b, 0 < f i b) →
      let post := law G W h β₀ β₁ f
      (∑ x, post x) = 1 ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x, post x = c * (prior x * ∏ i, f i (x i))) ∧
      (∀ w : Fin n → ℝ, (∀ i j, G.Adj i j → (W s(i, j) : ℝ) = w i + w j) →
        LocalMarkov G post ∧ PairwiseMarkov G post ∧ ∀ x i,
          logOdds G post x i = logOdds G prior x i + log (f i true / f i false)) ∧
      (∀ x i, let z := icmStep post x i
              post x ≤ post z ∧ (z ≠ x → post x < post z) ∧
                ∀ b, post (update x i b) / marginal post {i}ᶜ x ≤ post z / marginal post {i}ᶜ x) ∧
      (∀ L : List (Fin n), (∀ i, i ∈ L) → ∀ x,
        let sweep := fun z => L.foldl (icmStep post) z
        ∃ k : ℕ, let z := sweep^[k] x
                 sweep z = z ∧ ∀ i b, post (update z i b) ≤ post z) ∧
      (∀ d, risk post (fun i => decide (1 / 2 < associated post i)) ≤ risk post d) ∧
      (∃ σ : Equiv.Perm (Fin n), Antitone (associated post ∘ σ)) ∧
      ∀ α : ℝ, 0 ≤ α → ∀ σ : Equiv.Perm (Fin n), Antitone (associated post ∘ σ) →
        let q := associated post ∘ σ
        let k := bayesFDRCount q α
        IsGreatest {j | j ≤ n ∧ posteriorExpectedFDR q (firstCalls n j) ≤ α} k ∧
          expectedFDP post σ (firstCalls n k) ≤ α := by
  refine ⟨law_sum G W h β₀ β₁ 1, ?_, ?_, fun F hF => ?_⟩
  · intro h₀ h₁ x
    subst β₀ β₁
    exact independent G W h x
  · intro w hw
    obtain ⟨hl, hp⟩ := markov G W h β₀ β₁ 1
    refine ⟨hl, hp, fun x i => ?_⟩
    simpa using odds G W h β₀ β₁ 1 w hw x i
  · let P := law G W h β₀ β₁ F
    have hs := law_sum G W h β₀ β₁ F
    refine ⟨hs, posterior G W h β₀ β₁ F hF, ?_, ?_, icm_stops P, bayes P hs, ?_, topCalls P hs⟩
    · intro w hw
      obtain ⟨hl, hp⟩ := markov G W h β₀ β₁ F
      refine ⟨hl, hp, fun x i => ?_⟩
      simp [odds G W h β₀ β₁ _ w hw, log_div (hF i true).ne' (hF i false).ne']
    · intro x i
      obtain ⟨hle, hlt, hopt⟩ := step_spec P x i
      exact ⟨hle, hlt, fun b => div_le_div_of_nonneg_right (hopt b)
        (marginal_pos P (law_pos G W h β₀ β₁ F) _ _).le⟩
    · exact ⟨_, Tuple.monotone_sort (fun i => OrderDual.toDual (associated P i))⟩

end Biology.StatisticalGenetics.PathwayMRF
