/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
import MathlibExt.Combinatorics.Coding.SingletonGroupTesting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonadaptive group testing with heterogeneous infection priors

$N$ individuals are infected independently, individual $i$ with probability $p_i$. A test
matrix with $T$ rows (the convention of `Cslib.CodingTheory.GroupTesting`: a row is a pool, and
it tests positive when it has a one at an infected individual, the Boolean OR outcome of
`MathlibExt.Combinatorics.Coding.SingletonGroupTesting.outcome`) is applied once, and a decoder
guesses the infection vector from the $T$ outcomes.

* `prior`, `decoderError`, `optimalError`: the prior probability of an infection vector, the
  error probability of a decoder, and the least error probability over all decoders.
* `optimalError_monotone`: when the priors lie in $[0, 1]$ and $p_j \le \tfrac12$, lowering
  $p_j$ to any $p'_j \in [0, p_j]$ does not increase the least error, and, for $N \ge 1$, the
  least error with priors in $[0, \tfrac12]$ lies between its values at the constant vectors
  $\min_i p_i$ and $\max_i p_i$.

The proof compares most-probable-state decoders for the old and the new priors.
-/

public section

open Finset

namespace Domains.Biology.Epidemiology.NonadaptiveGroupTesting

variable {N T : ℕ}

/-- **Prior probability of an infection vector.** For $N$ individuals infected independently,
individual $i$ with probability $p_i$, an infection vector $x \in \{0, 1\}^N$ (with $x_i = 1$ when
$i$ is infected) has probability $\prod_i p_i^{x_i}(1 - p_i)^{1 - x_i}$. The formula is taken for
every real vector $p$.

Source: as defined on the repository page [Test-count lower bound for nonadaptive group testing
with heterogeneous infection
priors](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-and-network-epidemic-models/group-testing-under-community-spread/test-count-lower-bound-for-nonadaptive-group-testing-with-heterogeneous-infection-priors.md),
which credits [S. R. Srinivasavaradhan, P. Nikolopoulos, C. Fragouli and S. Diggavi, *Dynamic
group testing to control and monitor disease progression in a population* (Theorems 1–3 and
Corollaries 1–2)][srinivasavaradhan2021dynamic] (not read; unverified). -/
def prior (p : Fin N → ℝ) (x : Fin N → Bool) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

/-- The pool outcomes of an infection vector: the Boolean OR outcome of `G` on the set of
infected individuals. -/
private def outcome (G : Matrix (Fin T) (Fin N) Bool) (x : Fin N → Bool) : Fin T → Bool :=
  MathlibExt.Combinatorics.Coding.SingletonGroupTesting.outcome G (univ.filter fun i => x i = true)

private lemma outcome_eq_true_iff' (G : Matrix (Fin T) (Fin N) Bool) (x : Fin N → Bool)
    (t : Fin T) : outcome G x t = true ↔ ∃ i, G t i = true ∧ x i = true :=
  (MathlibExt.Combinatorics.Coding.SingletonGroupTesting.outcome_eq_true_iff G _ t).trans <| by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hx, hG⟩ => ⟨i, hG, hx⟩, fun ⟨i, hG, hx⟩ => ⟨i, hx, hG⟩⟩

/-- **Error probability of a decoder.** For a test matrix $G$ with $T$ rows and $N$ columns,
priors $p_1, \dots, p_N$ and a decoder $d$, a map from outcome vectors in $\{0, 1\}^T$ to
infection vectors in $\{0, 1\}^N$, the error probability is the total prior probability of the
infection vectors $x$ that $d$ does not recover from their own outcomes: the sum of
$\prod_i p_i^{x_i}(1 - p_i)^{1 - x_i}$ over the $x$ with $d(y(x)) \ne x$, where $y(x)_t = 1$
exactly when row $t$ of $G$ has a one at some $i$ with $x_i = 1$.

Source: as defined on the repository page [Test-count lower bound for nonadaptive group testing
with heterogeneous infection
priors](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-and-network-epidemic-models/group-testing-under-community-spread/test-count-lower-bound-for-nonadaptive-group-testing-with-heterogeneous-infection-priors.md),
which credits [S. R. Srinivasavaradhan, P. Nikolopoulos, C. Fragouli and S. Diggavi, *Dynamic
group testing to control and monitor disease progression in a population* (Theorems 1–3 and
Corollaries 1–2)][srinivasavaradhan2021dynamic] (not read; unverified). -/
noncomputable def decoderError (G : Matrix (Fin T) (Fin N) Bool) (p : Fin N → ℝ)
    (d : (Fin T → Bool) → Fin N → Bool) : ℝ :=
  ∑ x, if d (outcome G x) = x then 0 else prior p x

/-- **Least error probability of nonadaptive group testing.** For a test matrix $G$ with $T$
rows and $N$ columns and priors $p_1, \dots, p_N$, the least error probability $P_e^*(G, p)$ is
the minimum, over all decoders from outcome vectors in $\{0, 1\}^T$ to infection vectors in
$\{0, 1\}^N$, of the error probability; there are finitely many decoders.

Source: as defined on the repository page [Test-count lower bound for nonadaptive group testing
with heterogeneous infection
priors](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-and-network-epidemic-models/group-testing-under-community-spread/test-count-lower-bound-for-nonadaptive-group-testing-with-heterogeneous-infection-priors.md),
which credits [S. R. Srinivasavaradhan, P. Nikolopoulos, C. Fragouli and S. Diggavi, *Dynamic
group testing to control and monitor disease progression in a population* (Theorems 1–3 and
Corollaries 1–2)][srinivasavaradhan2021dynamic] (not read; unverified). -/
noncomputable def optimalError (G : Matrix (Fin T) (Fin N) Bool) (p : Fin N → ℝ) : ℝ :=
  (univ : Finset ((Fin T → Bool) → Fin N → Bool)).inf' univ_nonempty (decoderError G p)

/-! ### Proof of the monotonicity -/

/-- The prior mass of the coordinates other than `j`. -/
private def rest (p : Fin N → ℝ) (j : Fin N) (x : Fin N → Bool) : ℝ :=
  ∏ i ∈ univ.erase j, if x i then p i else 1 - p i

private lemma prior_eq (p : Fin N → ℝ) (j : Fin N) (x : Fin N → Bool) :
    prior p x = (if x j then p j else 1 - p j) * rest p j x :=
  (mul_prod_erase univ (fun i => if x i then p i else 1 - p i) (mem_univ j)).symm

private lemma rest_update_prior (p : Fin N → ℝ) (j : Fin N) (r : ℝ) (x : Fin N → Bool) :
    rest (Function.update p j r) j x = rest p j x := by
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

private lemma rest_update_state (p : Fin N → ℝ) (j : Fin N) (b : Bool) (x : Fin N → Bool) :
    rest p j (Function.update x j b) = rest p j x := by
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

private lemma rest_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (j : Fin N)
    (x : Fin N → Bool) : 0 ≤ rest p j x :=
  prod_nonneg fun i _ => by
    split_ifs
    · exact (hp i).1
    · linarith [(hp i).2]

private lemma sum_prior (p : Fin N → ℝ) : ∑ x, prior p x = 1 := by
  classical
  unfold prior
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  refine prod_eq_one fun i _ => ?_
  simp

/-- The probability of correct decoding, summed over outcomes. -/
private noncomputable def success (G : Matrix (Fin T) (Fin N) Bool) (p : Fin N → ℝ)
    (d : (Fin T → Bool) → Fin N → Bool) : ℝ :=
  ∑ y, if outcome G (d y) = y then prior p (d y) else 0

private lemma decoderError_eq (G : Matrix (Fin T) (Fin N) Bool) (p : Fin N → ℝ)
    (d : (Fin T → Bool) → Fin N → Bool) : decoderError G p d = 1 - success G p d := by
  classical
  have hsplit : ∀ x, (if d (outcome G x) = x then 0 else prior p x) =
      prior p x - if d (outcome G x) = x then prior p x else 0 := fun x => by
    split_ifs <;> ring
  have hfib : ∑ x, (if d (outcome G x) = x then prior p x else 0) = success G p d := by
    calc ∑ x, (if d (outcome G x) = x then prior p x else 0)
        = ∑ x, ∑ y, (if outcome G x = y ∧ d y = x then prior p x else 0) := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_eq_single (outcome G x)]
          · simp
          · intro y _ hy
            rw [ite_eq_right (fun h => hy h.1.symm)]
          · simp
      _ = ∑ y, ∑ x, (if outcome G x = y ∧ d y = x then prior p x else 0) := sum_comm
      _ = success G p d := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_eq_single (d y)]
          · simp
          · intro x _ hx
            rw [ite_eq_right (fun h => hx h.2.symm)]
          · simp
  rw [decoderError, sum_congr rfl fun x _ => hsplit x, sum_sub_distrib, sum_prior, hfib]

/-- A decoder that maps each outcome to a most probable infection vector producing it. -/
private lemma exists_map_decoder (G : Matrix (Fin T) (Fin N) Bool) (p : Fin N → ℝ) :
    ∃ d : (Fin T → Bool) → Fin N → Bool, ∀ y x, outcome G x = y →
      outcome G (d y) = y ∧ prior p x ≤ prior p (d y) := by
  classical
  have h : ∀ y : Fin T → Bool, ∃ z : Fin N → Bool, ∀ x, outcome G x = y →
      outcome G z = y ∧ prior p x ≤ prior p z := by
    intro y
    by_cases hne : (univ.filter fun x => outcome G x = y).Nonempty
    · obtain ⟨z, hz, hmax⟩ := exists_max_image _ (prior p) hne
      exact ⟨z, fun x hx => ⟨(mem_filter.1 hz).2, hmax x (mem_filter.2 ⟨mem_univ x, hx⟩)⟩⟩
    · refine ⟨fun _ => false, fun x hx => absurd ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩ hne⟩
  choose d hd using h
  exact ⟨d, fun y x hx => hd y x hx⟩

/-- A most-probable-state decoder has the largest success. -/
private lemma success_le_of_map {G : Matrix (Fin T) (Fin N) Bool} {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {d : (Fin T → Bool) → Fin N → Bool}
    (hd : ∀ y x, outcome G x = y → outcome G (d y) = y ∧ prior p x ≤ prior p (d y))
    (e : (Fin T → Bool) → Fin N → Bool) : success G p e ≤ success G p d := by
  refine sum_le_sum fun y _ => ?_
  have hnn : ∀ x, 0 ≤ prior p x := fun x =>
    prod_nonneg fun i _ => by
      split_ifs
      · exact (hp i).1
      · linarith [(hp i).2]
  by_cases he : outcome G (e y) = y
  · obtain ⟨h1, h2⟩ := hd y (e y) he
    rw [ite_eq_left he, ite_eq_left h1]
    exact h2
  · rw [ite_eq_right he]
    split_ifs
    · exact hnn _
    · exact le_rfl

/-- Infecting `j` adds `j`'s pools to the outcome. -/
private lemma outcome_eq_or (G : Matrix (Fin T) (Fin N) Bool) {x : Fin N → Bool} {j : Fin N}
    (hx : x j = true) (t : Fin T) :
    outcome G x t = (outcome G (Function.update x j false) t || G t j) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, outcome_eq_true_iff', outcome_eq_true_iff']
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases hij : i = j
    · subst hij
      exact Or.inr hi
    · exact Or.inl ⟨i, hi, by rwa [Function.update_of_ne hij]⟩
  · rintro (⟨i, hi, hxi⟩ | hG)
    · by_cases hij : i = j
      · subst hij
        simp at hxi
      · exact ⟨i, hi, by rwa [Function.update_of_ne hij] at hxi⟩
    · exact ⟨j, hG, hx⟩

/-- If curing `j` changes the outcome, no state with `j` infected produces the cured outcome. -/
private lemma apply_eq_false_of_outcome {G : Matrix (Fin T) (Fin N) Bool} {x z : Fin N → Bool}
    {j : Fin N} (hx : x j = true)
    (hne : outcome G (Function.update x j false) ≠ outcome G x)
    (hz : outcome G z = outcome G (Function.update x j false)) : z j = false := by
  by_contra hzj
  have hzj' : z j = true := by simpa using hzj
  refine hne (funext fun t => ?_)
  rw [outcome_eq_or G hx t]
  by_cases hG : G t j = true
  · have : outcome G z t = true := (outcome_eq_true_iff' G z t).2 ⟨j, hG, hzj'⟩
    rw [← hz, this, hG]
    rfl
  · simp [hG]

private lemma optimalError_update_le {G : Matrix (Fin T) (Fin N) Bool} {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {j : Fin N} {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ p j)
    (hj : p j ≤ 1 / 2) : optimalError G (Function.update p j r) ≤ optimalError G p := by
  classical
  set p' := Function.update p j r with hp'
  obtain ⟨d, hd⟩ := exists_map_decoder G p
  -- the old decoder is optimal for `p`
  have hopt : optimalError G p = decoderError G p d := by
    refine le_antisymm (inf'_le _ (mem_univ d)) (le_inf' _ _ fun e _ => ?_)
    rw [decoderError_eq, decoderError_eq]
    linarith [success_le_of_map hp hd e]
  -- the new decoder cures `j` when that keeps the outcome
  let cured : (Fin T → Bool) → Fin N → Bool := fun y => Function.update (d y) j false
  let d' : (Fin T → Bool) → Fin N → Bool := fun y =>
    if d y j = true ∧ outcome G (cured y) = y then cured y else d y
  have hpj : p' j = r := by simp [hp']
  have hrest : ∀ x, rest p' j x = rest p j x := fun x => rest_update_prior p j r x
  have hR : ∀ x, 0 ≤ rest p j x := rest_nonneg hp j
  have hprior : ∀ x, prior p x = (if x j then p j else 1 - p j) * rest p j x :=
    prior_eq p j
  have hprior' : ∀ x, prior p' x = (if x j then r else 1 - r) * rest p j x := fun x => by
    rw [prior_eq p' j, hpj, hrest]
  have hpT : ∀ x : Fin N → Bool, x j = true → prior p x = p j * rest p j x := fun x hx => by
    rw [hprior x, hx]; rfl
  have hpF : ∀ x : Fin N → Bool, x j = false → prior p x = (1 - p j) * rest p j x := fun x hx => by
    rw [hprior x, hx]; rfl
  have hp'T : ∀ x : Fin N → Bool, x j = true → prior p' x = r * rest p j x := fun x hx => by
    rw [hprior' x, hx]; rfl
  have hp'F : ∀ x : Fin N → Bool, x j = false → prior p' x = (1 - r) * rest p j x :=
    fun x hx => by rw [hprior' x, hx]; rfl
  -- the change of each outcome's term
  let term : (Fin T → Bool) → ℝ := fun y => if outcome G (d y) = y then prior p (d y) else 0
  let term' : (Fin T → Bool) → ℝ := fun y => if outcome G (d' y) = y then prior p' (d' y) else 0
  let B := univ.filter fun y => d y j = true ∧ outcome G (cured y) ≠ y ∧ outcome G (d y) = y
  let φ : (Fin T → Bool) → Fin T → Bool := fun y => outcome G (cured y)
  have hcured_j : ∀ y, cured y j = false := fun y => by simp [cured]
  have hrest_cured : ∀ y, rest p j (cured y) = rest p j (d y) := fun y =>
    rest_update_state p j false (d y)
  have hterm_le : ∀ y, term y ≤ (if d y j = true then p j else 1 - p j) * rest p j (d y) := by
    intro y
    change (if outcome G (d y) = y then prior p (d y) else 0) ≤ _
    split_ifs with h1 h2
    · rw [hpT _ h2]
    · rw [hpF _ (by simpa using h2)]
    · exact mul_nonneg (by linarith [(hp j).1]) (hR _)
    · exact mul_nonneg (by linarith) (hR _)
  -- outside `B` the term does not decrease
  have hnotB : ∀ y, y ∉ B → term y ≤ term' y := by
    intro y hy
    simp only [B, mem_filter, mem_univ, true_and, not_and] at hy
    by_cases hA : d y j = true ∧ outcome G (cured y) = y
    · have hd'y : d' y = cured y := ite_eq_left hA
      have ht' : term' y = (1 - r) * rest p j (d y) := by
        change (if outcome G (d' y) = y then prior p' (d' y) else 0) = _
        rw [hd'y, ite_eq_left hA.2, hp'F _ (hcured_j y), hrest_cured]
      rw [ht']
      refine (hterm_le y).trans ?_
      rw [ite_eq_left hA.1]
      exact mul_le_mul_of_nonneg_right (by linarith) (hR _)
    · have hd'y : d' y = d y := ite_eq_right hA
      change (if outcome G (d y) = y then prior p (d y) else 0) ≤
        (if outcome G (d' y) = y then prior p' (d' y) else 0)
      rw [hd'y]
      split_ifs with hc
      · cases hdj : d y j
        · rw [hpF _ hdj, hp'F _ hdj]
          exact mul_le_mul_of_nonneg_right (by linarith) (hR _)
        · exact absurd (hy hdj (fun h => hA ⟨hdj, h⟩)) (by simp [hc])
      · exact le_rfl
  -- on `B` the loss is `(p j - r)` times the rest mass
  have hB : ∀ y ∈ B, term' y = term y - (p j - r) * rest p j (d y) := by
    intro y hy
    simp only [B, mem_filter, mem_univ, true_and] at hy
    have hd'y : d' y = d y := ite_eq_right fun h => hy.2.1 h.2
    change (if outcome G (d' y) = y then prior p' (d' y) else 0) =
      (if outcome G (d y) = y then prior p (d y) else 0) - _
    rw [hd'y, ite_eq_left hy.2.2, ite_eq_left hy.2.2, hpT _ hy.1, hp'T _ hy.1]
    ring
  -- the image of `B` gains at least that much
  have hφ : ∀ y ∈ B, φ y ∉ B ∧
      term (φ y) + (p j - r) * rest p j (d y) ≤ term' (φ y) := by
    intro y hy
    simp only [B, mem_filter, mem_univ, true_and] at hy
    obtain ⟨hdj, hne, hok⟩ := hy
    have hne' : outcome G (Function.update (d y) j false) ≠ outcome G (d y) := by
      rw [hok]; exact hne
    obtain ⟨h1, h2⟩ := hd (φ y) (cured y) rfl
    have hz : d (φ y) j = false := apply_eq_false_of_outcome hdj hne' h1
    refine ⟨fun hmem => ?_, ?_⟩
    · simp only [B, mem_filter, mem_univ, true_and] at hmem
      rw [hz] at hmem
      exact Bool.false_ne_true hmem.1
    · have hd'φ : d' (φ y) = d (φ y) :=
        ite_eq_right fun h => by rw [hz] at h; exact Bool.false_ne_true h.1
      change (if outcome G (d (φ y)) = φ y then prior p (d (φ y)) else 0) + _ ≤
        (if outcome G (d' (φ y)) = φ y then prior p' (d' (φ y)) else 0)
      rw [hd'φ, ite_eq_left h1, ite_eq_left h1, hpF _ hz, hp'F _ hz]
      -- the most probable state of the cured outcome carries at least the rest mass
      have hmass : rest p j (d y) ≤ rest p j (d (φ y)) := by
        rw [hpF _ (hcured_j y), hpF _ hz, hrest_cured] at h2
        exact le_of_mul_le_mul_left h2 (by linarith)
      nlinarith [hR (d y), hR (d (φ y))]
  have hinj : Set.InjOn φ B := by
    intro y hy y' hy' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, B] at hy hy'
    rw [← hy.2.2, ← hy'.2.2]
    funext t
    rw [outcome_eq_or G hy.1 t, outcome_eq_or G hy'.1 t]
    have := congrFun heq t
    simp only [φ, cured] at this
    rw [this]
  -- summing up
  have hsum : success G p d ≤ success G p' d' := by
    change ∑ y, term y ≤ ∑ y, term' y
    rw [← sum_filter_add_sum_filter_not univ (· ∈ B) term,
      ← sum_filter_add_sum_filter_not univ (· ∈ B) term']
    have hfB : univ.filter (· ∈ B) = B := by ext y; simp
    rw [hfB]
    set C := univ.filter fun y => y ∉ B
    have himg : B.image φ ⊆ C := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      simp only [C, mem_filter, mem_univ, true_and]
      exact (hφ y hy).1
    have hsplitC : ∑ y ∈ C, term' y - ∑ y ∈ C, term y ≥
        ∑ y ∈ B.image φ, (term' y - term y) := by
      rw [← sum_sub_distrib]
      refine sum_le_sum_of_subset_of_nonneg himg fun y hy _ => ?_
      simp only [C, mem_filter, mem_univ, true_and] at hy
      linarith [hnotB y hy]
    rw [sum_image hinj] at hsplitC
    have hBsum : ∑ y ∈ B, term' y = ∑ y ∈ B, term y - ∑ y ∈ B, (p j - r) * rest p j (d y) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl hB
    have hgain : ∑ y ∈ B, (p j - r) * rest p j (d y) ≤ ∑ y ∈ B, (term' (φ y) - term (φ y)) :=
      sum_le_sum fun y hy => by linarith [(hφ y hy).2]
    linarith
  calc optimalError G p' ≤ decoderError G p' d' := inf'_le _ (mem_univ d')
    _ = 1 - success G p' d' := decoderError_eq G p' d'
    _ ≤ 1 - success G p d := by linarith
    _ = optimalError G p := by rw [hopt, decoderError_eq]

private lemma optimalError_le_of_le {G : Matrix (Fin T) (Fin N) Bool} {p p' : Fin N → ℝ}
    (hp' : ∀ i, 0 ≤ p' i) (hle : ∀ i, p' i ≤ p i) (hp : ∀ i, p i ≤ 1 / 2) :
    optimalError G p' ≤ optimalError G p := by
  classical
  have key : ∀ S : Finset (Fin N),
      optimalError G (fun i => if i ∈ S then p' i else p i) ≤ optimalError G p := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      set q : Fin N → ℝ := fun i => if i ∈ S then p' i else p i with hq
      have hqa : q a = p a := by simp [hq, ha]
      have hupd : (fun i => if i ∈ insert a S then p' i else p i) = Function.update q a (p' a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          simp [hq, mem_insert, hi]
      have hq01 : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => by
        simp only [hq]
        split_ifs
        · exact ⟨hp' i, by linarith [hle i, hp i]⟩
        · exact ⟨(hp' i).trans (hle i), by linarith [hp i]⟩
      rw [hupd]
      exact (optimalError_update_le hq01 (hp' a) (hqa ▸ hle a) (hqa ▸ hp a)).trans ih
  simpa using key univ

/-- **Monotonicity of the least group-testing error in the priors.** Let $G$ be a test matrix with
$T$ rows and $N$ columns, and write $P_e^*(G, p)$ for the least error probability with priors
$p = (p_1, \dots, p_N)$, the minimum over all decoders.

1. Let $p_1, \dots, p_N$ lie in $[0, 1]$, let $p_j \le \tfrac12$ and $0 \le p'_j \le p_j$. Lowering
   the $j$-th prior to $p'_j$, with all other priors equal, does not increase the least error:
   $P_e^*(G, p') \le P_e^*(G, p)$.
2. Hence, for $N \ge 1$ and priors in $[0, \tfrac12]$,
   $P_e^*(G, p_{\min}) \le P_e^*(G, p) \le P_e^*(G, p_{\max})$, where $p_{\min}$ and $p_{\max}$ are
   the constant vectors at $\min_i p_i$ and $\max_i p_i$.

Allowing the priors other than $p_j$ in part 1 to be any numbers in $[0, 1]$ is introduced here.

Source: as stated on the repository page [Test-count lower bound for nonadaptive group testing
with heterogeneous infection
priors](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-and-network-epidemic-models/group-testing-under-community-spread/test-count-lower-bound-for-nonadaptive-group-testing-with-heterogeneous-infection-priors.md),
which credits [S. R. Srinivasavaradhan, P. Nikolopoulos, C. Fragouli and S. Diggavi, *Dynamic
group testing to control and monitor disease progression in a population* (Theorems 1–3 and
Corollaries 1–2)][srinivasavaradhan2021dynamic] (not read; unverified). -/
theorem optimalError_monotone (G : Matrix (Fin T) (Fin N) Bool) :
    (∀ (p : Fin N → ℝ) (j : Fin N) (r : ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 0 ≤ r → r ≤ p j →
      p j ≤ 1 / 2 → optimalError G (Function.update p j r) ≤ optimalError G p) ∧
    ∀ (p : Fin N → ℝ) (hN : (univ : Finset (Fin N)).Nonempty), (∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) →
      optimalError G (fun _ => univ.inf' hN p) ≤ optimalError G p ∧
        optimalError G p ≤ optimalError G (fun _ => univ.sup' hN p) := by
  refine ⟨fun p j r hp hr hrj hj => optimalError_update_le hp hr hrj hj, fun p hN hp => ⟨?_, ?_⟩⟩
  · obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' hN p
    exact optimalError_le_of_le (fun _ => by rw [hi₀]; exact (hp i₀).1)
      (fun i => inf'_le p (mem_univ i)) fun i => (hp i).2
  · obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' hN p
    exact optimalError_le_of_le (fun i => (hp i).1) (fun i => le_sup' p (mem_univ i))
      fun _ => by rw [hi₀]; exact (hp i₀).2

end Domains.Biology.Epidemiology.NonadaptiveGroupTesting
