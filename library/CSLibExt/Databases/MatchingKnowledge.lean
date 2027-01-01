/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Matching
public import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How many rows of a matching relation does a message determine?

`knowledgeBound` bounds the uniform mean of the number of rows common to every relation
sending the observed message. Comparing permutations with those of one such relation
bounds the size of a message fiber. Averaging the resulting information bound uses the
Shannon entropy of the message distribution, in bits.
-/

@[expose] public section

open Finset InformationTheory

namespace Cslib.Databases.Matching

variable {n k : ℕ} [NeZero n] {A : Type*}

/-- For a message `v` in the image of `m`, the known tuples are the rows of arity `k + 1`
that occur in every matching relation sending `v`. Outside the image the universal condition
is vacuous, so this gives all tuples. Only observed messages enter the expectation. -/
noncomputable def known (m : MatchingRelation n k → A) (v : A) :
    Finset (Fin (k + 1) → Fin n) := by
  classical
  exact univ.filter fun t ↦ ∀ S, m S = v → t ∈ S.val

-- A forced row fixes one argument of each of the k permutations. Translating by the
-- permutations of R leaves only permutations supported on the remaining arguments.
private lemma fiber_bound [DecidableEq A] (m : MatchingRelation n k → A)
    (R : MatchingRelation n k) :
    (known m (m R)).card ≤ n ∧
      (univ.filter fun S ↦ m S = m R).card ≤ (n - (known m (m R)).card).factorial ^ k := by
  let K := known m (m R)
  let B := K.image fun t ↦ t 0
  have forced {t} (ht : t ∈ K) (S) (hs : m S = m R) : t ∈ S.val :=
    have hall : ∀ T, m T = m R → t ∈ T.val := by simpa [K, known] using ht
    hall S hs
  have count : B.card = K.card := by
    apply card_image_of_injOn
    intro s hs t ht eq
    exact congrArg Subtype.val ((R.property 0).1
      (a₁ := ⟨s, forced hs R rfl⟩) (a₂ := ⟨t, forced ht R rfl⟩) eq)
  have le : K.card ≤ n := by simpa [count] using B.card_le_univ
  refine ⟨le, ?_⟩
  let σ := (permutationEquiv n k).symm
  have row_eq {t} (ht : t ∈ K) (S) (hs : m S = m R) (j : Fin k) :
      t j.succ = σ S j (t 0) := by
    apply (mem_permutationEquiv_iff (σ S) t).mp
    simpa only [σ, Equiv.apply_symm_apply] using forced ht S hs
  let shift := fun (S : MatchingRelation n k) (j : Fin k) ↦ (σ R j)⁻¹ * σ S j
  calc
    _ ≤ (Fintype.piFinset fun _ : Fin k ↦ permsOfFinset Bᶜ).card := by
      apply card_le_card_of_injOn shift
      · intro S hs
        refine Fintype.mem_piFinset.mpr fun j ↦ mem_perms_of_finset_iff.mpr ?_
        intro x moved
        apply mem_compl.mpr
        intro hx
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        apply moved
        change (σ R j).symm (σ S j (t 0)) = t 0
        rw [← row_eq ht S (mem_filter.mp hs).2 j, row_eq ht R rfl j, Equiv.symm_apply_apply]
      · intro S _ T _ e
        exact σ.injective (funext fun j ↦ mul_left_cancel (congrFun e j))
    _ = _ := by rw [Fintype.card_piFinset_const, card_perms_of_finset, card_compl,
        Fintype.card_fin, count]

-- The geometric mean of the first a positive integers does not decrease when extended.
private lemma factorial_powers {a b : ℕ} (h : a ≤ b) :
    a.factorial ^ b ≤ b.factorial ^ a := by
  calc
    _ = a.factorial ^ a * a.factorial ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ ≤ a.factorial ^ a * (a ^ a) ^ (b - a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.factorial_le_pow a) _)
    _ = (a.factorial * a ^ (b - a)) ^ a := by rw [pow_right_comm a, mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.factorial_mul_pow_sub_le_factorial h) _

private lemma message_mass {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq A]
    (m : Ω → A) (v : A) :
    (((PMF.uniformFintype Ω).map m) v).toReal =
      ((univ.filter fun S ↦ m S = v).card : ℝ) / Fintype.card Ω := by
  rw [PMF.toReal_map_apply_of_fintype]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, sum_boole, div_eq_mul_inv, mul_comm]

-- A fiber of size d contributes d copies of -log₂(d/N). For an unused symbol both
-- sides of the termwise identity vanish, without any logarithm law at zero.
private lemma message_entropy {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A]
    (m : Ω → A) :
    (∑ S, -Real.logb 2 (((PMF.uniformFintype Ω).map m) (m S)).toReal) / Fintype.card Ω =
      shannonEntropy ((PMF.uniformFintype Ω).map m) := by
  classical
  rw [← sum_fiberwise' univ m (fun v ↦ -Real.logb 2 (((PMF.uniformFintype Ω).map m) v).toReal),
    Finset.sum_div, shannonEntropy, Finset.sum_div]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_const, nsmul_eq_mul, message_mass, Real.negMulLog_def, Real.logb]
  ring

-- If t rows are forced by the observed message, its fiber has size d with
-- d^n ≤ N^(n-t). Thus the message carries at least t/n of the input information.
private lemma forced_information (m : MatchingRelation n k → A) (R : MatchingRelation n k) :
    ((known m (m R)).card : ℝ) * Real.logb 2 (Fintype.card (MatchingRelation n k)) ≤
      n * -Real.logb 2 (((PMF.uniformFintype (MatchingRelation n k)).map m) (m R)).toReal := by
  classical
  let N := Fintype.card (MatchingRelation n k)
  let d := (univ.filter fun S ↦ m S = m R).card
  let t := (known m (m R)).card
  obtain ⟨ht, hd⟩ := fiber_bound m R
  have pd : 0 < d := card_pos.mpr ⟨R, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have pN : 0 < N := Fintype.card_pos
  have power : d ^ n ≤ N ^ (n - t) := by
    refine (Nat.pow_le_pow_left hd n).trans ?_
    unfold N
    rw [card_matchingRelation, pow_right_comm _ k n, pow_right_comm _ k (n - t)]
    exact Nat.pow_le_pow_left (factorial_powers (Nat.sub_le n t)) k
  have logs := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show 0 < (d : ℝ) ^ n by positivity)
    (show (d : ℝ) ^ n ≤ (N : ℝ) ^ (n - t) by exact_mod_cast power)
  rw [Real.logb_pow, Real.logb_pow, Nat.cast_sub ht] at logs
  rw [message_mass]
  change (t : ℝ) * Real.logb 2 N ≤ n * -Real.logb 2 ((d : ℝ) / N)
  rw [Real.logb_div (by positivity) (by positivity)]
  linarith only [logs]

/-- A uniformly sampled matching relation on `n ≥ 2` values with `k + 1 ≥ 2` columns
has positive Shannon entropy, equal to $k \log_2(n!)$ bits. -/
theorem entropy_matchingRelation (hn : 2 ≤ n) (hk : 1 ≤ k) :
    shannonEntropy (PMF.uniformFintype (MatchingRelation n k)) =
      k * Real.logb 2 n.factorial ∧
    0 < shannonEntropy (PMF.uniformFintype (MatchingRelation n k)) := by
  rw [(shannonEntropy_eq_logb_card_iff _).mpr rfl, card_matchingRelation, Nat.cast_pow,
    Real.logb_pow]
  exact ⟨rfl, mul_pos (Nat.cast_pos.mpr hk)
    (Real.logb_pos one_lt_two (Nat.one_lt_cast.mpr (Nat.one_lt_factorial.mpr hn)))⟩

/-- **Knowledge bound for one matching relation.** On a domain of size $n \ge 2$, sample a
matching relation $S$ of arity $k+1 \ge 2$ uniformly among the $(n!)^k$ possibilities. Let
`m` be any deterministic message into a finite alphabet $A$. If $f \ge 0$ and
$\log_2 |A| \le f k \log_2(n!)$, the expected number of rows common to all relations
sending `m S` is at most $fn$. The expectation is the sum divided by the number of relations.
The nonnegativity of $f$ is explicit for the bit budget, though the alphabet bound and positive
input entropy already imply it.

Source: [P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*
(authors' copy, §3.2.1, Lemma 3.7, p. 7)][beame2013communication] (not read; unverified).

Source: [P. Koutris, *Query Processing for Massively Parallel Systems* (§4.2.1, Lemma 4.2.5
and Proposition 4.2.6, pp. 40–42, case $m_j=n$)][koutris2015query] (not read; unverified). -/
theorem knowledgeBound [Fintype A] (hn : 2 ≤ n) (hk : 1 ≤ k) (m : MatchingRelation n k → A)
    {f : ℝ} (_hf : 0 ≤ f)
    (budget : Real.logb 2 (Fintype.card A) ≤ f * (k * Real.logb 2 n.factorial)) :
    (∑ S, ((known m (m S)).card : ℝ)) / Fintype.card (MatchingRelation n k) ≤ f * n := by
  let U := PMF.uniformFintype (MatchingRelation n k)
  let H := Real.logb 2 (Fintype.card (MatchingRelation n k))
  have hU : shannonEntropy U = H := (shannonEntropy_eq_logb_card_iff U).mpr rfl
  obtain ⟨entropy, pos⟩ := entropy_matchingRelation hn hk
  have hH : 0 < H := hU ▸ pos
  have cost : shannonEntropy (U.map m) ≤ f * H := by
    rw [← hU, entropy]
    exact (shannonEntropy_le_logb_card _).trans budget
  apply le_of_mul_le_mul_right _ hH
  calc
    _ ≤ n * shannonEntropy (U.map m) := by
      rw [← message_entropy m, div_mul_eq_mul_div, ← mul_div_assoc, sum_mul, mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun S _ ↦ forced_information m S)
        (Nat.cast_nonneg _)
    _ ≤ n * (f * H) := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)
    _ = _ := by ring

end Cslib.Databases.Matching
