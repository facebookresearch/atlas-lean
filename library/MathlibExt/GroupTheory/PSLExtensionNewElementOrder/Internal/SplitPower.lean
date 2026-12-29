/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Dvd
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Continue

/-!
# Extraction of binomial terms

Over an infinite field, `extract` isolates a term with nonzero binomial coefficient in a vanishing
sum of powers of affine forms with nonzero slopes. The parameters may avoid the finitely many
zeroes of the affine forms. The version for independent parameters is `many`. An admissible choice
with equal total exponents on the two sides gives `CanSplit`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.SplitPower

open Polynomial

variable {p n t : ℕ} {K : Type} [Field K]

variable {ι : Type} {s : Finset ι}

/-- Over an infinite field, if a weighted sum of `t`-th powers of affine forms with nonzero slopes
vanishes away from their zeroes, extract the term of index `n ≤ t` when its binomial coefficient is
nonzero. -/
lemma extract [Infinite K] (u v w : ι → K) (hu : ∀ i ∈ s, u i ≠ 0) (hn : n ≤ t)
    (hc : (t.choose n : K) ≠ 0)
    (hz : ∀ a : K, (∀ i ∈ s, a * u i + v i ≠ 0) →
      ∑ i ∈ s, w i * (a * u i + v i) ^ t = 0) :
    ∑ i ∈ s, w i * (u i ^ n * v i ^ (t - n)) = 0 := by
  classical
  let f (i : ι) := C (w i * u i ^ t) * (X + C (v i / u i)) ^ t
  have h : ∑ i ∈ s, f i = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (s.finite_toSet.image (fun i => -(v i / u i)))).mono
    intro a ha
    have hv (i) (hi : i ∈ s) : a * u i + v i ≠ 0 := by
      intro he
      apply ha.2
      refine ⟨i,hi,?_⟩
      change -(v i / u i) = a
      rw [← neg_div,div_eq_iff (hu i hi)]
      exact (eq_neg_of_add_eq_zero_left he).symm
    change eval a _ = eval a 0
    rw [eval_finsetSum,eval_zero]
    refine (Finset.sum_congr rfl ?_).trans (hz a hv)
    intro i hi
    unfold f
    rw [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,mul_assoc,← mul_pow,
      mul_add,mul_div_cancel₀ _ (hu i hi),mul_comm (u i) a]
  have hh := congrArg (fun g : K[X] => g.coeff n) h
  change (∑ i ∈ s, f i).coeff n = (0 : K[X]).coeff n at hh
  rw [finsetSum_coeff, coeff_zero] at hh
  apply (mul_eq_zero.mp (show (∑ i ∈ s, w i * (u i ^ n * v i ^ (t-n))) * (t.choose n : K) = 0
    from ?_)).resolve_right hc
  rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl ?_).trans hh
  intro i hi
  unfold f
  rw [coeff_C_mul,coeff_X_add_C_pow, div_pow,show u i ^ t = u i ^ n * u i ^ (t-n) by
    rw [← pow_add,Nat.add_sub_of_le hn]]
  have hne := pow_ne_zero (t-n) (hu i hi)
  field_simp

/-- A split with equal total exponents on both sides and no selected binomial coefficient divisible
by `p`. -/
def CanSplit (p : ℕ) (S : Finset (Fin n)) (e : Fin n → ℕ) :=
  ∃ r : Fin n → ℕ, (∀ i ∈ S, r i ≤ e i ∧ ¬p ∣ (e i).choose (r i)) ∧
    ∑ i ∈ S, r i = ∑ i ∈ S, (e i - r i)

/-- Allocate a natural number not exceeding the sum of finitely many capacities among them. -/
lemma allocate (S : Finset (Fin n)) (e : Fin n → ℕ) (t : ℕ) (ht : t ≤ ∑ i ∈ S, e i) :
    ∃ r : Fin n → ℕ, (∀ i ∈ S, r i ≤ e i) ∧ (∑ i ∈ S, r i) = t := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨0,by simp,by simp only [Finset.sum_empty] at *; omega⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at ht
    obtain ⟨r,hr,hR⟩ := ih (t - e a) (by omega)
    refine ⟨Function.update r a (min t (e a)),?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i; simp
      rw [Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ h))]
      exact hr _ h
    rw [Finset.sum_insert ha,Function.update_self]
    have he : ∑ i ∈ S, Function.update r a (min t (e a)) i = ∑ i ∈ S, r i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi)) _ _
    rw [he,hR]; omega

/-- For prime `p`, exponents below `p` on `S` with even total have a nonvanishing split. -/
lemma small_split [Fact p.Prime] (S : Finset (Fin n)) (e : Fin n → ℕ) (he : ∀ i ∈ S, e i < p)
    (hs : Even (∑ i ∈ S, e i)) : CanSplit p S e := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨r,hr,hR⟩ := allocate S e t (by omega)
  refine ⟨r,fun i hi => ⟨hr i hi,?_⟩,?_⟩
  · have hp := (Fact.out : p.Prime)
    exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (he i hi) (hr i hi))
  have h : (∑ i ∈ S, (e i - r i)) + (∑ i ∈ S, r i) = ∑ i ∈ S, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hr i hi)
  omega

/-- Over an infinite field of characteristic `p`, nonzero affine slopes and vanishing for all
independent parameters avoiding the zeroes allow extraction at admissible indices with nonzero
binomial coefficients. -/
lemma many [Infinite K] [CharP K p] (u v : ι → K) (hu : ∀ i ∈ s, u i ≠ 0)
    (e r : Fin n → ℕ) (S : Finset (Fin n))
    (hr : ∀ i ∈ S, r i ≤ e i ∧ ¬ p ∣ (e i).choose (r i)) (w : ι → K)
    (hz : ∀ a : Fin n → K, (∀ i ∈ S, ∀ j ∈ s, a i * u j + v j ≠ 0) →
      (∑ j ∈ s, w j * ∏ i ∈ S, (a i * u j + v j) ^ e i) = 0) :
    (∑ j ∈ s, w j * ∏ i ∈ S, (u j ^ r i * v j ^ (e i - r i))) = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simpa using hz 0 (by simp)
  | insert k S hk ih =>
    have hrk := hr k (Finset.mem_insert_self _ _)
    let W (j : ι) := w j * (u j ^ r k * v j ^ (e k - r k))
    have hz' (a : Fin n → K) (ha : ∀ i ∈ S, ∀ j ∈ s, a i * u j + v j ≠ 0) :
        (∑ j ∈ s, W j * ∏ i ∈ S, (a i * u j + v j) ^ e i) = 0 := by
      let V (j : ι) := w j * ∏ i ∈ S, (a i * u j + v j) ^ e i
      have hh (b : K) (hb : ∀ j ∈ s, b * u j + v j ≠ 0) : ∑ j ∈ s,
        V j * (b * u j + v j) ^ e k = 0 := by
        have hc : ∀ i ∈ insert k S, ∀ j ∈ s, Function.update a k b i * u j + v j ≠ 0 := by
          intro i hi j hj
          rcases Finset.mem_insert.mp hi with he | he
          · subst i; simpa using hb j hj
          rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ he))]; exact ha i he j hj
        refine (Finset.sum_congr rfl ?_).trans (hz _ hc)
        intro j _
        rw [Finset.prod_insert hk,Function.update_self]
        unfold V; rw [mul_assoc, mul_comm _ ((b * u j + v j)^e k)]
        congr 2
        exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne
          (show i ≠ k from fun e => hk (e ▸ hi))]
      have h := extract u v V hu hrk.1 (fun h => hrk.2 ((CharP.cast_eq_zero_iff K p _).mp h)) hh
      refine (Finset.sum_congr rfl ?_).trans h
      intro j _; unfold W V; exact mul_right_comm _ _ _
    have h := ih (fun i hi => hr _ (Finset.mem_insert_of_mem hi)) W hz'
    simpa only [Finset.prod_insert hk, W,mul_assoc] using h

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.SplitPower
