/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.RemainderSetBoundsPrimeCounting

/-!
# Largest denominators of Egyptian fractions for 1 have density one (Erdős Problem 292)

Erdős Problem 292: let `A` be the set of `n` such that `1 = 1/m₁ + ⋯ + 1/m_k` for some `1 ≤ m₁ < ⋯ <
m_k = n`. Does `A` have density `1`? `largestUnitDenominatorsDensityOne_holds` proves that it does.

Source: T. F. Bloom, Erdős Problems, Problem #292, https://www.erdosproblems.com/292 (status
PROVED); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 35. UnsolvedMath record UM-30006809 (`EP-292`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"Explore `A`" is open-ended; the density question is stated, with natural density over `[1, N]`.
Compared with the formal-conjectures statement `ErdosProblems/292.lean` (equivalent; no code
imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292Wanted

open Filter Topology

/-- `n` is the largest denominator of some `1 = 1/m₁ + ⋯ + 1/m_k` with
`1 ≤ m₁ < ⋯ < m_k = n`. -/
def IsLargestUnitDenominator (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1

/-- Erdős Problem 292: the set `A` of such `n` has natural density `1`. -/
def largestUnitDenominatorsDensityOne : Prop :=
  Tendsto (fun N : ℕ => (({n | IsLargestUnitDenominator n} ∩ Set.Icc 1 N).ncard : ℝ) / N)
    atTop (𝓝 1)

section Helpers

/-- Every multiple `c / D` in `[α, β]` is a sum of reciprocals of distinct divisors `t ≤ N`
of `D`. -/
private def Rep (D N : ℕ) (α β : ℚ) : Prop :=
  ∀ c : ℕ, α ≤ (c : ℚ) / D → (c : ℚ) / D ≤ β →
    ∃ T : Finset ℕ, (∀ t ∈ T, t ∣ D ∧ 0 < t ∧ t ≤ N) ∧ ∑ t ∈ T, (1 : ℚ) / t = c / D

private theorem Rep.mono {D N N' : ℕ} {α α' β β' : ℚ} (h : Rep D N α β) (hN : N ≤ N') (hα : α ≤ α')
    (hβ : β' ≤ β) : Rep D N' α' β' := by
  intro c h1 h2
  obtain ⟨T, hT, hsum⟩ := h c (hα.trans h1) (h2.trans hβ)
  exact ⟨T, fun t ht => ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.trans hN⟩, hsum⟩

/-- Binary expansions: every `c / 2^a` with `c < 2^(a+1)` is a sum of reciprocals of distinct
divisors of `2^a`. -/
private theorem exists_binary (a : ℕ) : ∀ c : ℕ, c < 2 ^ (a + 1) →
    ∃ T : Finset ℕ, (∀ t ∈ T, t ∣ 2 ^ a ∧ 0 < t) ∧ ∑ t ∈ T, (1 : ℚ) / t = c / 2 ^ a := by
  induction a with
  | zero =>
    intro c hc
    interval_cases c
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ a ih =>
    intro c hc
    obtain ⟨c', rfl | rfl⟩ := Nat.even_or_odd' c
    · obtain ⟨T, hT, hsum⟩ := ih c' (by rw [pow_succ] at hc; omega)
      refine ⟨T, fun t ht => ⟨(hT t ht).1.trans (pow_dvd_pow 2 (Nat.le_succ a)), (hT t ht).2⟩, ?_⟩
      rw [hsum, pow_succ]; push_cast; field_simp
    · obtain ⟨T, hT, hsum⟩ := ih c' (by rw [pow_succ] at hc; omega)
      have hnot : 2 ^ (a + 1) ∉ T := by
        intro hm
        have := Nat.le_of_dvd (by positivity) (hT _ hm).1
        have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      refine ⟨insert (2 ^ (a + 1)) T, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨dvd_rfl, by positivity⟩
        · exact ⟨(hT t ht).1.trans (pow_dvd_pow 2 (Nat.le_succ a)), (hT t ht).2⟩
      · rw [Finset.sum_insert hnot, hsum, pow_succ]; push_cast; field_simp; ring

private theorem rep_two_pow {a N : ℕ} (hN : 2 ^ a ≤ N) :
    Rep (2 ^ a) N 0 ((2 ^ (a + 1) - 1) / 2 ^ a) := by
  intro c _ h2
  have hc : c < 2 ^ (a + 1) := by
    push_cast at h2
    have h3 : (c : ℚ) ≤ 2 ^ (a + 1) - 1 := by
      rwa [div_le_div_iff_of_pos_right (by positivity)] at h2
    have h4 : (c : ℚ) < 2 ^ (a + 1) := by linarith
    exact_mod_cast h4
  obtain ⟨T, hT, hsum⟩ := exists_binary a c hc
  refine ⟨T, fun t ht => ⟨(hT t ht).1, (hT t ht).2,
    (Nat.le_of_dvd (by positivity) (hT t ht).1).trans hN⟩, ?_⟩
  rw [hsum]; push_cast; rfl

/-- Peeling one factor `q`: the new denominators are `q ^ e * u` with `u ∣ E`. -/
private theorem rep_step {q e D'' E N j₀ : ℕ} {α β : ℚ} (hq : q.Prime) (he : 1 ≤ e)
    (hqD : ¬ q ∣ D'') (hE : E ∣ D'') (hD0 : 0 < D'') (hα : 0 ≤ α)
    (hsmall : ∀ j, j₀ ≤ j → j < j₀ + q → ∃ U : Finset ℕ,
      (∀ u ∈ U, u ∣ E ∧ 0 < u ∧ q ^ e * u ≤ N) ∧ ∑ u ∈ U, (1 : ℚ) / u = j / E)
    (hrep : Rep (q ^ (e - 1) * D'') N α β) :
    Rep (q ^ e * D'') N (α + (j₀ + q) / (q ^ e * E)) β := by
  intro c h1 h2
  have := Fact.mk hq
  obtain ⟨M, hM⟩ := hE
  have hE0 : 0 < E := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  have hqM : ¬ q ∣ M := fun h => hqD (hM ▸ Dvd.dvd.mul_left h E)
  have hMz : (M : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  set r := ((c : ZMod q) * (M : ZMod q)⁻¹ - (j₀ : ZMod q)).val with hr_def
  have hr : r < q := ZMod.val_lt _
  set j := j₀ + r with hj_def
  have hj : ((M * j : ℕ) : ZMod q) = c := by
    rw [hj_def, hr_def]; push_cast; rw [ZMod.natCast_zmod_val]
    field_simp; ring
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hqe0 : (0 : ℚ) < (q : ℚ) ^ e := by positivity
  have hE0' : (0 : ℚ) < E := by exact_mod_cast hE0
  have hM0' : (0 : ℚ) < M := by exact_mod_cast hM0
  have hDq : ((q ^ e * D'' : ℕ) : ℚ) = (q : ℚ) ^ e * E * M := by rw [hM]; push_cast; ring
  -- `c ≥ M (j₀ + q)`
  have hbig : ((j₀ + q : ℕ) : ℚ) * M ≤ c := by
    have h3 : ((j₀ + q : ℕ) : ℚ) / (q ^ e * E) ≤ (c : ℚ) / ((q ^ e * D'' : ℕ) : ℚ) := by
      push_cast at h1 ⊢
      linarith
    rw [hDq, div_le_div_iff₀ (by positivity) (by positivity)] at h3
    have h4 : ((j₀ + q : ℕ) : ℚ) * M * ((q : ℚ) ^ e * E) ≤ c * ((q : ℚ) ^ e * E) := by
      have := h3; ring_nf at this ⊢; linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hbig' : M * j ≤ c := by
    have : ((M * j : ℕ) : ℚ) ≤ c := by
      push_cast; have : (j : ℚ) ≤ j₀ + q := by exact_mod_cast (by omega : j ≤ j₀ + q)
      push_cast at hbig; nlinarith
    exact_mod_cast this
  have hdvd : q ∣ c - M * j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hbig', hj, sub_self]
  obtain ⟨c', hc'⟩ := hdvd
  have hcq : (c : ℚ) = q * c' + M * j := by
    have : c = q * c' + M * j := by omega
    exact_mod_cast this
  have he1 : (q : ℚ) ^ e = q * (q : ℚ) ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hval : (c' : ℚ) / ((q ^ (e - 1) * D'' : ℕ) : ℚ) =
      (c : ℚ) / ((q ^ e * D'' : ℕ) : ℚ) - (j : ℚ) / ((q : ℚ) ^ e * E) := by
    rw [hDq, hcq, he1, hM]; push_cast; field_simp; ring
  have hjle : (j : ℚ) ≤ j₀ + q := by exact_mod_cast (by omega : j ≤ j₀ + q)
  obtain ⟨T', hT', hsum'⟩ := hrep c' (by
      rw [hval]; push_cast at h1 ⊢
      have : (j : ℚ) / ((q : ℚ) ^ e * E) ≤ ((j₀ : ℚ) + q) / ((q : ℚ) ^ e * E) :=
        div_le_div_of_nonneg_right hjle (by positivity)
      linarith)
    (by
      rw [hval]
      have : 0 ≤ (j : ℚ) / ((q : ℚ) ^ e * E) := by positivity
      linarith)
  obtain ⟨U, hU, hsumU⟩ := hsmall j (by omega) (by omega)
  have hqe : 0 < q ^ e := pow_pos hq.pos e
  have hinj : Set.InjOn (fun u => q ^ e * u) U := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hqe h
  have hdisj : Disjoint T' (U.image fun u => q ^ e * u) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    have h1 : q ^ (e - 1) * q ∣ q ^ (e - 1) * D'' := by
      have : q ^ e = q ^ (e - 1) * q := by rw [← pow_succ]; congr 1; omega
      rw [← this]
      exact (Dvd.intro u rfl).trans (hT' _ ht).1
    exact hqD (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos _) h1)
  refine ⟨T' ∪ U.image (fun u => q ^ e * u), ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · refine ⟨(hT' t ht).1.trans ?_, (hT' t ht).2.1, (hT' t ht).2.2⟩
      exact Nat.mul_dvd_mul_right (pow_dvd_pow q (Nat.sub_le e 1)) D''
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨Nat.mul_dvd_mul_left _ ((hU u hu).1.trans ⟨M, hM⟩), Nat.mul_pos hqe (hU u hu).2.1,
        (hU u hu).2.2⟩
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, hsum']
    have : ∑ u ∈ U, (1 : ℚ) / ((q ^ e * u : ℕ) : ℚ) = (1 / (q : ℚ) ^ e) * ((j : ℚ) / E) := by
      rw [← hsumU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      push_cast; rw [one_div_mul_one_div]
    rw [this, hval]
    field_simp
    ring

/-- Peeling a prime power `q ^ f` with a fixed helper denominator `E ∣ D`. -/
private theorem rep_mul_prime_pow {q D E N j₀ F : ℕ} {α β : ℚ} (hq : q.Prime) (hqD : ¬ q ∣ D)
    (hE : E ∣ D) (hD0 : 0 < D) (hα : 0 ≤ α)
    (hsmall : ∀ j, j₀ ≤ j → j < j₀ + q → ∃ U : Finset ℕ,
      (∀ u ∈ U, u ∣ E ∧ 0 < u ∧ q ^ F * u ≤ N) ∧ ∑ u ∈ U, (1 : ℚ) / u = j / E)
    (hrep : Rep D N α β) :
    Rep (q ^ F * D) N (α + 2 * (j₀ + q) / (q * E)) β := by
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hE0 : (0 : ℚ) < E := by
    have : 0 < E := Nat.pos_of_dvd_of_pos hE hD0
    exact_mod_cast this
  have key : ∀ f ≤ F, Rep (q ^ f * D) N
      (α + ((j₀ + q) / E) * (2 / q - 2 / (q : ℚ) ^ (f + 1))) β := by
    intro f
    induction f with
    | zero =>
      intro _
      refine (by simpa using hrep : Rep (q ^ 0 * D) N α β).mono le_rfl ?_ le_rfl
      simp
    | succ f ih =>
      intro hf
      have ih := ih (by omega)
      have hstep := rep_step (e := f + 1) (D'' := D) (E := E) (N := N) (j₀ := j₀)
        (α := α + ((j₀ + q) / E) * (2 / q - 2 / (q : ℚ) ^ (f + 1))) (β := β) hq
        (by omega) hqD hE hD0 (by
          have : 0 ≤ ((j₀ : ℚ) + q) / E * (2 / q - 2 / (q : ℚ) ^ (f + 1)) := by
            apply mul_nonneg (by positivity)
            rw [sub_nonneg]
            have hle : (q : ℚ) ≤ (q : ℚ) ^ (f + 1) := by
              calc (q : ℚ) = (q : ℚ) ^ 1 := (pow_one _).symm
                _ ≤ (q : ℚ) ^ (f + 1) := pow_le_pow_right₀ (by linarith) (by omega)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
          linarith)
        (fun j h1 h2 => by
          obtain ⟨U, hU, hs⟩ := hsmall j h1 h2
          refine ⟨U, fun u hu => ⟨(hU u hu).1, (hU u hu).2.1, ?_⟩, hs⟩
          exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq.pos hf)) (hU u hu).2.2)
        (by simpa using ih)
      refine hstep.mono le_rfl ?_ le_rfl
      have hqpow : (0 : ℚ) < (q : ℚ) ^ (f + 1) := by positivity
      have hrw : ((j₀ : ℚ) + q) / ((q : ℚ) ^ (f + 1) * E) =
          ((j₀ + q) / E) * (1 / (q : ℚ) ^ (f + 1)) := by
        field_simp
      have h3 : (q : ℚ) ^ (f + 1 + 1) = (q : ℚ) ^ (f + 1) * q := pow_succ _ _
      have h4 : 2 / ((q : ℚ) ^ (f + 1) * q) ≤ 1 / (q : ℚ) ^ (f + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h5 : ((j₀ : ℚ) + q) / E * (2 / q - 2 / (q : ℚ) ^ (f + 1)) +
          ((j₀ + q) / E) * (1 / (q : ℚ) ^ (f + 1)) ≤
          ((j₀ : ℚ) + q) / E * (2 / q - 2 / (q : ℚ) ^ (f + 1 + 1)) := by
        rw [← mul_add, h3]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        set x := (q : ℚ) ^ (f + 1)
        have hx : 0 < x := hqpow
        rw [div_le_iff₀ (by positivity)] at h4
        have e1 : 2 / x = 2 * (1 / x) := by ring
        have e2 : 2 / (x * q) = (2 / q) * (1 / x) := by field_simp
        rw [e1, e2]
        have hq0 : (0 : ℚ) < q := by linarith
        have : (2 / q) * (1 / x) ≤ 1 / x := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hx]
          nlinarith
        linarith
      rw [hrw]
      linarith
  refine (key F le_rfl).mono le_rfl ?_ le_rfl
  have : ((j₀ : ℚ) + q) / E * (2 / q - 2 / (q : ℚ) ^ (F + 1)) ≤ 2 * (j₀ + q) / (q * E) := by
    have h0 : 0 ≤ 2 / (q : ℚ) ^ (F + 1) := by positivity
    have : ((j₀ : ℚ) + q) / E * (2 / q) = 2 * (j₀ + q) / (q * E) := by field_simp
    nlinarith [mul_nonneg (by positivity : (0 : ℚ) ≤ ((j₀ : ℚ) + q) / E) h0]
  linarith

/-- Peeling a finite set of prime powers with a fixed helper denominator `E ∣ D`. -/
private theorem rep_mul_prod {D N E : ℕ} {α β : ℚ} (s : Finset ℕ) (f j₀ : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime) (hsD : ∀ q ∈ s, ¬ q ∣ D) (hE : E ∣ D) (hD0 : 0 < D) (hα : 0 ≤ α)
    (hsmall : ∀ q ∈ s, ∀ j, j₀ q ≤ j → j < j₀ q + q → ∃ U : Finset ℕ,
      (∀ u ∈ U, u ∣ E ∧ 0 < u ∧ q ^ f q * u ≤ N) ∧ ∑ u ∈ U, (1 : ℚ) / u = j / E)
    (hrep : Rep D N α β) :
    Rep (D * ∏ q ∈ s, q ^ f q) N (α + ∑ q ∈ s, 2 * ((j₀ q : ℚ) + q) / (q * E)) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hrep
  | @insert a s ha ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have ih := ih hs' (fun q hq => hsD q (Finset.mem_insert_of_mem hq))
      (fun q hq => hsmall q (Finset.mem_insert_of_mem hq))
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hprod0 : 0 < ∏ q ∈ s, q ^ f q :=
      Finset.prod_pos fun q hq => pow_pos (hs' q hq).pos _
    have hnd : ¬ a ∣ D * ∏ q ∈ s, q ^ f q := by
      intro h
      rcases (Nat.Prime.dvd_mul hap).mp h with h | h
      · exact hsD a (Finset.mem_insert_self a s) h
      · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hap.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq hap (hs' q hq)).mp (hap.dvd_of_dvd_pow hdq)
        exact ha (this ▸ hq)
    have hstep := rep_mul_prime_pow (q := a) (F := f a) (j₀ := j₀ a) hap hnd
      (hE.trans (Dvd.intro _ rfl)) (Nat.mul_pos hD0 hprod0)
      (add_nonneg hα (Finset.sum_nonneg fun q hq => by
        have := (hs' q hq).pos; positivity))
      (hsmall a (Finset.mem_insert_self a s)) ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have heq : a ^ f a * (D * ∏ q ∈ s, q ^ f q) = D * (a ^ f a * ∏ q ∈ s, q ^ f q) := by ring
    rw [heq] at hstep
    refine hstep.mono le_rfl (le_of_eq ?_) le_rfl
    ring

/-- The helper denominator: `2 ^ a` times one power of a Bertrand prime in each `(2^k, 2^(k+1)]`,
`1 ≤ k ≤ a - 4`, each power as large as `q ^ e * 2 ^ a ≤ m - 1` allows. -/
private theorem exists_helper {a m : ℕ} (ha : 20 ≤ a) (hm : 2 ^ (3 * a) ≤ m) :
    ∃ Q : Finset ℕ, ∃ e : ℕ → ℕ, (∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ≤ 2 ^ (a + 1)) ∧
      (∀ q ∈ Q, q ^ e q * 2 ^ a ≤ m - 1) ∧ Q.card ≤ a ∧
      2 ^ (a * (a - 3)) ≤ 2 ^ a * ∏ q ∈ Q, q ^ e q := by
  classical
  have hB : ∀ k : ℕ, ∃ q, q.Prime ∧ 2 ^ k < q ∧ q ≤ 2 * 2 ^ k := fun k =>
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose g hg using hB
  set x := (m - 1) / 2 ^ a with hx
  have hx2 : 2 ^ (2 * a) - 1 ≤ x := by
    rw [hx, Nat.le_div_iff_mul_le (by positivity)]
    have : 2 ^ (3 * a) = 2 ^ (2 * a) * 2 ^ a := by rw [← pow_add]; ring_nf
    have h1 : 1 ≤ 2 ^ (2 * a) := Nat.one_le_two_pow
    have h2 : (2 ^ (2 * a) - 1) * 2 ^ a = 2 ^ (2 * a) * 2 ^ a - 2 ^ a := by
      rw [Nat.sub_mul, one_mul]
    have h3 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  have hx0 : x ≠ 0 := by
    have : 2 ≤ 2 ^ (2 * a) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨(Finset.Icc 1 (a - 4)).image g, fun q => Nat.log q x, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨hp, h1, h2⟩ := hg k
    refine ⟨hp, lt_of_le_of_lt ?_ h1, h2.trans ?_⟩
    · calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk'.1
    · rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro q _
    have := Nat.pow_log_le_self q hx0
    calc q ^ Nat.log q x * 2 ^ a ≤ x * 2 ^ a := Nat.mul_le_mul_right _ this
      _ ≤ m - 1 := Nat.div_mul_le_self _ _
  · calc _ ≤ (Finset.Icc 1 (a - 4)).card := Finset.card_image_le
      _ ≤ a := by simp
  · have hlow : ∀ q ∈ (Finset.Icc 1 (a - 4)).image g, 2 ^ a ≤ q ^ Nat.log q x := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      have hk' := Finset.mem_Icc.mp hk
      obtain ⟨hp, h1, h2⟩ := hg k
      have hlt := Nat.lt_pow_succ_log_self hp.one_lt x
      rw [pow_succ] at hlt
      have hgle : g k ≤ 2 ^ (a - 3) := h2.trans (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      have h4 : 2 ^ (2 * a) ≤ g k ^ Nat.log (g k) x * 2 ^ (a - 3) := by
        have := Nat.mul_le_mul_left (g k ^ Nat.log (g k) x) hgle
        omega
      have h5 : 2 ^ (2 * a) = 2 ^ a * 2 ^ (a - 3) * 2 ^ 3 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h5] at h4
      have h6 : 2 ^ a * 2 ^ 3 ≤ g k ^ Nat.log (g k) x :=
        Nat.le_of_mul_le_mul_right (by nlinarith) (by positivity : 0 < 2 ^ (a - 3))
      have : 2 ^ a ≤ 2 ^ a * 2 ^ 3 := Nat.le_mul_of_pos_right _ (by norm_num)
      omega
    have hcard : ((Finset.Icc 1 (a - 4)).image g).card = a - 4 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro k hk l hl hkl
        have hk' := Finset.mem_Icc.mp hk
        have hl' := Finset.mem_Icc.mp hl
        obtain ⟨_, hk1, hk2⟩ := hg k
        obtain ⟨_, hl1, hl2⟩ := hg l
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have : 2 * 2 ^ k ≤ 2 ^ l := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
          omega
        · have : 2 * 2 ^ l ≤ 2 ^ k := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
          omega
    have := Finset.pow_card_le_prod _ _ _ hlow
    rw [hcard, ← pow_mul] at this
    calc 2 ^ (a * (a - 3)) = 2 ^ a * 2 ^ (a * (a - 4)) := by
          rw [← pow_add]; congr 1
          have : a - 3 = (a - 4) + 1 := by omega
          rw [this, mul_add, mul_one, add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ this

/-- Small multiples of `1 / 2 ^ a` by binary expansion, as `rep_mul_prod` needs them. -/
private theorem small_binary {a q F N : ℕ} (hq : q ≤ 2 ^ (a + 1)) (hN : q ^ F * 2 ^ a ≤ N) (j : ℕ)
    (hj : j < q) : ∃ U : Finset ℕ,
      (∀ u ∈ U, u ∣ 2 ^ a ∧ 0 < u ∧ q ^ F * u ≤ N) ∧
        ∑ u ∈ U, (1 : ℚ) / u = j / ((2 ^ a : ℕ) : ℚ) := by
  obtain ⟨T, hT, hsum⟩ := exists_binary a j (by omega)
  refine ⟨T, fun t ht => ⟨(hT t ht).1, (hT t ht).2, ?_⟩, by rw [hsum]; push_cast; ring⟩
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) (hT t ht).1)) hN

/-- The helper denominator represents every multiple of its reciprocal in a long interval. -/
private theorem rep_helper {a M : ℕ} (Q : Finset ℕ) (e : ℕ → ℕ) (h2a : 2 ^ a ≤ M)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ≤ 2 ^ (a + 1)) (hQe : ∀ q ∈ Q, q ^ e q * 2 ^ a ≤ M) :
    Rep (2 ^ a * ∏ q ∈ Q, q ^ e q) M (2 * Q.card / 2 ^ a) ((2 ^ (a + 1) - 1) / 2 ^ a) := by
  have hrep := rep_mul_prod (D := 2 ^ a) (E := 2 ^ a) (N := M) Q e (fun _ => 0)
    (fun q hq => (hQ q hq).1)
    (fun q hq h => by
      have := (Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
        ((hQ q hq).1.dvd_of_dvd_pow h)
      have := (hQ q hq).2.1; omega)
    dvd_rfl (by positivity) le_rfl
    (fun q hq j _ hj => small_binary (hQ q hq).2.2 (hQe q hq) j (by omega))
    (rep_two_pow h2a)
  refine hrep.mono le_rfl (le_of_eq ?_) le_rfl
  rw [zero_add, Finset.sum_congr rfl (g := fun _ => (2 : ℚ) / 2 ^ a)]
  · simp [Finset.sum_const, nsmul_eq_mul]; ring
  · intro q hq
    have : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).1.ne_zero
    push_cast; rw [zero_add]; field_simp

/-- The number of distinct prime factors of `n` is at most `log₂ n`. -/
private theorem card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private theorem pow_two_ge_mul_sq {a : ℕ} (ha : 20 ≤ a) : 1000 * a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    have : 1000 * (a + 1) ^ 2 ≤ 2000 * a ^ 2 := by nlinarith
    calc 1000 * (a + 1) ^ 2 ≤ 2000 * a ^ 2 := this
      _ = 2 * (1000 * a ^ 2) := by ring
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ a * 2 := by ring

private theorem dvd_of_forall_prime_pow_dvd {n L : ℕ} (hn : n ≠ 0) (hL : L ≠ 0)
    (h : ∀ q, q.Prime → q ∣ n → q ^ n.factorization q ∣ L) : n ∣ L := by
  rw [← Nat.factorization_le_iff_dvd hn hL, Finsupp.le_def]
  intro q
  by_cases hq : q.Prime ∧ q ∣ n
  · exact (hq.1.pow_dvd_iff_le_factorization hL).mp (h q hq.1 hq.2)
  · have : n.factorization q = 0 := by
      by_cases hq' : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun h' => hq ⟨hq', h'⟩)
      · exact Nat.factorization_eq_zero_of_not_prime n hq'
    simp [this]

private theorem factorization_le_one_of_not_sq_dvd {n q : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (h : ¬ q ^ 2 ∣ n) : n.factorization q ≤ 1 := by
  by_contra hc
  exact h ((hq.pow_dvd_iff_le_factorization hn).mpr (by omega))

private theorem card_primeFactors_le_of_lt {n p m a : ℕ} (ha : 3 ≤ a) (hnm : n = p * m)
    (hpa : 2 * p ≤ 2 ^ (a * (a - 3))) (hm' : m < 2 ^ (3 * a + 3)) :
    n.primeFactors.card ≤ a ^ 2 + 1 := by
  refine (card_primeFactors_le_log n).trans ?_
  have hpm : 2 * (p * m) < 2 ^ (a * (a - 3)) * 2 ^ (3 * a + 3) := by
    calc 2 * (p * m) = (2 * p) * m := by ring
      _ < 2 ^ (a * (a - 3)) * 2 ^ (3 * a + 3) :=
        Nat.mul_lt_mul_of_le_of_lt hpa hm' (by positivity)
  have h5 : 2 ^ (a * (a - 3)) * 2 ^ (3 * a + 3) = 2 * 2 ^ (a ^ 2 + 2) := by
    rw [← pow_add, ← pow_succ']; congr 1
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h5] at hpm
  have : n < 2 ^ (a ^ 2 + 2) := by
    rw [hnm]; generalize p * m = x at hpm ⊢; omega
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  have := Nat.log_lt_of_lt_pow (by omega) this
  omega

private theorem cost_term_le {a q D₁ j₀ : ℕ} {α₁ : ℚ} (hq : (2 : ℚ) ^ a ≤ q) (hD : (2 : ℚ) ^ a ≤ D₁)
    (hα : α₁ ≤ 1) (hj : (j₀ : ℚ) ≤ α₁ * D₁ + 1) :
    2 * ((j₀ : ℚ) + q) / (q * D₁) ≤ 6 / 2 ^ a := by
  have h2a : (0 : ℚ) < 2 ^ a := by positivity
  have h1 : (1 : ℚ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hq0 : (0 : ℚ) < q := by linarith
  have hD0 : (0 : ℚ) < D₁ := by linarith
  rw [div_le_div_iff₀ (by positivity) h2a]
  have e1 : α₁ * D₁ * 2 ^ a ≤ q * D₁ := by
    calc α₁ * D₁ * 2 ^ a ≤ 1 * D₁ * 2 ^ a := by gcongr
      _ = 2 ^ a * D₁ := by ring
      _ ≤ q * D₁ := by gcongr
  have e2 : (2 : ℚ) ^ a ≤ q * D₁ := by nlinarith
  have e3 : (q : ℚ) * 2 ^ a ≤ q * D₁ := by gcongr
  have e4 : 2 * ((j₀ : ℚ) + q) * 2 ^ a ≤ 2 * (α₁ * D₁ + 1 + q) * 2 ^ a := by gcongr
  nlinarith

private theorem total_cost_le {a : ℕ} (ha : 20 ≤ a) :
    ((a : ℚ) + (a ^ 2 + 1)) * (2 / 2 ^ a) + (a ^ 2 + 1) * (6 / 2 ^ a) ≤ 1 / 2 := by
  have h2aq : (1000 : ℚ) * a ^ 2 ≤ 2 ^ a := by exact_mod_cast pow_two_ge_mul_sq ha
  have ha' : (20 : ℚ) ≤ a := by exact_mod_cast ha
  have h2a0 : (0 : ℚ) < 2 ^ a := by positivity
  have : ((a : ℚ) + (a ^ 2 + 1)) * (2 / 2 ^ a) + (a ^ 2 + 1) * (6 / 2 ^ a) =
      (2 * a + 8 * a ^ 2 + 8) / 2 ^ a := by field_simp; ring
  rw [this, div_le_div_iff₀ h2a0 (by norm_num)]
  nlinarith

/-- A representation of `(n - 1) / n` by proper divisors of a multiple of `n` puts `n` in the
set. -/
private theorem mem_of_rep {n L : ℕ} {α β : ℚ} (hn : 2 ≤ n) (hnL : n ∣ L) (hL0 : L ≠ 0)
    (hα : α ≤ 1 / 2) (hβ : 1 ≤ β) (hrep : Rep L (n - 1) α β) : IsLargestUnitDenominator n := by
  obtain ⟨k, hk⟩ := hnL
  have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hnq : (0 : ℚ) < n := by linarith
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; exact hL0 hk)
  have htarget : (((n - 1) * k : ℕ) : ℚ) / (L : ℚ) = ((n : ℚ) - 1) / n := by
    rw [hk]
    have : (1 : ℕ) ≤ n := by omega
    push_cast [Nat.cast_sub this]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
  obtain ⟨T, hT, hsum⟩ := hrep ((n - 1) * k)
    (by
      rw [htarget]
      have : (1 : ℚ) / 2 ≤ ((n : ℚ) - 1) / n := by
        rw [div_le_div_iff₀ (by norm_num) hnq]; linarith
      linarith)
    (by
      rw [htarget]
      have : ((n : ℚ) - 1) / n ≤ 1 := by rw [div_le_one hnq]; linarith
      linarith)
  have hnT : n ∉ T := fun h => by have := (hT n h).2.2; omega
  refine ⟨insert n T, ?_, Finset.mem_insert_self n T, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨(hT t ht).2.1, by have := (hT t ht).2.2; omega⟩
  · rw [Finset.sum_insert hnT, hsum, htarget]
    field_simp
    ring

/-- The membership criterion: a largest prime `p` of `n` with a cofactor `m = n / p` of size
`2 ^ (3a) ≤ m < 2 ^ (3a+3)` where `2p ≤ 2 ^ (a(a-3))`, no square of a prime above `z₀`
dividing `n`, and every prime power of `n` below `z₀` at most `√n`. -/
private theorem mem_of_good {n p a z₀ : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hmax : ∀ q, q.Prime → q ∣ n → q ≤ p) (ha : 20 ≤ a) (hm : 2 ^ (3 * a) ≤ n / p)
    (hm' : n / p < 2 ^ (3 * a + 3)) (hpa : 2 * p ≤ 2 ^ (a * (a - 3))) (hz₀ : 2 ≤ z₀)
    (hz₀a : z₀ ≤ 2 ^ (a + 1)) (hsq : ∀ q, q.Prime → z₀ < q → ¬ q ^ 2 ∣ n)
    (hsmall : ∀ q, q.Prime → q ≤ z₀ → q ^ n.factorization q ≤ Nat.sqrt n) :
    IsLargestUnitDenominator n := by
  classical
  set m := n / p with hm_def
  have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
  have hp2 := hp.two_le
  have h3a : 2 ^ (2 * a + 2) ≤ 2 ^ (3 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2a2a : 2 ^ a ≤ 2 ^ (2 * a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmn : m ≤ n := by rw [hnm]; exact Nat.le_mul_of_pos_left m hp.pos
  have hn2 : 2 ^ (2 * a + 2) ≤ n := h3a.trans (hm.trans hmn)
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 2 * a + 2); omega
  have h2am : 2 ^ a ≤ m - 1 := by
    have : 2 ^ a < 2 ^ (2 * a + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Q, e, hQ, hQe, hQcard, hQD⟩ := exists_helper ha hm
  set D₁ := 2 ^ a * ∏ q ∈ Q, q ^ e q with hD₁_def
  have hD₁rep := rep_helper Q e h2am hQ hQe
  rw [← hD₁_def] at hD₁rep
  have hD₁p : 2 * p ≤ D₁ := hpa.trans hQD
  have hD₁0 : 0 < D₁ := by omega
  -- square-root bound
  have hsqrt : Nat.sqrt n * 2 ^ a ≤ n - 1 := by
    have h1 : 2 ^ a + 1 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      have : (2 ^ a + 1) * (2 ^ a + 1) ≤ 2 ^ (2 * a + 2) := by
        have h4 : 2 ^ (2 * a + 2) = 4 * (2 ^ a * 2 ^ a) := by
          rw [← pow_add]; ring_nf
        have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        nlinarith
      omega
    have h2 := Nat.sqrt_le' n
    have h5 : Nat.sqrt n * 2 ^ a + Nat.sqrt n ≤ n := by nlinarith
    omega
  -- the base
  set A := max a (n.factorization 2) with hA_def
  have h2A : 2 ^ A ≤ n - 1 := by
    rw [hA_def]
    rcases le_total a (n.factorization 2) with h | h
    · rw [max_eq_right h]
      have h1 := hsmall 2 Nat.prime_two hz₀
      have h2 := Nat.sqrt_lt_self (n := n) (by omega)
      omega
    · rw [max_eq_left h]; omega
  have R0 := rep_two_pow h2A
  -- phase 1: odd primes up to `2 ^ (a + 1)`
  set s₁ := Q ∪ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≤ 2 ^ (a + 1)) with hs₁_def
  set e' : ℕ → ℕ := fun q => if q ∈ Q then e q else 0 with he'_def
  set f₁ : ℕ → ℕ := fun q => max (e' q) (n.factorization q) with hf₁_def
  have hs₁ : ∀ q ∈ s₁, q.Prime ∧ q ≠ 2 ∧ q ≤ 2 ^ (a + 1) := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ⟨(hQ q hq).1, by have := (hQ q hq).2.1; omega, (hQ q hq).2.2⟩
    · rw [Finset.mem_filter] at hq
      exact ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2.1, hq.2.2⟩
  have hbound₁ : ∀ q ∈ s₁, q ^ f₁ q * 2 ^ a ≤ n - 1 := by
    intro q hq
    obtain ⟨hqp, hq2, hqa⟩ := hs₁ q hq
    have hmax' : q ^ f₁ q = max (q ^ e' q) (q ^ n.factorization q) := by
      simp only [hf₁_def]
      rcases le_total (e' q) (n.factorization q) with h | h
      · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right hqp.pos h)]
      · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right hqp.pos h)]
    rw [hmax', ← max_mul_mul_right]
    refine max_le ?_ ?_
    · simp only [he'_def]
      split_ifs with hQq
      · exact (hQe q hQq).trans (by omega)
      · simp; omega
    · by_cases hqz : q ≤ z₀
      · exact (Nat.mul_le_mul_right _ (hsmall q hqp hqz)).trans hsqrt
      · have hv := factorization_le_one_of_not_sq_dvd hqp hn0 (hsq q hqp (by omega))
        calc q ^ n.factorization q * 2 ^ a ≤ q ^ 1 * 2 ^ a :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hqp.pos hv)
          _ ≤ 2 ^ (a + 1) * 2 ^ a := by rw [pow_one]; exact Nat.mul_le_mul_right _ hqa
          _ = 2 ^ (2 * a + 1) := by rw [← pow_add]; ring_nf
          _ ≤ n - 1 := by
            have : 2 ^ (2 * a + 1) < 2 ^ (2 * a + 2) :=
              Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
  have R1 := rep_mul_prod (D := 2 ^ A) (E := 2 ^ a) (N := n - 1) s₁ f₁ (fun _ => 0)
    (fun q hq => (hs₁ q hq).1)
    (fun q hq h => (hs₁ q hq).2.1
      ((Nat.prime_dvd_prime_iff_eq (hs₁ q hq).1 Nat.prime_two).mp ((hs₁ q hq).1.dvd_of_dvd_pow h)))
    (pow_dvd_pow 2 (le_max_left _ _)) (by positivity) le_rfl
    (fun q hq j _ hj => small_binary (hs₁ q hq).2.2 (hbound₁ q hq) j (by omega)) R0
  -- phase 2: the primes above `2 ^ (a + 1)`, each to the first power
  set s₂ := n.primeFactors.filter (fun q => 2 ^ (a + 1) < q) with hs₂_def
  set D₂ := 2 ^ A * ∏ q ∈ s₁, q ^ f₁ q with hD₂_def
  have hD₂0 : 0 < D₂ :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => pow_pos (hs₁ q hq).1.pos _)
  have hD₁D₂ : D₁ ∣ D₂ := by
    apply mul_dvd_mul (pow_dvd_pow 2 (le_max_left _ _))
    calc ∏ q ∈ Q, q ^ e q ∣ ∏ q ∈ Q, q ^ f₁ q :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => pow_dvd_pow q (by
            simp only [hf₁_def, he'_def, hq, ite_true]; exact le_max_left _ _))
      _ ∣ ∏ q ∈ s₁, q ^ f₁ q := Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
  have hpow := pow_two_ge_mul_sq ha
  have h2a0 : (0 : ℚ) < 2 ^ a := by positivity
  have h2aq : (1000 : ℚ) * a ^ 2 ≤ 2 ^ a := by exact_mod_cast hpow
  have ha' : (20 : ℚ) ≤ a := by exact_mod_cast ha
  set α₁ : ℚ := 2 * Q.card / 2 ^ a with hα₁_def
  have hα₁0 : 0 ≤ α₁ := by positivity
  have hα₁ : α₁ ≤ 1 / 4 := by
    have hc : (Q.card : ℚ) ≤ a := by exact_mod_cast hQcard
    rw [hα₁_def, div_le_iff₀ h2a0]
    nlinarith
  set j₀ := ⌈α₁ * D₁⌉₊ with hj₀_def
  have hD₁q : (0 : ℚ) < D₁ := by exact_mod_cast hD₁0
  have hj₀le : (j₀ : ℚ) ≤ α₁ * D₁ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hj₀ge : α₁ * D₁ ≤ j₀ := Nat.le_ceil _
  have hs₂ : ∀ q ∈ s₂, q.Prime ∧ q ∣ n ∧ 2 ^ (a + 1) < q := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact ⟨Nat.prime_of_mem_primeFactors hq.1, Nat.dvd_of_mem_primeFactors hq.1, hq.2⟩
  have hβ₀ : (1 : ℚ) ≤ (2 ^ (a + 1) - 1) / 2 ^ a := by
    rw [le_div_iff₀ h2a0, pow_succ]
    have : (1 : ℚ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    linarith
  have hsmall₂ : ∀ q ∈ s₂, ∀ j, j₀ ≤ j → j < j₀ + q → ∃ U : Finset ℕ,
      (∀ u ∈ U, u ∣ D₁ ∧ 0 < u ∧ q ^ 1 * u ≤ n - 1) ∧ ∑ u ∈ U, (1 : ℚ) / u = j / D₁ := by
    intro q hq j hj1 hj2
    obtain ⟨hqp, hqn, _⟩ := hs₂ q hq
    have hqle : q ≤ p := hmax q hqp hqn
    have hjq : (j : ℚ) ≤ D₁ := by
      have h1 : (j : ℚ) + 1 ≤ j₀ + q := by exact_mod_cast (by omega : j + 1 ≤ j₀ + q)
      have h2 : (2 * q : ℚ) ≤ D₁ := by exact_mod_cast (by omega : 2 * q ≤ D₁)
      nlinarith
    obtain ⟨T, hT, hsum⟩ := hD₁rep j
      (by
        rw [le_div_iff₀ hD₁q]
        have : (j₀ : ℚ) ≤ j := by exact_mod_cast hj1
        linarith)
      (by
        rw [div_le_iff₀ hD₁q]
        have : (j : ℚ) ≤ 1 * D₁ := by linarith
        nlinarith)
    refine ⟨T, fun u hu => ⟨(hT u hu).1, (hT u hu).2.1, ?_⟩, hsum⟩
    rw [pow_one]
    calc q * u ≤ p * (m - 1) := Nat.mul_le_mul hqle (hT u hu).2.2
      _ = n - p := by rw [hnm, Nat.mul_sub_one]
      _ ≤ n - 1 := by omega
  have hnd₂ : ∀ q ∈ s₂, ¬ q ∣ D₂ := by
    intro q hq h
    obtain ⟨hqp, _, hqa⟩ := hs₂ q hq
    rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h)
      have : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow (by omega) 2
      omega
    · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hqp (hs₁ r hr).1).mp (hqp.dvd_of_dvd_pow hdr)
      have := (hs₁ r hr).2.2
      omega
  have R2 := rep_mul_prod (D := D₂) (E := D₁) (N := n - 1) s₂ (fun _ => 1) (fun _ => j₀)
    (fun q hq => (hs₂ q hq).1) hnd₂ hD₁D₂ hD₂0
    (add_nonneg le_rfl (Finset.sum_nonneg fun q hq => by
      have := (hs₁ q hq).1.pos; positivity))
    hsmall₂ R1
  -- the full denominator and the target `(n - 1) / n`
  set L := D₂ * ∏ q ∈ s₂, q ^ 1 with hL_def
  have hL0 : L ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hD₂0
    (Finset.prod_pos fun q hq => pow_pos (hs₂ q hq).1.pos _))
  have hD₂L : D₂ ∣ L := Dvd.intro _ rfl
  have hnL : n ∣ L := by
    refine dvd_of_forall_prime_pow_dvd hn0 hL0 fun q hq hqn => ?_
    by_cases hq2 : q = 2
    · subst hq2
      exact (pow_dvd_pow 2 (le_max_right _ _)).trans ((Dvd.intro _ rfl).trans hD₂L)
    by_cases hqa : q ≤ 2 ^ (a + 1)
    · have hqs : q ∈ s₁ := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, hq2, hqa⟩)
      refine (pow_dvd_pow q (le_max_right (e' q) _)).trans ?_
      exact ((Finset.dvd_prod_of_mem _ hqs).trans (Dvd.intro_left _ rfl)).trans hD₂L
    · have hqs : q ∈ s₂ := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, by omega⟩
      have hv := factorization_le_one_of_not_sq_dvd hq hn0 (hsq q hq (by omega))
      refine (pow_dvd_pow q hv).trans ?_
      exact (Finset.dvd_prod_of_mem (fun q => q ^ 1) hqs).trans (Dvd.intro_left _ rfl)
  -- the costs
  have hlog : n.primeFactors.card ≤ a ^ 2 + 1 := card_primeFactors_le_of_lt (by omega) hnm hpa hm'
  have hcard₁ : (s₁.card : ℚ) ≤ a + (a ^ 2 + 1) := by
    have : s₁.card ≤ a + (a ^ 2 + 1) := by
      calc s₁.card ≤ Q.card + (n.primeFactors.filter _).card := Finset.card_union_le _ _
        _ ≤ a + n.primeFactors.card := Nat.add_le_add hQcard (Finset.card_filter_le _ _)
        _ ≤ _ := by omega
    exact_mod_cast this
  have hcard₂ : (s₂.card : ℚ) ≤ a ^ 2 + 1 := by
    have : s₂.card ≤ a ^ 2 + 1 := (Finset.card_filter_le _ _).trans hlog
    exact_mod_cast this
  have hD₁2a : (2 : ℚ) ^ a ≤ D₁ := by
    have : 2 ^ a ≤ D₁ := Nat.le_mul_of_pos_right _
      (Finset.prod_pos fun q hq => pow_pos (hQ q hq).1.pos _)
    exact_mod_cast this
  have hcost₁ : ∑ q ∈ s₁, 2 * (((fun _ => 0) q : ℕ) + (q : ℚ)) / (q * ((2 ^ a : ℕ) : ℚ)) =
      s₁.card * (2 / 2 ^ a) := by
    rw [Finset.sum_congr rfl (g := fun _ => (2 : ℚ) / 2 ^ a), Finset.sum_const, nsmul_eq_mul]
    intro q hq
    have : (q : ℚ) ≠ 0 := by exact_mod_cast (hs₁ q hq).1.ne_zero
    push_cast; rw [zero_add]; field_simp
  have hcost₂ : ∑ q ∈ s₂, 2 * (((fun _ => j₀) q : ℕ) + (q : ℚ)) / (q * D₁) ≤
      s₂.card * (6 / 2 ^ a) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqp, _, hqa⟩ := hs₂ q hq
    have hq0 : (2 : ℚ) ^ a ≤ q := by
      have : 2 ^ a ≤ q := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hqa.le
      exact_mod_cast this
    exact cost_term_le hq0 hD₁2a (by linarith) hj₀le
  have htot : (0 : ℚ) + ∑ q ∈ s₁, 2 * (((fun _ => 0) q : ℕ) + (q : ℚ)) / (q * ((2 ^ a : ℕ) : ℚ)) +
      ∑ q ∈ s₂, 2 * (((fun _ => j₀) q : ℕ) + (q : ℚ)) / (q * D₁) ≤ 1 / 2 := by
    rw [hcost₁]
    have h1 : (s₁.card : ℚ) * (2 / 2 ^ a) ≤ (a + (a ^ 2 + 1)) * (2 / 2 ^ a) :=
      mul_le_mul_of_nonneg_right hcard₁ (by positivity)
    have h2 : (s₂.card : ℚ) * (6 / 2 ^ a) ≤ (a ^ 2 + 1) * (6 / 2 ^ a) :=
      mul_le_mul_of_nonneg_right hcard₂ (by positivity)
    have h3 := total_cost_le ha
    linarith
  have hA1 : (1 : ℚ) ≤ (2 ^ (A + 1) - 1) / 2 ^ A := by
    rw [le_div_iff₀ (by positivity), pow_succ]
    have : (1 : ℚ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
    linarith
  exact mem_of_rep (by omega) hnL hL0 htot hA1 R2

/-- Integers whose `q`-part exceeds their square root are few. -/
private theorem card_large_part_le (q N : ℕ) (hq : 2 ≤ q) :
    ((Finset.Icc 1 N).filter (fun n => Nat.sqrt n < q ^ n.factorization q)).card ≤
      (Nat.log 2 N + 1) * (Nat.sqrt N + 1) := by
  rw [← Finset.card_range (Nat.log 2 N + 1), ← Finset.card_range (Nat.sqrt N + 1),
    ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n => (n.factorization q, n / q ^ n.factorization q))
    ?_ ?_
  · intro n hn
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hlt⟩ := hn
    have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
    have hle : q ^ n.factorization q ≤ n := Nat.le_of_dvd (by omega) hdvd
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    constructor
    · have : 2 ^ n.factorization q ≤ N :=
        (Nat.pow_le_pow_left hq _).trans (hle.trans hnN)
      have := Nat.le_log_of_pow_le (by norm_num) this
      omega
    · set r := n / q ^ n.factorization q
      have hr : q ^ n.factorization q * r = n := Nat.mul_div_cancel' hdvd
      have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hrq : r < q ^ n.factorization q := by
        by_contra hc
        push Not at hc
        have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ q ^ n.factorization q * r :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have : r * r ≤ N := by
        have := Nat.mul_le_mul_right r hrq.le
        nlinarith
      have := Nat.le_sqrt.mpr this
      omega
  · intro n hn n' hn' h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.ordProj_mul_ordCompl_eq_self n q
    have h2 := Nat.ordProj_mul_ordCompl_eq_self n' q
    calc n = q ^ n.factorization q * (n / q ^ n.factorization q) := h1.symm
      _ = q ^ n'.factorization q * (n' / q ^ n'.factorization q) := by rw [h.2, h.1]
      _ = n' := h2

open Classical in
/-- Integers divisible by the square of some number above `z₀` are few. -/
private theorem card_sq_dvd_le (z₀ N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => ∃ q, z₀ < q ∧ q ^ 2 ∣ n)).card ≤
      ∑ q ∈ Finset.Ioc z₀ N, N / q ^ 2 := by
  classical
  calc _ ≤ ((Finset.Ioc z₀ N).biUnion fun q =>
        (Finset.Ioc 0 N).filter (fun n => q ^ 2 ∣ n)).card := by
        apply Finset.card_le_card
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnN⟩, q, hq, hdvd⟩ := hn
        rw [Finset.mem_biUnion]
        have hqn : q ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
        have : q ≤ N := by nlinarith
        exact ⟨q, Finset.mem_Ioc.mpr ⟨hq, this⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, hnN⟩, hdvd⟩⟩
    _ ≤ ∑ q ∈ Finset.Ioc z₀ N, ((Finset.Ioc 0 N).filter (fun n => q ^ 2 ∣ n)).card :=
        Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl fun q _ => Nat.Ioc_filter_dvd_card_eq_div N (q ^ 2)

private theorem sum_inv_sq_le (z₀ N : ℕ) (hz : 1 ≤ z₀) :
    ∑ q ∈ Finset.Ioc z₀ N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / z₀ := by
  rcases Nat.lt_or_ge N z₀ with h | h
  · have : Finset.Ioc z₀ N = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]; positivity
  have key : ∀ M, z₀ ≤ M → ∑ q ∈ Finset.Ioc z₀ M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / z₀ - 1 / M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ioc_succ_top hM]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have h1 := key N h
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

/-- The largest prime factor (zero for `n ≤ 1`). -/
private def lpf (n : ℕ) : ℕ := n.primeFactors.sup id

private theorem lpf_mem {n : ℕ} (hn : 2 ≤ n) : lpf n ∈ n.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  rw [lpf, he]; exact hi

private theorem le_lpf {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0) : q ≤ lpf n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩)

/-- Integers with a small cofactor of their largest prime factor, counted by primes. -/
private theorem card_small_cofactor_le (Y N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => 2 ≤ n ∧ n / lpf n < Y)).card ≤
      ∑ m ∈ Finset.range Y, Nat.primeCounting (N / m) := by
  classical
  calc _ ≤ ((Finset.range Y).sigma fun m => Nat.primesLE (N / m)).card := by
        refine Finset.card_le_card_of_injOn (fun n => ⟨n / lpf n, lpf n⟩) ?_ ?_
        · intro n hn
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hn
          obtain ⟨⟨_, hnN⟩, hn2, hY⟩ := hn
          have hmem := lpf_mem hn2
          have hp := Nat.prime_of_mem_primeFactors hmem
          have hdvd := Nat.dvd_of_mem_primeFactors hmem
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
          refine ⟨hY, ?_⟩
          rw [Finset.mem_coe, Nat.primesLE, Nat.mem_primesBelow]
          refine ⟨?_, hp⟩
          have h1 : n / lpf n * lpf n = n := Nat.div_mul_cancel hdvd
          have hm0 : 0 < n / lpf n := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
          have : lpf n ≤ N / (n / lpf n) := by
            rw [Nat.le_div_iff_mul_le hm0]; rw [mul_comm, h1]; exact hnN
          omega
        · intro n hn n' hn' h
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hn hn'
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          have h1 : n / lpf n * lpf n = n := Nat.div_mul_cancel
            (Nat.dvd_of_mem_primeFactors (lpf_mem hn.2.1))
          have h2 : n' / lpf n' * lpf n' = n' := Nat.div_mul_cancel
            (Nat.dvd_of_mem_primeFactors (lpf_mem hn'.2.1))
          rw [← h1, ← h2, h.1, h.2]
    _ = _ := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun m _ => Nat.primesLE_card_eq_primeCounting _

private theorem sum_primeCounting_le {Y N : ℕ} (hY : 1 ≤ Y) (hNY : 2 ≤ N / Y) :
    (∑ m ∈ Finset.range Y, (Nat.primeCounting (N / m) : ℝ)) ≤
      13 / 10 * N * (1 + Real.log Y) / Real.log (N / Y : ℕ) := by
  obtain ⟨Y', rfl⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.div_zero, Nat.primeCounting_zero, Nat.cast_zero, add_zero]
  have hL : 0 < Real.log (N / (Y' + 1) : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N / (Y' + 1) by omega))
  have hterm : ∀ i ∈ Finset.range Y', (Nat.primeCounting (N / (i + 1)) : ℝ) ≤
      13 / 10 * N / Real.log (N / (Y' + 1) : ℕ) * (1 / ((i : ℝ) + 1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hk : N / (Y' + 1) ≤ N / (i + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hk2 : 2 ≤ N / (i + 1) := hNY.trans hk
    have h1 := MetaMathlibExt.primeCounting_le_thirteen_tenths hk2
    have hlog : Real.log (N / (Y' + 1) : ℕ) ≤ Real.log (N / (i + 1) : ℕ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N / (Y' + 1) by omega))
        (by exact_mod_cast hk)
    have hkle : ((N / (i + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((i : ℝ) + 1) := by
      have := Nat.cast_div_le (m := N) (n := i + 1) (α := ℝ)
      simpa using this
    have hk0 : (0 : ℝ) ≤ ((N / (i + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (Nat.primeCounting (N / (i + 1)) : ℝ) ≤ 13 / 10 * ((N / (i + 1) : ℕ) : ℝ) /
          Real.log (N / (i + 1) : ℕ) := h1
      _ ≤ 13 / 10 * ((N / (i + 1) : ℕ) : ℝ) / Real.log (N / (Y' + 1) : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) hL hlog
      _ ≤ 13 / 10 * ((N : ℝ) / ((i : ℝ) + 1)) / Real.log (N / (Y' + 1) : ℕ) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ Finset.range Y', 13 / 10 * N / Real.log (N / (Y' + 1) : ℕ) *
        (1 / ((i : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ = 13 / 10 * N / Real.log (N / (Y' + 1) : ℕ) * (harmonic Y' : ℝ) := by
        rw [← Finset.mul_sum, harmonic]; push_cast; congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [one_div]
    _ ≤ 13 / 10 * N / Real.log (N / (Y' + 1) : ℕ) * (1 + Real.log (Y' + 1 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (harmonic_le_one_add_log Y').trans ?_
        rcases Nat.eq_zero_or_pos Y' with h | h
        · subst h; simp
        · have : Real.log Y' ≤ Real.log (Y' + 1 : ℕ) :=
            Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
          linarith
    _ = _ := by ring

private theorem one_mem : IsLargestUnitDenominator 1 := ⟨{1}, by simp, by simp, by simp⟩

open Classical in
/-- Every exception lies in one of three small sets. -/
private theorem card_bad_le (N z₀ b : ℕ) (hz₀ : 2 ≤ z₀) (hb : 20 ≤ b) (hbz : Nat.log 2 z₀ < b)
    (hbN : Nat.log 2 N + 2 ≤ b * (b - 3)) :
    ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card ≤
      ∑ m ∈ Finset.range (2 ^ (3 * b)), Nat.primeCounting (N / m) +
        ∑ q ∈ Finset.Ioc z₀ N, N / q ^ 2 +
          ∑ _q ∈ Finset.Icc 2 z₀, (Nat.log 2 N + 1) * (Nat.sqrt N + 1) := by
  set Y := 2 ^ (3 * b)
  have hsub : ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n) ⊆
      ((Finset.Icc 1 N).filter (fun n => 2 ≤ n ∧ n / lpf n < Y)) ∪
        ((Finset.Icc 1 N).filter (fun n => ∃ q, z₀ < q ∧ q ^ 2 ∣ n)) ∪
          (Finset.Icc 2 z₀).biUnion (fun q =>
            (Finset.Icc 1 N).filter (fun n => Nat.sqrt n < q ^ n.factorization q)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hnA⟩ := hn
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
      not_or, not_and, not_exists, not_lt] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 1 := by omega
        subst this; exact absurd one_mem hnA
      · exact h
    have hY := h1 ⟨hn1, hnN⟩ hn2
    have hmem := lpf_mem hn2
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hpn := Nat.dvd_of_mem_primeFactors hmem
    set p := lpf n
    set m := n / p
    set a := Nat.log 2 m / 3
    have hm0 : m ≠ 0 := by
      have : 1 ≤ Y := Nat.one_le_two_pow
      omega
    have hlogm : 3 * b ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hY
    have hab : b ≤ a := by omega
    apply hnA
    refine mem_of_good (p := p) (a := a) (z₀ := z₀) hp hpn
      (fun q hq hqn => le_lpf hq hqn (by omega)) (by omega) ?_ ?_ ?_ hz₀ ?_ ?_ ?_
    · have h3a : 3 * a ≤ Nat.log 2 m := by omega
      exact (Nat.pow_le_pow_right (by norm_num) h3a).trans (Nat.pow_log_le_self 2 hm0)
    · have h3a : Nat.log 2 m + 1 ≤ 3 * a + 3 := by omega
      exact (Nat.lt_pow_succ_log_self (by norm_num) m).trans_le
        (Nat.pow_le_pow_right (by norm_num) h3a)
    · have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpn).trans hnN
      have hN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have hbb : b * (b - 3) ≤ a * (a - 3) := Nat.mul_le_mul hab (by omega)
      calc 2 * p ≤ 2 * 2 ^ (Nat.log 2 N + 1) := by omega
        _ = 2 ^ (Nat.log 2 N + 2) := by rw [← pow_succ']
        _ ≤ 2 ^ (a * (a - 3)) := Nat.pow_le_pow_right (by norm_num) (hbN.trans hbb)
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z₀
      exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · intro q hq hqz hsq
      exact h2 ⟨hn1, hnN⟩ q hqz hsq
    · intro q hq hqz
      exact h3 q ⟨hq.two_le, hqz⟩ ⟨hn1, hnN⟩
  calc _ ≤ (((Finset.Icc 1 N).filter (fun n => 2 ≤ n ∧ n / lpf n < Y)) ∪
        ((Finset.Icc 1 N).filter (fun n => ∃ q, z₀ < q ∧ q ^ 2 ∣ n)) ∪
          (Finset.Icc 2 z₀).biUnion (fun q =>
            (Finset.Icc 1 N).filter (fun n => Nat.sqrt n < q ^ n.factorization q))).card :=
        Finset.card_le_card hsub
    _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (card_small_cofactor_le Y N)
            (card_sq_dvd_le z₀ N))) ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q hq => ?_)
        exact card_large_part_le q N (Finset.mem_Icc.mp hq).1

private theorem large_part_bound {N z₀ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 20 ≤ Nat.log 2 N / 2)
    (hk' : (z₀ : ℝ) / δ ≤ (Nat.log 2 N / 2 : ℕ)) :
    (z₀ : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ)) ≤ δ * N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.log_zero_right] at hk
    omega
  set ℓ := Nat.log 2 N
  set k := ℓ / 2
  set s := Nat.sqrt N
  have h2ℓ : 2 ^ ℓ ≤ N := Nat.pow_log_le_self 2 hN0
  have hs : 2 ^ k ≤ s := by
    rw [Nat.le_sqrt, ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2ℓ
  have hpow := pow_two_ge_mul_sq hk
  have hkq : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : ((s : ℕ) : ℝ) * s ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hs2 : (1000 : ℝ) * k ^ 2 ≤ s := by
    have : 1000 * k ^ 2 ≤ s := hpow.trans hs
    exact_mod_cast this
  have hℓk : (ℓ : ℝ) ≤ 2 * k + 1 := by
    have : ℓ ≤ 2 * k + 1 := by omega
    exact_mod_cast this
  have hz : (z₀ : ℝ) ≤ δ * k := by rwa [div_le_iff₀ hδ, mul_comm] at hk'
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  push_cast
  have h1 : (z₀ : ℝ) * ((ℓ + 1) * (s + 1)) ≤ δ * k * ((2 * k + 2) * (2 * s)) := by
    have hz0 : (0 : ℝ) ≤ z₀ := Nat.cast_nonneg _
    have hs1 : (1 : ℝ) ≤ s := by nlinarith
    apply mul_le_mul hz _ (by positivity) (by positivity)
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : δ * k * ((2 * k + 2) * (2 * s)) ≤ δ * (s * s) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    have : (k : ℝ) * (2 * k + 2) * 2 ≤ s := by nlinarith
    nlinarith
  nlinarith

private theorem small_cofactor_bound {N b : ℕ} {δ : ℝ} (hℓ : 3 * b + 1 ≤ Nat.log 2 N)
    (hineq : 26 / 10 * (1 + 3 * (b : ℝ)) ≤ δ * ((Nat.log 2 N : ℝ) - 3 * b)) :
    (∑ m ∈ Finset.range (2 ^ (3 * b)), (Nat.primeCounting (N / m) : ℝ)) ≤ δ * N := by
  set ℓ := Nat.log 2 N
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [ℓ] at hℓ
  have h2ℓ : 2 ^ ℓ ≤ N := Nat.pow_log_le_self 2 hN0
  have hNY : 2 ^ (ℓ - 3 * b) ≤ N / 2 ^ (3 * b) := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2ℓ
  have hNY2 : 2 ≤ N / 2 ^ (3 * b) :=
    le_trans (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ℓ - 3 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)) hNY
  have hmain := sum_primeCounting_le (Y := 2 ^ (3 * b)) Nat.one_le_two_pow hNY2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogY : Real.log ((2 ^ (3 * b) : ℕ) : ℝ) ≤ 3 * b := by
    push_cast
    rw [Real.log_pow]
    push_cast
    have : (0 : ℝ) ≤ 3 * b := by positivity
    nlinarith
  have hd : (1 : ℝ) ≤ (ℓ : ℝ) - 3 * b := by
    have : (3 * b + 1 : ℕ) ≤ ℓ := hℓ
    have : ((3 * b + 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast this
    push_cast at this; linarith
  have hlogNY : ((ℓ : ℝ) - 3 * b) / 2 ≤ Real.log ((N / 2 ^ (3 * b) : ℕ) : ℝ) := by
    have h1 : Real.log ((2 ^ (ℓ - 3 * b) : ℕ) : ℝ) ≤ Real.log ((N / 2 ^ (3 * b) : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hNY)
    have h2 : Real.log ((2 ^ (ℓ - 3 * b) : ℕ) : ℝ) = ((ℓ - 3 * b : ℕ) : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have h3 : ((ℓ - 3 * b : ℕ) : ℝ) = (ℓ : ℝ) - 3 * b := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2, h3] at h1
    nlinarith
  have hpos : (0 : ℝ) < ((ℓ : ℝ) - 3 * b) / 2 := by linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine hmain.trans ?_
  rw [div_le_iff₀ (hpos.trans_le hlogNY)]
  calc 13 / 10 * (N : ℝ) * (1 + Real.log ((2 ^ (3 * b) : ℕ) : ℝ)) ≤
        13 / 10 * N * (1 + 3 * b) := by gcongr
    _ = N * (26 / 10 * (1 + 3 * b)) / 2 := by ring
    _ ≤ N * (δ * ((ℓ : ℝ) - 3 * b)) / 2 := by gcongr
    _ = δ * N * (((ℓ : ℝ) - 3 * b) / 2) := by ring
    _ ≤ δ * N * Real.log ((N / 2 ^ (3 * b) : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left hlogNY
        have : 0 ≤ δ := by
          by_contra h
          push Not at h
          have : δ * ((ℓ : ℝ) - 3 * b) < 0 := mul_neg_of_neg_of_pos h (by linarith)
          have : (0 : ℝ) < 26 / 10 * (1 + 3 * b) := by positivity
          linarith
        positivity

private theorem real_ineq_T1 {K K' δ s ℓ b C₀ : ℝ} (hs1 : 1 ≤ s) (hKs : K + K' ≤ s)
    (hK'0 : 0 ≤ K') (hδ : 0 < δ) (hsq : s * s ≤ ℓ) (hb : b ≤ s + C₀)
    (e1 : K * δ = 78 / 10 + 3 * δ) (e2 : K' * δ = 26 / 10 + 78 / 10 * C₀ + 3 * δ * C₀) :
    26 / 10 * (1 + 3 * b) ≤ δ * (ℓ - 3 * b) := by
  have h1 : K * s + K' ≤ s * s := by
    have : K' ≤ K' * s := le_mul_of_one_le_right hK'0 hs1
    have : (K + K') * s ≤ s * s := mul_le_mul_of_nonneg_right hKs (by linarith)
    linarith
  have h2 : 26 / 10 * (1 + 3 * b) + δ * (3 * b) ≤
      26 / 10 * (1 + 3 * (s + C₀)) + δ * (3 * (s + C₀)) := by
    have : δ * (3 * b) ≤ δ * (3 * (s + C₀)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le; linarith
    linarith
  have h3 : 26 / 10 * (1 + 3 * (s + C₀)) + δ * (3 * (s + C₀)) = δ * K * s + δ * K' := by
    rw [mul_comm δ K, e1, mul_comm δ K', e2]; ring
  have h4 : δ * K * s + δ * K' ≤ δ * ℓ := by
    have : δ * (K * s + K') ≤ δ * ℓ := mul_le_mul_of_nonneg_left (h1.trans hsq) hδ.le
    linarith
  linarith

open Classical in
/-- Counting the exceptions: for every `ε > 0`, eventually at most `ε N` of the integers in
`[1, N]` fail the membership criterion. -/
private theorem eventually_card_bad_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card
      ≤ ε * N := by
  set δ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  set z₀ := ⌈3 / ε⌉₊ + 2 with hz₀_def
  have hz₀ : 2 ≤ z₀ := by omega
  have hz₀q : (3 / ε : ℝ) ≤ z₀ := by
    have := Nat.le_ceil (3 / ε)
    have : ((⌈3 / ε⌉₊ : ℕ) : ℝ) ≤ z₀ := by exact_mod_cast (by omega : ⌈3 / ε⌉₊ ≤ z₀)
    linarith
  have hz₀pos : (0 : ℝ) < z₀ := by exact_mod_cast (by omega : 0 < z₀)
  have hz₀δ : (1 : ℝ) / z₀ ≤ δ := by
    rw [div_le_iff₀ hz₀pos, hδ_def]
    have : 3 / ε * ε = 3 := by field_simp
    nlinarith
  set C₀ := 25 + Nat.log 2 z₀ with hC₀_def
  set K : ℝ := (78 / 10 + 3 * δ) / δ with hK_def
  set K' : ℝ := (26 / 10 + 78 / 10 * C₀ + 3 * δ * C₀) / δ with hK'_def
  set M₀ := ⌈K + K'⌉₊ + 3 * C₀ + 4 + 2 * ⌈(z₀ : ℝ) / δ⌉₊ + 42 with hM₀_def
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (M₀ * M₀))] with N hN
  set ℓ := Nat.log 2 N with hℓ_def
  have hℓ : M₀ * M₀ ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hN
  set sℓ := Nat.sqrt ℓ with hsℓ_def
  have hsℓ : M₀ ≤ sℓ := Nat.le_sqrt.mpr hℓ
  have hsℓsq : sℓ * sℓ ≤ ℓ := Nat.sqrt_le ℓ
  have hsℓlt : ℓ < (sℓ + 1) * (sℓ + 1) := Nat.lt_succ_sqrt ℓ
  set b := max (max 20 (sℓ + 5)) (Nat.log 2 z₀ + 1) with hb_def
  have hb20 : 20 ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbs : sℓ + 5 ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbz : Nat.log 2 z₀ < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hbC : b ≤ sℓ + C₀ := by
    rw [hb_def]; refine max_le (max_le (by omega) (by omega)) (by omega)
  have hbN : ℓ + 2 ≤ b * (b - 3) := by
    have : (sℓ + 5) * (sℓ + 2) ≤ b * (b - 3) := Nat.mul_le_mul hbs (by omega)
    have e : (sℓ + 5) * (sℓ + 2) = (sℓ + 1) * (sℓ + 1) + (5 * sℓ + 9) := by ring
    omega
  have hcard := card_bad_le N z₀ b hz₀ hb20 hbz hbN
  -- the three bounds
  have hsℓR : (M₀ : ℝ) ≤ sℓ := by exact_mod_cast hsℓ
  have hKK : K + K' ≤ (M₀ : ℝ) := by
    have := Nat.le_ceil (K + K')
    have : ((⌈K + K'⌉₊ : ℕ) : ℝ) ≤ M₀ := by exact_mod_cast (by omega : ⌈K + K'⌉₊ ≤ M₀)
    linarith
  have hK'0 : 0 ≤ K' := by positivity
  have hsq : (sℓ : ℝ) * sℓ ≤ ℓ := by exact_mod_cast hsℓsq
  have hbCR : (b : ℝ) ≤ sℓ + C₀ := by exact_mod_cast hbC
  have hC₀3 : 3 * C₀ + 4 ≤ sℓ := by omega
  have h1 : 3 * b + 1 ≤ ℓ := by
    have : 4 * sℓ ≤ sℓ * sℓ := Nat.mul_le_mul_right sℓ (by omega)
    omega
  have hT1 := small_cofactor_bound (δ := δ) h1 (by
    have hs1 : (1 : ℝ) ≤ sℓ := by exact_mod_cast (by omega : 1 ≤ sℓ)
    have e1 : K * δ = 78 / 10 + 3 * δ := by rw [hK_def]; field_simp
    have e2 : K' * δ = 26 / 10 + 78 / 10 * C₀ + 3 * δ * C₀ := by rw [hK'_def]; field_simp
    exact real_ineq_T1 hs1 (hKK.trans hsℓR) hK'0 hδ hsq hbCR e1 e2)
  have hT2 : ((∑ q ∈ Finset.Ioc z₀ N, N / q ^ 2 : ℕ) : ℝ) ≤ δ * N := by
    push_cast
    calc (∑ q ∈ Finset.Ioc z₀ N, ((N / q ^ 2 : ℕ) : ℝ)) ≤
          ∑ q ∈ Finset.Ioc z₀ N, (N : ℝ) * (1 / (q : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro q _
          have := Nat.cast_div_le (m := N) (n := q ^ 2) (α := ℝ)
          push_cast at this
          rw [mul_one_div]; exact this
      _ = N * ∑ q ∈ Finset.Ioc z₀ N, (1 : ℝ) / (q : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ N * (1 / z₀) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_sq_le z₀ N (by omega)) (Nat.cast_nonneg _)
      _ ≤ N * δ := by gcongr
      _ = δ * N := by ring
  have hT3 : ((∑ _q ∈ Finset.Icc 2 z₀, (Nat.log 2 N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) ≤
      δ * N := by
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    have hk : 20 ≤ Nat.log 2 N / 2 := by
      have : 42 ≤ M₀ := by omega
      have : M₀ ≤ M₀ * M₀ := Nat.le_mul_self M₀
      omega
    have hk' : (z₀ : ℝ) / δ ≤ (Nat.log 2 N / 2 : ℕ) := by
      have h1 := Nat.le_ceil ((z₀ : ℝ) / δ)
      have h2 : 2 * ⌈(z₀ : ℝ) / δ⌉₊ + 2 ≤ Nat.log 2 N := by
        have : M₀ ≤ M₀ * M₀ := Nat.le_mul_self M₀
        omega
      have h3 : ⌈(z₀ : ℝ) / δ⌉₊ ≤ Nat.log 2 N / 2 := by omega
      have : ((⌈(z₀ : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ (Nat.log 2 N / 2 : ℕ) := by exact_mod_cast h3
      linarith
    have := large_part_bound (N := N) (z₀ := z₀) hδ hk hk'
    have hle : ((z₀ + 1 - 2 : ℕ) : ℝ) ≤ z₀ := by exact_mod_cast (by omega : z₀ + 1 - 2 ≤ z₀)
    push_cast at this ⊢
    have hpos : (0 : ℝ) ≤ ((Nat.log 2 N : ℝ) + 1) * ((Nat.sqrt N : ℝ) + 1) := by positivity
    calc ((z₀ + 1 - 2 : ℕ) : ℝ) * (((Nat.log 2 N : ℝ) + 1) * ((Nat.sqrt N : ℝ) + 1)) ≤
          z₀ * (((Nat.log 2 N : ℝ) + 1) * ((Nat.sqrt N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hle hpos
      _ ≤ δ * N := this
  have hcardR : (((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card : ℝ) ≤
      ((∑ m ∈ Finset.range (2 ^ (3 * b)), Nat.primeCounting (N / m) +
        ∑ q ∈ Finset.Ioc z₀ N, N / q ^ 2 +
          ∑ _q ∈ Finset.Icc 2 z₀, (Nat.log 2 N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hcardR hT2 hT3
  have : δ * N + δ * N + δ * N = ε * N := by rw [hδ_def]; ring
  linarith

private theorem density_from_cases : largestUnitDenominatorsDensityOne := by
  classical
  unfold largestUnitDenominatorsDensityOne
  have hcard : ∀ N : ℕ, (({n | IsLargestUnitDenominator n} ∩ Set.Icc 1 N).ncard : ℝ) =
      N - ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card := by
    intro N
    have h1 : ({n | IsLargestUnitDenominator n} ∩ Set.Icc 1 N) =
        ↑((Finset.Icc 1 N).filter fun n => IsLargestUnitDenominator n) := by
      ext n; simp [and_comm]
    rw [h1, Set.ncard_coe_finset]
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (p := fun n => IsLargestUnitDenominator n)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h2
    have : (((Finset.Icc 1 N).filter fun n => IsLargestUnitDenominator n).card : ℝ) +
        ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card = N := by
      exact_mod_cast h2
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (eventually_card_bad_le (ε / 2) (by positivity)).exists_forall_of_atTop
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hb := hN₀ N (le_of_max_le_left hN)
  rw [hcard, Real.dist_eq]
  have hb0 : (0 : ℝ) ≤ ((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card :=
    Nat.cast_nonneg _
  set b := (((Finset.Icc 1 N).filter fun n => ¬ IsLargestUnitDenominator n).card : ℝ)
  have hN0 : (0 : ℝ) < N := by linarith
  have : ((N : ℝ) - b) / N - 1 = -(b / N) := by field_simp; ring
  rw [this, abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
  nlinarith

end Helpers

/--
Resolved true: Martin proved that the complement `B` of `A` has `|B ∩ [1, x]| / x ≍ log log x / log
x`, so `A` has density `1`. erdosproblems.com/292 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #292, https://www.erdosproblems.com/292 (status PROVED); P. Erdős and R. L.
Graham, Old and new problems and results in combinatorial number theory (1980), p. 35; resolution:
G. Martin, Denser Egyptian fractions, Acta Arith. (2000), 231-260, erdosproblems.com/292: proved by
Martin, who shows that B = ℕ \ A satisfies |B ∩ [1, x]| / x ≍ log log x / log x,
https://www.erdosproblems.com/292.
-/
public theorem largestUnitDenominatorsDensityOne_holds : largestUnitDenominatorsDensityOne :=
  density_from_cases

end MathlibExt.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292Wanted
