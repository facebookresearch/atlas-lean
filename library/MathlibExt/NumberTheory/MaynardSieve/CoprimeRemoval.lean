/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.SieveSums
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-!
# Removing the pairwise coprimality condition from multiplicative sums

Sums over tuples `u = (u_1, …, u_k)` with `u_1 ⋯ u_k` squarefree and coprime to `W` differ from
the corresponding products of one-dimensional sums by a tail over primes `p > D` dividing two
coordinates, when every prime `p ≤ D` divides `W`.

Source: [J. Maynard, *Small gaps between primes* (proofs of Lemma 6.2, (6.5), and Lemma 6.3,
(6.17))][maynard2015smallgaps], where the condition `(u_i, u_j) = 1` is dropped at the cost of the
terms with a common prime factor `p > D₀`; the general form is derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset


/-- `sfWeight W f x = f x` if `x` is squarefree and coprime to `W`, and `0` otherwise.

Source: derived here; it encodes the support condition of
[J. Maynard, *Small gaps between primes* (Section 5)][maynard2015smallgaps], where the variables
are restricted to squarefree integers coprime to `W`. -/
noncomputable def sfWeight (W : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if Squarefree x ∧ Nat.Coprime x W then f x else 0

/-- **A product is squarefree iff the factors are squarefree and pairwise coprime**: for
`u : Fin k → ℕ`, `∏ i, u i` is squarefree iff every `u i` is squarefree and `u i`, `u j` are
coprime for all `i ≠ j`.

Source: derived here. -/
theorem squarefree_prod_iff {k : ℕ} {u : Fin k → ℕ} :
    Squarefree (∏ i, u i) ↔ (∀ i, Squarefree (u i)) ∧
      ∀ i j, i ≠ j → Nat.Coprime (u i) (u j) := by
  constructor
  · intro h
    refine ⟨fun i => h.squarefree_of_dvd (Finset.dvd_prod_of_mem u (Finset.mem_univ i)),
      fun i j hij => ?_⟩
    have hdvd : u i * u j ∣ ∏ l, u l := by
      rw [← Finset.prod_pair hij]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    exact Nat.coprime_of_squarefree_mul (h.squarefree_of_dvd hdvd)
  · rintro ⟨h1, h2⟩
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.mp (h2 i j hij)) fun i _ => h1 i

/-- weight of multiples of p -/
private theorem sum_sfWeight_dvd_le {W M p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ x ∈ Finset.Icc 1 M with p ∣ x, sfWeight W f x ≤
      f p * ∑ v ∈ Finset.Icc 1 M, sfWeight W f v := by
  rw [Finset.mul_sum]
  have hinj : Set.InjOn (fun x => x / p) ↑({x ∈ Finset.Icc 1 M | p ∣ x}) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact (Nat.div_left_inj hx.2 hy.2).mp hxy
  have hnn : ∀ v, 0 ≤ sfWeight W f v := fun v => by unfold sfWeight; split_ifs <;> simp [hf0]
  calc ∑ x ∈ Finset.Icc 1 M with p ∣ x, sfWeight W f x
      ≤ ∑ x ∈ Finset.Icc 1 M with p ∣ x, f p * sfWeight W f (x / p) := by
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        obtain ⟨v, rfl⟩ := hx.2
        rw [Nat.mul_div_cancel_left v hp.pos]
        unfold sfWeight
        by_cases hsq : Squarefree (p * v) ∧ Nat.Coprime (p * v) W
        · have hv : Squarefree v := hsq.1.squarefree_of_dvd (dvd_mul_left v p)
          have hvW : Nat.Coprime v W := Nat.Coprime.coprime_dvd_left (dvd_mul_left v p) hsq.2
          have hpv : Nat.Coprime p v := (Nat.squarefree_mul_iff.mp hsq.1).1
          rw [ite_eq_left hsq, ite_eq_left ⟨hv, hvW⟩, hfmul p v hpv]
        · rw [ite_eq_right hsq]
          split_ifs <;> simp [hf0, mul_nonneg]
    _ = ∑ v ∈ ({x ∈ Finset.Icc 1 M | p ∣ x}).image (fun x => x / p), f p * sfWeight W f v :=
        (Finset.sum_image (f := fun v => f p * sfWeight W f v) hinj).symm
    _ ≤ ∑ v ∈ Finset.Icc 1 M, f p * sfWeight W f v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => mul_nonneg (hf0 p) (hnn v)
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        obtain ⟨⟨hx1, hxM⟩, hpx⟩ := hx
        refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpx) hp.pos, (Nat.div_le_self x p).trans hxM⟩

/-- **The squarefree weight of a nonnegative function is nonnegative.**

Source: derived here. -/
theorem sfWeight_nonneg {W : ℕ} {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (x : ℕ) :
    0 ≤ sfWeight W f x := by
  unfold sfWeight; split_ifs <;> simp [hf0]

private theorem sum_prod_dvd_le {k M W p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) {i j : Fin k} (hij : i ≠ j) :
    ∑ u ∈ sieveBox k M, (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l) ≤
      f p ^ 2 * (∑ v ∈ Finset.Icc 1 M, sfWeight W f v) ^ k := by
  classical
  set S := ∑ v ∈ Finset.Icc 1 M, sfWeight W f v
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun v _ => sfWeight_nonneg hf0 v
  have hrw : ∀ u : Fin k → ℕ, (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) *
      ∏ l, sfWeight W f (u l) = ∏ l, (if (l = i ∨ l = j) → p ∣ u l then 1 else 0) *
        sfWeight W f (u l) := by
    intro u
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hc : p ∣ u i ∧ p ∣ u j
    · rw [ite_eq_left hc]
      symm
      refine Finset.prod_eq_one fun l _ => ?_
      rw [ite_eq_left]
      rintro (rfl | rfl)
      exacts [hc.1, hc.2]
    · rw [ite_eq_right hc]
      symm
      push Not at hc
      by_cases hi : p ∣ u i
      · exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (by
          push Not; exact ⟨Or.inr rfl, hc hi⟩))
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by
          push Not; exact ⟨Or.inl rfl, hi⟩))
  simp_rw [hrw]
  rw [sieveBox, ← Finset.prod_univ_sum (fun _ : Fin k => Finset.Icc 1 M)
    (fun l x => (if (l = i ∨ l = j) → p ∣ x then (1 : ℝ) else 0) * sfWeight W f x)]
  have hfac : ∀ l, ∑ x ∈ Finset.Icc 1 M, (if (l = i ∨ l = j) → p ∣ x then (1 : ℝ) else 0) *
      sfWeight W f x ≤ (if l = i ∨ l = j then f p else 1) * S := by
    intro l
    by_cases hl : l = i ∨ l = j
    · rw [ite_eq_left hl]
      simp only [hl, true_implies]
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact sum_sfWeight_dvd_le hp f hf0 hfmul
    · simp only [hl, false_implies, ite_true, ite_false, one_mul]
      exact le_rfl
  have hpow : ∏ l : Fin k, (if l = i ∨ l = j then f p else 1) = f p ^ 2 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have : Finset.univ.filter (fun l : Fin k => l = i ∨ l = j) = {i, j} := by
      ext l; simp
    rw [this, Finset.card_pair hij]
  calc ∏ l, ∑ x ∈ Finset.Icc 1 M, (if (l = i ∨ l = j) → p ∣ x then (1 : ℝ) else 0) *
        sfWeight W f x ≤ ∏ l : Fin k, ((if l = i ∨ l = j then f p else 1) * S) := by
        refine Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun x _ =>
          mul_nonneg (by positivity) (sfWeight_nonneg hf0 x)) fun l _ => hfac l
    _ = f p ^ 2 * S ^ k := by
        rw [Finset.prod_mul_distrib, hpow, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- **Dropping pairwise coprimality costs at most a tail over primes `p > D`.** Suppose every
prime `p ≤ D` divides `W`, `f ≥ 0` satisfies `f (a b) = f a f b` for coprime `a`, `b`, and
`|G u| ≤ GMax` for every `u`. Then, over the box `sieveBox k M` of tuples `u` with
`1 ≤ u i ≤ M`, the sum of `(∏ i, sfWeight W f (u i)) G u` and the sum of `(∏ i, f (u i)) G u`
over the tuples with `∏ i, u i` squarefree and coprime to `W` differ by at most
`GMax k² (∑_{D < p ≤ M} f(p)²) (∑_{1 ≤ v ≤ M} sfWeight W f v) ^ k`.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 6.2,
(6.5))][maynard2015smallgaps]: two integers coprime to `W` with a common factor share a prime
`p > D₀`. This general form and its constant are derived here. -/
theorem abs_sum_prod_sfWeight_sub_le {k M W D : ℕ} (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b)
    (G : (Fin k → ℕ) → ℝ) (GMax : ℝ) (hG : ∀ u, |G u| ≤ GMax) :
    |∑ u ∈ sieveBox k M, (∏ i, sfWeight W f (u i)) * G u -
        ∑ u ∈ sieveBox k M with Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
          (∏ i, f (u i)) * G u| ≤
      GMax * (k * k) * (∑ p ∈ Finset.Icc 1 M with p.Prime ∧ D < p, f p ^ 2) *
        (∑ v ∈ Finset.Icc 1 M, sfWeight W f v) ^ k := by
  classical
  set S := ∑ v ∈ Finset.Icc 1 M, sfWeight W f v
  set P := (Finset.Icc 1 M).filter (fun p => p.Prime ∧ D < p)
  have hGM : 0 ≤ GMax := (abs_nonneg _).trans (hG 0)
  -- the difference is a sum over bad tuples
  set bad : (Fin k → ℕ) → Prop := fun u => ¬ (Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W)
  have hdiff : ∑ u ∈ sieveBox k M, (∏ i, sfWeight W f (u i)) * G u -
      ∑ u ∈ sieveBox k M with Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
        (∏ i, f (u i)) * G u =
      ∑ u ∈ sieveBox k M, (if bad u then (1 : ℝ) else 0) * ((∏ i, sfWeight W f (u i)) * G u) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hb : bad u
    · have : ¬ (Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W) := hb
      rw [ite_eq_right this, ite_eq_left hb]; ring
    · have hg : Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W := not_not.mp hb
      rw [ite_eq_left hg, ite_eq_right hb]
      have : ∀ i, sfWeight W f (u i) = f (u i) := fun i => by
        unfold sfWeight
        rw [ite_eq_left ⟨(squarefree_prod_iff.mp hg.1).1 i,
          Nat.coprime_fintype_prod_left_iff.mp hg.2 i⟩]
      simp [this]
  rw [hdiff]
  -- bound the bad indicator by a sum over (i, j, p)
  have hbad : ∀ u ∈ sieveBox k M, (if bad u then (1 : ℝ) else 0) * ∏ i, sfWeight W f (u i) ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P,
        (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l) := by
    intro u hu
    have hnn : 0 ≤ ∏ l, sfWeight W f (u l) := Finset.prod_nonneg fun l _ => sfWeight_nonneg hf0 _
    by_cases hb : bad u
    · rw [ite_eq_left hb, one_mul]
      by_cases hall : ∀ i, Squarefree (u i) ∧ Nat.Coprime (u i) W
      · have hnc : ¬ ∀ i j, i ≠ j → Nat.Coprime (u i) (u j) := by
          intro hc
          exact hb ⟨squarefree_prod_iff.mpr ⟨fun i => (hall i).1, hc⟩,
            Nat.coprime_fintype_prod_left_iff.mpr fun i => (hall i).2⟩
        push Not at hnc
        obtain ⟨i, j, hij, hcop⟩ := hnc
        obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
        have hui : 1 ≤ u i ∧ u i ≤ M := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
        have hpP : p ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpi).trans hui.2⟩, hp, ?_⟩
          by_contra hle
          have hpW := hWD p hp (by omega)
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpi
            (hall i).2) hpW)
        have hterm : ∏ l, sfWeight W f (u l) = (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) *
            ∏ l, sfWeight W f (u l) := by rw [ite_eq_left ⟨hpi, hpj⟩, one_mul]
        calc ∏ l, sfWeight W f (u l)
            = (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l) := hterm
          _ ≤ ∑ p' ∈ P, (if p' ∣ u i ∧ p' ∣ u j then (1 : ℝ) else 0) *
                ∏ l, sfWeight W f (u l) :=
              Finset.single_le_sum (f := fun p' => (if p' ∣ u i ∧ p' ∣ u j then (1 : ℝ) else 0) *
                ∏ l, sfWeight W f (u l)) (fun p' _ => mul_nonneg (by positivity) hnn) hpP
          _ ≤ ∑ j' ∈ Finset.univ.filter (· ≠ i), ∑ p' ∈ P,
                (if p' ∣ u i ∧ p' ∣ u j' then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l) :=
              Finset.single_le_sum (f := fun j' => ∑ p' ∈ P,
                (if p' ∣ u i ∧ p' ∣ u j' then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l))
                (fun j' _ => Finset.sum_nonneg fun p' _ => mul_nonneg (by positivity) hnn)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩)
          _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.univ.filter (· ≠ i'),
                ∑ p' ∈ P, (if p' ∣ u i' ∧ p' ∣ u j' then (1 : ℝ) else 0) *
                  ∏ l, sfWeight W f (u l))
                (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun p' _ =>
                  mul_nonneg (by positivity) hnn) (Finset.mem_univ i)
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have h0 : ∏ l, sfWeight W f (u l) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
          unfold sfWeight; rw [ite_eq_right (fun h => hi h.1 h.2)])
        rw [h0]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg
          fun p _ => by simp
    · rw [ite_eq_right hb, zero_mul]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg
        fun p _ => mul_nonneg (by positivity) hnn
  calc |∑ u ∈ sieveBox k M, (if bad u then (1 : ℝ) else 0) * ((∏ i, sfWeight W f (u i)) * G u)|
      ≤ ∑ u ∈ sieveBox k M, (if bad u then (1 : ℝ) else 0) * (∏ i, sfWeight W f (u i)) * GMax := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [← mul_assoc, abs_mul]
        have : 0 ≤ (if bad u then (1 : ℝ) else 0) * ∏ i, sfWeight W f (u i) :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => sfWeight_nonneg hf0 _)
        rw [abs_of_nonneg this]
        exact mul_le_mul_of_nonneg_left (hG u) this
    _ ≤ ∑ u ∈ sieveBox k M, (∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P,
          (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l)) * GMax :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hbad u hu) hGM
    _ = GMax * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P, ∑ u ∈ sieveBox k M,
          (if p ∣ u i ∧ p ∣ u j then (1 : ℝ) else 0) * ∏ l, sfWeight W f (u l) := by
        rw [Finset.mul_sum]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ GMax * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P, f p ^ 2 * S ^ k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
          fun j hj => Finset.sum_le_sum fun p hp => ?_) hGM
        simp only [P, Finset.mem_filter] at hp
        exact sum_prod_dvd_le hp.2.1 f hf0 hfmul (Finset.mem_filter.mp hj).2.symm
    _ ≤ GMax * (k * k) * (∑ p ∈ P, f p ^ 2) * S ^ k := by
        have hS : 0 ≤ S ^ k := pow_nonneg (Finset.sum_nonneg fun v _ =>
          sfWeight_nonneg hf0 v) k
        have hP : 0 ≤ ∑ p ∈ P, f p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
        have hc : 0 ≤ (∑ p ∈ P, f p ^ 2) * S ^ k := mul_nonneg hP hS
        have hinner : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P, f p ^ 2 * S ^ k ≤
            k * ((∑ p ∈ P, f p ^ 2) * S ^ k) := by
          intro i
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hc
          have := Finset.card_filter_le (Finset.univ : Finset (Fin k)) (· ≠ i)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        calc GMax * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ p ∈ P, f p ^ 2 * S ^ k
            ≤ GMax * ∑ _i : Fin k, (k * ((∑ p ∈ P, f p ^ 2) * S ^ k)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hinner i) hGM
          _ = GMax * (k * k) * (∑ p ∈ P, f p ^ 2) * S ^ k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end MathlibExt.NumberTheory.MaynardSieve
