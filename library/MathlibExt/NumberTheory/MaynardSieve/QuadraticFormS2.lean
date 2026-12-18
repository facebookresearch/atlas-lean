/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import MathlibExt.NumberTheory.MaynardSieve.QuadraticFormS1
public import MathlibExt.NumberTheory.MaynardSieve.Profile.Marginal
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Quadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.SieveGSums
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails
import MathlibExt.NumberTheory.MaynardSieve.RiemannSum.LogWeightedSums
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.YmFormula
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Maynard's sieve: the asymptotic of `S₂`

For a smooth Maynard profile `F`, an index `m`, Maynard's choice `y_r = F(log r₁ / L, …,
log r_k / L)` on squarefree `r₁ ⋯ r_k` coprime to `W` and the sieve weights `λ_d` built from it,
the quadratic form `Q₂ = ∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over `d_m = e_m = 1` with
`(dᵢ, eⱼ) = 1` for `i ≠ j` satisfies `Q₂ / ((φ(W)/W) L)^{k+1} → J_k^{(m)}(F)`
(`tendsto_sieveQ₂_div`).

The proof combines the diagonalisation of `Q₂` (`abs_sieveS2_sub_le`), the asymptotic of
`y^{(m)}` (`abs_sieveYm_maynardY_sub_le`), the bounds on the sums of `1 / g`
(`sumInvGCoprime_le`, `sumInvGSq_le`, `sumInvGSqTail_le`) and the main sum
(`tendsto_sum_prod_maynardMarginal_sq_div`).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemmas 5.2, 5.3 and 6.3.
-/

/-!
## Diagonalisation of Maynard's `S₂`

The algebraic part of the proof of Lemma 5.2 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): for a supported family `y`, an index `m` and a bound `|y^{(m)}| ≤ y'_max`,
the quadratic form `∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over `d_m = e_m = 1`, restricted to
`(dᵢ, eⱼ) = 1` for `i ≠ j`, equals `∑_u (y_u^{(m)})² / ∏ᵢ g(uᵢ)` up to an error at most
`k² y'_max² T_g^{k-1} σ'_D σ'^{k²}`, where `T_g = ∑_{u ≤ M, (u, W) = 1} μ(u)²/g(u)`,
`σ' = ∑_{s ≤ M} μ(s)²/g(s)²` and `σ'_D` is the part of `σ'` over `s > 1` with all prime factors
above `D` (every prime `p ≤ D` divides `W`, and `W` is even).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- Diagonalisation of `S₂` (algebraic part of Maynard's Lemma 5.2, with the error term left
as explicit finite sums). -/
private theorem abs_sieveS2_sub_le (hy : IsSieveSupported M W y) {D : ℕ}
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W) (h2W : 2 ∣ W) (m : Fin k) {ymax' : ℝ}
    (hymax' : ∀ r, |sieveYm M m y r| ≤ ymax') :
    |∑ d ∈ sieveBox k M with d m = 1,
        ∑ e ∈ sieveBox k M with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda M y d * sieveLambda M y e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ) -
      ∑ u ∈ sieveBox k M, sieveYm M m y u ^ 2 / ∏ i, sieveG (u i)| ≤
      (k : ℝ) ^ 2 * ymax' ^ 2 * sumInvGCoprime M W ^ (k - 1) * sumInvGSqTail M D *
        sumInvGSq M ^ (k ^ 2) := by
  set B := (sieveBox k M).filter fun d => d m = 1 with hB
  set a : (Fin k → ℕ) → ℝ := fun d => sieveLambda M y d / ∏ i, ((d i).totient : ℝ) with ha
  set Z : (Fin k → ℕ) → ℝ := fun r => ∑ d ∈ B with ∀ i, r i ∣ d i, a d with hZdef
  have hQ : ∑ d ∈ sieveBox k M with d m = 1,
        ∑ e ∈ sieveBox k M with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda M y d * sieveLambda M y e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ) =
      ∑ t ∈ pairBox k M, (∏ p, pairWeight sieveG p (t p)) * Z (rowLcm t) * Z (colLcm t) := by
    rw [← sum_sum_mul_prod_sum_divisors_gcd B (filter_subset _ _) a]
    refine sum_congr rfl fun d hd => ?_
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hl : sieveLambda M y d * sieveLambda M y e = 0
    · have : a d * a e = 0 := by
        simp only [ha, div_mul_div_comm, hl, zero_div]
      rw [this, zero_mul, hl, zero_div, ite_self]
    obtain ⟨hdbox, hdsq, -, -⟩ := sieveLambda_support hy (left_ne_zero_of_mul hl)
    obtain ⟨hebox, hesq, -, -⟩ := sieveLambda_support hy (right_ne_zero_of_mul hl)
    have hdi : ∀ i, Squarefree (d i) := squarefree_of_squarefree_prod hdsq
    have hei : ∀ i, Squarefree (e i) := squarefree_of_squarefree_prod hesq
    rw [prod_sum_divisors_gcd_pairWeight _ d e (fun i => ((Nat.gcd (d i) (e i)).totient : ℝ))
      fun i => sum_divisors_sieveG ((hdi i).squarefree_of_dvd (Nat.gcd_dvd_left _ _))]
    by_cases hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      have hd0 : ∀ i, ((d i).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hdi i).ne_zero))).ne'
      have he0 : ∀ i, ((e i).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hei i).ne_zero))).ne'
      have hg0 : ∀ i, ((Nat.gcd (d i) (e i)).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2
          (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (hdi i).ne_zero)))).ne'
      have hl' : ∀ i, ((Nat.lcm (d i) (e i)).totient : ℝ) =
          ((d i).totient : ℝ) * (e i).totient / ((Nat.gcd (d i) (e i)).totient : ℝ) := fun i => by
        rw [eq_div_iff (hg0 i)]
        exact_mod_cast totient_lcm_mul_totient_gcd (hdi i) (hei i)
      simp_rw [hl']
      rw [prod_div_distrib, prod_mul_distrib, ha]
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hd0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => he0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hg0 i
      field_simp
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
  have hgpos : ∀ n, n ≠ 0 → Nat.Coprime n W → 0 < sieveG n := fun n _ hn =>
    sieveG_pos fun h2 => by
      have := Nat.Coprime.coprime_dvd_left h2 hn
      exact absurd (Nat.Coprime.eq_one_of_dvd this h2W) (by norm_num)
  have hZ : ∀ r, Z r = sieveYm M m y r *
      ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / sieveG (r i) := by
    intro r
    have hZS : Z r = ∑ d ∈ sieveBox k M with (∀ i, r i ∣ d i) ∧ d m = 1,
        sieveLambda M y d / ∏ i, ((d i).totient : ℝ) := by
      simp only [hZdef, hB, filter_filter]
      exact sum_congr (by ext d; simp [and_comm]) fun _ _ => rfl
    by_cases hS : Z r = 0
    · have : sieveYm M m y r = 0 := by rw [sieveYm, ← hZS, hS, mul_zero]
      rw [hS, this, zero_mul]
    obtain ⟨hrbox, hrsq, hrcop, -, -⟩ := sieveYm_sum_support hy (hZS ▸ hS)
    rw [sieveYm, ← hZS, mul_comm (∏ i, _ * _) (Z r), mul_assoc, ← prod_mul_distrib]
    rw [prod_eq_one fun i _ => ?_, mul_one]
    have hpos := hgpos (r i) (by have := (mem_sieveBox.1 hrbox i).1; omega)
      (Nat.coprime_fintype_prod_left_iff.mp hrcop i)
    have hmu := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (squarefree_of_squarefree_prod hrsq i))
    push_cast at hmu
    field_simp
    linear_combination hmu
  have := abs_sum_quadratic_sub_le (D := D) (h := sieveG) (Y := sieveYm M m y) (Z := Z)
    (I := {m}) sieveG_nonneg sieveG_one (fun a b hab => sieveG_mul hab) hgpos hD
    (fun r hr => by
      obtain ⟨h1, h2, h3, -, h5⟩ := sieveYm_support hy hr
      exact ⟨h1, h2, h3, fun i hi => by rw [mem_singleton.1 hi]; exact h5⟩)
    hZ hymax'
  rw [card_singleton] at this
  rw [hQ]
  exact this

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## Maynard's sieve: the main term of `S₂`

For a smooth Maynard profile `F`, its `m`-th marginal `F_m` (`maynardMarginal`), `M = ⌊e^L⌋` and
`W` divisible by every prime `p ≤ D`, the sum
`∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²` over `u` in the box with `u_m = 1` and `∏ uᵢ`
squarefree and coprime to `W`, divided by `((φ(W)/W) L)^{k-1}`, tends to `J_k^{(m)}(F)`
(`tendsto_sum_prod_maynardMarginal_sq_div`). This is the main term of Maynard's `S₂` after the
diagonalisation and the evaluation of `y^{(m)}`.

The proof reindexes the tuples with `u_m = 1` by the coordinates `i ≠ m`, removes the pairwise
coprimality with `abs_sum_prod_sfWeight_sub_le_of_fintype` (a version of
`abs_sum_prod_sfWeight_sub_le` over any finite index type), and applies the Riemann-sum asymptotic
`tendsto_sum_prod_mul_div_pow_of_fintype` with the one-dimensional asymptotic of
`∑_{u ≤ x, (u, W) = 1} μ(u)² g(u)/φ(u)²`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemma 6.3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

/-- **Removing the pairwise coprimality, over any finite index type.** The version of
`abs_sum_prod_sfWeight_sub_le` for tuples indexed by a finite type `ι`: for `f ≥ 0` multiplicative
and `|G| ≤ G_max`, dropping the condition that `∏ uᵢ` be squarefree and coprime to `W` from the
sum of `(∏ f(uᵢ)) G(u)` over `u ∈ [1, M]^ι` costs at most
`G_max |ι|² (∑_{D < p ≤ M} f(p)²) (∑_{v ≤ M} μ(v)² 1_{(v, W) = 1} f(v))^{|ι|}`. -/
private theorem abs_sum_prod_sfWeight_sub_le_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M W D : ℕ} (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b)
    (G : (ι → ℕ) → ℝ) (GMax : ℝ) (hG : ∀ u, |G u| ≤ GMax) :
    |∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), (∏ i, sfWeight W f (u i)) * G u -
        ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M) with
          Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W, (∏ i, f (u i)) * G u| ≤
      GMax * ((Fintype.card ι : ℝ) * Fintype.card ι) *
        (∑ p ∈ Icc 1 M with p.Prime ∧ D < p, f p ^ 2) *
        (∑ v ∈ Icc 1 M, sfWeight W f v) ^ Fintype.card ι := by
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  have hre : ∀ H : (ι → ℕ) → ℝ, ∑ w ∈ sieveBox n M, H (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), H u := by
    intro H
    refine sum_nbij' (fun w => w ∘ e) (fun u => u ∘ e.symm) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [sieveBox, Fintype.mem_piFinset] at hw ⊢
      exact fun i => hw (e i)
    · intro u hu
      simp only [sieveBox, Fintype.mem_piFinset] at hu ⊢
      exact fun j => hu (e.symm j)
    · intro w _
      funext j
      simp
    · intro u _
      funext i
      simp
    · intro w _
      rfl
  have hprod : ∀ {β : Type} [CommMonoid β] (h : ℕ → β) (w : Fin n → ℕ),
      ∏ j, h (w j) = ∏ i, h ((w ∘ e) i) := fun h w => (Equiv.prod_comp e (fun j => h (w j))).symm
  have main := abs_sum_prod_sfWeight_sub_le (k := n) (M := M) hWD f hf0 hfmul
    (fun w => G (w ∘ e)) GMax (fun w => hG _)
  have h1 : ∑ w ∈ sieveBox n M, (∏ i, sfWeight W f (w i)) * G (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), (∏ i, sfWeight W f (u i)) * G u := by
    rw [← hre]
    exact sum_congr rfl fun w _ => by rw [hprod (sfWeight W f) w]
  have h2 : ∑ w ∈ sieveBox n M with Squarefree (∏ i, w i) ∧ Nat.Coprime (∏ i, w i) W,
        (∏ i, f (w i)) * G (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M) with
        Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W, (∏ i, f (u i)) * G u := by
    rw [sum_filter, sum_filter, ← hre]
    refine sum_congr rfl fun w _ => ?_
    rw [hprod f w, hprod (fun x : ℕ => x) w]
  rw [h1, h2] at main
  exact main

/-- Tuples with `u_m = 1` are tuples indexed by the coordinates `i ≠ m`: for `M ≥ 1`,
`∑_{u ∈ [1, M]^k, u_m = 1, ∏ uᵢ squarefree, (∏ uᵢ, W) = 1} H(u|_{i ≠ m})` equals the sum of `H(v)`
over `v ∈ [1, M]^{k-1}` with `∏ vᵢ` squarefree and coprime to `W`. -/
private theorem sum_filter_eq_one_eq_sum_subtype {M : ℕ} (hM : 1 ≤ M) (m : Fin k) (W : ℕ)
    (H : ({i // i ≠ m} → ℕ) → ℝ) :
    ∑ u ∈ sieveBox k M with u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
        H (fun i => u i) =
      ∑ v ∈ Fintype.piFinset (fun _ : {i // i ≠ m} => Icc 1 M) with
        Squarefree (∏ i, v i) ∧ Nat.Coprime (∏ i, v i) W, H v := by
  have hsub : ∀ u : Fin k → ℕ, u m = 1 → ∏ i : {i // i ≠ m}, u i = ∏ i, u i := by
    intro u hum
    rw [← prod_subtype (univ.erase m) (fun x => by simp) u]
    exact prod_erase _ (by rw [hum])
  set ext : ({i // i ≠ m} → ℕ) → Fin k → ℕ := fun v i => if h : i = m then 1 else v ⟨i, h⟩
    with hext
  have hext_m : ∀ v, ext v m = 1 := fun v => by simp [hext]
  have hext_val : ∀ v (i : {i // i ≠ m}), ext v i = v i := fun v i => by simp [hext, i.2]
  have hext_prod : ∀ v, ∏ i, ext v i = ∏ i, v i := fun v => by
    rw [← hsub _ (hext_m v)]
    exact prod_congr rfl fun i _ => hext_val v i
  refine sum_nbij' (fun u i => u i) ext ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter] at hu
    obtain ⟨hu1, hum, hsq, hcop⟩ := hu
    simp only [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => mem_Icc.mpr (mem_sieveBox.mp hu1 i), by rwa [hsub u hum],
      by rwa [hsub u hum]⟩
  · intro v hv
    simp only [mem_filter, Fintype.mem_piFinset] at hv
    obtain ⟨hv1, hsq, hcop⟩ := hv
    simp only [mem_filter]
    refine ⟨mem_sieveBox.mpr fun i => ?_, hext_m v, by rwa [hext_prod],
      by rwa [hext_prod]⟩
    by_cases hi : i = m
    · rw [hi, hext_m]
      exact ⟨le_rfl, hM⟩
    · have := hext_val v ⟨i, hi⟩
      simp only at this
      rw [this]
      exact mem_Icc.mp (hv1 _)
  · intro u hu
    have hum := (mem_filter.mp hu).2.1
    funext i
    simp only [hext]
    split_ifs with hi
    · rw [hi, hum]
    · rfl
  · intro v _
    funext i
    exact hext_val v i
  · intro u _
    rfl

/-- If `u_m = 1`, all `uᵢ ≥ 1` and `F_m(log u / L) ≠ 0` (restricted to the coordinates `i ≠ m`),
then `∏ uᵢ ≤ ⌊e^L⌋`: the marginal vanishes as soon as the remaining coordinates sum to `1`. -/
private theorem prod_le_of_maynardMarginal_ne_zero (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    {m : Fin k} {L : ℝ} (hL : 0 < L) {u : Fin k → ℕ} (hu : ∀ i, 1 ≤ u i) (hum : u m = 1)
    (h : maynardMarginal m F (fun i => Real.log (u i) / L) ≠ 0) :
    ∏ i, u i ≤ ⌊Real.exp L⌋₊ := by
  obtain ⟨η, hη, hmargin⟩ := IsSmoothMaynardProfile.exists_maynardMarginal_margin hF m
  have hs := (hmargin _ h).2
  have hpos : ∀ i, (0 : ℝ) < u i := fun i => by exact_mod_cast hu i
  have hsum : ∑ i : {i // i ≠ m}, Real.log (u i) / L = Real.log (∏ i, (u i : ℝ)) / L := by
    rw [Real.log_prod (fun i _ => (hpos i).ne'), sum_div,
      ← sum_subtype (univ.erase m) (fun x => by simp) (fun i => Real.log (u i) / L)]
    exact sum_erase _ (by rw [hum]; simp)
  rw [hsum] at hs
  have hlog : Real.log (∏ i, (u i : ℝ)) < L := by
    have : Real.log (∏ i, (u i : ℝ)) / L < 1 := by linarith
    rwa [div_lt_one hL] at this
  have hp : 0 < ∏ i, (u i : ℝ) := prod_pos fun i _ => hpos i
  have : ((∏ i, u i : ℕ) : ℝ) ≤ Real.exp L := by
    push_cast
    rw [← Real.exp_log hp]
    exact (Real.exp_lt_exp.mpr hlog).le
  exact Nat.le_floor this

private theorem sieveG_prime' {p : ℕ} (hp : p.Prime) : sieveG p = (p : ℝ) - 2 := by
  rw [sieveG, Nat.Prime.primeFactors hp, prod_singleton]

private theorem sieveG_div_totient_sq_nonneg (n : ℕ) :
    0 ≤ sieveG n / (n.totient : ℝ) ^ 2 :=
  div_nonneg (prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith) (sq_nonneg _)

/-- **The main sum of `S₂`.** Let `F` be a smooth Maynard profile, `m : Fin k`, `W(N) ≥ 1` even
and divisible by every prime `p ≤ D(N)` with `D(N) → ∞`, `L(N) > 0`, and suppose
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) / ((φ(W)/W) L) → 0`. With `M = ⌊e^L⌋`,
`∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²` over `u ∈ [1, M]^k` with `u_m = 1` and `∏ uᵢ`
squarefree and coprime to `W`, divided by `((φ(W)/W) L)^{k-1}`, tends to `J_k^{(m)}(F)`
(Maynard, *Small gaps between primes*, arXiv:1311.4600v3, proof of Lemma 6.3, displays
(6.16)-(6.21)). -/
private theorem tendsto_sum_prod_maynardMarginal_sq_div
    (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    (m : Fin k) {W D : ℕ → ℕ} {L : ℕ → ℝ} (hW : ∀ N, 1 ≤ W N) (h2W : ∀ N, 2 ∣ W N)
    (hWD : ∀ N p, p.Prime → p ≤ D N → p ∣ W N) (hD : Tendsto D atTop atTop)
    (hL : ∀ N, 0 < L N)
    (hE0 : Tendsto (fun N => (W N : ℝ) / (W N).totient *
        (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) /
          (((W N).totient : ℝ) / W N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ u ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with
          u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) (W N),
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
          maynardMarginal m F (fun i => Real.log (u i) / L N) ^ 2) /
        (((W N).totient : ℝ) / W N * L N) ^ (k - 1)) atTop (𝓝 (maynardJ k m F)) := by
  set ι := {i // i ≠ m}
  have hcard : Fintype.card ι = k - 1 := by simp [ι]
  obtain ⟨Cg, hCg⟩ := abs_sum_moebius_sq_mul_prod_div_totient_sq_sub_le
  obtain ⟨CFm, hCFm⟩ := IsSmoothMaynardProfile.exists_abs_maynardMarginal_le hF m
  set fg : ℕ → ℝ := fun u => sieveG u / (u.totient : ℝ) ^ 2 with hfgdef
  have hfg0 : ∀ n, 0 ≤ fg n := sieveG_div_totient_sq_nonneg
  have hfgmul : ∀ a b, Nat.Coprime a b → fg (a * b) = fg a * fg b := fun a b hab =>
    sieveG_div_totient_sq_mul hab
  set M : ℕ → ℕ := fun N => ⌊Real.exp (L N)⌋₊ with hMdef
  set c : ℕ → ℝ := fun N => ((W N).totient : ℝ) / W N with hcdef
  set D' : ℕ → ℝ := fun N => max 2 (D N : ℝ) with hD'def
  set E : ℕ → ℝ := fun N => |Cg| * c N * L N / D' N +
    |Cg| * ((W N : ℝ) / (W N).totient * (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p))
    with hEdef
  set a : ℕ → ℕ → ℝ := fun N => sfWeight (W N) fg with hadef
  set G : (ι → ℝ) → ℝ := fun s => maynardMarginal m F s ^ 2 with hGdef
  have hc : ∀ N, 0 < c N := fun N => div_pos
    (by exact_mod_cast Nat.totient_pos.mpr (hW N)) (by exact_mod_cast hW N)
  have ha0 : ∀ N n, 0 ≤ a N n := fun N n => sfWeight_nonneg hfg0 n
  have hD'2 : ∀ N, 2 ≤ D' N := fun N => le_max_left _ _
  have hSW0 : ∀ N, 0 ≤ ∑ p ∈ (W N).primeFactors, Real.log p / p := fun N =>
    sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hWW0 : ∀ N, 0 ≤ (W N : ℝ) / (W N).totient := fun N => by positivity
  have hA : ∀ N, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (1 * L N) →
      |(∑ u ∈ Icc 1 ⌊x⌋₊, a N u) - c N * Real.log x| ≤ E N := by
    intro N x hx hxL
    have hMD : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ D' N → p ∣ W N := by
      intro p hp hpD
      rcases le_or_gt p (D N) with h | h
      · exact hWD N p hp h
      · have hpD' : (p : ℝ) ≤ 2 := by
          rcases max_cases (2 : ℝ) (D N) with ⟨h1, _⟩ | ⟨h1, h2⟩
          · rw [hD'def] at hpD
            simp only at hpD
            rwa [h1] at hpD
          · exfalso
            rw [hD'def] at hpD
            simp only at hpD
            rw [h1] at hpD
            have : (D N : ℝ) < p := by exact_mod_cast h
            linarith
        have : p = 2 := le_antisymm (by exact_mod_cast hpD') hp.two_le
        rw [this]
        exact h2W N
    have h := hCg (W N) (hW N) (D' N) (hD'2 N) hMD x hx
    have hsum : ∑ u ∈ Icc 1 ⌊x⌋₊, a N u = ∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime (W N),
        ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 *
          (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 := by
      simp only [hadef]
      rw [sum_sfWeight_eq]
      refine sum_congr rfl fun u _ => ?_
      simp only [hfgdef, sieveG]
      ring
    rw [hsum]
    refine h.trans (add_le_add ?_ ?_)
    · have hlogx : Real.log x ≤ L N := by
        rw [one_mul] at hxL
        have := Real.log_le_log (by linarith) hxL
        rwa [Real.log_exp] at this
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hD'0 : 0 < D' N := by linarith [hD'2 N]
      apply div_le_div_of_nonneg_right _ hD'0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (hc N).le) hlogx hlog0
        (mul_nonneg (abs_nonneg _) (hc N).le)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (hWW0 N) (by linarith [hSW0 N]))
  have hDr : Tendsto (fun N => (D N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hD
  have hD'r : Tendsto D' atTop atTop := tendsto_atTop_mono (fun N => le_max_right _ _) hDr
  have hEc : Tendsto (fun N => E N / (c N * L N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => |Cg| * (D' N)⁻¹) atTop (𝓝 (|Cg| * 0)) :=
      (tendsto_inv_atTop_zero.comp hD'r).const_mul _
    have h2 := hE0.const_mul |Cg|
    rw [mul_zero] at h1 h2
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun N => ?_
    have hcL : c N * L N ≠ 0 := (mul_pos (hc N) (hL N)).ne'
    have hD'0 : D' N ≠ 0 := by linarith [hD'2 N]
    have hc0 : c N ≠ 0 := (hc N).ne'
    have hL0 : L N ≠ 0 := (hL N).ne'
    have h1 : |Cg| * c N * L N / D' N / (c N * L N) = |Cg| * (D' N)⁻¹ := by
      field_simp
    simp only [hEdef]
    rw [add_div, h1]
    ring
  -- the Riemann sum
  have hRS := tendsto_sum_prod_mul_div_pow_of_fintype (ι := ι) (T := 1) zero_le_one
    (IsSmoothMaynardProfile.contDiff_maynardMarginal_sq hF m)
    (fun x ⟨i, hi⟩ => IsSmoothMaynardProfile.maynardMarginal_sq_eq_zero_of_one_le hF hi)
    ha0 hc hL hA hEc
  rw [show (∫ x in Set.Icc (0 : ι → ℝ) (fun _ => 1), maynardMarginal m F x ^ 2) =
    maynardJ k m F from setIntegral_maynardMarginal_sq m F, hcard] at hRS
  simp only [one_mul] at hRS
  -- notation
  set X : ℕ → ℝ := fun N => ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 (M N)),
    (∏ i, a N (u i)) * G (fun i => Real.log (u i) / L N) with hXdef
  set Y : ℕ → ℝ := fun N => ∑ v ∈ Fintype.piFinset (fun _ : ι => Icc 1 (M N)) with
      Squarefree (∏ i, v i) ∧ Nat.Coprime (∏ i, v i) (W N),
    (∏ i, fg (v i)) * G (fun i => Real.log (v i) / L N) with hYdef
  have hM1 : ∀ N, 1 ≤ M N := fun N => Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.exp (L N) := Real.one_le_exp (hL N).le
    exact_mod_cast this)
  have hgoal : ∀ N,
      ∑ u ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with
          u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) (W N),
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
          maynardMarginal m F (fun i => Real.log (u i) / L N) ^ 2 = Y N := by
    intro N
    have := sum_filter_eq_one_eq_sum_subtype (hM1 N) m (W N)
      (fun v => (∏ i, fg (v i)) * G (fun i => Real.log (v i) / L N))
    refine (sum_congr rfl fun u _ => ?_).trans this
    rw [prod_subtype (p := (· ≠ m)) (univ.erase m) (fun x => by simp)
      (fun i => sieveG (u i) / ((u i).totient : ℝ) ^ 2)]
  -- bounds for the removal of the coprimality
  set A : ℕ → ℝ := fun N => ∑ v ∈ Icc 1 (M N), a N v with hAdef
  have hA0 : ∀ N, 0 ≤ A N := fun N => sum_nonneg fun v _ => ha0 N v
  have hAle : ∀ N, A N ≤ c N * L N + E N := by
    intro N
    have hM1' : (1 : ℝ) ≤ M N := by exact_mod_cast hM1 N
    have hMle : (M N : ℝ) ≤ Real.exp (1 * L N) := by
      rw [one_mul]
      exact Nat.floor_le (Real.exp_pos _).le
    have h := hA N (M N) hM1' hMle
    rw [Nat.floor_natCast] at h
    have hlog : Real.log (M N) ≤ L N := by
      rw [one_mul] at hMle
      have := Real.log_le_log (by linarith) hMle
      rwa [Real.log_exp] at this
    have : A N - c N * Real.log (M N) ≤ E N := (le_abs_self _).trans h
    nlinarith [(hc N).le]
  have hcLE : ∀ N, 0 ≤ c N * L N + E N := fun N => (hA0 N).trans (hAle N)
  have hP : ∀ N, (1 : ℝ) ≤ D N → ∑ p ∈ Icc 1 (M N) with p.Prime ∧ D N < p, fg p ^ 2 ≤
      4 * Real.exp 4 / D N := by
    intro N hN
    refine le_trans (sum_le_sum fun p hp => ?_) (sum_moebius_sq_div_totient_sq_le_of_lt hN
      (S := (Icc 1 (M N)).filter fun p => p.Prime ∧ D N < p) ?_)
    · have hpp := (mem_filter.mp hp).2.1
      rw [ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp,
        Nat.cast_sub hpp.one_le]
      simp only [hfgdef, sieveG_prime' hpp, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le]
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      push_cast
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((p : ℝ) - 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      nlinarith [pow_pos h1 2, pow_pos h1 4]
    · intro p hp
      obtain ⟨-, hpp, hDp⟩ := mem_filter.mp hp
      refine ⟨hpp.two_le, fun q hq => ?_⟩
      rw [Nat.Prime.primeFactors hpp, mem_singleton] at hq
      subst hq
      exact_mod_cast hDp
  have hXY : ∀ N, (1 : ℝ) ≤ D N → |X N - Y N| ≤
      CFm ^ 2 * (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) * (4 * Real.exp 4 / D N) *
        (c N * L N + E N) ^ (k - 1) := by
    intro N hN
    have h := abs_sum_prod_sfWeight_sub_le_of_fintype (ι := ι) (M := M N) (hWD N) fg hfg0
      hfgmul (fun v => G (fun i => Real.log (v i) / L N)) (CFm ^ 2)
      (fun v => by
        simp only [hGdef]
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCFm _) 2)
    rw [hcard] at h
    refine h.trans ?_
    have hAa : (∑ v ∈ Icc 1 (M N), sfWeight (W N) fg v) ^ (k - 1) ≤
        (c N * L N + E N) ^ (k - 1) := pow_le_pow_left₀ (hA0 N) (hAle N) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hP N hN) (by positivity)) hAa
      (pow_nonneg (hA0 N) _) (by positivity)
  -- conclude
  have hDev : ∀ᶠ N in atTop, (1 : ℝ) ≤ D N := by
    filter_upwards [hD.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  set K : ℝ := CFm ^ 2 * (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) * (4 * Real.exp 4) with hK
  have hdiff : ∀ᶠ N in atTop, |X N / (c N * L N) ^ (k - 1) - Y N / (c N * L N) ^ (k - 1)| ≤
      K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ (k - 1) := by
    filter_upwards [hDev] with N hN
    have hcL : 0 < c N * L N := mul_pos (hc N) (hL N)
    have hpow : (c N * L N + E N) ^ (k - 1) =
        (c N * L N) ^ (k - 1) * (1 + E N / (c N * L N)) ^ (k - 1) := by
      rw [← mul_pow]
      congr 1
      rw [mul_add, mul_one, mul_div_cancel₀ _ hcL.ne']
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hcL _), div_le_iff₀ (pow_pos hcL _)]
    refine (hXY N hN).trans (le_of_eq ?_)
    rw [hpow, hK]
    ring
  have hlim0 : Tendsto (fun N => K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ (k - 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => 1 / (D N : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hDr
    have h2 : Tendsto (fun N => (1 + E N / (c N * L N)) ^ (k - 1)) atTop
        (𝓝 ((1 + 0) ^ (k - 1))) := (tendsto_const_nhds.add hEc).pow _
    simpa using (h1.const_mul K).mul h2
  have hfin : Tendsto (fun N => X N / (c N * L N) ^ (k - 1) - Y N / (c N * L N) ^ (k - 1))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hdiff) hlim0
  have := hRS.sub hfin
  rw [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  change X N / (c N * L N) ^ (k - 1) - (X N / (c N * L N) ^ (k - 1) -
    Y N / (c N * L N) ^ (k - 1)) = _
  dsimp only
  rw [hgoal N]
  ring

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## Maynard's sieve: the asymptotic of `y^{(m)}` for the smooth choice of `y`

For Maynard's smooth choice `y_r = F(log r₁ / L, …, log r_k / L)` (`maynardY`) with
`M = ⌊e^L⌋`, the coefficients `y^{(m)}_r` (`sieveYm`) of the diagonalised quadratic form `S₂`
satisfy, for `r` in the box with `∏ rᵢ` squarefree and coprime to `W` and `r_m = 1`,
`y^{(m)}_r = (φ(W)/W) L (∏_{i ≠ m} g(rᵢ)/φ(rᵢ)) F_m(log r / L) + O(…)`, where `F_m` is the `m`-th
marginal of `F` (`maynardMarginal`). The error is explicit:

* `abs_sieveYm_maynardY_le`: a uniform bound `|y^{(m)}_r| ≪ ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`;
* `abs_sieveYm_maynardY_sub_le`: the approximation, with an error made of the error of Maynard's
  Lemma 5.3 and the error of the one-dimensional sum `∑_a μ(a)²/φ(a) F(…, log a / L, …)` over
  `a` coprime to `W ∏ rᵢ`;
* `self_div_totient_mul_le`: the bound of that second error in terms of `W` and `L` alone.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemma 5.3 and the proof of Lemma 6.3, displays (6.10)-(6.14).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

private theorem sieveG_nonneg_aux (n : ℕ) : 0 ≤ sieveG n :=
  prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

private theorem prod_update_of_eq_one {r : Fin k → ℕ} {m : Fin k} (hrm : r m = 1) (a : ℕ) :
    ∏ i, Function.update r m a i = a * ∏ i, r i := by
  rw [← mul_prod_erase univ (Function.update r m a) (mem_univ m),
    ← mul_prod_erase univ r (mem_univ m), hrm, one_mul, Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _

/-- The weight `c_r = ∏_{i ∈ s} g(rᵢ) rᵢ / φ(rᵢ)²` lies in `[0, 1]`. -/
private theorem prod_sieveG_mul_div_totient_sq_mem {r : Fin k → ℕ}
    (hsq : ∀ i, Squarefree (r i)) (s : Finset (Fin k)) :
    0 ≤ ∏ i ∈ s, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 ∧
      ∏ i ∈ s, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 ≤ 1 := by
  have h0 : ∀ i ∈ s, 0 ≤ sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 := fun i _ =>
    div_nonneg (mul_nonneg (sieveG_nonneg_aux _) (Nat.cast_nonneg _)) (sq_nonneg _)
  refine ⟨prod_nonneg h0, prod_le_one₀ h0 fun i _ => ?_⟩
  have hφ : (0 : ℝ) < (r i).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq i).ne_zero)
  rw [div_le_one (by positivity)]
  exact sieveG_mul_le_totient_sq (hsq i)

/-- The product `∏_{i ∈ s} g(rᵢ) / φ(rᵢ)` lies in `[0, 1]`. -/
private theorem prod_sieveG_div_totient_mem {r : Fin k → ℕ} (hsq : ∀ i, Squarefree (r i))
    (s : Finset (Fin k)) :
    0 ≤ ∏ i ∈ s, sieveG (r i) / ((r i).totient : ℝ) ∧
      ∏ i ∈ s, sieveG (r i) / ((r i).totient : ℝ) ≤ 1 := by
  have h0 : ∀ i ∈ s, 0 ≤ sieveG (r i) / ((r i).totient : ℝ) := fun i _ =>
    div_nonneg (sieveG_nonneg_aux _) (Nat.cast_nonneg _)
  refine ⟨prod_nonneg h0, prod_le_one₀ h0 fun i _ => ?_⟩
  have hφ : (0 : ℝ) < (r i).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq i).ne_zero)
  rw [div_le_one hφ]
  exact sieveG_le_totient (hsq i)

private theorem sumInvTotientCoprime_nonneg (M W : ℕ) : 0 ≤ sumInvTotientCoprime M W :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem sumInvTotientSqTail_nonneg (M D : ℕ) : 0 ≤ sumInvTotientSqTail M D :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem sumInvTotientSq_nonneg (M : ℕ) : 0 ≤ sumInvTotientSq M :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `|∑_{a ≤ M} y_{r[m ↦ a]} / φ(a)| ≤ y_max ∑_{a ≤ M, (a, W) = 1} μ(a)²/φ(a)` for Maynard's `y`
and `r_m = 1`. -/
private theorem abs_sum_maynardY_update_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {M W : ℕ}
    {r : Fin k → ℕ} {m : Fin k} (hrm : r m = 1) :
    |∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) / (a.totient : ℝ)| ≤
      CF * sumInvTotientCoprime M W := by
  rw [sumInvTotientCoprime, mul_sum, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  rw [abs_div, Nat.abs_cast]
  by_cases hy : maynardY k F L M W (Function.update r m a) = 0
  · rw [hy, abs_zero, zero_div]
    split_ifs
    · exact mul_nonneg hCF0 (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    · simp
  obtain ⟨-, hsq, hcop, -⟩ := isSieveSupported_maynardY k F L M W _ hy
  rw [prod_update_of_eq_one hrm] at hsq hcop
  have ha : Squarefree a := (Nat.squarefree_mul_iff.mp hsq).2.1
  rw [ite_eq_left (Nat.Coprime.coprime_dvd_left (dvd_mul_right a _) hcop),
    (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ha :
      ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1), ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (abs_maynardY_le hCF L M W _) (Nat.cast_nonneg _)

/-- **Uniform bound for `y^{(m)}`.** For Maynard's smooth choice `y_r = F(log r / L)` with
`|F| ≤ C_F` and `M = ⌊e^L⌋`, every `y^{(m)}_r` is at most
`C_F (1 + k e^{2(k+1)}) ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)` in absolute value (Maynard, *Small gaps
between primes*, arXiv:1311.4600v3, Lemma 5.3; compare the bound for `y^{(m)}_max` after (6.10)).
-/
private theorem abs_sieveYm_maynardY_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {W D : ℕ}
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (m : Fin k) (r : Fin k → ℕ) :
    |sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) r| ≤
      CF * (1 + k * Real.exp 2 ^ (k + 1)) * sumInvTotientCoprime ⌊Real.exp L⌋₊ W := by
  set M := ⌊Real.exp L⌋₊
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hT0 := sumInvTotientCoprime_nonneg M W
  by_cases h0 : sieveYm M m (maynardY k F L M W) r = 0
  · rw [h0, abs_zero]
    positivity
  obtain ⟨hr, hsq, -, -, hrm⟩ := sieveYm_support (isSieveSupported_maynardY k F L M W) h0
  have h1 := abs_sieveYm_sub_le (isSieveSupported_maynardY k F L M W) hWD
    (abs_maynardY_le hCF L M W) hr hsq hrm
  set cr := ∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2
  obtain ⟨hcr0, hcr1⟩ := prod_sieveG_mul_div_totient_sq_mem
    (fun i => (squarefree_prod_iff.mp hsq).1 i) (univ.erase m)
  have hS := abs_sum_maynardY_update_le hCF L (M := M) (W := W) hrm
  have hσD : sumInvTotientSqTail M D ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
  have hσ : sumInvTotientSq M ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
  have hσD0 := sumInvTotientSqTail_nonneg M D
  have hσ0 := sumInvTotientSq_nonneg M
  have hpow : sumInvTotientSq M ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ hσ0 hσ k
  have herr : (k : ℝ) * CF * cr * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
      sumInvTotientSq M ^ k ≤ k * CF * sumInvTotientCoprime M W * Real.exp 2 ^ (k + 1) := by
    have hX : 0 ≤ (k : ℝ) * CF * sumInvTotientCoprime M W := by positivity
    calc (k : ℝ) * CF * cr * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
          sumInvTotientSq M ^ k
          = cr * ((k * CF * sumInvTotientCoprime M W) * (sumInvTotientSqTail M D *
            sumInvTotientSq M ^ k)) := by ring
      _ ≤ 1 * ((k * CF * sumInvTotientCoprime M W) * (Real.exp 2 * Real.exp 2 ^ k)) := by
          gcongr
      _ = k * CF * sumInvTotientCoprime M W * Real.exp 2 ^ (k + 1) := by ring
  have hmain : |cr * ∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) /
      (a.totient : ℝ)| ≤ CF * sumInvTotientCoprime M W := by
    rw [abs_mul, abs_of_nonneg hcr0]
    calc cr * _ ≤ 1 * (CF * sumInvTotientCoprime M W) :=
          mul_le_mul hcr1 hS (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have htri := abs_sub_abs_le_abs_sub (sieveYm M m (maynardY k F L M W) r)
    (cr * ∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) / (a.totient : ℝ))
  nlinarith

/-- **The approximation of `y^{(m)}`** (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Lemma 5.3 and display (6.13) in the proof of Lemma 6.3). Let `F` be a smooth
Maynard profile with `|F| ≤ C_F` whose slices along the `m`-th coordinate have variation at
most `K` on `[0, 1]`, and let `C₀` bound the error of
`∑_{u ≤ x, (u, Q) = 1} μ(u)²/φ(u) = (φ(Q)/Q) log x + O(C₀ (Q/φ(Q)) (1 + ∑_{p ∣ Q} log p / p))`.
For `M = ⌊e^L⌋`, Maynard's `y_r = F(log r / L)` and `r` in the box with `∏ rᵢ`
squarefree and coprime to `W` and `r_m = 1`,
`|y^{(m)}_r - (φ(W)/W) L (∏_{i ≠ m} g(rᵢ)/φ(rᵢ)) F_m(log r / L)|` is at most
`k C_F T σ_D σ^k + K C₀ (Q/φ(Q)) (1 + ∑_{p ∣ Q} log p / p)` with `Q = W ∏ rᵢ`, where `T, σ_D, σ`
are the sums of `abs_sieveYm_sub_le`. -/
private theorem abs_sieveYm_maynardY_sub_le (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    {m : Fin k}
    {C₀ K CF : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤
      C₀ * ((Q : ℝ) / Q.totient) * (1 + ∑ p ∈ Q.primeFactors, Real.log p / p))
    (hK : ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => F (Function.update x m t)) t| ≤ K)
    (hCF : ∀ x, |F x| ≤ CF) {L : ℝ} (hL : 0 < L) {W D : ℕ} (hW : 1 ≤ W)
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) {r : Fin k → ℕ}
    (hr : r ∈ sieveBox k ⌊Real.exp L⌋₊) (hsq : Squarefree (∏ i, r i))
    (hcop : Nat.Coprime (∏ i, r i) W) (hrm : r m = 1) :
    |sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) r -
        (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ)) *
          maynardMarginal m F (fun i => Real.log (r i) / L)| ≤
      k * CF * sumInvTotientCoprime ⌊Real.exp L⌋₊ W * sumInvTotientSqTail ⌊Real.exp L⌋₊ D *
          sumInvTotientSq ⌊Real.exp L⌋₊ ^ k +
        K * (C₀ * ((((∏ i, r i) * W : ℕ) : ℝ) / ((∏ i, r i) * W).totient) *
          (1 + ∑ p ∈ ((∏ i, r i) * W).primeFactors, Real.log p / p)) := by
  set M := ⌊Real.exp L⌋₊ with hMdef
  set P := ∏ i, r i with hPdef
  set Q := P * W with hQdef
  set x : Fin k → ℝ := fun i => Real.log (r i) / L with hxdef
  set G : ℝ → ℝ := fun t => F (Function.update x m t) with hGdef
  set a : ℕ → ℝ := fun u => if Squarefree u ∧ u.Coprime Q then 1 / (u.totient : ℝ) else 0
    with hadef
  set cr := ∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 with hcr
  set E' := C₀ * ((Q : ℝ) / Q.totient) * (1 + ∑ p ∈ Q.primeFactors, Real.log p / p) with hE'
  have hr' := mem_sieveBox.1 hr
  have hrsq : ∀ i, Squarefree (r i) := fun i => (squarefree_prod_iff.1 hsq).1 i
  have hr0 : ∀ i, r i ≠ 0 := fun i => (hrsq i).ne_zero
  have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hr0 i
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hP0 (by omega))
  have hFs : ∀ x, F x ≠ 0 → ∑ i, x i < 1 := fun x hx =>
    (IsSmoothMaynardProfile.pos_and_sum_lt_one hF hx).2
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  -- Lemma 5.3
  have h1 := abs_sieveYm_sub_le (isSieveSupported_maynardY k F L M W) hWD
    (abs_maynardY_le hCF L M W) hr hsq hrm
  -- the sum over `a` as a one-dimensional weighted sum
  have h2 : ∑ u ∈ Icc 1 M, maynardY k F L M W (Function.update r m u) / (u.totient : ℝ) =
      ∑ u ∈ Icc 1 M, a u * G (Real.log u / L) := by
    refine sum_congr rfl fun u hu => ?_
    have hu1 := mem_Icc.1 hu
    have hupd : (fun i => Real.log ((Function.update r m u i : ℕ) : ℝ) / L) =
        Function.update x m (Real.log u / L) := by
      funext i
      by_cases hi : i = m
      · subst hi
        simp
      · simp [Function.update_of_ne hi, hxdef]
    have hbox : Function.update r m u ∈ sieveBox k M := mem_sieveBox.2 fun i => by
      by_cases hi : i = m
      · subst hi
        simpa using hu1
      · rw [Function.update_of_ne hi]
        exact hr' i
    have hprod := prod_update_of_eq_one hrm u
    have hiff : (Squarefree (u * P) ∧ Nat.Coprime (u * P) W) ↔
        (Squarefree u ∧ u.Coprime Q) := by
      rw [Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, hQdef, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨⟨hc, hu, -⟩, hw, -⟩
        exact ⟨hu, hc, hw⟩
      · rintro ⟨hu, hc, hw⟩
        exact ⟨⟨hc, hu, hsq⟩, hw, hcop⟩
    have hy : maynardY k F L M W (Function.update r m u) =
        if Function.update r m u ∈ sieveBox k M ∧ Squarefree (u * P) ∧
          Nat.Coprime (u * P) W ∧ u * P ≤ M then F (Function.update x m (Real.log u / L))
        else 0 := by
      rw [maynardY, hprod, hupd]
    rw [hy]
    by_cases hc : Squarefree u ∧ u.Coprime Q
    · simp only [hadef, hGdef]
      rw [ite_eq_left hc]
      by_cases hF0 : F (Function.update x m (Real.log u / L)) = 0
      · simp [hF0]
      · have hle : u * P ≤ M := by
          have := prod_le_of_F_ne_zero hFs hL (r := Function.update r m u)
            (fun i => (mem_sieveBox.1 hbox i).1) (by rwa [hupd])
          rwa [hprod] at this
        rw [ite_eq_left ⟨hbox, (hiff.2 hc).1, (hiff.2 hc).2, hle⟩]
        ring
    · simp only [hadef]
      rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.1 ⟨h.2.1, h.2.2.1⟩)]
      simp
  -- the one-dimensional asymptotic
  have hA : ∀ z : ℝ, 1 ≤ z → z ≤ Real.exp (1 * L) →
      |(∑ u ∈ Icc 1 ⌊z⌋₊, a u) - (Q.totient : ℝ) / Q * Real.log z| ≤ E' := by
    intro z hz _
    have h := hC₀ Q hQ1 z hz
    have hsum : ∑ u ∈ Icc 1 ⌊z⌋₊, a u = ∑ u ∈ Icc 1 ⌊z⌋₊ with u.Coprime Q,
        ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [hadef]
      by_cases hcq : u.Coprime Q
      · by_cases hs : Squarefree u
        · rw [ite_eq_left ⟨hs, hcq⟩, ite_eq_left hcq,
            (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs :
              ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1)]
        · rw [ite_eq_right fun h => hs h.1, ite_eq_left hcq,
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
          simp
      · rw [ite_eq_right fun h => hcq h.2, ite_eq_right hcq]
    rw [hsum]
    exact h
  have hE'0 : 0 ≤ E' := (abs_nonneg _).trans (hA 1 le_rfl (by simpa using (hL.le)))
  have h3 := abs_sum_mul_log_div_sub_integral_le hL zero_le_one hA
    (show ContDiff ℝ 1 (fun t => F (Function.update x m t)) from
      (hF.1.of_le (by exact_mod_cast le_top)).comp (contDiff_update 1 x m))
    (fun t ht => IsSmoothMaynardProfile.apply_eq_zero_of_one_le hF (i := m) (by simpa using ht))
  rw [one_mul, ← hMdef] at h3
  have hint : ∫ t in (0 : ℝ)..1, G t = maynardMarginal m F (fun i => Real.log (r i) / L) := by
    simp only [hGdef, maynardMarginal, update_eq_insertCoord]
    rfl
  rw [hint] at h3
  have h3' : |∑ u ∈ Icc 1 M, a u * G (Real.log u / L) - (Q.totient : ℝ) / Q * L *
      maynardMarginal m F (fun i => Real.log (r i) / L)| ≤ E' * K :=
    h3.trans (mul_le_mul_of_nonneg_left (hK x) hE'0)
  -- the algebra `c_r (φ(Q)/Q) = (φ(W)/W) ∏_{i ≠ m} g(rᵢ)/φ(rᵢ)`
  have hm1 : ∀ f : ℕ → ℝ, f 1 = 1 → ∏ i ∈ univ.erase m, f (r i) = ∏ i, f (r i) := fun f hf =>
    prod_erase _ (by rw [hrm, hf])
  have hφP : ((P.totient : ℕ) : ℝ) = ∏ i ∈ univ.erase m, ((r i).totient : ℝ) := by
    rw [hPdef, totient_prod_of_pairwise _ _
      (fun i _ j _ hij => coprime_apply_of_squarefree_prod hsq hij), Nat.cast_prod,
      hm1 (fun n => (n.totient : ℝ)) (by simp)]
  have hPr : ((P : ℕ) : ℝ) = ∏ i ∈ univ.erase m, ((r i : ℕ) : ℝ) := by
    rw [hPdef, Nat.cast_prod, hm1 (fun n => (n : ℝ)) (by simp)]
  have hcc : cr * ((Q.totient : ℝ) / Q) =
      (W.totient : ℝ) / W * ∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ) := by
    rw [hQdef, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, hφP, hPr, mul_div_mul_comm,
      ← prod_div_distrib, hcr,
      show ∀ A B C : ℝ, A * (B * C) = C * (A * B) from fun A B C => by ring, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have : (r i : ℝ) ≠ 0 := by exact_mod_cast hr0 i
    have : ((r i).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hr0 i))).ne'
    field_simp
  obtain ⟨hcr0, hcr1⟩ := prod_sieveG_mul_div_totient_sq_mem hrsq (univ.erase m)
  -- combine
  set S := ∑ u ∈ Icc 1 M, maynardY k F L M W (Function.update r m u) / (u.totient : ℝ)
  set Fm := maynardMarginal m F (fun i => Real.log (r i) / L)
  set T := sumInvTotientCoprime M W
  set σD := sumInvTotientSqTail M D
  set σ := sumInvTotientSq M
  have hT0 : 0 ≤ T := sumInvTotientCoprime_nonneg M W
  have hσD0 : 0 ≤ σD := sumInvTotientSqTail_nonneg M D
  have hσ0 : 0 ≤ σ := sumInvTotientSq_nonneg M
  have hX0 : 0 ≤ (k : ℝ) * CF * T * σD * σ ^ k := by positivity
  have hsplit : sieveYm M m (maynardY k F L M W) r -
      (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ)) * Fm =
        (sieveYm M m (maynardY k F L M W) r - cr * S) +
          cr * (S - (Q.totient : ℝ) / Q * L * Fm) := by
    linear_combination (L * Fm) * hcc
  rw [hsplit]
  have hb1 : |sieveYm M m (maynardY k F L M W) r - cr * S| ≤ k * CF * T * σD * σ ^ k := by
    refine h1.trans ?_
    calc (k : ℝ) * CF * cr * T * σD * σ ^ k = cr * (k * CF * T * σD * σ ^ k) := by ring
      _ ≤ 1 * (k * CF * T * σD * σ ^ k) := mul_le_mul_of_nonneg_right hcr1 hX0
      _ = _ := one_mul _
  have hb2 : |cr * (S - (Q.totient : ℝ) / Q * L * Fm)| ≤ K * E' := by
    rw [abs_mul, abs_of_nonneg hcr0, h2, mul_comm K]
    calc cr * _ ≤ 1 * (E' * K) := mul_le_mul hcr1 h3' (abs_nonneg _) zero_le_one
      _ = E' * K := one_mul _
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

/-- **The error of the one-dimensional sums.** Suppose `n / φ(n) ≤ C₁ (1 + log (1 + log (n + 1)))^c`
for all `n ≥ 1`. For `P ≥ 1` coprime to `W ≥ 1` with `P ≤ e^L`, `L ≥ 0`, the error factor
`(Q/φ(Q)) (1 + ∑_{p ∣ Q} log p / p)` of the modulus `Q = P W` is at most
`41 C₁ 2^c (W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^{c+1}`. -/
private theorem self_div_totient_mul_le {C₁ : ℝ} {c : ℕ}
    (hC₁ : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / n.totient ≤ C₁ * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ c)
    {P W : ℕ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hPW : Nat.Coprime P W) {L : ℝ} (hL : 0 ≤ L)
    (hPL : (P : ℝ) ≤ Real.exp L) :
    (((P * W : ℕ) : ℝ) / (P * W).totient) *
        (1 + ∑ p ∈ (P * W).primeFactors, Real.log p / p) ≤
      41 * C₁ * 2 ^ c * ((W : ℝ) / W.totient * (1 + ∑ p ∈ W.primeFactors, Real.log p / p) *
        (1 + Real.log (1 + L)) ^ (c + 1)) := by
  set ℓ := 1 + Real.log (1 + L) with hℓ
  set lamP := 1 + Real.log (1 + Real.log ((P : ℝ) + 1)) with hlamP
  set SW := ∑ p ∈ W.primeFactors, Real.log p / p with hSW
  set SP := ∑ p ∈ P.primeFactors, Real.log p / p with hSP
  have hlogL : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hlogP : 0 ≤ Real.log ((P : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlam1 : 1 ≤ lamP := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((P : ℝ) + 1) by linarith)
    linarith
  have hlamℓ : lamP ≤ 2 * ℓ := by
    have hexp : (P : ℝ) + 1 ≤ Real.exp (L + 1) := by
      rw [Real.exp_add]
      have h1 : 1 ≤ Real.exp L := Real.one_le_exp hL
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      nlinarith
    have hl1 : Real.log ((P : ℝ) + 1) ≤ L + 1 := by
      rw [← Real.log_exp (L + 1)]
      exact Real.log_le_log (by linarith) hexp
    have hl2 : Real.log (1 + Real.log ((P : ℝ) + 1)) ≤ Real.log (2 * (1 + L)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hl2
    have hl3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφP : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hWW : 0 ≤ (W : ℝ) / W.totient := by positivity
  have hSW0 : 0 ≤ SW := sum_nonneg fun p _ => div_nonneg
    (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hmul : ((P * W : ℕ) : ℝ) / (P * W).totient = ((P : ℝ) / P.totient) * (W / W.totient) := by
    rw [Nat.totient_mul hPW, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have hpf : ∑ p ∈ (P * W).primeFactors, Real.log p / p = SP + SW := by
    rw [Nat.Coprime.primeFactors_mul hPW, sum_union hPW.disjoint_primeFactors]
  have hSPle : SP ≤ 20 * lamP := sum_primeFactors_log_div_le hP
  have hPφ : (P : ℝ) / P.totient ≤ C₁ * (2 * ℓ) ^ c :=
    (hC₁ P hP).trans (by
      have hC₁0 : 0 ≤ C₁ := by
        rcases le_or_gt 0 C₁ with h | hneg
        · exact h
        · have h0 : 0 < (P : ℝ) / P.totient := by positivity
          have : C₁ * lamP ^ c < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
          linarith [hC₁ P hP]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlamℓ c) hC₁0)
  have hsum : 1 + (SP + SW) ≤ 41 * ℓ * (1 + SW) := by nlinarith
  rw [hmul, hpf, pow_succ]
  have hPφ0 : 0 ≤ (P : ℝ) / P.totient := by positivity
  have hPφ' : (P : ℝ) / P.totient ≤ C₁ * (2 ^ c * ℓ ^ c) := by
    rw [← mul_pow]
    exact hPφ
  calc (P : ℝ) / P.totient * (W / W.totient) * (1 + (SP + SW))
      ≤ (C₁ * (2 ^ c * ℓ ^ c)) * (W / W.totient) * (41 * ℓ * (1 + SW)) := by
        gcongr
        exact mul_nonneg (hPφ0.trans hPφ') hWW
    _ = 41 * C₁ * 2 ^ c * ((W : ℝ) / W.totient * (1 + SW) * (ℓ ^ c * ℓ)) := by ring

end MathlibExt.NumberTheory.MaynardSieve

end

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

private theorem sieveG_nonneg' (n : ℕ) : 0 ≤ sieveG n :=
  prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

/-- `∑ 1 / ∏ᵢ g(uᵢ)` over the tuples with `u_m = 1` and `∏ uᵢ` squarefree and coprime to the even
number `W` is at most `(∑_{v ≤ M, (v, W) = 1} μ(v)² / g(v))^{k-1}`. -/
private theorem sum_one_div_prod_sieveG_le {M W : ℕ} (hM : 1 ≤ M) (m : Fin k) :
    ∑ u ∈ sieveBox k M with u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
      1 / ∏ i, sieveG (u i) ≤ sumInvGCoprime M W ^ (k - 1) := by
  set h : Fin k → ℕ → ℝ := fun i v => if i = m then (if v = 1 then 1 else 0) else
    (if v.Coprime W then ((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / sieveG v else 0)
    with hh
  have hh0 : ∀ i v, 0 ≤ h i v := by
    intro i v
    simp only [hh]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
    · exact le_rfl
  have hterm : ∀ u ∈ (sieveBox k M).filter
      (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W),
      1 / ∏ i, sieveG (u i) = ∏ i, h i (u i) := by
    intro u hu
    obtain ⟨-, hum, hsq, hcop⟩ := mem_filter.mp hu
    rw [one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hh]
    by_cases hi : i = m
    · rw [ite_eq_left hi, hi, hum, ite_eq_left rfl]
      simp [sieveG]
    · have hμ := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
        ((squarefree_prod_iff.1 hsq).1 i))
      push_cast at hμ
      rw [ite_eq_right hi, ite_eq_left (Nat.coprime_fintype_prod_left_iff.1 hcop i), hμ,
        one_div]
  rw [sum_congr rfl hterm]
  calc ∑ u ∈ (sieveBox k M).filter
        (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W),
        ∏ i, h i (u i)
      ≤ ∑ u ∈ sieveBox k M, ∏ i, h i (u i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => prod_nonneg fun i _ => hh0 _ _
    _ = ∏ i, ∑ v ∈ Icc 1 M, h i v := (prod_univ_sum _ _).symm
    _ = sumInvGCoprime M W ^ (k - 1) := by
      rw [← mul_prod_erase univ _ (mem_univ m)]
      have h1 : ∑ v ∈ Icc 1 M, h m v = 1 := by
        simp only [hh, ite_eq_left rfl]
        rw [sum_ite_eq']
        simp [hM]
      have h2 : ∀ i ∈ univ.erase m, ∑ v ∈ Icc 1 M, h i v = sumInvGCoprime M W := by
        intro i hi
        simp only [hh, ite_eq_right (ne_of_mem_erase hi)]
        rw [sumInvGCoprime, sum_filter]
      rw [h1, one_mul, prod_congr rfl h2, prod_const, card_erase_of_mem (mem_univ m), card_univ,
        Fintype.card_fin]

/-- The quadratic form `Q₂` of Maynard's smooth choice of `y`, with `M = ⌊e^L⌋`. -/
private noncomputable def qform₂ (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) :
    ℝ :=
  ∑ d ∈ sieveBox k ⌊Real.exp L⌋₊ with d m = 1,
    ∑ e ∈ sieveBox k ⌊Real.exp L⌋₊ with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
      sieveLambda ⌊Real.exp L⌋₊ (maynardY k F L ⌊Real.exp L⌋₊ W) d *
        sieveLambda ⌊Real.exp L⌋₊ (maynardY k F L ⌊Real.exp L⌋₊ W) e /
          ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)

/-- The diagonal form `∑_u (y^{(m)}_u)² / ∏ᵢ g(uᵢ)` of Maynard's smooth choice of `y`. -/
private noncomputable def ymSum (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) : ℝ :=
  ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊,
    sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) u ^ 2 / ∏ i, sieveG (u i)

/-- The main sum `∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²`. -/
private noncomputable def mainSum₂ (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) :
    ℝ :=
  ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊ with
      u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
    (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
      maynardMarginal m F (fun i => Real.log (u i) / L) ^ 2

/-- The error `C₀ (W/φ(W)) (1 + ∑_{p ∣ W} log p / p)` of `∑_{u ≤ x, (u, W) = 1} μ(u)²/φ(u)`. -/
private noncomputable def errW (C₀ : ℝ) (W : ℕ) : ℝ :=
  C₀ * ((W : ℝ) / W.totient) * (1 + ∑ p ∈ W.primeFactors, Real.log p / p)

private theorem sum_primeFactors_log_div_nonneg (Q : ℕ) :
    0 ≤ ∑ p ∈ Q.primeFactors, Real.log p / p :=
  sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

private theorem errW_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (W : ℕ) : 0 ≤ errW C₀ W :=
  mul_nonneg (mul_nonneg hC₀ (by positivity))
    (by linarith [sum_primeFactors_log_div_nonneg W])

private theorem sumInvTotientCoprime_floor_le {C₀ : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    {W : ℕ} (hW : 1 ≤ W) {L : ℝ} (hL : 0 < L) :
    sumInvTotientCoprime ⌊Real.exp L⌋₊ W ≤ (W.totient : ℝ) / W * L + errW C₀ W := by
  have hM1 : (1 : ℝ) ≤ (⌊Real.exp L⌋₊ : ℕ) := by
    have : 1 ≤ ⌊Real.exp L⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hL.le)
    exact_mod_cast this
  have h := hC₀ W hW _ hM1
  rw [Nat.floor_natCast] at h
  have hlog : Real.log (⌊Real.exp L⌋₊ : ℕ) ≤ L := by
    have := Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos L).le)
    rwa [Real.log_exp] at this
  have hc : 0 ≤ (W.totient : ℝ) / W := by positivity
  have h' := (le_abs_self _).trans h
  rw [sumInvTotientCoprime]
  nlinarith [mul_le_mul_of_nonneg_left hlog hc]

/-- The diagonalisation of `Q₂` with the explicit bounds on its error terms. -/
private theorem abs_qform₂_sub_ymSum_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (m : Fin k)
    {C₀ : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    {W D : ℕ} {L : ℝ} (hW : 1 ≤ W) (h2W : 2 ∣ W) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hL : 0 < L) (hD : 1 ≤ D) :
    |qform₂ k F m L W - ymSum k F m L W| ≤
      (k : ℝ) ^ 2 * (CF * (1 + k * Real.exp 2 ^ (k + 1))) ^ 2 * Real.exp 3 ^ (k - 1) *
        (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) * (1 / (D : ℝ)) *
          ((W.totient : ℝ) / W * L + errW C₀ W) ^ (k + 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact m.elim0
  set M := ⌊Real.exp L⌋₊
  set Y := (W.totient : ℝ) / W * L + errW C₀ W with hY
  have hT := sumInvTotientCoprime_floor_le hC₀ hW hL
  have hT0 : 0 ≤ sumInvTotientCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ Y := hT0.trans hT
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  set CF' := CF * (1 + k * Real.exp 2 ^ (k + 1)) with hCF'
  have hCF'0 : 0 ≤ CF' := by positivity
  have hymax : ∀ r, |sieveYm M m (maynardY k F L M W) r| ≤ CF' * Y := fun r =>
    (abs_sieveYm_maynardY_le hCF L hWD m r).trans (mul_le_mul_of_nonneg_left hT hCF'0)
  have h := abs_sieveS2_sub_le (isSieveSupported_maynardY k F L M W) hWD h2W m hymax
  have hTg := (sumInvGCoprime_le h2W M).trans
    (mul_le_mul_of_nonneg_left hT (Real.exp_pos 3).le)
  have hTg0 : 0 ≤ sumInvGCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
  have hσD := sumInvGSqTail_le hD M
  have hσ := sumInvGSq_le M
  have hσD0 : 0 ≤ sumInvGSqTail M D := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hσ0 : 0 ≤ sumInvGSq M := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold qform₂ ymSum
  refine h.trans ?_
  calc (k : ℝ) ^ 2 * (CF' * Y) ^ 2 * sumInvGCoprime M W ^ (k - 1) * sumInvGSqTail M D *
        sumInvGSq M ^ (k ^ 2)
      ≤ (k : ℝ) ^ 2 * (CF' * Y) ^ 2 * (Real.exp 3 * Y) ^ (k - 1) * (6 * Real.exp 6 / D) *
        Real.exp 6 ^ (k ^ 2) := by gcongr
    _ = (k : ℝ) ^ 2 * CF' ^ 2 * Real.exp 3 ^ (k - 1) * (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) *
        (1 / (D : ℝ)) * Y ^ (k + 1) := by
        rw [show Y ^ (k + 1) = Y ^ 2 * Y ^ (k - 1) by rw [← pow_add]; congr 1; omega,
          mul_pow, mul_pow]
        ring_nf

/-- The replacement of `y^{(m)}` by its main term, with explicit error terms. -/
private theorem abs_ymSum_sub_mainSum₂_le (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    (m : Fin k) {CF K C₀ C₁ CFm : ℝ} {c₁ : ℕ} (hCF : ∀ x, |F x| ≤ CF)
    (hK : ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => F (Function.update x m t)) t| ≤ K)
    (hK0 : 0 ≤ K) (hC₀0 : 0 ≤ C₀)
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    (hC₁ : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / n.totient ≤ C₁ * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ c₁)
    (hC₁0 : 0 ≤ C₁) (hCFm : ∀ s, |maynardMarginal m F s| ≤ CFm)
    {W D : ℕ} {L : ℝ} (hW : 1 ≤ W) (h2W : 2 ∣ W) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hL : 0 < L) (hD : (1 : ℝ) ≤ D) :
    |ymSum k F m L W - ((W.totient : ℝ) / W * L) ^ 2 * mainSum₂ k F m L W| ≤
      (K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
          (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1)))) +
        k * CF * ((W.totient : ℝ) / W * L + errW C₀ W) * (4 * Real.exp 4 / D) *
          Real.exp 2 ^ k) *
      (K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
          (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1)))) +
        k * CF * ((W.totient : ℝ) / W * L + errW C₀ W) * (4 * Real.exp 4 / D) *
          Real.exp 2 ^ k + 2 * ((W.totient : ℝ) / W * L * CFm)) *
      (Real.exp 3 * ((W.totient : ℝ) / W * L + errW C₀ W)) ^ (k - 1) := by
  set M := ⌊Real.exp L⌋₊ with hMdef
  set y := maynardY k F L M W with hydef
  set X := (W.totient : ℝ) / W * L with hXdef
  set Y := X + errW C₀ W with hYdef
  set A := K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
    (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1))))
    with hAdef
  set B := k * CF * Y * (4 * Real.exp 4 / D) * Real.exp 2 ^ k with hBdef
  set S' := (sieveBox k M).filter
    (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W) with hS'def
  set z : (Fin k → ℕ) → ℝ := fun u => X * (∏ i ∈ univ.erase m, sieveG (u i) /
    ((u i).totient : ℝ)) * maynardMarginal m F (fun i => Real.log (u i) / L) with hzdef
  have hX : 0 < X := mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hW)
    (by exact_mod_cast hW)) hL
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hCFm0 : 0 ≤ CFm := (abs_nonneg _).trans (hCFm 0)
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp hL.le)
  have hT := sumInvTotientCoprime_floor_le hC₀ hW hL
  have hT0 : 0 ≤ sumInvTotientCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ Y := hT0.trans hT
  have hΛ0 : 0 ≤ (W : ℝ) / W.totient * (1 + ∑ p ∈ W.primeFactors, Real.log p / p) *
      (1 + Real.log (1 + L)) ^ (c₁ + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [sum_primeFactors_log_div_nonneg W]))
      (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + L by linarith)]) _)
  have hA0 : 0 ≤ A := mul_nonneg hK0 (mul_nonneg hC₀0 (mul_nonneg (by positivity) hΛ0))
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) < D := by linarith
    positivity
  -- the support of `y^{(m)}`
  have hRS : ymSum k F m L W = ∑ u ∈ S', sieveYm M m y u ^ 2 / ∏ i, sieveG (u i) := by
    unfold ymSum
    refine (sum_filter_of_ne fun u _ hu => ?_).symm
    have h0 : sieveYm M m y u ≠ 0 := fun h => hu (by rw [h]; ring)
    obtain ⟨-, hsq, hcop, -, hum⟩ := sieveYm_support (isSieveSupported_maynardY k F L M W) h0
    exact ⟨hum, hsq, hcop⟩
  -- the approximation of `y^{(m)}`
  have hpt : ∀ u ∈ S', |sieveYm M m y u - z u| ≤ A + B := by
    intro u hu
    obtain ⟨hbox, hum, hsq, hcop⟩ := mem_filter.mp hu
    by_cases hP : ∏ i, u i ≤ M
    · have h := abs_sieveYm_maynardY_sub_le hF hC₀ hK hCF hL hW hWD hbox hsq hcop hum
      have hσD : sumInvTotientSqTail M D ≤ 4 * Real.exp 4 / D := by
        refine sum_moebius_sq_div_totient_sq_le_of_lt hD fun s hs => ?_
        obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
        exact ⟨(mem_Icc.mp hs1).1, fun p hp => by exact_mod_cast hs2 p hp⟩
      have hσ : sumInvTotientSq M ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
      have hσD0 : 0 ≤ sumInvTotientSqTail M D :=
        sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hσ0 : 0 ≤ sumInvTotientSq M :=
        sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      have b1 : (k : ℝ) * CF * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
          sumInvTotientSq M ^ k ≤ B := by
        simp only [hBdef]
        gcongr
      have hP1 : 1 ≤ ∏ i, u i := Nat.one_le_iff_ne_zero.mpr
        (prod_ne_zero_iff.mpr fun i _ => ((squarefree_prod_iff.1 hsq).1 i).ne_zero)
      have hPL : ((∏ i, u i : ℕ) : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr hP).trans (Nat.floor_le (Real.exp_pos L).le)
      have hC := self_div_totient_mul_le hC₁ hP1 hW hcop hL.le hPL
      have b2 : K * (C₀ * ((((∏ i, u i) * W : ℕ) : ℝ) / ((∏ i, u i) * W).totient) *
          (1 + ∑ p ∈ ((∏ i, u i) * W).primeFactors, Real.log p / p)) ≤ A := by
        simp only [hAdef]
        rw [mul_assoc C₀]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hC₀0) hK0
      have : sieveYm M m y u - z u = sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) u -
          (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ)) *
            maynardMarginal m F (fun i => Real.log (u i) / L) := rfl
      rw [this]
      linarith
    · have hy0 : sieveYm M m y u = 0 := by
        by_contra h0
        exact hP (sieveYm_support (isSieveSupported_maynardY k F L M W) h0).2.2.2.1
      have hz0 : z u = 0 := by
        have : maynardMarginal m F (fun i => Real.log (u i) / L) = 0 := by
          by_contra h0
          exact hP (prod_le_of_maynardMarginal_ne_zero hF hL
            (fun i => (mem_sieveBox.mp hbox i).1) hum h0)
        simp only [hzdef, this, mul_zero]
      rw [hy0, hz0, sub_zero, abs_zero]
      exact add_nonneg hA0 hB0
  have hzle : ∀ u ∈ S', |z u| ≤ X * CFm := by
    intro u hu
    obtain ⟨-, -, hsq, -⟩ := mem_filter.mp hu
    obtain ⟨h0, h1⟩ := prod_sieveG_div_totient_mem (squarefree_prod_iff.1 hsq).1 (univ.erase m)
    simp only [hzdef]
    rw [abs_mul, abs_mul, abs_of_pos hX, abs_of_nonneg h0]
    have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hX.le)
      (hCFm (fun i => Real.log (u i) / L)) (abs_nonneg _) (by linarith)
    linarith
  have hG : ∀ u ∈ S', 0 < ∏ i, sieveG (u i) := by
    intro u hu
    obtain ⟨-, -, -, hcop⟩ := mem_filter.mp hu
    exact prod_pos fun i _ => sieveG_pos_of_coprime h2W (Nat.coprime_fintype_prod_left_iff.1 hcop i)
  -- the main term
  have hV : ∑ u ∈ S', z u ^ 2 / ∏ i, sieveG (u i) = X ^ 2 * mainSum₂ k F m L W := by
    unfold mainSum₂
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨-, hum, hsq, hcop⟩ := mem_filter.mp hu
    have hgpos : ∀ i, 0 < sieveG (u i) := fun i =>
      sieveG_pos_of_coprime h2W (Nat.coprime_fintype_prod_left_iff.1 hcop i)
    have hφ : ∀ i, (0 : ℝ) < (u i).totient := fun i => by
      exact_mod_cast Nat.totient_pos.mpr
        (Nat.pos_of_ne_zero ((squarefree_prod_iff.1 hsq).1 i).ne_zero)
    have hGm : ∏ i, sieveG (u i) = ∏ i ∈ univ.erase m, sieveG (u i) :=
      (prod_erase _ (by rw [hum]; simp [sieveG])).symm
    have hfac : ∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2 =
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ)) ^ 2 /
          ∏ i ∈ univ.erase m, sieveG (u i) := by
      rw [← prod_pow, ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := (hgpos i).ne'
      have := (hφ i).ne'
      field_simp
    simp only [hzdef]
    rw [hGm, hfac]
    ring
  -- combine
  rw [hRS, ← hV, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hTg := (sumInvGCoprime_le h2W M).trans (mul_le_mul_of_nonneg_left hT (Real.exp_pos 3).le)
  have hTg0 : 0 ≤ sumInvGCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
  have hAB : 0 ≤ (A + B) * (A + B + 2 * (X * CFm)) := by
    have : 0 ≤ X * CFm := mul_nonneg hX.le hCFm0
    positivity
  calc ∑ u ∈ S', |sieveYm M m y u ^ 2 / ∏ i, sieveG (u i) - z u ^ 2 / ∏ i, sieveG (u i)|
      ≤ ∑ u ∈ S', (A + B) * (A + B + 2 * (X * CFm)) * (1 / ∏ i, sieveG (u i)) := by
        refine sum_le_sum fun u hu => ?_
        have hGu := hG u hu
        have h1 := hpt u hu
        have h2 := hzle u hu
        rw [← sub_div, abs_div, abs_of_pos hGu, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ hGu.le
        have : sieveYm M m y u ^ 2 - z u ^ 2 =
            (sieveYm M m y u - z u) * ((sieveYm M m y u - z u) + 2 * z u) := by ring
        rw [this, abs_mul]
        refine mul_le_mul h1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (add_nonneg hA0 hB0)
        rw [abs_mul, abs_two]
        linarith
    _ = (A + B) * (A + B + 2 * (X * CFm)) * ∑ u ∈ S', 1 / ∏ i, sieveG (u i) := by rw [mul_sum]
    _ ≤ (A + B) * (A + B + 2 * (X * CFm)) * sumInvGCoprime M W ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (sum_one_div_prod_sieveG_le hM1 m) hAB
    _ ≤ (A + B) * (A + B + 2 * (X * CFm)) * (Real.exp 3 * Y) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTg0 hTg _) hAB

/-- **Maynard's `S₂` asymptotic for the quadratic form.** Let `F` be a smooth Maynard profile and
`m : Fin k`; let `W(N) ≥ 1` be even and divisible by every prime `p ≤ D(N)`, with `D(N) → ∞`, and
let `L(N) > 0`. Suppose that for every `a`,
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L) → 0`. With `M = ⌊e^L⌋`
and Maynard's `y_r = F(log r / L)`, the quadratic form `∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over
`d_m = e_m = 1` with `(dᵢ, eⱼ) = 1` for `i ≠ j`, divided by `((φ(W)/W) L)^{k+1}`, tends to
`J_k^{(m)}(F)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Lemmas 5.2, 5.3 and 6.3 (displays (6.10)-(6.21)), stated for the quadratic
form alone; the hypotheses on `W`, `D` and `L` in this form are derived here. -/
theorem tendsto_sieveQ₂_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F) (m : Fin k)
    {W D : ℕ → ℕ} {L : ℕ → ℝ} (hW : ∀ N, 1 ≤ W N) (h2W : ∀ N, 2 ∣ W N)
    (hWD : ∀ N p, p.Prime → p ≤ D N → p ∣ W N) (hD : Tendsto D atTop atTop)
    (hL : ∀ N, 0 < L N)
    (hE : ∀ a : ℕ, Tendsto (fun N => (W N : ℝ) / (W N).totient *
        (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) * (1 + Real.log (1 + L N)) ^ a /
          (((W N).totient : ℝ) / W N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ d ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with d m = 1,
        ∑ e ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) d *
            sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) e /
              ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)) /
        (((W N).totient : ℝ) / W N * L N) ^ (k + 1)) atTop (𝓝 (maynardJ k m F)) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact m.elim0
  obtain ⟨C₀, hC₀⟩ := abs_sum_moebius_sq_div_totient_sub_le
  obtain ⟨CF, hCF⟩ := IsSmoothMaynardProfile.exists_abs_le hF
  obtain ⟨K, hK⟩ := IsSmoothMaynardProfile.exists_slice_variation_le hF m
  obtain ⟨CFm, hCFm⟩ := IsSmoothMaynardProfile.exists_abs_maynardMarginal_le hF m
  obtain ⟨C₁, c₁, hC₁⟩ := exists_self_div_totient_le
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hCFm0 : 0 ≤ CFm := (abs_nonneg _).trans (hCFm 0)
  have hK0 : 0 ≤ K := (intervalIntegral.integral_nonneg zero_le_one
    (fun t _ => abs_nonneg _)).trans (hK 0)
  have hC₁0 : 0 ≤ C₁ := by
    rcases le_or_gt 0 C₁ with h | hneg
    · exact h
    · have h1 := hC₁ 1 le_rfl
      have h0 : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) := by simp
      have hpos : (0 : ℝ) < (1 + Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1))) ^ c₁ := by
        have : 0 ≤ Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1)) :=
          Real.log_nonneg (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 by norm_num)
            linarith)
        positivity
      have : C₁ * (1 + Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1))) ^ c₁ < 0 :=
        mul_neg_of_neg_of_pos hneg hpos
      exact absurd (h0.trans_le h1) (not_lt.mpr this.le)
  have hC₀' : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW |C₀| Q := by
    intro Q hQ x hx
    refine (hC₀ Q hQ x hx).trans ?_
    have h1 : 0 ≤ (Q : ℝ) / Q.totient := by positivity
    have h2 : 0 ≤ 1 + ∑ p ∈ Q.primeFactors, Real.log p / p := by
      linarith [sum_primeFactors_log_div_nonneg Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) h1) h2
  -- notation
  set X : ℕ → ℝ := fun N => ((W N).totient : ℝ) / W N * L N with hXdef
  set E : ℕ → ℝ := fun N => errW |C₀| (W N) with hEdef
  set Λ : ℕ → ℝ := fun N => (W N : ℝ) / (W N).totient *
    (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) * (1 + Real.log (1 + L N)) ^ (c₁ + 1)
    with hΛdef
  set A : ℕ → ℝ := fun N => K * (|C₀| * (41 * C₁ * 2 ^ c₁ * Λ N)) with hAdef
  set B : ℕ → ℝ := fun N => k * CF * (X N + E N) * (4 * Real.exp 4 / D N) * Real.exp 2 ^ k
    with hBdef
  set K1 : ℝ := (k : ℝ) ^ 2 * (CF * (1 + k * Real.exp 2 ^ (k + 1))) ^ 2 *
    Real.exp 3 ^ (k - 1) * (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) with hK1def
  set Bnd : ℕ → ℝ := fun N => K1 * (1 / D N) * (1 + E N / X N) ^ (k + 1) +
    ((A N + B N) / X N) * ((A N + B N) / X N + 2 * CFm) * Real.exp 3 ^ (k - 1) *
      (1 + E N / X N) ^ (k - 1) with hBnddef
  have hX : ∀ N, 0 < X N := fun N => mul_pos (div_pos
    (by exact_mod_cast Nat.totient_pos.mpr (hW N)) (by exact_mod_cast hW N)) (hL N)
  have hDev : ∀ᶠ N in atTop, (1 : ℝ) ≤ D N := by
    filter_upwards [hD.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  have hkey : ∀ᶠ N in atTop, |qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
      mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)| ≤ Bnd N := by
    filter_upwards [hDev, hD.eventually_ge_atTop 1] with N hN hN'
    have hXN := hX N
    have h1 := abs_qform₂_sub_ymSum_le hCF m hC₀' (hW N) (h2W N) (hWD N) (hL N)
      hN'
    have h2 := abs_ymSum_sub_mainSum₂_le hF m hCF hK hK0 (abs_nonneg C₀) hC₀' hC₁ hC₁0 hCFm
      (hW N) (h2W N) (hWD N) (hL N) hN
    have h1' : |qform₂ k F m (L N) (W N) - ymSum k F m (L N) (W N)| ≤
        K1 * (1 / (D N : ℝ)) * (X N + E N) ^ (k + 1) := h1
    have h2' : |ymSum k F m (L N) (W N) - X N ^ 2 * mainSum₂ k F m (L N) (W N)| ≤
        (A N + B N) * (A N + B N + 2 * (X N * CFm)) * (Real.exp 3 * (X N + E N)) ^ (k - 1) :=
      h2
    have hXk : X N ^ (k + 1) = X N ^ 2 * X N ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow : ∀ j : ℕ, (X N + E N) ^ j = X N ^ j * (1 + E N / X N) ^ j := fun j => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hsplit : qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
        mainSum₂ k F m (L N) (W N) / X N ^ (k - 1) =
          ((qform₂ k F m (L N) (W N) - ymSum k F m (L N) (W N)) +
            (ymSum k F m (L N) (W N) - X N ^ 2 * mainSum₂ k F m (L N) (W N))) /
              X N ^ (k + 1) := by
      rw [hXk]
      field_simp
      ring
    rw [hsplit, abs_div, abs_of_pos (pow_pos hXN _), div_le_iff₀ (pow_pos hXN _)]
    refine (abs_add_le _ _).trans ((add_le_add h1' h2').trans (le_of_eq ?_))
    simp only [hBnddef]
    rw [mul_pow (Real.exp 3), hpow, hpow, hXk]
    field_simp
  have hBnd : Tendsto Bnd atTop (𝓝 0) := by
    have hEX : Tendsto (fun N => E N / X N) atTop (𝓝 0) := by
      have := (hE 0).const_mul |C₀|
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      simp only [hEdef, hXdef, errW]
      rw [pow_zero, mul_one]
      ring
    have hΛX : Tendsto (fun N => Λ N / X N) atTop (𝓝 0) := (hE (c₁ + 1)).congr fun N => rfl
    have hD1 : Tendsto (fun N => 1 / (D N : ℝ)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
      simpa [Function.comp_def, one_div] using this
    have hABX : Tendsto (fun N => (A N + B N) / X N) atTop (𝓝 0) := by
      have h1 := hΛX.const_mul (K * (|C₀| * (41 * C₁ * 2 ^ c₁)))
      have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).add hEX).mul hD1).const_mul
        ((k : ℝ) * CF * (4 * Real.exp 4) * Real.exp 2 ^ k)
      have := h1.add h2
      simp only [mul_zero, add_zero] at this
      refine this.congr fun N => ?_
      have hXN := (hX N).ne'
      simp only [hAdef, hBdef]
      field_simp
    have h1 : Tendsto (fun N => K1 * (1 / D N) * (1 + E N / X N) ^ (k + 1)) atTop
        (𝓝 (K1 * 0 * (1 + 0) ^ (k + 1))) :=
      (hD1.const_mul K1).mul ((tendsto_const_nhds.add hEX).pow _)
    have h2 : Tendsto (fun N => ((A N + B N) / X N) * ((A N + B N) / X N + 2 * CFm) *
        Real.exp 3 ^ (k - 1) * (1 + E N / X N) ^ (k - 1)) atTop
        (𝓝 (0 * (0 + 2 * CFm) * Real.exp 3 ^ (k - 1) * (1 + 0) ^ (k - 1))) :=
      ((hABX.mul (hABX.add tendsto_const_nhds)).mul tendsto_const_nhds).mul
        ((tendsto_const_nhds.add hEX).pow _)
    have := h1.add h2
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have hfin : Tendsto (fun N => qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
      mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hkey) hBnd
  have hE0 : Tendsto (fun N => (W N : ℝ) / (W N).totient *
      (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) / (((W N).totient : ℝ) / W N * L N))
      atTop (𝓝 0) := (hE 0).congr fun N => by rw [pow_zero, mul_one]
  have hMain := tendsto_sum_prod_maynardMarginal_sq_div hF m hW h2W hWD hD hL hE0
  have := hMain.add hfin
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  change mainSum₂ k F m (L N) (W N) / X N ^ (k - 1) +
    (qform₂ k F m (L N) (W N) / X N ^ (k + 1) - mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)) =
      qform₂ k F m (L N) (W N) / X N ^ (k + 1)
  ring

end MathlibExt.NumberTheory.MaynardSieve
