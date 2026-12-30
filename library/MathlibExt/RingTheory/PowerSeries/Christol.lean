/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.Combinatorics.Words.Automatic
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section


section ChrHelpers

variable {K : Type*} [Field K] [Fintype K]

/-- Cartier-type operator `Λ_j`: coefficient `n` of `Λ_j g` is coefficient
`q * n + j` of `g`, where `q = Fintype.card K`. Packaged as a `K`-linear map
so additivity and `map_sum` come for free. -/
private noncomputable def chr_lam (j : ℕ) : PowerSeries K →ₗ[K] PowerSeries K where
  toFun g := PowerSeries.mk fun n => PowerSeries.coeff (Fintype.card K * n + j) g
  map_add' a b := by
    ext n
    simp [PowerSeries.coeff_mk, map_add]
  map_smul' r a := by
    ext n
    simp [PowerSeries.coeff_mk]

/-- Coefficients of `Λ_j g`. -/
private theorem chr_lam_coeff (j n : ℕ) (g : PowerSeries K) :
    PowerSeries.coeff n (chr_lam (K := K) j g) =
      PowerSeries.coeff (Fintype.card K * n + j) g := by
  change PowerSeries.coeff n
      (PowerSeries.mk fun m => PowerSeries.coeff (Fintype.card K * m + j) g) = _
  exact PowerSeries.coeff_mk _ _

/-- The `q ^ m`-th power distributes over finite sums. -/
private theorem chr_pow_card_pow_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (g : ι → PowerSeries K) :
    (∑ i ∈ s, g i) ^ Fintype.card K ^ m
      = ∑ i ∈ s, (g i) ^ Fintype.card K ^ m := by
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using
    map_sum (FiniteField.frobeniusAlgHom K (PowerSeries K) ^ m) g s

/-- For `i < q`, coefficient `n` of `X ^ i * g ^ q` is coefficient `n / q` of `g` if
`n % q = i`, and `0` otherwise. -/
private theorem chr_coeff_X_pow_mul_pow {i : ℕ} (hi : i < Fintype.card K) (n : ℕ)
    (g : PowerSeries K) :
    PowerSeries.coeff n (PowerSeries.X ^ i * g ^ Fintype.card K)
      = if n % Fintype.card K = i then PowerSeries.coeff (n / Fintype.card K) g else 0 := by
  have hn := Nat.div_add_mod n (Fintype.card K)
  rw [← FiniteField.PowerSeries.expand_card (K := K) g, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle hmod hmod
  · rw [show n - i = Fintype.card K * (n / Fintype.card K) by omega,
      PowerSeries.coeff_expand_mul]
  · refine PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨t, ht⟩ => hmod ?_
    rw [show n = i + Fintype.card K * t by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi]
  · exact absurd (Nat.mod_le n _) (hmod ▸ hle)
  · rfl

/-- `Λ_j (X ^ i * g ^ q)` is `g` if `i = j` and `0` otherwise. -/
private theorem chr_lam_X_pow_mul_pow {i j : ℕ} (hq : 1 ≤ Fintype.card K)
    (hi : i < Fintype.card K) (hj : j < Fintype.card K) (g : PowerSeries K) :
    chr_lam (K := K) j (PowerSeries.X ^ i * g ^ Fintype.card K)
      = if i = j then g else 0 := by
  ext n
  rw [chr_lam_coeff, chr_coeff_X_pow_mul_pow hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    Nat.mul_add_div hq, Nat.div_eq_of_lt hj, add_zero]
  simp only [eq_comm (a := j), apply_ite (PowerSeries.coeff n), map_zero]

/-- Every series decomposes as `g = ∑_{j < q} X ^ j * (Λ_j g) ^ q`. -/
private theorem chr_decomp (hq : 1 ≤ Fintype.card K) (g : PowerSeries K) :
    g = ∑ j ∈ Finset.range (Fintype.card K),
      PowerSeries.X ^ j * (chr_lam (K := K) j g) ^ Fintype.card K := by
  ext n
  rw [map_sum, Finset.sum_congr rfl fun j hj =>
    chr_coeff_X_pow_mul_pow (Finset.mem_range.mp hj) n _, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt n hq)), chr_lam_coeff, Nat.div_add_mod]

/-- `Λ_j (a * b ^ q) = Λ_j a * b`: the Cartier property. -/
private theorem chr_lam_mul_pow {j : ℕ} (hj : j < Fintype.card K)
    (hq : 1 ≤ Fintype.card K) (a b : PowerSeries K) :
    chr_lam (K := K) j (a * b ^ Fintype.card K)
      = chr_lam (K := K) j a * b := by
  have hmem : j ∈ Finset.range (Fintype.card K) := Finset.mem_range.mpr hj
  conv_lhs => rw [chr_decomp hq a, Finset.sum_mul]
  rw [map_sum, Finset.sum_eq_single j]
  · rw [mul_assoc, ← mul_pow, chr_lam_X_pow_mul_pow hq hj hj,
      ite_eq_left rfl]
  · intro i hi hne
    rw [mul_assoc, ← mul_pow,
      chr_lam_X_pow_mul_pow hq (Finset.mem_range.mp hi) hj, ite_eq_right hne]
  · intro hcon
    exact absurd hmem hcon

/-- Polynomial version of `Λ_j`: coefficient `n` is `c.coeff (q * n + j)`. -/
private noncomputable def chr_lamP (j : ℕ) (c : Polynomial K) : Polynomial K :=
  ∑ n ∈ Finset.range (c.natDegree + 1),
    Polynomial.monomial n (c.coeff (Fintype.card K * n + j))

/-- Coefficients of the polynomial `Λ_j`. -/
private theorem chr_lamP_coeff (hq : 1 ≤ Fintype.card K) (j : ℕ)
    (c : Polynomial K) (n : ℕ) :
    (chr_lamP (K := K) j c).coeff n = c.coeff (Fintype.card K * n + j) := by
  unfold chr_lamP
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < c.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl]
    · intro m _ hne
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
    · intro hcon
      exact absurd (Finset.mem_range.mpr hn) hcon
  · have hnle : c.natDegree + 1 ≤ n := not_lt.mp hn
    have hnj : n ≤ Fintype.card K * n + j := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq
      rw [ht, add_mul, one_mul]
      omega
    have h1 : ∀ m ∈ Finset.range (c.natDegree + 1),
        (Polynomial.monomial m (c.coeff (Fintype.card K * m + j))).coeff n
          = 0 := by
      intro m hm
      have hm' : m < c.natDegree + 1 := Finset.mem_range.mp hm
      have hnm : ¬ m = n := by omega
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hnm]
    rw [Finset.sum_eq_zero h1]
    have h2 : c.natDegree < Fintype.card K * n + j := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt h2).symm

/-- Coercion compatibility: `↑(Λ^P_j c) = Λ_j ↑c`. -/
private theorem chr_coe_lamP (hq : 1 ≤ Fintype.card K) (j : ℕ)
    (c : Polynomial K) :
    ((chr_lamP (K := K) j c : Polynomial K) : PowerSeries K)
      = chr_lam (K := K) j ((c : Polynomial K) : PowerSeries K) := by
  apply PowerSeries.ext
  intro n
  rw [chr_lam_coeff, Polynomial.coeff_coe, Polynomial.coeff_coe,
    chr_lamP_coeff hq]

/-- For `j < q` and `1 ≤ q`, `Λ_j` sends `∑_{l < m} c l * f ^ (q ^ (l + 1))` to
`∑_{l < m} (Λ^P_j (c l)) * f ^ (q ^ l)`. -/
private theorem chr_lam_sum {j : ℕ} (hj : j < Fintype.card K) (hq : 1 ≤ Fintype.card K)
    (m : ℕ) (c : ℕ → Polynomial K) (f : PowerSeries K) :
    chr_lam (K := K) j (∑ l ∈ Finset.range m, ((c l : Polynomial K) : PowerSeries K)
        * f ^ Fintype.card K ^ (l + 1))
      = ∑ l ∈ Finset.range m, ((chr_lamP (K := K) j (c l) : Polynomial K) : PowerSeries K)
        * f ^ Fintype.card K ^ l := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [pow_succ, pow_mul, chr_lam_mul_pow hj hq, ← chr_coe_lamP hq]

/-- Degree bound: if `c.natDegree ≤ q * N` then `(Λ^P_j c).natDegree ≤ N`. -/
private theorem chr_natDegree_lamP_le (hq : 1 ≤ Fintype.card K) {j N : ℕ}
    (c : Polynomial K) (h : c.natDegree ≤ Fintype.card K * N) :
    (chr_lamP (K := K) j c).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [chr_lamP_coeff hq]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show N + 1 ≤ n by omega)
  have e : Fintype.card K * (N + 1 + t)
      = Fintype.card K * N + Fintype.card K + Fintype.card K * t := by
    ring
  rw [ht, e]
  omega

/-- If `c ≠ 0` then `Λ^P_j c ≠ 0` for some `j < q`. -/
private theorem chr_lamP_ne_zero (hq : 1 ≤ Fintype.card K) {c : Polynomial K}
    (hc : c ≠ 0) :
    ∃ j, j < Fintype.card K ∧ chr_lamP (K := K) j c ≠ 0 := by
  by_contra hall
  have h : ∀ j, j < Fintype.card K → chr_lamP (K := K) j c = 0 := by
    intro j hj
    by_contra hjc
    exact hall ⟨j, hj, hjc⟩
  apply hc
  apply Polynomial.coe_eq_zero_iff.mp
  have hdecomp := chr_decomp hq ((c : Polynomial K) : PowerSeries K)
  rw [hdecomp]
  exact Finset.sum_eq_zero fun j hj => by
    rw [← chr_coe_lamP hq j c, h j (Finset.mem_range.mp hj)]
    simp

end ChrHelpers


section ChrMain

variable {K : Type*} [Field K] [Fintype K]

/-- Decidable equality on power series, needed for `Finset.image` in statements. -/
@[instance_reducible]
private noncomputable def chrDecEq : DecidableEq (PowerSeries K) :=
  Classical.decEq _

attribute [local instance] chrDecEq

omit [Fintype K] in
/-- The coercion is the algebra map. -/
private theorem chr_algebraMap (p : Polynomial K) :
    algebraMap (Polynomial K) (PowerSeries K) p
      = ((p : Polynomial K) : PowerSeries K) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.algebraMap_apply', PowerSeries.coeff_map, Polynomial.coeff_coe]
  simp

/-- One-step span inclusion `V m ≤ V (m + 1)`. -/
private theorem chr_span_step {F : Finset (PowerSeries K)}
    (hq : 1 ≤ Fintype.card K)
    (hF : ∀ g ∈ F, ∀ j, j < Fintype.card K → chr_lam (K := K) j g ∈ F)
    (m : ℕ) :
    Submodule.span (Polynomial K)
        (↑(F.image fun g => g ^ Fintype.card K ^ m) : Set (PowerSeries K))
      ≤ Submodule.span (Polynomial K)
        (↑(F.image fun g => g ^ Fintype.card K ^ (m + 1))
          : Set (PowerSeries K)) := by
  rw [Submodule.span_le]
  intro y hy
  obtain ⟨g, hgF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have hdecomp := chr_decomp hq g
  have hpow : g ^ Fintype.card K ^ m
      = ∑ j ∈ Finset.range (Fintype.card K),
        (PowerSeries.X ^ j * (chr_lam (K := K) j g) ^ Fintype.card K)
          ^ Fintype.card K ^ m := by
    conv_lhs => rw [hdecomp]
    rw [chr_pow_card_pow_sum]
  rw [hpow]
  apply Submodule.sum_mem
  intro j hj
  have hjq : j < Fintype.card K := Finset.mem_range.mp hj
  have hq1 : (PowerSeries.X ^ j) ^ Fintype.card K ^ m
      = ((Polynomial.X ^ (j * Fintype.card K ^ m) : Polynomial K)
        : PowerSeries K) := by
    rw [← pow_mul, Polynomial.coe_pow, Polynomial.coe_X]
  have hq2 : ((chr_lam (K := K) j g) ^ Fintype.card K) ^ Fintype.card K ^ m
      = (chr_lam (K := K) j g) ^ Fintype.card K ^ (m + 1) := by
    have e : Fintype.card K * Fintype.card K ^ m
        = Fintype.card K ^ (m + 1) := by
      rw [pow_succ']
    rw [← pow_mul, e]
  have hterm : (PowerSeries.X ^ j * (chr_lam (K := K) j g) ^ Fintype.card K)
        ^ Fintype.card K ^ m
      = ((Polynomial.X ^ (j * Fintype.card K ^ m) : Polynomial K)
        : PowerSeries K)
        * (chr_lam (K := K) j g) ^ Fintype.card K ^ (m + 1) := by
    rw [mul_pow, hq1, hq2]
  have hsmul : ((Polynomial.X ^ (j * Fintype.card K ^ m) : Polynomial K)
        : PowerSeries K)
        * (chr_lam (K := K) j g) ^ Fintype.card K ^ (m + 1)
      = ((Polynomial.X ^ (j * Fintype.card K ^ m) : Polynomial K)) •
        ((chr_lam (K := K) j g) ^ Fintype.card K ^ (m + 1)) := by
    rw [Algebra.smul_def, chr_algebraMap]
  rw [hterm, hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨chr_lam (K := K) j g, hF g hgF j hjq, rfl⟩))

/-- The span is monotone and contains every `f ^ (q ^ l)` for `l ≤ m`. -/
private theorem chr_span_mono {F : Finset (PowerSeries K)}
    (hq : 1 ≤ Fintype.card K) {f : PowerSeries K} (hf : f ∈ F)
    (hF : ∀ g ∈ F, ∀ j, j < Fintype.card K → chr_lam (K := K) j g ∈ F)
    {l m : ℕ} (hlm : l ≤ m) :
    f ^ Fintype.card K ^ l ∈ Submodule.span (Polynomial K)
      (↑(F.image fun g => g ^ Fintype.card K ^ m) : Set (PowerSeries K)) := by
  have hmono : Monotone (fun m => Submodule.span (Polynomial K)
      (↑(F.image fun g => g ^ Fintype.card K ^ m) : Set (PowerSeries K))) :=
    monotone_nat_of_le_succ (fun m => chr_span_step hq hF m)
  have hmem : f ^ Fintype.card K ^ l ∈
      (↑(F.image fun g => g ^ Fintype.card K ^ l) : Set (PowerSeries K)) := by
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨f, hf, rfl⟩
  have hle := hmono hlm
  simp only [] at hle
  exact hle (Submodule.subset_span hmem)

omit [Fintype K] in
/-- If a finite set `T` of series has at most `m` elements and `v 0, …, v m` all lie in the
`K[X]`-span of `T`, then `∑_{l ≤ m} e l • v l = 0` for some `e` with `e l ≠ 0` for some `l ≤ m`. -/
private theorem chr_exists_relation {T : Finset (PowerSeries K)} {m : ℕ} (hT : T.card ≤ m)
    (v : ℕ → PowerSeries K)
    (hv : ∀ l ≤ m, v l ∈ Submodule.span (Polynomial K) (↑T : Set (PowerSeries K))) :
    ∃ e : ℕ → Polynomial K, (∃ l ≤ m, e l ≠ 0)
      ∧ ∑ l ∈ Finset.range (m + 1), e l • v l = 0 := by
  by_contra hcon
  have hind : LinearIndepOn (Polynomial K) v (Finset.range (m + 1) : Set ℕ) :=
    linearIndepOn_finset_iff.mpr fun e he l hl => by_contra fun hne =>
      hcon ⟨e, ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), hne⟩, he⟩
  have hcard := linearIndependent_le_span' _ hind (↑T : Set (PowerSeries K)) (by
    rintro _ ⟨l, rfl⟩
    exact hv l (Nat.lt_succ_iff.mp (Finset.mem_range.mp l.2)))
  simp only [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe, Finset.card_range,
    Nat.cast_le] at hcard
  omega

/-- A series with finite `q`-kernel is algebraic over `K[X]`. -/
private theorem chr_isAlgebraic_of_finite_kernel (hq : 1 ≤ Fintype.card K)
    {f : PowerSeries K}
    (hfin : Finite ↥(kKernel (Fintype.card K)
      (fun n => PowerSeries.coeff n f))) :
    IsAlgebraic (Polynomial K) f := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set S : Finset (ℕ → K) :=
    (Set.finite_coe_iff.mp hfin).toFinset with hSdef
  set F : Finset (PowerSeries K) :=
    S.image (fun b => PowerSeries.mk b) with hFdef
  have hSmem : ∀ b : ℕ → K, b ∈ S ↔ b ∈ kKernel (Fintype.card K)
      (fun n => PowerSeries.coeff n f) := by
    intro b
    simp only [hSdef, Set.Finite.mem_toFinset]
  have hfmem : f ∈ F := by
    have hself : (fun n => PowerSeries.coeff n f) ∈ kKernel (Fintype.card K)
        (fun n => PowerSeries.coeff n f) :=
      chr_self_mem_kernel _
    have hmk : PowerSeries.mk (fun n => PowerSeries.coeff n f) = f :=
      PowerSeries.ext fun n => PowerSeries.coeff_mk n _
    rw [hFdef, Finset.mem_image]
    exact ⟨_, (hSmem _).mpr hself, hmk⟩
  have hstab : ∀ g ∈ F, ∀ j, j < Fintype.card K
      → chr_lam (K := K) j g ∈ F := by
    intro g hg j hj
    rw [hFdef, Finset.mem_image] at hg ⊢
    obtain ⟨b, hbS, rfl⟩ := hg
    refine ⟨fun n => b (Fintype.card K * n + j),
      (hSmem _).mpr (chr_kernel_lam_mem ((hSmem _).mp hbS) hj), ?_⟩
    apply PowerSeries.ext
    intro n
    simp only [chr_lam_coeff, PowerSeries.coeff_mk]
  obtain ⟨e, ⟨l₁, hl₁, hne⟩, hrel⟩ := chr_exists_relation Finset.card_image_le
    (fun l => f ^ Fintype.card K ^ l) fun l hl => chr_span_mono hq hfmem hstab hl
  refine ⟨∑ l ∈ Finset.range (F.card + 1),
    Polynomial.monomial (Fintype.card K ^ l) (e l), fun hcon => hne ?_, ?_⟩
  · have hcoeff := congrArg (fun P => P.coeff (Fintype.card K ^ l₁)) hcon
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      (Nat.pow_right_injective hq2).eq_iff, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff.mpr hl₁, ite_true, Polynomial.coeff_zero] using hcoeff
  · simpa only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def] using hrel

/-- Ore relation: algebraicity gives
`Σ_{l ∈ range (m+1)} (c l) * f ^ (q ^ l) = 0` with some `c l ≠ 0`. -/
private theorem chr_ore {f : PowerSeries K}
    (halg : IsAlgebraic (Polynomial K) f) :
    ∃ m : ℕ, ∃ c : ℕ → Polynomial K,
      (∃ l ≤ m, c l ≠ 0)
        ∧ ∑ l ∈ Finset.range (m + 1), ((c l : Polynomial K) : PowerSeries K)
          * f ^ Fintype.card K ^ l = 0 := by
  classical
  obtain ⟨y, hy0, hint⟩ := IsAlgebraic.exists_integral_multiple halg
  set g : PowerSeries K := y • f with hgdef
  have hg : ((y : Polynomial K) : PowerSeries K) * f = g := by
    rw [hgdef, Algebra.smul_def, chr_algebraMap]
  have hgmem : g ∈ Algebra.adjoin (Polynomial K) ({g} : Set (PowerSeries K)) := by
    simp
  obtain ⟨T, hT⟩ := hint.fg_adjoin_singleton
  obtain ⟨e, ⟨l₁, hl₁, hne⟩, hrel⟩ := chr_exists_relation le_rfl
    (fun l => g ^ Fintype.card K ^ l) fun l _ => by
      rw [hT]
      exact Subalgebra.pow_mem _ hgmem _
  refine ⟨T.card, fun l => e l * y ^ Fintype.card K ^ l,
    ⟨l₁, hl₁, mul_ne_zero hne (pow_ne_zero _ hy0)⟩,
    (Finset.sum_congr rfl fun l _ => ?_).trans hrel⟩
  rw [Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc, ← mul_pow, hg,
    Algebra.smul_def, chr_algebraMap]

/-- For `1 ≤ q`, a relation `∑_{l ≤ m} (c l) * f ^ (q ^ l) = 0` with `c l ≠ 0` for some
`l ≤ m` yields a relation `∑_{l ≤ m'} (c' l) * f ^ (q ^ l) = 0`, for some `m'`, with
`c' 0 ≠ 0`. -/
private theorem chr_ore_zero (hq : 1 ≤ Fintype.card K) (f : PowerSeries K) (m : ℕ)
    (c : ℕ → Polynomial K) (hne : ∃ l ≤ m, c l ≠ 0)
    (hrel : ∑ l ∈ Finset.range (m + 1), ((c l : Polynomial K) : PowerSeries K)
      * f ^ Fintype.card K ^ l = 0) :
    ∃ m' : ℕ, ∃ c' : ℕ → Polynomial K, c' 0 ≠ 0 ∧
      ∑ l ∈ Finset.range (m' + 1), ((c' l : Polynomial K) : PowerSeries K)
        * f ^ Fintype.card K ^ l = 0 := by
  induction m generalizing c with
  | zero =>
    obtain ⟨l, hl, hne⟩ := hne
    exact ⟨0, c, Nat.le_zero.mp hl ▸ hne, hrel⟩
  | succ m ih =>
    by_cases hc0 : c 0 = 0
    · obtain ⟨_ | l, hl, hne⟩ := hne
      · exact absurd hc0 hne
      obtain ⟨j, hj, hjne⟩ := chr_lamP_ne_zero hq hne
      rw [Finset.sum_range_succ', hc0, Polynomial.coe_zero, zero_mul, add_zero] at hrel
      refine ih (fun l => chr_lamP (K := K) j (c (l + 1))) ⟨l, by omega, hjne⟩ ?_
      rw [← chr_lam_sum hj hq (m + 1) (fun l => c (l + 1)) f, hrel, map_zero]
    · exact ⟨m + 1, c, hc0, hrel⟩

/-- The finite set `H` of series controlled by degree-`N` coefficients. -/
private def chr_H (N m : ℕ) (c : ℕ → Polynomial K) (f : PowerSeries K) :
    Set (PowerSeries K) :=
  {h | ∃ t : ℕ → Polynomial K, (∀ l, (t l).natDegree ≤ N) ∧
    ((c 0 : Polynomial K) : PowerSeries K) * h
      = ∑ l ∈ Finset.range (m + 1), ((t l : Polynomial K) : PowerSeries K)
        * f ^ Fintype.card K ^ l}

/-- `f ∈ H`. -/
private theorem chr_mem_H (N m : ℕ) (c : ℕ → Polynomial K)
    (f : PowerSeries K)
    (hN : ∀ l ∈ Finset.range (m + 1), (c l).natDegree ≤ N) :
    f ∈ chr_H N m c f := by
  refine ⟨fun l => if l = 0 then c 0 else 0, ?_, ?_⟩
  · intro l
    simp only []
    by_cases hl : l = 0
    · rw [ite_eq_left hl]
      exact hN 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    · rw [ite_eq_right hl, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · rw [Finset.sum_eq_single 0]
    · simp only [ite_true, pow_zero, pow_one]
    · intro b _ hne
      simp only [ite_eq_right hne]
      rw [Polynomial.coe_zero, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hcon

/-- `H` is finite. -/
private theorem chr_H_finite (N m : ℕ) (c : ℕ → Polynomial K)
    (f : PowerSeries K) (hc0 : c 0 ≠ 0) :
    Finite ↥(chr_H N m c f) := by
  classical
  have hex : ∀ h : ↥(chr_H N m c f), ∃ t : ℕ → Polynomial K,
      (∀ l, (t l).natDegree ≤ N) ∧ ((c 0 : Polynomial K) : PowerSeries K) * h
        = ∑ l ∈ Finset.range (m + 1), ((t l : Polynomial K) : PowerSeries K)
          * f ^ Fintype.card K ^ l := fun h => h.2
  choose t ht_deg ht_eq using hex
  have hinj : Function.Injective (fun h : ↥(chr_H N m c f) =>
      fun (l : Fin (m + 1)) (i : Fin (N + 1)) => ((t h l.1).coeff i.1)) := by
    intro h₁ h₂ heq
    have htl : ∀ l (h : l < m + 1), t h₁ l = t h₂ l := by
      intro l h
      apply Polynomial.ext_iff.mpr
      intro n
      by_cases hn : n ≤ N
      · have h1 := congrFun (congrFun heq ⟨l, h⟩) ⟨n, by omega⟩
        exact h1
      · have hn' : N < n := not_le.mp hn
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (ht_deg h₁ l) hn'),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (ht_deg h₂ l) hn')]
    have heq2 : ((c 0 : Polynomial K) : PowerSeries K) * h₁
        = ((c 0 : Polynomial K) : PowerSeries K) * h₂ := by
      rw [ht_eq h₁, ht_eq h₂]
      apply Finset.sum_congr rfl
      intro l hl
      have hll : t h₁ l = t h₂ l := htl l (Finset.mem_range.mp hl)
      rw [hll]
    exact Subtype.ext (mul_left_cancel₀ (mt Polynomial.coe_eq_zero_iff.mp hc0) heq2)
  exact Finite.of_injective _ hinj

/-- `H` is stable under every `Λ_j`, `j < q`. -/
private theorem chr_H_lam_mem (hq2 : 2 ≤ Fintype.card K) (N m : ℕ)
    (c : ℕ → Polynomial K) (f : PowerSeries K)
    (hN : ∀ l ∈ Finset.range (m + 1), (c l).natDegree ≤ N)
    (hrel : ∑ l ∈ Finset.range (m + 1), ((c l : Polynomial K) : PowerSeries K)
      * f ^ Fintype.card K ^ l = 0)
    {h : PowerSeries K} (hh : h ∈ chr_H N m c f)
    {j : ℕ} (hj : j < Fintype.card K) :
    chr_lam (K := K) j h ∈ chr_H N m c f := by
  obtain ⟨t, ht_deg, ht_eq⟩ := hh
  have hq1 : 1 ≤ Fintype.card K := by omega
  obtain ⟨u, hu⟩ : ∃ u, Fintype.card K = u + 2 := ⟨Fintype.card K - 2, by omega⟩
  set d : ℕ → Polynomial K := fun l => c 0 ^ (u + 1) * t l - c 0 ^ u * t 0 * c l with hd
  have hkey : h * ((c 0 : Polynomial K) : PowerSeries K) ^ Fintype.card K
      = ∑ l ∈ Finset.range m, ((d (l + 1) : Polynomial K) : PowerSeries K)
        * f ^ Fintype.card K ^ (l + 1) := by
    have hd0 : d 0 = 0 := by simp only [hd]; ring
    have hsum : ∑ l ∈ Finset.range (m + 1), ((d l : Polynomial K) : PowerSeries K)
          * f ^ Fintype.card K ^ l
        = ((c 0 : Polynomial K) : PowerSeries K) ^ (u + 1)
            * (((c 0 : Polynomial K) : PowerSeries K) * h)
          - ((c 0 : Polynomial K) : PowerSeries K) ^ u
            * ((t 0 : Polynomial K) : PowerSeries K) * 0 := by
      rw [ht_eq, ← hrel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hd]
      push_cast
      ring
    rw [Finset.sum_range_succ', hd0, Polynomial.coe_zero, zero_mul, add_zero] at hsum
    rw [hsum, hu]
    ring
  have hdeg : ∀ k ≤ m, (d k).natDegree ≤ Fintype.card K * N := by
    intro k hkm
    have hc0N := hN 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    have hckN := hN k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkm))
    refine (Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le _ hc0N) (ht_deg k))
      (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_pow_le_of_le _ hc0N) (ht_deg 0)) hckN)).trans (max_le ?_ ?_)
    all_goals rw [hu]; exact le_of_eq (by ring)
  refine ⟨fun l => if l < m then chr_lamP (K := K) j (d (l + 1)) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs with hl
    · exact chr_natDegree_lamP_le hq1 _ (hdeg (l + 1) hl)
    · simp
  · rw [mul_comm, ← chr_lam_mul_pow hj hq1, hkey, chr_lam_sum hj hq1 m (fun l => d (l + 1)),
      Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, Polynomial.coe_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun l hl => by rw [ite_eq_left (Finset.mem_range.mp hl)]

/-- An algebraic series has finite `q`-kernel. -/
private theorem chr_kernel_finite_of_isAlgebraic (hq : 1 ≤ Fintype.card K)
    {f : PowerSeries K} (halg : IsAlgebraic (Polynomial K) f) :
    Finite ↥(kKernel (Fintype.card K)
      (fun n => PowerSeries.coeff n f)) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨m₀, c, hne, hrel⟩ := chr_ore halg
  obtain ⟨m, c', hc0', hrel'⟩ := chr_ore_zero hq f m₀ c hne hrel
  set N := (Finset.range (m + 1)).sup (fun l => (c' l).natDegree)
  have hN : ∀ l ∈ Finset.range (m + 1), (c' l).natDegree ≤ N :=
    fun l hl => Finset.le_sup (f := fun l => (c' l).natDegree) hl
  have hHfin : Finite ↥(chr_H N m c' f) := chr_H_finite N m c' f hc0'
  have hmem : ∀ (e R : ℕ), R < Fintype.card K ^ e →
      PowerSeries.mk (fun n => PowerSeries.coeff (Fintype.card K ^ e * n + R) f)
        ∈ chr_H N m c' f := by
    intro e
    induction e with
    | zero =>
      intro R hR
      have hR0 : R = 0 := by simpa using hR
      subst hR0
      have hmk : PowerSeries.mk
          (fun n => PowerSeries.coeff (Fintype.card K ^ 0 * n + 0) f) = f := by
        apply PowerSeries.ext
        intro n
        simp
      rw [hmk]
      exact chr_mem_H N m c' f hN
    | succ e ih =>
      intro R hR
      have hpos : 0 < Fintype.card K ^ e := pow_pos (by omega) e
      have hR₁q : R / Fintype.card K ^ e < Fintype.card K := by
        have heq : Fintype.card K ^ (e + 1)
            = Fintype.card K * Fintype.card K ^ e := pow_succ' _ _
        rw [heq] at hR
        exact (Nat.div_lt_iff_lt_mul hpos).mpr hR
      have hres : ∀ n : ℕ, Fintype.card K ^ e
            * (Fintype.card K * n + R / Fintype.card K ^ e)
            + R % Fintype.card K ^ e
          = Fintype.card K ^ (e + 1) * n + R := by
        intro n
        have hdiv := Nat.div_add_mod R (Fintype.card K ^ e)
        have heq : Fintype.card K ^ (e + 1)
            = Fintype.card K ^ e * Fintype.card K := pow_succ _ _
        rw [heq, mul_add, add_assoc, hdiv, mul_assoc]
      have hseries : PowerSeries.mk (fun n => PowerSeries.coeff
          (Fintype.card K ^ (e + 1) * n + R) f)
          = chr_lam (K := K) (R / Fintype.card K ^ e)
            (PowerSeries.mk (fun n => PowerSeries.coeff
              (Fintype.card K ^ e * n + R % Fintype.card K ^ e) f)) := by
        apply PowerSeries.ext
        intro n
        simp only [chr_lam_coeff, PowerSeries.coeff_mk]
        rw [hres n]
      rw [hseries]
      exact chr_H_lam_mem hq2 N m c' f hN hrel'
        (ih (R % Fintype.card K ^ e) (Nat.mod_lt R hpos)) hR₁q
  rw [Set.finite_coe_iff]
  refine Set.Finite.subset (Set.finite_range
    (fun h : ↥(chr_H N m c' f) => fun n => PowerSeries.coeff n (h : PowerSeries K))) ?_
  intro b hb
  obtain ⟨e, R, hR, rfl⟩ := hb
  refine ⟨⟨PowerSeries.mk _, hmem e R hR⟩, funext fun n => ?_⟩
  change PowerSeries.coeff n
      (PowerSeries.mk (fun m => PowerSeries.coeff (Fintype.card K ^ e * m + R) f))
    = PowerSeries.coeff (Fintype.card K ^ e * n + R) f
  exact PowerSeries.coeff_mk n _

end ChrMain

/-- **Christol's theorem.** Let $p$ be a prime, $r \ge 1$ a natural number, and $K$ a finite field
of characteristic $p$ with $q = p^r$ elements. A formal power series
$f = \sum_n f_n X^n \in K[[X]]$ is algebraic over the polynomial ring $K[X]$ (it is a root of a
nonzero polynomial with coefficients in $K[X]$) if and only if its coefficient sequence
$n \mapsto f_n$ is $p$-automatic, that is, its $p$-kernel is finite.

Algebraicity over $K[X]$ is the denominator-cleared form of algebraicity over the rational
function field $K(X)$; it is not integrality over $K[X]$. Automaticity is taken in base $p$, not
in base $q$.

Proves `Wanted` entry `christol_theorem`.

Source: Adamczewski--Bell, arXiv:1205.4091v1, lines 260--265:
for `q` a positive integral power of the characteristic prime `p`, a series
over `F_q` is algebraic over `F_q(t)` iff its coefficient sequence is
`p`-automatic. -/
public theorem christol_theorem (K : Type*) [Field K] [Finite K] (p q r : ℕ)
    [CharP K p] (hp : Nat.Prime p) (hcard : Nat.card K = q) (hq : q = p ^ r)
    (hr : 0 < r) (f : PowerSeries K) :
    IsAlgebraic (Polynomial K) f ↔ IsKAutomatic p (fun n => PowerSeries.coeff n f) := by
  have hFin : Fintype K := Fintype.ofFinite K
  have hp0 : 0 < p := hp.pos
  have hqcard : Fintype.card K = q := by rw [Fintype.card_eq_nat_card, hcard]
  have hpr : Fintype.card K = p ^ r := by rw [hqcard, hq]
  have hqpos : 0 < q := by rw [hq]; exact pow_pos hp.pos r
  have hq1 : 1 ≤ Fintype.card K := by rw [hqcard]; omega
  constructor
  · intro halg
    have hfinqr : Finite ↥(kKernel (p ^ r) (fun n => PowerSeries.coeff n f)) := by
      rw [← hpr]
      exact chr_kernel_finite_of_isAlgebraic hq1 halg
    have hfinp := chr_pkernel_finite hr hp0 (fun n => PowerSeries.coeff n f)
    exact ⟨hp.two_le, hfinp⟩
  · intro hauto
    obtain ⟨_, hfinp⟩ := hauto
    have hfinq : Finite ↥(kKernel (Fintype.card K)
        (fun n => PowerSeries.coeff n f)) := by
      rw [hpr, Set.finite_coe_iff]
      exact (Set.finite_coe_iff.mp hfinp).subset (chr_qkernel_subset _)
    exact chr_isAlgebraic_of_finite_kernel hq1 hfinq

section ChrAuto

variable {B : Type*}

/-- **Christol's theorem, automaton form.** Let $p$ be a prime, $r \ge 1$ a natural number, and
$K$ a finite field of characteristic $p$ with $q = p^r$ elements. A formal power series
$f = \sum_n f_n X^n \in K[[X]]$ is algebraic over the polynomial ring $K[X]$ (it is a root of a
nonzero polynomial with coefficients in $K[X]$) if and only if its coefficient sequence
$n \mapsto f_n$ is $p$-automatic in the sense of finite automata with output. -/
public theorem christol_theorem_isKAutomaticSequence (K : Type) [Field K] [Fintype K]
    (p q r : ℕ) [CharP K p] (hp : Nat.Prime p) (hcard : Nat.card K = q)
    (hq : q = p ^ r) (hr : 0 < r) (f : PowerSeries K) :
    IsAlgebraic (Polynomial K) f
      ↔ IsKAutomaticSequence p (fun n => PowerSeries.coeff n f) := by
  exact (christol_theorem K p q r hp hcard hq hr f).trans
    (isKAutomatic_iff_isKAutomaticSequence p _)

end ChrAuto

end

end MetaMathlibExt
