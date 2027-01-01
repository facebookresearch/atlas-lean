/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityIteratedDerivSubIsBigOOfUniformApprox
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Counting coprime polynomials with restricted prime multiplicities

`MetaMathlibExt.card_hFull_hFree_coprime_asymptotic` counts monic polynomials coprime to a fixed
irreducible whose nonzero prime multiplicities lie in `[h, ℓ)`. A sum over the `h` poles gives
the main term, with error `O(q ^ (n / (h + 1) + ε * n))` for each positive `ε`.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 5, Equation (52) (not read; unverified).
-/

open scoped Interval
open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

@[expose] public section

/-- **The pole parameter $q^{1/h}\xi^j$.** Let $F$ be a finite set with $q$ elements, and let
$h, j \in \mathbb{N}$ and $\xi \in \mathbb{C}$. The pole parameter is the complex number
$q^{1/h}\xi^j$, where $q^{1/h}$ is the nonnegative real $h$-th root of $q$ (for $h = 0$ the
exponent $1/h$ is read as $0$, so that $q^{1/h} = 1$).

When $F$ is a field, $h \ge 1$ and $\xi$ is a primitive $h$-th root of unity, the inverses
$(q^{1/h}\xi^j)^{-1}$ are the poles $u$ of $Z_q(u^h)$, where $Z_q(u) = 1/(1 - qu)$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Section 4. -/
public noncomputable def hFullRoot (F : Type*) [Fintype F] (h : ℕ) (ξ : ℂ) (j : ℕ) : ℂ :=
  (((Fintype.card F : ℝ) ^ ((1 : ℝ) / h) : ℝ) : ℂ) * ξ ^ j

/-- **The Euler product $H_{N_h, S_\ell}$ for $h$-full, $\ell$-free polynomials.** Let $F$ be a
finite field, let $h$ and $\ell$ be natural numbers and let $u$ be a complex number. Then
$H_{N_h, S_\ell}(u)$ is the complex number
$$H_{N_h, S_\ell}(u) = \prod_P (1 + \frac{x^{h+1} - x^{\ell} - x^{2h} + x^{h+\ell}}{1 - x}),$$
the product running over all monic irreducible polynomials $P$ over $F$, where $x = u^{\deg P}$
in the factor for $P$ (Equation (53)), the quotient is read as $0$ when $x = 1$, and the product
is taken to be $1$ if it does not converge unconditionally.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 5, Equation (53). -/
public noncomputable def hFullFreeEulerH (F : Type*) [Field F] [Fintype F] (h ℓ : ℕ) (u : ℂ) :
    ℂ :=
  ∏' P : monicIrreducible F,
    (1 + ((u ^ (P : Polynomial F).natDegree) ^ (h + 1) - (u ^ (P : Polynomial F).natDegree) ^ ℓ -
        (u ^ (P : Polynomial F).natDegree) ^ (2 * h) +
        (u ^ (P : Polynomial F).natDegree) ^ (h + ℓ)) / (1 - u ^ (P : Polynomial F).natDegree))

section

open scoped BigOperators Topology

private abbrev PrimePoly (F : Type*) [Field F] := ↥(monicIrreducible F)

variable {F : Type*} [Field F]

private def deg (p : PrimePoly F) : ℕ := p.val.natDegree

private noncomputable def exponent (f : F[X]) (p : PrimePoly F) : ℕ :=
  (normalizedFactors f).count p.val

private lemma le_exponent {f : F[X]} (hf : f.Monic) (p : PrimePoly F) (k : ℕ) :
    k ≤ exponent f p ↔ p.val ^ k ∣ f := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (p.property.1.pow k).ne_zero hf.ne_zero,
    p.property.2.normalizedFactors_pow, p.property.1.normalize_eq_self,
    ← Multiset.le_count_iff_replicate_le]
  rfl

private noncomputable def assemble (s : Finset (PrimePoly F)) (v : s → ℕ) : F[X] :=
  ∏ p : s, p.val.val ^ v p

private lemma assemble_monic (s : Finset (PrimePoly F)) (v : s → ℕ) : (assemble s v).Monic :=
  monic_prod_of_monic _ _ fun p _ => p.val.property.1.pow _

private lemma assemble_degree (s : Finset (PrimePoly F)) (v : s → ℕ) :
    (assemble s v).natDegree = ∑ p : s, v p * deg p.val := by
  rw [assemble, natDegree_prod_of_monic _ _ fun p _ => p.val.property.1.pow _]
  simp [deg, natDegree_pow]

private lemma assemble_exponent (s : Finset (PrimePoly F)) (v : s → ℕ) (p : PrimePoly F) :
    exponent (assemble s v) p = if hp : p ∈ s then v ⟨p, hp⟩ else 0 := by
  classical
  have counts (t : Finset s) :
      exponent (∏ a ∈ t, a.val.val ^ v a) p =
        ∑ a ∈ t, if a.val = p then v a else 0 := by
    induction t using Finset.induction_on with
    | empty => simp [exponent]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
      simp only [exponent, normalizedFactors_mul (a.val.property.1.pow _).ne_zero
        (monic_prod_of_monic t (fun i => i.val.val ^ v i)
          fun i _ => i.val.property.1.pow _).ne_zero,
        Multiset.count_add, a.val.property.2.normalizedFactors_pow,
        a.val.property.1.normalize_eq_self, Multiset.count_replicate]
      split_ifs <;> simp_all [Subtype.ext_iff, eq_comm]
  rw [assemble, counts]
  split_ifs with hp
  · rw [Finset.sum_eq_single (⟨p, hp⟩ : s)]
    · simp
    · intro b _ h
      simp [show b.val ≠ p from fun e => h (Subtype.ext e)]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    simp [show b.val ≠ p from fun e => hp (e ▸ b.property)]

private lemma eq_of_exponents {f g : F[X]} (hf : f.Monic) (hg : g.Monic)
    (he : ∀ p : PrimePoly F, exponent f p = exponent g p) : f = g := by
  classical
  have factors {u : F[X]} {a : F[X]} (ha : a ∈ normalizedFactors u) :
      a ∈ monicIrreducible F := by
    have prime := prime_of_normalized_factor a ha
    exact ⟨normalize_normalized_factor a ha ▸ monic_normalize prime.ne_zero, prime.irreducible⟩
  have hm : normalizedFactors f = normalizedFactors g := by
    ext a
    by_cases ha : a ∈ monicIrreducible F
    · exact he ⟨a, ha⟩
    · simp [Multiset.count_eq_zero_of_notMem (fun h => ha (factors h))]
  simpa [prod_normalizedFactors_eq hf.ne_zero, prod_normalizedFactors_eq hg.ne_zero,
    hf.normalize_eq_self, hg.normalize_eq_self] using congrArg Multiset.prod hm

private lemma exponent_degree {f : F[X]} (hf : f.Monic) (p : PrimePoly F) :
    exponent f p * deg p ≤ f.natDegree := by
  simpa [deg, natDegree_pow] using natDegree_le_of_dvd
    ((le_exponent hf p _).mp le_rfl) hf.ne_zero

-- One factor per prime in the finite product, with exponents chosen independently.
private noncomputable def generating (s : Finset (PrimePoly F))
    (E : PrimePoly F → Finset ℕ) (a : ℕ) : ℂ[X] :=
  ∏ p : s, ∑ e : E p.val, X ^ (a * (e.val * deg p.val))

private lemma generating_coeff (s : Finset (PrimePoly F)) (E : PrimePoly F → Finset ℕ)
    (a n : ℕ) :
    (generating s E a).coeff n =
      ((Finset.univ.filter fun v : (p : s) → E p.val =>
        n = a * (assemble s fun p => (v p).val).natDegree).card : ℂ) := by
  classical
  rw [generating, Fintype.prod_sum, finsetSum_coeff]
  simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow, ← Finset.mul_sum, ← assemble_degree,
    Finset.sum_boole]

variable [Fintype F] [DecidableEq F]

set_option maxHeartbeats 800000 in
-- Elaborating both inverse maps in the dependent finite-set bijection needs extra heartbeats.
private lemma generating_count (s : Finset (PrimePoly F)) (E : PrimePoly F → Finset ℕ)
    (hzero : ∀ p, 0 ∈ E p) {a : ℕ} (ha : 0 < a) (n : ℕ)
    (hs : ∀ p : PrimePoly F, deg p ≤ n → p ∈ s) :
    (generating s E a).coeff (a * n) =
      (((fixedDegreeMonic F n).filter fun f => ∀ p, exponent f p ∈ E p).card : ℂ) := by
  classical
  have rebuild (f : F[X]) (hm : f.Monic) (hd : f.natDegree = n) :
      (assemble s fun p => exponent f p.val) = f := by
    apply eq_of_exponents (assemble_monic ..) hm
    intro p
    rw [assemble_exponent]
    split_ifs with hp
    · rfl
    · have h := exponent_degree hm p
      have hlt : n < deg p := lt_of_not_ge (fun hl => hp (hs p hl))
      rw [hd] at h
      by_contra! hn
      have := Nat.le_mul_of_pos_left (deg p) (Nat.pos_of_ne_zero (Ne.symm hn))
      omega
  rw [generating_coeff]
  congr 1
  apply Finset.card_bij' (fun v _ => assemble s fun p => (v p).val)
    (fun f hf p => ⟨exponent f p.val, (Finset.mem_filter.mp hf).2 p.val⟩)
  · intro v hv
    funext p
    apply Subtype.ext
    exact (assemble_exponent s _ p.val).trans (dite_eq_left p.property)
  · intro f hf
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1
    exact rebuild f hm hd
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hdeg := (Nat.eq_of_mul_eq_mul_left ha hv).symm
    refine Finset.mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr ⟨assemble_monic .., hdeg⟩, ?_⟩
    intro p
    rw [assemble_exponent]
    split <;> first | exact (v _).property | exact hzero _
  · intro f hf
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hf).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rebuild f hm hd, hd]

private noncomputable def allowed (p₀ : PrimePoly F) (h ℓ : ℕ) (p : PrimePoly F) : Finset ℕ :=
  if p = p₀ then {0} else insert 0 (Finset.Ico h ℓ)

omit [Fintype F] in
private lemma allowed_iff (p₀ : PrimePoly F) {h ℓ : ℕ} (hhℓ : h < ℓ)
    {f : F[X]} (hf : f.Monic) :
    (∀ p, exponent f p ∈ allowed p₀ h ℓ p) ↔
      f ∈ hFull F h ∧ f ∈ hFree F ℓ ∧ IsCoprime f p₀.val := by
  have hd (p : PrimePoly F) : p.val ∣ f ↔ 0 < exponent f p := by
    simpa only [pow_one, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using
      (le_exponent hf p 1).symm
  rw [isCoprime_comm, p₀.property.2.coprime_iff_not_dvd, hd]
  constructor
  · intro H
    have hz : exponent f p₀ = 0 := by simpa [allowed] using H p₀
    have ha (p : PrimePoly F) : exponent f p = 0 ∨
        h ≤ exponent f p ∧ exponent f p < ℓ := by
      by_cases he : p = p₀
      · exact Or.inl (he ▸ hz)
      · simpa [allowed, he] using H p
    refine ⟨⟨hf, fun P hP hp => (le_exponent hf ⟨P, hP⟩ h).mp ?_⟩,
      ⟨hf, fun P hP hp => ?_⟩, by omega⟩
    · have := (hd ⟨P, hP⟩).mp hp
      rcases ha ⟨P, hP⟩ with he | he <;> omega
    · have := (le_exponent hf ⟨P, hP⟩ ℓ).mpr hp
      rcases ha ⟨P, hP⟩ with he | he <;> omega
  · rintro ⟨full, free, cop⟩ p
    by_cases hp : p = p₀
    · subst p
      simp [allowed, show exponent f p₀ = 0 by omega]
    · simp only [allowed, ite_eq_right hp, Finset.mem_insert, Finset.mem_Ico]
      by_cases hz : exponent f p = 0
      · exact Or.inl hz
      · refine Or.inr ⟨(le_exponent hf p h).mpr
          (full.2 p.val p.property ((hd p).mpr (Nat.pos_of_ne_zero hz))), ?_⟩
        exact lt_of_not_ge fun he => free.2 p.val p.property ((le_exponent hf p ℓ).mp he)

private lemma restricted_coeff (p₀ : PrimePoly F) {h ℓ : ℕ} (hhℓ : h < ℓ)
    (s : Finset (PrimePoly F)) (n : ℕ) (hs : ∀ p, deg p ≤ n → p ∈ s) :
    (generating s (allowed p₀ h ℓ) 1).coeff n =
      (((fixedDegreeMonic F n).filter fun f =>
        f ∈ hFull F h ∧ f ∈ hFree F ℓ ∧ IsCoprime f p₀.val).card : ℂ) := by
  classical
  have he := generating_count s (allowed p₀ h ℓ) (fun p => by
    by_cases hp : p = p₀ <;> simp [allowed, hp]) zero_lt_one n hs
  rw [one_mul] at he
  rw [he]
  congr 2
  exact Finset.filter_congr fun f hf => allowed_iff p₀ hhℓ (mem_fixedDegreeMonic.mp hf).1

omit [DecidableEq F] in
private lemma unrestricted_coeff (s : Finset (PrimePoly F)) {h : ℕ} (hh : 0 < h)
    (n k : ℕ) (hk : k ≤ n) (hs : ∀ p, deg p ≤ n → p ∈ s) :
    (generating s (fun _ => Finset.range (n + 1)) h).coeff k =
      if h ∣ k then (Fintype.card F : ℂ) ^ (k / h) else 0 := by
  classical
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≤ n := (Nat.le_mul_of_pos_left m hh).trans hk
    rw [generating_count s _ (by simp) hh m (fun p hp => hs p (hp.trans hm)),
      Finset.filter_eq_self.mpr, card_fixedDegreeMonic, Nat.mul_div_cancel_left _ hh, Nat.cast_pow]
    intro f hf p
    obtain ⟨hf, hdeg⟩ := mem_fixedDegreeMonic.mp hf
    have := exponent_degree hf p
    have hp := Nat.le_mul_of_pos_right (exponent f p) p.property.2.natDegree_pos
    change exponent f p ≤ exponent f p * deg p at hp
    simp only [Finset.mem_range]
    omega
  · rw [generating_coeff]
    suffices he : (Finset.univ.filter fun v : (p : s) → Finset.range (n + 1) =>
        k = h * (assemble s fun p => (v p).val).natDegree) = ∅ by rw [he]; simp
    apply Finset.filter_eq_empty_iff.mpr
    rintro v _ he
    exact hd ⟨_, he⟩

private def seriesFactor {A : Type*} [CommRing A] (h ℓ : ℕ) (x : A) : A :=
  1 + ∑ e ∈ Finset.Ico h ℓ, x ^ e

private def numerator {A : Type*} [CommRing A] (h ℓ : ℕ) (x : A) : A :=
  (1 - x ^ h) * seriesFactor h ℓ x

private noncomputable def correction (p₀ : PrimePoly F) (h ℓ : ℕ) (p : PrimePoly F) : ℂ[X] :=
  let x : ℂ[X] := X ^ deg p
  if p = p₀ then 1 - x ^ h else numerator h ℓ x

omit [Fintype F] [DecidableEq F] in
private lemma generating_prod (s : Finset (PrimePoly F)) (E : PrimePoly F → Finset ℕ) (a : ℕ) :
    generating s E a = ∏ p ∈ s, ∑ e ∈ E p, ((X ^ deg p : ℂ[X]) ^ a) ^ e := by
  classical
  unfold generating
  rw [← Finset.prod_attach s]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.sum_attach (E p.val)]
  simp only [← pow_mul, Nat.mul_comm, Nat.mul_left_comm]
  rfl

-- Modulo X^(n+1), the finite geometric series inverts each removed zeta factor.
omit [Fintype F] in
private lemma coeff_corrected (p₀ : PrimePoly F) {h ℓ : ℕ} (hh : 0 < h)
    (s : Finset (PrimePoly F)) (n : ℕ) :
    ((∏ p ∈ s, correction p₀ h ℓ p) *
      generating s (fun _ => Finset.range (n + 1)) h).coeff n =
      (generating s (allowed p₀ h ℓ) 1).coeff n := by
  classical
  let I : Ideal ℂ[X] := Ideal.span {X ^ (n + 1)}
  let φ := Ideal.Quotient.mk I
  have zeroPow (m : ℕ) (hm : n + 1 ≤ m) : φ (X ^ m) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow X hm)
  have eqmod : φ ((∏ p ∈ s, correction p₀ h ℓ p) *
      generating s (fun _ => Finset.range (n + 1)) h) = φ (generating s (allowed p₀ h ℓ) 1) := by
    simp only [generating_prod, ← Finset.prod_mul_distrib, map_prod]
    apply Finset.prod_congr rfl
    intro p hp
    let x : ℂ[X] := X ^ deg p
    have hd : 0 < deg p := p.property.2.natDegree_pos
    have he : φ ((1 - x ^ h) * ∑ i ∈ Finset.range (n + 1), (x ^ h) ^ i) = 1 := by
      rw [mul_neg_geom_sum]
      simp only [map_sub, map_one, x, ← pow_mul]
      rw [zeroPow _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hh)), sub_zero]
    have hn : 0 ∉ Finset.Ico h ℓ := by simp [hh.not_ge]
    by_cases hp₀ : p = p₀
    · simpa [correction, allowed, hp₀, x] using he
    · simp only [correction, allowed, hp₀, ↓reduceIte, pow_one, Finset.sum_insert hn, pow_zero]
      change φ (((1 - x ^ h) * seriesFactor h ℓ x) * _) = φ (seriesFactor h ℓ x)
      rw [mul_right_comm, map_mul, he, one_mul]
  have dvd := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp eqmod)
  simpa [sub_eq_zero] using (X_pow_dvd_iff.mp dvd n (Nat.lt_succ_self n))

/-- An absolute coefficient bound tested against additive functionals on polynomials. -/
private def Major (R : ℝ) (p : ℂ[X]) (b : ℝ) : Prop :=
  ∀ (L : ℂ[X] →+ ℂ) (M : ℝ), 0 ≤ M →
    (∀ k : ℕ, ‖L (X ^ k)‖ ≤ M * R ^ k) → ‖L p‖ ≤ M * b

private lemma major_pow (R : ℝ) (k : ℕ) : Major R (X ^ k) (R ^ k) :=
  fun _ _ _ h => h k

private lemma major_one (R : ℝ) : Major R 1 1 := by simpa using major_pow R 0

private lemma major_mul {R b c : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) {p q : ℂ[X]}
    (hp : Major R p b) (hq : Major R q c) : Major R (p * q) (b * c) := by
  intro L M hM hL
  have h (k : ℕ) : ‖L (p * X ^ k)‖ ≤ (M * b) * R ^ k := by
    have := hp (L.comp (AddMonoidHom.mulRight (X ^ k))) (M * R ^ k)
      (mul_nonneg hM (pow_nonneg hR _)) (fun j => by
        change ‖L (X ^ j * X ^ k)‖ ≤ _
        simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hL (j + k))
    simpa [mul_right_comm] using this
  simpa [mul_assoc] using hq (L.comp (AddMonoidHom.mulLeft p)) (M * b) (mul_nonneg hM hb) h

private lemma major_prod {ι : Type*} (s : Finset ι) {R : ℝ} (hR : 0 ≤ R)
    (p : ι → ℂ[X]) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, Major R (p i) (b i)) :
    Major R (∏ i ∈ s, p i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using major_one R
  | insert i s hi ih =>
    simpa [Finset.prod_insert hi] using major_mul hR (hb i) (hp i) ih

private lemma numerator_sub_one {A : Type*} [CommRing A] {h ℓ : ℕ} (hlt : h < ℓ) (x : A) :
    numerator h ℓ x - 1 = (∑ e ∈ Finset.Ico (h + 1) ℓ, x ^ e) -
      ∑ e ∈ Finset.Ico h ℓ, x ^ (h + e) := by
  simp only [pow_add, ← Finset.mul_sum, numerator, seriesFactor]
  have he := Finset.sum_eq_sum_Ico_succ_bot hlt (fun e => x ^ e)
  linear_combination he

private lemma major_residual {h ℓ : ℕ} (hh : 0 < h) (hlt : h < ℓ) (d : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) :
    Major R (numerator h ℓ (X ^ d) - 1) (2 * ℓ * (R ^ (h + 1)) ^ d) := by
  intro L M hM hL
  rw [numerator_sub_one hlt, map_sub, map_sum, map_sum]
  have bound (a : ℕ) (f : ℕ → ℕ) (hf : ∀ e ∈ Finset.Ico a ℓ, h + 1 ≤ f e) :
      ‖∑ e ∈ Finset.Ico a ℓ, L ((X ^ d) ^ f e)‖ ≤ ℓ * (M * (R ^ (h + 1)) ^ d) := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _e ∈ Finset.Ico a ℓ, M * (R ^ (h + 1)) ^ d := by
        apply Finset.sum_le_sum
        intro e he
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (h + 1) d]
        exact (hL _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hR hR' (Nat.mul_le_mul_left _ (hf e he))) hM)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        gcongr
        exact Nat.sub_le ..
  have h₁ := bound (h + 1) id (fun _ he => (Finset.mem_Ico.mp he).1)
  have h₂ := bound h (h + ·) (fun e he => by have := (Finset.mem_Ico.mp he).1; omega)
  exact (norm_sub_le ..).trans (by dsimp at h₁ h₂; linarith)

private lemma degree_summable (F : Type*) [Field F] [Fintype F] {t : ℝ}
    (ht : 0 ≤ t) (hlt : (Fintype.card F : ℝ) * t < 1) :
    Summable fun p : PrimePoly F => t ^ deg p := by
  classical
  let ι := (n : ℕ) × ↥(fixedDegreeMonic F n)
  let embed (p : PrimePoly F) : ι :=
    ⟨deg p, p.val, mem_fixedDegreeMonic.mpr ⟨p.property.1, rfl⟩⟩
  have hinj : Function.Injective embed := fun p r e => Subtype.ext
    (congrArg (fun i : ι => i.2.val) e)
  have H : Summable fun i : ι => t ^ i.1 := by
    apply (summable_sigma_of_nonneg (fun i : ι => pow_nonneg ht i.1)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, card_fixedDegreeMonic, mul_pow] using
      summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) ht) hlt
  exact H.comp_injective hinj

private noncomputable def weight (p₀ : PrimePoly F) (h ℓ : ℕ) (R : ℝ) (p : PrimePoly F) : ℝ :=
  2 * ℓ * (R ^ (h + 1)) ^ deg p + if p = p₀ then 1 else 0

omit [Fintype F] in
private lemma weight_nonneg (p₀ : PrimePoly F) (h ℓ : ℕ) {R : ℝ} (hR : 0 ≤ R) (p : PrimePoly F) :
    0 ≤ weight p₀ h ℓ R p := by unfold weight; split <;> positivity

omit [Fintype F] in
private lemma major_correction (p₀ : PrimePoly F) {h ℓ : ℕ} (hh : 0 < h) (hlt : h < ℓ)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (p : PrimePoly F) :
    Major R (correction p₀ h ℓ p) (1 + weight p₀ h ℓ R p) := by
  intro L M hM hL
  have h1 := major_one R L M hM hL
  by_cases he : p = p₀
  · simp only [correction, weight, he, ↓reduceIte, map_sub, ← pow_mul]
    have hpow := (hL (deg p₀ * h)).trans (mul_le_of_le_one_right hM
      (pow_le_one₀ hR hR'))
    have hn : 0 ≤ 2 * (ℓ : ℝ) * (R ^ (h + 1)) ^ deg p₀ := by positivity
    apply (norm_sub_le ..).trans
    rw [← pow_mul] at hn
    nlinarith [mul_nonneg hM hn]
  · simp only [correction, weight, he, ↓reduceIte, add_zero]
    have res := major_residual hh hlt (deg p) hR hR' L M hM hL
    rw [map_sub] at res
    exact (norm_le_norm_add_norm_sub' _ (L 1)).trans (by linarith)

private lemma uniform_major (p₀ : PrimePoly F) {h ℓ : ℕ} (hh : 0 < h) (hlt : h < ℓ)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (hconv : (Fintype.card F : ℝ) * R ^ (h + 1) < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Finset (PrimePoly F),
      Major R (∏ p ∈ s, correction p₀ h ℓ p) B := by
  classical
  let w := weight p₀ h ℓ R
  have hw : ∀ p, 0 ≤ w p := weight_nonneg p₀ h ℓ hR
  have hs : Summable w := ((degree_summable F (pow_nonneg hR _) hconv).mul_left (2 * (ℓ : ℝ))).add
    (hasSum_ite_eq p₀ (1 : ℝ)).summable
  have hprod := Real.multipliable_one_add_of_summable hs
  have hle (s : Finset (PrimePoly F)) : ∏ p ∈ s, (1 + w p) ≤ ∏' p, (1 + w p) :=
    hprod.prod_le_tprod_of_nonneg (fun p _ => by linarith [hw p]) (fun p _ => by linarith [hw p])
  refine ⟨_, (by simpa using hle ∅ : 1 ≤ ∏' p, (1 + w p)).trans' zero_le_one, ?_⟩
  intro s L M hM hL
  exact (major_prod s hR _ (fun p => 1 + w p) (fun p => by linarith [hw p])
    (major_correction p₀ hh hlt hR hR') L M hM hL).trans (mul_le_mul_of_nonneg_left (hle s) hM)

private lemma eventually_contains (F : Type*) [Field F] [Finite F] (n : ℕ) :
    ∀ᶠ s : Finset (PrimePoly F) in atTop, ∀ p, deg p ≤ n → p ∈ s := by
  classical
  let instLocalAuto1 := Fintype.ofFinite F
  let t := (Finset.range (n + 1)).biUnion (fixedDegreeMonic F)
  have hf : Set.Finite {p : PrimePoly F | p.val ∈ t} :=
    t.finite_toSet.preimage Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs p hp
  apply hs
  rw [Set.Finite.mem_toFinset]
  exact Finset.mem_biUnion.mpr ⟨deg p, Finset.mem_range.mpr (by omega),
    mem_fixedDegreeMonic.mpr ⟨p.property.1, rfl⟩⟩

private lemma root_filter {h : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) (k : ℕ) :
    ∑ j ∈ Finset.range h, (ξ ^ j) ^ k = if h ∣ k then (h : ℂ) else 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ k, pow_mul]
  split_ifs with hk
  · simp [(hξ.pow_eq_one_iff_dvd k).mpr hk]
  · rw [geom_sum_eq (fun he => hk ((hξ.pow_eq_one_iff_dvd k).mp he))]
    rw [← pow_mul, Nat.mul_comm k h, pow_mul, hξ.pow_eq_one, one_pow, sub_self, zero_div]

private noncomputable def average (h n : ℕ) (z : ℕ → ℂ) (p : ℂ[X]) : ℂ :=
  (h : ℂ)⁻¹ * ∑ j ∈ Finset.range h, (z j) ^ n * p.eval (z j)⁻¹

private lemma average_small {h : ℕ} (hh : 0 < h) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h)
    {r : ℝ} (hr : 0 < r) (k n : ℕ) (hk : k ≤ n) :
    average h n (fun j => (r : ℂ) * ξ ^ j) (X ^ k) =
      if h ∣ n - k then ((r : ℂ) ^ h) ^ ((n-k)/h) else 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hne (j : ℕ) : (r : ℂ) * ξ ^ j ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (pow_ne_zero _ (hξ.ne_zero hh.ne'))
  have he (j : ℕ) : ((r : ℂ) * ξ ^ j) ^ (k + m) *
      ((r : ℂ) * ξ ^ j)⁻¹ ^ k = (r : ℂ) ^ m * (ξ ^ j) ^ m := by
    rw [pow_add, inv_pow, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (hne j)),
      one_mul, mul_pow]
  simp only [average, eval_pow, eval_X, he, ← Finset.mul_sum, root_filter hξ,
    Nat.add_sub_cancel_left]
  split_ifs with hd
  · rw [← pow_mul, Nat.mul_div_cancel' hd]
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  · simp

private lemma average_large {h : ℕ} (hh : 0 < h) {z : ℕ → ℂ} {r R : ℝ}
    (hz : ∀ j, ‖z j‖ = r) (hr : 0 < r) (hR : r⁻¹ ≤ R) {k n : ℕ} (hk : n ≤ k) :
    ‖average h n z (X ^ k)‖ ≤ R⁻¹ ^ n * R ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hRp : 0 < R := lt_of_lt_of_le (inv_pos.mpr hr) hR
  have hsum : ‖∑ j ∈ Finset.range h, z j ^ n * ((z j)⁻¹) ^ (n + m)‖ ≤
      h * R ^ m := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range h, R ^ m := by
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, norm_pow, norm_inv, hz, pow_add]
        rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hR _
      _ = _ := by simp
  simp only [average, norm_mul, norm_inv, Complex.norm_natCast, eval_pow, eval_X]
  rw [pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hRp.ne'), one_mul]
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  calc
    _ ≤ (h : ℝ)⁻¹ * (h * R ^ m) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp

-- On monomials of degree at most n the root average extracts the coefficient exactly.
-- Higher monomials are controlled by the same weight used in the Euler product.
private noncomputable def difference (h n : ℕ) (z : ℕ → ℂ) (D : ℂ[X]) : ℂ[X] →+ ℂ where
  toFun p := (p * D).coeff n - average h n z p
  map_zero' := by simp [average]
  map_add' p q := by
    simp only [add_mul, coeff_add, average, eval_add, mul_add, Finset.sum_add_distrib]
    abel

private lemma finite_estimate (p₀ : PrimePoly F) {h ℓ : ℕ} (hh : 0 < h) (hlt : h < ℓ)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) {r R B : ℝ} (hr : 0 < r) (hR : r⁻¹ ≤ R)
    (hrq : r ^ h = Fintype.card F) (n : ℕ) (s : Finset (PrimePoly F))
    (hs : ∀ p, deg p ≤ n → p ∈ s) (hb : Major R (∏ p ∈ s, correction p₀ h ℓ p) B) :
    ‖((((fixedDegreeMonic F n).filter fun f =>
        f ∈ hFull F h ∧ f ∈ hFree F ℓ ∧ IsCoprime f p₀.val).card : ℂ)) -
      average h n (fun j => (r : ℂ) * ξ ^ j) (∏ p ∈ s, correction p₀ h ℓ p)‖ ≤ B * R⁻¹ ^ n := by
  let D := generating s (fun _ => Finset.range (n + 1)) h
  let z (j : ℕ) : ℂ := r * ξ ^ j
  have hz (j : ℕ) : ‖z j‖ = r := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one hh.ne']
  have bound (k : ℕ) : ‖difference h n z D (X ^ k)‖ ≤ R⁻¹ ^ n * R ^ k := by
    change ‖(X ^ k * D).coeff n - average h n z (X ^ k)‖ ≤ _
    rw [coeff_X_pow_mul']
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, average_small hh hξ hr _ _ hk, unrestricted_coeff s hh n _
        (Nat.sub_le ..) hs]
      have he : (r : ℂ) ^ h = (Fintype.card F : ℂ) := by exact_mod_cast hrq
      rw [he, sub_self, norm_zero]
      have := (inv_pos.mpr hr).le.trans hR
      positivity
    · rw [ite_eq_right hk, zero_sub, norm_neg]
      exact average_large hh hz hr hR (by omega)
  have hRp := (inv_pos.mpr hr).le.trans hR
  have H := hb (difference h n z D) _ (pow_nonneg (inv_nonneg.mpr hRp) n) bound
  change ‖((∏ p ∈ s, correction p₀ h ℓ p) * D).coeff n - _‖ ≤ _ at H
  rw [coeff_corrected p₀ hh s n, restricted_coeff p₀ hlt s n hs] at H
  simpa only [mul_comm B] using H

private noncomputable def localRatio (h ℓ : ℕ) (x : ℂ) : ℂ :=
  (1 - x) / (1 - x + x ^ h - x ^ ℓ)

private lemma numerator_formula {h ℓ : ℕ} (hlt : h < ℓ) {x : ℂ} (hx : x ≠ 1) :
    numerator h ℓ x = 1 + (x ^ (h + 1) - x ^ ℓ - x ^ (2 * h) + x ^ (h + ℓ)) / (1 - x) := by
  have he := geom_sum_Ico_mul_neg x hlt.le
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [← sub_eq_iff_eq_add', eq_div_iff_mul_eq hx']
  unfold numerator seriesFactor
  simp only [pow_add, two_mul, pow_one]
  linear_combination (1 - x ^ h) * he

private lemma ratio_cancel {h ℓ : ℕ} (hlt : h < ℓ) {x : ℂ} (hx : ‖x‖ < 1)
    {c : ℝ} (hc : 0 ≤ c) (hcx : x ^ h = (c : ℂ)) :
    seriesFactor h ℓ x * localRatio h ℓ x = 1 := by
  have hx' : x.re < 1 := (Complex.re_le_norm _).trans_lt hx
  have hpow : (x ^ (ℓ - h)).re < 1 := (Complex.re_le_norm _).trans_lt (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by omega))
  have hxl : x ^ ℓ = (c : ℂ) * x ^ (ℓ - h) := by rw [← hcx, ← pow_add]; congr 1; omega
  have hden : 1 - x + x ^ h - x ^ ℓ ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    rw [hxl, hcx] at this
    simp at this
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hpow.le)]
  rw [localRatio, ← mul_div_assoc, div_eq_one_iff_eq hden, seriesFactor, add_mul,
    geom_sum_Ico_mul_neg x hlt.le]
  ring

private lemma eval_numerator {h ℓ d : ℕ} (u : ℂ) :
    (numerator h ℓ (X ^ d : ℂ[X])).eval u = numerator h ℓ (u ^ d) := by
  simp [numerator, seriesFactor, eval_finsetSum]

private lemma product_limit (p₀ : PrimePoly F) {h ℓ : ℕ} (hh : 0 < h) (hlt : h < ℓ)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (hconv : (Fintype.card F : ℝ) * R ^ (h + 1) < 1)
    {u : ℂ} (hu : ‖u‖ < 1) (huR : ‖u‖ ≤ R) {v : ℝ} (hv : 0 ≤ v) (huv : u ^ h = (v : ℂ)) :
    Tendsto (fun s : Finset (PrimePoly F) => (∏ p ∈ s, correction p₀ h ℓ p).eval u)
      atTop (𝓝 (hFullFreeEulerH F h ℓ u * localRatio h ℓ (u ^ deg p₀))) := by
  classical
  let A (p : PrimePoly F) := numerator h ℓ (u ^ deg p)
  have hx (p : PrimePoly F) : ‖u ^ deg p‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu p.property.2.natDegree_pos.ne'
  have he (p : PrimePoly F) := numerator_formula hlt
    (show u ^ deg p ≠ 1 by intro e; simpa [e] using hx p)
  have hA : Multipliable A := by
    have hs : Summable fun p : PrimePoly F => ‖A p - 1‖ := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (f := fun p => 2 * (ℓ : ℝ) * (R ^ (h + 1)) ^ deg p)
      · intro p
        have hb := major_residual hh hlt (deg p) hR hR'
          (evalRingHom u).toAddMonoidHom 1 zero_le_one (fun k => by
            simpa using pow_le_pow_left₀ (norm_nonneg u) huR k)
        simpa [A, eval_numerator] using hb
      · exact (degree_summable F (pow_nonneg hR _) hconv).mul_left _
    exact (multipliable_one_add_of_summable hs).congr fun p => by ring
  have hfull : HasProd A (hFullFreeEulerH F h ℓ u) := by
    convert hA.hasProd using 1
    exact tprod_congr fun p => (he p).symm
  let b := localRatio h ℓ (u ^ deg p₀)
  have lim := hfull.mul (hasProd_ite_eq p₀ b)
  have hfactor (p : PrimePoly F) :
      (correction p₀ h ℓ p).eval u = A p * (if p = p₀ then b else 1) := by
    by_cases e : p = p₀
    · subst p
      have hp : (u ^ deg p₀) ^ h = ((v ^ deg p₀ : ℝ) : ℂ) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, huv, Complex.ofReal_pow]
      have cancel := ratio_cancel hlt (hx p₀) (pow_nonneg hv _) hp
      simp only [correction, ↓reduceIte, eval_sub, eval_one, eval_pow, eval_X, A, numerator, b]
      rw [mul_assoc, cancel, mul_one]
    · simp [correction, e, A, eval_numerator]
  simp only [eval_prod, hfactor]
  simpa only [HasProd, SummationFilter.unconditional_filter, b] using lim

private lemma choose_radius {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) {h : ℕ} (hh : 0 < h) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (q ^ (1 / (h : ℝ)))⁻¹ ≤ R ∧ q * R ^ (h + 1) < 1 ∧
      ∀ n : ℕ, R⁻¹ ^ n ≤ q ^ ((n : ℝ) / (h + 1) + ε * n) := by
  let a := min (1 / (h : ℝ)) (1 / ((h : ℝ) + 1) + ε)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha : 1 / ((h : ℝ) + 1) < a :=
    lt_min ((one_div_lt_one_div_of_lt hh' (by linarith))) (by linarith)
  have ha₀ : 0 < a := (by positivity : 0 < 1 / ((h : ℝ) + 1)).trans ha
  have hq₀ := zero_lt_one.trans hq
  have hqa := Real.rpow_pos_of_pos hq₀ a
  refine ⟨(q ^ a)⁻¹, inv_pos.mpr hqa, inv_le_one_of_one_le₀
    (Real.one_le_rpow hq.le ha₀.le), ?_, ?_, ?_⟩
  · exact (inv_le_inv₀ (Real.rpow_pos_of_pos hq₀ _) hqa).mpr
      (Real.rpow_le_rpow_of_exponent_le hq.le (min_le_left ..))
  · rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hqa _),
      ← Real.rpow_mul_natCast hq₀.le]
    conv_lhs => rw [← Real.rpow_one q]
    apply Real.rpow_lt_rpow_of_exponent_lt hq
    push_cast
    exact (div_lt_iff₀ (by positivity)).mp ha
  · intro n
    rw [inv_inv, ← Real.rpow_mul_natCast hq₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (h : ℝ))
      (1 / ((h : ℝ) + 1) + ε)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    dsimp [a]
    convert this using 1
    ring

end

open scoped Topology in
/-- **Counting $h$-full, $\ell$-free polynomials coprime to an irreducible.** Let $F$ be a finite
field with $q$ elements, let $h$ and $\ell$ be natural numbers with $0 < h < \ell$, let
$\xi \in \mathbb{C}$ be a primitive $h$-th root of unity, let $P_0$ be a monic irreducible
polynomial over $F$ and let $\varepsilon > 0$. A monic polynomial $f$ over $F$ is $h$-full if
$P^h \mid f$ for every monic irreducible $P$ dividing $f$, and $\ell$-free if $P^\ell \nmid f$ for
every monic irreducible $P$. Write $r_j = q^{1/h} \xi^j$ with $q^{1/h}$ the positive real root,
$y_j = r_j^{-\deg P_0}$, and let $H(u)$ be the product over all monic irreducible $P$ over $F$ of
$1 + (x^{h+1} - x^\ell - x^{2h} + x^{h+\ell})/(1 - x)$, where $x = u^{\deg P}$. Then there is a
constant $C$ (which may depend on $P_0$) such that for every $n \ge \ell$ the number $N$ of monic
polynomials of degree $n$ over $F$ that are $h$-full, $\ell$-free and coprime to $P_0$ satisfies
$$\Bigl| N - \frac{q^{n/h}}{h} \sum_{j=0}^{h-1} \xi^{jn} H(r_j^{-1})
\frac{1 - y_j}{1 - y_j + y_j^h - y_j^\ell} \Bigr| \le C q^{n/(h+1) + \varepsilon n}.$$

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 5, Equation (52) (`integers-2025-A9-lem-5`). -/
public theorem card_hFull_hFree_coprime_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h ℓ : ℕ) (hh : 0 < h) (hhℓ : h < ℓ)
    (ξ : ℂ) (hξ : IsPrimitiveRoot ξ h) (P₀ : Polynomial F) (hP₀ : P₀ ∈ monicIrreducible F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ℓ ≤ n →
      ‖((((fixedDegreeMonic F n).filter fun f =>
            f ∈ hFull F h ∧ f ∈ hFree F ℓ ∧ IsCoprime f P₀).card : ℂ)) -
          (((Fintype.card F : ℝ) ^ ((n : ℝ) / h) / h : ℝ) : ℂ) *
            ∑ j ∈ Finset.range h, ξ ^ (j * n) * hFullFreeEulerH F h ℓ (hFullRoot F h ξ j)⁻¹ *
              ((1 - (hFullRoot F h ξ j)⁻¹ ^ P₀.natDegree) /
                (1 - (hFullRoot F h ξ j)⁻¹ ^ P₀.natDegree +
                  ((hFullRoot F h ξ j)⁻¹ ^ P₀.natDegree) ^ h -
                  ((hFullRoot F h ξ j)⁻¹ ^ P₀.natDegree) ^ ℓ))‖ ≤
        C * (Fintype.card F : ℝ) ^ ((n : ℝ) / (h + 1) + ε * n)
    := by
  classical
  let q : ℝ := Fintype.card F
  let r := q ^ (1 / (h : ℝ))
  let z (j : ℕ) : ℂ := (r : ℂ) * ξ ^ j
  let p₀ : PrimePoly F := ⟨P₀, hP₀⟩
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ := zero_lt_one.trans hq
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hr : 1 < r := Real.one_lt_rpow hq (by positivity)
  have hr₀ := zero_lt_one.trans hr
  have hrq : r ^ h = q := by
    simpa [r, one_div] using Real.rpow_inv_natCast_pow hq₀.le hh.ne'
  obtain ⟨R, hR, hR', hrR, hconv, herror⟩ := choose_radius hq hε hh
  obtain ⟨B, hB, hmajor⟩ := uniform_major p₀ hh hhℓ hR.le hR' hconv
  refine ⟨B, fun n _ => ?_⟩
  let count : ℂ := ((fixedDegreeMonic F n).filter fun f =>
    f ∈ hFull F h ∧ f ∈ hFree F ℓ ∧ IsCoprime f P₀).card
  let values (j : ℕ) := hFullFreeEulerH F h ℓ (z j)⁻¹ * localRatio h ℓ ((z j)⁻¹ ^ deg p₀)
  have hlim (j : ℕ) : Tendsto
      (fun s : Finset (PrimePoly F) => (∏ p ∈ s, correction p₀ h ℓ p).eval (z j)⁻¹)
      atTop (𝓝 (values j)) := by
    have hnorm : ‖(z j)⁻¹‖ = r⁻¹ := by
      simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
        Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one hh.ne']
    apply product_limit p₀ hh hhℓ hR.le hR' hconv
      (hnorm.trans_lt (inv_lt_one_of_one_lt₀ hr)) (hnorm.le.trans hrR)
      (v := (r ^ h)⁻¹) (by positivity)
    simp only [z, inv_pow, mul_pow, ← pow_mul ξ j h, Nat.mul_comm j h, pow_mul ξ h j,
      hξ.pow_eq_one, one_pow, mul_one, Complex.ofReal_inv, Complex.ofReal_pow]
  have lim : Tendsto (fun s => average h n z (∏ p ∈ s, correction p₀ h ℓ p))
      atTop (𝓝 ((h : ℂ)⁻¹ * ∑ j ∈ Finset.range h, z j ^ n * values j)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hlim j))
  have bound : ‖count - (h : ℂ)⁻¹ * ∑ j ∈ Finset.range h, z j ^ n * values j‖ ≤ B * R⁻¹ ^ n := by
    apply le_of_tendsto (tendsto_const_nhds.sub lim).norm
    filter_upwards [eventually_contains F n] with s hs
    exact finite_estimate p₀ hh hhℓ hξ hr₀ hrR hrq n s hs (hmajor s)
  have hrn : r ^ n = q ^ ((n : ℝ) / h) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hq₀.le]
    congr 1
    ring
  have he : (h : ℂ)⁻¹ * ∑ j ∈ Finset.range h, z j ^ n * values j =
      (((q ^ ((n : ℝ) / h) / h : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range h, ξ ^ (j * n) * hFullFreeEulerH F h ℓ (z j)⁻¹ *
          localRatio h ℓ ((z j)⁻¹ ^ deg p₀) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    simp only [z, mul_pow, ← pow_mul, values, ← Complex.ofReal_pow, hrn, div_eq_mul_inv,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (herror n) hB)

end

end MetaMathlibExt
