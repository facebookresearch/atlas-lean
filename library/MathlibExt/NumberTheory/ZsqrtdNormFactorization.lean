/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Norm factorization and norm-fiber counts in `ℤ√d`

For `d < 0` with `ℤ√d` a unique factorization domain (for example `ℤ[i]` and `ℤ[√-2]`):
primes have prime-power norm, an element whose norm is a product of coprime factors
splits accordingly (`Zsqrtd.exists_factor_of_coprime`), and the number of elements of a
given norm is multiplicative up to the number of units (`Zsqrtd.card_mul_of_coprime`).
These are the ring-independent steps of the two-square and `x^2 + 2y^2` representation
counts in `MathlibExt.NumberTheory.JacobiTwoSquareCount` and
`MathlibExt.NumberTheory.X2Y2Count`.
-/

namespace Zsqrtd

@[expose] public section

variable {d : ℤ}

/-- **Elements of $\mathbb{Z}[\sqrt{d}]$ of prime norm are prime.** Let $d$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of formal expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$
and $\sqrt{d}^2 = d$ is a unique factorization domain, with norm
$N(a + b\sqrt{d}) = a^2 - db^2$. If $\pi \in \mathbb{Z}[\sqrt{d}]$ and $|N(\pi)|$ is a prime
number, then $\pi$ is prime in $\mathbb{Z}[\sqrt{d}]$. -/
public theorem prime_of_natAbs_norm_prime [UniqueFactorizationMonoid (ℤ√d)]
    {π : ℤ√d} (h : (Zsqrtd.norm π).natAbs.Prime) : Prime π := by
  have hne : π ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [Zsqrtd.norm_zero, Int.natAbs_zero])
  have hnu : ¬ IsUnit π := by
    rw [← Zsqrtd.norm_eq_one_iff]
    exact h.ne_one
  apply Irreducible.prime
  refine ⟨hnu, fun a b hab => ?_⟩
  have hmn : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs
      = (Zsqrtd.norm π).natAbs := by
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
  rcases h.eq_one_or_self_of_dvd _ ⟨_, hmn.symm⟩ with ha | ha
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
  · refine Or.inr (Zsqrtd.norm_eq_one_iff.mp ?_)
    have hcancel : (Zsqrtd.norm π).natAbs * (Zsqrtd.norm b).natAbs
        = (Zsqrtd.norm π).natAbs * 1 := by
      rw [ha] at hmn
      rw [mul_one]
      exact hmn
    exact mul_left_cancel₀ h.ne_zero hcancel

/-- **The norm respects divisibility in $\mathbb{Z}[\sqrt{d}]$.** Let $d$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of formal
expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ and $\sqrt{d}^2 = d$. If $x$ divides $y$ in
$\mathbb{Z}[\sqrt{d}]$, then $|N(x)|$ divides $|N(y)|$. -/
public theorem natAbs_norm_dvd_of_dvd {a b : ℤ√d} (h : a ∣ b) :
    (Zsqrtd.norm a).natAbs ∣ (Zsqrtd.norm b).natAbs := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- **Only zero has norm zero in $\mathbb{Z}[\sqrt d]$ for $d < 0$.** Let $d < 0$ be an integer and
let $N(a + b\sqrt d) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt d]$ of elements
$a + b\sqrt d$ ($a, b \in \mathbb{Z}$). If $\alpha \in \mathbb{Z}[\sqrt d]$ satisfies
$|N(\alpha)| = 0$, then $\alpha = 0$. -/
public theorem eq_zero_of_norm_natAbs_eq_zero (hd : d < 0) {x : ℤ√d}
    (h : (Zsqrtd.norm x).natAbs = 0) : x = 0 :=
  (Zsqrtd.norm_eq_zero_iff hd x).mp (Int.natAbs_eq_zero.mp h)

/-- An element whose absolute norm is a nonzero natural number is nonzero. -/
private lemma ne_zero_of_natAbs_norm {α : ℤ√d} {n : ℕ} (hα : α.norm.natAbs = n)
    (hn : n ≠ 0) : α ≠ 0 := by
  rintro rfl
  exact hn (by simpa using hα.symm)

/-- **Cancelling a factor of coprime norm.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Let $u$ and $v$ be coprime natural
numbers with $u \ne 0$. If $\beta, \beta_0, \gamma \in \mathbb{Z}[\sqrt d]$ satisfy
$|N(\beta)| \mid u$, $|N(\gamma)| = v$ and $\beta \mid \beta_0\gamma$, then $\beta \mid \beta_0$. -/
public theorem dvd_of_coprime_norms [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) :
    ∀ (m : ℕ) (β' : ℤ√d),
      (Zsqrtd.norm β').natAbs = m → m ∣ u →
      ∀ (β₀' γ₀ : ℤ√d), (Zsqrtd.norm γ₀).natAbs = v →
        β' ∣ β₀' * γ₀ → β' ∣ β₀' := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ihm β' hm hmu β₀' γ₀ hγ₀ hdvd
  by_cases hu' : IsUnit β'
  · exact hu'.dvd
  · have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hmu
      exact hu hmu
    have hβ0 : β' ≠ 0 := ne_zero_of_natAbs_norm hm hm0
    obtain ⟨ϖ, hϖirr, hϖβ⟩ :=
      WfDvdMonoid.exists_irreducible_factor hu' hβ0
    have hϖprime : Prime ϖ :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖirr
    have hϖ0 : ϖ ≠ 0 := hϖprime.ne_zero
    have hϖdvd : ϖ ∣ β₀' * γ₀ := dvd_trans hϖβ hdvd
    rcases hϖprime.dvd_mul.mp hϖdvd with h | h
    · obtain ⟨c, rfl⟩ := hϖβ
      obtain ⟨δ, rfl⟩ := h
      have hcd : c ∣ δ * γ₀ := by
        have h2 := hdvd
        rw [show (ϖ * δ) * γ₀ = ϖ * (δ * γ₀) from by ring] at h2
        exact (mul_dvd_mul_iff_left hϖ0).mp h2
      have hnorm :
          (Zsqrtd.norm ϖ).natAbs * (Zsqrtd.norm c).natAbs = m := by
        have h3 := hm
        rw [Zsqrtd.norm_mul, Int.natAbs_mul] at h3
        exact h3
      have hϖn0 : (Zsqrtd.norm ϖ).natAbs ≠ 0 :=
        fun hz => hϖ0 (eq_zero_of_norm_natAbs_eq_zero hd hz)
      have hϖn1 : (Zsqrtd.norm ϖ).natAbs ≠ 1 :=
        fun h1 => hϖprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
      have h2 : 2 ≤ (Zsqrtd.norm ϖ).natAbs := by omega
      have hclt : (Zsqrtd.norm c).natAbs < m := by
        have hle : (Zsqrtd.norm c).natAbs * 2 ≤ m := by
          calc (Zsqrtd.norm c).natAbs * 2
              ≤ (Zsqrtd.norm c).natAbs * (Zsqrtd.norm ϖ).natAbs := by
                gcongr
            _ = m := by rw [mul_comm]; exact hnorm
        omega
      have hcm : (Zsqrtd.norm c).natAbs ∣ u := by
        apply dvd_trans _ hmu
        exact ⟨_, by rw [mul_comm]; exact hnorm.symm⟩
      have hcdvd := ihm _ hclt c rfl hcm δ γ₀ hγ₀ hcd
      exact mul_dvd_mul_left _ hcdvd
    · exfalso
      have h1 : (Zsqrtd.norm ϖ).natAbs ∣ u := by
        have h10 := natAbs_norm_dvd_of_dvd hϖβ
        rw [hm] at h10
        exact dvd_trans h10 hmu
      have h2 : (Zsqrtd.norm ϖ).natAbs ∣ v := by
        have h20 := natAbs_norm_dvd_of_dvd h
        rw [hγ₀] at h20
        exact h20
      have h3 : (Zsqrtd.norm ϖ).natAbs ∣ 1 := by
        have hg := huv.gcd_eq_one
        have hd := Nat.dvd_gcd h1 h2
        rwa [hg] at hd
      have h4 : (Zsqrtd.norm ϖ).natAbs = 1 := Nat.dvd_one.mp h3
      exact hϖprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h4)

/-- For `d ≤ 0`, each element divides its absolute norm cast back into the ring. -/
private lemma dvd_natAbs_norm (hd : d ≤ 0) (α : ℤ√d) : α ∣ (α.norm.natAbs : ℤ√d) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (norm_nonneg hd α), norm_eq_mul_conj]
  exact dvd_mul_right _ _

/-- **Primes of $\mathbb{Z}[\sqrt{d}]$ have prime-power norm.** Let $d < 0$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of numbers
$a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$. For every prime $\varpi$ of $\mathbb{Z}[\sqrt{d}]$
there are a prime number $\ell$ and a natural number $s \ne 0$ such that $|N(\varpi)| = \ell^s$
and $\varpi$ divides $\ell$ in $\mathbb{Z}[\sqrt{d}]$. -/
public theorem prime_pow_norm_of_prime (hd : d < 0) {ϖ : ℤ√d} (hprime : Prime ϖ) :
    ∃ ℓ s : ℕ, ℓ.Prime ∧ s ≠ 0 ∧ (Zsqrtd.norm ϖ).natAbs = ℓ ^ s ∧
      ϖ ∣ (ℓ : ℤ√d) := by
  have hϖ0 : ϖ ≠ 0 := hprime.ne_zero
  have hn0 : (Zsqrtd.norm ϖ).natAbs ≠ 0 :=
    fun hz => hϖ0 (eq_zero_of_norm_natAbs_eq_zero hd hz)
  have hn1 : (Zsqrtd.norm ϖ).natAbs ≠ 1 :=
    fun h1 => hprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
  have hϖdvd := dvd_natAbs_norm hd.le ϖ
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hcast : (((Zsqrtd.norm ϖ).natAbs : ℕ) : ℤ√d)
      = ∏ ℓ ∈ (Zsqrtd.norm ϖ).natAbs.factorization.support,
        ((ℓ : ℤ√d) ^ ((Zsqrtd.norm ϖ).natAbs.factorization ℓ)) := by
    conv_lhs => rw [← hfac]
    simp only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  rw [hcast] at hϖdvd
  obtain ⟨ℓ, hℓmem, hℓdvd⟩ := (hprime.dvd_finsetProd_iff _).mp hϖdvd
  have hℓprime : ℓ.Prime := by
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hℓmem
    exact hℓmem.1
  have hℓdvd1 : ϖ ∣ (ℓ : ℤ√d) := hprime.dvd_of_dvd_pow hℓdvd
  have hnorm : (Zsqrtd.norm ϖ).natAbs ∣ ℓ ^ 2 := by
    have h := natAbs_norm_dvd_of_dvd hℓdvd1
    rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast,
      ← pow_two] at h
    exact h
  obtain ⟨s, hs2, hseq⟩ := (Nat.dvd_prime_pow hℓprime).mp hnorm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hseq
    exact hn1 hseq
  exact ⟨ℓ, s, hℓprime, hs0, hseq, hℓdvd1⟩

/-- If `u` and `v` are coprime and each absolute norm in `s` divides `u`, then the
absolute norm of the product is coprime to `v`. -/
private lemma coprime_norm_prod {u v : ℕ} (huv : Nat.Coprime u v) {s : Multiset (ℤ√d)}
    (hs : ∀ a ∈ s, a.norm.natAbs ∣ u) : Nat.Coprime s.prod.norm.natAbs v := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Int.natAbs_mul]
    exact (huv.coprime_dvd_left (hs a (Multiset.mem_cons_self _ _))).mul_left
      (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))

/-- **Splitting an element along coprime norms.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Let $u$ and $v$ be coprime nonzero
natural numbers. Every $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = uv$ factors as
$\alpha = \beta\gamma$ with $|N(\beta)| = u$ and $|N(\gamma)| = v$. -/
public theorem exists_factor_of_coprime [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (α : ℤ√d)
    (hα : (Zsqrtd.norm α).natAbs = u * v) :
    ∃ β γ : ℤ√d, β * γ = α ∧ (Zsqrtd.norm β).natAbs = u ∧
      (Zsqrtd.norm γ).natAbs = v := by
  classical
  have hα0 := ne_zero_of_natAbs_norm hα (mul_ne_zero hu hv)
  obtain ⟨f, hirr, hassoc⟩ := WfDvdMonoid.exists_factors α hα0
  have hprod_norm : f.prod.norm.natAbs = u * v := by
    rw [norm_eq_of_associated hd.le hassoc, hα]
  have hside : ∀ ϖ ∈ f, ϖ.norm.natAbs ∣ u ∨ ϖ.norm.natAbs ∣ v := by
    intro ϖ hϖ
    obtain ⟨ℓ, s, hℓ, -, hseq, -⟩ := prime_pow_norm_of_prime hd (hirr ϖ hϖ).prime
    have hdvd := natAbs_norm_dvd_of_dvd (Multiset.dvd_prod hϖ)
    rw [hprod_norm, hseq] at hdvd
    rw [hseq]
    by_cases h : ℓ ∣ u
    · exact Or.inl (((huv.coprime_dvd_left h).pow_left s).dvd_of_dvd_mul_right hdvd)
    · exact Or.inr (hℓ.prime.pow_dvd_of_dvd_mul_left s h hdvd)
  set p : ℤ√d → Prop := fun ϖ => (Zsqrtd.norm ϖ).natAbs ∣ u with hp
  set g₁ := f.filter p with hg₁
  set g₂ := f.filter (fun a => ¬ p a) with hg₂
  have hprod : g₁.prod * g₂.prod = f.prod :=
    Multiset.prod_filter_mul_prod_filter_not p
  have hcop₁ : Nat.Coprime g₁.prod.norm.natAbs v :=
    coprime_norm_prod huv fun _ h => (Multiset.mem_filter.mp h).2
  have hcop₂ : Nat.Coprime g₂.prod.norm.natAbs u := by
    apply coprime_norm_prod huv.symm
    intro ϖ hϖ
    obtain ⟨hmem, hnot⟩ := Multiset.mem_filter.mp hϖ
    exact (hside ϖ hmem).resolve_left hnot
  have hAB : g₁.prod.norm.natAbs * g₂.prod.norm.natAbs = u * v := by
    rw [← Int.natAbs_mul, ← norm_mul, hprod, hprod_norm]
  have hA : g₁.prod.norm.natAbs = u := by
    apply Nat.dvd_antisymm
    · apply hcop₁.dvd_of_dvd_mul_right
      rw [← hAB]
      exact dvd_mul_right _ _
    · apply hcop₂.symm.dvd_of_dvd_mul_right
      rw [hAB]
      exact dvd_mul_right _ _
  rw [hA] at hAB
  obtain ⟨w, hw⟩ := hassoc
  refine ⟨g₁.prod, g₂.prod * (w : ℤ√d), ?_, hA, ?_⟩
  · rw [← mul_assoc, hprod, hw]
  · rw [norm_mul, Int.natAbs_mul, norm_eq_one_iff.mpr w.isUnit, mul_one]
    exact mul_left_cancel₀ hu hAB

/-- Multiplication by a unit preserves an element's given absolute norm. -/
private lemma natAbs_norm_unit_mul {u α : ℤ√d} (hu : IsUnit u) {n : ℕ}
    (hα : α.norm.natAbs = n) : (u * α).norm.natAbs = n := by
  rw [norm_mul, Int.natAbs_mul, norm_eq_one_iff.mpr hu, one_mul, hα]

/-- **Counting a norm class generated by one element.** Let $d$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of formal sums $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is an integral domain
with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for each
$m \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = m$ is finite. Let
$n \in \mathbb{N}$ and let $s \ne 0$ satisfy $|N(s)| = n$. If every $\alpha$ with $|N(\alpha)| = n$
equals $us$ for some unit $u$, then exactly $k$ elements $\alpha$ satisfy $|N(\alpha)| = n$. -/
public theorem card_repr_of_shape [IsDomain (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {n : ℕ} (s : ℤ√d)
    (hs : (Zsqrtd.norm s).natAbs = n) (hs0 : s ≠ 0)
    (hclass : ∀ α : ℤ√d, (Zsqrtd.norm α).natAbs = n →
      ∃ u : ℤ√d, IsUnit u ∧ α = u * s) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = n} = k := by
  have hnorm : ∀ i : Fin k, (Zsqrtd.norm (unitVal i * s)).natAbs = n :=
    fun i => natAbs_norm_unit_mul (IsUnit.of_mul_eq_one _ (hinv i)) hs
  have hbij : Function.Bijective (fun i : Fin k =>
      (⟨unitVal i * s, hnorm i⟩ :
        {α : ℤ√d // (Zsqrtd.norm α).natAbs = n})) := by
    constructor
    · intro i j hij
      have h : unitVal i * s = unitVal j * s := congrArg Subtype.val hij
      have h2 : unitVal i = unitVal j := mul_right_cancel₀ hs0 h
      exact hinj h2
    · rintro ⟨α, hα⟩
      obtain ⟨u, hu, rfl⟩ := hclass α hα
      obtain ⟨i, rfl⟩ := hcomplete u hu
      exact ⟨i, rfl⟩
  have h := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at h
  exact h.symm

/-- **Norm counts are multiplicative up to units.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $u$ and $v$ are coprime nonzero natural numbers, then
$r(u)\,r(v) = k\,r(uv)$. -/
public theorem card_mul_of_coprime [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} *
      Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = v}
      = k * Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v} := by
  classical
  have hφ : ∀ p : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v},
      (Zsqrtd.norm (p.1.1 * p.2.1)).natAbs = u * v := by
    intro p
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, p.1.2, p.2.2]
  set φ : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} →
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v} :=
    fun p => ⟨p.1.1 * p.2.1, hφ p⟩ with hφdef
  have hfib : ∀ y : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v},
      Fintype.card {x : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
        {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} // φ x = y} = k := by
    intro y
    obtain ⟨α, hα⟩ := y
    obtain ⟨β₀, γ₀, hmul, hβ₀, hγ₀⟩ :=
      exists_factor_of_coprime hd huv hu hv α hα
    have hβ00 := ne_zero_of_natAbs_norm hβ₀ hu
    have hN1 : ∀ i : Fin k, (unitVal i * β₀).norm.natAbs = u :=
      fun i => natAbs_norm_unit_mul (IsUnit.of_mul_eq_one _ (hinv i)) hβ₀
    have hN2 : ∀ i : Fin k, (unitValInv i * γ₀).norm.natAbs = v :=
      fun i => natAbs_norm_unit_mul (IsUnit.of_mul_eq_one_right _ (hinv i)) hγ₀
    have hmem : ∀ i : Fin k, φ (⟨unitVal i * β₀, hN1 i⟩,
        ⟨unitValInv i * γ₀, hN2 i⟩) = ⟨α, hα⟩ := by
      intro i
      apply Subtype.ext
      change (unitVal i * β₀) * (unitValInv i * γ₀) = α
      rw [← hmul, mul_mul_mul_comm, hinv, one_mul]
    have hbij : Function.Bijective (fun i : Fin k =>
        (⟨((⟨unitVal i * β₀, hN1 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = u}),
          (⟨unitValInv i * γ₀, hN2 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})), hmem i⟩ :
          {x : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
            {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} //
            φ x = ⟨α, hα⟩})) := by
      constructor
      · intro i j hij
        have h : unitVal i * β₀ = unitVal j * β₀ :=
          congrArg (fun x => (x.1.1).1) hij
        have h2 : unitVal i = unitVal j := mul_right_cancel₀ hβ00 h
        exact hinj h2
      · rintro ⟨⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩, hmem'⟩
        have heq : β * γ = α := congrArg Subtype.val hmem'
        have hdvd : β ∣ β₀ * γ₀ := ⟨γ, by rw [hmul, heq]⟩
        have hβdvd := dvd_of_coprime_norms hd huv hu _ β hβ (dvd_refl u) β₀ γ₀
          hγ₀ hdvd
        obtain ⟨w, hw⟩ := hβdvd
        have hw1 : (Zsqrtd.norm w).natAbs = 1 := by
          have h := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
          rw [hβ₀, Zsqrtd.norm_mul, Int.natAbs_mul, hβ] at h
          have h2 : u * (Zsqrtd.norm w).natAbs = u * 1 := by
            rw [mul_one]
            exact h.symm
          exact mul_left_cancel₀ hu h2
        have hwu : IsUnit w := Zsqrtd.norm_eq_one_iff.mp hw1
        obtain ⟨η, rfl⟩ := hwu
        have hβeq : β = β₀ * ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
          have h := congrArg (· * ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d)) hw
          rw [mul_assoc, Units.mul_inv, mul_one] at h
          exact h.symm
        have hγeq : γ = (η : ℤ√d) * γ₀ := by
          have hcan : ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) * γ = γ₀ := by
            apply mul_left_cancel₀ hβ00
            rw [← mul_assoc, ← hβeq, heq, hmul]
          have h2 := congrArg ((η : ℤ√d) * ·) hcan
          rwa [← mul_assoc, Units.mul_inv, one_mul] at h2
        obtain ⟨i, hi⟩ :=
          hcomplete ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) η⁻¹.isUnit
        have hinv : unitValInv i = (η : ℤ√d) := by
          have h1 : unitValInv i * unitVal i = 1 := by rw [mul_comm]; exact hinv i
          rw [hi] at h1
          have h2 := congrArg (· * (η : ℤ√d)) h1
          rwa [mul_assoc, Units.inv_mul, mul_one, one_mul] at h2
        refine ⟨i, ?_⟩
        apply Subtype.ext
        change ((⟨unitVal i * β₀, hN1 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = u}),
          (⟨unitValInv i * γ₀, hN2 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})) = (⟨β, hβ⟩, ⟨γ, hγ⟩)
        refine Prod.ext ?_ ?_ <;> apply Subtype.ext
        · change unitVal i * β₀ = β
          rw [hi, hβeq]
          ring
        · change unitValInv i * γ₀ = γ
          rw [hinv]
          exact hγeq.symm
    have h := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin] at h
    exact h.symm
  have h1 : Fintype.card ({α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})
      = ∑ _y : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v}, k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv φ), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro y _
    exact hfib y
  rw [Fintype.card_prod, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h1
  rw [mul_comm k _]
  exact h1

/-- **The norm of a power in $\mathbb{Z}[\sqrt{d}]$.** Let $d$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of formal
expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ and $\sqrt{d}^2 = d$. Then
$N(x^n) = N(x)^n$ for every $x \in \mathbb{Z}[\sqrt{d}]$ and every natural number $n$. -/
public theorem norm_pow (x : ℤ√d) (n : ℕ) : Zsqrtd.norm (x ^ n) = Zsqrtd.norm x ^ n :=
  map_pow Zsqrtd.normMonoidHom x n

/-- An element of absolute norm `p ^ e`, for a natural prime `p` and `e ≠ 0`, is a
nonzero nonunit. -/
private lemma nontrivial_of_norm_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    {α : ℤ√d} (hα : α.norm.natAbs = p ^ e) : α ≠ 0 ∧ ¬ IsUnit α := by
  refine ⟨ne_zero_of_natAbs_norm hα (pow_ne_zero _ hp.ne_zero), ?_⟩
  rw [← norm_eq_one_iff, hα]
  exact (Nat.one_lt_pow he hp.one_lt).ne'

/-- In a unique factorization monoid `ℤ√d` with `d ≤ 0`, a nonzero nonunit of absolute
norm `q ^ f` has a prime factor dividing the natural number `q` in the ring. -/
private lemma exists_prime_dvd_base [ufm : UniqueFactorizationMonoid (ℤ√d)]
    (hd : d ≤ 0) {q f : ℕ} {α : ℤ√d} (hα : α.norm.natAbs = q ^ f)
    (hαnu : ¬ IsUnit α) (hα0 : α ≠ 0) : ∃ ϖ : ℤ√d, Prime ϖ ∧ ϖ ∣ α ∧ ϖ ∣ (q : ℤ√d) := by
  obtain ⟨ϖ, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hαnu hα0
  have h := hdvd.trans (dvd_natAbs_norm hd α)
  rw [hα, Nat.cast_pow] at h
  exact ⟨ϖ, hirr.prime, hdvd, hirr.prime.dvd_of_dvd_pow h⟩

/-- If `π` has nonzero absolute norm `p` and `π * β` has absolute norm `p ^ (e + 1)`,
then `β` has absolute norm `p ^ e`. -/
private lemma norm_of_mul_pow_succ {π β : ℤ√d} {p e : ℕ} (hp : p ≠ 0)
    (hπ : π.norm.natAbs = p) (h : (π * β).norm.natAbs = p ^ (e + 1)) :
    β.norm.natAbs = p ^ e := by
  rw [norm_mul, Int.natAbs_mul, hπ, pow_succ'] at h
  exact mul_left_cancel₀ hp h

/-- **Elements whose norm is a power of a ramified two.** Let $d < 0$ be an integer such that the
ring $\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique
factorization domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Suppose
$2 = \varepsilon\rho^2$ for a unit $\varepsilon$ and a prime $\rho$ with $|N(\rho)| = 2$. Then for
every $e \in \mathbb{N}$, every $\alpha$ with $|N(\alpha)| = 2^e$ equals $u\rho^e$ for some unit
$u$. -/
public theorem exists_unit_mul_pow_of_norm_two_pow
    [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {ρ ε : ℤ√d} (hρ : Prime ρ) (hρnorm : (Zsqrtd.norm ρ).natAbs = 2)
    (hε : IsUnit ε) (htwo : (2 : ℤ√d) = ε * ρ ^ 2) (e : ℕ) (α : ℤ√d)
    (hα : (Zsqrtd.norm α).natAbs = 2 ^ e) :
    ∃ u : ℤ√d, IsUnit u ∧ α = u * ρ ^ e := by
  revert α hα
  induction e with
  | zero =>
    intro α hα
    refine ⟨α, Zsqrtd.norm_eq_one_iff.mp ?_, by simp⟩
    simpa using hα
  | succ e ih =>
    intro α hα
    obtain ⟨hα0, hαnu⟩ := nontrivial_of_norm_prime_pow Nat.prime_two (Nat.succ_ne_zero e) hα
    obtain ⟨ϖ, hprime, hdvd, htwo_dvd⟩ := exists_prime_dvd_base hd.le hα hαnu hα0
    rw [Nat.cast_ofNat, htwo, hε.dvd_mul_left] at htwo_dvd
    have hass := hprime.associated_of_dvd hρ (hprime.dvd_of_dvd_pow htwo_dvd)
    obtain ⟨β, rfl⟩ := hass.dvd'.trans hdvd
    obtain ⟨u, hu, rfl⟩ := ih β (norm_of_mul_pow_succ Nat.prime_two.ne_zero hρnorm hα)
    exact ⟨u, hu, by rw [pow_succ', mul_left_comm]⟩

/-- **Norm counts at powers of a ramified two.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $2 = \varepsilon\rho^2$ for a unit $\varepsilon$ and a
prime $\rho$ with $|N(\rho)| = 2$, then $r(2^e) = k$ for every $e \in \mathbb{N}$. -/
public theorem card_norm_two_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {ρ ε : ℤ√d} (hρ : Prime ρ)
    (hρnorm : (Zsqrtd.norm ρ).natAbs = 2) (hε : IsUnit ε) (htwo : (2 : ℤ√d) = ε * ρ ^ 2)
    (e : ℕ) : Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = 2 ^ e} = k :=
  card_repr_of_shape unitVal unitValInv hinv hinj hcomplete (ρ ^ e)
    (by rw [norm_pow, Int.natAbs_pow, hρnorm]) (pow_ne_zero e hρ.ne_zero)
    (exists_unit_mul_pow_of_norm_two_pow hd hρ hρnorm hε htwo e)

/-- **Peeling an inert prime off an element of norm $q^f$.** Let $d < 0$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a natural number
that is prime in $\mathbb{Z}[\sqrt{d}]$, let $f$ be a natural number, and let
$\alpha \in \mathbb{Z}[\sqrt{d}]$ be nonzero and not a unit with $|N(\alpha)| = q^f$. Then
$\alpha = wq\beta$ for some unit $w$ and some $\beta \in \mathbb{Z}[\sqrt{d}]$ with
$q^2 \cdot |N(\beta)| = q^f$. -/
public theorem inert_peel [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ}
    (hd : d < 0) (hqprime : Prime (q : ℤ√d))
    {f : ℕ} {α : ℤ√d} (hα : (Zsqrtd.norm α).natAbs = q ^ f)
    (hαnu : ¬ IsUnit α) (hα0 : α ≠ 0) :
    ∃ β : ℤ√d, ∃ w : (ℤ√d)ˣ, α = (w : ℤ√d) * (q : ℤ√d) * β ∧
      (q * q) * (Zsqrtd.norm β).natAbs = q ^ f := by
  obtain ⟨ϖ, hprime, hdvd, hq⟩ := exists_prime_dvd_base hd.le hα hαnu hα0
  obtain ⟨β, rfl⟩ := (hprime.associated_of_dvd hqprime hq).dvd'.trans hdvd
  refine ⟨β, 1, by simp, ?_⟩
  rwa [norm_mul, Int.natAbs_mul, norm_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hα

/-- For `q ≠ 0`, if `q * q` times the absolute norm of the remaining factor is
`q ^ (e + 2)`, that factor has absolute norm `q ^ e`. -/
private lemma norm_after_inert_peel {q e : ℕ} (hq : q ≠ 0) {β : ℤ√d}
    (h : (q * q) * β.norm.natAbs = q ^ (e + 2)) : β.norm.natAbs = q ^ e := by
  rw [pow_add, pow_two, mul_comm (q ^ e)] at h
  exact mul_left_cancel₀ (mul_ne_zero hq hq) h

/-- **Elements of norm $q^{2n}$ over an inert prime.** Let $d < 0$ be an integer such that the
ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a prime number that
is also prime in $\mathbb{Z}[\sqrt{d}]$. Then for every natural number $n$, every
$\alpha \in \mathbb{Z}[\sqrt{d}]$ with $|N(\alpha)| = q^{2n}$ is of the form $\alpha = uq^n$ for
some unit $u$. -/
public theorem inert_even [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ} [Fact q.Prime]
    (hd : d < 0) (hqprime : Prime (q : ℤ√d))
    (n : ℕ) (α : ℤ√d) (hα : (Zsqrtd.norm α).natAbs = q ^ (2 * n)) :
    ∃ u : ℤ√d, IsUnit u ∧ α = u * (q : ℤ√d) ^ n := by
  revert α hα
  induction n with
  | zero =>
    intro α hα
    refine ⟨α, Zsqrtd.norm_eq_one_iff.mp ?_, by simp⟩
    simpa using hα
  | succ n ih =>
    intro α hα
    have hq : q.Prime := Fact.out
    have hq0 : q ≠ 0 := hq.ne_zero
    obtain ⟨hα0, hαnu⟩ := nontrivial_of_norm_prime_pow hq (by omega) hα
    obtain ⟨β, w, hαeq, hnormβ⟩ := inert_peel hd hqprime hα hαnu hα0
    obtain ⟨u, hu, hβeq⟩ := ih β (norm_after_inert_peel hq0 hnormβ)
    refine ⟨(w : ℤ√d) * u, IsUnit.mul w.isUnit hu, ?_⟩
    rw [hαeq, hβeq, pow_succ']
    ring

/-- **No element has norm $q^{2n+1}$ over an inert prime.** Let $d < 0$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a prime number that
is also prime in $\mathbb{Z}[\sqrt{d}]$. Then for every natural number $n$, no
$\alpha \in \mathbb{Z}[\sqrt{d}]$ satisfies $|N(\alpha)| = q^{2n+1}$. -/
public theorem inert_odd [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ} [Fact q.Prime]
    (hd : d < 0) (hqprime : Prime (q : ℤ√d)) :
    ∀ (n : ℕ) (α : ℤ√d),
      (Zsqrtd.norm α).natAbs = q ^ (2 * n + 1) → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih α hα
  have hq : q.Prime := Fact.out
  have hq0 : q ≠ 0 := hq.ne_zero
  obtain ⟨hα0, hαnu⟩ := nontrivial_of_norm_prime_pow hq (Nat.succ_ne_zero _) hα
  obtain ⟨β, w, hαeq, hnormβ⟩ := inert_peel hd hqprime hα hαnu hα0
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hdvd : q * q ∣ q := by
      rw [show (2 : ℕ) * 0 + 1 = 1 from rfl] at hnormβ
      simp only [pow_one] at hnormβ
      exact ⟨_, hnormβ.symm⟩
    have hle : q * q ≤ q := Nat.le_of_dvd hq.pos hdvd
    have hq1 : q ≤ 1 := by
      have hle2 : q * q ≤ q * 1 := by rwa [mul_one]
      exact le_of_mul_le_mul_left hle2 hq.pos
    have hlt := hq.one_lt
    omega
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ih n' (by omega) β (norm_after_inert_peel hq0 hnormβ)

/-- **Norm counts at an inert prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $q$ is a prime number that is also a prime element of
$\mathbb{Z}[\sqrt d]$, then for every $f \in \mathbb{N}$ we have $r(q^f) = k$ when $f$ is even and
$r(q^f) = 0$ when $f$ is odd. -/
public theorem card_norm_inert_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {q f : ℕ} [Fact q.Prime]
    (hqprime : Prime (q : ℤ√d)) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = q ^ f} = if Even f then k else 0 := by
  have hq : q.Prime := Fact.out
  by_cases hf : Even f
  · obtain ⟨m, rfl⟩ := hf
    rw [ite_eq_left ⟨m, rfl⟩]
    have hqcast : (q : ℤ√d) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hpow0 : (q : ℤ√d) ^ m ≠ 0 := pow_ne_zero m hqcast
    refine card_repr_of_shape unitVal unitValInv hinv hinj hcomplete ((q : ℤ√d) ^ m) ?_ hpow0 ?_
    · rw [norm_pow, norm_natCast, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
        mul_pow, pow_add]
    · rw [← two_mul]
      exact inert_even hd hqprime m
  · rw [ite_eq_right hf]
    have hodd : Odd f := by
      rcases Nat.even_or_odd f with h | h
      · exact absurd h hf
      · exact h
    obtain ⟨t, rfl⟩ := hodd
    change Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = q ^ (2 * t + 1)}
      = 0
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨α, hα⟩ => inert_odd hd hqprime t α hα⟩

/-- **Elements of norm $p^e$ over a split prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$ and conjugation
$\overline{a + b\sqrt{d}} = a - b\sqrt{d}$. Let $p$ be a prime number and let $\pi$ be a prime of
$\mathbb{Z}[\sqrt{d}]$ with $N(\pi) = p$ and $p = \pi\bar{\pi}$ such that $\bar{\pi}$ is also
prime. Then for every natural number $e$, every $\alpha \in \mathbb{Z}[\sqrt{d}]$ with
$|N(\alpha)| = p^e$ is of the form $\alpha = u\pi^j\bar{\pi}^k$ for some unit $u$ and natural
numbers $j, k$ with $j + k = e$. -/
public theorem exists_unit_mul_split_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {p : ℕ} [Fact p.Prime]
    {π : ℤ√d} (hnorm : Zsqrtd.norm π = p) (hprime : Prime π)
    (hmul : (p : ℤ√d) = π * star π)
    (hπbar_prime : Prime (star π)) :
    ∀ (e' : ℕ) (α : ℤ√d),
      (Zsqrtd.norm α).natAbs = p ^ e' →
      ∃ u : ℤ√d,
        IsUnit u ∧ ∃ j k : ℕ, j + k = e' ∧ α = u * π ^ j * star π ^ k := by
  have hp : p.Prime := Fact.out
  intro e'
  induction e' with
  | zero =>
    intro α hα
    have hu : IsUnit α := Zsqrtd.norm_eq_one_iff.mp (by simpa using hα)
    exact ⟨α, hu, 0, 0, rfl, by simp⟩
  | succ e ih =>
    intro α hα
    obtain ⟨hα0, hαnu⟩ := nontrivial_of_norm_prime_pow hp (Nat.succ_ne_zero e) hα
    obtain ⟨ϖ, hϖ, hdvd, hp_dvd⟩ := exists_prime_dvd_base hd.le hα hαnu hα0
    rw [hmul] at hp_dvd
    have hπ : π.norm.natAbs = p := by rw [hnorm, Int.natAbs_natCast]
    rcases hϖ.dvd_or_dvd hp_dvd with h | h
    · obtain ⟨β, rfl⟩ := (hϖ.associated_of_dvd hprime h).dvd'.trans hdvd
      obtain ⟨u, hu, j, k, hjk, rfl⟩ := ih β (norm_of_mul_pow_succ hp.ne_zero hπ hα)
      refine ⟨u, hu, j + 1, k, by omega, ?_⟩
      ring
    · obtain ⟨β, rfl⟩ := (hϖ.associated_of_dvd hπbar_prime h).dvd'.trans hdvd
      have hbar : (star π).norm.natAbs = p := by rw [norm_conj, hπ]
      obtain ⟨u, hu, j, k, hjk, rfl⟩ := ih β (norm_of_mul_pow_succ hp.ne_zero hbar hα)
      refine ⟨u, hu, j, k + 1, by omega, ?_⟩
      ring

/-- In a domain `ℤ√d`, if the prime `π` does not divide its conjugate and `u` is a
unit, a power of `π` dividing `u * π ^ j * star π ^ k` has exponent at most `j`. -/
private lemma split_exponent_le [dom : IsDomain (ℤ√d)] {π u : ℤ√d} (hp : Prime π)
    (hndvd : ¬ π ∣ star π) (hu : IsUnit u) {i j k : ℕ}
    (h : π ^ i ∣ u * π ^ j * star π ^ k) : i ≤ j := by
  apply (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
  apply hu.dvd_mul_left.mp
  exact hp.pow_dvd_of_dvd_mul_right i (fun h' => hndvd (hp.dvd_of_dvd_pow h')) h

/-- **Norm counts at a split prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. Let $p$ be a prime number and $\pi \in \mathbb{Z}[\sqrt d]$
with $N(\pi) = p$ and $p = \pi\bar\pi$, where $\overline{a + b\sqrt d} = a - b\sqrt d$. If $\pi$
and $\bar\pi$ are prime and $\bar\pi$ is not associated to $\pi$, then $r(p^e) = k(e + 1)$ for
every $e \in \mathbb{N}$. -/
public theorem card_norm_split_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {p e : ℕ} [Fact p.Prime] {π : ℤ√d}
    (hnorm : Zsqrtd.norm π = p) (hprime : Prime π) (hmul : (p : ℤ√d) = π * star π)
    (hπbar_prime : Prime (star π)) (hnassoc : ¬ Associated (star π) π) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} = k * (e + 1) := by
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hπbar0 : star π ≠ 0 := hπbar_prime.ne_zero
  have hπ_ndvd_bar : ¬ π ∣ star π :=
    fun h => hnassoc (hprime.associated_of_dvd hπbar_prime h).symm
  have hexists := exists_unit_mul_split_pow hd hnorm hprime hmul hπbar_prime
  have huniq : ∀ (u u' : ℤ√d) (j j' : ℕ), IsUnit u → IsUnit u' →
      u * π ^ j * star π ^ (e - j) = u' * π ^ j' * star π ^ (e - j') →
      j = j' ∧ u = u' := by
    intro u u' j j' hu hu' heq
    have hjeq : j = j' := by
      apply le_antisymm
      · apply split_exponent_le hprime hπ_ndvd_bar hu' (k := e - j')
        rw [← heq]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · apply split_exponent_le hprime hπ_ndvd_bar hu (k := e - j)
        rw [heq]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    subst hjeq
    refine ⟨rfl, ?_⟩
    have hc0 : π ^ j * star π ^ (e - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hπbar0)
    apply mul_left_cancel₀ hc0
    linear_combination heq
  have hunit : ∀ i, IsUnit (unitVal i) := fun i => IsUnit.of_mul_eq_one _ (hinv i)
  have hφnorm : ∀ (i : Fin k) (j : Fin (e + 1)),
      (Zsqrtd.norm (unitVal i * π ^ (j : ℕ) * star π ^ (e - (j : ℕ)))).natAbs
        = p ^ e := by
    intro i j
    rw [mul_assoc]
    apply natAbs_norm_unit_mul (hunit i)
    rw [norm_mul, norm_pow, norm_pow, norm_conj, hnorm, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_pow, Int.natAbs_natCast, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)]
  let phi_map : Fin k × Fin (e + 1) →
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} := fun t =>
    ⟨unitVal t.1 * π ^ (t.2 : ℕ) * star π ^ (e - (t.2 : ℕ)), hφnorm t.1 t.2⟩
  have hbij : Function.Bijective phi_map := by
    constructor
    · intro t t' h
      have hval : unitVal t.1 * π ^ (t.2 : ℕ) * star π ^ (e - (t.2 : ℕ)) =
          unitVal t'.1 * π ^ (t'.2 : ℕ) * star π ^ (e - (t'.2 : ℕ)) :=
        congrArg Subtype.val h
      obtain ⟨hjeq, hueq⟩ := huniq _ _ _ _ (hunit t.1) (hunit t'.1) hval
      exact Prod.ext (hinj hueq) (Fin.ext hjeq)
    · rintro ⟨α, hα⟩
      obtain ⟨u, hu, j, k, hjk, hαeq⟩ := hexists e α hα
      obtain ⟨i, hiu⟩ := hcomplete u hu
      refine ⟨(i, ⟨j, by omega⟩), ?_⟩
      apply Subtype.ext
      change unitVal i * π ^ j * star π ^ (e - j) = α
      have hk : k = e - j := by omega
      rw [hiu, ← hk]
      exact hαeq.symm
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard.symm

/-- **Norm counts determined by prime powers.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. Let $D : \mathbb{N} \to \mathbb{Z}$ satisfy $D(1) = 1$ and
$D(mn) = D(m)\,D(n)$ for all coprime $m, n$. If $r(p^e) = k\,D(p^e)$ for every prime $p$ and every
$e \ge 1$, then $r(n) = k\,D(n)$ for every $n \ne 0$. -/
public theorem card_norm_eq_mul_of_prime_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {D : ℕ → ℤ} (hD1 : D 1 = 1)
    (hDmul : ∀ {m n : ℕ}, Nat.Coprime m n → D (m * n) = D m * D n)
    (hpp : ∀ {p e : ℕ}, p.Prime → 0 < e →
      (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} : ℤ) = k * D (p ^ e))
    {n : ℕ} (hn : n ≠ 0) :
    (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = n} : ℤ) = k * D n := by
  have h1 := card_repr_of_shape unitVal unitValInv hinv hinj hcomplete (1 : ℤ√d)
    (show (Zsqrtd.norm (1 : ℤ√d)).natAbs = 1 by simp) one_ne_zero
    (fun α hα => ⟨α, Zsqrtd.norm_eq_one_iff.mp hα, by simp⟩)
  have hk0 : (k : ℤ) ≠ 0 := by
    have hpos : 0 < Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = 1} :=
      Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [h1, hD1, mul_one]
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
  set e := n.factorization p with he
  have hepos : 0 < e := hpprime.factorization_pos_of_dvd hn hpdvd
  set m := p ^ e with hm
  obtain ⟨c, hc⟩ : m ∣ n := Nat.ordProj_dvd n p
  have hm0 : m ≠ 0 := pow_ne_zero _ hpprime.ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hn (by rw [hc, mul_zero])
  by_cases hc1 : c = 1
  · subst hc1
    rw [mul_one] at hc
    rw [hc]
    exact hpp hpprime hepos
  have hm1 : 1 < m := Nat.one_lt_pow hepos.ne' hpprime.one_lt
  have hcop : Nat.Coprime m c := by
    have hndvd : ¬ p ∣ c := by
      have h := Nat.not_dvd_ordCompl hpprime hn
      rwa [← he, ← hm, hc, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hm0)] at h
    exact (hpprime.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hm_lt : m < n := by
    rw [hc]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hm0) (by omega)
  have hc_lt : c < n := by
    rw [hc]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hc0) hm1
  have h := card_mul_of_coprime hd unitVal unitValInv hinv hinj hcomplete hcop hm0 hc0
  have hZ : (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = m} : ℤ) *
      Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = c}
      = k * Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = m * c} := by
    exact_mod_cast h
  rw [ih m hm_lt hm0, ih c hc_lt hc0] at hZ
  rw [hc, hDmul hcop]
  apply mul_left_cancel₀ hk0
  rw [← hZ]
  ring

end

end Zsqrtd
