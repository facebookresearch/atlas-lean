/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Joint Hasse jets of a random bounded-degree polynomial

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Construction 3.32 and Proposition 3.33, p. 72. Vadhan proves independence of ordinary
evaluation at distinct sites. Here sites may request several Hasse jet coefficients
simultaneously; the product-of-powers modulus, exact range and multiplicity counts are proved
here.
-/

open Polynomial Finset Module

namespace MathlibExt.InformationTheory.PolynomialJetSampling

variable {ι F : Type*} [Field F]

/-- **Jet table of a formal polynomial.** Over a field $F$, site $x_i$ with multiplicity
$m_i$ contributes the values of the Hasse derivatives of orders $0≤j<m_i$ at $x_i$.
Multiplicity zero contributes no entry. The polynomial-to-table map is linear.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, considers ordinary evaluations. Here positive derivative orders
record further local data without dividing by factorials. -/
@[expose] public noncomputable def jets (x : ι → F) (m : ι → ℕ) :
    F[X] →ₗ[F] ((i : ι) → Fin (m i) → F) where
  toFun f i j := (hasseDeriv j.val f).eval (x i)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- **Local Taylor congruence.** At $x$ in any field and for any natural $s$, two formal
polynomials give identical Hasse values in orders below $s$ exactly when $(X-x)^s$ divides
their difference. This is a vacuous condition for $s=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, counts ordinary roots. The higher-order congruence here uses
translation, also in small characteristic. -/
public theorem local_iff (x : F) (s : ℕ) (f g : F[X]) :
    (∀ j : Fin s, (hasseDeriv j.val f).eval x = (hasseDeriv j.val g).eval x) ↔
      (X - C x) ^ s ∣ f - g := by
  have h : (X ^ s : F[X]) ∣ taylor x (f - g) ↔ (X - C x) ^ s ∣ f - g := by
    constructor
    · intro hd; have ht := map_dvd (taylorEquiv x).symm hd
      change taylor (-x) (X ^ s) ∣ taylor (-x) (taylor x (f - g)) at ht
      simpa only [taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg, taylor_taylor, neg_add_cancel,
        taylor_zero] using ht
    · intro hd; have ht := map_dvd (taylorEquiv x) hd
      change taylor x ((X - C x) ^ s) ∣ taylor x (f - g) at ht
      simpa only [taylor_pow, taylor_X_sub_C] using ht
  rw [← h, X_pow_dvd_iff]
  simp only [map_sub, coeff_sub, taylor_coeff, sub_eq_zero]; exact Fin.forall_iff

variable [Fintype ι]

/-- **Simultaneous jet modulus.** For a finite family of sites over $F$, multiply the
monic linear factor at each site raised to its requested multiplicity. The empty product is one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, proves uniqueness by counting ordinary roots. This product
retains the higher-order vanishing requirements. -/
@[expose] public noncomputable def modulus (x : ι → F) (m : ι → ℕ) : F[X] :=
  ∏ i, (X - C (x i)) ^ m i

private theorem mod_monic (x : ι → F) (m : ι → ℕ) : (modulus x m).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (x i)).pow _

private theorem mod_degree (x : ι → F) (m : ι → ℕ) :
    (modulus x m).degree = (↑(∑ i, m i) : WithBot ℕ) := by
  rw [degree_eq_natDegree (mod_monic ..).ne_zero, modulus, natDegree_prod _ _
    (fun i _ ↦ ((monic_X_sub_C (x i)).pow (m i)).ne_zero)]
  simp [natDegree_pow]

/-- **Kernel congruence for distinct sites.** For injectively indexed sites in a field and
nonnegative multiplicities, two formal polynomials have the same table exactly when their
difference is divisible by the whole monic product. Distinctness is needed to multiply the
individual factors, not to define the table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, uses distinct points with unit multiplicity. Here coprimality
combines all the local Taylor congruences. -/
public theorem same_table_iff (x : ι → F) (hx : Function.Injective x) (m : ι → ℕ) (f g : F[X]) :
    jets x m f = jets x m g ↔ modulus x m ∣ f - g := by
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime (fun i _ j _ hne ↦ (pairwise_coprime_X_sub_C hx hne).pow)
    intro i _; exact (local_iff ..).mp (fun j ↦ congrFun (congrFun h i) j)
  · intro h; funext i; funext j; apply (local_iff (x i) (m i) f g).mpr _ j
    exact (dvd_prod_of_mem (fun k ↦ (X - C (x k)) ^ (m k)) (mem_univ i)).trans h

private noncomputable def restricted (x : ι → F) (m : ι → ℕ) (d : ℕ) :=
  (jets x m).comp (degreeLT F d).subtype

private theorem inj {x : ι → F} (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ)
    (hd : d ≤ ∑ i, m i) : Function.Injective (restricted x m d) := by
  intro f g he; apply Subtype.ext; apply sub_eq_zero.mp; by_contra hn
  have h := degree_le_of_dvd ((same_table_iff x hx m f g).mp he) hn
  rw [mod_degree] at h
  have hdeg := (degree_sub_le f.val g.val).trans_lt
     (max_lt (mem_degreeLT.mp f.2) (mem_degreeLT.mp g.2))
  exact (not_lt_of_ge h) (hdeg.trans_le (by exact_mod_cast hd))

/-- **Unique short representative for any target table.** Let $M$ be the sum of the
multiplicities of distinct sites in $F$. On formal polynomials of degree strictly below $M$,
the jet map is a linear equivalence onto *all* tables. Its inverse gives the canonical
interpolating polynomial, including zero for an empty table with $M=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, uses Lagrange interpolation for ordinary evaluations. The jet
equivalence here uses the kernel and equal dimensions. -/
public noncomputable def interpolate (x : ι → F) (hx : Function.Injective x) (m : ι → ℕ) :
    degreeLT F (∑ i, m i) ≃ₗ[F] ((i : ι) → Fin (m i) → F) := by
  let D := ∑ i, m i
  have he : finrank F (degreeLT F D) = finrank F ((i : ι) → Fin (m i) → F) := by
    rw [(degreeLTEquiv F D).finrank_eq, finrank_fin_fun, finrank_pi_fintype]; simp [D]
  exact LinearEquiv.ofBijective (restricted x m D) ⟨inj hx m D le_rfl,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (inj hx m D le_rfl)⟩

/-- **Forward coordinates of the interpolation equivalence.** Over a field, at distinct
sites and total multiplicity $M$, its forward map on a degree-below-$M$ polynomial is the
actual table of Hasse values. Thus applying the inverse to data specifies a representative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, treats the value table only. Here the equivalence is identified
with the actual simultaneous jet coordinates. -/
public theorem interp_apply (x : ι → F) (hx : Function.Injective x) (m : ι → ℕ)
    (p : degreeLT F (∑ i, m i)) : interpolate x hx m p = jets x m p := by
  unfold interpolate; rfl

/-- **Canonical remainder for prescribed jets.** For a finite family of distinct sites in a
field $F$, write $G$ for the product of the linear factors with their multiplicities. A
polynomial has a given table $t$ if and only if its remainder on division by the monic
polynomial $G$ is the unique interpolant of $t$ of degree below $M=\sum_i m_i$. For $M=0$ the
remainder is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, uses a unique ordinary-value interpolant. Here the
correspondence with a single remainder certifies all local jet data. -/
public theorem remainder_iff (x : ι → F) (hx : Function.Injective x) (m : ι → ℕ)
    (t : (i : ι) → Fin (m i) → F) (f : F[X]) :
    jets x m f = t ↔ f %ₘ modulus x m = ((interpolate x hx m).symm t).val := by
  let r := (interpolate x hx m).symm t
  have ht : jets x m r.val = t := (interpolate x hx m).apply_symm_apply t
  have hr : r.val %ₘ modulus x m = r.val := (modByMonic_eq_self_iff (mod_monic ..)).mpr
    (by rw [mod_degree]; exact mem_degreeLT.mp r.property)
  constructor
  · intro h
    exact (modByMonic_eq_of_dvd_sub (mod_monic ..)
      ((same_table_iff x hx m f r).mp (h.trans ht.symm))).trans hr
  · intro h; rw [← ht]; apply (same_table_iff x hx m f r.val).mpr
    rw [← modByMonic_eq_zero_iff_dvd (mod_monic ..), sub_modByMonic, hr, h]
    exact sub_self _

/-- **Jet map from sampled coefficients.** A seed of $d$ field symbols supplies the
coefficients in degrees $0$ through $d-1$ (the zero polynomial for $d=0$). Return all Hasse
values at the specified sites $x_i$ through orders $m_i-1$, omitting zero multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Construction 3.32, p. 72, samples coefficients for ordinary values at distinct sites.
This linear map samples entire truncated Taylor tables. -/
public noncomputable def sample (x : ι → F) (m : ι → ℕ) (d : ℕ) :=
  (restricted x m d).comp (degreeLTEquiv F d).symm.toLinearMap

omit [Fintype ι] in
/-- **Reading an entry from a sampled seed.** Over any field, interpret the $d$ seed symbols
as coefficients in ascending degree order. The entry of order $j<m_i$ at site $x_i$ is also
the coefficient of $X^j$ after translating the polynomial by $x_i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Construction 3.32, p. 72, identifies the seed with polynomial coefficients. Here Taylor
translation computes every jet entry. -/
public theorem sample_entry (x : ι → F) (m : ι → ℕ) (d : ℕ) (c : Fin d → F)
    (i : ι) (j : Fin (m i)) :
    sample x m d c i j = (taylor (x i) ((degreeLTEquiv F d).symm c).val).coeff j.val :=
  (taylor_coeff ..).symm

private theorem sample_inj {x : ι → F} (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ)
    (hd : d ≤ ∑ i, m i) : Function.Injective (sample x m d) :=
  (inj hx m d hd).comp (degreeLTEquiv F d).symm.injective

private theorem sample_onto {x : ι → F} (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ)
    (hd : ∑ i, m i ≤ d) : Function.Surjective (sample x m d) := by
  intro t; let r := (interpolate x hx m).symm t
  let p : degreeLT F d := ⟨r.val, degreeLT_mono hd r.property⟩
  refine ⟨degreeLTEquiv F d p, ?_⟩
  change jets x m (((degreeLTEquiv F d).symm ((degreeLTEquiv F d) p)).val) = _
  rw [LinearEquiv.symm_apply_apply]; exact (interpolate x hx m).apply_symm_apply t

/-- **Rank and compatibility without a sampling-size assumption.** Over a field $F$ at
finitely many distinct sites with total multiplicity $M$, the rank of the coefficient-to-jet
map is $\min(d,M)$. A target can occur exactly when its canonical interpolant has formal
degree below $d$; this includes the zero interpolant when $d=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, gives uniform ordinary samples at the threshold. The rank and
consistency test here covers arbitrary cutoffs. -/
public theorem rank_and_range (x : ι → F) (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ)
    (t : (i : ι) → Fin (m i) → F) :
    finrank F (sample x m d).range = min d (∑ i, m i) ∧
      ((∃ c, sample x m d c = t) ↔ ((interpolate x hx m).symm t).val.degree < d) := by
  let r := (interpolate x hx m).symm t
  constructor
  · rcases le_total d (∑ i, m i) with h | h
    · rw [min_eq_left h, LinearMap.finrank_range_of_inj (sample_inj hx m d h), finrank_fin_fun]
    · rw [min_eq_right h, LinearMap.range_eq_top.mpr (sample_onto hx m d h), finrank_top,
        finrank_pi_fintype]; simp
  · constructor
    · rintro ⟨c, hc⟩
      rcases le_total d (∑ i, m i) with h | h
      · let f := (degreeLTEquiv F d).symm c
        have he := (remainder_iff x hx m t f.val).mp hc
        have hh := mem_degreeLT.mp f.property
        have hlt : f.val.degree < (modulus x m).degree := by
          rw [mod_degree]; exact hh.trans_le (by exact_mod_cast h)
        rw [(modByMonic_eq_self_iff (mod_monic ..)).mpr hlt] at he
        rwa [← he]
      · exact mem_degreeLT.mp (degreeLT_mono h r.property)
    · intro h
      let f : degreeLT F d := ⟨r.val, mem_degreeLT.mpr h⟩
      refine ⟨degreeLTEquiv F d f, ?_⟩
      change jets x m (((degreeLTEquiv F d).symm ((degreeLTEquiv F d) f)).val) = _
      rw [LinearEquiv.symm_apply_apply]; exact (interpolate x hx m).apply_symm_apply t

/-- **Exact coefficient-seed count for every prescribed jet table.** Over a finite field of
order $q$, use $d$ coefficients and distinct sites with multiplicities totaling $M$. The
fiber size is $q^{\max(d-M,0)}$ if the canonical interpolant has degree below $d$ and zero
otherwise. In particular when $d<M$ a compatible table has exactly one seed, not $q^{M-d}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, counts one interpolating polynomial for ordinary evaluations at
$d$ sites. Here higher local orders and arbitrary cutoffs have exact counts by translation of the
compatible fiber to the kernel. -/
public theorem fiber_count [Fintype F] [DecidableEq F] (x : ι → F)
    (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ) (t : (i : ι) → Fin (m i) → F) :
    (univ.filter fun c ↦ sample x m d c = t).card =
      if ((interpolate x hx m).symm t).val.degree < d then
        Fintype.card F ^ (d - ∑ i, m i) else 0 := by
  have ⟨hr, hiff⟩ := rank_and_range x hx m d t
  split_ifs with h
  · obtain ⟨u, rfl⟩ := hiff.mpr h
    let L := sample x m d
    let e : {v // L v = L u} ≃ L.ker :=
      { toFun := fun v ↦ ⟨v.val - u, by simp [LinearMap.mem_ker, v.property]⟩
        invFun := fun v ↦ ⟨v.val + u, by simp [LinearMap.mem_ker.mp v.property]⟩
        left_inv := by intro v; ext; simp
        right_inv := by intro v; ext; simp }
    have hn := L.finrank_range_add_finrank_ker
    change finrank F L.range = _ at hr
    rw [hr, finrank_fin_fun] at hn
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr e,
      Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    congr 1; omega
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c _ he ↦ h (hiff.mp ⟨c, he⟩))

/-- **Uniform simultaneous jet sampling.** For a finite field $F$ of order $q$ and a uniform
$d$-symbol coefficient seed, prescribe all the $M=\sum_i m_i$ individual Hasse values at
distinct sites. If $M≤d$, the count for every table is exactly $q^{d-M}$ and its probability
is $q^{-M}$, the product of the uniform probabilities of all scalar entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Construction 3.32 and Proposition 3.33, p. 72, give independence of ordinary values. The
jet probability is derived here. -/
public theorem uniform [Fintype F] [DecidableEq F] (x : ι → F)
    (hx : Function.Injective x) (m : ι → ℕ) (d : ℕ) (hd : ∑ i, m i ≤ d)
    (t : (i : ι) → Fin (m i) → F) :
    let C := (univ.filter fun c ↦ sample x m d c = t).card
    C = Fintype.card F ^ (d - ∑ i, m i) ∧
    (C : ℚ) / Fintype.card (Fin d → F) = 1 / (Fintype.card F : ℚ) ^ (∑ i, m i) := by
  intro C
  have hc := fiber_count x hx m d t
  rw [ite_eq_left (mem_degreeLT.mp (degreeLT_mono hd ((interpolate x hx m).symm t).property))] at hc
  refine ⟨hc, ?_⟩; change ((univ.filter fun c ↦ sample x m d c = t).card : ℚ) / _ = _
  rw [hc, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  nth_rw 2 [← Nat.sub_add_cancel hd]; rw [pow_add]; field_simp

end MathlibExt.InformationTheory.PolynomialJetSampling
