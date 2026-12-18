/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Squarefree.Basic

/-!
# The polynomial Korselt criterion

## References

* K. Conrad, *Irreducibility tests in Fp[T]*, §3.
-/

open scoped Polynomial
namespace Polynomial
variable {K : Type*} [Field K] [Finite K]

omit [Finite K] in
private lemma dvd_squarefree_of_factors {f t : K[X]} (hf : f ≠ 0) (hs : Squarefree f)
    (h : ∀ p : K[X], Irreducible p → p ∣ f → p ∣ t) : f ∣ t := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit a ha => exact ha.dvd
  | mul z p hz hp ih =>
    apply (IsRelPrime.of_squarefree_mul hs).mul_dvd
    · exact h p hp (dvd_mul_right _ _)
    · exact ih hz hs.of_mul_right fun q hq hqz => h q hq (hqz.trans (dvd_mul_left _ _))

/-- **Korselt criterion for polynomials.** Let $K$ be a finite field with $q$ elements and
$f\in K[X]$ have positive degree $d$. Every residue class modulo $f$ satisfies $a^{q^d}=a$
if and only if $f$ is squarefree and the degree of each irreducible divisor of $f$ divides $d$.
For reducible $f$ this is the Carmichael condition in its all-residues form.

Source: K. Conrad, [*Irreducibility tests in Fp[T]*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/irredtestFpT.pdf), §3, Theorem 3.4, Remark 3.6 and Corollary 3.7, pp. 2–3 (prime coefficient fields). Theorem 3.4 and Corollary 3.7 are stated there for reducible $f$ with proofs left as exercises; the argument here, including irreducible $f$ and arbitrary finite fields, is derived. -/
public theorem korselt_all_residues_iff {f : K[X]} (hf : 0 < f.natDegree) :
    (∀ a : K[X], f ∣ a ^ (Nat.card K ^ f.natDegree) - a) ↔
      Squarefree f ∧ ∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ∣ f.natDegree := by
  classical
  let := Fintype.ofFinite K
  constructor
  · intro H
    have hdvd := H X
    have hchar : ringChar K ∣ Nat.card K := by
      rw [Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff K (ringChar K)]
      exact FiniteField.cast_card_eq_zero K
    have hsep := galois_poly_separable (K := K) (ringChar K) (Nat.card K ^ f.natDegree)
      (hchar.trans (dvd_pow_self _ hf.ne'))
    exact ⟨hsep.squarefree.squarefree_of_dvd hdvd,
      fun p hp hpf => hp.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (hpf.trans hdvd)⟩
  · rintro ⟨hs, hdeg⟩ a
    apply dvd_squarefree_of_factors (ne_zero_of_natDegree_gt hf) hs
    intro p hp hpf
    obtain ⟨j, hj⟩ := hdeg p hp hpf
    let : Fact (Irreducible p) := ⟨hp⟩
    let : Module.Finite K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    let : Finite (AdjoinRoot p) := Module.finite_of_finite K
    let := Fintype.ofFinite (AdjoinRoot p)
    have hcard : Nat.card (AdjoinRoot p) = Nat.card K ^ p.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hp.ne_zero).finrank]
      rfl
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, sub_eq_zero, hj, pow_mul, ← hcard,
      Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_pow j _

/-- **Two irreducible factors in the polynomial Carmichael test.** Over a finite field of size
$q$, let $p,r$ be nonassociated irreducible polynomials and $d=\deg(pr)$. Every residue modulo
$pr$ is fixed by the $q^d$-power map exactly when $p$ and $r$ have the same degree.

Source: K. Conrad, [*Irreducibility tests in Fp[T]*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/irredtestFpT.pdf), Remark 3.6, p. 3 (distinct monic irreducibles over a prime field). The nonassociated finite-field form is derived here. -/
public theorem korselt_two_factors_iff {p r : K[X]} (hp : Irreducible p) (hr : Irreducible r)
    (hne : ¬ Associated p r) :
    (∀ a : K[X], p * r ∣ a ^ (Nat.card K ^ (p * r).natDegree) - a) ↔ p.natDegree = r.natDegree := by
  have hdeg := natDegree_mul hp.ne_zero hr.ne_zero
  have hpos : 0 < (p * r).natDegree := by rw [hdeg]; exact Nat.add_pos_left hp.natDegree_pos _
  rw [korselt_all_residues_iff hpos]
  constructor
  · rintro ⟨_, h⟩
    have h₁ := h p hp (dvd_mul_right _ _)
    have h₂ := h r hr (dvd_mul_left _ _)
    rw [hdeg, Nat.dvd_add_self_left] at h₁
    rw [hdeg, Nat.dvd_add_self_right] at h₂
    exact Nat.dvd_antisymm h₁ h₂
  · intro he
    refine ⟨squarefree_mul_iff.mpr ⟨hp.isRelPrime_iff_not_dvd.mpr
      (fun hd => hne (hp.associated_of_dvd hr hd)), hp.squarefree, hr.squarefree⟩, ?_⟩
    intro z hz hzpr
    have hd : z.natDegree = p.natDegree := by
      rcases hz.prime.dvd_mul.mp hzpr with h | h
      · exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hz.associated_of_dvd hp h))
      · rw [he]
        exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hz.associated_of_dvd hr h))
    rw [hd, hdeg, he]; exact dvd_add dvd_rfl dvd_rfl

end Polynomial
