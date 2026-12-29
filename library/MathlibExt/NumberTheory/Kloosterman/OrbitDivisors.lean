/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting divisibility by powers of minimal polynomials

Over a finite field, attach to each element of an extension of degree `k` the power
of its minimal polynomial with degree `k`. Multiplying a monic polynomial by a monic
irreducible polynomial `q` of degree `d` adds new divisors of this form only when
`k` equals `d` times the new multiplicity of `q`. In that extension the new elements
are exactly the `d` roots of `q`.
-/

namespace MetaMathlibExt.Kloosterman

open Polynomial Finset Module IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- For `x` in an extension `E/K`, take the power of its minimal polynomial
with exponent `finrank K E / (minpoly K x).natDegree`, using natural number division. -/
@[expose] public noncomputable def orbitPoly (K : Type*) [Field K] [Algebra K E] (x : E) :
    K[X] :=
  minpoly K x ^ (finrank K E / (minpoly K x).natDegree)

/-- The polynomial attached to an element of a finite-dimensional field extension
is monic by `minpoly.monic` and `Polynomial.Monic.pow`. -/
public theorem orbitPoly_monic [FiniteDimensional K E] (x : E) : (orbitPoly K x).Monic :=
  (minpoly.monic (.of_finite K x)).pow _

/-- The polynomial attached to an element of a finite-dimensional field extension
has degree equal to the extension degree by `minpoly.degree_dvd`. -/
public theorem orbitPoly_degree [FiniteDimensional K E] (x : E) :
    (orbitPoly K x).natDegree = finrank K E := by
  rw [orbitPoly, natDegree_pow, Nat.div_mul_cancel (minpoly.degree_dvd (.of_finite K x))]

private theorem orbitPoly_dvd_step [FiniteDimensional K E] {f q : K[X]} (hf : f.Monic)
    (hq : q.Monic) (hi : Irreducible q) (x : E) :
    (orbitPoly K x ∣ q * f ∧ ¬orbitPoly K x ∣ f) ↔
      minpoly K x = q ∧ finrank K E = (multiplicity q f + 1) * q.natDegree := by
  classical
  by_cases he : minpoly K x = q
  · have hd : 0 < q.natDegree := by
      rw [← he]
      exact minpoly.natDegree_pos (.of_finite K x)
    have hfin := FiniteMultiplicity.of_not_isUnit hi.not_isUnit (hq.mul hf).ne_zero
    have hdeg := orbitPoly_degree (K := K) x
    rw [orbitPoly, he, natDegree_pow] at hdeg
    rw [orbitPoly, he, hfin.pow_dvd_iff_le_multiplicity,
      (FiniteMultiplicity.of_not_isUnit hi.not_isUnit hf.ne_zero).pow_dvd_iff_le_multiplicity,
      multiplicity_mul hi.prime hfin, hi.multiplicity_self, and_iff_right rfl]
    conv_rhs => lhs; rw [← hdeg]
    constructor
    · intro h
      congr 1
      omega
    · exact fun h ↦ by have := Nat.eq_of_mul_eq_mul_right hd h; omega
  · have hmi := minpoly.irreducible (.of_finite K x)
    have hc : IsRelPrime (minpoly K x) q := by
      apply hmi.isRelPrime_iff_not_dvd.mpr
      intro h
      have h' := normalize_eq_normalize_iff.mpr
        ⟨h, ((hmi.dvd_irreducible_iff_associated hi).mp h).symm.dvd⟩
      exact he (by rwa [(minpoly.monic (.of_finite K x)).normalize_eq_self,
        hq.normalize_eq_self] at h')
    exact iff_of_false (fun h ↦ h.2 (hc.pow_left.dvd_of_dvd_mul_left h.1)) (fun h ↦ he h.1)

open scoped Classical in
private theorem card_step [Finite K] [Fintype E] {f q : K[X]}
    (hf : f.Monic) (hq : q.Monic) (hi : Irreducible q) :
    #{x : E | orbitPoly K x ∣ q * f} = #{x : E | orbitPoly K x ∣ f} +
      if finrank K E = (multiplicity q f + 1) * q.natDegree then q.natDegree else 0 := by
  let s := univ.filter fun x : E ↦ orbitPoly K x ∣ q * f
  let t := univ.filter fun x : E ↦ orbitPoly K x ∣ f
  have ht : t ⊆ s := fun _ h ↦ mem_filter.mpr
    ⟨mem_univ _, dvd_mul_of_dvd_right (mem_filter.mp h).2 _⟩
  change s.card = t.card + _
  rw [add_comm, ← Nat.sub_eq_iff_eq_add (card_le_card ht), ← card_sdiff_of_subset ht]
  split
  next h =>
    have hd : q.natDegree ∣ finrank K E := h.symm ▸ dvd_mul_left _ _
    have hs : (q.map (algebraMap K E)).Splits := by
      have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
      rw [← Module.natCard_eq_pow_finrank (K := K) (V := E), Nat.card_eq_fintype_card] at hdiv
      exact (FiniteField.isSplittingField_sub E K).splits.of_dvd
        (map_ne_zero (f := algebraMap K E) (X_pow_sub_X_ne_zero Fintype.one_lt_card))
        (Polynomial.map_dvd _ hdiv)
    have he : s \ t = (q.rootSet E).toFinset := by
      ext x
      simp only [s, t, mem_sdiff, mem_filter, mem_univ, true_and, orbitPoly_dvd_step hf hq hi,
        h, and_true, Set.mem_toFinset, mem_rootSet_of_ne hi.ne_zero]
      exact eq_comm.trans (minpoly.eq_iff_aeval_eq_zero hi hq)
    rw [he, Set.toFinset_card]
    exact card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs
  next h =>
    apply card_eq_zero.mpr
    ext x
    simp only [s, t, mem_sdiff, mem_filter, mem_univ, true_and, orbitPoly_dvd_step hf hq hi]
    simp [h]

variable (L : ℕ → Type*) [∀ j, Field (L j)] [∀ j, Fintype (L j)] [∀ j, Algebra K (L j)]

open scoped Classical in
/-- Let `K` be a finite field and let `L j` be extensions of degrees `j+1`.
For a monic polynomial `f` of degree at most `n`, counting all elements of the
first `n` extensions whose `orbitPoly` divides `f` gives the degree of `f`. -/
public theorem count_orbitPoly_dvd [Finite K] (hL : ∀ j, finrank K (L j) = j + 1)
    (n : ℕ) {f : K[X]} (hf : f.Monic) (hd : f.natDegree ≤ n) :
    ∑ j ∈ range n, #{x : L j | orbitPoly K x ∣ f} = f.natDegree := by
  induction f using (measure (fun f : K[X] ↦ f.natDegree)).wf.induction with
  | h f ih =>
    by_cases h : IsUnit f
    · rw [hf.eq_one_of_isUnit h, natDegree_one]
      apply sum_eq_zero
      intro j _
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      have he := natDegree_le_of_dvd (mem_filter.mp hx).2 one_ne_zero
      rw [orbitPoly_degree, hL, natDegree_one] at he
      omega
    obtain ⟨q, hq, hi, g, rfl⟩ := exists_monic_irreducible_factor f h
    have hg := hq.of_mul_monic_left hf
    have hp : 0 < q.natDegree :=
      Nat.pos_of_ne_zero (fun h ↦ hi.not_isUnit ((hq.natDegree_eq_zero.mp h).symm ▸ isUnit_one))
    rw [hq.natDegree_mul hg] at hd ⊢
    have hind := ih g (by
      change g.natDegree < (q * g).natDegree
      rw [hq.natDegree_mul hg]
      omega) hg (by omega)
    simp_rw [card_step hg hq hi, hL]
    rw [sum_add_distrib, hind, add_comm g.natDegree]
    congr 1
    let k := (multiplicity q g + 1) * q.natDegree
    have hpos : 0 < k := Nat.mul_pos (Nat.succ_pos _) hp
    have hle : k ≤ n := by
      have hb := natDegree_le_of_dvd (pow_multiplicity_dvd q g) hg.ne_zero
      rw [natDegree_pow] at hb
      dsimp only [k]
      rw [add_mul, one_mul]
      omega
    rw [sum_eq_single (k - 1)]
    · exact ite_eq_left (Nat.sub_add_cancel hpos)
    · intro j _ hj
      exact ite_eq_right (show j + 1 ≠ k by omega)
    · exact fun h ↦ (h (mem_range.mpr (by omega))).elim

end MetaMathlibExt.Kloosterman
