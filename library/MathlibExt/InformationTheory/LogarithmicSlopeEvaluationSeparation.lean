/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic

/-!
# Scale-invariant polynomial slope readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, finite evaluation words, pp. 139–140. Vadhan
bounds agreements of ordinary polynomial evaluations by roots. The derivative-based readout and
its global scalar ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LogarithmicSlopeEvaluationSeparation
open Finset Polynomial
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- **Logarithmic slope with an explicit root marker.** Return no field element
at a root; otherwise divide the ordinary derivative by the polynomial value. Thus
multiplying the whole message by a nonzero constant leaves each reading unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, finite evaluation words, pp. 139–140. Vadhan
evaluates polynomials as words over a field. This observation sends a ratio at ordinary sites and
a marker at zeros. -/
noncomputable def readout (p : F[X]) (i : F) : Option F :=
  if p.eval i=0 then none else some (p.derivative.eval i/p.eval i)

omit [DecidableEq F] in
private theorem constantRatio {p q : F[X]} (np : p ≠ 0) (nq : q ≠ 0) (z : wronskian p q = 0) :
    ∃ c : F,c≠0 ∧ p=C c*q := by
  classical
  let g := GCDMonoid.gcd p q; let a := p/g; let b := q/g
  have ng : g≠0 := gcd_ne_zero_of_right nq
  have pa : g*a=p := EuclideanDomain.mul_div_cancel' ng (GCDMonoid.gcd_dvd_left ..)
  have qb : g*b=q := EuclideanDomain.mul_div_cancel' ng (GCDMonoid.gcd_dvd_right ..)
  have cop : IsCoprime a b := isCoprime_div_gcd_div_gcd nq
  have prod : wronskian (g*a) (g*b)=g^2*wronskian a b := by
    simp only [wronskian,derivative_mul]; ring
  rw [pa,qb,z] at prod; have w := (mul_eq_zero.mp prod.symm).resolve_left (pow_ne_zero 2 ng)
  obtain ⟨da,db⟩ := cop.wronskian_eq_zero_iff.mp w
  have aa := eq_C_of_derivative_eq_zero da; have bb := eq_C_of_derivative_eq_zero db
  have an : a.coeff 0≠0 := by intro h; rw [h,C_0] at aa; rw [← pa,aa,mul_zero] at np; contradiction
  have bn : b.coeff 0≠0 := by intro h; rw [h,C_0] at bb; rw [← qb,bb,mul_zero] at nq; contradiction
  refine ⟨a.coeff 0/b.coeff 0,div_ne_zero an bn,?_⟩
  rw [← pa,← qb]; calc g*a=g*C (a.coeff 0) := congrArg (g * ·) aa
                       _ = C (a.coeff 0/b.coeff 0)*(g*C (b.coeff 0)) := by
                         rw [mul_left_comm,← C_mul,div_mul_cancel₀ _ bn]
                       _ = _ := by rw [← bb]

/-- **Separation up to a global nonzero scalar.** For nonzero inputs with degrees
bounded above by $d$, over a characteristic-zero field, the readouts of nonproportional messages
agree on at most $2d-2$ distinct observed sites. Common roots are permitted and counted as
agreements. Suppose the same received word differs from the readout of the first message in at most
$e$ sites and from the readout of the second in at most $f$. The messages are then proportional once
the number of sites exceeds $2d-2+e+f$. This is a sufficient error threshold, not a claim
that a particular decoding procedure attains it in polynomial time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3, finite evaluation words, pp. 139–140. Vadhan
proves distance bounds for polynomial evaluations via roots. The logarithmic-slope channel,
common-root handling and scalar exception are proved here. -/
theorem separate (p q : F[X]) (np : p ≠ 0) (nq : q ≠ 0) (d : ℕ)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d) (S : Finset F) :
    let same := ∃ c : F,c≠0 ∧ p=C c*q
    let A := S.filter (fun i ↦ readout p i=readout q i)
    (same → ∀ i,readout p i=readout q i) ∧ (¬same → A.card≤2*d-2) ∧
      ∀ (z : F → Option F) (e f : ℕ),(S.filter (fun i ↦ readout p i≠z i)).card≤e →
        (S.filter (fun i ↦ readout q i≠z i)).card≤f → 2*d-2+e+f<S.card → same := by
  intro same A
  have bound (ne : ¬same) : A.card≤2*d-2 := by
    let W := wronskian p q; have wn : W≠0 := fun z ↦ ne (constantRatio np nq z)
    have root : A.val ⊆ W.roots := by
      intro i hi; have hit := (mem_filter.mp (show i ∈ A from hi)).2
      apply (mem_roots wn).mpr; change W.eval i=0; dsimp only [W,wronskian]
      rw [eval_sub,eval_mul,eval_mul]
      by_cases a : p.eval i=0 <;> by_cases b : q.eval i=0
      · simp [a,b]
      · simp [readout,a,b] at hit
      · simp [readout,a,b] at hit
      · have ratios : p.derivative.eval i/p.eval i=q.derivative.eval i/q.eval i := by
          simpa [readout,a,b] using hit
        apply sub_eq_zero.mpr; linear_combination -((div_eq_div_iff a b).mp ratios)
    apply (card_le_degree_of_subset_roots root).trans
    by_cases low : p.natDegree<d ∨ q.natDegree<d
    · have h := natDegree_wronskian_lt_add wn; change W.natDegree<_ at h; omega
    have deg : p.natDegree=d ∧ q.natDegree=d := by omega
    let c := p.leadingCoeff/q.leadingCoeff; let r := p-C c*q
    have eq : wronskian r q=W := by
      dsimp [r,W,wronskian]; simp [derivative_sub,derivative_mul]; ring
    have rn : r≠0 := by intro z; rw [z,wronskian_zero_left] at eq; exact wn eq.symm
    have rd : r.natDegree<d := by
      apply natDegree_lt_iff_degree_lt rn |>.mpr
      apply (degree_lt_iff_coeff_zero _ _).mpr; intro k hk
      dsimp only [r]; simp only [coeff_sub,coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl|lt
      · rw [← deg.1,coeff_natDegree,deg.1,← deg.2,coeff_natDegree]
        dsimp [c]; field_simp [(leadingCoeff_ne_zero.mpr nq)]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k),
          coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<k),mul_zero,sub_zero]
    have h := natDegree_wronskian_lt_add (show wronskian r q≠0 by rw [eq]; exact wn)
    rw [eq] at h; omega
  refine ⟨?_,bound,?_⟩
  · rintro ⟨c,cn,rfl⟩ i; by_cases z : q.eval i=0 <;>
      simp [readout,eval_mul,cn,z,derivative_mul]; field_simp
  · intro z e f ep eq big; by_contra ne
    let E := S.filter (fun i ↦ readout p i≠z i); let G := S.filter (fun i ↦ readout q i≠z i)
    have cover : S ⊆ A ∪ (E ∪ G) := by intro i hi; simp [A,E,G,hi]; grind
    have ct := (card_le_card cover).trans (card_union_le ..); have ub := card_union_le E G
    have sz := bound ne; change E.card≤e at ep; change G.card≤f at eq; omega

end MathlibExt.InformationTheory.LogarithmicSlopeEvaluationSeparation
