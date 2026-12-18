/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import MathlibExt.RingTheory.PoincareDuality.Signature
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-! # Hermite's signature theorem for a univariate polynomial -/

public noncomputable section
namespace Polynomial
namespace HermiteSignature
open Finset Module Function ComplexConjugate
private abbrev A (p : ℝ[X]) := AdjoinRoot p
private abbrev Z (p : ℝ[X]) := ↥(p.aroots ℂ).toFinset
private abbrev T (p : ℝ[X]) := ↥p.roots.toFinset
private abbrev Q (p q : ℝ[X]) := ((Algebra.traceForm ℝ (A p)).compLeft
  (Algebra.lmul ℝ (A p) (AdjoinRoot.mk p q))).toQuadraticMap

private def ev {p : ℝ[X]} (z : Z p) : A p →ₐ[ℝ] ℂ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℂ) z.val
    (mem_aroots.mp (Multiset.mem_toFinset.mp z.property)).2

private def realEv {p : ℝ[X]} (t : T p) : A p →ₐ[ℝ] ℝ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℝ) t.val
    ((isRoot_of_mem_roots (Multiset.mem_toFinset.mp t.property)) : p.eval t.val = 0)

private def inc {p : ℝ[X]} (t : T p) : Z p := ⟨(t.val : ℂ), by
  rw [Multiset.mem_toFinset, mem_aroots]
  have h := mem_roots'.mp (Multiset.mem_toFinset.mp t.property)
  exact ⟨h.1, (aeval_ofReal (K := ℂ) p t.val).trans (by simp [h.2.eq_zero])⟩⟩

private lemma inc_inj {p : ℝ[X]} : Injective (inc (p := p)) := by
  intro x y h; apply Subtype.ext; exact Complex.ofReal_injective (congrArg Subtype.val h)

private lemma ev_inc {p : ℝ[X]} (t : T p) (x : A p) : ev (inc t) x = (realEv t x : ℂ) := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x; exact aeval_ofReal (K := ℂ) r t.val

private lemma real_or_nonreal {p : ℝ[X]} (z : Z p) : (∃ t : T p, inc t = z) ∨ z.val.im ≠ 0 := by
  by_cases h : z.val.im = 0
  · left; have ez : (z.val.re : ℂ) = z.val := Complex.ext rfl (by simp [h])
    have root := mem_aroots.mp (Multiset.mem_toFinset.mp z.property)
    have er := aeval_ofReal (K := ℂ) p z.val.re
    change aeval (z.val.re : ℂ) p = _ at er; rw [ez, root.2] at er
    exact ⟨⟨z.val.re, Multiset.mem_toFinset.mpr ((mem_roots root.1).mpr
      (Complex.ofReal_injective (er.symm.trans (by simp))))⟩, Subtype.ext ez⟩
  · exact Or.inr h

private abbrev mult {p : ℝ[X]} (z : Z p) := (p.aroots ℂ).count z.val

-- This trace is the regular-representation trace, including multiplicities, not the
-- trace of the reduced quotient. Newton's identity applies to the whole multiplication map.
private lemma trace_eval {p : ℝ[X]} (hp : p.Monic) (x : A p) :
    (Algebra.trace ℝ (A p) x : ℂ) = ∑ z : Z p, (mult z : ℂ) * ev z x := by
  classical
  let := hp.finite_adjoinRoot
  let L := Algebra.lmul ℝ (A p)
  let g := AdjoinRoot.root p
  let b := AdjoinRoot.powerBasis hp.ne_zero
  have char : (L g).charpoly = p := by
    rw [← LinearMap.charpoly_toMatrix _ b.basis]
    exact (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hp)
  have power (n : ℕ) : (Algebra.trace ℝ (A p) (g ^ n) : ℂ) =
      ∑ z : Z p, (mult z : ℂ) * z.val ^ n := by
    have e := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ (L g) n
    rw [char] at e
    change ((p.aroots ℂ).map (fun z ↦ z ^ n)).sum = _ at e
    rw [Finset.sum_multiset_map_count] at e
    rw [Algebra.trace_apply, map_pow]
    exact e.symm.trans (by rw [← Finset.sum_attach]; simp [mult, nsmul_eq_mul])
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  induction r using Polynomial.induction_on' with
  | add r s hr hs => simp only [map_add, Complex.ofReal_add, mul_add, sum_add_distrib, hr, hs]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      ← AdjoinRoot.algebraMap_eq,
      ← Algebra.smul_def, map_smul, smul_eq_mul, Complex.ofReal_mul, power, mul_sum]
    apply sum_congr rfl; intro z _
    have root : ev z g = z.val := by apply AdjoinRoot.liftAlgHom_root
    rw [map_smul, map_pow, root]; change _ = _ * ((c : ℂ) * _); ring

-- Interpolate over C, then average coefficients with their conjugates. This realizes
-- any conjugation-compatible data on the distinct roots by a real polynomial.
private lemma interpolate_real {p : ℝ[X]} (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) :
    ∃ r : ℝ[X], ∀ z : Z p, aeval z.val r = f z.val := by
  classical
  let S := (p.aroots ℂ).toFinset
  let h := Lagrange.interpolate S id f
  have atNode (z : ℂ) (hz : z ∈ S) : h.eval z = f z :=
    Lagrange.eval_interpolate_at_node f (v := id) injective_id.injOn hz
  refine ⟨∑ i ∈ h.support, C (h.coeff i).re * X ^ i, fun z ↦ ?_⟩
  have root := mem_aroots.mp (Multiset.mem_toFinset.mp z.property)
  have hconj : conj z.val ∈ S := Multiset.mem_toFinset.mpr (mem_aroots.mpr
    ⟨root.1, by rw [aeval_conj, root.2, map_zero]⟩)
  have e0 := atNode z.val z.property; have e1 := congrArg conj (atNode (conj z.val) hconj)
  rw [hf, RingHomCompTriple.comp_apply, RingHom.id_apply] at e1
  simp only [eval_eq_sum, sum_def, map_sum, map_mul, map_pow, starRingEnd_self_apply] at e0 e1
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  change (∑ i ∈ h.support, ((h.coeff i).re : ℂ) * z.val ^ i) = _
  have pair (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := by apply Complex.ext <;> simp
  simp_rw [pair, div_mul_eq_mul_div, add_mul]; rw [← Finset.sum_div, sum_add_distrib, e0, e1]; ring

-- A map reversing the sign of a possibly degenerate form exchanges its indices even if
-- it kills radical directions: on every definite subspace it is necessarily injective.
private lemma pos_le_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (P : QuadraticForm ℝ V)
    (H : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) (h : ∀ x, H (f x) = P x) : sigPos P ≤ sigPos H := by
  obtain ⟨U, dim, pos⟩ := exists_finrank_eq_sigPos_and_posDef P
  let g := f.comp U.subtype
  have inj : Injective g := (injective_iff_map_eq_zero g).mpr fun x hx ↦ by
    by_contra ne; have gt := pos x ne; change 0 < P x.val at gt
    rw [← h, show f x.val = 0 from hx, H.map_zero] at gt; exact lt_irrefl _ gt
  rw [← dim, ← LinearMap.finrank_range_of_inj inj]
  apply le_sigPos_of_posDef; intro x ne
  obtain ⟨u, hu⟩ := x.property
  change 0 < H x.val; rw [← hu]; change 0 < H (f u.val); rw [h]
  apply pos u; rintro rfl; exact ne (Subtype.ext (hu.symm.trans g.map_zero))

private lemma eval_square {p : ℝ[X]} (hp : p.Monic) (q : ℝ[X]) (x : A p) :
    (Q p q x : ℂ) = ∑ z : Z p, (mult z : ℂ) * aeval z.val q * (ev z x) ^ 2 := by
  change (Algebra.trace ℝ (A p) ((AdjoinRoot.mk p q * x) * x) : ℂ) = _
  rw [trace_eval hp]; apply sum_congr rfl; intro z _
  rw [map_mul, map_mul]; change _ * ((aeval z.val q * _) * _) = _; ring

-- Real-coordinate section supported on the real roots. The other directions, including
-- nilpotents and the nonreal residue fields, lie in the kernel of real evaluation.
private lemma section_exists (p : ℝ[X]) : ∃ s : (T p → ℝ) →ₗ[ℝ] A p,
    (∀ v t, realEv t (s v) = v t) ∧ (∀ v (z : Z p), z.val.im ≠ 0 → ev z (s v) = 0) := by
  classical
  have delta (t : T p) : ∃ c : ℝ[X], ∀ z : Z p,
      aeval z.val c = if z.val = (t.val : ℂ) then 1 else 0 := by
    apply interpolate_real (p := p) (fun z ↦ if z = (t.val : ℂ) then 1 else 0); intro z
    have eq : conj z = (t.val : ℂ) ↔ z = (t.val : ℂ) := by
      constructor <;> intro h
      · simpa using congrArg conj h
      · simp [h]
    by_cases h : z = (t.val : ℂ) <;> simp [eq, h]
  choose c hc using delta
  let s := ∑ t : T p, (LinearMap.proj (R := ℝ) (φ := fun _ : T p ↦ ℝ) t).smulRight
    (AdjoinRoot.mk p (c t))
  have calc_ev (z : Z p) (v : T p → ℝ) : ev z (s v) =
      ∑ t : T p, (v t : ℂ) * (if z.val = (t.val : ℂ) then 1 else 0) := by
    simp only [s, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul]; apply sum_congr rfl; intro t _
    change (v t : ℂ) * aeval z.val (c t) = _; rw [hc]
  refine ⟨s, fun v t ↦ Complex.ofReal_injective ?_, fun v z h ↦ ?_⟩
  · rw [← ev_inc, calc_ev]; change (∑ i : T p, (v i : ℂ) * (if (t.val : ℂ) = (i.val : ℂ)
      then 1 else 0)) = _; simp [mul_ite]
  · rw [calc_ev]; apply sum_eq_zero; intro t _
    have ne : z.val ≠ (t.val : ℂ) := fun ez ↦ h (by rw [ez]; rfl)
    simp [ne]

private lemma sign_switch (p : ℝ[X]) : ∃ h : A p, ∀ z : Z p, z.val.im ≠ 0 → (ev z h) ^ 2 = -1 := by
  let f (z : ℂ) : ℂ := if 0 < z.im then Complex.I else if z.im < 0 then -Complex.I else 0
  have symm (z : ℂ) : f (conj z) = conj (f z) := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · simp [f, h, not_lt_of_ge h.le]
    · simp [f, h]
    · simp [f, h, not_lt_of_ge h.le]
  obtain ⟨r, er⟩ := interpolate_real (p := p) f symm
  refine ⟨AdjoinRoot.mk p r, fun z hz ↦ ?_⟩; change (aeval z.val r) ^ 2 = -1
  rw [er]; rcases lt_or_gt_of_ne hz with h | h <;> simp [f, h, not_lt_of_ge h.le, Complex.I_sq]

private lemma sig_formula {p : ℝ[X]} (hp : p.Monic) (q : ℝ[X]) :
    (sigPos (Q p q) : ℤ) - sigNeg (Q p q) =
      #{t : T p | 0 < q.eval t.val} - (#{t : T p | q.eval t.val < 0} : ℤ) := by
  classical
  let := hp.finite_adjoinRoot
  let P := Q p q
  let E : A p →ₗ[ℝ] (T p → ℝ) := LinearMap.pi fun t ↦ (realEv t).toLinearMap
  obtain ⟨s, section_eq, section_zero⟩ := section_exists p
  have sec (v : T p → ℝ) : E (s v) = v := by ext t; exact section_eq v t
  let K := E.ker
  let U := s.range
  have compl : IsCompl U K := by
    constructor
    · rw [Submodule.disjoint_def]; rintro x ⟨v, rfl⟩ hx
      have h : E (s v) = 0 := hx; rw [sec] at h; simp [h]
    · rw [codisjoint_iff_le_sup]; intro x _
      exact Submodule.mem_sup.mpr ⟨s (E x), ⟨_, rfl⟩, x - s (E x),
        by change E (x - s (E x)) = 0; rw [map_sub, sec, sub_self], by abel⟩
  have disjvals {x y : A p} (hx : x ∈ U) (hy : y ∈ K) (z : Z p) : ev z x = 0 ∨ ev z y = 0 := by
    rcases hx with ⟨v, rfl⟩; rcases real_or_nonreal z with ⟨t, rfl⟩ | h
    · right; rw [ev_inc]; have zero : realEv t y = 0 := congrFun (show E y = 0 from hy) t
      simp [zero]
    · exact Or.inl (section_zero v z h)
  have orth (x) (hx : x ∈ U) (y) (hy : y ∈ K) : QuadraticMap.polar P x y = 0 := by
    change P (x + y) - P x - P y = 0; apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub, Complex.ofReal_zero, P, eval_square hp, ← sum_sub_distrib]
    apply sum_eq_zero; intro z _; rcases disjvals hx hy z with h | h <;> simp [map_add, h]
  let w (t : T p) : ℝ := (mult (inc t) : ℝ) * q.eval t.val
  have diag (v) : P (s v) = QuadraticMap.weightedSumSquares ℝ w v := by
    apply Complex.ofReal_injective; rw [eval_square hp]
    let S := univ.image (inc (p := p))
    rw [← sum_subset (s₁ := S) (subset_univ S) (by
      intro z _ hz; rcases real_or_nonreal z with ⟨t, rfl⟩ | h
      · exact (hz (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
      · simp [section_zero v z h])]
    rw [sum_image inc_inj.injOn, QuadraticMap.weightedSumSquares_apply, Complex.ofReal_sum]
    apply sum_congr rfl; intro t _; rw [ev_inc, section_eq]
    have er : aeval (inc t).val q = ((q.eval (t.val : ℝ) : ℝ) : ℂ) := aeval_ofReal (K := ℂ) _ _
    rw [er]; simp [w, smul_eq_mul, pow_two, mul_assoc]
  have inj : Injective s := (show LeftInverse E s from sec).injective
  let e := LinearEquiv.ofInjective s inj
  have iso : QuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ w) (P.restrict U) :=
    ⟨⟨e, diag⟩⟩
  obtain ⟨h, hh⟩ := sign_switch p
  let L := Algebra.lmul ℝ (A p) h
  have stable : ∀ x ∈ K, L x ∈ K := by
    intro x hx; change E (h * x) = 0; ext t
    change realEv t (h * x) = 0
    rw [map_mul, show realEv t x = 0 from congrFun (show E x = 0 from hx) t, mul_zero]
  let J := L.restrict stable
  let N := P.restrict K
  have flip (x : K) : N (J x) = -N x := by
    change P (h * x.val) = -P x.val; apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, eval_square hp, eval_square hp, ← sum_neg_distrib]
    apply sum_congr rfl; intro z _; rw [map_mul, mul_pow]
    rcases real_or_nonreal z with ⟨t, rfl⟩ | zn
    · have zero : realEv t x.val = 0 := congrFun (show E x.val = 0 from x.property) t
      rw [ev_inc t x.val, zero]; simp
    · rw [hh z zn]; ring
  have balance : sigPos N = sigNeg N := by
    rw [← sigPos_neg]; exact le_antisymm
      (pos_le_of_map N (-N) J fun x ↦ by simp [flip])
      (pos_le_of_map (-N) N J fun x ↦ by simp [flip])
  have wp (t : T p) : 0 < (mult (inc t) : ℝ) := by
    exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (inc t).property)
  have pos : sigPos (P.restrict U) = #{t : T p | 0 < q.eval t.val} := by
    rw [← iso.sigPos_eq, QuadraticForm.sigPos_weightedSumSquares]
    have eq (i : T p) : 0 < w i ↔ 0 < q.eval i.val := mul_pos_iff_of_pos_left (wp i)
    simp [eq, Set.ncard_eq_toFinset_card']
  have neg : sigNeg (P.restrict U) = #{t : T p | q.eval t.val < 0} := by
    rw [← iso.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares]
    have eq (i : T p) : w i < 0 ↔ q.eval i.val < 0 := by
      constructor
      · intro h; by_contra! ge; exact (not_lt_of_ge (mul_nonneg (wp i).le ge)) h
      · exact mul_neg_of_pos_of_neg (wp i)
    simp [eq, Set.ncard_eq_toFinset_card']
  change (sigPos P : ℤ) - sigNeg P = _
  rw [QuadraticForm.sigPos_eq_add_of_isCompl compl orth,
    QuadraticForm.sigNeg_eq_add_of_isCompl compl orth, pos, neg]
  change sigPos (P.restrict K) = sigNeg (P.restrict K) at balance; omega

end HermiteSignature

open Finset in
/-- **Hermite's signature theorem.** Let $p$ be a monic real polynomial and $q$ any real
polynomial. On $A=\mathbb R[X]/(p)$ take the symmetric form $B(u,v)=\operatorname{Tr}(quv)$,
where the trace is that of multiplication on $A$. Its signature (positive index minus negative
index) is the number of distinct real roots of $p$ where $q>0$ minus the number where $q<0$.
Repeated factors are allowed; roots where $q=0$ contribute nothing.

Source: T. Ayyildiz Akoglu and A. Szanto, *Certified Hermite matrices from approximate roots*,
J. Symbolic Comput. 117, 101–118, [DOI](https://doi.org/10.1016/j.jsc.2022.12.001), read in
[arXiv:2110.10313v1](https://arxiv.org/pdf/2110.10313v1), §2, Definition 2.3, p. 4, and
Theorem 2.7, p. 5, specialized to one variable. They credit the univariate theorem to
Hermite [16] (not read). The constant case $p=1$ is also proved here. -/
theorem hermite_traceForm_signature (p q : ℝ[X]) (hp : p.Monic) :
    let B := (Algebra.traceForm ℝ (AdjoinRoot p)).compLeft
      (Algebra.lmul ℝ (AdjoinRoot p) (AdjoinRoot.mk p q))
    let Q := B.toQuadraticMap
    (sigPos Q : ℤ) - sigNeg Q =
      #{x ∈ p.roots.toFinset | 0 < q.eval x} - (#{x ∈ p.roots.toFinset | q.eval x < 0} : ℤ) := by
  classical
  have card (f : ℝ → Prop) [DecidablePred f] :
      #{t : HermiteSignature.T p | f t.val} = (p.roots.toFinset.filter f).card := by
    apply Finset.card_bij (fun t _ ↦ t.val)
    · intro t ht; exact Finset.mem_filter.mpr ⟨t.property, (Finset.mem_filter.mp ht).2⟩
    · intro x _ y _; exact Subtype.ext
    · intro y hy; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have res := HermiteSignature.sig_formula hp q
  rw [card (fun x ↦ 0 < q.eval x), card (fun x ↦ q.eval x < 0)] at res
  exact res

end Polynomial
