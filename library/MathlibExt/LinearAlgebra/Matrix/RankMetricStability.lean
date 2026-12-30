/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.Nullstellensatz

/-!
# Almost commuting complex matrices in the rank metric

Gábor Elek and Łukasz Grabowski, *Almost commuting matrices with respect to the rank metric*,
arXiv:1708.05338v3, 1 April 2021, Theorem 1.

The proof is copied from an earlier formalization of Elek and Grabowski's paper in
`FormalizedPapers/LinearAlgebra/ElekGrabowski2021/RankMetric/Stability.lean`.
The legacy producer is unverified. The proof uses algebraic ultraproducts, standard-monomial
growth bounds, and orthogonal packing.
-/

namespace Matrix

/-- The rank of a complex square matrix divided by its dimension. In dimension zero this is zero
by totalized division in ℝ. -/
@[expose] public noncomputable def normalizedRank {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (A.rank : ℝ) / (d : ℝ)

/-- The zero matrix has normalized rank zero. -/
@[simp] public theorem normalizedRank_zero (d : ℕ) :
    normalizedRank (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [normalizedRank]

/-- The identity has normalized rank one in every positive dimension. -/
@[simp] public theorem normalizedRank_one (d : ℕ) (hd : 0 < d) :
    normalizedRank (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simp [normalizedRank, ne_of_gt hd]

end Matrix

namespace RankCommutation

private lemma rank_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (-A).rank = A.rank := by
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors A
    (show (-1 : ℂ) ∈ nonZeroDivisors ℂ from
      mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

private lemma rank_adjoint_commutator {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hB : (B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) ∨
      B.conjTranspose = B) :
    (A * B.conjTranspose - B.conjTranspose * A).rank ≤ (A * B - B * A).rank := by
  rcases hB with ⟨h₁, h₂⟩ | h
  · have heq : A * B.conjTranspose - B.conjTranspose * A =
        -(B.conjTranspose * (A * B - B * A) * B.conjTranspose) := by
      rw [mul_sub, sub_mul]
      simp only [Matrix.mul_assoc, h₂, mul_one]
      rw [← Matrix.mul_assoc B.conjTranspose B, h₁, one_mul, neg_sub]
    rw [heq, rank_neg]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [h]

noncomputable section

open Filter
open scoped IsMulCommutative

private abbrev UField (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℂ

private def seqZero (u : Ultrafilter ℕ) (E : ℕ → Type*)
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] : Submodule ℂ (∀ k, E k) where
  carrier := {x | ∀ᶠ k in u, x k = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := fun hx hy => (hx.and hy).mono fun _ ⟨hx, hy⟩ => by simp [hx, hy]
  smul_mem' := fun c x hx => hx.mono fun _ hx => by simp [hx]

private abbrev USpace (u : Ultrafilter ℕ) (E : ℕ → Type*)
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] :=
  (∀ k, E k) ⧸ seqZero u E

private def vecClass {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    (x : ∀ k, E k) : USpace u E := Submodule.Quotient.mk x

private lemma vecClass_eq {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] (x y : ∀ k, E k) :
    (vecClass x : USpace u E) = vecClass y ↔ ∀ᶠ k in u, x k = y k := by
  rw [vecClass, vecClass, Submodule.Quotient.eq]
  change (∀ᶠ k in u, x k - y k = 0) ↔ _
  simp only [sub_eq_zero]

@[instance_reducible] private def uSpaceSMul (u : Ultrafilter ℕ) (E : ℕ → Type*)
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] :
    SMul (UField u) (USpace u E) where
  smul c x := Quotient.liftOn₂ c x
    (fun a v => vecClass fun k => a k • v k)
    (by
      intro a v b w hab hvw
      apply (vecClass_eq _ _).2
      have hvw' : ∀ᶠ k in u, v k = w k := by
        change (seqZero u E).quotientRel v w at hvw
        rw [Submodule.quotientRel_def] at hvw
        change (∀ᶠ k in u, v k - w k = 0) at hvw
        simpa only [sub_eq_zero] using hvw
      exact (hab.and hvw').mono fun _ ⟨h₁, h₂⟩ => by rw [h₁, h₂])

section Ultraproduct

attribute [local instance] uSpaceSMul

private lemma uSpace_smul {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    (a : ℕ → ℂ) (x : ∀ k, E k) :
    (a : UField u) • vecClass x = (vecClass fun k => a k • x k : USpace u E) := rfl

@[instance_reducible] private def uSpaceModule (u : Ultrafilter ℕ) (E : ℕ → Type*)
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] :
    Module (UField u) (USpace u E) where
  one_smul := by
    rintro ⟨x⟩
    change vecClass (fun k => (1 : ℂ) • x k) = vecClass x
    simp only [one_smul]
  mul_smul := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩
    change vecClass (fun k => (a k * b k) • x k) =
      vecClass (fun k => a k • b k • x k)
    simp only [mul_smul]
  smul_zero := by
    rintro ⟨a⟩
    change vecClass (fun k => a k • (0 : E k)) = vecClass 0
    simp only [smul_zero]
    rfl
  smul_add := by
    rintro ⟨a⟩ ⟨x⟩ ⟨y⟩
    change vecClass (fun k => a k • (x k + y k)) =
      vecClass (fun k => a k • x k + a k • y k)
    simp only [smul_add]
  add_smul := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩
    change vecClass (fun k => (a k + b k) • x k) =
      vecClass (fun k => a k • x k + b k • x k)
    simp only [add_smul]
  zero_smul := by
    rintro ⟨x⟩
    change vecClass (fun k => (0 : ℂ) • x k) = vecClass 0
    simp only [zero_smul]
    rfl

attribute [local instance] uSpaceModule

private def seqEnd {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    (T : ∀ k, Module.End ℂ (E k)) : Module.End (UField u) (USpace u E) where
  toFun := Quotient.lift (fun x => vecClass fun k => T k (x k)) (by
    intro x y hxy
    apply (vecClass_eq _ _).2
    have h : ∀ᶠ k in u, x k = y k := by
      change (seqZero u E).quotientRel x y at hxy
      rw [Submodule.quotientRel_def] at hxy
      change (∀ᶠ k in u, x k - y k = 0) at hxy
      simpa only [sub_eq_zero] using hxy
    exact h.mono fun _ h => by rw [h])
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    change vecClass (fun k => T k (x k + y k)) =
      vecClass (fun k => T k (x k) + T k (y k))
    simp only [map_add]
  map_smul' := by
    rintro ⟨a⟩ ⟨x⟩
    change vecClass (fun k => T k (a k • x k)) =
      vecClass (fun k => a k • T k (x k))
    simp only [map_smul]

private lemma seqEnd_apply {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    (T : ∀ k, Module.End ℂ (E k)) (x : ∀ k, E k) :
    seqEnd (u := u) T (vecClass x) = vecClass (fun k => T k (x k)) := rfl

private lemma poly_map_eval (u : Ultrafilter ℕ) (p : Polynomial (ℕ → ℂ)) (z : ℕ → ℂ) :
    (p.map (Germ.coeRingHom (u : Filter ℕ))).eval (z : UField u) =
      (fun k => (p.map (Pi.evalRingHom (fun _ : ℕ => ℂ) k)).eval (z k) : UField u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, hp, hq]
      rfl
  | monomial m a =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
      rfl

private theorem uFieldAlgClosed (u : Ultrafilter ℕ) : IsAlgClosed (UField u) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (Germ.coeRingHom (u : Filter ℕ))
    (show Function.Surjective (Germ.coeRingHom (u : Filter ℕ)) from Quot.mk_surjective) p
  let d := (q.map (Germ.coeRingHom (u : Filter ℕ))).natDegree
  have hd : 0 < d := hp.natDegree_pos
  have hc : (q.map (Germ.coeRingHom (u : Filter ℕ))).coeff d ≠ 0 := by
    change (q.map (Germ.coeRingHom (u : Filter ℕ))).coeff
      (q.map (Germ.coeRingHom (u : Filter ℕ))).natDegree ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  have he : ∀ᶠ k in u, (q.coeff d) k ≠ 0 := by
    rw [Polynomial.coeff_map] at hc
    exact (Ultrafilter.eventually_not).2 (fun h => hc (Germ.coe_eq.2 h))
  have hr : ∀ᶠ k in u, ∃ z : ℂ,
      (q.map (Pi.evalRingHom (fun _ : ℕ => ℂ) k)).eval z = 0 := by
    filter_upwards [he] with k hk
    apply Complex.exists_root
    apply lt_of_lt_of_le (show (0 : WithBot ℕ) < (d : WithBot ℕ) from
      WithBot.coe_lt_coe.mpr hd)
    apply Polynomial.le_degree_of_ne_zero
    simpa only [Polynomial.coeff_map, Pi.evalRingHom_apply] using hk
  let w : ℕ → ℂ := fun k =>
    if h : ∃ z : ℂ, (q.map (Pi.evalRingHom (fun _ : ℕ => ℂ) k)).eval z = 0
    then h.choose else 0
  refine ⟨(w : UField u), ?_⟩
  rw [poly_map_eval]
  apply Germ.coe_eq.2
  filter_upwards [hr] with k hk
  simpa only [w, dite_eq_left hk] using hk.choose_spec

private lemma vecClass_zero {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)] :
    (vecClass (0 : ∀ k, E k) : USpace u E) = 0 := rfl

private lemma vecClass_sum {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} (s : Finset ι) (x : ι → ∀ k, E k) :
    (vecClass (∑ i ∈ s, x i) : USpace u E) = ∑ i ∈ s, vecClass (x i) :=
  map_sum (seqZero u E).mkQ _ _

private lemma vecClass_sum_smul {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} [Fintype ι] (c : ι → ℕ → ℂ) (v : ι → ∀ k, E k) :
    (∑ i, (c i : UField u) • vecClass (v i)) =
      (vecClass (fun k => ∑ i, c i k • v i k) : USpace u E) := by
  simp only [uSpace_smul, ← vecClass_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply]

set_option linter.style.haveILetI false in
private lemma independent_transfer {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} [Finite ι] (v : ι → ∀ k, E k) :
    LinearIndependent (UField u) (fun i => (vecClass (v i) : USpace u E)) ↔
      ∀ᶠ k in u, LinearIndependent ℂ (fun i => v i k) := by
  classical
  letI := Fintype.ofFinite ι
  constructor
  · intro h
    by_contra hn
    have he : ∀ᶠ k in u, ¬ LinearIndependent ℂ (fun i => v i k) :=
      (Ultrafilter.eventually_not).2 hn
    have hw : ∀ k, ¬ LinearIndependent ℂ (fun i => v i k) →
        ∃ c : ι → ℂ, (∑ i, c i • v i k) = 0 ∧ ∃ i, c i ≠ 0 := by
      intro k hk
      exact Fintype.not_linearIndependent_iff.mp hk
    let c : ℕ → ι → ℂ := fun k =>
      if hk : ¬ LinearIndependent ℂ (fun i => v i k) then (hw k hk).choose else 0
    have hs : (∑ i, (fun k => c k i : UField u) •
        (vecClass (v i) : USpace u E)) = 0 := by
      rw [vecClass_sum_smul, ← vecClass_zero]
      apply (vecClass_eq _ _).2
      filter_upwards [he] with k hk
      exact by simpa only [c, dite_eq_left hk, Pi.zero_apply] using (hw k hk).choose_spec.1
    have hz : ∀ i, ∀ᶠ k in u, c k i = 0 := by
      intro i
      exact Germ.coe_eq.mp (Fintype.linearIndependent_iff.mp h _ hs i)
    have hall := Filter.eventually_all.2 hz
    obtain ⟨k, hk, hk'⟩ := (he.and hall).exists
    obtain ⟨i, hi⟩ := (hw k hk).choose_spec.2
    apply hi
    simpa only [c, dite_eq_left hk] using hk' i
  · intro he
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let a : ι → ℕ → ℂ := fun i => Quotient.out (c i)
    have ha : ∀ i, (a i : UField u) = c i := fun _ => Quotient.out_eq _
    have hs : (vecClass (fun k => ∑ i, a i k • v i k) : USpace u E) = 0 := by
      rw [← vecClass_sum_smul]
      simp only [ha, hc]
    have heq := (vecClass_eq _ _).mp hs
    apply (ha i).symm.trans
    apply Germ.coe_eq.2
    filter_upwards [he, heq] with k hk hs
    exact Fintype.linearIndependent_iff.mp hk _ hs i

set_option linter.style.haveILetI false in
private lemma span_transfer {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} [Finite ι] (v : ι → ∀ k, E k) (x : ∀ k, E k) :
    (vecClass x : USpace u E) ∈ Submodule.span (UField u) (Set.range fun i => vecClass (v i)) ↔
      ∀ᶠ k in u, x k ∈ Submodule.span ℂ (Set.range fun i => v i k) := by
  classical
  letI := Fintype.ofFinite ι
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (UField u)).mp hx
    let a : ι → ℕ → ℂ := fun i => Quotient.out (c i)
    have ha : ∀ i, (a i : UField u) = c i := fun _ => Quotient.out_eq _
    have hs : (vecClass (fun k => ∑ i, a i k • v i k) : USpace u E) = vecClass x := by
      rw [← vecClass_sum_smul]
      simpa only [ha] using hc
    filter_upwards [(vecClass_eq _ _).mp hs] with k hk
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => a i k, hk⟩
  · intro hx
    let a : ℕ → ι → ℂ := fun k =>
      if hk : x k ∈ Submodule.span ℂ (Set.range fun i => v i k)
      then ((Submodule.mem_span_range_iff_exists_fun ℂ).mp hk).choose else 0
    refine (Submodule.mem_span_range_iff_exists_fun (UField u)).mpr
      ⟨fun i => (fun k => a k i : UField u), ?_⟩
    rw [vecClass_sum_smul]
    apply (vecClass_eq _ _).mpr
    filter_upwards [hx] with k hk
    simpa only [a, dite_eq_left hk] using
      ((Submodule.mem_span_range_iff_exists_fun ℂ).mp hk).choose_spec

@[instance_reducible] private def uFieldStar (u : Ultrafilter ℕ) : StarRing (UField u) where
  star := Germ.map star
  star_involutive := by
    rintro ⟨a⟩
    change (fun k => star (star (a k)) : UField u) = (a : UField u)
    simp only [star_star]
  star_mul := by
    rintro ⟨a⟩ ⟨b⟩
    change (fun k => star (a k * b k) : UField u) =
      (fun k => star (b k) * star (a k) : UField u)
    simp only [star_mul]
  star_add := by
    rintro ⟨a⟩ ⟨b⟩
    change (fun k => star (a k + b k) : UField u) =
      (fun k => star (a k) + star (b k) : UField u)
    simp only [star_add]

private def uInner {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x y : USpace u E) : UField u :=
  Quotient.liftOn₂ x y (fun a b => (fun k => inner ℂ (a k) (b k) : UField u)) (by
    intro a b c d hac hbd
    apply Germ.coe_eq.2
    have ha : ∀ᶠ k in u, a k = c k :=
      (vecClass_eq a c).mp (Quotient.sound hac)
    have hb : ∀ᶠ k in u, b k = d k :=
      (vecClass_eq b d).mp (Quotient.sound hbd)
    exact (ha.and hb).mono fun _ ⟨h₁, h₂⟩ => by dsimp; rw [h₁, h₂])

private lemma uInner_self_zero {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x : USpace u E) : uInner x x = 0 ↔ x = 0 := by
  induction x using Quotient.inductionOn with | _ a => ?_
  change (fun k => inner ℂ (a k) (a k) : UField u) = 0 ↔ vecClass a = (0 : USpace u E)
  change (fun k => inner ℂ (a k) (a k) : UField u) =
    ((0 : ℕ → ℂ) : UField u) ↔ vecClass a = (vecClass 0 : USpace u E)
  rw [Germ.coe_eq, vecClass_eq]
  change (∀ᶠ k in u, inner ℂ (a k) (a k) = 0) ↔ (∀ᶠ k in u, a k = 0)
  simp only [inner_self_eq_zero]

private lemma uInner_zero_left {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x : USpace u E) : uInner 0 x = 0 := by
  induction x using Quotient.inductionOn with | _ a => ?_
  change (fun k => inner ℂ (0 : E k) (a k) : UField u) = 0
  simp only [inner_zero_left]
  rfl

private lemma uInner_zero_right {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x : USpace u E) : uInner x 0 = 0 := by
  induction x using Quotient.inductionOn with | _ a => ?_
  change (fun k => inner ℂ (a k) (0 : E k) : UField u) = 0
  simp only [inner_zero_right]
  rfl

private lemma uInner_add_left {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x y z : USpace u E) : uInner (x + y) z = uInner x z + uInner y z := by
  induction x using Quotient.inductionOn with | _ a => ?_
  induction y using Quotient.inductionOn with | _ b => ?_
  induction z using Quotient.inductionOn with | _ c => ?_
  change (fun k => inner ℂ (a k + b k) (c k) : UField u) =
    (fun k => inner ℂ (a k) (c k) + inner ℂ (b k) (c k) : UField u)
  simp only [inner_add_left]

private lemma uInner_add_right {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (x y z : USpace u E) : uInner x (y + z) = uInner x y + uInner x z := by
  induction x using Quotient.inductionOn with | _ a => ?_
  induction y using Quotient.inductionOn with | _ b => ?_
  induction z using Quotient.inductionOn with | _ c => ?_
  change (fun k => inner ℂ (a k) (b k + c k) : UField u) =
    (fun k => inner ℂ (a k) (b k) + inner ℂ (a k) (c k) : UField u)
  simp only [inner_add_right]

attribute [local instance] uFieldStar in
private lemma uInner_smul_left {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (c : UField u) (x y : USpace u E) : uInner (c • x) y = star c * uInner x y := by
  induction c using Quotient.inductionOn with | _ a => ?_
  induction x using Quotient.inductionOn with | _ b => ?_
  induction y using Quotient.inductionOn with | _ c => ?_
  change (fun k => inner ℂ (a k • b k) (c k) : UField u) =
    (fun k => star (a k) * inner ℂ (b k) (c k) : UField u)
  simp only [inner_smul_left, RCLike.star_def]

private lemma uInner_smul_right {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (c : UField u) (x y : USpace u E) : uInner x (c • y) = c * uInner x y := by
  induction c using Quotient.inductionOn with | _ a => ?_
  induction x using Quotient.inductionOn with | _ b => ?_
  induction y using Quotient.inductionOn with | _ c => ?_
  change (fun k => inner ℂ (b k) (a k • c k) : UField u) =
    (fun k => a k * inner ℂ (b k) (c k) : UField u)
  simp only [inner_smul_right]

private lemma uInner_seqEnd {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (T S : ∀ k, Module.End ℂ (E k))
    (h : ∀ k x y, inner ℂ (T k x) y = inner ℂ x (S k y))
    (x y : USpace u E) : uInner (seqEnd T x) y = uInner x (seqEnd S y) := by
  induction x using Quotient.inductionOn with | _ a => ?_
  induction y using Quotient.inductionOn with | _ b => ?_
  change (fun k => inner ℂ (T k (a k)) (b k) : UField u) =
    (fun k => inner ℂ (a k) (S k (b k)) : UField u)
  simp only [h]

private def commutativeEval {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (hT : ∀ i j, Commute (T i) (T j)) :
    MvPolynomial ι K →ₐ[K] Module.End K V := by
  let C := Algebra.adjoin K (Set.range T)
  have hc : (Set.range T).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hT i j
  letI : IsMulCommutative C := Algebra.isMulCommutative_adjoin K hc
  exact C.val.comp (MvPolynomial.aeval (R := K)
    (fun i => (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)))

private lemma commutativeEval_X {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (hT : ∀ i j, Commute (T i) (T j)) (i : ι) :
    commutativeEval T hT (MvPolynomial.X i) = T i := by
  simp [commutativeEval]

private def cyclicIdeal {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (v : V) : Ideal (MvPolynomial ι K) where
  carrier := {p | F p v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change F p v = 0 at hp
    change F q v = 0 at hq
    simp [hp, hq]
  smul_mem' := by
    intro p q hq
    change F q v = 0 at hq
    change F (p * q) v = 0
    rw [map_mul, mul_apply_eq_comp, hq, map_zero]

private def evalAtVector {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (v : V) : MvPolynomial ι K →ₗ[K] V :=
  (LinearMap.applyₗ v).comp F.toLinearMap

private lemma cyclicIdeal_radical {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (J : V → V → K)
    (hJ : ∀ x, J x x = 0 ↔ x = 0)
    (hJl : ∀ x, J 0 x = 0) (hJr : ∀ x, J x 0 = 0)
    (hF : ∀ p, ∃ q, ∀ x y, J (F p x) y = J x (F q y))
    (v : V) : (cyclicIdeal F v).IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by norm_num)).mpr
  intro p hp
  change F (p ^ 2) v = 0 at hp
  rw [map_pow, pow_two, mul_apply_eq_comp] at hp
  obtain ⟨q, hq⟩ := hF p
  have hc : ∀ x, F q (F p x) = F p (F q x) := by
    intro x
    change (F q * F p) x = (F p * F q) x
    rw [← map_mul, ← map_mul, mul_comm p q]
  have hzero : J (F q (F p v)) (F q (F p v)) = 0 := by
    rw [← hq, ← hc, hp, map_zero, hJl]
  have hh : F q (F p v) = 0 := (hJ _).mp hzero
  change F p v = 0
  apply (hJ _).mp
  rw [hq, hh, hJr]

private lemma polynomial_adjoints {K V ι : Type*} [Field K] [StarRing K]
    [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (J : V → V → K)
    (hJl : ∀ x y z, J (x + y) z = J x z + J y z)
    (hJr : ∀ x y z, J x (y + z) = J x y + J x z)
    (hSl : ∀ c x y, J (c • x) y = star c * J x y)
    (hSr : ∀ c x y, J x (c • y) = c * J x y)
    (τ : ι → ι)
    (hτ : ∀ i x y, J (F (MvPolynomial.X i) x) y = J x (F (MvPolynomial.X (τ i)) y)) :
    ∀ p, ∃ q, ∀ x y, J (F p x) y = J x (F q y) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨MvPolynomial.C (star a), ?_⟩
      intro x y
      simp only [MvPolynomial.C_eq_smul_one, map_smul, map_one,
        LinearMap.smul_apply, one_apply_eq_self]
      rw [hSl, hSr]
  | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      refine ⟨p' + q', ?_⟩
      intro x y
      simp only [map_add, LinearMap.add_apply, hJl, hJr, hp', hq']
  | mul_X p i hp =>
      obtain ⟨q, hq⟩ := hp
      refine ⟨MvPolynomial.X (τ i) * q, ?_⟩
      intro x y
      simp only [map_mul, mul_apply_eq_comp, hq, hτ]

private def word {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (l : List ι) : Module.End K V := (l.map T).prod

private lemma word_nil {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) : word T [] = 1 := rfl

private lemma word_cons {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (i : ι) (l : List ι) : word T (i :: l) = T i * word T l := rfl

private lemma word_append {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (l m : List ι) : word T (l ++ m) = word T l * word T m := by
  simp [word, List.prod_append]

private abbrev ShortWords (ι : Type*) (r : ℕ) := {l : List ι // l.length ≤ r}

private theorem shortWordsFinite (ι : Type*) [Finite ι] (r : ℕ) : Finite (ShortWords ι r) :=
  (List.finite_length_le ι r).to_subtype

section FiniteWords

attribute [local instance] shortWordsFinite

@[instance_reducible] private def shortWordsFintype (ι : Type*) [Finite ι] (r : ℕ) : Fintype (ShortWords ι r) :=
  Fintype.ofFinite _

private def ball {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) (r : ℕ) : Submodule K V :=
  Submodule.span K (Set.range fun l : ShortWords ι r => word T l.val v)

private theorem ballFinite {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (T : ι → Module.End K V) (v : V) (r : ℕ) : Module.Finite K (ball T v r) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

attribute [local instance] ballFinite

private lemma word_mem_ball {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) {r : ℕ} (l : List ι) (hl : l.length ≤ r) :
    word T l v ∈ ball T v r := Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

private lemma root_mem_ball {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) (r : ℕ) : v ∈ ball T v r :=
  word_mem_ball T v [] (Nat.zero_le r)

private lemma ball_mono {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) {r s : ℕ} (h : r ≤ s) : ball T v r ≤ ball T v s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  exact word_mem_ball T v l.val (l.property.trans h)

private lemma word_ball {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) (l : List ι) {r : ℕ} {x : V} (hx : x ∈ ball T v r) :
    word T l x ∈ ball T v (l.length + r) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [← mul_apply_eq_comp, ← word_append]
      exact word_mem_ball T v (l ++ m.val) (by
        simpa only [List.length_append] using Nat.add_le_add_left m.property l.length)
  | zero => simpa only [map_zero] using (ball T v (l.length + r)).zero_mem
  | add x y hx hy hx' hy' => simpa only [map_add] using
      (ball T v (l.length + r)).add_mem hx' hy'
  | smul c x hx hx' => simpa only [map_smul] using
      (ball T v (l.length + r)).smul_mem c hx'

private def localComm {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) (r : ℕ) : Prop :=
  ∀ l : List ι, l.length ≤ r → ∀ i j, T i (T j (word T l v)) = T j (T i (word T l v))

private lemma localComm_mono {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : ι → Module.End K V} {v : V} {r s : ℕ} (h : localComm T v s) (hrs : r ≤ s) :
    localComm T v r := fun l hl => h l (hl.trans hrs)

private def allCommSpace {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) : Submodule K V :=
  ⨅ l : List ι, ⨅ i, ⨅ j, LinearMap.ker ((T i * T j - T j * T i) * word T l)

private lemma mem_allCommSpace {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) :
    v ∈ allCommSpace T ↔ ∀ l i j, T i (T j (word T l v)) = T j (T i (word T l v)) := by
  simp [allCommSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    mul_apply_eq_comp, LinearMap.sub_apply, sub_eq_zero]

private lemma allComm_invariant {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (i : ι) {v : V} (hv : v ∈ allCommSpace T) :
    T i v ∈ allCommSpace T := by
  rw [mem_allCommSpace] at hv ⊢
  intro l j k
  simpa only [word_append, word_cons, word_nil, mul_one, mul_apply_eq_comp] using hv (l ++ [i]) j k

private def restrictComm {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (i : ι) : Module.End K (allCommSpace T) :=
  (T i).restrict (fun _ => allComm_invariant T i)

private lemma restrictComm_commute {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (i j : ι) : Commute (restrictComm T i) (restrictComm T j) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (mem_allCommSpace T v.val).mp v.property [] i j

private lemma word_seqEnd {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} (T : ∀ k, ι → Module.End ℂ (E k)) (l : List ι) (v : ∀ k, E k) :
    word (fun i => seqEnd (u := u) (fun k => T k i)) l (vecClass v) =
      vecClass (fun k => word (T k) l (v k)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [word_cons, mul_apply_eq_comp, ih, seqEnd_apply]

set_option linter.style.haveILetI false in
private lemma span_finrank_transfer {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} [Finite ι] (v : ι → ∀ k, E k) :
    ∀ᶠ k in u, Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => v i k)) =
      Module.finrank (UField u)
        (Submodule.span (UField u) (Set.range fun i => (vecClass (v i) : USpace u E))) := by
  classical
  letI := Fintype.ofFinite ι
  let W := Submodule.span (UField u) (Set.range fun i => (vecClass (v i) : USpace u E))
  haveI : Module.Finite (UField u) W :=
    Module.Finite.span_of_finite (UField u) (Set.finite_range _)
  obtain ⟨b, hb, hsp, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (UField u)
    (Set.range fun i => (vecClass (v i) : USpace u E))
  choose t ht using hb
  have hind : ∀ᶠ k in u, LinearIndependent ℂ (fun i => v (t i) k) := by
    apply (independent_transfer (fun i => v (t i))).mp
    simpa only [ht] using hli
  have hsp' : ∀ j, ∀ᶠ k in u,
      v j k ∈ Submodule.span ℂ (Set.range fun i => v (t i) k) := by
    intro j
    apply (span_transfer (fun i => v (t i)) (v j)).mp
    simp only [ht, hsp]
    exact Submodule.subset_span ⟨j, rfl⟩
  filter_upwards [hind, Filter.eventually_all.mpr hsp'] with k hk hk'
  have heq : Submodule.span ℂ (Set.range fun i => v i k) =
      Submodule.span ℂ (Set.range fun i => v (t i) k) := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hk' j)
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨t j, rfl⟩)
  rw [heq, finrank_span_eq_card hk, Fintype.card_fin]

private lemma ball_finrank_transfer {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} [Finite ι] (T : ∀ k, ι → Module.End ℂ (E k)) (v : ∀ k, E k) (r : ℕ) :
    ∀ᶠ k in u, Module.finrank ℂ (ball (T k) (v k) r) =
      Module.finrank (UField u)
        (ball (fun i => seqEnd (u := u) (fun k => T k i)) (vecClass v) r) := by
  unfold ball
  have heq : (fun l : ShortWords ι r =>
      word (fun i => seqEnd (u := u) (fun k => T k i)) l.val (vecClass v)) =
      (fun l : ShortWords ι r => (vecClass fun k => word (T k) l.val (v k) : USpace u E)) := by
    funext l
    exact word_seqEnd T l.val v
  rw [heq]
  exact span_finrank_transfer (u := u) (fun l : ShortWords ι r => fun k => word (T k) l.val (v k))

private lemma localComm_limit {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {ι : Type*} (T : ∀ k, ι → Module.End ℂ (E k)) (v : ∀ k, E k)
    (h : ∀ r, ∀ᶠ k in u, localComm (T k) (v k) r) :
    (vecClass v : USpace u E) ∈ allCommSpace (fun i => seqEnd (fun k => T k i)) := by
  rw [mem_allCommSpace]
  intro l i j
  simp only [word_seqEnd, seqEnd_apply]
  apply (vecClass_eq _ _).mpr
  exact (h l.length).mono fun k hk => hk l le_rfl i j

private def factorRange {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    LinearMap.range f →ₗ[K] W :=
  ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap

private lemma factorRange_apply {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W) (h : LinearMap.ker f ≤ LinearMap.ker g) (x : U) :
    factorRange f g h ⟨f x, f.mem_range_self x⟩ = g x := by
  change (LinearMap.ker f).liftQ g h (f.quotKerEquivRange.symm ⟨f x, f.mem_range_self x⟩) = g x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

private lemma evaluations_separate {K V ι : Type*} [Field K] [IsAlgClosed K] [Finite ι]
    [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (v : V)
    (hI : (cyclicIdeal F v).IsRadical) (P : Submodule K (MvPolynomial ι K)) :
    ∃ ev : (MvPolynomial.zeroLocus K (cyclicIdeal F v)) →
        Module.Dual K (LinearMap.range ((evalAtVector F v).comp P.subtype)),
      (∀ z p, ev z ⟨((evalAtVector F v).comp P.subtype) p, ⟨p, rfl⟩⟩ =
        MvPolynomial.aeval z.val p.val) ∧
      ∀ x, (∀ z, ev z x = 0) → x = 0 := by
  let f := (evalAtVector F v).comp P.subtype
  have hker : ∀ z : MvPolynomial.zeroLocus K (cyclicIdeal F v),
      LinearMap.ker f ≤ LinearMap.ker ((MvPolynomial.aeval z.val).toLinearMap.comp P.subtype) := by
    intro z p hp
    exact z.property p.val hp
  let ev := fun z => factorRange f ((MvPolynomial.aeval z.val).toLinearMap.comp P.subtype) (hker z)
  refine ⟨ev, ?_, ?_⟩
  · intro z p
    exact factorRange_apply _ _ _ p
  · intro x hx
    obtain ⟨p, hp⟩ := x.property
    have hpI : p.val ∈ MvPolynomial.vanishingIdeal K
        (MvPolynomial.zeroLocus K (cyclicIdeal F v)) := by
      intro z hz
      specialize hx ⟨z, hz⟩
      have heq : x = ⟨f p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
      rw [heq] at hx
      change factorRange f _ (hker ⟨z, hz⟩) ⟨f p, ⟨p, rfl⟩⟩ = 0 at hx
      rw [factorRange_apply] at hx
      exact hx
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hpI
    apply Subtype.ext
    exact hp.symm.trans hpI

private lemma finite_separating_coordinates {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (L : Z → Module.Dual K V)
    (hL : ∀ x, (∀ z, L z x = 0) → x = 0) :
    ∃ z : Fin (Module.finrank K V) → Z,
      Function.Bijective (LinearMap.pi (fun i => L (z i))) := by
  classical
  have hspan : Submodule.span K (Set.range L) = ⊤ := by
    apply top_unique
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hz : x = 0 := hL x (by
      intro z
      exact ((Submodule.mem_iInf _).mp hx z))
    rw [hz]
    exact (LinearMap.ker f).zero_mem
  have hdim : Module.finrank K (Submodule.span K (Set.range L)) = Module.finrank K V := by
    rw [hspan, finrank_top, Subspace.dual_finrank_eq]
  have hbases := Submodule.exists_fun_fin_finrank_span_eq K (Set.range L)
  rw [hdim] at hbases
  obtain ⟨b, hb, hsp, hli⟩ := hbases
  choose z hz using hb
  let φ := LinearMap.pi fun i => L (z i)
  have hi : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    apply (Submodule.mem_bot K).mpr
    apply hL x
    intro a
    have hbz : ∀ i, b i x = 0 := by
      intro i
      rw [← hz i]
      exact congrFun hx i
    have hall : ∀ f ∈ Submodule.span K (Set.range b), f x = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf => obtain ⟨i, rfl⟩ := hf; exact hbz i
      | zero => rfl
      | add f g hf hg hf' hg' => simp only [LinearMap.add_apply, hf', hg', add_zero]
      | smul c f hf hf' => simp only [LinearMap.smul_apply, hf', smul_zero]
    apply hall
    rw [hsp, hspan]
    exact Submodule.mem_top
  refine ⟨z, hi, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  simp only [Module.finrank_pi, Fintype.card_fin]

private def polynomialWord {K ι : Type*} [Field K] (l : List ι) : MvPolynomial ι K :=
  (l.map MvPolynomial.X).prod

private def polynomialBall (K ι : Type*) [Field K] (r : ℕ) : Submodule K (MvPolynomial ι K) :=
  Submodule.span K (Set.range fun l : ShortWords ι r => polynomialWord l.val)

private theorem polynomialBallFinite (K ι : Type*) [Field K] [Finite ι] (r : ℕ) :
    Module.Finite K (polynomialBall K ι r) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

private lemma eval_polynomialWord {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (l : List ι) :
    F (polynomialWord l) = word (fun i => F (MvPolynomial.X i)) l := by
  simp only [polynomialWord, word, map_list_prod, List.map_map, Function.comp_def]

private lemma polynomialBall_mono {K ι : Type*} [Field K] {r s : ℕ} (h : r ≤ s) :
    polynomialBall K ι r ≤ polynomialBall K ι s := by
  apply Submodule.span_mono
  rintro _ ⟨l, rfl⟩
  exact ⟨⟨l.val, l.property.trans h⟩, rfl⟩

private lemma X_mul_polynomialBall {K ι : Type*} [Field K] (i : ι) {r : ℕ}
    {p : MvPolynomial ι K} (hp : p ∈ polynomialBall K ι r) :
    MvPolynomial.X i * p ∈ polynomialBall K ι (r + 1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨l, rfl⟩ := hp
      apply Submodule.subset_span
      refine ⟨⟨i :: l.val, Nat.succ_le_succ l.property⟩, rfl⟩
  | zero => simpa only [mul_zero] using (polynomialBall K ι (r + 1)).zero_mem
  | add p q hp hq hp' hq' =>
      simpa only [mul_add] using (polynomialBall K ι (r + 1)).add_mem hp' hq'
  | smul c p hp hp' =>
      simpa only [mul_smul_comm] using (polynomialBall K ι (r + 1)).smul_mem c hp'

private lemma eval_polynomialBall_range {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (v : V) (r : ℕ) :
    LinearMap.range ((evalAtVector F v).comp (polynomialBall K ι r).subtype) =
      ball (fun i => F (MvPolynomial.X i)) v r := by
  rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [polynomialBall, LinearMap.map_span]
  rw [← Set.range_comp]
  simp only [Function.comp_def, evalAtVector, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply, eval_polynomialWord, ball]

private def completable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (v : V) (r : ℕ) : Prop :=
  ∃ B : ι → Module.End K (ball T v (r + 1)),
    (∀ i j, Commute (B i) (B j)) ∧
    ∀ (i : ι) (x : ball T v (r + 1)), x.val ∈ ball T v r → (B i x).val = T i x.val

set_option linter.style.haveILetI false in
private lemma completion_of_radical {K V ι : Type*} [Field K] [IsAlgClosed K] [Finite ι]
    [AddCommGroup V] [Module K V]
    (F : MvPolynomial ι K →ₐ[K] Module.End K V) (v : V)
    (hI : (cyclicIdeal F v).IsRadical) (r : ℕ) :
    completable (fun i => F (MvPolynomial.X i)) v r := by
  classical
  let P := polynomialBall K ι (r + 1)
  let f := (evalAtVector F v).comp P.subtype
  let W := LinearMap.range f
  have hW : W = ball (fun i => F (MvPolynomial.X i)) v (r + 1) :=
    eval_polynomialBall_range F v (r + 1)
  haveI : Module.Finite K W :=
    letI := polynomialBallFinite K ι (r + 1)
    Module.Finite.range f
  obtain ⟨ev, hev, hsep⟩ := evaluations_separate F v hI P
  obtain ⟨z, hz⟩ := finite_separating_coordinates ev hsep
  let e : W ≃ₗ[K] (Fin (Module.finrank K W) → K) :=
    LinearEquiv.ofBijective (LinearMap.pi fun i => ev (z i)) hz
  let D : ι → Module.End K (Fin (Module.finrank K W) → K) :=
    fun i => LinearMap.pi fun j => (z j).val i • LinearMap.proj j
  let B : ι → Module.End K W := fun i =>
    e.symm.toLinearMap.comp ((D i).comp e.toLinearMap)
  have hc : ∀ i j, Commute (B i) (B j) := by
    intro i j
    apply LinearMap.ext
    intro x
    apply e.injective
    ext k
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      mul_apply_eq_comp, D, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    ring
  let inc : polynomialBall K ι r → P := fun p =>
    ⟨p.val, polynomialBall_mono (Nat.le_succ r) p.property⟩
  have hmatch : ∀ i (p : polynomialBall K ι r),
      (B i ⟨f (inc p), f.mem_range_self (inc p)⟩).val =
        F (MvPolynomial.X i) (F p.val v) := by
    intro i p
    let q : P := ⟨MvPolynomial.X i * p.val, X_mul_polynomialBall i p.property⟩
    let p' : P := inc p
    have heq : B i ⟨f p', f.mem_range_self p'⟩ = ⟨f q, f.mem_range_self q⟩ := by
      apply e.injective
      ext j
      change (e (B i ⟨f p', f.mem_range_self p'⟩)) j = _
      simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      change (z j).val i * ev (z j) ⟨f p', f.mem_range_self p'⟩ =
        ev (z j) ⟨f q, f.mem_range_self q⟩
      rw [hev, hev]
      simp only [q, map_mul, MvPolynomial.aeval_X]
      rfl
    change (B i ⟨f p', f.mem_range_self p'⟩).val = _
    rw [heq]
    change F (MvPolynomial.X i * p.val) v = _
    rw [map_mul, mul_apply_eq_comp]
  unfold completable
  let eW : W ≃ₗ[K] ball (fun i => F (MvPolynomial.X i)) v (r + 1) :=
    LinearEquiv.ofEq _ _ hW
  refine ⟨fun i => eW.toLinearMap.comp ((B i).comp eW.symm.toLinearMap), ?_, ?_⟩
  · intro i j
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact congrArg eW (LinearMap.congr_fun (hc i j) (eW.symm x))
  · intro i x hx
    rw [← eval_polynomialBall_range F v r] at hx
    obtain ⟨p, hp⟩ := hx
    have hxp : (eW.symm x).val = F p.val v := hp.symm
    change (B i (eW.symm x)).val = F (MvPolynomial.X i) x.val
    have hxeq : eW.symm x = ⟨f (inc p), f.mem_range_self (inc p)⟩ :=
      Subtype.ext hxp
    rw [hxeq, hmatch]
    exact congrArg (F (MvPolynomial.X i)) hp

private lemma polynomialWord_monomial {K ι : Type*} [Field K] [DecidableEq ι] (l : List ι) :
    (polynomialWord l : MvPolynomial ι K) = MvPolynomial.monomial (l : Multiset ι).toFinsupp 1 := by
  induction l with
  | nil =>
      change (1 : MvPolynomial ι K) = MvPolynomial.monomial 0 1
      exact MvPolynomial.one_def
  | cons i l ih =>
      change MvPolynomial.X i * polynomialWord l = _
      rw [ih]
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have h : (Multiset.toFinsupp ((i :: l : List ι) : Multiset ι)) =
          Finsupp.single i 1 + Multiset.toFinsupp (l : Multiset ι) := by
        ext j
        simp only [Multiset.toFinsupp_apply, Multiset.coe_count, List.count_cons,
          Finsupp.add_apply, Finsupp.single_apply]
        by_cases hji : j = i
        · subst j
          simp [Nat.add_comm]
        · simp [Ne.symm hji]
      rw [h]

private lemma polynomialWord_degree {K ι : Type*} [Field K] (l : List ι) :
    (polynomialWord l : MvPolynomial ι K).totalDegree = l.length := by
  classical
  rw [polynomialWord_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  exact Multiset.toFinsupp_sum_eq (l : Multiset ι)

private lemma monomial_word {K ι : Type*} [Field K] (s : ι →₀ ℕ) :
    ∃ l : List ι, l.length = s.degree ∧
      (polynomialWord l : MvPolynomial ι K) = MvPolynomial.monomial s 1 := by
  classical
  refine ⟨s.toMultiset.toList, ?_, ?_⟩
  · rw [Multiset.length_toList, Finsupp.card_toMultiset]
    rfl
  · rw [polynomialWord_monomial]
    simp

private lemma polynomialBall_eq_degree (K ι : Type*) [Field K] (r : ℕ) :
    polynomialBall K ι r = MvPolynomial.restrictTotalDegree ι K r := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change polynomialWord l.val ∈ MvPolynomial.restrictTotalDegree ι K r
    rw [MvPolynomial.mem_restrictTotalDegree, polynomialWord_degree]
    exact l.property
  · intro p hp
    rw [MvPolynomial.mem_restrictTotalDegree] at hp
    rw [p.as_sum]
    apply (polynomialBall K ι r).sum_mem
    intro s hs
    obtain ⟨l, hl, hword⟩ := monomial_word (K := K) s
    have hd : l.length ≤ r := hl.trans_le ((MvPolynomial.le_totalDegree hs).trans hp)
    have hm : (MvPolynomial.monomial s (1 : K)) ∈ polynomialBall K ι r := by
      rw [← hword]
      exact Submodule.subset_span ⟨⟨l, hd⟩, rfl⟩
    simpa only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using
      (polynomialBall K ι r).smul_mem (p.coeff s) hm

private def standardMonomials {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n →₀ ℕ) :=
  {s | ∀ p ∈ I, p ≠ 0 → ¬ MonomialOrder.degLex.degree p ≤ s}

private lemma standard_lower {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : IsLowerSet (standardMonomials I) := by
  intro a b hab hb p hp hp0 hpa
  exact hb p hp hp0 (hpa.trans hab)

private def standardTrunc {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) : Set (Fin n →₀ ℕ) :=
  {s | s ∈ standardMonomials I ∧ s.degree ≤ r}

private theorem standardTruncFinite {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) : Finite (standardTrunc I r) :=
  ((Finsupp.finite_of_degree_le r).subset (t := standardTrunc I r) (fun _ h => h.2)).to_subtype

attribute [local instance] standardTruncFinite in
@[instance_reducible] private def standardTruncFintype {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) : Fintype (standardTrunc I r) :=
  Fintype.ofFinite _

private lemma standard_remainder {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    ∃ q : MvPolynomial (Fin n) K,
      p - q ∈ I ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ s ∈ q.support, s ∈ standardMonomials I := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.degLex
  let S := {p : MvPolynomial (Fin n) K | p ∈ I ∧ p ≠ 0}
  obtain ⟨g, q, heq, hdeg, hrem⟩ := m.div_set (B := S)
    (by intro b hb; exact isUnit_iff_ne_zero.mpr (m.leadingCoeff_eq_zero_iff.not.mpr hb.2)) p
  let t := Finsupp.linearCombination (MvPolynomial (Fin n) K) (fun b : S => b.val) g
  have htI : t ∈ I := by
    change g.sum (fun b c => c • b.val) ∈ I
    exact I.sum_mem fun b hb => I.smul_mem _ b.property.1
  have htdeg : m.toSyn (m.degree t) ≤ m.toSyn (m.degree p) := by
    change m.toSyn (m.degree (∑ b ∈ g.support, g b • b.val)) ≤ _
    apply m.degree_sum_le.trans
    apply Finset.sup_le
    intro b hb
    simpa only [smul_eq_mul, mul_comm (g b) b.val] using hdeg b
  have hqeq : q = p - t := by rw [heq]; exact (add_sub_cancel_left t q).symm
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hqeq, sub_sub_cancel]
    exact htI
  · apply MvPolynomial.degLex_totalDegree_monotone
    rw [hqeq]
    exact m.degree_sub_le.trans (sup_le le_rfl htdeg)
  · intro s hs b hb hb0
    exact hrem s hs b ⟨hb, hb0⟩

private lemma standard_no_kernel {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K)
    (hp : ∀ s ∈ p.support, s ∈ standardMonomials I) (hI : p ∈ I) : p = 0 := by
  by_contra hp0
  exact hp (MonomialOrder.degLex.degree p) (MonomialOrder.degLex.degree_mem_support hp0)
    p hI hp0 le_rfl

attribute [local instance] standardTruncFintype in
private lemma ball_finrank_standard {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (F : MvPolynomial (Fin n) K →ₐ[K] Module.End K V) (v : V) (r : ℕ) :
    Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v r) =
      Fintype.card (standardTrunc (cyclicIdeal F v) r) := by
  classical
  let I := cyclicIdeal F v
  let P := MvPolynomial.restrictSupport K (standardTrunc I r)
  let f := (evalAtVector F v).comp P.subtype
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro p hp
    apply (Submodule.mem_bot K).mpr
    apply Subtype.ext
    apply standard_no_kernel I p.val
    · intro s hs
      exact (p.property hs).1
    · exact hp
  have hr : LinearMap.range f = ball (fun i => F (MvPolynomial.X i)) v r := by
    rw [← eval_polynomialBall_range F v r, polynomialBall_eq_degree]
    apply le_antisymm
    · rintro x ⟨p, rfl⟩
      refine ⟨⟨p.val, ?_⟩, rfl⟩
      exact fun s hs => (p.property hs).2
    · rintro x ⟨p, rfl⟩
      obtain ⟨q, hqI, hqd, hqs⟩ := standard_remainder I p.val
      have hqP : q ∈ P := by
        intro s hs
        refine ⟨hqs s hs, ?_⟩
        exact (MvPolynomial.le_totalDegree hs).trans
          (hqd.trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property))
      refine ⟨⟨q, hqP⟩, ?_⟩
      change F q v = F p.val v
      change F (p.val - q) v = 0 at hqI
      exact (sub_eq_zero.mp (by simpa only [map_sub, LinearMap.sub_apply] using hqI)).symm
  rw [← hr, LinearMap.finrank_range_of_inj hi]
  exact Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _)

private def lowerTrunc {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Set (Fin n →₀ ℕ) :=
  {a | a ∈ S ∧ a.degree ≤ r}

private theorem lowerTruncFinite {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Finite (lowerTrunc S r) :=
  ((Finsupp.finite_of_degree_le r).subset (t := lowerTrunc S r) (fun _ h => h.2)).to_subtype

@[instance_reducible] private def lowerTruncFintype {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Fintype (lowerTrunc S r) :=
  @Fintype.ofFinite _ (lowerTruncFinite S r)

private def lowerLayer {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Set (Fin n →₀ ℕ) :=
  {a | a ∈ S ∧ a.degree = r}

private theorem lowerLayerFinite {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Finite (lowerLayer S r) :=
  ((Finsupp.finite_of_degree_eq r).subset (t := lowerLayer S r) (fun _ h => h.2)).to_subtype

@[instance_reducible] private def lowerLayerFintype {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) : Fintype (lowerLayer S r) :=
  @Fintype.ofFinite _ (lowerLayerFinite S r)

private lemma degree_update (n : ℕ) (a : Fin n →₀ ℕ) (i : Fin n) (t : ℕ) :
    (a.update i t).degree + a i = a.degree + t := by
  exact Finsupp.sum_update_add a i t (fun _ m => m) (fun _ => rfl) (fun _ _ _ => rfl)

section LowerSetGrowth

attribute [local instance] lowerTruncFintype lowerLayerFintype

private lemma lower_layer_bound {n : ℕ} (S : Set (Fin n →₀ ℕ)) (hS : IsLowerSet S) (r : ℕ) :
    (r + 1) * Fintype.card (lowerLayer S (r + 1)) ≤
      n * Fintype.card (lowerTrunc S r) := by
  classical
  let D := Σ a : lowerLayer S (r + 1), Σ i : Fin n, Fin (a.val i)
  let f : D → lowerTrunc S r × Fin n := fun ⟨a, i, t⟩ =>
    (⟨a.val.update i t.val, by
      constructor
      · apply hS (a := a.val) (b := a.val.update i t.val) ?_ a.property.1
        intro j
        by_cases hj : j = i
        · subst j
          simp only [Finsupp.update_apply]
          exact Nat.le_of_lt t.isLt
        · simp [Finsupp.update_apply, hj]
      · have hd := degree_update n a.val i t.val
        have ha := a.property.2
        omega⟩, i)
  have hf : Function.Injective f := by
    rintro ⟨a, i, t⟩ ⟨b, j, s⟩ heq
    have hij : i = j := congrArg Prod.snd heq
    subst j
    have hab : a.val.update i t.val = b.val.update i s.val :=
      congrArg (fun p => p.1.val) heq
    have hts : t.val = s.val := by
      have := congrArg (fun p => p i) hab
      simpa using this
    have hai : a.val i = b.val i := by
      have ha := degree_update n a.val i t.val
      have hb := degree_update n b.val i s.val
      rw [a.property.2] at ha
      rw [b.property.2, ← hab, ← hts] at hb
      omega
    have ha : a = b := by
      apply Subtype.ext
      ext k
      by_cases hk : k = i
      · subst k; exact hai
      · have := congrArg (fun p => p k) hab
        simpa only [Finsupp.update_apply, ite_eq_right hk] using this
    subst b
    have ht : t = s := Fin.ext hts
    subst s
    rfl
  have hc := Fintype.card_le_of_injective f hf
  have hd : Fintype.card D = (r + 1) * Fintype.card (lowerLayer S (r + 1)) := by
    simp only [D, Fintype.card_sigma, Fintype.card_fin]
    simp_rw [← Finsupp.degree_eq_sum, fun a : lowerLayer S (r + 1) => a.property.2]
    simp [mul_comm]
  rw [hd, Fintype.card_prod, Fintype.card_fin] at hc
  simpa only [mul_comm] using hc

private lemma lower_trunc_step {n : ℕ} (S : Set (Fin n →₀ ℕ)) (r : ℕ) :
    Fintype.card (lowerTrunc S (r + 1)) =
      Fintype.card (lowerTrunc S r) + Fintype.card (lowerLayer S (r + 1)) := by
  classical
  let e : lowerTrunc S (r + 1) ≃ lowerTrunc S r ⊕ lowerLayer S (r + 1) :=
    { toFun := fun a => if h : a.val.degree ≤ r then Sum.inl ⟨a.val, a.property.1, h⟩
        else Sum.inr ⟨a.val, a.property.1, by have := a.property.2; omega⟩
      invFun := fun a => match a with
        | Sum.inl b => ⟨b.val, b.property.1, b.property.2.trans (Nat.le_succ r)⟩
        | Sum.inr b => ⟨b.val, b.property.1, b.property.2.le⟩
      left_inv := by intro a; dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (a | a)
        · simp only [dite_eq_left a.property.2]
        · dsimp only
          rw [dite_eq_right (by have := a.property.2; omega)] }
  exact (Fintype.card_congr e).trans Fintype.card_sum

private lemma lower_trunc_mono {n : ℕ} (S : Set (Fin n →₀ ℕ)) {r s : ℕ} (h : r ≤ s) :
    Fintype.card (lowerTrunc S r) ≤ Fintype.card (lowerTrunc S s) := by
  apply Fintype.card_le_of_injective
    (fun a : lowerTrunc S r => (⟨a.val, a.property.1, a.property.2.trans h⟩ : lowerTrunc S s))
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun a : lowerTrunc S s => a.val) hab

private lemma lower_trunc_double {n : ℕ} (S : Set (Fin n →₀ ℕ)) (hS : IsLowerSet S) (r : ℕ) :
    Fintype.card (lowerTrunc S (2 * r)) ≤ 2 ^ n * Fintype.card (lowerTrunc S r) := by
  classical
  let half : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun a => a.mapRange (· / 2) (by rfl)
  have hh : ∀ a, half a ≤ a := by
    intro a i
    exact Nat.div_le_self (a i) 2
  have hd : ∀ a, 2 * (half a).degree ≤ a.degree := by
    intro a
    simp only [Finsupp.degree_eq_sum, Finset.mul_sum, half, Finsupp.mapRange_apply]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_div_le (a i) 2
  let f : lowerTrunc S (2 * r) → lowerTrunc S r × (Fin n → Fin 2) := fun a =>
    (⟨half a.val, hS (hh a.val) a.property.1, by
      have h := hd a.val
      have h' := a.property.2
      omega⟩,
      fun i => ⟨a.val i % 2, Nat.mod_lt _ (by omega)⟩)
  have hi : Function.Injective f := by
    intro a b hab
    have hh' : half a.val = half b.val := congrArg (fun p => p.1.val) hab
    have hr : ∀ i, a.val i % 2 = b.val i % 2 := fun i => congrArg (fun p => (p.2 i).val) hab
    apply Subtype.ext
    ext i
    have hd' : a.val i / 2 = b.val i / 2 := congrArg (fun a => a i) hh'
    have h₁ := Nat.mod_add_div (a.val i) 2
    have h₂ := Nat.mod_add_div (b.val i) 2
    rw [hd', hr i] at h₁
    omega
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm] using hc

private lemma lower_trunc_growth {n : ℕ} (S : Set (Fin n →₀ ℕ)) (hS : IsLowerSet S)
    (r s : ℕ) (hs : s ≤ r) :
    (r + 1) * Fintype.card (lowerTrunc S (r + s)) ≤
      (r + 1 + n * s * 2 ^ n) * Fintype.card (lowerTrunc S r) := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs' : s ≤ r := Nat.le_trans (Nat.le_succ s) hs
      have hrec := ih hs'
      have hb := lower_layer_bound S hS (r + s)
      have hd := (lower_trunc_mono S (show r + s ≤ 2 * r by omega)).trans
        (lower_trunc_double S hS r)
      have hr : (r + 1) * Fintype.card (lowerLayer S (r + s + 1)) ≤
          n * (2 ^ n * Fintype.card (lowerTrunc S r)) := by
        calc
          _ ≤ (r + s + 1) * Fintype.card (lowerLayer S (r + s + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          _ ≤ n * Fintype.card (lowerTrunc S (r + s)) := hb
          _ ≤ _ := Nat.mul_le_mul_left n hd
      rw [← Nat.add_assoc r s 1, lower_trunc_step, Nat.mul_add]
      nlinarith

private lemma cyclic_ball_boundary {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (F : MvPolynomial (Fin n) K →ₐ[K] Module.End K V) (v : V) (r : ℕ) :
    (r + 1) * Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v (r + 1)) ≤
      (r + 1 + n) * Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v r) := by
  simp only [ball_finrank_standard]
  change (r + 1) * Fintype.card (lowerTrunc (standardMonomials (cyclicIdeal F v)) (r + 1)) ≤
    (r + 1 + n) * Fintype.card (lowerTrunc (standardMonomials (cyclicIdeal F v)) r)
  rw [lower_trunc_step]
  have h := lower_layer_bound (standardMonomials (cyclicIdeal F v)) (standard_lower _) r
  nlinarith

private lemma cyclic_ball_double {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (F : MvPolynomial (Fin n) K →ₐ[K] Module.End K V) (v : V) (r : ℕ) :
    Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v (2 * r)) ≤
      2 ^ n * Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v r) := by
  simp only [ball_finrank_standard]
  exact lower_trunc_double _ (standard_lower _) r

private lemma cyclic_ball_growth {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (F : MvPolynomial (Fin n) K →ₐ[K] Module.End K V) (v : V)
    (r s : ℕ) (hs : s ≤ r) :
    (r + 1) * Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v (r + s)) ≤
      (r + 1 + n * s * 2 ^ n) * Module.finrank K (ball (fun i => F (MvPolynomial.X i)) v r) := by
  simp only [ball_finrank_standard]
  exact lower_trunc_growth _ (standard_lower _) r s hs

end LowerSetGrowth

private lemma intertwine_word {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (T : ι → Module.End K V) (U : ι → Module.End K W) (f : V →ₗ[K] W)
    (h : ∀ i x, f (T i x) = U i (f x)) (l : List ι) (v : V) :
    f (word T l v) = word U l (f v) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [word_cons, mul_apply_eq_comp, h, ih]

private lemma ball_map {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (T : ι → Module.End K V) (U : ι → Module.End K W) (f : V →ₗ[K] W)
    (h : ∀ i x, f (T i x) = U i (f x)) (v : V) (r : ℕ) :
    (ball T v r).map f = ball U (f v) r := by
  rw [ball, LinearMap.map_span, ← Set.range_comp]
  simp only [Function.comp_def, intertwine_word T U f h, ball]

private def ballEquiv {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (T : ι → Module.End K V) (U : ι → Module.End K W) (f : V →ₗ[K] W)
    (hi : Function.Injective f) (h : ∀ i x, f (T i x) = U i (f x)) (v : V) (r : ℕ) :
    ball T v r ≃ₗ[K] ball U (f v) r :=
  ((ball T v r).equivMapOfInjective f hi).trans
    (LinearEquiv.ofEq _ _ (ball_map T U f h v r))

private lemma completable_map {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (T : ι → Module.End K V) (U : ι → Module.End K W) (f : V →ₗ[K] W)
    (hi : Function.Injective f) (h : ∀ i x, f (T i x) = U i (f x)) (v : V) (r : ℕ)
    (hc : completable T v r) : completable U (f v) r := by
  obtain ⟨B, hB, hmatch⟩ := hc
  let e := ballEquiv T U f hi h v (r + 1)
  refine ⟨fun i => e.toLinearMap.comp ((B i).comp e.symm.toLinearMap), ?_, ?_⟩
  · intro i j
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact congrArg e (LinearMap.congr_fun (hB i j) (e.symm x))
  · intro i x hx
    have he : f (e.symm x).val = x.val := by
      change (e (e.symm x)).val = x.val
      rw [e.apply_symm_apply]
    have hx' : (e.symm x).val ∈ ball T v r := by
      rw [← ball_map T U f h v r] at hx
      obtain ⟨y, hy, heq⟩ := hx
      exact hi (he.trans heq.symm) ▸ hy
    change f (B i (e.symm x)).val = _
    rw [hmatch i _ hx', h, he]

set_option linter.style.haveILetI false in
private lemma allComm_good {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    {n : ℕ} (T : ∀ k, Fin n → Module.End ℂ (E k)) (τ : Fin n → Fin n)
    (hτ : ∀ k i x y, inner ℂ (T k i x) y = inner ℂ x (T k (τ i) y))
    (v : USpace u E) (hv : v ∈ allCommSpace (fun i => seqEnd (fun k => T k i))) :
    (∀ r, completable (fun i => seqEnd (fun k => T k i)) v r) ∧
    (∀ r, (r + 1) * Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v (r + 1)) ≤
      (r + 1 + n) * Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v r)) ∧
    (∀ r, Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v (2 * r)) ≤
      2 ^ n * Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v r)) ∧
    (∀ r s, s ≤ r → (r + 1) * Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v (r + s)) ≤
      (r + 1 + n * s * 2 ^ n) * Module.finrank (UField u)
        (ball (fun i => seqEnd (fun k => T k i)) v r)) := by
  letI := uFieldStar u
  haveI := uFieldAlgClosed u
  let A := fun i => seqEnd (u := u) (fun k => T k i)
  let H := allCommSpace A
  let U := restrictComm A
  let F := commutativeEval U (restrictComm_commute A)
  let J : H → H → UField u := fun x y => uInner x.val y.val
  have hFx : ∀ i, F (MvPolynomial.X i) = U i := commutativeEval_X _ _
  have hI : (cyclicIdeal F (⟨v, hv⟩ : H)).IsRadical := by
    apply cyclicIdeal_radical F J
    · intro x
      exact (uInner_self_zero x.val).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro x; exact uInner_zero_left x.val
    · intro x; exact uInner_zero_right x.val
    · apply polynomial_adjoints F J (τ := τ)
      · intro x y z; exact uInner_add_left x.val y.val z.val
      · intro x y z; exact uInner_add_right x.val y.val z.val
      · intro c x y; exact uInner_smul_left c x.val y.val
      · intro c x y; exact uInner_smul_right c x.val y.val
      · intro i x y
        simp only [hFx]
        exact uInner_seqEnd (fun k => T k i) (fun k => T k (τ i)) (fun k => hτ k i) x.val y.val
  have hi : Function.Injective H.subtype := Subtype.val_injective
  have hh : ∀ i (x : H), H.subtype (F (MvPolynomial.X i) x) = A i (H.subtype x) := by
    intro i x
    rw [hFx]
    rfl
  have hd (r : ℕ) : Module.finrank (UField u)
      (ball (fun i => F (MvPolynomial.X i)) (⟨v, hv⟩ : H) r) =
        Module.finrank (UField u) (ball A v r) :=
    (ballEquiv _ _ _ hi hh ⟨v, hv⟩ r).finrank_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact completable_map _ A H.subtype hi hh ⟨v, hv⟩ r (completion_of_radical F _ hI r)
  · intro r
    simpa only [hd] using cyclic_ball_boundary F (⟨v, hv⟩ : H) r
  · intro r
    simpa only [hd] using cyclic_ball_double F (⟨v, hv⟩ : H) r
  · intro r s hs
    simpa only [hd] using cyclic_ball_growth F (⟨v, hv⟩ : H) r s hs

private lemma scalar_class_sum {u : Ultrafilter ℕ} {ι : Type*} [Fintype ι] (a : ι → ℕ → ℂ) :
    (fun k => ∑ i, a i k : UField u) = ∑ i, (a i : UField u) := by
  have h : (fun k => ∑ i, a i k) = ∑ i, a i := by ext k; simp
  rw [h]
  exact map_sum (Germ.coeRingHom (u : Filter ℕ)) _ _

private lemma matrix_class_mul {u : Ultrafilter ℕ} {m : ℕ}
    (a b : ℕ → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    (fun k => (a k * b k) i j : UField u) =
      ((Matrix.of (fun i j => (fun k => a k i j : UField u))) *
        (Matrix.of (fun i j => (fun k => b k i j : UField u)))) i j := by
  simp only [Matrix.mul_apply]
  rw [scalar_class_sum]
  rfl

private lemma completion_transfer {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℂ (E k)]
    {n : ℕ} (T : ∀ k, Fin n → Module.End ℂ (E k)) (v : ∀ k, E k) (r : ℕ)
    (hc : completable (fun i => seqEnd (u := u) (fun k => T k i)) (vecClass v) r) :
    ∀ᶠ k in u, completable (T k) (v k) r := by
  classical
  let A := fun i => seqEnd (u := u) (fun k => T k i)
  let W := ball A (vecClass v) (r + 1)
  let m := Module.finrank (UField u) W
  let b := Module.finBasis (UField u) W
  let w : Fin m → ∀ k, E k := fun i => Quotient.out (b i).val
  have hw : ∀ i, (vecClass (w i) : USpace u E) = (b i).val := fun _ => Quotient.out_eq _
  obtain ⟨B, hB, hBmatch⟩ := hc
  let C := fun i => LinearMap.toMatrix b b (B i)
  let c : ℕ → Fin n → Matrix (Fin m) (Fin m) ℂ := fun k i j l => Quotient.out (C i j l) k
  have hC : ∀ i j l, (fun k => c k i j l : UField u) = C i j l := fun _ _ _ => Quotient.out_eq _
  have hwmem : ∀ i, ∀ᶠ k in u, w i k ∈ ball (T k) (v k) (r + 1) := by
    intro i
    apply (span_transfer
      (fun l : ShortWords (Fin n) (r + 1) => fun k => word (T k) l.val (v k)) (w i)).mp
    have heq : (fun l : ShortWords (Fin n) (r + 1) =>
        (vecClass (fun k => word (T k) l.val (v k)) : USpace u E)) =
        (fun l : ShortWords (Fin n) (r + 1) => word A l.val (vecClass v)) := by
      funext l
      exact (word_seqEnd T l.val v).symm
    rw [heq, hw]
    exact (b i).property
  have hwli : ∀ᶠ k in u, LinearIndependent ℂ (fun i => w i k) := by
    apply (independent_transfer w).mp
    simp only [hw]
    exact b.linearIndependent.map' W.subtype W.ker_subtype
  have hwsp : ∀ᶠ k in u,
      Submodule.span ℂ (Set.range fun i => w i k) = ball (T k) (v k) (r + 1) := by
    filter_upwards [Filter.eventually_all.mpr hwmem, hwli, ball_finrank_transfer T v (r + 1)]
      with k hk hli hd
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hk i)
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hd]
  have hcomm : ∀ᶠ k in u, ∀ i j, c k i * c k j = c k j * c k i := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have heq : C i * C j = C j * C i := by
      change LinearMap.toMatrix b b (B i) * LinearMap.toMatrix b b (B j) = _
      rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, hB i j]
    have hentry : ∀ a b, ∀ᶠ k in u, (c k i * c k j) a b = (c k j * c k i) a b := by
      intro a b
      apply Germ.coe_eq.mp
      rw [matrix_class_mul, matrix_class_mul]
      simp only [hC]
      exact congrArg (fun M => M a b) heq
    filter_upwards [Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hentry a))]
      with k hk
    exact Matrix.ext fun a b => hk a b
  let coord : ShortWords (Fin n) r → Fin m → ℕ → ℂ := fun l j =>
    Quotient.out (b.repr ⟨word A l.val (vecClass v),
      word_mem_ball A (vecClass v) l.val (l.property.trans (Nat.le_succ r))⟩ j)
  have hcoord : ∀ l j, (coord l j : UField u) = b.repr ⟨word A l.val (vecClass v),
      word_mem_ball A (vecClass v) l.val (l.property.trans (Nat.le_succ r))⟩ j :=
    fun _ _ => Quotient.out_eq _
  have hrep : ∀ l, ∀ᶠ k in u,
      (∑ j, coord l j k • w j k) = word (T k) l.val (v k) := by
    intro l
    apply (vecClass_eq _ _).mp
    rw [← vecClass_sum_smul]
    simp only [hcoord, hw]
    rw [← word_seqEnd T l.val v]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr ⟨word A l.val (vecClass v),
        word_mem_ball A (vecClass v) l.val (l.property.trans (Nat.le_succ r))⟩)
  have hact : ∀ i l, ∀ᶠ k in u,
      (∑ j, ((c k i).mulVec (fun a => coord l a k)) j • w j k) =
        T k i (word (T k) l.val (v k)) := by
    intro i l
    have hm : ∀ j, (fun k => ((c k i).mulVec (fun a => coord l a k)) j : UField u) =
        (C i).mulVec (fun a => (coord l a : UField u)) j := by
      intro j
      simp only [Matrix.mulVec, dotProduct]
      rw [scalar_class_sum]
      apply Finset.sum_congr rfl
      intro a _
      change (fun k => c k i j a : UField u) * (coord l a : UField u) = _
      rw [hC]
    apply (vecClass_eq _ _).mp
    rw [← vecClass_sum_smul]
    simp only [hm, hcoord, hw]
    let x : W := ⟨word A l.val (vecClass v),
      word_mem_ball A (vecClass v) l.val (l.property.trans (Nat.le_succ r))⟩
    have hc' : (C i).mulVec (b.repr x) = b.repr (B i x) := LinearMap.toMatrix_mulVec_repr b b _ _
    change (∑ j, ((C i).mulVec (b.repr x)) j • (b j).val) = _
    rw [hc']
    have hr' := congrArg Subtype.val (b.sum_repr (B i x))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hr'
    rw [hr', hBmatch i x (word_mem_ball A (vecClass v) l.val l.property)]
    exact congrArg (A i) (word_seqEnd T l.val v)
  filter_upwards [hwli, hwsp, hcomm, Filter.eventually_all.mpr hrep,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hact i))]
    with k hli hspan hkcomm hkrep hkact
  let bk := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hbk : ∀ j, (bk j).val = w j k := fun j => Module.Basis.coe_span_apply hli j
  let D := fun i => Matrix.toLin bk bk (c k i)
  refine ⟨D, ?_, ?_⟩
  · intro i j
    change (Matrix.toLin bk bk (c k i)).comp (Matrix.toLin bk bk (c k j)) =
      (Matrix.toLin bk bk (c k j)).comp (Matrix.toLin bk bk (c k i))
    rw [← Matrix.toLin_mul, ← Matrix.toLin_mul, hkcomm i j]
  · intro i x hx
    have hwords : ∀ l : ShortWords (Fin n) r,
        (D i ⟨word (T k) l.val (v k),
          word_mem_ball (T k) (v k) l.val (l.property.trans (Nat.le_succ r))⟩).val =
          T k i (word (T k) l.val (v k)) := by
      intro l
      let y : ball (T k) (v k) (r + 1) := ⟨word (T k) l.val (v k),
        word_mem_ball (T k) (v k) l.val (l.property.trans (Nat.le_succ r))⟩
      have hy : bk.equivFun y = fun j => coord l j k := by
        apply bk.equivFun.symm.injective
        rw [bk.equivFun.symm_apply_apply, Module.Basis.equivFun_symm_apply]
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        change word (T k) l.val (v k) = ∑ j, coord l j k • (bk j).val
        simp only [hbk]
        exact (hkrep l).symm
      have heq : (bk.repr y : Fin m → ℂ) = fun j => coord l j k := hy
      change (Matrix.toLin bk bk (c k i) y).val = _
      rw [Matrix.toLin_apply]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      change (∑ j, ((c k i).mulVec (bk.repr y)) j • (bk j).val) = _
      rw [heq]
      simp only [hbk]
      exact hkact i l
    let g := (ball (T k) (v k) (r + 1)).subtype.comp (D i) -
      (T k i).comp (ball (T k) (v k) (r + 1)).subtype
    have hz : x ∈ LinearMap.ker g := by
      have hp : ∀ (y : E k), y ∈ ball (T k) (v k) r →
          ∀ hy : y ∈ ball (T k) (v k) (r + 1), g ⟨y, hy⟩ = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨l, rfl⟩ := hy
            intro _
            exact sub_eq_zero.mpr (hwords l)
        | zero => intro _; exact g.map_zero
        | add y z hy hz hy' hz' =>
            intro hsum
            have hy1 := ball_mono (T k) (v k) (Nat.le_succ r) hy
            have hz1 := ball_mono (T k) (v k) (Nat.le_succ r) hz
            change g (⟨y, hy1⟩ + ⟨z, hz1⟩) = 0
            rw [map_add, hy', hz', add_zero]
        | smul a y hy hy' =>
            intro _
            have hy1 := ball_mono (T k) (v k) (Nat.le_succ r) hy
            change g (a • ⟨y, hy1⟩) = 0
            rw [map_smul, hy', smul_zero]
      exact hp x.val hx x.property
    exact sub_eq_zero.mp hz

end FiniteWords

end Ultraproduct

private def locallyGood {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (T : Fin n → Module.End ℂ V) (v : V) (R : ℕ) : Prop :=
  (∀ r ≤ R, completable T v r) ∧
  (∀ r ≤ R, (r + 1) * Module.finrank ℂ (ball T v (r + 1)) ≤
    (r + 1 + n) * Module.finrank ℂ (ball T v r)) ∧
  (∀ r ≤ R, Module.finrank ℂ (ball T v (2 * r)) ≤
    2 ^ n * Module.finrank ℂ (ball T v r)) ∧
  (∀ r ≤ R, ∀ s ≤ r, (r + 1) * Module.finrank ℂ (ball T v (r + s)) ≤
    (r + 1 + n * s * 2 ^ n) * Module.finrank ℂ (ball T v r))

private lemma locallyGood_limit {u : Ultrafilter ℕ} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    {n : ℕ} (T : ∀ k, Fin n → Module.End ℂ (E k)) (τ : Fin n → Fin n)
    (hτ : ∀ k i x y, inner ℂ (T k i x) y = inner ℂ x (T k (τ i) y))
    (v : ∀ k, E k) (h : ∀ r, ∀ᶠ k in u, localComm (T k) (v k) r) (R : ℕ) :
    ∀ᶠ k in u, locallyGood (T k) (v k) R := by
  have hgood := allComm_good T τ hτ (vecClass v) (localComm_limit T v h)
  have h₁ (r : ℕ) : ∀ᶠ k in u, completable (T k) (v k) r :=
    completion_transfer T v r (hgood.1 r)
  have h₂ (r : ℕ) : ∀ᶠ k in u,
      (r + 1) * Module.finrank ℂ (ball (T k) (v k) (r + 1)) ≤
        (r + 1 + n) * Module.finrank ℂ (ball (T k) (v k) r) := by
    filter_upwards [ball_finrank_transfer (u := u) T v (r + 1),
      ball_finrank_transfer (u := u) T v r] with k hk hk'
    rw [hk, hk']
    exact hgood.2.1 r
  have h₃ (r : ℕ) : ∀ᶠ k in u,
      Module.finrank ℂ (ball (T k) (v k) (2 * r)) ≤
        2 ^ n * Module.finrank ℂ (ball (T k) (v k) r) := by
    filter_upwards [ball_finrank_transfer (u := u) T v (2 * r),
      ball_finrank_transfer (u := u) T v r] with k hk hk'
    rw [hk, hk']
    exact hgood.2.2.1 r
  have h₄ (r s : ℕ) (hs : s ≤ r) : ∀ᶠ k in u,
      (r + 1) * Module.finrank ℂ (ball (T k) (v k) (r + s)) ≤
        (r + 1 + n * s * 2 ^ n) * Module.finrank ℂ (ball (T k) (v k) r) := by
    filter_upwards [ball_finrank_transfer (u := u) T v (r + s),
      ball_finrank_transfer (u := u) T v r] with k hk hk'
    rw [hk, hk']
    exact hgood.2.2.2 r s hs
  have h₁' := (Finset.range (R + 1)).eventually_all.mpr
    (fun r _ => h₁ r)
  have h₂' := (Finset.range (R + 1)).eventually_all.mpr
    (fun r _ => h₂ r)
  have h₃' := (Finset.range (R + 1)).eventually_all.mpr
    (fun r _ => h₃ r)
  have h₄' := (Finset.range (R + 1)).eventually_all.mpr (fun r _ =>
    (Finset.range (r + 1)).eventually_all.mpr (fun s hs => h₄ r s (by simpa using hs)))
  filter_upwards [h₁', h₂', h₃', h₄'] with k h₁ h₂ h₃ h₄
  exact ⟨fun r hr => h₁ r (by simpa using hr),
    fun r hr => h₂ r (by simpa using hr), fun r hr => h₃ r (by simpa using hr),
    fun r hr s hs => h₄ r (by simpa using hr) s (by simpa using hs)⟩

private lemma uniform_local_good (n R : ℕ) (τ : Fin n → Fin n) :
    ∃ L : ℕ, ∀ (d : ℕ) (T : Fin n → Module.End ℂ (EuclideanSpace ℂ (Fin d)))
      (v : EuclideanSpace ℂ (Fin d)),
      (∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y)) →
      localComm T v L → locallyGood T v R := by
  classical
  by_contra h
  push Not at h
  choose d T v hτ hlocal hbad using h
  let u := Filter.hyperfilter ℕ
  have hl : ∀ r, ∀ᶠ k in u, localComm (T k) (v k) r := by
    intro r
    have he : ∀ᶠ k in u, r ≤ k := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop r)
    exact he.mono fun k hk => localComm_mono (hlocal k) hk
  have hg := locallyGood_limit (u := u) T τ hτ v hl R
  obtain ⟨k, hk⟩ := hg.exists
  exact hbad k hk

private def commKernel {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (L : ℕ) : Submodule K V :=
  ⨅ l : ShortWords ι L, ⨅ i, ⨅ j, LinearMap.ker ((T i * T j - T j * T i) * word T l.val)

private lemma mem_commKernel {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) (L : ℕ) (v : V) : v ∈ commKernel T L ↔ localComm T v L := by
  simp only [commKernel, Submodule.mem_iInf, LinearMap.mem_ker, mul_apply_eq_comp,
    LinearMap.sub_apply, sub_eq_zero, localComm]
  exact ⟨fun h l hl => h ⟨l, hl⟩, fun h l => h l.val l.property⟩

private def imageDim {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) : ℕ := Module.finrank K (LinearMap.range f)

private lemma imageDim_comp_le {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    [Module.Finite K W] (f : W →ₗ[K] U) (g : V →ₗ[K] W) : imageDim (f.comp g) ≤ imageDim f := by
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range g f)

private lemma inf_finrank_lower {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (S T : Submodule K V) :
    Module.finrank K S + Module.finrank K T ≤
      Module.finrank K V + Module.finrank K (S ⊓ T : Submodule K V) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

private lemma finite_inf_finrank_lower {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] (S : ι → Submodule K V) (a : ι → ℝ)
    (h : ∀ i, (Module.finrank K V : ℝ) ≤ Module.finrank K (S i) + a i) :
    (Module.finrank K V : ℝ) ≤ Module.finrank K (⨅ i, S i : Submodule K V) + ∑ i, a i := by
  classical
  have aux : ∀ s : Finset ι, (Module.finrank K V : ℝ) ≤
      Module.finrank K (s.inf S : Submodule K V) + ∑ i ∈ s, a i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.inf_empty, Finset.sum_empty, finrank_top, add_zero]
    | @insert i s hi ih =>
        rw [Finset.inf_insert, Finset.sum_insert hi]
        have hi' := h i
        have hb : (Module.finrank K (S i) : ℝ) + Module.finrank K (s.inf S : Submodule K V) ≤
            Module.finrank K V + Module.finrank K (S i ⊓ s.inf S : Submodule K V) := by
          exact_mod_cast inf_finrank_lower (S i) (s.inf S)
        linarith
  have heq : (Finset.univ.inf S : Submodule K V) = ⨅ i, S i := by
    rw [Finset.inf_eq_iInf]
    simp
  have hdim : Module.finrank K (Finset.univ.inf S : Submodule K V) =
      Module.finrank K (⨅ i, S i : Submodule K V) := congrArg (fun p : Submodule K V => Module.finrank K p) heq
  exact hdim ▸ aux Finset.univ

attribute [local instance] shortWordsFintype in
private lemma commKernel_large {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n : ℕ} (T : Fin n → Module.End K V) (L : ℕ) (δ : ℝ)
    (hδ : ∀ i j, (imageDim (T i * T j - T j * T i) : ℝ) ≤ δ * Module.finrank K V) :
    (Module.finrank K V : ℝ) ≤ Module.finrank K (commKernel T L) +
      ((Fintype.card (ShortWords (Fin n) L) * n * n : ℕ) : ℝ) * δ * Module.finrank K V := by
  classical
  let I := ShortWords (Fin n) L × Fin n × Fin n
  let S : I → Submodule K V := fun a =>
    LinearMap.ker ((T a.2.1 * T a.2.2 - T a.2.2 * T a.2.1) * word T a.1.val)
  have h (a : I) : (Module.finrank K V : ℝ) ≤ Module.finrank K (S a) + δ * Module.finrank K V := by
    have hdim := LinearMap.finrank_range_add_finrank_ker
      ((T a.2.1 * T a.2.2 - T a.2.2 * T a.2.1) * word T a.1.val)
    have hr : (imageDim ((T a.2.1 * T a.2.2 - T a.2.2 * T a.2.1) * word T a.1.val) : ℝ) ≤
        δ * Module.finrank K V := by
      exact (Nat.cast_le.mpr (imageDim_comp_le _ _)).trans (hδ a.2.1 a.2.2)
    exact_mod_cast (show (Module.finrank K V : ℝ) ≤
        Module.finrank K (S a) + δ * Module.finrank K V by
      have he : (Module.finrank K V : ℝ) = imageDim
          ((T a.2.1 * T a.2.2 - T a.2.2 * T a.2.1) * word T a.1.val) + Module.finrank K (S a) := by
        exact_mod_cast hdim.symm
      linarith)
  have hh := finite_inf_finrank_lower S (fun _ => δ * Module.finrank K V) h
  have heq : (⨅ a : I, S a) = commKernel T L := by
    simp only [I, S, commKernel, iInf_prod]
  rw [heq] at hh
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, I,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using hh

private def listSup {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) : List α → Submodule K V :=
  List.rec (motive := fun _ => Submodule K V) ⊥ (fun a _ s => f a ⊔ s)

private lemma listSup_nil {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) : listSup f [] = ⊥ := rfl

private lemma listSup_cons {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) (a : α) (l : List α) : listSup f (a :: l) = f a ⊔ listSup f l := rfl

private lemma listSup_le {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) (l : List α) (S : Submodule K V) :
    listSup f l ≤ S ↔ ∀ a ∈ l, f a ≤ S := by
  induction l with
  | nil => simp [listSup_nil]
  | cons a l ih => simp [listSup_cons, ih]

private lemma le_listSup {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) {l : List α} {a : α} (ha : a ∈ l) : f a ≤ listSup f l :=
  (listSup_le f l _).mp le_rfl a ha

private lemma listSup_mono {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f g : α → Submodule K V) (l : List α) (h : ∀ a ∈ l, f a ≤ g a) : listSup f l ≤ listSup g l :=
  (listSup_le f l _).mpr fun a ha => (h a ha).trans (le_listSup g ha)

private lemma listSup_append {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : α → Submodule K V) (l m : List α) : listSup f (l ++ m) = listSup f l ⊔ listSup f m := by
  induction l with
  | nil => simp [listSup_nil]
  | cons a l ih => simp [listSup_cons, ih, sup_assoc]

private lemma listSup_map {K V α β : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : β → Submodule K V) (g : α → β) (l : List α) :
    listSup f (l.map g) = listSup (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, listSup_cons, ih]

private lemma listSup_ortho {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : α → Submodule ℂ V) (l : List α) (S : Submodule ℂ V) :
    (listSup f l).IsOrtho S ↔ ∀ a ∈ l, (f a).IsOrtho S := by
  induction l with
  | nil => simp [listSup_nil]
  | cons a l ih => simp only [listSup_cons, Submodule.isOrtho_sup_left, List.mem_cons, forall_eq_or_imp, ih]

private lemma finrank_sup_ortho {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] {S T : Submodule ℂ V} (h : S.IsOrtho T) :
    Module.finrank ℂ (S ⊔ T : Submodule ℂ V) = Module.finrank ℂ S + Module.finrank ℂ T := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [h.disjoint.eq_bot, finrank_bot, add_zero] at hd
  exact hd

private lemma listSup_bound_factor {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (f g : α → Submodule ℂ V) (l : List α) (c : ℝ)
    (h : l.Pairwise (fun a b => (f a).IsOrtho (f b)))
    (hd : ∀ a ∈ l, (Module.finrank ℂ (g a) : ℝ) ≤ c * Module.finrank ℂ (f a)) :
    (Module.finrank ℂ (listSup g l) : ℝ) ≤ c * Module.finrank ℂ (listSup f l) := by
  induction l with
  | nil =>
      change (Module.finrank ℂ (⊥ : Submodule ℂ V) : ℝ) ≤ c * Module.finrank ℂ (⊥ : Submodule ℂ V)
      rw [finrank_bot]
      simp
  | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
      have hi := ih hl (fun b hb => hd b (List.mem_cons_of_mem a hb))
      have hb := hd a List.mem_cons_self
      have hort : (f a).IsOrtho (listSup f l) :=
        ((listSup_ortho f l _).mpr fun b hb => (ha b hb).symm).symm
      change (Module.finrank ℂ (g a ⊔ listSup g l : Submodule ℂ V) : ℝ) ≤
        c * Module.finrank ℂ (f a ⊔ listSup f l : Submodule ℂ V)
      rw [finrank_sup_ortho hort, Nat.cast_add, mul_add]
      have hs : (Module.finrank ℂ (g a ⊔ listSup g l : Submodule ℂ V) : ℝ) ≤
          Module.finrank ℂ (g a) + Module.finrank ℂ (listSup g l) := by
        exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank (g a) (listSup g l)
      linarith

private lemma word_adjoint {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : ι → Module.End ℂ V) (τ : ι → ι)
    (hτ : ∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y)) (l : List ι) (x y : V) :
    inner ℂ (word T l x) y = inner ℂ x (word T (l.reverse.map τ) y) := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
      rw [word_cons, mul_apply_eq_comp, hτ, ih]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        word_append, word_cons, word_nil, mul_one, mul_apply_eq_comp]

private lemma ball_orthogonal {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : ι → Module.End ℂ V) (τ : ι → ι)
    (hτ : ∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y))
    (x w : V) (r R : ℕ) (hx : x ∈ (ball T w (R + r))ᗮ) :
    (ball T x r).IsOrtho (ball T w R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  change word T l.val x ∈ (ball T w R)ᗮ
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [word_adjoint T τ hτ]
  apply (Submodule.mem_orthogonal' _ _).mp hx
  apply ball_mono T w (show (l.val.reverse.map τ).length + R ≤ R + r by
    simpa only [List.length_map, List.length_reverse, Nat.add_comm] using
      Nat.add_le_add_right l.property R)
  exact word_ball T w (l.val.reverse.map τ) hy

private lemma dim_le_of_inf_orthogonal_bot {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S T : Submodule ℂ V) (h : S ⊓ Tᗮ = ⊥) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  have hi := inf_finrank_lower S Tᗮ
  rw [h, finrank_bot, add_zero] at hi
  have ht := T.finrank_add_finrank_orthogonal
  omega

private lemma pack_at_radius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] {n : ℕ} (T : Fin n → Module.End ℂ V) (τ : Fin n → Fin n)
    (hτ : ∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y))
    (A B : Submodule ℂ V) (r : ℕ)
    (hball : ∀ w ∈ A, ball T w r ≤ B)
    (hgrowth : ∀ w ∈ A, Module.finrank ℂ (ball T w (2 * r)) ≤
      2 ^ n * Module.finrank ℂ (ball T w r)) :
    ∃ l : List V, (∀ w ∈ l, w ∈ A) ∧
      l.Pairwise (fun x y => (ball T x r).IsOrtho (ball T y r)) ∧
      listSup (fun w => ball T w r) l ≤ B ∧
      Module.finrank ℂ A ≤ 2 ^ n * Module.finrank ℂ (listSup (fun w => ball T w r) l) := by
  classical
  let P : List V → Prop := fun l => (∀ w ∈ l, w ∈ A) ∧
    l.Pairwise (fun x y => (ball T x r).IsOrtho (ball T y r))
  let S : Set ℕ := {a | ∃ l : List V, P l ∧ Module.finrank ℂ (listSup (fun w => ball T w r) l) = a}
  have hs : S.Finite := (Set.finite_le_nat (Module.finrank ℂ V)).subset (by
    rintro a ⟨l, hl, rfl⟩
    exact Submodule.finrank_le _)
  have hne : S.Nonempty := ⟨0, [], ⟨by simp, .nil⟩, finrank_bot ℂ V⟩
  have hm := hne.isGreatest_csSup hs
  obtain ⟨l, hl, hdim⟩ := hm.1
  let W := listSup (fun w => ball T w r) l
  let U := listSup (fun w => ball T w (2 * r)) l
  have hmax : ∀ m, P m → Module.finrank ℂ (listSup (fun w => ball T w r) m) ≤ Module.finrank ℂ W := by
    intro m hp
    rw [hdim]
    exact hm.2 ⟨m, hp, rfl⟩
  have hbot : A ⊓ Uᗮ = ⊥ := by
    apply bot_unique
    intro x hx
    apply (Submodule.mem_bot ℂ).mpr
    by_contra hx0
    have hort : (ball T x r).IsOrtho W := by
      apply Submodule.IsOrtho.symm
      apply (listSup_ortho _ l _).mpr
      intro w hw
      apply Submodule.IsOrtho.symm
      apply ball_orthogonal T τ hτ x w r r
      rw [← two_mul r]
      exact (Submodule.orthogonal_le (le_listSup (fun w => ball T w (2 * r)) hw)) hx.2
    have hnew : P (x :: l) := ⟨by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hx.1
      · exact hl.1 w hw,
      List.pairwise_cons.mpr ⟨fun w hw => hort.mono_right
        (le_listSup (fun w => ball T w r) hw), hl.2⟩⟩
    have hh := hmax (x :: l) hnew
    change Module.finrank ℂ (ball T x r ⊔ W : Submodule ℂ V) ≤ Module.finrank ℂ W at hh
    rw [finrank_sup_ortho hort] at hh
    have hpos : 0 < Module.finrank ℂ (ball T x r) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, root_mem_ball T x r⟩,
        fun h => hx0 (congrArg Subtype.val h)⟩
    omega
  refine ⟨l, hl.1, hl.2, (listSup_le _ _ _).mpr (fun w hw => hball w (hl.1 w hw)), ?_⟩
  have hdimA := dim_le_of_inf_orthogonal_bot A U hbot
  have hbd : (Module.finrank ℂ U : ℝ) ≤ (2 ^ n : ℝ) * Module.finrank ℂ W :=
    listSup_bound_factor (fun w => ball T w r) (fun w => ball T w (2 * r)) l (2 ^ n)
      hl.2 (fun w hw => by exact_mod_cast hgrowth w (hl.1 w hw))
  have hbd' : Module.finrank ℂ U ≤ 2 ^ n * Module.finrank ℂ W := by exact_mod_cast hbd
  exact hdimA.trans hbd'

private def packedSpace {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (T : Fin n → Module.End ℂ V) (l : List (V × ℕ)) : Submodule ℂ V :=
  listSup (fun p => ball T p.1 p.2) l

private def packSpec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (T : Fin n → Module.End ℂ V) (S : Submodule ℂ V) (r R : ℕ) (l : List (V × ℕ)) : Prop :=
  (∀ p ∈ l, p.1 ∈ S ∧ r ≤ p.2 ∧ p.2 ≤ R) ∧
    l.Pairwise (fun p q => (ball T p.1 p.2).IsOrtho (ball T q.1 q.2))

private lemma local_growth_real {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (T : Fin n → Module.End ℂ V) (v : V) {R ρ r H : ℕ} (η : ℝ)
    (hη : 0 ≤ η) (hv : locallyGood T v R) (hρ : ρ ≤ R) (hH : H ≤ ρ) (hr : r ≤ ρ)
    (hc : ((n * r * 2 ^ n : ℕ) : ℝ) ≤ η * (H + 1 : ℕ)) :
    (Module.finrank ℂ (ball T v (ρ + r)) : ℝ) ≤
      (1 + η) * Module.finrank ℂ (ball T v ρ) := by
  have hg := hv.2.2.2 ρ hρ r hr
  have hg' : ((ρ + 1 : ℕ) : ℝ) * Module.finrank ℂ (ball T v (ρ + r)) ≤
      ((ρ + 1 : ℕ) + (n * r * 2 ^ n : ℕ) : ℝ) * Module.finrank ℂ (ball T v ρ) := by
    exact_mod_cast hg
  have hco : ((n * r * 2 ^ n : ℕ) : ℝ) ≤ η * (ρ + 1 : ℕ) :=
    hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hH) hη)
  have hd : 0 ≤ (Module.finrank ℂ (ball T v ρ) : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_right hco hd
  have hpos : (0 : ℝ) < (ρ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos ρ
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith

private lemma exists_radius_gap (n r : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ H : ℕ, r ≤ H ∧ 0 < H ∧ ((n * r * 2 ^ n : ℕ) : ℝ) ≤ η * (H + 1 : ℕ) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (((n * r * 2 ^ n : ℕ) : ℝ) / η)
  refine ⟨a + r + 1, by omega, by omega, ?_⟩
  have h : ((n * r * 2 ^ n : ℕ) : ℝ) < (a : ℝ) * η := (div_lt_iff₀ hη).mp ha
  have hle : (a : ℝ) ≤ (a + r + 1 + 1 : ℕ) := by exact_mod_cast (show a ≤ a + r + 1 + 1 by omega)
  exact h.le.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hle hη.le)

private lemma geometric_factor (n : ℕ) :
    (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ n ∧ 1 - 1 / (2 : ℝ) ^ n < 1 ∧
      (2 : ℝ) ^ n * (1 - 1 / (2 : ℝ) ^ n) = (2 : ℝ) ^ n - 1 := by
  have hc : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr hc), ?_, ?_⟩
  · exact sub_lt_self _ (div_pos zero_lt_one hp)
  · rw [mul_sub, mul_one, mul_one_div_cancel (ne_of_gt hp)]

private lemma pack_many_scales (n k r : ℕ) (hr : 0 < r) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℕ, r ≤ R ∧
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
        (T : Fin n → Module.End ℂ V) (τ : Fin n → Fin n)
        (_hτ : ∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y))
        (S : Submodule ℂ V),
        (∀ v ∈ S, locallyGood T v R) →
        (Module.finrank ℂ V : ℝ) ≤ Module.finrank ℂ S + η * Module.finrank ℂ V →
        ∃ l : List (V × ℕ), packSpec T S r R l ∧
          (Module.finrank ℂ V : ℝ) ≤ Module.finrank ℂ (packedSpace T l) +
            ((1 - 1 / (2 : ℝ) ^ n) ^ k + 2 * η) * Module.finrank ℂ V := by
  induction k generalizing r with
  | zero =>
      refine ⟨r, le_rfl, ?_⟩
      intro V _ _ _ T τ hτ S hS hd
      refine ⟨[], ⟨by simp, .nil⟩, ?_⟩
      change (Module.finrank ℂ V : ℝ) ≤ Module.finrank ℂ (⊥ : Submodule ℂ V) + _
      rw [finrank_bot, Nat.cast_zero, zero_add, pow_zero]
      have hp : 0 ≤ (Module.finrank ℂ V : ℝ) := Nat.cast_nonneg _
      nlinarith
  | succ k ih =>
      obtain ⟨H, hrH, hH, hgap⟩ := exists_radius_gap n r η hη
      obtain ⟨R, hHR, hR⟩ := ih H hH
      refine ⟨R, hrH.trans hHR, ?_⟩
      intro V _ _ _ T τ hτ S hS hdimS
      obtain ⟨l, hl, hcov⟩ := hR V T τ hτ S hS hdimS
      let W := packedSpace T l
      let U := listSup (fun p : V × ℕ => ball T p.1 (p.2 + r)) l
      have hWU : W ≤ U := listSup_mono _ _ l (fun p hp => ball_mono T p.1 (Nat.le_add_right _ _))
      have hUg : (Module.finrank ℂ U : ℝ) ≤ (1 + η) * Module.finrank ℂ W := by
        apply listSup_bound_factor (fun p : V × ℕ => ball T p.1 p.2) _ l (1 + η) hl.2
        intro p hp
        exact local_growth_real T p.1 η hη.le (hS _ (hl.1 p hp).1)
          (hl.1 p hp).2.2 (hl.1 p hp).2.1 (hrH.trans (hl.1 p hp).2.1) hgap
      let A := S ⊓ Uᗮ
      have hAr : ∀ x ∈ A, ball T x r ≤ Wᗮ := by
        intro x hx
        apply (listSup_ortho (fun p : V × ℕ => ball T p.1 p.2) l (ball T x r)).mpr ?_ |>.symm
        intro p hp
        apply Submodule.IsOrtho.symm
        apply ball_orthogonal T τ hτ x p.1 r p.2
        exact Submodule.orthogonal_le (le_listSup _ hp) hx.2
      have hAg : ∀ x ∈ A, Module.finrank ℂ (ball T x (2 * r)) ≤
          2 ^ n * Module.finrank ℂ (ball T x r) :=
        fun x hx => (hS x hx.1).2.2.1 r (hrH.trans hHR)
      obtain ⟨m, hmA, hmO, hmle, hmdim⟩ := pack_at_radius T τ hτ A Wᗮ r hAr hAg
      let m' := m.map (fun x => (x, r))
      let Z := listSup (fun x => ball T x r) m
      have hZ : packedSpace T m' = Z := listSup_map _ _ _
      have hWO : W.IsOrtho Z := (show Z.IsOrtho W from hmle).symm
      have hcross : ∀ p ∈ l, ∀ q ∈ m', (ball T p.1 p.2).IsOrtho (ball T q.1 q.2) := by
        intro p hp q hq
        have hqZ : ball T q.1 q.2 ≤ Z := by
          rw [← hZ]
          exact le_listSup (fun p : V × ℕ => ball T p.1 p.2) hq
        exact hWO.mono (le_listSup (fun p : V × ℕ => ball T p.1 p.2) hp) hqZ
      have hspec : packSpec T S r R (l ++ m') := by
        constructor
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨(hl.1 p hp).1, hrH.trans (hl.1 p hp).2.1, (hl.1 p hp).2.2⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            exact ⟨(hmA x hx).1, le_rfl, hrH.trans hHR⟩
        · apply List.pairwise_append.mpr
          refine ⟨hl.2, ?_, hcross⟩
          simpa only [m', List.pairwise_map] using hmO
      refine ⟨l ++ m', hspec, ?_⟩
      have hdimW : (Module.finrank ℂ W : ℝ) ≤ Module.finrank ℂ V := by
        exact_mod_cast Submodule.finrank_le W
      have hdimA : (Module.finrank ℂ V : ℝ) ≤ Module.finrank ℂ W + Module.finrank ℂ A +
          2 * η * Module.finrank ℂ V := by
        have hi : (Module.finrank ℂ S : ℝ) + Module.finrank ℂ Uᗮ ≤
            Module.finrank ℂ V + Module.finrank ℂ A := by
          exact_mod_cast inf_finrank_lower S Uᗮ
        have hu : (Module.finrank ℂ U : ℝ) + Module.finrank ℂ Uᗮ = Module.finrank ℂ V := by
          exact_mod_cast U.finrank_add_finrank_orthogonal
        have hh := mul_le_mul_of_nonneg_left hdimW hη.le
        nlinarith
      have hnew : (Module.finrank ℂ A : ℝ) ≤ (2 : ℝ) ^ n * Module.finrank ℂ Z := by
        exact_mod_cast hmdim
      have hdim : Module.finrank ℂ (packedSpace T (l ++ m')) =
          Module.finrank ℂ W + Module.finrank ℂ Z := by
        change Module.finrank ℂ (listSup (fun p : V × ℕ => ball T p.1 p.2) (l ++ m')) = _
        rw [listSup_append]
        change Module.finrank ℂ (W ⊔ packedSpace T m' : Submodule ℂ V) = _
        rw [hZ, finrank_sup_ortho hWO]
      rw [hdim, Nat.cast_add, pow_succ]
      obtain ⟨hq0, hq1, hcq⟩ := geometric_factor n
      have hC : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
      have hcn : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      have hh := mul_le_mul_of_nonneg_left hcov hcn
      have heq : (2 : ℝ) ^ n *
          ((1 - 1 / (2 : ℝ) ^ n) ^ k * (1 - 1 / (2 : ℝ) ^ n)) =
          ((2 : ℝ) ^ n - 1) * (1 - 1 / (2 : ℝ) ^ n) ^ k := by
        calc
          _ = ((2 : ℝ) ^ n * (1 - 1 / (2 : ℝ) ^ n)) * (1 - 1 / (2 : ℝ) ^ n) ^ k := by ring
          _ = _ := by rw [hcq]
      apply (mul_le_mul_iff_right₀ hC).mp
      change (2 : ℝ) ^ n * Module.finrank ℂ V ≤ _
      nlinarith

private def extendZero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f : Module.End ℂ S) : Module.End ℂ V :=
  S.subtype.comp (f.comp S.orthogonalProjectionOnto.toLinearMap)

private lemma extendZero_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f : Module.End ℂ S) (x : V) : extendZero S f x ∈ S :=
  (f (S.orthogonalProjectionOnto x)).property

private lemma extendZero_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f : Module.End ℂ S) (x : V) (hx : x ∈ Sᗮ) :
    extendZero S f x = 0 := by
  change (f (S.orthogonalProjectionOnto x)).val = 0
  rw [S.orthogonalProjectionOnto_apply_of_mem_orthogonal hx, map_zero]
  rfl

private lemma extendZero_on {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f : Module.End ℂ S) (x : S) :
    extendZero S f x.val = (f x).val := by
  change (f (S.orthogonalProjectionOnto x)).val = (f x).val
  rw [S.orthogonalProjectionOnto_mem_subspace_eq_self]

private lemma extendZero_commute {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (S : Submodule ℂ V) (f g : Module.End ℂ S) (h : Commute f g) :
    Commute (extendZero S f) (extendZero S g) := by
  apply LinearMap.ext
  intro x
  change extendZero S f (g (S.orthogonalProjectionOnto x)).val =
    extendZero S g (f (S.orthogonalProjectionOnto x)).val
  rw [extendZero_on, extendZero_on]
  exact congrArg Subtype.val (LinearMap.congr_fun h (S.orthogonalProjectionOnto x))

private lemma glue_orthogonal_blocks {V α ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (T : ι → Module.End ℂ V) (P Q : α → Submodule ℂ V) (l : List α)
    (hO : l.Pairwise (fun a b => (P a).IsOrtho (P b)))
    (hQ : ∀ a ∈ l, Q a ≤ P a)
    (hB : ∀ a ∈ l, ∃ B : ι → Module.End ℂ (P a),
      (∀ i j, Commute (B i) (B j)) ∧ ∀ i (x : P a), x.val ∈ Q a → (B i x).val = T i x.val) :
    ∃ B : ι → Module.End ℂ V,
      (∀ i j, Commute (B i) (B j)) ∧
      (∀ i x, B i x ∈ listSup P l) ∧
      (∀ i x, x ∈ (listSup P l)ᗮ → B i x = 0) ∧
      ∀ i x, x ∈ listSup Q l → B i x = T i x := by
  induction l with
  | nil =>
      refine ⟨fun _ => 0, by simp [Commute], ?_, ?_, ?_⟩
      · intro i x; exact (⊥ : Submodule ℂ V).zero_mem
      · intro i x hx; rfl
      · intro i x hx
        have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
        simp [hx0]
  | cons a l ih =>
      obtain ⟨ha, hO'⟩ := List.pairwise_cons.mp hO
      obtain ⟨C, hC, hCon⟩ := hB a List.mem_cons_self
      obtain ⟨D, hD, hDmem, hDzero, hDon⟩ := ih hO'
        (fun b hb => hQ b (List.mem_cons_of_mem a hb))
        (fun b hb => hB b (List.mem_cons_of_mem a hb))
      let E := fun i => extendZero (P a) (C i)
      have horth : (P a).IsOrtho (listSup P l) :=
        ((listSup_ortho P l _).mpr fun b hb => (ha b hb).symm).symm
      have hED : ∀ i j, E i * D j = 0 := by
        intro i j
        apply LinearMap.ext
        intro x
        exact extendZero_zero _ _ _ (horth.symm (hDmem j x))
      have hDE : ∀ i j, D i * E j = 0 := by
        intro i j
        apply LinearMap.ext
        intro x
        exact hDzero i _ (horth (extendZero_mem _ _ x))
      refine ⟨fun i => E i + D i, ?_, ?_, ?_, ?_⟩
      · intro i j
        change (E i + D i) * (E j + D j) = (E j + D j) * (E i + D i)
        simp only [add_mul, mul_add, hED, hDE, add_zero, zero_add]
        rw [show E i * E j = E j * E i from extendZero_commute (P a) _ _ (hC i j), hD i j]
      · intro i x
        exact Submodule.add_mem_sup (extendZero_mem _ _ x) (hDmem i x)
      · intro i x hx
        have hxP : x ∈ (P a)ᗮ := Submodule.orthogonal_le le_sup_left hx
        have hxD : x ∈ (listSup P l)ᗮ := Submodule.orthogonal_le le_sup_right hx
        change E i x + D i x = 0
        rw [extendZero_zero _ _ _ hxP, hDzero _ _ hxD, add_zero]
      · intro i x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        have hyP := hQ a List.mem_cons_self hy
        have hzP := listSup_mono Q P l (fun b hb => hQ b (List.mem_cons_of_mem a hb)) hz
        have hEy : E i y = T i y := (extendZero_on (P a) (C i) ⟨y, hyP⟩).trans (hCon i _ hy)
        have hDy : D i y = 0 := hDzero i y (horth hyP)
        have hEz : E i z = 0 := extendZero_zero _ _ _ (horth.symm hzP)
        have hDz : D i z = T i z := hDon i z hz
        simp only [LinearMap.add_apply, map_add, hEy, hDy, hEz, hDz, add_zero, zero_add]

private lemma listSup_inner_dimension {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (P Q : α → Submodule ℂ V) (l : List α) (β : ℝ)
    (hO : l.Pairwise (fun a b => (P a).IsOrtho (P b)))
    (hQ : ∀ a ∈ l, Q a ≤ P a)
    (hD : ∀ a ∈ l, (Module.finrank ℂ (P a) : ℝ) ≤
      Module.finrank ℂ (Q a) + β * Module.finrank ℂ (P a)) :
    (Module.finrank ℂ (listSup P l) : ℝ) ≤ Module.finrank ℂ (listSup Q l) +
      β * Module.finrank ℂ (listSup P l) := by
  induction l with
  | nil =>
      change (Module.finrank ℂ (⊥ : Submodule ℂ V) : ℝ) ≤
        Module.finrank ℂ (⊥ : Submodule ℂ V) + β * Module.finrank ℂ (⊥ : Submodule ℂ V)
      rw [finrank_bot]; simp
  | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hO
      have horth : (P a).IsOrtho (listSup P l) :=
        ((listSup_ortho P l _).mpr fun b hb => (ha b hb).symm).symm
      have horthQ : (Q a).IsOrtho (listSup Q l) := horth.mono (hQ a List.mem_cons_self)
        (listSup_mono Q P l (fun b hb => hQ b (List.mem_cons_of_mem a hb)))
      have hi := ih hl (fun b hb => hQ b (List.mem_cons_of_mem a hb))
        (fun b hb => hD b (List.mem_cons_of_mem a hb))
      have haD := hD a List.mem_cons_self
      change (Module.finrank ℂ (P a ⊔ listSup P l : Submodule ℂ V) : ℝ) ≤
        Module.finrank ℂ (Q a ⊔ listSup Q l : Submodule ℂ V) +
          β * Module.finrank ℂ (P a ⊔ listSup P l : Submodule ℂ V)
      rw [finrank_sup_ortho horth, finrank_sup_ortho horthQ, Nat.cast_add, Nat.cast_add, mul_add]
      linarith

private lemma packed_approximation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] {n : ℕ} (T : Fin n → Module.End ℂ V)
    (S : Submodule ℂ V) (r R : ℕ) (hr : 0 < r) (l : List (V × ℕ))
    (hl : packSpec T S r R l) (hS : ∀ v ∈ S, locallyGood T v R)
    (β : ℝ) (hβ : 0 ≤ β) (hbr : (n : ℝ) ≤ β * (r : ℝ)) :
    ∃ B : Fin n → Module.End ℂ V, (∀ i j, Commute (B i) (B j)) ∧
      ∀ i, (imageDim (T i - B i) : ℝ) + Module.finrank ℂ (packedSpace T l) ≤
        Module.finrank ℂ V + β * Module.finrank ℂ V := by
  let P := fun p : V × ℕ => ball T p.1 p.2
  let Q := fun p : V × ℕ => ball T p.1 (p.2 - 1)
  have hQ : ∀ p ∈ l, Q p ≤ P p := fun p hp => ball_mono T p.1 (Nat.sub_le _ _)
  have hB : ∀ p ∈ l, ∃ B : Fin n → Module.End ℂ (P p),
      (∀ i j, Commute (B i) (B j)) ∧ ∀ i (x : P p), x.val ∈ Q p → (B i x).val = T i x.val := by
    rintro ⟨w, ρ⟩ hp
    have hp0 : 0 < ρ := hr.trans_le (hl.1 (w, ρ) hp).2.1
    cases ρ with
    | zero => exact (Nat.not_lt_zero _ hp0).elim
    | succ t =>
        exact (hS w (hl.1 (w, t + 1) hp).1).1 t
          ((Nat.le_succ t).trans (hl.1 (w, t + 1) hp).2.2)
  obtain ⟨B, hcomm, hmem, hzero, hmatch⟩ := glue_orthogonal_blocks T P Q l hl.2 hQ hB
  have hboundary : ∀ p ∈ l, (Module.finrank ℂ (P p) : ℝ) ≤
      Module.finrank ℂ (Q p) + β * Module.finrank ℂ (P p) := by
    intro p hp
    have hp0 : 0 < p.2 := hr.trans_le (hl.1 p hp).2.1
    have heq : p.2 - 1 + 1 = p.2 := Nat.sub_add_cancel hp0
    have hd := (hS p.1 (hl.1 p hp).1).2.1 (p.2 - 1)
      ((Nat.sub_le _ _).trans (hl.1 p hp).2.2)
    rw [heq] at hd
    have hd' : (p.2 : ℝ) * Module.finrank ℂ (P p) ≤
        (p.2 + n : ℕ) * (Module.finrank ℂ (Q p) : ℝ) := by exact_mod_cast hd
    have hle : (Module.finrank ℂ (Q p) : ℝ) ≤ Module.finrank ℂ (P p) := by
      exact_mod_cast Submodule.finrank_mono (hQ p hp)
    have hb : (n : ℝ) ≤ β * p.2 := hbr.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (hl.1 p hp).2.1) hβ)
    have hmul := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (Module.finrank ℂ (P p)))
    have hn := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    have hp0' : (0 : ℝ) < p.2 := by exact_mod_cast hp0
    apply (mul_le_mul_iff_right₀ hp0').mp
    push_cast at hd'
    nlinarith
  have hdim := listSup_inner_dimension P Q l β hl.2 hQ hboundary
  refine ⟨B, hcomm, ?_⟩
  intro i
  have hk : listSup Q l ≤ LinearMap.ker (T i - B i) := by
    intro x hx
    exact sub_eq_zero.mpr (hmatch i x hx).symm
  have hdker : (Module.finrank ℂ (listSup Q l) : ℝ) ≤
      Module.finrank ℂ (LinearMap.ker (T i - B i)) := by exact_mod_cast Submodule.finrank_mono hk
  have hnul : (imageDim (T i - B i) : ℝ) + Module.finrank ℂ (LinearMap.ker (T i - B i)) =
      Module.finrank ℂ V := by exact_mod_cast LinearMap.finrank_range_add_finrank_ker (T i - B i)
  have hpdim : (Module.finrank ℂ (listSup P l) : ℝ) ≤ Module.finrank ℂ V := by
    exact_mod_cast Submodule.finrank_le _
  have hb := mul_le_mul_of_nonneg_left hpdim hβ
  change (imageDim (T i - B i) : ℝ) + Module.finrank ℂ (listSup P l) ≤ _
  linarith

attribute [local instance] shortWordsFintype in
private lemma stability_with_adjoint_index (n : ℕ) (τ : Fin n → Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (T : Fin n → Module.End ℂ (EuclideanSpace ℂ (Fin d))),
      (∀ i x y, inner ℂ (T i x) y = inner ℂ x (T (τ i) y)) →
      (∀ i j, (imageDim (T i * T j - T j * T i) : ℝ) ≤ δ * d) →
      ∃ B : Fin n → Module.End ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ i j, Commute (B i) (B j)) ∧ ∀ i, (imageDim (T i - B i) : ℝ) ≤ ε * d := by
  classical
  let η := ε / 8
  let β := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  have hβ : 0 < β := div_pos hε (by norm_num)
  obtain ⟨a, ha⟩ := exists_nat_gt ((n : ℝ) / β)
  let r := a + 1
  have hr : 0 < r := Nat.succ_pos _
  have hnr : (n : ℝ) ≤ β * r := by
    have ha' : (n : ℝ) < (a : ℝ) * β := (div_lt_iff₀ hβ).mp ha
    have har : (a : ℝ) ≤ r := by exact_mod_cast Nat.le_succ a
    exact ha'.le.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left har hβ.le)
  obtain ⟨hq0, hq1, _⟩ := geometric_factor n
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)).exists
  obtain ⟨R, hrR, hR⟩ := pack_many_scales n k r hr η hη
  obtain ⟨L, hL⟩ := uniform_local_good n R τ
  let C := Fintype.card (ShortWords (Fin n) L) * n * n
  let δ := η / (C + 1 : ℕ)
  have hδ : 0 < δ := div_pos hη (by exact_mod_cast Nat.succ_pos C)
  refine ⟨δ, hδ, ?_⟩
  intro d T hτ hc
  let S := commKernel T L
  have hS : ∀ v ∈ S, locallyGood T v R := fun v hv => hL d T v hτ ((mem_commKernel T L v).mp hv)
  have hdS : (Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) : ℝ) ≤
      Module.finrank ℂ S + η * Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by
    have hb := commKernel_large T L δ (by simpa only [finrank_euclideanSpace_fin] using hc)
    have hC : (C : ℝ) * δ ≤ η := by
      have hpos : (0 : ℝ) < (C + 1 : ℕ) := by exact_mod_cast Nat.succ_pos C
      have he : (C + 1 : ℕ) * δ = η := by
        exact mul_div_cancel₀ η (ne_of_gt hpos)
      have hnon : 0 ≤ (δ : ℝ) := hδ.le
      push_cast at he
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hC
      (Nat.cast_nonneg (Module.finrank ℂ (EuclideanSpace ℂ (Fin d))))
    linarith
  obtain ⟨l, hl, hcov⟩ := hR (EuclideanSpace ℂ (Fin d)) T τ hτ S hS hdS
  obtain ⟨B, hB, hdist⟩ := packed_approximation T S r R hr l hl hS β hβ.le hnr
  refine ⟨B, hB, ?_⟩
  intro i
  have hi := hdist i
  have hbound : (1 - 1 / (2 : ℝ) ^ n) ^ k + 2 * η + β ≤ ε := by
    dsimp [η, β]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg d)
  simp only [finrank_euclideanSpace_fin] at hi hcov
  nlinarith

private def euclideanMatrixEquiv (d : ℕ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin d)) ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)

private lemma matrix_imageDim (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    imageDim ((euclideanMatrixEquiv d).symm M) = M.rank := by
  symm
  exact M.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis

private lemma stability_star_closed (n : ℕ) (τ : Fin n → Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (T : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (T i).conjTranspose = T (τ i)) →
      (∀ i j, ((T i * T j - T j * T i).rank : ℝ) ≤ δ * d) →
      ∃ B : Fin n → Matrix (Fin d) (Fin d) ℂ,
        (∀ i j, B i * B j = B j * B i) ∧ ∀ i, ((T i - B i).rank : ℝ) ≤ ε * d := by
  obtain ⟨δ, hδ, h⟩ := stability_with_adjoint_index n τ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d T hτ hc
  let e := euclideanMatrixEquiv d
  let A := fun i => e.symm (T i)
  have hA : ∀ i x y, inner ℂ (A i x) y = inner ℂ x (A (τ i) y) := by
    intro i x y
    have hstar : star (A i) = A (τ i) := by
      change star (e.symm (T i)) = e.symm (T (τ i))
      rw [← map_star]
      change e.symm (T i).conjTranspose = e.symm (T (τ i))
      rw [hτ i]
    rw [← hstar]
    exact (LinearMap.adjoint_inner_right _ _ _).symm
  have hrank : ∀ i j, (imageDim (A i * A j - A j * A i) : ℝ) ≤ δ * d := by
    intro i j
    change (imageDim (e.symm (T i) * e.symm (T j) - e.symm (T j) * e.symm (T i)) : ℝ) ≤ _
    rw [← map_mul, ← map_mul, ← map_sub, matrix_imageDim]
    exact hc i j
  obtain ⟨B, hB, hd⟩ := h d A hA hrank
  refine ⟨fun i => e (B i), ?_, ?_⟩
  · intro i j
    rw [← map_mul, ← map_mul, hB i j]
  · intro i
    have heq : T i - e (B i) = e (A i - B i) := by
      rw [map_sub, show e (A i) = T i from e.apply_symm_apply (T i)]
    rw [heq, ← matrix_imageDim d (e (A i - B i)), e.symm_apply_apply]
    exact hd i

private lemma rank_commutator_swap {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B - B * A).rank = (B * A - A * B).rank := by
  rw [← rank_neg (B * A - A * B), neg_sub]

private lemma doubled_commutator_bound {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, ((A i).conjTranspose * A i = 1 ∧ A i * (A i).conjTranspose = 1) ∨
      (A i).conjTranspose = A i) (δ : ℝ)
    (hc : ∀ i j, ((A i * A j - A j * A i).rank : ℝ) ≤ δ * d) :
    ∀ i j : Fin n ⊕ Fin n,
      (((Sum.elim A (fun i => (A i).conjTranspose) i) *
        (Sum.elim A (fun i => (A i).conjTranspose) j) -
        (Sum.elim A (fun i => (A i).conjTranspose) j) *
        (Sum.elim A (fun i => (A i).conjTranspose) i)).rank : ℝ) ≤ δ * d := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hc i j
  · exact (Nat.cast_le.mpr (rank_adjoint_commutator (A i) (A j) (hA j))).trans (hc i j)
  · change (((A i).conjTranspose * A j - A j * (A i).conjTranspose).rank : ℝ) ≤ _
    rw [rank_commutator_swap]
    exact (Nat.cast_le.mpr (rank_adjoint_commutator (A j) (A i) (hA i))).trans (hc j i)
  · change (((A i).conjTranspose * (A j).conjTranspose -
      (A j).conjTranspose * (A i).conjTranspose).rank : ℝ) ≤ _
    apply le_trans (Nat.cast_le.mpr (rank_adjoint_commutator (A i).conjTranspose (A j) (hA j)))
    rw [rank_commutator_swap]
    exact (Nat.cast_le.mpr (rank_adjoint_commutator (A j) (A i) (hA i))).trans (hc j i)

end

end RankCommutation

namespace Matrix

/-- **Elek–Grabowski, Theorem 1.** For each positive error `ε` and tuple size `n : ℕ`,
there is a positive threshold `δ` valid in every positive dimension `d`. If each complex
`d × d` matrix in the tuple is unitary or self-adjoint and every commutator has normalized rank
at most `δ`, there is a pairwise commuting tuple of complex `d × d` matrices whose differences
from the corresponding inputs have normalized rank at most `ε`. Elek and Grabowski (Theorem 1)
assume `n > 0`; the statement including `n = 0` is derived here. -/
public theorem exists_commuting_near_of_normalizedRank_commutator_le
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 0 < d →
        ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ,
          (∀ i, ((A i).conjTranspose * A i = 1 ∧
              A i * (A i).conjTranspose = 1) ∨
            (A i).conjTranspose = A i) →
          (∀ i j, normalizedRank (A i * A j - A j * A i) ≤ δ) →
          ∃ B : Fin n → Matrix (Fin d) (Fin d) ℂ,
            (∀ i j, B i * B j = B j * B i) ∧
            ∀ i, normalizedRank (A i - B i) ≤ ε := by
  classical
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let τ : Fin (n + n) → Fin (n + n) := fun i => e ((Equiv.sumComm (Fin n) (Fin n)) (e.symm i))
  obtain ⟨δ, hδ, h⟩ := RankCommutation.stability_star_closed (n + n) τ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d hd A hA hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : ∀ i j, ((A i * A j - A j * A i).rank : ℝ) ≤ δ * d := by
    intro i j
    exact (div_le_iff₀ hd').mp (hc i j)
  let T₀ : Fin n ⊕ Fin n → Matrix (Fin d) (Fin d) ℂ :=
    Sum.elim A (fun i => (A i).conjTranspose)
  let T : Fin (n + n) → Matrix (Fin d) (Fin d) ℂ := fun i => T₀ (e.symm i)
  have hT : ∀ i, (T i).conjTranspose = T (τ i) := by
    intro i
    change (T₀ (e.symm i)).conjTranspose = T₀ (e.symm (e ((Equiv.sumComm _ _) (e.symm i))))
    rw [e.symm_apply_apply]
    rcases e.symm i with j | j
    · rfl
    · exact Matrix.conjTranspose_conjTranspose (A j)
  have hTc : ∀ i j, ((T i * T j - T j * T i).rank : ℝ) ≤ δ * d :=
    fun i j => RankCommutation.doubled_commutator_bound A hA δ hc' (e.symm i) (e.symm j)
  obtain ⟨B, hB, hdist⟩ := h d T hT hTc
  refine ⟨fun i => B (e (Sum.inl i)), fun i j => hB _ _, ?_⟩
  intro i
  apply (div_le_iff₀ hd').mpr
  have hi := hdist (e (Sum.inl i))
  simpa only [T, e.symm_apply_apply, T₀, Sum.elim_inl] using hi

end Matrix
