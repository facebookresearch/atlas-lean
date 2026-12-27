/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The stochastic cone of a Lie Markov model

The rate from state `j` to state `i` is the entry in row `i`, column `j`.
Thus the elementary generator for `i ≠ j` has `1` at `(i,j)` and `-1` at `(j,j)`.
Its coefficient in a zero-column-sum matrix is exactly that matrix's `(i,j)` entry.
The cone lives in real matrices, whereas linear generation of a model is over `ℂ`.

Theorem 2.2 is a result about *all* complex rate subspaces; it needs no bracket closure.
We use the halfspace characterization of polyhedrality and strong convexity in the sense
of containing no line. In particular, containing zero does not by itself imply strong convexity.
-/

@[expose] public section

open Matrix Module Submodule ProbabilityTheory

namespace Phylogenetics.LieMarkov

variable {ι : Type*} [Fintype ι]

private abbrev complexify : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ :=
  Complex.ofRealAm.toLinearMap.mapMatrix

/-- The **general rate space** over a semiring `R` on a finite state set `ι` consists of all
square matrices over `R` whose columns sum to zero. The real and complex instances give the
two ambient spaces for the stochastic cone; nonnegativity is not imposed on either space.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2), §2, equation (1), for `ℝ` and `ℂ`;
the zero-column-sum definition is extended here to semirings. -/
def generalRateSpace (R : Type*) (ι : Type*) [Semiring R] [Fintype ι] :
    Submodule R (Matrix ι ι R) where
  carrier := {Q | ∀ j, ∑ i, Q i j = 0}
  zero_mem' := by
    intro j
    simp
  add_mem' := by
    intro Q R hQ hR j
    change ∑ i, (Q i j + R i j) = 0
    rw [Finset.sum_add_distrib, hQ j, hR j, add_zero]
  smul_mem' := by
    intro c Q hQ j
    change ∑ i, c * Q i j = 0
    rw [← Finset.mul_sum, hQ j, mul_zero]

private abbrev offDiag (ι : Type*) := {p : ι × ι // p.1 ≠ p.2}

private abbrev offDiagEntry (p : offDiag ι) : Module.Dual ℝ (Matrix ι ι ℝ) :=
  Matrix.entryLinearMap ℝ ℝ p.val.1 p.val.2

/-- **Stochastic cone.** For a finite state set and a complex matrix subspace `L`, this is
`L ∩ L⁺_GM`, represented in real matrices by requiring the entrywise complexification to lie
in `L`, all column sums to vanish, and all off-diagonal entries to be nonnegative.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams, *Lie Markov models with purine/pyrimidine
symmetry*, [arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2), §2, Definition 2.3. -/
noncomputable def stochasticCone (L : Submodule ℂ (Matrix ι ι ℂ)) : PointedCone ℝ (Matrix ι ι ℝ) :=
  PointedCone.ofSubmodule ((L.restrictScalars ℝ).comap Complex.ofRealAm.toLinearMap.mapMatrix ⊓
    generalRateSpace ℝ ι) ⊓ PointedCone.dual LinearMap.id
      (Set.range fun p : {p : ι × ι // p.1 ≠ p.2} => Matrix.entryLinearMap ℝ ℝ p.val.1 p.val.2)

/-- On a finite state set, a real matrix `Q` belongs to the stochastic cone of the complex
matrix subspace `L` iff its entrywise complexification belongs to `L` and its transpose is a
rate matrix (nonnegative off-diagonal entries and zero row sums of the transpose).

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2),
§2, equation (1) and Definition 2.3. -/
theorem mem_stochasticCone {L : Submodule ℂ (Matrix ι ι ℂ)} {Q : Matrix ι ι ℝ} :
    Q ∈ stochasticCone L ↔ Q.map Complex.ofReal ∈ L ∧ IsRateMatrix Q.transpose := by
  change ((_ ∈ L ∧ ∀ j, ∑ i, Q i j = 0) ∧
    ∀ ⦃f⦄, f ∈ Set.range offDiagEntry → 0 ≤ f Q) ↔ _
  constructor
  · rintro ⟨⟨hL, hsum⟩, hpos⟩
    exact ⟨hL, fun i j hij => hpos (Set.mem_range_self (f := offDiagEntry) ⟨(j, i), hij.symm⟩),
      hsum⟩
  · rintro ⟨hL, hQ⟩
    refine ⟨⟨hL, hQ.sum_row⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hQ.nonneg_of_ne p.property.symm

/-- A complex matrix subspace on a finite state set **has a stochastic basis** when some
complex-linearly independent subset of its real stochastic rate matrices (embedded in complex
matrices entrywise) spans the whole subspace over `ℂ`. Zero rates are allowed.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2),
§2, paragraph preceding Definition 2.1 and Remark 1. -/
def HasStochasticBasis (L : Submodule ℂ (Matrix ι ι ℂ)) : Prop :=
  ∃ b ⊆ (fun Q : Matrix ι ι ℝ => Q.map Complex.ofReal) '' (stochasticCone L : Set (Matrix ι ι ℝ)),
    LinearIndepOn ℂ id b ∧ span ℂ b = L

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A complex matrix Lie subalgebra `L` on a finite state set is a **Lie Markov model** when
its matrices have zero column sums and it has a complex basis of real rate matrices with
nonnegative off-diagonal entries. The Lie bracket is the matrix commutator.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2),
§2, Definition 2.1. -/
def IsLieMarkovModel [DecidableEq ι] (L : LieSubalgebra ℂ (Matrix ι ι ℂ)) : Prop :=
  L.toSubmodule ≤ generalRateSpace ℂ ι ∧ HasStochasticBasis L.toSubmodule

-- A subspace is cut out by the coordinates on its quotient, with both signs.
private theorem subspace_dualFG {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) : (PointedCone.ofSubmodule S).DualFG .id := by
  let b := Module.finBasis ℝ (V ⧸ S)
  let f (i : Fin (finrank ℝ (V ⧸ S))) := (b.coord i).comp S.mkQ
  let t := Set.range f ∪ Set.range (-f)
  have ht : t.Finite := (Set.finite_range f).union (Set.finite_range (-f))
  suffices h : PointedCone.dual LinearMap.id t = PointedCone.ofSubmodule S by
    rw [← h]
    exact PointedCone.DualFG.dual_of_finite _ ht
  apply PointedCone.ext
  intro x
  change (∀ ⦃g⦄, g ∈ t → 0 ≤ g x) ↔ x ∈ S
  rw [← Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    apply b.ext_elem
    intro i
    have hp := h (Set.mem_union_left _ (Set.mem_range_self (f := f) i))
    have hn := h (Set.mem_union_right _ (Set.mem_range_self (f := -f) i))
    simpa only [map_zero, Finsupp.zero_apply] using
      (show b.repr (Submodule.Quotient.mk x) i = 0 from le_antisymm (neg_nonneg.mp hn) hp)
  · intro hx g hg
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change 0 ≤ b.coord i (Submodule.Quotient.mk x)
      simp [hx]
    · change 0 ≤ -(b.coord i (Submodule.Quotient.mk x))
      simp [hx]

private theorem cone_salient (L : Submodule ℂ (Matrix ι ι ℂ)) :
    (stochasticCone L).toConvexCone.Salient := by
  classical
  intro Q hQ hne hneg
  have hp := (mem_stochasticCone.mp hQ).2
  have hn := (mem_stochasticCone.mp hneg).2
  have off (i j : ι) (h : i ≠ j) : Q i j = 0 :=
    le_antisymm (neg_nonneg.mp (hn.nonneg_of_ne h.symm)) (hp.nonneg_of_ne h.symm)
  apply hne
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · calc Q i i = -∑ j ∈ Finset.univ.erase i, Q j i := hp.diag_eq i
         _ = 0 := by rw [Finset.sum_eq_zero (fun j hj => off j i (Finset.ne_of_mem_erase hj)),
                         neg_zero]
  · exact off i j hij

-- Separate the real and imaginary coefficients in a complex linear relation.
omit [Fintype ι] in
private theorem independent_complexify {κ : Type*} [Finite κ] {v : κ → Matrix ι ι ℝ}
    (h : LinearIndependent ℝ v) : LinearIndependent ℂ (fun k => complexify (v k)) := by
  let := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc k
  have entry (i j : ι) : ∑ a, c a * (v a i j : ℂ) = 0 := by
    simpa [Matrix.sum_apply, Matrix.smul_apply] using congrArg (fun A : Matrix ι ι ℂ => A i j) hc
  apply Complex.ext
  · apply h (fun a => (c a).re) _ k
    ext i j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (entry i j)
  · apply h (fun a => (c a).im) _ k
    ext i j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Complex.im_sum, Complex.mul_im] using
      congrArg Complex.im (entry i j)

omit [Fintype ι] in
private theorem span_finrank_complexify [Finite ι] (s : Set (Matrix ι ι ℝ)) :
    finrank ℝ (span ℝ s) = finrank ℂ (span ℂ (complexify '' s)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨b, hbs, hb, hi⟩ := exists_linearIndependent ℝ s
  let : Finite b := hi.finite
  let := Fintype.ofFinite b
  have hspan : span ℂ (complexify '' b) = span ℂ (complexify '' s) := by
    apply le_antisymm (span_mono (Set.image_mono hbs)) (span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact span_subset_span ℝ ℂ _ (apply_mem_span_image_of_mem_span complexify
      (hb.symm ▸ (subset_span hx)))
  have hc := finrank_span_eq_card (independent_complexify hi)
  have hr := finrank_span_eq_card hi
  rw [← hb, ← hspan]
  have he : Set.range (fun k : b => complexify k.val) = complexify '' b := by
    ext y
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k.property, hk⟩, fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩⟩
  rw [he] at hc
  change finrank ℝ (span ℝ (Set.range (Subtype.val : b → Matrix ι ι ℝ))) = Fintype.card b at hr
  rw [Subtype.range_val (s := b)] at hr
  exact hr.trans hc.symm

/-- On a finite state set a complex matrix subspace `L` has a stochastic basis if and only
if it is generated over `ℂ` by its real stochastic rate matrices, embedded entrywise. No
independence is required of this generating set.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2), §2, Remark 1. -/
theorem hasStochasticBasis_iff_span (L : Submodule ℂ (Matrix ι ι ℂ)) :
    HasStochasticBasis L ↔ span ℂ ((fun Q : Matrix ι ι ℝ => Q.map Complex.ofReal) ''
      (stochasticCone L : Set (Matrix ι ι ℝ))) = L := by
  let s := complexify '' (stochasticCone L : Set (Matrix ι ι ℝ))
  have hle : span ℂ s ≤ L := by
    apply span_le.mpr
    rintro _ ⟨Q, hQ, rfl⟩
    exact (mem_stochasticCone.mp hQ).1
  constructor
  · rintro ⟨b, hb, _, he⟩
    exact le_antisymm hle (he.ge.trans (span_mono hb))
  · intro he
    obtain ⟨b, hb, hspan, hi⟩ := exists_linearIndependent ℂ s
    exact ⟨b, hb, hi, hspan.trans he⟩

/-- **Stochastic cone theorem.** For a complex matrix subspace `L` on a finite set of states,
its real zero-column-sum matrices with nonnegative off-diagonal entries form a strongly convex
polyhedral cone: it contains no line and is cut out by finitely many homogeneous linear
inequalities. The dimension of its real span is at most the complex dimension of `L`, with
equality exactly when `L` has a stochastic basis (equivalently, a stochastic generating set).
The statement applies in particular to every subspace of the general rate-matrix space.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2),
§2, Theorem 2.2 assumes `L` is contained in the complex space of zero-column-sum rate matrices;
Remark 1 identifies stochastic generation with the existence of a stochastic basis. The extension
to arbitrary complex matrix subspaces is derived here. -/
theorem stochasticCone_theorem (L : Submodule ℂ (Matrix ι ι ℂ)) :
    (stochasticCone L).toConvexCone.Salient ∧ (stochasticCone L).DualFG .id ∧
    finrank ℝ (span ℝ (stochasticCone L : Set (Matrix ι ι ℝ))) ≤ finrank ℂ L ∧
    (finrank ℝ (span ℝ (stochasticCone L : Set (Matrix ι ι ℝ))) = finrank ℂ L ↔
      HasStochasticBasis L) := by
  classical
  let s := complexify '' (stochasticCone L : Set (Matrix ι ι ℝ))
  have hle : span ℂ s ≤ L := span_le.mpr fun _ ⟨_, hQ, e⟩ => e ▸ (mem_stochasticCone.mp hQ).1
  have hd : finrank ℝ (span ℝ (stochasticCone L : Set (Matrix ι ι ℝ))) = finrank ℂ (span ℂ s) :=
    span_finrank_complexify _
  refine ⟨cone_salient L, (subspace_dualFG _).inf (PointedCone.DualFG.dual_of_finite _
    (Set.finite_range _)), hd.trans_le (Submodule.finrank_mono hle), ?_⟩
  rw [hd, hasStochasticBasis_iff_span]
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle,
    congrArg (fun U : Submodule ℂ (Matrix ι ι ℂ) => finrank ℂ U)⟩

/-- For every complex matrix subspace `L` on a finite state set, the complex linear span
of its real stochastic rate matrices has the same stochastic cone as `L`. It is a strict
subspace if and only if `L` has no stochastic basis. This is a statement about linear span,
not Lie span.

Sources:
Fernández-Sánchez, Sumner, Jarvis & Woodhams,
[arXiv:1206.1401v2](https://arxiv.org/abs/1206.1401v2), §2, Remark 2 states the linear-span
conclusions for a complex Lie algebra of zero-column-sum rate matrices without a stochastic basis.
The same-cone identity and the strictness criterion for arbitrary complex matrix subspaces are
derived here. -/
theorem stochasticCone_span (L : Submodule ℂ (Matrix ι ι ℂ)) :
    let S := span ℂ ((fun Q : Matrix ι ι ℝ => Q.map Complex.ofReal) ''
      (stochasticCone L : Set (Matrix ι ι ℝ)))
    stochasticCone S = stochasticCone L ∧ (S < L ↔ ¬ HasStochasticBasis L) := by
  dsimp only
  let S := span ℂ (complexify '' (stochasticCone L : Set (Matrix ι ι ℝ)))
  have hle : S ≤ L := by
    apply span_le.mpr
    rintro _ ⟨Q, hQ, rfl⟩
    exact (mem_stochasticCone.mp hQ).1
  constructor
  · apply PointedCone.ext
    intro Q
    constructor
    · intro h
      obtain ⟨hs, hp⟩ := mem_stochasticCone.mp h
      exact mem_stochasticCone.mpr ⟨hle hs, hp⟩
    · intro h
      exact mem_stochasticCone.mpr ⟨subset_span ⟨Q, h, rfl⟩, (mem_stochasticCone.mp h).2⟩
  · rw [hasStochasticBasis_iff_span]
    exact ⟨ne_of_lt, lt_of_le_of_ne hle⟩

end Phylogenetics.LieMarkov
