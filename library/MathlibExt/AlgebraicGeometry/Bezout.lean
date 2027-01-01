/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
# Bézout's theorem (projective, with multiplicity)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.AlgebraicGeometry.Bezout` —
bezout_projective_multiplicity (manifest `manifests/problems/bezout_projective_multiplicity.toml`,
rev 1, submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.BezoutWanted` namespace.
Mathematical statements are unchanged, except for one correction recorded as a Lean variant:
`intersectionMultiplicity` now takes `Module.length` over the local ring
`localRingAt q` (the ring of the quotient module), not over `K`. Source: É. Bézout, *Théorie générale des équations algébriques*, Paris, 1779. Modern projective formulation: see Eisenbud, *Commutative Algebra*, Chapter 12, or Hartshorne, *Algebraic Geometry*, Ch. I §7. Listed as §50 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
The present module also holds the statement `bezout_multiplicity`, moved here from the
wanted library with its statement and documentation unchanged, together with the definitions it
uses, and supplies its proof.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic
public import MathlibExt.AlgebraicGeometry.Bezout.ChartIndependence
public import MathlibExt.AlgebraicGeometry.Bezout.Dehomogenize
public import MathlibExt.AlgebraicGeometry.Bezout.HilbertFunction
public import MathlibExt.AlgebraicGeometry.Bezout.HomogeneousRegular
public import MathlibExt.AlgebraicGeometry.Bezout.LocalLength

/-!
# Bézout's theorem (projective, with multiplicity)

For `n` homogeneous polynomials `f_1, …, f_n` of total degrees
`d_1, …, d_n ≥ 1` in `n + 1` variables over an algebraically closed
field with finite common projective zero set, the sum of intersection
multiplicities at the common zeros equals `∏ d_k`. §50 of Knill's
*Some Fundamental Theorems in Mathematics*.

The intersection multiplicity is constructed via the affine cone
(Eisenbud, *Commutative Algebra*, Ch. 12). For `p ∈ ℙⁿ` with rep
`v ≠ 0`, choose any index `i` with `v_i ≠ 0`, let
`q_j = v_j / v_i` (so `q_i = 1`), localise `K[X_0, …, X_n]` at the
maximal ideal of `q`, and take the `Module.length` over the local ring of the
quotient by `(f_1, …, f_n, X_i − 1)`. The `X_i − 1` factor cuts the
affine cone down to the transverse hyperplane slice.

-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.BezoutWanted
namespace AlgebraicGeometry

-- The full names of the declarations moved here from the wanted module repeat
-- `AlgebraicGeometry`; they keep the names that the graph's rows link.
set_option linter.dupNamespace false

open scoped LinearAlgebra.Projectivization
open MvPolynomial

variable {K : Type*} [Field K]

/-- **Projective space.** For a division ring $K$ and $n \in \mathbb{N}$, the projective space
$\mathbb{P}^n(K)$ is the projectivization of $K^{n+1}$: the set of nonzero vectors of $K^{n+1}$
modulo multiplication by nonzero scalars, equivalently the lines through the origin. -/
abbrev ProjSpace (K : Type*) [DivisionRing K] (n : ℕ) :=
  ℙ K (Fin (n + 1) → K)

/-- **Projective vanishing set.** For a field $K$ and a polynomial $f \in K[X_0, \dots, X_n]$, the
vanishing set of $f$ is the set of points $p \in \mathbb{P}^n(K)$ such that $f(v) = 0$, where
$v \in K^{n+1} \setminus \{0\}$ is the chosen representative of $p$.

When $f$ is homogeneous of degree $d$, $f(\lambda v) = \lambda^d f(v)$, so this set does not depend
on the choice of representatives. -/
def vanishingSet {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) :
    Set (ProjSpace K n) :=
  {p | MvPolynomial.eval (Projectivization.rep p) f = 0}

/-- **Chart index of a projective point.** For a field $K$ and a point $p \in \mathbb{P}^n(K)$
with chosen representative $v = (v_0, \dots, v_n) \in K^{n+1} \setminus \{0\}$, the chart index of
$p$ is a fixed choice of an index $i \in \{0, \dots, n\}$ with $v_i \neq 0$. -/
noncomputable def chartIndex {n : ℕ} (p : ProjSpace K n) : Fin (n + 1) :=
  Classical.choose (Function.ne_iff.mp p.rep_ne_zero)

lemma chartIndex_rep_ne_zero {n : ℕ} (p : ProjSpace K n) :
    Projectivization.rep p (chartIndex p) ≠ 0 :=
  Classical.choose_spec (Function.ne_iff.mp p.rep_ne_zero)

/-- **Affine coordinates of a projective point.** For a field $K$ and a point
$p \in \mathbb{P}^n(K)$, let $v = (v_0, \dots, v_n) \in K^{n+1} \setminus \{0\}$ be the chosen
representative of $p$ and $i$ its chart index (a chosen index with $v_i \neq 0$). The affine cone
coordinates of $p$ are the vector $q \in K^{n+1}$ with $q_j = v_j / v_i$ for every $j$; in
particular $q_i = 1$. -/
noncomputable def affineConeCoord {n : ℕ} (p : ProjSpace K n) :
    Fin (n + 1) → K :=
  fun j => Projectivization.rep p j / Projectivization.rep p (chartIndex p)

/-- **Evaluation at an affine point.** For a field $K$ and a point
$q = (q_0, \dots, q_n) \in K^{n+1}$, this is the ring homomorphism $K[X_0, \dots, X_n] \to K$
sending each polynomial $g$ to its value $g(q)$; it fixes $K$ and sends $X_j$ to $q_j$. -/
noncomputable def evalAt {n : ℕ} (q : Fin (n + 1) → K) :
    MvPolynomial (Fin (n + 1)) K →+* K :=
  MvPolynomial.eval q

lemma evalAt_surjective {n : ℕ} (q : Fin (n + 1) → K) :
    Function.Surjective (evalAt q) := by
  intro k
  refine ⟨MvPolynomial.C k, ?_⟩
  simp [evalAt, MvPolynomial.eval_C]

/-- **Maximal ideal of an affine point.** For a field $K$ and a point $q \in K^{n+1}$, this is the
ideal of $K[X_0, \dots, X_n]$ consisting of the polynomials $g$ with $g(q) = 0$, that is, the
kernel of evaluation at $q$.

It is a maximal ideal, since evaluation at $q$ is surjective onto $K$. -/
noncomputable def maxIdealAt {n : ℕ} (q : Fin (n + 1) → K) :
    Ideal (MvPolynomial (Fin (n + 1)) K) :=
  RingHom.ker (evalAt q)

instance maxIdealAt_isMaximal {n : ℕ} (q : Fin (n + 1) → K) :
    (maxIdealAt q).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAt_surjective q)

instance maxIdealAt_isPrime {n : ℕ} (q : Fin (n + 1) → K) :
    (maxIdealAt q).IsPrime :=
  (maxIdealAt_isMaximal q).isPrime

/-- **Local ring of affine space at a point.** For a field $K$ and a point $q \in K^{n+1}$, this is
the localization of $K[X_0, \dots, X_n]$ at the maximal ideal of $q$ (the ideal of polynomials
vanishing at $q$), that is, the local ring of affine space $\mathbb{A}^{n+1}$ at $q$. -/
noncomputable abbrev localRingAt {n : ℕ} (q : Fin (n + 1) → K) :=
  Localization.AtPrime (maxIdealAt q)

/-- **Intersection multiplicity at a projective point.** Let $K$ be a field and
$f_1, \dots, f_n \in K[X_0, \dots, X_n]$. For a point $p \in \mathbb{P}^n(K)$, let $i$ be its chart
index, $q \in K^{n+1}$ its affine cone coordinates (so $q_i = 1$), and $\mathcal{O}_q$ the
localization of $K[X_0, \dots, X_n]$ at the maximal ideal of $q$. The intersection multiplicity
of $f_1, \dots, f_n$ at $p$ is the length, as an $\mathcal{O}_q$-module, of the quotient of
$\mathcal{O}_q$ by the ideal generated by $f_1, \dots, f_n$ and $X_i - 1$; it is an element of
$\mathbb{N} \cup \{\infty\}$.

The value is $\infty$ exactly when this quotient does not have finite length, for example along
a positive-dimensional component of the common zero set. -/
noncomputable def intersectionMultiplicity {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) K)
    (p : ProjSpace K n) : ℕ∞ :=
  let q := affineConeCoord p
  let i := chartIndex p
  let φ : MvPolynomial (Fin (n + 1)) K →+* localRingAt q := algebraMap _ _
  let I : Ideal (localRingAt q) :=
    Ideal.span ((Set.range fun k : Fin n => φ (f k)) ∪ {φ (X i - C 1)})
  Module.length (localRingAt q) (localRingAt q ⧸ I)

attribute [local instance] MvPolynomial.gradedAlgebra

open MathlibExt.AlgebraicGeometry.Bezout

private lemma eval_linearForm {m : ℕ} (a v : Fin m → K) :
    eval v (linearForm a) = ∑ j, a j * v j := by
  simp [linearForm]

private lemma linearForm_ne_zero {m : ℕ} {a : Fin m → K} (ha : a ≠ 0) : linearForm a ≠ 0 := by
  intro h
  apply ha
  funext j
  have := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff (Finsupp.single j 1)) h
  simpa [linearForm, MvPolynomial.coeff_sum, coeff_C_mul, coeff_X,
    Finsupp.single_eq_single_iff] using this

private lemma linearForm_single {m : ℕ} (i : Fin m) : linearForm (Pi.single i (1 : K)) = X i := by
  simp [linearForm, Pi.single_apply]

/-- A linear form not vanishing at finitely many nonzero vectors. -/
private lemma exists_linearForm_ne_zero [Infinite K] {m : ℕ} (s : Finset (Fin m → K))
    (hs : ∀ v ∈ s, v ≠ 0) : ∃ a : Fin m → K, ∀ v ∈ s, eval v (linearForm a) ≠ 0 := by
  classical
  have hP : (∏ v ∈ s, linearForm v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => linearForm_ne_zero (hs v hv)
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  apply hP
  apply MvPolynomial.funext
  intro a
  obtain ⟨v, hv, hva⟩ := hcon a
  rw [map_prod, map_zero]
  apply Finset.prod_eq_zero hv
  rw [eval_linearForm] at hva ⊢
  rw [← hva]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Homogeneous polynomials vanish at a point of projective space iff they vanish at any
representative. -/
private lemma eval_rep_eq_zero_iff {n : ℕ} {g : MvPolynomial (Fin (n + 1)) K} {e : ℕ}
    (hg : g.IsHomogeneous e) {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    eval (Projectivization.mk K v hv).rep g = 0 ↔ eval v g = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hc, Units.smul_def, hg.eval_smul]
  simp [c.ne_zero]

private lemma rep_mk_eq_smul {n : ℕ} {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (Projectivization.mk K v hv).rep = c • v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨c, c.ne_zero, by rw [← hc, Units.smul_def]⟩

private lemma eval_smul_linearForm {m : ℕ} (a : Fin m → K) (c : K) (v : Fin m → K) :
    eval (c • v) (linearForm a) = c * eval v (linearForm a) := by
  rw [(linearForm_isHomogeneous a).eval_smul, pow_one]

/-- The intersection multiplicity, computed in the affine chart `ℓ = 1` of any linear form `ℓ`
not vanishing at the point. -/
private lemma intersectionMultiplicity_eq_length {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) K)
    (d : Fin n → ℕ) (hd : ∀ k, (f k).IsHomogeneous (d k)) (p : ProjSpace K n)
    (a : Fin (n + 1) → K) (ha : eval p.rep (linearForm a) ≠ 0) :
    intersectionMultiplicity f p =
      Module.length (Bezout.localRingAt ((eval p.rep (linearForm a))⁻¹ • p.rep))
        (Bezout.localRingAt ((eval p.rep (linearForm a))⁻¹ • p.rep) ⧸
          Ideal.span ((Set.range fun k => algebraMap _
              (Bezout.localRingAt ((eval p.rep (linearForm a))⁻¹ • p.rep)) (f k)) ∪
            {algebraMap _ (Bezout.localRingAt ((eval p.rep (linearForm a))⁻¹ • p.rep))
              (linearForm a - 1)})) := by
  set i := chartIndex p
  set q := affineConeCoord p
  have hi : p.rep i ≠ 0 := chartIndex_rep_ne_zero p
  have hq : eval q (linearForm (Pi.single i 1)) = 1 := by
    rw [linearForm_single, eval_X]
    simp [q, affineConeCoord, i, hi]
  set c : K := p.rep i / eval p.rep (linearForm a)
  have hc : c ≠ 0 := div_ne_zero hi ha
  have hcq : c • q = (eval p.rep (linearForm a))⁻¹ • p.rep := by
    funext j
    have hi' : p.rep (chartIndex p) ≠ 0 := hi
    simp only [q, c, affineConeCoord, Pi.smul_apply, smul_eq_mul, i]
    field_simp
  have hb : eval (c • q) (linearForm a) = 1 := by
    rw [hcq, eval_smul_linearForm, inv_mul_cancel₀ ha]
  have key := length_eq_of_smul f d hd q c hc (Pi.single i 1) a hq hb
  rw [← hcq, ← key, linearForm_single]
  rfl

/-- **Bézout's theorem with multiplicity, for forms of positive degree.** Let $K$ be an
algebraically closed field, let $n \in \mathbb{N}$, and let $f_1, \dots, f_n \in
K[X_0, \dots, X_n]$ and integers $d_1, \dots, d_n \ge 1$ be such that each $f_k$ is homogeneous of
degree $d_k$. Suppose the common projective zero set
$Z = V(f_1) \cap \dots \cap V(f_n) \subseteq \mathbb{P}^n(K)$ is finite. Then
$\sum_{p \in Z} i_p(f_1, \dots, f_n) = d_1 d_2 \cdots d_n$ in $\mathbb{N} \cup \{\infty\}$,
where $i_p(f_1, \dots, f_n)$ is the intersection multiplicity of $f_1, \dots, f_n$ at $p$. -/
public theorem bezout_multiplicity_of_isHomogeneous [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) K)
    (d : Fin n → ℕ) (hd : ∀ k, (f k).IsHomogeneous (d k))
    (hd_pos : ∀ k, 1 ≤ d k)
    (hfin : (⋂ k, vanishingSet (f k)).Finite) :
    ∑ᶠ p ∈ (⋂ k, vanishingSet (f k)), intersectionMultiplicity f p
      = (∏ k, d k : ℕ∞) := by
  classical
  set Z := ⋂ k, vanishingSet (f k) with hZ
  have hmemZ : ∀ p : ProjSpace K n, p ∈ Z ↔ ∀ k, eval p.rep (f k) = 0 := by
    intro p; simp [hZ, vanishingSet]
  -- a linear form not vanishing on `Z`
  obtain ⟨a, ha⟩ := exists_linearForm_ne_zero (hfin.toFinset.image Projectivization.rep)
    (by simp [Projectivization.rep_ne_zero])
  have haZ : ∀ p ∈ Z, eval p.rep (linearForm a) ≠ 0 := fun p hp =>
    ha _ (Finset.mem_image_of_mem _ (by simpa using hp))
  set ℓ := linearForm a with hℓ
  set I : Ideal (MvPolynomial (Fin (n + 1)) K) := Ideal.span (Set.range f) with hI
  -- the forms and `ℓ` form a regular sequence
  have hreg := isWeaklyRegular_of_zeroLocus_eq_zero (List.ofFn f ++ [ℓ]) (by simp) ?hom ?zero
  case hom =>
    intro y hy
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hy
    rcases hy with ⟨k, rfl⟩ | rfl
    · exact ⟨d k, hd_pos k, hd k⟩
    · exact ⟨1, one_pos, linearForm_isHomogeneous a⟩
  case zero =>
    intro x hx
    by_contra hx0
    have hxf : ∀ k, eval x (f k) = 0 := fun k => hx _ (by simp)
    have hxl : eval x ℓ = 0 := hx _ (by simp)
    set p := Projectivization.mk K x hx0
    have hp : p ∈ Z := (hmemZ p).2 fun k => (eval_rep_eq_zero_iff (hd k) hx0).2 (hxf k)
    exact haZ p hp ((eval_rep_eq_zero_iff (linearForm_isHomogeneous a) hx0).2 hxl)
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hreg
  obtain ⟨hf, hl⟩ := hreg
  have hofList :
      Ideal.ofList (List.ofFn f) • (⊤ : Submodule _ (MvPolynomial (Fin (n + 1)) K)) = I := by
    simp [Ideal.ofList, I, Ideal.mul_top, List.mem_ofFn]
    rfl
  have hlI : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ I) ℓ := by
    rw [← hofList]; exact hl
  obtain ⟨T, hT⟩ := hilbertFn_eventually_eq_prod f d hd hf
  have hIhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨k, rfl⟩
    exact ⟨d k, (mem_homogeneousSubmodule _ _).2 (hd k)⟩
  obtain ⟨hfd, hrank⟩ := finrank_quotient_sub_one I hIhom a hlI _ T hT
  set J := I ⊔ Ideal.span {ℓ - 1} with hJ
  obtain ⟨-, hsum⟩ := finrank_eq_finsum_length J
  rw [hrank] at hsum
  have hV : ∀ v : Fin (n + 1) → K, (∀ g ∈ J, eval v g = 0) ↔
      (∀ k, eval v (f k) = 0) ∧ eval v ℓ = 1 := by
    intro v
    change J ≤ RingHom.ker (eval v) ↔ _
    simp [J, I, sup_le_iff, Ideal.span_le, Set.range_subset_iff, sub_eq_zero]
  rw [← Nat.cast_prod, hsum]
  have hJmap : ∀ v : Fin (n + 1) → K, J.map (algebraMap _ (Bezout.localRingAt v)) =
      Ideal.span ((Set.range fun k => algebraMap _ (Bezout.localRingAt v) (f k)) ∪
        {algebraMap _ (Bezout.localRingAt v) (ℓ - 1)}) := by
    intro v
    rw [hJ, hI, ← Ideal.span_union, Ideal.map_span, Set.image_union, Set.image_singleton,
      ← Set.range_comp]
    rfl
  refine finsum_mem_eq_of_bijOn (fun p => (eval p.rep ℓ)⁻¹ • p.rep) ⟨?_, ?_, ?_⟩ ?_
  · intro p hp
    refine (hV _).2 ⟨fun k => ?_, ?_⟩
    · rw [(hd k).eval_smul, ((hmemZ p).1 hp k), mul_zero]
    · rw [eval_smul_linearForm, inv_mul_cancel₀ (haZ p hp)]
  · intro p hp p' hp' hpp
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep p',
      Projectivization.mk_eq_mk_iff']
    refine ⟨eval p.rep ℓ * (eval p'.rep ℓ)⁻¹, ?_⟩
    simp only at hpp
    rw [mul_smul, ← hpp, smul_smul, mul_inv_cancel₀ (haZ p hp), one_smul]
  · intro v hv
    obtain ⟨hvf, hvl⟩ := (hV v).1 hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [hℓ, eval_linearForm] at hvl
      simp at hvl
    refine ⟨Projectivization.mk K v hv0,
      (hmemZ _).2 fun k => (eval_rep_eq_zero_iff (hd k) hv0).2 (hvf k), ?_⟩
    obtain ⟨c, hc, hrep⟩ := rep_mk_eq_smul hv0
    simp only
    rw [hrep, eval_smul_linearForm, hvl, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro p hp
    rw [intersectionMultiplicity_eq_length f d hd p a (haZ p hp), hJmap]


/-- **Bézout's theorem (with multiplicity).** Let $K$ be an algebraically closed field, let
$n \in \mathbb{N}$, and let $f_1, \dots, f_n \in K[X_0, \dots, X_n]$ and integers
$d_1, \dots, d_n \ge 1$ be such that each $f_k$ is homogeneous of degree $d_k$ and has total
degree exactly $d_k$. Suppose the common projective zero set
$Z = V(f_1) \cap \dots \cap V(f_n) \subseteq \mathbb{P}^n(K)$ is finite. Then
$\sum_{p \in Z} i_p(f_1, \dots, f_n) = d_1 d_2 \cdots d_n$ in $\mathbb{N} \cup \{\infty\}$,
where $i_p(f_1, \dots, f_n)$ is the intersection multiplicity of $f_1, \dots, f_n$ at $p$.

The total degree hypothesis rules out $f_k = 0$, which is homogeneous of every degree but has
total degree $0$.

Source: É. Bézout, *Théorie générale des équations algébriques*, Paris, 1779. Modern projective
formulation: see Eisenbud, *Commutative Algebra*, Chapter 12, or Hartshorne, *Algebraic Geometry*,
Ch. I §7. Listed as §50 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `bezout_projective_multiplicity`. -/
public theorem bezout_multiplicity [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) K)
    (d : Fin n → ℕ) (_hd : ∀ k, (f k).IsHomogeneous (d k))
    (_hdeg : ∀ k, (f k).totalDegree = d k)
    (_hd_pos : ∀ k, 1 ≤ d k)
    (_hfin : (⋂ k, vanishingSet (f k)).Finite) :
    ∑ᶠ p ∈ (⋂ k, vanishingSet (f k)), intersectionMultiplicity f p
      = (∏ k, d k : ℕ∞) :=
  bezout_multiplicity_of_isHomogeneous f d _hd _hd_pos _hfin

end AlgebraicGeometry

end MathlibExt.AlgebraicGeometry.BezoutWanted
