/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws

/-!
# Agreement tests for ensembles of local functions

Let $\mathcal F$ be the family of faces with $k$ vertices of a pure weighted simplicial complex,
endowed with the complex's $k$-face law, and let $\alpha$ be an alphabet. A local ensemble assigns
to each $s \in \mathcal F$ a function $f_s : s \to \alpha$. An agreement test is $\mathcal F$ with
its law together with a distribution $\mathcal D$ on pairs $(s_1, s_2) \in \mathcal F^2$ with
$s_1 \cap s_2 \ne \emptyset$; it accepts a pair when $f_{s_1}$ and $f_{s_2}$ agree on
$s_1 \cap s_2$, and its acceptance probability is the probability of acceptance under
$\mathcal D$. The ensemble is $\eta$-close to global when some $G$ satisfies $f_s = G|_s$ with
probability at least $1 - \eta$ for $s$ drawn from the $k$-face law. For the alphabet $\{0, 1\}$
this is direct product testing.

## Main definitions

* `Cslib.Complexity.PCP.LocalEnsemble` and `Cslib.Complexity.PCP.LocalEnsemble.AgreesOn`.
* `Cslib.Complexity.PCP.AgreementTest`, `Cslib.Complexity.PCP.AgreementTest.acceptanceProbability`
  and `Cslib.Complexity.PCP.AgreementTest.IsCloseToGlobal`.

## Main statements

* `Cslib.Complexity.PCP.LocalEnsemble.agreesOn_iff`,
  `Cslib.Complexity.PCP.AgreementTest.acceptanceProbability_eq` and
  `Cslib.Complexity.PCP.AgreementTest.isCloseToGlobal_iff`: the definitions unfolded.

## Conventions

* The family $\mathcal F$ endowed with a distribution is the set of faces with $k$ vertices of a
  pure weighted complex `MathlibExt.Combinatorics.PureWeightedComplex K d`, $k \le d + 1$, with its
  $k$-face law. For $k \ge 1$, every finite family of $k$-element subsets of $\mathbb N$ with a
  distribution giving positive mass to each member arises in this way: it is the set of top faces
  of the complex of all subsets of its members, of dimension $k - 1$, with that distribution as
  top law.
* The ground set is $\mathbb N$: a global function is $G : \mathbb N \to \alpha$, and only its
  values at the vertices matter.
* Probabilities are real numbers in $[0, 1]$.

Related: `MathlibExt.Combinatorics.PureWeightedComplexOfRank.faceLaw`.

## References

* O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to proving the
  PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (not read; unverified)
* [I. Dinur and D. Steurer, *Direct product testing*][dinurSteurerDirectProductTR13179]
  (not read; unverified)
* [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
  expanders*][dinurKaufmanAgreementTR17089] (not read; unverified)
-/

public section

namespace Cslib.Complexity.PCP

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Local ensembles.** For a finite family $K$ of finite subsets of $\mathbb N$, a natural number
$k$ and an alphabet $\alpha$, a local ensemble $\{f_s\}$ assigns to each member $s$ of $K$ with $k$
elements a function $f_s : s \to \alpha$, defined on the elements of $s$.

Source: as defined on the repository page [Agreement tests for ensembles of local functions](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/agreement-tests-on-high-dimensional-expanders/agreement-test.md),
which credits O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to
proving the PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (the repository page gives
no public URL and no locator) (not read; unverified); [I. Dinur and D. Steurer, *Direct product
testing*][dinurSteurerDirectProductTR13179] (the repository page gives no locator) (not read;
unverified); [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
expanders*][dinurKaufmanAgreementTR17089] (the repository page gives no locator) (not read;
unverified). -/
structure LocalEnsemble (K : Finset (Finset ℕ)) (k : ℕ) (α : Type*) where
  /-- The function $f_s$ on the face $s$. -/
  toFun : (s : facesOfCard K k) → s.val → α

namespace LocalEnsemble

variable {K : Finset (Finset ℕ)} {k : ℕ} {α : Type*}

/-- **Agreement on an intersection.** For a local ensemble $\{f_s\}$ on the members of a finite
family $K$ of finite subsets of $\mathbb N$ with $k$ elements, and two such members $s_1$ and
$s_2$, the functions $f_{s_1}$ and $f_{s_2}$ agree on $s_1 \cap s_2$ when
$f_{s_1}(v) = f_{s_2}(v)$ for every $v \in s_1 \cap s_2$, that is,
$f_{s_1}|_{s_1 \cap s_2} = f_{s_2}|_{s_1 \cap s_2}$. This holds vacuously when
$s_1 \cap s_2 = \emptyset$.

Source: as defined on the repository page [Agreement tests for ensembles of local functions](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/agreement-tests-on-high-dimensional-expanders/agreement-test.md),
which credits O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to
proving the PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (the repository page gives
no public URL and no locator) (not read; unverified); [I. Dinur and D. Steurer, *Direct product
testing*][dinurSteurerDirectProductTR13179] (the repository page gives no locator) (not read;
unverified); [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
expanders*][dinurKaufmanAgreementTR17089] (the repository page gives no locator) (not read;
unverified). -/
def AgreesOn (f : LocalEnsemble K k α) (s₁ s₂ : facesOfCard K k) : Prop :=
  ∀ v (h₁ : v ∈ s₁.val) (h₂ : v ∈ s₂.val), f.toFun s₁ ⟨v, h₁⟩ = f.toFun s₂ ⟨v, h₂⟩

/-- **Agreement on an intersection unfolded.** For a local ensemble $\{f_s\}$ on the members of a
finite family $K$ of finite subsets of $\mathbb N$ with $k$ elements, and two such members $s_1$
and $s_2$, the functions $f_{s_1}$ and $f_{s_2}$ agree on $s_1 \cap s_2$ exactly when
$f_{s_1}(v) = f_{s_2}(v)$ for every element $v$ of both $s_1$ and $s_2$.

Source: derived here. -/
theorem agreesOn_iff (f : LocalEnsemble K k α) (s₁ s₂ : facesOfCard K k) :
    f.AgreesOn s₁ s₂ ↔
      ∀ v (h₁ : v ∈ s₁.val) (h₂ : v ∈ s₂.val), f.toFun s₁ ⟨v, h₁⟩ = f.toFun s₂ ⟨v, h₂⟩ :=
  Iff.rfl

end LocalEnsemble

/-- **Agreement tests.** Let $K$ be a finite family of finite subsets of $\mathbb N$ that is a pure
weighted simplicial complex of dimension $d$: it is closed under taking subsets, every member lies
in a member with $d + 1$ elements, and it carries a probability law on its members with $d + 1$
elements giving each of them positive mass. Let $k \le d + 1$ and let $\mathcal F$ be the family of
members of $K$ with $k$ elements, endowed with the $k$-face law of the complex: draw a member with
$d + 1$ elements from that law, then one of its $k$-element subsets uniformly. Families whose
distribution gives some member mass zero are not represented: every member of $\mathcal F$ has
positive mass under the $k$-face law. An agreement test is this family with its law together with a
distribution $\mathcal D$ on pairs $(s_1, s_2) \in \mathcal F^2$ with $s_1 \cap s_2 \ne \emptyset$.
For a local ensemble $\{f_s\}$, a function $f_s : s \to \alpha$ for each $s \in \mathcal F$, the
test accepts a pair when $f_{s_1}|_{s_1 \cap s_2} = f_{s_2}|_{s_1 \cap s_2}$. For the alphabet
$\{0, 1\}$, with $f_s$ viewed as an element of $\{0, 1\}^k$, this is direct product testing. For
$k = 0$ the only member of $\mathcal F$ is $\emptyset$, so no pair intersects and there is no
agreement test.

Source: as defined on the repository page [Agreement tests for ensembles of local functions](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/agreement-tests-on-high-dimensional-expanders/agreement-test.md),
which credits O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to
proving the PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (the repository page gives
no public URL and no locator) (not read; unverified); [I. Dinur and D. Steurer, *Direct product
testing*][dinurSteurerDirectProductTR13179] (the repository page gives no locator) (not read;
unverified); [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
expanders*][dinurKaufmanAgreementTR17089] (the repository page gives no locator) (not read;
unverified). -/
structure AgreementTest (K : Finset (Finset ℕ)) (d k : ℕ) where
  /-- The pure weighted complex whose $k$-face law endows the faces with $k$ vertices. -/
  complex : PureWeightedComplex K d
  /-- The faces with $k$ vertices lie at or below the top faces, with $d + 1$ vertices. -/
  rank_le : k ≤ d + 1
  /-- The distribution $\mathcal D$ of the tested pairs. -/
  law : PMF (facesOfCard K k × facesOfCard K k)
  /-- Every pair the test draws intersects. -/
  inter_nonempty : ∀ p ∈ law.support, (p.1.val ∩ p.2.val).Nonempty

namespace AgreementTest

variable {K : Finset (Finset ℕ)} {d k : ℕ} {α : Type*}

/-- **Acceptance probability.** For an agreement test, with family $\mathcal F$ of faces with $k$
vertices and distribution $\mathcal D$ on intersecting pairs of them, and a local ensemble
$\{f_s\}$, a function $f_s : s \to \alpha$ for each $s \in \mathcal F$, the acceptance probability
is the real number

$$
\operatorname{Agr}_{\mathcal D}(\{f_s\})
  = \Pr_{(s_1, s_2) \sim \mathcal D}\bigl[f_{s_1}|_{s_1 \cap s_2} = f_{s_2}|_{s_1 \cap s_2}\bigr],
$$

which lies in $[0, 1]$.

Source: as defined on the repository page [Agreement tests for ensembles of local functions](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/agreement-tests-on-high-dimensional-expanders/agreement-test.md),
which credits O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to
proving the PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (the repository page gives
no public URL and no locator) (not read; unverified); [I. Dinur and D. Steurer, *Direct product
testing*][dinurSteurerDirectProductTR13179] (the repository page gives no locator) (not read;
unverified); [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
expanders*][dinurKaufmanAgreementTR17089] (the repository page gives no locator) (not read;
unverified). -/
noncomputable def acceptanceProbability (T : AgreementTest K d k) (f : LocalEnsemble K k α) : ℝ :=
  (T.law.toOuterMeasure {p | f.AgreesOn p.1 p.2}).toReal

/-- **Acceptance probability unfolded.** For an agreement test with distribution $\mathcal D$ on
pairs of faces with $k$ vertices and a local ensemble $\{f_s\}$, the acceptance probability is the
$\mathcal D$-probability, as a real number, of the set of pairs $(s_1, s_2)$ on which $f_{s_1}$ and
$f_{s_2}$ agree on $s_1 \cap s_2$.

Source: derived here. -/
theorem acceptanceProbability_eq (T : AgreementTest K d k) (f : LocalEnsemble K k α) :
    T.acceptanceProbability f = (T.law.toOuterMeasure {p | f.AgreesOn p.1 p.2}).toReal := by
  unfold acceptanceProbability
  rfl

/-- **Closeness to a global function.** For an agreement test, with family $\mathcal F$ of faces
with $k$ vertices of a pure weighted complex and its $k$-face law, a local ensemble $\{f_s\}$, a
function $f_s : s \to \alpha$ for each $s \in \mathcal F$, and a real number $\eta$, the ensemble
is $\eta$-close to global if some $G : \mathbb N \to \alpha$ satisfies
$\Pr_s[f_s = G|_s] \ge 1 - \eta$ for $s$ drawn from the $k$-face law. This depends on the family
and its law, not on the distribution of the tested pairs. For $\eta \ge 1$ every ensemble is
$\eta$-close to global when $\alpha$ is nonempty.

Source: as defined on the repository page [Agreement tests for ensembles of local functions](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/pcp-and-inapproximability/agreement-tests-on-high-dimensional-expanders/agreement-test.md),
which credits O. Goldreich and S. Safra, *A combinatorial consistency lemma with application to
proving the PCP theorem*, SIAM Journal on Computing 29 (2000) 1132-1154 (the repository page gives
no public URL and no locator) (not read; unverified); [I. Dinur and D. Steurer, *Direct product
testing*][dinurSteurerDirectProductTR13179] (the repository page gives no locator) (not read;
unverified); [I. Dinur and T. Kaufman, *High dimensional expanders imply agreement
expanders*][dinurKaufmanAgreementTR17089] (the repository page gives no locator) (not read;
unverified). -/
def IsCloseToGlobal (T : AgreementTest K d k) (f : LocalEnsemble K k α) (η : ℝ) : Prop :=
  ∃ G : ℕ → α, 1 - η ≤ ((T.complex.faceLaw T.rank_le).toOuterMeasure
    {s | ∀ v (h : v ∈ s.val), f.toFun s ⟨v, h⟩ = G v}).toReal

/-- **Closeness to a global function unfolded.** For an agreement test, with family of faces with
$k$ vertices of a pure weighted complex and its $k$-face law, a local ensemble $\{f_s\}$ and a real
number $\eta$, the ensemble is $\eta$-close to global exactly when, for some
$G : \mathbb N \to \alpha$, the $k$-face law gives probability at least $1 - \eta$ to the set of
faces $s$ with $f_s(v) = G(v)$ for every $v \in s$.

Source: derived here. -/
theorem isCloseToGlobal_iff (T : AgreementTest K d k) (f : LocalEnsemble K k α) (η : ℝ) :
    T.IsCloseToGlobal f η ↔ ∃ G : ℕ → α, 1 - η ≤ ((T.complex.faceLaw T.rank_le).toOuterMeasure
      {s | ∀ v (h : v ∈ s.val), f.toFun s ⟨v, h⟩ = G v}).toReal :=
  Iff.rfl

end AgreementTest

end Cslib.Complexity.PCP
