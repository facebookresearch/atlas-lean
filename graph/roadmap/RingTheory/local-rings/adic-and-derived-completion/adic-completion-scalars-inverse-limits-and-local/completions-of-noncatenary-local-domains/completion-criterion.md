# Recognizing completions of noncatenary Noetherian local domains

Fix a commutative Noetherian local ring $(T,M)$ that is complete for the powers of $M$. A chain of prime ideals is saturated if no prime can be inserted between successive members. A ring is **noncatenary** if two saturated chains with the same endpoints have different lengths, where length counts strict inclusions.

**Avery–Booms–Kostolansky–Loepp–Semendinger, Theorem 2.10.** There exists a noncatenary Noetherian local integral domain $(A,\mathfrak m)$ such that $\widehat A=\varprojlim_{j\ge1}A/\mathfrak m^j$ is isomorphic to $T$ if and only if all three conditions hold:

1. For each $c\ne 0$ in the image of $\mathbb Z\to T$, multiplication by $c$ on $T$ is injective.
2. $M\notin\operatorname{Ass}_T(T)$: the maximal ideal is not the annihilator of any nonzero element of $T$.
3. Among the minimal primes of $T$ there is a $P$ with $1<\dim(T/P)<\dim T$, using Krull dimension in both places.

The first test concerns integers whose **images** in $T$ are nonzero. The conclusion is existence of a domain $A$ with the specified completion; noncatenarity is a condition on $A$.

## Depends on

- [Local ring](../../../local-rings-and-residue-fields/local-ring.md) and [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) give the conventions on $A$ and $T$. For $A$ one also requires [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md) in the commutative setting.
- [Adically complete modules](../../adic-completion/adically-complete-module.md) applies to a ring as a module over itself with the filtration by powers of its maximal ideal.
- [Cancellation by a nonzero element that is not a zero divisor](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/cancel-a-non-zero-divisor.md) describes the first test. For the second, use the element-annihilator description in [A finitely generated module over a Noetherian ring has only finitely many associated primes](../../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md), with module $T$.
- Minimality and saturation refer to inclusion among the ideals in [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md). For the third test take the [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) before applying [Krull dimension of a commutative semiring](../../../krull-dimension/krull-dimension.md) to $T/P$.

## Proof depends on


- Theorem 2.5 constructs $A$ with $\widehat A\cong T$ so that the primes of $T$ contracting to zero are exactly those contained in an associated prime, and Remark 2.4 identifies the other primes of $T$ with the nonzero primes of $A$ via [Extension and contraction of ideals along a ring homomorphism](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) (pp. 3, 7–8).
- Lemma 2.8 supplies a chain above the chosen $P$ whose penultimate prime contracts to a prime $\mathfrak q$ with $\dim(A/\mathfrak q)=1$ and $\operatorname{ht}(\mathfrak q)+1\le\dim(T/P)<\dim A$, giving unequal chain lengths (pp. 6–8; see [Height of a prime ideal](../../../krull-dimension/height-of-prime-ideal.md)).
- Conversely, Lech’s criterion as recalled in Theorem 2.2 gives the integer condition and excludes the maximal ideal from the associated primes since the completion here is not a field (pp. 2, 8).
- Lemma 2.9 uses going down for the flat completion map (see [Completion of a Noetherian local ring is faithfully flat](../../adic-completion/kernels-of-evaluation-maps-out-of-adic-completio/faithfully-flat-adic-completion-maximal.md)) to realize the length of a shorter saturated chain from zero to $\mathfrak m$ as $\dim(T/P)$ for a minimal prime $P$; this length exceeds one and is strictly below $\dim A=\dim T$ (see [Ring Krull Dim adic Completion maximal Ideal eq](../../adic-completion/ring-krull-dim-adic-completion-maximal-i.md); pp. 7–8).
- [A saturated chain whose interior primes contain just one minimal prime](saturated-chains-isolating-a-minimal-prime.md)
- [A saturated chain length is the dimension of a component of the completion](chain-length-as-component-dimension.md)

## Expansion

Formalize the three tests and their equivalence with the existence of a noncatenary Noetherian local domain having the given maximal-ideal completion.

- **Necessity:** Exclude the field case and apply Lech’s criterion (Theorem 2.2) to obtain injectivity of multiplication by every nonzero integer image and to show that the maximal ideal is not associated. For the minimal-prime dimension test, extend unequal saturated chains to chains from zero to the maximal ideal. Show that the shorter length exceeds one and is less than the dimension. Use Lemma 2.9 to realize that length as the dimension of a minimal-prime quotient of the completion, and use preservation of dimension under completion for the strict upper bound.
- **Sufficiency:** Verify the realization hypotheses for the set of primes lying inside associated primes, using the integer-image and maximal-ideal tests. Represent the construction of a domain with that set of primes contracting to zero (Theorem 2.5), using the realization with complete nonzero quotients (Lemma 2.3) for the extension–contraction correspondence of Remark 2.4. Starting at the minimal prime in the third test, apply Lemma 2.8 and show that the penultimate prime lies outside the set contracting to zero. Compute its height using catenarity and the uniqueness of the minimal prime beneath it. Show that its contraction has a one-dimensional quotient and that its height plus one is less than the dimension of the domain. This yields saturated chains of unequal lengths.

Supporting results to account for include the principal ideal theorem in [Lemma 2.6](first-step-collapse-in-completion.md), compatibility of completion with quotients in Lemma 2.6 and [Lemma 2.7](shortened-chains-are-not-saturated.md), finiteness of the primes minimal over an ideal and infinitude of intermediate primes in a saturated two-step interval in [Lemma 2.8](saturated-chains-isolating-a-minimal-prime.md), and flat going down and catenarity of complete Noetherian local rings in [Lemma 2.9](chain-length-as-component-dimension.md).

## Related results

- [A criterion for realization as the completion of a countable excellent domain](https://github.com/facebookresearch/atlas-lean/blob/e41c4388b04bcf4983f8ad914f26b398f7889303/graph/roadmap/RingTheory/local-rings/adic-completion-scalars-inverse-limits-and-local/completions-of-countable-excellent-domains/criterion-for-a-countable-excellent-domain.md) asks for a countable excellent domain, a different condition on the ring before completion.
- [Bounds on minimal prime counts before completion in equal characteristic zero](https://github.com/facebookresearch/atlas-lean/blob/d79a90c3af560d2b0d6ebd13b74b0f8e8e938978/graph/roadmap/RingTheory/local-rings/adic-completion-scalars-inverse-limits-and-local/minimal-prime-counts-before-completion/bounds-before-completion.md) concerns the number of minimal primes of a countable excellent local ring, rather than lengths of chains in a local domain.

## Sources

- Chloe I. Avery, Caitlyn Booms, Timothy M. Kostolansky, S. Loepp and Alex Semendinger, *Characterization of completions of noncatenary local domains and noncatenary local UFDs*, *Journal of Algebra* **524** (2019), 1–18. DOI `10.1016/j.jalgebra.2018.12.016`; Zbl 1411.13006. Locators for [arXiv:1709.03825v1](https://arxiv.org/abs/1709.03825v1): catenarity and the first main result, introduction pp. 1–2; local-ring and completion conventions and Theorem 2.2, p. 2; Remark 2.4 and Theorem 2.5, p. 3; Lemmas 2.8–2.9, pp. 6–7; Theorem 2.10, p. 7, with proof pp. 7–8.
