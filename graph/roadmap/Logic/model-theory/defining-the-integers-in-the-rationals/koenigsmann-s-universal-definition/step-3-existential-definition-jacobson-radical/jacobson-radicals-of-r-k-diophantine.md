# Koenigsmann's Corollary 15(b): the Jacobson radical of $R^{\lbrack k\rbrack}_p$ for $p \in \Phi_k$

Let $k \in \{3, 5, 7\}$ and $p \in \Phi_k$. Then $\mathbb{P}^{[k]}(p) \neq \emptyset$, and the
Jacobson radical $J(R^{[k]}_p)$ of Koenigsmann's ring $R^{[k]}_p$ is not $\{0\}$. In particular
$J(R^{[k]}_p)$ is Diophantine over $\mathbb{Q}$ by a formula that is uniform in $p$: the set

$$\{(p, x) \in \mathbb{Q}^2 \mid p \in \Phi_k,\ x \in J(R^{[k]}_p)\}$$

is Diophantine over $\mathbb{Q}$ with coefficients from $\mathbb{Z}$.

Here $\mathbb{P}^{[k]}(p)$ is the set of primes $\ell \equiv k \pmod 8$ at which $v_\ell(p)$ is odd.
For $p \neq 0$ the set $R^{[k]}_p$ (Definition 7) is the subring
$\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$ for a finite set $\Delta$ of primes
(Remark 8(a)), and $J(R^{[k]}_p) \subseteq \mathbb{Q}$ is the intersection of its maximal ideals.

This node is still to be broken down.

## Depends on

- [Koenigsmann's sets $\Phi_k$](sets-phi-k.md)
- [Odd Valuation Primes Mod](../step-2-uniform-definition-of-local-rings/ramified-primes-mod-eight/odd-valuation-primes-mod.md)
- [Koenigsmann's $R^{\lbrack 3\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r3.md)
- [Koenigsmann's $R^{\lbrack 5\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r5.md)
- [Koenigsmann's $R^{\lbrack 7\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r7.md)
- [$R^{\lbrack 3\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r3-eq.md)
- [$R^{\lbrack 5\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r5-eq.md)
- [$R^{\lbrack 7\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r7-eq.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../../RingTheory/commutative-rings/jacobson-radical-unit-characterization.md)
- [Diophantine sets](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine.md)

## Proof depends on

- [Koenigsmann's Proposition 10(b), $k = 3$](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r3-eq-of-mod-eight-two-adic.md)
- [Koenigsmann's Proposition 10(b), $k = 5$](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r5-eq-of-mod-eight-two-adic.md)
- [Koenigsmann's Proposition 10(b), $k = 7$](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r7-eq-of-mod-eight-two-adic.md)
- [The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$, as a subset of $\mathbb{Q}$](../step-4-from-existential-to-universal/image-jacobson-integral-at-primes-subrin.md)
- [Koenigsmann's $T_{a,b}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/reduced-trace-sum-set.md)
- [Koenigsmann's Remark 8(a)](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/reduced-trace-sum-set-add-reduced-trace.md)

## Expansion

A good expansion follows Koenigsmann's Step 3 (arXiv:1011.3424v2, pp. 11–14) and adds, in order:

- Definition 12 (p. 11) as three definition pages: for $a, b, c \in \mathbb{Q}^\times$,
  $T^\times_{a,b} = \{u \in T_{a,b} \mid \exists v \in T_{a,b} \text{ with } uv = 1\}$,
  $I^c_{a,b} = c \cdot \mathbb{Q}^2 \cdot T^\times_{a,b} \cap (1 - \mathbb{Q}^2 \cdot T^\times_{a,b})$ and
  $J_{a,b} = (I^a_{a,b} + I^a_{a,b}) \cap (I^b_{a,b} + I^b_{a,b})$, with the note after it that
  $\{(a, b, x) \in \mathbb{Q}^\times \times \mathbb{Q}^\times \times \mathbb{Q} \mid x \in J_{a,b}\}$ is
  Diophantine;
- Lemma 13(a)–(d) (pp. 11–12), which compute $T^\times_{a,b}$, $I^c_{a,b}$, $I^c_{a,b} + I^c_{a,b}$
  and $J_{a,b}$ in terms of $\Delta_{a,b}$;
- Lemma 14 (p. 13): for $a, b, c, d \in \mathbb{Q}^\times$, at least one of them positive and at least
  one with odd dyadic valuation, and $\Delta = \Delta_{a,b} \cap \Delta_{c,d}$,
  $J_{a,b} + J_{c,d} = \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$, the Jacobson radical of
  $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ when $\Delta \neq \emptyset$; the same lemma is needed
  by Proposition 16(b);
- the explicit formulas of Corollary 15(b) (p. 13), $J(R^{[3]}_p) = J_{-1,-p} + J_{2,-p}$,
  $J(R^{[5]}_p) = J_{-2,-p} + J_{2,-p}$ and $J(R^{[7]}_p) = J_{-1,-p} + J_{-2,p}$ for $p \in \Phi_k$,
  proved on p. 14 from Proposition 10(b) and Lemma 14;
- then this statement, from the formulas and the note after Definition 12.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in arXiv:1011.3424v2: Corollary 15(b), pp. 13–14, states that for $k \in \{3, 5, 7\}$ and $p \in \Phi_k$ the set $\mathbb{P}^{[k]}(p)$ is nonempty and $J(R^{[k]}_p)$ is nonzero and equals $J_{-1,-p} + J_{2,-p}$ for $k = 3$, $J_{-2,-p} + J_{2,-p}$ for $k = 5$ and $J_{-1,-p} + J_{-2,p}$ for $k = 7$; consequently each of these Jacobson radicals is diophantine in $\mathbb{Q}$, through one existential formula whose shape does not depend on $p$. Definition 12 and Lemma 13, pp. 11–12; Lemma 14, p. 13; proof of Corollary 15(b), p. 14. The numbering of Corollary 15 was not compared with the journal's.
