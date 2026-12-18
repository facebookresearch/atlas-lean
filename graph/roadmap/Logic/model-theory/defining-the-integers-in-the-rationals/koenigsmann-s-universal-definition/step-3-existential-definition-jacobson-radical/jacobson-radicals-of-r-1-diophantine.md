# Koenigsmann's Proposition 16(c): the Jacobson radicals of $R^{\lbrack 1\rbrack}_{p,q}$ for $(p, q) \in \Psi$

The set

$$\{(p, q, x) \in \mathbb{Q}^3 \mid (p, q) \in \Psi \text{ and } x \in J(R^{[1]}_{p,q})\}$$

is Diophantine over $\mathbb{Q}$ with coefficients from $\mathbb{Z}$. Here $\Psi$ is Koenigsmann's set
of pairs of Corollary 15, $R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$ is his ring of Definition 7, which
for $p, q \neq 0$ is the subring
$\bigcap_{\ell \in \Delta_{-2p,q} \cap \Delta_{2p,q}} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$, and
$J(R^{[1]}_{p,q}) \subseteq \mathbb{Q}$ is the intersection of its maximal ideals.

This node is still to be broken down.

## Depends on

- [Koenigsmann's set $\Psi$](set-psi.md)
- [Koenigsmann's $R^{\lbrack 1\rbrack}_{p,q}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r1.md)
- [$R^{\lbrack 1\rbrack}_{p,q}$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r1-eq.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../../RingTheory/commutative-rings/jacobson-radical-unit-characterization.md)
- [Diophantine sets](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine.md)

## Proof depends on

- [Proposition 16(a) of Koenigsmann, in explicit form: $\mathbb{P}(p, q) \ne \emptyset$](../../../../../NumberTheory/p-adic-numbers/hilbert-symbol/koenigsmann-pair-symbols/exists-odd-prime-mem-quaternion-ramified.md)
- [Koenigsmann's Corollary 15(c): the set $\Psi$ is Diophantine](set-psi-diophantine.md)
- [The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$, as a subset of $\mathbb{Q}$](../step-4-from-existential-to-universal/image-jacobson-integral-at-primes-subrin.md)

## Expansion

A good expansion follows Koenigsmann's proof (arXiv:1011.3424v2, pp. 14–15) and adds, in order:

- Lemma 14 (p. 13), from the expansion of
  [Corollary 15(b)](jacobson-radicals-of-r-k-diophantine.md), with Definition 12 and its note
  that $\{(a, b, x) \in \mathbb{Q}^\times \times \mathbb{Q}^\times \times \mathbb{Q} \mid x \in J_{a,b}\}$
  is Diophantine;
- Proposition 16(b) (p. 14): if $(p, q) \in \Psi$, then
  $J(R^{[1]}_{p,q}) = J_{-2p,q} + J_{2p,q}$, which is immediate from Proposition 16(a) and Lemma 14
  (p. 15);
- then this statement, from Corollary 15(c), Proposition 16(b) and the note after Definition 12
  (p. 15).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in arXiv:1011.3424v2: Proposition 16(c), p. 14, states that the triples $(p, q, x) \in \mathbb{Q}^3$ with $(p, q) \in \Psi$ and $x \in J(R^{[1]}_{p,q})$ form a diophantine set; Proposition 16(b), p. 14, states that $J(R^{[1]}_{p,q}) = J_{-2p,q} + J_{2p,q}$ whenever $(p, q) \in \Psi$. The proof, p. 15, obtains (b) directly from Proposition 16(a) and Lemma 14, and (c) from Corollary 15(c), part (b) and the remark just before Lemma 13. The numbering of Proposition 16 was not compared with the journal's.
