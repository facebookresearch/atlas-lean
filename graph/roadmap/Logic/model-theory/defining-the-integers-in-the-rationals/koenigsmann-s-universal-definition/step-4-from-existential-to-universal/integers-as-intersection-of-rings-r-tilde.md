# Koenigsmann's Proposition 18(a): $\mathbb{Z}$ as an intersection of the rings $\tilde R$

For a subring $R = \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$, $\Delta$ a set of
primes, let $J(R) \subseteq \mathbb{Q}$ be its Jacobson radical, the intersection of its maximal
ideals, and

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R) \text{ with } x y = 1\}.$$

Then

$$\mathbb{Z} = \widetilde{\mathbb{Z}_{(2)}} \cap \Bigl(\bigcap_{k \in \{3, 5, 7\}} \bigcap_{p \in \Phi_k} \widetilde{R^{[k]}_p}\Bigr) \cap \bigcap_{(p, q) \in \Psi} \widetilde{R^{[1]}_{p,q}},$$

where $\mathbb{Z}_{(2)} = \{t \in \mathbb{Q} \mid |t|_2 \le 1\}$, $\Phi_k$ and $\Psi$ are Koenigsmann's sets of
Corollary 15, and $R^{[k]}_p$ and $R^{[1]}_{p,q}$ are his rings of Definition 7. For $p \in \Phi_k$
and for $(p, q) \in \Psi$ the numbers $p, q$ are nonzero, so these rings are subrings
$\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$ for finite sets $\Delta$ of primes
(Remark 8(a)).

## Depends on

- [Integral At Primes Subring](../rings-integral-at-sets-of-primes/integral-at-primes-subring.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../../RingTheory/commutative-rings/jacobson-radical-unit-characterization.md)
- [The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$, as a subset of $\mathbb{Q}$](image-jacobson-integral-at-primes-subrin.md)
- [Koenigsmann's sets $\Phi_k$](../step-3-existential-definition-jacobson-radical/sets-phi-k.md)
- [Koenigsmann's set $\Psi$](../step-3-existential-definition-jacobson-radical/set-psi.md)
- [Koenigsmann's $R^{\lbrack 3\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r3.md)
- [Koenigsmann's $R^{\lbrack 5\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r5.md)
- [Koenigsmann's $R^{\lbrack 7\rbrack}_p$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r7.md)
- [Koenigsmann's $R^{\lbrack 1\rbrack}_{p,q}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r1.md)
- [$R^{\lbrack 3\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r3-eq.md)
- [$R^{\lbrack 5\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r5-eq.md)
- [$R^{\lbrack 7\rbrack}_p$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r7-eq.md)
- [$R^{\lbrack 1\rbrack}_{p,q}$ is a semilocal ring](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/koenigsmann-r1-eq.md)

## Proof depends on

- [Koenigsmann's Lemma 17(b), with the Jacobson radical](set-of-not-exists-mem-jacobson-mul-eq-on.md)
- [Koenigsmann's Lemma 17(c), with the Jacobson radical](set-of-not-exists-mem-jacobson-mul-eq-on-2.md)
- [Koenigsmann's Proposition 10(b), $k = 3$, for a prime](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r3-nat-cast-prime.md)
- [Koenigsmann's Proposition 10(b), $k = 5$, for a prime](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r5-nat-cast-prime.md)
- [Koenigsmann's Proposition 10(b), $k = 7$, for a prime](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r7-nat-cast-prime.md)
- [Koenigsmann's Proposition 10(c) for primes](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r1-nat-cast-prime.md)
- [Koenigsmann's Proposition 10(b), $k = 3$](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r3-eq-of-mod-eight-two-adic.md)
- [$\bigcap_{\ell \in \{\ell_0\}} \mathbb{Z}_{(\ell)} = \mathbb{Z}_{(\ell_0)}$](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/integral-at-primes-singleton.md)
- [Int Cast mem integral At Primes](../rings-integral-at-sets-of-primes/int-cast-mem-integral-at-primes.md)
- [A prime congruent to 3 mod 8 that is a quadratic non-residue modulo a given prime $p \equiv 1 \pmod 8$](../../../../../NumberTheory/congruences/power-residues-reciprocity/exists-prime-three-mod-eight-non-residue.md)

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in arXiv:1011.3424v2, Step 4, p. 15: "Let $R$ be a semilocal subring of $\mathbb{Q}$, i.e., $R = \bigcap_{l \in \Delta} \mathbb{Z}_{(l)}$ for some finite $\Delta \subseteq \mathbb{P}$. Define $\tilde R := \{x \in \mathbb{Q} \mid \neg\exists y \in J(R) \text{ with } x \cdot y = 1\}$." Proposition 18(a), p. 15: "$\mathbb{Z} = \widetilde{\mathbb{Z}_{(2)}} \cap \left(\bigcap_{k=3,5,7} \bigcap_{p \in \Phi_k} \widetilde{R^{[k]}_p}\right) \cap \bigcap_{(p,q) \in \Psi} \widetilde{R^{[1]}_{p,q}}$, where $\Phi_k$ and $\Psi$ are the diophantine sets defined in Corollary 15." Proof, p. 16: "(a) The equation is valid by Proposition 10 and Lemma 17(b), (c)." The numbering of Proposition 18 was not compared with the journal's.
