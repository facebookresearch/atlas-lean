# Computably categorical structures

A computable structure can have computable copies that are isomorphic but computationally different, for instance by making different sets computable. Computable categoricity rules this out: any two computable copies are computably isomorphic.

Structures are countable, presentations have domain $\mathbb N$, and a *computable structure* is a computable $\omega$-presentation; see [the degree spectrum page](degree-spectrum-of-a-structure.md) for these conventions. An isomorphism between two $\omega$-presentations is a bijection $\mathbb N \to \mathbb N$, so it makes sense to ask that it be computable, or computable from an oracle.

**Definition.** Let $X \subseteq \mathbb N$.

1. A computable structure $\mathcal A$ is *computably categorical* if for any two computable copies $\mathcal B$ and $\mathcal C$ of $\mathcal A$ there is a computable isomorphism $\mathcal B \to \mathcal C$.
2. An $X$-computable structure $\mathcal A$ is *$X$-computably categorical* if there is an $X$-computable isomorphism between any two $X$-computable copies of $\mathcal A$.
3. A computable structure $\mathcal A$ is *relatively computably categorical* if it is $X$-computably categorical for every $X \in 2^{\mathbb N}$. Equivalently, for every copy $\mathcal B$ of $\mathcal A$, computable or not, there is an isomorphism from $\mathcal B$ to $\mathcal A$ that is computable from the atomic diagram $D(\mathcal B)$.
4. A computable structure $\mathcal A$ is *uniformly computably categorical* if there is a single computable operator $\Gamma$ such that, for every computable copy $\mathcal B$ of $\mathcal A$, $\Gamma^{D(\mathcal B)}$ is an isomorphism from $\mathcal B$ to $\mathcal A$; it is *uniformly relatively computably categorical* if such a $\Gamma$ works for every copy $\mathcal B$, computable or not.

Each notion in items 3 and 4 implies computable categoricity. A computable structure $\mathcal A$ is computably categorical if and only if all its computable copies have the same computable relations: for every computable $R \subseteq \mathcal A^n$ and every computable copy $\mathcal B$ there is a computable $R^{\mathcal B} \subseteq \mathcal B^n$ with $(\mathcal B, R^{\mathcal B}) \cong (\mathcal A, R)$.

Within several classical classes the computably categorical members have structural descriptions. A computable linear ordering is computably categorical exactly when it has only finitely many pairs of adjacent elements (Dzgoev and Goncharov; Remmel), and a computable Boolean algebra exactly when it has finitely many atoms (Goncharov; La Roche). No such structural description exists for computable categoricity in general, whereas relative computable categoricity has a syntactic characterization by c.e. Scott families of existential formulas (Ash, Knight, Manasse and Slaman; Chisholm).

## Depends on

- [Degree spectrum of a countable structure](degree-spectrum-of-a-structure.md)

## Proof depends on

None.

## Sources

- [A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, draft of Part 1 compiled June 25, 2019, posted by the author](https://math.berkeley.edu/~antonio/CSTpart1.pdf): Definition VIII.1 and Lemma VIII.2 (p. 123); Definition VIII.3 with the equivalent form stated after Table 1 (pp. 124–125); Table 1 (p. 125), which records the linear-ordering and Boolean-algebra characterizations with their attributions; Definition III.17 (p. 41). Published edition: Perspectives in Logic, Cambridge University Press, 2021, [doi:10.1017/9781108525749](https://doi.org/10.1017/9781108525749); numbering and pages were checked in the posted draft only.
