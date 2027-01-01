# Dominance criterion for homomorphisms into permutation modules

Throughout, $\lambda$ and $\mu$ are partitions of $n$, $M^\lambda$ and $M^\mu$ are the complex permutation modules on the row tabloids of those shapes, $M^\lambda$ the one with the Hermitian inner product making the tabloids orthonormal, $C(t)$ is the column stabilizer of a $\lambda$-tableau $t$, $b_t=\sum_{h\in C(t)}\operatorname{sgn}(h)h$, the polytabloid is $e(t)=\{t\}b_t$, and $S^\lambda\subseteq M^\lambda$ is their span, as in [the Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), where the span is written `Specht`. Theorem 4.3 of the source holds over an arbitrary field, and its Corollary 4.4 over a field of characteristic zero; only the complex case is recorded here.

If there is a non-zero $\mathbb CS_n$-homomorphism $\theta:S^\lambda\to M^\mu$ that extends to a homomorphism $M^\lambda\to M^\mu$, then $\lambda$ [dominates](../../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/dominates.md) $\mu$ (written $\lambda\trianglerighteq\mu$). The proof rests on the tableau lemma that $\{u\}b_t\ne0$, for a $\mu$-tableau $u$ and a $\lambda$-tableau $t$, forces $\lambda\trianglerighteq\mu$.

The extension hypothesis is automatic over $\mathbb C$: the form is positive definite and $S_n$-invariant, so $(S^\lambda)^\perp$ is a $\mathbb CS_n$-submodule complementary to $S^\lambda$ in $M^\lambda$, and a homomorphism on $S^\lambda$ extends by zero on it. Applying the criterion in both directions then gives that $S^\lambda\cong S^\mu$ only when $\lambda=\mu$.

## Depends on

- [Tabloid space](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/tabloid-space.md), for $M^\lambda$ and its inner product
- [Specht subrepresentation](../../../../../../RepresentationTheory/finite-group-representations/tabloid-specht-modules-on-occupied-boards/specht-subrepresentation.md), for $S^\lambda$
- [Dominance order on partitions](../../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/dominates.md)


## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes dated first term 2011/12 and revised October 2013, in the file `SymGroup2014.pdf` whose PDF was produced on 5 April 2018; read 12 December 2026: Theorem 4.3 with Lemma 4.2, and Corollary 4.4, whose proof splits $M^\lambda$ into $S^\lambda$ and a complement; the remark after Definition 3.1 (pp. 9–10), that the form is $S_n$-invariant and that the orthogonal space to a submodule is a submodule; and the proof of Corollary 3.5, that over $\mathbb C$ the Hermitian form gives $V\cap V^\perp=0$.
