# Simon's factorization forest theorem

For every morphism from words to a finite monoid, every word has a factorization forest of height at most a bound that depends only on the morphism.

Let $A$ be a finite alphabet, $S$ a finite monoid and $\alpha \colon A^* \to S$ a morphism. A word $w \in A^*$ can be split by two rules:

- the *binary rule*: $w = w_1 \cdot w_2$ with $w_1, w_2 \in A^*$;
- the *idempotent rule*: $w = w_1 \cdot w_2 \cdots w_k$ with $\alpha(w_1) = \cdots = \alpha(w_k) = e$ for some $e \in S$ with $e e = e$.

An *$\alpha$-factorization forest* for a word $w \in A^*$ is an unranked tree in which each leaf is labeled by a single letter or the empty word, each non-leaf node corresponds to an application of the binary rule or of the idempotent rule to the word of the node, and the rule at the root gives $w$. Its height is counted so that a single leaf has height $1$.

**Theorem (Simon).** For every morphism $\alpha \colon A^* \to S$ into a finite monoid there is a bound $K \in \mathbb{N}$ such that all words $w \in A^*$ have an $\alpha$-factorization forest of height at most $K$.

## Remarks

The source's claims beyond the statement above. Section 1, "Proof of the theorem": "The proof is self-contained. Implicitly it uses Green's relations, but these are not explicitly named."

## Depends on

None.

## Proof depends on

- [Green's relation $\mathcal{J}$](../syntactic-monoids/green-s-relations/greens-j.md)
- [Green's relation $\mathcal{L}$](../syntactic-monoids/green-s-relations/greens-l.md)
- [Green's relation $\mathcal{R}$](../syntactic-monoids/green-s-relations/greens-r.md)
- [Green's relation $\mathcal{H}$](../syntactic-monoids/green-s-relations/greens-h.md)
- [The $\mathcal{H}$-class of an idempotent of a finite semigroup is a group](../syntactic-monoids/green-s-relations/greens-h-class-idempotent-is-group.md)

## Sources

- M. Bojańczyk, "Factorization forests", *Developments in Language Theory* 2009, LNCS 5583, 1–17, [doi:10.1007/978-3-642-02737-6_1](https://doi.org/10.1007/978-3-642-02737-6_1); read in the pre-publication copy of the survey at perso.ens-lyon.fr/denis.kuperberg/CR18/forests.pdf (17 pages; its numbering of Theorem 1, Section 1, Section 4 and Theorem 2 agrees with the citations of the published version in the LICS paper): Theorem 1 (the Factorization Forest Theorem of Simon, with the binary and idempotent rules and the definition of an $\alpha$-factorization forest, the height convention following the description $X_1 = A \cup \{\varepsilon\}$ of the words of height $1$) and Section 1, "Proof of the theorem" (a self-contained proof based on one of M. Kufleitner, using ideals of finite monoids, $\mathcal{H}$-equivalence and the fact that an $\mathcal{H}$-class of an idempotent is a group).
- I. Simon, "Factorization forests of finite height", *Theoretical Computer Science* 72(1), 1990, 65–94, the original proof of the theorem, cited by the survey and not opened here.
