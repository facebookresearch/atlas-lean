# Post embedding with context-free or Presburger codirectness constraints is Σ⁰₁-complete

Allowing a deterministic context-free or a Presburger-definable language as the codirectness constraint makes the regular
Post embedding problem $\Sigma^0_1$-complete.

**Theorem (Karandikar and Schnoebelen).** The problems $\mathrm{PEP}^{\mathrm{partial[DCFL]}}_{\mathrm{codir}}$ and
$\mathrm{PEP}^{\mathrm{partial[Pres]}}_{\mathrm{codir}}$ of
[Post embedding with partial codirectness](post-embedding-with-directness-constraints.md), in which the language $R$ is
regular and the constraint language $R'$ is deterministic context-free, respectively Presburger-definable, are
$\Sigma^0_1$-complete: for each of them the set of codes of its solvable instances lies in the
[arithmetical class $\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and every set in
$\Sigma_1$ many-one reduces to it.

## Remarks

The source's claims beyond the statement above. With a regular constraint language $R'$, partial codirectness and partial
directness are decidable (Theorem 5 and Corollary 9, pp. 4 and 7). Combining directness and codirectness at every position
is [also $\Sigma^0_1$-complete](post-embedding-with-directness-and-codirectness.md) (Theorem 20, p. 11).

## Depends on

- [Post embedding problems with directness and codirectness constraints](post-embedding-with-directness-constraints.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The Post correspondence problem reduces to Post embedding with partial codirectness](pcp-reduces-to-partially-codirect-post-embedding.md), the reduction from the Post correspondence problem
- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md), to pass from lists of dominoes to pairs of morphisms
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), for the sets in $\Sigma_1$
- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md), for the same sets
- [Many-one reducibility is transitive](../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions

## Expansion

A good expansion links a page, from a source that proves it, stating that the halting set many-one reduces to the Post
correspondence problem.

## Sources

- P. Karandikar and Ph. Schnoebelen, "Generalized Post embedding problems", *Theory of Computing Systems* 56(4):697–716, 2015, doi:[10.1007/s00224-014-9561-9](https://doi.org/10.1007/s00224-014-9561-9) (not read; unverified); read in arXiv:1109.1691v4: Theorem 18 and its proof (Section 7, p. 11); Theorem 5, Corollary 9 and Theorem 20 (pp. 4, 7 and 11) for the remarks.
