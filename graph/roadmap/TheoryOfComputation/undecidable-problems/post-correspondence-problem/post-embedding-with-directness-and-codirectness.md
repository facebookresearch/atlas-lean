# Post embedding with combined directness constraints is Σ⁰₁-complete

Requiring the embedding on every prefix and on every suffix of a solution makes the regular Post embedding problem
$\Sigma^0_1$-complete.

**Theorem (Karandikar and Schnoebelen).** The problem $\mathrm{PEP}_{\mathrm{co\&dir}}$ of
[Post embedding with combined directness and codirectness](post-embedding-with-directness-constraints.md) is
$\Sigma^0_1$-complete: given finite alphabets $\Sigma$ and $\Gamma$, morphisms $u, v : \Sigma^* \to \Gamma^*$ and a regular
language $R \subseteq \Sigma^*$, it asks whether some $\sigma \in R$ satisfies $u(\tau) \sqsubseteq v(\tau)$ and
$u(\tau') \sqsubseteq v(\tau')$ for every factorization $\sigma = \tau \tau'$, where $\sqsubseteq$ is the subword ordering.
The set of codes of its solvable instances lies in the
[arithmetical class $\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md), and every set in
$\Sigma_1$ many-one reduces to it.

## Remarks

The source's claims beyond the statement above. The regular Post embedding problem itself is decidable but not primitive
recursive, and its variant with directness alone is inter-reducible with it (Section 1, p. 1). With partial directness or
partial codirectness for regular constraint languages the problem stays decidable (Theorem 5 and Corollary 9, pp. 4 and 7). With deterministic context-free or Presburger-definable constraint
languages, partial codirectness alone is already
[$\Sigma^0_1$-complete](partially-codirect-post-embedding-sigma01.md) (Theorem 18, p. 11).

## Depends on

- [Post embedding problems with directness and codirectness constraints](post-embedding-with-directness-constraints.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Length-preserving semi-Thue reachability from nonempty words in an even positive number of steps reduces to Post embedding with directness and codirectness](semi-thue-reachability-reduces-to-pep-co-dir.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), for the sets in $\Sigma_1$
- [Single-tape recognizable predicates are exactly the r.e. predicates](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-iff-re-pred.md), for a machine that halts exactly on the codes of the elements of such a set
- [One step of a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md), for the machine steps that the rewriting rules imitate

## Expansion

Link a page, from a source that proves it, establishing $\Sigma^0_1$-hardness of length-preserving semi-Thue
reachability between regular languages when the first language excludes the empty word and derivations must have an even
positive number of steps.

## Sources

- P. Karandikar and Ph. Schnoebelen, "Generalized Post embedding problems", *Theory of Computing Systems* 56(4):697–716, 2015, doi:[10.1007/s00224-014-9561-9](https://doi.org/10.1007/s00224-014-9561-9) (not read; unverified); read in arXiv:1109.1691v4: Theorem 20 and its proof (Section 7, pp. 11–14); Section 1 (p. 1), Theorem 5 and Corollary 9 (pp. 4 and 7) and Theorem 18 (p. 11) for the remarks.
