# The infinite Post correspondence problem is undecidable for instances of size 9

No algorithm decides, for two morphisms on a nine-letter domain alphabet, whether they agree on some infinite word.

**Corollary (Halava and Harju).** The [infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
restricted to instances $(h, g)$ with $h, g : A^* \to B^*$ and $|A| = 9$ is undecidable.

The size of the domain alphabet is fixed at $9$; in the instances built by the proof the target alphabet $B$ has
four letters. The source obtains the corollary from its Theorem 1, which gives a
[three-rule semi-Thue system with an undecidable termination problem](../string-rewriting-systems/three-rule-semi-thue-undecidable-termination.md),
and its Lemma 2, the [transfer at size $n + 6$](omega-pcp-is-undecidable-for-instances-of-size-n.md), for
$n = 3$. The transfer is stated here for systems whose rules have
[nonempty sides](../string-rewriting-systems/nonempty-rules.md), and no source read here records whether the
rules of that three-rule system are of that form, so the two pages linked under `## Proof depends on` carry the
corollary only for a three-rule system with nonempty sides; the corollary itself is the refereed source's result.

The problem is undecidable in general (Ruohonen), was known to be undecidable for size $105$ (Blondel and
Canterini), and is decidable for binary instances, $|A| = 2$. The source states that the cases $3 \le |A| \le 8$
are open; Dong and Liu later announced undecidability for instances of size $8$ ("Undecidability of infinite Post
correspondence problem for instances of size 8", RAIRO – Theoretical Informatics and Applications 46(3):451–457,
2012, doi:10.1051/ita/2012015; not read here, cited from its title).

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A three-rule semi-Thue system has an undecidable termination problem](../string-rewriting-systems/three-rule-semi-thue-undecidable-termination.md)
- [The infinite Post correspondence problem is undecidable for instances of size $n + 6$](omega-pcp-is-undecidable-for-instances-of-size-n.md)

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Corollary 2, Lemma 2 and its proof, Theorem 1 (the result of Matiyasevich and Sénizergues) and Section 1 (earlier bounds and the binary case). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
