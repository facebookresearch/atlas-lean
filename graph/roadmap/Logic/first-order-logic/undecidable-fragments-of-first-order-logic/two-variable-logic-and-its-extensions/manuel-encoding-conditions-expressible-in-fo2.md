# Manuel's encoding conditions are expressible in FO² with two linear orders and their successors

For every Post correspondence problem instance whose words all have length one or two, a computable sentence of two-variable logic with two linear orders, their successors and unary predicates defines the finite structures that satisfy Manuel's three encoding conditions for the instance.

**Lemma (Manuel).** Let $<_1$, $+1_1$, $<_2$, $+1_2$ be distinct binary predicate symbols, and let $\{U_0, U_1, \dots\}$ be a fixed countably infinite set of unary predicate symbols. Assume that finite lists of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\mathbb{N}$ and [FO²](two-variable-logic-and-its-counting-extension.md) sentences over $\{<_1, +1_1, <_2, +1_2\} \cup \{U_0, U_1, \dots\}$ are coded by natural numbers through standard codings, primitive recursive in both directions.

There is a function from finite lists of dominoes over $\mathbb{N}$ to sentences of $\mathrm{FO}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$, sending each list $I$ to a sentence $\varphi_I$, such that:

1. a multi-stack machine computes the code of $\varphi_I$ from the code of $I$ for every finite list $I$ of dominoes over $\mathbb{N}$;
2. whenever $I$ has [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) of length one or two ($1 \leq \lvert u \rvert, \lvert v \rvert \leq 2$ for every $(u, v) \in I$), writing $\Sigma = \{l_1, \dots, l_k\} \subset \mathbb{N}$ for the finite set of letters occurring in $I$, $\Sigma' = \{l_1', \dots, l_k'\}$ for a disjoint copy of $\Sigma$, and $\hat{\Sigma} = \Sigma \cup \Sigma'$, the unary predicate symbols occurring in $\varphi_I$ are $2k$ distinct symbols $(P_a)_{a \in \hat{\Sigma}}$ chosen computably from $\{U_0, U_1, \dots\}$; and
3. for every such list $I$ and every finite structure $\mathcal{M}$ with nonempty universe $M$ in which $<_1^{\mathcal{M}}$ and $<_2^{\mathcal{M}}$ are [strict total orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) and $+1_1^{\mathcal{M}}$ and $+1_2^{\mathcal{M}}$ are their successor relations, $\mathcal{M} \models \varphi_I$ if and only if $I$ is nonempty, every element $x \in M$ belongs to $P_a^{\mathcal{M}}$ for a unique $a \in \hat{\Sigma}$ (so the sets $(P_a^{\mathcal{M}})_{a \in \hat{\Sigma}}$ are pairwise disjoint with union $M$, with individual sets $P_a^{\mathcal{M}}$ allowed to be empty, defining a labeling $\lambda \colon M \to \hat{\Sigma}$ by $\lambda(x) = a \iff x \in P_a^{\mathcal{M}}$), and $(M, \lambda, <_1^{\mathcal{M}}, +1_1^{\mathcal{M}}, <_2^{\mathcal{M}}, +1_2^{\mathcal{M}})$ [satisfies Manuel's encoding conditions](manuel-two-order-pcp-encoding-conditions.md) for $I$.

In particular, when $I$ is empty, $\varphi_I$ has no finite model of this kind.

## Remarks

In the proof of Theorem 5.4.6(a) (p. 68), Manuel's thesis states that each of conditions (1), (2) and (3a) is expressible in $\mathrm{FO}^2(\hat{\Sigma}, +1_{l_1}, \leq_{l_1}, +1_{l_2}, \leq_{l_2})$, over finite ordered structures with a $\hat{\Sigma}$-labeling and reflexive linear orders (§5.2, pp. 59-60; p. 68). Condition (1) is stated to be expressible in $\mathrm{FO}^2(\hat{\Sigma}, +1_{l_1})$ as in the proof of Theorem 5.4.4 (p. 68, referring to pp. 65-66), condition (2) in $\mathrm{FO}^2(\hat{\Sigma}, +1_{l_2})$ (p. 68), and condition (3a) by the displayed sentence $\varphi_{3a}$ (p. 68). The page states the existence of a computable sentence expressing the three conditions rather than copying the displayed formulas of pp. 66 and 68.

To fit $\mathrm{FO}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$ as Charatonik and Witkowski cite Manuel's result (LMCS 2016, Section 2, p. 3, and Section 3, p. 4), the page uses strict total orders, includes the unique-label requirement on the unary predicates $(P_a)_{a \in \hat{\Sigma}}$ (allowing individual predicates to be empty), states the degenerate case of an empty list of dominoes, and adds the supply of unary symbols, the codings, and computability by a multi-stack machine.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Manuel's two-order encoding conditions for a PCP instance](manuel-two-order-pcp-encoding-conditions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Manuel, *Counter automata and classical logics for data words*, doctoral thesis, Homi Bhabha National Institute (The Institute of Mathematical Sciences, Chennai), 2012 (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/thesis.pdf), whose title page is dated October 2011, with its printed page numbers: §5.2, pp. 59-60, §5.3, p. 62, §5.4, proof of Theorem 5.4.4, pp. 65-66, and proof of Theorem 5.4.6, pp. 67-68.
- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1-31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: Section 2, p. 3, and Section 3, p. 4.
