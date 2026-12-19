# Short-word PCP reduces to finite satisfiability of FO² with two linear orders and their successors

The Post correspondence problem restricted to instances whose words all have length one or two many-one reduces to finite satisfiability of two-variable logic over finite structures with two linear orders, their successor relations and arbitrarily many unary predicates.

**Lemma (Manuel).** Let $<_1$, $+1_1$, $<_2$, $+1_2$ be distinct binary predicate symbols, and let $\{U_0, U_1, \dots\}$ be a fixed countably infinite set of unary predicate symbols. Assume that finite lists of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\mathbb{N}$ and [FO²](two-variable-logic-and-its-counting-extension.md) sentences over $\{<_1, +1_1, <_2, +1_2\} \cup \{U_0, U_1, \dots\}$ are coded by natural numbers through standard codings, primitive recursive in both directions.

- Let $R$ be the set of finite lists $P$ of dominoes over $\mathbb{N}$ that have [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) of length one or two ($1 \leq \lvert u \rvert, \lvert v \rvert \leq 2$ for every $(u, v) \in P$) and are [solvable instances of the Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) (have a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)).
- Let $L$ be the set of FO² sentences whose symbols are $<_1$, $+1_1$, $<_2$, $+1_2$ and unary predicate symbols from $\{U_0, U_1, \dots\}$, the sentences of $\mathrm{FO}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$, and let $S \subseteq L$ be the set of those that have a finite model (with nonempty universe) in which, for $i = 1, 2$, $<_i$ is a [strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) and $+1_i$ is its successor relation (the pairs $(a, b)$ with $a <_i b$ and no $c$ satisfying $a <_i c$ and $c <_i b$).

Then $R$ is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $S$: there is a function $f$ from finite lists of dominoes over $\mathbb{N}$ to $L$ such that $P \in R$ if and only if $f(P) \in S$ for every finite list $P$, and a multi-stack machine computes the code of $f(P)$ from the code of $P$.

## Remarks

In the proof of Theorem 5.4.6(a) (pp. 67-70), Manuel's thesis reduces the Post correspondence problem for instances whose strings have length one or two to finite satisfiability of $\mathrm{FO}^2(\Sigma, \leq_{l_1}, +1_{l_1}, \leq_{l_2}, +1_{l_2})$: each instance $I$ is mapped to a sentence expressing conditions (1), (2) and (3a), and the thesis proves that $I$ has a solution if and only if the sentence is finitely satisfiable (pp. 67-70). Manuel's MFCS 2010 paper mentions before Theorem 4 that a reduction involving PCP yields Theorem 4(a) (p. 523), pointing for comparison to Proposition 29 of Bojańczyk, Muscholl, Schwentick, Segoufin and David (LICS 2006, not read; unverified).

The page formulates the reduction as a total many-one reduction on all finite lists of dominoes over $\mathbb{N}$ into $\mathrm{FO}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$ with strict total orders and arbitrary unary predicate symbols, and adds the sets of symbols, the codings, and computability by a multi-stack machine.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A short-word PCP instance has a solution iff a finite structure satisfies Manuel's encoding conditions](pcp-solution-iff-two-order-encoding-structure.md)
- [Manuel's encoding conditions are expressible in FO² with two linear orders and their successors](manuel-encoding-conditions-expressible-in-fo2.md)

## Sources

- A. Manuel, *Counter automata and classical logics for data words*, doctoral thesis, Homi Bhabha National Institute (The Institute of Mathematical Sciences, Chennai), 2012 (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/thesis.pdf), whose title page is dated October 2011, with its printed page numbers: §2.2, p. 12, §5.2, pp. 59-60, §5.3, p. 62, and §5.4, Theorem 5.4.6(a) and its proof, pp. 67-70.
- A. Manuel, "Two variables and two successors", in *Mathematical Foundations of Computer Science 2010 (MFCS 2010)*, Lecture Notes in Computer Science 6281, Springer, 2010, pp. 513-524, doi:[10.1007/978-3-642-15155-2_45](https://doi.org/10.1007/978-3-642-15155-2_45) (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/mfcs2010.pdf) carrying the published pagination: Section 2, pp. 514-515, and Theorem 4, p. 523.
- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1-31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: Section 2, p. 3, and Section 3, p. 4.
