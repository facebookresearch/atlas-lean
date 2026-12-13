# The Post correspondence problem over two letters with nonempty words is undecidable

Let $a$ and $b$ be two distinct letters. The page assumes that the finite lists of [dominoes](domino.md) over $\{a, b\}$ are coded by natural numbers through a coding computable in both directions: the code of a list is computable from the list, and from a number one can compute whether it codes a list and, if it does, the list. Then the set of codes of the finite lists $P$ of dominoes over $\{a, b\}$ that have [nonempty words](nonempty-words.md) and are [solvable instances of the Post correspondence problem](pcp.md), that is, have a [PCP solution](is-solution.md), is not [decidable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source defines: "By the *correspondence decision problem* we mean the problem of determining for an arbitrary finite set $(g_1, g'_1), (g_2, g'_2), \cdots, (g_\mu, g'_\mu)$ of pairs of corresponding non-null strings on $a$, $b$ whether there is a solution in $n, i_1, i_2, \cdots, i_n$ of equation (1) $g_{i_1} g_{i_2} \cdots g_{i_n} = g'_{i_1} g'_{i_2} \cdots g'_{i_n}$, $n \geq 1$, $i_j = 1, 2, \cdots, \mu$." (p. 264), and states that it proves "that in its full generality *the correspondence decision problem is recursively unsolvable*" (p. 264), with the footnote "It suffices here to consider "recursively unsolvable" to mean unsolvable in the sense of Church [1]." (p. 264). The page reads the source's indexed finite set of pairs as a list of dominoes, its solutions $i_1, \dots, i_n$ as PCP solutions, and recursive unsolvability as undecidability by a multi-stack machine, and adds the coding of lists. The source poses its problem only for instances of non-null strings; the page reads it as the set of all lists over $\{a, b\}$ that have nonempty words and a solution.

Rudolph states the result for the same instances: "Let $\mathbb P = \{(g_1, g'_1), \dots, (g_\mu, g'_\mu)\}$ be an arbitrary finite set of pairs of non-empty strings over the alphabet $\{a, b\}$." (Definition 3) and "Theorem 5 (Post, 1946). The Post Correspondence Problem is undecidable." (KR 2016, p. 250).

## Depends on

- [Domino (Post correspondence problem)](domino.md)
- [Instances with nonempty words](nonempty-words.md)
- [PCP solution](is-solution.md)
- [The Post correspondence problem](pcp.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

Post proves the theorem from "the known recursive unsolvability of the decision problem for the class of normal systems on $a$, $b$" (p. 264): a *normal system* $S$ on $a$, $b$ has an initial non-null string $A$ and finitely many operations "$\alpha_i P$ produces $P \alpha'_i$", and the problem asks, for $S$ and a non-null string $B$, whether $B$ is an assertion of $S$ (pp. 264–265). He notes that "This unsolvability is undisturbed if the $\alpha$'s and $\alpha'$'s are all non-null" (p. 265), with a footnote that refers to his reference [3] for it, and then reduces the problem for normal systems to the correspondence problem (pp. 265–268). A good expansion adds pages for the two prerequisites:

- the recursive unsolvability of the decision problem for normal systems on $a$, $b$ with non-null $\alpha_i$ and $\alpha'_i$, which Post cites from his reference [4, §2] (E. L. Post, "Recursively enumerable sets of positive integers and their decision problems", *Bull. Amer. Math. Soc.* 50 (1944), pp. 284–316, an informal proof) and from A. Church's review [2] (*Journal of Symbolic Logic* 8 (1943), pp. 50–52) of his reference [3] (E. L. Post, "Formal reductions of the general combinatorial decision problem", *Amer. J. Math.* 65 (1943), pp. 197–215);
- Post's reduction of that problem to the correspondence problem over non-null strings on $a$, $b$ (pp. 265–268), with the computability of the reduction, which Post asserts through Gödel representations (p. 268).

Leads in the library: [MPCP is undecidable](exists-not-tm2-decidable-mpcp.md) is stated for instances with nonempty words, with the reductions of [MPCP to PCP](many-one-reducible-mpcp-pcp.md) and of [PCP over a finite alphabet to PCP over the binary alphabet](many-one-reducible-pcp-bool.md); a route through them also needs that these reductions send instances with nonempty words to instances with nonempty words.

## Sources

- E. L. Post, "A variant of a recursively unsolvable problem", *Bulletin of the American Mathematical Society* 52(4), 1946, pp. 264–268, doi:[10.1090/S0002-9904-1946-08555-9](https://doi.org/10.1090/S0002-9904-1946-08555-9); read in the scan of the journal pages served by [Project Euclid](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society-new-series/volume-52/issue-4/A-variant-of-a-recursively-unsolvable-problem/bams/1183507843.full), whose page numbers are used: the problem, the theorem and footnotes 1 and 2, p. 264, normal systems and footnote 3, p. 265, and the reduction, pp. 265–268.
- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definition 3 and Theorem 5, p. 250.
