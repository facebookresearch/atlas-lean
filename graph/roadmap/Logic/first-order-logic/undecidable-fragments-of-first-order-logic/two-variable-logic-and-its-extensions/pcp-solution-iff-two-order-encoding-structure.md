# A short-word PCP instance has a solution iff a finite structure satisfies Manuel's encoding conditions

A Post correspondence problem instance whose words all have length one or two has a solution if and only if some finite labeled structure with two linear orders and their successors satisfies Manuel's three encoding conditions for it.

**Lemma (Manuel).** Let $\Sigma = \{l_1, \dots, l_k\}$ be a finite alphabet and let $I = ((u_1, v_1), \dots, (u_n, v_n))$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\Sigma$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) of length one or two ($1 \leq \lvert u_i \rvert, \lvert v_i \rvert \leq 2$ for each $i \in \{1, \dots, n\}$). Then $I$ is a [solvable instance of the Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) (that is, $I$ has a [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)) if and only if there exists a finite structure $\mathcal{A} = (A, \lambda, <_1, +1_1, <_2, +1_2)$ with finite nonempty universe $A$, labeling $\lambda \colon A \to \Sigma \cup \Sigma'$ (where $\Sigma'$ is a disjoint copy of $\Sigma$), [strict total orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) $<_1, <_2$ on $A$, and their successor relations $+1_1, +1_2$, that [satisfies Manuel's encoding conditions](manuel-two-order-pcp-encoding-conditions.md) for $I$.

## Remarks

Manuel's thesis proves this equivalence as the closing argument of the proof of Theorem 5.4.6 (pp. 67-70): given a solution $i_0, i_1, \dots, i_m$ with $w = u_{i_0} \cdots u_{i_m} = v_{i_0} \cdots v_{i_m}$ of length $N$, it takes the universe $\{1, \dots, 2N\}$ with the first order spelling $u_{i_0} v'_{i_0} \cdots u_{i_m} v'_{i_m}$ and the second order alternating the $\Sigma$-positions $\sigma_1, \dots, \sigma_N$ and $\Sigma'$-positions $\sigma'_1, \dots, \sigma'_N$ in ascending order as $\sigma_1 \sigma'_1 \cdots \sigma_N \sigma'_N$ (p. 70); conversely, from a finite structure satisfying conditions (1), (2) and (3a), it obtains a word $u_{i_0} v'_{i_0} \cdots u_{i_m} v'_{i_m}$ from condition (1) and uses conditions (2) and (3a) to conclude $u_{i_0} \cdots u_{i_m} = v_{i_0} \cdots v_{i_m}$ (p. 70). The thesis takes linear orders reflexive (§5.2, p. 59); the page uses strict total orders. When $n = 0$ (or $k = 0$), neither side holds.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Manuel's two-order encoding conditions for a PCP instance](manuel-two-order-pcp-encoding-conditions.md)

## Proof depends on

None.

## Sources

- A. Manuel, *Counter automata and classical logics for data words*, doctoral thesis, Homi Bhabha National Institute (The Institute of Mathematical Sciences, Chennai), 2012 (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/thesis.pdf), whose title page is dated October 2011, with its printed page numbers: §5.2, pp. 59-60, and §5.4, proof of Theorem 5.4.6, pp. 67-70.
