# Manuel's two-order encoding conditions for a PCP instance

A finite structure with two linear orders and a labeling over a doubled alphabet encodes a solution of a Post correspondence problem instance when the first order spells blocks of paired domino words, the second order pairs each letter with its copy, and the two orders agree on the unprimed positions and on the primed positions.

**Definition (Manuel).** Let $\Sigma = \{l_1, \dots, l_k\}$ be a finite alphabet, let $\Sigma' = \{l_1', \dots, l_k'\}$ be a disjoint copy of $\Sigma$, and let $\hat{\Sigma} = \Sigma \cup \Sigma'$. For a word $w = a_1 \cdots a_r$ over $\Sigma$, write $w' = a_1' \cdots a_r'$ for the corresponding word over $\Sigma'$. Let $I = ((u_1, v_1), \dots, (u_n, v_n))$ be a finite list of [dominoes](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\Sigma$ with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) of length one or two ($1 \leq \lvert u_i \rvert, \lvert v_i \rvert \leq 2$ for each $i \in \{1, \dots, n\}$).

Let $\mathcal{A} = (A, \lambda, <_1, +1_1, <_2, +1_2)$ be a finite structure whose universe $A$ is a finite nonempty set, $\lambda \colon A \to \hat{\Sigma}$ is a labeling, $<_1$ and $<_2$ are [strict total orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) on $A$, and $+1_1$ and $+1_2$ are their respective successor relations (where $+1_i(a, b)$ holds iff $a <_i b$ and no $c \in A$ satisfies $a <_i c$ and $c <_i b$). For $i \in \{1, 2\}$, the word read along $<_i$ is $\lambda(a_1) \cdots \lambda(a_m) \in \hat{\Sigma}^+$, where $a_1 <_i \cdots <_i a_m$ lists $A$ in increasing $<_i$-order. Call an element $a \in A$ a *$\Sigma$-position* if $\lambda(a) \in \Sigma$, and a *$\Sigma'$-position* if $\lambda(a) \in \Sigma'$.

The structure $\mathcal{A}$ *satisfies Manuel's encoding conditions* for $I$ if:

1. the word read along $<_1$ belongs to the language $(u_1 v_1' + \dots + u_n v_n')^+$ (which is empty when $n = 0$);
2. the word read along $<_2$ belongs to the language $(l_1 l_1' + \dots + l_k l_k')^+$ (which is empty when $k = 0$); and
3. for all $\Sigma$-positions $a, b \in A$, $a <_1 b$ implies $a <_2 b$, and for all $\Sigma'$-positions $a, b \in A$, $a <_1 b$ implies $a <_2 b$.

## Remarks

Manuel's thesis introduces these conditions as conditions (1), (2) and (3a) in the proof of Theorem 5.4.6 (pp. 67-68), where it calls a structure satisfying them a solution of $I$ (p. 68). The thesis defines ordered structures over a nonempty universe (§5.2, p. 60) with reflexive linear orders $\leq_{l_1}, \leq_{l_2}$ (§5.2, p. 59) and states condition (3a) as $x \leq_{l_1} y \to x \leq_{l_2} y$ on $\Sigma$-positions and on $\Sigma'$-positions (p. 68). The page states the conditions for strict total orders $<_1, <_2$, matching Manuel's MFCS 2010 paper (§2, pp. 514-515) and Charatonik and Witkowski (§2, p. 3), and notes the empty cases $n = 0$ and $k = 0$.

## Depends on

- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Proof depends on

None.

## Sources

- A. Manuel, *Counter automata and classical logics for data words*, doctoral thesis, Homi Bhabha National Institute (The Institute of Mathematical Sciences, Chennai), 2012 (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/thesis.pdf), whose title page is dated October 2011, with its printed page numbers: §5.2, pp. 59-60 (linear orders, successor relations and ordered structures), and §5.4, proof of Theorem 5.4.6, conditions (1), (2) and (3a), pp. 67-68.
- A. Manuel, "Two variables and two successors", in *Mathematical Foundations of Computer Science 2010 (MFCS 2010)*, Lecture Notes in Computer Science 6281, Springer, 2010, pp. 513-524, doi:[10.1007/978-3-642-15155-2_45](https://doi.org/10.1007/978-3-642-15155-2_45) (not read; unverified); read in the [author's copy](https://devmanuel.github.io/papers/mfcs2010.pdf) carrying the published pagination: Section 2, pp. 514-515 (strict linear orders, successor relations and texts).
- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1-31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: Section 2, p. 3 (strict linear orders and their successors).
