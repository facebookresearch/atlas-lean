# Satisfiability of a single-letter replaceAll constraint by guessed state pairs

A constraint $x = \mathrm{replaceAll}(y, a, z)$ with one regular constraint on each of $x$, $y$ and $z$ is satisfiable exactly when some set $T$ of state pairs of an automaton for $x$ makes two intersections nonempty: one for $z$ with the automaton's segments between the pairs, one for $y$ with the automaton in which the $a$-transitions are replaced by the pairs.

Let $\Sigma$ be a finite alphabet and $a \in \Sigma$. For an NFA $A = (Q, \delta, q_0, F)$ over $\Sigma$ and states $q, q' \in Q$, let $A(q, q')$ be the NFA obtained from $A$ by changing the initial state to $q$ and the set of final states to $\{q'\}$. For $T \subseteq Q \times Q$, let $B_{A,a,T}$ be the NFA obtained from $A$ by removing all $a$-transitions and then adding the transition $(q, a, q')$ for every $(q, q') \in T$.

Let $x$, $y$, $z$ be pairwise distinct string variables, $e_1, e_2, e_3$ regular expressions over $\Sigma$, and for $i = 1, 2, 3$ let $A_i = (Q_i, \delta_i, q_{0,i}, F_i)$ be an NFA with $L(A_i) = L(e_i)$. With the [leftmost-longest replaceAll](leftmost-longest-replaceall.md) and the pattern the letter $a$, $\mathrm{replaceAll}(v, a, w)$ is the word obtained from $v$ by replacing every occurrence of $a$ with $w$. The [straight-line replaceAll constraint](straight-line-replaceall-constraints.md)

$$
C \;\equiv\; x = \mathrm{replaceAll}(y, a, z) \wedge x \in e_1 \wedge y \in e_2 \wedge z \in e_3
$$

is satisfiable if and only if there is a set $T \subseteq Q_1 \times Q_1$ such that

$$
L(A_3) \cap \bigcap_{(q, q') \in T} L(A_1(q, q')) \neq \emptyset
\qquad\text{and}\qquad
L(A_2) \cap L(B_{A_1, a, T}) \neq \emptyset,
$$

where the intersection over the empty set $T$ is $\Sigma^*$ (this is the case of a word $y$ that contains no $a$).

## Depends on

- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "From Proposition 6.1, we can decide the satisfiability of C in polynomial space as follows:", followed by three nondeterministic steps that choose $T$ and accepting runs of the two product automata (Section 6.1, p. 3:12). "The above decision procedure can be easily generalised to the case that there are multiple atomic regular constraints for x." (Section 6.1, p. 3:13). The source gives no further argument for either claim.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 2 (the automata $A(q, q')$), Definition 3.3 (replaceAll), and Section 6.1 with Proposition 6.1 and its proof (pp. 3:11–3:12).
