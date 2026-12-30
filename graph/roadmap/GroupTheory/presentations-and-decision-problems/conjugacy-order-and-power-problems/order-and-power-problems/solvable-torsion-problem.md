# Solvable torsion problem

Let $G$ be a group, $n$ a natural number and $\varphi \colon F_n \to G$ a homomorphism from the free group on $x_1, \dots, x_n$. A *signed word* is a finite sequence of letters $x_i^{\pm 1}$, and $\varphi(w) \in G$ is the value of the signed word $w$.

The *torsion problem* is solvable for $\varphi$ if the set of the signed words $w$ for which $\varphi(w)$ has finite order is [decidable by a multi-stack Turing machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): some machine decides, given $w$, whether $\varphi(w)^k = 1$ for some $k \ge 1$.

When $\varphi$ is surjective, for instance the quotient map of a presentation of $G$ on $n$ generators, this is the torsion problem of $G$ for the generators $\varphi(x_1), \dots, \varphi(x_n)$. The definition does not require surjectivity.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), no. 5, 3157–3172, https://doi.org/10.1090/tran/6963; arXiv:1405.0982v1 (Section 1 of arXiv:1405.0982v1, definition of the torsion problem).
- P. Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, https://doi.org/10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2 (Section 2 of arXiv:1710.09733v2, where this decision problem is called the order problem).
