# Bounded words can be named up to renaming and reversal

Let $A$ be a nonempty finite alphabet and let $k\geq 0$ be an integer. Write $W$ for the words over $A$ of length at most $k$, and give each $w\in W$ its own variable $z_w$. One can compute from $A$ and $k$ a pure $\Sigma_2$ formula over $A^*$ with these free variables. It holds for a tuple $(t_w)_{w\in W}$ exactly when there is a permutation $\sigma$ of $A$ such that either $t_w=\sigma(w)$ for all $w\in W$, or $t_w=\operatorname{rev}(\sigma(w))$ for all $w\in W$. Here $\sigma(w)$ applies the permutation letter by letter and $\operatorname{rev}$ reverses the order of the letters. The choice of reversal is common to the whole tuple.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

- [Proper subsequences distinguish equal-length words of length at least three](short-subwords-distinguish-equal-length-words.md)

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Lemma 4.2 and Sections 4.1–4.2, pp. 6–8 (read 23 December 2026).
