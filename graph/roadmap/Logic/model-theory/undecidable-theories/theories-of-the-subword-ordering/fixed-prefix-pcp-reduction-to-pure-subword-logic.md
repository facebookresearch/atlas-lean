# Prefix correspondence with fixed tiles reduces to pure Σ₂ truth over a fixed alphabet

Fix a finite alphabet $\Gamma$ and a finite list $(u_1,v_1),\ldots,(u_n,v_n)$ of pairs of words in $\Gamma^*$. There are a finite alphabet $A$ and a computable map from words $w\in\Gamma^*$ to pure $\Sigma_2$ sentences $\psi_w$ over $A^*$. The alphabet $A$ does not depend on $w$. The sentence $\psi_w$ holds in $A^*$ exactly when there is a nonempty sequence $i_1,\ldots,i_\ell$ from $\{1,\ldots,n\}$, with repetitions allowed, for which

$$
w u_{i_1}\cdots u_{i_\ell}=v_{i_1}\cdots v_{i_\ell}.
$$

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

- [Subalphabet projections are definable in the basic subword logic](subword-projection-definability.md)
- [Regular languages are definable in the basic subword logic over an enlarged alphabet](regular-membership-in-basic-subword-logic.md)
- [Bounded words can be named up to renaming and reversal](pure-subword-naming-up-to-reversal.md)
- [Kleene's theorem](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Definition 4.4 and Theorem 4.6, equation (2), p. 9 (read 23 December 2026).
