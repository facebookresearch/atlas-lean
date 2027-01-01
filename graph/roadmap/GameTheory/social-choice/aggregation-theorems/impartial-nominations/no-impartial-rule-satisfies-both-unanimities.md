# No impartial nomination rule satisfies both unanimity axioms

For every finite set $N$ of agents with $|N| \ge 2$, no nomination rule $\phi : N^N_- \to N$ satisfies impartiality, positive unanimity and negative unanimity.

## Proof sketch

Suppose $\phi$ had all three properties and let $\varphi = \phi^{\mathrm{sym}}$ be its symmetrization, which is symmetric. Changing agent $i$'s nomination in $x$ changes only the nomination of $\sigma(i)$ in $x^\sigma$, so each term $\phi_{\sigma(i)}(x^\sigma)$ of $\varphi_i(x)$ is unchanged and $\varphi$ is impartial; and $s_{\sigma(i)}(x^\sigma) = s_i(x)$, so $\varphi$ inherits negative unanimity, while positive unanimity of $\phi$ gives $\varphi_i(x) = 1$ whenever $s_i(x) = n - 1$. Such profiles exist, and there $\varphi_i(x) = (n - 1)/n < 1$ by the result on unanimous nominees, a contradiction.

## Depends on

- [Nomination rules](nomination-rule.md)
- [Impartiality of a nomination rule](impartiality.md)
- [Positive unanimity of a nomination rule](positive-unanimity.md)
- [Negative unanimity of a nomination rule](negative-unanimity.md)

## Proof depends on

- [Randomized nomination rules](randomized-rule.md)
- [The randomized rule of a nomination rule](randomized-rule-of-a-nomination-rule.md)
- [Impartiality of a randomized nomination rule](randomized-impartiality.md)
- [Negative unanimity of a randomized nomination rule](randomized-negative-unanimity.md)
- [Renaming the agents in a nomination profile](profile-renaming.md)
- [Symmetry of a randomized nomination rule](randomized-symmetry.md)
- [Symmetrization of a randomized nomination rule](symmetrization.md)
- [A unanimous nominee wins with probability (n − 1)/n under symmetric impartial rules](symmetric-impartial-rules-and-unanimous-nominees.md)

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>. Theorem 4 (Section 3, p. 186) and its proof (Section 4, p. 189).
