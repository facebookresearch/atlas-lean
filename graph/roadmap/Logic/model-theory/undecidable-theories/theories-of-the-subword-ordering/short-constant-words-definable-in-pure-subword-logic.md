# Short constant words are Σ₂-definable up to renaming and mirroring in the pure logic of subwords

In the logic of the subword ordering without constants, one $\Sigma_2$ formula pins down the empty word, $n$ distinct letters and all words of length at most four over them, up to a renaming of the letters and a simultaneous mirroring of all the words.

For a word $u = a_1 \cdots a_\ell$, its mirror image is $\tilde u = a_\ell \cdots a_1$.

**Lemma (Karandikar and Schnoebelen).** For every $n$ there is a formula $\psi_n$ of the pure [logic of the subword ordering](first-order-logic-of-the-subword-ordering.md), in $\Sigma_2$, whose free variables include $z$, $x_1, \ldots, x_n$ and $y_{i_1 \cdots i_\ell}$ for $1 \le i_1, \ldots, i_\ell \le n$ and $\ell \le 4$, such that an assignment over any alphabet $A$ satisfies $\psi_n$ if and only if $z = \varepsilon$, $x_1, \ldots, x_n$ are distinct letters of $A$, and either $y_{i_1 \cdots i_\ell} = x_{i_1} \cdots x_{i_\ell}$ for all indices, or $y_{i_1 \cdots i_\ell}$ is the mirror image of $x_{i_1} \cdots x_{i_\ell}$ for all indices.

The mirroring cannot be avoided: a formula of the pure logic holds of $u_1, \ldots, u_n$ if and only if it holds of $\tilde u_1, \ldots, \tilde u_n$, since $u \sqsubseteq v$ iff $\tilde u \sqsubseteq \tilde v$.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

None.

## Proof sketch

$\forall y\,(z \sqsubseteq y)$ forces $z = \varepsilon$; requiring every proper subword of $x_i$ to be $\varepsilon$, and the $x_i$ pairwise incomparable, forces distinct letters; similar conjuncts force $x_i^2 = x_i x_i$ and the words of length two over $x_i, x_j$, and formulas $\xi_{i,j,k}$ force all of them to have the same orientation. Longer words follow because two distinct words of length $m + 1 \ge 3$ already differ in their sets of subwords of length at most $m$ (Lemma 4.3 of the source, on Simon's congruence $\sim_m$).

## Sources

- P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and supersequences", in *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, Leibniz International Proceedings in Informatics 45, Schloss Dagstuhl, 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; read as arXiv:1510.03994v1, <https://arxiv.org/abs/1510.03994v1>: Section 4 (Lemma 4.2, Sections 4.1 and 4.2 with the conjuncts $\psi_1$ to $\psi_{13}$ and the formulas $\xi_{i,j,k}$, and Lemma 4.3 with its proof in Appendix A).
