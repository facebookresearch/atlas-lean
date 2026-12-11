# Weighted string automata as monadic tree automata

Let $\Gamma$ be a finite nonempty alphabet and $B$ a strong bimonoid. Use the monadic ranked
alphabet $\Sigma_\Gamma$ whose only nullary symbol is $e$ and whose unary symbols are the letters of
$\Gamma$. The word-to-tree identification is a bijection from $\Gamma^*$ to $T_{\Sigma_\Gamma}$
taking the empty word to $e$.

For a weighted string automaton $A=(Q,\lambda,\mu,\gamma)$, with initial weights $\lambda$,
letter-transition matrices $\mu(a)$ and final weights $\gamma$, its tree automaton is
$A_t=(Q,\delta,\gamma)$, with

$$
\delta_0(\varepsilon,e,q)=\lambda_q,\qquad
\delta_1(q,a,q')=\mu(a)_{q,q'}.
$$

Here $q,q'\in Q$ and $a\in\Gamma$. Conversely the nullary and unary transitions of a weighted tree
automaton over $\Sigma_\Gamma$ give the initial weights and the letter-transition matrices of its
string automaton.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.5, p. 40 (the monadic correspondence).
