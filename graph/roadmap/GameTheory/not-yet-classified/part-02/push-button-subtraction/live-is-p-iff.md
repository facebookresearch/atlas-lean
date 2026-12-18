# Live-button losing heaps

Let $k_1,k_2>0$ be the removal caps before and after the
switch, and $D$ the period defined by the first solution $a\ge0$ of
$(k_1+1)a\equiv-1\pmod{k_2+1}$: $D=(k_1+1)a+1$ if it exists, otherwise $D=k_1+1$.
At every heap $n$, before the switch the next player loses exactly if the remainder of $n$
modulo $D$ is $1$ modulo $k_1+1$. In particular heap zero wins before the switch, since the
button itself remains playable even there.

## Sources

- E. Duchêne, M. Heinrich, U. Larsson and A. Parreau, [*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2), arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4 and proof, p. 15; the residue test spells out the losing heaps in the proof's period block.
