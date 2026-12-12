# A shortest compressing word gives a 2-renewing sequence

Let $P$ be a set of $k\ge 2$ states of a complete deterministic finite automaton over a finite alphabet $\Sigma$. Write $P\cdot u$ for the image of $P$ after reading $u\in\Sigma^*$. Suppose $v=a_1\cdots a_\ell$ is a shortest word with $|P\cdot v|<k$. For $1\le i\le\ell$, let $P_i$ be the image of $P$ after the first $i-1$ letters of $v$; in particular, $P_1=P$. Then $P_1,\ldots,P_\ell$ is a 2-renewing sequence of $k$-element sets.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [2-renewing sequences of sets](two-renewing-sequences.md)

## Proof depends on

None.

## Sources

- J.-É. Pin, [“On two combinatorial problems arising from automata theory”](https://www.irif.fr/~jep/PDF/TwoCombinatorial.pdf), *Annals of Discrete Mathematics* 17 (1983), 535–548, §3, proof of Proposition 3.1.
- M. V. Volkov, [“Synchronization of finite automata”](https://doi.org/10.4213/rm10005e), *Russian Mathematical Surveys* 77 (2022), 819–891, §3.2, equation (4) and Lemma 3.2.
