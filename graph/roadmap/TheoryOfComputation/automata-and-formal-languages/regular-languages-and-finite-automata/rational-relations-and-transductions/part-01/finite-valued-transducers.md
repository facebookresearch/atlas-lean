# Finite-valued, functional and unambiguous transducers

Consider a [transducer](rational-relations-and-transducers.md) whose transitions each consume exactly one input letter.
More precisely, a *nondeterministic finite transducer* (NFT) has finite nonempty alphabets $\Sigma$ and $\Gamma$,
a finite state set $Q$, an initial state $q_0\in Q$ and final states $F\subseteq Q$. For each state $q$ and letter
$a\in\Sigma$, a finite set $\delta(q,a)\subseteq Q\times\Gamma^*$ gives the choices of next state and output word.
The word may be empty. There are no moves without input and no extra output upon acceptance.

Write $p\xrightarrow{x/y}q$ for a path from $p$ to $q$ reading $x\in\Sigma^*$ and emitting $y\in\Gamma^*$ by
concatenation. The relation $L(T)$ of an NFT $T$ consists of the pairs $(x,y)$ for which
$q_0\xrightarrow{x/y}f$ for some $f\in F$. On empty input the sole possible run has length zero, emits the empty
word and accepts just when $q_0\in F$.

- $T$ is *finite-valued* if there is a single $k\in\mathbb N$ such that for every $x$ there are at most $k$ distinct
  words $y$ with $(x,y)\in L(T)$.
- It is *functional* if $k=1$ works; there need not be an output for every input.
- It is *unambiguous* if each input has at most one accepting run, counting different paths even when their outputs agree.

## Depends on

- [Rational relations and transducers](rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §§I–II (Definitions 2–4) and §VI (paragraph before Claim 21).
