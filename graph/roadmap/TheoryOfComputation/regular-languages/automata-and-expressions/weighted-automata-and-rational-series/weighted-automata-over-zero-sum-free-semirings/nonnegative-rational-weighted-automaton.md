# Non-negative rational weighted automata and word weights

A weighted automaton $\mathcal W$ over the $(\mathbb Q,+,\times)$ semiring is a tuple $\langle Q,\Sigma,M,F\rangle$, where $Q$ is a finite set of states, $\Sigma$ is a finite alphabet, $M:\Sigma\to\mathbb Q^{Q\times Q}$ is a transition weighting function, and $F\subseteq Q$ is a set of final states. The automaton is *non-negative* if $M(a)(q,q')\ge 0$ for all $a\in\Sigma$ and $q,q'\in Q$. Each weight is given as a pair of integers (numerator and denominator) in binary.

The *weight* of the word $w=a_1\cdots a_n\in\Sigma^*$ from state $s\in Q$ is

$$
f_s(w)=\sum_{t\in F}\bigl(M(a_1)\times\cdots\times M(a_n)\bigr)_{s,t},
$$

where $\times$ is standard matrix multiplication and the empty product is the identity matrix.

## Depends on

- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Definition 2.1 and the word-weight formula following it, pp. 40:4–40:5.
