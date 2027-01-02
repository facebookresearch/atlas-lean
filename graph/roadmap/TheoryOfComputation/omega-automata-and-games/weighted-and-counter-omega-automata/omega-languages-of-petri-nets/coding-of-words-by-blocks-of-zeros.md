# The coding of infinite words by blocks of zeros

Let $\Sigma$ be a finite alphabet, let $A$, $B$ and $0$ be three letters not in $\Sigma$, and let $\Gamma = \Sigma \cup \{A, B, 0\}$. The coding $h : \Sigma^\omega \to \Gamma^\omega$ sends an infinite word $x = x(1) x(2) x(3) \cdots$ over $\Sigma$ to

$$
h(x) = A\,0\,x(1)\;B\,0^2\,x(2)\;A\,0^3\,x(3)\;B\,0^4\,x(4) \cdots,
$$

in which, for every $n \ge 1$, the letter $x(n)$ is preceded by the block $0^n$ of $n$ letters $0$, and this block is preceded by $A$ if $n$ is odd and by $B$ if $n$ is even.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §4, the definition of $h$ before Lemma 4.2 (p. 252).
