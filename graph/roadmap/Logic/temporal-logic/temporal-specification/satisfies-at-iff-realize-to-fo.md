# LTL formulas hold where their first-order translations hold

Let $v$ be a valuation of atoms
on the letters of a finite alphabet $\Sigma$. For every LTL formula $\varphi$, every ω-word $w$
over $\Sigma$ and every position $k$, $\varphi$ holds at position $k$ of $w$ under $v$ if and only
if the first-order translation $\varphi^*(x)$ (`toFO`), a formula of first-order logic of order
with one free variable, holds in the structure of $w$ when $x$ is $k$.

## Sources

- A. Rabinovich, "A proof of Kamp's theorem", Logical Methods in Computer Science 10(1:14) (2014), numbering of arXiv:1401.2580v3 (the version read): §§2.1–2.3, Theorem 2.1(1), stated there for the temporal logic with strict until and since over all chains; derived here for atoms read through the letters, next and non-strict until over ω-words.
