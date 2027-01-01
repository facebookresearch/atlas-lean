# Affine forms modulo a prime

An affine form in one or two integer variables is degenerate modulo a prime $p$ when it vanishes identically modulo $p$; two forms count as identical modulo $p$ when their coefficients agree modulo $p$.

Fix a prime $p$; $\pi_p$ denotes reduction modulo $p$.

- A *one-variable affine form* is a map $n \mapsto an + b$ with integers $a, b$, where $n$ ranges over $\mathbb{Z}$ or a subset of it. It is *degenerate modulo $p$* if $\pi_p(a) = \pi_p(b) = 0$, and *non-degenerate modulo $p$* otherwise.
- A *two-variable affine form* is a map $(n, m) \mapsto An + Bm + C$ with integers $A, B, C$. It is *degenerate modulo $p$* if $\pi_p(A) = \pi_p(B) = \pi_p(C) = 0$, and *non-degenerate modulo $p$* otherwise. It is called *vertically non-degenerate modulo $p$* when $\pi_p(B) \ne 0$.
- Two one-variable affine forms $n \mapsto an + b$ and $n \mapsto a'n + b'$ *agree modulo $p$* at an integer $n$ if $\pi_p(an + b) = \pi_p(a'n + b')$, and they are *identical modulo $p$* if $a \equiv a'$ and $b \equiv b' \pmod p$.
- Two-variable affine forms $(n, m) \mapsto An + Bm + C$ and $(n, m) \mapsto A'n + B'm + C'$ *agree modulo $p$* at $(n, m) \in \mathbb{Z}^2$ if $\pi_p(An + Bm + C) = \pi_p(A'n + B'm + C')$, and they are *identical modulo $p$* if $A \equiv A'$, $B \equiv B'$ and $C \equiv C' \pmod p$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 4.3 (p. 14), in the numbering of that version. The source also gives two of these notions an equivalent pointwise form: degeneracy modulo $p$ is vanishing modulo $p$ at every integer point, and identity modulo $p$ of two forms is their agreement modulo $p$ at every integer point; the page uses the coefficient form.
