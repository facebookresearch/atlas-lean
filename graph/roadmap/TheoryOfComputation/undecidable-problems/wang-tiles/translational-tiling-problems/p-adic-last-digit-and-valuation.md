# The p-adic last nonzero digit and valuation

For a prime $p$, every nonzero $p$-adic integer has a valuation, the number of factors of $p$ it contains, and a last nonzero digit, the residue modulo $p$ of what remains after those factors are removed.

Let $p$ be a prime, let $\mathbb{Z}_p$ be the ring of [$p$-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), which contains $\mathbb{Z}$, let $\pi_p \colon \mathbb{Z}_p \to \mathbb{Z}/p\mathbb{Z}$ be the reduction modulo $p$, and let $(\mathbb{Z}/p\mathbb{Z})^\times = (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$.

- The *$p$-valuation* $\nu_p(n) \in \{0, 1, 2, \dots\} \cup \{+\infty\}$ of $n \in \mathbb{Z}_p$ is the largest $k$ such that $p^k$ divides $n$ in $\mathbb{Z}_p$ when $n \ne 0$, and $\nu_p(0) = +\infty$.
- The *last nonzero digit* $f_p \colon \mathbb{Z}_p \to (\mathbb{Z}/p\mathbb{Z})^\times$ is given by $f_p(n) = \pi_p\bigl(n / p^{\nu_p(n)}\bigr)$ for $n \ne 0$, and by the convention $f_p(0) = 1$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 4.1 (p. 13), in the numbering of that version.
