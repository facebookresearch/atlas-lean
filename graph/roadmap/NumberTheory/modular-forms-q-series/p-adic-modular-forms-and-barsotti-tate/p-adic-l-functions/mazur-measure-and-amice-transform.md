# p-adic measures, the Amice transform, and the Mazur Bernoulli measure

An $\mathcal{O}$-valued $p$-adic measure on a profinite space $X$ is a continuous $\mathcal{O}$-linear functional on $C(X, \mathcal{O})$, its Amice–Mahler transform is the formal power series $\int_{\mathbb{Z}_p} (1+T)^x\,d\mu(x) \in \mathcal{O}[[T]]$, and Mazur's regularized Bernoulli distribution $\mu_{1,c}$ is built from $E_1(a + p^n\mathbb{Z}_p) = a/p^n - 1/2$.

**Definition ($p$-adic measure, Amice transform, and Mazur Bernoulli measure).** Let $p$ be a prime and let $\mathcal{O}$ be the valuation ring of a finite extension of $\mathbb{Q}_p$.

1. (**$p$-adic measure and Amice–Mahler transform**) An **$\mathcal{O}$-valued $p$-adic measure** on a profinite space $X$ (such as $\mathbb{Z}_p$ or $\mathbb{Z}_p^\times$) is a continuous $\mathcal{O}$-linear functional $\mu \colon C(X, \mathcal{O}) \to \mathcal{O}$ (equivalently, a finitely additive $\mathcal{O}$-valued function on compact-open subsets of $X$). When $X = \mathbb{Z}_p$, the **Amice–Mahler transform** of $\mu$ is the formal power series

$$
\mathcal{A}(\mu)(T) := \int_{\mathbb{Z}_p} (1 + T)^x\,d\mu(x) = \sum_{n=0}^{\infty} \left(\int_{\mathbb{Z}_p} \binom{x}{n}\,d\mu(x)\right) T^n \in \mathcal{O}[[T]].
$$

2. (**Mazur's regularized Bernoulli distribution**) Fix an integer $c > 1$ with $p \nmid c$. For every compact-open coset $a + p^n \mathbb{Z}_p \subseteq \mathbb{Z}_p$ (represented with $0 \le a < p^n$), set

$$
E_1(a + p^n \mathbb{Z}_p) := \frac{a}{p^n} - \frac{1}{2} \in \mathbb{Q}, \qquad \mu_{1, c}(a + p^n \mathbb{Z}_p) := E_1(a + p^n \mathbb{Z}_p) - c\,E_1\bigl(\{c^{-1} a\}_{p^n} + p^n \mathbb{Z}_p\bigr),
$$

where $\{c^{-1} a\}_{p^n} \in \{0, \dots, p^n - 1\}$ is the unique representative congruent to $c^{-1} a \pmod{p^n}$.

## Remarks

The source's claims beyond the statement above. The Amice–Mahler transform is an isomorphism of topological $\mathcal{O}$-algebras from the convolution algebra $\operatorname{Meas}(\mathbb{Z}_p, \mathcal{O}) = \mathcal{O}[[\mathbb{Z}_p]]$ onto $\mathcal{O}[[T]]$ (Washington 1997, Chapter 12, §12.1, Theorem 12.1). The distribution $\mu_{1, c}$ takes values in $\mathbb{Z}_p$ (defining a $\mathbb{Z}_p$-valued $p$-adic measure on $\mathbb{Z}_p$) whose moments are $\int_{\mathbb{Z}_p} x^{k-1}\,d\mu_{1, c}(x) = (1 - c^k)\,B_k/k$ and $\int_{\mathbb{Z}_p^\times} x^{k-1}\,d\mu_{1, c}(x) = (1 - c^k)(1 - p^{k-1})\,B_k/k$ for every integer $k \ge 1$ with $B_1 = -1/2$ (Washington 1997, Chapter 12, §12.2; Koblitz 1984, Chapter II, §5–§6).

## Depends on

- [The p-adic integers](../../../p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [The p-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)

## Proof depends on

- [The p-adic integers](../../../p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)

## Sources

- Neal Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., Graduate Texts in Mathematics 58, Springer, 1984, Chapter II, §5–§6, <https://doi.org/10.1007/978-1-4612-1112-9>.
- Lawrence C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997, Chapter 12, §12.1–§12.2, <https://doi.org/10.1007/978-1-4612-1934-7>.
