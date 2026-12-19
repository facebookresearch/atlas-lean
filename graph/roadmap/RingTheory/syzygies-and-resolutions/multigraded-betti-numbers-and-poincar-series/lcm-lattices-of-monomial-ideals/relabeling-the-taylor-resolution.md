# Relabeling the Taylor resolution

**Lemma (Gasharov–Peeva–Welker, proof of Theorem 3.3, p. 526).** Let $I\subset S$ and $I'\subset S'$ be proper monomial ideals in finely graded polynomial rings over a common field. Let $\varphi:L_I\to L_{I'}$ be a map of their lcm-lattices that preserves finite joins, including the empty join, and is a bijection on the atoms. Order the minimal generators of $I$ as $m_1,\ldots,m_d$ and those of $I'$ as $\varphi(m_1),\ldots,\varphi(m_d)$. Relabeling the Taylor resolution of $S/I$ in its subset basis gives the Taylor resolution of $S'/I'$ in the corresponding subset basis.

For a subset $J\subseteq\{1,\ldots,d\}$, the Taylor basis vector $e_J$ has homological degree $|J|$ and monomial degree $m_J=\operatorname{lcm}(m_j:j\in J)$, with $m_{\varnothing}=1$. If $J=\{j_1<\cdots<j_r\}$, its differential in positive degree is

$$
\partial(e_J)=\sum_{a=1}^{r}(-1)^{a+1}\frac{m_J}{m_{J\setminus\{j_a\}}}\,e_{J\setminus\{j_a\}}.
$$

Join preservation gives the target subset label $\varphi(m_J)=\operatorname{lcm}(\varphi(m_j):j\in J)$. Relabeling therefore changes each quotient to the target quotient while keeping the sign from the ordered subset.

## Depends on

- [Relabeling a degree-zero map along an lcm-lattice map](relabeling-a-degree-zero-map.md), for the replacement of the monomial factors in the Taylor differential.

## Sources

- Vesselin Gasharov, Irena Peeva and Volkmar Welker, [*The lcm-lattice in monomial resolutions*](https://doi.org/10.4310/MRL.1999.v6.n5.a5), *Mathematical Research Letters* **6** (1999), 521–532, proof of Theorem 3.3, p. 526 (Taylor differential and its identification after relabeling).
