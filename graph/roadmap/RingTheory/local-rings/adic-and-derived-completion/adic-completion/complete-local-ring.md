# Complete local rings

Let $R$ be a commutative local ring with identity and maximal ideal $\mathfrak m$. The ring $R$ is a *complete local ring* if it is $\mathfrak m$-adically complete as a module over itself. Explicitly, the canonical map

$$
R \longrightarrow \varprojlim_{n \geq 1} R/\mathfrak m^n,\qquad r \longmapsto (r + \mathfrak m^n)_{n \geq 1},
$$

must be a ring isomorphism. The inverse limit uses the quotient maps $R/\mathfrak m^{n+1} \to R/\mathfrak m^n$ for integers $n \geq 1$.

## Depends on

- [Adically complete modules](adically-complete-module.md)

## Remarks

- Injectivity of the canonical map includes the separatedness condition $\bigcap_{n \geq 1} \mathfrak m^n = (0)$. The definition does not require $R$ to be Noetherian.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version a04446e (28 July 2026), Section 10.160, “The Cohen structure theorem,” Definition 10.160.1 and footnote 1, <https://stacks.math.columbia.edu/tag/0323>.
