# Extending a fixed sequence and integrating a derivation

Let $k$ be a commutative ring and $A$ a commutative $k$-algebra. Write $\operatorname{HS}_k(A;r)$ for the Hasse–Schmidt derivations of $A$ over $k$ of length $r$, where a length is a positive integer or $\infty$.

**Fixed sequence.** For lengths $m\le n$, a given $D\in\operatorname{HS}_k(A;m)$ is **$n$-integrable** precisely when it has at least one $n$-integral. That is, some $E\in\operatorname{HS}_k(A;n)$ must agree with $D$ at every index through $m$.

**Ordinary derivation.** Write $\operatorname{Der}_k(A)$ for the $k$-derivations $\delta:A\to A$. For $\delta$ the prescribed sequence is $(\mathrm{id}_A,\delta)$ of length one. Unfolding the definition at $m=1$, the set of $n$-integrable derivations is

$$
\operatorname{IDer}_k(A;n)=
\{\delta\in\operatorname{Der}_k(A)\mid
\exists E\in\operatorname{HS}_k(A;n),\ E_1=\delta\}.
$$

Here no coefficient of degree two or higher is prescribed. By contrast, extending a given $D$ with $D_1=\delta$ and $m>1$ also requires $E_i=D_i$ for every integer $i$ with $2\le i\le m$.

In both cases **integrable** without a length means $\infty$-integrable: the witness is one infinite sequence. Write $\operatorname{IDer}_k(A)=\operatorname{IDer}_k(A;\infty)$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [An integral of a prescribed Hasse–Schmidt sequence](integral-of-a-prescribed-sequence.md)
- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), with values in $A$ itself.

## Proof depends on

None; this is a definition.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse-Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* **224** (2020), 106209. In arXiv:1901.03580v1, see the introduction, p. 1, for the first-component condition, and §1, p. 2, for the length-one identification after Definition 1.1 and the second item of Definition 1.2.
