# Jumps of the upper ramification filtration of a totally ramified Z_p-extension

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, $\bar K$ an algebraic closure of $K$, and $K_\infty \subset \bar K$ a totally ramified $\mathbb{Z}_p$-extension of $K$: a Galois extension of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, all of whose finite subextensions are totally ramified over $K$. Let $\Gamma^y$ ($y \ge -1$) be the ramification groups of $K_\infty/K$ in the upper numbering, as on [Upper numbering of an infinite Galois extension of a local field](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md). The **jumps** of the upper-numbering filtration of $\Gamma$ are the real numbers $y_{-1} \le y_0 \le y_1 \le \cdots$ in $[-1, \infty)$ such that, for every $m \ge 0$ and every $y \ge -1$, $\Gamma^y = p^m\Gamma$ exactly when $y_{m-1} < y \le y_m$.

## Remarks

The source's claims beyond the statement above. "By the Hasse–Arf theorem [44, Ch. 5, Thm. 1], the $y_m$'s all are integers" (Brinon–Conrad, Example 13.1.5, p. 200). Their Lemma 13.1.6, p. 201, "There exists $m_0 \geqslant 0$ such that $y_{m+1} = y_m + e$ for all $m \geqslant m_0$, where $e = e(K)$ is the absolute ramification degree of $K$", is clause 1 of [Ramification of totally ramified Z_p-extensions](ramification-of-totally-ramified-z-p-extensions.md), in Fontaine–Ouyang's indexing of the jumps.

## Depends on

- [Upper numbering of an infinite Galois extension of a local field](../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-an-infinite-galois-extension.md), for the groups $\Gamma^y$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Definitions 1.2.5 and 1.3.1, p. 7; §13.1, p. 199 ("This
  implies that $K_\infty/K_{n_0}$ is $\mathbf{Z}_p$-extension that is totally ramified in the sense that all finite
  subextensions are totally ramified over $K_{n_0}$"); Example 13.1.5, p. 200 ("Consider the upper numbering
  filtration on $\Gamma = \mathrm{Gal}(K_\infty/K) \simeq \mathbf{Z}_p$. The nontrivial closed subgroups of $\Gamma$ are
  $p^m\Gamma$ for $m \geqslant 0$"; "In general there is a monotonically increasing sequence $\{y_m\}_{m \geqslant -1}$
  in $[-1, \infty)$ such that $y \in (y_{m-1}, y_m]$ precisely when $\Gamma^y = p^m\Gamma$"; "they are called the
  “jumps” of the ramification filtration").
