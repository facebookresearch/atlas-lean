# Upper ramification groups of a linearly disjoint compositum above the breaks of its finite factor

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, $\bar K$ an algebraic closure of $K$, and $K_\infty \subset \bar K$ a totally ramified $\mathbb{Z}_p$-extension of $K$, as on [Jumps of the upper ramification filtration of a totally ramified Z_p-extension](../../jumps-of-a-totally-ramified-z-p-extension.md), with $\Gamma = \operatorname{Gal}(K_\infty/K)$ and, for $n \ge 0$, $K_n$ the fixed field of $p^n\Gamma$, so that $\operatorname{Gal}(K_n/K) \cong \mathbb{Z}/p^n\mathbb{Z}$. Let $L$ be a finite Galois extension of $K$ in $\bar K$ that is [linearly disjoint](../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md) from $K_\infty$ over $K$, let $L_n = LK_n$, and let $h \ge 0$ be such that $\operatorname{Gal}(L/K)^y = \{1\}$ for all $y \ge h$, for the ramification groups in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md). Then for every $n \ge 0$ and every $y \ge h$, restriction to $K_n$ maps $\operatorname{Gal}(L_n/K)^y$ isomorphically onto $\operatorname{Gal}(K_n/K)^y$.

## Depends on

- [Jumps of the upper ramification filtration of a totally ramified Z_p-extension](../../jumps-of-a-totally-ramified-z-p-extension.md), for totally ramified $\mathbb{Z}_p$-extensions
- [Linearly disjoint field extensions](../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md), for linear disjointness over $K$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $\operatorname{Gal}(L_n/K)^y$, $\operatorname{Gal}(K_n/K)^y$ and $\operatorname{Gal}(L/K)^y$

## Proof depends on

- [The upper numbering is compatible with quotients](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for the images of $\operatorname{Gal}(L_n/K)^y$ in $\operatorname{Gal}(L/K)$ and in $\operatorname{Gal}(K_n/K)$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: p. 200 ("we may and do arrange that $K_\infty/K$ is a totally
  ramified $\mathbf{Z}_p$-extension. In particular, we have $\Gamma := \mathrm{Gal}(K_\infty/K) \simeq \mathbf{Z}_p$ and
  $\mathrm{Gal}(K_n/K) \simeq \Gamma/p^n\Gamma \simeq \mathbf{Z}/p^n\mathbf{Z}$, so $K_n$ is the fixed field of $p^n\Gamma$ on
  $K_\infty$ for all $n \geqslant 0$"); proof of Lemma 13.1.10, pp. 204–205 ("Thus, $\mathrm{Gal}(L_n/K)$ decomposes as a
  direct product: $\mathrm{Gal}(L_n/K) \simeq \mathrm{Gal}(K_n/K) \times \mathrm{Gal}(L/K)$ (where the projection to each
  factor is the natural quotient map, and so is compatible with upper numbering filtrations)"; "Choose $h \geqslant 0$
  such that $\mathrm{Gal}(L/K)^y = \{1\}$ for all $y \geqslant h$; such an $h$ exists since $\mathrm{Gal}(L/K)$ is finite.
  Hence, $\mathrm{Gal}(L_n/K)^y$ has trivial image in $\mathrm{Gal}(L/K)$, so the product decomposition for
  $\mathrm{Gal}(L_n/K)$ implies that $\mathrm{Gal}(L_n/K)^y$ injects into $\mathrm{Gal}(K_n/K)$. But its image in
  $\mathrm{Gal}(K_n/K)$ is $\mathrm{Gal}(K_n/K)^y$ due to quotient compatibility of the upper numbering, so we conclude
  that the natural map $\mathrm{Gal}(L_n/K)^y \twoheadrightarrow \mathrm{Gal}(K_n/K)^y$ is an isomorphism for all
  $y \geqslant h$").
