# Differents of a finite Galois extension along a tower that is a Z_p-extension above a finite layer

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, $\bar K$ an algebraic closure of $K$, and $v$ the valuation of $\bar K$ with $v(p) = 1$. Let $(K_n)_{n \ge 0}$ be an increasing sequence of finite Galois extensions of $K$ in $\bar K$ such that, for some $n_0 \ge 0$ and all $n \ge n_0$, $K_n/K_{n_0}$ is totally ramified with $\operatorname{Gal}(K_n/K_{n_0}) \cong \mathbb{Z}/p^{n-n_0}\mathbb{Z}$; nothing is assumed of $K_{n_0}/K$. For a finite Galois extension $L$ of $K$ in $\bar K$ let $L_n = LK_n$, and let $\mathfrak{D}_{L_n/K_n}$ be the different of $L_n/K_n$. Then the sequence $(p^n\, v(\mathfrak{D}_{L_n/K_n}))_{n \ge 0}$ is bounded.

For a $1$-dimensional $p$-adic representation $\psi \colon G_K \to \mathbb{Q}_p^\times$ of $G_K = \operatorname{Gal}(\bar K/K)$ with $\psi(I_K)$ infinite, $I_K$ the inertia subgroup, the image $\psi(G_K)$ is an open subgroup of $\mathbb{Z}_p^\times$, and the fields $K_n$ cut out by the kernels of $\psi \bmod p^n$ form such a tower.

The steps of the proof are in [Proof of the bound for differents along a Z_p-tower](differents-along-a-z-p-tower-proof/README.md).

## Depends on

- [Different and discriminant ideals](../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md), for the different $\mathfrak{D}_{L_n/K_n}$

## Proof depends on

- [Base change of a tower that is a Z_p-extension above a finite layer](differents-along-a-z-p-tower-proof/base-change-of-a-z-p-tower.md), for the reduction, after replacing $K$ by $K_{n_0(L)}$ and $L$ by $L_{n_0(L)}$, to $K_\infty = \bigcup_n K_n$ a totally ramified $\mathbb{Z}_p$-extension of $K$ and $L$ linearly disjoint from $K_\infty$ over $K$ (Brinon–Conrad, Example 13.1.4 and p. 200)
- [The different in a tower through the upper numbering](different-in-a-tower-through-the-upper-numbering.md), for (1.55) applied to $L_n \supseteq K_n \supseteq K$, which, as $v_K = e\,v$ with $e$ the absolute ramification index of $K$, writes $v(\mathfrak{D}_{L_n/K_n})$ as $\frac{1}{e}\int_{-1}^{\infty} \bigl(\frac{1}{\# \operatorname{Gal}(K_n/K)^y} - \frac{1}{\# \operatorname{Gal}(L_n/K)^y}\bigr)\,dy$ (Brinon–Conrad, Lemma 13.1.8 for $L_n/K$ and $K_n/K$, with the transitivity of the different)
- [Upper ramification groups of a linearly disjoint compositum above the breaks of its finite factor](differents-along-a-z-p-tower-proof/upper-ramification-of-a-disjoint-compositum.md), for $\operatorname{Gal}(L_n/K)^y \cong \operatorname{Gal}(K_n/K)^y$ for $y \ge h$, where $\operatorname{Gal}(L/K)^y = 1$ for $y \ge h$, so that the integrand vanishes for $y \ge h$
- [Ramification of totally ramified Z_p-extensions](../ramification-of-totally-ramified-z-p-extensions.md), for the growth of the jumps of the upper-numbering filtration of $\operatorname{Gal}(K_\infty/K)$ by $e$ for large index (Brinon–Conrad, Lemma 13.1.6), which gives $N$ with $y_N > h$
- [Bound for the upper-numbering integral of a totally ramified Z_p-extension through its jumps](differents-along-a-z-p-tower-proof/integral-bound-through-the-jumps.md), for $\int_{-1}^{h} \frac{dy}{\# \operatorname{Gal}(K_n/K)^y} \le p^{-n} \sum_{m=0}^{N} (y_m - y_{m-1}) p^m$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Definitions 1.2.5 and 1.3.1, p. 7; Example 13.1.1,
  pp. 198–199 ("assume that $\psi(I_K)$ is infinite"; "Thus, $\mathrm{Gal}(K_\infty/K) = \psi(G_K)$ is an open
  subgroup of $\mathbf{Z}_p^\times$"; "There is a natural rising tower of finite subextensions $\{K_n\}$ over $K$
  corresponding to $\ker(\psi \bmod p^n)$"; "In other words, $K_\infty/K_{n_0}$ is a totally ramified
  $\mathbf{Z}_p$-extension with layers $K_n/K_{n_0}$ for $n \geqslant n_0$"); the setting, p. 199 ("Let
  $\{K_n\}_{n \geqslant 0}$ be any increasing sequence of finite Galois extensions of $K$ inside of $\overline{K}$";
  "Assume there exists $n_0 \geqslant 0$ so that for $n \geqslant n_0$, $K_n/K_{n_0}$ is totally ramified with
  $\mathrm{Gal}(K_n/K_{n_0}) \simeq \mathbf{Z}/p^{n-n_0}\mathbf{Z}$"; "We allow anything to happen in the layer
  $K_{n_0}/K$"; "In the motivating example where $K_\infty$ corresponds to the kernel of an infinitely ramified
  character $\psi$ of $G_K$"); Example 13.1.4, p. 199; p. 200 ("The results we are after (Lemma 13.1.7, Lemma
  13.1.10, Proposition 13.1.9, and Proposition 13.1.10) are insensitive to replacing $K$ with any fixed $K_m$");
  Example 13.1.5, p. 200, and Lemma 13.1.6, p. 201 (the jumps $y_m$); the normalization $v(p) = 1$, p. 201;
  Lemma 13.1.8, p. 203; (13.1.1), p. 204; Lemma 13.1.10, p. 204 ("Let $L$ be a finite Galois extension of $K$, and
  define $L_n = LK_n$ for $n \geqslant 0$. The sequence $\{p^n v(\mathfrak{D}_{L_n/K_n})\}_{n \geqslant 0}$ is
  bounded."), with its proof, pp. 204–205.
