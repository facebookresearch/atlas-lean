# Base change of a tower that is a Z_p-extension above a finite layer

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, and $\bar K$ an algebraic closure of $K$. Let $(K_n)_{n \ge 0}$ be an increasing sequence of finite Galois extensions of $K$ in $\bar K$ such that, for some $n_0 \ge 0$ and all $n \ge n_0$, $K_n/K_{n_0}$ is totally ramified with $\operatorname{Gal}(K_n/K_{n_0}) \cong \mathbb{Z}/p^{n-n_0}\mathbb{Z}$, and let $K_\infty = \bigcup_n K_n$. Let $L$ be a finite extension of $K$ in $\bar K$, $L_n = K_nL$ for $n \ge 0$, $L_\infty = K_\infty L$ and $F = L \cap K_\infty$. Then there is $n_L \ge 0$ such that $F \subseteq K_n$ for all $n \ge n_L$, and:

1. $L$ is [linearly disjoint](../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md) over $F$ from $K_\infty$ and from $K_n$ for every $n \ge n_L$, so that $L_\infty = K_\infty \otimes_F L$ and $L_n = K_n \otimes_F L$ for $n \ge n_L$;
2. restriction is an isomorphism $\operatorname{Gal}(L_\infty/L) \to \operatorname{Gal}(K_\infty/F)$, whose image is open in $\operatorname{Gal}(K_\infty/K)$, and, for $n \ge n_L$, an isomorphism $\operatorname{Gal}(L_n/L) \to \operatorname{Gal}(K_n/F)$;
3. with $n_0(L) = \max(n_L, n_0)$,

    $$L_n = K_n \otimes_F L = K_n \otimes_{K_{n_0(L)}} \bigl(K_{n_0(L)} \otimes_F L\bigr) = K_n \otimes_{K_{n_0(L)}} L_{n_0(L)}$$

    for $n \ge n_0(L)$, so that each layer $L_n/K_n$ with $n \ge n_0(L)$ is obtained from $L_{n_0(L)}/K_{n_0(L)}$ by scalar extension to $K_n$.

## Depends on

- [Linearly disjoint field extensions](../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md), for linear disjointness over $F$

## Proof depends on

- [Linear disjointness from a Galois extension](../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/of-inf-eq-bot-of-is-galois.md), for clause 1, applied over $F$ to $A = K_\infty$ and to $A = K_n$ ($n \ge n_L$), Galois over $F$ as $K_\infty$ and $K_n$ are Galois over $K$, and to $B = L$, with $A \cap B = F$
- [Restriction to a finite Galois factor of a compositum, as an isomorphism](../../../../../../../../FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/restrict-restrict-alg-equiv-map-mul-equi.md), for $\operatorname{Gal}(L_n/L) \cong \operatorname{Gal}(K_n/F)$ in clause 2, applied over $F$ to $K_n$ and $L$ inside $L_n$, and, through the layers $K_n$, for $\operatorname{Gal}(L_\infty/L) \cong \operatorname{Gal}(K_\infty/F)$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Definitions 1.2.5 and 1.3.1, p. 7; §13.1, the setting,
  p. 199 ("Let $\{K_n\}_{n \geqslant 0}$ be any increasing sequence of finite Galois extensions of $K$ inside of
  $\overline{K}$, and define $K_\infty = \cup K_n$"; "Assume there exists $n_0 \geqslant 0$ so that for $n \geqslant n_0$,
  $K_n/K_{n_0}$ is totally ramified with $\mathrm{Gal}(K_n/K_{n_0}) \simeq \mathbf{Z}/p^{n-n_0}\mathbf{Z}$"); Example 13.1.4,
  pp. 199–200 ("Given any such tower $\{K_n\}$ over $K$, we can naturally make one over any finite extension $L/K$
  inside of $\overline{K}$ by defining $L_n = K_nL$. The union $L_\infty$ of this tower is $K_\infty L$"; "Let
  $F = L \cap K_\infty$, so there is an $n_L$ such that $F$ is contained in $K_n$ when $n \geqslant n_L$. Hence, $L$ is
  linearly disjoint over $F$ from $K_\infty$ and $K_n$ for $n \geqslant n_L$. In particular, $L_\infty = K_\infty \otimes_F L$
  and $L_n = K_n \otimes_F L$ for $n \geqslant n_L$. Therefore, $\mathrm{Gal}(L_\infty/L) = \mathrm{Gal}(K_\infty/F)$ is open
  in $\Gamma$"; "and $\mathrm{Gal}(L_n/L) = \mathrm{Gal}(K_n/F)$ for $n \geqslant n_L$"; p. 200, "$L_n = K_n \otimes_F L =
  K_n \otimes_{K_{n_0(L)}} (K_{n_0(L)} \otimes_F L) = K_n \otimes_{K_{n_0(L)}} L_{n_0(L)}$ for $n \geqslant n_0(L)$, so each
  layer $L_n/K_n$ is obtained from the single layer $L_{n_0(L)}/K_{n_0(L)}$ via scalar extension to $K_n$ (for
  $n \geqslant n_0(L)$)", with $n_0(L) := \max(n_L, n_0)$ from p. 199).
