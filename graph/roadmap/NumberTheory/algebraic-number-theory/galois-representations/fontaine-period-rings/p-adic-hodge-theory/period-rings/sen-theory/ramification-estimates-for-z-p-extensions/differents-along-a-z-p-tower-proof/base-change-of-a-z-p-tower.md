# Base change of a tower that is a Z_p-extension above a finite layer

Let $K$ be a $p$-adic field in the sense of Brinon and Conrad, a field of characteristic $0$ complete with respect to a fixed discrete valuation whose residue field is perfect of characteristic $p > 0$, and $\bar K$ an algebraic closure of $K$. Let $(K_n)_{n \ge 0}$ be an increasing sequence of finite Galois extensions of $K$ in $\bar K$ such that, for some $n_0 \ge 0$ and all $n \ge n_0$, $K_n/K_{n_0}$ is totally ramified with $\operatorname{Gal}(K_n/K_{n_0}) \cong \mathbb{Z}/p^{n-n_0}\mathbb{Z}$, and let $K_\infty = \bigcup_n K_n$. Let $L$ be a finite extension of $K$ in $\bar K$, $L_n = K_nL$ for $n \ge 0$, $L_\infty = K_\infty L$ and $F = L \cap K_\infty$. Then there is $n_L \ge 0$ such that $F \subseteq K_n$ for all $n \ge n_L$, and:

1. $L$ is [linearly disjoint](../../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md) over $F$ from $K_\infty$ and from $K_n$ for every $n \ge n_L$, so that $L_\infty = K_\infty \otimes_F L$ and $L_n = K_n \otimes_F L$ for $n \ge n_L$;
2. restriction is an isomorphism $\operatorname{Gal}(L_\infty/L) \to \operatorname{Gal}(K_\infty/F)$, whose image is open in $\operatorname{Gal}(K_\infty/K)$, and, for $n \ge n_L$, an isomorphism $\operatorname{Gal}(L_n/L) \to \operatorname{Gal}(K_n/F)$;
3. with $n_0(L) = \max(n_L, n_0)$,

    $$L_n = K_n \otimes_F L = K_n \otimes_{K_{n_0(L)}} \bigl(K_{n_0(L)} \otimes_F L\bigr) = K_n \otimes_{K_{n_0(L)}} L_{n_0(L)}$$

    for $n \ge n_0(L)$, so that each layer $L_n/K_n$ with $n \ge n_0(L)$ is obtained from $L_{n_0(L)}/K_{n_0(L)}$ by scalar extension to $K_n$.

## Depends on

- [Linearly disjoint field extensions](../../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/README.md), for linear disjointness over $F$

## Proof depends on

- [Linear disjointness from a Galois extension](../../../../../../../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/of-inf-eq-bot-of-is-galois.md), for clause 1, applied over $F$ to $A = K_\infty$ and to $A = K_n$ ($n \ge n_L$), Galois over $F$ as $K_\infty$ and $K_n$ are Galois over $K$, and to $B = L$, with $A \cap B = F$
- [Restriction to a finite Galois factor of a compositum, as an isomorphism](../../../../../../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/restrict-restrict-alg-equiv-map-mul-equi.md), for $\operatorname{Gal}(L_n/L) \cong \operatorname{Gal}(K_n/F)$ in clause 2, applied over $F$ to $K_n$ and $L$ inside $L_n$, and, through the layers $K_n$, for $\operatorname{Gal}(L_\infty/L) \cong \operatorname{Gal}(K_\infty/F)$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Definition 1.3.1, p. 7; §13.1, the setting,
  p. 199: an increasing sequence of finite Galois extensions $K_n$ of $K$ in $\overline{K}$ with union $K_\infty$,
  and some $n_0 \ge 0$ such that, for $n \ge n_0$, $K_n/K_{n_0}$ is totally ramified with Galois group
  $\mathbf{Z}/p^{n-n_0}\mathbf{Z}$; Example 13.1.4, pp. 199–200, which makes from such a tower one over a finite
  extension $L/K$ in $\overline{K}$ by $L_n = K_nL$, with union $K_\infty L$, takes $F = L \cap K_\infty$ and $n_L$
  with $F \subseteq K_n$ for $n \ge n_L$, and deduces that $L$ is linearly disjoint over $F$ from $K_\infty$ and from
  $K_n$ for $n \ge n_L$, so that $L_n = K_n \otimes_F L$, $\mathrm{Gal}(L_\infty/L) = \mathrm{Gal}(K_\infty/F)$ is open in
  $\Gamma$ and $\mathrm{Gal}(L_n/L) = \mathrm{Gal}(K_n/F)$ for $n \ge n_L$; and p. 200, where, with
  $n_0(L) = \max(n_L, n_0)$ from p. 199, each layer $L_n/K_n$ for $n \ge n_0(L)$ is shown to be the scalar extension to
  $K_n$ of the single layer $L_{n_0(L)}/K_{n_0(L)}$.
