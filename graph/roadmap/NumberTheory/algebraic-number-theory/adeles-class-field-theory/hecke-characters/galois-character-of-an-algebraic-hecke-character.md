# The ℓ-adic Galois character of an algebraic Hecke character

Let $K$ be a number field with adele ring $\mathbb{A}_K$ and absolute Galois group $G_K$.
A continuous character $\chi \colon \mathbb{A}_K^\times/K^\times \to \mathbb{C}^\times$ is
**algebraic** if there are integers $b_s$, indexed by the embeddings $s \colon K \hookrightarrow \mathbb{C}$,
with

$$\chi(x) = \prod_{s:K\hookrightarrow\mathbb{C}} s(x)^{b_s}
\qquad \bigl(x \in (K_\infty^\times)^0\bigr).$$

Here $K_\infty = K \otimes_{\mathbb{Q}} \mathbb{R}$, the superscript $0$ denotes the identity
component, and $s$ acts by its $\mathbb{R}$-linear extension to $K_\infty$. The infinite idele
$x$ has finite components $1$.

For every algebraic $\chi$, prime $\ell$ and field isomorphism
$\iota \colon \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$, there is a **unique**
continuous character $r_{\ell,\iota}(\chi) \colon G_K \to \overline{\mathbb{Q}}_\ell^\times$
such that at every finite place $v \nmid \ell$,

$$\iota \circ \bigl(r_{\ell,\iota}(\chi)|_{W_{K_v}}\bigr)^{\mathrm{ab}}
\circ \mathrm{Art}_{K_v} = \chi_v.$$

Here $\chi_v$ is the restriction to ideles supported at $v$. Restrict the Galois character to
the local Weil group $W_{K_v}$ using a place above $v$ and take its induced character on the
abelianization. The local Artin isomorphism $\mathrm{Art}_{K_v} \colon K_v^\times \to W_{K_v}^{\mathrm{ab}}$
sends a uniformizer to geometric Frobenius. The equality is on all of $K_v^\times$, including
at places where $\chi_v$ is ramified.

## Depends on

- [Topological idele class group](../adeles-and-ideles/topological-idele-class-group.md)
- [Idele class characters](is-idele-class-char.md)
- [Infinite idele group](../adeles-and-ideles/infinite-idele-group.md), for the domain of the infinity type
- [Ideles supported at one place](local-unit.md), for the finite local components
- [Weil group of a p-adic field](../../galois-representations/weil-deligne-representations/weil-group-of-a-p-adic-field.md), including the normalization of the local Artin map

## Proof depends on

- [The global Artin map on the Galois group of the maximal abelian extension](../reciprocity-law/artin-map-on-the-maximal-abelian-extension.md), for the quotient by the closed kernel and compatibility with local reciprocity, in the geometric Frobenius convention
- [Chebotarev density theorem](../chebotarev-density-theorem.md), for uniqueness from the Frobenius values outside a finite set

## Sources

- T. Barnet-Lamb, T. Gee, D. Geraghty and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. 179 (2014), 501–609, [arXiv:1010.2561v2](https://arxiv.org/abs/1010.2561v2),
  Notation, pp. 8–9 (Artin normalization, algebraicity, existence and uniqueness of the character),
  and §A.2, pp. 84–85 (its description on ideles, with exponents $-a_s$ there in place of $b_s$).
