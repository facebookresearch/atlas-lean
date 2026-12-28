# Coset projections of the standard embedding

Let $H\le G$ be groups, let $\Sigma=H\backslash G$, and fix a right transversal $T=\{t_i:i\in I\}$ with $1\in I$ and $t_1=1$. Let $\rho:G\to S_\Sigma$ be the associated permutation representation, given by $\rho(g)(Hx)=Hxg$, where $S_\Sigma$ is the permutation group of $\Sigma$. Fix $\varphi$ given by [the standard wreath-product embedding](standard-wreath-product-embedding.md).

For $i\in I$, put $H^{t_i}=t_i^{-1}Ht_i$. For a group $A$, denote the coordinate projection homomorphism from the [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $A\wr\rho(H^{t_i})=A^\Sigma\rtimes\rho(H^{t_i})$ by

$$
\pi_{A,i}:A\wr\rho(H^{t_i})\longrightarrow A,
\qquad
\pi_{A,i}(f,\rho(r))=f(Ht_i),
\quad r\in H^{t_i},\ f\in A^\Sigma,
$$

and write $\pi_A=\pi_{A,1}$.

For every $i\in I$ and $r\in H^{t_i}$,

$$
\pi_{H,i}(\varphi(r))=t_i r t_i^{-1}.
$$

In particular,

$$
\pi_H\circ\varphi|_H=\operatorname{id}_H.
$$

For every group homomorphism $\alpha:A\to B$, the coordinate projections satisfy

$$
\pi_{B,i}\circ(\alpha\wr\rho(H^{t_i}))
=
\alpha\circ\pi_{A,i},
$$

where $\alpha\wr\rho(H^{t_i})$ sends $(f,\rho(r))$ to $(\alpha\circ f,\rho(r))$.

## Depends on

- [The standard wreath-product embedding](standard-wreath-product-embedding.md)
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)

## Proof depends on

None.

## Expansion

- Define the permutational wreath product $A\wr K=A^\Sigma\rtimes K$ for groups $A$, $K$ and an arbitrary right $K$-set $\Sigma$ (Ribes–Steinberg, §2.2).

## Sources

Source: L. Ribes and B. Steinberg, [*A wreath product approach to classical subgroup theorems*](https://ems.press/content/serial-article-files/44207), *L’Enseignement Mathématique* 56 (2010), 49–72, doi:10.4171/LEM/56-1-2, §2.3, Lemma 2.3.4(a)–(b); arXiv:0812.0027v2, pp. 5–6.
