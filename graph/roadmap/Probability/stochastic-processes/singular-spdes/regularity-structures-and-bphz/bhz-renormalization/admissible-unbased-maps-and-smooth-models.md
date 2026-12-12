# Admissible unbased maps and their smooth BHZ models

Let $R$ be a complete subcritical rule with the type split $L=L_-\sqcup L_+$ of (6.1): $L_+$ consists of the positive-degree types and $R(l)=\{()\}$ for $l\in L_-$. For $t\in L_+$ let $K_t$ satisfy Hairer's kernel assumptions of order $|t|_{\mathfrak s}$. Write $X^k\tau$ for adding $k$ to the polynomial decoration at the root, $\mathcal I_k^t$ for the planted symbol, and $\Xi_l^{k,\ell}=\mathcal I_k^l(X^\ell)$ with $\Xi_l=\Xi_l^{0,0}$. Assume that every noise symbol $\Xi_l$, $l\in L_-$, belongs to the tree basis of the model space (in particular some $R(t)$ admits the singleton $(l,0)$); completeness of $R$ does not imply this. For a linear map $\boldsymbol\Pi:\mathcal T^{\mathrm{ex}}\to C^\infty(\mathbb R^d)$ set $\xi_l=\boldsymbol\Pi\Xi_l$. The map is admissible when, for the symbols in its domain,

$$
\begin{aligned}
\boldsymbol\Pi\mathbf1&=1,&\boldsymbol\Pi(X^k\tau)&=x^k\boldsymbol\Pi\tau,\\
\boldsymbol\Pi\mathcal I_k^t(\tau)&=D^k K_t*\boldsymbol\Pi\tau\quad(t\in L_+),&
\boldsymbol\Pi\Xi_l^{k,\ell}&=D^k(x^\ell\xi_l)\quad(l\in L_-),
\end{aligned}
$$

where $x^k(y)=y^k$ and convolution is distributional. These identities concern the unbased map, not the model map based at $z$.

For each $z\in\mathbb R^d$ let $g_z^+(\boldsymbol\Pi)$ be the character of the hatted positive algebra specified on generators by $g_z^+(\boldsymbol\Pi)(X_i)=(\boldsymbol\Pi X_i)(z)$, by $g_z^+(\boldsymbol\Pi)(\widehat J_k^t(\tau))=(D^kK_t*\boldsymbol\Pi\tau)(z)$ for $t\in L_+$, and by zero on the planted generators of types in $L_-$. Put $f_z=g_z^+(\boldsymbol\Pi)\widetilde A_+^{\mathrm{ex}}$. With $A_+^{\mathrm{ex}}$ the ordinary positive antipode, the associated pair $Z^{\mathrm{ex}}(\boldsymbol\Pi)$ is given by

$$
\begin{aligned}
\Pi_z&=(\boldsymbol\Pi\otimes f_z)\Delta_+^{\mathrm{ex}},\\
\gamma_{z\bar z}&=((f_z\circ A_+^{\mathrm{ex}})\otimes f_{\bar z})\Delta_+^{\mathrm{ex}},&
\Gamma_{z\bar z}&=(\mathrm{id}\otimes\gamma_{z\bar z})\Delta_+^{\mathrm{ex}}.
\end{aligned}
$$

Here $\gamma_{z\bar z}$ is a character on the positive Hopf algebra. Write $\mathscr M^{\mathrm{ex}}_\infty$ for the pairs of this form with an admissible $\boldsymbol\Pi$ that are smooth models: the re-expansion maps satisfy the Chen and realization identities, each $\Pi_z$ is a continuous linear map into $C^\infty(\mathbb R^d)$, and the pointwise and re-expansion bounds are those of (6.11) for the $|\cdot|_+$ grading. Write $\mathscr M^{\mathrm{ex}}_0$ for their completion in the model pseudometrics (6.17).

## Depends on

- [Completeness of a decorated-tree rule under negative extraction](complete-decorated-tree-rules.md)

- [The extended regularity structure of a complete rule](regularity-structure-of-a-complete-rule.md)
- [The positive twisted antipode and negative extraction](positive-twisted-antipode-and-negative-extraction.md)

## Background

- [Models and admissible models for a regularity structure](../admissible-models-for-a-regularity-structure.md)

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, (6.1), Definitions 6.7–6.9 and 6.14, (6.11)–(6.14) and (6.17), pp. 1124–1125, 1129–1133, [published article](https://doi.org/10.1007/s00222-018-0841-x).
- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Assumption 5.1, [published article](https://doi.org/10.1007/s00222-014-0505-4).
