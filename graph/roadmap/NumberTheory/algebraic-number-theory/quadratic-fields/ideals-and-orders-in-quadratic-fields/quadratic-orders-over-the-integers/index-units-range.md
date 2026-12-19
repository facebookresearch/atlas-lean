# The unit index of an order of an imaginary quadratic field

Let $K$ be an imaginary
quadratic field ($[K : \mathbb{Q}] = 2$, `NumberField.IsTotallyComplex K`), $O$ an order of $K$
(`NumberField.IsOrder`), $\iota : O \hookrightarrow \mathcal{O}_K$ the inclusion, and $U$ the
image of $O^\times$ in $\mathcal{O}_K^\times$ under $\iota$. Then the index
$[\mathcal{O}_K^\times : O^\times] = [\mathcal{O}_K^\times : U]$ is $1$, $2$ or $3$; it is
$1$ if $O = \mathcal{O}_K$, and if $O \neq \mathcal{O}_K$ then
$2\,[\mathcal{O}_K^\times : O^\times] = \#\mathcal{O}_K^\times$.

This index is the denominator in K. Conrad, *The conductor ideal of an order*, Theorem 5.3
(p. 16), $h(O) = h(\mathcal{O}_K)\,[(\mathcal{O}_K/\mathfrak{c})^\times :
(O/\mathfrak{c})^\times] / [\mathcal{O}_K^\times : O^\times]$; its Examples 5.4 (p. 16) and 5.5
(p. 17) use the values $4/2$ for $\mathbb{Z}[pi] \subseteq \mathbb{Z}[i]$ and $6/2$ for
$\mathbb{Z}[\sqrt{-3}] \subseteq \mathbb{Z}[\zeta_3]$. The values follow from Conrad,
*Dirichlet's unit theorem*, Example 2.2 (p. 2).
