# Solution group of a labelled hypergraph

Let $V$ and $E$ be finite sets of vertices and edges, respectively, with incidence multiplicities $A_{ve}$ in the nonnegative integers for every $(v,e)\in V\times E$. An edge $e$ is incident with $v$ when $A_{ve}>0$. Let $b:V\to\{0,1\}$ label the vertices. The solution group $\Gamma(V,E,A;b)$ has distinct generator symbols $J$ and $x_e$ for $e\in E$. Impose $J^2=x_e^2=1$ and $Jx_e=x_eJ$ for every $e\in E$, with $J^2=1$ also when $E$ is empty. Impose $x_ex_f=x_fx_e$ whenever distinct edges $e,f\in E$ are incident with a common vertex. For each $v\in V$, impose $\prod_{e\in E}x_e^{A_{ve}}=J^{b(v)}$. The product is taken in any fixed order on $E$ and is the identity if $E$ is empty. The factors of positive multiplicity commute, so the choice of order does not change the relation.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Slofstra, "Tsirelson's problem and an embedding theorem for groups arising from non-local games", Journal of the American Mathematical Society 33(1):1–56 (2020), doi:10.1090/jams/929; arXiv:1606.03140v3, Definition 2.1, pp. 9–10.
