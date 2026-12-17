# An element of trace one with denominator bounded by the different

Let $A$ and $B$ be
discrete valuation rings with fraction fields $K$ and $L$, where $L/K$ is a finite separable
extension, $B$ is the integral closure of $A$ in $L$, and $B$ is torsion-free as an $A$-module.
Let $e$ be the ramification index of $\mathfrak{m}_B$ over $A$, and suppose that the different
ideal of $B$ over $A$ is $\mathfrak{m}_B^m$. Then there is $x \in L$ with
$\operatorname{Tr}_{L/K}(x) = 1$ and $x \in (\mathfrak{m}_A B)^{-r}$, where
$r = \lfloor m/e \rfloor$.

Fontaine–Ouyang, Corollary 1.79, is stated for a finite extension $L/K$ of $p$-adic fields with
ramification index $e$: if the different is $\mathfrak{m}_L^m$, then
$\operatorname{Tr}(\mathfrak{m}_L^n) = \mathfrak{m}_K^{\lfloor (m+n)/e \rfloor}$ for every integer
$n$. For the discrete valuation rings here, the trace ideal $\operatorname{Tr}_{L/K}(B)$ is
$\mathfrak{m}_A^r$ by `IsDiscreteValuationRing.map_trace_maximalIdeal_zpow` at $n = 0$, and $x$ is
obtained from it as in the proof of their Corollary 1.96.
