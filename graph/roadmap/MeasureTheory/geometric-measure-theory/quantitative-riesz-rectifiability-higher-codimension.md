# Quantitative higher-codimension rectifiability from Riesz transforms, as a statement

Fix integers $d\geq4$, $2\leq n\leq d-2$, a real $C_{\rm AD}\geq1$, and a nonnegative $C_R$. This is the statement that there exist $\theta>0$ and $M\geq0$, depending only on these parameters, with the following property. Take any regular measure $\mu$ on Euclidean $\mathbb R^d$ with $r^n/C_{\rm AD}\leq\mu(B(x,r))\leq C_{\rm AD}r^n$ for all $x\in\operatorname{supp}\mu$ and $0<r\leq\operatorname{diam}(\operatorname{supp}\mu)$ (allowing infinite diameter). Suppose for every $\epsilon>0$, the hard truncation $T_\epsilon f(x)=\int_{|x-y|>\epsilon} f(y)(x-y)/|x-y|^{n+1}\,d\mu(y)$ sends real $L^2(\mu)$ into vector-valued $L^2(\mu)$ with norm at most $C_R$. For every such $x,r$ some $M$-Lipschitz $g:B_{\mathbb R^n}(0,r)\to\mathbb R^d$ has $\mu(B(x,r)\cap g(B(0,r)))\geq\theta r^n$. All balls used here are open.

David and Semmes asked whether an $n$-dimensional Ahlfors–David regular measure $\mu$ is uniformly $n$-rectifiable if and only if the $n$-dimensional Riesz transform is bounded in $L^2(\mu)$. Mas and Tolsa (2014) recorded this as Question 1.2, "which is still open", and noted that the "only if" implication was already known from the work of David and Semmes. A proof of the statement here has been claimed in an OpenAI preprint, "Riesz transforms and uniform rectifiability in higher codimension" (24 September 2026).

## Depends on

- [Ahlfors Regular](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/ahlfors-regular.md)
- [Truncated Riesz Transform](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/truncated-riesz-transform.md)
- [Has Big Pieces Of Lipschitz Images](../../Analysis/harmonic-analysis/higher-dimensional-riesz-transforms-and-uniform/has-big-pieces-of-lipschitz-images.md)

## Expansion

The [Riesz variation criterion](riesz-variation-characterizes-uniform-rectifiability.md) gives uniform rectifiability from an $L^2(\mu)$ bound on variation across hard truncation scales. The target instead assumes a uniform $L^2(\mu)$ bound on the individual hard truncations. The remaining step is to derive the big-pieces estimate from that hypothesis with $\theta$ and $M$ depending only on $d,n,C_{\rm AD},C_R$.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.RieszRectifiability.quantitative_higher_codimension_riesz_rectifiability` in the challenge file [lean/ComparatorChallenges/RieszQuantitative.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RieszQuantitative.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RieszQuantitative.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/081.md)
- A. Mas and X. Tolsa, *Variation for the Riesz transform and uniform rectifiability*, Journal of the European Mathematical Society 16 (2014), 2267–2321, <https://doi.org/10.4171/jems/487>: Section 1, Question 1.2; read in the publisher's copy, <https://ems.press/content/serial-article-files/31998>.
- OpenAI, *Riesz transforms and uniform rectifiability in higher codimension* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Riesz-transforms-and-uniform-rectifiability-in-higher-codimension-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
