# The reduction sentence of an input of SHTP

For an input $\varepsilon$ of SHTP, the sentence $\varphi^\varepsilon_{\mathrm{red}}$ of two-variable logic with global percentage quantifiers encodes each variable by a unary predicate, each entry $u = 1$ by a sentence saying that its predicate has one element, each addition by a percentage quantifier comparing sizes, and each multiplication by a binary relation that links every element of one factor to as many elements of the product as the other factor has.

Let $\varepsilon$ be an input of [SHTP](../simpler-hilbert-s-tenth-problem.md), and use the names $u_i, v_i, w_i$, the symbols $A_u$, $\mathit{FHalf}^{[i]}$, $\mathit{SHalf}^{[i]}$ and the sentences $\varphi^\varepsilon_{\mathrm{var}}$, $\varphi_{u_i = 1}$, $\varphi^i_{\mathrm{halves}}$ and $\varphi^i_{\mathrm{parts}}(u_i, v_i, w_i)$ of [Well-prepared structures for an input of SHTP](well-prepared-structures.md). For each entry $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$, take a binary predicate symbol $\mathit{Mult}_i$, distinct from the other symbols. Define the following sentences of [two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md).

- For an entry $\varepsilon_i$ of the form $u_i + v_i = w_i$,

    $$
    \varphi^i_{\mathrm{add}}(u_i, v_i, w_i) := \exists^{=50\%} x\, \Big(A_{w_i}(x) \vee \big(\mathit{FHalf}^{[i]}(x) \wedge \neg A_{u_i}(x) \wedge \neg A_{v_i}(x)\big)\Big).
    $$

- For an entry $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$,

    $$
    \varphi^i_{\mathrm{link}}(u_i, w_i) := \forall y\, \big(A_{w_i}(y) \to \exists x\, \mathit{Mult}_i(x, y)\big) \wedge \forall x\, \forall y\, \big(\mathit{Mult}_i(x, y) \to (A_{u_i}(x) \wedge A_{w_i}(y))\big),
    $$

    $$
    \varphi^i_{\mathrm{count}}(u_i, v_i, w_i) := \forall x\, \Big(A_{u_i}(x) \to \exists^{=50\%} y\, \big([\mathit{SHalf}^{[i]}(y) \wedge \neg\mathit{Mult}_i(x, y)] \vee A_{v_i}(y)\big)\Big),
    $$

    $$
    \varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i) := \forall x\, \Big(A_{w_i}(x) \to \exists^{=50\%} y\, \big([\mathit{SHalf}^{[i]}(y) \wedge x \ne y] \vee \mathit{Mult}_i(y, x)\big)\Big),
    $$

    and $\varphi^i_{\mathrm{mult}}(u_i, v_i, w_i) := \varphi^i_{\mathrm{link}}(u_i, w_i) \wedge \varphi^i_{\mathrm{count}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i)$.

Then

$$
\varphi^\varepsilon_{\mathrm{red}} := \varphi^\varepsilon_{\mathrm{var}} \wedge \bigwedge_{i=1}^{|\varepsilon|} \varphi^{\varepsilon_i}_{\mathrm{entry}},
$$

where $\varphi^{\varepsilon_i}_{\mathrm{entry}}$ is $\varphi_{u_i = 1}$ if $\varepsilon_i$ is $u_i = 1$, is $\varphi^i_{\mathrm{halves}} \wedge \varphi^i_{\mathrm{parts}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{add}}(u_i, v_i, w_i)$ if $\varepsilon_i$ is $u_i + v_i = w_i$, and is $\varphi^i_{\mathrm{halves}} \wedge \varphi^i_{\mathrm{parts}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ if $\varepsilon_i$ is $u_i \cdot v_i = w_i$. Its only percentage quantifier is $\exists^{=50\%}$.

## Remarks

The source defines: "($\varphi^i_{\mathsf{add}}(u_i, v_i, w_i)$) $\exists^{=50\%} x \big(A_{w_i}(x) \vee (\mathrm{FHalf}^{[i]}(x) \wedge \neg A_{u_i}(x) \wedge \neg A_{v_i}(x))\big)$" (p. 36:7); "($\varphi^i_{\mathsf{link}}(u_i, w_i)$) $\forall y\, A_{w_i}(y) \to \exists x\, \mathrm{Mult}_i(x, y) \wedge \forall x \forall y\, \mathrm{Mult}_i(x, y) \to (A_{u_i}(x) \wedge A_{w_i}(y))$ ($\varphi^i_{\mathsf{count}}(u_i, v_i, w_i)$) $\forall x\, A_{u_i}(x) \to \exists^{=50\%} y \big([\mathrm{SHalf}^{[i]}(y) \wedge \neg\mathrm{Mult}_i(x, y)] \vee A_{v_i}(y)\big)$ ($\varphi^i_{\mathsf{bfunc}}(u_i, v_i, w_i)$) $\forall x\, A_{w_i}(x) \to \exists^{=50\%} y \big([\mathrm{SHalf}^{[i]}(y) \wedge x \neq y] \vee \mathrm{Mult}_i(y, x)\big)$", "($\varphi^i_{\mathsf{mult}}(u_i, v_i, w_i)$) $\varphi^i_{\mathrm{link}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{count}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i)$", and "Let $\varphi^\varepsilon_{\mathrm{red}}$ be $\varphi^\varepsilon_{\mathrm{var}}$ supplemented with a conjunction of formulae $\varphi^{\varepsilon_i}_{\mathrm{entry}}$, where $\varphi^{\varepsilon_i}_{\mathrm{entry}}$ is respectively: (i) $\varphi_{u_i=1}$ if $\varepsilon_i$ is equal to $u_i$=1, (ii) $\varphi^i_{\mathrm{halves}} \wedge \varphi^i_{\mathrm{parti}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{add}}(u_i, v_i, w_i)$ for $\varepsilon_i$ of the form $u_i + v_i = w_i$ and (iii) $\varphi^i_{\mathrm{halves}} \wedge \varphi^i_{\mathrm{parti}}(u_i, v_i, w_i) \wedge \varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ for $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$." (p. 36:8). The page reads the scopes of the quantifiers as the brackets on the page show; it writes $\varphi^i_{\mathrm{link}}(u_i, w_i)$ where the source's $\varphi^i_{\mathrm{mult}}$ writes $\varphi^i_{\mathrm{link}}(u_i, v_i, w_i)$, and adds that $\mathit{Mult}_i$ is a symbol distinct from the others.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](../simpler-hilbert-s-tenth-problem.md)
- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)
- [Two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, pp. 36:7–36:8.
