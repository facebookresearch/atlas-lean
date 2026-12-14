# Well-prepared structures for an input of SHTP

For an input $\varepsilon$ of SHTP, a structure is well-prepared when each element carries at most one variable predicate, each entry $u = 1$ has exactly one element in its predicate, and, for each other entry, a layer splits the universe into two halves with the two variables of the right-hand side in one half and the variable of the left-hand side in the other.

Let $\varepsilon$ be an input of [SHTP](../simpler-hilbert-s-tenth-problem.md) with entries $\varepsilon_1, \dots, \varepsilon_{|\varepsilon|}$. Write an entry of the form $a = b + c$ as $u_i + v_i = w_i$ and an entry of the form $a = b \cdot c$ as $u_i \cdot v_i = w_i$, with $u_i = b$, $v_i = c$ and $w_i = a$. Take pairwise distinct unary predicate symbols $A_u$ for $u \in \mathrm{Var}(\varepsilon)$, and $\mathit{FHalf}^{[i]}$ and $\mathit{SHalf}^{[i]}$ for each $i$ such that $\varepsilon_i$ has three variables. Define the following sentences of [two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md):

- $\varphi^\varepsilon_{\mathrm{var}} := \forall x \bigwedge_{u \ne v \in \mathrm{Var}(\varepsilon)} \neg\big(A_u(x) \wedge A_v(x)\big)$;
- for an entry $\varepsilon_i$ of the form $u_i = 1$,

    $$
    \varphi_{u_i = 1} := \exists x\, A_{u_i}(x) \wedge \forall x\, \forall y\, \big((A_{u_i}(x) \wedge A_{u_i}(y)) \to x = y\big);
    $$

- for an entry $\varepsilon_i$ of the form $u_i + v_i = w_i$ or $u_i \cdot v_i = w_i$,

    $$
    \varphi^i_{\mathrm{halves}} := \forall x\, \big(\mathit{FHalf}^{[i]}(x) \leftrightarrow \neg\mathit{SHalf}^{[i]}(x)\big) \wedge \exists^{=50\%} x\, \mathit{FHalf}^{[i]}(x),
    $$

    $$
    \varphi^i_{\mathrm{parts}}(u_i, v_i, w_i) := \forall x\, \Big(\big[(A_{u_i}(x) \vee A_{v_i}(x)) \to \mathit{FHalf}^{[i]}(x)\big] \wedge \big[A_{w_i}(x) \to \mathit{SHalf}^{[i]}(x)\big]\Big).
    $$

A structure $\mathfrak M$ with a finite universe over a signature containing these symbols is *well-prepared* (for $\varepsilon$) if it satisfies $\varphi^\varepsilon_{\mathrm{var}}$ and, for each $1 \le i \le |\varepsilon|$, the sentence $\varphi_{u_i = 1}$ if $\varepsilon_i$ is $u_i = 1$, and the sentences $\varphi^i_{\mathrm{halves}}$ and $\varphi^i_{\mathrm{parts}}(u_i, v_i, w_i)$ otherwise.

## Remarks

The source defines: "($\varphi^\varepsilon_{\mathsf{var}}$) $\forall x \bigwedge_{u \neq v \in \mathrm{Var}(\varepsilon)} \neg(A_u(x) \wedge A_v(x))$.", "For an entry $\varepsilon_i$ of the form $u_i = 1$ we write: ($\varphi_{u_i=1}$) $\exists x\, A_{u_i}(x) \wedge \forall x \forall y\, (A_{u_i}(x) \wedge A_{u_i}(y)) \to x = y$", "The $i$-th layer is divided into halves with $\mathrm{FHalf}^{[i]}$ and $\mathrm{SHalf}^{[i]}$ predicates with: ($\varphi^i_{\mathsf{halves}}$) $\forall x \big(\mathrm{FHalf}^{[i]}(x) \leftrightarrow \neg\mathrm{SHalf}^{[i]}(x)\big) \wedge \exists^{=50\%} x\, \mathrm{FHalf}^{[i]}(x)$", "($\varphi^i_{\mathsf{parts}}(u_i, v_i, w_i)$) $\forall x \big([(A_{u_i}(x) \vee A_{v_i}(x)) \to \mathrm{FHalf}^{[i]}(x)] \wedge [A_{w_i}(x) \to \mathrm{SHalf}^{[i]}(x)]\big)$", and "Gathering the presented formulae, we call a structure $\mathcal M$ *well-prepared*, if it satisfies the conjunction of all previous formulae over $1 \le i \le |\varepsilon|$ and over all entries $\varepsilon_i$ from the system $\varepsilon$." (p. 36:7). It writes the entries with three variables as "$\varepsilon_i$ of the form $w_i = u_i + v_i$ or $w_i = u_i \cdot v_i$" (p. 36:7) and "of the form $u_i + v_i = w_i$" (p. 36:7), while Definition 2 writes "$u_i = v_i + w_i$" and "$u_i = v_i \cdot w_i$" (p. 36:6); the page names the variables of these entries as the encoding does. The source takes the predicates as given; the page adds that they are pairwise distinct symbols.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](../simpler-hilbert-s-tenth-problem.md)
- [Two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1, Definition 2, p. 36:6, and Section 3.1.2, pp. 36:6–36:7.
