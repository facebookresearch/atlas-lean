# Constrained critical pairs of an LCTRS

Let $\mathcal R$ be a [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) over a many-sorted signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$, and let $\mathcal R_{ca}$ be its calculation rules $f(x_1, \ldots, x_n) \to y\ [y = f(x_1, \ldots, x_n)]$, $f \in \mathcal F_{th} \setminus \mathcal{V}\!al$. An *overlap* of $\mathcal R$ is a triple $\langle \ell_1 \to r_1\ [\varphi_1], p, \ell_2 \to r_2\ [\varphi_2] \rangle$ of two rules and a position $p$ such that:

- $\ell_1 \to r_1\ [\varphi_1]$ and $\ell_2 \to r_2\ [\varphi_2]$ are variants of rules of $\mathcal R \cup \mathcal R_{ca}$, obtained from them by renaming variables, that have no variable in common;
- $p$ is a position of $\ell_2$ at which a function symbol occurs, that is, $\ell_2|_p$ is not a variable ([positions and subterms](../../../automated-deduction/term-rewriting-systems.md));
- $\ell_1$ and $\ell_2|_p$ are unifiable, with a [most general unifier](../../../first-order-unification/is-mgu.md) $\sigma$ such that $\sigma(x)$ is a logical term, a term over $\mathcal F_{th}$ and variables, for every $x \in \mathrm{Var}(\varphi_1) \cup \mathrm{Var}(\varphi_2)$;
- the constraint $\varphi_1\sigma \wedge \varphi_2\sigma$ is satisfiable: $[\![ (\varphi_1\sigma \wedge \varphi_2\sigma)\gamma ]\!] = \top$ for some substitution $\gamma$ that maps each variable of $\varphi_1\sigma \wedge \varphi_2\sigma$ to a value;
- if $p = \epsilon$ is the root position, then the two rules are not variants of each other, or $\mathrm{Var}(r_1) \not\subseteq \mathrm{Var}(\ell_1)$.

Then

$$
\ell_2\sigma[r_1\sigma]_p \approx r_2\sigma\ [\varphi_1\sigma \wedge \varphi_2\sigma]
$$

is a *constrained critical pair* of $\mathcal R$: a pair of terms together with a constraint. The set of all constrained critical pairs of $\mathcal R$ is written $\mathrm{CP}(\mathcal R)$.

## Remarks

The source defines: "An *overlap* of an LCTRS $\mathcal R$ is a triple $\langle \ell_1 \to r_1\ [\varphi_1], p, \ell_2 \to r_2\ [\varphi_2] \rangle$ satisfying the following properties: $\ell_1 \to r_1\ [\varphi_1]$ and $\ell_2 \to r_2\ [\varphi_2]$ are variable-disjoint variants of rewrite rules in $\mathcal R \cup \mathcal R_{\mathsf{calc}}$, $p \in \mathcal{P}\mathsf{os}_{\mathcal F}(\ell_2)$, $\ell_1$ and $\ell_2|_p$ are unifiable with mgu $\sigma$ and $\sigma(x) \in \mathcal T(\mathcal F_{\mathrm{theory}}, \mathcal V)$ for all $x \in \mathcal{V}\mathsf{ar}(\varphi_1) \cup \mathcal{V}\mathsf{ar}(\varphi_2)$, $\varphi_1\sigma \wedge \varphi_2\sigma$ is satisfiable, and if $p = \epsilon$ then $\ell_1 \to r_1\ [\varphi_1]$ and $\ell_2 \to r_2\ [\varphi_2]$ are not variants, or $\mathcal{V}\mathsf{ar}(r_1) \not\subseteq \mathcal{V}\mathsf{ar}(\ell_1)$. In this case $\ell_2\sigma[r_1\sigma]_p \approx r_2\sigma\ [\varphi_1\sigma \wedge \varphi_2\sigma]$ is a *constrained critical pair*. The set of all constrained critical pairs of $\mathcal R$ is denoted by $\mathsf{CP}(\mathcal R)$." (Definition 18, p. 30:7). The source uses "satisfiable" without defining it; the page adds the reading above.

Schöpf, Mitterwallner and Middeldorp define constrained critical pairs with the condition "$\ell_1$ and $\ell_2|_p$ unify with mgu $\sigma$ such that $\sigma(x) \in \mathcal{V}\mathsf{al} \cup \mathcal V$ for all $x \in \mathcal{L}\mathcal{V}\mathsf{ar}(\rho_1) \cup \mathcal{L}\mathcal{V}\mathsf{ar}(\rho_2)$" and the constraint $[\varphi_1\sigma \wedge \varphi_2\sigma \wedge \psi\sigma]$, where "$\psi = \mathcal{E}\mathcal{C}_{\rho_1} \wedge \mathcal{E}\mathcal{C}_{\rho_2}$" and "Given a constrained rewrite rule $\rho$, we write $\mathcal{E}\mathcal{C}_\rho$ for $\bigwedge \{x = x \mid x \in \mathcal{E}\mathcal{V}\mathsf{ar}(\rho)\}$" (IJCAR 2024, Definition 2 and the paragraph before it, p. 303).

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Term rewriting systems](../../../automated-deduction/term-rewriting-systems.md)
- [Most general unifier](../../../first-order-unification/is-mgu.md)

## Proof depends on

None.

## Sources

- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 2, pp. 30:2–30:3 (terms, constraints and calculation rules), and Section 4, Definition 18, p. 30:7.
- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 4, Definition 2 and the paragraph before it, p. 303.
