# Weakly orthogonal LCTRS

Let $\mathcal R$ be a [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md) over a many-sorted signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$ and variable set $\mathcal V$, with value set $\mathcal{V}\!al$ and calculation rules $\mathcal R_{ca}$.

A term $t$ is *linear* if every variable occurs at most once in $t$. The LCTRS $\mathcal R$ is *left-linear* if the left-hand side $\ell$ of every rule $\ell \to r\ [\varphi]$ in $\mathcal R$ is linear.

For a constrained rewrite rule $\rho : \ell \to r\ [\varphi]$, write $\mathcal{L}\mathcal{V}\mathsf{ar}(\rho) = \mathrm{Var}(\varphi) \cup (\mathrm{Var}(r) \setminus \mathrm{Var}(\ell))$ for its logical variables, $\mathcal{E}\mathcal{V}\mathsf{ar}(\rho) = \mathrm{Var}(r) \setminus (\mathrm{Var}(\ell) \cup \mathrm{Var}(\varphi))$ for its extra variables, and $\mathcal{E}\mathcal{C}_\rho = \bigwedge \{x = x \mid x \in \mathcal{E}\mathcal{V}\mathsf{ar}(\rho)\}$ for the conjunction of the equations $x = x$ (at the theory sort of $x$) over all $x \in \mathcal{E}\mathcal{V}\mathsf{ar}(\rho)$, omitted when $\mathcal{E}\mathcal{V}\mathsf{ar}(\rho)$ is empty.

An *overlap* of $\mathcal R$ is a triple $\langle \rho_1, p, \rho_2 \rangle$ of two rules $\rho_1 : \ell_1 \to r_1\ [\varphi_1]$ and $\rho_2 : \ell_2 \to r_2\ [\varphi_2]$ and a position $p$ such that:

1. $\rho_1$ and $\rho_2$ are variable-disjoint variants of rules in $\mathcal R \cup \mathcal R_{ca}$;
2. $p$ is a non-variable position of $\ell_2$ ([positions and subterms](../../../automated-deduction/term-rewriting-systems.md));
3. $\ell_1$ and $\ell_2|_p$ are unifiable, with a [most general unifier](../../../first-order-unification/is-mgu.md) $\sigma$ such that $\sigma(x) \in \mathcal{V}\!al \cup \mathcal V$ for every $x \in \mathcal{L}\mathcal{V}\mathsf{ar}(\rho_1) \cup \mathcal{L}\mathcal{V}\mathsf{ar}(\rho_2)$;
4. the constraint $\varphi_1\sigma \wedge \varphi_2\sigma$ is satisfiable: $[\![(\varphi_1\sigma \wedge \varphi_2\sigma)\gamma]\!] = \top$ for some substitution $\gamma$ mapping every variable of $\varphi_1\sigma \wedge \varphi_2\sigma$ to a value;
5. if $p = \epsilon$ is the root position, then $\rho_1$ and $\rho_2$ are not variants of each other, or $\mathrm{Var}(r_1) \not\subseteq \mathrm{Var}(\ell_1)$.

The *constrained critical pair* obtained from $\langle \rho_1, p, \rho_2 \rangle$ is

$$
\ell_2\sigma[r_1\sigma]_p \approx r_2\sigma\ [\varphi_1\sigma \wedge \varphi_2\sigma \wedge \psi\sigma] ,
$$

where $\psi = \mathcal{E}\mathcal{C}_{\rho_1} \wedge \mathcal{E}\mathcal{C}_{\rho_2}$ (omitted from the constraint when empty). The set of all such constrained critical pairs of $\mathcal R$ is written $\mathrm{CCP}(\mathcal R)$.

A substitution $\sigma$ *respects* a constraint $\varphi$ if $\sigma(x) \in \mathcal{V}\!al$ for every $x \in \mathrm{Var}(\varphi)$ and $[\![\varphi\sigma]\!] = \top$. A constrained critical pair $s \approx t\ [\varphi]$ is *trivial* if $s\sigma = t\sigma$ for every substitution $\sigma$ that respects $\varphi$. The LCTRS $\mathcal R$ is *weakly orthogonal* if $\mathcal R$ is left-linear and every constrained critical pair in $\mathrm{CCP}(\mathcal R)$ is trivial.

## Remarks

The definition follows Schöpf and Middeldorp (CADE 2023, Section 2, pp. 475–476, and Section 3, Definitions 2 and 4, pp. 477 and 479), who use the corrected triviality condition from Kop and Nishida's updated authors' copy of FroCoS 2013 (CADE 2023, p. 479, footnote 2; Kop and Nishida, authors' copy, Rectifications on the unnumbered title page and Section 6.1, Definition 2, p. 15). In Kop and Nishida's Definitions 1 and 2 (pp. 14–15), critical pairs are formed between two rules of $\mathcal R$ and between a rule of $\mathcal R$ and a calculation rule (not between two calculation rules), and the extra-variable equations $\psi$ are omitted. Schöpf, Mitterwallner and Middeldorp keep the same definition of $\mathrm{CCP}(\mathcal R)$ and triviality (IJCAR 2024, Section 4, Definition 2, p. 303), while weakening left-linearity to require only that non-logical variables in left-hand sides occur at most once (Section 2, p. 299, and Section 4, p. 305). Compare [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md), which states Winkler and Middeldorp's definition of $\mathrm{CP}(\mathcal R)$ (FSCD 2018, Definition 18, p. 30:7).

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Term rewriting systems](../../../automated-deduction/term-rewriting-systems.md)
- [Most general unifier](../../../first-order-unification/is-mgu.md)

## Proof depends on

None.

## Sources

- J. Schöpf and A. Middeldorp, "Confluence Criteria for Logically Constrained Rewrite Systems", in B. Pientka and C. Tinelli (eds.), *Automated Deduction – CADE 29*, Lecture Notes in Artificial Intelligence 14132, Springer, 2023, pp. 474–490, [doi:10.1007/978-3-031-38499-8_27](https://doi.org/10.1007/978-3-031-38499-8_27); read in the publisher's open-access PDF, whose page numbers are used: Section 2, pp. 475–476 (linearity, logical and extra variables, respecting substitutions), and Section 3, Definition 2, p. 477, and Definition 4, p. 479.
- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 2, p. 299, and Section 4, Definition 2, p. 303, and p. 305.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Rectifications (cover page) and Section 6.1, Definitions 1 and 2, pp. 14–15.
- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 4, Definition 18, p. 30:7.
