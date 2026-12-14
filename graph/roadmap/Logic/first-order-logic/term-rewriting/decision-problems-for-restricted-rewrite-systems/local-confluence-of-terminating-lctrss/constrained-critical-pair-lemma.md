# Constrained critical pair lemma

Let $\mathcal R$ be a [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md). The page assumes that every rule $\ell \to r\ [\varphi]$ of $\mathcal R$ satisfies $\mathrm{Var}(r) \subseteq \mathrm{Var}(\ell) \cup \mathrm{Var}(\varphi)$. Let $s$, $t$ and $u$ be terms with $t \leftarrow_{\mathcal R} s \to_{\mathcal R} u$. Then

- $t$ and $u$ are [joinable](../../confluence-of-a-relation.md): $t \to_{\mathcal R}^* v \leftarrow_{\mathcal R}^* u$ for some term $v$; or
- there are a [constrained critical pair](constrained-critical-pairs.md) $\ell' \approx r'\ [\psi]$ of $\mathcal R$, a context $C$ and a substitution $\tau$ that maps every variable of $\psi$ to a value with $[\![ \psi\tau ]\!] = \top$, such that $t = C[\ell'\tau]$ and $u = C[r'\tau]$, or $t = C[r'\tau]$ and $u = C[\ell'\tau]$.

## Remarks

The source states: "**Lemma 20** (Constrained Critical Pair Lemma). *Let $\mathcal R$ be an LCTRS. If $t\ {}_{\mathcal R}{\leftarrow}\ s \to_{\mathcal R} u$ then $t \downarrow_{\mathcal R} u$ or $t \leftrightarrow_{\mathsf{CP}(\mathcal R)} u$.*" (p. 30:7). Its rewriting with a set $\mathcal E$ of constrained equations is: "A *rule step* $s \to_{\ell \approx r\ [\varphi]} t$ satisfies $s = C[\ell\sigma]$, $t = C[r\sigma]$, and $\sigma$ respects $\varphi$. We also write $\to_{\mathsf{rule}, \mathcal E}$ to refer to the relation $\{\to_\alpha\}_{\alpha \in \mathcal E}$, and denote $\to_{\mathsf{calc}} \cup \to_{\mathsf{rule}, \mathcal E}$ by $\to_{\mathcal E}$." (Definition 1, p. 30:3), where "a substitution $\sigma$ is said to respect a constraint $\varphi$ if $\varphi\sigma$ is valid and $\sigma(x) \in \mathcal{V}\mathsf{al}$ for all $x \in \mathcal{V}\mathsf{ar}(\varphi)$" (p. 30:2). It adds: "In contrast to [13] we also use equations for rewriting, so we do not require that a rule step using $\ell \approx r\ [\varphi]$ with substitution $\sigma$ satisfies $\sigma(x) \in \mathcal{V}\mathsf{al}$ for all logical variables of the rule, i.e., also for $x \in \mathcal{V}\mathsf{ar}(r) \setminus (\mathcal{V}\mathsf{ar}(\ell) \cup \mathcal{V}\mathsf{ar}(\varphi))$." (p. 30:3). The page reads $t \leftrightarrow_{\mathsf{CP}(\mathcal R)} u$ as a rule step with a constrained critical pair in either direction, as in the case of an overlap in the printed proof, "$\ell_2\sigma_2[r_1\sigma_1]_p = (\ell_2\gamma[r_1\gamma]_p)\tau \leftrightarrow_{\mathsf{CP}(\mathcal R)} (r_2\gamma)\tau = r_2\sigma_2$" (p. 30:8), and adds the assumption on the variables of the rules.

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [Term rewriting systems](../../../automated-deduction/term-rewriting-systems.md)

## Proof depends on

- [Unification of ranked terms through the curried encoding](../../../first-order-unification/unification-of-ranked-terms-through-the-curried-encoding.md)

## Sources

- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 2, pp. 30:2–30:3 (respecting substitutions, Definition 1), and Section 4, Lemma 20 and its proof, pp. 30:7–30:8.
