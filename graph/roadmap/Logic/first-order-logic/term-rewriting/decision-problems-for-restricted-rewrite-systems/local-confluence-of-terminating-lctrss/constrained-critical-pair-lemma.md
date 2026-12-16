# Constrained critical pair lemma

Let $\mathcal R$ be a [logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md). The page assumes that every rule $\ell \to r\ [\varphi]$ of $\mathcal R$ satisfies $\mathrm{Var}(r) \subseteq \mathrm{Var}(\ell) \cup \mathrm{Var}(\varphi)$. Let $s$, $t$ and $u$ be terms with $t \leftarrow_{\mathcal R} s \to_{\mathcal R} u$. Then

- $t$ and $u$ are [joinable](../../confluence-of-a-relation.md): $t \to_{\mathcal R}^* v \leftarrow_{\mathcal R}^* u$ for some term $v$; or
- there are a [constrained critical pair](constrained-critical-pairs.md) $\ell' \approx r'\ [\psi]$ of $\mathcal R$, a context $C$ and a substitution $\tau$ that maps every variable of $\psi$ to a value with $[\![ \psi\tau ]\!] = \top$, such that $t = C[\ell'\tau]$ and $u = C[r'\tau]$, or $t = C[r'\tau]$ and $u = C[\ell'\tau]$.

## Remarks

The source states the lemma as its Lemma 20 (p. 30:7), with two alternatives in its conclusion, $t \downarrow_{\mathcal R} u$ and $t \leftrightarrow_{\mathsf{CP}(\mathcal R)} u$. In its rewriting with a set $\mathcal E$ of constrained equations, a rule step $s \to_{\ell \approx r\ [\varphi]} t$ has $s = C[\ell\sigma]$ and $t = C[r\sigma]$ for a context $C$ and a substitution $\sigma$ that respects $\varphi$; $\to_{\mathsf{rule}, \mathcal E}$ denotes the union of the relations $\to_\alpha$ for $\alpha \in \mathcal E$, and $\to_{\mathcal E}$ denotes $\to_{\mathsf{calc}} \cup \to_{\mathsf{rule}, \mathcal E}$ (Definition 1, p. 30:3). A substitution $\sigma$ respects a constraint $\varphi$ when $\varphi\sigma$ is valid and $\sigma$ maps every variable of $\varphi$ to a value (p. 30:2). Unlike its reference [13], and because it also rewrites with equations, the source does not require that a rule step with $\ell \approx r\ [\varphi]$ and $\sigma$ map every logical variable of the rule to a value, in particular the variables of $\mathcal{V}\mathsf{ar}(r) \setminus (\mathcal{V}\mathsf{ar}(\ell) \cup \mathcal{V}\mathsf{ar}(\varphi))$ (p. 30:3). The page reads $t \leftrightarrow_{\mathsf{CP}(\mathcal R)} u$ as a rule step with a constrained critical pair in either direction, as in the overlap case of the printed proof, which ends with $\ell_2\sigma_2[r_1\sigma_1]_p = (\ell_2\gamma[r_1\gamma]_p)\tau \leftrightarrow_{\mathsf{CP}(\mathcal R)} (r_2\gamma)\tau = r_2\sigma_2$ (p. 30:8), and adds the assumption on the variables of the rules.

## Depends on

- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Confluence of a relation](../../confluence-of-a-relation.md)
- [Term rewriting systems](../../../automated-deduction/term-rewriting-systems.md)

## Proof depends on

- [Unification of ranked terms through the curried encoding](../../../first-order-unification/unification-of-ranked-terms-through-the-curried-encoding.md)

## Sources

- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 2, pp. 30:2–30:3 (respecting substitutions, Definition 1), and Section 4, Lemma 20 and its proof, pp. 30:7–30:8.
