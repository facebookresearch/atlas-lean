# The marked and unmarked exponential calculi agree on sequents with an exponential context

Let $\Gamma$ and $\Pi$ be sequences of types and $A$ a type, none of which contains $!$, and let $!\Gamma$ be the sequence of the types $!E$ for $E$ in $\Gamma$. Then

$$
\mathbf{EL}_{mk} \vdash\ !\Gamma, \Pi \to A \iff \mathbf{EL}^- \vdash\ !\Gamma, \Pi \to A,
$$

where $\mathbf{EL}^-$ is the product-free Lambek calculus with the exponential $!$ under Lambek's restriction and $\mathbf{EL}_{mk}$ is its variant with marked types.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define the calculus $\mathbf{EL}_{mk}$ as the sequent calculus on marked sequents $\Pi\to A$, where $\Pi$ is a sequence of types $B^{(m)}$ with marking bit $m\in\{0,1\}$, with axioms $p^{(0)}\to p$ for variables $p$, the rules $(\to/)$ and $(\to\backslash)$ requiring the remaining antecedent to contain an unmarked type, the left rules $(/\to)$ and $(\backslash\to)$ that keep the mark of the principal type, the rule $(!\to)$ from $\Delta_1,A^{(m)},\Delta_2\to B$ to $\Delta_1,(!A)^{(1)},\Delta_2\to B$ when $\Delta_1,\Delta_2$ contains an unmarked type, the rule $(\to!)$ from $!\Gamma,\Delta\to A$ to $!\Gamma,!\Delta\to!A$, weakening introducing $(!A)^{(1)}$, contraction giving $(!A)^{(\min\{m_1,m_2\})}$, and the two permutations of $!$-types; a sequent is derivable when it arises by forgetting the marks of a derivable marked sequent (Kanovich, Kuznetsov and Scedrov, 2020, Section 6).
- Define the calculus $\mathbf{EL}^-$ as the sequent calculus for sequents $\Pi\to A$ of Lambek types built from variables by $\backslash$, $/$ and $!$, with axioms $A\to A$ and the rules $(\to\backslash)$ and $(\to/)$, each requiring the remaining antecedent $\Pi$ to contain a non-bang-formula (a type not of the form $!B$), the left rules $(\backslash\to)$ and $(/\to)$, the rule $(!\to)$ from $\Delta_1,A,\Delta_2\to B$ to $\Delta_1,!A,\Delta_2\to B$ when $\Delta_1,\Delta_2$ contains a non-bang-formula, weakening and contraction for $!$-types, and the permutations $(\mathrm{perm}_1)$, $(\mathrm{perm}_2)$ moving a $!$-type past an adjacent type; it has no $(\to!)$ rule and no cut rule (Kanovich, Kuznetsov and Scedrov, 2020, Section 3).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities", *Journal of Logic and Computation* 30(1):239–256, 2020, <https://doi.org/10.1093/logcom/exaa010>; numbers from arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>: Section 3 (the calculus $\mathbf{EL}^-$) and Section 6 (the calculus $\mathbf{EL}_{mk}$, and Lemma 6.1 with its proof).
