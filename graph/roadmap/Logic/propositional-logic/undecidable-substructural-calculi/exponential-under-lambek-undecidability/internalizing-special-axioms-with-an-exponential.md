# Internalizing special non-logical axioms with the exponential under Lambek's restriction

Let $\mathcal A$ be a finite set of special non-logical axioms. Let $\Gamma_{\mathcal A}$ be a sequence listing, in any order, the types $(r / q) / p$ for the axioms $p, q \to r$ in $\mathcal A$ and $r / (p / q)$ for the axioms $p / q \to r$ in $\mathcal A$, and let $!\Gamma_{\mathcal A}$ be the sequence of the types $!E$ for $E$ in $\Gamma_{\mathcal A}$. For every sequent $\Pi \to B$ whose types are built from primitive types by $/$ alone, with $\Pi$ nonempty,

$$
\mathbf L_/ + \mathcal A \vdash \Pi \to B \iff \mathbf{EL}^-_/ \vdash\ !\Gamma_{\mathcal A}, \Pi \to B,
$$

where $\mathbf{EL}^-_/$ is the right-division fragment of the calculus $\mathbf{EL}^-$, the product-free Lambek calculus with the exponential $!$ under Lambek's restriction, and $\mathbf L_/ + \mathcal A$ is [the Lambek calculus with special non-logical axioms](lambek-calculus-with-special-non-logical-axioms.md).

## Depends on

- [The Lambek calculus with special non-logical axioms](lambek-calculus-with-special-non-logical-axioms.md)

## Proof depends on

None.

## Expansion

- Define the calculus $\mathbf{EL}^-$ as the sequent calculus for sequents $\Pi\to A$ of Lambek types built from variables by $\backslash$, $/$ and $!$, with axioms $A\to A$ and the rules $(\to\backslash)$ and $(\to/)$, each requiring the remaining antecedent $\Pi$ to contain a non-bang-formula (a type not of the form $!B$), the left rules $(\backslash\to)$ and $(/\to)$, the rule $(!\to)$ from $\Delta_1,A,\Delta_2\to B$ to $\Delta_1,!A,\Delta_2\to B$ when $\Delta_1,\Delta_2$ contains a non-bang-formula, weakening and contraction for $!$-types, and the permutations $(\mathrm{perm}_1)$, $(\mathrm{perm}_2)$ moving a $!$-type past an adjacent type; it has no $(\to!)$ rule and no cut rule (Kanovich, Kuznetsov and Scedrov, 2020, Section 3).
- Define the right-division fragment $\mathbf{EL}^-_/$ as the restriction of $\mathbf{EL}^-$ to types built from variables by $/$ and $!$ alone (Kanovich, Kuznetsov and Scedrov, 2020, the opening of Section 9).
- Prove that the cut rule is admissible in $\mathbf L + \mathcal A$ (used without proof in Kanovich, Kuznetsov and Scedrov, 2020, Section 8, citing Buszkowski, *Some decision problems in the theory of syntactic categories*).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities", *Journal of Logic and Computation* 30(1):239–256, 2020, <https://doi.org/10.1093/logcom/exaa010>; numbers from arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>: Section 3 (the calculus $\mathbf{EL}^-$), Section 8 ($\mathbf L + \mathcal A$ and its cut admissibility) and Section 9 (the types $\Gamma_{\mathcal A}$ and Lemma 9.1 with its proof).
