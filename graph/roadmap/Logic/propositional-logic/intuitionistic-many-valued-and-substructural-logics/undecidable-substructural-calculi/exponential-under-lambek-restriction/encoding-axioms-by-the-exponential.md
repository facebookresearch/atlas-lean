# Encoding special non-logical axioms by the exponential under Lambek's restriction

**Lemma (Kanovich, Kuznetsov and Scedrov).** Let $\mathcal A$ be a finite set of [special non-logical axioms](special-nonlogical-axioms.md). Let $\mathcal G_{\mathcal A}$ be the set of types consisting of $(r / q) / p$ for each axiom $p, q \to r$ in $\mathcal A$ and $r / (p / q)$ for each axiom $p / q \to r$ in $\mathcal A$, and let $\Gamma_{\mathcal A}$ be a sequence listing all the types of $\mathcal G_{\mathcal A}$, in any order. Then for every nonempty finite sequence $\Pi$ of types and every type $B$, all built from primitive types by $/$ alone,

$$
\mathbf{L}_{/} + \mathcal A \vdash \Pi \to B
\quad\Longleftrightarrow\quad
\mathbf{EL}^-_{/} \vdash {!}\Gamma_{\mathcal A}, \Pi \to B .
$$

Here $\mathbf{L}_{/} + \mathcal A$ is the right-division Lambek calculus with Buszkowski's rules for $\mathcal A$, $\mathbf{EL}^-_{/}$ is the right-division fragment of the [calculus $\mathbf{EL}^-$](el-minus.md), and ${!}\Gamma_{\mathcal A}$ is the sequence obtained by applying $!$ to each type of $\Gamma_{\mathcal A}$.

## Depends on

- [The Lambek calculus with special non-logical axioms](special-nonlogical-axioms.md)
- [The calculus EL⁻: an exponential under Lambek's restriction](el-minus.md)

## Proof depends on

- [Cut is admissible in the Lambek calculus with special non-logical axioms](cut-admissibility-for-special-axioms.md)

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §9, p. 17 (the set $\mathcal G_{\mathcal A}$, the sequence $\Gamma_{\mathcal A}$ and Lemma 9.1) and pp. 17–20 (its proof).
