# Natural deduction for intuitionistic propositional logic with truth constant

Intuitionistic propositional logic with a primitive truth constant $\top$ is defined over propositional letters with $\top$, $\bot$, $\wedge$, $\vee$ and $\to$ by the sequent-style natural deduction system $\mathrm{NJ}_0$.

Fix a set $L$ of propositional letters. The set $\mathcal{F}_0(L)$ of *formulas* of intuitionistic propositional logic with truth constant over $L$ is given inductively by

$$
\varphi ::= p \mid \top \mid \bot \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid \varphi \to \varphi \qquad (p \in L),
$$

with negation $\neg\varphi$ abbreviating $\varphi \to \bot$. A *sequent* has the form $\Gamma \vdash \varphi$, where $\Gamma$ is a finite multiset of formulas in $\mathcal{F}_0(L)$ and $\varphi \in \mathcal{F}_0(L)$. Multiset union is written with a comma ($\Gamma, \Delta$ and $\Gamma, \varphi$).

The derivability relation $\Gamma \vdash_{\mathrm{NJ}_0} \varphi$ is the least relation on sequents closed under the following rules:

- ($\mathrm{ax}$) $\Gamma, \varphi \vdash \varphi$;
- ($\top_I$) $\Gamma \vdash \top$;
- ($\bot_E$) from $\Gamma \vdash \bot$ infer $\Gamma \vdash \varphi$;
- ($\wedge_I$) from $\Gamma \vdash \varphi_1$ and $\Gamma \vdash \varphi_2$ infer $\Gamma \vdash \varphi_1 \wedge \varphi_2$; ($\wedge_E$) from $\Gamma \vdash \varphi_1 \wedge \varphi_2$ infer $\Gamma \vdash \varphi_i$ ($i \in \{1, 2\}$);
- ($\vee_I$) from $\Gamma \vdash \varphi_i$ infer $\Gamma \vdash \varphi_1 \vee \varphi_2$ ($i \in \{1, 2\}$); ($\vee_E$) from $\Gamma \vdash \varphi_1 \vee \varphi_2$, $\Gamma, \varphi_1 \vdash \psi$ and $\Gamma, \varphi_2 \vdash \psi$ infer $\Gamma \vdash \psi$;
- ($\to_I$) from $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \varphi \to \psi$; ($\to_E$) from $\Gamma \vdash \varphi \to \psi$ and $\Gamma \vdash \varphi$ infer $\Gamma \vdash \psi$.

For a (possibly infinite) set $E \subseteq \mathcal{F}_0(L)$, write $E \vdash_{\mathrm{NJ}_0} \varphi$ when there exists a finite subset $\Gamma \subseteq E$, regarded as a multiset in which each element of $\Gamma$ has multiplicity $1$, such that $\Gamma \vdash_{\mathrm{NJ}_0} \varphi$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Baelde, *Intuitionistic Propositional Logic*, lecture notes, ENS Paris-Saclay, L3, 2018–2019, <http://lsv.ens-paris-saclay.fr/~baelde/1819/logique/nj0.pdf>: Section 1, Definition 1.1 and Figure 1 (rules of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4, Definition 4.1 (derivability from a set of formulas, p. 4).
- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf>: Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL, p. 4).
