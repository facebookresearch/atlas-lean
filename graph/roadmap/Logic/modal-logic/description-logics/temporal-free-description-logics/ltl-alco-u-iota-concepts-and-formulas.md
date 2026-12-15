# Concepts and formulas of LTL over ALCO with the universal role and definite descriptions

Let $\mathsf{N_C}$, $\mathsf{N_R}$ and $\mathsf{N_I}$ be countably infinite, pairwise disjoint sets of concept names, role names and individual names, and let $u$ be a further symbol, the universal role. The terms $\tau$ and the concepts $C$ of $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ are given by

$$
\tau ::= a \mid \iota C, \qquad C ::= A \mid \{\tau\} \mid \neg C \mid C \sqcap C \mid \exists r.C \mid \exists u.C \mid C \mathbin{\mathcal U} C,
$$

where $a \in \mathsf{N_I}$, $A \in \mathsf{N_C}$ and $r \in \mathsf{N_R}$. A term $\iota C$ is a definite description, and a concept $\{\tau\}$ is a (term) nominal. Concept names, $\neg$, $\sqcap$ and $\exists r.C$ are the constructors of [ALC concepts](../../alc-description-logic/concept.md); nominals, the universal role $u$ and the until operator $\mathcal U$ of [linear temporal logic](../../../temporal-logic/linear-temporal-logic/formula.md) are added.

An axiom $\alpha$ is a concept inclusion $C \sqsubseteq D$, or an assertion $C(\tau)$ or $r(\tau_1, \tau_2)$, where $C$ and $D$ are concepts, $r \in \mathsf{N_R}$, and $\tau$, $\tau_1$ and $\tau_2$ are terms. The formulas $\varphi$ of $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ are given by

$$
\varphi ::= (\alpha) \mid \neg\varphi \mid \varphi \wedge \varphi \mid \varphi \mathbin{\mathcal U} \varphi.
$$

The language $\mathrm{LTL}_{\mathcal{ALCO}_u}$ is the fragment without definite descriptions: its terms, concepts and formulas are those built as above with $\tau ::= a$.

## Remarks

The source defines the terms, concepts, axioms and formulas of $\mathbf{S5}_{\mathcal{ALCO}_u^\iota}$ by these grammars with the epistemic diamond $\Diamond$ in place of $\mathcal U$, over countably infinite, pairwise disjoint sets of concept, role and individual names, and names definite descriptions and term nominals as the page does (Section 2, p. 2). It obtains the terms, concepts and formulas of $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ in the same way, with the until operator $\mathcal U$ for concepts and for formulas, and $\mathrm{LTL}_{\mathcal{ALCO}_u}$ by excluding definite descriptions (Section 2, p. 3). The page writes the temporal grammars out, with $\mathcal U$ in place of $\Diamond$.

## Depends on

- [Concept](../../alc-description-logic/concept.md)
- [Formulas of linear temporal logic](../../../temporal-logic/linear-temporal-logic/formula.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, pp. 2–3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), defines the same language in Sections 2.1 and 2.2, pp. 3–4.
