# Decidability of provability in multiplicative-exponential linear logic

Is provability (sequent derivability) in propositional multiplicative-exponential linear logic (MELL) decidable?

Propositional *multiplicative-exponential linear logic* (MELL) is the fragment of Girard's propositional linear logic built from propositional atoms and their linear negations using the multiplicative connectives tensor ($\otimes$) and par (⅋), the multiplicative units $1$ and $\bot$, and the exponential modalities of-course ($!$) and why-not ($?$), omitting the additive connectives ($\&, \oplus$) and additive units ($\top, 0$). The provability problem asks, given a finite sequent $\vdash \Gamma$ of MELL formulas, whether it is derivable in the MELL sequent calculus (equivalently, cut-free derivable).

## Depends on


- [One-sided sequent calculus for propositional MELL](mell-sequent-calculus.md)

## Proof depends on

None.

## Expansion

The [one-sided MELL calculus](mell-sequent-calculus.md) specifies the derivability relation. The separate cut-elimination theorem for propositional MELL remains part of the expansion. The other decision results to account for are the undecidability of full propositional linear logic (Lincoln, Mitchell, Scedrov, and Shankar); decidability and Tower-completeness for affine linear logic LLW (Kopylov; Lazić and Schmitz); decidability and Ackermann-completeness for contractive linear logic LLC (Okada and Terui; Lazić and Schmitz); and decidability of the $!$-Horn fragment of MELL (Kanovich).

The comparison with branching VASS has three prerequisites: [reachability](bvass-reachability.md), the [bound on full zero tests in a witness](bvass-zero-test-bound.md), and the [configuration-to-sequent encoding](bvass-configuration-sequent.md). Both directions of the inter-reducibility between propositional MELL provability and ordinary BVASS reachability (de Groote, Guillaume, and Salvati) remain separate proof steps. The target remains a question unless a settling source establishes decidability or undecidability for full propositional MELL.

## What would settle it

Either a terminating algorithm that decides derivability for every propositional MELL sequent, or a proof that propositional MELL provability is undecidable. Decidability or complexity results for fragments (such as $!$-Horn MELL) or structural variants (such as affine or contractive linear logic) do not settle full MELL.

## Status

The cited sources identify the decidability of propositional MELL as the central open question in the decision theory of propositional linear logic; this page does not certify its present status. Provability in MELL is inter-reducible with the reachability problem for branching vector addition systems with states (BVASS), is known to be 2-ExpSpace-hard, and is already Tower-hard in the affine variant (Lazić and Schmitz, ACM TOCL 2015).

## Sources

- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", *ACM Transactions on Computational Logic* 16(3), 2015, article 20, arXiv:1401.6785v3: Abstract, Section 1, and Section 1.2.3 (MELL decidability as the main open question, inter-reducibility with BVASS reachability via de Groote–Guillaume–Salvati, 2-ExpSpace-hardness, and Tower-hardness in the affine case).
- C. Bizière, T. Hilaire, J. Leroux and G. Sutre, "On the Reachability Problem for Two-Dimensional Branching VASS", *MFCS 2025*, LIPIcs 345, Schloss Dagstuhl, 2025, pp. 22:1–22:15, doi:10.4230/LIPIcs.MFCS.2025.22: Section 1 (reaffirming the open status and inter-reducibility of MELL provability and BVASS reachability).
