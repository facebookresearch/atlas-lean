# Decidability of provability in multiplicative-exponential linear logic

Is provability (sequent derivability) in propositional multiplicative-exponential linear logic (MELL) decidable?

Propositional *multiplicative-exponential linear logic* (MELL) is the fragment of Girard's propositional linear logic built from propositional atoms and their linear negations using the multiplicative connectives tensor ($\otimes$) and par (⅋), the multiplicative units $1$ and $\bot$, and the exponential modalities of-course ($!$) and why-not ($?$), omitting the additive connectives ($\&, \oplus$) and additive units ($\top, 0$). The provability problem asks, given a finite sequent $\vdash \Gamma$ of MELL formulas, whether it is derivable in the MELL sequent calculus (equivalently, cut-free derivable).

## Depends on

None.

## Proof depends on

None.

## Expansion

This node records an open decision problem. A good expansion adds separate settled pages for: the sequent calculus and cut-elimination theorem for propositional MELL; the undecidability of full propositional linear logic (Lincoln, Mitchell, Scedrov, and Shankar); the decidability and Tower-completeness of affine linear logic LLW and Ackermann-completeness of contractive linear logic LLC (Kopylov; Okada and Terui; Lazić and Schmitz); the decidability of the $!$-Horn fragment of MELL (Kanovich); and the inter-reducibility between MELL provability and reachability in branching VASS (de Groote, Guillaume, and Salvati). This page stays a question until a settling source resolves it.

## What would settle it

Either a terminating algorithm that decides derivability for every propositional MELL sequent, or a proof that propositional MELL provability is undecidable. Decidability or complexity results for fragments (such as $!$-Horn MELL) or structural variants (such as affine or contractive linear logic) do not settle full MELL.

## Status

The cited sources identify the decidability of propositional MELL as the central open question in the decision theory of propositional linear logic; this page does not certify its present status. Provability in MELL is inter-reducible with the reachability problem for branching vector addition systems with states (BVASS), is known to be 2-ExpSpace-hard, and is already Tower-hard in the affine variant (Lazić and Schmitz, ACM TOCL 2015).

## Sources

- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", *ACM Transactions on Computational Logic* 16(3), 2015, article 20, arXiv:1401.6785v3: Abstract, Section 1, and Section 1.2.3 (MELL decidability as the main open question, inter-reducibility with BVASS reachability via de Groote–Guillaume–Salvati, 2-ExpSpace-hardness, and Tower-hardness in the affine case).
- C. Bizière, T. Hilaire, J. Leroux and G. Sutre, "On the Reachability Problem for Two-Dimensional Branching VASS", *MFCS 2025*, LIPIcs 345, Schloss Dagstuhl, 2025, pp. 22:1–22:15, doi:10.4230/LIPIcs.MFCS.2025.22: Section 1 (reaffirming the open status and inter-reducibility of MELL provability and BVASS reachability).
