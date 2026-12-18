# The Hilbert-type system HBI

The Hilbert-type entailment system HBI for propositional BI derives single-formula entailments $\varphi \vdash \psi$ between BI propositions, without bunched contexts.

Judgements of HBI are pairs $\varphi \vdash \psi$, where $\varphi$ and $\psi$ are [BI propositions](../formulas-and-bunches-of-bi.md). Write $\varphi \dashv\vdash \psi$ to abbreviate the pair of axioms $\varphi \vdash \psi$ and $\psi \vdash \varphi$. *Provability in HBI* is derivability by the following axioms and inference rules:

Identity and transitivity:

- $\varphi \vdash \varphi$;
- from $\varphi \vdash \psi$ and $\psi \vdash \chi$ infer $\varphi \vdash \chi$.

Additive units and connectives:

- $\varphi \vdash \top$; $\bot \vdash \varphi$;
- from $\eta \vdash \varphi$ and $\eta \vdash \psi$ infer $\eta \vdash \varphi \wedge \psi$; from $\varphi \vdash \psi_1 \wedge \psi_2$ infer $\varphi \vdash \psi_i$ ($i = 1, 2$);
- from $\eta \vdash \psi$ and $\varphi \vdash \psi$ infer $\eta \vee \varphi \vdash \psi$; from $\varphi \vdash \psi_i$ infer $\varphi \vdash \psi_1 \vee \psi_2$ ($i = 1, 2$);
- from $\chi \wedge \varphi \vdash \psi$ infer $\chi \vdash \varphi \to \psi$; from $\chi \vdash \varphi \to \psi$ and $\eta \vdash \varphi$ infer $\chi \wedge \eta \vdash \psi$.

Multiplicative unit and connectives:

- $\varphi \ast (\psi \ast \chi) \dashv\vdash (\varphi \ast \psi) \ast \chi$; $\varphi \ast \mathrm{I} \dashv\vdash \varphi \dashv\vdash \mathrm{I} \ast \varphi$; $\varphi \ast \psi \vdash \psi \ast \varphi$;
- from $\chi \vdash \varphi$ and $\eta \vdash \psi$ infer $\chi \ast \eta \vdash \varphi \ast \psi$;
- from $\chi \ast \varphi \vdash \psi$ infer $\chi \vdash \varphi \mathrel{-\!\!\ast} \psi$; from $\chi \vdash \varphi \mathrel{-\!\!\ast} \psi$ and $\eta \vdash \varphi$ infer $\chi \ast \eta \vdash \psi$.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)

## Proof depends on

None.

## Sources

- B. Biering, *On the Logic of Bunched Implications - and its relation to separation logic*, Master's Thesis (Cand.Scient. in mathematics), University of Copenhagen, June 2004, <https://ncatlab.org/nlab/files/Biering-BunchedLogic.pdf>: Section 6.1, Table 6.1 (Hilbert-type system for propositional BI: HBI), p. 87.
- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257-305, <https://doi.org/10.1016/j.tcs.2003.11.020>; author copy read (dated 29 November 2002, 39 pp.), <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Section 3.1, Table 2 (Hilbert-type System for BI: HBI), p. 7; Table 2 does not print the transitivity rule, which Biering's Table 6.1 and Brotherston's rule (MP) include.
- J. Brotherston, "Bunched Logics Displayed", *Studia Logica* 100(6) (2012), 1223-1254, <https://doi.org/10.1007/s11225-012-9449-0>; author copy read (31 pp.), <http://www0.cs.ucl.ac.uk/staff/J.Brotherston/StudiaLogica12/BL_display_SL_final.pdf>: Section 2, Figures 3 and 4 (pp. 5-6, presenting the free combination BI = IL + LM with explicit transitivity rule `(MP)`).
