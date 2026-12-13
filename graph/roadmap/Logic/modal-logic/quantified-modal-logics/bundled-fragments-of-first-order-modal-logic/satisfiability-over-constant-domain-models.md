# Validity and satisfiability of B-FOML formulas

Let $\mathcal{M} = (W, D, \delta, R, \rho)$ be a [model](increasing-domain-models.md) for B-FOML. An assignment $\sigma : \mathsf{Var} \to D$ is *relevant* at $w \in W$ if $\sigma(x) \in \delta(w)$ for every $x \in \mathsf{Var}$; in a [constant domain model](constant-domain-models.md) every assignment is relevant at every world. A [formula](bundled-fragment-formulas.md) $\varphi$ of B-FOML is *valid* if $\mathcal{M}, w, \sigma \models \varphi$ ([truth in a model](satisfaction-of-bundled-formulas.md)) for every model $\mathcal{M}$, every world $w$ of $\mathcal{M}$ and every assignment $\sigma$ relevant at $w$, and *satisfiable* if $\neg\varphi$ is not valid. With the models restricted to constant domain models: $\varphi$ is *valid over constant domain models* if $\mathcal{M}, w, \sigma \models \varphi$ for every constant domain model $\mathcal{M}$, every world $w$ of $\mathcal{M}$ and every assignment $\sigma$, and *satisfiable over constant domain models* (*constant domain satisfiable*) if $\neg\varphi$ is not valid over constant domain models, that is, if $\mathcal{M}, w, \sigma \models \varphi$ for some constant domain model $\mathcal{M}$, some world $w$ of $\mathcal{M}$ and some assignment $\sigma$.

## Remarks

The source writes: "Call $\sigma$ *relevant* at $w \in W$ if $\sigma(x) \in \delta^{\mathcal{M}}(w)$ for all $x \in$ Var. The increasing domain condition ensures that whenever $\sigma$ is relevant at $w$ and we have $wRv$, then $\sigma$ is relevant at $v$ as well. (In a constant domain model, every assignment $\sigma$ is relevant at all the worlds.) We say $\varphi$ is *valid*, if $\varphi$ is true on any $\mathcal{M}, w$ w.r.t. any $\sigma$ relevant at $w$. $\varphi$ is *satisfiable* if $\neg\varphi$ is not valid." (p. 43:5). It speaks of "the satisfiability problem for the $\mathsf{B}^{\forall\Box}$-FOML fragment over the class of constant domain models" (p. 43:5), of formulas that are "constant domain satisfiable" (Theorem 6, p. 43:7) and of formulas "satisfiable in a constant domain model" (Theorem 10, p. 43:15). The page reads these as validity and satisfiability with the models restricted to constant domain models.

## Depends on

- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [Increasing domain models for B-FOML](increasing-domain-models.md)
- [Constant domain models for B-FOML](constant-domain-models.md)
- [Truth of B-FOML formulas in a model](satisfaction-of-bundled-formulas.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 2, p. 43:5 (relevant assignments, validity and satisfiability); Section 3, pp. 43:5 and 43:7 (Theorem 6); and Section 4.2, p. 43:15 (Theorem 10).
