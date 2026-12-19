# Increasing domain models for B-FOML

An (increasing domain) *model* for the [formulas of B-FOML](bundled-fragment-formulas.md) over the predicate symbols $\mathbf{P}$ is a tuple $\mathcal{M} = (W, D, \delta, R, \rho)$ in which $(W, R)$ is a [Kripke frame](../../kripke-semantics/kripke-model.md), that is, $R \subseteq W \times W$ is a relation on a non-empty set $W$, whose elements are the worlds; the domain $D$ is a non-empty set; $\delta : W \to 2^D$ gives every world $w$ a non-empty local domain $\delta(w) \subseteq D$, with $\delta(w) \subseteq \delta(v)$ whenever $w R v$, for all $w, v \in W$; and $\rho$ gives every world $w$ and every $n$-ary predicate symbol $P \in \mathbf{P}_n$ an $n$-ary relation $\rho(P, w) \subseteq D^n$ on $D$. The relation $\rho(P, w)$ need not lie in $\delta(w)^n$. One writes $D_w$ for $\delta(w)$.

## Remarks

The source's claims beyond the statement above. Footnote 1 (p. 43:5) says that the source does not require $\rho(w, P) \subseteq [\delta(w)]^n$ for an $n$-ary $P$, because its results do not use that restriction. Definition 2 (p. 43:5) takes $\rho$ on $W \times \mathbf{P}$; the page writes $\rho(P, w)$, as Definition 3 does (p. 43:5), for the value of $\rho$ at the pair of $w$ and $P$.

## Depends on

- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 2, Definition 2 and footnote 1, p. 43:5.
