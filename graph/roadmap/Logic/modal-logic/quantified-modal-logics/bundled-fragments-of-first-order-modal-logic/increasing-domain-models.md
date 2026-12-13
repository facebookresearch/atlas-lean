# Increasing domain models for B-FOML

An (increasing domain) *model* for the [formulas of B-FOML](bundled-fragment-formulas.md) over the predicate symbols $\mathbf{P}$ is a tuple $\mathcal{M} = (W, D, \delta, R, \rho)$ in which $(W, R)$ is a [Kripke frame](../../kripke-semantics/kripke-model.md), that is, $W$ is a non-empty set of worlds and $R \subseteq W \times W$; $D$ is a non-empty domain; $\delta : W \to 2^D$ assigns to each world $w$ a non-empty local domain $\delta(w) \subseteq D$ such that $w R v$ implies $\delta(w) \subseteq \delta(v)$ for all $w, v \in W$; and $\rho$ assigns to each world $w$ and each $n$-ary predicate symbol $P \in \mathbf{P}_n$ an $n$-ary relation $\rho(P, w) \subseteq D^n$ on $D$. The relation $\rho(P, w)$ need not lie in $\delta(w)^n$. One writes $D_w$ for $\delta(w)$.

## Remarks

The source writes: "Definition 2. An (increasing domain) model $\mathcal{M}$ for B-FOML is a tuple $(W, D, \delta, R, \rho)$ where, $W$ is a non-empty set of worlds, $D$ is a non-empty domain, $R \subseteq (W \times W)$, $\delta : W \to 2^D$ assigns to each $w \in W$ a non-empty local domain s.t. $wRv$ implies $\delta(w) \subseteq \delta(v)$ for any $w, v \in W$, and $\rho : (W \times \mathbf{P}) \to \bigcup_{n\in\omega} 2^{D^n}$ such that $\rho$ assigns to each $n$-ary predicate on each world an $n$-ary relation on $D$." (p. 43:5), with the footnote "Note that we do not impose the restriction $\rho(w, P) \subseteq [\delta(w)]^n$ where arity of $P$ is $n$, since it is not needed for our technical development." (p. 43:5, footnote 1), and "We often write $D_w$ for $\delta^{\mathcal{M}}(w)$." (p. 43:5). The page writes $\rho(P, w)$, as Definition 3 does (p. 43:5), for the value of $\rho$ at the pair of $w$ and $P$.

## Depends on

- [Formulas of the bundled fragment B-FOML of first-order modal logic](bundled-fragment-formulas.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 2, Definition 2 and footnote 1, p. 43:5.
