# Register automata with total register valuations

Fix an infinite set $D$ of data values and a finite alphabet $\Sigma$. A *data word* is a finite word over $\Sigma\times D$. For a finite set $R$ of registers, **register constraints** are given by $\varphi::=\mathrm{true}\mid{=}r\mid\varphi\wedge\varphi\mid\neg\varphi$ with $r\in R$. A valuation $\nu:R\to D$ and an input value $d$ satisfy ${=}r$ if $\nu(r)=d$, and the other constraints as usual. Write $\Phi(R)$ for the set of register constraints.

A **register automaton** $\mathcal R=\langle L,R,\Sigma,T\rangle$ has a finite set $L$ of locations and a finite set $T\subseteq L\times\Sigma\times\Phi(R)\times2^R\times L$ of transitions. A configuration is a pair $(\ell,\nu)$ with $\ell\in L$ and $\nu:R\to D$. On input $(a,d)$ a transition $(\ell,a,\varphi,\mathrm{up},\ell')$ can be taken from $(\ell,\nu)$ if $\nu$ and $d$ satisfy $\varphi$. It leads to $(\ell',\nu')$, where $\nu'(r)=d$ for $r\in\mathrm{up}$ and $\nu'(r)=\nu(r)$ for the other registers.

A run on a data word takes one transition for each of its letters. For a set $S$ of configurations, $\mathrm{post}(S,w)$ is the set of configurations reached by the runs on $w$ from the configurations in $S$. The automaton is **complete** if every configuration has at least one successor on every input. A nonempty data word $w$ is **synchronizing** for $\mathcal R$ if $\mathrm{post}(L\times D^R,w)$ is a single configuration.

In contrast to the [register automata on data words](register-automata-on-data-words.md) with undefined registers, for which universality is known to be undecidable with two registers, every register holds a value from the start, and there are no initial or final locations.

## Depends on

- [Register automata on data words](register-automata-on-data-words.md), for comparison

## Expansion

Compare the definitions with Section 2 of the cited paper.

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760); in the numbering of arXiv:1710.02329v2, Section 2 (not read; unverified), for the model and for synchronizing data words.
