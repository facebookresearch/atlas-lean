# Universality of register automata with two registers is undecidable

Use [register automata with total register valuations](register-automata-with-total-valuations.md) $\mathcal R=\langle L,R,\Sigma,T\rangle$ over an infinite data domain $D$, with configurations $(\ell,\nu)\in L\times D^R$. Let $\mathcal R$ also have an initial location $\ell_{\mathrm{in}}\in L$ and a set $E\subseteq L$ of accepting locations. A data word $w\in(\Sigma\times D)^*$ is accepted from a valuation $\nu$ if some run of $\mathcal R$ on $w$ from $(\ell_{\mathrm{in}},\nu)$ ends in a location of $E$. Call $\mathcal R$ **valuation independent** if, for every data word $w$, either $w$ is accepted from every valuation or from none; in the first case $w$ is *accepted*.

There is no algorithm that decides, given a complete, valuation independent register automaton with two registers and with initial and accepting locations, whether it accepts every data word.

## Depends on

- [Register automata with total register valuations](register-automata-with-total-valuations.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): halting from zero counters is undecidable
- [Two-register Minsky programs and finite-run reachability](../../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md): the instruction format

## Expansion

Compare the statement with the cited theorems, whose model of register automata differs in the initial valuation. The proof codes the runs of a two-counter machine by data words and lets the automaton accept the words that are not such codes.

## Sources

- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, pp. 1–30, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246): Theorems 2.7 and 5.4 (not read; unverified), for the undecidability of universality.
- The proof given with this page is derived here.
