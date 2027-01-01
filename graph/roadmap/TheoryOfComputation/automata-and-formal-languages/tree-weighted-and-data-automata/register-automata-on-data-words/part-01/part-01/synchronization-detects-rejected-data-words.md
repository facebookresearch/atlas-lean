# Synchronization of a register automaton detects a rejected data word

Use [register automata with total register valuations](register-automata-with-total-valuations.md) $\mathcal R=\langle L,R,\Sigma,T\rangle$ over an infinite data domain $D$, with configurations $(\ell,\nu)\in L\times D^R$. Let $\mathcal R$ be complete, with an initial location $\ell_{\mathrm{in}}$ and a set $E\subseteq L$ of accepting locations, and [valuation independent](universality-of-two-register-automata-is-undecidable.md): whether a data word is accepted does not depend on the valuation at the start.

Let $\star,\#\notin\Sigma$ be two letters and let $\mathcal R'$ be the register automaton over $\Sigma\cup\{\star,\#\}$ with the registers of $\mathcal R$, the locations of $\mathcal R$ and two new locations $r$ and $s$, the transitions of $\mathcal R$, and the following transitions, all with guard $\mathrm{true}$ and all storing the input value in every register:

- on $\star$, from every location of $\mathcal R$ and from $r$ to $\ell_{\mathrm{in}}$;
- on $\#$, from every location in $E$ to $r$ and from every location in $L\setminus E$ to $s$;
- from $r$ to $r$ on every letter except $\star$, and from $s$ to $s$ on every letter.

Then $\mathcal R'$ is complete, and $\mathcal R'$ has a synchronizing data word if and only if some data word over $\Sigma$ is not accepted by $\mathcal R$.

## Depends on

- [Register automata with total register valuations](register-automata-with-total-valuations.md)
- [Universality of register automata with two registers is undecidable](universality-of-two-register-automata-is-undecidable.md), for the notion of valuation independence

## Expansion

Compare the automaton with the one in the cited lemma. The proof follows the runs from the definitions.

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760); in the numbering of arXiv:1710.02329v2, Lemma 8 (not read; unverified), for the construction.
- The equivalence for the automaton described above is derived here.
