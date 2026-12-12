# Language of a register automaton with an initial location

Let $\mathcal{R} = \langle L, R, \Sigma, T \rangle$ be a [register automaton](synchronizing-data-words.md) over an infinite data domain $D$. A *run* of $\mathcal{R}$ over a data word $(a_1, d_1) \cdots (a_n, d_n)$ is a sequence of configurations $q_0 q_1 \cdots q_n$ with $q_i \in \mathsf{post}(q_{i-1}, (a_i, d_i))$ for $1 \le i \le n$; over the empty word ($n = 0$) a run is a single configuration $q_0$. Equip $\mathcal{R}$ with an *initial location* $\ell_{\mathrm{in}} \in L$ and a set $L_{\mathrm{f}} \subseteq L$ of *accepting locations*. The *language* $L(\mathcal{R})$ is the set of data words $w \in (\Sigma \times D)^*$, the empty word included, over which $\mathcal{R}$ has a run that starts in a configuration $(\ell_{\mathrm{in}}, \nu_{\mathrm{in}})$ and ends in a configuration $(\ell, \nu)$ with $\ell \in L_{\mathrm{f}}$, for some valuations $\nu_{\mathrm{in}}, \nu \in D^R$: the initial valuation is not fixed, and any valuation may start the run. The *non-universality problem* asks, given such an equipped register automaton, whether some data word over $\Sigma$ is not in $L(\mathcal{R})$.

## Remarks

The source defines: "To define the language of a given NRA $\mathcal R$, we equip it with an initial location $\ell_{\mathrm{in}}$ and a set $L_{\mathrm{f}}$ of accepting locations, where, without loss of generality, we assume that all outgoing transitions from $\ell_{\mathrm{in}}$ update all registers. The language $L(\mathcal R)$ is the set of all data words $w\in (\Sigma\times D)^*$, for which there is a run from $(\ell_{\mathrm{in}},\nu_{\mathrm{in}})$ to $(\ell_{\mathrm{f}},\nu_{\mathrm{f}})$ such that $\ell_{\mathrm{f}} \in L_{\mathrm{f}}$ and $\nu_{\mathrm{in}},\nu_f\in D^{|R|}$. The non-universality problem asks, given an RA, whether there exists some data word $w$ over $\Sigma$ such that $w\not\in L(\mathcal R)$." (Section 4), and runs: "A run of $\mathcal R$ over the data word $w=(a_1, d_1) (a_2,d_2) \cdots (a_n, d_n)$ is a sequence of configurations $q_0 q_1\dots q_n$, where $q_i\in \mathsf{post}(q_{i-1},(a_i, d_i))$ for all $1\leq i \leq n$." (Section 2).

## Depends on

- [Synchronizing data words of register automata](synchronizing-data-words.md)

## Proof depends on

None.

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: Section 2 (runs) and Section 4 (the language of a register automaton with an initial location and accepting locations, and the non-universality problem).
