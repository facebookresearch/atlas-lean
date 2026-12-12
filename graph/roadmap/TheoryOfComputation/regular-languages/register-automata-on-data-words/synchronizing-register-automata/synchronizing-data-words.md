# Synchronizing data words of register automata

Fix an infinite data domain $D$ and a finite alphabet $\Sigma$; a *data word* over $\Sigma$ is a finite word over $\Sigma \times D$. For a finite set $R$ of registers, *register constraints* are given by $\varphi ::= \mathrm{true} \mid {=}r \mid \varphi \wedge \varphi \mid \neg\varphi$ for $r \in R$; write $\Phi(R)$ for the set of register constraints over $R$. A *register valuation* is a map $\nu : R \to D$, and $D^R$ is the set of valuations; a pair $(\nu, d)$ of a valuation and a data value satisfies ${=}r$ if $\nu(r) = d$, with the usual meaning of $\mathrm{true}$, $\wedge$ and $\neg$. For $\mathrm{up} \subseteq R$ and $d \in D$, the update $\nu[\mathrm{up} := d]$ takes the value $d$ on $\mathrm{up}$ and agrees with $\nu$ on $R \setminus \mathrm{up}$.

A *register automaton* $\mathcal{R} = \langle L, R, \Sigma, T \rangle$ has a finite set $L$ of locations, a finite set $R$ of registers and a transition relation $T \subseteq L \times \Sigma \times \Phi(R) \times 2^R \times L$. It is a variant of the model on [register automata on data words](../register-automata-on-data-words.md): here valuations are total maps $R \to D$, guards use only ${=}r$, there is no undefined value $\bot$, and there are no initial or final locations. A *configuration* is a pair $(\ell, \nu)$ of a location $\ell \in L$ and a valuation $\nu \in D^R$. From $(\ell, \nu)$, on input $(a, d) \in \Sigma \times D$, a transition $(\ell, a, \varphi, \mathrm{up}, \ell') \in T$ may fire if $(\nu, d)$ satisfies $\varphi$, and leads to the successor configuration $(\ell', \nu[\mathrm{up} := d])$. Write $\mathsf{post}(q, (a, d))$ for the set of successor configurations of a configuration $q$ on input $(a, d)$, extend it to sets $S$ of configurations by $\mathsf{post}(S, (a, d)) = \bigcup_{q \in S} \mathsf{post}(q, (a, d))$, and to data words by $\mathsf{post}(S, w \cdot (a, d)) = \mathsf{post}(\mathsf{post}(S, w), (a, d))$. The automaton is *complete* if $\mathsf{post}(q, (a, d))$ is nonempty for every configuration $q$ and every input $(a, d)$, and *deterministic* if $\mathsf{post}(q, (a, d))$ has at most one element for every configuration $q$ and every input $(a, d)$; an automaton that need not be deterministic is called *nondeterministic*.

A data word $w \in (\Sigma \times D)^+$ is *synchronizing* for $\mathcal{R}$ if $\mathsf{post}(L \times D^R, w)$ consists of a single configuration: whatever location and valuation it starts from, $\mathcal{R}$ ends in one and the same configuration after reading $w$. The *synchronization problem* asks, given a register automaton $\mathcal{R}$, whether some data word is synchronizing for $\mathcal{R}$.

## Remarks

The source defines: "a data word $w \in (\Sigma\times D)^+$ is synchronizing for $\mathcal R$ if there exists some configuration $q_w=(\ell, \nu)$ such that $\mathsf{post}(L \times D^{|R|}, w)=\{q_w\}$." and "The synchronization problem for RAs asks, given an RA $\mathcal R$ over a data domain $D$, whether there exists some synchronizing data word for $\mathcal R$." (Section 2). It restricts attention to complete automata: "In the rest of the paper, we consider complete RAs, meaning that for all configurations $q\in L \times D^{|R|}$ and all inputs $(a,d)\in \Sigma \times D$, there is at least one successor: $|\mathsf{post}(q,(a,d))|\geq 1$." (Section 2). It writes NRA for a nondeterministic register automaton, DRA for a deterministic one, and $k$-NRA, $k$-DRA for one with $k$ registers.

## Depends on

- [Register automata on data words](../register-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- K. Quaas and M. Shirmohammadi, "Synchronizing Data Words for Register Automata", *ACM Transactions on Computational Logic* 20(2), 2019, article 11, pp. 1–27, doi:[10.1145/3309760](https://doi.org/10.1145/3309760). Read in arXiv:1710.02329v2 ([arXiv](https://arxiv.org/abs/1710.02329v2)), whose numbering is used here: Section 2 (data words, register constraints and valuations, register automata, configurations, $\mathsf{post}$, complete and deterministic automata, synchronizing data words and the synchronization problem).
