# Universality of nondeterministic register automata is undecidable

The *universality problem* for nondeterministic [register automata](register-automata-on-data-words.md) (NRAs) asks, given an NRA $A$ over a finite alphabet $\Sigma$, whether $A$ accepts every data word, that is, whether $L(A) = (\Sigma \times \mathbb{A})^*$, where $\mathbb{A}$ is the countably infinite set of data values. Identify NRAs with natural numbers through a computable coding. The set of NRAs $A$ with $L(A) = (\Sigma \times \mathbb{A})^*$ is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), already among NRAs with two registers.

## Remarks

The source states: "universality … of NRA is undecidable [NSV04, Theorem 5.1] (already for NRA with two registers [DL09, Theorem 5.4])." (Section 1.1), where [NSV04] is F. Neven, T. Schwentick and V. Vianu, "Finite state machines for strings over infinite alphabets", *ACM Transactions on Computational Logic* 5(3), 2004, and [DL09] is Demri and Lazić's paper below. It defines: "The NRA universality problem asks whether a given NRA $A$ recognises every data word $L(A) = (\Sigma \times \mathbb{A})^*$." (Section 8.2.2), and uses the two-register case in the proof of Theorem 1.6: "Since the former problem is undecidable [DL09, Theorem 5.4], undecidability of the latter one follows." (Section 8.2.2), the former problem being "the universality problem for $\mathrm{NRA}_2$".

Demri and Lazić prove that "nonemptiness for 1URA$_2$" is "$\Sigma^0_1$-hard" over finite data words (Theorem 5.4), where 1URA$_2$ is the class of one-way universal register automata with two registers, and that "$d$NRA$_n$ is dual to $d$URA$_n$" (Theorem 2.7(a)), the dual of an automaton being computed in logarithmic space and accepting exactly the data words it rejects: "It suffices for (a) to show that, for every data word $\sigma$ over $\Sigma$, $\mathcal{A}$ accepts $\sigma$ iff $\overline{\mathcal{A}}$ rejects $\sigma$." (proof of Theorem 2.7). They draw the consequence for nondeterministic automata just before Theorem 5.4: "Also, recalling Theorem 2.7, it implies [Neven et al. 2004, Theorem 5.1] where finitary nonuniversality for 1NRA was shown undecidable." (Section 5).

The source's claims beyond the statement above. "universality (and thus equivalence and inclusion) of NRA is undecidable" (Section 1.1).

## Depends on

- [Register automata on data words](register-automata-on-data-words.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the $\Sigma^0_1$-hardness over finite data words of nonemptiness for one-way universal register automata with two registers (Demri and Lazić, Theorem 5.4). For two registers, its proof encodes each transition of a run of a Minsky counter automaton, whose nonemptiness over finite words is $\Sigma^0_1$-complete (Theorem 2.9(a)), as a block of letters $\langle \mathtt{hi}, c\rangle \langle \mathtt{lo}, c\rangle$, one pair for each counter $c$, followed by the transition; the value of $c$ is the distance between the classes of $\langle \mathtt{lo}, c\rangle$ and $\langle \mathtt{hi}, c\rangle$ in a sequence of classes that each increment of $c$ advances. The universal automaton comes, through Theorem 2.7, from one-way nondeterministic two-register automata that accept the data words violating the encoding;
- the duality of one-way nondeterministic and one-way universal register automata with the same number of registers (Theorem 2.7(a)): the dual automaton is computed in logarithmic space and accepts a data word exactly when the original one rejects it;
- the passage between Demri and Lazić's register automata, whose registers start undefined (Sections 2.2 and 2.5) and whose data words are nonempty words carrying an equivalence relation on their positions (Section 2.1), and the NRAs above.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, "Determinisability of register and timed automata", *Logical Methods in Computer Science* 18(2), 2022, paper 9, doi:[10.46298/lmcs-18(2:9)2022](https://doi.org/10.46298/lmcs-18(2:9)2022); numbering of arXiv:2104.03690v4 ([arXiv](https://arxiv.org/abs/2104.03690v4)): Section 1.1 (the undecidability of NRA universality, already with two registers) and Section 8.2.2 (the NRA universality problem, and its undecidability for two registers in the proof of Theorem 1.6).
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, pp. 1–30, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in arXiv:cs/0610027v3 ([arXiv](https://arxiv.org/abs/cs/0610027v3)), whose numbering is used here: Sections 2.1, 2.2 and 2.5 (data words, register valuations and register automata), Theorem 2.7 with its proof, Theorem 2.9 and Theorem 5.4.
