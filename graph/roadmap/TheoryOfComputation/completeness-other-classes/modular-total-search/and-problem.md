# The Buss–Johnson operator on two search problems

For search relations $S_0$ and $S_1$, the
search relation $S_0 \,\&\, S_1$ on inputs $(x, b) \in \{0,1\}^* \times \{0,1\}$: an input that
decodes, under the canonical bitstring encoding, to a pair $(x, b)$ of a bitstring $x$ and a bit $b$
has as solutions the solutions of $x$ as an input of $S_b$, that is, of $S_0$ when $b = 0$ and of
$S_1$ when $b = 1$. An input that does not decode has exactly the empty bitstring as a solution.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2, which gives the operator in this form, on an instance and a bit;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §3.2, Definition 5, which gives it on an instance of each problem and a bit;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6, which gives it on an instance of each problem and a bit.
