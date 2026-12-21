# The Buss–Johnson operator on finitely many search problems

For a finite set
$I \subseteq \mathbb{N}$ of indices and search relations $S_i$ ($i \in \mathbb{N}$), the search
relation $\&_{i \in I} S_i$ on inputs $(x, i) \in \{0,1\}^* \times \mathbb{N}$: an input that
decodes, under the canonical bitstring encoding, to a pair $(x, i)$ of a bitstring $x$ and an index
$i \in I$ has as solutions the solutions of $x$ as an input of $S_i$. An input that does not decode,
or that decodes to a pair $(x, i)$ with $i \notin I$, has exactly the empty bitstring as a solution.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2, which gives the operator on two problems on an instance and a bit, the form that the one here extends, and combines finitely many classes with it in its Theorem 1;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §3.2, p. 7, after Definition 5, which gives the operator on finitely many problems on an instance of each problem and an index;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6, which combines several problems with it (Theorem 6.5).
