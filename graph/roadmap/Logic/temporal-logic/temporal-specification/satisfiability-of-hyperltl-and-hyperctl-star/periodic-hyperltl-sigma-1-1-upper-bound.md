# The Σ¹₁ upper bound for HyperLTL over ultimately periodic traces

Let $AP$ be a finite set of atomic propositions, and fix a standard effective Gödel coding of HyperLTL sentences over $AP$ into $\mathbb N=\{0,1,2,\ldots\}$, with decidable validity of codes and computable decoding. The set of codes of sentences with a model consisting only of ultimately periodic traces belongs to $\Sigma^1_1$: it is definable by a finite block of existential quantifiers over functions $\mathbb N\to\mathbb N$ followed by an arithmetic formula whose remaining quantifiers range only over natural numbers. The model need not be finite. Since each ultimately periodic trace is determined by a finite prefix and a nonempty finite period, the traces of such a model can be named by a set $M\subseteq\mathbb N$. Fix distinct numerical codes for the letters in $2^{AP}$, and let $L:\mathbb N\times\mathbb N\to\mathbb N$ give the code $L(n,j)$ of the letter at time $j$ of trace $n$ when $n\in M$, with arbitrary values otherwise. The periodicity condition on these data is arithmetic: for every $n\in M$ there exist $b,p\in\mathbb N$ with $p>0$ such that $L(n,j+p)=L(n,j)$ for all $j\ge b$.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Section 2.3, p. 3:6, Lemma 3.2 and its proof, p. 3:7, and the membership argument in the proof of Theorem 3.4, p. 3:9.
