# The NP versus coNP question

Is the class NP closed under complement? The question asks whether $\mathsf{NP} = \mathsf{coNP}$, equivalently whether every propositional tautology has a certificate of polynomial length that a deterministic polynomial-time machine can check.

Languages are subsets of $\{0,1\}^*$ and machines are deterministic or nondeterministic multitape Turing machines. A language $L$ is in $\mathsf{NP}$ when there are a polynomial $p$ and a deterministic polynomial-time machine $V$ such that for every $x \in \{0,1\}^*$,

$$
x \in L \iff \exists w \in \{0,1\}^{\le p(|x|)} \;\; V(x, w) = 1 .
$$

A language is in $\mathsf{coNP}$ when its complement $\{0,1\}^* \setminus L$ is in $\mathsf{NP}$.

**Question.** Is $\mathsf{NP} = \mathsf{coNP}$? The conjecture is $\mathsf{NP} \ne \mathsf{coNP}$.

Taking complements shows that $\mathsf{NP} \subseteq \mathsf{coNP}$ already implies equality, so the question is whether a single inclusion holds. Since the set $\mathrm{TAUT}$ of propositional tautologies is $\mathsf{coNP}$-complete under polynomial-time many-one reductions (Cook), $\mathsf{NP} = \mathsf{coNP}$ holds if and only if $\mathrm{TAUT} \in \mathsf{NP}$.

In proof-complexity form (Cook and Reckhow): a *propositional proof system* is a polynomial-time computable function $f$ from $\{0,1\}^*$ onto $\mathrm{TAUT}$, and it is *polynomially bounded* when there is a polynomial $q$ such that every $\tau \in \mathrm{TAUT}$ equals $f(\pi)$ for some $\pi$ with $|\pi| \le q(|\tau|)$. Then $\mathsf{NP} = \mathsf{coNP}$ if and only if some propositional proof system is polynomially bounded.

## Depends on

- [The complexity class NP](../../the-classes-p-np-and-conp/np.md)
- [The class coNP](../../the-classes-p-np-and-conp/co-np.md)

## Proof depends on

None.

## What would settle it

- A proof of $\mathsf{NP} \ne \mathsf{coNP}$: a family of tautologies whose shortest proofs grow superpolynomially in every propositional proof system, equivalently a proof that $\mathrm{TAUT} \notin \mathsf{NP}$. Since $\mathsf{P}$ is closed under complement, this would also give $\mathsf{P} \ne \mathsf{NP}$.
- A proof of $\mathsf{NP} = \mathsf{coNP}$: a nondeterministic polynomial-time verifier for $\mathrm{TAUT}$ or for any other $\mathsf{coNP}$-complete language, equivalently a polynomially bounded propositional proof system.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Relativizing arguments cannot settle it: Baker, Gill and Solovay give an oracle relative to which $\mathsf{P} = \mathsf{NP}$, so $\mathsf{NP} = \mathsf{coNP}$ there, and an oracle relative to which $\mathsf{NP} \ne \mathsf{coNP}$ (see [An oracle separates NP from coNP](../../../hierarchy-theorems-and-barriers/relativization-and-oracle-separations/oracle-np-co-np-separation.md)). Superpolynomial lower bounds are known for restricted proof systems, for example Haken's exponential lower bound for resolution proofs of the pigeonhole principle, but not for Frege systems.

## Sources

- S. A. Cook, "The complexity of theorem-proving procedures", *Proceedings of the Third Annual ACM Symposium on Theory of Computing (STOC 1971)*, 151–158, https://doi.org/10.1145/800157.805047.
- S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems", *Journal of Symbolic Logic* 44(1) (1979), 36–50, https://doi.org/10.2307/2273702.
- T. Baker, J. Gill and R. Solovay, "Relativizations of the P =? NP question", *SIAM Journal on Computing* 4(4) (1975), 431–442, https://doi.org/10.1137/0204037.
- A. Haken, "The intractability of resolution", *Theoretical Computer Science* 39 (1985), 297–308, https://doi.org/10.1016/0304-3975(85)90144-6.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
