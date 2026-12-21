# Building a ring map from strictly increasing powers

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. For every $n\ge0$, let $g_n:R\to S/I^{a(n)}$ preserve zero, one, addition and multiplication. Suppose that reducing $g_{n+1}$ modulo $I^{a(n)}$ gives $g_n$.

These maps define a homomorphism $G:R\to S$. To specify its residue modulo $I^n$, take $g_n$ and reduce its values from $S/I^{a(n)}$ to $S/I^n$; this is possible since $a(n)\ge n$. The lift of the resulting full family is $G$. The selected exponents need not include zero or every positive integer.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.StrictMono.liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L169 "IsAdicComplete.StrictMono.liftRingHom").
