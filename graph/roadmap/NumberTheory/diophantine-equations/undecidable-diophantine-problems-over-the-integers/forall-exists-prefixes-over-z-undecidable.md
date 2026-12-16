# Diophantine sentences over the integers with prefixes ∀⁹∃³ and ∀¹⁰∃² are undecidable

There is no algorithm that decides, for an arbitrary polynomial $P$ with integer coefficients in twelve variables, whether $\forall z_1 \cdots \forall z_9 \, \exists x \exists y \exists z \; P = 0$ holds over $\mathbb{Z}$; the same holds for the prefix $\forall^{10} \exists^2$.

For quantifiers $\rho_1, \dots, \rho_n \in \{\forall, \exists\}$, say that *$\rho_1 \cdots \rho_n$ over $\mathbb{Z}$ is undecidable* when there is no algorithm that decides, for an arbitrary polynomial $P(x_1, \dots, x_n) \in \mathbb{Z}[x_1, \dots, x_n]$, whether the sentence

$$
\rho_1 x_1 \cdots \rho_n x_n \; \bigl( P(x_1, \dots, x_n) = 0 \bigr)
$$

is true, all variables ranging over $\mathbb{Z}$. Write $\forall^k$ and $\exists^k$ for blocks of $k$ equal quantifiers.

**Theorem (Sun).**

1. $\forall^9 \exists^3$ over $\mathbb{Z}$ is undecidable: there is no algorithm to test whether $\forall z_1 \cdots \forall z_9 \, \exists x \, \exists y \, \exists z \; [P(z_1, \dots, z_9, x, y, z) = 0]$ for an arbitrary polynomial $P$ in $12$ variables with integer coefficients.
2. $\forall^{10} \exists^2$ over $\mathbb{Z}$ is undecidable: there is no algorithm to test whether $\forall z_1 \cdots \forall z_{10} \, \exists x \, \exists y \; [Q(z_1, \dots, z_{10}, x, y) = 0]$ for an arbitrary polynomial $Q$ in $12$ variables with integer coefficients.

Conventions: the sentences have no free variables and no parameters; $P$ and $Q$ range over all integer polynomials in the stated numbers of variables. For comparison, Tung showed that $\forall^n \exists$ over $\mathbb{Z}$ is co-NP-complete for each $n$, hence decidable, and that $\forall^{27} \exists^2$ over $\mathbb{Z}$ is undecidable; the theorem lowers $27$ to $10$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Nonnegativity via a square](nonnegativity-via-a-square.md)

## Expansion

- Prove that for every [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set $\mathcal{A} \subseteq \mathbb{N}$ there is a polynomial $P_{\mathcal{A}}(z_0, \dots, z_9)$ with integer coefficients such that, for every $a \in \mathbb{N}$, if $P_{\mathcal{A}}(a, z_1, \dots, z_9) = 0$ for some integers $z_1, \dots, z_8$ and $z_9 \ge 0$ then $a \in \mathcal{A}$, and if $a \in \mathcal{A}$ then for every integer $Z > 0$ there are integers $z_1, \dots, z_9 \ge Z$ with $P_{\mathcal{A}}(a, z_1, \dots, z_9) = 0$ (Sun, 2021, Theorem 1.1(i)).
- Prove that for every recursively enumerable set $\mathcal{A} \subseteq \mathbb{N}$ there is a polynomial $Q_{\mathcal{A}}(z_0, \dots, z_{10})$ with integer coefficients such that, for every $a \in \mathbb{N}$, $a \in \mathcal{A}$ if and only if $Q_{\mathcal{A}}(a, z_1, \dots, z_{10}) = 0$ for some integers $z_1, \dots, z_9$ and $z_{10} \ne 0$ (Sun, 2021, Theorem 1.1(ii)).
- Prove Tung's identity: for every integer $m$, $m \ne 0$ if and only if $m = (2x+1)(3y+1)$ for some integers $x$ and $y$ (used without proof in Sun, 2021, (1.5), citing S. P. Tung, *On weak number theories*, 1985).
- Prove the lemma expressing $P \ne 0$ existentially: for every integer $P$, $P \ne 0$ if and only if $P = x$ for some integer $x \ne 0$ (Sun, 2021, proof of Corollary 1.4).

## Sources

- Zhi-Wei Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. 64 (2021), no. 2, 281–306, https://doi.org/10.1007/s11425-020-1813-5, read in the copy arXiv:1704.03504v7: clauses 1 and 2 are Corollary 1.4 (i) and (ii) there, the representation theorems are Theorem 1.1 (i) and (ii), the proof is in Section 5, and the 11 unknowns theorem is Corollary 1.2 (i).
