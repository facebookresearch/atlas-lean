# Hilbert's tenth problem is undecidable over holomorphy rings of one-variable function fields of characteristic zero

Let $K$ be a function field in one variable over a field of characteristic zero, and $R$ a holomorphy ring of $K$ other than $K$ itself. If $K$ is countable and computable, Hilbert's tenth problem over $R$ is undecidable; in general it is undecidable for coefficients from a suitable finitely generated field.

Let $C$ be a field of characteristic $0$ and $K$ a function field in one variable over $C$, that is, a finite extension of the rational function field $C(t)$. A *prime* of $K$ is a nontrivial discrete valuation of $K$ trivial on $C$; let $\mathcal{P}_K$ be the set of primes, and for $\mathfrak{p} \in \mathcal{P}_K$ let $\mathcal{O}(\mathfrak{p})$ be its valuation ring. For a nonempty subset $\mathcal{W} \subseteq \mathcal{P}_K$, the ring

$$
\mathcal{O}_{K,\mathcal{W}} = \bigcap_{\mathfrak{p} \notin \mathcal{W}} \mathcal{O}(\mathfrak{p}) = \{ h \in K : \operatorname{ord}_{\mathfrak{p}} h \ge 0 \text{ for every } \mathfrak{p} \notin \mathcal{W} \}
$$

is a *holomorphy ring* of $K$; it equals $K$ exactly when $\mathcal{W} = \mathcal{P}_K$.

**Theorem (Moret-Bailly–Shlapentokh).**

1. Let $K$ be a countable computable function field in one variable of characteristic $0$. Then Hilbert's tenth problem is undecidable over every holomorphy ring of $K$ not equal to $K$.
2. Let $K$ be a function field in one variable of characteristic $0$ over a field of constants $C$. Then for every holomorphy ring $R$ of $K$ not equal to $K$ there are $x_1, \dots, x_n \in K \setminus C$ such that there is no algorithm that decides whether a polynomial equation with coefficients in $\mathbb{Q}(x_1, \dots, x_n)$ has a solution in $R$.

Conventions: the elements $x_1, \dots, x_n$ in clause 2 depend on $R$; clause 2 is needed because $K$ may be uncountable. The ring $R$ may contain primes of infinitely many degrees in its pole divisors; the case of rings of $\mathcal{S}$-integers, with $\mathcal{W}$ finite, had been treated earlier by Shlapentokh.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Hilbert’s tenth problem transfers through reduction modulo an ideal](hilbert-tenth-transfer-modulo-ideal.md)

## Expansion

The proof uses the image of $\mathbb Z$ in the residue ring at a prime $\mathfrak p$ that is not inverted. Moret-Bailly’s rank-one construction is still needed in the precise form of Theorem 3.3: the twist must have the prescribed poles and retain its rational points after passing from $C(x)$ to $K$. The [real and p-adic function-field theorem](h10-for-function-fields-over-real-and-p-adic.md) gives related context, but is not a substitute for this construction. Over the field $K$ itself the method also needs an existential definition of nonnegative order at a prime; such a definition is not available in general.

For a proper holomorphy ring $R$, let $I_{\mathfrak p}$ be the ideal of elements of positive order at $\mathfrak p$. The [coprime-fraction congruence](elliptic-multiple-coprime-fractions.md) and its [converse](recover-integer-residue-from-fraction.md) give the forward and reverse arithmetic tests. The forward congruence relies on an unexpanded specialization input: Lemma 4.4 states that $\operatorname{ord}_{\mathfrak p}(x x_n/y_n-n)>0$ for $n>0$ and refers to Denef’s Lemma 3.2 for the proof. The estimate extends to negative indices because $[-n]P=(x_n,-y_n)$, so the expression inside the valuation changes only by a sign.

The full passage from these lemmas to Theorem 3.2 remains: prove the Diophantine description of the fractions encoding curve multiples (Lemma 4.7, using nonzero definability from Proposition 4.2), combine it with the finitely generated ideal in equation (4.7), and descend the degree-one construction along a finite extension of constants using Proposition 2.8. For finite $\mathcal W$, the source instead invokes Shlapentokh’s earlier theorem for rings of $\mathcal S$-integers. The conclusion to capture is that $\mathbb Z+I_{\mathfrak p}$ is Diophantine, not that the order function is Diophantine on $K$.

The [transfer modulo an ideal](hilbert-tenth-transfer-modulo-ideal.md) accounts for the reduction from $\mathbb Z$ once Theorem 3.2 is available: $(\mathbb Z+I_{\mathfrak p})/I_{\mathfrak p}$ represents $\mathbb Z$, and the existing Davis–Putnam–Robinson–Matiyasevich theorem gives undecidability over $\mathbb Z$. The application must track the finite coefficient data and pass from systems to single equations as in Remark 2.6. The conditional conclusion of Theorem 3 is also distinct. If a set $C_0$ of constants containing $\mathbb Z$ is Diophantine over $K$, transfer the definition to $R$ using $K=\operatorname{Frac}(R)$: write each field-valued witness as $u/v$ with $u,v\in R$, clear witness and coefficient denominators in the defining equations, and use Proposition 4.2 to impose $v\ne 0$ on each witness denominator Diophantinely. This defines $C_0\cap R$ over $R$, with the same set as $C_0$ because $C\subseteq R$. Intersect it with $\mathbb Z+I_{\mathfrak p}$; the equality $C\cap I_{\mathfrak p}=\{0\}$ makes the intersection exactly $\mathbb Z$.

## Sources

- Laurent Moret-Bailly and Alexandra Shlapentokh, *Diophantine undecidability of holomorphy rings of function fields of characteristic 0*, Ann. Inst. Fourier (Grenoble) 59 (2009), no. 5, 2103–2118, https://doi.org/10.5802/aif.2484, read in the copy arXiv:0805.3458v2: clauses 1 and 2 are Theorems 1 and 2 of its introduction, and holomorphy rings are defined in its Definition 3.1.
