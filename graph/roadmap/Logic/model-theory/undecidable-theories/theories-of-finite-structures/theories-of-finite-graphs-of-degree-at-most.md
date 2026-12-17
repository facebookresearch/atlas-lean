# Theories of finite graphs of degree at most 3 and of finite sets with two permutations are hereditarily undecidable

The first-order theory of the class of finite graphs of vertex-degree at most 3, that of finite nonvoid sets with two distinguished permutations, and that of finite-dimensional vector spaces over a finite field with two distinguished endomorphisms are hereditarily undecidable.

**Classes.** For $k \geq 1$, $k\text{-}\mathcal{G}$ is the class of graphs of vertex-degree at most $k$; for $n \geq 2$, $n\text{-}\mathcal{P}$ is the class of nonvoid sets with $n$ distinguished permutations; for a finite field $K$, $\mathcal{M}^2_{K,\mathrm{end}}$ is the class of $K$-vector spaces with two distinguished endomorphisms. Hereditary undecidability is meant in Willard's interpretability sense ([hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md)).

**Theorem (Willard).**

1. $\mathrm{Th}(3\text{-}\mathcal{G}_{\mathrm{fin}})$ and $\mathrm{Th}(2\text{-}\mathcal{P}_{\mathrm{fin}})$ are hereditarily undecidable (Theorem 2.3(1)).
2. For each finite field $K$, $\mathrm{Th}((\mathcal{M}^2_{K,\mathrm{end}})_{\mathrm{fin}})$ is hereditarily undecidable (Theorem 2.3(2)).
3. For all $k \geq 3$ and $n \geq 2$, $\mathrm{Th}(k\text{-}\mathcal{G}_{\mathrm{fin}})$, $\mathrm{Th}(3\text{-}\mathcal{G}_{\mathrm{fin}})$, $\mathrm{Th}(n\text{-}\mathcal{P}_{\mathrm{fin}})$ and $\mathrm{Th}(2\text{-}\mathcal{P}_{\mathrm{fin}})$ are mutually interpretable in the sense of $\leq$ (Theorem 2.1(2)), so all of them are hereditarily undecidable.

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Vizing's theorem](../../../../GraphTheory/graph-coloring/part-01/edge-coloring/vizing.md)
- [Relation Symbol](../relation-symbol.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Recursively Inseparable](../recursively-inseparable.md)

## Expansion

- Define, for $n \ge 2$, $n\text{-}\mathcal I$ as the class of structures in the language of $n$ binary [relation symbols](../relation-symbol.md) $R_0, \dots, R_{n-1}$ in which each $R_i$ is the graph of a partial injective function (Willard, 1994, Section 2).
- Prove that $\mathrm{Th}(k\text{-}\mathcal G_{\mathrm{fin}}) \le \mathrm{Th}((k+1)\text{-}\mathcal I_{\mathrm{fin}})$ for every $k \ge 3$, in the [interpretability ordering](interpretability-and-hereditary-undecidability.md) (Willard, 1994, proof of Theorem 2.1).
- Prove that $\mathrm{Th}(2\text{-}\mathcal I_{\mathrm{fin}}) \le \mathrm{Th}(3\text{-}\mathcal G_{\mathrm{fin}})$ (Willard, 1994, proof of Theorem 2.1).
- Prove that $\mathrm{Th}(n\text{-}\mathcal I_{\mathrm{fin}}) \le \mathrm{Th}(2\text{-}\mathcal P_{\mathrm{fin}})$ for every $n \ge 2$ (Willard, 1994, proof of Theorem 2.1).
- Prove that $\mathrm{Th}(3\text{-}\mathcal G_{\mathrm{fin}}) \le \mathrm{Th}(k\text{-}\mathcal G_{\mathrm{fin}})$ for every $k \ge 3$ (stated without proof in Willard, 1994, proof of Theorem 2.1).
- Prove that $\mathrm{Th}(n\text{-}\mathcal P_{\mathrm{fin}}) \le \mathrm{Th}(n\text{-}\mathcal I_{\mathrm{fin}})$ for every $n \ge 2$ (stated without proof in Willard, 1994, proof of Theorem 2.1).
- Prove that $\mathrm{Th}(2\text{-}\mathcal P_{\mathrm{fin}}) \le \mathrm{Th}(n\text{-}\mathcal P_{\mathrm{fin}})$ for every $n \ge 2$ (stated without proof in Willard, 1994, Theorem 2.1(2)).
- Define, for $n \ge 2$, $n\text{-}\mathcal C$ as the class of algebras $\langle U; f_0, \dots, f_{n-1}; 0\rangle$ with a constant $0$ and unary operations satisfying $f_i(0) = 0$ and $f_i(x) = f_i(y) \ne 0 \Rightarrow x = y$ (Willard, 1994, proof of Theorem 2.3).
- Prove that $\mathrm{Th}(n\text{-}\mathcal C_{\mathrm{fin}})$ and $\mathrm{Th}(n\text{-}\mathcal I_{\mathrm{fin}})$ are each $\le$ the other (stated without proof in Willard, 1994, proof of Theorem 2.3).
- Define, for $n \ge 1$, $Q_n$ as the set of [quasi-identities](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md) $(\sigma_1 = \tau_1 \wedge \dots \wedge \sigma_m = \tau_m) \to \sigma_0 = \tau_0$ in the language of semigroups whose terms $\sigma_j, \tau_j$ are words in the variables $v_0, \dots, v_{n-1}$ (Willard, 1994, Section 2).
- Define a cancellation semigroup with zero and identity as a semigroup with zero and identity in which $xy = xz \ne 0$ or $yx = zx \ne 0$ implies $y = z$ (Willard, 1994, Section 2).
- Prove that for any two disjoint recursively enumerable sets $U_1, U_2$ of words over a finite alphabet $T_0$ there is a Turing machine $M$ with exactly two halting states $q_1, q_2$ that halts on input $w$ in state $q_i$ if and only if $w \in U_i$ (stated without proof in Willard, 1994, proof of Lemma 2.2).
- Prove that for such a machine $M$ there is a finite semigroup presentation $\langle \Delta; E\rangle$, computable from $M$, whose alphabet $\Delta$ contains $T_0$, an end marker $\uparrow$, a set $Q_0$ of state symbols containing $q_{00}$, and a symbol $0$ with $x0 \sim 0x \sim 0$ for all $x \in \Delta^*$, where $\sim$ is the congruence on $\Delta^*$ generated by $E$ (used without proof in Willard, 1994, Section 2, citing Gurevich and Lewis, *The word problem for cancellation semigroups with zero*, 1984).
- Define $Y$ as the set of words $x \in \Delta^*$ with $x \not\sim 0$ and at most one occurrence of a symbol from $Q_0$ (Willard, 1994, Section 2).
- Prove that for every $w \in T_0^*$, $M$ halts on input $w$ in state $q_1$ if and only if $\uparrow q_{00} w \uparrow \sim 0$ (used without proof in Willard, 1994, Section 2, citing Gurevich and Lewis, *The word problem for cancellation semigroups with zero*, 1984).
- Prove that for every $w \in T_0^*$, $M$ halts on input $w$ in a state other than $q_1$ if and only if $\uparrow q_{00} w \uparrow \in Y$ and its $\sim$-class is finite (used without proof in Willard, 1994, Section 2, citing Gurevich and Lewis, *The word problem for cancellation semigroups with zero*, 1984).
- Prove that $Y$ is closed under $\sim$ (stated without proof in Willard, 1994, Section 2).
- Prove that $Y$ is cancellative on both sides: whenever $xy, xz \in Y$ with $xy \sim xz$, or $yx, zx \in Y$ with $yx \sim zx$, then $y \sim z$ (used without proof in Willard, 1994, Section 2, citing Gurevich and Lewis, *The word problem for cancellation semigroups with zero*, 1984).
- Prove that there is $n$ such that the quasi-identities in $Q_n$ valid in all semigroups and those refuted in some finite cancellation semigroup with zero and identity form [recursively inseparable](../recursively-inseparable.md) sets (Willard, 1994, Lemma 2.2(1)).
- Prove that the quasi-identities in $Q_2$ valid in all semigroups and those refuted in some finite semigroup form recursively inseparable sets (Willard, 1994, Lemma 2.2(2)).
- Define, for a word $\sigma = v_{i_1} \cdots v_{i_k}$, the term $\hat\sigma(x) = f_{i_1} \cdots f_{i_k}(x)$, and for $\psi \in Q_n$ the sentence $\hat\psi$ obtained by replacing each equation $\sigma_j = \tau_j$ with $\forall x\,[\hat\sigma_j(x) = \hat\tau_j(x)]$ (Willard, 1994, proof of Theorem 2.3).
- Prove that $\psi \in Q_n$ holds in all semigroups if and only if $\hat\psi$ is logically valid (stated without proof in Willard, 1994, proof of Theorem 2.3).
- Prove that if a finite cancellation semigroup with zero and identity refutes $\psi \in Q_n$, then $\hat\psi$ fails in a finite member of $n\text{-}\mathcal C$ (Willard, 1994, proof of Theorem 2.3).
- Prove that $\mathrm{Th}(n\text{-}\mathcal C_{\mathrm{fin}})$ is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md) for the $n$ of Lemma 2.2(1) (Willard, 1994, proof of Theorem 2.3).
- Prove that every finite semigroup embeds in the semigroup of endomorphisms of a finite-dimensional $K$-vector space (used without proof in Willard, 1994, proof of Theorem 2.3).
- Prove that $\psi \in Q_2$ holds in all semigroups if and only if $\hat\psi$, read with the two distinguished endomorphisms as $f_0, f_1$, holds in all members of $\mathcal M^2_{K,\mathrm{end}}$ (stated without proof in Willard, 1994, proof of Theorem 2.3).
- Prove that if a finite semigroup refutes $\psi \in Q_2$, then $\hat\psi$ fails in a finite member of $\mathcal M^2_{K,\mathrm{end}}$ (stated without proof in Willard, 1994, proof of Theorem 2.3).

## Sources

- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703; read in the author's open-access copy at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: the abstract, Section 1, Theorem 2.1, Lemma 2.2 and Theorem 2.3 with its proof.
