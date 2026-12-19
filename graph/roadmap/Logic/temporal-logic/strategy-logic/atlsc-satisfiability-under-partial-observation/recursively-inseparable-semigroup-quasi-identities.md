# Semigroup quasi-identities valid in all semigroups and those refuted in some finite semigroup are recursively inseparable

Let $T_1$ be the set of semigroup terms built from the two variables $v_0, v_1$ with one binary operation symbol $;$, as on [Derivability of semigroup equations using the associative law](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-of-semigroup-equations.md). Let $Q_2$ be the set of semigroup quasi-identities in the variables $v_0, v_1$ with at least one premise, that is, tuples $(m, p_0, \dots, p_m, q_0, \dots, q_m, r, s)$ with $m \in \mathbb{N}$ and $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_1$, written

$$
(p_0 \approx q_0 \wedge \cdots \wedge p_m \approx q_m) \to r \approx s.
$$

Such a quasi-identity *holds* in a [semigroup](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md) $(S, ;)$ if for every assignment $h : \{v_0, v_1\} \to S$ satisfying $h(p_i) = h(q_i)$ for all $i \le m$, also $h(r) = h(s)$, and is *refuted* in $(S, ;)$ otherwise. Let $A \subseteq Q_2$ be the set of quasi-identities in $Q_2$ that hold in every semigroup, and let $\neg F \subseteq Q_2$ be the set of quasi-identities in $Q_2$ that are refuted in some finite semigroup.

Fix a computable coding of $Q_2$ into $\mathbb{N}$ (under which the set of codes is decidable and encoding and decoding are computable). Then the sets of codes of $A$ and of $\neg F$ are [recursively inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md): they are disjoint, and no [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) set $D \subseteq \mathbb{N}$ contains every code of a member of $A$ and no code of a member of $\neg F$.

## Remarks

The source's claims beyond the statement above. Willard states and proves this result as Lemma 2.2 (2) (Section 2, pp. 8–9), together with Lemma 2.2 (1), that for some $n < \omega$ the sets $A \cap Q_n$ and $\neg FC \cap Q_n$ (quasi-identities refuted in some finite cancellation semigroup with zero and identity) are recursively inseparable. Both parts modify the Turing-machine semigroup presentation of Gurevich and Lewis (1984) (not read; unverified), which Willard summarizes as properties 1–7 on p. 7 (deleting the symbol $A_0$ and its initialization rule). For Lemma 2.2 (2), Willard encodes the finite alphabet $\Delta = \{v_0, \dots, v_{n-1}\}$ into two letters $\{a, b\}$ via the injective homomorphism $h(v_i) = b a^{i+1} b$; every quasi-identity produced in the proof has the nonempty finite set of defining equations $hE$ as its premises (pp. 8–9). Allowing zero premises does not change inseparability since a vacuous premise $v_0 \approx v_0$ is equivalent. The source fixes no coding into $\mathbb{N}$; the page adds the coding.

## Depends on

- [Derivability of semigroup equations using the associative law](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-of-semigroup-equations.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Recursively Inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Willard proves Lemma 2.2 (2) on pp. 8–9 of the author's copy by choosing two recursively inseparable recursively enumerable subsets $U_1, U_2 \subseteq T_0^*$, taking a specialized Turing machine $M$ with two halting states $q_1, q_2$ halting in $q_i$ on input $w$ iff $w \in U_i$, forming the modified Gurevich–Lewis semigroup presentation $\langle \Delta; E \rangle$ satisfying properties 1–7 (p. 7), applying the injective encoding $h : \Delta^* \to \{a, b\}^*$ with $h(v_i) = b a^{i+1} b$ to obtain $\langle \{a, b\}; hE \rangle$, and mapping each $w \in T_0^*$ to the quasi-identity $hE \to h(\uparrow q_0^0 w \uparrow) = h(0)$: when $w \in U_1$ this quasi-identity lies in $A \cap Q_2$, and when $w \in U_2$ the finite Rees quotient $X'/{\sim^{hE}} \cup \{0\}$ built from the subwords of the finite $\sim^{hE}$-class of $h(\uparrow q_0^0 w \uparrow)$ refutes it, placing it in $\neg F \cap Q_2$. The recursive-inseparability statement itself is settled by Willard (1994, Lemma 2.2 (2), pp. 8–9); the remaining work is decomposing its proof prerequisites. Willard's proof relies on properties 1–7 of the presentation proved in Gurevich and Lewis (1984) (not read; unverified). A good expansion reads Gurevich and Lewis (1984) (or another settled proof of properties 1–7) first-hand and links pages under `## Proof depends on` for the existence of two recursively inseparable recursively enumerable sets, for the modified Gurevich–Lewis presentation and its properties 1–7, for the two-generator encoding $h$, and for the finite Rees-quotient refutation.

## Sources

- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4), 1994, pp. 1254–1262, <https://doi.org/10.2307/2275703> (not read; unverified); read in the [author's copy](https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf), 13 pp., whose page numbers are used: Section 2, pp. 6–9 (definitions of $A$, $\neg F$, $Q_n$, properties 1–7 of the presentation, and Lemma 2.2 (2) with its proof).
- Y. Gurevich and H. R. Lewis, "The word problem for cancellation semigroups with zero", *Journal of Symbolic Logic* 49(1), 1984, pp. 184–191, <https://doi.org/10.2307/2274101> (not read; unverified) (credited by Willard, pp. 6–8, for the underlying Turing-machine semigroup presentation and recursive inseparability of $A$ and $\neg FC$).
