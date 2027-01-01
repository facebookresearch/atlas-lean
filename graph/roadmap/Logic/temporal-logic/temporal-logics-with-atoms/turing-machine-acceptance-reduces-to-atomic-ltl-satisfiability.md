# Acceptance of the empty word by a Turing machine reduces to satisfiability of atomic LTL

For equality atoms and for ordered atoms, from every Turing machine $M$ with states $Q$ and tape alphabet $\Gamma$ one can compute a formula $\varphi_M$ of [atomic LTL](atomic-ltl.md) over the basic propositions $\#$, $\mathit{atom}_a$ for $a \in \mathbb A$, $\mathit{tape}_\gamma$ for $\gamma \in \Gamma$ and $\mathit{head}_q$ for $q \in Q$ such that $\varphi_M$ is satisfiable if and only if $M$ accepts the empty word.

## Depends on

- [Atomic LTL](atomic-ltl.md)

## Proof depends on

None.

## Proof sketch

The proof follows the undecidability of universality for register automata (Neven, Schwentick and Vianu). The proposition $\#$ is a marker between configurations; the source writes a dollar sign for it. Conjuncts of $\varphi_M$ force a model of the form $\#w\#w\#w\cdots$, where each block $w$ lists distinct atoms in a fixed order, so that an atom names a tape cell across consecutive blocks; each block holds one configuration, with exactly one head position. Orbit-finite conjunctions over $a \in \mathbb A$ then express that unchanged cells keep their letters and that the cell under the head changes according to a transition, by statements such as

$$
\mathbf G(\mathit{atom}_a \wedge \mathit{tape}_\gamma \wedge \neg\psi \to \mathbf X(\neg\mathit{atom}_a\,\mathbf U\,(\mathit{atom}_a \wedge \mathit{tape}_\gamma))),
\qquad \psi = \bigvee_{q \in Q} \mathit{head}_q.
$$

Initial and accepting conditions complete the formula; its models correspond to accepting runs of $M$ on the empty word.

## Expansion

- Prove that every Turing machine can be effectively replaced by one that accepts the same words and, upon reaching an accepting configuration, stays in that configuration forever (used without proof in Klin and Łełyk, proof of Theorem 9.1).
- Prove that the orbit-finite conjunctions over atoms in $\varphi_M$ have finite presentations by set-builder expressions, so that $\varphi_M$ is computable from $M$ (Klin and Łełyk, Section 3).

A good expansion links a page for the finite presentation of orbit-finite sets by set-builder expressions (Section 3 of the source, (3.1)), which the instances of the satisfiability problem use.

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, doi:10.23638/LMCS-15(4:5)2019; read as arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 9: Theorem 9.1 and its proof.
