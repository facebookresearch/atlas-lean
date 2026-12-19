# Satisfiability of the Turing-machine atomic LTL formulas reduces to atomic CTL* model checking

Let $\mathbb A$ be the equality atoms or the ordered atoms, let $M$ be a Turing machine with finite state set $Q$ and finite tape alphabet $\Gamma$, and let $\varphi$ be an [atomic LTL](atomic-ltl.md) formula over the basic predicates $\$$, $\mathit{atom}_a$ ($a \in \mathbb A$), $\mathit{tape}_\gamma$ ($\gamma \in \Gamma$) and $\mathit{head}_q$ ($q \in Q$) such that every model of $\varphi$ is finitely supported, its first position satisfies exactly $\$$, and each of its positions satisfies either exactly $\$$ or exactly one $\mathit{atom}_a$, exactly one $\mathit{tape}_\gamma$, at most one $\mathit{head}_q$ and no other basic predicate. Let $\mathcal K_M$ be the [atomic Kripke model](atomic-kripke-models.md) with states $(\mathbb A \times \Gamma \times (Q \cup \{\mathit{nohead}\})) \cup \{\$\}$, where $(a, \gamma, q)$ satisfies exactly $\mathit{atom}_a$, $\mathit{tape}_\gamma$ and, if $q \in Q$, $\mathit{head}_q$, the state $\$$ satisfies exactly $\$$, and there is a transition from every state to every state; $\mathcal K_M$ is orbit-finite and equivariant. Then the [atomic CTL*](atomic-ctl-star.md) state formula $\exists \varphi$ holds at $\$$ if and only if $\varphi$ is satisfiable, whether path quantifiers range over all paths or over finitely supported paths.

## Depends on

- [Atomic LTL](atomic-ltl.md)
- [Atomic Kripke models](atomic-kripke-models.md)
- [Atomic CTL*](atomic-ctl-star.md)

## Proof depends on

None.

## Expansion

- Prove that every model of $\varphi$ is labelled like a path of $\mathcal K_M$ that starts at $\$$ (not covered in Klin and Łełyk, 2019).
- Prove that $\mathcal K_M$ is orbit-finite and equivariant (stated without proof in Klin and Łełyk, 2019, proof of Theorem 9.3).

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, doi:10.23638/LMCS-15(4:5)2019; read as arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: proof of Theorem 9.1 and Theorem 9.3 with its proof.
