# Chain-free concatenation-free string constraints are decidable

Satisfiability of a conjunction of transducer constraints between single variables and linear length constraints is decidable when its transducer constraints are chain-free.

Use the transducers, string formulas, splitting graphs and chains of [chain-free string constraints](chain-free-string-constraints.md). Over a finite alphabet $\Sigma$, consider conjunctions $\Psi = \Psi_r \wedge \Psi_l$ in which $\Psi_r$ is a conjunction of transducer constraints $T(x, y)$, each between two variables $x$ and $y$, whose splitting graph has no chain, and $\Psi_l$ is a conjunction of arithmetic constraints. There is an algorithm that decides, given such a conjunction with its transducers written out, whether it is satisfiable.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

- [Acyclic transducer constraints are PSPACE-complete](acyclic-transducer-constraints-are-pspace-complete.md)
- [Parikh images of finite automata are existential Presburger definable](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-images-of-finite-automata-are-existential-presburger-definable.md)
- [Cooper's theorem](../presburger-arithmetic-and-real-addition/cooper-s-theorem.md)

## Expansion

The source decides such conjunctions in two steps. It states the procedure for transducer and length constraints only, "without loss of generality because the other types of constraints can be encoded to transducers".

- *Synchronization.* Two constraints $T_1(x_1, \dots, x_n)$ and $T_2(y_1, \dots, y_m)$ of multi-tape automata that share at most one variable are replaced by one constraint of a product automaton, which synchronizes the tracks of the shared variable, or runs the two automata side by side when they share none. The source notes that in a chain-free and concatenation-free conjunction two constraints share at most one variable, and that this persists under synchronization, so that the steps can be made in any order until one constraint $T(x_1, \dots, x_n)$ remains, recognizing exactly the solutions of $\Psi_r$; this is the synchronization of [acyclic transducer constraints](acyclic-transducer-constraints-are-pspace-complete.md).
- *Lengths.* Read $T$ as a nondeterministic finite automaton over the finite alphabet $\Gamma = (\Sigma \cup \{\varepsilon\})^n$, each tuple $\alpha$ of letters and empty words being one letter of $\Gamma$, and let $\Psi_{\mathrm{Parikh}}$ be an existential Presburger formula, [computed from it](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-images-of-finite-automata-are-existential-presburger-definable.md), whose free variables $\#\alpha$, one for each $\alpha \in \Gamma$, take exactly the values that count the occurrences of the letters $\alpha$ in a word that $T$ accepts. With variables $\#a_i$ for $a \in \Sigma$ and $1 \le i \le n$, and $\alpha[i]$ the $i$-th component of $\alpha$, the formula

    $$\exists (\#\alpha)_{\alpha}\ \exists (\#a_i)_{a, i}\ \Big(\Psi_{\mathrm{Parikh}} \wedge \bigwedge_{i=1}^{n} \Big(|x_i| = \sum_{a \in \Sigma} \#a_i \wedge \bigwedge_{a \in \Sigma} \#a_i = \sum_{\alpha[i] = a} \#\alpha\Big)\Big)$$

    holds of values of the lengths $|x_1|, \dots, |x_n|$ exactly when $\Psi_r$ has a solution with these lengths. Its conjunction with $\Psi_l$ is an existential Presburger formula that is satisfiable if and only if $\Psi$ is, and Presburger arithmetic is decidable ([Cooper's theorem](../presburger-arithmetic-and-real-addition/cooper-s-theorem.md)).

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, "Chain-free string constraints", Automated Technology for Verification and Analysis (ATVA 2019), Lecture Notes in Computer Science 11781, Springer, 2019, pp. 277–293, doi:[10.1007/978-3-030-31784-3_16](https://doi.org/10.1007/978-3-030-31784-3_16): Section 7 (synchronization of transducer constraints, and length constraints through the Parikh image); extended technical report arXiv:2307.03970v1 (author list there run together as "Mohamed Faouzi Atig Bui Phi Diep"), <https://arxiv.org/abs/2307.03970v1>: Section 8 (the same procedure) and reference 34.
