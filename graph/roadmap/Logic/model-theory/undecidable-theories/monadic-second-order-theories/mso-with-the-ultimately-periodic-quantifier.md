# Monadic second-order logic with the ultimately periodic quantifier

MSO+P extends monadic second-order logic over $\omega$-words by a quantifier $\mathsf{P} X.\,\varphi(X)$ that says $\varphi(X)$ is true for every ultimately periodic set $X$ of positions.

**Definition.** Sets $X \subseteq \mathbb{N}$ are [ultimately periodic](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md) as usual: there are a period $p \geq 1$ and a threshold $n_0$ such that for all $x \geq n_0$, $x \in X$ iff $x + p \in X$. *MSO+P* over $\omega$-words (structures $(\mathbb{N}, <, (P_a)_{a \in \Sigma})$ for a finite alphabet $\Sigma$) is [monadic second-order logic](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/logic-and-tree-automata/part-01/monadic-second-order-logic-over-words.md), with first-order and set quantifiers ranging over positions and arbitrary sets of positions, extended by formulas $\mathsf{P} X.\,\varphi(X)$, where $\varphi$ may have further free variables, with the semantics: $\mathsf{P} X.\,\varphi(X)$ is true iff $\varphi(X)$ is true for every ultimately periodic $X \subseteq \mathbb{N}$. The *satisfiability problem over $\omega$-words* asks whether a given sentence is true in some $\omega$-word.

**Related predicate.** A set $X \subseteq \mathbb{N}$ satisfies the predicate $\mathsf{U}_1(X)$ if for every $k \in \mathbb{N}$ there are two consecutive elements of $X$ at distance at least $k$. *MSO+U$_1$* adds this predicate to MSO.

## Depends on

- [Ultimately periodic sets of natural numbers](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md)
- [Monadic second-order logic over words](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/logic-and-tree-automata/part-01/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Expansion

Every ultimately periodic set is determined by finitely many data, so the quantifier $\mathsf{P}$ ranges over a countable family; the question whether MSO+P has decidable satisfiability was raised by Bojańczyk and Colcombet. MSO+U$_1$ is a fragment of [MSO+U](monadic-second-order-logic-with-the-unbounding.md): $\mathsf{U}_1(X)$ says that $X$ is infinite and that there are intervals disjoint from $X$ of arbitrarily large size (the source's gloss in Section 1 leaves out "$X$ is infinite", which its definition requires).

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability of a weak version of MSO+U", *Logical Methods in Computer Science* 16(1), 2020, paper 12, doi:10.23638/LMCS-16(1:12)2020; read as arXiv:1807.08506v5, <https://arxiv.org/abs/1807.08506v5>: Section 1 (the predicate $\mathsf{U}_1$, the logic MSO+U$_1$, ultimately periodic sets and the quantifier $\mathsf{P}$).
