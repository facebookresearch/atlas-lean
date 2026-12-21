# p-inseparability of a first-order theory

A first-order theory $T$ is $p$-inseparable (for $p \ge 3$) when the sets of its $\forall^p\exists\dots\exists$ sentences that are finitely satisfiable in $T$ and those that are unsatisfiable in $T$ are effectively inseparable.

**First-order languages and $\forall^p\exists\dots\exists$ formulas.** A first-order language is identified with its set of predicate and function symbols (with individual constants treated as $0$-ary function symbols), and is a decidable sublanguage of a fixed first-order predicate calculus with equality; when equality belongs to the language $L(T)$ of a first-order theory $T$, it is interpreted as identity in every model of $T$, and $T$ is identified with its set of theorems. A sentence $\varphi$ in $L(T)$ is *satisfiable* (respectively, *finitely satisfiable*) in $T$ if it holds in some model (respectively, some finite model) of $T$, and *unsatisfiable* (or *false*) in $T$ if it has no model of $T$. For a natural number $p$, an *$\forall^p\exists\dots\exists$ formula* is a prenex formula $\forall x_1 \cdots \forall x_q \exists y_1 \cdots \exists y_n\, \psi$ with $q \le p$ and $\psi$ quantifier-free (Section 1, p. 105).

**$p$-reducibility.** A theory $T'$ is *$p$-reducible* to a theory $T$ if there is an algorithm associating with each $\forall^p\exists\dots\exists$ sentence $\varphi$ in $L(T')$ an $\forall^p\exists\dots\exists$ sentence $\varphi^*$ in $L(T)$ such that:

1. if $\varphi$ is false in $T'$, then $\varphi^*$ is false in $T$;
2. if $\varphi$ is finitely satisfiable in $T'$, then $\varphi^*$ is finitely satisfiable in $T$ (Section 1, Definition 1, p. 105).

**Effective inseparability.** Fix a canonical enumeration $W_0, W_1, \dots$ of the recursively enumerable sets of natural numbers. Two disjoint sets $A, B \subseteq \mathbb{N}$ are *effectively inseparable* if there is a recursive binary function $F$ such that for all $m, n \in \mathbb{N}$, whenever $W_m$ and $W_n$ are disjoint with $A \subseteq W_m$ and $B \subseteq W_n$, one has $F(m, n) \notin W_m \cup W_n$ (Section 2, p. 109).

**$p$-inseparability.** Associate with each language a fixed Gödel numbering of its formulas, identifying formulas with their numbers (Section 3, p. 110). Fix a natural number $p \ge 3$. For a theory $T$, let $FS(T)$ denote the set of $\forall^p\exists\dots\exists$ sentences in $L(T)$ that are finitely satisfiable in $T$, and let $US(T)$ denote the set of $\forall^p\exists\dots\exists$ sentences in $L(T)$ that are unsatisfiable in $T$. The theory $T$ is *$p$-inseparable* if $FS(T)$ and $US(T)$ are effectively inseparable (Section 4, Definition 1, p. 111).

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Gurevich, "Existential interpretation. II", *Archiv für mathematische Logik und Grundlagenforschung* 22, pp. 103–120, 1982, read in a scan of the published article posted on the author's web page, <https://web.eecs.umich.edu/~gurevich/Opera/36.pdf>: Section 1, p. 105 (languages, theories, $\forall^p\exists\dots\exists$ formulas and Definition 1, $p$-reducibility); Section 2, p. 109 (effective inseparability); Section 3, p. 110 (Gödel numbering of formulas); Section 4, Definition 1, p. 111 ($FS(T)$, $US(T)$ and $p$-inseparability).
