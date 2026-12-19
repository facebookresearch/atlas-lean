# Realizer of the axiom scheme (A → B → C) → (A → B) → A → C

Let $t$ be a primitive recursive function of two arguments such that, for all $p, q \in \mathbb{N}$, $t(p, q)$ is a Gödel number of the partial recursive function of one argument $a \mapsto \{\{p\}(a)\}(\{q\}(a))$, which is defined at $a$ exactly when $\{p\}(a)$, $\{q\}(a)$ and $\{\{p\}(a)\}(\{q\}(a))$ are defined; here $\{z\}$ is the partial recursive function whose Gödel number is $z$, as in [Kleene realizability](kleene-realizability-interpretation.md). Let $u$ be a primitive recursive function of one argument such that, for every $p \in \mathbb{N}$, $u(p)$ is a Gödel number of the function $q \mapsto t(p, q)$, and let $e$ be a Gödel number of $u$. Then, for all closed formulas $A$, $B$ and $C$ of the language of [Heyting arithmetic](heyting-arithmetic.md), $e$ realizes $(A \to (B \to C)) \to ((A \to B) \to (A \to C))$.

## Remarks

Sørensen and Urzyczyn give this realizer as $e = \Lambda p.\Lambda q.\Lambda a.\{\{p\}(a)\}(\{q\}(a))$ and print no verification (p. 178). By their notation (p. 177), $\Lambda a.\{\{p\}(a)\}(\{q\}(a))$ denotes a primitive recursive function of $p$ and $q$ whose value is a Gödel number of the function $a \mapsto \{\{p\}(a)\}(\{q\}(a))$, $\Lambda q.\Lambda a.\{\{p\}(a)\}(\{q\}(a))$ a primitive recursive function of $p$ whose value is a Gödel number of the function $q \mapsto \Lambda a.\{\{p\}(a)\}(\{q\}(a))$, and $e$ a Gödel number of the latter; the page writes $t$ and $u$ for the first two, and states the case for every such $t$, $u$ and $e$, since the notation leaves the functions $S^m_n$ and the Gödel numbers open. The source's case concerns an instance $(A \to B \to C) \to (A \to B) \to A \to C$ of the axiom scheme, and realizability is defined for closed formulas (Definition 11.5.1, p. 176); the page states the case for closed $A$, $B$ and $C$.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Kleene realizability interpretation](kleene-realizability-interpretation.md)

## Proof depends on

None.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes whose preface is dated May 1998, with their page numbers: Section 11.5, p. 178 (case 2 of the proof of Theorem 11.5.2: the realizer $\Lambda p.\Lambda q.\Lambda a.\{\{p\}(a)\}(\{q\}(a))$ of an instance of $(A \to B \to C) \to (A \to B) \to A \to C$), with the notation $\Lambda$ and $\{z\}$ of p. 177.
