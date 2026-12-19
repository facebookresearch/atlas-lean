# Realizer of the axiom scheme A → B → A

Let $s$ be a primitive recursive function of one argument such that, for every $a \in \mathbb{N}$, $s(a)$ is a Gödel number of the constant function of one argument with value $a$, and let $e$ be a Gödel number of $s$. Thus, in the notation $\{z\}$ of [Kleene realizability](kleene-realizability-interpretation.md) for the partial recursive function whose Gödel number is $z$, $\{e\}(a) = s(a)$ and $\{s(a)\}(b) = a$ for all $a, b \in \mathbb{N}$. Then, for all closed formulas $A$ and $B$ of the language of [Heyting arithmetic](heyting-arithmetic.md), $e$ realizes $A \to (B \to A)$.

## Remarks

Sørensen and Urzyczyn write this realizer $e = \Lambda a.\Lambda b.a$ (p. 178). By their notation (p. 177), $\Lambda b.a$ denotes a primitive recursive function of $a$ whose value at each $a$ is a Gödel number of the function $b \mapsto a$, obtained from Kleene's $S^m_n$ functions, and $\Lambda a.\Lambda b.a$ a Gödel number of that function; the page writes $s$ for it, and states the case for every such $s$ and $e$, since the notation leaves the functions $S^m_n$ and the Gödel numbers open. The source's case concerns an instance $A \to B \to A$ of the axiom scheme and shows that $e$ realizes it, which Definition 11.5.1 defines for closed formulas (p. 176); the page states it for closed $A$ and $B$.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Kleene realizability interpretation](kleene-realizability-interpretation.md)

## Proof depends on

None.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes whose preface is dated May 1998, with their page numbers: Section 11.5, p. 178 (case 1 of the proof of Theorem 11.5.2: the realizer $\Lambda a.\Lambda b.a$ of an instance of $A \to B \to A$ and the verification that it realizes it), with the notation $\Lambda$ and $\{z\}$ of p. 177.
