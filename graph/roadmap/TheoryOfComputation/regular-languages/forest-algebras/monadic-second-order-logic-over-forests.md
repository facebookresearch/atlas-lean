# Monadic second-order logic over forests

Monadic second-order logic over forests speaks about the nodes of a forest and sets of nodes, through the letter predicates, the ancestor relation and the order of siblings.

Fix a finite alphabet $A$. A forest $t \in H_A$ (see [forest algebra](forest-algebra.md)) is viewed as a relational structure whose domain is the set of nodes of $t$ (the empty forest gives the structure with empty domain), with

- a unary predicate $P_a$ for each letter $a \in A$, true of the nodes labelled $a$;
- the binary ancestor relation $x < y$: the node $x$ is a strict ancestor of $y$, equivalently $y$ is a strict descendant of $x$;
- the binary sibling relation $x <_h y$: the node $x$ is a sibling of $y$ occurring strictly before $y$ in the forest order, where the forest order is the linear order of the nodes given by the depth-first, left-first traversal of the forest (the roots of a forest count as siblings of one another).

Formulas of monadic second-order logic over forests have the classical syntax and semantics: atomic formulas $x = y$, $P_a(x)$, $x < y$, $x <_h y$ and $x \in X$; the Boolean connectives; and quantification both over nodes (first-order variables $x, y, \dots$) and over sets of nodes (monadic second-order variables $X, Y, \dots$). A sentence $\varphi$ defines the forest language $L_\varphi \subseteq H_A$ of the forests that satisfy it. A forest language is *MSO-definable* when it is $L_\varphi$ for some sentence $\varphi$.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 2, paragraphs "Trees, forests and contexts" (the ancestor relation $<$, the forest order and the horizontal order $<_h$) and "Logic" (a forest as a relational structure with the unary predicates $P_a$ and equality, and the classical syntax and semantics of monadic second-order logic, here with the predicates $<$ and $<_h$, written MSO$(<, <_h)$, and the language defined by a sentence).
