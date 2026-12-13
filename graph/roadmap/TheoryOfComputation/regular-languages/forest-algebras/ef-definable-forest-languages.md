# Forest languages definable in the temporal logic EF

The temporal logic EF, which can only say that some descendant has a property, has a decidable algebraic characterization: two identities on the syntactic forest algebra.

Formulas come in two sorts, defined by mutual recursion. Every letter $a \in A$ is a tree formula; Boolean combinations of tree formulas are tree formulas; $\mathsf{T}$ and $\mathsf{F}$ are forest formulas; Boolean combinations of forest formulas are forest formulas; every forest formula is also a tree formula; and if $\psi$ is a tree formula then $\mathsf{EF}\,\psi$ is a forest formula. A tree $t$ tree-satisfies a letter $a$ when its root is labelled $a$; a tree $t = as$ tree-satisfies a forest formula $\varphi$ when its subforest $s$ forest-satisfies $\varphi$; and a forest $s$ forest-satisfies $\mathsf{EF}\,\psi$ when some node of $s$ has a subtree that tree-satisfies $\psi$. Thus for a forest the operator counts every node, while for a tree it looks only at proper descendants of the root.

**Theorem.** A regular forest language $L \subseteq H_A$ is defined by a forest formula of EF if and only if its [syntactic forest algebra](syntactic-forest-quotient.md) $(H_L, V_L)$ satisfies

1. $H_L$ is idempotent and commutative: $h + h = h$ and $g + h = h + g$ for all $g, h \in H_L$; and
2. $vh + h = vh$ for all $v \in V_L$ and $h \in H_L$.

**Remarks.** The hypotheses on regularity of the language and finiteness of the algebra are explicit here: the decision procedure uses finite multiplication tables, and the decomposition argument in Section 6 of the source is by induction on the size of the horizontal monoid. Since both conditions can be checked on the multiplication tables, it is decidable whether a regular forest language, given by an automaton, is EF-definable, and the procedure adapts to tree languages under tree semantics.

Each condition reflects what EF cannot see: commutativity and idempotence say that the order and the number of sibling subtrees do not matter, and $vh + h = vh$ says that adding a copy of a subforest beside a context that already contains it changes nothing. For example, the language of forests with exactly one node labelled $a$ is regular but not EF-definable, since its syntactic algebra separates one $a$ from two, so $H_L$ is not idempotent. An equivalent formulation is purely algebraic: a finite forest algebra satisfies the two conditions exactly when it divides an iterated wreath product of copies of a fixed two-element forest algebra.

## Depends on

- [Regular forest languages are those recognized by finite forest algebras](regular-forest-languages-are-recognized-by-finite-forest-algebras.md)
- [The syntactic quotient and its projection](syntactic-forest-quotient.md)

## Proof depends on

- [Regular forest languages are those recognized by finite forest algebras](regular-forest-languages-are-recognized-by-finite-forest-algebras.md)
- [The syntactic forest morphism recognizes its language](syntactic-morphism-recognizes.md)
- [The syntactic algebra divides every recognizing algebra](syntactic-algebra-divides-recognizer.md)

## Expansion

Separate pages are needed for the EF fragment of the temporal framework (tree and forest formulas, strict versus non-strict semantics) and, for the proof, for the wreath product of forest algebras, the correspondence between wreath products and sequential composition (Theorem 4.2 and Corollary 5.1), the $U_1$ basis for EF (Theorem 5.2), and the finite algebra decomposition in Section 6. The one-$a$ example needs a short lemma computing its syntactic algebra.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 3.2 (syntax and semantics of tree and forest formulas; the special case $\mathsf{EF}\,\psi$ and the difference between tree and forest satisfaction); Theorem 4.2 and Corollary 5.1 (sequential composition), Theorem 5.2 (the algebraic bases), and Section 6, Theorem 6.1 (the characterization, credited there to Bojańczyk and Walukiewicz's "Forest algebras" chapter) with the decidability remark after it, and Theorem 6.2 (the wreath product formulation).
