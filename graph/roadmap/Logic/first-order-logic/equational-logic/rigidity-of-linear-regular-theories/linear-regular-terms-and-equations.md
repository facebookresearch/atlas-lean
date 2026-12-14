# Linear-regular terms and equations

Let $L = \bigcup_{n \in \omega} L_n$ be a language, where $L_n$ is its set of $n$-ary function symbols and the sets $L_n$ are pairwise disjoint. For $n \in \omega$ and a list $\vec x_n = \langle x_1, \dots, x_n \rangle$ of distinct variables, a *term in context* $t : \vec x_n$ is a [term](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $t$ of $L$ over the variables $x_1, \dots, x_n$, so that every variable occurring in $t$ is among $x_1, \dots, x_n$; $\mathcal{T}r(L, \vec x_n)$ is the set of these terms. An *equation in context* $s = t : \vec x_n$ is a pair of terms in context $s : \vec x_n$ and $t : \vec x_n$. When no context is given, the context of a term consists of the variables occurring in it.

A term in context $t : \vec x_n$ is *linear-regular* if each of the variables $x_1, \dots, x_n$ occurs in $t$ exactly once. An equation in context $s = t : \vec x_n$ is *linear-regular* if both $s : \vec x_n$ and $t : \vec x_n$ are linear-regular.

## Remarks

The source defines: "The set $\mathcal{T}r(L, \vec x_n)$ of terms of $L$ in context $\vec x_n = \langle x_1, \dots, x_n \rangle$ is the usual set of terms over $L$ built with the help of variables from $\vec x_n$. We write $t : \vec x_n$ for the term $t$ in context $\vec x_n$. Thus all the variables occurring in $t$ are among those in $\vec x_n$. The set $A$ is a set of equations in context $t = s : \vec x_n$, i.e. both $t : \vec x_n$ and $s : \vec x_n$ are terms in context, $n \in \omega$." (p. 1), "If we do not specify explicitly the context of a term then we mean that the context consists of variables explicitly occurring in the term." (p. 2), and "A term in context $t : \vec x_n$ is linear-regular if every variable in $\vec x_n$ occurs in $t$ exactly once. An equation $s = t : \vec x_n$ is linear-regular iff both $s : \vec x_n$ and $t : \vec x_n$ are linear-regular terms in contexts." (p. 2). Its introduction describes the axioms of a linear-regular theory as "equations of terms $s = t$ such that the variables occurring in $s$ and $t$ are the same and each of them occurs once" (p. 1).

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 1, p. 1, and Section 2, pp. 1–2 (terms and equations in context, linear-regular terms and equations).
