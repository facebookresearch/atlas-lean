# Join covers and the relation E

Let $\mathbf L$ be a lattice and $p\in\mathbf L$.

- A *join cover* of $p$ is a finite nonempty subset $A\subseteq\mathbf L$ with $p\le\bigvee A$; it is *nontrivial* if $p\not\le a$ for every $a\in A$.
- For finite subsets $A,B\subseteq\mathbf L$, $A$ *refines* $B$, written $A\ll B$, if for every $a\in A$ there is $b\in B$ with $a\le b$.
- A join cover $A$ of $p$ is *minimal* if $A\subseteq B$ for every join cover $B$ of $p$ with $B\ll A$.
- A join cover $A$ of $p$ is *doubly minimal* if it is minimal and $\bigvee B=\bigvee A$ for every nontrivial join cover $B$ of $p$ with $\bigvee B\le\bigvee A$.
- For $p,q\in\mathbf L$, $p\mathrel{E}q$ means that $p\ne q$ and $q$ belongs to some doubly minimal join cover of $p$.

## Depends on

- [Free lattices](free-lattices.md) — lattices

## Proof depends on

None.

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 3, p. 3, which takes the relation $E$ from Freese, Ježek and Nation (p. 45 there).
- R. Freese, J. Ježek and J. B. Nation, *Free Lattices*, American Mathematical Society, 1995, p. 45 (not read; unverified).
