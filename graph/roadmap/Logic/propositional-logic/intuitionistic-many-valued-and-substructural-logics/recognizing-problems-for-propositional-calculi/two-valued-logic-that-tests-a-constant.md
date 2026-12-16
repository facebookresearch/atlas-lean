# A two-valued logic that tests whether a constant is a theorem

For every constant $c$ of a language there is a two-valued logic for which a calculus is weakly sound exactly when $c$ is not one of its theorems.

**Setting.** Let $L$ be a propositional language and $c$ a constant of $L$. Let $M_c$ be the [finite-valued logic](finite-valued-logics-and-weak-soundness.md) over $L$ with truth values $0$ and $1$ and the single designated value $1$, in which the constant $c$ has the value $0$ and every other connective of $L$, constants included, is the constant function with value $1$.

**Lemma.** The tautologies of $M_c$ are all formulas over $L$ other than the variables and the formula $c$. Hence a [Hilbert-type calculus](hilbert-type-calculi-and-their-theorems.md) $C$ over $L$ is weakly sound for $M_c$ if and only if $c\notin\mathrm{Thm}(C)$.

The number of truth values plays no role. Let $m\ge2$, and let $M$ be a finite-valued logic over $L$ with $m$ truth values in which $c$ has a value that is not designated and every other connective of $L$, constants included, is a constant function with a designated value. The lemma holds for $M$ in place of $M_c$.

## Depends on

- [Finite-valued logics and weak soundness](finite-valued-logics-and-weak-soundness.md)
- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof depends on

- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof sketch

A formula that is neither a variable nor $c$ has an outermost connective other than $c$, so its value is $1$ under every valuation. A variable takes the value $0$ under some valuation, and $c$ always does. If $c\in\mathrm{Thm}(C)$, then $C$ is not weakly sound for $M_c$. If $c\notin\mathrm{Thm}(C)$, then no variable is a theorem of $C$, since theorems are closed under substitution and a variable can be replaced by $c$. So every theorem of $C$ is a tautology of $M_c$. The same argument works for $M$, with designated values in place of $1$ and the value of $c$ in place of $0$.

## Sources

- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, <https://doi.org/10.1007/978-3-540-78127-1_7>, Proposition 20 of arXiv:1908.01200v1 (not read; unverified): the finite-valued logic in its proof.
