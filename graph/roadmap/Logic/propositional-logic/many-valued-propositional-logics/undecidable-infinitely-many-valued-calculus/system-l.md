# Nakamura's infinitely many-valued system L

Nakamura's system $L$ is the following propositional logic. The page assumes that $N = \{1, 2, 3, \dots\}$.

- **Formulas.** The propositional variables are $F_1, F_2, \dots$, $G_1, G_2, \dots$ and $P_1, P_2, \dots$. Formulas are built from them with the unary operations $X$, $Y$, $Z$, $\exists_x$, $\exists_y$, $\exists_z$, $\Diamond$ and $\neg$ and the binary operation $\vee$; $A \wedge B$ abbreviates $\neg(\neg A \vee \neg B)$ and $A \supset B$ abbreviates $\neg A \vee B$.
- **Truth values.** A truth value is a function $g : N \times N \times N \to \{0, 1\}^N$; write $g(x, y, z)(\lambda) \in \{0, 1\}$ for the entry at position $\lambda \in N$ of the sequence $g(x, y, z)$ at the coordinate $(x, y, z)$.
- **Truth-value functions.** For truth values $g$ and $g'$, all $x, y, z, \lambda \in N$:
    - $(\neg g)(x, y, z)(\lambda) = 1 - g(x, y, z)(\lambda)$ and $(g \vee g')(x, y, z)(\lambda) = \max(g(x, y, z)(\lambda), g'(x, y, z)(\lambda))$;
    - $(X g)(x, y, z) = g(x, x, x)$, $(Y g)(x, y, z) = g(y, y, y)$ and $(Z g)(x, y, z) = g(z, z, z)$;
    - $(\exists_x g)(x, y, z)(\lambda) = 1$ if $g(a, y, z)(\lambda) = 1$ for some $a \in N$, and $0$ otherwise; likewise $(\exists_y g)(x, y, z)(\lambda) = 1$ if $g(x, b, z)(\lambda) = 1$ for some $b \in N$, and $(\exists_z g)(x, y, z)(\lambda) = 1$ if $g(x, y, c)(\lambda) = 1$ for some $c \in N$, each $0$ otherwise;
    - $(\Diamond g)(x, y, z)(\lambda) = 1$ for every $\lambda$ if $g(x, y, z)(\mu) = 1$ for some $\mu \in N$, and $(\Diamond g)(x, y, z)(\lambda) = 0$ for every $\lambda$ otherwise.

An assignment gives each propositional variable a truth value, and the truth value of a formula under it is computed with these functions. The page assumes that $\neg$ and $\vee$ act entry by entry, as above.

## Remarks

The source states: "(1) Propositional variables: $F_1, F_2, \cdots, G_1, G_2, \cdots, P_1, P_2, \cdots$. (2) Truth-values: Let $N$ be the set of natural numbers and $\Omega = \{0, 1\}$." (p. 145), and: "A truth-value is defined as a member of $(2^N)^{N \times N \times N}$, i.e. it is such a function $g$." (p. 146).

The source states: "Monadic operations: $X, Y, Z, \exists_x, \exists_y, \exists_z, \Diamond, \neg$, Duadic operation: $\vee$." and "$X$: If a truth-value of wff $\mathfrak{A}$ has $v_{iii}$ at $(i, i, i)$ in $N \times N \times N$, the truth-value of $X\mathfrak{A}$ has the same $v_{iii}$ at every $(i, y, z)$ where $y, z = 1, 2, 3, \cdots$. $Y, Z$: Those are defined by the similar way to $X$. $\vee, \neg$: Those are defined by the usual way." (p. 146).

The source states: "$\exists_x$: We consider all elements $(x, j, k)$ in $N \times N \times N$ where $j, k$ are constants. If there exists $a$ such that a $*_\lambda$ at $(a, j, k)$ of truth-value of wff $\mathfrak{A}$ is 1, then the truth-value of $\exists_x\mathfrak{A}$ has 1 at $*_\lambda$ of every $(x, j, k)$. If a truth-value of $\mathfrak{A}$ has 0 at $*_\lambda$ of $(x, j, k)$ for every $x$, then the truth-value of $\exists_x\mathfrak{A}$ has 0 at $*_\lambda$ in every $(x, j, k)$. $\exists_y, \exists_z$: Those are defined by the similar way to $\exists_x$." and, for $\Diamond$, that $\Diamond g(x, y, z)$ has "every $*_\lambda (\lambda = 1, 2, 3, \cdots)$ is 1, if $*_\lambda = 1$ for some $\lambda$" and "every $*_\lambda (\lambda = 1, 2, 3, \cdots)$ is 0 otherwise" (p. 146), and in a footnote: "Using those logical operations, we define $P_1 \wedge P_2 \overset{D}{=} \neg(\neg P_1 \vee \neg P_2)$, $P_1 \supset P_2 \overset{D}{=} \neg P_1 \vee P_2$." (p. 146).

The page adds that $N = \{1, 2, 3, \dots\}$, the range of the indices in the source's definitions, and that $\neg$ and $\vee$ act entry by entry, which the source calls the usual way.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Nakamura, "On a propositional calculus whose decision problem is recursively unsolvable", *Nagoya Mathematical Journal* 38, 1970, pp. 145–152, [doi:10.1017/S0027763000013593](https://doi.org/10.1017/S0027763000013593); read in the published version, as page images of the open-access copy on Cambridge Core: §1, pp. 145–146.
