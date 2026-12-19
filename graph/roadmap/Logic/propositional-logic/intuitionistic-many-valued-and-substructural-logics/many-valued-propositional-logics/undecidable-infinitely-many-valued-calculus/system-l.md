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

The source (p. 145; p. 146).

The source (p. 146).

The source (p. 146), and in a footnote (p. 146).

The page adds that $N = \{1, 2, 3, \dots\}$, the range of the indices in the source's definitions, and that $\neg$ and $\vee$ act entry by entry, which the source calls the usual way.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Nakamura, "On a propositional calculus whose decision problem is recursively unsolvable", *Nagoya Mathematical Journal* 38, 1970, pp. 145–152, [doi:10.1017/S0027763000013593](https://doi.org/10.1017/S0027763000013593); read in the published version, as page images of the open-access copy on Cambridge Core: §1, pp. 145–146.
