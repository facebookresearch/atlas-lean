# Redko's theorem: regular identities are not finitely based

The equations valid between regular expressions with variables have no finite axiomatization by equational logic: no finite set of valid equations derives all the others, although finite proof systems with a conditional rule exist.

**Theorem (Redko, 1964).** Consider terms built from variables $x_1, x_2, \dots$ and constants $0, 1$ with binary $+$, binary $\cdot$ and unary ${}^{\ast}$. An identity $t = u$ between such terms is *valid* if, for every finite alphabet $\Sigma$ and every assignment of regular languages over $\Sigma$ to the variables, $t$ and $u$ denote the same language when $+$, $\cdot$, ${}^{\ast}$, $0$, $1$ are interpreted as union, concatenation, Kleene star, $\emptyset$ and $\{\varepsilon\}$. There is no finite set $E$ of valid identities such that every valid identity is derivable from $E$ in equational logic, whose rules are reflexivity, symmetry, transitivity, replacement of equals inside a term, and substitution of arbitrary terms for the variables of an identity; that is, the valid identities have no finite *equational basis*.

## Expansion

Redko's argument works with identities in a single variable, whose validity only depends on languages over a one-letter alphabet, where languages correspond to sets of natural numbers. For every prime $p$ the identity $x^{\ast} = (x^p)^{\ast}(1 + x + \cdots + x^{p-1})$ is valid. Given a finite set $E$ of valid identities, one builds an algebra with operations $+$, $\cdot$, ${}^{\ast}$, $0$, $1$, based on residues modulo a prime $p$ larger than every exponent occurring in $E$, in which all identities of $E$ hold but the identity for $p$ fails; since equational logic is sound for every algebra, that identity is not derivable from $E$. Conway's later treatment uses similar models built from finite groups, and Krob's systematic study of complete systems of rational identities revisits the result.

This does not contradict the existence of finite complete proof systems such as Salomaa's: those systems contain, besides finitely many equations, an inference rule with a side condition (from $\alpha = \alpha\beta + \gamma$ infer $\alpha = \gamma\beta^{\ast}$ when the language of $\beta$ does not contain the empty word), which is not an equation and is not an instance of substitution. Redko's theorem rules out only a finite set of equations used with the rules of equational logic.

Key unstated prerequisites needed before this node is ready for formalization:

- Equational logic, soundness of its rules for every algebra of the signature, and the notion of a finite equational basis.
- The algebra of regular languages under union, concatenation and star, and the reduction of one-variable identities to the one-letter alphabet.
- The prime identities $x^{\ast} = (x^p)^{\ast}(1 + x + \cdots + x^{p-1})$ and the finite algebras modulo a large prime that satisfy any given finite set of valid identities but violate one of them.

## Depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- V. N. Redko, "On defining relations for the algebra of regular events", *Ukrainskii Matematicheskii Zhurnal* 16 (1964), 120–126 (main theorem).
- D. Krob, "Complete systems of B-rational identities", *Theoretical Computer Science* 89 (1991), 207–343, [https://doi.org/10.1016/0304-3975(91)90395-I](https://doi.org/10.1016/0304-3975(91)90395-I) (discussion of the non-finite axiomatizability of rational identities).
