# Salomaa's complete axiomatization of regular expressions

Equality of regular expressions is captured by finitely many semiring and star equations together with a single rule for solving linear equations whose coefficient lacks the empty word.

**Theorem (Salomaa, 1966).** Consider regular expressions over a finite alphabet $\Sigma$ built from $0$, $1$, letters, $+$, $\cdot$ and ${}^{\ast}$, denoting languages in the usual way. Let $F_1$ be Salomaa's system, whose eleven axiom schemes are all instances of: $+$ is associative, commutative and idempotent with neutral element $0$; $\cdot$ is associative and distributes over $+$ on both sides, with $1\alpha = \alpha$ and $0\alpha = 0$; and $\alpha^{\ast} = 1 + \alpha^{\ast}\alpha$ and $\alpha^{\ast} = (1 + \alpha)^{\ast}$; and whose rules are substitution of equals and the rule: from $\alpha = \alpha\beta + \gamma$ infer $\alpha = \gamma\beta^{\ast}$, provided $\beta$ does not have the *empty word property*. Salomaa defines this property syntactically ($1$ and every $\gamma^{\ast}$ have it, $0$ and letters do not, $\gamma + \delta$ has it if $\gamma$ or $\delta$ does, $\gamma\delta$ if both do), and $\beta$ has it exactly when the language of $\beta$ contains the empty word, so the side condition can be checked mechanically. Then an equation $\alpha = \beta$ between regular expressions is derivable in $F_1$ if and only if $\alpha$ and $\beta$ denote the same language.

## Expansion

Soundness is a direct check; the side condition ensures that $X = X\beta + \gamma$ has the unique solution $\gamma\beta^{\ast}$ (Arden's lemma). For completeness, every expression is provably equal to a component of the solution of a system of right-linear equations read off from a deterministic automaton (via derivatives), and two expressions denoting the same language yield systems whose solutions the rule shows equal, after proving each expression equal to its normal form $\sum$ of letter-derivative terms plus its empty-word part.

$F_1$ is a finite proof system but not a finite equational basis: the rule from $\alpha = \alpha\beta + \gamma$ to $\alpha = \gamma\beta^{\ast}$ is conditional (its side condition is not an equation) and is not an instance of substituting into an equation, so Salomaa's theorem is consistent with Redko's theorem that no finite set of equations, used with the rules of equational logic alone, derives all valid equations.

Key unstated prerequisites needed before this node is ready for formalization:

- Arden's lemma on unique solutions of linear language equations
- Systems of right-linear equations associated with finite automata
- The empty-word property of regular expressions

## Depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- A. Salomaa, "Two complete axiom systems for the algebra of regular events", *Journal of the ACM* 13 (1966), 158–169, [https://doi.org/10.1145/321312.321326](https://doi.org/10.1145/321312.321326) (completeness of the system $F_1$ with its axiom schemes and its conditional rule).
