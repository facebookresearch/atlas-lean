# Weak approximation theorem for absolute values

Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md). An *absolute value* on $K$ is a homomorphism $|\cdot| : K^\times \to \mathbb{R}_{>0}$, extended by $|0| = 0$, satisfying $|a + b| \le |a| + |b|$ for all $a, b \in K$; it is *trivial* if $|a| = 1$ for all $a \neq 0$, and two nontrivial absolute values $|\cdot|_1$ and $|\cdot|_2$ are *equivalent* if $|a|_1 < 1$ implies $|a|_2 < 1$ for all $a \in K$.

Let $|\cdot|_1, |\cdot|_2, \dots, |\cdot|_n$ be nontrivial pairwise inequivalent absolute values on $K$, and let $a_1, \dots, a_n \in K$. Then for every $\varepsilon > 0$ there exists an element $a \in K$ such that

$$
|a - a_i|_i < \varepsilon \qquad\text{for all } 1 \le i \le n.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- J. S. Milne, *Algebraic Number Theory*, version 3.08, 19 July 2020, <https://www.jmilne.org/math/CourseNotes/ANT.pdf>: §7, Lemmas 7.18 and 7.19 and Theorem 7.20, pp. 113-114.
