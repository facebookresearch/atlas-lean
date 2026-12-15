# Bellantoni–Cook safe-recursion function algebra

Bellantoni and Cook described the polynomial-time functions without mentioning polynomials or machines. Their function algebra splits the arguments of each function into normal and safe ones, and allows recursion only on normal arguments with the recursive value used only in safe position.

Functions act on natural numbers, read in binary. A function is written $f(\tilde x; \tilde y)$, the arguments $\tilde x$ before the semicolon being *normal* and those after it *safe*.

**Definition.** $\mathrm{BC}$ is the smallest class of functions containing the initial functions

- the constant $0(;)$, a $0$-ary function;
- the projections $\pi^{m,n}_j(x_1, \dots, x_m; x_{m+1}, \dots, x_{m+n}) = x_j$ for $1 \le j \le m+n$;
- the successors $S_i(; x) = 2x + i$ for $i = 0, 1$;
- the predecessor $P(; x) = \lfloor x/2 \rfloor$;
- the conditional $\operatorname{cond}(; a, b, c) = b$ if $a$ is even and $c$ otherwise;

and closed under the following two schemes.

1. *Safe composition*: from $h$ with $m$ normal and $n$ safe arguments, $g_1, \dots, g_m$ with only normal arguments, and $h_1, \dots, h_n$, form

$$
f(\tilde x; \tilde y) = h\big(g_1(\tilde x;), \dots, g_m(\tilde x;);\ h_1(\tilde x; \tilde y), \dots, h_n(\tilde x; \tilde y)\big).
$$

2. *Safe recursion on notation*: from $g$, $h_0$ and $h_1$, form $f$ by

$$
f(0, \tilde x; \tilde y) = g(\tilde x; \tilde y), \qquad f(S_i(z), \tilde x; \tilde y) = h_i\big(z, \tilde x; \tilde y, f(z, \tilde x; \tilde y)\big) \quad \text{if } S_i(z) > 0,
$$

for $i = 0, 1$.

In safe composition the normal arguments of $h$ are filled only by the functions $g_1, \dots, g_m$, which have no safe arguments, so a safe argument never reaches a normal position. In safe recursion the recursive value $f(z, \tilde x; \tilde y)$ enters $h_i$ in a safe position, so within the step function $h_i$ the recursive value supplied to it can never drive a further recursion. This is what keeps the class inside polynomial time. It does not forbid an independently defined function with no safe arguments, even one defined by recursion, from filling a normal position: $h(g(\tilde x;);)$ is a safe composition whenever $g$ has only normal arguments. The operations the initial functions apply to safe arguments increase the length of the binary representation by at most an additive constant; the length may also decrease arbitrarily, as $\operatorname{cond}(;1,b,0) = 0$ however long $b$ is.

Remark (background from the source, not part of the definition): every member of $\mathrm{BC}$, with its normal and safe arguments read together as ordinary arguments, is polynomial-time (Theorem 4.2), and every polynomial-time function $f(\tilde x)$ is a member as $f(\tilde x;)$, with all arguments normal (Theorem 3.3). So the polynomial-time functions are exactly the members with no safe arguments.

## Expansion

Derived from Lemma 4.1; the source does not state this. A polynomial-time function need not be a member at every split of its arguments into normal and safe ones. With no normal arguments, Lemma 4.1 gives a constant $c$ with $|f(;y)| \le c + |y|$ for a member $f(;y)$ with one safe argument. Squaring is polynomial-time, but $y^2$ has at least $2|y| - 1$ bits, which is more than $c + |y|$ once $|y| > c + 1$. So squaring is not a member with one safe and no normal argument.

## Sources

- [S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the polytime functions*, author-posted copy (14 pages, TeX output dated 28 August 1992)](https://www.cs.toronto.edu/~sacook/homepage/ptime.pdf): Section 2, “The class B”, initial functions i–v and the schemes vi (predicative recursion on notation) and vii (safe composition), with the remarks after them on safe positions (pp. 3–4 of that copy); Theorem 3.3 and Theorem 4.2 for the characterization of the polynomial-time functions (pp. 7 and 9), and Lemma 4.1 for the length bound $|f(\tilde x; \tilde y)| \le q_f(|\tilde x|) + \max_i |y_i|$. Published in Comput. Complexity 2 (1992) 97–110, [doi:10.1007/BF01201998](https://doi.org/10.1007/BF01201998); section, item and theorem numbers were checked in the author-posted copy, and its page numbers are those of that copy, not of the journal. The copy defines the predecessor by $p(;0) = 0$ and $p(;2a+i) = a$ for $i \in \{0,1\}$, which is $\lfloor x/2 \rfloor$, and writes safe composition with vectors, $f(\tilde x; \tilde a) = h(\tilde r(\tilde x;); \tilde t(\tilde x; \tilde a))$.
- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoret. Comput. Sci. 318 (2004) 197–223, publisher's version deposited in the Oxford University Research Archive](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), [doi:10.1016/j.tcs.2003.10.017](https://doi.org/10.1016/j.tcs.2003.10.017): Section 1, the rules defining BC (p. 198), restating the definition of reference [2], Bellantoni and Cook; Convention 2 on numbers and strings (p. 199).
