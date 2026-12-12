# Linear safe recursion: the algebras BC⁻ and BC±

Murawski and Ong restricted Bellantoni–Cook safe recursion so that safe arguments are never duplicated, which is what their interpretation in light affine logic requires. They then added two constructs on safe arguments to recover every unary polynomial-time function, as a function with one normal argument.

Functions act on $\mathbb N$ read in binary; a numeric string is empty or starts with $1$, and $\text{‘}s\text{’}$ is the number with binary representation $s$. Normal and safe arguments are separated by a colon, $f(\tilde x : \tilde y)$, and the initial functions are those of the [safe-recursion algebra](safe-recursion-function-algebra.md). For a binary string $s$, $S_s$ is defined by $S_\varepsilon = \mathrm{id}$ and $S_{si} = S_s \circ S_i$, and $P^k$ is the $k$-fold predecessor. Since $S_i$ appends the bit $i$ at the low-order end, $S_s$ appends the bits of $s$ in reverse order: if $s = b_1 \cdots b_\ell$ then $S_s(\text{‘}t\text{’}) = \text{‘}t\, b_\ell \cdots b_1\text{’}$ for a non-empty numeric string $t$. For instance $S_{10}(1) = S_1(S_0(1)) = 5 = \text{‘}101\text{’}$.

**$\mathrm{BC}^-$.** $\mathrm{BC}^-$ is defined by the rules of $\mathrm{BC}$, except that safe variables in composition and recursion are used linearly:

$$
f(\tilde x : \tilde y) = h\big(g_1(\tilde x :), \dots, g_a(\tilde x :) : h_1(\tilde x : \tilde y_1), \dots, h_b(\tilde x : \tilde y_b)\big),
$$

where $\tilde y_1, \dots, \tilde y_b$ partition $\tilde y$, and

$$
f(0, \tilde x : \tilde y) = g(\tilde x : \tilde y), \qquad f(S_i(z), \tilde x : \tilde y) = h_i\big(z, \tilde x : f(z, \tilde x : \tilde y)\big) \quad \text{if } S_i(z) > 0,
$$

so that the step functions have exactly one safe argument, the recursive value.

**Case construct.** For $K, m \ge 0$ and strings $p_1, \dots, p_m$ of length at most $K$, $\operatorname{case}_K(: u)[p_1 : f_1 \mid \dots \mid p_m : f_m \mid \text{else} : f_{m+1}]$ is $f_i(u)$ if the $K$ least significant bits of $u$ match $p_i$, and $f_{m+1}(u)$ otherwise. A pattern shorter than $K$ is matched only by $u = \text{‘}p_i\text{’}$, a non-empty pattern shorter than $K$ must begin with $1$, and the empty pattern is matched only by $u = 0$. The actions must have the form $f_j(n) = \operatorname{concat}(S_{s_j}(P^{k_j}(n)) : N_j)$ with $N_j > 0$, $k_j \ge 0$ and $s_j$ a string. Here $\operatorname{concat}(0 : \text{‘}t\text{’}) = \text{‘}t\text{’}$ and $\operatorname{concat}(\text{‘}s\text{’} : \text{‘}t\text{’}) = \text{‘}ts\text{’}$ for $s \neq \varepsilon$; so an action deletes $k_j$ low-order bits, appends the bits of $s_j$ in reverse order at the low end, and prefixes the bits of $N_j$ at the high end.

**Permutation construct and recursion on a safe argument.** For $L > 0$ and strings $p_1, \dots, p_k$ of length $L$ ($k \ge 0$), $\operatorname{perm}_L(: u)[p_1 : f_1 \mid \dots \mid p_k : f_k]$ is $f_i(: u)$ if the $L$ least significant bits of $u$ are $p_i$, and $u$ otherwise, including when $u$ has fewer than $L$ bits. Each action is $f_i = S_{r_i} \circ P^L$ with $r_i$ a permutation of the string $p_i$; it replaces the $L$ low-order bits $p_i$ by $r_i$ reversed. For instance, for $\operatorname{perm}_3(: u)[101 : S_{110} \circ P^3 \mid 001 : S_{001} \circ P^3 \mid 010 : S_{100} \circ P^3]$ and $u = \text{‘}1010\text{’}$, the low-order bits $010$ select $S_{100} \circ P^3$, which gives $\text{‘}1001\text{’}$. Recursion on a safe argument is the scheme

$$
f(\tilde x : 0, \tilde y) = h(\tilde x : \tilde y), \qquad f(\tilde x : S_i(z), \tilde y) = \mathrm{step}_i\big(: f(\tilde x : z, \tilde y)\big) \quad \text{if } S_i(z) > 0,
$$

where $\mathrm{step}_i(: u) = p(: S_{j_i}(u))$ for some $j_i \in \{0, 1\}$ and one fixed instance $p$ of the permutation construct.

**$\mathrm{BC}^\pm$** is $\mathrm{BC}^-$ augmented by the case construct and recursion on a safe argument. In $\mathrm{BC}^\pm$, $\operatorname{concat}$ is definable with both arguments safe.

## Depends on

- [Bellantoni–Cook safe-recursion function algebra](safe-recursion-function-algebra.md)
- [Binary successors](bc-succ.md)
- [Binary predecessor](bc-pred.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoret. Comput. Sci. 318 (2004) 197–223, publisher's version deposited in the Oxford University Research Archive](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), [doi:10.1016/j.tcs.2003.10.017](https://doi.org/10.1016/j.tcs.2003.10.017): Convention 2, the definition of $S_s$ (p. 199); Section 3, the definition of BC⁻ and Example 9 (p. 205); Section 4.1, the case construct, whose actions the source describes as deleting a fixed number of least significant bits and appending some bits at that end and some at the other end (p. 209); Section 4.2, the permutation construct with its example $\operatorname{perm}_3$, the recursion scheme on safe arguments, Example 12 and the definition of BC± with the definition of concat in it (pp. 209–210).
