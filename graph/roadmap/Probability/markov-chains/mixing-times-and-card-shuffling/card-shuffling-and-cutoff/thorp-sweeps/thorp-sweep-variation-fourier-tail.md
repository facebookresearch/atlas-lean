# Thorp sweep total variation is bounded by the nontrivial Fourier tail

Let $d\ge 1$, $N=2^d$, and $v\ge 1$ be integers. Let $\mu_{d,v,\sigma}$ be the full permutation law starting at $\sigma$ after $v$ independent forward Thorp sweeps, each of $d$ [physical steps](physical-thorp-step-and-specht-averages.md), and let $u_d$ be uniform on all permutations. For a Young diagram $\lambda$ of size $N$, write $D_\lambda$ for its Specht dimension and $K_{d,\lambda}$ for the [palindrome Fourier operator](thorp-butterfly-palindrome-model.md) in that representation. Use operator norms and set

$$
T_d(v)=\sum_{\lambda\vdash N,\ \lambda\ne(N)} D_\lambda^2\|K_{d,\lambda}\|_{\mathrm{op}}^v.
$$

With total variation equal to half the sum of the absolute probability differences, every deterministic start satisfies

$$
\bigl(2\|\mu_{d,v,\sigma}-u_d\|_{\mathrm{TV}}\bigr)^2\le T_d(v).
$$

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md).
- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md), for $K_{d,\lambda}$.

## Proof depends on

- The finite-group Fourier bound on the square of the sum of absolute values. For the identity-start law minus uniform, its contribution in block $\lambda$ is bounded by $D_\lambda^2$ times the squared operator norm of the difference of the Fourier averages. One $D_\lambda$ is the regular representation multiplicity; the second is from bounding the squared Hilbert–Schmidt norm by $D_\lambda$ times the squared operator norm.
- In the trivial block $(N)$ both probability measures average to the identity, so it contributes zero. In every other block, including the sign representation, the uniform average vanishes. Independence of the sweeps gives the $v$th power of the physical sweep operator. The squared norm of one physical sweep equals $\|K_{d,\lambda}\|_{\mathrm{op}}$; the norm bound for its $v$th power gives the summand above. This step does not assume the physical sweep is self-adjoint.
- Starting at $\sigma$ replaces the argument $g$ of the identity-start distribution by $g\sigma^{-1}$. This bijection also preserves the uniform distribution, so it leaves the total-variation sum unchanged.

## Sources

- [Checked Lean solution, `sharp_physical_fourier` and `forward_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L13-L53), used by the named solution `regular_trace_smoothing` at the same revision.
- [`physical_palindrome_norm` and `physical_power_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Harmonic/Main.lean#L615-L633) and [`fromDistance_eq`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Harmonic/Main.lean#L929-L932) in that solution's imports. The [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) lists `CoordinateTrace`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
