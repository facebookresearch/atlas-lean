# A rooted PCP countermodel with positive first-coordinate codes has finite root height

**Lemma (Vidal, §3, Lemma 3.4, p. 1588, for positive first-coordinate codes).** Let $P=((x_i,y_i))_{i=1}^n$ be a numerical Post correspondence instance in base $s\ge 2$, with $x_i\ge 1$ for $1\le i\le n$. Write $(\Gamma_P,\varphi_P)$ for its modal encoding in the propositional variables $x,y,z$. Let $A$ belong to a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Suppose a safe $A$-valued Kripke model on a tree directed away from its root $u$ gives all premises in $\Gamma_P$ value $1$ at every world and gives $\varphi_P$ value less than $1$ at $u$. Then $u$ has finite height, where height is the supremum of the lengths, in edges, of finite successor paths starting at a world.

**Proof.** Write $e(v,\psi)$ for the value of a formula $\psi$ at a world $v$, and set $\alpha=e(u,z)$. Parameter constancy gives $e(v,z)=\alpha$ at every world. The tile premise is

$$
\bigvee_{i=1}^n\bigl((x\leftrightarrow (\Box x)^{s^{|x_i|}}z^{x_i})\wedge(y\leftrightarrow (\Box y)^{s^{|y_i|}}z^{y_i})\bigr),
$$

where $|x_i|$ and $|y_i|$ are base-$s$ digit lengths, $\leftrightarrow$ denotes bi-implication, and powers and juxtaposition use the monoidal product. Since this premise has value $1$ in a chain, some disjunct has value $1$ at each world. For any edge from $v$ to a successor $w$, the $x$ equivalence in such a disjunct gives

$$
e(v,x)=e(v,\Box x)^{s^{|x_i|}}\alpha^{x_i}\le e(w,x)\alpha.
$$

Indeed, the box value is the infimum of the successor values and is at most $e(w,x)$. Positive powers of an element are at most that element because the monoidal unit $1$ is greatest. Here $x_i\ge 1$ ensures at least one factor of $\alpha$ in the bound. Iterating along a path of length $k$ from $u$ gives $e(u,x)\le\alpha^k$, since the last world’s value of $x$ is at most $1$.

If $u$ had infinite height, paths of every finite length would give these bounds for all $k\ge 0$. Weak saturation would then give $e(u,x)\alpha=e(u,x)$. But $\varphi_P=(x\leftrightarrow y)^2\to((x\to xz)\vee z)$ cannot fail at $u$ if $e(u,x)\alpha=e(u,x)$: the inner implication $x\to xz$ would have value $1$. Thus $u$ has finite height.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Directed many-valued Kripke model](directed-kripke-model.md)
- [Weak saturation](weakly-saturated.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)

## Proof depends on

- [The PCP parameter is constant on a rooted countermodel](constant-z.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.5 (p. 1584) and Definition 2.7 (p. 1585); §3, standing algebra hypotheses (p. 1585), encoding clause (3) and the displayed conclusion following Theorem 3.2 (p. 1586), and Lemmas 3.3–3.4 (p. 1588).
