# The two equations of the machine-acceptance encoding

Use the alphabet $A$, blank $\square$, pair constants $c_{ab}$, word notation $[\cdot]_w$, list symbols $c_w,f_w,c_t,f_t$, and signature $\Sigma_{\mathrm{mv}}$ of the move-train encoding. Put $\Sigma_{\mathrm{id}}=A\cup\{c_w,f_w\}$. Set $m=|A|^2$ and enumerate $A^2$ without repetition as $(a_i,b_i)$ for $1\le i\le m$. Let $\vec a$, $\vec b$, and $\vec c$ be the tuples with entries $a_i$, $b_i$, and $c_{a_i b_i}$ in this order. Let $Q$ be a finite set of additional constants disjoint from $\Sigma_{\mathrm{id}}\cup\Sigma_{\mathrm{mv}}$, and let $R_{\mathrm{mv}}$ be a finite set of ground rewrite rules over $\Sigma_{\mathrm{mv}}\cup Q$, enumerated as $\ell_j\to r_j$ for $1\le j\le p$. Write $\vec\ell$ and $\vec r$ for the resulting tuples of left- and right-hand sides. Let $d$ be a fresh constant, $g$ a fresh binary symbol, and $F,G$ distinct function variables of arities $m+3$ and $p+1$, respectively.

For a ground term $t$ over $\Sigma_{\mathrm{id}}\cup\Sigma_{\mathrm{mv}}\cup Q\cup\{d,g\}$, the system consists of the equations

$$
\begin{aligned}
S_{\mathrm{sp}}(t,F):\quad F(\vec a,[\square]_w,c_w,f_t([\square]_w,c_t)) &\overset{?}{=} f_t(t,F(\vec b,c_w,[\square]_w,c_t)),\\
S_{\mathrm{mv}}(F,G):\quad G(\vec\ell,g(c_t,d)) &\overset{?}{=} g(F(\vec c,c_w,c_w,c_t),G(\vec r,d)).
\end{aligned}
$$

A tuple in an argument list contributes its entries as consecutive arguments, and $[\square]_w$ is the word term for the one-letter blank string, not the empty word.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Rigid reachability problems](rigid-reachability-problems.md)
- [Term encoding of a sequence of machine moves](machine-move-train-encoding.md)

## Proof depends on

None.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 6.3, definitions of the shifted-pairing and move equations (authors' copy, p. 19).
