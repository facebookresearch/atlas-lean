# The two word variables agree at the root of a PCP countermodel with positive first-coordinate codes

**Lemma (Vidal, §3, Corollary 3.7, p. 1589).** Let $P=((x_i,y_i))_{i=1}^n$ be a numerical Post correspondence instance in base $s\ge 2$, with $x_i\ge 1$ for $1\le i\le n$. Write $(\Gamma_P,\varphi_P)$ for its modal encoding in the propositional variables $x,y,z$. Let $A$ belong to a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. In a safe $A$-valued Kripke model whose frame is a tree directed away from its root $u$, suppose all premises in $\Gamma_P$ have value $1$ at every world and $\varphi_P$ has value less than $1$ at $u$. Then $x$ and $y$ have the same truth value at $u$.

**Proof.** Write $X,Y,\alpha$ for the root values of $x,y,z$. The power representation gives $X=\alpha^m$ and $Y=\alpha^n$ for nonnegative integers $m,n$, here denoting the two exponents. The encoded conclusion is $(x\leftrightarrow y)^2\to((x\to xz)\vee z)$, where $\leftrightarrow$ denotes bi-implication and juxtaposition and squaring use the monoidal product. Its failure means

$$
(X\leftrightarrow Y)^2>\bigl((X\to X\alpha)\vee\alpha\bigr).
$$

In particular $X\alpha<X$, since otherwise $X\to X\alpha=1$.

If $Y<X$, the nonincreasing sequence of powers gives $n>m$ and $Y\le X\alpha$. The biresiduum $X\leftrightarrow Y$ is then $X\to Y$. Its square is at most $X\to Y$, which is at most $X\to X\alpha$, contradicting the strict inequality. If $X<Y$, then $m>n$, and $X\alpha<X$ is exactly $\alpha^{m+1}<\alpha^m$. The squared-residuum bound between distinct powers therefore gives $(Y\to X)^2\le\alpha$. Since $Y\to X$ is the biresiduum in this case, this also contradicts the strict inequality. Hence $X=Y$.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Directed many-valued Kripke model](directed-kripke-model.md)
- [Weak saturation](weakly-saturated.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)

## Proof depends on

- [The $x$ and $y$ values in rooted PCP countermodels with positive first-coordinate codes are powers of the common parameter](pcp-countermodel-power-representation.md)
- [Squared residuum between distinct powers](square-of-residuum-between-powers.md)

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, standing algebra hypotheses (p. 1585), the displayed conclusion following Theorem 3.2 (p. 1586), Corollary 3.5 (p. 1588), Lemma 3.6 (pp. 1588–1589), and Corollary 3.7 (p. 1589).
