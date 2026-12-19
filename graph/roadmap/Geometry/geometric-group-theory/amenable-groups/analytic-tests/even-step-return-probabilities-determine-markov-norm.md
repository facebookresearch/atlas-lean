# Even-step return probabilities determine the Markov operator norm

**Lemma (Bekka, de la Harpe, and Valette, Remark G.4.7 and Lemma G.4.8).** Let $G$ be a group with identity $e$ and a nonempty finite symmetric generating set $S=S^{-1}$. Start a random walk at $e$, multiplying on the left at each step by an independent uniformly chosen element of $S$. For each integer $n\ge 1$, let $p_{2n}$ be the probability of being at $e$ after $2n$ steps. On the Hilbert space $\ell^2(G)$ of square-summable complex functions on $G$, define

$$
(M_Sf)(x)=\frac{1}{|S|}\sum_{s\in S}f(s^{-1}x) \qquad (x\in G).
$$

Writing $\|f\|_2=(\sum_{x\in G}|f(x)|^2)^{1/2}$ and $\|A\|=\sup_{\|f\|_2=1}\|Af\|_2$ for the operator norm of a bounded operator $A$, we have

$$
\|M_S\|=\limsup_{n\to\infty}p_{2n}^{1/(2n)}.
$$

**Proof.** For $g\in G$, let $\delta_g$ be the indicator of $\{g\}$, and write $\langle\cdot,\cdot\rangle$ for the inner product on $\ell^2(G)$, linear in the first argument. The initial probability mass function is $\delta_e$. Given a mass function $q$, the mass at $x$ after one more step is the average of $q(s^{-1}x)$ over $s\in S$, so the mass function after $2n$ steps is $M_S^{2n}\delta_e$. In particular,

$$
p_{2n}=\langle M_S^{2n}\delta_e,\delta_e\rangle.
$$

By self-adjointness of $M_S$, the operator $T=M_S^2=M_S^*M_S$ is positive and $\|T\|=\|M_S\|^2$. Its spectrum $\sigma(T)$ lies in $[0,\|T\|]$ and contains $\|T\|$. The continuous functional calculus defines a probability measure $\nu$ on $\sigma(T)$ by

$$
\int_{\sigma(T)} f(t)\,d\nu(t)=\langle f(T)\delta_e,\delta_e\rangle
\qquad (f\in C(\sigma(T))),
$$

where $C(\sigma(T))$ denotes the continuous complex-valued functions on $\sigma(T)$. The functional on the right is positive and takes the constant function $1$ to $1$, so it represents a probability measure.

To see that $\nu$ has full support, suppose some point of $\sigma(T)$ has a relatively open neighborhood of measure zero. Choose a nonzero continuous function $h\ge 0$ supported in that neighborhood. Then $\| (\sqrt h)(T)\delta_e\|_2^2=\int h\,d\nu=0$. For $g\in G$, the right translation $R_gf(x)=f(xg)$ commutes with $M_S$ by the averaging formula, and hence with $T$ and $(\sqrt h)(T)$. Since $R_{g^{-1}}\delta_e=\delta_g$, the operator $(\sqrt h)(T)$ annihilates every $\delta_g$. Their span is dense, so $(\sqrt h)(T)=0$. Faithfulness of the continuous functional calculus then forces $h=0$, a contradiction.

The identity for $p_{2n}$ now gives $p_{2n}=\langle T^n\delta_e,\delta_e\rangle=\int t^n\,d\nu(t)$. If $\|T\|=0$, the conclusion follows at once. Otherwise, for $0<\varepsilon<\|T\|$, set $r=\nu((\|T\|-\varepsilon,\|T\|]\cap\sigma(T))>0$ by full support. Bounding the moment below on this interval and above on the whole spectrum gives

$$
r^{1/n}(\|T\|-\varepsilon)\le p_{2n}^{1/n}\le\|T\|.
$$

As $n\to\infty$, $r^{1/n}\to1$; letting $\varepsilon$ decrease to zero gives $p_{2n}^{1/n}\to\|T\|$. Taking square roots yields the asserted formula.

## Proof depends on

- [Symmetric random walk averaging is a self-adjoint contraction](symmetric-random-walk-self-adjoint-contraction.md)

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Appendix G, Remark G.4.7, p. 466, and Lemma G.4.8, pp. 466–467, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).
