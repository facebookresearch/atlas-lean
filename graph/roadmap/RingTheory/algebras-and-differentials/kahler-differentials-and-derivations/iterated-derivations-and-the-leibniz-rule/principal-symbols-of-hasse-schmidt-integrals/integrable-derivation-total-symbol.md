# The total symbol descends to an integrable derivation

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra. For $a\in A$, let $M_a$ be multiplication by $a$. Put $F^{-1}=0$, take $F^0$ to be the multiplication operators, and for $n\ge1$ take $F^n$ to be the $k$-linear maps $P:A\to A$ with $P\circ M_a-M_a\circ P\in F^{n-1}$ for all $a\in A$. Write $G=\bigoplus_{n\ge0}F^n/F^{n-1}$ and $\sigma_n(P)=P+F^{n-1}$ for $P\in F^n$. The product on $G$ is induced by composition, which adds order bounds and has commutators of order at most one less than their sum.

Let $I$ be the $A$-module, with pointwise operations, of integrable $k$-derivations of $A$. A $k$-derivation is a $k$-linear map $\delta:A\to A$ with $\delta(ab)=a\delta(b)+b\delta(a)$ for all $a,b\in A$. An integral of $\delta$ is a single sequence of $k$-linear maps $(D_j:A\to A)_{j\ge0}$ with $D_0=\operatorname{id}_A$, $D_1=\delta$, and $D_j(ab)=\sum_{i=0}^jD_i(a)D_{j-i}(b)$ for every $j\ge0$ and all $a,b\in A$. The product rule gives $D_n\circ M_a-M_a\circ D_n=\sum_{i=0}^{n-1}M_{D_{n-i}(a)}\circ D_i$ for $n\ge1$, so induction gives $D_n\in F^n$ for every $n\ge0$.

Let $E(G)$ consist of the series $S(t)\in G[[t]]$ with $S(0)=1$ and $S(t+u)=S(t)S(u)$ in the independent formal variables $t,u$. The addition in this $A$-module is multiplication of series, and a scalar $a\in A$ acts by substituting $at$ for $t$. For every $\delta\in I$, the total symbol

$$
\sum_{n\ge0}\sigma_n(D_n)t^n
$$

belongs to $E(G)$ and has the same value for every integral $D$ of $\delta$. The assignment of this series to $\delta$ is an $A$-linear map $I\to E(G)$.

## Depends on

- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

None.

## Sources

- Luis Narváez Macarro, "Hasse–Schmidt derivations, divided powers and differential smoothness", Annales de l’Institut Fourier 59 (2009), 2979–3014, doi:10.5802/aif.2513; arXiv:0903.0246v1, §1.1 and (2), pp. 4–5; §1.2, (4) and Proposition (1.2.1), pp. 7–8; Definition (1.3.1), p. 9; Definition (2.2.1), p. 19; Propositions (2.2.2)–(2.2.3) and Corollary (2.2.4), pp. 20–21.
