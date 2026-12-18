# The map from divided powers to symbols of Hasse–Schmidt integrals

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra. Write $I$ for the $A$-module of integrable $k$-derivations of $A$: these are the $k$-linear maps $\delta:A\to A$ satisfying $\delta(ab)=a\delta(b)+b\delta(a)$ that admit a single infinite Hasse–Schmidt integral. Such an integral is a sequence of $k$-linear maps $(D_j:A\to A)_{j\ge0}$ with $D_0=\operatorname{id}_A$, $D_1=\delta$, and $D_j(ab)=\sum_{i=0}^jD_i(a)D_{j-i}(b)$ for all $j\ge0$ and $a,b\in A$.

For $a\in A$, write $M_a$ for multiplication by $a$. Let $F^{-1}=0$, let $F^0$ consist of the multiplication operators, and for $n\ge1$ let $F^n$ consist of the $k$-linear maps $P:A\to A$ such that $P\circ M_a-M_a\circ P\in F^{n-1}$ for all $a\in A$. Put $G=\bigoplus_{n\ge0}F^n/F^{n-1}$, the commutative graded $A$-algebra with product induced by composition, and let $\sigma_n$ be the quotient map on $F^n$. Each $D_n$ belongs to $F^n$.

For a commutative $A$-algebra $B$, let $E(B)$ be the $A$-module of series $S(t)\in B[[t]]$ with $S(0)=1$ and $S(t+u)=S(t)S(u)$ in two independent formal variables. Its addition is multiplication of series and its scalar action substitutes $at$ for $t$ for each $a\in A$. The divided-power algebra $\Gamma_A I$ is the commutative graded $A$-algebra with universal $A$-linear assignment $\delta\mapsto\sum_{n\ge0}\gamma_n(\delta)t^n$ into $E(\Gamma_A I)$, with $\gamma_n(\delta)$ of degree $n$ and $\gamma_0(\delta)=1$. Universality means that each $A$-linear map $I\to E(B)$ is obtained by applying a unique $A$-algebra homomorphism $\Gamma_A I\to B$ to the coefficients of this assignment.

Define $\vartheta_{A/k}:\Gamma_A I\to G$ by applying this universal property to the descended total-symbol map $I\to E(G)$. Equivalently, it is the graded $A$-algebra homomorphism with $\vartheta_{A/k}(\gamma_n(\delta))=\sigma_n(D_n)$ for all $n\ge0$ and any integral $D$ of $\delta$.

## Depends on

- [The total symbol descends to an integrable derivation](integrable-derivation-total-symbol.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

None.

## Sources

- Luis Narváez Macarro, "Hasse–Schmidt derivations, divided powers and differential smoothness", Annales de l’Institut Fourier 59 (2009), 2979–3014, doi:10.5802/aif.2513; arXiv:0903.0246v1, §§1.1–1.2, pp. 4–8; Definition (1.3.1) and Proposition (1.3.2), pp. 9–10; Corollary (2.2.4) and (16), p. 21.
