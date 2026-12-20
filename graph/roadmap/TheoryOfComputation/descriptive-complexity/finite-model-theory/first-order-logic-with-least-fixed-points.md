# First-order logic with least fixed points on finite structures

Let $U$ be a finite set. An *operator* on $U$ is a map $F:\wp(U)\to\wp(U)$. It is *monotone* if $X\subseteq Y$ implies $F(X)\subseteq F(Y)$. A set $X\subseteq U$ is a *fixed point* of $F$ if $F(X)=X$, and a *least fixed point* if moreover $X\subseteq Y$ for every fixed point $Y$; the least fixed point, when it exists, is written $\mathrm{lfp}(F)$.

**Theorem (Tarski–Knaster).** Every monotone operator $F$ on a finite set $U$ has a least fixed point, and $\mathrm{lfp}(F)=\bigcap\{Y\mid Y=F(Y)\}$. Moreover, for the sequence $X^0=\emptyset$, $X^{i+1}=F(X^i)$, which is increasing, $\mathrm{lfp}(F)=\bigcup_iX^i$, and it equals $X^n$ for some $n$.

**The logic.** Let $\sigma$ be a [vocabulary](first-order-logic-on-finite-structures.md) and let $R\notin\sigma$ be a relation symbol of arity $k$. For a $\sigma$-structure $\mathfrak A$ and a formula $\varphi(R,x_1,\ldots,x_k)$ of vocabulary $\sigma\cup\{R\}$, the operator $F_\varphi$ on $A^k$ is $F_\varphi(X)=\{\vec a\mid\mathfrak A\models\varphi(X/R,\vec a)\}$, where $\varphi(X/R,\vec a)$ means that $R$ is interpreted as $X$. An occurrence of $R$ in $\varphi$ is *negative* if it is in the scope of an odd number of negations and *positive* otherwise; $\varphi$ is *positive in $R$* if it has no negative occurrence of $R$.

The logic $\mathrm{LFP}$ extends first-order logic by the following formation rule: if $\varphi(R,\vec x)$ is positive in $R$, with $R$ of arity $k$ and $|\vec x|=k$, and $\vec t$ is a tuple of $k$ terms, then $[\mathrm{lfp}_{R,\vec x}\,\varphi(R,\vec x)](\vec t)$ is a formula whose free variables are those of $\vec t$. Its semantics is $\mathfrak A\models[\mathrm{lfp}_{R,\vec x}\,\varphi(R,\vec x)](\vec a)$ iff $\vec a\in\mathrm{lfp}(F_\varphi)$.

**Lemma.** If $\varphi(R,\vec x)$ is positive in $R$ then $F_\varphi$ is monotone, so that $\mathrm{lfp}(F_\varphi)$ exists and the semantics is well defined.

An LFP sentence defines a Boolean query on finite structures, as for first-order logic. For example, with $E$ binary and $\varphi(R,x,y)=E(x,y)\vee\exists z\,(E(x,z)\wedge R(z,y))$, the formula $[\mathrm{lfp}_{R,x,y}\,\varphi](u,v)$ defines the transitive closure of $E$, and $\forall u\,\forall v\,[\mathrm{lfp}_{R,x,y}\,\varphi](u,v)$ the connectivity of the graph.

## Depends on

- [First-order logic on finite relational structures](first-order-logic-on-finite-structures.md)

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author copy), <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>: Section 10.1 (operators, monotone operators, Definition 10.1 of fixed points and least fixed points, and Theorem 10.2 of Tarski and Knaster with its proof, pp. 178–179), and Section 10.2 (the operator $F_\varphi$, positive occurrences, Definition 10.6 of LFP, Lemma 10.7, which the source states and leaves to the reader to prove by induction on the formula, and the transitive closure example, pp. 180–182).
