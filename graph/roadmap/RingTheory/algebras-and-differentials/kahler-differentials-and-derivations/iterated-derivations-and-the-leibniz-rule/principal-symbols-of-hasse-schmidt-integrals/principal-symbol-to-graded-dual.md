# The principal-symbol map preserves graded multiplication

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra. For $a\in A$, let $M_a$ be multiplication by $a$ and put $C_a(P)=P\circ M_a-M_a\circ P$ for a $k$-linear operator $P:A\to A$. Set $F^{-1}=0$, let $F^0$ consist of the multiplication operators, and for $n\ge1$ let $F^n$ consist of the $k$-linear operators $P$ such that $C_a(P)\in F^{n-1}$ for every $a\in A$. On $G=\bigoplus_{n\ge0}F^n/F^{n-1}$, multiply classes by composing their representatives. Composition adds order bounds, and the commutator of operators of orders at most $r$ and $s$ has order at most $r+s-1$; these facts follow by induction from the commutator rule for a composition, starting with multiplication operators. Thus $G$ is a commutative graded $A$-algebra. Write $\sigma_n(P)$ for the class of $P\in F^n$.

Let $d:A\to\Omega_{A/k}$ be the universal differential. Put $R=A\otimes_k A$ and let $J$ be the kernel of $R\to A$, $x\otimes y\mapsto xy$. Give $R$ the left $A$-module structure through $a\mapsto a\otimes1$. Identify $\Omega_{A/k}$ with $J/J^2$ by sending $da$ to the class of $1\otimes a-a\otimes1$. For $P\in F^n$, the left $A$-linear map $P^\sharp:R\to A$ given by $P^\sharp(x\otimes y)=xP(y)$ vanishes on $J^{n+1}$: multiplying an input by $1\otimes a-a\otimes1$ replaces $P$ by $C_a(P)$, and these differences generate $J$. The same argument shows that $P^\sharp$ vanishes on $J^n$ if $P\in F^{n-1}$ and $n\ge1$. Define the degreewise $A$-linear map $\theta_n$ by sending $\sigma_n(P)$ to the composite of the multiplication map $\operatorname{Sym}_A^n\Omega_{A/k}\to J^n/J^{n+1}$ with the functional induced by $P^\sharp$ on $J^n/J^{n+1}$. The multiplication map takes products of classes in $J/J^2$ to products of their lifts. In degree zero, $\theta_0$ is the identity under the scalar identifications with $A$.

Here the $n$th symmetric power is the tensor power modulo differences of tensors obtained by permuting factors, with zeroth power $A$. Equip $T=\bigoplus_{n\ge0}\operatorname{Hom}_A(\operatorname{Sym}_A^n\Omega_{A/k},A)$ with shuffle multiplication: for functionals of degrees $r$ and $s$, sum over subsets of $r$ of the $r+s$ argument positions, multiplying the first functional on the selected factors by the second on the complementary factors. Empty products are $1$. Then $\theta_{A/k}=\bigoplus_{n\ge0}\theta_n:G\to T$ is a homomorphism of graded $A$-algebras.

## Depends on

- [Module of Kähler differentials](../../differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

None.

## Sources

- Luis Narváez Macarro, "Hasse–Schmidt derivations, divided powers and differential smoothness", Annales de l’Institut Fourier 59 (2009), 2979–3014, doi:10.5802/aif.2513; arXiv:0903.0246v1, §1.2, pp. 7–9; (7), p. 11; §2.1, (11)–(13), p. 15; Proposition (2.1.1) and (14), pp. 15–16; Theorem (2.1.2) and (15), pp. 16–19.
