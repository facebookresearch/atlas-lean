# A Dehn upper bound for HNN extensions over finite subgroups

Let $A=\langle X\mid R\rangle$ have a finite generator alphabet $X$ and a finite set $R$ of relator words in $X$ and its formal inverses. For any finite presentation and any nonnegative integer $n$, its Dehn function at $n$ is the maximum, over the words of length at most $n$ representing the identity, of the least number of conjugates of relators or their inverses whose product equals the word in the free group on the generators. Suppose the Dehn function of the chosen presentation of $A$ is bounded above by $f\colon\mathbb Z_{\ge0}\to\mathbb R_{\ge0}$, with $f(1)\ge1$ and $f(m+n)\ge f(m)+f(n)$ for all nonnegative integers $m,n$. Let $C,D\le A$ be finite subgroups and $\phi\colon C\to D$ an isomorphism. For each $c\in C$, choose words $u_c,v_c$ in $X$ and its formal inverses representing $c$ and $\phi(c)$, respectively. Form the HNN presentation by adding a new generator $x\notin X$ and the relations $xu_cx^{-1}=v_c$ for $c\in C$ to the presentation of $A$. There exists a positive integer $K$ such that the Dehn function $g$ of this HNN presentation satisfies $g(n)\le f(Kn)$ for all nonnegative integers $n$.

## Expansion

The area induction uses Britton’s lemma for HNN extensions to find a pinch whenever a word representing the identity contains stable letters. It also uses the injection of the base group to handle words without stable letters. See Lyndon and Schupp, *Combinatorial Group Theory*, Springer, 1977, Section IV.2.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Algorithmic problems in groups with quadratic Dehn function", Groups, Geometry, and Dynamics 16 (2022), 1289–1339, doi:10.4171/GGD/694, arXiv:2012.10417v1, Lemma 4.7, first assertion and the estimate in its proof.
