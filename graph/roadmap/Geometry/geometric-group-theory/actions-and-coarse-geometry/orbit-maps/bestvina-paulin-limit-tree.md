# Bestvina–Paulin limit tree for divergent homomorphisms

Let $G,\Gamma$ be groups with finite generating families $(s_i)_{i\in I}$ and $P$, respectively. Suppose the word metric from $P$ is $\delta$-hyperbolic in the Gromov product sense. Write $|\cdot|$ for the corresponding word length. Fix an ultrafilter $\omega$ on $\mathbb N$ and homomorphisms $\varphi_k:G\to\Gamma$. Suppose that for each $R\in\mathbb N$, for $\omega$-almost every $k$,

$$
\forall c\in\Gamma,\quad \exists i\in I,\quad |c\varphi_k(s_i)c^{-1}|>R.
$$

Here a property holds almost everywhere if its set of indices belongs to $\omega$. Let $K$ consist of the elements killed almost everywhere. Let $m_k$ be the least natural number $m$ for which some $c\in\Gamma$ gives $|c\varphi_k(s_i)c^{-1}|\le m$ for every $i$. The divergence hypothesis excludes an empty family of generators of $G$.

There is a geodesic $0$-hyperbolic metric space $T$ with an isometric action of $G$ having all of the following properties:

- Every element of $K$ acts trivially. At every point some $s_i$ moves that point, and some element of $G$ has no fixed point. There is a point $t$ with $d(t,s_i t)\le 1$ for all $i$.
- There is a family $r_k(x)\in\Gamma$ indexed by $x\in T$ and $k\in\mathbb N$ such that for every $x,y\in T$ and $g\in G$,

    $$
    \lim_{k\to\omega}\frac{|r_k(x)^{-1}\varphi_k(g)r_k(y)|}{m_k}=d(x,gy),
    $$

    with division by zero giving zero.
- There is a uniform natural bound on the number of cosets of $K$ represented by elements fixing each of $a,b,c$ whenever there is a point $z$ at positive distance from each of them with $d(u,z)+d(z,v)=d(u,v)$ for $(u,v)=(a,b),(b,c),(a,c)$.
- There is another uniform natural bound, for any distinct $a,b\in T$, on the number of cosets of $K$ represented by $ghg^{-1}h^{-1}$ with $g,h\in G$ each moving both $a$ and $b$ by less than $d(a,b)/100$.
- For each distinct pair $a,b\in T$, the image in $G/K$ of the subgroup fixing both points has finite commutator subgroup.

## Sources

For the limit tree construction: M. Bestvina, *Degenerations of the hyperbolic space*, Duke Math. J. 56 (1988); F. Paulin, *Topologie de Gromov équivariante, structures hyperboliques et arbres réels*, Invent. Math. 94 (1988). This form is formalized here.
