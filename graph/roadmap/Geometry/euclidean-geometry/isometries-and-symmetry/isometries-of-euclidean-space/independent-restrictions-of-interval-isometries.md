# Independent restrictions of interval isometries

Let $I$ be a finite set, possibly empty. For each $i\in I$ take an isometry $f_i$ of the real line onto itself, of either orientation, with source interval $[a_i,b_i]$. We allow $a_i=b_i$ for a singleton and $a_i>b_i$ for the empty interval.

For $r>0$, join $t$ to $f_i(t)$ whenever $[t-r,t+r]\subseteq[a_i,b_i]$. Suppose that for every $r>0$ and $x\in\mathbb R$ only finitely many points can be reached from $x$ by finitely many of these steps in either direction.

There are bounds $l_i\ge a_i$ and $u_i\le b_i$ for each $i$, again allowing empty intervals, with both of the following properties.

- **Independence.** Take the undirected edge from $t$ to $f_i(t)$ for each occurrence $(i,t)$ with $l_i<t<u_i$. Count distinct occurrences as separate edges even if they have the same ends. These edges form a forest: in each nonempty finite set of edges there is one whose ends cannot be joined using the others. A path of length zero is allowed.
- **Generation of one-sided germs.** For each $i$ and each ordered pair of distinct points $x,y\in[a_i,b_i]$, some $0<d\le 1$ allows a finite sequence of steps taking

    $$
    (x,\ x+d(y-x))\quad\text{to}\quad
    (f_i(x),\ f_i(x)+d(f_i(y)-f_i(x))).
    $$

    Each step applies the same $f_j$ to both coordinates in $[l_j,u_j]$, or reverses such an application. The sequence may be empty and may depend on $i,x,y$. There is no germ requirement for an empty or singleton source interval.

## Sources

In the spirit of D. Gaboriau, *Générateurs indépendants pour les systèmes d'isométries de dimension un*, Ann. Inst. Fourier 47 (1997), 101–122.
