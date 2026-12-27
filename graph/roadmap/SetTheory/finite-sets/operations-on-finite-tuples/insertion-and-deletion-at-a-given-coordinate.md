# When insertion at a given coordinate produces a specified tuple

Let $m\ge 0$ be an integer. At each position $j\in\{0,\ldots,m\}$ let $A_j$ be the type of entries allowed there. Fix a position $p$ and an entry $a\in A_p$. For $0\le i<m$ put $s_p(i)=i$ if $i<p$ and $s_p(i)=i+1$ otherwise.

Let $f$ be a tuple with $f_i\in A_{s_p(i)}$ and let $g$ be a tuple with $g_j\in A_j$. Write $I_p(a,f)$ for the tuple obtained by inserting $a$ at $p$ and placing $f_i$ at $s_p(i)$. Write $D_p(g)$ for the tuple with entries $g_{s_p(i)}$. Then

$$
I_p(a,f)=g \quad\Longleftrightarrow\quad a=g_p\ \text{ and }\ f=D_p(g).
$$

For $m=0$ the only position is $p=0$ and both $f$ and $D_p(g)$ are empty tuples.

## Sources

- [Mathlib, `Fin.insertNth_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/Tuple/Basic.lean#L917-L919).
