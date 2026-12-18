# The machine formula determines the configuration at each reachable depth up to and including the first halt

Let $M=(I_0,\ldots,I_T)$ be a two-counter program, and write $(q(k),a_0(k),a_1(k))$ for its instruction index and two counter values after $k$ steps from the prescribed initial configuration. Suppose $\varphi_M$ holds at $(w_0,d_0)$ in a product model with horizontal factor $(W,R,W\times W)$ and vertical difference factor on $D$. Assume that $R$ consists of the parent-to-child edges of a disjoint union of rooted trees: each root has no parent, every other vertex has exactly one parent, and iterating the parent map reaches the root after finitely many steps. For every nonnegative integer $k$ such that no step strictly before $k$ has instruction index $T$, and every $w$ reached from $w_0$ by exactly $k$ successive $R$-edges (so $w=w_0$ when $k=0$), the following hold:

- For each $0\le t\le T$, $s_t$ holds at $(w,d_0)$ exactly when $t=q(k)$.
- For each $i\in\{0,1\}$, the set of $d\in D$ such that $c_i$ holds at $(w,d)$ has cardinality $a_i(k)$.

## Depends on

- [Product with a horizontal universal relation and a vertical difference relation](universal-difference-product-frame.md)
- [Modal formula encoding a two-counter program](counter-machine-product-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson and A. Kurucz, "On modal products with the logic of ‘elsewhere’", Advances in Modal Logic 9 (2012), pp. 339–347, http://www.aiml.net/volumes/volume9/Hampson-Kurucz.pdf, Section 2, proof of Theorem 2.1, p. 343 (distance convention) and p. 344, Claim 2.1.1.
