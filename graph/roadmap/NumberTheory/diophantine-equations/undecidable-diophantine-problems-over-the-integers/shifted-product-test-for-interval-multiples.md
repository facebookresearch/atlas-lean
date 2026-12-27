# One bounded product test for simultaneous interval conditions

Let $m\ge 1$ be an integer. For each $1\le i\le m$, let $g_i,s_i,t_i\in\mathbb Z$ satisfy $g_i>0$ and $t_i-s_i\le g_i$. Put $L_i=s_i^2+t_i^2+2$, $B_0=0$, and $B_j=2\sum_{i=1}^j L_i$ for $1\le j\le m$. For an integer $f$, set

$$
y_i(f)=f-B_{i-1}-L_i,\qquad W(f)=\prod_{i=1}^m\bigl((y_i(f)-1)g_i-s_i\bigr)\bigl(y_i(f)g_i-t_i\bigr).
$$

With $\mathbb N_0=\{0,1,2,\ldots\}$, one has

$$
\bigl(\forall i\in\{1,\ldots,m\}\ \exists z_i\in\mathbb Z:\ s_i<z_i g_i<t_i\bigr)\quad\Longleftrightarrow\quad\bigl(\forall f\in\mathbb N_0:\ f\le B_m\ \Longrightarrow\ W(f)>0\bigr).
$$

Each interval has its own witness; the product is tested at every integer from $0$ through $B_m$, inclusive.

## Depends on

None.

## Proof depends on

- [A bounded positivity test for a multiple in an open interval](bounded-positivity-test-for-an-interval-multiple.md)

## Sources

- Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123, [English translation](https://arxiv.org/abs/0802.1052v1), §6, (20)–(21), and §7, the shifts in (30)–(31), the product immediately after (31), and Lemma 4.
