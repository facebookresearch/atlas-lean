# Reverse tag simulation preserves Post 2-tag halting

A Post 2-tag system here has a finite nonempty alphabet $\Sigma$, a map $\Delta:\Sigma\to\Sigma^+$, and an initial word $W_0\in\Sigma^+$, where $\Sigma^+$ is the set of nonempty finite words. On a word $w_1\cdots w_k$ of length $k\ge2$, it deletes the first two letters and appends $\Delta(w_1)$. The remaining old suffix is empty when $k=2$. A word of length one halts, and no legal step can produce an empty word under these hypotheses.

A reverse tag system has a finite alphabet $\Gamma$, a production map $\delta:\Gamma\times\Gamma\to\Gamma$, a deletion map $d:\Gamma\to\mathbb N$, and a nonempty initial word. On a nonempty word $v_1\cdots v_k$, it chooses $y=\delta(v_1,v_k)$. If $d(y)>k$, it halts without producing a successor word. Otherwise its successor is $v_{d(y)+1}\cdots v_k y$: it deletes $d(y)$ letters from the old word and keeps the new letter $y$. In particular, $d(y)=k$ leaves the singleton $y$.

**Theorem.** For every Post 2-tag system as above, the following construction effectively gives a reverse tag system with deletion numbers in $\{0,2\}$. For each legal Post 2-tag step whose first letter is $a$, exactly $|\Delta(a)|$ reverse steps carry its representing word to the next representing word. The reverse system halts if and only if the Post 2-tag system halts.

Write $\Delta(a)=z_{a,1}\cdots z_{a,\ell(a)}$, with $\ell(a)\ge1$. Use distinct initial tokens $I_a$ for $a\in\Sigma$ and distinct production tokens $P_{a,r}$ for $a\in\Sigma$ and $1\le r\le\ell(a)$, with the two families disjoint. The letter projection $\pi$ is defined by $\pi(I_a)=a$ and $\pi(P_{a,r})=z_{a,r}$, and extends letter by letter to words. If $W_0=q_1\cdots q_m$, the reverse initial word is $I_{q_1}\cdots I_{q_m}$. For every head token $u$ and tail token $v$, set

$$
\delta(u,v)=
\begin{cases}
P_{a,r+1},&v=P_{a,r},\quad 1\le r<\ell(a),\\
P_{\pi(u),1},&v\text{ is an initial token or a token }P_{a,\ell(a)}.
\end{cases}
$$

Set $d(P_{a,1})=2$ for every $a\in\Sigma$, and set $d$ to zero on every other token. The representing words are the initial word and the words at the ends of completed productions: their last token is initial or final in its production, and their projection is the corresponding Post 2-tag word.

## Proof

At a representing word of length $k\ge2$ whose first token projects to $a$, the first reverse step appends $P_{a,1}$ and deletes exactly the first two old tokens. If $\ell(a)=1$, this is already the next representing word. Otherwise, the tail records the production and the current position. For each $r<\ell(a)$ it forces the next token to be $P_{a,r+1}$ independently of the current head, with no further deletion. This also works for $k=2$: the first reverse step leaves the singleton $P_{a,1}$, but the continuation rule still applies if the production is unfinished. No intermediate tail token is final. After exactly $\ell(a)$ reverse steps the old suffix is followed by the full production token word, so projecting gives the legal Post 2-tag successor. Induction starts with the encoded initial word.

If a representing word is a singleton, the rule for a representing tail selects a first production token with deletion number two. This exceeds the old length, so the reverse system halts before producing a new word. Conversely, no reverse step in the simulation of a legal Post 2-tag step fails: the first deletion is allowed and every later deletion is zero. Thus the halting equivalence holds, including when the initial word is a singleton.

## Remarks

This is a variant of Section 4, not the statement of Theorem 4.1. The paper deletes on the final emitted token, which suffices to simulate legal steps but need not preserve halting. For example, with $\Delta(a)=aa$ and $W_0=a$, the ordinary system is already halted, but the paper's tags give the reverse cycle $a_1\to a_1a_2\to a_1$. Deleting on the first emission fixes this issue; distinguishing production tokens lets the last token carry the rest of the production even when the old head has been deleted.

## Sources

- Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. Sections 2–3 define the two tag models. Section 4, Theorem 4.1 and the paragraph immediately before it give the legal-step simulation by indexed production letters and distinguish that simulation from halting preservation. The first-emission variant and its halting proof are given above.
