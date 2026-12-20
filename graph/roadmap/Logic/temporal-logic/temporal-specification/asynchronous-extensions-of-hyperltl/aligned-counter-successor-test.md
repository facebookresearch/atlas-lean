# Temporal test for a machine step between aligned segments

Let $Q$ be a finite set of control states and $\Delta\subseteq Q\times(\{\mathrm{inc},\mathrm{dec},\mathrm{if\_zero}\}\times\{1,2\})\times Q$ a set of transitions used as segment labels. Suppose two infinite words over the segment alphabet have segments beginning at the same position $t\ge 0$, coding $(\delta,\nu)$ and $(\delta',\nu')$, where $\delta=(q,(\mathrm{op},\ell),r)$ and $\delta'=(q',(\mathrm{op}',\ell'),r')$ belong to $\Delta$. For $j\in\{1,2\}$, let $a_j$ and $b_j$ test membership of $c_j$ in the current letters of the first and second words, respectively, and put $B_j=a_j\land b_j$. In the following tests $\mathsf X$ advances one position in both words; $A\,\mathsf U\,D$ holds at a position $s$ if some $u\ge s$ satisfies $D$ and every position from $s$ through $u-1$ satisfies $A$.

Require $r=q'$ and, at $t$, require both

$$
\mathsf X\bigl(B_{3-\ell}\,\mathsf U\,(\neg a_{3-\ell}\land\neg b_{3-\ell})\bigr)
$$

and the test selected by $\mathrm{op}$:

$$
\begin{cases}
\mathsf X\bigl(B_\ell\,\mathsf U\,(\neg a_\ell\land b_\ell\land\neg\mathsf X b_\ell)\bigr), & \mathrm{inc},\\
\mathsf X\bigl(B_\ell\,\mathsf U\,(a_\ell\land\neg b_\ell\land\neg\mathsf X a_\ell)\bigr), & \mathrm{dec},\\
\mathsf X(\neg a_\ell\land\neg b_\ell), & \mathrm{if\_zero}.
\end{cases}
$$

These requirements hold exactly when the second configuration is a successor of the first: $r=q'$, $\nu'(3-\ell)=\nu(3-\ell)$, and the selected counter obeys $\nu'(\ell)=\nu(\ell)+1$ for increment, $\nu(\ell)=\nu'(\ell)+1$ for decrement, or $\nu'(\ell)=\nu(\ell)=0$ for the zero test.

## Depends on

- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)

## Proof depends on

None.

## Sources

- L. Bozzelli, A. Peron, and C. Sánchez, "Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties", CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, Section 3.1, definition of a two-counter computation, and Appendix 7.3, proof of Theorem 3.6, successor conjunct.
