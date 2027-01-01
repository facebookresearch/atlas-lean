# Expanding a general frame by universal relations

Let $S\subseteq T$ be finite sets of positive integers, allowing $S=\varnothing$ and $S=T$. Let $\beta,\gamma$ be [formulas of signature $S$](normal-polymodal-logic.md). Suppose a [general frame](../kripke-completeness-undecidability/general-frames-for-polymodal-logics.md) $F=(W,(R_i)_{i\in S},P)$ validates $\beta$ but does not validate $\gamma$. The set $W$ of worlds and the family $P\subseteq\mathcal P(W)$ of admissible sets are both nonempty. Closure of $P$ under complement in $W$ and binary union is required even when $S=\varnothing$.

Keep $W$ and $P$ and take the following accessibility relations on $W$:

$$
R'_i=\begin{cases}
R_i & i\in S,\\
W\times W & i\in T\setminus S.
\end{cases}
$$

Then $F'=(W,(R'_i)_{i\in T},P)$ is a general frame for $\mathbf K_T$ with $F'\models\beta$ and $F'\not\models\gamma$.

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [General frames for normal polymodal logics](../kripke-completeness-undecidability/general-frames-for-polymodal-logics.md)

## Proof depends on

- [Admissible values of variables suffice for a general frame valuation](../kripke-completeness-undecidability/admissible-valuations.md) — for the expanded signature when $T\ne\varnothing$.

## Sources

- S. K. Thomason, [*Undecidability of the Completeness Problem of Modal Logic*](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp9/bcp9132.pdf), in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, p. 341 (signatures, Kripke frames and valuations) and p. 342 (general frames and the proof of the first assertion of the Proposition). The signatures here are restricted to finite sets as in the linked syntax.
