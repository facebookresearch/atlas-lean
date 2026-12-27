# The canonical general frame validates exactly the given polymodal logic

Let $S$ be a nonempty finite set of positive integers and $L\subsetneq\mathcal L_S$ a consistent [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in signature $S$. Use the [canonical worlds and relations](canonical-worlds.md) of $L$: the worlds are the maximal locally $L$-consistent sets, and $X R_i Y$ means that $Y$ contains every $\psi$ with $\Box_i\psi\in X$. Take as admissible sets just those named by formulas:

$$
P_L=\{\widehat\varphi:\varphi\in\mathcal L_S\},
\qquad \widehat\varphi=\{X\in W_L:\varphi\in X\}.
$$

Then $C_L=(W_L,(R_i)_{i\in S},P_L)$ is a [general frame](general-frames-for-polymodal-logics.md), and for every $\varphi\in\mathcal L_S$,

$$
C_L\models\varphi\quad\Longleftrightarrow\quad \varphi\in L.
$$

The left side quantifies over **every** valuation with values in $P_L$, not just the one sending each variable $p$ to $\widehat p$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Canonical worlds and accessibility for a normal polymodal logic](canonical-worlds.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)

## Proof depends on

- [Every locally consistent set extends to a canonical world](canonical-world-extension.md)
- [Truth in the canonical polymodal model is membership](canonical-truth.md)
- [Admissible values of variables suffice for a general frame valuation](admissible-valuations.md)

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, pp. 45–46, §2.3, pp. 57–60 and §2.8, pp. 86–89, especially Definition 2.8.6, the substitution argument and Theorem 2.8.7. The statement here takes the consistent case because the underlying set of a general frame must be nonempty.
