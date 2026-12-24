# Truth in the canonical polymodal model is membership

Let $S$ be a nonempty finite set of positive integers and $L$ a consistent [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md), so $L$ is a proper subset of the formulas $\mathcal L_S$. Take the [canonical worlds](canonical-worlds.md) $W_L$ with their relations $R_i$ for $i\in S$. Give each variable $p$ the value $\nu(p)=\{X\in W_L:p\in X\}$ and extend $\nu$ by the [Kripke valuation clauses](kripke-frames-for-polymodal-logics.md).

Then for every $\varphi\in\mathcal L_S$,

$$
\nu(\varphi)=\widehat\varphi=\{X\in W_L:\varphi\in X\}.
$$

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Canonical worlds and accessibility for a normal polymodal logic](canonical-worlds.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)

## Proof depends on

- [Every locally consistent set extends to a canonical world](canonical-world-extension.md)
- [A diamond in a canonical world has a witnessing successor](canonical-successor.md)

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, p. 45, §2.3, pp. 57–59 and §2.8, pp. 86–88, especially Lemma 2.8.5. The consistency assumption restricts the statement to the nonempty frames used here; Kracht also allows empty frames.
