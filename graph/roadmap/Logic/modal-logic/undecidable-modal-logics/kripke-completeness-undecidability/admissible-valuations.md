# Admissible values of variables suffice for a general frame valuation

Let $S$ be a nonempty finite set of positive integers. On a [general frame](general-frames-for-polymodal-logics.md) $F=(W,(R_i)_{i\in S},P)$, assign to each propositional variable $p$ a set $V(p)\in P$. Extend $V$ to the [formulas of signature $S$](../completeness-undecidability/normal-polymodal-logic.md) by the [Kripke valuation clauses](kripke-frames-for-polymodal-logics.md): use complement in $W$ for negation, union for disjunction and

$$
V(\Box_i\varphi)=\{x\in W:\forall y\in W,\ xR_i y\Rightarrow y\in V(\varphi)\}.
$$

Then $V(\varphi)\in P$ for every formula $\varphi$, so this extension is a valuation for $F$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, p. 45 and §2.3, pp. 58–59, Definition 2.3.1 and Proposition 2.3.2. Kracht uses conjunction as primitive in place of disjunction.
