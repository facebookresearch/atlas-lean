# Validity on a generated subframe of a general frame

Let $S$ be a nonempty finite set of positive integers and $F=(W,(R_i)_{i\in S},P)$ a [general frame](general-frames-for-polymodal-logics.md) for $\mathbf K_S$. Let $U\subseteq W$ be nonempty and closed under successors: for every $i\in S$, if $x\in U$ and $x R_i y$, then $y\in U$. Take the restricted relations and the traces of the admissible sets:

$$
F|_U=\bigl(U,(R_i\cap (U\times U))_{i\in S},\{A\cap U:A\in P\}\bigr).
$$

This is a general frame. For every [formula](../completeness-undecidability/normal-polymodal-logic.md) $\varphi$ of signature $S$ and every $x\in U$, the following are equivalent:

- $x\in V(\varphi)$ for every valuation $V$ for $F$;
- $x\in V'(\varphi)$ for every valuation $V'$ for $F|_U$.

Every formula valid on $F$ is valid on $F|_U$. There is no requirement that $U$ belong to $P$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)

## Proof depends on

- [Admissible values of variables suffice for a general frame valuation](admissible-valuations.md)

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, p. 45 and §2.3, pp. 60–61, (tpf.) and Theorem 2.3.4 (pointed and global theories). The initial construction takes $U$ internal. For the statement that this requirement is unnecessary for generated subframes, see §2.4, p. 65, after Definition 2.4.7, and §3.5, p. 125, the remark to Exercise 105. See also §2.4, pp. 62–63, Proposition 2.4.2 (truth under a morphism), and §3.3, p. 112 (traces).
