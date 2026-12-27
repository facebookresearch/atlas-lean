# Canonical worlds and accessibility for a normal polymodal logic

Let $S$ be a nonempty finite set of positive integers and $L$ a [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the language $\mathcal L_S$. For $\Gamma\subseteq\mathcal L_S$ and $\varphi\in\mathcal L_S$, write $\Gamma\vdash_L\varphi$ if some finite list $\gamma_1,\ldots,\gamma_n$ from $\Gamma$ satisfies

$$
(\gamma_1\to\cdots\to\gamma_n\to\varphi)\in L.
$$

Associate the implications to the right. For the empty list the formula tested is $\varphi$ itself. This is **local** consequence: the test does not add a rule for necessitating the premises.

Call $\Gamma$ *$L$-consistent* if some formula is not a local consequence of $\Gamma$ in $L$. A *canonical world* is an $L$-consistent set maximal under inclusion among all such sets. Write $W_L$ for the set of these worlds and $\widehat\varphi=\{X\in W_L:\varphi\in X\}$ for the set named by a formula. For $i\in S$ the canonical relation $R_i$ on $W_L$ is given by

$$
X R_i Y\quad\Longleftrightarrow\quad
\forall\varphi\in\mathcal L_S,\quad \Box_i\varphi\in X\Rightarrow\varphi\in Y.
$$

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)

## Proof depends on

None.

## Sources

- Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §1.4, p. 18 (consistency), §1.6, p. 26 (iterated implication), §2.1, pp. 45–46 (syntax and (cmp.)), §2.8, pp. 86–88 (worlds, Lemma 2.8.3 and Definition 2.8.6) and §3.1, p. 99 (local and global consequence).
